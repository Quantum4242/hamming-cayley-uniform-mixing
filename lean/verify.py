#!/usr/bin/env python3
"""Reproducible graph-side Lean compile + stock checker, with separate optional
pinned upstream source rebuild. Only clean output dirs are accepted.
Usage: python verify.py --out DIR [--rebuild-upstream] [--workers 1]
LEAN_PATH must name pinned Mathlib/companions only; all local graph modules are compiled from source.
"""
import argparse,concurrent.futures as cf, hashlib, json, os, re, shutil, subprocess, time
from pathlib import Path
P=Path(__file__).parent.resolve()
m=json.loads((P/'MANIFEST.json').read_text())
ap=argparse.ArgumentParser()
ap.add_argument('--out',type=Path,required=True)
ap.add_argument('--rebuild-upstream',action='store_true')
ap.add_argument('--workers',type=int,default=1)
ap.add_argument('--extend-from',type=Path,help='Carry forward completed graph modules from a prior clean run')
ap.add_argument('--previous-manifest',type=Path,help='Manifest used by that exact prior clean run')
ap.add_argument('--upstream-replay',action='store_true',help='Replay QWM06 via module-aware kernel checker in full source mode')
a=ap.parse_args()
if bool(a.extend_from)!=bool(a.previous_manifest): raise ValueError("Use --extend-from together with --previous-manifest")
if a.extend_from and a.rebuild_upstream: raise ValueError("Staged graph extension requires the same already-built pinned upstream layer")
if a.upstream_replay and not a.rebuild_upstream: raise ValueError("--upstream-replay requires --rebuild-upstream")
if not 1<=a.workers<=8:raise ValueError("--workers must be 1..8")
out=a.out.resolve()
if out.exists():raise RuntimeError(f"Not a clean output path: {out}")
out.mkdir(parents=True)
base=os.environ.get('LEAN_PATH')
if not base:raise RuntimeError("Provide explicit pinned Lean dependencies in LEAN_PATH")
basepaths=[Path(x).resolve() for x in base.split(os.pathsep) if x]
assert len(basepaths)==len(base.split(os.pathsep)),"empty LEAN_PATH entry"
env0=os.environ.copy()
env0['LEAN_PATH']=os.pathsep.join(str(p) for p in basepaths)
version=subprocess.check_output(['lean','--version'],text=True).strip()
assert m['lean_pin'][:12] in version,version
print(version,flush=True)
by_tier={tier:{r['module']:r for r in m['records'] if r['tier']==tier} for tier in ('graph','upstream')}
# Check every source and Git blob; reject undeclared source edits and accidental project-side prior .olean.
for tier,records in by_tier.items():
 assert set(p.stem for p in (P/tier).glob('*.lean'))==set(records)
 for n,r in records.items():
  src=P/tier/(n+'.lean')
  data=src.read_bytes()
  assert hashlib.sha256(data).hexdigest()==r['sha256'],src
  assert hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()==r['git_blob_sha'],src
  assert sorted(set(re.findall(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',data.decode())))==r['imports'],src
  assert not re.search(r"(?m)^\s*(axiom|constant)\s|\b(sorry|admit|native_decide)\b",re.sub(r'(?s)/-.*?-/', '',data.decode())),f"unapproved admission: {src}"
 # Every local graph module will be compiled from source. Do not place any of the old graph source/build dirs in LEAN_PATH.
 for n in records:
  if tier=='graph' and n not in by_tier['upstream']:
   assert not any((d/(n+'.olean')).exists() for d in basepaths), f'stale {n} in LEAN_PATH'
  if tier=='upstream':
   present=any((d/(n+'.olean')).exists() for d in basepaths)
   if a.rebuild_upstream:assert not present,f'stale upstream {n} in LEAN_PATH'
   else:assert present,f'missing pinned upstream {n}'
allow={'propext','Classical.choice','choice','Quot.sound'}
def hashfile(f):
 return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def upstream_olean_inputs():
 # Pin the actual project's upstream and poly/tau binary inputs reused by local mode.
 # Mathlib itself remains the prescribed cached release, not rebuilt or rehashed.
 needs_poly=any(n.startswith(('POLY.','TauCeti.')) for tier in m['external_direct_imports'].values() for n in tier)
 names=sorted(by_tier['upstream'])+(sorted(json.loads((P/'poly-dependency-graph.json').read_text())) if needs_poly else [])
 result={}
 for n in names:
  rel=n.replace('.','/') if n.startswith(('POLY.','TauCeti.')) else n
  root=next((d for d in basepaths if (d/(rel+'.olean')).exists()),None)
  if root is None:
   if a.rebuild_upstream and n in by_tier['upstream']:continue
   raise RuntimeError(f'missing compiled input {n}')
  parts={}
  for suff in ('.olean','.olean.private','.olean.server','.ir','.ir.sig'):
   f=root/(rel+suff)
   if f.exists():parts[suff]=hashfile(f)
  result[n]=parts
 return result
inputs={'lean_version':version,'mathlib_pin':m['mathlib_pin'],
 'upstream_inputs':upstream_olean_inputs()}
(out/'CHECKPOINT-INPUTS.json').write_text(json.dumps(inputs,indent=2)+'\n')

def verify_tier(tier,base,replay_kind):
 records=by_tier[tier];dest=out/tier;dest.mkdir()
 logs=dest/'logs';logs.mkdir()
 env=env0.copy();env['LEAN_PATH']=str(dest)+os.pathsep+base
 def run(n):
  rec=records[n];f=P/tier/(n+'.lean')
  started=time.monotonic()
  log=logs/(n+'.compile.log')
  with log.open('w') as fp:
   rc=subprocess.run(['lean','-o',str(dest/(n+'.olean')),str(f)],cwd=P/tier,env=env,stdout=fp,stderr=subprocess.STDOUT).returncode
  if rc:raise RuntimeError(f"{tier}/{n}: compile failed rc={rc}; {log}")
  s=log.read_text()
  if re.search(r'(?im)(error:|sorryAx|declaration uses)',s):raise RuntimeError(f"{tier}/{n}: compile audit failed; {log}")
  hits=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s)
  if any(set(re.split(r',\s*',h.strip()))-allow for h in hits):raise RuntimeError(f"{tier}/{n}: nonstandard axioms; {log}")
  if replay_kind:
   rp=logs/(n+'.replay.log')
   cmd=['leanchecker','--verbose',n] if replay_kind=='stock' else ['lean','--run',str(P/'ModuleAwareReplay.lean'),n]
   with rp.open('w') as fp:
    rc=subprocess.run(cmd,cwd=P/tier,env=env,stdout=fp,stderr=subprocess.STDOUT).returncode
   if rc or (replay_kind=='stock' and f"replaying {n}" not in rp.read_text()):raise RuntimeError(f"{tier}/{n}: replay failed rc={rc}; {rp}")
  dt=time.monotonic()-started
  return dict(module=n,sha256=rec['sha256'],compile='passed',replay=replay_kind or 'not requested',audits=len(hits),seconds=round(dt,2),
    artifacts={f.name:hashfile(f) for f in dest.glob(n+'.*') if f.is_file()})
 done={};pending=set(records);running={}
 result_file=out/(tier+'-results.ndjson')
 if tier=='graph' and a.extend_from:
  prev=a.extend_from.resolve()
  prevm=json.loads(a.previous_manifest.read_text())
  previnputs=json.loads((prev/'CHECKPOINT-INPUTS.json').read_text())
  assert previnputs['lean_version']==inputs['lean_version'] and previnputs['mathlib_pin']==inputs['mathlib_pin']
  same_upstream=previnputs['upstream_inputs']==inputs['upstream_inputs']
  assert all(prevm[k]==m[k] for k in ['lean_pin','mathlib_pin'])
  old={r['module']:r for r in prevm['records'] if r['tier']=='graph'}
  lines=(prev/'graph-results.ndjson').read_text().splitlines()
  completed={}
  for line in lines:
   r=json.loads(line)
   n=r['module']
   assert n in old and n not in completed and r['sha256']==old[n]['sha256']
   assert r['compile']=='passed' and r['replay']=='stock'
   assert set(old[n]['same_tier_imports'])<=completed.keys()
   completed[n]=r
  old_upstream={r['module'] for r in prevm['records'] if r['tier']=='upstream'}
  requires_upstream={}
  def old_depends_upstream(n):
   if n not in requires_upstream:
    r=old[n]; g=set(r['same_tier_imports']); ext=set(r['imports'])-g
    requires_upstream[n]=bool(ext&old_upstream) or any(x.startswith(('POLY.','TauCeti.')) for x in ext) or any(old_depends_upstream(k) for k in g)
   return requires_upstream[n]
  for n,r in completed.items():
   if not same_upstream and old_depends_upstream(n):continue
   if n not in records or records[n]['sha256']!=r['sha256'] or not set(records[n]['same_tier_imports'])<=done.keys():
    continue
   cp=prev/'graph/logs'/(n+'.compile.log');rp=prev/'graph/logs'/(n+'.replay.log')
   s=cp.read_text();hits=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s)
   assert not re.search(r'(?im)(error:|sorryAx|declaration uses)',s) and len(hits)==r['audits']
   assert not any(set(re.split(r',\s*',h.strip()))-allow for h in hits)
   assert f'replaying {n}' in rp.read_text()
   copied={}
   for f in (prev/'graph').glob(n+'.*'):
    if not f.is_file():continue
    h=hashfile(f)
    if 'artifacts' in r:assert r['artifacts'].get(f.name)==h,f'artifact changed: {f}'
    shutil.copy2(f,dest/f.name);copied[f.name]=h
   assert n+'.olean' in copied
   shutil.copy2(cp,logs/cp.name);shutil.copy2(rp,logs/rp.name)
   done[n]=dict(r,artifacts=copied,staged_from_previous_clean_run=True)
   pending.remove(n)
   with result_file.open('a') as fp:fp.write(json.dumps(done[n])+'\n')
  print(f'STAGED EXTENSION: carried {len(done)} previous clean compiled + replayed unchanged modules; building {len(pending)} remaining',flush=True)

 with cf.ThreadPoolExecutor(max_workers=a.workers) as pool:
  while pending or running:
   ready=sorted([n for n in pending if set(records[n]['same_tier_imports'])<=done.keys()],
       key=lambda n:(n not in m['targets'],n))
   for n in ready[:max(0,a.workers-len(running))]:
    running[pool.submit(run,n)]=n;pending.remove(n)
   if not running:raise RuntimeError(f"{tier}: dependency cycle={pending}")
   finished,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
   for x in finished:
    n=running.pop(x);r=x.result();done[n]=r
    with result_file.open('a') as fp:fp.write(json.dumps(r)+'\n')
    print(f"PASS {tier} {len(done)}/{len(records)} {n} {r['seconds']}s {r['audits']} audits {'replay '+r['replay']}",flush=True)
 print(f"VERIFIED {tier} {len(done)}/{len(records)}; {sum(v['audits'] for v in done.values())} explicit standard-only reports",flush=True)
 return str(dest)
base=env0['LEAN_PATH']
if by_tier['upstream']:
 if a.rebuild_upstream:
  up=verify_tier('upstream',base,'module-aware' if a.upstream_replay else '')
  base=up+os.pathsep+base
 else:print('UPSTREAM: reuse pinned compiled QWM06, no upstream rebuild or replay in this invocation',flush=True)
else:print('UPSTREAM: Mathlib/Lean only; no imported QWM06 or POLY/TauCeti source closure',flush=True)
verify_tier('graph',base,'stock')
print('REPRODUCTION COMPLETE',flush=True)
