#!/usr/bin/env bash
# Exact dependency closure of the structural research paper, Mathlib only.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mode="${1:-full}"
export QW_JOBS="${QW_JOBS:-1}"
if [[ "$mode" == local ]]; then
  : "${LEAN_PATH:?Set LEAN_PATH to pinned Mathlib and companion objects ONLY}"
  : "${2:?Provide a nonexistent output dir}"
  python3 "$ROOT/verify.py" --out "$2" --workers "$QW_JOBS"
elif [[ "$mode" == full ]]; then
  cache="${QW_CACHE:-$ROOT/.cache}"; mkdir -p "$cache"; cache="$(realpath "$cache")"
  cd "$cache"; bash "$ROOT/bootstrap.sh"
  export PATH="$cache/LeanCycleToolchain/lean-4.36.0-linux/bin:$PATH"
  cd CycleMathlib
  [[ "$(git rev-parse HEAD)" == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842" ]]
  work="$(mktemp -d "$cache/structural-cayley.XXXXXX")"
  echo "Clean work directory: $work"
  export STRUCTURAL_ROOT="$ROOT"
  mapfile -t imports < <(python3 - <<'PY'
import json,os
from pathlib import Path
m=json.loads((Path(os.environ['STRUCTURAL_ROOT'])/'MANIFEST.json').read_text())
print('\n'.join(sorted(x for x in m['external_direct_imports']['graph'] if x.startswith('Mathlib'))))
PY
  )
  lake exe cache get "${imports[@]}"
  export LEAN_PATH="$cache/CycleMathlib/.lake/build/lib/lean:$(find "$cache/CycleMathlib/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
  python3 "$ROOT/verify.py" --out "$work/clean" --workers "$QW_JOBS" | tee "$work/verify.log"
  echo "Verification log: $work/verify.log"
else
  echo "Usage: $0 full OR $0 local NEW_OUTPUT_DIR" >&2; exit 2
fi
