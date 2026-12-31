"""Reproducible, data-bearing figures for the involution-switch theorem.

The paired probability diagram represents the *same* vertex at two clocks,
not two independently sorted distributions. Counts come from the integer
spectrum; numerical Fourier rendering identifies the known exact levels.
The analytic proof and kernel certificate are separate.
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.colors import to_rgba
from math import comb
from collections import Counter
import sys
from matplotlib import font_manager
from switch_family import S0, vec, levels, G

plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9,
    "mathtext.fontset": "stix", "axes.spines.top": False,
    "axes.spines.right": False, "axes.linewidth": .85,
    "xtick.major.width": .8, "ytick.major.width": .8,
    "pdf.fonttype": 42, "figure.dpi": 180,
})
ZH = "--zh" in sys.argv
suffix = "-zh" if ZH else ""
if ZH:
    # Draw CFF Noto SC as portable vector glyph paths.
    plt.rcParams["pdf.fonttype"] = 3
    from figure_font import sc_font
    font_file = sc_font()
    sc_font("Bold")
    font_manager.fontManager.addfont(font_file)
    plt.rcParams["font.family"] = font_manager.FontProperties(fname=font_file).get_name()
def tr(en, zh):
    return zh if ZH else en
ink = "#263444"
colors = {"IUM + UAM": "#087b6d", "UAM only": "#426f9d", "Impossible": "#b65d45"}
markers = {"IUM + UAM": "o", "UAM only": "s", "Impossible": "D"}
# Panel A: finite parameter-space classification. Panel B: the actual
# nonnegative observable that forces every successful sampling law to T.
fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.35, 2.95),
                             gridspec_kw={"width_ratios": [1, 1.32]},
                             layout="constrained")
for m in range(3):
    for h in range(3):
        kind = ("IUM + UAM" if (m,h) in ((2,0),(0,2))
                else "UAM only" if (m+h)%2 else "Impossible")
        col = colors[kind]
        ax.scatter(m,h,s=820,marker=markers[kind],facecolor=to_rgba(col,.14),
                   edgecolor=col,linewidth=1.7,zorder=3)
        ax.text(m,h,str(8*comb(2,m)*comb(2,h)),ha="center",va="center",
                fontsize=11,color=ink,fontweight="bold",zorder=4)
ax.set(xlim=(-.55,2.55),ylim=(-.55,2.55),xticks=[0,1,2],yticks=[0,1,2],
       xlabel=r"$m=|I\cap\{1,6\}|$",ylabel=r"$h=|I\cap\{3,4\}|$")
ax.set_aspect("equal"); ax.grid(color="#dce2e7",lw=.65,zorder=0)
ax.tick_params(length=0); ax.spines[["left","bottom"]].set_color("#b8c2cb")
ax.set_title(tr("(a) Connection counts","(a) 连接数量分类"),loc="left",fontsize=10,fontweight="bold")
handles=[Line2D([0],[0],marker=markers[k],color="none",markerfacecolor=to_rgba(colors[k],.14),
                markeredgecolor=colors[k],markersize=7.5,label=tr(k,{"IUM + UAM":"瞬时及随机均匀混合","UAM only":"仅随机均匀混合","Impossible":"不可行"}[k])) for k in colors]
fig.legend(handles=handles,loc="outside lower center",ncol=3,frameon=False,handletextpad=.45,fontsize=8)
tt=np.linspace(0,.5,801)
R=(16+15*np.cos(8*np.pi*tt)+np.cos(24*np.pi*tt))/32
bx.plot(tt,R,color="#255e8b",lw=2.1,zorder=3)
bx.fill_between(tt,R,0,color="#255e8b",alpha=.08,zorder=1)
for t in (1/8,3/8):
    bx.axvline(t,color=colors["IUM + UAM"],ls=(0,(3,3)),lw=1.0,alpha=.8)
    bx.scatter([t],[0],s=29,color=colors["IUM + UAM"],zorder=4)
bx.axhline(0,color="#b8c2cb",lw=.8,zorder=0)
bx.set(xlim=(0,.5),ylim=(-.045,1.05),xlabel=tr(r"Observation time $t/\pi$",r"观测时刻 $t/\pi$"),
       ylabel=tr(r"Normalized $C_{(0,2,2)}(t)$",r"归一化自相关 $C_{(0,2,2)}(t)$"),xticks=[0,.125,.25,.375,.5],
       xticklabels=["0","1/8","1/4","3/8","1/2"],yticks=[0,.25,.5,.75,1])
bx.set_title(tr("(b) Clock-locking observable","(b) 时刻约束观测量"),loc="left",fontsize=10,fontweight="bold")

fig.savefig("switch-classification"+suffix+".pdf",bbox_inches="tight",pad_inches=.06)
fig.savefig("switch-classification"+suffix+".png",dpi=230,bbox_inches="tight",pad_inches=.06)
plt.close(fig)

# Paired vertex probabilities: each point is (64 p_{t1}(g),64 p_{t2}(g)).
# Group repeated points, not separate distributions. x+y=2 is exactly
# the equality required for a 1/2–1/2 mixture to be uniform at that vertex.
A=np.array(G)
F=np.exp(2j*np.pi*(A@A.T)/4)/64
def paired_probs(I):
    L=levels(S0+[vec(0,r) for r in I])
    eig=np.array([L[a] for a in G])
    p=[64*np.abs(F@np.exp(1j*t*eig))**2 for t in (np.pi/8,3*np.pi/8)]
    return Counter(map(tuple,np.round(np.stack(p,axis=1),8)))

fig,axes=plt.subplots(1,3,figsize=(7.35,2.92),sharex=True,sharey=True,layout="constrained")
configs=[([],26,tr("No uniform mixing","不可均匀混合"),"Impossible"),
         ([4],27,tr("Random-time only","仅随机时间混合"),"UAM only"),
         ([3,4],28,tr("Instantaneous mixing","瞬时均匀混合"),"IUM + UAM")]
for i,(ax,(I,d,subtitle,kind)) in enumerate(zip(axes,configs)):
    col=colors[kind]; pts=paired_probs(I)
    assert sum(pts.values())==64
    ax.plot([-.04,2.04],[2.04,-.04],ls=(0,(5,3)),color="#087b6d",lw=1.05,zorder=1)
    ax.plot([-.04,2.04],[-.04,2.04],ls=":",color="#a7adb4",lw=.95,zorder=0)
    ax.axvline(1,lw=.6,color="#d6dce1",zorder=0)
    ax.axhline(1,lw=.6,color="#d6dce1",zorder=0)
    for (x,y),count in sorted(pts.items()):
        ax.scatter(x,y,s=25+3.5*count,facecolor=to_rgba(col,.80),
                   edgecolor="white",linewidth=1,zorder=3)
        # Counts put next to the points rather than mapping area alone.
        offset=(6,-8) if y>1.5 else (7,7)
        if x>1.55: offset=(-8,8 if y<1.5 else -12)
        ax.annotate(str(count),(x,y),xytext=offset,textcoords="offset points",
                    fontsize=8.8,color=ink,ha="right" if x>1.55 else "left")
    ax.set(xlim=(-.13,2.13),ylim=(-.13,2.13),xticks=[0,1,2],yticks=[0,1,2],
           xlabel=r"$64\,p_{\pi/8}(g)$")
    ax.set_aspect("equal")
    ax.set_title(tr(f"({'abc'[i]}) Degree {d}\n{subtitle}", f"({'abc'[i]}) {d}度图\n{subtitle}"),loc="left",
                 fontsize=10,fontweight="semibold",color=ink)
    ax.tick_params(length=3)
axes[0].set_ylabel(r"$64\,p_{3\pi/8}(g)$")
# Put the geometric meaning in one shared bottom legend.
handles=[
    Line2D([0],[0],color="#087b6d",lw=1.1,ls=(0,(5,3)),label=tr(r"Uniform equal mixture: $x+y=2$",r"等概率混合均匀：$x+y=2$")),
    Line2D([0],[0],color="#a7adb4",lw=.95,ls=":",label=tr(r"Identical probabilities: $x=y$",r"两时刻概率相同：$x=y$")),
]
fig.legend(handles=handles,loc="outside lower center",ncol=2,frameon=False,
           fontsize=8.2,handlelength=2.8,columnspacing=1.4)
fig.savefig("switch-probabilities"+suffix+".pdf",bbox_inches="tight",pad_inches=.06)
fig.savefig("switch-probabilities"+suffix+".png",dpi=230,bbox_inches="tight",pad_inches=.06)
plt.close(fig)
