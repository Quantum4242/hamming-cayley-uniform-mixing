import itertools as it
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.collections import LineCollection
from matplotlib.colors import ListedColormap, BoundaryNorm
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
from matplotlib.font_manager import FontProperties
from matplotlib.lines import Line2D

from figure_font import sc_font
FONT=sc_font()
zhfont=FontProperties(fname=FONT)
teal='#197a86';blue='#3e6aa7';orange='#ce6c40';ink='#23405a';grey='#b5bec5'
colors=['#20878d','#e39a36','#6b78b5','#be6d8b']
plt.rcParams.update({'font.size':9,'font.family':'DejaVu Sans','mathtext.fontset':'stix','pdf.fonttype':42,'axes.titleweight':'medium','axes.titlesize':10,'figure.facecolor':'white'})

def txt(ax,x,y,s,lang,**kw):
    if lang=='zh':kw['fontproperties']=zhfont
    return ax.text(x,y,s,**kw)

def setup(ax):
    ax.set_aspect('equal');ax.axis('off')

def node(ax,pts,col,size=64):
    pts=np.asarray(pts);ax.scatter(pts[:,0],pts[:,1],s=size,c=col,edgecolors='white',linewidths=.7,zorder=4)

def structural(lang):
    L=lambda z,e:z if lang=='zh' else e
    fig,axs=plt.subplots(1,3,figsize=(8.1,3.15),gridspec_kw={'width_ratios':[1.2,.95,1.35]},layout='constrained')
    ax=axs[0];setup(ax)
    pts={x:(1.0*(x&1)+.43*((x>>2)&1),1.0*((x>>1)&1)+.43*((x>>2)&1)) for x in range(8)}
    E={(x,x^(1<<i)) for x in range(8) for i in range(3) if x<x^(1<<i)}
    assert len(E)==12
    for x,y in sorted(E): ax.plot(*zip(pts[x],pts[y]),color='#8e9da8',lw=1.5,zorder=1)
    cs=[colors[min(x,x^7)] for x in range(8)]
    node(ax,[pts[x] for x in range(8)],cs,86)
    for x,(u,v) in pts.items():
        ax.text(u+(-.07 if x&1==0 else .07),v+(-.08 if x&2==0 else .08),format(x,'03b'),ha='right' if x&1==0 else 'left',va='top' if x&2==0 else 'bottom',fontsize=7,color=ink)
    ax.set_xlim(-.38,1.78);ax.set_ylim(-.44,1.90)
    txt(ax,.72,1.81,'(a) '+L('立方体','Cube')+' $H(3,2)$',lang,ha='center',va='bottom',color=ink)
    txt(ax,.72,-.37,L('同色 = 同一陪集','Colors = same coset'),lang,ha='center',va='top',fontsize=8)
    ax=axs[1];setup(ax)
    P=[(.5,1.42),(-.22,.1),(1.22,.1),(.5,.55)]
    CE={tuple(sorted((min(x,x^7),min(y,y^7)))) for x,y in E}
    assert CE==set(it.combinations(range(4),2))
    for i,j in sorted(CE):ax.plot(*zip(P[i],P[j]),color='#8e9da8',lw=1.5)
    node(ax,P,colors,105)
    for i,(x,y) in enumerate(P):
        ax.text(x,y+(.12 if i==0 else -.12),format(i,'03b')+'/'+format(i^7,'03b'),ha='center',va='bottom' if i==0 else 'top',fontsize=7,color=ink)
    ax.set_xlim(-.51,1.51);ax.set_ylim(-.44,1.90)
    txt(ax,.5,1.81,'(b) '+L('商图','Quotient')+' $K_4$',lang,ha='center',va='bottom',color=ink)
    txt(ax,.5,-.37,L('4 个陪集，6 条边','4 cosets, 6 edges'),lang,ha='center',va='top',fontsize=8)
    ax=axs[2];setup(ax)
    points=list(it.product(range(4),repeat=2));dirs=[((1,0),teal),((0,1),blue),((1,1),orange)]
    edges=set()
    # A torus cut open to its fundamental square. Short colored dashed
    # stubs at both ends encode every edge crossing the periodic boundary.
    for (dx,dy),col in dirs:
        for x,y in points:
            a=(x,y);b=((x+dx)%4,(y+dy)%4)
            edges.add(tuple(sorted((a,b))))
            if (x+dx>3 or y+dy>3):
                v=np.array([dx,dy],float)*.33
                ax.plot(*zip(a,np.array(a)+v),color=col,lw=1.3,ls='--',zorder=1)
                ax.plot(*zip(b,np.array(b)-v),color=col,lw=1.3,ls='--',zorder=1)
            else:ax.plot(*zip(a,b),color=col,lw=1.6,alpha=.85,zorder=2)
    assert len(edges)==48 and all(sum(v in e for e in edges)==6 for v in points)
    node(ax,points,[ink]*16,44)
    for n in range(4):
        ax.text(n,-.47,str(n),ha='center',va='top',fontsize=7,color=ink)
        ax.text(-.49,n,str(n),ha='right',va='center',fontsize=7,color=ink)
    ax.set_xlim(-.75,3.48);ax.set_ylim(-.83,3.75)
    txt(ax,1.5,3.62,'(c) '+L('相关方向','Dependent directions')+r' $\mathbb{Z}_4^2$',lang,ha='center',va='bottom',color=ink)
    hs=[Line2D([0],[0],color=c,lw=2,label=x) for x,c in [(r'$e_1$',teal),(r'$e_2$',blue),(r'$e_1+e_2$',orange)]]
    ax.legend(handles=hs,loc='lower center',bbox_to_anchor=(.5,-.12),ncol=3,frameon=False,handlelength=1.2,fontsize=8)
    fig.savefig('structure'+('-zh' if lang=='zh' else '')+'.pdf',bbox_inches='tight',pad_inches=.09);plt.close(fig)

def gen_switch():
    C={1:[2,6],2:[1,4],3:[4,5],4:[0,2],6:[1,2],7:[0,1,2]}
    bits=lambda x:np.array([(x>>i)&1 for i in range(3)])
    S=[]
    for p,U in C.items():
        for u in U:
            z=(bits(p)+2*bits(u))%4;S.extend([tuple(z),tuple((-z)%4)])
    assert len(set(S))==26
    # group coordinates by low parity, then high bit
    G=[tuple(bits(p)+2*bits(h)) for p in range(8) for h in range(8)]
    def M(I):
        S4=set(S);I2={tuple(2*bits(p)) for p in I};m=np.zeros((64,64),dtype=int)
        for z,x in enumerate(G):
            for j,y in enumerate(G):
                t=tuple((np.array(y)-x)%4)
                m[z,j]=1 if t in S4 else 2 if t in I2 else 0
        assert np.all(m==m.T) and not np.any(np.diag(m))
        assert np.all(np.count_nonzero(m,axis=1)==26+len(I))
        return m
    m0,m1=M([]),M([1,6])
    assert np.count_nonzero(m1-m0)==128
    return m0,m1

def switch(lang):
    m0,m1=gen_switch();fig,axs=plt.subplots(2,2,figsize=(6.8,5.7),gridspec_kw={'height_ratios':[.80,1]},layout='constrained')
    L=lambda z,e:z if lang=='zh' else e
    cmap=ListedColormap(['#f6f7f9',teal,orange])
    for i,m in enumerate((m0,m1)):
        ax=axs[0,i];ax.set_aspect('equal')
        # Each of the 64 group elements has a dot, placed by low/high word.
        # Fill is its exact incidence to the origin, not a simulated graph.
        xx,yy=np.meshgrid(np.arange(8),np.arange(8))
        vals=m[0].reshape(8,8)
        cols=np.array(['#f2f5f6',teal,orange])[vals.flatten()]
        ax.scatter(xx.flatten(),yy.flatten(),c=cols,s=46,edgecolors='#60778a',linewidths=.35)
        ax.scatter(0,0,c=ink,s=68,edgecolors='white',linewidths=.8)
        ax.set_xlim(-.6,7.6);ax.set_ylim(7.6,-.6)
        ax.set_xticks(range(8),[f'{k:03b}' for k in range(8)],fontsize=6)
        ax.set_yticks(range(8),[f'{k:03b}' for k in range(8)],fontsize=6)
        ax.set_xlabel(L('高位词','High word'),fontproperties=zhfont if lang=='zh' else None,fontsize=8)
        ax.set_ylabel(L('低位词','Low word'),fontproperties=zhfont if lang=='zh' else None,fontsize=8)
        ax.tick_params(length=0)
        for sp in ax.spines.values():sp.set_visible(False)
        ax.set_title(L(f'起点邻域：{26+2*i} 个邻居',f'Origin neighborhood: {26+2*i} neighbors'),fontproperties=zhfont if lang=='zh' else None,fontsize=9,color=ink)
        ax=axs[1,i]
        ax.imshow(m,cmap=cmap,norm=BoundaryNorm([-.5,.5,1.5,2.5],3),interpolation='nearest')
        for v in range(8,64,8):ax.axvline(v-.5,color='white',lw=.6);ax.axhline(v-.5,color='white',lw=.6)
        ax.set_xticks(np.arange(8)*8+3.5,[f'{k:03b}' for k in range(8)],rotation=45,fontsize=6)
        ax.set_yticks(np.arange(8)*8+3.5,[f'{k:03b}' for k in range(8)],fontsize=6)
        ax.tick_params(length=0)
        for sp in ax.spines.values():sp.set_visible(False)
        ax.set_title(L('完整邻接矩阵','Full adjacency'),fontproperties=zhfont if lang=='zh' else None,fontsize=9,color=ink)
    hs=[Line2D([0],[0],marker='o',linestyle='',markerfacecolor=c,markeredgecolor='#60778a',label=l) for c,l in [(ink,L('起点','Origin')),(teal,L('四阶连接','Order-four edge')),(orange,L('二阶连接','Involution edge')),('#f2f5f6',L('非邻居','Non-neighbor'))]]
    axs[1,0].legend(handles=hs,loc='upper center',bbox_to_anchor=(1.04,-.21),ncol=4,frameon=False,prop=zhfont if lang=='zh' else None,fontsize=7,handlelength=.8)
    fig.savefig('switch-structure'+('-zh' if lang=='zh' else '')+'.pdf',bbox_inches='tight',pad_inches=.09);plt.close(fig)

def flow(lang):
    """A compact Q2 decision diagram, with exact formula inputs and outputs.
    Use orthogonal connectors, aligned rectangular nodes, and one accent color."""
    from matplotlib.patches import Rectangle
    fig,ax=plt.subplots(figsize=(6.8,4.35));ax.set_xlim(0,12);ax.set_ylim(0,7.0);ax.axis('off')
    L=lambda z,e:z if lang=='zh' else e
    line='#30404a'; shade='#f0f4f5'; emphasis='#e5f0f2'
    def box(x,y,w,h,label,fc='white',fs=10):
        ax.add_patch(Rectangle((x,y),w,h,linewidth=.95,edgecolor=line,facecolor=fc,zorder=2))
        txt(ax,x+w/2,y+h/2,label,lang,ha='center',va='center',
            fontsize=fs,color='#172832',zorder=3)
    def seg(x1,y1,x2,y2):
        ax.plot([x1,x2],[y1,y2],color=line,lw=.95,solid_capstyle='butt')
    def arrow(x,y1,y2):
        ax.add_patch(FancyArrowPatch((x,y1),(x,y2),arrowstyle='-|>',mutation_scale=9,
                                    linewidth=.95,color=line,shrinkA=0,shrinkB=0))
    def mark(x,y,t):
        txt(ax,x,y,t,lang,fontsize=8.8,ha='center',va='center',color=line)
    # Vertically aligned shared input.
    box(2.8,6.25,6.4,.58,L('有限阿贝尔群 $G$、连接集 $S$','Abelian group $G$, connections $S$'),shade,10)
    box(2.8,5.17,6.4,.68,L(r'关系码 $K=\ker\pi$ → 双时刻核 $B_K$',r'Relation code $K=\ker\pi$ → kernel $B_K$'),shade,10)
    arrow(6,6.25,5.85)
    box(4.21,4.25,3.58,.55,L('整数谱？','Integral spectrum?'),shade,10)
    arrow(6,5.17,4.80)
    # Both branches use straight right-angle connectors and aligned tops.
    seg(6,4.25,6,3.94);seg(3.0,3.94,9.0,3.94)
    arrow(3,3.94,3.57);arrow(9,3.94,3.57)
    mark(2.55,4.06,L('是','Yes'));mark(9.45,4.06,L('否','No'))
    box(.12,2.73,5.76,.84,L(r'实多项式 $B_K(X,Y),\ F_K(X)=B_K(X,X)$'+'\n'+r'$X=\cos t$（指数四可用 $\cos 2t$）',
                               r'Polynomial $B_K(X,Y)$, $F_K(X)$'+'\n'+r'$X=\cos t$ (exponent four: $\cos 2t$)'),emphasis,9.7)
    box(6.12,2.73,5.76,.84,L(r'一般 Laurent 相位环面 $\mathbb{T}^r$'+'\n'+r'实际轨道 $z(t)$',r'General Laurent phase torus $\mathbb{T}^r$'+'\n'+r'Physical orbit $z(t)$'),shade,9.7)
    seg(3,2.73,3,2.42);seg(1.51,2.42,4.49,2.42)
    arrow(1.51,2.42,2.05);arrow(4.49,2.42,2.05)
    box(.12,.69,2.78,1.36,L('瞬时混合\n$F_K(X)=0$\n区间实根', 'Instantaneous\n$F_K(X)=0$\nReal root'),emphasis,9.4)
    box(3.10,.69,2.78,1.36,L('随机时间混合\n区间凸矩\n有限概率律','Random time\nConvex moments\nFinite law'),emphasis,9.4)
    arrow(9,2.73,2.05)
    box(6.12,.69,5.76,1.36,L('近似：环面零点 / 凸包\n精确：复用 QWM-06 算术与凸判定','Approx.: torus zero / convex hull\nExact: reuse QWM-06'),shade,9.7)
    txt(ax,3,.25,L('精确与任意精度近似分别等价','Exact and approximate coincide by mode'),lang,ha='center',va='center',fontsize=8.4,color=line)
    fig.savefig('criterion-flow'+('-zh' if lang=='zh' else '')+'.pdf',bbox_inches='tight',pad_inches=.07)
    plt.close(fig)

if __name__=='__main__':
    for lang in ('en','zh'):
        # CFF Noto SC outlines avoid invalid CID/TrueType embedding.
        # Type 3 keeps the glyphs as vector drawing paths.
        plt.rcParams['pdf.fonttype'] = 3 if lang == 'zh' else 42
        structural(lang);switch(lang);flow(lang)
    print('Verified switch adjacency: 64 vertices, degree 26 / 28, 128 directed matrix entries added.')
