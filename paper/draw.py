"""Generate vector figures. Cubies are sorted back to front."""
from pathlib import Path
import sys,csv,math
from itertools import product
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'anc/checks'))
from verify import PANEL, V, add, sub, mul, act, kids, B, dot
out=here/'figures'
out.mkdir(exist_ok=True)
def save(name,l):
    (out/(name+'.tex')).write_text('\n'.join(l+['\\end{tikzpicture}'])+'\n')
def draw(S,name,color):
    a,b=map(math.radians,(36,29))
    u=(-math.sin(a),math.cos(a),0)
    v=(-math.cos(a)*math.sin(b),-math.sin(a)*math.sin(b),math.cos(b))
    w=(math.cos(a)*math.cos(b),math.sin(a)*math.cos(b),math.sin(b))
    def proj(p):return (dot(u,p),dot(v,p))
    e=[(1,0,0),(0,1,0),(0,0,1)]
    l=[r'\begin{tikzpicture}[line width=.5pt,line join=round]']
    for p in sorted(S,key=lambda p:dot(w,p)):
        for j,n in enumerate(e):
            q=add(p,n)
            if q in S:continue
            pts=[q,add(q,e[j-2]),add(add(q,e[j-2]),e[j-1]),add(q,e[j-1])]
            fill=color(p,n)+['!82!black','!64!black','!92!white'][j]
            poly='--'.join('(%0.5f,%0.5f)'%proj(t) for t in pts)
            l.append(r'\path[draw=white,fill='+fill+'] '+poly+'--cycle;')
    save(name,l)
home={tuple((i-1)//2 for i in x) for x in V}
def at(p,n):
    v=tuple(2*i+1 for i in p)
    return 'ocean' if PANEL[v,n][0]==2 else 'chalk'
draw(home,'chair',at)
K={}
for R,c in kids:
    for v in V:
        k=add(c,tuple((i-1)//2 for i in act(R,v)))
        K[k]='clay' if c==(0,0,0) else ('mist' if sum(c) in (-3,1) else 'sea')
draw(set(K),'doubled',lambda p,n:K[p])
Q={tuple(map(int,x)) for x in list(csv.reader((here/'anc/checks/cells56.csv').open()))[1:]}
bare={x for x in product(range(4),repeat=3) if min(x)<2}
draw(Q,'small',lambda p,n:'clay' if p not in bare else 'sea')
l=[r'\begin{tikzpicture}[x=.305cm,y=.305cm,font=\footnotesize]']
for z in range(-1,5):
    k=7.2*(z+1)
    l.append(r'\draw[step=.305cm,draw=gray!36,line width=.22pt,shift={(%g,0)}] (0,0) grid (6,6);'%k)
    for i,j in product(range(6),repeat=2):
        p=(i-1,j-1,z)
        if p in Q:
            l.append(r'\fill[%s] (%g,%s) rectangle ++(.95,.95);'%('clay' if p not in bare else 'ocean',k+i+.025,j+.025))
        elif p in bare:
            l.append(r'\draw[clay,line width=.7pt] (%g,%g)--++(.6,.6) ++(-.6,0)--++(.6,-.6);'%(k+i+.2,j+.2))
    l.append(r'\node at (%g,-.86) {$z=%d$};'%(k+3,z))
save('slices',l)
# Three exact cross-sections of one central D-cell, compressed into rectangles.
# x and y run from -33 to +33. Test the defining congruence with v=0.
def occupied(x):
    b,u=zip(*(divmod(i+33,11) for i in x))
    m,w=B[b]
    return (0 if m=='O' else 5 if m=='F' else u[m] if b[m]>=3 else 10-u[m])==0
for z in (0,12,29):
    runs={}
    for j in range(66):
        i=0
        while i<66:
            t=occupied((i-33,j-33,z))
            h=i+1
            while h<66 and occupied((h-33,j-33,z))==t:h+=1
            if t:
                rects=runs.setdefault((i,h),[])
                if rects and rects[-1][1]==j:rects[-1][1]+=1
                else:rects.append([j,j+1])
            i=h
    l=[r'\begin{tikzpicture}[x=.062cm,y=.062cm]',r'\fill[mist!17!white] (0,0) rectangle (66,66);']
    for (i,h),rects in runs.items():
        for j,k in rects:l.append(r'\fill[ocean] (%d,%d) rectangle (%d,%d);'%(i,j,h,k))
    l+=[r'\draw[step=.682cm,draw=black!28,line width=.18pt] (0,0) grid (66,66);',r'\draw[black!50,line width=.3pt] (0,0) rectangle (66,66);']
    save('section%d'%z,l)

# Central cell, z=25/2. Use the congruence to find the unique owner
# and check each selected section against all eleven translated regions.
from verify import in_region
a=(1,2,4)
sections = [[] for j in range(11)]
for b0,b1 in product(range(6),repeat=2):
    mode,w=B[b0,b1,4]
    # 12+33 = 45, in block 4 at local height 1.
    def owner(i,j):
        x=(11*b0+i-33,11*b1+j-33,12)
        matches=[t for t in range(11) if in_region(sub(x,mul(66*t,a)))]
        t,=matches
        return t
    values={(i,j):owner(i,j) for i,j in product(range(11),repeat=2)}
    X,Y=11*b0,11*b1
    if mode==0:
        for i in range(11):
            assert all(values[i,j]==values[i,0] for j in range(11))
            sections[values[i,0]].append((X+i,Y,1,11))
    elif mode==1:
        for j in range(11):
            assert all(values[i,j]==values[0,j] for i in range(11))
            sections[values[0,j]].append((X,Y+j,11,1))
    else:
        assert len(set(values.values()))==1
        sections[values[0,0]].append((X,Y,11,11))
l=[r'\begin{tikzpicture}[x=.038cm,y=.038cm]']
palette=['006B70','D4692C','9AADC9','733A66','E6BD64','558A5A',
         '7CC9C3','AD4C55','8A6B3F','485D8C','CBBAAE']
for j,color in enumerate(palette):
    l.append(r'\definecolor{net%d}{HTML}{%s}'%(j,color))
for i,n in enumerate((1,2,5,11)):
    x=94*i
    l.append(r'\fill[chalk!52!white] (%d,0) rectangle ++(66,66);'%x)
    for j in range(n):
        l.append(r'\path[fill=net%d,draw=net%d,line width=0.08pt] '%(j,j)
                 +' '.join('(%d,%d) rectangle ++(%d,%d)'%(x+u,v,h,k)
                           for u,v,h,k in sections[j])+';')
    l.append(r'\draw[ink!60,thin] (%d,0) rectangle ++(66,66);'%x)
save('networks',l)
