"""Forced grid registration by marked squares, assuming no arrows in any direction."""
from chair import *
B=[g for g in contacts() if agrees(base,g)]
Vlist=[geo(g)[0] for g in B]
cover={x:{i for i,v in enumerate(Vlist) if x in v} for x in ring}
bad=[{j for j,h in enumerate(B) if not agrees(g,h)} for g in B]
def feasible(left,avail):
 if not left:return True
 x=min(left,key=lambda x:len(cover[x]&avail))
 return any(feasible(left-Vlist[i],avail-bad[i]) for i in cover[x]&avail)
D={opposite(i) for i in M}
for stage in range(3):
 forced=[{add(act(r,x),mul(2,c)) for x in D}|v for (r,c),v in zip(B,Vlist)]
 holes=set();checks=0;yes=0
 for q in sorted(ring-D):
  for e in axes[::2]:
   H={q,add(q,mul(2,e)),sub(q,mul(2,e))}
   if H&(root|D):continue
   avail={i for i,f in enumerate(forced) if not f&H and Vlist[i]&D}
   works=feasible(D,avail)
   checks+=1
   if works:holes.add(q);yes+=1
   print(q,e,len(avail),works)
 print(len(D),checks,yes,len(holes),sorted(holes))
 D=ring-holes
 if not holes:break
assert D==ring

# Rebuild the original binary theorem's finite inputs and the
# contact closure used for both geometric realizations.
assert len(B)==572 and len(ring)==22 and stage==1
assert {r for r in G if geo((r,O))[0]==root and
        {f for f,i in geo((r,O))[1].items() if i in M}==
        {f for f,i in faces.items() if i in M}}=={I,J}
assert all(det(r)==1 and act(r,N)==mul(-1,c) for r,c in K[:-1])
shells=list(search(B,ring))
used=set().union(*shells)
survive=[s for s in shells if all(inv(g) in used for g in s)]
U=set().union(*survive)
assert (len(shells),len(used),len(survive),len(U))==(197,53,145,33)
hist=Counter()
for s in survive:
    a={g for g in s if g[1] in [mul(2,e) for e in axes]}
    d={g for g in s if all(abs(t)==1 for t in g[1])}
    holes={g for g in s if add(mul(2,g[1]),act(g[0],N)) in root}
    assert s==a|d
    if not a: assert holes==set(K[:-1])
    hist[len(a),len(d),len(holes)]+=1
assert hist=={(6,1,0):128,(6,2,1):16,(0,8,7):1}
print('Full binary shells',len(shells),'after reversal',len(survive),dict(hist))
target={add(mul(2,x),v) for x in V for v in product((-1,1),repeat=3)}
assert len(target)==56 and root.union(*(geo(g)[0] for g in K))==target
from collections import defaultdict
patch=defaultdict(list)
for g in K:
    for x,i in geo(g)[1].items():patch[x].append(i)
edges=[(i,j) for a in patch.values() if len(a)==2 for i,j in [a]]
assert len(edges)==48
def block(i):
    s={i}
    for _ in range(24):
        for a,b in edges:
            if a in s or b in s:s.update((a,b))
    return s
assert block(3)==M and block(1)==set(range(1,25))-M
for x,i in faces.items():
    y=mul(2,x)
    squares=[a[0] for q,a in patch.items() if len(a)==1 and max(map(abs,sub(q,y)))<=1]
    assert len(squares)==4 and sum(j in M for j in squares)==1+(i in M)
def between(A,B):
    return {relative(g,h) for g,h in product(A,B) if g!=h and pair(g,h)}
S=between(K,K)
def expand(Y):return S.union(*(between(K,children(g)) for g in Y))
C=expand(S)
L=expand(U)
assert len(S)==21 and len(C)==30 and expand(C)==C and C<=L
assert len(L)==32 and expand(L)==L and L<=set(B)
assert all(any(i in M for i,j in pair(base,g)) for g in L)
print('Sibling, ordinary and upper binary closure sizes:',len(S),len(C),len(L))
# Lower bound certificate. The self-pairs induce all four planar reflections.
for i in [1,3]:
    A={r for r,c in B if (i,i) in pair(base,(r,c))}
    assert len(A)==4 and all(act(r,P[i-1][1])==mul(-1,P[i-1][1]) for r in A)
    print('Self-pair matrices on panel',i,sorted(A))
pairs={tuple(sorted((i,j))) for g in B for i,j in pair(base,g)}
assert {i for i,j in pairs if i==j}==set(range(1,25))-{11,19}
assert {(1,11),(2,19),(5,11),(4,19)}<=pairs
# Optional baseline comparison and wildcard counterexample, with reflections.
raw=list(contacts(G))
def flick(g):return all(colors[i-1]+colors[j-1] in ('BW','WB','GG') for i,j in pair(base,g))
assert len(raw)==2388 and sum(flick(g) for g in raw)==611
assert sum(agrees(base,g) for g in raw)==1144
assert all(flick(g) for g in C)
wild={tuple(sorted((i,j))) for r,c in raw if r==I and
    (c[0]+2*c[1]+4*c[2])%7==0 for i,j in pair(base,(r,c))}
print('Modulo-seven contacts',sorted(wild))
assert len(wild)==12 and all(colors[i-1]!=colors[j-1] or colors[i-1]=='G' for i,j in wild)
print('PASS')
