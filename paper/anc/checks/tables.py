"""Compare the typeset source data with inputs used for verification."""
import re
from pathlib import Path
from itertools import product
import verify as v
import csv
if not __debug__: raise RuntimeError('Run without -O')
p=Path(__file__).resolve().parent
t=(p.parent.parent/'Cubic_Chair.tex').read_text(encoding='utf-8').replace('{}','')
def split(a,b):
    return t.split(a,1)[1].split(b,1)[0]
def coord(s):
    return tuple(1 if x=='+' else -1 for x in s)
data=split(r'\topic{Panel data}', r'\bottomrule')
rows=[x.split('&') for x in data.splitlines() if x.startswith(r'\code')]
assert len(rows)==7
for row,vertex in zip(rows,v.V):
    assert len(row)==7 and coord(row[0][6:-1])==vertex
    for a,n in zip(row[1:],v.axes):
        a=a.removesuffix('\\\\')
        if (vertex,n) in v.PANEL:
            h,b=v.PANEL[vertex,n]
            assert a=='\\code{'+str(h)+''.join('0+-'[x] for x in b)+'}',(a,vertex,n)
        else:assert a=='$\\cdot$'
subs=split(r'\topic{Substitution}',r'\bottomrule')
H=re.findall(r'(?:\\code\{([-+]{3})\}|\$0\$)&\$\(([-,\d]+)\)\$',subs)
assert len(H)==8 and set((tuple(map(int,r.split(','))),coord(d) if d else v.Z)for d,r in H)==set(v.kids)
blocks=split(r'\label{nodes}',r'\bottomrule')
labels=re.findall(r'&(\d{3})',blocks.split("Mode")[0])
modes=blocks.split("Mode&")[1].split(chr(92))[0].replace("$","").split("&")
forms=re.search(r'\$w_b\$&(.+?)\\\\',blocks).group(1).split('&')
assert len(forms)==len(modes)==len(labels)==11 and dict(zip(labels,modes))==v.table
assert {k:tuple(map(int,re.findall(r'-?\d',f.replace('\\bar','-')))) for k,f in zip(labels,forms) if f!='$*$'}==v.special
edits=split(r'\label{ball}',r'\bottomrule')
m=[tuple(map(int,x.split(',')))for x in re.findall(r'\(([-\d]+,[-\d]+,[-\d]+)\)',edits)]
assert len(m)==16
with (p/'cells56.csv').open() as f:
    rows=csv.reader(f)
    next(rows)
    X={tuple(map(int,s)) for s in rows}
assert ({x for x in product(range(4), repeat=3) if min(x)<2}-set(m[:8]))|set(m[8:])==X
print('Paper inputs agree with 24 panels, 8 children, 11 block representatives and 16 edits.')

# Read the additional material from the same TeX file as the main theorem.
import chair as c
from itertools import combinations
assert c.P == v.panels and set(c.K) == set(v.kids)
tree = split(r'The following spanning trees',r'The binary rule holds inside')
edges = {tuple(sorted(e)) for g,h in combinations(c.K,2) for e in c.pair(g,h)}
given = [tuple(map(int,e)) for e in re.findall(r'\((\d+),(\d+)\)', tree)]
assert len(given)==22 and set(given) <= edges
for start,goal in [(3,c.M),(1,set(range(1,25))-c.M)]:
    found = {start}
    for step in range(24):
        for i,j in given:
            if i in found or j in found:
                found.update((i,j))
    assert found==goal
words = split(r'\topic{Nine outward junctions}', r'\bottomrule')
assert re.findall(r'\\code\{(\d{8})\}',words)==[
    '01101001','10010110','22222222','01100110','10011001',
    '10220122','22012210','02121202','21202021']
cols = split(r'\topic{Panel data for the comparison}',r'\bottomrule')
triples = re.findall(r'(\d+)&([BWG])&\\code\{([-+0]{3})\}',cols)
assert sorted(int(i) for i,a,b in triples)==list(range(1,25))
for index,color,arrow in triples:
    n = int(index)-1
    assert color==c.colors[n] and tuple('0+'.find(z) for z in arrow)==c.arrows[n]
proj = split(r'\topic{Why the example starts at eleven}',r'\bottomrule')
for label,m in [('j',1),('x',1),('y',2),('x+y',3),('x+y+z',7)]:
    row,=[a for a in proj.splitlines() if a.startswith('$'+label+'$&')]
    assert list(map(int,row.split('\\')[0].split('&')[1:]))==[i*m%11 for i in range(11)]
print('Both spanning trees, nine junction words, 24 color/arrow entries and q=11 projections agree.')
