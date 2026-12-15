"""Compare the original TeX, the item-by-item report and both numerical tables.
Checks labels and exact arithmetic. Lean proofs and citation review are separate.
"""
from collections import Counter
from pathlib import Path
import re
from math import isqrt, prod

root = Path(__file__).resolve().parent
raw = (root / 'manuscript.tex').read_text(encoding='utf-8')
tex = re.sub(r'(?<!\\)%[^\n]*', '', raw)
report = (root / 'README.md').read_text(encoding='utf-8')
def check(condition, detail):
    if not condition:
        raise ValueError(detail)

labels = re.findall(r'\\label\{([^}]+)\}', tex)
refs = re.findall(r'\\(?:eq)?ref\{([^}]+)\}', tex)
bib = re.findall(r'\\bibitem\{([^}]+)\}', tex)
cites = [k.strip() for s in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}', tex) for k in s.split(',')]
for keys, used in ((labels, refs), (bib, cites)):
    check(len(keys)==len(set(keys)), 'Duplicate key')
    check(set(used) <= set(keys), 'Unresolved keys '+str(set(used)-set(keys)))
print(f'PASS {len(refs)} internal references, {len(labels)} unique labels, {len(cites)} citation keys in text, {len(bib)} bibliography entries')
items = []
section = item = 0
for line, row in enumerate(tex.splitlines(), 1):
    if row.startswith(r'\section{'):
        section += 1
        item = 0
    hit = re.match(r'\\begin\{(theorem|lemma|corollary|proposition|conjecture|remark)\}',row)
    if hit:
        item += 1
        label = re.search(r'\\label\{([^}]+)\}',row).group(1)
        items.append((line, f'{section}.{item}', label))
listed = [(int(i),j) for i,j in re.findall(r'^\|(\d+)\|(\d+\.\d+) ',report,flags=re.M)]
check([(i,j) for i,j,_ in items]==listed, 'Manuscript lines or item numbers differ from report')
check(len(items)==29 and ('9.1','arith:xu') in [(j,k) for _,j,k in items] and ('11.1','conj:lim') in [(j,k) for _,j,k in items],items)
print(f'PASS {len(items)} numbered statements and their source lines match the report, including the citation 9.1 and conjecture 11.1')
def rows(label):
    tab = tex.split(r'\label{'+label+'}',1)[1].split(r'\midrule',1)[1].split(r'\bottomrule',1)[0]
    for row in tab.split(r'\\'):
        if row.strip():
            yield [field.strip().replace('$','').replace(r'\,','') for field in row.split('&')]
def parameters(q):
    d = q*q-2
    D = d*(d+1)//2
    L = (q*q+1)//2 + int(q%3!=0) if q<101 else 503*q*q//1000
    return d,D,L
def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
intervals = list(rows('tab:intro'))
critical = list(rows('tab:numerics'))
check((len(intervals),len(critical))==(3,9),'Missing table row')
for bounds,old,first,whole in intervals:
    a,b = map(int,re.findall(r'\d+',bounds))
    q = isqrt(a+2)
    d,D,L = parameters(q)
    check((a,int(old),int(first),int(whole))==(d,D-1,D-L-1,D-2),bounds)
    check(b <= (q+2)**2-3 and max(2*b,parameters(q-2)[1])<D-1, bounds)
    check(b*((q+2)**2-1)<(D-1)*((q+2)**2-b), bounds)
    print(f'PASS table 1   d={a}..{b}   previous={old}   new={first}, {whole}')
for arg,dim,factors,ref,limit,old,new in critical:
    q = int(arg)
    m = (q-1)//2
    f = Counter()
    for term in factors.split(r'\cdot'):
        p,_,e = term.partition('^')
        check(prime(int(p)),term)
        f[int(p)] += int(e or 1)
    check(prod(p**e for p,e in f.items())==m*(m+1),factors)
    d,D,L = parameters(q)
    check((int(dim),int(limit),int(old),int(new))==(d,L,D-1,D-L-1),arg)
    if ref in ('X1','X2'):
        check(m>0 and m%2==0 and f[2]<=5,arg)
        if ref=='X1':
            check(m%3==1 and all(e<=1 for p,e in f.items() if p>=7 and p%4==3),arg)
        else:
            check(m%3==0 and f[3]==1 and all(e<=1 for p,e in f.items() if p>=5 and p%12!=1),arg)
    else:
        check((ref,m) in [('BMV',3),('BMV',4),('NV',6),('NV',10)],arg)
    print(f'PASS table 2   q={q}   d={d}   M={m*(m+1)}   ref={ref}   L={L}   old={old}   new={new}')
