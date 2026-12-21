"""Replay a finite proof. No source module or evaluator is imported."""
from pathlib import Path
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
import sys, json

if not __debug__:
    raise SystemExit("Run Python without -O or -OO.")
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('tree')
obj=json.loads((path/'objects.json').read_text())
events=iter(json.loads((path/'trace.json').read_text()))
I=range(4)
N=range(91)
assert obj['n']==91
# Decode the index convention and demand a bijection for all non-singletons.
val={}
# All rewards on site j have representation r_j*w_i/sum(w_h for h in group).
# Use the dummy group [0] for a prize and [0,0] for a half.
form={j:(j,0,(0,)) for j in I}
form.update({j+4:(j,0,(0,0)) for j in range(3)})
for j,i,s,v in obj['P']:
    g=tuple(h for h in I if (s>>h)&1)
    assert i in g and j in I and s in range(1,16) and v in N
    if len(g)==1:
        assert j==v
    else:
        assert j<3 and v not in form
        form[v]=j,i,g
    val[j,i,g]=v
assert set(form)==set(N) and len(val)==100
def pay(j,i,others):
    return val[j,i,tuple(sorted([i,*others]))]
clauses=[]
bins=Counter()
moves=Counter()
for s in product(I,repeat=4):
    vacant=sorted(set(I)-set(s))
    if vacant and min(vacant)<max(s):
        continue
    cluster=len(set(s))
    bins[cluster]+=1
    clause=[]
    def value(i,t):
        return pay(t[i],i,[h for h in I if h!=i and t[h]==t[i]])
    for i,site in enumerate(s):
        for d in I:
            if d==site or (d in vacant[1:]) or (site<d and s.count(site)==1):
                continue
            t=s[:i]+(d,)+s[i+1:]
            clause.append((value(i,t),value(i,s)))
            moves[cluster]+=1
    clauses.append(tuple(sorted(clause)))
assert Counter(clauses)==Counter(tuple(sorted(map(tuple,c))) for c in obj['profiles'])
print('profile counts',dict(bins),'move counts',dict(moves))

# Certify all elementary implications by polynomial identities.
def mon(i,k):
    return min(i,k),max(i,k)
def sign(a,b):
    j,i,g=form[a]
    k,h,f=form[b]
    assert j==k
    p=Counter(mon(i,t) for t in f)
    p.subtract(mon(h,t) for t in g)
    return {m:v for m,v in p.items() if v}
def weight_key(a,b):
    # Test p = (w_i - w_h) * sum_t c_t w_t with nonnegative c and c != 0.
    p=sign(a,b)
    for i,h in permutations(I,2):
        c=[p.get(mon(i,t),0) if t!=h else -p.get((h,h),0) for t in I]
        if min(c)<0 or not any(c):
            continue
        q=Counter()
        for t in I:
            q[mon(i,t)]+=c[t]
            q[mon(h,t)]-=c[t]
        if p=={m:v for m,v in q.items() if v}:
            return form[a][0],i,h
    return None

start=list(map(tuple,obj['start']))
for a,b in start:
    j,k=form[a][0],form[b][0]
    if j!=k:
        assert j<k and (a<4 and b<4 or 4<=a<7 and 4<=b<7)
    else:
        p=sign(a,b)
        assert p and (min(p.values())>=0 or
                      j==0 and (key:=weight_key(a,b)) and key[1]<key[2])
def complement(a,x):
    j,i,g=form[a]
    k,h,f=form[x]
    return j==k and g==f and len(g)==2 and sorted(g)==sorted((i,h))
rules={}
checked=Counter()
for a,b,cons in obj['rules']:
    edges=list(map(tuple,cons))
    rules[a,b]=edges
    for y,x in edges:
        if form[a][0]>=form[b][0] and complement(a,x) and complement(b,y):
            checked['complement']+=1
        else:
            assert weight_key(a,b) is not None and weight_key(a,b)==weight_key(y,x)
            checked['weight']+=1
print('initial',len(start),'implications',dict(checked))

# Products are compared as formal quotients of monomials, recording each sum
# in a denominator as an atomic variable with its site index.
def factors(ids):
    num,den=Counter(),Counter()
    for v in ids:
        j,i,g=form[v]
        num[j,i]+=1
        den[j,g]+=1
    return num,den
identities=[]
for L,R in obj['identities']:
    right=[v for v in N if (R>>v)&1]
    assert len(L)==len(right)==6 and R<1<<91 and factors(L)==factors(right)
    identities.append((L,R))
assert len(identities)==192
ratios=[]
for T in [(2,),(3,),(2,3)]:
    A,B=0,1
    V=(2,3)
    ratios.append([(pay(B,0,T),pay(A,0,[1])),(pay(A,1,[0]),pay(B,1,T)),
        (pay(A,0,V),pay(B,0,[1])),(pay(B,1,[0]),pay(A,1,V))])
assert ratios==[list(map(tuple,r)) for r in obj['ratios']]
print('product tests',len(identities),'ratio tests',len(ratios))

# Reflexive reachability, one row per vertex. No inverse masks, no access to the
# original closure or traversal. For each new link, locate incoming rows by scan.
bit=[1<<i for i in N]
def close(rows,work):
    out=rows[:]
    for a,b in work:
        if out[b]&bit[a]:
            return None
        if out[a]&bit[b]:
            continue
        up=bit[a]
        low=out[b]
        for x,m in enumerate(out):
            if m&up:
                diff=low&~m
                out[x]=m|low
                while diff:
                    y=diff.bit_length()-1
                    work.extend(rules.get((x,y),()))
                    diff-=bit[y]
    return out

# Exhaust all available subsets of distinct factors using dynamic programming.
def product_conflict(row):
    for L,R in identities:
        if not all(row[a]&R for a in L):
            continue
        used={0}
        for a in L:
            targets=row[a]&R&~bit[a]
            choices=[bit[b] for b in N if targets&bit[b]]
            used={taken|s for taken in used for s in choices if not taken&s}
            if not used:
                break
        if R in used:
            return True
    return False

origin=defaultdict(list)
for c in clauses:
    for edge in c:
        origin[edge].append(c)
counts=Counter()
def walk(row):
    tag=next(events)
    counts[tag]+=1
    if row is None:
        assert tag=='order'
        return
    if tag=='split' or tag=='forced':
        a,b=next(events)
        assert (a,b) in origin and not row[a]&bit[b] and not row[b]&bit[a]
        if tag=='forced':
            assert any(all((x,y)==(a,b) or row[y]&bit[x] for x,y in c)
                       for c in origin[a,b])
        walk(close(row,[(a,b)]))
        if tag=='split':
            assert next(events)==[b,a]
            walk(close(row,[(b,a)]))
    elif tag=='stable':
        assert any(all(row[y]&bit[x] for x,y in c) for c in clauses)
    elif tag=='triangles':
        assert product_conflict(row)
    elif tag=='ratios':
        assert any(all(row[a]&bit[b] for a,b in test) for test in ratios)
    else:
        raise AssertionError(tag)

walk(close(bit,start[:]))
assert list(events)==[]
leaves=sum(counts.values())-counts['split']-counts['forced']
assert leaves==counts['split']+1
print('independent verified nodes',dict(counts))
print('leaves',leaves,'all events consumed')
