"""Independent reconstruction of all saved log-load assertions and exact
rational sanity checks of the game-to-formula map. Does not import the
candidate generator, Z3, or numerically evaluate logarithms.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter
import importlib.util,json,hashlib
ROOT=Path(__file__).resolve().parents[3];OUT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('readonly_check21',ROOT/'output/section21/audit_general/check_core_proof.py')
M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)
B=M.M.Boolean();fm=M.fm

def add(a,b):return ('+',a,b)
def sub(a,b):return ('-',a,b)
def cmp(op,a,b):return (op,a,b)
def logical(op,*a):return (op,*a)
def assumptions():
    y=[[None]+['y_%s_%d'%(j,mask) for mask in range(1,16)] for j in range(3)]
    rho=['rho_A','rho_B',F(0)];out=[cmp('>',rho[0],rho[1]),cmp('>',rho[1],F(0))];labels=['reward_sort','reward_sort']
    def append(expr,label):out.append(expr);labels.append(label)
    for j,row in enumerate(y):
        append(cmp('=',row[1],F(0)),'background_normalization')
        for u in range(1,16):
            for v in range(u+1,16):
                if u&v:continue
                uv=u|v
                append(cmp('>',row[uv],row[u]),'strict_sum_growth')
                append(cmp('>',row[uv],row[v]),'strict_sum_growth')
                for t in range(1,16):
                    if t&(u|v):continue
                    append(cmp('>',add(row[t|u],row[t|v]),add(row[t],row[t|u|v])),'strict_submodularity')
                    for a,b in [(u,v),(v,u)]:
                        append(logical('=>',cmp('>=',row[a],row[b]),cmp('>=',row[t|a],row[t|b])),'weak_order')
                        append(logical('=>',cmp('>=',row[a],row[b]),cmp('<=',sub(row[t|a],row[t|b]),sub(row[a],row[b]))),'weak_lipschitz')
                        append(logical('=>',cmp('>',row[a],row[b]),cmp('>',row[t|a],row[t|b])),'strict_order')
                        append(logical('=>',cmp('>',row[a],row[b]),cmp('<',sub(row[t|a],row[t|b]),sub(row[a],row[b]))),'strict_lipschitz')
    append(cmp('>=',y[0][2],y[0][4]),'player_sort');append(cmp('>=',y[0][4],y[0][8]),'player_sort')
    for s in product(range(3),repeat=3):
        loads=[1|sum(2**(i+1) for i in range(3) if s[i]==j) for j in range(3)]
        moves=[]
        for i in range(3):
            source=s[i]
            for dest in range(3):
                if dest==source:continue
                before=sub(add(rho[source],y[source][2**(i+1)]),y[source][loads[source]])
                after=sub(add(rho[dest],y[dest][2**(i+1)]),y[dest][loads[dest]|(2**(i+1))])
                moves.append(cmp('>',sub(after,before),F(0)))
        append(logical('or',*moves),'profile_noNE')
    return out,labels

def direct_geometry(w):
    counts=Counter()
    for j in range(3):
        components=(F(1),)+tuple(w[i][j] for i in range(3))
        masses=[None]+[sum((components[b] for b in range(4) if mask&(1<<b)),F(0)) for mask in range(1,16)]
        for u in range(1,16):
            for v in range(u+1,16):
                if u&v:continue
                assert masses[u|v]>masses[u] and masses[u|v]>masses[v];counts['strict_sum_growth']+=2
                for t in range(1,16):
                    if t&(u|v):continue
                    U,V,T=masses[u],masses[v],masses[t]
                    assert masses[t|u]*masses[t|v]>masses[t]*masses[t|u|v];counts['strict_submodularity']+=1
                    for a,b in [(u,v),(v,u)]:
                        A,C=masses[a],masses[b]
                        if A>=C:
                            assert T+A>=T+C and (T+A)*C<=(T+C)*A
                            counts['weak_order']+=1;counts['weak_lipschitz']+=1
                        if A>C:
                            assert T+A>T+C and (T+A)*C<(T+C)*A
                            counts['strict_order']+=1;counts['strict_lipschitz']+=1
    return counts

def direct_profiles(r,w,q):
    # Normalize each resource background to1 independently.
    ww=tuple(tuple(w[i][j]/q[j] for j in range(3)) for i in range(3))
    geometry=direct_geometry(ww);moves=0;equilibria=[]
    for s in product(range(3),repeat=3):
        strict=False
        true_loads=[q[j]+sum((w[k][j] for k in range(3) if s[k]==j),F(0)) for j in range(3)]
        normalized_loads=[1+sum((ww[k][j] for k in range(3) if s[k]==j),F(0)) for j in range(3)]
        for i in range(3):
            source=s[i]
            before=r[source]*w[i][source]/true_loads[source]
            assert before==r[source]*ww[i][source]/normalized_loads[source]
            for dest in range(3):
                if dest==source:continue
                after=r[dest]*w[i][dest]/(true_loads[dest]+w[i][dest])
                assert after==r[dest]*ww[i][dest]/(normalized_loads[dest]+ww[i][dest])
                # exp(formal log gain)>1 is exactly direct strict payoff gain.
                ratio=r[dest]*ww[i][dest]*normalized_loads[source]/(r[source]*ww[i][source]*(normalized_loads[dest]+ww[i][dest]))
                assert (ratio>1)==(after>before)
                strict|=after>before;moves+=1
        if not strict:equilibria.append(s)
    assert equilibria
    return {'geometry':dict(geometry),'profiles':27,'deviations':moves,'NE':equilibria}

def main():
    folder=OUT/'logload_core';expected,labels=assumptions();actual=M.assertions(folder/'input.smt2');core=M.assertions(folder/'core_input.smt2')
    assert len(expected)==len(actual)==994
    expected_literals=[B.literal(x) for x in expected];actual_literals=[B.literal(x) for x in actual]
    assert Counter(expected_literals)==Counter(actual_literals)
    # Indexwise match is required, since the core manifest records source positions.
    assert expected_literals==actual_literals
    indices=json.loads((folder/'core_indices.json').read_text());assert len(indices)==len(set(indices))==len(core)==174
    assert [actual_literals[i] for i in indices]==[B.literal(x) for x in core]
    cases=[(('10','9','8'),(('2','2','2'),('10','1/10','100'),('1','1/10','1')),('1','1','1/10')),
        (('1','7/5','13/8'),(('1/3','7','2'),('5','1/11','1/8'),('3/2','4/7','17')),('2/3','1/5','9/4')),
        (('1','1','1'),(('1','1','1'),)*3,('1','1','1')),
        (('1','1','3/2'),(('1/100','100','1'),('100','1/100','1'),('1','1','1')),('3','2','1'))]
    records=[direct_profiles(tuple(map(F,r)),tuple(tuple(map(F,row)) for row in w),tuple(map(F,q))) for r,w,q in cases]
    paths=[Path(__file__),OUT/'logload_probe.py',folder/'input.smt2',folder/'core_input.smt2',folder/'core_indices.json',folder/'proof.sexpr']
    result={'status':'PASS','source_imported':False,'z3_imported':False,'scope':'Independent assertion reconstruction and exact finite sanity checks; universal geometry and continuity arguments are separately documented',
        'full_assertions':len(actual),'core_assertions':len(core),'formula_classes':dict(Counter(labels)),'core_formula_classes':dict(Counter(labels[i] for i in indices)),
        'cases':len(records),'profiles':108,'deviations':648,'records':records,
        'sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}
    (OUT/'semantic_audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('records','sha256')}))
if __name__=='__main__':main()
