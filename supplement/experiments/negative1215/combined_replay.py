"""Rebuild the 39 formulas of the common-target case and check the proofs without Z3."""
from concurrent.futures import ThreadPoolExecutor
from replay_remaining import verify, here
import alpha, combined, sys

renamed={'4comD_BCAAA':'rev','4comD_BCBAA':'rev'}
modes={(3,'BAACB'):'comDD',(4,'BACAC'):'comDD',(3,'BBAAC'):'comDD',
       (3,'BBACA'):'comDD',(4,'BCAAC'):'comDD'}

def cases():
    cases=[(idx,q) for idx in (3,4) for q in combined.pins(idx)]
    if len(cases)!=39 or len(set(cases))!=39:raise ValueError('incomplete batch')
    touched=set()
    for idx,q in cases:
        mode=modes.get((idx,q),'comD')
        key=str(idx)+mode+'_'+q
        if key in renamed:
            name,src=alpha.alpha(key,renamed[key])
            touched.add(key)
        else:
            name,src=alpha.original(key)
        yield key,name,src
    if set(modes)-set(cases) or set(renamed)!=touched:raise ValueError('unused cases')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    batch=list(cases())
    if sys.argv[1:]==['--list']:
        for key,name,src in batch:
            print(key,name,src.count('(assert '),'present' if (here/name).exists() else 'missing')
    else:
        results=[]
        with ThreadPoolExecutor(max_workers=2) as pool:
            results=list(pool.map(lambda p:verify(*p[1:]),batch))
        print('PASS',len(results),'certificates,',sum(r['stream_checked'] for r in results),'RUP clauses')
