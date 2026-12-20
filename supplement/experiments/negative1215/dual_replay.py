"""Enumerate the two single-target A-responses, rebuild and verify 20 sources."""
from concurrent.futures import ThreadPoolExecutor
from replay_remaining import verify
import dualtarget
import sys

def sources():
    keys=['3totD_AABCB','3tot_AACCB','3totD_ABABC','3totD_ABACB','3totD_ABACC',
          '3totD_ABBCA','3totD_ABCCA','3totD_ACABB','3totD_ACACB',
          '4totD_AACBB','4totD_AACBC','4totD_ABABC','4tot_ABACC','4totD_ABBAC',
          '4totD_ABCAB','4totD_ABCAC','4totD_ACABB','4totD_ACABC','4totD_ACBAB','4totDD_ACCAB']
    expected={(i,k) for i in (3,4) for k in dualtarget.pins(i,'A')}
    chosen={(int(k[0]),k.split('_')[1]) for k in keys}
    if expected!=chosen or len(keys)!=len(chosen) or len(keys)!=20:
        raise ValueError('incomplete batch')
    for key in keys:
        idx=int(key[0])
        yield f'lazy{idx}_{key[1:]}.trace.gz',dualtarget.make(idx,key[1:])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    batch=list(sources())
    if sys.argv[1:]==['--list']:
        for name,src in batch:print(name,src.count('(assert '))
    else:
        with ThreadPoolExecutor(max_workers=2) as pool:
            results=list(pool.map(lambda p:verify(*p),batch))
        print('PASS',len(results),'certificates,',sum(r['stream_checked'] for r in results),'RUP clauses')
