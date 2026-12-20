"""Rebuild all branches in the duel family and recheck arithmetic and RUP certificates."""
from replay_remaining import verify
import duel,duelpin
import sys

def sources():
    for idx in (3,4):
        yield f'lazy{idx}_duelPTMDSHI.trace.gz',duel.make(idx,'duelPTMDSHI')
        for q in duelpin.pins(idx):
            opt=f'duelPTMDS_{q}'
            yield f'lazy{idx}_{opt}.trace.gz',duelpin.make(idx,opt)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    batch=list(sources())
    if len(set(name for name,src in batch))!=22:raise ValueError('incomplete batch')
    if sys.argv[1:]==['--list']:
        for name,src in batch:print(name,src.count('(assert '))
    else:
        results=[verify(*pair) for pair in batch]
        print('PASS',len(results),'certificates,',sum(r['stream_checked'] for r in results),'RUP clauses')
