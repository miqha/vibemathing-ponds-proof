"""Reject five deliberately broken inputs to the five-player UNSAT replay.

These controls check source linkage, an arithmetic hint, an unknown rule,
and the final empty RUP. They do not establish the game-to-SMT implication.
"""
import gzip
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
SOURCE=HERE/'anon-graph-smt/secant-all.smt2'
TRACE=HERE/'proof-trace.smt2.gz'


def main():
    unmodified=gzip.decompress(TRACE.read_bytes()).decode()
    with tempfile.TemporaryDirectory() as directory:
        tmp=Path(directory)
        rup=tmp/'rup'
        subprocess.run(['c++','-O2','-std=c++17',str(HERE/'proof-rup.cpp'),'-o',str(rup)],check=True)
        def reject(label, switches, expected):
            p=subprocess.run([sys.executable,str(HERE/'proof-replay.py'),'--rup',str(rup),*switches],capture_output=True,text=True)
            if p.returncode==0 or expected not in p.stderr:
                raise RuntimeError((label,p.returncode,p.stderr))
            print(label,'rejected')
        for label,old,new,error in [
            ('invented input assumption','(assume $7)','(assume false)','RUP failed at input line'),
            ('unknown trace rule','(infer $55 (not $58) $4337)','(infer magic)','unhandled inference'),
            ('satisfiable theory premises','(farkas 1 $6764 1 $6756)','(farkas 1 $7 1 $7)','premises jointly satisfiable'),
        ]:
            if old not in unmodified:
                raise RuntimeError('mutation site missing')
            path=tmp/'mutated.smt2'
            path.write_text(unmodified.replace(old,new,1))
            reject(label,['--trace',str(path)],error)
        prefix,tail=unmodified.rsplit('(infer rup)',1)
        if tail.strip():
            raise RuntimeError('unexpected instructions after empty RUP')
        path=tmp/'truncated.smt2'
        path.write_text(prefix)
        reject('missing final contradiction',['--trace',str(path)],'missing final empty RUP')
        source=SOURCE.read_text()
        original='(assert (= t0 1))'
        if source.count(original)!=1:
            raise RuntimeError('input normalization unavailable')
        weakened=tmp/'weakened.smt2'
        weakened.write_text(source.replace(original+'\n','',1))
        reject('unlinked source normalization',['--source',str(weakened)],'RUP failed at input line')


if __name__=='__main__':
    main()
