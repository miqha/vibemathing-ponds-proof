"""Use the archived checker's exact same rules with an explicit EUF coordinate table."""
import importlib.util
from pathlib import Path
import sys

rank=Path(__file__).resolve().parents[2]/'archive/before-2026-12-14/problems/three-resource-sharing/experiments/rank-extension'
spec=importlib.util.spec_from_file_location('replay',rank/'proof-replay.py')
replay=importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)
original=replay.load_module

def load(filename):
    module=original(filename)
    if filename=='proof-euf.py':
        source=Path(sys.argv[sys.argv.index('--source')+1])
        variables=tuple(line.split()[1] for line in source.read_text().splitlines() if line.startswith('(declare-const '))
        assert len(set(variables))==len(variables)==174
        module._VARIABLES=variables
        module._INDEX={symbol:index for index,symbol in enumerate(variables)}
        module._CONSTANT=len(variables)
    return module

if __name__=='__main__':
    replay.load_module=load
    replay.main()
