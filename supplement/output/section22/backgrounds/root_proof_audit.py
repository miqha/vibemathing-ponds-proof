"""Independent exact proof replay for the three-free arbitrary-background core.

Imports only frozen Boolean/Fraction/FM proof code, never Z3 or the generator.
The game-to-formula direction is reviewed in a separate audit.
"""
from pathlib import Path
from hashlib import sha256
import importlib.util
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
KERNEL = ROOT / 'output/section21/audit_general/check_core_proof.py'


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def main():
    spec = importlib.util.spec_from_file_location('frozen_n21_proof_kernel', KERNEL)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    folder = HERE / 'logload_core'
    full = module.assertions(folder / 'input.smt2')
    core = module.assertions(folder / 'core_input.smt2')
    indices = json.loads((folder / 'core_indices.json').read_text())
    assert len(indices) == len(set(indices)) == len(core) == 174
    assert len(full) == 994
    assert core == [full[i] for i in indices]
    def declarations(p):
        return {n for n in module.fm.parse(p.read_text()) if isinstance(n, tuple) and n[0] == 'declare-fun'}
    full_declarations = declarations(folder / 'input.smt2')
    core_declarations = declarations(folder / 'core_input.smt2')
    # SMT serialization omits declarations unused by the selected core.
    assert core_declarations <= full_declarations
    assert all(n[2] == () and n[3] == 'Real' for n in full_declarations)
    controls = module.controls()
    proof = module.replay((folder / 'proof.sexpr').read_text(), core, verbose=True)
    assert proof['passed'] and proof['false_root'] and proof['open_hypotheses'] == 0
    files = [Path(__file__), KERNEL,
        ROOT / 'output/section20/audit/check_large_lra_proof.py',
        ROOT / 'output/section18/loglinear/independent_proof_check.py',
        folder / 'input.smt2', folder / 'core_input.smt2',
        folder / 'core_indices.json', folder / 'proof.sexpr']
    result = {'status': 'PASS', 'independent_of_z3': True,
        'author_generator_imported': False,
        'scope': 'Exact input-core linkage and full proof replay only; game mapping is audited separately.',
        'linkage': {'full_assertions': len(full), 'core_assertions': len(core),
            'unique_indices': len(set(indices)), 'full_declared_reals': len(full_declarations),
            'core_declared_reals': len(core_declarations),
            'profile_clauses_in_core': sum(i >= 967 for i in indices)},
        'controls': controls, 'proof': proof,
        'sha256': {str(p.relative_to(ROOT)): digest(p) for p in files}}
    (HERE / 'root_proof_audit.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('status', 'independent_of_z3', 'linkage', 'proof')}), flush=True)


if __name__ == '__main__':
    main()
