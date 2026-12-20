"""Exploratory exact LRA relaxation of 36 sufficient full NE tests.

Actual positive weights satisfy all added logsum inequalities. SAT is only an
outer model, not an actual noNE game. No solver result is promoted to proof.
"""
from pathlib import Path
from itertools import product, combinations
import json
import time
import z3

OUT = Path(__file__).resolve().parent / 'log_pair_relaxation'


def main():
    OUT.mkdir(exist_ok=True)
    x = [[z3.Real(f'x{i}{j}') for j in range(3)] for i in range(4)]
    loads = [{p: z3.Real(f'l{j}_{p[0]}{p[1]}') for p in combinations(range(4), 2)} for j in range(3)]
    rhoA, rhoB = z3.Reals('rhoA rhoB'); rho = [rhoA, rhoB, z3.RealVal(0)]
    solver = z3.SolverFor('QF_LRA'); solver.set(timeout=30000)
    solver.add(0 < rhoB, rhoB < rhoA, rhoA < 1)
    for j in range(3):
        solver.add(x[0][j] == 0)
    solver.add(*[x[i][0] >= x[i+1][0] for i in range(3)])

    def L(j, i, k):
        return x[i][j] + 1 if i == k else loads[j][tuple(sorted((i, k)))]

    def Q(j, i, k):
        return x[i][j] - L(j, i, k)

    for j in range(3):
        for i, k in combinations(range(4), 2):
            l = L(j, i, k); a = x[i][j]; b = x[k][j]
            solver.add(l > a, l > b, 2*l >= a+b+2)
            solver.add(z3.Or(l <= a+1, l <= b+1))
        for i, k, h in product(range(4), repeat=3):
            if len({i, k, h}) < 3:
                continue
            a, b = x[k][j], x[h][j]
            diff = L(j, i, k) - L(j, i, h)
            solver.add(z3.Implies(a >= b, z3.And(diff >= 0, diff <= a-b)))
            solver.add(z3.Implies(a > b, z3.And(diff > 0, diff < a-b)))
            solver.add(L(j, i, k) < L(j, i, h)+L(j, k, h)-x[h][j])
        # Every 2x2 logsum Monge sign, allowing repeated indices. Exact identity:
        # (wi+wk)(wh+wv)-(wi+wh)(wk+wv)=(wi-wv)(wh-wk).
        for i, k, h, v in product(range(4), repeat=4):
            delta = L(j, i, k)+L(j, h, v)-L(j, i, h)-L(j, k, v)
            a = x[i][j]-x[v][j]; b = x[h][j]-x[k][j]
            solver.add(z3.Implies(z3.And(a >= 0, b >= 0), delta >= 0))
            solver.add(z3.Implies(z3.And(a > 0, b > 0), delta > 0))
            solver.add(z3.Implies(z3.Or(a == 0, b == 0), delta == 0))

    clauses = []; profiles = []; counts = {'pair_atoms': 0, 'singleton_single_atoms': 0, 'singleton_pair_conjunctions': 0}
    for s in product(range(3), repeat=4):
        if len(set(s)) != 3:
            continue
        group = {j: [i for i in range(4) if s[i] == j] for j in range(3)}
        pair_resource = next(j for j, people in group.items() if len(people) == 2)
        pair = group[pair_resource]; bad = []
        for i in range(4):
            current = rho[s[i]] if i not in pair else rho[s[i]]+Q(s[i], i, next(k for k in pair if k != i))
            for target in range(3):
                if target == s[i]:
                    continue
                residents = group[target]
                offers = [rho[target]+Q(target, i, k) > current for k in residents]
                bad.append(z3.And(offers))
                if i in pair:
                    counts['pair_atoms'] += 1
                elif len(residents) == 1:
                    counts['singleton_single_atoms'] += 1
                else:
                    counts['singleton_pair_conjunctions'] += 1
        clause = z3.Or(bad); solver.add(clause); clauses.append(clause); profiles.append(s)
    (OUT/'input.smt2').write_text(solver.sexpr()+'\n(check-sat)\n')
    start = time.monotonic(); ans = solver.check(); elapsed = time.monotonic()-start
    result = {'date': '2026-10-30', 'status': str(ans), 'seconds': elapsed,
              'fully_occupied_profiles': len(profiles), 'assertions': len(solver.assertions()),
              'counts': counts, 'scope': 'Exploratory necessary outer constraints for noNE; singleton-to-pair tests strengthened. SAT is not a game; UNSAT would require proof audit.'}
    if ans == z3.sat:
        model = solver.model()
        (OUT/'model.sexpr').write_text(model.sexpr()+'\n')
        result['reward_logs_model'] = [str(model.eval(v)) for v in rho]
    if ans == z3.unknown:
        result['reason_unknown'] = solver.reason_unknown()
    (OUT/'result.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
