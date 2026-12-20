"""Reconstruct and replay the finite certificates used in the preprint.

Checks the four-player close-reward certificate, the three-player
fixed-background certificate, the rational comparisons in the weight
threshold, and every profile of the explicit six-player example.
Does not audit the analytic proofs or resolve unrestricted existence.
Uses no solver, network, floating-point payoff or random choices.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import json
import runpy
import sys

ROOT = Path(__file__).resolve().parent
OLD = ROOT / 'output/section21/audit_general/check_core_proof.py'
FOLDER = ROOT / 'output/section21/log_pair_relaxation'
PLAYERS, SITES = range(4), range(3)
ZERO, ONE, TWO = map(F, (0, 1, 2))
PRICES = ('rhoA', 'rhoB', ZERO)


def x(i, j):
    return f'x{i}{j}'


def ell(i, k, j):
    if i == k:
        return ('+', x(i,j), ONE)
    a, b = sorted((i, k))
    return f'l{j}_{a}{b}'


def geometry():
    g = [('>', PRICES[1], ZERO), ('>', PRICES[0], PRICES[1]), ('<', PRICES[0], ONE)]
    g.extend(('=', x(0,j), ZERO) for j in SITES)
    g.extend(('>=', x(i,0), x(i+1,0)) for i in range(3))
    for j in SITES:
        for i,k in combinations(PLAYERS, 2):
            a,b,l = x(i,j),x(k,j),ell(i,k,j)
            g.extend([('>',l,a), ('>',l,b), ('>=',('*',TWO,l),('+',a,b,TWO)),
                      ('or',('<=',l,('+',a,ONE)),('<=',l,('+',b,ONE)))])
        for i,k,h in permutations(PLAYERS, 3):
            delta = ('-',ell(i,k,j),ell(i,h,j))
            dx = ('-',x(k,j),x(h,j))
            for lower,upper in [('>=','<='),('>','<')]:
                g.append(('=>',(lower,x(k,j),x(h,j)),
                          ('and',(lower,delta,ZERO),(upper,delta,dx))))
            g.append(('<',ell(i,k,j),('-',('+',ell(i,h,j),ell(k,h,j)),x(h,j))))
        for i,k,h,v in product(PLAYERS, repeat=4):
            left = ('+',ell(i,k,j),ell(h,v,j))
            right = ('+',ell(i,h,j),ell(k,v,j))
            for comp, connective in [('>=','and'),('>','and'),('=','or')]:
                g.append(('=>',(connective,(comp,x(i,j),x(v,j)),(comp,x(h,j),x(k,j))),
                          (comp,left,right)))
    return g


def log_share(i, k, j):
    return ('+',PRICES[j],('-',x(i,j),ell(i,k,j)))


def clause(profile):
    residents = [[i for i in PLAYERS if profile[i]==j] for j in SITES]
    exits = []
    for i, current in enumerate(profile):
        mates = [k for k in residents[current] if k!=i]
        payoff = log_share(i,mates[0],current) if mates else PRICES[current]
        for j in SITES:
            if j != current:
                offers = [('>',log_share(i,k,j),payoff) for k in residents[j]]
                exits.append(('and',*offers))
    return ('or',*exits)


def four_player_certificate():
    tools = runpy.run_path(str(OLD))
    full = tools['assertions'](FOLDER/'input.smt2')
    core = tools['assertions'](FOLDER/'core_input.smt2')
    ids = json.loads((FOLDER/'core_indices.json').read_text())
    geo = geometry()
    clauses = [clause(p) for p in product(SITES,repeat=4) if len(set(p))==3]
    assert (len(geo),len(clauses),len(full))==(2601,36,2637)
    boolean = tools['M'].Boolean()
    lit = boolean.literal
    assert Counter(map(lit,geo))==Counter(map(lit,full[:-36]))
    assert list(map(lit,clauses))==list(map(lit,full[-36:]))
    assert len(set(ids))==len(ids)==len(core)==484
    assert all(type(i) is int and 0<=i<len(full) for i in ids)
    assert [lit(full[i]) for i in ids]==[lit(v) for v in core]
    assert tools['controls']()['status']=='PASS'
    proof = tools['replay']((FOLDER/'core_proof.sexpr').read_text(),core)
    assert proof['passed'] and proof['false_root']
    assert (proof['nodes'],proof['open_hypotheses'])==(98721,0)
    print('PASS: 2601 geometric assertions; 36 game clauses; 484 core clauses; 98721 proof nodes.')


def five_player_spread():
    rho_low, rho_high = F(87, 80), F(109, 100)

    def limiting_polynomial(rho):
        return 2*rho**4 + rho**3 - rho - 3

    assert limiting_polynomial(rho_low) == -F(82119, 20480000)
    assert limiting_polynomial(rho_high) == F(1409611, 50000000)
    gaps = [rho_high + k - (1+(k-1)*rho_high)*rho_high**(6-k)
            for k in (1, 2, 4)]
    assert gaps == [F(5513760451, 10**10), F(1397944351, 10**10),
                    F(16813, 10**6)]
    print('PASS: rational bracket and the nonbinding inequalities for the five-player threshold.')


def four_resource_example():
    prices = (100, 212, 135, 220)
    eps, tiny = F(1, 10**8), F(1, 10**20)
    weights = [
        (100, F(9, 10), eps, eps),
        (eps, 1, 1, eps),
        (1, eps, F(3, 25), eps),
        (eps, F(21, 20), eps, 1),
        (tiny, tiny, F(1, 5), tiny),
        (tiny, tiny, tiny, 1),
    ]
    scaled = [[F(value) * 10**20 for value in row] for row in weights]
    assert all(value.denominator == 1 and value > 0
               for row in scaled for value in row)
    scaled = [[int(value) for value in row] for row in scaled]
    sites = range(len(prices))
    profiles = 0
    worst_best_gain = F(11, 5)
    for profile in product(sites, repeat=len(scaled)):
        loads = [sum(row[j] for row, place in zip(scaled, profile) if place == j)
                 for j in sites]
        best_gain = F(0)
        for row, j in zip(scaled, profile):
            for k in sites:
                if k == j:
                    continue
                new_load = loads[k] + row[k]
                numerator = prices[k]*row[k]*loads[j] - prices[j]*row[j]*new_load
                if numerator > 0:
                    gain = F(numerator, 100 * loads[j] * new_load)
                    best_gain = max(best_gain, gain)
        assert best_gain > 0, profile
        worst_best_gain = min(worst_best_gain, best_gain)
        profiles += 1
    assert profiles == 4**6 and worst_best_gain == F(2, 475)
    print(f'PASS: strict deviation in all {profiles} profiles; worst best gain = {worst_best_gain}.')


def fixed_background_certificate():
    folder = ROOT / 'output/section22/backgrounds'
    # Separate implementations reconstruct the formula and replay the proof.
    for name in ('semantic_audit.py', 'root_proof_audit.py'):
        runpy.run_path(str(folder / name), run_name='__main__')


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Please run Python without -O: assertions implement the checks.')
    five_player_spread()
    four_resource_example()
    four_player_certificate()
    fixed_background_certificate()
