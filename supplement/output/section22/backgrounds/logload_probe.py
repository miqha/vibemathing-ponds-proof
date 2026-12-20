"""Necessary log-sum geometry relaxation for three free players, q=(1,1,1).
Every SAT result is an OUTER relaxation, not a game. Profiles are attacked
by exact linear comparisons of formal logarithmic payoffs. The formal
loads additionally satisfy necessary log-sum bounds, Lipschitz and Monge
inequalities. This is a new targeted witness-selection experiment.
"""
from pathlib import Path
from fractions import Fraction
from itertools import product,combinations
import sys,json,time,hashlib,argparse
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

HERE=Path(__file__).resolve().parent
PROFILES=tuple(product(range(3),repeat=3))

def exact_game(r,w):
    R=tuple(map(Fraction,r));W=tuple(tuple(map(Fraction,row)) for row in w)
    ne=[];witness=[]
    for s in PROFILES:
        loads=[1+sum(W[i][j] for i in range(3) if s[i]==j) for j in range(3)]
        moves=[]
        for i in range(3):
            before=R[s[i]]*W[i][s[i]]/loads[s[i]]
            for j in range(3):
                if j==s[i]:continue
                after=R[j]*W[i][j]/(loads[j]+W[i][j])
                moves.append((after-before,i,j,before,after))
        gain,i,j,before,after=max(moves)
        if gain<=0:ne.append(s)
        else:witness.append({'profile':s,'player':i,'target':j,'before':str(before),'after':str(after),'gain':str(gain)})
    return {'NE':ne,'witnesses':witness}

def refine(witnesses,start,budget=8):
    """Maximize a common margin for the selected true strict comparisons.
    SLSQP is heuristic; only exact_game may establish noNE.
    """
    # x[:2]=log rewards A,B, C normalized0; x[2:11]=log w; x[11]=margin.
    def constraints(x):
        rr=np.array([x[0],x[1],0.]);ww=x[2:11].reshape((3,3));out=[]
        for s,(i,j) in zip(PROFILES,witnesses):
            a=s[i]
            old=rr[a]+ww[i,a]-logsumexp([0.]+[ww[k,a] for k in range(3) if s[k]==a])
            new=rr[j]+ww[i,j]-logsumexp([0.,ww[i,j]]+[ww[k,j] for k in range(3) if s[k]==j])
            out.append(new-old-x[11])
        return np.array(out)
    x=np.concatenate([start[:2],np.array(start[2:11]),[-1.]])
    # Optimize without accepting bounds as a theorem; finite widths reduce wild exp.
    result=minimize(lambda x:-x[11],x,method='SLSQP',constraints={'type':'ineq','fun':constraints},
        bounds=[(-14,14)]*11+[(-100,1)],options={'maxiter':250,'ftol':1e-10,'disp':False})
    rr=np.exp([result.x[0],result.x[1],0.]);ww=np.exp(result.x[2:11].reshape((3,3)))
    r=[str(Fraction(float(v)).limit_denominator(10**8)) for v in rr]
    w=[[str(Fraction(float(v)).limit_denominator(10**8)) for v in row] for row in ww]
    ex=exact_game(r,w)
    return {'optimizer_success':bool(result.success),'optimizer_message':str(result.message),'selected_margin':float(result.x[11]),
        'minimum_selected_constraint':float(min(constraints(result.x))), 'r':r,'w':w,'NE':ex['NE'],
        'exact_counterexample':not ex['NE'],'witnesses':ex['witnesses'] if not ex['NE'] else [],'start_out':result.x[:11].tolist()}

def run(args):
    if args.z3path:sys.path.insert(0,args.z3path)
    import z3
    if args.proof:z3.set_param(proof=True)
    dest=HERE/args.output;dest.mkdir(parents=True,exist_ok=True)
    solver=z3.SolverFor('QF_LRA');solver.set(timeout=args.timeout_ms,random_seed=args.seed)
    rho=[z3.Real('rho_A'),z3.Real('rho_B'),z3.RealVal(0)]
    y=[[None]+[z3.Real('y_%s_%d'%(j,mask)) for mask in range(1,16)] for j in range(3)]
    constraints=[]
    def add(*xs):constraints.extend(xs)
    add(rho[0]>rho[1],rho[1]>0)
    for row in y:
        add(row[1]==0)
        for u in range(1,16):
            for v in range(u+1,16):
                if u&v:continue
                uv=u|v
                add(row[uv]>row[u],row[uv]>row[v])
                if not args.no_numeric_bounds:
                    add(2*row[uv]>=row[u]+row[v]+z3.Q(1386,1000))
                    add(z3.Or(row[uv]<=row[u]+z3.Q(694,1000),row[uv]<=row[v]+z3.Q(694,1000)))
                for t in range(1,16):
                    if t&(u|v):continue
                    # Positive common mass, so log sum is strictly submodular.
                    add(row[t|u]+row[t|v]>row[t]+row[t|u|v])
                    add(z3.Implies(row[u]>=row[v],row[t|u]>=row[t|v]),
                        z3.Implies(row[u]>=row[v],row[t|u]-row[t|v]<=row[u]-row[v]),
                        z3.Implies(row[u]>row[v],row[t|u]>row[t|v]),
                        z3.Implies(row[u]>row[v],row[t|u]-row[t|v]<row[u]-row[v]))
                    add(z3.Implies(row[v]>=row[u],row[t|v]>=row[t|u]),
                        z3.Implies(row[v]>=row[u],row[t|v]-row[t|u]<=row[v]-row[u]),
                        z3.Implies(row[v]>row[u],row[t|v]>row[t|u]),
                        z3.Implies(row[v]>row[u],row[t|v]-row[t|u]<row[v]-row[u]))
    add(y[0][2]>=y[0][4],y[0][4]>=y[0][8])
    clauses=[];gains=[]
    for s in PROFILES:
        masks=[1|sum(1<<(i+1) for i in range(3) if s[i]==j) for j in range(3)]
        terms=[]
        for i in range(3):
            for j in range(3):
                if j==s[i]:continue
                old=rho[s[i]]+y[s[i]][1<<(i+1)]-y[s[i]][masks[s[i]]]
                new=rho[j]+y[j][1<<(i+1)]-y[j][masks[j]|(1<<(i+1))]
                terms.append((i,j,new-old))
        gains.append(terms);clauses.append(z3.Or([g>0 for _,_,g in terms]))
    all_constraints=constraints+clauses
    solver.add(*all_constraints)
    (dest/'input.smt2').write_text(solver.sexpr()+'\n(check-sat)\n')
    if args.core:
        tracked=z3.SolverFor('QF_LRA');tracked.set(timeout=args.timeout_ms)
        for i,expr in enumerate(all_constraints):tracked.assert_and_track(expr,z3.Bool('track_%d'%i))
        ca=tracked.check()
        if ca==z3.unsat:
            indices=sorted(int(str(v).split('_')[-1]) for v in tracked.unsat_core())
            (dest/'core_indices.json').write_text(json.dumps(indices)+'\n')
            solver=z3.SolverFor('QF_LRA');solver.set(timeout=args.timeout_ms)
            solver.add(*[all_constraints[i] for i in indices])
            (dest/'core_input.smt2').write_text(solver.sexpr()+'\n(check-sat)\n')
            print(json.dumps({'phase':'core','full':len(all_constraints),'core':len(indices)}),flush=True)
        else:print(json.dumps({'phase':'core','answer':str(ca)}),flush=True)
    records=[];started=time.monotonic();status='round_limit'
    for k in range(args.rounds):
        t=time.monotonic();ans=solver.check();rec={'round':k,'answer':str(ans),'solver_seconds':time.monotonic()-t};records.append(rec)
        if ans!=z3.sat:
            if ans==z3.unknown:rec['reason']=solver.reason_unknown()
            status=str(ans)
            if ans==z3.unsat and args.proof:
                proof=solver.proof().sexpr();(dest/'proof.sexpr').write_text(proof+'\n');rec['proof_bytes']=len(proof.encode())
            break
        m=solver.model()
        def num(v):
            vv=m.eval(v,model_completion=True)
            return float(Fraction(vv.numerator_as_long(),vv.denominator_as_long()))
        chosen=[];blocks=[]
        for terms in gains:
            i,j,g=max(terms,key=lambda t:num(t[2]));chosen.append((i,j));blocks.append(g<=0)
        # Values need not be actual logsums. Only x,rho seed the genuine problem.
        start=[num(rho[0]),num(rho[1])]+[num(y[j][1<<(i+1)]) for i in range(3) for j in range(3)]
        offset=max(abs(v) for v in start)
        if offset>12:start=[v*12/offset for v in start]
        result=refine(chosen,start)
        rec.update({key:result[key] for key in ['optimizer_success','optimizer_message','selected_margin','minimum_selected_constraint','NE','exact_counterexample']})
        (dest/('round_%02d.json'%k)).write_text(json.dumps({'formal_model':str(m),'chosen_witnesses':chosen,**result},indent=2)+'\n')
        print(json.dumps(rec),flush=True)
        if result['exact_counterexample']:
            status='exact_auxiliary_noNE';break
        solver.add(z3.Or(blocks))
    report={'status':status,'scope':'Necessary log-load geometry outer relaxation plus selected-witness numerical refinement',
        'universal_existence_proved':False,'noNE_claim':status=='exact_auxiliary_noNE','elapsed_seconds':time.monotonic()-started,
        'constraints':len(constraints),'profiles':len(PROFILES),'records':records,
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (dest/'result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--z3path');p.add_argument('--output',default='logload_probe');p.add_argument('--rounds',type=int,default=4);p.add_argument('--timeout-ms',type=int,default=15000);p.add_argument('--seed',type=int,default=2026110222);p.add_argument('--proof',action='store_true');p.add_argument('--no-numeric-bounds',action='store_true');p.add_argument('--core',action='store_true')
    run(p.parse_args())
