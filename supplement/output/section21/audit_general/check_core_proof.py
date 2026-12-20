"""Independent replay of section21 general-n4 core, without importing Z3.

Readonly section20 Boolean/Tseitin/DPLL and section18 exact-Fraction/FM
classes are reused; paths, input-core linkage and controls are independent.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import importlib.util,hashlib,json,time

ROOT=Path(__file__).resolve().parents[3]
OUT=Path(__file__).resolve().parent
SOURCE=ROOT/'output/section20/audit/check_large_lra_proof.py'
spec=importlib.util.spec_from_file_location('readonly_boolean20',SOURCE)
M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)
fm=M.fm

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def assertions(p):return [fm.expand(n[1]) for n in fm.parse(p.read_text()) if isinstance(n,tuple) and n[0]=='assert']

def replay(proof_text,input_assertions,verbose=False):
    started=time.monotonic();B=M.Boolean();stats=Counter()
    allowed={B.literal(n) for n in input_assertions}
    raw=fm.parse(proof_text);assert len(raw)==1
    root=fm.expand(raw[0]);memo={}
    if verbose: print(json.dumps({'phase':'parsed','seconds':time.monotonic()-started}),flush=True)
    def visit(node):
        key=id(node)
        if key in memo:return memo[key]
        assert isinstance(node,tuple) and node[0] in M.RULES,('Unsupported rule',node[0])
        rule,*args=node;premises,conclusion=args[:-1],args[-1]
        number=B.literal(conclusion)
        assert all(isinstance(p,tuple) and p[0] in M.RULES for p in premises)
        children=[visit(p) for p in premises]
        opened=set().union(*(support for _,support in children)) if children else set()
        if rule=='asserted':
            assert not premises and number in allowed
        elif rule=='hypothesis':
            assert not premises;opened.add(number)
        elif rule=='lemma':
            assert len(children)==1 and children[0][0]==-1
            discharged={h for h in opened if B.directly_forced(-number,h)}
            opened-=discharged;stats['hypotheses_discharged']+=len(discharged)
        elif rule=='def-axiom':
            assert not premises and B.entails((),number,allow_fm=False),('Invalid definition',conclusion)
        else:
            assert B.entails([p for p,_ in children],number),('Invalid inference',rule,conclusion)
        stats['rule_'+rule]+=1
        memo[key]=number,frozenset(opened)
        if verbose and len(memo)%10000==0:print(json.dumps({'phase':'checked','nodes':len(memo),'seconds':time.monotonic()-started,'local_checks':dict(B.stats)}),flush=True)
        return memo[key]
    conclusion,opened=visit(root)
    assert conclusion==-1 and not opened
    return {'passed':True,'nodes':len(memo),'assertions':len(input_assertions),'rules':dict(stats),'local_checks':dict(B.stats),'false_root':True,'open_hypotheses':len(opened),'seconds':time.monotonic()-started}

def must_fail(label,f):
    try:f()
    except (AssertionError,ValueError):return label
    raise AssertionError('Invalid control accepted: '+label)

def controls():
    failures=[]
    for label,text,inp in [
        ('invented asserted false','(asserted false)',[]),
        ('open false hypothesis','(hypothesis false)',[]),
        ('invalid rewrite','(rewrite false)',[]),
        ('invalid definition axiom','(def-axiom false)',[]),
        ('unsupported inference rule','(magic false)',[]),
        ('invalid discharge','(lemma (hypothesis false) (> x 0))',[]),
    ]:failures.append(must_fail(label,lambda text=text,inp=inp:replay(text,inp)))
    failures.append(must_fail('nonlinear atom',lambda:M.Boolean().literal(('>',('*','x','y'),F(0)))))
    B=M.Boolean()
    examples=[
        ([('<=','x',F(0)),('>','x',F(0))],'false',True),
        ([('<=','x',F(0)),('>=','x',F(0))],'false',False),
        ([('>','x',F(0))],('>=','x',F(0)),True),
        ([('>=','x',F(0))],('>','x',F(0)),False),
        ([('or',('>','x',F(0)),('<=','x',F(0)))],'true',True),
        ([('or',('>','x',F(0)),('<=','x',F(0)))],'false',False),
        ([('<=','x','y'),('<=','y','z')],('<=','x','z'),True),
    ]
    # Keep every AST alive: the readonly module deliberately memoizes by id.
    for premises,conclusion,expected in examples:
        assert B.entails([B.literal(x) for x in premises],B.literal(conclusion))==expected
    a=('>','x',F(0));not_a=('<=','x',F(0))
    assert B.literal(a)==-B.literal(not_a)
    assert B.propositional_unsat((B.literal(a),B.literal(not_a)))
    assert not B.propositional_unsat((B.literal(a),))
    failures.append(must_fail('opposite-sign conclusion mutation',lambda:replay('(mp (asserted (<= x 0)) (> x 0))',[('<=','x',F(0))])))
    return {'rejected_invalid_controls':failures,'positive_negative_semantic_controls':10,'status':'PASS'}

def main():
    folder=ROOT/'output/section21/log_pair_relaxation'
    full=assertions(folder/'input.smt2');core=assertions(folder/'core_input.smt2')
    indices=json.loads((folder/'core_indices.json').read_text())
    declarations=[]
    for name in ('input.smt2','core_input.smt2'):
        declared={n[1]:(n[2],n[3]) for n in fm.parse((folder/name).read_text()) if isinstance(n,tuple) and n[0]=='declare-fun'}
        assert all(v==((),'Real') for v in declared.values())
        declarations.append(declared)
    assert declarations[0]==declarations[1] and len(declarations[0])==32
    assert len(indices)==len(core)==484 and len(set(indices))==len(indices)
    assert all(isinstance(i,int) and 0<=i<len(full) for i in indices)
    B=M.Boolean()
    assert [B.literal(full[i]) for i in indices]==[B.literal(c) for c in core]
    assert not Counter(B.literal(c) for c in core)-Counter(B.literal(c) for c in full)
    linkage={'full_assertions':len(full),'core_assertions':len(core),'unique_source_indices':len(set(indices)),'profile_clauses_in_core':sum(i>=len(full)-36 for i in indices),'matching_nullary_Real_declarations':len(declarations[0]),'status':'PASS'}
    print(json.dumps({'phase':'linkage','result':linkage}),flush=True)
    checks=controls();print(json.dumps({'phase':'controls','result':checks}),flush=True)
    replay_result=replay((folder/'core_proof.sexpr').read_text(),core,verbose=True)
    paths=[Path(__file__),SOURCE,ROOT/'output/section18/loglinear/independent_proof_check.py',folder/'input.smt2',folder/'core_input.smt2',folder/'core_indices.json',folder/'core_proof.sexpr']
    result={'status':'PASS','independent_of_z3':True,'scope':'Only exact input-subset linkage and complete proof replay for the saved general-n4 LRA core. Semantic correspondence to the game is a separate audit.','core_linkage':linkage,'controls':checks,'proof':replay_result,'sha256':{str(p.relative_to(ROOT)):sha(p) for p in paths}}
    (OUT/'core_proof_audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)

if __name__=='__main__':main()
