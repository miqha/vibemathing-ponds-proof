"""Check the saved QF_LRA proof against original SMT-LIB assertions without Z3.

Replays all source-to-trace assumptions, Boolean inferences, exact arithmetic
lemmas and the empty clause. It does not prove the model-to-SMT reduction
or make claims for any other population or weight family.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache, reduce
import gzip
import hashlib
import importlib.util
import json
from math import gcd, lcm
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
THEORY = {'bound', 'farkas', 'implied-eq'}
RULES = THEORY | {'rup', 'euf', 'cc', 'comm', 'tseitin'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_module(filename):
    spec = importlib.util.spec_from_file_location(filename[:-3], HERE / filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def parse(line):
    stack = [[]]
    for token in re.findall(r'\(|\)|[^()\s]+', line):
        if token == '(':
            stack.append([])
        elif token == ')':
            require(len(stack) > 1, 'unmatched close')
            node = tuple(stack.pop())
            stack[-1].append(node)
        else:
            stack[-1].append(token)
    require(len(stack) == 1 and len(stack[0]) == 1, 'expected one complete SMT command')
    return stack[0][0]


def commands(lines):
    depth=0
    parts=[]
    for lineno,line in enumerate(lines,1):
        depth+=line.count('(')-line.count(')')
        parts.append(line)
        require(depth>=0,'unmatched parentheses')
        if depth==0:
            yield lineno,parse(' '.join(parts))
            parts.clear()
    require(not parts,'unfinished command')


class Encoding:
    def __init__(self, sink):
        self.sink = sink
        self.nodes = []
        self.node_ids = {}
        self.aliases = {}
        self.real_names = set()
        self.keys = {('true',): 1}
        self.origin = ''
        self.events = Counter()
        self.emit('a', (1,))

    def emit(self, kind, clause):
        self.sink.write(kind + ' ' + ''.join(str(x) + ' ' for x in clause) + '0\n')
        self.events[kind] += 1

    def node(self, expr):
        if isinstance(expr, str):
            if expr.startswith('$'):
                return self.aliases[expr]
            value = expr
        else:
            require(bool(expr), 'empty expression')
            value = (expr[0], *(self.node(child) for child in expr[1:]))
        if value not in self.node_ids:
            self.node_ids[value] = len(self.nodes)
            self.nodes.append(value)
        return self.node_ids[value]

    def view(self, node):
        return self.nodes[node]

    def symbol(self, key):
        if key not in self.keys:
            self.keys[key] = len(self.keys) + 1
        return self.keys[key]

    def conjunction(self, items):
        terms = set(items)
        if -1 in terms or any(-x in terms for x in terms):
            return -1
        terms.discard(1)
        if not terms:
            return 1
        if len(terms) == 1:
            return terms.pop()
        args = tuple(sorted(terms))
        key = ('and', args)
        if key in self.keys:
            return self.keys[key]
        number = self.symbol(key)
        for arg in args:
            self.emit('a', (-number, arg))
        self.emit('a', (number, *(-arg for arg in args)))
        return number

    def disjunction(self, items):
        return -self.conjunction(-i for i in items)

    @cache
    def boolean(self, node):
        value = self.view(node)
        if isinstance(value, str):
            return value in ('true', 'false')
        return value[0] in ('=', '<=', '>=', '<', '>', 'not', 'or', 'and', 'ite', '=>')

    @cache
    def affine(self, node):
        value = self.view(node)
        if isinstance(value, str):
            if value in self.real_names:
                return {value: Fraction(1)}
            c = Fraction(value)
            return {'': c} if c else {}
        op, *args = value
        forms = [self.affine(a) for a in args]
        if op == '*':
            constant = Fraction(1)
            variable = None
            for form in forms:
                if set(form) - {''}:
                    require(variable is None, 'nonlinear multiplication')
                    variable = form
                else:
                    constant *= form.get('', 0)
            return {k: constant*v for k,v in ({'':1} if variable is None else variable).items() if constant*v}
        require(op in ('+', '-') and len(args) >= 1, ('unknown affine expression', value))
        total = Counter()
        for i, form in enumerate(forms):
            sign = -1 if op == '-' and (len(forms) == 1 or i > 0) else 1
            for name, coeff in form.items():
                total[name] += sign * coeff
        return {k:v for k,v in total.items() if v}

    def le(self, left, right):
        terms = {k: left.get(k, 0) - right.get(k, 0) for k in left.keys() | right.keys()}
        terms = {k:v for k,v in terms.items() if v}
        if not terms.keys() - {''}:
            return 1 if terms.get('', 0) <= 0 else -1
        multiple = lcm(*(v.denominator for v in terms.values()))
        integral = sorted((k, int(v*multiple)) for k,v in terms.items())
        factor = reduce(gcd, (abs(v) for _, v in integral))
        return self.symbol(('le', tuple((k, v//factor) for k,v in integral)))

    @cache
    def literal(self, node):
        value = self.view(node)
        if isinstance(value, str):
            require(value in ('false', 'true'), ('undeclared Boolean', value))
            return 1 if value == 'true' else -1
        op, *args = value
        if op == 'not':
            require(len(args) == 1, value)
            return -self.literal(args[0])
        if op in ('or','and'):
            fn = self.disjunction if op == 'or' else self.conjunction
            return fn(self.literal(k) for k in args)
        if op == 'ite':
            require(len(args) == 3, value)
            c,a,b=map(self.literal,args)
            return self.conjunction((self.disjunction((-c,a)),self.disjunction((c,b))))
        if op == '=' and self.boolean(args[0]):
            require(len(args) == 2 and self.boolean(args[1]),value)
            a,b=map(self.literal,args)
            return self.conjunction((self.disjunction((-a,b)),self.disjunction((a,-b))))
        require(op in ('<=','>=','=','>','<') and len(args) == 2, ('unknown comparison', value))
        a,b=map(self.affine,args)
        if op == '=':
            return self.conjunction((self.le(a,b),self.le(b,a)))
        if op in ('>=','<'):
            a,b=b,a
        result=self.le(a,b)
        return result if op in ('<=','>=') else -result


def verify(source, trace, out, mapfile=None):
    stats = Counter()
    with out.open('w') as sink:
        enc = Encoding(sink)
        for line in source.read_text().splitlines():
            cmd,*args = parse(line)
            if cmd == 'declare-const':
                name, sort = args
                require(sort == 'Real' and name not in enc.real_names, 'bad input declaration')
                enc.real_names.add(name)
            elif cmd == 'assert':
                require(len(args)==1,'bad assert')
                enc.emit('a',(enc.literal(enc.node(args[0])),))
                stats['input_assertions'] += 1
            else:
                require((cmd,args) in [('set-logic',['QF_LRA']),('check-sat',[])], ('bad input command',cmd))
        arith = load_module('proof-theory.py').ArithmeticKernel(enc.view,enc.literal)
        euf = load_module('proof-euf.py').EufKernel(enc.view,enc.literal)
        learned = set()
        terminal = False
        prior_events=0
        fp = gzip.open(trace,'rt') if trace.suffix == '.gz' else trace.open()
        locations = mapfile.open('w') if mapfile else None
        trace_reals=set()
        with fp:
            for lineno, command in commands(fp):
                cmd, *args = command
                require(not terminal, 'commands after final empty RUP')
                if cmd == 'declare-fun':
                    name, params, sort = args
                    if sort=='Real':
                        require(params==() and name in enc.real_names and name not in trace_reals, 'bad trace real')
                        trace_reals.add(name)
                    else:
                        require(sort=='Proof' and name in RULES, ('unknown proof constructor',name))
                elif cmd == 'define-const':
                    name,sort,expr=args
                    require(name.startswith('$') and name not in enc.aliases and sort in ('Bool','Real','Proof'),'bad trace definition')
                    enc.aliases[name]=enc.node(expr)
                elif cmd == 'assume':
                    clause=tuple(enc.literal(enc.node(a)) for a in args)
                    enc.emit('r',clause)
                    stats['linked_assumptions'] += 1
                elif cmd == 'del':
                    pass   # Deletion is optional when retaining only checked consequences.
                elif cmd == 'infer':
                    require(bool(args), 'hint missing')
                    ref=enc.node(args.pop()); hint=enc.view(ref)
                    if isinstance(hint,str):
                        name=hint;hargs=()
                    else:
                        name,*hargs=hint
                    require(name in THEORY | {'rup','tseitin','euf'},('unhandled inference',name))
                    if name in THEORY | {'euf'} and ref not in learned:
                        premise=arith.clause(name,hargs) if name in THEORY else euf.clause(hargs)
                        enc.emit('a',premise)
                        learned.add(ref)
                    clause=tuple(enc.literal(enc.node(a)) for a in args)
                    enc.emit('r',clause)
                    stats['infer_'+name]+=1
                    terminal = name=='rup' and not clause
                else:
                    raise ValueError(('unsupported trace command',cmd))
                if locations:
                    count=sum(enc.events.values())
                    if count>prior_events:
                        locations.write(f'{count} {lineno}\n');prior_events=count
        if locations:
            locations.close()
        require(terminal,'missing final empty RUP')
        require(trace_reals==enc.real_names,'trace/source symbols differ')
        stats.update({'boolean_variables':len(enc.keys),'exact_theory_lemmas':len(learned),'stream_checked':enc.events['r'],'stream_assumed':enc.events['a']})
    return dict(stats)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--source',type=Path,default=HERE/'anon-graph-smt/secant-all.smt2')
    ap.add_argument('--trace',type=Path,default=HERE/'proof-trace.smt2.gz')
    ap.add_argument('--rup',type=Path,help='optional prebuilt proof-rup.cpp executable')
    ap.add_argument('--stream',type=Path)
    ap.add_argument('--map',type=Path)
    ap.add_argument('--report',type=Path)
    opt=ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        stream=opt.stream or Path(tmp)/'stream'
        result=verify(opt.source,opt.trace,stream,opt.map)
        executable=opt.rup or Path(tmp)/'proof-rup'
        if opt.rup is None:
            subprocess.run(['c++','-std=c++17','-O2',str(HERE/'proof-rup.cpp'),'-o',str(executable)],check=True)
        proc=subprocess.run([str(executable.resolve()),str(stream)],capture_output=True,text=True)
        if proc.returncode:
            raise RuntimeError(f'RUP check failed: {proc.stdout} {proc.stderr}')
        expected=f"PASS: {result['stream_assumed']} externally checked premises, {result['stream_checked']} RUP clauses; certified empty clause."
        require(proc.stdout.strip()==expected,'RUP completion receipt mismatch')
        result.update({'verdict':'PASS','source_sha256':hashlib.sha256(opt.source.read_bytes()).hexdigest(),'trace_sha256':hashlib.sha256(opt.trace.read_bytes()).hexdigest(),'rup_output':proc.stdout.strip()})
        text=json.dumps(result,indent=2)+'\n'
        if opt.report:
            opt.report.write_text(text)
        print(text,end='')


if __name__=='__main__':
    main()
