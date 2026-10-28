"""Tests for the pruning of idempotent operators.

`LenConstraints` drops the choice f(a, ..., a) of an idempotent operator f
because the instruction can be replaced by a.  `Func.is_idempotent`
decides idempotency with the total semantics, the semantics programs are
verified with.  The pruning must not drop all-constant operands (they are
different constants) and must not drop f(a, a) if a cannot stand where
the instruction's result is used (different non-terminals).

Run as a script:

    python test/test_idempotent.py
"""
import contextlib
import io
import os
import sys
from io import StringIO

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from z3 import *

from synth.spec import Func, Task
from synth.oplib import Bl
from synth.synth_n import LenCegis, LenConstraints
from util.sygus import SyGuS

x, y = BitVecs('x y', 8)
a, b = Ints('a b')

def test_is_idempotent():
    assert Func('and', x & y).is_idempotent
    assert Func('umin', If(ULE(x, y), x, y)).is_idempotent
    assert not Func('xor', x ^ y).is_idempotent
    assert not Func('add', x + y).is_idempotent

def test_result_sort_differs():
    # used to raise a sort mismatch
    assert not Func('ult', ULT(x, y)).is_idempotent
    assert not Func('zext', ZeroExt(8, x)).is_idempotent

def test_precondition_is_ignored():
    # idempotent only because the precondition excludes a == b
    f = Func('pre', If(a == b, a + 1, a), precond=a != b)
    assert not f.is_idempotent

def choices(ops, n_insns):
    task = Task(Func('f', And(Bool('p'), Bool('q'))), ops,
                max_const=None, const_map=None)
    name, f = next(iter(task.funcs.items()))
    with contextlib.redirect_stdout(io.StringIO()):
        c = LenConstraints(LenCegis(), name, f, n_insns)
    return set((ch.prod.op.name, ch.args) for ch in c.choices)

def test_equal_operands_are_pruned():
    cs = choices({ Bl.and2: None, Bl.xor2: None }, 1)
    assert ('and2', (0, 0)) not in cs and ('and2', (1, 1)) not in cs, cs
    assert ('and2', (0, 1)) in cs, cs
    # xor is not idempotent
    assert ('xor2', (0, 0)) in cs, cs

def test_constant_operands_are_kept():
    cs = choices({ Bl.and2: None }, 1)
    assert ('and2', (-1, -1)) in cs, cs

# (bvand x x) is the only program: x is in B but not in Start
GRAMMAR = """
(set-logic BV)
(synth-fun f ((x (_ BitVec 8))) (_ BitVec 8)
  ((Start (_ BitVec 8)) (B (_ BitVec 8)))
  ((Start (_ BitVec 8) ((bvand B B)))
   (B (_ BitVec 8) (x))))
(declare-var x (_ BitVec 8))
(constraint (= (f x) x))
(check-synth)
"""

def test_other_non_terminal_is_kept():
    p = SyGuS('test').read_problem(StringIO(GRAMMAR))
    with contextlib.redirect_stdout(io.StringIO()):
        prgs, _ = LenCegis(size_range=(0, 3)).synth_prgs(p)
    assert prgs is not None and len(prgs['f'].insns) == 1, prgs

def main():
    tests = [ (n, f) for n, f in sorted(globals().items())
                if n.startswith('test_') and callable(f) ]
    for name, f in tests:
        print(name)
        f()
        print('  ok')
    print(f'{len(tests)} tests passed')

if __name__ == '__main__':
    main()
