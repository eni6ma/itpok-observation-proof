"""In-memory tiny-field RW-S6 circuit constructors over prime fields {5, 7, 11}."""

from __future__ import annotations
import hashlib

from protocol_core import Circuit, eval_witness

TINY_PRIMES = (5, 7, 11)


def make_square_circuit(q: int) -> tuple[Circuit, list[int], tuple[list[int], list[int]]]:
    """Build the 1-multiplication circuit x * x = 4 (mod q) with two distinct witnesses.

    The relation R_q(4) = {2, q - 2} has two distinct satisfying witnesses for every
    prime q >= 5, with d = num_inputs + len(mul_gates) + 1 = 3.
    """
    if q not in TINY_PRIMES:
        raise ValueError(f"unsupported tiny prime {q}; expected one of {TINY_PRIMES}")
    ops = [("I", 0), ("M", 0, 0)]
    mul_gates = [(0, 0, 1)]
    outputs = [1]
    width = (q.bit_length() + 7) // 8
    tag = f"tiny-square-q{q}".encode("ascii")
    circ = Circuit(
        q=q,
        width=width,
        field_name=f"GF({q})",
        profile="tiny-square",
        sha256_hex=hashlib.sha256(tag).hexdigest(),
        num_inputs=1,
        ops=ops,
        mul_gates=mul_gates,
        bools=[],
        digest=[1],
        outputs=outputs,
        d=1 + len(mul_gates) + 1,
    )
    target = [4 % q]
    w0 = [2 % q]
    w1 = [(q - 2) % q]
    assert w0 != w1
    assert eval_witness(circ, w0)[1][1] == target[0]
    assert eval_witness(circ, w1)[1][1] == target[0]
    return circ, target, (w0, w1)
