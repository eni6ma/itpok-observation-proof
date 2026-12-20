"""NC-1 exhaustive finite-model checks: Phi_setup bijection and witness-independent views."""

from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
import itertools

from protocol_core import (
    Circuit,
    eval_witness,
    prover_commit,
    prover_respond,
    traverse,
    verifier_finish,
)
from tiny_circuit import make_square_circuit


@dataclass(frozen=True)
class NC1ExhaustiveResult:
    q: int
    total_tapes: int
    distinct_views: int
    w0_matches_w1: bool
    w0_matches_simulator: bool
    all_views_accept: bool


def _sim_view_from_tape(
    circ: Circuit,
    targets: list[int],
    delta: int,
    chi: list[int],
    wk_dir: tuple[int, ...],
    offset: tuple[int, ...],
    k_star: int,
    r1: int,
):
    q = circ.q
    wkey = traverse(circ, list(wk_dir), delta)
    batch = (
        k_star
        + sum(ci * (wkey[a] * wkey[b] - wkey[c] * delta) for ci, (a, b, c) in zip(chi, circ.mul_gates))
    ) % q
    k = tuple((wk_dir[j] - offset[j] * delta) % q for j in range(circ.d - 1)) + (k_star,)
    r0 = (batch - r1 * delta) % q
    tags = tuple((wkey[z] - targets[l] * delta) % q for l, z in enumerate(circ.outputs))
    return (delta, k, offset, tuple(chi), r0, r1, tags)


def check_nc1_full_tape_enumeration(q: int = 5, chi_val: int = 1) -> NC1ExhaustiveResult:
    """Exhaustively enumerate all Q^(2d+1) setup tapes on GF(q) and compare exact view laws.

    For q = 5 and d = 3, |Omega_deal| = 5^7 = 78,125 tapes.
    """
    circ, targets, (w0, w1) = make_square_circuit(q)
    chi = [chi_val % q] * len(circ.mul_gates)
    dv0, vals0 = eval_witness(circ, w0)
    dv1, vals1 = eval_witness(circ, w1)

    views_w0: Counter = Counter()
    views_w1: Counter = Counter()
    views_sim: Counter = Counter()
    all_accept = True

    d = circ.d
    total = 0
    for delta in range(q):
        for u_tup in itertools.product(range(q), repeat=d):
            u = list(u_tup)
            off0 = tuple(prover_commit(circ, dv0, u))
            off1 = tuple(prover_commit(circ, dv1, u))
            for mu_tup in itertools.product(range(q), repeat=d):
                mu = list(mu_tup)
                k = tuple((mu[j] + u[j] * delta) % q for j in range(d))
                r0_0, r1_0, tags0 = prover_respond(circ, vals0, u, mu, chi)
                r0_1, r1_1, tags1 = prover_respond(circ, vals1, u, mu, chi)
                v0 = (delta, k, off0, tuple(chi), r0_0, r1_0, tuple(tags0))
                v1 = (delta, k, off1, tuple(chi), r0_1, r1_1, tuple(tags1))
                views_w0[v0] += 1
                views_w1[v1] += 1
                if total < 250:
                    # Spot-check acceptance on the first 250 tapes (and full simulator below).
                    if not verifier_finish(circ, delta, list(k), list(off0), chi, r0_0, r1_0, tags0, targets):
                        all_accept = False
                total += 1

    # Exhaustive witness-free simulator enumeration over all Q^(2d+1) simulator tapes.
    for delta in range(q):
        for wk_dir in itertools.product(range(q), repeat=d - 1):
            for offset in itertools.product(range(q), repeat=d - 1):
                for k_star in range(q):
                    for r1 in range(q):
                        sv = _sim_view_from_tape(circ, targets, delta, chi, wk_dir, offset, k_star, r1)
                        views_sim[sv] += 1

    # Verify every distinct view in the support passes verifier_finish.
    for delta, k, off, chi_t, r0, r1, tags in views_w0:
        if not verifier_finish(circ, delta, list(k), list(off), list(chi_t), r0, r1, list(tags), targets):
            all_accept = False

    return NC1ExhaustiveResult(
        q=q,
        total_tapes=total,
        distinct_views=len(views_w0),
        w0_matches_w1=(views_w0 == views_w1),
        w0_matches_simulator=(views_w0 == views_sim),
        all_views_accept=all_accept,
    )


def check_nc1_conditional_fiber(q: int, delta: int, k: tuple[int, ...], chi_val: int = 1) -> bool:
    """Enumerate all Q^d prover mask tuples u conditioned on verifier share (delta, k)."""
    circ, targets, (w0, w1) = make_square_circuit(q)
    if len(k) != circ.d:
        raise ValueError("k length must equal circ.d")
    chi = [chi_val % q] * len(circ.mul_gates)
    dv0, vals0 = eval_witness(circ, w0)
    dv1, vals1 = eval_witness(circ, w1)

    c0: Counter = Counter()
    c1: Counter = Counter()
    csim: Counter = Counter()

    for u_tup in itertools.product(range(q), repeat=circ.d):
        u = list(u_tup)
        mu = [(k[j] - u[j] * delta) % q for j in range(circ.d)]
        off0 = tuple(prover_commit(circ, dv0, u))
        off1 = tuple(prover_commit(circ, dv1, u))
        r0_0, r1_0, tags0 = prover_respond(circ, vals0, u, mu, chi)
        r0_1, r1_1, tags1 = prover_respond(circ, vals1, u, mu, chi)
        c0[(delta, k, off0, tuple(chi), r0_0, r1_0, tuple(tags0))] += 1
        c1[(delta, k, off1, tuple(chi), r0_1, r1_1, tuple(tags1))] += 1

    # Conditional on fixed (delta, k), the simulator samples offset in F_q^(d-1) and r1 in F_q.
    for offset in itertools.product(range(q), repeat=circ.d - 1):
        wk_dir = tuple((k[j] + offset[j] * delta) % q for j in range(circ.d - 1))
        for r1 in range(q):
            sv = _sim_view_from_tape(circ, targets, delta, chi, wk_dir, offset, k[circ.d - 1], r1)
            csim[sv] += 1

    return c0 == c1 == csim


def check_phi_setup_bijection(q: int = 5, d: int = 2) -> bool:
    """Exhaustively check that Phi_setup(delta, u, mu) = ((delta, mu + u*delta), u) is bijective."""
    seen = set()
    total = 0
    for delta in range(q):
        for u in itertools.product(range(q), repeat=d):
            for mu in itertools.product(range(q), repeat=d):
                k = tuple((mu[j] + u[j] * delta) % q for j in range(d))
                img = ((delta, k), u)
                seen.add(img)
                total += 1
    return len(seen) == total == q ** (2 * d + 1)
