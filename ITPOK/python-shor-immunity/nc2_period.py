"""NC-2 finite-model checks: <=2 quadratic roots, trivial stabilizer {0}, flat DFT floor."""

from __future__ import annotations
from dataclasses import dataclass
import math

from dft import dft_1d, probabilities_1d
from protocol_core import verifier_finish
from tiny_circuit import make_square_circuit


@dataclass(frozen=True)
class NC2DishonestResult:
    q: int
    accepting_deltas: tuple[int, ...]
    root_count: int
    stabilizer: tuple[int, ...]
    max_nonzero_freq_prob: float
    theoretical_phase_bound: float


def translational_stabilizer(indicator: list[int]) -> tuple[int, ...]:
    """Return all h in Z_q such that indicator[(x + h) % q] == indicator[x] for every x."""
    q = len(indicator)
    return tuple(h for h in range(q) if all(indicator[(x + h) % q] == indicator[x] for x in range(q)))


def evaluate_dishonest_acceptance(
    q: int,
    bad_direct: list[int],
    u: list[int],
    mu: list[int],
    chi_val: int,
    r0: int,
    r1: int,
    tags: list[int],
) -> NC2DishonestResult:
    """Fix a dishonest prover's commitment and response, then evaluate acceptance over all Delta in F_q.

    For each candidate Delta, k_j = (mu_j + u_j * Delta) mod q is the unique verifier key
    consistent with the prover's fixed share (u, mu).
    """
    circ, targets, _ = make_square_circuit(q)
    chi = [chi_val % q] * len(circ.mul_gates)
    offset = [(bad_direct[j] - u[j]) % q for j in range(circ.d - 1)]

    indicator = []
    accepting = []
    for delta in range(q):
        k = [(mu[j] + u[j] * delta) % q for j in range(circ.d)]
        ok = verifier_finish(circ, delta, k, offset, chi, r0, r1, tags, targets)
        indicator.append(1 if ok else 0)
        if ok:
            accepting.append(delta)

    stab = translational_stabilizer(indicator)

    # Phase-oracle state psi[x] = (-1)^f(x) / sqrt(q) analyzed by 1-D unitary DFT.
    scale = 1.0 / math.sqrt(q)
    phase_state = [(-scale if bit else scale) for bit in indicator]
    probs = probabilities_1d(dft_1d(phase_state))
    max_nonzero_prob = max(probs[1:]) if q > 1 else 0.0
    # At most 2 phase flips alter each nonzero Fourier amplitude by at most 4 / q (probability <= 16 / q^2).
    theoretical_bound = (4.0 / q) ** 2

    return NC2DishonestResult(
        q=q,
        accepting_deltas=tuple(accepting),
        root_count=len(accepting),
        stabilizer=stab,
        max_nonzero_freq_prob=max_nonzero_prob,
        theoretical_phase_bound=theoretical_bound,
    )


def find_dishonest_quadratic_example(q: int) -> NC2DishonestResult:
    """Construct a dishonest commitment with gate error (w0=1, w1=4 != 1^2) that accepts on >= 1 Delta."""
    # bad_direct = [1, 4]: output wire equals target 4, but 1 * 1 != 4 mod q (nonzero quadratic E).
    # Pick u = [0, 0, 0], mu = [0, 0, 0], chi = 1, tags = [0].
    # Then batch(Delta) = (1*Delta)*(1*Delta) - (4*Delta)*Delta = -3 * Delta^2 mod q.
    # Choose r0 = 0, r1 = (-3 * 1) % q so r0 + r1*Delta == -3*Delta^2 has exact roots Delta in {0, 1}.
    u = [0, 0, 0]
    mu = [0, 0, 0]
    chi_val = 1
    r0 = 0
    r1 = (-3) % q
    tags = [0]
    return evaluate_dishonest_acceptance(q, [1, 4 % q], u, mu, chi_val, r0, r1, tags)
