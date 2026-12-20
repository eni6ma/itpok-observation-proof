"""Exhaustive finite-model tests for the Shor-immunity preconditions NC-1, NC-2, NC-3."""

from __future__ import annotations
import itertools
from pathlib import Path
import sys
import unittest

SUITE_ROOT = Path(__file__).resolve().parent.parent
if str(SUITE_ROOT) not in sys.path:
    sys.path.insert(0, str(SUITE_ROOT))

from bounds import verify_small_field_bounds
from dlog_control import CONTROL_ORDER, run_dlog_control
from nc1_views import (
    check_nc1_conditional_fiber,
    check_nc1_full_tape_enumeration,
    check_phi_setup_bijection,
)
from nc2_period import (
    evaluate_dishonest_acceptance,
    find_dishonest_quadratic_example,
)
from nc3_oneshot import DeltaErasedError, OneShotVerifierSession
from protocol_core import (
    KATStream,
    conv_deal,
    eval_witness,
    prover_commit,
    prover_respond,
)
from tiny_circuit import TINY_PRIMES, make_square_circuit


class TestDLogControl(unittest.TestCase):
    def test_shor_dlog_control_recovers_every_secret_mod_7(self) -> None:
        for secret_w in range(CONTROL_ORDER):
            res = run_dlog_control(secret_w)
            self.assertEqual(res.recovered_w, secret_w)
            self.assertEqual(res.stabilizer_size, CONTROL_ORDER)
            self.assertAlmostEqual(res.annihilator_mass, 1.0, places=10)
            self.assertLess(res.off_line_max_prob, 1e-12)
            self.assertAlmostEqual(res.peak_prob, 1.0 / CONTROL_ORDER, places=10)


class TestNC1WitnessIndependentViews(unittest.TestCase):
    def test_phi_setup_bijection_exhaustive(self) -> None:
        self.assertTrue(check_phi_setup_bijection(q=5, d=2))

    def test_full_tape_enumeration_gf5_exact_law_equality(self) -> None:
        res = check_nc1_full_tape_enumeration(q=5, chi_val=1)
        self.assertEqual(res.total_tapes, 5 ** 7)
        self.assertTrue(res.w0_matches_w1)
        self.assertTrue(res.w0_matches_simulator)
        self.assertTrue(res.all_views_accept)

    def test_conditional_fibers_gf5_gf7_gf11(self) -> None:
        for q in TINY_PRIMES:
            delta = 2 % q
            k = (1, 3 % q, 4 % q)
            self.assertTrue(check_nc1_conditional_fiber(q, delta, k, chi_val=2))


class TestNC2QuadraticRootsAndTrivialStabilizer(unittest.TestCase):
    def test_isolated_quadratic_roots_trivial_stabilizer_and_flat_dft(self) -> None:
        for q in TINY_PRIMES:
            res = find_dishonest_quadratic_example(q)
            self.assertEqual(res.root_count, 2)
            self.assertEqual(res.accepting_deltas, (0, 1))
            self.assertEqual(res.stabilizer, (0,))
            self.assertLessEqual(res.max_nonzero_freq_prob, res.theoretical_phase_bound + 1e-12)

    def test_all_dishonest_responses_gf5_have_at_most_two_roots(self) -> None:
        # Fix a false witness wire assignment [1, 4] (1*1 != 4 mod 5) with chi = 1 and u=mu=0.
        # Enumerate every (r0, r1) in GF(5)^2; no dishonest response yields > 2 accepting Deltas.
        q = 5
        for r0, r1 in itertools.product(range(q), repeat=2):
            res = evaluate_dishonest_acceptance(q, [1, 4], [0, 0, 0], [0, 0, 0], 1, r0, r1, [0])
            self.assertLessEqual(res.root_count, 2)
            if res.root_count > 0:
                self.assertEqual(res.stabilizer, (0,))


class TestNC3OneShotDeltaErasure(unittest.TestCase):
    def test_honest_accept_and_second_query_rejected(self) -> None:
        for q in TINY_PRIMES:
            circ, targets, (w0, _) = make_square_circuit(q)
            rng = KATStream(f"nc3-honest-{q}".encode("ascii"))
            (u, mu), (delta, k) = conv_deal(circ, rng)
            dv, vals = eval_witness(circ, w0)
            off = prover_commit(circ, dv, u)
            chi = [1]
            r0, r1, tags = prover_respond(circ, vals, u, mu, chi)

            session = OneShotVerifierSession(circ, delta, k, targets)
            self.assertTrue(session.has_active_delta)
            self.assertTrue(session.verify_once(off, chi, r0, r1, tags))
            self.assertFalse(session.has_active_delta)
            self.assertEqual(session.queries_served, 1)

            with self.assertRaises(DeltaErasedError):
                session.verify_once(off, chi, r0, r1, tags)

    def test_tampered_response_rejected_and_delta_erased(self) -> None:
        for q in TINY_PRIMES:
            circ, targets, (w0, _) = make_square_circuit(q)
            rng = KATStream(f"nc3-tamper-{q}".encode("ascii"))
            (u, mu), (delta, k) = conv_deal(circ, rng)
            dv, vals = eval_witness(circ, w0)
            off = prover_commit(circ, dv, u)
            chi = [1]
            r0, r1, tags = prover_respond(circ, vals, u, mu, chi)

            session = OneShotVerifierSession(circ, delta, k, targets)
            self.assertFalse(session.verify_once(off, chi, (r0 + 1) % q, r1, tags))
            self.assertFalse(session.has_active_delta)
            with self.assertRaises(DeltaErasedError):
                session.verify_once(off, chi, r0, r1, tags)


class TestSmallFieldBounds(unittest.TestCase):
    def test_gf5_minimax_and_gf7_uniformity(self) -> None:
        bounds = verify_small_field_bounds()
        self.assertTrue(bounds["gf5_bound_13_25"])
        self.assertTrue(bounds["gf7_294_mult_49"])


if __name__ == "__main__":
    unittest.main()
