"""NC-3 finite-model check: classical byte-basis parsing and pre-verdict Delta erasure."""

from __future__ import annotations

from protocol_core import Circuit, verifier_finish


class DeltaErasedError(RuntimeError):
    """Raised when a caller attempts a second query against a retired Delta session."""


class OneShotVerifierSession:
    """Single-use designated verifier enforcing q = 1 and pre-verdict Delta erasure."""

    def __init__(self, circ: Circuit, delta: int, k: list[int], targets: list[int]) -> None:
        self._circ = circ
        self._delta: int | None = int(delta) % circ.q
        self._k: list[int] | None = [int(x) % circ.q for x in k]
        self._targets = [int(t) % circ.q for t in targets]
        self.retired = False
        self.queries_served = 0

    @property
    def has_active_delta(self) -> bool:
        return (not self.retired) and (self._delta is not None)

    def verify_once(
        self,
        offset: list[int],
        chi: list[int],
        r0: int,
        r1: int,
        tags: list[int],
    ) -> bool:
        """Parse classical integer fields, evaluate the check, erase Delta, then return verdict."""
        if self.retired or self._delta is None or self._k is None:
            raise DeltaErasedError("DELTA_ERASED: session already consumed; q = 1 enforced")

        # Classical byte-basis boundary: force definite integer residues modulo q.
        q = self._circ.q
        off_c = [int(x) % q for x in offset]
        chi_c = [int(x) % q for x in chi]
        r0_c = int(r0) % q
        r1_c = int(r1) % q
        tags_c = [int(x) % q for x in tags]

        delta_local = self._delta
        k_local = self._k
        try:
            verdict = verifier_finish(
                self._circ,
                delta_local,
                k_local,
                off_c,
                chi_c,
                r0_c,
                r1_c,
                tags_c,
                self._targets,
            )
        finally:
            # Erase Delta and verifier keys before returning the verdict.
            self._delta = None
            self._k = None
            self.retired = True
            self.queries_served += 1
        return verdict
