# Rosario-Wang RW-S6 Finite-Model Shor-Immunity Experiment

This directory contains a self-contained Python standard-library suite built on the vendored `RW-S6` algebraic engine (`protocol_core.py`). Its tests evaluate finite-field models over prime fields `GF(5)`, `GF(7)`, and `GF(11)` and contrast them with a discrete-logarithm Fourier control on `Z_7 x Z_7`.

Related artifacts:

- [USAGE.md](USAGE.md): quickstart commands, expected pass output, and links
- [Immunity of Information-Theoretic Proof of Knowledge from Quantum Shor HSP Attacks](../whitepaper/ROSARIO_WANG_Quantum_Period_Finding_Immunity.pdf)
- [Lean 4 package](../lean4/README.md)
- [Python source on GitHub](https://github.com/eni6ma/itpok-observation-proof/tree/main/ITPOK/python-shor-immunity)
- [Lean 4 source on GitHub](https://github.com/eni6ma/itpok-observation-proof/tree/main/ITPOK/lean4)
- [Python validation evidence](validation/)

## Scope and claim boundary

- Python exhaustively checks finite algebraic negations of the three Shor/abelian-HSP preconditions (`NC-1`, `NC-2`, and `NC-3`) on small prime fields, paired with a discrete-logarithm DFT control that recovers the secret from the dual annihilator line.
- The companion Lean 4 package in `../lean4/` kernel-checks the corresponding finite-field theorems, including witness-free simulation, the `3/Q - 2/Q^2` knowledge-error bound, and the classical Shor-precondition lemmas in `RosarioWang/ShorClassical.lean`.
- Production fields `Q1 = 2^130 - 5` and `Q2 = 2^194 - 33` inherit the same finite-field identities; this suite does not simulate quantum circuits at production scale and does not execute Shor's algorithm on a quantum computer against `Q1`.

## Modules and checked properties

| Module | Checked mechanism | Observable gate |
| :--- | :--- | :--- |
| `dlog_control.py` | Positive control: `f(a, b) = g^a * Y^(-b) mod 29` on `Z_7 x Z_7` | Exact unitary 2-D DFT concentrates mass `1.0` on `H_w^perp` and recovers every secret `w` in `{0..6}` |
| `nc1_views.py` | `NC-1`: `Phi_setup` bijection and full-tape enumeration (`5^7 = 78,125` tapes on `GF(5)`) plus conditional fibers on `GF(5)`, `GF(7)`, `GF(11)` | Empirical verifier-view laws for two distinct satisfying witnesses match identically and match the witness-free simulator |
| `nc2_period.py` | `NC-2`: dishonest commitment acceptance indicator across all `Delta` in `GF(q)` | At most `2` accepting `Delta` values, trivial translational stabilizer `{0}`, and nonzero-frequency phase-oracle DFT probabilities bounded by `(4/q)^2` |
| `nc3_oneshot.py` | `NC-3`: classical integer parsing and pre-verdict `Delta` erasure (`q = 1`) | Honest first query accepts, tampered response rejects, and any second query against the retired session raises `DeltaErasedError` |
| `bounds.py` | Existing small-field combinatorial gates from `protocol_core.py` | `gf5_bound_13_25` (`max_hits == 65`) and `gf7_294_mult_49` (`294` keys, multiplicity `49`) |

## Reproduction

```bash
chmod +x verify.sh
./verify.sh
```

Or directly via `unittest`:

```bash
python3 -m unittest discover -s tests -v
```

See [USAGE.md](USAGE.md) for the expected `[PASS]` line, Lean 4 check commands, and links to the published paper and source trees.
