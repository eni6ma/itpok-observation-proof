# Rosario–Wang: Preliminary Lean 4 Proof Sketch

## A formalization companion to the Version 2.2 white paper

**Prepared:** December 11, 2026  
**Target construction:** RW-Circuit, designated verifier, input-independent correlated randomness  
**Deliverable:** Lean-oriented pseudocode, typed experiments, candidate algebraic proof scripts, and an explicit formalization plan

This document records the historical sketch. The [current package README](README.md) identifies the checked theorems and the remaining model boundaries.

## 1. The affirmative proof target

The Lean development targets the paper's constructive knowledge argument: the extractor emulates the correlation functionality, recovers the private inputs from the actual submitted offsets, checks the public relation, and repeats fresh executions until a valid witness is obtained. The same protocol has an exact simulator for the designated verifier's complete view.

The principal targets are:

$$
\Pr[\operatorname{Accept}\land\neg R_{\mathcal C}(x,w_E)]
\le \kappa_Q,
\qquad
\kappa_Q=\frac{3}{Q}-\frac{2}{Q^2}.
\tag{L1}
$$

$$
p>\kappa_Q
\quad\Longrightarrow\quad
\Pr[\text{eventual valid extraction}]=1,
\qquad
\mathbb E[Q_E]\le\frac{1}{p-\kappa_Q}.
\tag{L2}
$$

$$
\operatorname{Law}(\operatorname{View}_{V^*}^{\mathrm{real}})
=\operatorname{Law}(\operatorname{View}_{V^*}^{\mathrm{sim}}).
\tag{L3}
$$

The proof sketch follows the current circuit construction. The private input vector is the witness for a public relation. The offline initializer receives a capacity and delivers correlations; it does not receive the witness. The actual verifier receives complementary keys. Geometry enters through the public circuit's constraints.

**Formalization status.** The package is preliminary Lean 4 / Mathlib source. It supplies explicit algebraic proof scripts and marks unfinished proof bodies with `sorry`. It has not been compiled because the preparation environment had no Lean toolchain. Consequently, the presence of a theorem declaration is a formalization target until its proof and dependencies have been checked. The file inventory records this status precisely.

## 2. Proof architecture

The development separates deterministic identities, protocol interpretation, finite probability, and interactive execution. This prevents a familiar failure in a security formalization: proving a correct identity while leaving the security experiment ambiguous.

```mermaid
flowchart TD
    A["Setup and public circuit"] --> B["Authentication identities"]
    B --> C["Perfect completeness"]
    B --> D["Accepted-invalid bound"]
    D --> E["Extraction gap and repetition"]
    B --> F["Simulation bijection"]
    F --> G["Equality of full views"]
```

| Layer | Source | Main result |
|:--|:--|:--|
| Algebra | `Algebra.lean` | Exact authenticated-wire, gate, batch, and simulation identities. |
| Protocol | `Protocol.lean` | Typed setup and message flow; actual offsets define an extracted candidate. |
| Probability | `FiniteProbability.lean` | Finite uniform counting; linear and quadratic counting targets. |
| Security | `SecuritySketch.lean` | Knowledge-soundness, extraction, and simulation theorem targets. |
| Audit entry | `RosarioWang.lean` | Dependency inspection using `#print axioms`. |

Lean and Mathlib already support field algebra and polynomial root reasoning. The official polynomial library provides nonzero-polynomial root membership and degree/cardinality bounds; those are the appropriate foundations for the quadratic argument [D2]. The preliminary code uses a small project-local finite-probability definition to make every sample space visible.

## 3. The model expressed through types

Let `F` be a finite field. There are `n` private inputs, `g` multiplication outputs, and `h` required zero outputs. The direct rows number `n + g`. A further row is reserved for batch blinding.

The prover setup is separate from the verifier setup:

```lean
structure ProverSetup (F : Type*) (d : Nat) where
  u       : Fin d → F
  mu      : Fin d → F
  uStar   : F
  muStar  : F

structure VerifierSetup (F : Type*) (d : Nat) where
  delta   : F
  key     : Fin d → F
  keyStar : F
```

The initializer samples each coordinate independently and uniformly and sets:

$$
k_j=\mu_j+u_j\Delta,
\qquad k_*=\mu_*+u_*\Delta.
\tag{L4}
$$

An arbitrary prover is represented by a commitment function and a continuation. It can carry an unrestricted private state, and the model places no computation-time bound on its functions:

```lean
structure ProverStrategy (F : Type*) (d g h : Nat)
    (State : Type*) where
  commit : ProverSetup F d → Option ((Fin d → F) × State)
  respond : ProverSetup F d → State → (Fin g → F) →
    Option (Response F h)
```

The continuation receives the challenge only after the commitment has been fixed. Neither function receives the secret key or verifier keys. `none` represents an explicit abort or rejected canonical format. A later response abort does not erase a witness candidate already determined by complete offsets.

The quantifier order matters as much as the types. The public statement, initial strategy, auxiliary state, and any fixed prover random tape are chosen before fresh setup. Otherwise a function closure could contain a sampled key despite its apparent argument list. The complete randomized theorem averages the fixed-tape bound over admissible independent tapes; that lift is recorded as an explicit task.

### 3.1 Circuit semantics

`NormalizedCircuit` represents each multiplication input and required output as an affine expression in the direct rows. It supplies a deterministic evaluator and three structural laws:

1. The evaluated trace contains the supplied private inputs.
2. The evaluated trace satisfies all multiplication gates.
3. Any gate-consistent trace equals evaluation on its own private inputs.

These laws must be constructed from a public acyclic circuit. They are compiler obligations. They contain no soundness, extraction, or privacy assumption. A false claimed trace remains possible; its inconsistency is the object of the soundness proof.

The relation is `C.Satisfies w`: evaluate the public circuit on `w` and require every designated output to be zero. Public input data can be incorporated into the public coefficients and constants. Domain, range, and encoding checks belong to this same circuit.

## 4. Deterministic algebra already expressed as proof scripts

For an actual submitted offset `d`, recovery is `u + d`. The corresponding verifier key updates correctly even when the offset was chosen maliciously:

```lean
theorem update_authKey (delta mu u d : F) :
    updateKey delta (authKey delta mu u) d =
      authKey delta mu (extractValue u d) := by
  dsimp [updateKey, authKey, extractValue]
  ring
```

The theorem expands to `mu + u*delta + d*delta = mu + (u+d)*delta`. It does not assume that the claimant used the honest offset algorithm. For an honest value `v`, another script proves `extractValue u (v-u) = v`.

The multiplication identity retains the residual of a possibly incorrect gate:

$$
\begin{aligned}
K_aK_b-K_c\Delta
&=A_0+A_1\Delta+e\Delta^2,\\
A_0&=\mu_a\mu_b,\\
A_1&=a\mu_b+b\mu_a-\mu_c,\\
e&=ab-c.
\end{aligned}
\tag{L5}
$$

The corresponding Lean proof is a field/ring identity:

```lean
theorem gate_expansion (delta a b c muA muB muC : F) :
    gateB delta
      (authKey delta muA a)
      (authKey delta muB b)
      (authKey delta muC c) =
    gateA0 muA muB + gateA1 a b muA muB muC * delta +
      gateResidual a b c * delta ^ 2 := by
  dsimp [gateB, authKey, gateA0, gateA1, gateResidual]
  ring
```

The algebra module also supplies scripts for affine authentication, correct zero-output openings, batch completeness, the uniqueness of a key permitting inconsistent openings, and the simulator's affine equation. These identities are useful over a general commutative ring; finite-field assumptions enter the counting arguments.

## 5. The knowledge-soundness experiment

The finite experiment samples a global key, all prover-side setup pairs, and a challenge vector from a Cartesian product. Every factor is uniform. A deterministic strategy is fixed before that product is sampled. Sampling all independent randomness in one mathematical product has the same law as the sequential online experiment; the strategy's interface enforces which coordinates are available at each stage.

For a nonempty finite sample space, the probability definition is:

$$
\operatorname{finiteProb}_\Omega(E)
=\frac{|\{\omega\in\Omega:E(\omega)\}|}{|\Omega|}.
\tag{L6}
$$

It returns an exact rational number. This layer formalizes neither empirical frequencies nor floating-point approximations.

The central target is stated against every typed prover strategy:

```lean
theorem bad_accept_bound (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) :
    finiteProb (TrialTape F (n + g) g)
      (fun t => trialAccepts C P t ∧ ¬ trialGood C P t)
      ≤ knowledgeError F := by
  -- S1: conditioning, residual split, root counting, and averaging.
  sorry
```

`trialGood` requires an actual candidate from a completed commitment and satisfaction of the public relation. It never creates a default candidate after an abort. `trialAccepts` interprets the actual messages and the honest verifier's complete predicate.

The proof proceeds in two disjoint cases. If a multiplication is incorrect, the nonzero residual vector has random aggregate zero with probability exactly `1/Q`. Otherwise the verifier checks a genuine quadratic in the still-uniform secret key, so at most two key values can satisfy it. This yields `1/Q + (1-1/Q)*(2/Q)`. If all multiplications are correct but a required output is nonzero, that output imposes a nonconstant linear equation on the key, giving at most `1/Q`.

The case bounds are maximized before averaging; an additional output-error term is unnecessary. The code records the result as the joint accepted-invalid bound. It does not assert that every accepted transcript is valid or that the knowledge error is zero.

## 6. Universal extraction pseudocode

The extractor uses the same algorithm for every claimant. Its access is the explicitly modeled ability to emulate honest setup, execute fresh independent copies with the same initial public context and claimant strategy, and read the actual messages.

```text
EXTRACT(C, P*, auxiliary_baseline):
    repeat:
        create one fresh independent copy of P*
        sample fresh delta, direct correlation pairs, and blinding pair
        deliver only the designated prover shares to P*

        commitment := receive P*'s entire offset vector
        if commitment is malformed or aborted:
            continue

        assigned_trace[j] := u[j] + commitment.offset[j]
        candidate := the private-input part of assigned_trace

        sample a fresh uniform challenge vector
        complete the single straight-line interaction

        if public_relation(C, candidate) holds:
            return candidate
```

The final public-relation test is decisive. A candidate may be returned even if the final proof is rejected or the claimant aborts its final response. This can only increase extraction success relative to accepted valid trials. The finite model treats an explicit response abort as a returned event; unbounded internal running time is charged through the separate oracle accounting convention.

The `extractTrial_valid` script states that every returned candidate satisfies the relation. The probability argument then gives a per-trial success probability `s` with `s >= p - kappa`. Independent repetitions imply:

$$
\Pr[Q_E>t]=(1-s)^t
\le(1-p+\kappa_Q)^t.
\tag{L7}
$$

Summing the survival probabilities gives `1/s`, bounded by `1/(p-kappa)`. The source states finite-trial product counting, the tail bound, and the survival-sum inequality separately. Connecting that survival sum to the expected execution count of an explicit interactive-machine model remains task E5. Polynomial field-operation and bit-cost accounting remains E6. Neither is replaced by an empty runtime claim.

## 7. Full verifier-view simulation pseudocode

The simulator receives the original verifier setup from the simulator interface, or produces that setup by sampling its exact marginal law. It retains those original values even if the malicious verifier later edits its private copies.

```text
SIMULATE(C, original_verifier_setup, V*, auxiliary_baseline):
    sample every direct offset uniformly and independently
    send offsets to the actual verifier strategy
    obtain the challenge that strategy actually chooses

    if the challenge is publicly rejected or the verifier aborts:
        reproduce that branch and its complete view
        stop

    derive updated direct and affine keys from ORIGINAL setup
    compute Wver using the actual challenge
    sample Vmsg uniformly from the field
    U := Wver - Vmsg * delta
    tau[ell] := the derived key of required zero output ell

    send (U, Vmsg, tau) to the verifier
    run its actual remaining private computation
    return its complete view
```

There is no witness argument to `simulatedViewAtSetup`. In Lean, the equality target first conditions on the original verifier setup and fixed verifier behavior:

```lean
theorem perfect_view_simulation
    (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g))
    (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) (hw : C.Satisfies w) :
    finiteLawEq (realViewAtSetup C vs choose w)
      (simulatedViewAtSetup C vs choose) := by
  exact finiteLawEq_of_equiv (simulationTapeEquiv C vs choose w)
    (views_match_under_reparameterization C vs choose w hw)
```

This short final composition depends on the explicitly unfinished bijection and matching-view lemmas. It becomes a checked result only when those dependencies are proved and checked.

### 7.1 The simulation bijection

Conditional on original keys, the real randomness is the vector of direct masks `u` and the blinding value `uStar`. The simulated randomness is the vector of offsets and the free response `Vmsg`. For the fixed honest trace `v`, the change of variables is triangular:

$$
d=v-u,
\qquad
V_{\mathrm{msg}}=S_1(d,w)+u_*,
\qquad
u=v-d,
\qquad
u_*=V_{\mathrm{msg}}-S_1(d,w).
\tag{L8}
$$

Once the offsets are fixed, the verifier's actual challenge is fixed, even if it depends on its secret keys and offsets. Therefore the second change of variables is still a translation. The proof bijection may use the fixed witness; the simulator does not. If the verifier aborts, the bijection leaves the unused blinding coordinate unchanged.

The two finite sample spaces have identical event counts under this bijection. The honest batch equation supplies exactly the simulator's first response; valid zero outputs supply exactly its output openings. The argument includes `delta = 0`.

`perfect_full_view_simulation` then permits any deterministic postprocessing of original setup and messages, including the verifier's private computations, altered local keys, and final decisions. Fixing all verifier coins represents a deterministic strategy. The lift over coins and admissible auxiliary inputs is task Z4. Auxiliary information may correlate with the witness, while fresh setup remains independent of that baseline.

## 8. Geometric-relation extension

The generic security theorem applies once the intended geometric predicate is compiled into the public circuit. The next concrete compiler obligation is to instantiate `NormalizedCircuit` with the paper's range and three-frame constraints and prove equivalence with the intended rank/label relation.

For the structured schedule, a useful independent integer lemma is the injectivity of the three labels. With `0 <= a < 50050`, write `v = a / 715`, `d = a % 715`, `s = d / 70`, and `t = d % 70`; the labels are `v`, `(v+s) % 70`, `(v+t) % 70`. Recover `s` and `t` by modular differences and reconstruct `a = 715*v + 70*s + t`.

```text
GEOMETRIC COMPILER OBLIGATIONS:
    prove each label lies in Fin 70
    prove the three-label map is injective on Fin 50050
    prove every single-frame fiber has exactly 715 elements
    prove the arithmetic circuit enforces the same integer relation
    prove all range constraints prevent field wraparound
    construct the circuit's evaluator and trace-uniqueness proofs
```

For natural-number pseudocode, compute a modular difference as `(label + 70 - v) % 70`, rather than using truncated subtraction directly. For the field embedding, carry the paper's characteristic and range conditions explicitly. A generic field-algebra theorem by itself does not certify an integer lookup encoding. This extension changes the relation supplied to the generic protocol; it does not change the extractor or simulator.

## 9. Explicit proof obligations

| ID | Obligation | Present representation |
|:--|:--|:--|
| C0 | Construct normalized circuits from acyclic circuit syntax and prove semantic laws. | Documented compiler task. |
| C1 | Compose authenticated-wire and batch identities into end-to-end completeness. | One `sorry` in the protocol module. |
| F1 | Count the zero fiber of a nonzero linear form. | One `sorry`. |
| F2 | Bound roots of a nonzero quadratic and normalize by field size. | One `sorry`. |
| F3 | Derive the event-probability gap from a joint bad-event bound. | One `sorry`. |
| S1 | Prove the accepted-invalid bound under the actual strategy interface. | One `sorry`. |
| S2 | Lift the fixed-strategy/tape reasoning to general admissible prover randomness. | Documented execution-model task. |
| E1 | Every extracted return satisfies the public relation. | Explicit candidate proof script. |
| E2 | Count failed independent repetitions. | One `sorry`. |
| E3 | Derive the finite-trial tail inequality. | One `sorry`. |
| E4 | Sum the tails and prove the inverse-gap expectation bound. | One `sorry`. |
| E5 | Relate the finite products and survival sum to fresh-copy oracle execution and almost-sure termination. | Documented execution-model task. |
| E6 | Establish extractor field-operation and bit complexity for a concrete circuit representation. | Documented complexity task. |
| Z0 | Establish the equivalent joint setup law used for conditional simulation. | Documented counting task. |
| Z1a/Z1b | Prove the two inverse laws of the triangular simulation map. | Two `sorry` bodies. |
| Z2 | Prove pointwise equality of real and simulated views under that map. | One `sorry`. |
| Z4 | Average over original setup, verifier coins, and permitted baseline distributions. | Documented probability-model task. |
| G1 | Prove geometric compiler correctness and range conditions. | Documented concrete-relation task. |

There are eleven deliberately admitted proof bodies in the supplied source. The algebra module has none. This count excludes comments and is independently reproduced by the source-audit script.

## 10. Validation sequence

The companion supplies a candidate pinned project: Lean `v4.19.0` with Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`, verified as the Mathlib `v4.19.0` tag. Compilation against that environment remains pending. Fixed pins prevent later API changes from silently changing the development environment. Start with the algebra module, then compile the protocol definitions, finite-probability layer, and security targets. The README supplies the build commands.

The order for discharging obligations is C0/C1, F1–F3, S1, E2–E6, and Z0–Z4; the geometric compiler can proceed independently after its interface is fixed. First obtain an elaborating development, then remove all proof admissions, then check exported theorem dependencies. `#print axioms` exposes transitive dependencies, including `sorryAx` from an unfinished proof. A theorem can depend on an admission even when its own body contains no `sorry` [D1].

The final semantic review must verify that the theorem's input interfaces, auxiliary-input rules, reset permissions, public relation, and complete-view definition match the paper. A proof checker verifies the stated theorem; identifying the intended security statement remains part of formalization review [D1].

No benchmark result, source inventory, or finite arithmetic experiment substitutes for this step. The present source inventory reports files, theorem counts, explicit holes, local imports, and compiler availability. It does not report successful Lean checking.

## Public documentation

- **[D1]** Lean Language Reference, *Validating a Lean Proof*. https://lean-lang.org/doc/reference/latest/ValidatingProofs/
- **[D2]** Mathlib documentation, *Algebra.Polynomial.Roots*. https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Roots.html
- **[D3]** Mathlib documentation, *Data.Fintype.Card*. https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/Card.html
- **[D4]** Mathlib documentation, *Algebra.BigOperators.Group.Finset.Defs*. https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Defs.html

The mathematical definitions and protocol details needed to understand this sketch are included above and in the source modules. The equation references preserved from Version 2.1 in Version 2.2 are navigation aids, not additional formal assumptions.
