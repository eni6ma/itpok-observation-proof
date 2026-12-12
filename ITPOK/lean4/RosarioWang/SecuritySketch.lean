import RosarioWang.Protocol
import RosarioWang.FiniteProbability

/-!
# RW-Circuit finite security experiments and Lean proof obligations

This module STATES the preliminary security targets. Every `sorry` is an
explicit unfinished proof obligation, not a claim of Lean certification.
The root README lists these obligations and the additional oracle-machine,
random-tape averaging, circuit-compiler, and bit-complexity tasks.

Sample spaces are finite Cartesian products with exact rational counting
probability. Strategies are arbitrary total functions, fixed before setup;
`none` encodes an explicit abort. Infinite computation is outside this finite
model and is addressed separately by the paper's oracle accounting convention.
-/

namespace RosarioWang

open scoped BigOperators

section Knowledge

variable {F : Type*} [Field F] [Fintype F]
variable {n g h : ℕ} {State : Type*}

/-- Equation (21). Q is the FIELD CARDINALITY, not the acceptance probability p. -/
def knowledgeError (F : Type*) [Fintype F] : ℚ :=
  3 / (Fintype.card F : ℚ) - 2 / (Fintype.card F : ℚ) ^ 2

abbrev TrialTape (F : Type*) (d g : ℕ) :=
  F × (ProverTape F d × (Fin g → F))

def trialAccepts (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State)
    (t : TrialTape F (n + g) g) : Prop :=
  runAccepts C P (setupOfTape t.2.1) t.1 t.2.2

/-- No candidate on commit-abort; a later response-abort does not erase a candidate. -/
def trialGood (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State)
    (t : TrialTape F (n + g) g) : Prop :=
  ∃ w, candidate P (setupOfTape t.2.1) = some w ∧ C.Satisfies w

noncomputable def acceptanceProbability (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) : ℚ :=
  finiteProb (TrialTape F (n + g) g) (trialAccepts C P)

noncomputable def extractionProbability (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) : ℚ :=
  finiteProb (TrialTape F (n + g) g) (trialGood C P)

/-- S1: the principal accepted-invalid bound, Equation (23).
    P is universally quantified and has no efficiency restriction. -/
theorem bad_accept_bound (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) :
    finiteProb (TrialTape F (n + g) g)
      (fun t => trialAccepts C P t ∧ ¬ trialGood C P t) ≤ knowledgeError F := by
  -- 1. Fix all prover-side setup and the fixed strategy's own random tape.
  --    Direct offsets and the entire extracted trace are then fixed.
  --    delta is still independent and uniform, by construction of TrialTape.
  -- 2. Reject a commit-abort or response-abort; neither adds accepting mass.
  -- 3. Apply invalid_witness_has_bad_constraint to the actual extracted trace.
  -- 4. A nonzero multiplication residual vector has zero random aggregate
  --    with probability 1/Q (finiteProb_linear_zero).
  --    Otherwise the batch is a nonzero quadratic in delta, with <= 2 roots
  --    (gate_expansion and finiteProb_quadratic_root_le_two).
  -- 5. If all multiplications hold but an output is nonzero, that output's
  --    equation has at most one possible delta. Use 1/Q <= knowledgeError F.
  -- 6. Take the maximum across the DISJOINT bad-trace cases, then average
  --    over setup. Do not add another output penalty to 3/Q - 2/Q^2.
  -- The final response may depend arbitrarily on chi, but not on delta.
  sorry

/-- Equation (25); this proof depends on S1 and the finite probability gap lemma. -/
theorem extraction_gap (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) :
    acceptanceProbability C P - knowledgeError F ≤ extractionProbability C P := by
  exact finiteProb_gap (trialAccepts C P) (trialGood C P) (knowledgeError F)
    (bad_accept_bound C P)

def allTrialsFail (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) (t : ℕ)
    (tapes : Fin t → TrialTape F (n + g) g) : Prop :=
  ∀ i, ¬ trialGood C P (tapes i)

/-- E2: product counting for independent copies of the SAME fixed strategy. -/
theorem fresh_trials_failure (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) (t : ℕ) :
    finiteProb (Fin t → TrialTape F (n + g) g) (allTrialsFail C P t) =
      (1 - extractionProbability C P) ^ t := by
  -- Count independent product fibers, or induct on the number of trials.
  sorry

/-- E3: finite-stock extraction bound, Equation (26). -/
theorem extraction_tail_bound (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State)
    (hgap : knowledgeError F < acceptanceProbability C P) (t : ℕ) :
    finiteProb (Fin t → TrialTape F (n + g) g) (allTrialsFail C P t) ≤
      (1 - acceptanceProbability C P + knowledgeError F) ^ t := by
  -- Combine fresh_trials_failure, extraction_gap, and 0 <= Pr <= 1.
  sorry

/-- Survival sum used under the positive-gap and summability hypothesis.
    A real-valued `tsum` is not an unconditional extended expectation: for a
    nonsummable series Lean assigns it zero. E4 establishes summability in the
    intended case; E5 identifies the sum with an oracle execution counter. -/
noncomputable def expectedQuerySurvivalSum (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) : ℝ :=
  ∑' t : ℕ,
    (finiteProb (Fin t → TrialTape F (n + g) g) (allTrialsFail C P t) : ℝ)

/-- E4: geometric-series obligation for Equation (26). -/
theorem expected_queries_bound (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State)
    (hgap : knowledgeError F < acceptanceProbability C P) :
    expectedQuerySurvivalSum C P ≤
      1 / ((acceptanceProbability C P - knowledgeError F : ℚ) : ℝ) := by
  -- Positive gap implies positive per-trial success and summable tails.
  -- Sum the geometric series, then use extraction_gap.
  sorry

end Knowledge

section Simulation

variable {F : Type*} [Field F] [Fintype F]
variable {n g h : ℕ}

/-- Original setup and all protocol messages. Verifier coins and auxiliary data
    are fixed in the strategy; an arbitrary postprocessor below records its
    entire resulting private computation, including modified local key copies. -/
structure ProtocolView (F : Type*) (d g h : ℕ) where
  original : VerifierSetup F d
  offsets : Fin d → F
  challenge : Option (Fin g → F)
  response : Option (Response F h)

abbrev VerifierChoice (F : Type*) (d g : ℕ) :=
  VerifierSetup F d → (Fin d → F) → Option (Fin g → F)

abbrev MaskTape (F : Type*) (d : ℕ) := (Fin d → F) × F

/-- Real prover shares conditional on the original verifier setup. -/
def conditionedSetup (vs : VerifierSetup F (n + g))
    (t : MaskTape F (n + g)) : ProverSetup F (n + g) :=
  ⟨t.1, fun j => vs.key j - t.1 j * vs.delta,
    t.2, vs.keyStar - t.2 * vs.delta⟩

def realViewAtSetup (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) (t : MaskTape F (n + g)) : ProtocolView F (n + g) g h :=
  let ps := conditionedSetup vs t
  let offsets := honestOffsets C ps w
  match choose vs offsets with
  | none => ⟨vs, offsets, none, none⟩
  | some chi => ⟨vs, offsets, some chi, some (honestResponse C ps w chi)⟩

/-- The simulator takes NO witness. `t.1` is uniform offsets; `t.2` is the
    uniformly sampled second batch response. The original setup is retained. -/
def simulatedViewAtSetup (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (choose : VerifierChoice F (n + g) g)
    (t : MaskTape F (n + g)) : ProtocolView F (n + g) g h :=
  let offsets := t.1
  match choose vs offsets with
  | none => ⟨vs, offsets, none, none⟩
  | some chi =>
    let r : Response F h :=
      ⟨simulateU vs.delta (verifierBatch C vs offsets chi) t.2, t.2,
        fun ell => (C.output ell).key vs.delta (updatedKeys vs offsets)⟩
    ⟨vs, offsets, some chi, some r⟩

/-- Witness-dependent proof reparameterization; NOT an algorithm the simulator runs. -/
def realToSimTape (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) (t : MaskTape F (n + g)) : MaskTape F (n + g) :=
  let ps := conditionedSetup vs t
  let offsets := honestOffsets C ps w
  match choose vs offsets with
  | none => (offsets, t.2)
  | some chi => (offsets, (honestResponse C ps w chi).vMsg)

def simToRealTape (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) (t : MaskTape F (n + g)) : MaskTape F (n + g) :=
  let masks := fun j => C.evalTrace w j - t.1 j
  match choose vs t.1 with
  | none => (masks, t.2)
  | some chi =>
    let base := conditionedSetup vs (masks, 0)
    (masks, t.2 - (honestResponse C base w chi).vMsg)

/-- Z1a/Z1b: the triangular mask/response change of variables.
    Abort keeps the unused blinding coordinate unchanged. -/
def simulationTapeEquiv (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) : MaskTape F (n + g) ≃ MaskTape F (n + g) where
  toFun := realToSimTape C vs choose w
  invFun := simToRealTape C vs choose w
  left_inv := by
    -- Recover every u = v - offset; then cancel the chosen S1 translation.
    -- Split on the ACTUAL challenge chosen from original setup and offsets.
    sorry
  right_inv := by
    -- Same cancellation in the reverse order, including the abort branch.
    sorry

/-- Z2: equality of the actual response and affine-line simulator response. -/
theorem views_match_under_reparameterization (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) (hw : C.Satisfies w) (t : MaskTape F (n + g)) :
    realViewAtSetup C vs choose w t =
      simulatedViewAtSetup C vs choose (simulationTapeEquiv C vs choose w t) := by
  -- The offsets/challenge agree by definition. For some chi, use the honest
  -- batch identity and zero outputs. This also works at delta = 0.
  -- For none, both responses are absent.
  sorry

/-- Equation (30), conditional on ORIGINAL verifier setup. This declaration
    depends on Z1a/Z1b/Z2; it is a target composition, not a completed certificate. -/
theorem perfect_view_simulation (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) (hw : C.Satisfies w) :
    finiteLawEq (realViewAtSetup C vs choose w) (simulatedViewAtSetup C vs choose) := by
  exact finiteLawEq_of_equiv (simulationTapeEquiv C vs choose w)
    (views_match_under_reparameterization C vs choose w hw)

/-- The verifier may record any private computation, not only public messages.
    Original coins/auxiliary input are fixed here; randomized lifting is Z4. -/
theorem perfect_full_view_simulation {View : Type*}
    (C : NormalizedCircuit F n g h) (vs : VerifierSetup F (n + g))
    (choose : VerifierChoice F (n + g) g) (w : Fin n → F)
    (hw : C.Satisfies w) (post : ProtocolView F (n + g) g h → View) :
    finiteLawEq (fun t => post (realViewAtSetup C vs choose w t))
      (fun t => post (simulatedViewAtSetup C vs choose t)) := by
  intro event
  exact perfect_view_simulation C vs choose w hw (fun v => event (post v))

end Simulation

/-!
Additional declared obligations (no fictitious theorem is supplied here):

Z0. Prove that uniform original verifier keys followed by conditionedSetup is
    exactly the joint setup law of Section 3.1 (counting / setup bijection).
Z4. Average fixed-setup/fixed-coin identities over the actual setup and any
    admissible verifier random-tape / auxiliary-input distribution.
S2. Average the pointwise prover bound over arbitrary independent prover tapes.
E5. Connect fresh-copy oracle execution to the finite product experiments,
    almost-sure termination, and the tail-sum expected query count.
E6. Bound extractor field operations and bit cost for a concrete representation.
C0. Build NormalizedCircuit from an acyclic public circuit and prove its laws.
G1. Compile geometric/range constraints and prove the intended relation matches.

In particular no custom axiom asserts that RW is an IT-PoK, and no theorem
concludes full machine-checked IT-PoK security from the existence of this file.
-/

end RosarioWang
