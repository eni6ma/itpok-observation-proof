import RosarioWang.SecuritySketch

/-!
# Designated-verifier primitive interface and conformance

The interface consumes a normalized arithmetic circuit. The security statements
concern the typed protocol and the modeled setup, not network framing,
provisioning infrastructure, or the separate public proof backend.
-/

namespace RosarioWang

universe u

def verifyDecision {F : Type*} [CommRing F] [DecidableEq F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (vs : VerifierSetup F (n + g))
    (offsets : Fin (n + g) → F) (chi : Fin g → F) (r : Response F h) : Bool :=
  decide (r.uMsg + r.vMsg * vs.delta = verifierBatch C vs offsets chi) &&
    (List.finRange h).all (fun ell =>
      decide ((C.output ell).key vs.delta (updatedKeys vs offsets) = r.tau ell))

theorem verifyDecision_iff {F : Type*} [CommRing F] [DecidableEq F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (vs : VerifierSetup F (n + g))
    (offsets : Fin (n + g) → F) (chi : Fin g → F) (r : Response F h) :
    verifyDecision C vs offsets chi r = true ↔ verifierAccepts C vs offsets chi r := by
  simp [verifyDecision, verifierAccepts, batchAccepts, List.all_eq_true]

def extractFromOffsets {F : Type*} [CommRing F] [DecidableEq F] {n g h : ℕ}
    (C : NormalizedCircuit F n g h) (ps : ProverSetup F (n + g))
    (offsets : Fin (n + g) → F) : Option (Fin n → F) :=
  let w := readInputs (extractedTrace ps offsets)
  if (List.finRange h).all (fun ell => decide ((C.output ell).eval (C.evalTrace w) = 0))
  then some w else none

theorem extractFromOffsets_eq_trial {F : Type*} [CommRing F] [DecidableEq F] {n g h : ℕ}
    {State : Type*} (C : NormalizedCircuit F n g h) (P : ProverStrategy F (n + g) g h State)
    (ps : ProverSetup F (n + g)) (offsets : Fin (n + g) → F) (st : State)
    (hc : P.commit ps = some (offsets, st)) :
    extractFromOffsets C ps offsets = extractTrial C P ps := by
  have h : ((List.finRange h).all (fun ell =>
      decide ((C.output ell).eval (C.evalTrace (readInputs (extractedTrace ps offsets))) = 0))) =
      true ↔ C.Satisfies (readInputs (extractedTrace ps offsets)) := by
    simp [List.all_eq_true, NormalizedCircuit.Satisfies]
  by_cases hw : C.Satisfies (readInputs (extractedTrace ps offsets))
  · simp [extractFromOffsets, h.mpr hw, extractTrial, candidate, hc, hw]
  · have hf := fun ht => hw (h.mp ht)
    simp only [extractFromOffsets, if_neg hf, extractTrial, candidate, hc, if_neg hw]

theorem trialGood_iff_extractor {F : Type*} [Field F] [Fintype F] {n g h : ℕ}
    {State : Type*} (C : NormalizedCircuit F n g h) (P : ProverStrategy F (n + g) g h State)
    (t : TrialTape F (n + g) g) :
    trialGood C P t ↔ ∃ w, extractTrial C P (setupOfTape t.2.1) = some w := by
  classical
  unfold trialGood extractTrial
  split
  next hc => simp [hc]
  next w hc =>
    by_cases hw : C.Satisfies w <;> simp [hc, hw]

/-- This contract is reusable for any supplied circuit and any fixed classical strategy.
    Knowledge concerns the actual checked extractor, not an existential proof field. -/
theorem native_primitive_contract {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n g h : ℕ} (C : NormalizedCircuit F n g h) :
    (∀ ps delta w chi, C.Satisfies w →
      verifyDecision C (verifierSetup delta ps) (honestOffsets C ps w) chi
        (honestResponse C ps w chi) = true) ∧
    (∀ (State : Type u) (P : ProverStrategy F (n + g) g h State),
      acceptanceProbability C P - knowledgeError F ≤
        finiteProb (TrialTape F (n + g) g)
          (fun t => ∃ w, extractTrial C P (setupOfTape t.2.1) = some w)) ∧
    (∀ vs choose w, C.Satisfies w →
      finiteLawEq (realViewAtSetup C vs choose w) (simulatedViewAtSetup C vs choose)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ps delta w chi hw
    exact (verifyDecision_iff _ _ _ _ _).mpr (protocol_complete C ps delta w hw chi)
  · intro State P
    have he := finiteProb_congr (fun t => trialGood_iff_extractor C P t)
    change extractionProbability C P = _ at he
    rw [← he]
    exact extraction_gap C P
  · intro vs choose w hw
    exact perfect_view_simulation C vs choose w hw

/-- The native theorem applies to a profile only after its relation is identified
    with the circuit predicate. The same decoded witness satisfies all three parts. -/
theorem extracted_profile_witness {F : Type*} [Field F] {n g h : ℕ} {State Witness : Type*}
    (C : NormalizedCircuit F n g h) (decode : (Fin n → F) → Witness)
    (enrolled context : Witness → Prop) (projection : ℕ → Witness → Prop) (rounds : ℕ)
    (profile : ∀ w, C.Satisfies w ↔ enrolled (decode w) ∧ context (decode w) ∧
      ∀ i < rounds, projection i (decode w))
    (P : ProverStrategy F (n + g) g h State) (ps : ProverSetup F (n + g))
    (w : Fin n → F) (hw : extractTrial C P ps = some w) :
    enrolled (decode w) ∧ context (decode w) ∧ ∀ i < rounds, projection i (decode w) :=
  (profile w).mp (extractTrial_valid C P ps w hw)

namespace Conformance

abbrev F := ZMod 17

def xForm : AffineForm F 2 := ⟨0, ![1, 0]⟩
def zForm : AffineForm F 2 := ⟨-9, ![0, 1]⟩

theorem xForm_eval (v : Fin 2 → F) : xForm.eval v = v 0 := by
  simp [xForm, AffineForm.eval, weightedSum, Fin.sum_univ_two]

def squareCircuit : NormalizedCircuit F 1 1 1 where
  left := fun _ => xForm
  right := fun _ => xForm
  output := fun _ => zForm
  evalTrace := fun w => ![w 0, w 0 * w 0]
  eval_inputs := by
    intro w
    funext j
    fin_cases j
    rfl
  eval_gates := by
    intro w i
    fin_cases i
    simp [xForm_eval, gateIndex]
  trace_unique := by
    intro v hv
    have h := hv 0
    change xForm.eval v * xForm.eval v = v 1 at h
    rw [xForm_eval] at h
    funext j
    fin_cases j
    · rfl
    · exact h.symm

def sampleSetup : ProverSetup F 2 := ⟨![5, 6], ![7, 2], 8, 3⟩
def sampleOffsets : Fin 2 → F := honestOffsets squareCircuit sampleSetup ![3]
def sampleResponse : Response F 1 := honestResponse squareCircuit sampleSetup ![3] ![2]

theorem offsets_match : sampleOffsets 0 = 15 ∧ sampleOffsets 1 = 3 := by decide

theorem response_matches :
    sampleResponse.uMsg = 16 ∧ sampleResponse.vMsg = 3 ∧ sampleResponse.tau 0 = 2 := by decide

theorem verifier_accepts :
    verifyDecision squareCircuit (verifierSetup 4 sampleSetup) sampleOffsets ![2]
      sampleResponse = true := by decide

theorem altered_tag_rejected :
    verifyDecision squareCircuit (verifierSetup 4 sampleSetup) sampleOffsets ![2]
      { sampleResponse with tau := ![3] } = false := by decide

theorem altered_batch_rejected :
    verifyDecision squareCircuit (verifierSetup 4 sampleSetup) sampleOffsets ![2]
      { sampleResponse with uMsg := 0 } = false := by decide

theorem recovered_input : (extractedTrace sampleSetup sampleOffsets) 0 = 3 := by decide

theorem extractor_returns_valid_input :
    (extractFromOffsets squareCircuit sampleSetup sampleOffsets).map (fun w => w 0) = some 3 :=
  by decide

end Conformance
end RosarioWang
