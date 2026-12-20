import RosarioWang.Protocol
import RosarioWang.FiniteProbability

/-!
# RW-Circuit finite security experiments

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

private theorem fixed_bad_bound (C : NormalizedCircuit F n g h)
    (ps : ProverSetup F (n + g)) (offsets : Fin (n + g) → F)
    (respond : (Fin g → F) → Option (Response F h))
    (bad : ¬ C.Satisfies (readInputs (extractedTrace ps offsets))) :
    finiteProb ((Fin g → F) × F) (fun x =>
      match respond x.1 with
      | none => False
      | some r => verifierAccepts C (verifierSetup x.2 ps) offsets x.1 r) ≤ knowledgeError F := by
  classical
  let q : ℚ := Fintype.card F
  have hq : (1 : ℚ) < q := by
    change (1 : ℚ) < (Fintype.card F : ℚ)
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hk : knowledgeError F = 1 / q + (1 - 1 / q) * (2 / q) := by
    change 3 / q - 2 / q ^ 2 = _
    ring
  have hk1 : 1 / q ≤ knowledgeError F := by
    rw [hk]
    have h : 0 ≤ (1 - 1 / q) * (2 / q) :=
      mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hq0).mpr (by linarith))) (by positivity)
    linarith
  let v := extractedTrace ps offsets
  let residual := fun i => gateResidual ((C.left i).eval v) ((C.right i).eval v)
    (v (gateIndex i))
  let A := fun (chi : Fin g → F) (delta : F) =>
    match respond chi with
    | none => False
    | some r => verifierAccepts C (verifierSetup delta ps) offsets chi r
  change finiteProb ((Fin g → F) × F) (fun x => A x.1 x.2) ≤ _
  by_cases he : ∃ i, residual i ≠ 0
  · let E := fun chi : Fin g → F => weightedSum Finset.univ chi residual
    let b := fun chi => if E chi = 0 then (1 : ℚ) else 2 / q
    refine (finiteProb_prod_le A b ?_).trans ?_
    · intro chi
      by_cases hz : E chi = 0
      · simpa only [b, if_pos hz] using finiteProb_le_one (A chi)
      · simp only [b, if_neg hz]
        cases hr : respond chi with
        | none =>
          simpa only [A, hr, finiteProb_false] using (by positivity : 0 ≤ 2 / q)
        | some r =>
          let a0 := fun i => gateA0 ((C.left i).mask ps.mu) ((C.right i).mask ps.mu)
          let a1 := fun i => gateA1 ((C.left i).eval v) ((C.right i).eval v)
            ((C.left i).mask ps.mu) ((C.right i).mask ps.mu) (ps.mu (gateIndex i))
          let poly := fun delta => E chi * delta ^ 2 +
            (batchV Finset.univ chi a1 ps.uStar - r.vMsg) * delta +
              (batchU Finset.univ chi a0 ps.muStar - r.uMsg) = 0
          refine (finiteProb_mono (A := A chi) (B := poly) ?_).trans
            (finiteProb_quadratic_root_le_two _ _ _ hz)
          intro delta hx
          have hv : verifierAccepts C (verifierSetup delta ps) offsets chi r := by
            simpa only [A, hr] using hx
          have hb := hv.1
          change r.uMsg + r.vMsg * delta =
            verifierBatch C (verifierSetup delta ps) offsets chi at hb
          rw [verifierBatch_expansion] at hb
          change r.uMsg + r.vMsg * delta =
            batchU Finset.univ chi a0 ps.muStar + batchV Finset.univ chi a1 ps.uStar * delta +
              E chi * delta ^ 2 at hb
          dsimp only [poly]
          linear_combination -hb
    · have hp : finiteProb (Fin g → F) (fun chi => E chi = 0) = 1 / q :=
        finiteProb_linear_zero residual he
      change (∑ chi : Fin g → F, if E chi = 0 then (1 : ℚ) else 2 / q) /
        Fintype.card (Fin g → F) ≤ _
      rw [finiteProb_avg_ite (fun chi => E chi = 0), hp, hk, mul_one]
  · have ho : ∃ ell, (C.output ell).eval v ≠ 0 := by
      rcases invalid_witness_has_bad_constraint C v bad with hg | hg
      · obtain ⟨i, hi⟩ := hg
        exact (he ⟨i, fun hz => hi ((gateResidual_eq_zero_iff _ _ _).mp hz)⟩).elim
      · exact hg
    obtain ⟨ell, hz⟩ := ho
    refine (finiteProb_prod_le A (fun _ => 1 / q) ?_).trans ?_
    · intro chi
      cases hr : respond chi with
      | none => simpa only [A, hr, finiteProb_false] using (by positivity : 0 ≤ 1 / q)
      | some r =>
        let root := (r.tau ell - (C.output ell).mask ps.mu) / (C.output ell).eval v
        refine (finiteProb_mono (A := A chi) (B := fun delta => delta = root) ?_).trans
          (finiteProb_singleton root).le
        intro delta hx
        have hv : verifierAccepts C (verifierSetup delta ps) offsets chi r := by
          simpa only [A, hr] using hx
        have ht := hv.2 ell
        change (C.output ell).key delta (updatedKeys (verifierSetup delta ps) offsets) =
          r.tau ell at ht
        rw [outputKey_expansion] at ht
        change (C.output ell).mask ps.mu + (C.output ell).eval v * delta = r.tau ell at ht
        change delta = (r.tau ell - (C.output ell).mask ps.mu) / (C.output ell).eval v
        apply (eq_div_iff hz).mpr
        linear_combination ht
    · simpa [Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero] using hk1

set_option maxHeartbeats 600000 in
/-- S1: the accepted-invalid probability for any fixed classical strategy. -/
theorem bad_accept_bound (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) :
    finiteProb (TrialTape F (n + g) g)
      (fun t => trialAccepts C P t ∧ ¬ trialGood C P t) ≤ knowledgeError F := by
  classical
  have hk0 : 0 ≤ knowledgeError F := by
    have hq : (1 : ℚ) < (Fintype.card F : ℚ) := by
      exact_mod_cast (Fintype.one_lt_card (α := F))
    let q : ℚ := Fintype.card F
    change 1 < q at hq
    have hq0 : 0 < q := by linarith
    change 0 ≤ 3 / q - 2 / q ^ 2
    have hf : 3 / q - 2 / q ^ 2 = (3 * q - 2) / q ^ 2 := by
      field_simp
      ring
    rw [hf]
    exact div_nonneg (by linarith) (sq_nonneg _)
  let e : (ProverTape F (n + g) × ((Fin g → F) × F)) ≃ TrialTape F (n + g) g :=
    ⟨fun x => (x.2.2, x.1, x.2.1), fun x => (x.2.1, x.2.2, x.1),
      fun _ => rfl, fun _ => rfl⟩
  let event := fun (t : ProverTape F (n + g)) (x : (Fin g → F) × F) =>
    runAccepts C P (setupOfTape t) x.2 x.1 ∧
      ¬ ∃ w, candidate P (setupOfTape t) = some w ∧ C.Satisfies w
  have he := finiteProb_equiv e (fun t => trialAccepts C P t ∧ ¬ trialGood C P t)
  refine he.symm.le.trans ((finiteProb_prod_le event (fun _ => knowledgeError F) ?_).trans ?_)
  · intro t
    let ps := setupOfTape t
    change finiteProb ((Fin g → F) × F)
      (fun x => runAccepts C P ps x.2 x.1 ∧
        ¬ ∃ w, candidate P ps = some w ∧ C.Satisfies w) ≤ _
    cases hc : P.commit ps with
    | none => simpa [runAccepts, hc, finiteProb_false] using hk0
    | some commit =>
      obtain ⟨offsets, st⟩ := commit
      let v := extractedTrace ps offsets
      by_cases good : C.Satisfies (readInputs v)
      · have hg : ∃ w, candidate P ps = some w ∧ C.Satisfies w :=
          ⟨readInputs v, by simp [candidate, hc, v], good⟩
        simpa [hg, finiteProb_false] using hk0
      · have hb : ∀ w, candidate P ps = some w → ¬ C.Satisfies w := by
          intro w hw
          have heq : readInputs v = w := by simpa [candidate, hc, v] using hw
          exact heq ▸ good
        have hn : ¬ ∃ w, candidate P ps = some w ∧ C.Satisfies w := by
          rintro ⟨w, hw, hs⟩
          exact hb w hw hs
        simpa only [runAccepts, hc, hn, not_false_eq_true, and_true] using
          fixed_bad_bound C ps offsets (P.respond ps st) good
  · simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero]

/-- Equation (25); this proof depends on S1 and the finite probability gap lemma. -/
theorem extraction_gap (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) :
    acceptanceProbability C P - knowledgeError F ≤ extractionProbability C P := by
  exact finiteProb_gap (trialAccepts C P) (trialGood C P) (knowledgeError F)
    (bad_accept_bound C P)

/-- The claimant may sample an independent finite uniform seed before the trial. -/
theorem seeded_extraction_gap {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (C : NormalizedCircuit F n g h) (P : Seed → ProverStrategy F (n + g) g h State) :
    finiteProb (Seed × TrialTape F (n + g) g) (fun t => trialAccepts C (P t.1) t.2) -
        knowledgeError F ≤
      finiteProb (Seed × TrialTape F (n + g) g) (fun t => trialGood C (P t.1) t.2) := by
  apply finiteProb_gap
  refine (finiteProb_prod_le
    (fun s t => trialAccepts C (P s) t ∧ ¬ trialGood C (P s) t)
    (fun _ => knowledgeError F) (fun s => bad_accept_bound C (P s))).trans ?_
  simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero]

def allTrialsFail (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) (t : ℕ)
    (tapes : Fin t → TrialTape F (n + g) g) : Prop :=
  ∀ i, ¬ trialGood C P (tapes i)

/-- E2: product counting for independent copies of the SAME fixed strategy. -/
theorem fresh_trials_failure (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State) (t : ℕ) :
    finiteProb (Fin t → TrialTape F (n + g) g) (allTrialsFail C P t) =
      (1 - extractionProbability C P) ^ t := by
  unfold allTrialsFail
  rw [finiteProb_pi (fun t => ¬ trialGood C P t), finiteProb_compl]
  rfl

/-- E3: finite-stock extraction bound, Equation (26). -/
theorem extraction_tail_bound (C : NormalizedCircuit F n g h)
    (P : ProverStrategy F (n + g) g h State)
    (_hgap : knowledgeError F < acceptanceProbability C P) (t : ℕ) :
    finiteProb (Fin t → TrialTape F (n + g) g) (allTrialsFail C P t) ≤
      (1 - acceptanceProbability C P + knowledgeError F) ^ t := by
  rw [fresh_trials_failure]
  have hg := extraction_gap C P
  have hp := finiteProb_le_one (trialGood C P)
  change extractionProbability C P ≤ 1 at hp
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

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
  have hg := extraction_gap C P
  have hp := finiteProb_le_one (trialGood C P)
  change extractionProbability C P ≤ 1 at hp
  have hpos : 0 < extractionProbability C P := by linarith
  have hprob : (0 : ℝ) < extractionProbability C P := by exact_mod_cast hpos
  have hle : (extractionProbability C P : ℝ) ≤ 1 := by exact_mod_cast hp
  have hgap' : (0 : ℝ) < ((acceptanceProbability C P - knowledgeError F : ℚ) : ℝ) := by
    exact_mod_cast (sub_pos.mpr hgap)
  have hg' : ((acceptanceProbability C P - knowledgeError F : ℚ) : ℝ) ≤
      extractionProbability C P := by exact_mod_cast hg
  unfold expectedQuerySurvivalSum
  simp_rw [fresh_trials_failure, Rat.cast_pow, Rat.cast_sub, Rat.cast_one]
  rw [tsum_geometric_of_lt_one (by linarith) (by linarith)]
  rw [show (1 : ℝ) - (1 - (extractionProbability C P : ℝ)) =
    extractionProbability C P by ring, ← one_div]
  simpa only [Rat.cast_sub] using one_div_le_one_div_of_le hgap' hg'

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

omit [Fintype F] in
theorem conditionedSetup_reconstruct (vs : VerifierSetup F (n + g))
    (t : MaskTape F (n + g)) :
    verifierSetup vs.delta (conditionedSetup vs t) = vs := by
  cases vs
  simp [verifierSetup, conditionedSetup, authKey]

abbrev VerifierTape (F : Type*) (d : ℕ) := F × ((Fin d → F) × F)

def verifierOfTape (t : VerifierTape F (n + g)) : VerifierSetup F (n + g) :=
  ⟨t.1, t.2.1, t.2.2⟩

/-- The initializer's tapes and the original verifier share paired with independent
    prover masks are two bijective descriptions of the same uniform experiment. -/
def setupTapeEquiv (d : ℕ) :
    (F × ProverTape F d) ≃ (VerifierTape F d × MaskTape F d) where
  toFun := fun t =>
    let ps := setupOfTape t.2
    let vs := verifierSetup t.1 ps
    ((vs.delta, vs.key, vs.keyStar), ps.u, ps.uStar)
  invFun := fun t =>
    let delta := t.1.1
    let u := t.2.1
    let uStar := t.2.2
    (delta, (u, fun j => t.1.2.1 j - u j * delta), uStar, t.1.2.2 - uStar * delta)
  left_inv := by
    rintro ⟨delta, ⟨u, mu⟩, uStar, muStar⟩
    simp [setupOfTape, verifierSetup, authKey]
  right_inv := by
    rintro ⟨⟨delta, k, kStar⟩, u, uStar⟩
    simp [setupOfTape, verifierSetup, authKey]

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

omit [Fintype F] in
private theorem conditioned_vMsg (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (w : Fin n → F) (chi : Fin g → F)
    (m : Fin (n + g) → F) (s : F) :
    (honestResponse C (conditionedSetup vs (m, s)) w chi).vMsg =
      (honestResponse C (conditionedSetup vs (m, 0)) w chi).vMsg + s := by
  simp [honestResponse, conditionedSetup, batchV]

/-- Z1a/Z1b: the triangular mask/response change of variables.
    Abort keeps the unused blinding coordinate unchanged. -/
def simulationTapeEquiv (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) : MaskTape F (n + g) ≃ MaskTape F (n + g) where
  toFun := realToSimTape C vs choose w
  invFun := simToRealTape C vs choose w
  left_inv := by
    rintro ⟨m, s⟩
    let o : Fin (n + g) → F := fun j => C.evalTrace w j - m j
    have hm : (fun j => C.evalTrace w j - o j) = m := by
      funext j
      simp [o]
    have hoff : honestOffsets C (conditionedSetup vs (m, s)) w = o := rfl
    cases hc : choose vs o with
    | none => simp [realToSimTape, simToRealTape, hoff, hc, hm]
    | some chi =>
      simp only [realToSimTape, simToRealTape, hoff, hc, hm]
      rw [conditioned_vMsg C vs w chi m s, add_sub_cancel_left]
  right_inv := by
    rintro ⟨o, v⟩
    let m : Fin (n + g) → F := fun j => C.evalTrace w j - o j
    have hoff (s : F) : honestOffsets C (conditionedSetup vs (m, s)) w = o := by
      funext j
      simp [honestOffsets, conditionedSetup, maskedOffset, m]
    cases hc : choose vs o with
    | none =>
      change realToSimTape C vs choose w (simToRealTape C vs choose w (o, v)) = (o, v)
      simp only [simToRealTape, hc]
      change realToSimTape C vs choose w (m, v) = (o, v)
      simp only [realToSimTape, hoff, hc]
    | some chi =>
      change realToSimTape C vs choose w (simToRealTape C vs choose w (o, v)) = (o, v)
      simp only [simToRealTape, hc]
      change realToSimTape C vs choose w
        (m, v - (honestResponse C (conditionedSetup vs (m, 0)) w chi).vMsg) = (o, v)
      simp only [realToSimTape, hoff, hc]
      rw [conditioned_vMsg, add_comm _ (v - _), sub_add_cancel]

omit [Fintype F] in
/-- Z2: equality of the actual response and affine-line simulator response. -/
theorem views_match_under_reparameterization (C : NormalizedCircuit F n g h)
    (vs : VerifierSetup F (n + g)) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) (hw : C.Satisfies w) (t : MaskTape F (n + g)) :
    realViewAtSetup C vs choose w t =
      simulatedViewAtSetup C vs choose (simulationTapeEquiv C vs choose w t) := by
  let ps := conditionedSetup vs t
  let o := honestOffsets C ps w
  change realViewAtSetup C vs choose w t =
    simulatedViewAtSetup C vs choose (realToSimTape C vs choose w t)
  cases hc : choose vs o with
  | none => simp [realViewAtSetup, realToSimTape, simulatedViewAtSetup, ps, o, hc]
  | some chi =>
    have ha := protocol_complete C ps vs.delta w hw chi
    have hvs : verifierSetup vs.delta ps = vs := conditionedSetup_reconstruct vs t
    rw [hvs] at ha
    let r := honestResponse C ps w chi
    have hu : r.uMsg = simulateU vs.delta (verifierBatch C vs o chi) r.vMsg :=
      accepting_pair_determined _ _ _ _ ha.1
    have ht : r.tau = fun ell => (C.output ell).key vs.delta (updatedKeys vs o) :=
      funext (fun ell => (ha.2 ell).symm)
    have hr : r = ⟨simulateU vs.delta (verifierBatch C vs o chi) r.vMsg, r.vMsg,
        fun ell => (C.output ell).key vs.delta (updatedKeys vs o)⟩ := by
      generalize r = r' at hu ht ⊢
      rcases r' with ⟨u, v, t'⟩
      simp only [Response.mk.injEq, true_and, and_true]
      exact ⟨hu, ht⟩
    change (match choose vs o with
      | none => ⟨vs, o, none, none⟩
      | some chi => ⟨vs, o, some chi, some (honestResponse C ps w chi)⟩) =
        simulatedViewAtSetup C vs choose (match choose vs o with
          | none => (o, t.2)
          | some chi => (o, (honestResponse C ps w chi).vMsg))
    rw [hc]
    change (⟨vs, o, some chi, some r⟩ : ProtocolView F (n + g) g h) =
      simulatedViewAtSetup C vs choose (o, r.vMsg)
    simp only [simulatedViewAtSetup, hc]
    exact congrArg (fun r => (⟨vs, o, some chi, some r⟩ : ProtocolView F (n + g) g h)) hr

/-- Equation (30), conditional on the original verifier setup. -/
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

/-- Exact law of the modeled view when the initializer is sampled as specified.
    The simulator receives no witness, and the verifier selects its challenge
    or abort using its original share and the submitted offsets. -/
theorem full_setup_view_simulation {View : Type*}
    (C : NormalizedCircuit F n g h) (choose : VerifierChoice F (n + g) g)
    (w : Fin n → F) (hw : C.Satisfies w) (post : ProtocolView F (n + g) g h → View) :
    finiteLawEq
      (fun t : F × ProverTape F (n + g) =>
        let ps := setupOfTape t.2
        let vs := verifierSetup t.1 ps
        let o := honestOffsets C ps w
        post (match choose vs o with
          | none => ⟨vs, o, none, none⟩
          | some chi => ⟨vs, o, some chi, some (honestResponse C ps w chi)⟩))
      (fun t : VerifierTape F (n + g) × MaskTape F (n + g) =>
        post (simulatedViewAtSetup C (verifierOfTape t.1) choose t.2)) := by
  let e : (VerifierTape F (n + g) × MaskTape F (n + g)) ≃
      (VerifierTape F (n + g) × MaskTape F (n + g)) :=
    ⟨fun t => (t.1, simulationTapeEquiv C (verifierOfTape t.1) choose w t.2),
      fun t => (t.1, (simulationTapeEquiv C (verifierOfTape t.1) choose w).symm t.2),
      fun t => Prod.ext rfl ((simulationTapeEquiv C (verifierOfTape t.1) choose w).left_inv t.2),
      fun t => Prod.ext rfl ((simulationTapeEquiv C (verifierOfTape t.1) choose w).right_inv t.2)⟩
  apply finiteLawEq_of_equiv ((setupTapeEquiv (n + g)).trans e)
  rintro ⟨delta, t⟩
  have hr : conditionedSetup (verifierSetup delta (setupOfTape t))
      ((setupOfTape t).u, (setupOfTape t).uStar) = setupOfTape t := by
    rcases t with ⟨⟨u, mu⟩, uStar, muStar⟩
    simp [conditionedSetup, verifierSetup, setupOfTape, authKey]
  have hv := views_match_under_reparameterization C (verifierSetup delta (setupOfTape t))
    choose w hw ((setupOfTape t).u, (setupOfTape t).uStar)
  apply congrArg post
  rw [show (match choose (verifierSetup delta (setupOfTape t))
    (honestOffsets C (setupOfTape t) w) with
      | none => (⟨verifierSetup delta (setupOfTape t), honestOffsets C (setupOfTape t) w,
          none, none⟩ : ProtocolView F (n + g) g h)
      | some chi => ⟨verifierSetup delta (setupOfTape t), honestOffsets C (setupOfTape t) w,
          some chi, some (honestResponse C (setupOfTape t) w chi)⟩) =
        realViewAtSetup C (verifierSetup delta (setupOfTape t)) choose w
          ((setupOfTape t).u, (setupOfTape t).uStar) by simp only [realViewAtSetup, hr]]
  exact hv

end Simulation

/-!
Additional declared obligations (no fictitious theorem is supplied here):

Z4. Model random-tape and auxiliary-input distributions beyond the fixed
    verifier strategy and its postprocessing.
E5. Connect fresh-copy oracle execution to the finite product experiments,
    almost-sure termination, and the tail-sum expected query count.
E6. Bound extractor field operations and bit cost for a concrete representation.
C0. Build NormalizedCircuit from an acyclic public circuit and prove its laws.
G1. Compile geometric/range constraints and prove the intended relation matches.

In particular no custom axiom asserts that RW is an IT-PoK, and no theorem
concludes full machine-checked IT-PoK security from the existence of this file.
-/

end RosarioWang
