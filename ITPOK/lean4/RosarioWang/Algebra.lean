import Mathlib

/-!
# Rosario–Wang authenticated-circuit algebra

Preliminary Lean 4 / Mathlib proof source for the v2.1 white paper.

This module covers the deterministic algebra in Equations (7), (8), (15),
(16), (18), (24), and (28)–(29).  Its declarations have explicit proof terms;
there are no admitted lemmas or additional axioms in this module.

Validation status: manually reviewed source; no Lean compiler was available
in the preparation environment.  Compilation with the project's selected
Lean/Mathlib versions remains the next validation step.

Most identities hold over any commutative ring.  Division in the final
distinct-opening theorem requires a field.  Uniform sampling, probabilities,
black-box access, and expected extraction time belong to separate modules.
-/

namespace RosarioWang

open scoped BigOperators

section RingAlgebra

variable {F : Type*} [CommRing F]
variable {ι : Type*}

/-! ## Direct authenticated wires -/

/-- Authentication key for value `v`, mask/tag `μ`, and global key `Δ`. -/
def authKey (Δ μ v : F) : F :=
  μ + v * Δ

/-- Verifier update after receiving offset `d`. -/
def updateKey (Δ k d : F) : F :=
  k + d * Δ

/-- Honest offset for value `v` under the initializer's mask `u`. -/
def maskedOffset (v u : F) : F :=
  v - u

/-- Straight-line recovery from the initializer's mask and actual offset. -/
def extractValue (u d : F) : F :=
  u + d

/-- Equation (7), for every submitted offset, including a dishonest one. -/
theorem update_authKey (Δ μ u d : F) :
    updateKey Δ (authKey Δ μ u) d =
      authKey Δ μ (extractValue u d) := by
  dsimp [updateKey, authKey, extractValue]
  ring

/-- Equations (7) and (24): recovery of an honestly masked value. -/
@[simp] theorem extract_maskedOffset (v u : F) :
    extractValue u (maskedOffset v u) = v := by
  dsimp [extractValue, maskedOffset]
  ring

/-- The verifier's updated key authenticates the honest input value. -/
theorem honest_direct_key (Δ μ v u : F) :
    updateKey Δ (authKey Δ μ u) (maskedOffset v u) =
      authKey Δ μ v := by
  rw [update_authKey, extract_maskedOffset]

/-- The mask-to-offset map is a bijection; this is the algebra behind hiding. -/
theorem maskedOffset_bijective (v : F) :
    Function.Bijective (maskedOffset v) := by
  constructor
  · intro u₁ u₂ h
    change v - u₁ = v - u₂ at h
    calc
      u₁ = v - (v - u₁) := by ring
      _ = v - (v - u₂) := by rw [h]
      _ = u₂ := by ring
  · intro d
    refine ⟨v - d, ?_⟩
    dsimp [maskedOffset]
    ring

/-! ## Finite linear combinations -/

/-- A challenge-weighted finite sum, over an explicit set of gate indices. -/
def weightedSum (s : Finset ι) (χ values : ι → F) : F :=
  ∑ i ∈ s, χ i * values i

theorem weightedSum_add (s : Finset ι) (χ f g : ι → F) :
    weightedSum s χ (fun i => f i + g i) =
      weightedSum s χ f + weightedSum s χ g := by
  simp only [weightedSum, mul_add, Finset.sum_add_distrib]

theorem weightedSum_mul_right (s : Finset ι) (χ f : ι → F) (a : F) :
    weightedSum s χ (fun i => f i * a) = weightedSum s χ f * a := by
  simp only [weightedSum, ← mul_assoc, Finset.sum_mul]

theorem weightedSum_congr (s : Finset ι) (χ f g : ι → F)
    (h : ∀ i ∈ s, f i = g i) :
    weightedSum s χ f = weightedSum s χ g := by
  unfold weightedSum
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i hi]

/-- Equation (8): public affine operations preserve authentication. -/
theorem affine_authentication (s : Finset ι) (Δ c₀ : F)
    (coeff μ values : ι → F) :
    c₀ * Δ + weightedSum s coeff (fun i => authKey Δ (μ i) (values i)) =
      authKey Δ (weightedSum s coeff μ) (c₀ + weightedSum s coeff values) := by
  change
    c₀ * Δ + weightedSum s coeff (fun i => μ i + values i * Δ) =
      weightedSum s coeff μ + (c₀ + weightedSum s coeff values) * Δ
  rw [weightedSum_add, weightedSum_mul_right]
  ring

/-! ## Multiplication gates -/

def gateResidual (a b c : F) : F :=
  a * b - c

def gateA0 (μa μb : F) : F :=
  μa * μb

def gateA1 (a b μa μb μc : F) : F :=
  a * μb + b * μa - μc

def gateB (Δ Ka Kb Kc : F) : F :=
  Ka * Kb - Kc * Δ

@[simp] theorem gateResidual_eq_zero_iff (a b c : F) :
    gateResidual a b c = 0 ↔ a * b = c := by
  simp [gateResidual, sub_eq_zero]

/-- Equation (15), including the residual term for an arbitrary assignment. -/
theorem gate_expansion (Δ a b c μa μb μc : F) :
    gateB Δ (authKey Δ μa a) (authKey Δ μb b) (authKey Δ μc c) =
      gateA0 μa μb + gateA1 a b μa μb μc * Δ +
        gateResidual a b c * Δ ^ 2 := by
  dsimp [gateB, authKey, gateA0, gateA1, gateResidual]
  ring

/-- The quadratic residual vanishes for a valid multiplication gate. -/
theorem honest_gate_check (Δ a b c μa μb μc : F) (h : a * b = c) :
    gateB Δ (authKey Δ μa a) (authKey Δ μb b) (authKey Δ μc c) =
      gateA0 μa μb + gateA1 a b μa μb μc * Δ := by
  rw [gate_expansion]
  simp [gateResidual, h]

/-! ## Blinded batch and output checks -/

def batchU (s : Finset ι) (χ A0 : ι → F) (μStar : F) : F :=
  weightedSum s χ A0 + μStar

def batchV (s : Finset ι) (χ A1 : ι → F) (uStar : F) : F :=
  weightedSum s χ A1 + uStar

def batchW (s : Finset ι) (χ B : ι → F) (kStar : F) : F :=
  weightedSum s χ B + kStar

/-- The batch equality in Equation (14). -/
def batchAccepts (Δ U Vmsg Wver : F) : Prop :=
  U + Vmsg * Δ = Wver

/-- A required zero-output opening in Equation (14). -/
def outputAccepts (K τ : F) : Prop :=
  K = τ

/-- An honest zero-output mask always passes its key equality. -/
theorem zero_output_accepts (Δ μ : F) :
    outputAccepts (authKey Δ μ 0) μ := by
  simp [outputAccepts, authKey]

/-- The batch form of Equation (15), retaining all multiplication residuals. -/
theorem blinded_batch_expansion (s : Finset ι) (χ A0 A1 errors : ι → F)
    (Δ uStar μStar : F) :
    batchW s χ (fun i => A0 i + A1 i * Δ + errors i * Δ ^ 2)
        (authKey Δ μStar uStar) =
      batchU s χ A0 μStar + batchV s χ A1 uStar * Δ +
        weightedSum s χ errors * Δ ^ 2 := by
  simp only [batchW, batchU, batchV, authKey, weightedSum_add,
    weightedSum_mul_right]
  ring

/-- Equation (16): a correct collection of gate identities passes the batch. -/
theorem batch_completeness (s : Finset ι) (χ A0 A1 B : ι → F)
    (Δ uStar μStar : F)
    (h : ∀ i ∈ s, B i = A0 i + A1 i * Δ) :
    batchAccepts Δ (batchU s χ A0 μStar) (batchV s χ A1 uStar)
      (batchW s χ B (authKey Δ μStar uStar)) := by
  have hsum : weightedSum s χ B =
      weightedSum s χ A0 + weightedSum s χ A1 * Δ := by
    calc
      weightedSum s χ B =
          weightedSum s χ (fun i => A0 i + A1 i * Δ) :=
        weightedSum_congr s χ B (fun i => A0 i + A1 i * Δ) h
      _ = weightedSum s χ A0 + weightedSum s χ A1 * Δ := by
        rw [weightedSum_add, weightedSum_mul_right]
  unfold batchAccepts batchU batchV batchW authKey
  rw [hsum]
  ring

/-- Completeness instantiated with the actual authenticated multiplication keys. -/
theorem authenticated_batch_completeness (s : Finset ι)
    (χ a b c μa μb μc : ι → F) (Δ uStar μStar : F)
    (h : ∀ i ∈ s, a i * b i = c i) :
    batchAccepts Δ
      (batchU s χ (fun i => gateA0 (μa i) (μb i)) μStar)
      (batchV s χ (fun i => gateA1 (a i) (b i) (μa i) (μb i) (μc i)) uStar)
      (batchW s χ
        (fun i => gateB Δ
          (authKey Δ (μa i) (a i))
          (authKey Δ (μb i) (b i))
          (authKey Δ (μc i) (c i)))
        (authKey Δ μStar uStar)) := by
  apply batch_completeness
  intro i hi
  exact honest_gate_check Δ (a i) (b i) (c i) (μa i) (μb i) (μc i) (h i hi)

/-! ## Deterministic simulator identities -/

/-- The first response computed by the simulator in Equation (28). -/
def simulateU (Δ Wver Vmsg : F) : F :=
  Wver - Vmsg * Δ

/-- Equation (28): every simulator response lies on the verification line. -/
theorem simulateU_check (Δ Wver Vmsg : F) :
    batchAccepts Δ (simulateU Δ Wver Vmsg) Vmsg Wver := by
  dsimp [batchAccepts, simulateU]
  ring

/-- An accepting pair is determined by its second component and verifier line. -/
theorem accepting_pair_determined (Δ U Vmsg Wver : F)
    (h : batchAccepts Δ U Vmsg Wver) :
    U = simulateU Δ Wver Vmsg := by
  change U + Vmsg * Δ = Wver at h
  change U = Wver - Vmsg * Δ
  calc
    U = (U + Vmsg * Δ) - Vmsg * Δ := by ring
    _ = Wver - Vmsg * Δ := by rw [h]

/-- Equation (29): the honest first message equals the simulator's reconstruction. -/
theorem honest_response_simulation_identity (s : Finset ι)
    (χ A0 A1 B : ι → F) (Δ uStar μStar : F)
    (h : ∀ i ∈ s, B i = A0 i + A1 i * Δ) :
    batchU s χ A0 μStar =
      simulateU Δ (batchW s χ B (authKey Δ μStar uStar))
        (batchV s χ A1 uStar) := by
  exact accepting_pair_determined Δ
    (batchU s χ A0 μStar) (batchV s χ A1 uStar)
    (batchW s χ B (authKey Δ μStar uStar))
    (batch_completeness s χ A0 A1 B Δ uStar μStar h)

/-- Translation by the aggregate is bijective in the unopened blinding value. -/
theorem batchV_bijective (s : Finset ι) (χ A1 : ι → F) :
    Function.Bijective (fun uStar => batchV s χ A1 uStar) := by
  constructor
  · intro u₁ u₂ h
    change weightedSum s χ A1 + u₁ = weightedSum s χ A1 + u₂ at h
    exact add_left_cancel h
  · intro Vmsg
    refine ⟨Vmsg - weightedSum s χ A1, ?_⟩
    dsimp [batchV]
    ring

/-! ## Distinct openings -/

/-- Equation (18): two openings of one key impose a linear equation on `Δ`. -/
theorem opening_difference (Δ μ μ' v v' : F)
    (h : authKey Δ μ v = authKey Δ μ' v') :
    (v - v') * Δ = μ' - μ := by
  change μ + v * Δ = μ' + v' * Δ at h
  calc
    (v - v') * Δ = (μ + v * Δ) - (μ + v' * Δ) := by ring
    _ = (μ' + v' * Δ) - (μ + v' * Δ) := by rw [h]
    _ = μ' - μ := by ring

end RingAlgebra

section FieldBinding

variable {F : Type*} [Field F]

/-- Distinct value openings determine exactly one possible global key. -/
theorem distinct_opening_forces_key (Δ μ μ' v v' : F)
    (hne : v ≠ v') (h : authKey Δ μ v = authKey Δ μ' v') :
    Δ = (μ' - μ) / (v - v') := by
  have hd : v - v' ≠ 0 := sub_ne_zero.mpr hne
  apply (eq_div_iff hd).2
  calc
    Δ * (v - v') = (v - v') * Δ := by ring
    _ = μ' - μ := opening_difference Δ μ μ' v v' h

/-- Algebraic uniqueness underlying the one-key opening bound. -/
theorem opening_key_unique (Δ₁ Δ₂ μ μ' v v' : F)
    (hne : v ≠ v')
    (h₁ : authKey Δ₁ μ v = authKey Δ₁ μ' v')
    (h₂ : authKey Δ₂ μ v = authKey Δ₂ μ' v') :
    Δ₁ = Δ₂ := by
  calc
    Δ₁ = (μ' - μ) / (v - v') :=
      distinct_opening_forces_key Δ₁ μ μ' v v' hne h₁
    _ = Δ₂ := (distinct_opening_forces_key Δ₂ μ μ' v v' hne h₂).symm

end FieldBinding

end RosarioWang
