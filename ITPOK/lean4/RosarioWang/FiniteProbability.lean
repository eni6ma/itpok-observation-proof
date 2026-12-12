import Mathlib

/-!
# Exact finite probabilities: preliminary Rosario–Wang companion

STATUS: UNCOMPILED LEAN 4 SKETCH. No Lean/lake/elan checker was available.
The elementary proofs below are candidates, not a claim of kernel validation.
Admissions are explicit: F1 (linear counting), F2 (quadratic roots),
F3 (event-gap inequality). Each `sorry` remains a proof obligation.
There are no custom axiom declarations and no PMF uniform-distribution API.
-/

namespace RosarioWang

open scoped BigOperators

/-- Exact uniform finite probability, with a nonempty sample space. -/
noncomputable def finiteProb (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) : ℚ := by
  classical
  exact (((Finset.univ : Finset Ω).filter E).card : ℚ) /
    (Fintype.card Ω : ℚ)

/-- Equality of the induced laws, expressed by all events of the view space.
The view type itself need not be finite or have decidable equality. -/
def finiteLawEq {Ω Ξ View : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype Ξ] [Nonempty Ξ]
    (f : Ω → View) (g : Ξ → View) : Prop :=
  ∀ S : View → Prop,
    finiteProb Ω (fun ω => S (f ω)) =
      finiteProb Ξ (fun ξ => S (g ξ))

section Elementary

variable {Ω Ξ View : Type*}
variable [Fintype Ω] [Nonempty Ω] [Fintype Ξ] [Nonempty Ξ]

theorem finiteProb_congr {A B : Ω → Prop}
    (h : ∀ ω, A ω ↔ B ω) : finiteProb Ω A = finiteProb Ω B := by
  exact congrArg (finiteProb Ω) (funext fun ω => propext (h ω))

theorem finiteProb_false : finiteProb Ω (fun _ => False) = 0 := by
  classical
  simp [finiteProb]

theorem finiteProb_true : finiteProb Ω (fun _ => True) = 1 := by
  classical
  have hcard : (Fintype.card Ω : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
  simp [finiteProb, hcard]

theorem finiteProb_mono {A B : Ω → Prop}
    (h : ∀ ω, A ω → B ω) : finiteProb Ω A ≤ finiteProb Ω B := by
  classical
  have hsub : (Finset.univ.filter A : Finset Ω) ⊆ Finset.univ.filter B := by
    intro ω hω
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ ω, h ω (Finset.mem_filter.mp hω).2⟩
  have hcard : ((Finset.univ.filter A).card : ℚ) ≤
      ((Finset.univ.filter B).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hsub)
  unfold finiteProb
  exact div_le_div_of_nonneg_right hcard (by positivity)

/-- A bijection preserves the probability of a pulled-back event. -/
theorem finiteProb_equiv (e : Ω ≃ Ξ) (E : Ξ → Prop) :
    finiteProb Ω (fun ω => E (e ω)) = finiteProb Ξ E := by
  classical
  have hmap :
      (Finset.univ.filter (fun ω : Ω => E (e ω))).map e.toEmbedding =
        (Finset.univ.filter E : Finset Ξ) := by
    ext ξ
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ω, hω, hωξ⟩
      change e ω = ξ at hωξ
      simpa only [hωξ] using hω
    · intro hξ
      refine ⟨e.symm ξ, ?_, ?_⟩
      · simpa only [e.apply_symm_apply] using hξ
      · exact e.apply_symm_apply ξ
  have hcard := congrArg Finset.card hmap
  simp only [Finset.card_map] at hcard
  unfold finiteProb
  rw [hcard, Fintype.card_congr e]

/-- Matching views under a sample-space bijection give identical finite laws. -/
theorem finiteLawEq_of_equiv (e : Ω ≃ Ξ)
    {f : Ω → View} {g : Ξ → View}
    (h : ∀ ω, f ω = g (e ω)) : finiteLawEq f g := by
  intro S
  calc
    finiteProb Ω (fun ω => S (f ω)) =
        finiteProb Ω (fun ω => S (g (e ω))) :=
      finiteProb_congr (fun ω => by rw [h ω])
    _ = finiteProb Ξ (fun ξ => S (g ξ)) :=
      finiteProb_equiv e (fun ξ => S (g ξ))

end Elementary

section CountingObligations

variable {F : Type*} [Field F] [Fintype F]

/-- F1: a fixed nonzero linear form on uniform independent coefficients
vanishes with probability exactly `1 / card F`.

Obligation: choose a nonzero coefficient. Every assignment to the other
coordinates admits exactly one solution for the chosen coordinate. The
existential hypothesis also excludes the empty-coordinate case. -/
theorem finiteProb_linear_zero {g : ℕ} (coeff : Fin g → F)
    (hne : ∃ i, coeff i ≠ 0) :
    finiteProb (Fin g → F) (fun χ => (∑ i : Fin g, χ i * coeff i) = 0) =
      1 / (Fintype.card F : ℚ) := by
  sorry -- F1: exact linear-form fiber count.

/-- F2: a genuine quadratic has at most two roots over any finite field.
All three coefficients are fixed before sampling the field element.

Obligation: form the nonzero polynomial with leading coefficient `a`, use
the degree/root-cardinality bound, and divide by the positive field size. -/
theorem finiteProb_quadratic_root_le_two (a b c : F) (ha : a ≠ 0) :
    finiteProb F (fun x => a * x ^ 2 + b * x + c = 0) ≤
      2 / (Fintype.card F : ℚ) := by
  sorry -- F2: root-count bound and rational normalization.

end CountingObligations

/-- F3: an accepted-but-invalid bound yields the extraction probability gap.
No independence between the two events is assumed or required.

Obligation: partition `A` into `A ∧ B` and `A ∧ ¬B`, count the disjoint
pieces, use `A ∧ B ⊆ B`, normalize, and rearrange in the rationals. -/
theorem finiteProb_gap {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (A B : Ω → Prop) (κ : ℚ)
    (h : finiteProb Ω (fun ω => A ω ∧ ¬B ω) ≤ κ) :
    finiteProb Ω A - κ ≤ finiteProb Ω B := by
  sorry -- F3: finite event decomposition and the gap inequality.

/- Averaging guide, not an additional theorem or admission:
For a finite product tape, sum fixed-tape event counts over the first factor
and divide by the product cardinality. A complete soundness proof must
establish its fixed-tape bounds before averaging. These declarations alone
do not justify independence of adversarial choices or conditional samples.
-/

end RosarioWang
