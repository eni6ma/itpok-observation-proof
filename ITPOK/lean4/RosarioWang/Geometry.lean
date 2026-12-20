import RosarioWang.Algebra

/-!
# Exact projection predicates

These results concern the table relation and the S3 integer equations. They do
not identify a deployed enrollment predicate or compile its field-bit constraints.
-/

namespace RosarioWang

theorem projection_table_iff {F ι : Type*} [Field F] [DecidableEq ι]
    (rows : Finset ι) (rank label : ι → F) (distinct : Set.InjOn rank ↑rows) (s y : F) :
    ((∏ j ∈ rows, (s - rank j)) = 0 ∧ (Lagrange.interpolate rows rank label).eval s = y) ↔
      ∃ j ∈ rows, s = rank j ∧ y = label j := by
  constructor
  · intro ⟨hd, hl⟩
    obtain ⟨j, hj, hz⟩ := Finset.prod_eq_zero_iff.mp hd
    have hs := sub_eq_zero.mp hz
    refine ⟨j, hj, hs, ?_⟩
    rw [hs, Lagrange.eval_interpolate_at_node label distinct hj] at hl
    exact hl.symm
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨Finset.prod_eq_zero hj (sub_self _), Lagrange.eval_interpolate_at_node label distinct hj⟩

def s3Coordinates (a : ℕ) : ℕ × ℕ × ℕ := (a / 715, (a % 715) / 70, a % 715 % 70)

theorem s3_rank_decomposition (a : ℕ) (ha : a < 50050) :
    let (v, s, t) := s3Coordinates a
    v < 70 ∧ s < 11 ∧ t < 70 ∧ 70 * s + t < 715 ∧ a = 715 * v + 70 * s + t := by
  dsimp [s3Coordinates]
  omega

theorem s3_rank_coordinates_unique (a v s t : ℕ)
    (hr : a = 715 * v + 70 * s + t) (hd : 70 * s + t < 715) (ht : t < 70) :
    s3Coordinates a = (v, s, t) := by
  have hdiv : a / 715 = v := by omega
  have hmod : a % 715 = 70 * s + t := by omega
  have hsmall : (70 * s + t) / 70 = s := by omega
  have hrsmall : (70 * s + t) % 70 = t := by omega
  simp only [s3Coordinates, hdiv, hmod, hsmall, hrsmall]

theorem s3_carry_iff (b y : ℕ) (hb : b < 140) :
    (y < 70 ∧ ∃ c : ℕ, c ≤ 1 ∧ y + 70 * c = b) ↔ y = b % 70 := by
  constructor
  · rintro ⟨hy, c, hc, heq⟩
    omega
  · intro hy
    exact ⟨by omega, b / 70, by omega, by omega⟩

end RosarioWang
