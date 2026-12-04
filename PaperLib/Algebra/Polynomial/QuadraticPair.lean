module

public import PaperLib.Algebra.Polynomial.QuadCubicClosed

/-!
# Common Root Cardinalities of Pairs of Quadratic Polynomials Across All Characteristics

Building on `PaperLib.Algebra.Polynomial.QuadCubicClosed` (`IsQuadClosedField`,
`Polynomial.evalQuad`, `Polynomial.quadRootSet`, and `Polynomial.quadPairRootSet`), this module
classifies the exact cardinality (`0`, `1`, `2`, and `∞`) of the common root set
`Polynomial.quadPairRootSet` of two degree-at-most-`2` polynomials `p₁(y) = a₁ y ^ 2 + b₁ y + c₁`
and `p₂(y) = a₂ y ^ 2 + b₂ y + c₂` over a quadratically closed field (`IsQuadClosedField`) in both
characteristic `≠ 2` and characteristic `2`, together with finite `Set.ncard` corollaries and
specialized forms for the subtracted-constant-term system `a₁ y ^ 2 + b₁ y - c₁ = 0`,
`a₂ y ^ 2 + b₂ y - c₂ = 0`.

## Main declarations

* `Polynomial.quadPairRootSet_infinite_iff_of_quadClosed`,
  `Polynomial.encard_quadPairRootSet_eq_top_iff_of_quadClosed`: infinitude and `encard = ⊤`
  characterization in arbitrary characteristic.
* `Polynomial.quadPairRootSet_eq_empty_iff_of_two_ne_zero`,
  `Polynomial.encard_quadPairRootSet_eq_zero_iff_of_two_ne_zero`,
  `Polynomial.encard_quadPairRootSet_eq_one_iff_of_two_ne_zero`,
  `Polynomial.encard_quadPairRootSet_eq_two_iff_of_two_ne_zero`: complete extended-cardinality
  classification (`0`, `1`, `2`) in characteristic `≠ 2`.
* `Polynomial.quadPairRootSet_eq_empty_iff_of_two_eq_zero`,
  `Polynomial.encard_quadPairRootSet_eq_zero_iff_of_two_eq_zero`,
  `Polynomial.encard_quadPairRootSet_eq_one_iff_of_two_eq_zero`,
  `Polynomial.encard_quadPairRootSet_eq_two_iff_of_two_eq_zero`: complete extended-cardinality
  classification (`0`, `1`, `2`) in characteristic `2`.
* `Polynomial.finite_and_ncard_quadPairRootSet_eq_zero_iff_of_two_ne_zero`,
  `Polynomial.finite_and_ncard_quadPairRootSet_eq_one_iff_of_two_ne_zero`,
  `Polynomial.finite_and_ncard_quadPairRootSet_eq_two_iff_of_two_ne_zero`,
  `Polynomial.finite_and_ncard_quadPairRootSet_eq_zero_iff_of_two_eq_zero`,
  `Polynomial.finite_and_ncard_quadPairRootSet_eq_one_iff_of_two_eq_zero`,
  `Polynomial.finite_and_ncard_quadPairRootSet_eq_two_iff_of_two_eq_zero`: finite `Set.ncard`
  classifications across all characteristics.
* `Polynomial.encard_quadPairRootSet_neg_eq_zero_iff_of_two_ne_zero`,
  `Polynomial.encard_quadPairRootSet_neg_eq_one_iff_of_two_ne_zero`,
  `Polynomial.encard_quadPairRootSet_neg_eq_two_iff_of_two_ne_zero`,
  `Polynomial.encard_quadPairRootSet_neg_eq_zero_iff_of_two_eq_zero`,
  `Polynomial.encard_quadPairRootSet_neg_eq_one_iff_of_two_eq_zero`,
  `Polynomial.encard_quadPairRootSet_neg_eq_two_iff_of_two_eq_zero`: subtracted-constant-term
  quadric pair classifications across all characteristics.
-/

@[expose] public section

namespace Polynomial

section QuadPairElimination

/-- Over a quadratically closed field `F`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` is infinite if and only if all six coefficients vanish. -/
theorem quadPairRootSet_infinite_iff_of_quadClosed {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Infinite ↔
      a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  have : Infinite F := hq.infinite
  exact quadPairRootSet_infinite_iff a₁ b₁ c₁ a₂ b₂ c₂

/-- Over a quadratically closed field `F`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` has extended cardinality `⊤` if and only if all six coefficients
vanish. -/
theorem encard_quadPairRootSet_eq_top_iff_of_quadClosed {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = ⊤ ↔
      a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 := by
  rw [Set.encard_eq_top_iff, quadPairRootSet_infinite_iff_of_quadClosed hq]

private lemma quadPairRootSet_zero_left {R : Type*} [CommRing R] (a₂ b₂ c₂ : R) :
    quadPairRootSet 0 0 0 a₂ b₂ c₂ = quadRootSet a₂ b₂ c₂ := by
  rw [quadPairRootSet_eq_inter, quadRootSet_zero, Set.univ_inter]

private lemma quadPairRootSet_of_c1_ne_zero {F : Type*} [Field F] {c₁ : F} (hc₁ : c₁ ≠ 0)
    (a₂ b₂ c₂ : F) :
    quadPairRootSet 0 0 c₁ a₂ b₂ c₂ = ∅ := by
  rw [quadPairRootSet_eq_inter, quadRootSet_zero_zero_of_ne_zero hc₁, Set.empty_inter]

private lemma singleton_inter_quadRootSet_encard_eq_zero_iff {F : Type*} [Field F]
    (y₀ a₂ b₂ c₂ : F) :
    (({y₀} : Set F) ∩ quadRootSet a₂ b₂ c₂).encard = 0 ↔ evalQuad a₂ b₂ c₂ y₀ ≠ 0 := by
  rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  simp

private lemma singleton_inter_quadRootSet_encard_eq_one_iff {F : Type*} [Field F]
    (y₀ a₂ b₂ c₂ : F) :
    (({y₀} : Set F) ∩ quadRootSet a₂ b₂ c₂).encard = 1 ↔ evalQuad a₂ b₂ c₂ y₀ = 0 := by
  by_cases hy : evalQuad a₂ b₂ c₂ y₀ = 0
  · have heq : ({y₀} : Set F) ∩ quadRootSet a₂ b₂ c₂ = {y₀} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_quadRootSet_iff,
        ← evalQuad_apply]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hy⟩⟩
    simp_all
  · have heq : ({y₀} : Set F) ∩ quadRootSet a₂ b₂ c₂ = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_quadRootSet_iff,
        ← evalQuad_apply, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hy
    simp_all

private lemma singleton_inter_quadRootSet_encard_ne_two {F : Type*} [Field F]
    (y₀ a₂ b₂ c₂ : F) :
    (({y₀} : Set F) ∩ quadRootSet a₂ b₂ c₂).encard ≠ 2 := by
  have hle : (({y₀} : Set F) ∩ quadRootSet a₂ b₂ c₂).encard ≤ 1 :=
    (Set.encard_le_encard Set.inter_subset_left).trans (by simp)
  intro h2
  rw [h2] at hle
  exact absurd hle (by decide)

private lemma evalQuad_linear_root_eq_zero_iff {F : Type*} [Field F] {b₁ : F} (hb₁ : b₁ ≠ 0)
    (c₁ a₂ b₂ c₂ : F) :
    evalQuad a₂ b₂ c₂ (-c₁ / b₁) = 0 ↔
      a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 = 0 := by
  have hid : b₁ ^ 2 * evalQuad a₂ b₂ c₂ (-c₁ / b₁) =
      a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 := by
    rw [evalQuad_apply]
    field_simp [hb₁]
    ring
  rw [← hid, mul_eq_zero]
  simp [pow_ne_zero 2 hb₁]

private lemma evalQuad_double_root_eq_zero_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a₁ : F} (ha₁ : a₁ ≠ 0) (b₁ a₂ b₂ c₂ : F) :
    evalQuad a₂ b₂ c₂ (-b₁ / (2 * a₁)) = 0 ↔
      a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ + 4 * a₁ ^ 2 * c₂ = 0 := by
  have h2a : 2 * a₁ ≠ 0 := mul_ne_zero h2 ha₁
  have hid : 4 * a₁ ^ 2 * evalQuad a₂ b₂ c₂ (-b₁ / (2 * a₁)) =
      a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ + 4 * a₁ ^ 2 * c₂ := by
    rw [evalQuad_apply]
    field_simp [h2a]
    ring
  have h4a : 4 * a₁ ^ 2 ≠ 0 := by
    have h4 : (4 : F) = 2 ^ 2 := by norm_num
    rw [h4]
    exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 ha₁)
  rw [← hid, mul_eq_zero]
  simp [h4a]

private lemma evalQuad_insep_root_eq_zero_iff_of_two_eq_zero {F : Type*} [Field F]
    (h2 : (2 : F) = 0) {a₁ c₁ s : F} (ha₁ : a₁ ≠ 0) (hs : s ^ 2 = c₁ / a₁) (a₂ b₂ c₂ : F) :
    evalQuad a₂ b₂ c₂ s = 0 ↔
      a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 = 0 := by
  have hc₁ : a₁ * s ^ 2 = c₁ := by rw [hs, mul_div_cancel₀ _ ha₁]
  have h1 : a₁ * evalQuad a₂ b₂ c₂ s = a₁ * b₂ * s + a₁ * c₂ + a₂ * c₁ := by
    calc
      a₁ * evalQuad a₂ b₂ c₂ s = a₂ * (a₁ * s ^ 2) + a₁ * b₂ * s + a₁ * c₂ := by
        rw [evalQuad_apply]
        ring
      _ = a₁ * b₂ * s + a₁ * c₂ + a₂ * c₁ := by rw [hc₁]; ring
  have hsq : (a₁ * b₂ * s + a₁ * c₂ + a₂ * c₁) ^ 2 =
      a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 := by
    calc
      (a₁ * b₂ * s + a₁ * c₂ + a₂ * c₁) ^ 2 =
           a₂ ^ 2 * c₁ ^ 2 + a₁ * (a₁ * s ^ 2) * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 +
            2 * (a₁ ^ 2 * b₂ * c₂ * s + a₁ * a₂ * b₂ * c₁ * s + a₁ * a₂ * c₁ * c₂) := by ring
      _ = a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 + 0 := by
        rw [hc₁, h2, zero_mul]
      _ = a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 := add_zero _
  rw [← hsq, pow_eq_zero_iff (n := 2) (by decide), ← h1, mul_eq_zero]
  simp [ha₁]

end QuadPairElimination

section QuadPairLinearElimination

private lemma quadPairRootSet_of_a1_ne_zero {F : Type*} [Field F]
    {a₁ : F} (ha₁ : a₁ ≠ 0) (b₁ c₁ a₂ b₂ c₂ : F) :
    quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ =
      {y : F | evalQuad a₁ b₁ c₁ y = 0 ∧
        (a₁ * b₂ - a₂ * b₁) * y + (a₁ * c₂ - a₂ * c₁) = 0} := by
  ext y
  rw [mem_quadPairRootSet_iff, Set.mem_ofPred_eq, evalQuad_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linear_combination a₁ * h2 - a₂ * h1⟩, fun ⟨h1, hlin⟩ ↦ ⟨h1, ?_⟩⟩
  apply mul_left_cancel₀ ha₁
  linear_combination hlin + a₂ * h1

private lemma quadPairRootSet_eq_singleton_inter_of_det_ne_zero {F : Type*} [Field F]
    {a₁ b₁ c₁ a₂ b₂ c₂ : F} (ha₁ : a₁ ≠ 0) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ =
      ({(a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)} : Set F) ∩ quadRootSet a₁ b₁ c₁ := by
  let y₀ := (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)
  have hlin_iff (y : F) : (a₁ * b₂ - a₂ * b₁) * y + (a₁ * c₂ - a₂ * c₁) = 0 ↔ y = y₀ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · apply mul_left_cancel₀ hdet
      dsimp only [y₀]
      rw [mul_div_cancel₀ _ hdet]
      linear_combination h
    · rw [h]
      dsimp only [y₀]
      field_simp [hdet]
      ring
  rw [quadPairRootSet_of_a1_ne_zero ha₁]
  ext y
  simp only [Set.mem_ofPred_eq, hlin_iff, Set.mem_inter_iff, Set.mem_singleton_iff,
    mem_quadRootSet_iff, evalQuad_apply, and_comm, y₀]

private lemma encard_quadPairRootSet_eq_zero_of_det_ne_zero {F : Type*} [Field F]
    {a₁ b₁ c₁ a₂ b₂ c₂ : F} (ha₁ : a₁ ≠ 0) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = 0 ↔
      evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) ≠ 0 := by
  rw [quadPairRootSet_eq_singleton_inter_of_det_ne_zero ha₁ hdet,
    singleton_inter_quadRootSet_encard_eq_zero_iff]

private lemma encard_quadPairRootSet_eq_one_of_det_ne_zero {F : Type*} [Field F]
    {a₁ b₁ c₁ a₂ b₂ c₂ : F} (ha₁ : a₁ ≠ 0) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = 1 ↔
      evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) = 0 := by
  rw [quadPairRootSet_eq_singleton_inter_of_det_ne_zero ha₁ hdet,
    singleton_inter_quadRootSet_encard_eq_one_iff]

private lemma encard_quadPairRootSet_ne_two_of_det_ne_zero {F : Type*} [Field F]
    {a₁ b₁ c₁ a₂ b₂ c₂ : F} (ha₁ : a₁ ≠ 0) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard ≠ 2 := by
  rw [quadPairRootSet_eq_singleton_inter_of_det_ne_zero ha₁ hdet]
  exact singleton_inter_quadRootSet_encard_ne_two _ _ _ _

private lemma quadPairRootSet_of_det_eq_zero {F : Type*} [Field F]
    {a₁ b₁ c₁ a₂ b₂ c₂ : F} (ha₁ : a₁ ≠ 0) (hdet : a₁ * b₂ - a₂ * b₁ = 0) :
    (a₁ * c₂ - a₂ * c₁ = 0 ∧ quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ = quadRootSet a₁ b₁ c₁) ∨
    (a₁ * c₂ - a₂ * c₁ ≠ 0 ∧ quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ = ∅) := by
  rcases eq_or_ne (a₁ * c₂ - a₂ * c₁) 0 with hc | hc
  · left
    refine ⟨hc, ?_⟩
    rw [quadPairRootSet_of_a1_ne_zero ha₁, hdet, hc]
    ext y
    simp
  · right
    refine ⟨hc, ?_⟩
    rw [quadPairRootSet_of_a1_ne_zero ha₁, hdet]
    ext y
    simp [hc]

private lemma encard_quadPairRootSet_zero_a1_eq_zero_iff {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet 0 b₁ c₁ a₂ b₂ c₂).encard = 0 ↔
      (b₁ = 0 ∧ c₁ ≠ 0) ∨
      (b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 ≠ 0) ∨
      (b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ ≠ 0) := by
  rcases eq_or_ne b₁ 0 with rfl | hb₁
  · rcases eq_or_ne c₁ 0 with rfl | hc₁
    · rw [quadPairRootSet_zero_left, encard_quadRootSet_eq_zero_iff hq]
      simp
    · simp [quadPairRootSet_of_c1_ne_zero hc₁, hc₁]
  · rw [quadPairRootSet_eq_inter, quadRootSet_zero_of_ne_zero hb₁ c₁,
      singleton_inter_quadRootSet_encard_eq_zero_iff, ne_eq, evalQuad_linear_root_eq_zero_iff hb₁]
    simp [hb₁]

private lemma encard_quadPairRootSet_zero_a1_eq_one_iff {F : Type*} [Field F]
    (b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet 0 b₁ c₁ a₂ b₂ c₂).encard = 1 ↔
      (b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 = 0) ∨
      (b₁ = 0 ∧ c₁ = 0 ∧ (quadRootSet a₂ b₂ c₂).encard = 1) := by
  rcases eq_or_ne b₁ 0 with rfl | hb₁
  · rcases eq_or_ne c₁ 0 with rfl | hc₁
    · simp [quadPairRootSet_zero_left]
    · simp [quadPairRootSet_of_c1_ne_zero hc₁, hc₁]
  · rw [quadPairRootSet_eq_inter, quadRootSet_zero_of_ne_zero hb₁ c₁,
      singleton_inter_quadRootSet_encard_eq_one_iff, evalQuad_linear_root_eq_zero_iff hb₁]
    simp [hb₁]

private lemma encard_quadPairRootSet_zero_a1_eq_two_iff {F : Type*} [Field F]
    (b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet 0 b₁ c₁ a₂ b₂ c₂).encard = 2 ↔
      b₁ = 0 ∧ c₁ = 0 ∧ (quadRootSet a₂ b₂ c₂).encard = 2 := by
  rcases eq_or_ne b₁ 0 with rfl | hb₁
  · rcases eq_or_ne c₁ 0 with rfl | hc₁
    · simp [quadPairRootSet_zero_left]
    · simp [quadPairRootSet_of_c1_ne_zero hc₁, hc₁]
  · rw [quadPairRootSet_eq_inter, quadRootSet_zero_of_ne_zero hb₁ c₁]
    exact iff_of_false (singleton_inter_quadRootSet_encard_ne_two _ _ _ _) (by simp [hb₁])

end QuadPairLinearElimination

section QuadPairRootClassificationCharNeTwo

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` has extended cardinality `0` if and only if one of the six mutually
exclusive characteristic-`≠ 2` elimination cases holds. -/
theorem encard_quadPairRootSet_eq_zero_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = 0 ↔
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ = 0 ∧
        a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ + 4 * a₁ ^ 2 * c₂ ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ ≠ 0) := by
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · rw [encard_quadPairRootSet_zero_a1_eq_zero_iff hq]
    simp
  · rcases eq_or_ne (b₁ ^ 2 - 4 * a₁ * c₁) 0 with hdisc | hdisc
    · rw [quadPairRootSet_eq_inter, quadRootSet_eq_singleton_of_disc_eq_zero h2 ha₁ hdisc,
        singleton_inter_quadRootSet_encard_eq_zero_iff,
        ne_eq, evalQuad_double_root_eq_zero_iff h2 ha₁]
      simp [ha₁, hdisc]
    · rcases eq_or_ne (a₁ * b₂ - a₂ * b₁) 0 with hdet | hdet
      · rcases quadPairRootSet_of_det_eq_zero (c₁ := c₁) (c₂ := c₂) ha₁ hdet with
          ⟨hc, hset⟩ | ⟨hc, hset⟩
        · rw [hset, encard_quadRootSet_eq_zero_iff hq]
          simp [ha₁, hdisc, hdet, hc]
        · rw [hset]
          simp [ha₁, hdisc, hdet, hc]
      · rw [encard_quadPairRootSet_eq_zero_of_det_ne_zero ha₁ hdet]
        simp [ha₁, hdisc, hdet]

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` is empty if and only if one of the six mutually exclusive
characteristic-`≠ 2` elimination cases holds. -/
theorem quadPairRootSet_eq_empty_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ = ∅ ↔
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ = 0 ∧
        a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ + 4 * a₁ ^ 2 * c₂ ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ ≠ 0) := by
  rw [← Set.encard_eq_zero, encard_quadPairRootSet_eq_zero_iff_of_two_ne_zero hq h2]

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` has extended cardinality `1` if and only if one of the five
characteristic-`≠ 2` unique-root conditions holds. -/
theorem encard_quadPairRootSet_eq_one_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = 1 ↔
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 = 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ = 0 ∧
        a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ + 4 * a₁ ^ 2 * c₂ = 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ^ 2 - 4 * a₂ * c₂ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ ≠ 0) := by
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · rw [encard_quadPairRootSet_zero_a1_eq_one_iff,
      encard_quadRootSet_eq_one_iff_of_two_ne_zero hq h2]
    simp only [true_and]
    tauto
  · rcases eq_or_ne (b₁ ^ 2 - 4 * a₁ * c₁) 0 with hdisc | hdisc
    · rw [quadPairRootSet_eq_inter, quadRootSet_eq_singleton_of_disc_eq_zero h2 ha₁ hdisc,
        singleton_inter_quadRootSet_encard_eq_one_iff,
        evalQuad_double_root_eq_zero_iff h2 ha₁]
      simp [ha₁, hdisc]
    · rcases eq_or_ne (a₁ * b₂ - a₂ * b₁) 0 with hdet | hdet
      · rcases quadPairRootSet_of_det_eq_zero (c₁ := c₁) (c₂ := c₂) ha₁ hdet with
          ⟨hc, hset⟩ | ⟨hc, hset⟩
        · rw [hset, encard_quadRootSet_eq_one_iff_of_two_ne_zero hq h2]
          simp [ha₁, hdisc, hdet]
        · rw [hset]
          simp [ha₁, hdisc, hdet]
      · rw [encard_quadPairRootSet_eq_one_of_det_ne_zero ha₁ hdet]
        simp [ha₁, hdisc, hdet]

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` has extended cardinality `2` if and only if either `p₁` has two
distinct roots and `p₂` is a scalar multiple of `p₁`, or `p₁ = 0` and `p₂` has two distinct
roots. -/
theorem encard_quadPairRootSet_eq_two_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = 2 ↔
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ^ 2 - 4 * a₂ * c₂ ≠ 0) := by
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · rw [encard_quadPairRootSet_zero_a1_eq_two_iff,
      encard_quadRootSet_eq_two_iff_of_two_ne_zero hq h2]
    simp
  · rcases eq_or_ne (b₁ ^ 2 - 4 * a₁ * c₁) 0 with hdisc | hdisc
    · rw [quadPairRootSet_eq_inter, quadRootSet_eq_singleton_of_disc_eq_zero h2 ha₁ hdisc]
      exact iff_of_false (singleton_inter_quadRootSet_encard_ne_two _ _ _ _) (by simp [ha₁, hdisc])
    · rcases eq_or_ne (a₁ * b₂ - a₂ * b₁) 0 with hdet | hdet
      · rcases quadPairRootSet_of_det_eq_zero (c₁ := c₁) (c₂ := c₂) ha₁ hdet with
          ⟨hc, hset⟩ | ⟨hc, hset⟩
        · rw [hset, encard_quadRootSet_eq_two_iff_of_two_ne_zero hq h2]
          simp [ha₁, hdisc, hdet, hc]
        · rw [hset]
          simp [ha₁, hdisc, hdet, hc]
      · exact iff_of_false (encard_quadPairRootSet_ne_two_of_det_ne_zero ha₁ hdet)
          (by simp [ha₁, hdet])

end QuadPairRootClassificationCharNeTwo

section QuadPairRootClassificationCharTwo

private lemma linear_resultant_eq_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (b₁ c₁ a₂ b₂ c₂ : R) :
    a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 =
      a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 := by
  calc
    a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 =
        (a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ + c₂ * b₁ ^ 2) - 2 * (b₁ * b₂ * c₁) := by ring
    _ = (a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ + c₂ * b₁ ^ 2) - 0 := by rw [h2, zero_mul]
    _ = a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 := sub_zero _

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` has extended cardinality `0` if and only if one of the six
characteristic-`2` elimination cases holds. -/
theorem encard_quadPairRootSet_eq_zero_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = 0 ↔
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ = 0 ∧ a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ ≠ 0) := by
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · rw [encard_quadPairRootSet_zero_a1_eq_zero_iff hq, linear_resultant_eq_of_two_eq_zero h2]
    simp
  · rcases eq_or_ne b₁ 0 with rfl | hb₁
    · obtain ⟨s, hs⟩ := hq.exists_sq_eq (c₁ / a₁)
      rw [quadPairRootSet_eq_inter, quadRootSet_eq_singleton_of_two_eq_zero h2 ha₁ hs,
        singleton_inter_quadRootSet_encard_eq_zero_iff,
        ne_eq, evalQuad_insep_root_eq_zero_iff_of_two_eq_zero h2 ha₁ hs]
      simp [ha₁]
    · rcases eq_or_ne (a₁ * b₂ - a₂ * b₁) 0 with hdet | hdet
      · rcases quadPairRootSet_of_det_eq_zero (c₁ := c₁) (c₂ := c₂) ha₁ hdet with
          ⟨hc, hset⟩ | ⟨hc, hset⟩
        · rw [hset, encard_quadRootSet_eq_zero_iff hq]
          simp [ha₁, hb₁, hdet, hc]
        · rw [hset]
          simp [ha₁, hb₁, hdet, hc]
      · rw [encard_quadPairRootSet_eq_zero_of_det_ne_zero ha₁ hdet]
        simp [ha₁, hb₁, hdet]

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` is empty if and only if one of the six characteristic-`2` elimination
cases holds. -/
theorem quadPairRootSet_eq_empty_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂ = ∅ ↔
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ = 0 ∧ a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ ≠ 0) := by
  rw [← Set.encard_eq_zero, encard_quadPairRootSet_eq_zero_iff_of_two_eq_zero hq h2]

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` has extended cardinality `1` if and only if one of the five
characteristic-`2` unique-root conditions holds. -/
theorem encard_quadPairRootSet_eq_one_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = 1 ↔
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 = 0) ∨
      (a₁ ≠ 0 ∧ b₁ = 0 ∧ a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 = 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ ≠ 0) := by
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · rw [encard_quadPairRootSet_zero_a1_eq_one_iff, linear_resultant_eq_of_two_eq_zero h2,
      encard_quadRootSet_eq_one_iff_of_two_eq_zero hq h2]
    simp only [true_and]
    tauto
  · rcases eq_or_ne b₁ 0 with rfl | hb₁
    · obtain ⟨s, hs⟩ := hq.exists_sq_eq (c₁ / a₁)
      rw [quadPairRootSet_eq_inter, quadRootSet_eq_singleton_of_two_eq_zero h2 ha₁ hs,
        singleton_inter_quadRootSet_encard_eq_one_iff,
        evalQuad_insep_root_eq_zero_iff_of_two_eq_zero h2 ha₁ hs]
      simp [ha₁]
    · rcases eq_or_ne (a₁ * b₂ - a₂ * b₁) 0 with hdet | hdet
      · rcases quadPairRootSet_of_det_eq_zero (c₁ := c₁) (c₂ := c₂) ha₁ hdet with
          ⟨hc, hset⟩ | ⟨hc, hset⟩
        · rw [hset, encard_quadRootSet_eq_one_iff_of_two_eq_zero hq h2]
          simp [ha₁, hb₁, hdet]
        · rw [hset]
          simp [ha₁, hb₁, hdet]
      · rw [encard_quadPairRootSet_eq_one_of_det_ne_zero ha₁ hdet]
        simp [ha₁, hb₁, hdet]

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` has extended cardinality `2` if and only if
`(a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0)` or
`(a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ≠ 0)`. -/
theorem encard_quadPairRootSet_eq_two_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard = 2 ↔
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ≠ 0) := by
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · rw [encard_quadPairRootSet_zero_a1_eq_two_iff,
      encard_quadRootSet_eq_two_iff_of_two_eq_zero hq h2]
    simp
  · rcases eq_or_ne b₁ 0 with rfl | hb₁
    · obtain ⟨s, hs⟩ := hq.exists_sq_eq (c₁ / a₁)
      rw [quadPairRootSet_eq_inter, quadRootSet_eq_singleton_of_two_eq_zero h2 ha₁ hs]
      exact iff_of_false (singleton_inter_quadRootSet_encard_ne_two _ _ _ _) (by simp [ha₁])
    · rcases eq_or_ne (a₁ * b₂ - a₂ * b₁) 0 with hdet | hdet
      · rcases quadPairRootSet_of_det_eq_zero (c₁ := c₁) (c₂ := c₂) ha₁ hdet with
          ⟨hc, hset⟩ | ⟨hc, hset⟩
        · rw [hset, encard_quadRootSet_eq_two_iff_of_two_eq_zero hq h2]
          simp [ha₁, hb₁, hdet, hc]
        · rw [hset]
          simp [ha₁, hb₁, hdet, hc]
      · exact iff_of_false (encard_quadPairRootSet_ne_two_of_det_ne_zero ha₁ hdet)
          (by simp [ha₁, hdet])

end QuadPairRootClassificationCharTwo

section FiniteQuadPairRootCard

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` is finite of `Set.ncard` equal to `0` if and only if one of the six
characteristic-`≠ 2` elimination cases holds. -/
theorem finite_and_ncard_quadPairRootSet_eq_zero_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Finite ∧
        (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).ncard = 0 ↔
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ = 0 ∧
        a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ + 4 * a₁ ^ 2 * c₂ ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ ≠ 0) := by
  rw [finite_and_ncard_quadPairRootSet_eq_iff, Nat.cast_zero,
    encard_quadPairRootSet_eq_zero_iff_of_two_ne_zero hq h2]

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` is finite of `Set.ncard` equal to `1` if and only if one of the five
characteristic-`≠ 2` unique-root conditions holds. -/
theorem finite_and_ncard_quadPairRootSet_eq_one_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Finite ∧
        (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).ncard = 1 ↔
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 - b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 = 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ = 0 ∧
        a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ + 4 * a₁ ^ 2 * c₂ = 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ^ 2 - 4 * a₂ * c₂ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ ≠ 0) := by
  rw [finite_and_ncard_quadPairRootSet_eq_iff, Nat.cast_one,
    encard_quadPairRootSet_eq_one_iff_of_two_ne_zero hq h2]

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` is finite of `Set.ncard` equal to `2` if and only if either `p₁` has
two distinct roots and `p₂` is proportional to `p₁`, or `p₁ = 0` and `p₂` has two distinct roots. -/
theorem finite_and_ncard_quadPairRootSet_eq_two_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Finite ∧
        (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).ncard = 2 ↔
      (a₁ ≠ 0 ∧ b₁ ^ 2 - 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ^ 2 - 4 * a₂ * c₂ ≠ 0) := by
  rw [finite_and_ncard_quadPairRootSet_eq_iff, Nat.cast_ofNat,
    encard_quadPairRootSet_eq_two_iff_of_two_ne_zero hq h2]

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` is finite of `Set.ncard` equal to `0` if and only if one of the six
characteristic-`2` elimination cases holds. -/
theorem finite_and_ncard_quadPairRootSet_eq_zero_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Finite ∧
        (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).ncard = 0 ↔
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ = 0 ∧ a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ ≠ 0) := by
  rw [finite_and_ncard_quadPairRootSet_eq_iff, Nat.cast_zero,
    encard_quadPairRootSet_eq_zero_iff_of_two_eq_zero hq h2]

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` is finite of `Set.ncard` equal to `1` if and only if one of the five
characteristic-`2` unique-root conditions holds. -/
theorem finite_and_ncard_quadPairRootSet_eq_one_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Finite ∧
        (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).ncard = 1 ↔
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ + c₂ * b₁ ^ 2 = 0) ∨
      (a₁ ≠ 0 ∧ b₁ = 0 ∧ a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 = 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ c₁ ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ ≠ 0) := by
  rw [finite_and_ncard_quadPairRootSet_eq_iff, Nat.cast_one,
    encard_quadPairRootSet_eq_one_iff_of_two_eq_zero hq h2]

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` at
`(a₁, b₁, c₁, a₂, b₂, c₂)` is finite of `Set.ncard` equal to `2` if and only if
`(a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0)` or
`(a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ≠ 0)`. -/
theorem finite_and_ncard_quadPairRootSet_eq_two_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).Finite ∧
        (quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).ncard = 2 ↔
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ≠ 0) := by
  rw [finite_and_ncard_quadPairRootSet_eq_iff, Nat.cast_ofNat,
    encard_quadPairRootSet_eq_two_iff_of_two_eq_zero hq h2]

end FiniteQuadPairRootCard

section QuadPairSubtractedConstant

private lemma neg_cross_eq_zero_iff {R : Type*} [CommRing R] (a₁ c₁ a₂ c₂ : R) :
    a₁ * -c₂ - a₂ * -c₁ = 0 ↔ a₁ * c₂ - a₂ * c₁ = 0 := by
  have hid : a₁ * -c₂ - a₂ * -c₁ = -(a₁ * c₂ - a₂ * c₁) := by ring
  rw [hid, neg_eq_zero]

private lemma quad_disc_neg_const {R : Type*} [CommRing R] (a b c : R) :
    b ^ 2 - 4 * a * -c = b ^ 2 + 4 * a * c := by
  ring

private lemma linear_resultant_neg_const {R : Type*} [CommRing R] (b₁ c₁ a₂ b₂ c₂ : R) :
    a₂ * (-c₁) ^ 2 - b₁ * b₂ * -c₁ + -c₂ * b₁ ^ 2 =
      a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ - c₂ * b₁ ^ 2 := by
  ring

private lemma double_root_resultant_neg_const {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ c₂ : R) :
    a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ + 4 * a₁ ^ 2 * -c₂ =
      a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ - 4 * a₁ ^ 2 * c₂ := by
  ring

private lemma cross_num_neg_const {R : Type*} [CommRing R] (a₁ c₁ a₂ c₂ : R) :
    a₂ * -c₁ - a₁ * -c₂ = a₁ * c₂ - a₂ * c₁ := by
  ring

private lemma char_two_add_eq_sub {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x y : R) :
    x + y = x - y := by
  calc
    x + y = (x - y) + 2 * y := by ring
    _ = (x - y) + 0 := by rw [h2, zero_mul]
    _ = x - y := add_zero _

private lemma char_two_linear_resultant_neg_const {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (b₁ c₁ a₂ b₂ c₂ : R) :
    a₂ * (-c₁) ^ 2 + b₁ * b₂ * -c₁ + -c₂ * b₁ ^ 2 =
      a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ - c₂ * b₁ ^ 2 := by
  calc
    a₂ * (-c₁) ^ 2 + b₁ * b₂ * -c₁ + -c₂ * b₁ ^ 2 =
        (a₂ * c₁ ^ 2 - c₂ * b₁ ^ 2) - b₁ * b₂ * c₁ := by ring
    _ = (a₂ * c₁ ^ 2 - c₂ * b₁ ^ 2) + b₁ * b₂ * c₁ := (char_two_add_eq_sub h2 _ _).symm
    _ = a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ - c₂ * b₁ ^ 2 := by ring

private lemma char_two_insep_resultant_neg_const {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (a₁ c₁ a₂ b₂ c₂ : R) :
    a₂ ^ 2 * (-c₁) ^ 2 + a₁ * -c₁ * b₂ ^ 2 + a₁ ^ 2 * (-c₂) ^ 2 =
      a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 - a₁ ^ 2 * c₂ ^ 2 := by
  calc
    a₂ ^ 2 * (-c₁) ^ 2 + a₁ * -c₁ * b₂ ^ 2 + a₁ ^ 2 * (-c₂) ^ 2 =
        a₂ ^ 2 * c₁ ^ 2 - a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 := by ring
    _ = a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 + a₁ ^ 2 * c₂ ^ 2 := by
      rw [← char_two_add_eq_sub h2 (a₂ ^ 2 * c₁ ^ 2)]
    _ = a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 - a₁ ^ 2 * c₂ ^ 2 :=
      char_two_add_eq_sub h2 _ _

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` for the
subtracted-constant-term system `a₁ y ^ 2 + b₁ y - c₁ = 0`, `a₂ y ^ 2 + b₂ y - c₂ = 0` has extended
cardinality `0` if and only if one of the six characteristic-`≠ 2` elimination conditions holds. -/
theorem encard_quadPairRootSet_neg_eq_zero_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ (-c₁) a₂ b₂ (-c₂)).encard = 0 ↔
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ - c₂ * b₁ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 + 4 * a₁ * c₁ = 0 ∧
        a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ - 4 * a₁ ^ 2 * c₂ ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 + 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ (-c₁) ((a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 + 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ ≠ 0) := by
  rw [encard_quadPairRootSet_eq_zero_iff_of_two_ne_zero hq h2,
    quad_disc_neg_const, linear_resultant_neg_const, double_root_resultant_neg_const,
    cross_num_neg_const, ne_eq (a₁ * -c₂ - a₂ * -c₁) 0, neg_cross_eq_zero_iff]
  simp

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` for the
subtracted-constant-term system `a₁ y ^ 2 + b₁ y - c₁ = 0`, `a₂ y ^ 2 + b₂ y - c₂ = 0` has extended
cardinality `1` if and only if one of the five characteristic-`≠ 2` unique-root conditions holds. -/
theorem encard_quadPairRootSet_neg_eq_one_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ (-c₁) a₂ b₂ (-c₂)).encard = 1 ↔
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ - c₂ * b₁ ^ 2 = 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 + 4 * a₁ * c₁ = 0 ∧
        a₂ * b₁ ^ 2 - 2 * a₁ * b₁ * b₂ - 4 * a₁ ^ 2 * c₂ = 0) ∨
      (a₁ ≠ 0 ∧ b₁ ^ 2 + 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ (-c₁) ((a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ^ 2 + 4 * a₂ * c₂ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ ≠ 0) := by
  rw [encard_quadPairRootSet_eq_one_iff_of_two_ne_zero hq h2,
    quad_disc_neg_const a₁ b₁ c₁, quad_disc_neg_const a₂ b₂ c₂,
    linear_resultant_neg_const, double_root_resultant_neg_const, cross_num_neg_const]
  simp

/-- Over a quadratically closed field `F` with `(2 : F) ≠ 0`, `Polynomial.quadPairRootSet` for the
subtracted-constant-term system `a₁ y ^ 2 + b₁ y - c₁ = 0`, `a₂ y ^ 2 + b₂ y - c₂ = 0` has extended
cardinality `2` if and only if
`(a₁ ≠ 0 ∧ b₁ ^ 2 + 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0)` or
`(a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ^ 2 + 4 * a₂ * c₂ ≠ 0)`. -/
theorem encard_quadPairRootSet_neg_eq_two_iff_of_two_ne_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) ≠ 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ (-c₁) a₂ b₂ (-c₂)).encard = 2 ↔
      (a₁ ≠ 0 ∧ b₁ ^ 2 + 4 * a₁ * c₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ^ 2 + 4 * a₂ * c₂ ≠ 0) := by
  rw [encard_quadPairRootSet_eq_two_iff_of_two_ne_zero hq h2,
    quad_disc_neg_const a₁ b₁ c₁, quad_disc_neg_const a₂ b₂ c₂, neg_cross_eq_zero_iff]
  simp

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` for the
subtracted-constant-term system `a₁ y ^ 2 + b₁ y - c₁ = 0`, `a₂ y ^ 2 + b₂ y - c₂ = 0` has extended
cardinality `0` if and only if one of the six characteristic-`2` elimination conditions holds. -/
theorem encard_quadPairRootSet_neg_eq_zero_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ (-c₁) a₂ b₂ (-c₂)).encard = 0 ↔
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ - c₂ * b₁ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ = 0 ∧ a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 - a₁ ^ 2 * c₂ ^ 2 ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ (-c₁) ((a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) ≠ 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ ≠ 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 ∧ c₂ ≠ 0) := by
  rw [encard_quadPairRootSet_eq_zero_iff_of_two_eq_zero hq h2,
    char_two_linear_resultant_neg_const h2, char_two_insep_resultant_neg_const h2,
    cross_num_neg_const, ne_eq (a₁ * -c₂ - a₂ * -c₁) 0, neg_cross_eq_zero_iff]
  simp

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` for the
subtracted-constant-term system `a₁ y ^ 2 + b₁ y - c₁ = 0`, `a₂ y ^ 2 + b₂ y - c₂ = 0` has extended
cardinality `1` if and only if one of the five characteristic-`2` unique-root conditions holds. -/
theorem encard_quadPairRootSet_neg_eq_one_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ (-c₁) a₂ b₂ (-c₂)).encard = 1 ↔
      (a₁ = 0 ∧ b₁ ≠ 0 ∧ a₂ * c₁ ^ 2 + b₁ * b₂ * c₁ - c₂ * b₁ ^ 2 = 0) ∨
      (a₁ ≠ 0 ∧ b₁ = 0 ∧ a₂ ^ 2 * c₁ ^ 2 + a₁ * c₁ * b₂ ^ 2 - a₁ ^ 2 * c₂ ^ 2 = 0) ∨
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
        evalQuad a₁ b₁ (-c₁) ((a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ = 0 ∧ b₂ ≠ 0) := by
  rw [encard_quadPairRootSet_eq_one_iff_of_two_eq_zero hq h2,
    char_two_linear_resultant_neg_const h2, char_two_insep_resultant_neg_const h2,
    cross_num_neg_const]
  simp

/-- Over a quadratically closed field `F` with `(2 : F) = 0`, `Polynomial.quadPairRootSet` for the
subtracted-constant-term system `a₁ y ^ 2 + b₁ y - c₁ = 0`, `a₂ y ^ 2 + b₂ y - c₂ = 0` has extended
cardinality `2` if and only if
`(a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0)` or
`(a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ≠ 0)`. -/
theorem encard_quadPairRootSet_neg_eq_two_iff_of_two_eq_zero {F : Type*} [Field F]
    (hq : IsQuadClosedField F) (h2 : (2 : F) = 0) (a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (quadPairRootSet a₁ b₁ (-c₁) a₂ b₂ (-c₂)).encard = 2 ↔
      (a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₁ * b₂ - a₂ * b₁ = 0 ∧ a₁ * c₂ - a₂ * c₁ = 0) ∨
      (a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ a₂ ≠ 0 ∧ b₂ ≠ 0) := by
  rw [encard_quadPairRootSet_eq_two_iff_of_two_eq_zero hq h2, neg_cross_eq_zero_iff]
  simp

end QuadPairSubtractedConstant

end Polynomial
