/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Gauge

import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Algebraic Core, Algebraic Closure, and Algebraic Convex Separation

This module develops the purely algebraic (non-topological) core and closure operations on subsets
of real vector spaces, together with the algebraic Hahn–Banach core separation theorem:

1. **Algebraic core (`Set.algebraicCore`)**: radial interior
   `{x | ∀ y, ∃ t₀ > 0, ∀ t, 0 ≤ t → t ≤ t₀ → x + t • y ∈ S}`, equivalent two-sided formulation
   (`|t| ≤ t₀`), containment `Set.algebraicCore S ⊆ S`, negation, translation, Cartesian products
   `Set.algebraicCore (S ×ˢ U) = Set.algebraicCore S ×ˢ Set.algebraicCore U`, convexity and radial
   accessibility of `Set.algebraicCore S`, and characterization `gauge S x < 1` when `S` is convex
   and `0 ∈ Set.algebraicCore S`.
2. **Linear accessibility and algebraic closure (`Set.linearlyAccessible`,
   `Set.algebraicClosure`)**: points reachable by a half-open segment from `S` and
   `S ∪ Set.linearlyAccessible S`, with convexity preservation.
3. **Algebraic core separation theorem**: for nonempty convex subsets `A, B ⊆ E` with
   `(Set.algebraicCore A).Nonempty`, `A` and `B` can be separated by a nonzero linear functional on
   `E` if and only if `Disjoint B (Set.algebraicCore A)`.
4. **Non-vacuity and sharpness witnesses on `ℝ × ℝ`**: computation of `Set.algebraicCore` for the
   nonnegative quadrant, separation of a boundary point, and refutation of separation when `B` meets
   `Set.algebraicCore A`.

## Main declarations

* `Set.algebraicCore`, `Set.algebraicCore_def`, `Set.mem_algebraicCore_iff`,
  `Set.mem_algebraicCore_iff_abs`, `Set.algebraicCore_subset`, `Set.algebraicCore_mono`,
  `Set.algebraicCore_neg`, `Set.algebraicCore_vadd`, `Set.algebraicCore_prod`,
  `Set.algebraicCore_Iic`, `Set.algebraicCore_Ici`,
  `Convex.algebraicCore`, `Convex.openSegment_mem_algebraicCore`,
  `Convex.mem_algebraicCore_iff_gauge_lt_one`.
* `Set.linearlyAccessible`, `Set.linearlyAccessible_def`, `Set.mem_linearlyAccessible_iff`,
  `Set.algebraicClosure`, `Set.algebraicClosure_def`, `Set.mem_algebraicClosure_iff`,
  `Set.subset_algebraicClosure`, `Set.algebraicClosure_mono`, `Convex.algebraicClosure`.
* `Convex.exists_ne_zero_separating_of_disjoint_algebraicCore`,
  `Convex.exists_ne_zero_separating_iff_disjoint_algebraicCore`,
  `Convex.exists_ne_zero_separating_symm_iff_disjoint_algebraicCore`.
* `Set.algebraicCore_nonnegProd`, `Set.exists_separating_nonnegProd_zero`,
  `Set.not_exists_separating_nonnegProd_one`.
-/

@[expose] public section

open Set
open scoped Pointwise

section AlgebraicCore

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

namespace Set

/-- The algebraic core (radial interior) of a subset `S ⊆ E` in a real vector space `E`:
the set of points `x ∈ E` such that for every direction `y ∈ E`, `x + t • y ∈ S` for all
sufficiently small `t ≥ 0`. -/
def algebraicCore (S : Set E) : Set E :=
  {x : E | ∀ y : E, ∃ t₀ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → x + t • y ∈ S}

/-- Definitional unfolding of `Set.algebraicCore`. -/
lemma algebraicCore_def (S : Set E) :
    algebraicCore S =
      {x : E | ∀ y : E, ∃ t₀ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → x + t • y ∈ S} := rfl

/-- Membership characterization for `Set.algebraicCore`. -/
@[simp, grind =] lemma mem_algebraicCore_iff {S : Set E} {x : E} :
    x ∈ algebraicCore S ↔
      ∀ y : E, ∃ t₀ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → x + t • y ∈ S := .rfl

/-- Two-sided (`|t| ≤ t₀`) membership characterization of `Set.algebraicCore`. -/
theorem mem_algebraicCore_iff_abs {S : Set E} {x : E} :
    x ∈ algebraicCore S ↔
      ∀ y : E, ∃ t₀ > (0 : ℝ), ∀ t : ℝ, |t| ≤ t₀ → x + t • y ∈ S := by
  refine ⟨fun hx y ↦ ?_, fun hx y ↦ ?_⟩
  · obtain ⟨t₁, ht₁, h₁⟩ := hx y
    obtain ⟨t₂, ht₂, h₂⟩ := hx (-y)
    refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht ↦ ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · exact h₁ t ht0 ((abs_of_nonneg ht0 ▸ ht).trans (min_le_left _ _))
    · have hmem := h₂ (-t) (neg_nonneg.mpr ht0)
        ((abs_of_nonpos ht0 ▸ ht).trans (min_le_right _ _))
      simpa [neg_smul, smul_neg] using hmem
  · obtain ⟨t₀, ht₀, h⟩ := hx y
    exact ⟨t₀, ht₀, fun t ht0 htt₀ ↦ h t (by rwa [abs_of_nonneg ht0])⟩

/-- Every point of the algebraic core of `S` belongs to `S`. -/
theorem algebraicCore_subset (S : Set E) : algebraicCore S ⊆ S := fun x hx ↦ by
  obtain ⟨t₀, ht₀, h⟩ := hx 0
  simpa using h 0 le_rfl ht₀.le

/-- Monotonicity of `Set.algebraicCore`. -/
theorem algebraicCore_mono {S T : Set E} (h : S ⊆ T) : algebraicCore S ⊆ algebraicCore T :=
  fun _ hx y ↦ let ⟨t₀, ht₀, hy⟩ := hx y; ⟨t₀, ht₀, fun t ht0 htt₀ ↦ h (hy t ht0 htt₀)⟩

/-- The algebraic core commutes with negation: `algebraicCore (-S) = -algebraicCore S`. -/
@[simp] theorem algebraicCore_neg (S : Set E) : algebraicCore (-S) = -algebraicCore S := by
  ext x
  simp only [mem_neg, mem_algebraicCore_iff]
  constructor <;> intro hx y
  · obtain ⟨t₀, ht₀, h⟩ := hx (-y)
    refine ⟨t₀, ht₀, fun t ht0 htt₀ ↦ ?_⟩
    have hmem : x + t • (-y) ∈ -S := h t ht0 htt₀
    simpa [mem_neg, smul_neg, neg_add_rev, add_comm] using hmem
  · obtain ⟨t₀, ht₀, h⟩ := hx (-y)
    refine ⟨t₀, ht₀, fun t ht0 htt₀ ↦ ?_⟩
    have hmem := h t ht0 htt₀
    change -(x + t • y) ∈ S
    simpa [smul_neg, neg_add_rev, add_comm] using hmem

/-- The algebraic core commutes with translation by a vector. -/
theorem algebraicCore_vadd (v : E) (S : Set E) :
    algebraicCore (v +ᵥ S) = v +ᵥ algebraicCore S := by
  ext x
  simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_algebraicCore_iff]
  constructor <;> intro hx y <;> obtain ⟨t₀, ht₀, h⟩ := hx y <;>
    exact ⟨t₀, ht₀, fun t ht0 htt₀ ↦ by simpa [add_assoc, add_left_comm] using h t ht0 htt₀⟩

/-- The algebraic core of a Cartesian product equals the product of the algebraic cores. -/
@[simp] theorem algebraicCore_prod (S : Set E) (U : Set F) :
    algebraicCore (S ×ˢ U) = algebraicCore S ×ˢ algebraicCore U := by
  ext ⟨a, b⟩
  simp only [mem_prod, mem_algebraicCore_iff_abs]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨hS, hU⟩ ⟨x, y⟩ ↦ ?_⟩
  · obtain ⟨t₀, ht₀, ht⟩ := h (x, 0)
    exact ⟨t₀, ht₀, fun t htab ↦ (ht t htab).1⟩
  · obtain ⟨t₀, ht₀, ht⟩ := h (0, y)
    exact ⟨t₀, ht₀, fun t htab ↦ (ht t htab).2⟩
  · obtain ⟨t₁, ht₁, h₁⟩ := hS x
    obtain ⟨t₂, ht₂, h₂⟩ := hU y
    exact ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t htab ↦
      ⟨h₁ t (htab.trans (min_le_left _ _)), h₂ t (htab.trans (min_le_right _ _))⟩⟩

/-- An open half-space `{x | l x < r}` equals its own algebraic core for any `l : E →ₗ[ℝ] ℝ`. -/
theorem algebraicCore_lt (l : E →ₗ[ℝ] ℝ) (r : ℝ) :
    algebraicCore {x : E | l x < r} = {x : E | l x < r} := by
  refine Subset.antisymm (algebraicCore_subset _) fun x hx y ↦ ?_
  dsimp at hx
  refine ⟨(r - l x) / (2 * (|l y| + 1)),
    div_pos (sub_pos.mpr hx) (by positivity), fun t ht0 htt ↦ ?_⟩
  change l (x + t • y) < r
  simp only [map_add, map_smul, smul_eq_mul]
  have h1 : t * l y ≤ t * |l y| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0
  have h2 : t * (|l y| + 1) ≤ (r - l x) / 2 :=
    (mul_le_mul_of_nonneg_right htt (by positivity)).trans_eq (by field_simp)
  have h3 : t * |l y| ≤ t * (|l y| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0
  have h4 : t * l y ≤ (r - l x) / 2 := h1.trans (h3.trans h2)
  linarith

/-- In `ℝ`, the algebraic core of `(-∞, r]` is `(-∞, r)`. -/
@[simp] theorem algebraicCore_Iic (r : ℝ) :
    algebraicCore (Iic r) = Iio r := by
  ext x
  simp only [mem_algebraicCore_iff, mem_Iic, mem_Iio]
  constructor
  · intro hx
    obtain ⟨t₀, ht₀, h⟩ := hx 1
    have hle : x + t₀ * 1 ≤ r := h t₀ ht₀.le le_rfl
    linarith
  · intro hxr y
    refine ⟨(r - x) / (2 * (|y| + 1)), div_pos (sub_pos.mpr hxr) (by positivity),
      fun t ht0 htt ↦ ?_⟩
    have h1 : t * y ≤ t * |y| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0
    have h2 : t * |y| ≤ t * (|y| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0
    have h3 : t * (|y| + 1) ≤ (r - x) / 2 :=
      (mul_le_mul_of_nonneg_right htt (by positivity)).trans_eq (by field_simp)
    change x + t * y ≤ r
    linarith [h1.trans (h2.trans h3)]

/-- In `ℝ`, the algebraic core of `[r, ∞)` is `(r, ∞)`. -/
@[simp] theorem algebraicCore_Ici (r : ℝ) :
    algebraicCore (Ici r) = Ioi r := by
  have heq : Ici r = -Iic (-r) := by ext x; simp
  rw [heq, algebraicCore_neg, algebraicCore_Iic]
  ext x
  simp

end Set

/-- If `S` is convex, then its algebraic core `Set.algebraicCore S` is convex. -/
theorem Convex.algebraicCore {S : Set E} (hS : Convex ℝ S) : Convex ℝ (Set.algebraicCore S) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab y
  obtain ⟨t₁, ht₁, h₁⟩ := hx₁ y
  obtain ⟨t₂, ht₂, h₂⟩ := hx₂ y
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht0 htt ↦ ?_⟩
  have hcomb : (a • x₁ + b • x₂) + t • y = a • (x₁ + t • y) + b • (x₂ + t • y) := by
    rw [smul_add, smul_add]
    calc a • x₁ + b • x₂ + t • y = a • x₁ + b • x₂ + (a + b) • (t • y) := by rw [hab, one_smul]
      _ = a • x₁ + a • (t • y) + (b • x₂ + b • (t • y)) := by rw [add_smul]; abel
  rw [hcomb]
  exact hS (h₁ t ht0 (htt.trans (min_le_left _ _)))
    (h₂ t ht0 (htt.trans (min_le_right _ _))) ha hb hab

/-- If `S` is convex, `x ∈ Set.algebraicCore S`, `y ∈ S`, and `0 < t ≤ 1`, then
`(1 - t) • y + t • x ∈ Set.algebraicCore S`. -/
theorem Convex.openSegment_mem_algebraicCore {S : Set E} (hS : Convex ℝ S) {x y : E}
    (hx : x ∈ Set.algebraicCore S) (hy : y ∈ S) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • y + t • x ∈ Set.algebraicCore S := by
  intro w
  obtain ⟨t₀, ht₀, h⟩ := hx w
  refine ⟨t * t₀, mul_pos ht0 ht₀, fun s hs0 hst ↦ ?_⟩
  have hs_div : s / t ≤ t₀ := (div_le_iff₀ ht0).mpr (hst.trans_eq (mul_comm _ _))
  have hcomb : ((1 - t) • y + t • x) + s • w = (1 - t) • y + t • (x + (s / t) • w) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ht0.ne']; abel
  rw [hcomb]
  exact hS hy (h (s / t) (div_nonneg hs0 ht0.le) hs_div) (sub_nonneg.mpr ht1) ht0.le (by ring)

/-- If `S` is convex and `0 ∈ Set.algebraicCore S`, then `S` is absorbent. -/
theorem Convex.absorbent_of_zero_mem_algebraicCore {S : Set E}
    (h0 : (0 : E) ∈ Set.algebraicCore S) : Absorbent ℝ S := by
  intro y
  obtain ⟨t₀, ht₀, h⟩ := (Set.mem_algebraicCore_iff_abs.mp h0) y
  refine Absorbs.of_norm ⟨t₀⁻¹, fun c hc ↦ Set.singleton_subset_iff.mpr ?_⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp only [norm_zero] at hc; exact (inv_pos.mpr ht₀).not_ge hc
  have habs : |c⁻¹| ≤ t₀ := by
    rw [abs_inv, ← Real.norm_eq_abs]
    exact inv_le_of_inv_le₀ ht₀ hc
  refine ⟨c⁻¹ • y, ?_, ?_⟩
  · simpa using h c⁻¹ habs
  · dsimp only; rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]

/-- For a convex set `S` with `0 ∈ Set.algebraicCore S`, membership in `Set.algebraicCore S` is
equivalent to `gauge S x < 1`. -/
theorem Convex.mem_algebraicCore_iff_gauge_lt_one {S : Set E} (hS : Convex ℝ S)
    (h0 : (0 : E) ∈ Set.algebraicCore S) {x : E} :
    x ∈ Set.algebraicCore S ↔ gauge S x < 1 := by
  have habs : Absorbent ℝ S := Convex.absorbent_of_zero_mem_algebraicCore h0
  constructor
  · intro hx
    obtain ⟨t₀, ht₀, h⟩ := hx x
    have hxS : (1 + t₀) • x ∈ S := by
      have heq : x + t₀ • x = (1 + t₀) • x := by rw [add_smul, one_smul]
      rw [← heq]; exact h t₀ ht₀.le le_rfl
    have hle : gauge S ((1 + t₀) • x) ≤ 1 := gauge_le_one_of_mem hxS
    rw [gauge_smul_of_nonneg (by positivity), smul_eq_mul] at hle
    by_contra! hge
    have : 1 + t₀ ≤ (1 + t₀) * gauge S x := le_mul_of_one_le_right (by positivity) hge
    linarith
  · intro hx y
    obtain ⟨r, hr_lt, hr1⟩ := exists_between hx
    have hr0 : 0 < r := (gauge_nonneg x).trans_lt hr_lt
    obtain ⟨b, hb0, hbr, s, hs, hxs⟩ := exists_lt_of_gauge_lt habs hr_lt
    obtain ⟨t₀, ht₀, h0y⟩ := (Set.mem_algebraicCore_iff_abs.mp h0) y
    refine ⟨(1 - b) * t₀, mul_pos (sub_pos.mpr (hbr.trans hr1)) ht₀, fun t ht0 htt ↦ ?_⟩
    have hb1 : b < 1 := hbr.trans hr1
    have hdiv : |t / (1 - b)| ≤ t₀ := by
      rw [abs_div, abs_of_pos (sub_pos.mpr hb1)]
      exact (div_le_iff₀ (sub_pos.mpr hb1)).mpr ((abs_of_nonneg ht0 ▸ htt).trans_eq (mul_comm _ _))
    have hy_mem : (t / (1 - b)) • y ∈ S := by simpa using h0y (t / (1 - b)) hdiv
    have hcomb : x + t • y = b • s + (1 - b) • ((t / (1 - b)) • y) := by
      rw [← hxs, smul_smul, mul_div_cancel₀ _ (sub_pos.mpr hb1).ne']
    rw [hcomb]
    exact hS hs hy_mem hb0.le (sub_nonneg.mpr hb1.le) (by ring)

end AlgebraicCore

section LinearAccessibilityAndClosure

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Set

/-- The set of linearly accessible points of `S ⊆ E`: points `x ∈ E` for which there exists
`x₀ ∈ S \ {x}` such that the half-open segment `[x₀, x)` lies in `S`. -/
def linearlyAccessible (S : Set E) : Set E :=
  {x : E | ∃ x₀ ∈ S \ {x}, ∀ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • x₀ + t • x ∈ S}

/-- Definitional unfolding of `Set.linearlyAccessible`. -/
lemma linearlyAccessible_def (S : Set E) :
    linearlyAccessible S =
      {x : E | ∃ x₀ ∈ S \ {x}, ∀ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • x₀ + t • x ∈ S} := rfl

/-- Membership characterization for `Set.linearlyAccessible`. -/
@[simp, grind =] lemma mem_linearlyAccessible_iff {S : Set E} {x : E} :
    x ∈ linearlyAccessible S ↔
      ∃ x₀ ∈ S \ {x}, ∀ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • x₀ + t • x ∈ S := .rfl

/-- The algebraic closure `S ∪ linearlyAccessible S` of a subset `S ⊆ E`. -/
def algebraicClosure (S : Set E) : Set E :=
  S ∪ linearlyAccessible S

/-- Definitional unfolding of `Set.algebraicClosure`. -/
lemma algebraicClosure_def (S : Set E) :
    algebraicClosure S = S ∪ linearlyAccessible S := rfl

/-- Membership characterization for `Set.algebraicClosure`. -/
@[simp, grind =] lemma mem_algebraicClosure_iff {S : Set E} {x : E} :
    x ∈ algebraicClosure S ↔ x ∈ S ∨ x ∈ linearlyAccessible S := .rfl

/-- Every set is contained in its algebraic closure. -/
theorem subset_algebraicClosure (S : Set E) : S ⊆ algebraicClosure S :=
  fun _ hx ↦ Or.inl hx

/-- Monotonicity of `Set.algebraicClosure`. -/
theorem algebraicClosure_mono {S T : Set E} (h : S ⊆ T) :
    algebraicClosure S ⊆ algebraicClosure T := by
  rintro x (hx | ⟨x₀, ⟨hx₀S, hx₀x⟩, hseg⟩)
  · exact Or.inl (h hx)
  · exact Or.inr ⟨x₀, ⟨h hx₀S, hx₀x⟩, fun t ht ↦ h (hseg t ht)⟩

end Set

/-- If `S` is convex, then `Set.algebraicClosure S` is convex. -/
theorem Convex.algebraicClosure {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ (Set.algebraicClosure S) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hx₂
  rcases eq_or_lt_of_le hb with rfl | hb'
  · rw [add_zero] at hab; subst hab; simpa using hx₁
  have hwitness : ∀ x ∈ Set.algebraicClosure S, ∃ w ∈ S,
      ∀ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • w + t • x ∈ S := by
    rintro x (hx | ⟨x₀, ⟨hx₀S, _⟩, hseg⟩)
    · exact ⟨x, hx, fun t _ ↦ by
        have : (1 - t) • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]
        rw [this]; exact hx⟩
    · exact ⟨x₀, hx₀S, hseg⟩
  obtain ⟨w₁, hw₁, hseg₁⟩ := hwitness x₁ hx₁
  obtain ⟨w₂, hw₂, hseg₂⟩ := hwitness x₂ hx₂
  set w := a • w₁ + b • w₂
  set z := a • x₁ + b • x₂
  have hwS : w ∈ S := hS hw₁ hw₂ ha hb hab
  by_cases hzw : z = w
  · rw [hzw]; exact Set.subset_algebraicClosure S hwS
  · refine Or.inr ⟨w, ⟨hwS, fun h ↦ hzw h.symm⟩, fun t ht ↦ ?_⟩
    have hcomb : (1 - t) • w + t • z =
        a • ((1 - t) • w₁ + t • x₁) + b • ((1 - t) • w₂ + t • x₂) := by
      simp only [w, z, smul_add, smul_smul]
      module
    rw [hcomb]
    exact hS (hseg₁ t ht) (hseg₂ t ht) ha hb hab

end LinearAccessibilityAndClosure

section CoreSeparation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Algebraic core separation (sufficiency)**: if `A, B ⊆ E` are nonempty convex sets with
`(Set.algebraicCore A).Nonempty` and `Disjoint B (Set.algebraicCore A)`, then there exist a
nonzero linear functional `f : E →ₗ[ℝ] ℝ` and a scalar `α : ℝ` such that `f x ≤ α` for all
`x ∈ A` and `α ≤ f y` for all `y ∈ B`. -/
theorem Convex.exists_ne_zero_separating_of_disjoint_algebraicCore {A B : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hAc : (Set.algebraicCore A).Nonempty)
    (hBne : B.Nonempty) (hdisj : Disjoint B (Set.algebraicCore A)) :
    ∃ (f : E →ₗ[ℝ] ℝ) (α : ℝ), f ≠ 0 ∧ (∀ x ∈ A, f x ≤ α) ∧ (∀ y ∈ B, α ≤ f y) := by
  obtain ⟨a₀, ha₀⟩ := hAc
  obtain ⟨b₀, hb₀⟩ := hBne
  let z₀ : E := b₀ - a₀
  let D : Set E := {d : E | ∃ a ∈ Set.algebraicCore A, ∃ b ∈ B, d = a - b + z₀}
  have hD_conv : Convex ℝ D := by
    rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ u v hu hv huv
    refine ⟨u • a₁ + v • a₂, hA.algebraicCore ha₁ ha₂ hu hv huv,
      u • b₁ + v • b₂, hB hb₁ hb₂ hu hv huv, ?_⟩
    have hz : u • z₀ + v • z₀ = z₀ := by rw [← add_smul, huv, one_smul]
    calc u • (a₁ - b₁ + z₀) + v • (a₂ - b₂ + z₀)
        = (u • a₁ + v • a₂) - (u • b₁ + v • b₂) + (u • z₀ + v • z₀) := by module
      _ = (u • a₁ + v • a₂) - (u • b₁ + v • b₂) + z₀ := by rw [hz]
  have h0D_core : (0 : E) ∈ Set.algebraicCore D := by
    intro y
    obtain ⟨t₀, ht₀, hy⟩ := (Set.mem_algebraicCore_iff_abs.mp ha₀) y
    refine ⟨t₀ / 2, half_pos ht₀, fun t ht0 htt ↦ ?_⟩
    have ht_half : |(2 * t)| ≤ t₀ := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    have ha_mid : a₀ + t • y ∈ Set.algebraicCore A := by
      have heq : a₀ + t • y = ((1 : ℝ) - 1 / 2) • (a₀ + (2 * t) • y) + (1 / 2 : ℝ) • a₀ := by
        module
      rw [heq]
      exact hA.openSegment_mem_algebraicCore ha₀ (hy (2 * t) ht_half) (by norm_num) (by norm_num)
    refine ⟨a₀ + t • y, ha_mid, b₀, hb₀, ?_⟩
    simp [z₀]
  have hz₀_notMem : z₀ ∉ D := by
    rintro ⟨a, ha, b, hb, hab⟩
    have heq : a = b := by
      have := congrArg (· - z₀) hab
      simpa [sub_eq_zero] using this.symm
    exact (Set.disjoint_left.mp hdisj hb) (heq ▸ ha)
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hz₀_notMem (h ▸ Set.algebraicCore_subset D h0D_core)
  have hD_abs : Absorbent ℝ D := Convex.absorbent_of_zero_mem_algebraicCore h0D_core
  have hgauge_ge : 1 ≤ gauge D z₀ :=
    le_gauge_of_notMem (hD_conv.starConvex (Set.algebraicCore_subset D h0D_core))
      (hD_abs z₀) (by simpa using hz₀_notMem)
  let p : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton z₀ 1 hz₀_ne
  have hp_le : ∀ x : p.domain, p x ≤ gauge D x := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [smul_eq_mul, mul_one]
    rcases le_or_gt r 0 with hr | hr
    · exact hr.trans (gauge_nonneg _)
    · rw [gauge_smul_of_nonneg hr.le, smul_eq_mul, RingHom.id_apply]
      exact le_mul_of_one_le_right hr.le hgauge_ge
  obtain ⟨f, hf_eq, hf_le⟩ := exists_extension_of_le_sublinear p (gauge D)
    (fun c hc x ↦ by simpa [smul_eq_mul] using gauge_smul_of_nonneg hc.le x)
    (gauge_add_le hD_conv hD_abs) hp_le
  have hfz₀ : f z₀ = 1 := by
    have h := hf_eq ⟨z₀, Submodule.mem_span_singleton_self z₀⟩
    rwa [LinearPMap.mkSpanSingleton_apply ℝ ℝ hz₀_ne] at h
  have hf_ne : f ≠ 0 := fun h ↦ by simp [h] at hfz₀
  have hf_core_le : ∀ a ∈ Set.algebraicCore A, ∀ b ∈ B, f a ≤ f b := fun a ha b hb ↦ by
    have had : a - b + z₀ ∈ D := ⟨a, ha, b, hb, rfl⟩
    have hle : f (a - b + z₀) ≤ 1 := (hf_le _).trans (gauge_le_one_of_mem had)
    rw [map_add, map_sub, hfz₀] at hle
    linarith
  have hf_le_all : ∀ a ∈ A, ∀ b ∈ B, f a ≤ f b := fun a ha b hb ↦ by
    by_contra! hgt
    have hgap : 0 < f a - f b := sub_pos.mpr hgt
    let t : ℝ := min (1 / 2) ((f a - f b) / (2 * (|f a₀ - f a| + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hgap (by positivity))
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hmem : (1 - t) • a + t • a₀ ∈ Set.algebraicCore A :=
      hA.openSegment_mem_algebraicCore ha₀ ha ht0 ht1
    have hle := hf_core_le _ hmem b hb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
    have hbd1 : t ≤ (f a - f b) / (2 * (|f a₀ - f a| + 1)) := min_le_right _ _
    have hbd2 : t * (|f a₀ - f a| + 1) ≤ (f a - f b) / 2 :=
      (mul_le_mul_of_nonneg_right hbd1 (by positivity)).trans_eq
        (by field_simp)
    have hbd3 : t * (f a - f a₀) ≤ t * |f a₀ - f a| :=
      mul_le_mul_of_nonneg_left (by rw [← abs_neg (f a₀ - f a), neg_sub]; exact le_abs_self _)
        ht0.le
    linarith [ht0]
  have hBdd : BddAbove (f '' A) := ⟨f b₀, by rintro _ ⟨a, ha, rfl⟩; exact hf_le_all a ha b₀ hb₀⟩
  have hAne : (f '' A).Nonempty := ⟨f a₀, a₀, Set.algebraicCore_subset A ha₀, rfl⟩
  refine ⟨f, sSup (f '' A), hf_ne, fun a ha ↦ le_csSup hBdd ⟨a, ha, rfl⟩, fun b hb ↦ ?_⟩
  exact csSup_le hAne (by rintro _ ⟨a, ha, rfl⟩; exact hf_le_all a ha b hb)

/-- **Algebraic core separation theorem**: for nonempty convex subsets `A, B ⊆ E` with
`(Set.algebraicCore A).Nonempty`, there exist a nonzero linear functional `f : E →ₗ[ℝ] ℝ` and a
scalar `α : ℝ` with `f x ≤ α` on `A` and `α ≤ f y` on `B` if and only if
`Disjoint B (Set.algebraicCore A)`. -/
theorem Convex.exists_ne_zero_separating_iff_disjoint_algebraicCore {A B : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hAc : (Set.algebraicCore A).Nonempty)
    (hBne : B.Nonempty) :
    (∃ (f : E →ₗ[ℝ] ℝ) (α : ℝ), f ≠ 0 ∧ (∀ x ∈ A, f x ≤ α) ∧ (∀ y ∈ B, α ≤ f y)) ↔
      Disjoint B (Set.algebraicCore A) := by
  refine ⟨fun ⟨f, α, hf_ne, hfa, hfb⟩ ↦ Set.disjoint_left.mpr fun x hxB hxA ↦ ?_,
    fun hdisj ↦ hA.exists_ne_zero_separating_of_disjoint_algebraicCore hB hAc hBne hdisj⟩
  have hfx : f x = α := le_antisymm (hfa x (Set.algebraicCore_subset A hxA)) (hfb x hxB)
  have ⟨v, hv⟩ : ∃ v : E, f v ≠ 0 := by
    by_contra! hzero
    exact hf_ne (LinearMap.ext hzero)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · obtain ⟨t₀, ht₀, h⟩ := hxA (-v)
    have hmem : x + t₀ • (-v) ∈ A := h t₀ ht₀.le le_rfl
    have hle := hfa _ hmem
    rw [map_add, map_smul, map_neg, smul_eq_mul, hfx] at hle
    nlinarith
  · obtain ⟨t₀, ht₀, h⟩ := hxA v
    have hmem : x + t₀ • v ∈ A := h t₀ ht₀.le le_rfl
    have hle := hfa _ hmem
    rw [map_add, map_smul, smul_eq_mul, hfx] at hle
    nlinarith

/-- Symmetric two-disjunct formulation of the algebraic core separation theorem: nonempty convex
sets `A, B ⊆ E` with `(Set.algebraicCore A).Nonempty` can be separated by a nonzero linear
functional in either orientation if and only if `Disjoint B (Set.algebraicCore A)`. -/
theorem Convex.exists_ne_zero_separating_symm_iff_disjoint_algebraicCore {A B : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hAc : (Set.algebraicCore A).Nonempty)
    (hBne : B.Nonempty) :
    (∃ (f : E →ₗ[ℝ] ℝ) (α : ℝ), f ≠ 0 ∧
      (((∀ x ∈ A, f x ≤ α) ∧ (∀ y ∈ B, α ≤ f y)) ∨
        ((∀ x ∈ A, α ≤ f x) ∧ (∀ y ∈ B, f y ≤ α)))) ↔
      Disjoint B (Set.algebraicCore A) := by
  rw [← hA.exists_ne_zero_separating_iff_disjoint_algebraicCore hB hAc hBne]
  constructor
  · rintro ⟨f, α, hf, h | h⟩
    · exact ⟨f, α, hf, h.1, h.2⟩
    · exact ⟨-f, -α, neg_ne_zero.mpr hf,
        fun x hx ↦ by simpa using neg_le_neg (h.1 x hx),
        fun y hy ↦ by simpa using neg_le_neg (h.2 y hy)⟩
  · rintro ⟨f, α, hf, hA_le, hB_ge⟩
    exact ⟨f, α, hf, Or.inl ⟨hA_le, hB_ge⟩⟩

end CoreSeparation

section Witnesses

namespace Set

/-- Non-vacuity witness on `ℝ × ℝ`: the algebraic core of `[0, ∞) × [0, ∞)` is
`(0, ∞) × (0, ∞)`. -/
theorem algebraicCore_nonnegProd :
    algebraicCore (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  ext ⟨x₁, x₂⟩
  simp only [mem_prod, mem_algebraicCore_iff, mem_Ici, mem_Ioi]
  constructor
  · intro h
    obtain ⟨t₁, ht₁, h₁⟩ := h (-1, 0)
    obtain ⟨t₂, ht₂, h₂⟩ := h (0, -1)
    have hx₁ := (h₁ t₁ ht₁.le le_rfl).1
    have hx₂ := (h₂ t₂ ht₂.le le_rfl).2
    simp only [Prod.smul_mk, smul_eq_mul, mul_neg, mul_one, mul_zero, Prod.mk_add_mk,
      add_zero] at hx₁ hx₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩
    let d := max |y₁| |y₂| + 1
    have hd : 0 < d := by positivity
    refine ⟨min x₁ x₂ / d, div_pos (lt_min hx₁ hx₂) hd, fun t ht0 htt ↦ ?_⟩
    have hbd : t * d ≤ min x₁ x₂ :=
      (mul_le_mul_of_nonneg_right htt hd.le).trans_eq (div_mul_cancel₀ _ hd.ne')
    have hy₁ : t * (-y₁) ≤ t * |y₁| := mul_le_mul_of_nonneg_left (neg_le_abs _) ht0
    have hy₂ : t * (-y₂) ≤ t * |y₂| := mul_le_mul_of_nonneg_left (neg_le_abs _) ht0
    have h1 : t * |y₁| ≤ t * d :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (by linarith)) ht0
    have h2 : t * |y₂| ≤ t * d :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (by linarith)) ht0
    have hm1 : min x₁ x₂ ≤ x₁ := min_le_left _ _
    have hm2 : min x₁ x₂ ≤ x₂ := min_le_right _ _
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩

/-- Positive separation witness on `ℝ × ℝ`: `[0, ∞) × [0, ∞)` and `{(0, 0)}` are separated by a
nonzero linear functional. -/
theorem exists_separating_nonnegProd_zero :
    ∃ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (α : ℝ),
      f ≠ 0 ∧ (∀ x ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), f x ≤ α) ∧
        (∀ y ∈ ({(0, 0)} : Set (ℝ × ℝ)), α ≤ f y) := by
  have hA : Convex ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := (convex_Ici 0).prod (convex_Ici 0)
  have hAc : (algebraicCore (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))).Nonempty := by
    rw [algebraicCore_nonnegProd]
    exact ⟨(1, 1), by simp⟩
  refine hA.exists_ne_zero_separating_of_disjoint_algebraicCore (convex_singleton (0, 0)) hAc
    (singleton_nonempty _) ?_
  rw [algebraicCore_nonnegProd, disjoint_singleton_left]
  simp

/-- Hypothesis-sharpness witness on `ℝ × ℝ`: when `B = {(1, 1)}` meets
`Set.algebraicCore ([0, ∞) × [0, ∞))`, no nonzero linear functional separates `[0, ∞) × [0, ∞)` and
`{(1, 1)}`. -/
theorem not_exists_separating_nonnegProd_one :
    ¬ ∃ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (α : ℝ),
      f ≠ 0 ∧ (∀ x ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), f x ≤ α) ∧
        (∀ y ∈ ({(1, 1)} : Set (ℝ × ℝ)), α ≤ f y) := by
  have hA : Convex ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := (convex_Ici 0).prod (convex_Ici 0)
  have hAc : (algebraicCore (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))).Nonempty := by
    rw [algebraicCore_nonnegProd]
    exact ⟨(1, 1), by simp⟩
  rw [hA.exists_ne_zero_separating_iff_disjoint_algebraicCore (convex_singleton (1, 1)) hAc
    (singleton_nonempty _), algebraicCore_nonnegProd, disjoint_singleton_left]
  simp

end Set

end Witnesses
