/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Geometrically Convex Sets and Multiplicative (`GG`-) Convexity

This module develops geometrically convex subsets of `(0, ∞)`, multiplicatively convex
(`PaperLib.IsGGConvexOn`), multiplicatively concave (`PaperLib.IsGGConcaveOn`), and strictly
multiplicatively convex (`PaperLib.IsStrictGGConvexOn`) functions, logarithmic-exponential duality
to classical convexity, and first-order elasticity monotonicity characterizations, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.IsGeomConvexSet`: geometric convexity of a subset `s ⊆ (0, ∞)`.
* `PaperLib.IsGGConvexOn`: multiplicative (`GG`-) convexity on a geometrically convex set `s`.
* `PaperLib.IsGGConcaveOn`: multiplicative (`GG`-) concavity on a geometrically convex set `s`.
* `PaperLib.IsStrictGGConvexOn`: strict multiplicative (`GG`-) convexity on `s`.

## Main results

* `PaperLib.isGeomConvexSet_iff_ordConnected`, `PaperLib.IsGeomConvexSet.convex_preimage_exp`,
  `PaperLib.IsGeomConvexSet.convex_image_log`, `PaperLib.isGeomConvexSet_Ioi_zero`,
  `PaperLib.isGeomConvexSet_Ioo`, `PaperLib.isGeomConvexSet_Icc`.
* `PaperLib.IsStrictGGConvexOn.isGGConvexOn`, `PaperLib.isGGConvexOn_iff_convexOn_log_comp_exp`,
  `PaperLib.isStrictGGConvexOn_iff_strictConvexOn_log_comp_exp`, `PaperLib.isGGConcaveOn_iff_inv`.
* `PaperLib.isGGConvexOn_iff_monotoneOn_mul_deriv_div`,
  `PaperLib.isGGConcaveOn_iff_antitoneOn_mul_deriv_div`,
  `PaperLib.IsGeomConvexSet.isStrictGGConvexOn_of_strictMonoOn_mul_deriv_div`.
* `PaperLib.exists_isStrictGGConvexOn_Ioi_zero`,
  `PaperLib.exists_pos_isGGConcaveOn_not_isGGConvexOn`.

## References

* C. P. Niculescu (2000), *Convexity according to the geometric mean*, Mathematical Inequalities &
  Applications 3(2), 155–167, `doi:10.7153/mia-03-19`.
* C. P. Niculescu (2011), *The Hermite–Hadamard inequality for log-convex functions*, Nonlinear
  Analysis: Theory, Methods & Applications 75(2), 662–669, `doi:10.1016/j.na.2011.08.066`.
* B.-Y. Xi, R.-F. Bai, and F. Qi (2012), *Hermite–Hadamard type inequalities for the m- and
  (α, m)-geometrically convex functions*, Aequationes mathematicae 84(3), 261–269,
  `doi:10.1007/s00010-011-0114-x`.
* D. S. Mitrinović (1970), *Analytic Inequalities*, Springer, `doi:10.1007/978-3-642-99970-3`.
* E. F. Beckenbach and R. Bellman (1965), *Inequalities*, Springer,
  `doi:10.1007/978-3-662-35199-4`.
-/

public section

namespace PaperLib

/-! ### Geometrically convex subsets of `(0, ∞)` -/

/-- A subset `s` of the positive half-line `(0, ∞)` is geometrically convex if `s ⊆ (0, ∞)` and
`x ^ (1 - k) * y ^ k ∈ s` for all `x, y ∈ s` and `k ∈ [0, 1]`. -/
@[expose]
def IsGeomConvexSet (s : Set ℝ) : Prop :=
  s ⊆ Set.Ioi 0 ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
      x ^ (1 - k) * y ^ k ∈ s

/-- Definitional unfolding of `PaperLib.IsGeomConvexSet`. -/
theorem isGeomConvexSet_def (s : Set ℝ) :
    IsGeomConvexSet s =
      (s ⊆ Set.Ioi 0 ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          x ^ (1 - k) * y ^ k ∈ s) :=
  rfl

/-- Characterization of `PaperLib.IsGeomConvexSet`. -/
theorem isGeomConvexSet_iff {s : Set ℝ} :
    IsGeomConvexSet s ↔
      s ⊆ Set.Ioi 0 ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          x ^ (1 - k) * y ^ k ∈ s :=
  Iff.rfl

/-- Every geometrically convex set is contained in `(0, ∞)`. -/
theorem IsGeomConvexSet.subset_Ioi {s : Set ℝ} (hs : IsGeomConvexSet s) : s ⊆ Set.Ioi 0 :=
  hs.1

/-- Every element of a geometrically convex set is strictly positive. -/
theorem IsGeomConvexSet.pos {s : Set ℝ} (hs : IsGeomConvexSet s) {x : ℝ} (hx : x ∈ s) : 0 < x :=
  hs.1 hx

/-- A geometrically convex set is closed under weighted geometric means. -/
theorem IsGeomConvexSet.geom_mean_mem {s : Set ℝ} (hs : IsGeomConvexSet s) {x y k : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    x ^ (1 - k) * y ^ k ∈ s :=
  hs.2 hx hy hk0 hk1

/-- For `s ⊆ (0, ∞)`, the logarithmic image `Real.log '' s` coincides with the exponential
preimage `Real.exp ⁻¹' s`. -/
theorem image_log_eq_preimage_exp {s : Set ℝ} (hs : s ⊆ Set.Ioi 0) :
    Real.log '' s = Real.exp ⁻¹' s := by
  ext t
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Real.exp_log (hs hx)]
  · intro ht
    exact ⟨Real.exp t, ht, Real.log_exp t⟩

/-- If `s` is geometrically convex, then `Real.exp ⁻¹' s` is convex in `ℝ`. -/
theorem IsGeomConvexSet.convex_preimage_exp {s : Set ℝ} (hs : IsGeomConvexSet s) :
    Convex ℝ (Real.exp ⁻¹' s) := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_preimage, smul_eq_mul] at hu hv ⊢
  have ha_eq : a = 1 - b := by linarith
  have hb1 : b ≤ 1 := by linarith
  rw [ha_eq, Real.exp_add, mul_comm (1 - b) u, Real.exp_mul, mul_comm b v, Real.exp_mul]
  exact hs.geom_mean_mem hu hv hb hb1

/-- If `s` is geometrically convex, then `Real.log '' s` is convex in `ℝ`. -/
theorem IsGeomConvexSet.convex_image_log {s : Set ℝ} (hs : IsGeomConvexSet s) :
    Convex ℝ (Real.log '' s) := by
  rw [image_log_eq_preimage_exp hs.subset_Ioi]
  exact hs.convex_preimage_exp

/-- A subset `s` of `(0, ∞)` is geometrically convex if and only if it is order-connected. -/
theorem isGeomConvexSet_iff_ordConnected {s : Set ℝ} :
    IsGeomConvexSet s ↔ s ⊆ Set.Ioi 0 ∧ s.OrdConnected := by
  constructor
  · intro hs
    refine ⟨hs.subset_Ioi, ⟨fun x hx y hy z hz ↦ ?_⟩⟩
    have hx0 : 0 < x := hs.pos hx
    have hy0 : 0 < y := hs.pos hy
    have hz0 : 0 < z := lt_of_lt_of_le hx0 hz.1
    rcases eq_or_lt_of_le (hz.1.trans hz.2) with rfl | hxy
    · have hzx : z = x := le_antisymm hz.2 hz.1
      simpa [hzx] using hx
    · have hlog_pos : 0 < Real.log (y / x) := Real.log_pos ((one_lt_div hx0).2 hxy)
      let k : ℝ := Real.log (z / x) / Real.log (y / x)
      have hk0 : 0 ≤ k :=
        div_nonneg (Real.log_nonneg ((one_le_div hx0).2 hz.1)) hlog_pos.le
      have hk1 : k ≤ 1 := by
        refine (div_le_one hlog_pos).2 ?_
        exact Real.log_le_log (div_pos hz0 hx0) (div_le_div_of_nonneg_right hz.2 hx0.le)
      have hmem := hs.geom_mean_mem hx hy hk0 hk1
      have hval : x ^ (1 - k) * y ^ k = z := by
        rw [← Real.exp_log hx0, ← Real.exp_log hy0, ← Real.exp_mul, ← Real.exp_mul,
          ← Real.exp_add]
        have hexp : Real.log x * (1 - k) + Real.log y * k = Real.log z := by
          have hlyx : Real.log (y / x) = Real.log y - Real.log x :=
            Real.log_div hy0.ne' hx0.ne'
          have hlzx : Real.log (z / x) = Real.log z - Real.log x :=
            Real.log_div hz0.ne' hx0.ne'
          have hne : Real.log y - Real.log x ≠ 0 := by
            rw [← hlyx]
            exact hlog_pos.ne'
          dsimp [k]
          rw [hlyx, hlzx]
          field_simp [hne]
          ring
        rw [hexp, Real.exp_log hz0]
      rwa [hval] at hmem
  · rintro ⟨hs_pos, hs_ord⟩
    refine ⟨hs_pos, fun x hx y hy k hk0 hk1 ↦ ?_⟩
    have hx0 : 0 < x := hs_pos hx
    have hy0 : 0 < y := hs_pos hy
    have hk1' : 0 ≤ 1 - k := sub_nonneg.2 hk1
    rcases le_total x y with hxy | hyx
    · refine hs_ord.out hx hy ⟨?_, ?_⟩
      · calc
          x = x ^ (1 - k) * x ^ k := by
            rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
          _ ≤ x ^ (1 - k) * y ^ k := by gcongr
      · calc
          x ^ (1 - k) * y ^ k ≤ y ^ (1 - k) * y ^ k :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0.le hxy hk1')
              (Real.rpow_nonneg hy0.le k)
          _ = y := by
            rw [← Real.rpow_add hy0, sub_add_cancel, Real.rpow_one]
    · refine hs_ord.out hy hx ⟨?_, ?_⟩
      · calc
          y = y ^ (1 - k) * y ^ k := by
            rw [← Real.rpow_add hy0, sub_add_cancel, Real.rpow_one]
          _ ≤ x ^ (1 - k) * y ^ k :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy0.le hyx hk1')
              (Real.rpow_nonneg hy0.le k)
      · calc
          x ^ (1 - k) * y ^ k ≤ x ^ (1 - k) * x ^ k := by gcongr
          _ = x := by
            rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]

/-- The empty set is geometrically convex. -/
@[simp]
theorem isGeomConvexSet_empty : IsGeomConvexSet ∅ :=
  ⟨Set.empty_subset _, fun _ hx ↦ hx.elim⟩

/-- The open positive half-line `(0, ∞)` is geometrically convex. -/
@[simp]
theorem isGeomConvexSet_Ioi_zero : IsGeomConvexSet (Set.Ioi 0) :=
  isGeomConvexSet_iff_ordConnected.2 ⟨Set.Subset.rfl, Set.ordConnected_Ioi⟩

/-- Every open interval `(a, b)` with `0 ≤ a` is geometrically convex. -/
theorem isGeomConvexSet_Ioo {a b : ℝ} (ha : 0 ≤ a) : IsGeomConvexSet (Set.Ioo a b) :=
  isGeomConvexSet_iff_ordConnected.2
    ⟨fun _ hx ↦ lt_of_le_of_lt ha hx.1, Set.ordConnected_Ioo⟩

/-- Every closed interval `[a, b]` with `0 < a` is geometrically convex. -/
theorem isGeomConvexSet_Icc {a b : ℝ} (ha : 0 < a) : IsGeomConvexSet (Set.Icc a b) :=
  isGeomConvexSet_iff_ordConnected.2
    ⟨fun _ hx ↦ lt_of_lt_of_le ha hx.1, Set.ordConnected_Icc⟩

/-! ### Multiplicative (GG) convexity and concavity -/

/-- A nonnegative real-valued function `H` is multiplicatively convex (GG-convex) on a
geometrically convex set `s ⊆ (0, ∞)` if `H (x ^ (1 - k) * y ^ k) ≤ H x ^ (1 - k) * H y ^ k`
for all `x, y ∈ s` and `k ∈ [0, 1]`. -/
@[expose]
def IsGGConvexOn (s : Set ℝ) (H : ℝ → ℝ) : Prop :=
  IsGeomConvexSet s ∧ (∀ ⦃x : ℝ⦄, x ∈ s → 0 ≤ H x) ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
      H (x ^ (1 - k) * y ^ k) ≤ H x ^ (1 - k) * H y ^ k

/-- Definitional unfolding of `PaperLib.IsGGConvexOn`. -/
theorem isGGConvexOn_def (s : Set ℝ) (H : ℝ → ℝ) :
    IsGGConvexOn s H =
      (IsGeomConvexSet s ∧ (∀ ⦃x : ℝ⦄, x ∈ s → 0 ≤ H x) ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          H (x ^ (1 - k) * y ^ k) ≤ H x ^ (1 - k) * H y ^ k) :=
  rfl

/-- Characterization of `PaperLib.IsGGConvexOn`. -/
theorem isGGConvexOn_iff {s : Set ℝ} {H : ℝ → ℝ} :
    IsGGConvexOn s H ↔
      IsGeomConvexSet s ∧ (∀ ⦃x : ℝ⦄, x ∈ s → 0 ≤ H x) ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          H (x ^ (1 - k) * y ^ k) ≤ H x ^ (1 - k) * H y ^ k :=
  Iff.rfl

/-- Every function is GG-convex on the empty set. -/
@[simp]
theorem isGGConvexOn_empty (H : ℝ → ℝ) : IsGGConvexOn ∅ H :=
  ⟨isGeomConvexSet_empty, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩

/-- A nonnegative real-valued function `H` is multiplicatively concave (GG-concave) on a
geometrically convex set `s ⊆ (0, ∞)` if `H x ^ (1 - k) * H y ^ k ≤ H (x ^ (1 - k) * y ^ k)`
for all `x, y ∈ s` and `k ∈ [0, 1]`. -/
@[expose]
def IsGGConcaveOn (s : Set ℝ) (H : ℝ → ℝ) : Prop :=
  IsGeomConvexSet s ∧ (∀ ⦃x : ℝ⦄, x ∈ s → 0 ≤ H x) ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
      H x ^ (1 - k) * H y ^ k ≤ H (x ^ (1 - k) * y ^ k)

/-- Definitional unfolding of `PaperLib.IsGGConcaveOn`. -/
theorem isGGConcaveOn_def (s : Set ℝ) (H : ℝ → ℝ) :
    IsGGConcaveOn s H =
      (IsGeomConvexSet s ∧ (∀ ⦃x : ℝ⦄, x ∈ s → 0 ≤ H x) ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          H x ^ (1 - k) * H y ^ k ≤ H (x ^ (1 - k) * y ^ k)) :=
  rfl

/-- Characterization of `PaperLib.IsGGConcaveOn`. -/
theorem isGGConcaveOn_iff {s : Set ℝ} {H : ℝ → ℝ} :
    IsGGConcaveOn s H ↔
      IsGeomConvexSet s ∧ (∀ ⦃x : ℝ⦄, x ∈ s → 0 ≤ H x) ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          H x ^ (1 - k) * H y ^ k ≤ H (x ^ (1 - k) * y ^ k) :=
  Iff.rfl

/-- Every function is GG-concave on the empty set. -/
@[simp]
theorem isGGConcaveOn_empty (H : ℝ → ℝ) : IsGGConcaveOn ∅ H :=
  ⟨isGeomConvexSet_empty, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩

/-- A nonnegative real-valued function `H` is strictly multiplicatively convex (strictly
GG-convex) on `s` if `H (x ^ (1 - k) * y ^ k) < H x ^ (1 - k) * H y ^ k` for all distinct
`x, y ∈ s` and `k ∈ (0, 1)`. -/
@[expose]
def IsStrictGGConvexOn (s : Set ℝ) (H : ℝ → ℝ) : Prop :=
  IsGeomConvexSet s ∧ (∀ ⦃x : ℝ⦄, x ∈ s → 0 ≤ H x) ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≠ y → ∀ ⦃k : ℝ⦄, 0 < k → k < 1 →
      H (x ^ (1 - k) * y ^ k) < H x ^ (1 - k) * H y ^ k

/-- Definitional unfolding of `PaperLib.IsStrictGGConvexOn`. -/
theorem isStrictGGConvexOn_def (s : Set ℝ) (H : ℝ → ℝ) :
    IsStrictGGConvexOn s H =
      (IsGeomConvexSet s ∧ (∀ ⦃x : ℝ⦄, x ∈ s → 0 ≤ H x) ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≠ y → ∀ ⦃k : ℝ⦄, 0 < k → k < 1 →
          H (x ^ (1 - k) * y ^ k) < H x ^ (1 - k) * H y ^ k) :=
  rfl

/-- Characterization of `PaperLib.IsStrictGGConvexOn`. -/
theorem isStrictGGConvexOn_iff {s : Set ℝ} {H : ℝ → ℝ} :
    IsStrictGGConvexOn s H ↔
      IsGeomConvexSet s ∧ (∀ ⦃x : ℝ⦄, x ∈ s → 0 ≤ H x) ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≠ y → ∀ ⦃k : ℝ⦄, 0 < k → k < 1 →
          H (x ^ (1 - k) * y ^ k) < H x ^ (1 - k) * H y ^ k :=
  Iff.rfl

/-- Every function is strictly GG-convex on the empty set. -/
@[simp]
theorem isStrictGGConvexOn_empty (H : ℝ → ℝ) : IsStrictGGConvexOn ∅ H :=
  ⟨isGeomConvexSet_empty, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩

/-- Every strictly GG-convex function on `s` is GG-convex on `s`. -/
theorem IsStrictGGConvexOn.isGGConvexOn {s : Set ℝ} {H : ℝ → ℝ}
    (hH : IsStrictGGConvexOn s H) : IsGGConvexOn s H := by
  refine ⟨hH.1, hH.2.1, fun x hx y hy k hk0 hk1 ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · have hx0 : 0 < x := hH.1.pos hx
    have hHx : 0 ≤ H x := hH.2.1 hx
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
    rcases eq_or_lt_of_le hHx with h0 | hpos
    · rw [← h0]
      rcases eq_or_lt_of_le hk0 with rfl | hk_pos
      · simp
      · rw [Real.zero_rpow hk_pos.ne', mul_zero]
    · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  · rcases eq_or_lt_of_le hk0 with rfl | hk_pos
    · simp [Real.rpow_one, Real.rpow_zero]
    · rcases eq_or_lt_of_le hk1 with rfl | hk_lt
      · simp [Real.rpow_one, Real.rpow_zero]
      · exact (hH.2.2 hx hy hxy hk_pos hk_lt).le

/-! ### Logarithmic-exponential reparametrization -/

private lemma pos_and_rpow_mul_pos {s : Set ℝ} {H : ℝ → ℝ}
    (hs : IsGeomConvexSet s) (hpos : ∀ ⦃z : ℝ⦄, z ∈ s → 0 < H z)
    {x y k : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    0 < H x ∧ 0 < H y ∧ 0 < H (x ^ (1 - k) * y ^ k) ∧
      0 < H x ^ (1 - k) * H y ^ k :=
  ⟨hpos hx, hpos hy, hpos (hs.geom_mean_mem hx hy hk0 hk1),
    mul_pos (Real.rpow_pos_of_pos (hpos hx) _) (Real.rpow_pos_of_pos (hpos hy) _)⟩

/-- For a strictly positive function `H` on a geometrically convex set `s`, `H` is GG-convex on
`s` if and only if `t ↦ log (H (exp t))` is convex on `exp ⁻¹' s`. -/
theorem isGGConvexOn_iff_convexOn_log_comp_exp {s : Set ℝ} {H : ℝ → ℝ}
    (hs : IsGeomConvexSet s) (hpos : ∀ ⦃z : ℝ⦄, z ∈ s → 0 < H z) :
    IsGGConvexOn s H ↔ ConvexOn ℝ (Real.exp ⁻¹' s) (fun t ↦ Real.log (H (Real.exp t))) := by
  constructor
  · intro hGG
    refine ⟨hs.convex_preimage_exp, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [Set.mem_preimage, smul_eq_mul] at hu hv ⊢
    have ha_eq : a = 1 - b := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hexp_eq :
        Real.exp (a * u + b * v) = Real.exp u ^ (1 - b) * Real.exp v ^ b := by
      rw [ha_eq, Real.exp_add, mul_comm (1 - b) u, Real.exp_mul, mul_comm b v, Real.exp_mul]
    rw [hexp_eq, ha_eq]
    have hmem : Real.exp u ^ (1 - b) * Real.exp v ^ b ∈ s := hs.geom_mean_mem hu hv hb hb1
    have hHu : 0 < H (Real.exp u) := hpos hu
    have hHv : 0 < H (Real.exp v) := hpos hv
    have hHm : 0 < H (Real.exp u ^ (1 - b) * Real.exp v ^ b) := hpos hmem
    calc
      Real.log (H (Real.exp u ^ (1 - b) * Real.exp v ^ b)) ≤
          Real.log (H (Real.exp u) ^ (1 - b) * H (Real.exp v) ^ b) :=
        Real.log_le_log hHm (hGG.2.2 hu hv hb hb1)
      _ = (1 - b) * Real.log (H (Real.exp u)) + b * Real.log (H (Real.exp v)) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hHu _).ne' (Real.rpow_pos_of_pos hHv _).ne',
          Real.log_rpow hHu, Real.log_rpow hHv]
  · intro hconv
    refine ⟨hs, fun z hz ↦ (hpos hz).le, fun x hx y hy k hk0 hk1 ↦ ?_⟩
    have hx0 : 0 < x := hs.pos hx
    have hy0 : 0 < y := hs.pos hy
    have hlu : Real.log x ∈ Real.exp ⁻¹' s := by simp [Real.exp_log hx0, hx]
    have hlv : Real.log y ∈ Real.exp ⁻¹' s := by simp [Real.exp_log hy0, hy]
    have hk1' : 0 ≤ 1 - k := sub_nonneg.2 hk1
    have hsum : (1 - k) + k = 1 := sub_add_cancel 1 k
    have hineq := hconv.2 hlu hlv hk1' hk0 hsum
    simp only [smul_eq_mul, Real.exp_log hx0, Real.exp_log hy0] at hineq
    have hexp :
        Real.exp ((1 - k) * Real.log x + k * Real.log y) = x ^ (1 - k) * y ^ k := by
      rw [Real.exp_add, mul_comm (1 - k), Real.exp_mul, mul_comm k, Real.exp_mul,
        Real.exp_log hx0, Real.exp_log hy0]
    rw [hexp] at hineq
    obtain ⟨hHx, hHy, hHm, hpow_pos⟩ := pos_and_rpow_mul_pos hs hpos hx hy hk0 hk1
    rw [← Real.log_le_log_iff hHm hpow_pos,
      Real.log_mul (Real.rpow_pos_of_pos hHx _).ne' (Real.rpow_pos_of_pos hHy _).ne',
      Real.log_rpow hHx, Real.log_rpow hHy]
    exact hineq

/-- For a strictly positive function `H` on a geometrically convex set `s`, `H` is GG-concave on
`s` if and only if `H⁻¹` is GG-convex on `s`. -/
theorem isGGConcaveOn_iff_inv {s : Set ℝ} {H : ℝ → ℝ}
    (hs : IsGeomConvexSet s) (hpos : ∀ ⦃z : ℝ⦄, z ∈ s → 0 < H z) :
    IsGGConcaveOn s H ↔ IsGGConvexOn s (fun z ↦ (H z)⁻¹) := by
  constructor
  · intro hconc
    refine ⟨hs, fun z hz ↦ inv_nonneg.2 (hpos hz).le, fun x hx y hy k hk0 hk1 ↦ ?_⟩
    obtain ⟨hHx, hHy, hHm, hpow_pos⟩ := pos_and_rpow_mul_pos hs hpos hx hy hk0 hk1
    rw [Real.inv_rpow hHx.le, Real.inv_rpow hHy.le, ← mul_inv]
    exact (inv_le_inv₀ hHm hpow_pos).2 (hconc.2.2 hx hy hk0 hk1)
  · intro hconv
    refine ⟨hs, fun z hz ↦ (hpos hz).le, fun x hx y hy k hk0 hk1 ↦ ?_⟩
    obtain ⟨hHx, hHy, hHm, hpow_pos⟩ := pos_and_rpow_mul_pos hs hpos hx hy hk0 hk1
    have hineq := hconv.2.2 hx hy hk0 hk1
    rw [Real.inv_rpow hHx.le, Real.inv_rpow hHy.le, ← mul_inv] at hineq
    exact (inv_le_inv₀ hHm hpow_pos).1 hineq

/-- For a strictly positive function `H` on a geometrically convex set `s`, `H` is strictly
GG-convex on `s` if and only if `t ↦ log (H (exp t))` is strictly convex on `exp ⁻¹' s`. -/
theorem isStrictGGConvexOn_iff_strictConvexOn_log_comp_exp {s : Set ℝ} {H : ℝ → ℝ}
    (hs : IsGeomConvexSet s) (hpos : ∀ ⦃z : ℝ⦄, z ∈ s → 0 < H z) :
    IsStrictGGConvexOn s H ↔
      StrictConvexOn ℝ (Real.exp ⁻¹' s) (fun t ↦ Real.log (H (Real.exp t))) := by
  constructor
  · intro hGG
    refine ⟨hs.convex_preimage_exp, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
    simp only [Set.mem_preimage, smul_eq_mul] at hu hv ⊢
    have hexp_ne : Real.exp u ≠ Real.exp v := Real.exp_injective.ne huv
    have ha_eq : a = 1 - b := by linarith
    have hb1 : b < 1 := by linarith
    have hexp_eq :
        Real.exp (a * u + b * v) = Real.exp u ^ (1 - b) * Real.exp v ^ b := by
      rw [ha_eq, Real.exp_add, mul_comm (1 - b) u, Real.exp_mul, mul_comm b v, Real.exp_mul]
    rw [hexp_eq, ha_eq]
    have hmem : Real.exp u ^ (1 - b) * Real.exp v ^ b ∈ s := hs.geom_mean_mem hu hv hb.le hb1.le
    have hHu : 0 < H (Real.exp u) := hpos hu
    have hHv : 0 < H (Real.exp v) := hpos hv
    have hHm : 0 < H (Real.exp u ^ (1 - b) * Real.exp v ^ b) := hpos hmem
    calc
      Real.log (H (Real.exp u ^ (1 - b) * Real.exp v ^ b)) <
          Real.log (H (Real.exp u) ^ (1 - b) * H (Real.exp v) ^ b) :=
        Real.log_lt_log hHm (hGG.2.2 hu hv hexp_ne hb hb1)
      _ = (1 - b) * Real.log (H (Real.exp u)) + b * Real.log (H (Real.exp v)) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hHu _).ne' (Real.rpow_pos_of_pos hHv _).ne',
          Real.log_rpow hHu, Real.log_rpow hHv]
  · intro hconv
    refine ⟨hs, fun z hz ↦ (hpos hz).le, fun x hx y hy hxy k hk0 hk1 ↦ ?_⟩
    have hx0 : 0 < x := hs.pos hx
    have hy0 : 0 < y := hs.pos hy
    have hlu : Real.log x ∈ Real.exp ⁻¹' s := by simp [Real.exp_log hx0, hx]
    have hlv : Real.log y ∈ Real.exp ⁻¹' s := by simp [Real.exp_log hy0, hy]
    have hlne : Real.log x ≠ Real.log y := fun hEq ↦ by
      apply hxy
      rw [← Real.exp_log hx0, ← Real.exp_log hy0, hEq]
    have hk1' : 0 < 1 - k := sub_pos.2 hk1
    have hsum : (1 - k) + k = 1 := sub_add_cancel 1 k
    have hineq := hconv.2 hlu hlv hlne hk1' hk0 hsum
    simp only [smul_eq_mul, Real.exp_log hx0, Real.exp_log hy0] at hineq
    have hexp :
        Real.exp ((1 - k) * Real.log x + k * Real.log y) = x ^ (1 - k) * y ^ k := by
      rw [Real.exp_add, mul_comm (1 - k), Real.exp_mul, mul_comm k, Real.exp_mul,
        Real.exp_log hx0, Real.exp_log hy0]
    rw [hexp] at hineq
    obtain ⟨hHx, hHy, hHm, hpow_pos⟩ := pos_and_rpow_mul_pos hs hpos hx hy hk0.le hk1.le
    rw [← Real.log_lt_log_iff hHm hpow_pos,
      Real.log_mul (Real.rpow_pos_of_pos hHx _).ne' (Real.rpow_pos_of_pos hHy _).ne',
      Real.log_rpow hHx, Real.log_rpow hHy]
    exact hineq

/-! ### Differential characterizations for GG-convexity and GG-concavity -/

private theorem hasDerivAt_log_comp_exp {H : ℝ → ℝ} {t : ℝ}
    (hpos : 0 < H (Real.exp t)) (hdiff : DifferentiableAt ℝ H (Real.exp t)) :
    HasDerivAt (fun u ↦ Real.log (H (Real.exp u)))
      (Real.exp t * deriv H (Real.exp t) / H (Real.exp t)) t := by
  have h1 : HasDerivAt (fun u ↦ H (Real.exp u))
      (deriv H (Real.exp t) * Real.exp t) t :=
    hdiff.hasDerivAt.comp t (Real.hasDerivAt_exp t)
  convert h1.log hpos.ne' using 1
  ring

/-- A differentiable strictly positive function `H` on an open geometrically convex subset `s` of
`(0, ∞)` is GG-convex on `s` if and only if its elasticity `z ↦ z * deriv H z / H z` is
monotone nondecreasing on `s`. -/
theorem isGGConvexOn_iff_monotoneOn_mul_deriv_div {s : Set ℝ} {H : ℝ → ℝ}
    (hs_open : IsOpen s) (hs : IsGeomConvexSet s)
    (hpos : ∀ ⦃z : ℝ⦄, z ∈ s → 0 < H z)
    (hdiff : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ H z) :
    IsGGConvexOn s H ↔ MonotoneOn (fun z ↦ z * deriv H z / H z) s := by
  rw [isGGConvexOn_iff_convexOn_log_comp_exp hs hpos]
  set U : Set ℝ := Real.exp ⁻¹' s
  set g : ℝ → ℝ := fun u ↦ Real.log (H (Real.exp u))
  have hU_open : IsOpen U := hs_open.preimage Real.continuous_exp
  have hU_conv : Convex ℝ U := hs.convex_preimage_exp
  have hg_deriv : ∀ u ∈ U, HasDerivAt g (Real.exp u * deriv H (Real.exp u) / H (Real.exp u)) u :=
    fun u hu ↦ hasDerivAt_log_comp_exp (hpos hu) (hdiff hu)
  have hg_diff : ∀ u ∈ U, DifferentiableAt ℝ g u := fun u hu ↦ (hg_deriv u hu).differentiableAt
  constructor
  · intro hconv x hx y hy hxy
    have hx0 : 0 < x := hs.pos hx
    have hy0 : 0 < y := hs.pos hy
    have hlu : Real.log x ∈ U := by simp [U, Real.exp_log hx0, hx]
    have hlv : Real.log y ∈ U := by simp [U, Real.exp_log hy0, hy]
    have hmono := hconv.monotoneOn_deriv hg_diff
    have hineq := hmono hlu hlv (Real.log_le_log hx0 hxy)
    rw [(hg_deriv _ hlu).deriv, (hg_deriv _ hlv).deriv,
      Real.exp_log hx0, Real.exp_log hy0] at hineq
    exact hineq
  · intro hmono
    have hmono_g : MonotoneOn (deriv g) (interior U) := by
      rw [hU_open.interior_eq]
      intro u hu v hv huv
      rw [(hg_deriv u hu).deriv, (hg_deriv v hv).deriv]
      exact hmono hu hv (Real.exp_le_exp.2 huv)
    have hcont_g : ContinuousOn g U :=
      fun u hu ↦ (hg_diff u hu).continuousAt.continuousWithinAt
    have hdiff_g : DifferentiableOn ℝ g (interior U) := by
      rw [hU_open.interior_eq]
      exact fun u hu ↦ (hg_diff u hu).differentiableWithinAt
    exact hmono_g.convexOn_of_deriv hU_conv hcont_g hdiff_g

/-- A differentiable strictly positive function `H` on an open geometrically convex subset `s` of
`(0, ∞)` is GG-concave on `s` if and only if its elasticity `z ↦ z * deriv H z / H z` is
monotone nonincreasing on `s`. -/
theorem isGGConcaveOn_iff_antitoneOn_mul_deriv_div {s : Set ℝ} {H : ℝ → ℝ}
    (hs_open : IsOpen s) (hs : IsGeomConvexSet s)
    (hpos : ∀ ⦃z : ℝ⦄, z ∈ s → 0 < H z)
    (hdiff : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ H z) :
    IsGGConcaveOn s H ↔ AntitoneOn (fun z ↦ z * deriv H z / H z) s := by
  have hpos_inv : ∀ ⦃z : ℝ⦄, z ∈ s → 0 < (H z)⁻¹ := fun z hz ↦ inv_pos.2 (hpos hz)
  have hdiff_inv : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ (fun w ↦ (H w)⁻¹) z :=
    fun z hz ↦ (hdiff hz).inv (hpos hz).ne'
  rw [isGGConcaveOn_iff_inv hs hpos,
    isGGConvexOn_iff_monotoneOn_mul_deriv_div hs_open hs hpos_inv hdiff_inv]
  have helast : ∀ z ∈ s,
      z * deriv (fun w ↦ (H w)⁻¹) z / (H z)⁻¹ = -(z * deriv H z / H z) := by
    intro z hz
    have hne : H z ≠ 0 := (hpos hz).ne'
    have hd : HasDerivAt (fun w ↦ (H w)⁻¹) (-deriv H z / H z ^ 2) z :=
      (hdiff hz).hasDerivAt.inv hne
    rw [hd.deriv]
    field_simp [hne]
  constructor
  · intro hmono x hx y hy hxy
    have := hmono hx hy hxy
    dsimp only at this ⊢
    rw [helast x hx, helast y hy] at this
    linarith
  · intro hanti x hx y hy hxy
    have := hanti hx hy hxy
    dsimp only at this ⊢
    rw [helast x hx, helast y hy]
    linarith

/-- Strict monotonicity of the elasticity `z ↦ z * deriv H z / H z` on an open geometrically
convex subset `s ⊆ (0, ∞)` implies strict GG-convexity of a positive differentiable function
`H` on `s`. -/
theorem IsGeomConvexSet.isStrictGGConvexOn_of_strictMonoOn_mul_deriv_div {s : Set ℝ}
    {H : ℝ → ℝ} (hs_open : IsOpen s) (hs : IsGeomConvexSet s)
    (hpos : ∀ ⦃z : ℝ⦄, z ∈ s → 0 < H z)
    (hdiff : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ H z)
    (hmono : StrictMonoOn (fun z ↦ z * deriv H z / H z) s) :
    IsStrictGGConvexOn s H := by
  rw [isStrictGGConvexOn_iff_strictConvexOn_log_comp_exp hs hpos]
  set U : Set ℝ := Real.exp ⁻¹' s
  set g : ℝ → ℝ := fun u ↦ Real.log (H (Real.exp u))
  have hU_open : IsOpen U := hs_open.preimage Real.continuous_exp
  have hU_conv : Convex ℝ U := hs.convex_preimage_exp
  have hg_deriv : ∀ u ∈ U, HasDerivAt g (Real.exp u * deriv H (Real.exp u) / H (Real.exp u)) u :=
    fun u hu ↦ hasDerivAt_log_comp_exp (hpos hu) (hdiff hu)
  have hg_cont : ContinuousOn g U :=
    fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn (deriv g) (interior U) := by
    rw [hU_open.interior_eq]
    intro u hu v hv huv
    rw [(hg_deriv u hu).deriv, (hg_deriv v hv).deriv]
    exact hmono hu hv (Real.exp_lt_exp.2 huv)
  exact hstrict.strictConvexOn_of_deriv hU_conv hg_cont

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Non-vacuity witness: `Real.exp` is strictly GG-convex on `(0, ∞)`. -/
theorem exists_isStrictGGConvexOn_Ioi_zero :
    ∃ H : ℝ → ℝ, IsStrictGGConvexOn (Set.Ioi 0) H ∧ (∀ z ∈ Set.Ioi (0 : ℝ), 0 < H z) := by
  refine ⟨Real.exp, ?_, fun z _ ↦ Real.exp_pos z⟩
  refine isGeomConvexSet_Ioi_zero.isStrictGGConvexOn_of_strictMonoOn_mul_deriv_div
    isOpen_Ioi (fun z _ ↦ Real.exp_pos z) (fun z _ ↦ Real.differentiableAt_exp) ?_
  intro x _ y _ hxy
  dsimp only
  have hex : x * deriv Real.exp x / Real.exp x = x := by
    rw [Real.deriv_exp, mul_div_cancel_right₀ _ (Real.exp_pos x).ne']
  have hey : y * deriv Real.exp y / Real.exp y = y := by
    rw [Real.deriv_exp, mul_div_cancel_right₀ _ (Real.exp_pos y).ne']
  rwa [hex, hey]

/-- Non-tautology witness: there exists a smooth strictly positive function on `(0, ∞)`
(`z ↦ z / (z + 1)`) that is GG-concave and not GG-convex on `(0, ∞)`. -/
theorem exists_pos_isGGConcaveOn_not_isGGConvexOn :
    ∃ H : ℝ → ℝ, (∀ z ∈ Set.Ioi (0 : ℝ), 0 < H z) ∧
      IsGGConcaveOn (Set.Ioi 0) H ∧ ¬ IsGGConvexOn (Set.Ioi 0) H := by
  let H : ℝ → ℝ := fun z ↦ z / (z + 1)
  have hpos : ∀ ⦃z : ℝ⦄, z ∈ Set.Ioi (0 : ℝ) → 0 < H z :=
    fun z hz ↦ div_pos hz (by linarith [show (0 : ℝ) < z from hz])
  have hdiff : ∀ ⦃z : ℝ⦄, z ∈ Set.Ioi (0 : ℝ) → DifferentiableAt ℝ H z :=
    fun z hz ↦ differentiableAt_id.div (differentiableAt_id.add (differentiableAt_const 1))
      (by linarith [show (0 : ℝ) < z from hz])
  have helast : ∀ z ∈ Set.Ioi (0 : ℝ), z * deriv H z / H z = (z + 1)⁻¹ := by
    intro z hz
    have hz1 : z + 1 ≠ 0 := by linarith [show (0 : ℝ) < z from hz]
    have hz0 : z ≠ 0 := hz.ne'
    have hd : HasDerivAt H ((1 * (z + 1) - z * 1) / (z + 1) ^ 2) z :=
      (hasDerivAt_id z).div ((hasDerivAt_id z).add_const 1) hz1
    rw [hd.deriv]
    dsimp [H]
    field_simp [hz0, hz1]
    ring
  refine ⟨H, hpos, ?_, ?_⟩
  · rw [isGGConcaveOn_iff_antitoneOn_mul_deriv_div isOpen_Ioi isGeomConvexSet_Ioi_zero hpos hdiff]
    intro x hx y hy hxy
    dsimp only
    rw [helast x hx, helast y hy]
    exact inv_anti₀ (by linarith [show (0 : ℝ) < x from hx]) (by linarith)
  · rw [isGGConvexOn_iff_monotoneOn_mul_deriv_div isOpen_Ioi isGeomConvexSet_Ioi_zero hpos hdiff]
    intro hmono
    have := hmono (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num : (1 : ℝ) ≤ 2)
    dsimp only at this
    rw [helast 1 (by norm_num), helast 2 (by norm_num)] at this
    norm_num at this

end PaperLib
