/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.GGConvex

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Geometric--Arithmetic (`GA`-) Convexity and Second-Order Differential Criteria

Building on `PaperLib.Analysis.Convex.GGConvex`, this module develops `GA`-convex, `GA`-concave,
and strictly `GA`-convex functions on geometrically convex subsets of `(0, ∞)`, proving the
weighted AM--GM inclusion from `GG`-convexity into `GA`-convexity, exponential reparametrization
`t ↦ H(e^t)`, and exact second-order differential characterizations via the sign of
`H'(x) + x H''(x)`.

## Main definitions

* `PaperLib.IsGAConvexOn`: geometric-arithmetic (`GA`-) convexity on a geometrically convex set `s`.
* `PaperLib.IsGAConcaveOn`: geometric-arithmetic (`GA`-) concavity on `s`.
* `PaperLib.IsStrictGAConvexOn`: strict geometric-arithmetic (`GA`-) convexity on `s`.

## Main results

* `PaperLib.isGAConcaveOn_iff_neg`, `PaperLib.IsGGConvexOn.isGAConvexOn`,
  `PaperLib.IsStrictGGConvexOn.isStrictGAConvexOn`, `PaperLib.IsStrictGAConvexOn.isGAConvexOn`.
* `PaperLib.isGAConvexOn_iff_convexOn_comp_exp`,
  `PaperLib.isStrictGAConvexOn_iff_strictConvexOn_comp_exp`.
* `PaperLib.isGAConvexOn_iff_deriv_add_mul_deriv_deriv_nonneg`,
  `PaperLib.isGAConcaveOn_iff_deriv_add_mul_deriv_deriv_nonpos`,
  `PaperLib.isStrictGAConvexOn_of_deriv_add_mul_deriv_deriv_pos`.
* `PaperLib.isGAConvexOn_neg_log`, `PaperLib.isGAConcaveOn_neg_log`,
  `PaperLib.not_isGGConvexOn_neg_log`, `PaperLib.isGAConcaveOn_neg`,
  `PaperLib.not_isGAConvexOn_neg`.
* `PaperLib.exists_isGAConvexOn_and_isGAConcaveOn_not_isGGConvexOn`,
  `PaperLib.exists_isGAConcaveOn_not_isGAConvexOn`.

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

/-! ### Geometric-arithmetic (GA) convexity and concavity -/

/-- A real-valued function `H` is geometrically-arithmetically convex (GA-convex) on a
geometrically convex set `s ⊆ (0, ∞)` if `H (x ^ (1 - k) * y ^ k) ≤ (1 - k) * H x + k * H y`
for all `x, y ∈ s` and `k ∈ [0, 1]`. -/
@[expose]
def IsGAConvexOn (s : Set ℝ) (H : ℝ → ℝ) : Prop :=
  IsGeomConvexSet s ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
      H (x ^ (1 - k) * y ^ k) ≤ (1 - k) * H x + k * H y

/-- Definitional unfolding of `PaperLib.IsGAConvexOn`. -/
theorem isGAConvexOn_def (s : Set ℝ) (H : ℝ → ℝ) :
    IsGAConvexOn s H =
      (IsGeomConvexSet s ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          H (x ^ (1 - k) * y ^ k) ≤ (1 - k) * H x + k * H y) :=
  rfl

/-- Characterization of `PaperLib.IsGAConvexOn`. -/
theorem isGAConvexOn_iff {s : Set ℝ} {H : ℝ → ℝ} :
    IsGAConvexOn s H ↔
      IsGeomConvexSet s ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          H (x ^ (1 - k) * y ^ k) ≤ (1 - k) * H x + k * H y :=
  Iff.rfl

/-- Every function is GA-convex on the empty set. -/
@[simp]
theorem isGAConvexOn_empty (H : ℝ → ℝ) : IsGAConvexOn ∅ H :=
  ⟨isGeomConvexSet_empty, fun _ hx ↦ hx.elim⟩

/-- A real-valued function `H` is geometrically-arithmetically concave (GA-concave) on a
geometrically convex set `s ⊆ (0, ∞)` if `(1 - k) * H x + k * H y ≤ H (x ^ (1 - k) * y ^ k)`
for all `x, y ∈ s` and `k ∈ [0, 1]`. -/
@[expose]
def IsGAConcaveOn (s : Set ℝ) (H : ℝ → ℝ) : Prop :=
  IsGeomConvexSet s ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
      (1 - k) * H x + k * H y ≤ H (x ^ (1 - k) * y ^ k)

/-- Definitional unfolding of `PaperLib.IsGAConcaveOn`. -/
theorem isGAConcaveOn_def (s : Set ℝ) (H : ℝ → ℝ) :
    IsGAConcaveOn s H =
      (IsGeomConvexSet s ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          (1 - k) * H x + k * H y ≤ H (x ^ (1 - k) * y ^ k)) :=
  rfl

/-- Characterization of `PaperLib.IsGAConcaveOn`. -/
theorem isGAConcaveOn_iff {s : Set ℝ} {H : ℝ → ℝ} :
    IsGAConcaveOn s H ↔
      IsGeomConvexSet s ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃k : ℝ⦄, 0 ≤ k → k ≤ 1 →
          (1 - k) * H x + k * H y ≤ H (x ^ (1 - k) * y ^ k) :=
  Iff.rfl

/-- Every function is GA-concave on the empty set. -/
@[simp]
theorem isGAConcaveOn_empty (H : ℝ → ℝ) : IsGAConcaveOn ∅ H :=
  ⟨isGeomConvexSet_empty, fun _ hx ↦ hx.elim⟩

/-- A real-valued function `H` is strictly geometrically-arithmetically convex (strictly
GA-convex) on `s` if `H (x ^ (1 - k) * y ^ k) < (1 - k) * H x + k * H y` for all distinct
`x, y ∈ s` and `k ∈ (0, 1)`. -/
@[expose]
def IsStrictGAConvexOn (s : Set ℝ) (H : ℝ → ℝ) : Prop :=
  IsGeomConvexSet s ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≠ y → ∀ ⦃k : ℝ⦄, 0 < k → k < 1 →
      H (x ^ (1 - k) * y ^ k) < (1 - k) * H x + k * H y

/-- Definitional unfolding of `PaperLib.IsStrictGAConvexOn`. -/
theorem isStrictGAConvexOn_def (s : Set ℝ) (H : ℝ → ℝ) :
    IsStrictGAConvexOn s H =
      (IsGeomConvexSet s ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≠ y → ∀ ⦃k : ℝ⦄, 0 < k → k < 1 →
          H (x ^ (1 - k) * y ^ k) < (1 - k) * H x + k * H y) :=
  rfl

/-- Characterization of `PaperLib.IsStrictGAConvexOn`. -/
theorem isStrictGAConvexOn_iff {s : Set ℝ} {H : ℝ → ℝ} :
    IsStrictGAConvexOn s H ↔
      IsGeomConvexSet s ∧
        ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → x ≠ y → ∀ ⦃k : ℝ⦄, 0 < k → k < 1 →
          H (x ^ (1 - k) * y ^ k) < (1 - k) * H x + k * H y :=
  Iff.rfl

/-- Every function is strictly GA-convex on the empty set. -/
@[simp]
theorem isStrictGAConvexOn_empty (H : ℝ → ℝ) : IsStrictGAConvexOn ∅ H :=
  ⟨isGeomConvexSet_empty, fun _ hx ↦ hx.elim⟩

/-- Negation swaps GA-concavity and GA-convexity on any set `s`. -/
theorem isGAConcaveOn_iff_neg {s : Set ℝ} {H : ℝ → ℝ} :
    IsGAConcaveOn s H ↔ IsGAConvexOn s (fun z ↦ -H z) := by
  simp only [isGAConcaveOn_iff, isGAConvexOn_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx y hy k hk0 hk1
    have := h hx hy hk0 hk1
    linarith
  · intro h x hx y hy k hk0 hk1
    have := h hx hy hk0 hk1
    linarith

/-- Every GG-convex function on `s` is also GA-convex on `s`, by the weighted
arithmetic-geometric mean inequality. -/
theorem IsGGConvexOn.isGAConvexOn {s : Set ℝ} {H : ℝ → ℝ} (hH : IsGGConvexOn s H) :
    IsGAConvexOn s H := by
  refine ⟨hH.1, fun x hx y hy k hk0 hk1 ↦ ?_⟩
  have hk1' : 0 ≤ 1 - k := sub_nonneg.2 hk1
  have hsum : (1 - k) + k = 1 := sub_add_cancel 1 k
  exact (hH.2.2 hx hy hk0 hk1).trans
    (Real.geom_mean_le_arith_mean2_weighted hk1' hk0 (hH.2.1 hx) (hH.2.1 hy) hsum)

/-- Every strictly GG-convex function on `s` is strictly GA-convex on `s`. -/
theorem IsStrictGGConvexOn.isStrictGAConvexOn {s : Set ℝ} {H : ℝ → ℝ}
    (hH : IsStrictGGConvexOn s H) : IsStrictGAConvexOn s H := by
  refine ⟨hH.1, fun x hx y hy hxy k hk0 hk1 ↦ ?_⟩
  have hk1' : 0 ≤ 1 - k := (sub_pos.2 hk1).le
  have hsum : (1 - k) + k = 1 := sub_add_cancel 1 k
  exact (hH.2.2 hx hy hxy hk0 hk1).trans_le
    (Real.geom_mean_le_arith_mean2_weighted hk1' hk0.le (hH.2.1 hx) (hH.2.1 hy) hsum)

/-- Every strictly GA-convex function on `s` is GA-convex on `s`. -/
theorem IsStrictGAConvexOn.isGAConvexOn {s : Set ℝ} {H : ℝ → ℝ}
    (hH : IsStrictGAConvexOn s H) : IsGAConvexOn s H := by
  refine ⟨hH.1, fun x hx y hy k hk0 hk1 ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · have hx0 : 0 < x := hH.1.pos hx
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
    linarith
  · rcases eq_or_lt_of_le hk0 with rfl | hk_pos
    · simp [Real.rpow_one, Real.rpow_zero]
    · rcases eq_or_lt_of_le hk1 with rfl | hk_lt
      · simp [Real.rpow_one, Real.rpow_zero]
      · exact (hH.2 hx hy hxy hk_pos hk_lt).le

/-! ### Exponential reparametrizations -/

/-- On a geometrically convex set `s`, `H` is GA-convex on `s` if and only if `t ↦ H (exp t)` is
convex on `exp ⁻¹' s`. -/
theorem isGAConvexOn_iff_convexOn_comp_exp {s : Set ℝ} {H : ℝ → ℝ}
    (hs : IsGeomConvexSet s) :
    IsGAConvexOn s H ↔ ConvexOn ℝ (Real.exp ⁻¹' s) (fun t ↦ H (Real.exp t)) := by
  constructor
  · intro hGA
    refine ⟨hs.convex_preimage_exp, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [Set.mem_preimage, smul_eq_mul] at hu hv ⊢
    have ha_eq : a = 1 - b := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hexp :
        Real.exp (a * u + b * v) = Real.exp u ^ (1 - b) * Real.exp v ^ b := by
      rw [ha_eq, Real.exp_add, mul_comm (1 - b) u, Real.exp_mul, mul_comm b v, Real.exp_mul]
    rw [hexp, ha_eq]
    exact hGA.2 hu hv hb hb1
  · intro hconv
    refine ⟨hs, fun x hx y hy k hk0 hk1 ↦ ?_⟩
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
    rwa [hexp] at hineq

/-- On a geometrically convex set `s`, `H` is strictly GA-convex on `s` if and only if
`t ↦ H (exp t)` is strictly convex on `exp ⁻¹' s`. -/
theorem isStrictGAConvexOn_iff_strictConvexOn_comp_exp {s : Set ℝ} {H : ℝ → ℝ}
    (hs : IsGeomConvexSet s) :
    IsStrictGAConvexOn s H ↔ StrictConvexOn ℝ (Real.exp ⁻¹' s) (fun t ↦ H (Real.exp t)) := by
  constructor
  · intro hGA
    refine ⟨hs.convex_preimage_exp, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
    simp only [Set.mem_preimage, smul_eq_mul] at hu hv ⊢
    have hexp_ne : Real.exp u ≠ Real.exp v := Real.exp_injective.ne huv
    have ha_eq : a = 1 - b := by linarith
    have hb1 : b < 1 := by linarith
    have hexp :
        Real.exp (a * u + b * v) = Real.exp u ^ (1 - b) * Real.exp v ^ b := by
      rw [ha_eq, Real.exp_add, mul_comm (1 - b) u, Real.exp_mul, mul_comm b v, Real.exp_mul]
    rw [hexp, ha_eq]
    exact hGA.2 hu hv hexp_ne hb hb1
  · intro hconv
    refine ⟨hs, fun x hx y hy hxy k hk0 hk1 ↦ ?_⟩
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
    rwa [hexp] at hineq

/-! ### Differential characterizations for GA-convexity and GA-concavity -/

private theorem hasDerivAt_deriv_comp_exp {s : Set ℝ} {H : ℝ → ℝ}
    (hs_open : IsOpen s) (hdiff1 : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ H z)
    {t : ℝ} (ht : Real.exp t ∈ s) (hdiff2 : DifferentiableAt ℝ (deriv H) (Real.exp t)) :
    HasDerivAt (deriv (fun u ↦ H (Real.exp u)))
      (Real.exp t * (deriv H (Real.exp t) + Real.exp t * deriv (deriv H) (Real.exp t))) t := by
  have hU_open : IsOpen (Real.exp ⁻¹' s) := hs_open.preimage Real.continuous_exp
  have heq : deriv (fun u ↦ H (Real.exp u)) =ᶠ[nhds t]
      fun u ↦ Real.exp u * deriv H (Real.exp u) := by
    filter_upwards [hU_open.mem_nhds ht] with u hu
    have hd : HasDerivAt (fun w ↦ H (Real.exp w)) (deriv H (Real.exp u) * Real.exp u) u :=
      (hdiff1 hu).hasDerivAt.comp u (Real.hasDerivAt_exp u)
    rw [hd.deriv, mul_comm]
  have hd_prod : HasDerivAt (fun u ↦ Real.exp u * deriv H (Real.exp u))
      (Real.exp t * deriv H (Real.exp t) +
        Real.exp t * (deriv (deriv H) (Real.exp t) * Real.exp t)) t :=
    (Real.hasDerivAt_exp t).mul (hdiff2.hasDerivAt.comp t (Real.hasDerivAt_exp t))
  refine (hd_prod.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

/-- A twice-differentiable function `H` on an open geometrically convex subset `s` of `(0, ∞)` is
GA-convex on `s` if and only if `0 ≤ deriv H z + z * deriv (deriv H) z` for all `z ∈ s`. -/
theorem isGAConvexOn_iff_deriv_add_mul_deriv_deriv_nonneg {s : Set ℝ} {H : ℝ → ℝ}
    (hs_open : IsOpen s) (hs : IsGeomConvexSet s)
    (hdiff1 : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ H z)
    (hdiff2 : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ (deriv H) z) :
    IsGAConvexOn s H ↔ ∀ z ∈ s, 0 ≤ deriv H z + z * deriv (deriv H) z := by
  rw [isGAConvexOn_iff_convexOn_comp_exp hs]
  set U : Set ℝ := Real.exp ⁻¹' s
  set h : ℝ → ℝ := fun u ↦ H (Real.exp u)
  have hU_open : IsOpen U := hs_open.preimage Real.continuous_exp
  have hU_conv : Convex ℝ U := hs.convex_preimage_exp
  have hh_diff1 : ∀ u ∈ U, DifferentiableAt ℝ h u :=
    fun u hu ↦ ((hdiff1 hu).hasDerivAt.comp u (Real.hasDerivAt_exp u)).differentiableAt
  have hh_deriv2 : ∀ u ∈ U,
      HasDerivAt (deriv h)
        (Real.exp u * (deriv H (Real.exp u) + Real.exp u * deriv (deriv H) (Real.exp u))) u :=
    fun u hu ↦ hasDerivAt_deriv_comp_exp hs_open hdiff1 hu (hdiff2 hu)
  constructor
  · intro hconv z hz
    have hz0 : 0 < z := hs.pos hz
    have hlu : Real.log z ∈ U := by simp [U, Real.exp_log hz0, hz]
    have hmono : MonotoneOn (deriv h) U := hconv.monotoneOn_deriv hh_diff1
    have hnonneg : 0 ≤ deriv (deriv h) (Real.log z) := by
      have hmem : U ∈ nhds (Real.log z) := hU_open.mem_nhds hlu
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
      by_contra hlt
      push Not at hlt
      have hd := (hh_deriv2 (Real.log z) hlu).deriv
      have hhas : HasDerivAt (deriv h) (deriv (deriv h) (Real.log z)) (Real.log z) := by
        rw [hd]
        exact hh_deriv2 (Real.log z) hlu
      have htend := hhas.tendsto_slope_zero_right
      have hev := htend.eventually (gt_mem_nhds hlt)
      rw [Filter.eventually_iff_exists_mem] at hev
      obtain ⟨V, hV, hVlt⟩ := hev
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV
      obtain ⟨W, hW, hWV⟩ := hV
      obtain ⟨δ, hδ, hWball⟩ := Metric.mem_nhds_iff.1 hW
      let r : ℝ := min ε δ / 2
      have hr_pos : 0 < r := half_pos (lt_min hε hδ)
      have hr_ε : r < ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)
      have hr_δ : r < δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)
      have hr_U : Real.log z + r ∈ U := by
        apply hball
        simp [abs_of_pos hr_pos, hr_ε]
      have hr_V : r ∈ V := by
        apply hWV
        refine ⟨hWball ?_, hr_pos⟩
        simp [abs_of_pos hr_pos, hr_δ]
      have hslope_lt : r⁻¹ • (deriv h (Real.log z + r) - deriv h (Real.log z)) < 0 := hVlt r hr_V
      simp only [smul_eq_mul] at hslope_lt
      have hle : deriv h (Real.log z) ≤ deriv h (Real.log z + r) :=
        hmono hlu hr_U (by linarith)
      have hnonneg_slope : 0 ≤ r⁻¹ * (deriv h (Real.log z + r) - deriv h (Real.log z)) :=
        mul_nonneg (inv_nonneg.2 hr_pos.le) (sub_nonneg.2 hle)
      linarith
    rw [(hh_deriv2 (Real.log z) hlu).deriv, Real.exp_log hz0] at hnonneg
    exact nonneg_of_mul_nonneg_right hnonneg hz0
  · intro hnonneg
    have hmono_dh : MonotoneOn (deriv h) (interior U) := by
      rw [hU_open.interior_eq]
      refine monotoneOn_of_deriv_nonneg hU_conv ?_ ?_ ?_
      · exact fun u hu ↦ (hh_deriv2 u hu).continuousAt.continuousWithinAt
      · rw [hU_open.interior_eq]
        exact fun u hu ↦ (hh_deriv2 u hu).differentiableAt.differentiableWithinAt
      · rw [hU_open.interior_eq]
        intro u hu
        rw [(hh_deriv2 u hu).deriv]
        exact mul_nonneg (Real.exp_pos u).le (hnonneg (Real.exp u) hu)
    have hcont_h : ContinuousOn h U :=
      fun u hu ↦ (hh_diff1 u hu).continuousAt.continuousWithinAt
    have hdiff_h : DifferentiableOn ℝ h (interior U) := by
      rw [hU_open.interior_eq]
      exact fun u hu ↦ (hh_diff1 u hu).differentiableWithinAt
    exact hmono_dh.convexOn_of_deriv hU_conv hcont_h hdiff_h

/-- A twice-differentiable function `H` on an open geometrically convex subset `s` of `(0, ∞)` is
GA-concave on `s` if and only if `deriv H z + z * deriv (deriv H) z ≤ 0` for all `z ∈ s`. -/
theorem isGAConcaveOn_iff_deriv_add_mul_deriv_deriv_nonpos {s : Set ℝ} {H : ℝ → ℝ}
    (hs_open : IsOpen s) (hs : IsGeomConvexSet s)
    (hdiff1 : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ H z)
    (hdiff2 : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ (deriv H) z) :
    IsGAConcaveOn s H ↔ ∀ z ∈ s, deriv H z + z * deriv (deriv H) z ≤ 0 := by
  have hdiff1_neg : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ (fun w ↦ -H w) z :=
    fun z hz ↦ (hdiff1 hz).neg
  have hderiv_neg : deriv (fun w ↦ -H w) = fun w ↦ -deriv H w := by
    ext w
    exact deriv.neg
  have hdiff2_neg : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ (deriv (fun w ↦ -H w)) z := by
    rw [hderiv_neg]
    exact fun z hz ↦ (hdiff2 hz).neg
  rw [isGAConcaveOn_iff_neg,
    isGAConvexOn_iff_deriv_add_mul_deriv_deriv_nonneg hs_open hs hdiff1_neg hdiff2_neg]
  have hderiv2_neg : ∀ z, deriv (deriv (fun w ↦ -H w)) z = -deriv (deriv H) z := by
    intro z
    rw [hderiv_neg]
    exact deriv.neg
  constructor
  · intro h z hz
    have := h z hz
    rw [hderiv2_neg] at this
    have h1 : deriv (fun w ↦ -H w) z = -deriv H z := congr_fun hderiv_neg z
    rw [h1] at this
    linarith
  · intro h z hz
    rw [hderiv2_neg]
    have h1 : deriv (fun w ↦ -H w) z = -deriv H z := congr_fun hderiv_neg z
    rw [h1]
    have := h z hz
    linarith

/-- Strict positivity of `deriv H z + z * deriv (deriv H) z` on an open geometrically convex
subset `s ⊆ (0, ∞)` implies strict GA-convexity of `H` on `s`. -/
theorem IsGeomConvexSet.isStrictGAConvexOn_of_deriv_add_mul_deriv_deriv_pos {s : Set ℝ}
    {H : ℝ → ℝ} (hs_open : IsOpen s) (hs : IsGeomConvexSet s)
    (hdiff1 : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ H z)
    (hdiff2 : ∀ ⦃z : ℝ⦄, z ∈ s → DifferentiableAt ℝ (deriv H) z)
    (hpos : ∀ z ∈ s, 0 < deriv H z + z * deriv (deriv H) z) :
    IsStrictGAConvexOn s H := by
  rw [isStrictGAConvexOn_iff_strictConvexOn_comp_exp hs]
  set U : Set ℝ := Real.exp ⁻¹' s
  set h : ℝ → ℝ := fun u ↦ H (Real.exp u)
  have hU_open : IsOpen U := hs_open.preimage Real.continuous_exp
  have hU_conv : Convex ℝ U := hs.convex_preimage_exp
  have hh_diff1 : ∀ u ∈ U, DifferentiableAt ℝ h u :=
    fun u hu ↦ ((hdiff1 hu).hasDerivAt.comp u (Real.hasDerivAt_exp u)).differentiableAt
  have hh_deriv2 : ∀ u ∈ U,
      HasDerivAt (deriv h)
        (Real.exp u * (deriv H (Real.exp u) + Real.exp u * deriv (deriv H) (Real.exp u))) u :=
    fun u hu ↦ hasDerivAt_deriv_comp_exp hs_open hdiff1 hu (hdiff2 hu)
  have hstrict_dh : StrictMonoOn (deriv h) (interior U) := by
    rw [hU_open.interior_eq]
    refine strictMonoOn_of_deriv_pos hU_conv ?_ ?_
    · exact fun u hu ↦ (hh_deriv2 u hu).continuousAt.continuousWithinAt
    · rw [hU_open.interior_eq]
      intro u hu
      rw [(hh_deriv2 u hu).deriv]
      exact mul_pos (Real.exp_pos u) (hpos (Real.exp u) hu)
  have hcont_h : ContinuousOn h U :=
    fun u hu ↦ (hh_diff1 u hu).continuousAt.continuousWithinAt
  exact hstrict_dh.strictConvexOn_of_deriv hU_conv hcont_h

/-! ### Non-vacuity and separation witnesses -/

/-- Separation witness: `z ↦ -log z` is both GA-convex and GA-concave on `(0, ∞)`, yet is not
GG-convex on `(0, ∞)`. -/
theorem exists_isGAConvexOn_and_isGAConcaveOn_not_isGGConvexOn :
    ∃ H : ℝ → ℝ, IsGAConvexOn (Set.Ioi 0) H ∧ IsGAConcaveOn (Set.Ioi 0) H ∧
      ¬ IsGGConvexOn (Set.Ioi 0) H := by
  let H : ℝ → ℝ := fun z ↦ -Real.log z
  have hdiff1 : ∀ ⦃z : ℝ⦄, z ∈ Set.Ioi (0 : ℝ) → DifferentiableAt ℝ H z :=
    fun z hz ↦ (Real.differentiableAt_log hz.ne').neg
  have hderiv1 : ∀ z : ℝ, deriv H z = -z⁻¹ := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [H]
    · exact (Real.hasDerivAt_log hz0).neg.deriv
  have hderiv1_fun : deriv H = fun z : ℝ ↦ -z⁻¹ := funext hderiv1
  have hdiff2 : ∀ ⦃z : ℝ⦄, z ∈ Set.Ioi (0 : ℝ) → DifferentiableAt ℝ (deriv H) z := by
    rw [hderiv1_fun]
    exact fun z hz ↦ (differentiableAt_inv hz.ne').neg
  have hzero : ∀ z ∈ Set.Ioi (0 : ℝ), deriv H z + z * deriv (deriv H) z = 0 := by
    intro z hz
    have hz0 : z ≠ 0 := hz.ne'
    have hd2 : deriv (deriv H) z = (z ^ 2)⁻¹ := by
      rw [hderiv1_fun]
      have hneg : HasDerivAt (fun w : ℝ ↦ -w⁻¹) (- -(z ^ 2)⁻¹) z := (hasDerivAt_inv hz0).neg
      rw [neg_neg] at hneg
      exact hneg.deriv
    rw [hderiv1 z, hd2]
    field_simp [hz0]
    ring
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [isGAConvexOn_iff_deriv_add_mul_deriv_deriv_nonneg isOpen_Ioi isGeomConvexSet_Ioi_zero
      hdiff1 hdiff2]
    intro z hz
    rw [hzero z hz]
  · rw [isGAConcaveOn_iff_deriv_add_mul_deriv_deriv_nonpos isOpen_Ioi isGeomConvexSet_Ioi_zero
      hdiff1 hdiff2]
    intro z hz
    rw [hzero z hz]
  · intro hGG
    have hnonneg := hGG.2.1 (Real.exp_pos 1)
    simp [H] at hnonneg
    linarith

/-- Non-tautology witness: `z ↦ -z` is strictly GA-concave (hence GA-concave and not GA-convex) on
`(0, ∞)`. -/
theorem exists_isGAConcaveOn_not_isGAConvexOn :
    ∃ H : ℝ → ℝ, IsGAConcaveOn (Set.Ioi 0) H ∧ ¬ IsGAConvexOn (Set.Ioi 0) H := by
  let H : ℝ → ℝ := fun z ↦ -z
  have hdiff1 : ∀ ⦃z : ℝ⦄, z ∈ Set.Ioi (0 : ℝ) → DifferentiableAt ℝ H z :=
    fun _ _ ↦ differentiableAt_id.neg
  have hderiv1 : deriv H = fun _ : ℝ ↦ (-1 : ℝ) := by
    ext z
    exact (hasDerivAt_id z).neg.deriv
  have hdiff2 : ∀ ⦃z : ℝ⦄, z ∈ Set.Ioi (0 : ℝ) → DifferentiableAt ℝ (deriv H) z := by
    rw [hderiv1]
    exact fun _ _ ↦ differentiableAt_const (-1)
  have hval : ∀ z : ℝ, deriv H z + z * deriv (deriv H) z = -1 := by
    intro z
    have h1 : deriv H z = -1 := congr_fun hderiv1 z
    have h2 : deriv (deriv H) z = 0 := by
      rw [hderiv1]
      exact deriv_const z (-1 : ℝ)
    rw [h1, h2]
    ring
  refine ⟨H, ?_, ?_⟩
  · rw [isGAConcaveOn_iff_deriv_add_mul_deriv_deriv_nonpos isOpen_Ioi isGeomConvexSet_Ioi_zero
      hdiff1 hdiff2]
    intro z _
    rw [hval z]
    norm_num
  · rw [isGAConvexOn_iff_deriv_add_mul_deriv_deriv_nonneg isOpen_Ioi isGeomConvexSet_Ioi_zero
      hdiff1 hdiff2]
    intro hall
    have h := hall 1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    rw [hval 1] at h
    norm_num at h

end PaperLib
