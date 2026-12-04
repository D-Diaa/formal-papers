module

public import PaperLib.Geometry.Metric.Alexandrov.BishopGromov
public import PaperLib.Geometry.Metric.Alexandrov.Strainer

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Local Compactness and Properness of Finite-Dimensional $\mathrm{CBB}(k)$ Spaces

This module removes the prior local-compactness assumption from Burago–Gromov–Perelman strainer
theory via Ekeland's variational principle and proves Burago–Burago–Ivanov Theorem 10.8.1: every
complete geodesic $\mathrm{CBB}(k)$ metric space ($k \in \mathbb{R}$) of finite Hausdorff
dimension is proper, locally compact, separable, second-countable, and upgrades to a
$d$-dimensional Alexandrov space for a unique $d \in \mathbb{N}$.

## Main declarations

- `Metric.exists_ball_subset_image_strainerMap_of_isCBB`: Ekeland $\ell^1$-variational open-ball
  surjectivity around an $(m, \delta)$-strainer assuming only completeness, geodesicity, and
  $\mathrm{CBB}(k)$ ($k \le 0$).
- `Metric.exists_pos_hausdorffMeasure_ball_of_isStrainer_of_isCBB`,
  `Metric.le_dimH_of_hasStrainer_of_isCBB`: positive $m$-Hausdorff measure and dimension bound
  $m \le \dim_{\mathrm{H}}(X)$.
- `Metric.exists_antilipschitz_strainerMap_of_not_hasStrainer_succ_of_isCBB`,
  `Metric.exists_hausdorffMeasure_ball_lt_top_of_not_hasStrainer_succ_of_isCBB`,
  `Metric.hasPosFiniteBallHausdorffMeasure_le_of_not_hasStrainer`: local-compactness-free midpoint
  anti-Lipschitz dichotomy and regular-ball measure bounds.
- `Metric.properSpace_of_isCBB_of_dimH_lt_top`,
  `Metric.locallyCompactSpace_of_isCBB_of_dimH_lt_top`,
  `Metric.separableSpace_of_isCBB_of_dimH_lt_top`,
  `Metric.secondCountableTopology_of_isCBB_of_dimH_lt_top`,
  `Metric.isAlexandrovSpaceOfDim_of_isCBB_of_dimH_lt_top`: finite-dimensional properness and
  Alexandrov upgrade.

## References

- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, AMS, 2001, Theorems 2.5.28 and 10.8.1.
- Yu. Burago, M. Gromov, and G. Perelman, *A. D. Alexandrov spaces with curvatures bounded below*,
  Russian Math. Surveys **47** (1992), no. 2, 1–58.
-/

public section

open Filter Set
open scoped Topology ENNReal NNReal

namespace Metric

/-! ### Private Analytic and First-Order Law-of-Cosines Helpers -/

section AnalyticHelpers

private lemma mono_Icc {f f' : ℝ → ℝ} (a b : ℝ) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Ioo a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ (hd t).deriv.symm ▸ hp t (by rwa [interior_Icc] at ht)

private lemma cosh_le_two_of_Icc {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Real.cosh u ≤ 2 := by
  have h1' : Real.cosh u ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg h0, abs_of_nonneg zero_le_one])
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he' : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hc1 : Real.cosh 1 ≤ 2 := by rw [Real.cosh_eq]; linarith
  linarith

private lemma sinh_le_two_mul_of_Icc {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.sinh u ≤ 2 * u := by
  have hm := mono_Icc 0 u (f := fun t ↦ 2 * t - Real.sinh t) (f' := fun t ↦ 2 - Real.cosh t)
    (fun t ↦ by
      simpa using ((hasDerivAt_id' t).const_mul 2).fun_sub (Real.hasDerivAt_sinh t))
    (fun t ht ↦ sub_nonneg.2 (cosh_le_two_of_Icc ht.1.le (ht.2.le.trans h1)))
  have h := hm (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
  simp only [mul_zero, Real.sinh_zero, sub_self] at h; linarith

private lemma cosh_sub_one_le_sq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.cosh u - 1 ≤ u ^ 2 := by
  have hm := mono_Icc 0 u (f := fun t ↦ t ^ 2 + 1 - Real.cosh t)
    (f' := fun t ↦ 2 * t - Real.sinh t)
    (fun t ↦ by
      simpa using ((hasDerivAt_pow 2 t).fun_add (hasDerivAt_const t 1)).fun_sub
        (Real.hasDerivAt_cosh t))
    (fun t ht ↦ sub_nonneg.2 (sinh_le_two_mul_of_Icc ht.1.le (ht.2.le.trans h1)))
  have h := hm (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.cosh_zero,
    sub_self] at h
  linarith

private lemma sinh_sub_self_le_sq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.sinh u - u ≤ u ^ 2 := by
  have hm := mono_Icc 0 u (f := fun t ↦ t ^ 2 + t - Real.sinh t)
    (f' := fun t ↦ 2 * t + 1 - Real.cosh t)
    (fun t ↦ by
      simpa using ((hasDerivAt_pow 2 t).fun_add (hasDerivAt_id' t)).fun_sub
        (Real.hasDerivAt_sinh t))
    (fun t ht ↦ by
      have hc := cosh_sub_one_le_sq ht.1.le (ht.2.le.trans h1)
      have ht1 : t ≤ 1 := ht.2.le.trans h1
      nlinarith [ht.1])
  have h := hm (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sinh_zero,
    sub_self] at h
  linarith

private lemma abs_sinh_sub_self_le_sq {x : ℝ} (hx : |x| ≤ 1) : |Real.sinh x - x| ≤ x ^ 2 := by
  rcases le_total 0 x with h | h
  · have hle : 0 ≤ Real.sinh x - x := by
      simpa [Real.sinh_zero] using Real.sinh_sub_id_strictMono.monotone h
    rw [abs_of_nonneg hle]
    exact sinh_sub_self_le_sq h (by rwa [abs_of_nonneg h] at hx)
  · have hpos : 0 ≤ -x := neg_nonneg.2 h
    have hle : 0 ≤ Real.sinh (-x) - (-x) := by
      simpa [Real.sinh_zero] using Real.sinh_sub_id_strictMono.monotone hpos
    have h1 : |Real.sinh x - x| = Real.sinh (-x) - (-x) := by
      rw [← abs_neg, neg_sub, show x - Real.sinh x = Real.sinh (-x) - (-x) by
        rw [Real.sinh_neg]; ring, abs_of_nonneg hle]
    rw [h1, show x ^ 2 = (-x) ^ 2 by ring]
    exact sinh_sub_self_le_sq hpos (by rwa [abs_of_nonpos h] at hx)

private lemma abs_cos_le_abs_sub_pi_div_two (θ : ℝ) : |Real.cos θ| ≤ |θ - Real.pi / 2| := by
  rw [← Real.sin_pi_div_two_sub, abs_sub_comm]
  exact Real.abs_sin_le_abs

private lemma neg_cos_gt_of_pi_sub_lt {θ δ : ℝ} (hπ : θ ≤ Real.pi) (h : Real.pi - δ < θ) :
    1 - δ < -Real.cos θ := by
  have h1 : |Real.cos (Real.pi - θ) - Real.cos 0| ≤ |(Real.pi - θ) - 0| :=
    Real.abs_cos_sub_cos_le _ _
  rw [Real.cos_pi_sub, Real.cos_zero, sub_zero, abs_of_nonneg (sub_nonneg.2 hπ)] at h1
  linarith [(abs_le.1 h1).1]

private lemma abs_sub_pi_div_two_le_two_mul_abs_cos {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    |θ - Real.pi / 2| ≤ 2 * |Real.cos θ| := by
  set φ := θ - Real.pi / 2
  have hφ : |φ| ≤ Real.pi / 2 := abs_le.2 ⟨by dsimp only [φ]; linarith, by dsimp only [φ]; linarith⟩
  have hsin : 2 / Real.pi * |φ| ≤ Real.sin |φ| := Real.mul_le_sin (abs_nonneg φ) hφ
  have hcos : Real.sin |φ| = |Real.cos θ| := by
    have heq : |Real.sin φ| = |Real.cos θ| := by
      rw [show φ = -(Real.pi / 2 - θ) by dsimp only [φ]; ring, Real.sin_neg, abs_neg,
        Real.sin_pi_div_two_sub]
    rw [← heq]
    rcases le_total 0 φ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [(abs_le.1 hφ).2, Real.pi_pos]))]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
        (by linarith [(abs_le.1 hφ).1, Real.pi_pos]))]
  rw [hcos] at hsin
  have hpi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hmul : |φ| ≤ (Real.pi / 2) * |Real.cos θ| := by
    have := mul_le_mul_of_nonneg_left hsin (div_nonneg hpi.le zero_le_two)
    rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [hpi.ne'], one_mul] at this
  nlinarith [abs_nonneg (Real.cos θ)]

private lemma neg_le_cos_of_le_pi_div_two_add {θ α : ℝ} (h0 : 0 ≤ θ) (hα0 : 0 ≤ α)
    (hα : α ≤ Real.pi / 2) (hθ : θ ≤ Real.pi / 2 + α) : -α ≤ Real.cos θ := by
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hθ
  have h2 : Real.cos (Real.pi / 2 + α) = -Real.sin α := by
    rw [show Real.pi / 2 + α = Real.pi / 2 - (-α) by ring, Real.cos_pi_div_two_sub, Real.sin_neg]
  rw [h2] at h1
  linarith [Real.sin_le hα0]

private noncomputable def lawOfCosErrorConst (k L : ℝ) : ℝ :=
  if k < 0 then
    (Real.cosh (Real.sqrt (-k) * L) / Real.sinh (Real.sqrt (-k) * L) + 2) * Real.sqrt (-k)
  else 2 / L

private lemma lawOfCosErrorConst_pos {k L : ℝ} (hL : 0 < L) : 0 < lawOfCosErrorConst k L := by
  unfold lawOfCosErrorConst; split_ifs with hk
  · have hr := Real.sqrt_pos.2 (neg_pos.2 hk)
    have hsh := Real.sinh_pos_iff.2 (mul_pos hr hL)
    have hch := Real.cosh_pos (Real.sqrt (-k) * L)
    positivity
  · positivity

private lemma coth_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.cosh v / Real.sinh v ≤ Real.cosh u / Real.sinh u := by
  have hsu := Real.sinh_pos_iff.2 hu
  have hsv := Real.sinh_pos_iff.2 (hu.trans_le huv)
  rw [div_le_div_iff₀ hsv hsu]
  have hdiff : Real.cosh u * Real.sinh v - Real.sinh u * Real.cosh v = Real.sinh (v - u) := by
    rw [Real.sinh_sub]; ring
  linarith [Real.sinh_nonneg_iff.2 (sub_nonneg.2 huv)]

private lemma abs_dist_sub_add_cos_mul_le {X : Type*} [PseudoMetricSpace X] {k L : ℝ}
    (hk : k ≤ 0) (hL : 0 < L) {p u v : X} (ha : L ≤ dist p u)
    (ht : k < 0 → Real.sqrt (-k) * dist p v ≤ 1) :
    |(dist v u - dist p u) + Real.cos (comparisonAngleK k p u v) * dist p v| ≤
      lawOfCosErrorConst k L * dist p v ^ 2 := by
  set a := dist p u; set b := dist v u; set t := dist p v
  set c := Real.cos (comparisonAngleK k p u v)
  have ha0 : 0 < a := hL.trans_le ha
  have hb0 : 0 ≤ b := dist_nonneg
  have ht0 : 0 ≤ t := dist_nonneg
  have hc1 : |c| ≤ 1 := Real.abs_cos_le_one _
  have hab : |b - a| ≤ t := by
    simpa [a, b, t, dist_comm p u, dist_comm v u, dist_comm p v] using abs_dist_sub_le v p u
  rcases eq_or_lt_of_le hk with rfl | hk_neg
  · unfold lawOfCosErrorConst; simp only [lt_self_iff_false, ↓reduceIte]
    have hlaw : b ^ 2 = a ^ 2 + t ^ 2 - 2 * a * t * c := by
      have h := dist_sq_eq_of_comparisonAngle p u v
      simpa [a, b, t, c, dist_comm u v] using h
    have hid : (a + b) * ((b - a) + c * t) = t ^ 2 + c * t * (b - a) := by
      linear_combination hlaw
    have hab_pos : 0 < a + b := by linarith
    have hnum : |t ^ 2 + c * t * (b - a)| ≤ 2 * t ^ 2 := by
      calc |t ^ 2 + c * t * (b - a)|
          ≤ |t ^ 2| + |c * t * (b - a)| := abs_add_le _ _
        _ = t ^ 2 + |c| * t * |b - a| := by
            rw [abs_of_nonneg (sq_nonneg t), abs_mul, abs_mul, abs_of_nonneg ht0]
        _ ≤ t ^ 2 + 1 * t * t := by gcongr
        _ = 2 * t ^ 2 := by ring
    have hdiv : |(b - a) + c * t| = |t ^ 2 + c * t * (b - a)| / (a + b) := by
      rw [eq_div_iff hab_pos.ne', ← abs_of_pos hab_pos, ← abs_mul, mul_comm _ (a + b), hid]
    rw [hdiv, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hnum hL (by linarith)
  · unfold lawOfCosErrorConst; simp only [hk_neg, ↓reduceIte]
    set r := Real.sqrt (-k); have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hk_neg)
    set A := r * a; set B := r * b; set T := r * t; set Δ := B - A
    have hA : 0 < A := mul_pos hr ha0
    have hT0 : 0 ≤ T := mul_nonneg hr.le ht0
    have hT1 : T ≤ 1 := ht hk_neg
    have hΔT : |Δ| ≤ T := by
      rw [show Δ = r * (b - a) by dsimp only [Δ, B, A]; ring, abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left hab hr.le
    have hlaw : Real.cosh B = Real.cosh A * Real.cosh T - Real.sinh A * Real.sinh T * c := by
      have h := cosh_mul_dist_eq_of_comparisonAngleK hk_neg p u v
      simpa [A, B, T, c, r, dist_comm u v] using h
    have hadd : Real.cosh B = Real.cosh A * Real.cosh Δ + Real.sinh A * Real.sinh Δ := by
      rw [show B = A + Δ by dsimp only [Δ]; ring, Real.cosh_add]
    have hid : Real.sinh A * (Real.sinh Δ + c * Real.sinh T) =
        Real.cosh A * (Real.cosh T - Real.cosh Δ) := by linarith
    have hch_diff_nonneg : 0 ≤ Real.cosh T - Real.cosh Δ := by
      have : Real.cosh Δ ≤ Real.cosh T := Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hT0])
      linarith
    have hch_diff_le : Real.cosh T - Real.cosh Δ ≤ T ^ 2 := by
      have h1 : 1 ≤ Real.cosh Δ := Real.one_le_cosh Δ
      have h2 := cosh_sub_one_le_sq hT0 hT1
      linarith
    have hshA : 0 < Real.sinh A := Real.sinh_pos_iff.2 hA
    have hmain : |Real.sinh Δ + c * Real.sinh T| ≤ (Real.cosh A / Real.sinh A) * T ^ 2 := by
      have heq : Real.sinh Δ + c * Real.sinh T =
          (Real.cosh A / Real.sinh A) * (Real.cosh T - Real.cosh Δ) := by
        field_simp [hshA.ne']; linarith
      rw [heq,
        abs_of_nonneg (mul_nonneg (div_nonneg (Real.cosh_pos A).le hshA.le) hch_diff_nonneg)]
      exact mul_le_mul_of_nonneg_left hch_diff_le (div_nonneg (Real.cosh_pos A).le hshA.le)
    have hshΔ : |Real.sinh Δ - Δ| ≤ T ^ 2 :=
      (abs_sinh_sub_self_le_sq (hΔT.trans hT1)).trans (sq_le_sq.2 (by rwa [abs_of_nonneg hT0]))
    have hshT : |Real.sinh T - T| ≤ T ^ 2 :=
      abs_sinh_sub_self_le_sq (by rwa [abs_of_nonneg hT0])
    have htri : |Δ + c * T| ≤ (Real.cosh A / Real.sinh A + 2) * T ^ 2 := by
      have heq : Δ + c * T =
          (Real.sinh Δ + c * Real.sinh T) - (Real.sinh Δ - Δ) - c * (Real.sinh T - T) := by ring
      rw [heq]
      calc |(Real.sinh Δ + c * Real.sinh T) - (Real.sinh Δ - Δ) - c * (Real.sinh T - T)|
          ≤ |(Real.sinh Δ + c * Real.sinh T) - (Real.sinh Δ - Δ)| + |c * (Real.sinh T - T)| :=
            abs_sub _ _
        _ ≤ |Real.sinh Δ + c * Real.sinh T| + |Real.sinh Δ - Δ| + |c| * |Real.sinh T - T| := by
            rw [abs_mul]; linarith [abs_sub (Real.sinh Δ + c * Real.sinh T) (Real.sinh Δ - Δ)]
        _ ≤ (Real.cosh A / Real.sinh A) * T ^ 2 + T ^ 2 + 1 * T ^ 2 := by
            nlinarith [abs_nonneg (Real.sinh T - T)]
        _ = (Real.cosh A / Real.sinh A + 2) * T ^ 2 := by ring
    have hcoth := coth_anti (mul_pos hr hL) (mul_le_mul_of_nonneg_left ha hr.le)
    have hscaled : r * |(b - a) + c * t| ≤ (Real.cosh (r * L) / Real.sinh (r * L) + 2) * T ^ 2 := by
      rw [← abs_of_pos hr, ← abs_mul, show r * ((b - a) + c * t) = Δ + c * T by
        dsimp only [Δ, B, A, T]; ring, abs_of_pos hr]
      exact htri.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg T))
    have hTsq : T ^ 2 = r * (r * t ^ 2) := by dsimp only [T]; ring
    rw [hTsq] at hscaled
    exact le_of_mul_le_mul_left (hscaled.trans_eq (by ring)) hr

private lemma abs_cos_comparisonAngleK_add_le {X : Type*} [PseudoMetricSpace X] {k L : ℝ}
    (hk : k ≤ 0) (hL : 0 < L) {x y u : X} (hx : L ≤ dist x u) (hy : L ≤ dist y u)
    (hxy : 0 < dist x y) (ht : k < 0 → Real.sqrt (-k) * dist x y ≤ 1) :
    |Real.cos (comparisonAngleK k x u y) + Real.cos (comparisonAngleK k y u x)| ≤
      2 * lawOfCosErrorConst k L * dist x y := by
  have h1 := abs_dist_sub_add_cos_mul_le hk hL hx ht
  have h2 := abs_dist_sub_add_cos_mul_le hk hL hy (by rwa [dist_comm y x])
  rw [dist_comm y x] at h2
  have hsum : |(Real.cos (comparisonAngleK k x u y) + Real.cos (comparisonAngleK k y u x)) *
      dist x y| ≤ 2 * lawOfCosErrorConst k L * dist x y ^ 2 := by
    have heq : (Real.cos (comparisonAngleK k x u y) + Real.cos (comparisonAngleK k y u x)) *
        dist x y =
        ((dist y u - dist x u) + Real.cos (comparisonAngleK k x u y) * dist x y) +
        ((dist x u - dist y u) + Real.cos (comparisonAngleK k y u x) * dist x y) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos hxy] at hsum
  nlinarith

private lemma comparisonAngleK_self_eq_zero_of_nonpos {X : Type*} [MetricSpace X] {k : ℝ}
    (hk : k ≤ 0) {p x : X} (hx : x ≠ p) : comparisonAngleK k p x x = 0 := by
  have hcos : comparisonCosK k p x x = 1 := by
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · rw [comparisonCosK_of_neg hk_neg, dist_self, mul_zero, Real.cosh_zero]
      have hsh := Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hk_neg))
        (dist_pos.2 hx.symm))
      field_simp [hsh.ne']
      linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-k) * dist p x)]
    · rw [comparisonCosK_zero, comparisonCos_def, dist_self]
      have hd := (dist_pos.2 hx.symm).ne'
      field_simp [hd]; ring
    · exact absurd hk_pos (not_lt.2 hk)
  rw [comparisonAngleK_def, hcos, Real.arccos_one]

private lemma dist_geodesic_step_bounds {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    {k L : ℝ} (hk : k ≤ 0) (hL : 0 < L) (hcbb : IsCBB k X) {q u w : X} (hu : u ≠ q)
    (hw : w ≠ q) (γ : ℝ → X) (hγ : TauCeti.IsGeodesicSegment γ q u) {v : X} (hv : L ≤ dist q v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ dist q u)
    (htk : k < 0 → Real.sqrt (-k) * t ≤ 1) :
    let q' := γ (t / dist q u)
    dist q q' = t ∧
    (v = u → dist q' v = dist q v - t) ∧
    (Real.pi - δ < comparisonAngleK k q v u →
      dist q' v ≥ dist q v + (1 - δ) * t - lawOfCosErrorConst k L * t ^ 2) ∧
    (|comparisonAngleK k q v u - Real.pi / 2| < δ →
      Real.pi - δ < comparisonAngleK k q u w →
      |comparisonAngleK k q v w - Real.pi / 2| < δ →
      |dist q' v - dist q v| ≤ 2 * δ * t + lawOfCosErrorConst k L * t ^ 2) := by
  intro q'
  have hdu : 0 < dist q u := dist_pos.2 hu.symm
  have hsIoc : t / dist q u ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht0 hdu, (div_le_one hdu).2 ht1⟩
  have hsIcc : t / dist q u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hsIoc
  have hdq' : dist q q' = t := by rw [hγ.dist_source_apply hsIcc, div_mul_cancel₀ _ hdu.ne']
  have hvne : v ≠ q := fun e ↦ hL.not_ge (by simpa [e, dist_self] using hv)
  have hq'ne : q' ≠ q := fun e ↦ ht0.ne' (by simpa [e, dist_self] using hdq'.symm)
  have hlaw := abs_dist_sub_add_cos_mul_le hk hL hv (by rwa [hdq'])
  rw [hdq'] at hlaw
  have h_ang_le {z : X} (hz : z ≠ q) :
      comparisonAngleK k q z u ≤ comparisonAngleK k q z q' := by
    have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment q z
    have hanti := hcbb.comparisonAngleK_anti hk hz hu hσ hγ h1 h1 hsIoc h1 le_rfl hsIoc.2
    simpa [hσ.target, hγ.target] using hanti
  refine ⟨hdq', ?_, ?_, ?_⟩
  · rintro rfl
    rw [hγ.dist_apply_target hsIcc, one_sub_mul, div_mul_cancel₀ _ hdu.ne']
  · intro hpi
    have hpi' : Real.pi - δ < comparisonAngleK k q v q' := hpi.trans_le (h_ang_le hvne)
    have hpi_cos : 1 - δ < -Real.cos (comparisonAngleK k q v q') :=
      neg_cos_gt_of_pi_sub_lt (comparisonAngleK_le_pi k q v q') hpi'
    have hsub := (abs_le.1 hlaw).1
    have hmul : (1 - δ) * t < -(Real.cos (comparisonAngleK k q v q') * t) := by nlinarith [ht0]
    linarith
  · intro hvu hwu hvw
    have h1 : Real.pi / 2 - δ < comparisonAngleK k q v q' := by
      linarith [(abs_sub_lt_iff.1 hvu).2, h_ang_le hvne]
    have hsum : comparisonAngleK k q v q' + comparisonAngleK k q q' w +
        comparisonAngleK k q w v ≤ 2 * Real.pi :=
      (isCBB_iff_of_nonpos hk).1 hcbb q v q' w hvne hq'ne hw
    rw [comparisonAngleK_comm k q q' w, comparisonAngleK_comm k q w v] at hsum
    have hvw_lo : Real.pi / 2 - δ < comparisonAngleK k q v w := by
      linarith [(abs_sub_lt_iff.1 hvw).2]
    have hwq'_lo : Real.pi - δ < comparisonAngleK k q w q' := by
      rw [comparisonAngleK_comm] at hwu
      exact hwu.trans_le (h_ang_le hw)
    have h2 : comparisonAngleK k q v q' < Real.pi / 2 + 2 * δ := by linarith
    have h_cos_hi : Real.cos (comparisonAngleK k q v q') ≤ δ := by
      have hcos_le : Real.cos (comparisonAngleK k q v q') ≤ Real.cos (Real.pi / 2 - δ) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_gt_three])
          (comparisonAngleK_le_pi k q v q') h1.le
      rw [Real.cos_pi_div_two_sub] at hcos_le
      exact hcos_le.trans (Real.sin_le hδ0)
    have h_cos_lo : -(2 * δ) ≤ Real.cos (comparisonAngleK k q v q') :=
      neg_le_cos_of_le_pi_div_two_add (comparisonAngleK_nonneg k q v q') (by linarith)
        (by linarith [Real.pi_gt_three]) h2.le
    have habs_cos : |Real.cos (comparisonAngleK k q v q')| ≤ 2 * δ :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h1' := (abs_le.1 hlaw).1
    have h2' := (abs_le.1 hlaw).2
    have hmul : |Real.cos (comparisonAngleK k q v q') * t| ≤ 2 * δ * t := by
      rw [abs_mul, abs_of_pos ht0]; exact mul_le_mul_of_nonneg_right habs_cos ht0.le
    have hle1 := (abs_le.1 hmul).1
    have hle2 := (abs_le.1 hmul).2
    exact abs_le.2 ⟨by linarith, by linarith⟩

end AnalyticHelpers

/-! ### Part 1: Local-Compactness-Free Strainer Theory via Ekeland's Variational Principle -/

section StrainerNoCompact

private lemma lipschitzWith_ofLp_eucl (m : ℕ) :
    LipschitzWith 1 (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [EuclideanSpace.dist_eq]
  have hle : dist (u.ofLp i) (v.ofLp i) ^ 2 ≤ ∑ j : Fin m, dist (u.ofLp j) (v.ofLp j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (u.ofLp j) (v.ofLp j))) (Finset.mem_univ i)
  simpa [Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt hle

private lemma lipschitzWith_toLp_eucl (m : ℕ) :
    LipschitzWith (Real.sqrt m).toNNReal
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin m, dist (u i) (v i) ^ 2 ≤ (m : ℝ) * dist u v ^ 2 := by
    calc ∑ i : Fin m, dist (u i) (v i) ^ 2
        ≤ ∑ _i : Fin m, dist u v ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist u v i) 2
      _ = (m : ℝ) * dist u v ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin m, dist (u i) (v i) ^ 2)
      ≤ Real.sqrt ((m : ℝ) * dist u v ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt m * dist u v := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq dist_nonneg]

private lemma hausdorffMeasure_ball_eucl_pos (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 < r) : 0 < MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball y r) := by
  set r' := r / (Real.sqrt m + 1)
  have hr' : 0 < r' := div_pos hr (by positivity)
  have hsub : ball (WithLp.ofLp y) r' ⊆ WithLp.ofLp '' ball y r := by
    intro u hu
    refine ⟨WithLp.toLp 2 u, ?_, rfl⟩
    rw [mem_ball] at hu ⊢
    have hlip := (lipschitzWith_toLp_eucl m).dist_le_mul u (WithLp.ofLp y)
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hlip
    have h1 : Real.sqrt m * r' < r := by
      rw [show Real.sqrt m * r' = (Real.sqrt m / (Real.sqrt m + 1)) * r by
        dsimp only [r']; ring]
      have hlt1 : Real.sqrt m / (Real.sqrt m + 1) < 1 :=
        (div_lt_one (by positivity)).2 (by linarith)
      nlinarith
    nlinarith [Real.sqrt_nonneg m]
  have hpi : 0 < MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball (WithLp.ofLp y) r') := by
    have heq : (MeasureTheory.Measure.hausdorffMeasure (m : ℝ) :
        MeasureTheory.Measure (Fin m → ℝ)) = MeasureTheory.volume := by
      simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin m))
    rw [heq]
    exact Metric.measure_ball_pos (MeasureTheory.volume : MeasureTheory.Measure (Fin m → ℝ))
      (WithLp.ofLp y) hr'
  have hmono : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball (WithLp.ofLp y) r') ≤
      MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball y r) := by
    calc MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball (WithLp.ofLp y) r')
        ≤ MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (WithLp.ofLp '' ball y r) :=
          MeasureTheory.measure_mono hsub
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (m : ℝ) *
            MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball y r) :=
          (lipschitzWith_ofLp_eucl m).hausdorffMeasure_image_le (Nat.cast_nonneg m) (ball y r)
      _ = MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball y r) := by simp
  exact hpi.trans_le hmono

private lemma hausdorffMeasure_ball_eucl_lt_top (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball y r) < ⊤ := by
  have hsub : ball y r ⊆ WithLp.toLp 2 '' ball (WithLp.ofLp y) r := by
    intro u hu
    refine ⟨WithLp.ofLp u, ?_, rfl⟩
    rw [mem_ball] at hu ⊢
    have hlip := (lipschitzWith_ofLp_eucl m).dist_le_mul u y
    rw [NNReal.coe_one, one_mul] at hlip
    exact hlip.trans_lt hu
  have hpi : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball (WithLp.ofLp y) r) < ⊤ := by
    have heq : (MeasureTheory.Measure.hausdorffMeasure (m : ℝ) :
        MeasureTheory.Measure (Fin m → ℝ)) = MeasureTheory.volume := by
      simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin m))
    rw [heq]
    exact MeasureTheory.measure_ball_lt_top
  calc MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball y r)
      ≤ MeasureTheory.Measure.hausdorffMeasure (m : ℝ)
          (WithLp.toLp 2 '' ball (WithLp.ofLp y) r) := MeasureTheory.measure_mono hsub
    _ ≤ ((Real.sqrt m).toNNReal : ℝ≥0∞) ^ (m : ℝ) *
          MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball (WithLp.ofLp y) r) :=
        (lipschitzWith_toLp_eucl m).hausdorffMeasure_image_le (Nat.cast_nonneg m) _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg m)
        ENNReal.coe_ne_top) hpi

private lemma strainer_min_dist_pos {X : Type*} [MetricSpace X] {k δ : ℝ} {m : ℕ} (hm : 0 < m)
    {p : X} {a b : Fin m → X} (hstr : IsStrainer k m δ p a b) :
    have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    0 < min (Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ dist p (a i))
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ dist p (b i)) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hstr' := isStrainer_iff.1 hstr
  refine lt_min ?_ ?_
  · rw [Finset.lt_inf'_iff]; intro i _; exact dist_pos.2 (hstr'.1 i).1.symm
  · rw [Finset.lt_inf'_iff]; intro i _; exact dist_pos.2 (hstr'.1 i).2.symm

private lemma sum_abs_sub_lt_of_dist_lt_16 {X : Type*} [MetricSpace X] {m : ℕ} (hm : 0 < m)
    {p : X} {a : Fin m → X} {r : ℝ} (hr : 0 < r) {y : EuclideanSpace ℝ (Fin m)}
    (hy : √(∑ i : Fin m, dist (y.ofLp i) (strainerMap a p i) ^ 2) <
      r / (16 * ((m : ℝ) + 1))) :
    ∑ i : Fin m, |dist p (a i) - y.ofLp i| < r / 16 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set ε := r / (16 * ((m : ℝ) + 1))
  have hcoord (i : Fin m) : |dist p (a i) - y.ofLp i| < ε := by
    have hsq : |dist p (a i) - y.ofLp i| ^ 2 ≤
        ∑ j : Fin m, dist (y.ofLp j) (strainerMap a p j) ^ 2 := by
      have h1 : |dist p (a i) - y.ofLp i| ^ 2 = dist (y.ofLp i) (strainerMap a p i) ^ 2 := by
        rw [strainerMap_apply, Real.dist_eq, abs_sub_comm, sq_abs]
      rw [h1]
      exact Finset.single_le_sum (f := fun j ↦ dist (y.ofLp j) (strainerMap a p j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (abs_nonneg _)] at hrt
    exact hrt.trans_lt hy
  calc ∑ i : Fin m, |dist p (a i) - y.ofLp i|
      < ∑ _i : Fin m, ε := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hcoord i
    _ = (m : ℝ) * ε := by simp
    _ < r / 16 := by
        dsimp only [ε]
        have hm1 : (m : ℝ) < (m : ℝ) + 1 := lt_add_one _
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hr]

private lemma ekeland_penalty_step_contradiction {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0)
    (hcbb : IsCBB k X) {m : ℕ} (hm_pos : 0 < m) {q : X} {a b : Fin m → X} {D t₀ : ℝ}
    (hL : 0 < D / 2) (hdist_q : ∀ j : Fin m, D / 2 ≤ dist q (a j))
    (hq_str : IsStrainer k m (1 / (8 * ((m : ℝ) + 1))) q a b)
    {y : EuclideanSpace ℝ (Fin m)}
    (hq_step : ∀ z : X, dist q z = t₀ →
      ∑ j : Fin m, |dist q (a j) - y.ofLp j| ≤
        (∑ j : Fin m, |dist z (a j) - y.ofLp j|) + (1 / 4 : ℝ) * t₀)
    (ht₀ : 0 < t₀)
    (ht₀_C : (m : ℝ) * (lawOfCosErrorConst k (D / 2) * t₀) ≤ 1 / 8)
    (ht₀_k : k < 0 → Real.sqrt (-k) * t₀ ≤ 1)
    {i₀ : Fin m} {u w : X} (hu : u = a i₀ ∨ u = b i₀) (hw : w = a i₀ ∨ w = b i₀)
    (h_uw : u ≠ w) {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ q u)
    (ht_u : t₀ ≤ dist q u)
    (h_dec : |dist (γ (t₀ / dist q u)) (a i₀) - y.ofLp i₀| ≤
      |dist q (a i₀) - y.ofLp i₀| - (1 - 1 / (8 * ((m : ℝ) + 1))) * t₀ +
        lawOfCosErrorConst k (D / 2) * t₀ ^ 2) : False := by
  have hq_str' := isStrainer_iff.1 hq_str
  set δ' : ℝ := 1 / (8 * ((m : ℝ) + 1))
  set C := lawOfCosErrorConst k (D / 2)
  set q' := γ (t₀ / dist q u)
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_14 : δ' ≤ 1 / 4 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm_pos
    exact div_le_div_of_nonneg_left one_pos.le (by norm_num) (by linarith)
  have hmδ' : (2 * (m : ℝ) - 1) * δ' ≤ 1 / 4 := by
    dsimp only [δ']
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu_ne : u ≠ q := by
    rcases hu with rfl | rfl <;> [exact (hq_str'.1 i₀).1; exact (hq_str'.1 i₀).2]
  have hw_ne : w ≠ q := by
    rcases hw with rfl | rfl <;> [exact (hq_str'.1 i₀).1; exact (hq_str'.1 i₀).2]
  have hdu : 0 < dist q u := dist_pos.2 hu_ne.symm
  have hdq' : dist q q' = t₀ := by
    have hmem : t₀ / dist q u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht₀.le hdu.le, (div_le_one hdu).2 ht_u⟩
    rw [hγ.dist_source_apply hmem, div_mul_cancel₀ _ hdu.ne']
  have hq'_min := hq_step q' hdq'
  have h_opp_uw : Real.pi - δ' < comparisonAngleK k q u w := by
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl h_uw
    · exact hq_str'.2.1 i₀
    · rw [comparisonAngleK_comm]; exact hq_str'.2.1 i₀
    · exact absurd rfl h_uw
  have h_other (j : Fin m) (hj : j ≠ i₀) :
      |dist q' (a j) - y.ofLp j| ≤ |dist q (a j) - y.ofLp j| + 2 * δ' * t₀ + C * t₀ ^ 2 := by
    have hvu : |comparisonAngleK k q (a j) u - Real.pi / 2| < δ' := by
      rcases hu with rfl | rfl
      · exact (hq_str'.2.2 j i₀ hj).1
      · exact (hq_str'.2.2 j i₀ hj).2.2
    have hvw : |comparisonAngleK k q (a j) w - Real.pi / 2| < δ' := by
      rcases hw with rfl | rfl
      · exact (hq_str'.2.2 j i₀ hj).1
      · exact (hq_str'.2.2 j i₀ hj).2.2
    have hstep := (dist_geodesic_step_bounds hk hL hcbb hu_ne hw_ne γ hγ (hdist_q j) hδ'_pos.le
      hδ'_14 ht₀ ht_u ht₀_k).2.2.2 hvu h_opp_uw hvw
    have htri : |dist q' (a j) - y.ofLp j| ≤
        |dist q (a j) - y.ofLp j| + |dist q' (a j) - dist q (a j)| := by
      have heq : dist q' (a j) - y.ofLp j =
          (dist q (a j) - y.ofLp j) + (dist q' (a j) - dist q (a j)) := by ring
      rw [heq]; exact abs_add_le _ _
    linarith
  have hsum_diff : ∑ j : Fin m, |dist q' (a j) - y.ofLp j| ≤
      (∑ j : Fin m, |dist q (a j) - y.ofLp j|) - (1 - δ') * t₀ +
        ((m : ℝ) - 1) * (2 * δ' * t₀ + C * t₀ ^ 2) + C * t₀ ^ 2 := by
    have hsplit (f : Fin m → ℝ) :
        ∑ j : Fin m, f j = f i₀ + ∑ j ∈ Finset.univ.erase i₀, f j :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
    rw [hsplit (fun j ↦ |dist q' (a j) - y.ofLp j|),
      hsplit (fun j ↦ |dist q (a j) - y.ofLp j|)]
    have hsum_er : ∑ j ∈ Finset.univ.erase i₀, |dist q' (a j) - y.ofLp j| ≤
        ∑ j ∈ Finset.univ.erase i₀, (|dist q (a j) - y.ofLp j| + 2 * δ' * t₀ + C * t₀ ^ 2) :=
      Finset.sum_le_sum fun j hj ↦ h_other j (Finset.ne_of_mem_erase hj)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hm_pos, Nat.cast_one] at hsum_er
    linarith
  have h_m_C : (m : ℝ) * (C * t₀ ^ 2) ≤ (1 / 8) * t₀ := by
    calc (m : ℝ) * (C * t₀ ^ 2) = ((m : ℝ) * (C * t₀)) * t₀ := by ring
      _ ≤ (1 / 8) * t₀ := mul_le_mul_of_nonneg_right ht₀_C ht₀.le
  have h_lin : -(1 - δ') * t₀ + ((m : ℝ) - 1) * (2 * δ' * t₀ + C * t₀ ^ 2) + C * t₀ ^ 2 =
      -(1 - (2 * (m : ℝ) - 1) * δ') * t₀ + (m : ℝ) * (C * t₀ ^ 2) := by ring
  have h_delta_bound : (1 - (2 * (m : ℝ) - 1) * δ') * t₀ ≥ (3 / 4) * t₀ :=
    mul_le_mul_of_nonneg_right (by linarith) ht₀.le
  linarith

/-- **Local-compactness-free BGP $\ell^1$-variational open-ball surjectivity** of the strainer
coordinate map via Ekeland's variational principle: in a complete geodesic $\mathrm{CBB}(k)$
space ($k \le 0$), if $(a, b)$ is an $(m, \delta)$-strainer at $p$ with
$\delta < 1 / (8 (m + 1))$, then for every $r_0 > 0$ the image of $B(p, r)$ under
`Metric.strainerMap a` contains an open ball around `Metric.strainerMap a p`. -/
theorem exists_ball_subset_image_strainerMap_of_isCBB {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (hcbb : IsCBB k X)
    {m : ℕ} {δ : ℝ} (hδm : δ < 1 / (8 * ((m : ℝ) + 1))) {p : X} {a b : Fin m → X}
    (hstr : IsStrainer k m δ p a b) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r > 0, r ≤ r₀ ∧ ∃ ε > 0,
      ball (strainerMap a p) ε ⊆ strainerMap a '' ball p r := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨r₀, hr₀, le_rfl, 1, zero_lt_one, fun y _ ↦ ⟨p, mem_ball_self hr₀, ?_⟩⟩
    ext i; exact i.elim0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  set δ' : ℝ := 1 / (8 * ((m : ℝ) + 1))
  have hδ'_pos : 0 < δ' := by positivity
  obtain ⟨ρ₀, hρ₀, hball⟩ := hstr.exists_ball_isStrainer hk hδm
  have hmin_pos := strainer_min_dist_pos hm_pos hstr
  set D := min (Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ dist p (a i))
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ dist p (b i))
  set r := min r₀ (min (ρ₀ / 2) (D / 4))
  have hr : 0 < r := lt_min hr₀ (lt_min (half_pos hρ₀) (by positivity))
  have hr_ρ₀ : r < ρ₀ := by
    have h1 : r ≤ ρ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hr_D : r ≤ D / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hL : 0 < D / 2 := half_pos hmin_pos
  have hdist_q (q : X) (hq : q ∈ closedBall p r) (i : Fin m) :
      D / 2 ≤ dist q (a i) ∧ D / 2 ≤ dist q (b i) := by
    have hpq : dist p q ≤ r := by simpa [mem_closedBall, dist_comm] using hq
    have hDa : D ≤ dist p (a i) :=
      (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hDb : D ≤ dist p (b i) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    exact ⟨by linarith [dist_triangle p q (a i)], by linarith [dist_triangle p q (b i)]⟩
  set ε := r / (16 * ((m : ℝ) + 1))
  refine ⟨r, hr, min_le_left _ _, ε, div_pos hr (by positivity), fun y hy ↦ ?_⟩
  rw [mem_ball, EuclideanSpace.dist_eq] at hy
  let Ψ : X → ℝ := fun x ↦ ∑ i : Fin m, |dist x (a i) - y.ofLp i|
  have hΨ_nonneg (x : X) : 0 ≤ Ψ x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΨ_bdd : BddBelow (Ψ '' closedBall p r) := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hΨ_nonneg x⟩
  have hΨp_lt : Ψ p < r / 16 := sum_abs_sub_lt_of_dist_lt_16 hm_pos hr hy
  have h_sInf_nn : 0 ≤ sInf (Ψ '' closedBall p r) :=
    le_csInf (Nonempty.image Ψ ⟨p, mem_closedBall_self hr.le⟩) fun _ ⟨x, _, hx⟩ ↦
      hx ▸ hΨ_nonneg x
  have hΨ_cont : LowerSemicontinuousOn Ψ (closedBall p r) :=
    (by fun_prop : Continuous Ψ).lowerSemicontinuous.lowerSemicontinuousOn _
  obtain ⟨q, -, _, hdist_qp, hstrict⟩ := TauCeti.ekeland_on_isClosed isClosed_closedBall hΨ_cont
    hΨ_bdd (div_pos hr (by norm_num : (0 : ℝ) < 16)) (div_pos hr (by norm_num : (0 : ℝ) < 4))
    (mem_closedBall_self hr.le) (by linarith)
  have hq_ball : q ∈ ball p r := by
    rw [mem_ball]
    exact hdist_qp.trans_lt (by linarith)
  have hslope : (r / 16) / (r / 4) = 1 / 4 := by field_simp [hr.ne']; ring
  have hq_ek (z : X) (hz : z ∈ closedBall p r) : Ψ q ≤ Ψ z + (1 / 4 : ℝ) * dist z q := by
    rcases eq_or_ne z q with rfl | hzq
    · simp
    · exact (hslope ▸ (hstrict z hz hzq).le)
  have hq_str : IsStrainer k m δ' q a b :=
    hball q (mem_ball.2 (lt_trans (mem_ball.1 hq_ball) hr_ρ₀))
  have hq_str' := isStrainer_iff.1 hq_str
  suffices hzero : Ψ q = 0 by
    refine ⟨q, hq_ball, ?_⟩
    ext i
    have hi0 : |dist q (a i) - y.ofLp i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).1 hzero i (Finset.mem_univ i)
    simpa [sub_eq_zero] using abs_eq_zero.1 hi0
  by_contra! hpos_sum
  have hsum_pos : 0 < Ψ q := lt_of_le_of_ne (hΨ_nonneg q) (Ne.symm hpos_sum)
  obtain ⟨i₀, _, hi₀_pos⟩ : ∃ i ∈ Finset.univ, 0 < |dist q (a i) - y.ofLp i| := by
    by_contra! hle0
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hle0 i (Finset.mem_univ i)]
  set C := lawOfCosErrorConst k (D / 2)
  have hC : 0 < C := lawOfCosErrorConst_pos hL
  set t₀ := min (r - dist q p) (min (D / 2) (min (|dist q (a i₀) - y.ofLp i₀| / 2)
    (min (1 / (8 * (m : ℝ) * C)) (if hk' : k < 0 then 1 / Real.sqrt (-k) else 1))))
  have ht₀ : 0 < t₀ := by
    refine lt_min (sub_pos.2 (mem_ball.1 hq_ball))
      (lt_min hL (lt_min (half_pos hi₀_pos) (lt_min (by positivity) ?_)))
    split_ifs with hk'
    · exact div_pos one_pos (Real.sqrt_pos.2 (neg_pos.2 hk'))
    · exact one_pos
  have ht₀_k : k < 0 → Real.sqrt (-k) * t₀ ≤ 1 := fun hk' ↦ by
    have hle : t₀ ≤ 1 / Real.sqrt (-k) := by
      have h1 : t₀ ≤ if hk'' : k < 0 then 1 / Real.sqrt (-k) else 1 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))
      simpa [hk'] using h1
    have hsr := Real.sqrt_pos.2 (neg_pos.2 hk')
    exact (mul_le_mul_of_nonneg_left hle hsr.le).trans_eq (by field_simp [hsr.ne'])
  have ht₀_C : (m : ℝ) * (C * t₀) ≤ 1 / 8 := by
    have hle : t₀ ≤ 1 / (8 * (m : ℝ) * C) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    calc (m : ℝ) * (C * t₀) ≤ (m : ℝ) * (C * (1 / (8 * (m : ℝ) * C))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hC.le) (Nat.cast_nonneg m)
      _ = 1 / 8 := by field_simp [hC.ne', (Nat.cast_pos.2 hm_pos).ne']
  have ht₀_da : t₀ ≤ dist q (a i₀) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans
      (hdist_q q (ball_subset_closedBall hq_ball) i₀).1
  have ht₀_db : t₀ ≤ dist q (b i₀) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans
      (hdist_q q (ball_subset_closedBall hq_ball) i₀).2
  have ht₀_gap : t₀ ≤ |dist q (a i₀) - y.ofLp i₀| / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ'_14 : δ' ≤ 1 / 4 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm_pos
    exact div_le_div_of_nonneg_left one_pos.le (by norm_num) (by linarith)
  have h_opp_ne : a i₀ ≠ b i₀ := fun e ↦ by
    have hpi := hq_str'.2.1 i₀
    rw [e, comparisonAngleK_self_eq_zero_of_nonpos hk (hq_str'.1 i₀).2] at hpi
    linarith [Real.pi_gt_three]
  have hq_step (z : X) (hz : dist q z = t₀) : Ψ q ≤ Ψ z + (1 / 4 : ℝ) * t₀ := by
    have hz_mem : z ∈ closedBall p r := by
      rw [mem_closedBall, dist_comm]
      have h1 : t₀ ≤ r - dist q p := min_le_left _ _
      linarith [dist_triangle p q z, dist_comm q p]
    simpa [dist_comm z q, hz] using hq_ek z hz_mem
  rcases lt_or_gt_of_ne (abs_pos.1 hi₀_pos) with hlt | hgt
  · obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment q (b i₀)
    have hstep := dist_geodesic_step_bounds hk hL hcbb (hq_str'.1 i₀).2 (hq_str'.1 i₀).1 γ hγ
      (hdist_q q (ball_subset_closedBall hq_ball) i₀).1 hδ'_pos.le hδ'_14 ht₀ ht₀_db ht₀_k
    have hge := hstep.2.2.1 (hq_str'.2.1 i₀)
    have hle_b : dist (γ (t₀ / dist q (b i₀))) (a i₀) ≤ dist q (a i₀) + t₀ := by
      calc dist (γ (t₀ / dist q (b i₀))) (a i₀)
          ≤ dist (γ (t₀ / dist q (b i₀))) q + dist q (a i₀) := dist_triangle _ _ _
        _ = dist q (a i₀) + t₀ := by rw [dist_comm _ q, hstep.1]; ring
    have hneg2 : dist (γ (t₀ / dist q (b i₀))) (a i₀) - y.ofLp i₀ ≤ 0 := by
      have hgap : t₀ ≤ (y.ofLp i₀ - dist q (a i₀)) / 2 := by
        rwa [abs_of_neg hlt, neg_sub] at ht₀_gap
      linarith
    have h_dec : |dist (γ (t₀ / dist q (b i₀))) (a i₀) - y.ofLp i₀| ≤
        |dist q (a i₀) - y.ofLp i₀| - (1 - δ') * t₀ + C * t₀ ^ 2 := by
      rw [abs_of_neg hlt, abs_of_nonpos hneg2]; linarith
    exact ekeland_penalty_step_contradiction hk hcbb hm_pos hL
      (fun j ↦ (hdist_q q (ball_subset_closedBall hq_ball) j).1) hq_str hq_step ht₀
      ht₀_C ht₀_k (Or.inr rfl) (Or.inl rfl) h_opp_ne.symm hγ ht₀_db h_dec
  · obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment q (a i₀)
    have hstep := dist_geodesic_step_bounds hk hL hcbb (hq_str'.1 i₀).1 (hq_str'.1 i₀).2 γ hγ
      (hdist_q q (ball_subset_closedBall hq_ball) i₀).1 hδ'_pos.le hδ'_14 ht₀ ht₀_da ht₀_k
    have hpos2 : 0 ≤ dist (γ (t₀ / dist q (a i₀))) (a i₀) - y.ofLp i₀ := by
      have hgap : t₀ ≤ (dist q (a i₀) - y.ofLp i₀) / 2 := by rwa [abs_of_pos hgt] at ht₀_gap
      linarith [hstep.2.1 rfl]
    have h_dec : |dist (γ (t₀ / dist q (a i₀))) (a i₀) - y.ofLp i₀| ≤
        |dist q (a i₀) - y.ofLp i₀| - (1 - δ') * t₀ + C * t₀ ^ 2 := by
      rw [abs_of_pos hgt, abs_of_nonneg hpos2, hstep.2.1 rfl]
      linarith [show 0 ≤ δ' * t₀ by positivity, show 0 ≤ C * t₀ ^ 2 by positivity]
    exact ekeland_penalty_step_contradiction hk hcbb hm_pos hL
      (fun j ↦ (hdist_q q (ball_subset_closedBall hq_ball) j).1) hq_str hq_step ht₀
      ht₀_C ht₀_k (Or.inl rfl) (Or.inr rfl) h_opp_ne hγ ht₀_da h_dec

/-- Positive $m$-dimensional Hausdorff measure of small balls around an $(m, \delta)$-strainer
in a complete geodesic $\mathrm{CBB}(k)$ space ($k \le 0$). -/
theorem exists_pos_hausdorffMeasure_ball_of_isStrainer_of_isCBB {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsGeodesicSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℝ}
    (hk : k ≤ 0) (hcbb : IsCBB k X) {m : ℕ} {δ : ℝ} (hδm : δ < 1 / (8 * ((m : ℝ) + 1))) {p : X}
    {a b : Fin m → X} (hstr : IsStrainer k m δ p a b) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r > 0, r ≤ r₀ ∧
      0 < MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p r) := by
  obtain ⟨r, hr, hr_le, ε, hε, himg⟩ :=
    exists_ball_subset_image_strainerMap_of_isCBB hk hcbb hδm hstr hr₀
  refine ⟨r, hr, hr_le, ?_⟩
  have hpos_eucl := hausdorffMeasure_ball_eucl_pos m (strainerMap a p) hε
  have hle : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball (strainerMap a p) ε) ≤
      ((Real.sqrt m).toNNReal : ℝ≥0∞) ^ (m : ℝ) *
        MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p r) := by
    calc MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball (strainerMap a p) ε)
        ≤ MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (strainerMap a '' ball p r) :=
          MeasureTheory.measure_mono himg
      _ ≤ ((Real.sqrt m).toNNReal : ℝ≥0∞) ^ (m : ℝ) *
            MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p r) :=
          (lipschitzWith_strainerMap a).hausdorffMeasure_image_le (Nat.cast_nonneg m) (ball p r)
  by_contra! hzero
  have hzero' : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p r) = 0 :=
    le_antisymm hzero bot_le
  rw [hzero', mul_zero] at hle
  exact hpos_eucl.not_ge hle

/-- Every point admitting an $(m, \delta)$-strainer ($\delta < 1 / (8 (m + 1))$) in a complete
geodesic $\mathrm{CBB}(k)$ space ($k \le 0$) forces `(m : ℝ≥0∞) ≤ dimH (Set.univ : Set X)`. -/
theorem le_dimH_of_hasStrainer_of_isCBB {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (hcbb : IsCBB k X) {m : ℕ} {δ : ℝ}
    (hδm : δ < 1 / (8 * ((m : ℝ) + 1))) {p : X} (hstr : HasStrainer k m δ p) :
    (m : ℝ≥0∞) ≤ dimH (Set.univ : Set X) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨a, b, hab⟩ := hasStrainer_iff.1 hstr
  obtain ⟨r, _, _, hpos⟩ :=
    exists_pos_hausdorffMeasure_ball_of_isStrainer_of_isCBB hk hcbb hδm hab one_pos
  have hne : MeasureTheory.Measure.hausdorffMeasure ((m : ℝ≥0) : ℝ) (ball p r) ≠ 0 := by
    simpa using hpos.ne'
  have hle : ((m : ℝ≥0) : ℝ≥0∞) ≤ dimH (ball p r) :=
    le_dimH_of_hausdorffMeasure_ne_zero hne
  simpa using hle.trans (dimH_mono (subset_univ (ball p r)))

private lemma abs_cos_of_dist_diff_le {X : Type*} [MetricSpace X] {k L δ : ℝ} (hk : k ≤ 0)
    (hL : 0 < L) {x y u : X} (hxy : 0 < dist x y) (hx_u : L ≤ dist x u)
    (hdu : |dist y u - dist x u| ≤ δ * dist x y)
    (herr : lawOfCosErrorConst k L * dist x y ≤ δ)
    (ht_k : k < 0 → Real.sqrt (-k) * dist x y ≤ 1) :
    |Real.cos (comparisonAngleK k x u y)| ≤ 2 * δ := by
  have hlaw := abs_dist_sub_add_cos_mul_le hk hL hx_u ht_k
  have h1 : |Real.cos (comparisonAngleK k x u y) * dist x y| ≤
      |dist y u - dist x u| + lawOfCosErrorConst k L * dist x y ^ 2 := by
    have heq : Real.cos (comparisonAngleK k x u y) * dist x y =
        ((dist y u - dist x u) + Real.cos (comparisonAngleK k x u y) * dist x y) -
        (dist y u - dist x u) := by ring
    rw [heq]; exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos hxy] at h1
  have h3 : lawOfCosErrorConst k L * dist x y ^ 2 ≤ δ * dist x y := by
    calc lawOfCosErrorConst k L * dist x y ^ 2 =
          (lawOfCosErrorConst k L * dist x y) * dist x y := by ring
      _ ≤ δ * dist x y := mul_le_mul_of_nonneg_right herr hxy.le
  exact le_of_mul_le_mul_right (show |Real.cos (comparisonAngleK k x u y)| * dist x y ≤
    (2 * δ) * dist x y by linarith) hxy

private lemma angle_transfer_across_segment {X : Type*} [MetricSpace X] {k L δ : ℝ} (hk : k ≤ 0)
    (hL : 0 < L) (hδ0 : 0 < δ) {z q v : X} (hz_v : L ≤ dist z v) (hq_v : L ≤ dist q v)
    (hzq_pos : 0 < dist z q) (herr : lawOfCosErrorConst k L * dist z q ≤ δ)
    (hzq_k : k < 0 → Real.sqrt (-k) * dist z q ≤ 1)
    (h_ang : |comparisonAngleK k z v q - Real.pi / 2| < 19 * δ) :
    |comparisonAngleK k q v z - Real.pi / 2| < 45 * δ := by
  have hcos_zv : |Real.cos (comparisonAngleK k z v q)| < 19 * δ :=
    (abs_cos_le_abs_sub_pi_div_two _).trans_lt h_ang
  have hsum_cos : |Real.cos (comparisonAngleK k z v q) + Real.cos (comparisonAngleK k q v z)| ≤
      2 * δ := (abs_cos_comparisonAngleK_add_le hk hL hz_v hq_v hzq_pos hzq_k).trans (by linarith)
  have hcos_qv : |Real.cos (comparisonAngleK k q v z)| < 21 * δ := by
    have htri : |Real.cos (comparisonAngleK k q v z)| ≤
        |Real.cos (comparisonAngleK k z v q) + Real.cos (comparisonAngleK k q v z)| +
        |Real.cos (comparisonAngleK k z v q)| := by
      calc |Real.cos (comparisonAngleK k q v z)|
          = |(Real.cos (comparisonAngleK k z v q) + Real.cos (comparisonAngleK k q v z)) -
              Real.cos (comparisonAngleK k z v q)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  exact (abs_sub_pi_div_two_le_two_mul_abs_cos (comparisonAngleK_nonneg k q v z)
    (comparisonAngleK_le_pi k q v z)).trans_lt (by linarith)

private lemma endpoint_mid_angle_bounds {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    {k δ : ℝ} (hk : k ≤ 0) (hcbb : IsCBB k X) {x y u w : X}
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) (hxne_y : x ≠ y)
    (hxne_u : u ≠ x) (hxne_w : w ≠ x) (hxne_q : x ≠ γ (1 / 2))
    (h_opp : Real.pi - 2 * δ < comparisonAngleK k x u w)
    (h_ang_u : |comparisonAngleK k x u y - Real.pi / 2| ≤ 4 * δ)
    (h_ang_w : |comparisonAngleK k x w y - Real.pi / 2| ≤ 16 * δ) :
    |comparisonAngleK k x u (γ (1 / 2)) - Real.pi / 2| < 19 * δ ∧
    |comparisonAngleK k x w (γ (1 / 2)) - Real.pi / 2| < 19 * δ := by
  have h12_ioc : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have h1_ioc : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hlo (v : X) (hne : v ≠ x) {c : ℝ} (hv : |comparisonAngleK k x v y - Real.pi / 2| ≤ c) :
      Real.pi / 2 - c ≤ comparisonAngleK k x v (γ (1 / 2)) := by
    obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x v
    have hanti := hcbb.comparisonAngleK_anti hk hne hxne_y.symm hσ hγ h1_ioc h1_ioc h12_ioc
      h1_ioc le_rfl (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [hσ.target, hγ.target] at hanti
    linarith [(abs_sub_le_iff.1 hv).2]
  have hu_lo := hlo u hxne_u h_ang_u
  have hw_lo := hlo w hxne_w h_ang_w
  have hsum := (isCBB_iff_of_nonpos hk).1 hcbb x u w (γ (1 / 2)) hxne_u hxne_w hxne_q.symm
  rw [comparisonAngleK_comm k x (γ (1 / 2)) u] at hsum
  exact ⟨abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩

private lemma abs_sub_pi_div_two_of_mid_bounds {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X]
    {k L : ℝ} (hk : k ≤ 0) (hL : 0 < L) (hcbb : IsCBB k X) {x y u w : X}
    (γ : ℝ → X) (hγ : TauCeti.IsGeodesicSegment γ x y)
    (hxy : 0 < dist x y) (hx_u : L ≤ dist x u) (hy_u : L ≤ dist y u)
    (hq_u : L ≤ dist (γ (1 / 2)) u) (hx_w : L ≤ dist x w) (hy_w : L ≤ dist y w)
    (hq_w : L ≤ dist (γ (1 / 2)) w) {δ : ℝ} (hδ0 : 0 < δ) (hδ_small : δ ≤ 1 / 100)
    (h_opp_x : Real.pi - 2 * δ < comparisonAngleK k x u w)
    (h_opp_y : Real.pi - 2 * δ < comparisonAngleK k y u w)
    (hdu_diff : |dist x u - dist y u| ≤ δ * dist x y)
    (herr : lawOfCosErrorConst k L * dist x y ≤ δ)
    (ht_k : k < 0 → Real.sqrt (-k) * dist x y ≤ 1) :
    let q := γ (1 / 2)
    |comparisonAngleK k q u x - Real.pi / 2| < 45 * δ ∧
    |comparisonAngleK k q u y - Real.pi / 2| < 45 * δ ∧
    |comparisonAngleK k q w x - Real.pi / 2| < 45 * δ ∧
    |comparisonAngleK k q w y - Real.pi / 2| < 45 * δ := by
  intro q
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hxq : dist x q = dist x y / 2 := by rw [hγ.dist_source_apply h12]; ring
  have hyq : dist q y = dist x y / 2 := by rw [hγ.dist_apply_target h12]; ring
  have hxne : x ≠ q := fun e ↦ hxy.ne' (by linarith [show dist x q = 0 by rw [e, dist_self]])
  have hyne : y ≠ q := fun e ↦ hxy.ne' (by linarith [show dist q y = 0 by rw [e, dist_self]])
  have hxne_y : x ≠ y := dist_pos.1 hxy
  have hxne_u : u ≠ x := fun e ↦ hL.not_ge (by simpa [e, dist_self] using hx_u)
  have hyne_u : u ≠ y := fun e ↦ hL.not_ge (by simpa [e, dist_self] using hy_u)
  have hxne_w : u ≠ x → w ≠ x := fun _ e ↦ hL.not_ge (by simpa [e, dist_self] using hx_w)
  have hxne_w' : w ≠ x := hxne_w hxne_u
  have hyne_w : w ≠ y := fun e ↦ hL.not_ge (by simpa [e, dist_self] using hy_w)
  have hxq_le : dist x q ≤ dist x y := by linarith
  have hyq_le : dist y q ≤ dist x y := by rw [dist_comm]; linarith
  have h_ang_xuy : |comparisonAngleK k x u y - Real.pi / 2| ≤ 4 * δ :=
    (abs_sub_pi_div_two_le_two_mul_abs_cos (comparisonAngleK_nonneg k x u y)
      (comparisonAngleK_le_pi k x u y)).trans (by
      linarith [abs_cos_of_dist_diff_le hk hL hxy hx_u (by rwa [abs_sub_comm]) herr ht_k])
  have h_ang_yux : |comparisonAngleK k y u x - Real.pi / 2| ≤ 4 * δ :=
    (abs_sub_pi_div_two_le_two_mul_abs_cos (comparisonAngleK_nonneg k y u x)
      (comparisonAngleK_le_pi k y u x)).trans (by
      have hcos := abs_cos_of_dist_diff_le hk hL (by rwa [dist_comm]) hy_u
        (by rwa [dist_comm y x]) (by rwa [dist_comm y x]) (by rwa [dist_comm y x])
      linarith)
  have h_xwy_hi : comparisonAngleK k x w y < Real.pi / 2 + 6 * δ := by
    have hsum := (isCBB_iff_of_nonpos hk).1 hcbb x u w y hxne_u hxne_w' hxne_y.symm
    rw [comparisonAngleK_comm k x y u] at hsum; linarith [(abs_sub_le_iff.1 h_ang_xuy).2]
  have h_ywx_hi : comparisonAngleK k y w x < Real.pi / 2 + 6 * δ := by
    have hsum := (isCBB_iff_of_nonpos hk).1 hcbb y u w x hyne_u hyne_w hxne_y
    rw [comparisonAngleK_comm k y x u] at hsum; linarith [(abs_sub_le_iff.1 h_ang_yux).2]
  have h_cos_xwy_lo : -(6 * δ) ≤ Real.cos (comparisonAngleK k x w y) :=
    neg_le_cos_of_le_pi_div_two_add (comparisonAngleK_nonneg k x w y) (by positivity)
      (by linarith [Real.pi_gt_three]) h_xwy_hi.le
  have h_cos_ywx_lo : -(6 * δ) ≤ Real.cos (comparisonAngleK k y w x) :=
    neg_le_cos_of_le_pi_div_two_add (comparisonAngleK_nonneg k y w x) (by positivity)
      (by linarith [Real.pi_gt_three]) h_ywx_hi.le
  have hsum_cos : |Real.cos (comparisonAngleK k x w y) + Real.cos (comparisonAngleK k y w x)| ≤
      2 * δ := (abs_cos_comparisonAngleK_add_le hk hL hx_w hy_w hxy ht_k).trans (by linarith)
  have h_ang_xwy : |comparisonAngleK k x w y - Real.pi / 2| ≤ 16 * δ :=
    (abs_sub_pi_div_two_le_two_mul_abs_cos (comparisonAngleK_nonneg k x w y)
      (comparisonAngleK_le_pi k x w y)).trans (by
      have : |Real.cos (comparisonAngleK k x w y)| ≤ 8 * δ :=
        abs_le.2 ⟨by linarith, by linarith [(abs_le.1 hsum_cos).2]⟩
      linarith)
  have h_ang_ywx : |comparisonAngleK k y w x - Real.pi / 2| ≤ 16 * δ :=
    (abs_sub_pi_div_two_le_two_mul_abs_cos (comparisonAngleK_nonneg k y w x)
      (comparisonAngleK_le_pi k y w x)).trans (by
      have : |Real.cos (comparisonAngleK k y w x)| ≤ 8 * δ :=
        abs_le.2 ⟨by linarith, by linarith [(abs_le.1 hsum_cos).2]⟩
      linarith)
  obtain ⟨h_xuq, h_xwq⟩ := endpoint_mid_angle_bounds hk hcbb hγ hxne_y hxne_u hxne_w' hxne
    h_opp_x h_ang_xuy h_ang_xwy
  have hmid : γ (1 - 1 / 2) = q := by norm_num [q]
  have hy_mid := endpoint_mid_angle_bounds hk hcbb hγ.reverse hxne_y.symm hyne_u hyne_w
    (by rwa [hmid]) h_opp_y h_ang_yux h_ang_ywx
  rw [hmid] at hy_mid
  obtain ⟨h_yuq, h_ywq⟩ := hy_mid
  have hC_nn : 0 ≤ lawOfCosErrorConst k L := (lawOfCosErrorConst_pos hL).le
  have herr_x : lawOfCosErrorConst k L * dist x q ≤ δ :=
    (mul_le_mul_of_nonneg_left hxq_le hC_nn).trans herr
  have herr_y : lawOfCosErrorConst k L * dist y q ≤ δ :=
    (mul_le_mul_of_nonneg_left hyq_le hC_nn).trans herr
  have hxq_k : k < 0 → Real.sqrt (-k) * dist x q ≤ 1 := fun hk' ↦
    (mul_le_mul_of_nonneg_left hxq_le (Real.sqrt_nonneg _)).trans (ht_k hk')
  have hyq_k : k < 0 → Real.sqrt (-k) * dist y q ≤ 1 := fun hk' ↦
    (mul_le_mul_of_nonneg_left hyq_le (Real.sqrt_nonneg _)).trans (ht_k hk')
  exact ⟨angle_transfer_across_segment hk hL hδ0 hx_u hq_u (by linarith) herr_x hxq_k h_xuq,
    angle_transfer_across_segment hk hL hδ0 hy_u hq_u (by rw [dist_comm]; linarith) herr_y hyq_k
      h_yuq,
    angle_transfer_across_segment hk hL hδ0 hx_w hq_w (by linarith) herr_x hxq_k h_xwq,
    angle_transfer_across_segment hk hL hδ0 hy_w hq_w (by rw [dist_comm]; linarith) herr_y hyq_k
      h_ywq⟩

private lemma isStrainer_snoc_of_mid_bounds {X : Type*} [MetricSpace X] {k δ δ₁ : ℝ}
    {m : ℕ} {q x y : X} {a b : Fin m → X} (hδ₁ : 0 < δ₁)
    (hδ_45 : 45 * δ ≤ δ₁) (hq_str : IsStrainer k m (2 * δ) q a b)
    (hxne : x ≠ q) (hyne : y ≠ q) (h_opp_q : comparisonAngleK k q x y = Real.pi)
    (h_mid : ∀ i : Fin m,
      |comparisonAngleK k q (a i) x - Real.pi / 2| < 45 * δ ∧
      |comparisonAngleK k q (a i) y - Real.pi / 2| < 45 * δ ∧
      |comparisonAngleK k q (b i) x - Real.pi / 2| < 45 * δ ∧
      |comparisonAngleK k q (b i) y - Real.pi / 2| < 45 * δ) :
    IsStrainer k (m + 1) δ₁ q (Fin.snoc a x) (Fin.snoc b y) := by
  have hq_str' := isStrainer_iff.1 hq_str
  refine isStrainer_iff.2 ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last]; exact ⟨hxne, hyne⟩
    · simpa using hq_str'.1 i
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last, h_opp_q]; linarith
    · simp only [Fin.snoc_castSucc]; linarith [hq_str'.2.1 i]
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j _ ↦ ?_) j
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [comparisonAngleK_comm k q x (a j), comparisonAngleK_comm k q y (b j),
        comparisonAngleK_comm k q x (b j)]
      rcases h_mid j with ⟨hax, _, hbx, hby⟩
      exact ⟨hax.trans_le hδ_45, hby.trans_le hδ_45, hbx.trans_le hδ_45⟩
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j hij' ↦ ?_) j
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rcases h_mid i with ⟨hax, hay, _, hby⟩
        exact ⟨hax.trans_le hδ_45, hby.trans_le hδ_45, hay.trans_le hδ_45⟩
      · have hij_ne : i ≠ j := fun e ↦ hij' (by rw [e])
        simp only [Fin.snoc_castSucc]
        have hqij := hq_str'.2.2 i j hij_ne
        exact ⟨by linarith [hqij.1], by linarith [hqij.2.1], by linarith [hqij.2.2]⟩

private lemma eq_of_not_hasStrainer_one {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    {k δ₁ : ℝ} (hk : k ≤ 0) (hδ₁ : 0 < δ₁) (hno : ∀ q : X, ¬ HasStrainer k 1 δ₁ q) (x y : X) :
    x = y := by
  by_contra hxy
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  set q := γ (1 / 2)
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hxq : dist x q = dist x y / 2 := by rw [hγ.dist_source_apply h12]; ring
  have hyq : dist q y = dist x y / 2 := by rw [hγ.dist_apply_target h12]; ring
  have hxy_pos : 0 < dist x y := dist_pos.2 hxy
  have hxne : x ≠ q := fun e ↦ hxy_pos.ne' (by linarith [show dist x q = 0 by rw [e, dist_self]])
  have hyne : y ≠ q := fun e ↦ hxy_pos.ne' (by linarith [show dist q y = 0 by rw [e, dist_self]])
  have h_opp_q : comparisonAngleK k q x y = Real.pi := by
    rw [comparisonAngleK_eq_pi_iff_of_nonpos hk hxne hyne, hxq, hyq]; ring
  refine hno q (hasStrainer_iff.2 ⟨fun _ ↦ x, fun _ ↦ y,
    isStrainer_iff.2 ⟨fun _ ↦ ⟨hxne, hyne⟩, fun _ ↦ ?_, fun i j hij ↦ ?_⟩⟩)
  · rw [h_opp_q]; linarith
  · exact absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl) hij

/-- **Local-compactness-free midpoint anti-Lipschitz dichotomy**: if $(X, d)$ is a geodesic
$\mathrm{CBB}(k)$ space ($k \le 0$), $(a, b)$ is an $(m, \delta)$-strainer at $p$ with
$\delta \le \min(\delta_1 / 100, 1 / 100)$, and no point of $X$ admits an
$(m + 1, \delta_1)$-strainer, then `Metric.strainerMap a` is anti-Lipschitz on a sufficiently small
ball $B(p, \rho)$. -/
theorem exists_antilipschitz_strainerMap_of_not_hasStrainer_succ_of_isCBB {X : Type*}
    [MetricSpace X] [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (hcbb : IsCBB k X) {m : ℕ}
    {δ₁ δ : ℝ} (hδ₁ : 0 < δ₁) (hδ0 : 0 < δ) (hδ_bound : δ ≤ min (δ₁ / 100) (1 / 100)) {p : X}
    {a b : Fin m → X} (hstr : IsStrainer k m δ p a b)
    (hno : ∀ q : X, ¬ HasStrainer k (m + 1) δ₁ q) :
    ∃ ρ > 0, ∃ c : ℝ≥0, 0 < c ∧
      ∀ x ∈ ball p ρ, ∀ y ∈ ball p ρ,
        (c : ℝ≥0∞) * edist x y ≤ edist (strainerMap a x) (strainerMap a y) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ y _ ↦ ?_⟩
    rw [eq_of_not_hasStrainer_one hk hδ₁ hno x y]; simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨ρ₀, hρ₀, hball⟩ := hstr.exists_ball_isStrainer hk (by linarith : δ < 2 * δ)
  have hmin_pos := strainer_min_dist_pos hm_pos hstr
  set D := min (Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ dist p (a i))
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ dist p (b i))
  set L := D / 2
  have hL : 0 < L := half_pos hmin_pos
  set C := lawOfCosErrorConst k L
  have hC : 0 < C := lawOfCosErrorConst_pos hL
  set ρ := min (ρ₀ / 4) (min (D / 8) (min (δ / (4 * C))
    (if hk' : k < 0 then 1 / (4 * Real.sqrt (-k)) else 1)))
  have hρ : 0 < ρ := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) ?_))
    split_ifs with hk'
    · exact div_pos one_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (neg_pos.2 hk')))
    · exact one_pos
  let c : ℝ≥0 := ⟨δ, hδ0.le⟩
  refine ⟨ρ, hρ, c, hδ0, fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  have hxy_pos : 0 < dist x y := dist_pos.2 hxy
  have hxy_2ρ : dist x y < 2 * ρ := by
    have h1 := mem_ball.1 hx; have h2 := mem_ball.1 hy
    linarith [dist_triangle x p y, dist_comm p y]
  suffices hge : δ * dist x y ≤ dist (strainerMap a x) (strainerMap a y) by
    rw [edist_dist, edist_dist, show (c : ℝ≥0∞) = ENNReal.ofReal δ from
      (ENNReal.ofReal_eq_coe_nnreal hδ0.le).symm, ← ENNReal.ofReal_mul hδ0.le]
    exact ENNReal.ofReal_le_ofReal hge
  by_contra! hlt
  have hcoord (i : Fin m) : |dist x (a i) - dist y (a i)| ≤ δ * dist x y := by
    have hsq : |dist x (a i) - dist y (a i)| ^ 2 ≤
        dist (strainerMap a x) (strainerMap a y) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have h1 : |dist x (a i) - dist y (a i)| ^ 2 =
          dist (strainerMap a x i) (strainerMap a y i) ^ 2 := by
        rw [strainerMap_apply, strainerMap_apply, Real.dist_eq, sq_abs]
      rw [h1]
      exact Finset.single_le_sum (f := fun j ↦ dist (strainerMap a x j) (strainerMap a y j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq dist_nonneg] at hrt
    exact hrt.trans hlt.le
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  set q := γ (1 / 2)
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hxq : dist x q = dist x y / 2 := by rw [hγ.dist_source_apply h12]; ring
  have hyq : dist q y = dist x y / 2 := by rw [hγ.dist_apply_target h12]; ring
  have h_in_2ρ (z : X) (hz : dist p z < 2 * ρ) :
      z ∈ ball p ρ₀ ∧ ∀ i : Fin m, L ≤ dist z (a i) ∧ L ≤ dist z (b i) := by
    have hleρ : ρ ≤ ρ₀ / 4 := min_le_left _ _
    have hleD : ρ ≤ D / 8 := (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨mem_ball.2 (by rw [dist_comm]; linarith), fun i ↦ ?_⟩
    have hDa : D ≤ dist p (a i) := (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hDb : D ≤ dist p (b i) := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    exact ⟨by dsimp only [L]; linarith [dist_triangle p z (a i)],
      by dsimp only [L]; linarith [dist_triangle p z (b i)]⟩
  have hq_dist_p : dist p q < 2 * ρ := by
    have hx_p : dist p x < ρ := by simpa [dist_comm] using mem_ball.1 hx
    linarith [dist_triangle p x q]
  obtain ⟨hx_ρ₀, hx_L⟩ :=
    h_in_2ρ x (by simpa [dist_comm] using (mem_ball.1 hx).trans_le (by linarith))
  obtain ⟨hy_ρ₀, hy_L⟩ :=
    h_in_2ρ y (by simpa [dist_comm] using (mem_ball.1 hy).trans_le (by linarith))
  obtain ⟨hq_ρ₀, hq_L⟩ := h_in_2ρ q hq_dist_p
  have hx_str := isStrainer_iff.1 (hball x hx_ρ₀)
  have hy_str := isStrainer_iff.1 (hball y hy_ρ₀)
  have hq_str := hball q hq_ρ₀
  have herr : C * dist x y ≤ δ := by
    have hρC : ρ ≤ δ / (4 * C) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C * dist x y ≤ C * (2 * ρ) := mul_le_mul_of_nonneg_left hxy_2ρ.le hC.le
      _ ≤ C * (2 * (δ / (4 * C))) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = δ / 2 := by field_simp [hC.ne']; ring
      _ ≤ δ := by linarith
  have htk : k < 0 → Real.sqrt (-k) * dist x y ≤ 1 := fun hk' ↦ by
    have hr := Real.sqrt_pos.2 (neg_pos.2 hk')
    have hρk : ρ ≤ 1 / (4 * Real.sqrt (-k)) := by
      have h1 : ρ ≤ if hk'' : k < 0 then 1 / (4 * Real.sqrt (-k)) else 1 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      simpa [hk'] using h1
    calc Real.sqrt (-k) * dist x y ≤ Real.sqrt (-k) * (2 * ρ) :=
          mul_le_mul_of_nonneg_left hxy_2ρ.le hr.le
      _ ≤ Real.sqrt (-k) * (2 * (1 / (4 * Real.sqrt (-k)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = 1 / 2 := by field_simp [hr.ne']; ring
      _ ≤ 1 := by norm_num
  have hδ_100 : δ ≤ 1 / 100 := hδ_bound.trans (min_le_right _ _)
  have hδ_100_1 : δ ≤ δ₁ / 100 := hδ_bound.trans (min_le_left _ _)
  have hxne : x ≠ q := fun e ↦ hxy_pos.ne' (by linarith [show dist x q = 0 by rw [e, dist_self]])
  have hyne : y ≠ q := fun e ↦ hxy_pos.ne' (by linarith [show dist q y = 0 by rw [e, dist_self]])
  have h_opp_q : comparisonAngleK k q x y = Real.pi := by
    rw [comparisonAngleK_eq_pi_iff_of_nonpos hk hxne hyne, hxq, hyq]; ring
  exact hno q (hasStrainer_iff.2 ⟨Fin.snoc a x, Fin.snoc b y, isStrainer_snoc_of_mid_bounds hδ₁
    (by linarith) hq_str hxne hyne h_opp_q fun i ↦
      abs_sub_pi_div_two_of_mid_bounds hk hL hcbb γ hγ hxy_pos (hx_L i).1 (hy_L i).1 (hq_L i).1
        (hx_L i).2 (hy_L i).2 (hq_L i).2 hδ0 hδ_100 (hx_str.2.1 i) (hy_str.2.1 i) (hcoord i)
        herr htk⟩)

/-- Finite $m$-dimensional Hausdorff measure of small balls around an $(m, \delta)$-strainer
when no point of the geodesic $\mathrm{CBB}(k)$ space admits an $(m + 1, \delta_1)$-strainer
($k \le 0$). -/
theorem exists_hausdorffMeasure_ball_lt_top_of_not_hasStrainer_succ_of_isCBB {X : Type*}
    [MetricSpace X] [TauCeti.IsGeodesicSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℝ}
    (hk : k ≤ 0) (hcbb : IsCBB k X) {m : ℕ} {δ₁ δ : ℝ} (hδ₁ : 0 < δ₁) (hδ0 : 0 < δ)
    (hδ_bound : δ ≤ min (δ₁ / 100) (1 / 100)) {p : X} {a b : Fin m → X}
    (hstr : IsStrainer k m δ p a b) (hno : ∀ q : X, ¬ HasStrainer k (m + 1) δ₁ q) :
    ∃ ρ > 0,
      MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p ρ) < ⊤ := by
  obtain ⟨ρ, hρ, c, hc, hanti⟩ :=
    exists_antilipschitz_strainerMap_of_not_hasStrainer_succ_of_isCBB hk hcbb hδ₁ hδ0 hδ_bound hstr
      hno
  refine ⟨ρ, hρ, ?_⟩
  have hlip := lipschitzWith_strainerMap a
  set R : ℝ := Real.sqrt m * ρ + 1
  have himg : strainerMap a '' ball p ρ ⊆ ball (strainerMap a p) R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball] at hx ⊢
    have hd := hlip.dist_le_mul x p
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hd
    have hmul : Real.sqrt m * dist x p ≤ Real.sqrt m * ρ :=
      mul_le_mul_of_nonneg_left hx.le (Real.sqrt_nonneg _)
    linarith
  have hanti' : AntilipschitzWith c⁻¹ (fun x : ball p ρ ↦ strainerMap a x.1) := by
    refine fun x y ↦ ?_
    have hxy := hanti x.1 x.2 y.1 y.2
    rw [ENNReal.coe_inv hc.ne']
    have hle := mul_le_mul_of_nonneg_left hxy (zero_le : 0 ≤ (c : ℝ≥0∞)⁻¹)
    have hcancel : (c : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_inv hc.ne', ← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one]
    rwa [← mul_assoc, hcancel, one_mul] at hle
  have hpre := hanti'.le_hausdorffMeasure_image (Nat.cast_nonneg m) (univ : Set (ball p ρ))
  have hval : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p ρ) ≤
      ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (m : ℝ) *
        MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball (strainerMap a p) R) := by
    have hiso : Isometry (Subtype.val : ball p ρ → X) := isometry_subtype_coe
    have himg_eq : MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p ρ) =
        MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (univ : Set (ball p ρ)) := by
      rw [← hiso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m)), Subtype.coe_image_univ]
    have h_img_sub :
        (fun x : ball p ρ ↦ strainerMap a x.1) '' univ ⊆ ball (strainerMap a p) R := by
      rintro y ⟨⟨x, hx⟩, _, rfl⟩
      exact himg ⟨x, hx, rfl⟩
    calc MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p ρ)
        = MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (univ : Set (ball p ρ)) := himg_eq
      _ ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (m : ℝ) *
            MeasureTheory.Measure.hausdorffMeasure (m : ℝ)
              ((fun x : ball p ρ ↦ strainerMap a x.1) '' univ) := hpre
      _ ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (m : ℝ) *
            MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball (strainerMap a p) R) :=
          mul_le_mul_of_nonneg_left (MeasureTheory.measure_mono h_img_sub) zero_le
  exact hval.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg m)
    ENNReal.coe_ne_top) (hausdorffMeasure_ball_eucl_lt_top m (strainerMap a p) R))

end StrainerNoCompact

/-! ### Part 2: Properness and Local Compactness in Finite Dimension -/

section ProperAndAlexandrov

/-- In a nonempty complete geodesic $\mathrm{CBB}(k)$ space ($k \le 0$) admitting no
$(n + 1, \delta_1)$-strainer, every ball has positive finite $m$-dimensional Hausdorff measure for
some $m \le n$. -/
theorem hasPosFiniteBallHausdorffMeasure_le_of_not_hasStrainer {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsGeodesicSpace X] [Nonempty X] {k : ℝ} (hk : k ≤ 0)
    (hcbb : IsCBB k X) {n : ℕ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hno : ∀ q : X, ¬ HasStrainer k (n + 1) δ₁ q) :
    ∃ m ≤ n, HasPosFiniteBallHausdorffMeasure m X := by
  classical
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let P : ℕ → Prop := fun m ↦ ∀ δ : ℝ, 0 < δ → ∃ p : X, HasStrainer k m δ p
  have hP0 : P 0 := fun δ _ ↦ ⟨Classical.arbitrary X, hasStrainer_zero k δ _⟩
  have hno_succ : ¬ P (n + 1) := fun h ↦ by
    obtain ⟨p, hp⟩ := h δ₁ hδ₁
    exact hno p hp
  have hex : ∃ m ≤ n, P m ∧ ¬ P (m + 1) := by
    by_contra! h_all
    have hP_le : ∀ m ≤ n + 1, P m := by
      intro m hm
      induction m with
      | zero => exact hP0
      | succ m ih => exact h_all m (by omega) (ih (by omega))
    exact hno_succ (hP_le (n + 1) le_rfl)
  obtain ⟨m, hm_le, hmP, hm_not⟩ := hex
  obtain ⟨δ₂, hδ₂, hno₂⟩ : ∃ δ₂ > 0, ∀ q : X, ¬ HasStrainer k (m + 1) δ₂ q := by
    simpa [P] using hm_not
  set δ : ℝ := min (1 / (16 * ((m : ℝ) + 1))) (min (δ₂ / 100) (1 / 100))
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδm : δ < 1 / (8 * ((m : ℝ) + 1)) :=
    (min_le_left _ _).trans_lt (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hδ_bound : δ ≤ min (δ₂ / 100) (1 / 100) := min_le_right _ _
  obtain ⟨p, hstr_ex⟩ := hmP δ hδ0
  obtain ⟨a, b, hstr⟩ := hasStrainer_iff.1 hstr_ex
  obtain ⟨ρ₂, hρ₂, hfin⟩ :=
    exists_hausdorffMeasure_ball_lt_top_of_not_hasStrainer_succ_of_isCBB hk hcbb hδ₂ hδ0
      hδ_bound hstr hno₂
  obtain ⟨ρ, hρ, hρ_le, hpos⟩ :=
    exists_pos_hausdorffMeasure_ball_of_isStrainer_of_isCBB hk hcbb hδm hstr hρ₂
  refine ⟨m, hm_le, hasPosFiniteBallHausdorffMeasure_of_exists_ball_of_isCBB hk hcbb hρ hpos ?_⟩
  exact (MeasureTheory.measure_mono (ball_subset_ball hρ_le)).trans_lt hfin

private lemma totallyBounded_closedBall_of_hasPosFinite {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (hcbb : IsCBB k X) {m : ℕ}
    (hμ : HasPosFiniteBallHausdorffMeasure m X) (p : X) (R : ℝ) :
    TotallyBounded (closedBall p R) := by
  classical
  rcases le_or_gt R 0 with hR | hR
  · rcases eq_or_lt_of_le hR with rfl | hR_neg
    · refine Set.Subsingleton.totallyBounded fun x hx y hy ↦ ?_
      rw [mem_closedBall] at hx hy
      rw [dist_eq_zero.1 (le_antisymm hx dist_nonneg),
        dist_eq_zero.1 (le_antisymm hy dist_nonneg)]
    · rw [closedBall_eq_empty.2 hR_neg]
      exact totallyBounded_empty
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set s := min ε (2 * R)
  have hs : 0 < s := lt_min hε (by linarith)
  have hsR : s ≤ 2 * R := min_le_right _ _
  have hsε : s ≤ ε := min_le_left _ _
  set M := ⌊((6 * R / s) / cbbRadialFactor k (3 * R)) ^ m⌋₊
  let P : ℕ → Prop := fun j ↦ ∃ S : Finset X, (S : Set X) ⊆ closedBall p R ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dist x y) ∧ S.card = j
  let K : Finset ℕ := (Finset.range (M + 1)).filter P
  have hK_ne : K.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos M), ⟨∅, by simp, by simp, rfl⟩⟩⟩
  set j₀ := K.max' hK_ne
  have hj₀_mem := Finset.max'_mem K hK_ne
  obtain ⟨S, hS_sub, hS_sep, hS_card⟩ := (Finset.mem_filter.mp hj₀_mem).2
  refine ⟨(S : Set X), S.finite_toSet, fun z hz ↦ ?_⟩
  by_contra hnot
  have hfar : ∀ y ∈ S, s ≤ dist z y := fun y hy ↦ by
    by_contra hlt
    exact hnot (mem_iUnion₂.mpr ⟨y, hy, mem_ball.mpr ((not_le.mp hlt).trans_le hsε)⟩)
  have hz_notMem : z ∉ S := fun hzS ↦ by linarith [hfar z hzS, dist_self z]
  let S' : Finset X := insert z S
  have hS'_sub : (S' : Set X) ⊆ closedBall p R := by
    rw [Finset.coe_insert]; exact Set.insert_subset hz hS_sub
  have hS'_sep : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → s ≤ dist x y := by
    intro x hx y hy hxy; simp only [S', Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hfar y hy
    · rw [dist_comm]; exact hfar x hx
    · exact hS_sep x hx y hy hxy
  have hS'_card : S'.card = j₀ + 1 := by rw [Finset.card_insert_of_notMem hz_notMem, hS_card]
  have hcard_le : S'.card ≤ M := card_le_of_subset_closedBall_of_isCBB hk hcbb hμ p hs hsR
    hS'_sub hS'_sep
  have hj₁_mem : j₀ + 1 ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hS'_card ▸ hcard_le)),
      ⟨S', hS'_sub, hS'_sep, hS'_card⟩⟩
  exact Nat.lt_irrefl j₀ ((Nat.lt_succ_self j₀).trans_le (Finset.le_max' K (j₀ + 1) hj₁_mem))

private lemma properSpace_of_isCBB_nonpos_of_no_strainer {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0) (hcbb : IsCBB k X)
    {n : ℕ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hno : ∀ q : X, ¬ HasStrainer k (n + 1) δ₁ q) :
    ProperSpace X := by
  by_cases hne : Nonempty X
  · obtain ⟨m, -, hμ⟩ := hasPosFiniteBallHausdorffMeasure_le_of_not_hasStrainer hk hcbb hδ₁ hno
    exact ⟨fun p R ↦ isCompact_iff_totallyBounded_isComplete.2
      ⟨totallyBounded_closedBall_of_hasPosFinite hk hcbb hμ p R, isClosed_closedBall.isComplete⟩⟩
  · have : IsEmpty X := not_nonempty_iff.1 hne
    exact ⟨fun p R ↦ IsEmpty.elim this p⟩

private lemma dimH_lt_cast_floor_add_one {X : Type*} [EMetricSpace X]
    (hdim : dimH (Set.univ : Set X) < ⊤) :
    dimH (Set.univ : Set X) < ((Nat.floor (dimH (Set.univ : Set X)).toReal + 1 : ℕ) : ℝ≥0∞) := by
  have hne : dimH (Set.univ : Set X) ≠ ⊤ := hdim.ne
  have hlt_real : (dimH (Set.univ : Set X)).toReal <
      ((Nat.floor (dimH (Set.univ : Set X)).toReal + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  calc dimH (Set.univ : Set X)
      = ENNReal.ofReal (dimH (Set.univ : Set X)).toReal := (ENNReal.ofReal_toReal hne).symm
    _ < ENNReal.ofReal (((Nat.floor (dimH (Set.univ : Set X)).toReal + 1 : ℕ) : ℝ)) :=
        ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 hlt_real
    _ = ((Nat.floor (dimH (Set.univ : Set X)).toReal + 1 : ℕ) : ℝ≥0∞) :=
        ENNReal.ofReal_natCast _

/-- **Burago–Burago–Ivanov finite-dimensional properness**: every complete geodesic metric space
with Alexandrov curvature bounded below by $k \in \mathbb{R}$ and finite Hausdorff dimension
$\dim_{\mathrm{H}}(X) < \infty$ is proper (every closed ball is compact). -/
theorem properSpace_of_isCBB_of_dimH_lt_top {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hcbb : IsCBB k X) (hdim : dimH (Set.univ : Set X) < ⊤) :
    ProperSpace X := by
  have hcbb' : IsCBB (min k 0) X := hcbb.mono (min_le_left k 0)
  set n := Nat.floor (dimH (Set.univ : Set X)).toReal
  have hn_lt : dimH (Set.univ : Set X) < ((n + 1 : ℕ) : ℝ≥0∞) := dimH_lt_cast_floor_add_one hdim
  set δ₁ : ℝ := 1 / (16 * (((n + 1 : ℕ) : ℝ) + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁_lt : δ₁ < 1 / (8 * (((n + 1 : ℕ) : ℝ) + 1)) := by
    dsimp only [δ₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine properSpace_of_isCBB_nonpos_of_no_strainer (n := n) (min_le_right k 0) hcbb' hδ₁
    fun q hq ↦ ?_
  have hle := le_dimH_of_hasStrainer_of_isCBB (min_le_right k 0) hcbb' hδ₁_lt hq
  exact hn_lt.not_ge hle

/-- Every complete geodesic $\mathrm{CBB}(k)$ space with finite Hausdorff dimension is locally
compact. -/
theorem locallyCompactSpace_of_isCBB_of_dimH_lt_top {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hcbb : IsCBB k X) (hdim : dimH (Set.univ : Set X) < ⊤) :
    LocallyCompactSpace X :=
  have := properSpace_of_isCBB_of_dimH_lt_top hcbb hdim
  inferInstance

/-- Every complete geodesic $\mathrm{CBB}(k)$ space with finite Hausdorff dimension is separable. -/
theorem separableSpace_of_isCBB_of_dimH_lt_top {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hcbb : IsCBB k X) (hdim : dimH (Set.univ : Set X) < ⊤) :
    TopologicalSpace.SeparableSpace X :=
  have := properSpace_of_isCBB_of_dimH_lt_top hcbb hdim
  inferInstance

/-- Every complete geodesic $\mathrm{CBB}(k)$ space with finite Hausdorff dimension is
second-countable. -/
theorem secondCountableTopology_of_isCBB_of_dimH_lt_top {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsGeodesicSpace X] {k : ℝ} (hcbb : IsCBB k X)
    (hdim : dimH (Set.univ : Set X) < ⊤) :
    SecondCountableTopology X :=
  have := properSpace_of_isCBB_of_dimH_lt_top hcbb hdim
  inferInstance

/-- Every complete geodesic $\mathrm{CBB}(k)$ space with finite Hausdorff dimension is a
$d$-dimensional Alexandrov space of curvature bounded below by $k$ for a unique integer
$d \in \mathbb{N}$ with $\dim_{\mathrm{H}}(X) = d$. -/
theorem isAlexandrovSpaceOfDim_of_isCBB_of_dimH_lt_top {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hcbb : IsCBB k X) (hdim : dimH (Set.univ : Set X) < ⊤) :
    ∃ d : ℕ, IsAlexandrovSpaceOfDim k d X := by
  have _ : ProperSpace X := properSpace_of_isCBB_of_dimH_lt_top hcbb hdim
  have halex : IsAlexandrovSpace k X :=
    isAlexandrovSpace_iff.2 ⟨inferInstance, inferInstance, inferInstance, hcbb⟩
  by_cases hne : Nonempty X
  · have hcbb' : IsCBB (min k 0) X := hcbb.mono (min_le_left k 0)
    set n := Nat.floor (dimH (Set.univ : Set X)).toReal
    have hn_lt : dimH (Set.univ : Set X) < ((n + 1 : ℕ) : ℝ≥0∞) := dimH_lt_cast_floor_add_one hdim
    set δ₁ : ℝ := 1 / (16 * (((n + 1 : ℕ) : ℝ) + 1))
    have hδ₁ : 0 < δ₁ := by positivity
    have hδ₁_lt : δ₁ < 1 / (8 * (((n + 1 : ℕ) : ℝ) + 1)) := by
      dsimp only [δ₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hno : ∀ q : X, ¬ HasStrainer (min k 0) (n + 1) δ₁ q := fun q hq ↦
      hn_lt.not_ge (le_dimH_of_hasStrainer_of_isCBB (min_le_right k 0) hcbb' hδ₁_lt hq)
    obtain ⟨m, -, hμ⟩ := hasPosFiniteBallHausdorffMeasure_le_of_not_hasStrainer (min_le_right k 0)
      hcbb' hδ₁ hno
    exact ⟨m, isAlexandrovSpaceOfDim_iff.2 ⟨halex, hμ.dimH_univ_eq⟩⟩
  · have : IsEmpty X := not_nonempty_iff.1 hne
    refine ⟨0, isAlexandrovSpaceOfDim_iff.2 ⟨halex, ?_⟩⟩
    rw [Set.univ_eq_empty_iff.2 this, dimH_empty, Nat.cast_zero]

end ProperAndAlexandrov

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `EuclideanSpace ℝ (Fin n)` is proper as a finite-dimensional complete
geodesic $\mathrm{CBB}(0)$ space via `Metric.properSpace_of_isCBB_of_dimH_lt_top`. -/
theorem properSpace_euclideanSpace_of_isCBB (n : ℕ) :
    ∃ d : ℕ, IsAlexandrovSpaceOfDim 0 d (EuclideanSpace ℝ (Fin n)) ∧ d = n := by
  have hcbb : IsCBB 0 (EuclideanSpace ℝ (Fin n)) := isCBB_euclideanSpace_of_nonpos le_rfl n
  have hdim_eq : dimH (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = (n : ℝ≥0∞) :=
    (isAlexandrovSpaceOfDim_iff.1 (isAlexandrovSpaceOfDim_euclideanSpace_of_nonpos le_rfl n)).2
  have hdim_lt : dimH (Set.univ : Set (EuclideanSpace ℝ (Fin n))) < ⊤ := by
    rw [hdim_eq]; exact ENNReal.natCast_lt_top n
  obtain ⟨d, halex⟩ := isAlexandrovSpaceOfDim_of_isCBB_of_dimH_lt_top hcbb hdim_lt
  refine ⟨d, halex, ?_⟩
  have hd := (isAlexandrovSpaceOfDim_iff.1 halex).2
  rw [hdim_eq] at hd
  exact Nat.cast_injective hd.symm

end Witnesses

end Metric

end
