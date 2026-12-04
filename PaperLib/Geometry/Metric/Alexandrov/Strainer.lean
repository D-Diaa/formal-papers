module

public import PaperLib.Geometry.Metric.Alexandrov.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Burago–Gromov–Perelman Strainers and Regular Balls in Alexandrov Spaces

Burago–Gromov–Perelman $(m, \delta)$-strainers (`Metric.IsStrainer`, `Metric.HasStrainer`), the
associated $\sqrt{m}$-Lipschitz strainer coordinate map (`Metric.strainerMap`), open-ball
surjectivity via an $\ell^1$-variational penalty argument, the midpoint anti-Lipschitz dichotomy
in the absence of $(m + 1)$-strainers, and existence of a regular ball of positive finite
$m$-dimensional Hausdorff measure ($m \le n$) in every nonempty $n$-dimensional Alexandrov space
of nonpositive curvature bound.

## Main declarations

- `Metric.IsStrainer`, `Metric.HasStrainer`, `Metric.IsStrainer.mono`, `Metric.HasStrainer.mono`,
  `Metric.isStrainer_zero`, `Metric.hasStrainer_zero`, `Metric.IsStrainer.eventually_nhds`,
  `Metric.IsStrainer.exists_ball_isStrainer`.
- `Metric.strainerMap`, `Metric.strainerMap_def`, `Metric.strainerMap_apply`,
  `Metric.lipschitzWith_strainerMap`.
- `Metric.exists_ball_subset_image_strainerMap`,
  `Metric.exists_pos_hausdorffMeasure_ball_of_isStrainer`, `Metric.le_dimH_of_hasStrainer`,
  `Metric.not_hasStrainer_succ_of_isAlexandrovSpaceOfDim`.
- `Metric.exists_antilipschitz_strainerMap_of_not_hasStrainer_succ`,
  `Metric.exists_hausdorffMeasure_ball_lt_top_of_not_hasStrainer_succ`.
- `Metric.exists_ball_pos_finite_hausdorffMeasure_of_isAlexandrovSpaceOfDim`.
- `Metric.isStrainer_euclideanSpace_zero`, `Metric.hasStrainer_euclideanSpace_zero`,
  `Metric.not_isStrainer_real_same`, `Metric.not_hasStrainer_euclideanSpace_succ`.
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
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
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

/-- Unified first-order law-of-cosines estimate for all $k \le 0$. -/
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
      rw [heq, abs_of_nonneg (mul_nonneg (div_nonneg (Real.cosh_pos A).le hshA.le) hch_diff_nonneg)]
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

/-- Transfer of comparison cosines across a short segment $[x, y]$ for $k \le 0$. -/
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

end AnalyticHelpers

/-! ### Private Hausdorff Measure Bounds on `EuclideanSpace ℝ (Fin m)` -/

section EuclideanHausdorff

private lemma lipschitzWith_ofLp_euclideanSpace (m : ℕ) :
    LipschitzWith 1 (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [EuclideanSpace.dist_eq]
  have hle : dist (u.ofLp i) (v.ofLp i) ^ 2 ≤ ∑ j : Fin m, dist (u.ofLp j) (v.ofLp j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (u.ofLp j) (v.ofLp j))) (Finset.mem_univ i)
  simpa [Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt hle

private lemma lipschitzWith_toLp_euclideanSpace (m : ℕ) :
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

private lemma hausdorffMeasure_ball_euclideanSpace_pos (m : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    0 < MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball y r) := by
  set r' := r / (Real.sqrt m + 1)
  have hr' : 0 < r' := div_pos hr (by positivity)
  have hsub : ball (WithLp.ofLp y) r' ⊆ WithLp.ofLp '' ball y r := by
    intro u hu
    refine ⟨WithLp.toLp 2 u, ?_, rfl⟩
    rw [mem_ball] at hu ⊢
    have hlip := (lipschitzWith_toLp_euclideanSpace m).dist_le_mul u (WithLp.ofLp y)
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hlip
    have hlt : Real.sqrt m * dist u (WithLp.ofLp y) < r := by
      have h1 : Real.sqrt m * r' < r := by
        rw [show Real.sqrt m * r' = (Real.sqrt m / (Real.sqrt m + 1)) * r by
          dsimp only [r']; ring]
        have hlt1 : Real.sqrt m / (Real.sqrt m + 1) < 1 :=
          (div_lt_one (by positivity)).2 (by linarith)
        nlinarith
      nlinarith [Real.sqrt_nonneg m]
    exact hlip.trans_lt hlt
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
          (lipschitzWith_ofLp_euclideanSpace m).hausdorffMeasure_image_le
            (Nat.cast_nonneg m) (ball y r)
      _ = MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball y r) := by simp
  exact hpi.trans_le hmono

private lemma hausdorffMeasure_ball_euclideanSpace_lt_top (m : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball y r) < ⊤ := by
  have hsub : ball y r ⊆ WithLp.toLp 2 '' ball (WithLp.ofLp y) r := by
    intro u hu
    refine ⟨WithLp.ofLp u, ?_, rfl⟩
    rw [mem_ball] at hu ⊢
    have hlip := (lipschitzWith_ofLp_euclideanSpace m).dist_le_mul u y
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
        (lipschitzWith_toLp_euclideanSpace m).hausdorffMeasure_image_le (Nat.cast_nonneg m) _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg m)
        ENNReal.coe_ne_top) hpi

end EuclideanHausdorff

/-! ### Burago–Gromov–Perelman $(m, \delta)$-Strainers and Coordinate Maps -/

section StrainerDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A Burago–Gromov–Perelman *$(m, \delta)$-strainer* at $p \in X$ for curvature threshold $k$:
points $a_i, b_i \ne p$ ($i \in \mathrm{Fin}\, m$) with opposite comparison angles
$\tilde{\angle}_k(a_i p b_i) > \pi - \delta$ and all cross-index comparison angles within
$\delta$ of $\pi / 2$. -/
def IsStrainer (k : ℝ) (m : ℕ) (δ : ℝ) (p : X) (a b : Fin m → X) : Prop :=
  (∀ i, a i ≠ p ∧ b i ≠ p) ∧
  (∀ i, Real.pi - δ < comparisonAngleK k p (a i) (b i)) ∧
  (∀ i j, i ≠ j →
    |comparisonAngleK k p (a i) (a j) - Real.pi / 2| < δ ∧
    |comparisonAngleK k p (b i) (b j) - Real.pi / 2| < δ ∧
    |comparisonAngleK k p (a i) (b j) - Real.pi / 2| < δ)

@[simp, grind =] lemma isStrainer_iff {k : ℝ} {m : ℕ} {δ : ℝ} {p : X} {a b : Fin m → X} :
    IsStrainer k m δ p a b ↔
      (∀ i, a i ≠ p ∧ b i ≠ p) ∧
      (∀ i, Real.pi - δ < comparisonAngleK k p (a i) (b i)) ∧
      (∀ i j, i ≠ j →
        |comparisonAngleK k p (a i) (a j) - Real.pi / 2| < δ ∧
        |comparisonAngleK k p (b i) (b j) - Real.pi / 2| < δ ∧
        |comparisonAngleK k p (a i) (b j) - Real.pi / 2| < δ) := by rfl

/-- Existence of a Burago–Gromov–Perelman $(m, \delta)$-strainer at $p \in X$ for curvature $k$. -/
def HasStrainer (k : ℝ) (m : ℕ) (δ : ℝ) (p : X) : Prop :=
  ∃ a b : Fin m → X, IsStrainer k m δ p a b

@[simp, grind =] lemma hasStrainer_iff {k : ℝ} {m : ℕ} {δ : ℝ} {p : X} :
    HasStrainer k m δ p ↔ ∃ a b : Fin m → X, IsStrainer k m δ p a b := by rfl

lemma IsStrainer.mono {k : ℝ} {m : ℕ} {δ₁ δ₂ : ℝ} {p : X} {a b : Fin m → X}
    (h : IsStrainer k m δ₁ p a b) (hδ : δ₁ ≤ δ₂) : IsStrainer k m δ₂ p a b :=
  ⟨h.1, fun i ↦ by linarith [h.2.1 i], fun i j hij ↦
    ⟨(h.2.2 i j hij).1.trans_le hδ, (h.2.2 i j hij).2.1.trans_le hδ,
      (h.2.2 i j hij).2.2.trans_le hδ⟩⟩

lemma HasStrainer.mono {k : ℝ} {m : ℕ} {δ₁ δ₂ : ℝ} {p : X}
    (h : HasStrainer k m δ₁ p) (hδ : δ₁ ≤ δ₂) : HasStrainer k m δ₂ p :=
  let ⟨a, b, hab⟩ := h; ⟨a, b, hab.mono hδ⟩

lemma isStrainer_zero (k δ : ℝ) (p : X) (a b : Fin 0 → X) : IsStrainer k 0 δ p a b :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

lemma hasStrainer_zero (k δ : ℝ) (p : X) : HasStrainer k 0 δ p :=
  ⟨Fin.elim0, Fin.elim0, isStrainer_zero k δ p _ _⟩

/-- The strainer coordinate map $x \mapsto (d(x, a_0), \dots, d(x, a_{m-1})) \in \mathbb{R}^m$. -/
noncomputable def strainerMap {m : ℕ} (a : Fin m → X) (x : X) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ dist x (a i))

lemma strainerMap_def {m : ℕ} (a : Fin m → X) (x : X) :
    strainerMap a x = WithLp.toLp 2 (fun i ↦ dist x (a i)) := by rfl

@[simp, grind =] lemma strainerMap_apply {m : ℕ} (a : Fin m → X) (x : X) (i : Fin m) :
    strainerMap a x i = dist x (a i) := by rfl

/-- The strainer coordinate map `Metric.strainerMap a` is $\sqrt{m}$-Lipschitz. -/
theorem lipschitzWith_strainerMap {m : ℕ} (a : Fin m → X) :
    LipschitzWith (Real.sqrt m).toNNReal (strainerMap a) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin m, dist (strainerMap a x i) (strainerMap a y i) ^ 2 ≤
      (m : ℝ) * dist x y ^ 2 := by
    calc ∑ i : Fin m, dist (strainerMap a x i) (strainerMap a y i) ^ 2
        ≤ ∑ _i : Fin m, dist x y ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [strainerMap_apply, strainerMap_apply, Real.dist_eq]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le x y (a i)) 2
      _ = (m : ℝ) * dist x y ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin m, dist (strainerMap a x i) (strainerMap a y i) ^ 2)
      ≤ Real.sqrt ((m : ℝ) * dist x y ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt m * dist x y := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq dist_nonneg]

end StrainerDefs

section StrainerOpenness

variable {X : Type*} [MetricSpace X]

/-- Openness of the $(m, \delta)$-strainer condition in the basepoint for $k \le 0$. -/
theorem IsStrainer.eventually_nhds {k : ℝ} (hk : k ≤ 0) {m : ℕ} {δ δ' : ℝ} {p : X}
    {a b : Fin m → X} (h : IsStrainer k m δ p a b) (hδ : δ < δ') :
    ∀ᶠ q in 𝓝 p, IsStrainer k m δ' q a b := by
  have hcont {u v : X} (hu : u ≠ p) (hv : v ≠ p) :
      ContinuousAt (fun q : X ↦ comparisonAngleK k q u v) p := by
    have hc := continuousAt_comparisonAngleK (k := k) hu hv fun hpos ↦ absurd hpos (not_lt.2 hk)
    exact ContinuousAt.comp (x := p) (g := fun q : X × X × X ↦ comparisonAngleK k q.1 q.2.1 q.2.2)
      (f := fun q : X ↦ (q, u, v)) hc
      (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const))
  have hne : ∀ᶠ q in 𝓝 p, ∀ i : Fin m, a i ≠ q ∧ b i ≠ q := by
    refine eventually_all.2 fun i ↦ ?_
    have ha : ∀ᶠ q in 𝓝 p, a i ≠ q :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds (h.1 i).1.symm) fun q hq ↦ Ne.symm hq
    have hb : ∀ᶠ q in 𝓝 p, b i ≠ q :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds (h.1 i).2.symm) fun q hq ↦ Ne.symm hq
    exact ha.and hb
  have hopp : ∀ᶠ q in 𝓝 p, ∀ i : Fin m, Real.pi - δ' < comparisonAngleK k q (a i) (b i) := by
    refine eventually_all.2 fun i ↦ ?_
    exact (hcont (h.1 i).1 (h.1 i).2).eventually (Ioi_mem_nhds (by linarith [h.2.1 i]))
  have hcross : ∀ᶠ q in 𝓝 p, ∀ i j : Fin m, i ≠ j →
      |comparisonAngleK k q (a i) (a j) - Real.pi / 2| < δ' ∧
      |comparisonAngleK k q (b i) (b j) - Real.pi / 2| < δ' ∧
      |comparisonAngleK k q (a i) (b j) - Real.pi / 2| < δ' := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne' ↦ absurd hij hne'
    · have hpair {u v : X} (hu : u ≠ p) (hv : v ≠ p)
          (hlt : |comparisonAngleK k p u v - Real.pi / 2| < δ) :
          ∀ᶠ q in 𝓝 p, |comparisonAngleK k q u v - Real.pi / 2| < δ' := by
        have hc' : ContinuousAt (fun q : X ↦ |comparisonAngleK k q u v - Real.pi / 2|) p :=
          ((hcont hu hv).sub continuousAt_const).abs
        exact hc'.eventually (Iio_mem_nhds (hlt.trans hδ))
      filter_upwards [hpair (h.1 i).1 (h.1 j).1 (h.2.2 i j hij).1,
        hpair (h.1 i).2 (h.1 j).2 (h.2.2 i j hij).2.1,
        hpair (h.1 i).1 (h.1 j).2 (h.2.2 i j hij).2.2] with q h1 h2 h3 _
      exact ⟨h1, h2, h3⟩
  filter_upwards [hne, hopp, hcross] with q h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Metric-ball form of openness of $(m, \delta)$-strainers for $k \le 0$. -/
theorem IsStrainer.exists_ball_isStrainer {k : ℝ} (hk : k ≤ 0) {m : ℕ} {δ δ' : ℝ} {p : X}
    {a b : Fin m → X} (h : IsStrainer k m δ p a b) (hδ : δ < δ') :
    ∃ ρ > 0, ∀ q ∈ ball p ρ, IsStrainer k m δ' q a b :=
  Metric.eventually_nhds_iff_ball.1 (h.eventually_nhds hk hδ)

end StrainerOpenness

/-! ### Part 1: $\ell^1$-Variational Open-Ball Surjectivity and Dimension Lower Bound -/

section StrainerSurjectivity

private lemma comparisonAngleK_self_eq_zero {X : Type*} [MetricSpace X] {k : ℝ} (hk : k ≤ 0)
    {p x : X} (hx : x ≠ p) : comparisonAngleK k p x x = 0 := by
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

private lemma sum_abs_sub_lt_of_dist_lt {X : Type*} [MetricSpace X] {m : ℕ} (hm : 0 < m)
    {p : X} {a : Fin m → X} {r : ℝ} (hr : 0 < r) {y : EuclideanSpace ℝ (Fin m)}
    (hy : √(∑ i : Fin m, dist (y.ofLp i) (strainerMap a p i) ^ 2) < r / (8 * ((m : ℝ) + 1))) :
    ∑ i : Fin m, |dist p (a i) - y.ofLp i| < r / 8 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set ε := r / (8 * ((m : ℝ) + 1))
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
    _ < r / 8 := by
        dsimp only [ε]
        have hm1 : (m : ℝ) < (m : ℝ) + 1 := lt_add_one _
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hr]

private lemma strainer_penalty_step_contradiction {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {k : ℝ} (hk : k ≤ 0)
    (hcbb : IsCBB k X) {m : ℕ} (hm_pos : 0 < m) {p q : X} {a b : Fin m → X} {r D t₀ : ℝ}
    (hL : 0 < D / 2) (hdist_q : ∀ j : Fin m, D / 2 ≤ dist q (a j))
    (hq_str : IsStrainer k m (1 / (8 * ((m : ℝ) + 1))) q a b)
    {y : EuclideanSpace ℝ (Fin m)}
    (hq_min : ∀ x ∈ closedBall p r,
      (∑ j : Fin m, |dist q (a j) - y.ofLp j|) + (1 / 4 : ℝ) * dist p q ≤
      (∑ j : Fin m, |dist x (a j) - y.ofLp j|) + (1 / 4 : ℝ) * dist p x)
    (ht₀ : 0 < t₀) (ht₀_r : t₀ ≤ r - dist q p)
    (ht₀_C : (m : ℝ) * (lawOfCosErrorConst k (D / 2) * t₀) ≤ 1 / 8)
    (ht₀_k : k < 0 → Real.sqrt (-k) * t₀ ≤ 1)
    {i₀ : Fin m} {u w : X} (hu : u = a i₀ ∨ u = b i₀) (hw : w = a i₀ ∨ w = b i₀)
    (h_uw : u ≠ w) {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ q u)
    (ht_u : t₀ ≤ dist q u)
    (h_dec : |dist (γ (t₀ / dist q u)) (a i₀) - y.ofLp i₀| ≤
      |dist q (a i₀) - y.ofLp i₀| - (1 - 1 / (8 * ((m : ℝ) + 1))) * t₀ +
        lawOfCosErrorConst k (D / 2) * t₀ ^ 2) : False := by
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
    rcases hu with rfl | rfl <;> [exact (hq_str.1 i₀).1; exact (hq_str.1 i₀).2]
  have hw_ne : w ≠ q := by
    rcases hw with rfl | rfl <;> [exact (hq_str.1 i₀).1; exact (hq_str.1 i₀).2]
  have hdu : 0 < dist q u := dist_pos.2 hu_ne.symm
  have hdq' : dist q q' = t₀ := by
    have hmem : t₀ / dist q u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht₀.le hdu.le, (div_le_one hdu).2 ht_u⟩
    rw [hγ.dist_source_apply hmem, div_mul_cancel₀ _ hdu.ne']
  have hq'_mem : q' ∈ closedBall p r := by
    rw [mem_closedBall, dist_comm]
    linarith [dist_triangle p q q', dist_comm q p]
  have hq'_min := hq_min q' hq'_mem
  have h_opp_uw : Real.pi - δ' < comparisonAngleK k q u w := by
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl h_uw
    · exact hq_str.2.1 i₀
    · rw [comparisonAngleK_comm]; exact hq_str.2.1 i₀
    · exact absurd rfl h_uw
  have h_other (j : Fin m) (hj : j ≠ i₀) :
      |dist q' (a j) - y.ofLp j| ≤ |dist q (a j) - y.ofLp j| + 2 * δ' * t₀ + C * t₀ ^ 2 := by
    have hvu : |comparisonAngleK k q (a j) u - Real.pi / 2| < δ' := by
      rcases hu with rfl | rfl
      · exact (hq_str.2.2 j i₀ hj).1
      · exact (hq_str.2.2 j i₀ hj).2.2
    have hvw : |comparisonAngleK k q (a j) w - Real.pi / 2| < δ' := by
      rcases hw with rfl | rfl
      · exact (hq_str.2.2 j i₀ hj).1
      · exact (hq_str.2.2 j i₀ hj).2.2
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
  have hdist_p : dist p q' ≤ dist p q + t₀ := by
    calc dist p q' ≤ dist p q + dist q q' := dist_triangle p q q'
      _ = dist p q + t₀ := by rw [hdq']
  have h_m_C : (m : ℝ) * (C * t₀ ^ 2) ≤ (1 / 8) * t₀ := by
    calc (m : ℝ) * (C * t₀ ^ 2) = ((m : ℝ) * (C * t₀)) * t₀ := by ring
      _ ≤ (1 / 8) * t₀ := mul_le_mul_of_nonneg_right ht₀_C ht₀.le
  have h_lin : -(1 - δ') * t₀ + ((m : ℝ) - 1) * (2 * δ' * t₀ + C * t₀ ^ 2) + C * t₀ ^ 2 =
      -(1 - (2 * (m : ℝ) - 1) * δ') * t₀ + (m : ℝ) * (C * t₀ ^ 2) := by ring
  have h_delta_bound : (1 - (2 * (m : ℝ) - 1) * δ') * t₀ ≥ (3 / 4) * t₀ :=
    mul_le_mul_of_nonneg_right (by linarith) ht₀.le
  linarith

private lemma strainer_min_dist_pos {X : Type*} [MetricSpace X] {k δ : ℝ} {m : ℕ} (hm : 0 < m)
    {p : X} {a b : Fin m → X} (hstr : IsStrainer k m δ p a b) :
    have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    0 < min (Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ dist p (a i))
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ dist p (b i)) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine lt_min ?_ ?_
  · rw [Finset.lt_inf'_iff]; intro i _; exact dist_pos.2 (hstr.1 i).1.symm
  · rw [Finset.lt_inf'_iff]; intro i _; exact dist_pos.2 (hstr.1 i).2.symm

/-- **BGP $\ell^1$-variational open-ball surjectivity** of the strainer coordinate map: if
$(a, b)$ is an $(m, \delta)$-strainer at $p$ in a $\mathrm{CBB}(k)$ Alexandrov space ($k \le 0$)
with $\delta < 1 / (8 (m + 1))$, then for every small radius $r > 0$ the image of $B(p, r)$ under
`Metric.strainerMap a` contains an open ball around `Metric.strainerMap a p`. (Positivity
`0 < δ` is automatic when `m ≥ 1` and unnecessary when `m = 0`.) -/
theorem exists_ball_subset_image_strainerMap {X : Type*} [MetricSpace X] {k : ℝ} (hk : k ≤ 0)
    (halex : IsAlexandrovSpace k X) {m : ℕ} {δ : ℝ}
    (hδm : δ < 1 / (8 * ((m : ℝ) + 1))) {p : X} {a b : Fin m → X}
    (hstr : IsStrainer k m δ p a b) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r > 0, r ≤ r₀ ∧ ∃ ε > 0,
      ball (strainerMap a p) ε ⊆ strainerMap a '' ball p r := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨r₀, hr₀, le_rfl, 1, zero_lt_one, fun y _ ↦ ⟨p, mem_ball_self hr₀, ?_⟩⟩
    ext i; exact i.elim0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hcbb := (isAlexandrovSpace_iff.1 halex).2.2.2
  have _ : ProperSpace X := IsAlexandrovSpace.properSpace halex
  have _ : TauCeti.IsGeodesicSpace X := IsAlexandrovSpace.isGeodesicSpace halex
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
  set ε := r / (8 * ((m : ℝ) + 1))
  refine ⟨r, hr, min_le_left _ _, ε, div_pos hr (by positivity), fun y hy ↦ ?_⟩
  rw [mem_ball, EuclideanSpace.dist_eq] at hy
  let Ψ : X → ℝ := fun x ↦ (∑ i : Fin m, |dist x (a i) - y.ofLp i|) + (1 / 4 : ℝ) * dist p x
  obtain ⟨q, hq_mem, hq_min⟩ :=
    (isCompact_closedBall p r).exists_isMinOn ⟨p, mem_closedBall_self hr.le⟩
      (by fun_prop : Continuous Ψ).continuousOn
  have hΨp_lt : ∑ i : Fin m, |dist p (a i) - y.ofLp i| < r / 8 :=
    sum_abs_sub_lt_of_dist_lt hm_pos hr hy
  have hq_ball : q ∈ ball p r := by
    have hle : Ψ q ≤ Ψ p := hq_min (mem_closedBall_self hr.le)
    have hsum_nn : 0 ≤ ∑ i : Fin m, |dist q (a i) - y.ofLp i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [Ψ] at hle; rw [dist_self, mul_zero, add_zero] at hle
    rw [mem_ball, dist_comm]; linarith
  have hq_str : IsStrainer k m δ' q a b :=
    hball q (mem_ball.2 (lt_trans (mem_ball.1 hq_ball) hr_ρ₀))
  suffices hzero : ∑ i : Fin m, |dist q (a i) - y.ofLp i| = 0 by
    refine ⟨q, hq_ball, ?_⟩
    ext i
    have hi0 : |dist q (a i) - y.ofLp i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).1 hzero i (Finset.mem_univ i)
    simpa [sub_eq_zero] using abs_eq_zero.1 hi0
  by_contra! hpos_sum
  have hsum_pos : 0 < ∑ i : Fin m, |dist q (a i) - y.ofLp i| :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hpos_sum)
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
    have hpi := hq_str.2.1 i₀
    rw [e, comparisonAngleK_self_eq_zero hk (hq_str.1 i₀).2] at hpi
    linarith [Real.pi_gt_three]
  have hq_min' (x : X) (hx : x ∈ closedBall p r) : Ψ q ≤ Ψ x := hq_min hx
  rcases lt_or_gt_of_ne (abs_pos.1 hi₀_pos) with hlt | hgt
  · obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment q (b i₀)
    have hstep := dist_geodesic_step_bounds hk hL hcbb (hq_str.1 i₀).2 (hq_str.1 i₀).1 γ hγ
      (hdist_q q (ball_subset_closedBall hq_ball) i₀).1 hδ'_pos.le hδ'_14 ht₀ ht₀_db ht₀_k
    have hge := hstep.2.2.1 (hq_str.2.1 i₀)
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
    exact strainer_penalty_step_contradiction hk hcbb hm_pos hL
      (fun j ↦ (hdist_q q (ball_subset_closedBall hq_ball) j).1) hq_str hq_min' ht₀
      (min_le_left _ _) ht₀_C ht₀_k (Or.inr rfl) (Or.inl rfl) h_opp_ne.symm hγ ht₀_db h_dec
  · obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment q (a i₀)
    have hstep := dist_geodesic_step_bounds hk hL hcbb (hq_str.1 i₀).1 (hq_str.1 i₀).2 γ hγ
      (hdist_q q (ball_subset_closedBall hq_ball) i₀).1 hδ'_pos.le hδ'_14 ht₀ ht₀_da ht₀_k
    have hpos2 : 0 ≤ dist (γ (t₀ / dist q (a i₀))) (a i₀) - y.ofLp i₀ := by
      have hgap : t₀ ≤ (dist q (a i₀) - y.ofLp i₀) / 2 := by rwa [abs_of_pos hgt] at ht₀_gap
      linarith [hstep.2.1 rfl]
    have h_dec : |dist (γ (t₀ / dist q (a i₀))) (a i₀) - y.ofLp i₀| ≤
        |dist q (a i₀) - y.ofLp i₀| - (1 - δ') * t₀ + C * t₀ ^ 2 := by
      rw [abs_of_pos hgt, abs_of_nonneg hpos2, hstep.2.1 rfl]
      linarith [show 0 ≤ δ' * t₀ by positivity, show 0 ≤ C * t₀ ^ 2 by positivity]
    exact strainer_penalty_step_contradiction hk hcbb hm_pos hL
      (fun j ↦ (hdist_q q (ball_subset_closedBall hq_ball) j).1) hq_str hq_min' ht₀
      (min_le_left _ _) ht₀_C ht₀_k (Or.inl rfl) (Or.inr rfl) h_opp_ne hγ ht₀_da h_dec

/-- Positive $m$-dimensional Hausdorff measure of small balls around an $(m, \delta)$-strainer
in an Alexandrov space of curvature $\ge k$ ($k \le 0$). -/
theorem exists_pos_hausdorffMeasure_ball_of_isStrainer {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℝ}
    (hk : k ≤ 0) (halex : IsAlexandrovSpace k X) {m : ℕ} {δ : ℝ}
    (hδm : δ < 1 / (8 * ((m : ℝ) + 1))) {p : X} {a b : Fin m → X}
    (hstr : IsStrainer k m δ p a b) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r > 0, r ≤ r₀ ∧
      0 < MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p r) := by
  obtain ⟨r, hr, hr_le, ε, hε, himg⟩ :=
    exists_ball_subset_image_strainerMap hk halex hδm hstr hr₀
  refine ⟨r, hr, hr_le, ?_⟩
  have hpos_eucl := hausdorffMeasure_ball_euclideanSpace_pos m (strainerMap a p) hε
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

/-- Every point admitting an $(m, \delta)$-strainer ($\delta < 1 / (8 (m + 1))$) in an Alexandrov
space of curvature $\ge k$ ($k \le 0$) forces `m ≤ dimH (Set.univ : Set X)`. -/
theorem le_dimH_of_hasStrainer {X : Type*} [MetricSpace X] {k : ℝ} (hk : k ≤ 0)
    (halex : IsAlexandrovSpace k X) {m : ℕ} {δ : ℝ}
    (hδm : δ < 1 / (8 * ((m : ℝ) + 1))) {p : X} (hstr : HasStrainer k m δ p) :
    (m : ℝ≥0∞) ≤ dimH (Set.univ : Set X) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨a, b, hab⟩ := hstr
  obtain ⟨r, _, _, hpos⟩ :=
    exists_pos_hausdorffMeasure_ball_of_isStrainer hk halex hδm hab one_pos
  have hne : MeasureTheory.Measure.hausdorffMeasure ((m : ℝ≥0) : ℝ) (ball p r) ≠ 0 := by
    simpa using hpos.ne'
  have hle : ((m : ℝ≥0) : ℝ≥0∞) ≤ dimH (ball p r) :=
    le_dimH_of_hausdorffMeasure_ne_zero hne
  simpa using hle.trans (dimH_mono (subset_univ (ball p r)))

/-- In an $n$-dimensional Alexandrov space ($k \le 0$), no point admits an
$(n + 1, \delta)$-strainer for $\delta < 1 / (8 (n + 2))$. -/
theorem not_hasStrainer_succ_of_isAlexandrovSpaceOfDim {X : Type*} [MetricSpace X] {k : ℝ}
    (hk : k ≤ 0) {n : ℕ} (halex : IsAlexandrovSpaceOfDim k n X) {δ : ℝ}
    (hδn : δ < 1 / (8 * (((n + 1 : ℕ) : ℝ) + 1))) (p : X) :
    ¬ HasStrainer k (n + 1) δ p := by
  intro hstr
  have halex' := (isAlexandrovSpaceOfDim_iff.1 halex).1
  have hle := le_dimH_of_hasStrainer hk halex' hδn hstr
  rw [(isAlexandrovSpaceOfDim_iff.1 halex).2, Nat.cast_le] at hle
  omega

end StrainerSurjectivity

/-! ### Part 2: Midpoint Anti-Lipschitz Dichotomy in the Absence of $(m + 1)$-Strainers -/

section StrainerAntilipschitz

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
  have hxne_w : w ≠ x := fun e ↦ hL.not_ge (by simpa [e, dist_self] using hx_w)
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
    have hsum := (isCBB_iff_of_nonpos hk).1 hcbb x u w y hxne_u hxne_w hxne_y.symm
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
  obtain ⟨h_xuq, h_xwq⟩ := endpoint_mid_angle_bounds hk hcbb hγ hxne_y hxne_u hxne_w hxne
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
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last]; exact ⟨hxne, hyne⟩
    · simpa using hq_str.1 i
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last, h_opp_q]; linarith
    · simp only [Fin.snoc_castSucc]; linarith [hq_str.2.1 i]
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
        have hqij := hq_str.2.2 i j hij_ne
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
  refine hno q ⟨fun _ ↦ x, fun _ ↦ y, fun _ ↦ ⟨hxne, hyne⟩, fun _ ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [h_opp_q]; linarith
  · exact absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ rfl) hij

/-- **Midpoint anti-Lipschitz dichotomy**: if $X$ is an Alexandrov space of curvature $\ge k$
($k \le 0$), $(a, b)$ is an $(m, \delta)$-strainer at $p$ with
$\delta \le \min(\delta_1 / 100, 1 / 100)$, and no point of $X$ admits an
$(m + 1, \delta_1)$-strainer, then `Metric.strainerMap a` is anti-Lipschitz on a sufficiently small
ball $B(p, \rho)$. -/
theorem exists_antilipschitz_strainerMap_of_not_hasStrainer_succ {X : Type*} [MetricSpace X]
    {k : ℝ} (hk : k ≤ 0) (halex : IsAlexandrovSpace k X) {m : ℕ} {δ₁ δ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ0 : 0 < δ) (hδ_bound : δ ≤ min (δ₁ / 100) (1 / 100)) {p : X} {a b : Fin m → X}
    (hstr : IsStrainer k m δ p a b) (hno : ∀ q : X, ¬ HasStrainer k (m + 1) δ₁ q) :
    ∃ ρ > 0, ∃ c : ℝ≥0, 0 < c ∧
      ∀ x ∈ ball p ρ, ∀ y ∈ ball p ρ,
        (c : ℝ≥0∞) * edist x y ≤ edist (strainerMap a x) (strainerMap a y) := by
  have hcbb := (isAlexandrovSpace_iff.1 halex).2.2.2
  have _ : TauCeti.IsGeodesicSpace X := IsAlexandrovSpace.isGeodesicSpace halex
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
  have hx_str := hball x hx_ρ₀; have hy_str := hball y hy_ρ₀; have hq_str := hball q hq_ρ₀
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
  exact hno q ⟨Fin.snoc a x, Fin.snoc b y, isStrainer_snoc_of_mid_bounds hδ₁
    (by linarith) hq_str hxne hyne h_opp_q fun i ↦
      abs_sub_pi_div_two_of_mid_bounds hk hL hcbb γ hγ hxy_pos (hx_L i).1 (hy_L i).1 (hq_L i).1
        (hx_L i).2 (hy_L i).2 (hq_L i).2 hδ0 hδ_100 (hx_str.2.1 i) (hy_str.2.1 i) (hcoord i)
        herr htk⟩

/-- Finite $m$-dimensional Hausdorff measure of small balls around an $(m, \delta)$-strainer
when no point of the Alexandrov space admits an $(m + 1, \delta_1)$-strainer ($k \le 0$). -/
theorem exists_hausdorffMeasure_ball_lt_top_of_not_hasStrainer_succ {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℝ} (hk : k ≤ 0) (halex : IsAlexandrovSpace k X)
    {m : ℕ} {δ₁ δ : ℝ} (hδ₁ : 0 < δ₁) (hδ0 : 0 < δ) (hδ_bound : δ ≤ min (δ₁ / 100) (1 / 100))
    {p : X} {a b : Fin m → X} (hstr : IsStrainer k m δ p a b)
    (hno : ∀ q : X, ¬ HasStrainer k (m + 1) δ₁ q) :
    ∃ ρ > 0,
      MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p ρ) < ⊤ := by
  obtain ⟨ρ, hρ, c, hc, hanti⟩ :=
    exists_antilipschitz_strainerMap_of_not_hasStrainer_succ hk halex hδ₁ hδ0 hδ_bound hstr hno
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
    ENNReal.coe_ne_top) (hausdorffMeasure_ball_euclideanSpace_lt_top m (strainerMap a p) R))

end StrainerAntilipschitz

/-! ### Part 3: Existence of a Regular Ball of Positive Finite Hausdorff Measure -/

section MainTheorem

/-- **Burago–Gromov–Perelman regular ball theorem**: every nonempty $n$-dimensional Alexandrov
space $X$ of curvature bounded below by $k \le 0$ contains a metric ball $B(p, \rho)$ ($\rho > 0$)
whose $m$-dimensional Hausdorff measure is strictly positive and finite for some $m \le n$. -/
theorem exists_ball_pos_finite_hausdorffMeasure_of_isAlexandrovSpaceOfDim {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X] {k : ℝ} (hk : k ≤ 0) {n : ℕ}
    (halex : IsAlexandrovSpaceOfDim k n X) :
    ∃ (m : ℕ) (_ : m ≤ n) (p : X) (ρ : ℝ) (_ : 0 < ρ),
      0 < MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p ρ) ∧
        MeasureTheory.Measure.hausdorffMeasure (m : ℝ) (ball p ρ) < ⊤ := by
  classical
  let P : ℕ → Prop := fun m ↦ ∀ δ : ℝ, 0 < δ → ∃ p : X, HasStrainer k m δ p
  have hP0 : P 0 := fun δ _ ↦ ⟨Classical.arbitrary X, hasStrainer_zero k δ _⟩
  have halex' := (isAlexandrovSpaceOfDim_iff.1 halex).1
  have hdim' := (isAlexandrovSpaceOfDim_iff.1 halex).2
  have hP_le : ∀ m : ℕ, P m → m ≤ n := by
    intro m hm
    by_contra! hgt
    set δ₀ : ℝ := 1 / (16 * ((m : ℝ) + 1))
    have hδ₀ : 0 < δ₀ := by positivity
    have hδ₀_lt : δ₀ < 1 / (8 * ((m : ℝ) + 1)) := by
      dsimp only [δ₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    obtain ⟨p, hp⟩ := hm δ₀ hδ₀
    have hdim := le_dimH_of_hasStrainer hk halex' hδ₀_lt hp
    rw [hdim', Nat.cast_le] at hdim
    omega
  have hex : ∃ m : ℕ, P m ∧ ¬ P (m + 1) := by
    by_contra! h_ind
    have h_all : ∀ m : ℕ, P m := Nat.rec hP0 h_ind
    exact absurd (hP_le (n + 1) (h_all (n + 1))) (by omega)
  obtain ⟨m, hmP, hm_not⟩ := hex
  have hm_le : m ≤ n := hP_le m hmP
  have hno_ex : ∃ δ₁ > 0, ∀ q : X, ¬ HasStrainer k (m + 1) δ₁ q := by
    simpa [P] using hm_not
  obtain ⟨δ₁, hδ₁, hno⟩ := hno_ex
  set δ : ℝ := min (1 / (16 * ((m : ℝ) + 1))) (min (δ₁ / 100) (1 / 100))
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδm : δ < 1 / (8 * ((m : ℝ) + 1)) :=
    (min_le_left _ _).trans_lt (by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hδ_bound : δ ≤ min (δ₁ / 100) (1 / 100) := min_le_right _ _
  obtain ⟨p, a, b, hstr⟩ := hmP δ hδ0
  obtain ⟨ρ₂, hρ₂, hfin⟩ :=
    exists_hausdorffMeasure_ball_lt_top_of_not_hasStrainer_succ hk halex' hδ₁ hδ0 hδ_bound hstr hno
  obtain ⟨ρ, hρ, hρ_le, hpos⟩ :=
    exists_pos_hausdorffMeasure_ball_of_isStrainer hk halex' hδm hstr hρ₂
  exact ⟨m, hm_le, p, ρ, hρ, hpos,
    (MeasureTheory.measure_mono (ball_subset_ball hρ_le)).trans_lt hfin⟩

end MainTheorem

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `EuclideanSpace ℝ (Fin 1)` admits a $(1, \delta)$-strainer at $0$ for every
$k \le 0$ and $\delta > 0$. -/
theorem isStrainer_euclideanSpace_zero {k δ : ℝ} (hk : k ≤ 0) (hδ : 0 < δ) :
    IsStrainer k 1 δ (0 : EuclideanSpace ℝ (Fin 1))
      (fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]) (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]) := by
  refine ⟨fun _ ↦ ⟨by simp, by simp⟩, fun _ ↦ ?_, fun i j hij ↦
    absurd (Subsingleton.elim i j) hij⟩
  have hd1 : dist (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![(-1 : ℝ)]) = 1 := by
    rw [EuclideanSpace.dist_eq]; simp
  have hd2 : dist (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![(1 : ℝ)]) = 1 := by
    rw [EuclideanSpace.dist_eq]; simp
  have hd12 : dist (WithLp.toLp 2 ![(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 ![(1 : ℝ)]) = 2 := by
    rw [EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_one, Real.dist_eq, sq_abs]
    change Real.sqrt ((-1 - 1 : ℝ) ^ 2) = 2
    rw [show (-1 - 1 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpi : comparisonAngleK k (0 : EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 ![(-1 : ℝ)]) (WithLp.toLp 2 ![(1 : ℝ)]) = Real.pi := by
    rw [comparisonAngleK_eq_pi_iff_of_nonpos hk (by simp) (by simp), dist_comm _ 0, hd1, hd2, hd12]
    norm_num
  linarith [hpi]

/-- Positive witness: `HasStrainer k 1 δ 0` on `EuclideanSpace ℝ (Fin 1)` for `k ≤ 0` and
`δ > 0`. -/
theorem hasStrainer_euclideanSpace_zero {k δ : ℝ} (hk : k ≤ 0) (hδ : 0 < δ) :
    HasStrainer k 1 δ (0 : EuclideanSpace ℝ (Fin 1)) :=
  ⟨_, _, isStrainer_euclideanSpace_zero hk hδ⟩

/-- Negative witness: placing $a_0 = b_0$ on $\mathbb{R}$ fails `Metric.IsStrainer` for $k \le 0$
and $\delta \le \pi / 2$. -/
theorem not_isStrainer_real_same {k δ : ℝ} (hk : k ≤ 0) (hδ : δ ≤ Real.pi / 2)
    (p x : ℝ) (hx : x ≠ p) : ¬ IsStrainer k 1 δ p (fun _ ↦ x) (fun _ ↦ x) := by
  intro h
  have hpi := h.2.1 0
  rw [comparisonAngleK_self_eq_zero hk hx] at hpi
  linarith [Real.pi_pos]

/-- Negative witness: $\mathbb{R}$ has no $(2, \delta)$-strainer for $\delta < 1 / 24$ and
$k \le 0$. -/
theorem not_hasStrainer_euclideanSpace_succ {k δ : ℝ} (hk : k ≤ 0)
    (hδ : δ < 1 / 24) (p : ℝ) : ¬ HasStrainer k 2 δ p :=
  not_hasStrainer_succ_of_isAlexandrovSpaceOfDim hk (isAlexandrovSpaceOfDim_real_of_nonpos hk)
    (by norm_num; linarith) p

end Witnesses

end Metric

end
