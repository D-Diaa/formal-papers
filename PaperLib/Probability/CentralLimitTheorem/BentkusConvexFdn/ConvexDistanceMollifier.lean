module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# A $C^{1,1}$ Convex Distance Mollifier in Euclidean Space

Constructs an explicit $C^{1,1}$ radial distance mollifier for a nonempty closed convex set
$K \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) at scale $\varepsilon > 0$, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main definitions

* `convexProj`: metric projection onto a nonempty closed convex set in `EuclideanSpace ℝ (Fin d)`.
* `mollifierProfile`, `mollifierProfileDeriv`: 1D $C^{1,1}$ quadratic spline profile and derivative.
* `convexMollifier`, `convexMollifierGrad`: $C^{1,1}$ distance mollifier and Lipschitz gradient.

## Main results

* `norm_convexProj_sub_le`, `norm_sub_convexProj_sub_le`: firm nonexpansiveness of projection and
  residual.
* `hasFDerivAt_infDist_sq`, `hasFDerivAt_infDist_of_pos`: Fréchet differentiability of squared
  distance everywhere and of distance off $K$.
* `hasFDerivAt_convexMollifier`, `norm_convexMollifierGrad_le`, `norm_convexMollifierGrad_sub_le`:
  global $C^{1,1}$ regularity with gradient bound $2 / \varepsilon$ and Lipschitz constant
  $4 / \varepsilon^2$.
* `convex_superlevel_convexMollifier`, `abs_integral_convexMollifier_sub_le`: convex closed
  superlevel sets and layer-cake probability comparison for affine compositions.

## References

* V. Bentkus, *On the dependence of the Berry-Esseen bound on dimension*, J. Statist. Plann.
  Inference **113**(2) (2003), 385–402, DOI `10.1016/s0378-3758(02)00094-0`.
* M. Raič, *A multivariate Berry-Esseen theorem with explicit constants*, Bernoulli **25**(4A)
  (2019), 2824–2853, DOI `10.3150/18-bej1072`.
* R. N. Bhattacharya and R. Ranga Rao, *Normal Approximation and Asymptotic Expansions*, SIAM,
  Philadelphia (2010), DOI `10.1137/1.9780898719895`.
-/

public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.ConvexDistanceMollifier

open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace

variable {d : ℕ}

/-! ### Section 1: Convex Metric Projection -/

/-- The metric projection of `x` onto a nonempty closed convex set
`K ⊆ EuclideanSpace ℝ (Fin d)`, defaulting to `x` if `K` is not nonempty, closed, and convex. -/
noncomputable def convexProj (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : K.Nonempty ∧ IsClosed K ∧ Convex ℝ K then
    Classical.choose (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 x)
  else x

section Projection

variable {K : Set (EuclideanSpace ℝ (Fin d))}
variable (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
include hK_ne hK_closed hK_conv

private lemma convexProj_spec (x : EuclideanSpace ℝ (Fin d)) :
    convexProj K x ∈ K ∧
      ‖x - convexProj K x‖ = ⨅ w : K, ‖x - (w : EuclideanSpace ℝ (Fin d))‖ := by
  have h : K.Nonempty ∧ IsClosed K ∧ Convex ℝ K := ⟨hK_ne, hK_closed, hK_conv⟩
  simp only [convexProj, h]
  exact Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 x)

/-- The convex metric projection of `x` onto a nonempty closed convex set `K` belongs to `K`. -/
theorem convexProj_mem (x : EuclideanSpace ℝ (Fin d)) : convexProj K x ∈ K :=
  (convexProj_spec hK_ne hK_closed hK_conv x).1

/-- The distance from `x` to its convex metric projection onto `K` equals `Metric.infDist x K`. -/
theorem norm_sub_convexProj_eq_infDist (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - convexProj K x‖ = Metric.infDist x K := by
  rw [(convexProj_spec hK_ne hK_closed hK_conv x).2, Metric.infDist_eq_iInf]; simp_rw [dist_eq_norm]

/-- Variational inequality for the convex metric projection onto a nonempty closed convex set. -/
theorem inner_sub_convexProj_le_zero (x : EuclideanSpace ℝ (Fin d)) :
    ∀ w ∈ K, ⟪x - convexProj K x, w - convexProj K x⟫_ℝ ≤ 0 := by
  have hspec := convexProj_spec hK_ne hK_closed hK_conv x
  exact (norm_eq_iInf_iff_real_inner_le_zero hK_conv hspec.1).mp hspec.2

/-- Every point of a nonempty closed convex set `K` is fixed by its metric projection. -/
theorem convexProj_eq_self_of_mem {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    convexProj K x = x := by
  have h0 : ‖x - convexProj K x‖ = 0 := by
    rw [norm_sub_convexProj_eq_infDist hK_ne hK_closed hK_conv x, Metric.infDist_zero_of_mem hx]
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

private lemma inner_proj_sub_residual_nonneg (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪convexProj K x - convexProj K y, (x - convexProj K x) - (y - convexProj K y)⟫_ℝ := by
  have hx := inner_sub_convexProj_le_zero hK_ne hK_closed hK_conv x (convexProj K y)
    (convexProj_mem hK_ne hK_closed hK_conv y)
  have hy := inner_sub_convexProj_le_zero hK_ne hK_closed hK_conv y (convexProj K x)
    (convexProj_mem hK_ne hK_closed hK_conv x)
  rw [inner_sub_right]
  have h1 : 0 ≤ ⟪convexProj K x - convexProj K y, x - convexProj K x⟫_ℝ := by
    rw [real_inner_comm, show convexProj K x - convexProj K y =
      -(convexProj K y - convexProj K x) by abel, inner_neg_right]; linarith
  rw [real_inner_comm (y - convexProj K y)]; linarith

private lemma norm_sub_sq_ge_proj_add_residual (x y : EuclideanSpace ℝ (Fin d)) :
    ‖convexProj K x - convexProj K y‖ ^ 2 +
      ‖(x - convexProj K x) - (y - convexProj K y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hnorm : ‖x - y‖ ^ 2 = ‖convexProj K x - convexProj K y‖ ^ 2 +
      2 * ⟪convexProj K x - convexProj K y, (x - convexProj K x) - (y - convexProj K y)⟫_ℝ +
      ‖(x - convexProj K x) - (y - convexProj K y)‖ ^ 2 := by
    conv_lhs => rw [show x - y = (convexProj K x - convexProj K y) +
      ((x - convexProj K x) - (y - convexProj K y)) by abel, norm_add_sq_real]
  linarith [inner_proj_sub_residual_nonneg hK_ne hK_closed hK_conv x y]

/-- The convex metric projection onto a nonempty closed convex set is 1-Lipschitz. -/
theorem norm_convexProj_sub_le (x y : EuclideanSpace ℝ (Fin d)) :
    ‖convexProj K x - convexProj K y‖ ≤ ‖x - y‖ := by
  have h := norm_sub_sq_ge_proj_add_residual hK_ne hK_closed hK_conv x y
  nlinarith [sq_nonneg ‖(x - convexProj K x) - (y - convexProj K y)‖,
    norm_nonneg (convexProj K x - convexProj K y), norm_nonneg (x - y)]

/-- The residual map `x ↦ x - convexProj K x` is 1-Lipschitz (firm nonexpansiveness). -/
theorem norm_sub_convexProj_sub_le (x y : EuclideanSpace ℝ (Fin d)) :
    ‖(x - convexProj K x) - (y - convexProj K y)‖ ≤ ‖x - y‖ := by
  have h := norm_sub_sq_ge_proj_add_residual hK_ne hK_closed hK_conv x y
  nlinarith [sq_nonneg ‖convexProj K x - convexProj K y‖,
    norm_nonneg ((x - convexProj K x) - (y - convexProj K y)), norm_nonneg (x - y)]

/-- The squared distance to a nonempty closed convex set is everywhere Fréchet differentiable
with derivative `h ↦ 2 ⟪x - convexProj K x, h⟫_ℝ`. -/
theorem hasFDerivAt_infDist_sq (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y => Metric.infDist y K ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - convexProj K x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh; set y := x + h
  have hle : ∀ u v : EuclideanSpace ℝ (Fin d), Metric.infDist u K ^ 2 ≤ ‖u - convexProj K v‖ ^ 2 :=
    fun u v => pow_le_pow_left₀ Metric.infDist_nonneg
      ((Metric.infDist_le_dist_of_mem (convexProj_mem hK_ne hK_closed hK_conv v)).trans_eq
        (dist_eq_norm u _)) 2
  have hupper := hle y x
  rw [show y - convexProj K x = (x - convexProj K x) + h by simp [y]; abel, norm_add_sq_real,
    norm_sub_convexProj_eq_infDist hK_ne hK_closed hK_conv x] at hupper
  have hlower := hle x y
  rw [show x - convexProj K y = (y - convexProj K y) - h by simp [y]; abel, norm_sub_sq_real,
    norm_sub_convexProj_eq_infDist hK_ne hK_closed hK_conv y] at hlower
  have hmono : 0 ≤ ⟪y - convexProj K y, h⟫_ℝ - ⟪x - convexProj K x, h⟫_ℝ := by
    rw [← inner_sub_left, show h = (convexProj K y - convexProj K x) +
      ((y - convexProj K y) - (x - convexProj K x)) by simp [y]; abel, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm (convexProj K y - convexProj K x)]
    linarith [inner_proj_sub_residual_nonneg hK_ne hK_closed hK_conv y x,
      sq_nonneg ‖(y - convexProj K y) - (x - convexProj K x)‖]
  have habs : |Metric.infDist y K ^ 2 - Metric.infDist x K ^ 2 -
      2 * ⟪x - convexProj K x, h⟫_ℝ| ≤ ‖h‖ ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  nlinarith [norm_nonneg h]

/-- At any point `x` with `0 < Metric.infDist x K`, the distance function is Fréchet
differentiable with derivative `(Metric.infDist x K)⁻¹ • innerSL ℝ (x - convexProj K x)`. -/
theorem hasFDerivAt_infDist_of_pos {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < Metric.infDist x K) :
    HasFDerivAt (fun y => Metric.infDist y K)
      ((Metric.infDist x K)⁻¹ • innerSL ℝ (x - convexProj K x)) x := by
  have hcomp := (Real.hasDerivAt_sqrt (ne_of_gt (sq_pos_of_pos hx))).comp_hasFDerivAt x
    (hasFDerivAt_infDist_sq hK_ne hK_closed hK_conv x)
  rw [show (Real.sqrt ∘ fun y => Metric.infDist y K ^ 2) = fun y => Metric.infDist y K from
    funext fun _ => Real.sqrt_sq Metric.infDist_nonneg] at hcomp
  convert hcomp using 1
  rw [Real.sqrt_sq (le_of_lt hx), smul_smul]; congr 1; field_simp [ne_of_gt hx]

end Projection

/-! ### Section 2: One-Dimensional $C^{1,1}$ Quadratic Spline Profile -/

/-- 1D $C^{1,1}$ quadratic spline profile decreasing from `1` on `(-∞, 0]` to `0` on `[1, ∞)`. -/
noncomputable def mollifierProfile (r : ℝ) : ℝ :=
  if r ≤ 0 then 1 else if r ≤ 1 / 2 then 1 - 2 * r ^ 2 else if r ≤ 1 then 2 * (1 - r) ^ 2 else 0

/-- Derivative of `mollifierProfile`. -/
noncomputable def mollifierProfileDeriv (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r ≤ 1 / 2 then -(4 * r) else if r ≤ 1 then -(4 * (1 - r)) else 0

/-- `mollifierProfile` takes values in `[0, 1]`. -/
theorem mollifierProfile_mem_Icc (r : ℝ) : 0 ≤ mollifierProfile r ∧ mollifierProfile r ≤ 1 := by
  unfold mollifierProfile; split_ifs <;> constructor <;> nlinarith

/-- `mollifierProfile` equals `1` on `(-∞, 0]`. -/
theorem mollifierProfile_eq_one_of_le_zero {r : ℝ} (hr : r ≤ 0) : mollifierProfile r = 1 := by
  simp [mollifierProfile, hr]

/-- `mollifierProfile` equals `0` on `[1, ∞)`. -/
theorem mollifierProfile_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) : mollifierProfile r = 0 := by
  unfold mollifierProfile; split_ifs with h1 h2 h3 <;>
    first | linarith | (rw [le_antisymm h3 hr]; norm_num)

private lemma hasDerivAt_of_abs_sub_le_two_sq {f : ℝ → ℝ} {r₀ d₀ : ℝ}
    (hbound : ∀ h : ℝ, |h| < 1 / 2 → |f (r₀ + h) - f r₀ - h * d₀| ≤ 2 * h ^ 2) :
    HasDerivAt f d₀ r₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hc))] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hh
  have hb := hbound h hh.1; simp only [smul_eq_mul, Real.norm_eq_abs]
  nlinarith [abs_nonneg h, sq_abs h]

/-- `mollifierProfile` is everywhere differentiable with derivative `mollifierProfileDeriv`. -/
theorem hasDerivAt_mollifierProfile (r : ℝ) :
    HasDerivAt mollifierProfile (mollifierProfileDeriv r) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [show mollifierProfileDeriv r = 0 by simp [mollifierProfileDeriv, le_of_lt hr]]
    exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hr] with t ht
      exact mollifierProfile_eq_one_of_le_zero (le_of_lt ht))
  · rw [show mollifierProfileDeriv 0 = 0 by simp [mollifierProfileDeriv]]
    refine hasDerivAt_of_abs_sub_le_two_sq fun h hh => ?_
    have := abs_lt.mp hh
    simp only [zero_add, mul_zero, sub_zero, show mollifierProfile 0 = 1 by simp [mollifierProfile]]
    unfold mollifierProfile; split_ifs <;> try linarith
    · rw [sub_self, abs_zero]; positivity
    · rw [show 1 - 2 * h ^ 2 - 1 = -(2 * h ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  · rcases lt_trichotomy r (1 / 2) with hr2 | rfl | hr2
    · rw [show mollifierProfileDeriv r = -(4 * r) by
        unfold mollifierProfileDeriv; split_ifs <;> linarith]
      have hpoly : HasDerivAt (fun t : ℝ => 1 - 2 * t ^ 2) (-(4 * r)) r := by
        convert ((hasDerivAt_pow 2 r).const_mul (2 : ℝ)).const_sub (1 : ℝ) using 1; ring
      exact hpoly.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hr hr2] with t ht
        unfold mollifierProfile; split_ifs <;> linarith [ht.1, ht.2])
    · rw [show mollifierProfileDeriv (1 / 2) = -2 by unfold mollifierProfileDeriv; norm_num]
      refine hasDerivAt_of_abs_sub_le_two_sq fun h hh => ?_
      have := abs_lt.mp hh
      rw [show mollifierProfile (1 / 2) = 1 / 2 by unfold mollifierProfile; norm_num]
      unfold mollifierProfile; split_ifs <;> try linarith
      · rw [show 1 - 2 * (1 / 2 + h) ^ 2 - 1 / 2 - h * (-2) = -(2 * h ^ 2) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
      · rw [show 2 * (1 - (1 / 2 + h)) ^ 2 - 1 / 2 - h * (-2) = 2 * h ^ 2 by ring,
          abs_of_nonneg (by positivity)]
    · rcases lt_trichotomy r 1 with hr3 | rfl | hr3
      · rw [show mollifierProfileDeriv r = -(4 * (1 - r)) by
          unfold mollifierProfileDeriv; split_ifs <;> linarith]
        have hpoly : HasDerivAt (fun t : ℝ => 2 * (1 - t) ^ 2) (-(4 * (1 - r))) r := by
          have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
            simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
          convert (h1.pow 2).const_mul (2 : ℝ) using 1; ring
        exact hpoly.congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hr2 hr3] with t ht
          unfold mollifierProfile; split_ifs <;> linarith [ht.1, ht.2])
      · rw [show mollifierProfileDeriv 1 = 0 by unfold mollifierProfileDeriv; norm_num]
        refine hasDerivAt_of_abs_sub_le_two_sq fun h hh => ?_
        have := abs_lt.mp hh
        rw [show mollifierProfile 1 = 0 by unfold mollifierProfile; norm_num]
        simp only [sub_zero, mul_zero]; unfold mollifierProfile; split_ifs <;> try linarith
        · rw [show 2 * (1 - (1 + h)) ^ 2 = 2 * h ^ 2 by ring, abs_of_nonneg (by positivity)]
        · rw [abs_zero]; positivity
      · rw [show mollifierProfileDeriv r = 0 by
          unfold mollifierProfileDeriv; split_ifs <;> linarith]
        exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hr3] with t ht
          exact mollifierProfile_eq_zero_of_one_le (le_of_lt ht))

/-- `mollifierProfileDeriv` is globally bounded in absolute value by `2`. -/
theorem abs_mollifierProfileDeriv_le (r : ℝ) : |mollifierProfileDeriv r| ≤ 2 := by
  unfold mollifierProfileDeriv; split_ifs <;>
    [ norm_num ; (rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) ;
      (rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) ; norm_num ]

/-- `mollifierProfile` is antitone on `ℝ`. -/
theorem mollifierProfile_antitone : Antitone mollifierProfile := by
  apply antitone_of_deriv_nonpos (fun r => (hasDerivAt_mollifierProfile r).differentiableAt)
  intro r; rw [(hasDerivAt_mollifierProfile r).deriv]
  unfold mollifierProfileDeriv; split_ifs <;> linarith

/-! ### Section 3: Convex Distance Mollifier and Its Gradient -/

/-- The $C^{1,1}$ radial convex distance mollifier `mollifierProfile (Metric.infDist x K / ε)`. -/
noncomputable def convexMollifier (K : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mollifierProfile (Metric.infDist x K / ε)

/-- The explicit gradient field of `convexMollifier K ε`. -/
noncomputable def convexMollifierGrad (K : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let r := Metric.infDist x K
  if r ≤ 0 ∨ ε ≤ r then 0
  else if r ≤ ε / 2 then -(4 / ε ^ 2) • (x - convexProj K x)
  else -(4 / ε ^ 2 * ((ε - r) / r)) • (x - convexProj K x)

/-- `convexMollifier` takes values in `[0, 1]`. -/
theorem convexMollifier_mem_Icc (K : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ convexMollifier K ε x ∧ convexMollifier K ε x ≤ 1 :=
  mollifierProfile_mem_Icc _

/-- `convexMollifier` equals `1` on `K`. -/
theorem convexMollifier_eq_one_of_mem {K : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) : convexMollifier K ε x = 1 := by
  rw [convexMollifier, Metric.infDist_zero_of_mem hx, zero_div]
  exact mollifierProfile_eq_one_of_le_zero le_rfl

/-- `convexMollifier` vanishes outside `Metric.thickening ε K`. -/
theorem convexMollifier_eq_zero_of_notMem_thickening {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ Metric.thickening ε K) : convexMollifier K ε x = 0 := by
  rw [Metric.mem_thickening_iff_infDist_lt hK_ne, not_lt] at hx
  exact mollifierProfile_eq_zero_of_one_le ((one_le_div hε).mpr hx)

/-- The indicator of `K` is bounded above by `convexMollifier K ε`. -/
theorem indicator_le_convexMollifier (K : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : K.indicator (fun _ => (1 : ℝ)) x ≤ convexMollifier K ε x := by
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, convexMollifier_eq_one_of_mem hx]
  · rw [Set.indicator_of_notMem hx]; exact (convexMollifier_mem_Icc K ε x).1

/-- `convexMollifier K ε` is bounded above by the indicator of `Metric.thickening ε K`. -/
theorem convexMollifier_le_indicator_thickening {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    convexMollifier K ε x ≤ (Metric.thickening ε K).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ Metric.thickening ε K
  · rw [Set.indicator_of_mem hx]; exact (convexMollifier_mem_Icc K ε x).2
  · rw [Set.indicator_of_notMem hx, convexMollifier_eq_zero_of_notMem_thickening hK_ne hε hx]

/-- `convexMollifier K ε` is everywhere continuous. -/
@[fun_prop] theorem continuous_convexMollifier (K : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Continuous (convexMollifier K ε) :=
  (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_mollifierProfile r).continuousAt).comp
    ((Metric.continuous_infDist_pt K).div_const ε)

/-- `convexMollifierGrad K ε` vanishes outside the open shell `Metric.thickening ε K \ K`. -/
theorem convexMollifierGrad_eq_zero_of_notMem_shell {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (ε : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ Metric.thickening ε K \ K) : convexMollifierGrad K ε x = 0 := by
  have hcond : Metric.infDist x K ≤ 0 ∨ ε ≤ Metric.infDist x K := by
    by_cases hmem : x ∈ K
    · exact Or.inl (by rw [Metric.infDist_zero_of_mem hmem])
    · right; have hnt : x ∉ Metric.thickening ε K := fun ht => hx ⟨ht, hmem⟩
      rwa [Metric.mem_thickening_iff_infDist_lt hK_ne, not_lt] at hnt
  simp [convexMollifierGrad, hcond]

private noncomputable def radialClamp (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖v‖ ≤ ε / 2 then v else if ‖v‖ < ε then ((ε - ‖v‖) / ‖v‖) • v else 0

private lemma norm_radialClamp_sub_le_ordered {ε : ℝ} (hε : 0 < ε)
    {u v : EuclideanSpace ℝ (Fin d)} (huv : ‖u‖ ≤ ‖v‖) :
    ‖radialClamp ε u - radialClamp ε v‖ ≤ ‖u - v‖ := by
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm u v)
  have hrev : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
    have := abs_norm_sub_norm_le v u; rw [norm_sub_rev] at this; linarith [le_abs_self (‖v‖ - ‖u‖)]
  unfold radialClamp; split_ifs with ha1 hb1 hb2 ha2 hb2' <;> try linarith
  · have hb0 : 0 < ‖v‖ := by linarith
    have hsq : ‖u - ((ε - ‖v‖) / ‖v‖) • v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith) hb0), inner_smul_right, div_mul_cancel₀ _ (ne_of_gt hb0)]
      have hdiff : (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) -
          (‖u‖ ^ 2 - 2 * ((ε - ‖v‖) / ‖v‖ * ⟪u, v⟫_ℝ) + (ε - ‖v‖) ^ 2) =
          (2 * ‖v‖ - ε) * (ε - 2 * ⟪u, v⟫_ℝ / ‖v‖) := by field_simp [ne_of_gt hb0]; ring
      have hfac2 : 0 ≤ ε - 2 * ⟪u, v⟫_ℝ / ‖v‖ := by rw [sub_nonneg, div_le_iff₀ hb0]; nlinarith
      nlinarith
    nlinarith [norm_nonneg (u - ((ε - ‖v‖) / ‖v‖) • v), norm_nonneg (u - v)]
  · rw [sub_zero]; linarith
  · have ha0 : 0 < ‖u‖ := by linarith
    have hb0 : 0 < ‖v‖ := by linarith
    have hsq : ‖((ε - ‖u‖) / ‖u‖) • u - ((ε - ‖v‖) / ‖v‖) • v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) ha0),
        abs_of_pos (div_pos (by linarith) hb0), inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [div_mul_cancel₀ _ (ne_of_gt ha0), div_mul_cancel₀ _ (ne_of_gt hb0)]
      have hdiff : (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) -
          ((ε - ‖u‖) ^ 2 - 2 * ((ε - ‖u‖) / ‖u‖ * ((ε - ‖v‖) / ‖v‖ * ⟪u, v⟫_ℝ)) + (ε - ‖v‖) ^ 2) =
          2 * (‖u‖ * ‖v‖ - (ε - ‖u‖) * (ε - ‖v‖)) * (1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) := by
        field_simp [ne_of_gt ha0, ne_of_gt hb0]; ring
      have hfac1 : 0 ≤ ‖u‖ * ‖v‖ - (ε - ‖u‖) * (ε - ‖v‖) := by nlinarith
      have hfac2 : 0 ≤ 1 - ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by
        rw [sub_nonneg, div_le_one (mul_pos ha0 hb0)]; exact hcs
      linarith [mul_nonneg (by linarith : 0 ≤ 2 * (‖u‖ * ‖v‖ - (ε - ‖u‖) * (ε - ‖v‖))) hfac2]
    nlinarith [norm_nonneg (((ε - ‖u‖) / ‖u‖) • u - ((ε - ‖v‖) / ‖v‖) • v), norm_nonneg (u - v)]
  · have ha0 : 0 < ‖u‖ := by linarith
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) ha0),
      div_mul_cancel₀ _ (ne_of_gt ha0)]; linarith
  · rw [sub_self, norm_zero]; exact norm_nonneg _

section MollifierRegularity

variable {K : Set (EuclideanSpace ℝ (Fin d))}
variable (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
include hK_ne hK_closed hK_conv

/-- `convexMollifier K ε` is everywhere Fréchet differentiable with gradient
`convexMollifierGrad K ε`. -/
theorem hasFDerivAt_convexMollifier {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (convexMollifier K ε) (innerSL ℝ (convexMollifierGrad K ε x)) x := by
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := K)) with hr0 | hrpos
  · have hgrad0 : convexMollifierGrad K ε x = 0 := by simp [convexMollifierGrad, ← hr0]
    have hvalx : convexMollifier K ε x = 1 := by simp [convexMollifier, ← hr0, mollifierProfile]
    rw [hgrad0, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
      (lt_min (half_pos hε) (by positivity : 0 < c * ε ^ 2 / 2))] with h hh
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hh
    have hdist_le : Metric.infDist (x + h) K ≤ ‖h‖ := by
      have hlip := Metric.infDist_le_infDist_add_dist (x := x + h) (y := x) (s := K)
      rwa [← hr0, zero_add, dist_eq_norm, add_sub_cancel_left] at hlip
    have hdiv_le : Metric.infDist (x + h) K / ε ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hε (by norm_num : (0 : ℝ) < 2)]; linarith [hh.1]
    have hmol : convexMollifier K ε (x + h) - 1 = -(2 * (Metric.infDist (x + h) K / ε) ^ 2) := by
      unfold convexMollifier mollifierProfile; split_ifs with h1
      · rw [le_antisymm h1 (div_nonneg Metric.infDist_nonneg (le_of_lt hε))]; ring
      · ring
    simp only [hvalx, zero_apply, sub_zero, Real.norm_eq_abs, hmol, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2 * (Metric.infDist (x + h) K / ε) ^ 2)]
    have hsq := pow_le_pow_left₀ (div_nonneg Metric.infDist_nonneg (le_of_lt hε))
      (div_le_div_of_nonneg_right hdist_le (le_of_lt hε)) 2
    have h2 : 2 * (‖h‖ / ε) ^ 2 ≤ c * ‖h‖ := by
      rw [show 2 * (‖h‖ / ε) ^ 2 = (2 / ε ^ 2 * ‖h‖) * ‖h‖ by ring]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hε)]; linarith [hh.2]
    linarith
  · have hdiv : HasFDerivAt (fun y => Metric.infDist y K / ε)
        (ε⁻¹ • ((Metric.infDist x K)⁻¹ • innerSL ℝ (x - convexProj K x))) x := by
      convert (hasFDerivAt_infDist_of_pos hK_ne hK_closed hK_conv hrpos).const_smul ε⁻¹ using 1
      ext y; simp [div_eq_inv_mul]
    have hcomp := (hasDerivAt_mollifierProfile (Metric.infDist x K / ε)).comp_hasFDerivAt x hdiv
    change HasFDerivAt (mollifierProfile ∘ fun y => Metric.infDist y K / ε) _ x
    convert hcomp using 1; rw [smul_smul, smul_smul, ← map_smul]; congr 1
    unfold convexMollifierGrad mollifierProfileDeriv; dsimp only
    by_cases hge : ε ≤ Metric.infDist x K
    · have h1 : 1 ≤ Metric.infDist x K / ε := (one_le_div hε).mpr hge
      simp only [hge, or_true, ↓reduceIte, show ¬ Metric.infDist x K / ε ≤ 0 by linarith,
        show ¬ Metric.infDist x K / ε ≤ 1 / 2 by linarith]
      split_ifs with heq <;> [ (rw [le_antisymm heq h1]; simp) ; simp ]
    · push Not at hge
      simp only [not_le_of_gt hrpos, not_le_of_gt hge, or_self, ↓reduceIte,
        not_le_of_gt (div_pos hrpos hε)]
      by_cases hhalf : Metric.infDist x K ≤ ε / 2
      · have hhd : Metric.infDist x K / ε ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hε (by norm_num : (0 : ℝ) < 2)]; linarith
        simp only [hhalf, hhd, ↓reduceIte]; congr 1; field_simp [ne_of_gt hrpos, ne_of_gt hε]
      · push Not at hhalf
        have hhd : ¬ Metric.infDist x K / ε ≤ 1 / 2 := by
          rw [not_le, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hε]; linarith
        simp only [not_le_of_gt hhalf, hhd, (div_le_one hε).mpr (le_of_lt hge), ↓reduceIte]
        congr 1; field_simp [ne_of_gt hrpos, ne_of_gt hε]

/-- The gradient of `convexMollifier K ε` has norm bounded globally by `2 / ε`. -/
theorem norm_convexMollifierGrad_le {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    ‖convexMollifierGrad K ε x‖ ≤ 2 / ε := by
  unfold convexMollifierGrad; dsimp only
  have hnorm := norm_sub_convexProj_eq_infDist hK_ne hK_closed hK_conv x
  split_ifs with h1 h2
  · rw [norm_zero]; positivity
  · push Not at h1
    rw [norm_smul, hnorm, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
      div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hε) hε]; nlinarith [h1.1, h2]
  · push Not at h1 h2
    have hrpos : 0 < Metric.infDist x K := h1.1
    have hsub : 0 < ε - Metric.infDist x K := by linarith [h1.2]
    rw [norm_smul, hnorm, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
      show 4 / ε ^ 2 * ((ε - Metric.infDist x K) / Metric.infDist x K) * Metric.infDist x K =
        4 * (ε - Metric.infDist x K) / ε ^ 2 by field_simp [ne_of_gt hrpos, ne_of_gt hε],
      div_le_div_iff₀ (sq_pos_of_pos hε) hε]; nlinarith [h1.2, h2]

private lemma radialClamp_eq_neg_scaled_grad {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    radialClamp ε (x - convexProj K x) = -(ε ^ 2 / 4) • convexMollifierGrad K ε x := by
  unfold radialClamp convexMollifierGrad; dsimp only
  rw [norm_sub_convexProj_eq_infDist hK_ne hK_closed hK_conv x]
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := K)) with hr0 | hrpos
  · simp only [← hr0, le_refl, true_or, ↓reduceIte, smul_zero, show (0 : ℝ) ≤ ε / 2 by linarith]
    exact norm_eq_zero.mp (by rw [norm_sub_convexProj_eq_infDist hK_ne hK_closed hK_conv x, ← hr0])
  · by_cases h1 : Metric.infDist x K ≤ ε / 2
    · simp only [h1, not_le_of_gt hrpos, show ¬ ε ≤ Metric.infDist x K by linarith, or_self,
        ↓reduceIte, smul_smul]
      rw [show -(ε ^ 2 / 4) * -(4 / ε ^ 2) = 1 by field_simp [ne_of_gt hε], one_smul]
    · by_cases h2 : Metric.infDist x K < ε
      · simp only [h1, h2, not_le_of_gt hrpos, not_le_of_gt h2, or_self, ↓reduceIte, smul_smul]
        congr 1; field_simp [ne_of_gt hε]
      · simp only [h1, h2, not_lt.mp h2, or_true, ↓reduceIte, smul_zero]

/-- The gradient of `convexMollifier K ε` is globally Lipschitz with constant `4 / ε ^ 2`. -/
theorem norm_convexMollifierGrad_sub_le {ε : ℝ} (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖convexMollifierGrad K ε x - convexMollifierGrad K ε y‖ ≤ (4 / ε ^ 2) * ‖x - y‖ := by
  have hclamp : ‖radialClamp ε (x - convexProj K x) - radialClamp ε (y - convexProj K y)‖ ≤
      ‖(x - convexProj K x) - (y - convexProj K y)‖ := by
    rcases le_total ‖x - convexProj K x‖ ‖y - convexProj K y‖ with hxy | hyx
    · exact norm_radialClamp_sub_le_ordered hε hxy
    · rw [norm_sub_rev (radialClamp ε _), norm_sub_rev (x - convexProj K x)]
      exact norm_radialClamp_sub_le_ordered hε hyx
  have hrec : convexMollifierGrad K ε x - convexMollifierGrad K ε y =
      -(4 / ε ^ 2) • (radialClamp ε (x - convexProj K x) - radialClamp ε (y - convexProj K y)) := by
    rw [radialClamp_eq_neg_scaled_grad hK_ne hK_closed hK_conv hε x,
      radialClamp_eq_neg_scaled_grad hK_ne hK_closed hK_conv hε y, ← smul_sub, smul_smul,
      show -(4 / ε ^ 2) * -(ε ^ 2 / 4) = 1 by field_simp [ne_of_gt hε], one_smul]
  rw [hrec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (le_trans hclamp (norm_sub_convexProj_sub_le hK_ne hK_closed hK_conv x y)) (by positivity)

/-- The gradient `convexMollifierGrad K ε` is globally continuous. -/
@[fun_prop] theorem continuous_convexMollifierGrad {ε : ℝ} (hε : 0 < ε) :
    Continuous (convexMollifierGrad K ε) :=
  (lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    rw [Real.coe_toNNReal _ (by positivity)]
    simpa [dist_eq_norm] using norm_convexMollifierGrad_sub_le hK_ne hK_closed hK_conv hε x y :
      LipschitzWith (Real.toNNReal (4 / ε ^ 2)) (convexMollifierGrad K ε)).continuous

end MollifierRegularity

/-! ### Section 4: Layer-Cake Convexity and Probability Comparison -/

/-- Distance sublevel sets `{x | Metric.infDist x K ≤ r}` of a nonempty convex set are convex. -/
theorem convex_sublevel_infDist {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | Metric.infDist x K ≤ r} := by
  intro x hx y hy a b ha hb hab
  change Metric.infDist (a • x + b • y) K ≤ r
  have hx' : Metric.infDist x K ≤ r := hx; have hy' : Metric.infDist y K ≤ r := hy
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨u, hu, hxu⟩ := (Metric.infDist_lt_iff hK_ne).mp
    (lt_add_of_pos_right (Metric.infDist x K) hδ)
  obtain ⟨v, hv, hyv⟩ := (Metric.infDist_lt_iff hK_ne).mp
    (lt_add_of_pos_right (Metric.infDist y K) hδ)
  calc Metric.infDist (a • x + b • y) K
      ≤ dist (a • x + b • y) (a • u + b • v) :=
        Metric.infDist_le_dist_of_mem (hK_conv hu hv ha hb hab)
    _ = ‖a • (x - u) + b • (y - v)‖ := by rw [dist_eq_norm]; congr 1; module
    _ ≤ ‖a • (x - u)‖ + ‖b • (y - v)‖ := norm_add_le _ _
    _ = a * dist x u + b * dist y v := by
        simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, dist_eq_norm]
    _ ≤ a * (r + δ) + b * (r + δ) := by gcongr <;> linarith
    _ = r + δ := by rw [← add_mul, hab, one_mul]

/-- Every distance sublevel set `{x | Metric.infDist x K ≤ r}` is closed. -/
theorem isClosed_sublevel_infDist (K : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | Metric.infDist x K ≤ r} :=
  isClosed_le (Metric.continuous_infDist_pt K) continuous_const

/-- Superlevel sets `{x | lam ≤ convexMollifier K ε x}` (`lam ∈ (0, 1]`) are convex. -/
theorem convex_superlevel_convexMollifier {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | lam ≤ convexMollifier K ε x} := by
  let rlam : ℝ :=
    if 1 / 2 ≤ lam then ε * Real.sqrt ((1 - lam) / 2) else ε * (1 - Real.sqrt (lam / 2))
  have heq : {x : EuclideanSpace ℝ (Fin d) | lam ≤ convexMollifier K ε x} =
      {x : EuclideanSpace ℝ (Fin d) | Metric.infDist x K ≤ rlam} := by
    ext x; change lam ≤ mollifierProfile (Metric.infDist x K / ε) ↔ Metric.infDist x K ≤ rlam
    set t := Metric.infDist x K / ε
    have ht0 : 0 ≤ t := div_nonneg Metric.infDist_nonneg (le_of_lt hε)
    have hdiv_iff : ∀ s : ℝ, Metric.infDist x K ≤ ε * s ↔ t ≤ s := fun s => by
      rw [show t = Metric.infDist x K / ε from rfl, div_le_iff₀ hε, mul_comm]
    by_cases hhalf : 1 / 2 ≤ lam
    · have hs0 := Real.sqrt_nonneg ((1 - lam) / 2)
      have hs_le : Real.sqrt ((1 - lam) / 2) ≤ 1 / 2 :=
        (Real.sqrt_le_sqrt (by linarith [hlam.2])).trans_eq (Real.sqrt_sq (by norm_num))
      have hsq_eq := Real.sq_sqrt (by linarith [hlam.2] : 0 ≤ (1 - lam) / 2)
      simp only [rlam, hhalf, ↓reduceIte, hdiv_iff]; constructor
      · intro h; by_contra hgt; push Not at hgt
        unfold mollifierProfile at h; split_ifs at h <;> nlinarith
      · intro ht; unfold mollifierProfile; split_ifs <;> nlinarith [hlam.2]
    · push Not at hhalf
      have hs0 := Real.sqrt_nonneg (lam / 2)
      have hs_lt : Real.sqrt (lam / 2) < 1 / 2 :=
        (Real.sqrt_lt_sqrt (by linarith [hlam.1]) (by linarith)).trans_eq
          (Real.sqrt_sq (by norm_num))
      have hsq_eq := Real.sq_sqrt (by linarith [hlam.1] : 0 ≤ lam / 2)
      simp only [rlam, not_le_of_gt hhalf, ↓reduceIte, hdiv_iff]; constructor
      · intro h; by_contra hgt; push Not at hgt
        unfold mollifierProfile at h; split_ifs at h <;> nlinarith [hlam.1]
      · intro ht; unfold mollifierProfile; split_ifs <;> nlinarith [hlam.2]
  rw [heq]; exact convex_sublevel_infDist hK_ne hK_conv rlam

/-- Every superlevel set `{x | lam ≤ convexMollifier K ε x}` is closed. -/
theorem isClosed_superlevel_convexMollifier (K : Set (EuclideanSpace ℝ (Fin d))) (ε lam : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | lam ≤ convexMollifier K ε x} :=
  isClosed_le continuous_const (continuous_convexMollifier K ε)

private lemma integral_eq_setIntegral_measureReal_Ioc
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_Icc : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∫ x, g x ∂μ = ∫ t in Set.Ioc (0 : ℝ) 1, μ.real {x | t ≤ g x} ∂volume := by
  have hg_nn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun x => (hg_Icc x).1
  have hrestrict : ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t ≤ g x} =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {x | t ≤ g x} := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ht => if h : t ≤ 1 then Or.inl ⟨ht, h⟩ else Or.inr (not_le.mp h),
        fun h => h.elim And.left fun h1 => lt_trans zero_lt_one h1⟩
    rw [hsplit, lintegral_union measurableSet_Ioi
        (Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, Set.mem_Ioi.mp h2]),
      setLIntegral_eq_zero measurableSet_Ioi fun t ht => by
        have hempty : {x | t ≤ g x} = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
          not_le_of_gt (lt_of_le_of_lt (hg_Icc x).2 ht) hx
        simp [hempty], add_zero]
  have hanti : Antitone (fun t : ℝ => μ.real {x | t ≤ g x}) :=
    fun _ _ ht => measureReal_mono fun _ hx => le_trans ht hx
  have hcongr : ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {x | t ≤ g x} =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (μ.real {x | t ≤ g x}) :=
    setLIntegral_congr_fun measurableSet_Ioc fun _ _ => by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [integral_eq_lintegral_of_nonneg_ae hg_nn hg_cont.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_le μ hg_nn hg_cont.aemeasurable, hrestrict, hcongr,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      hanti.measurable.aestronglyMeasurable]

/-- **Layer-Cake Convex Probability Comparison**: if two Borel probability measures `μ` and `ν`
on `ℝ^d` differ by at most `D` on every measurable convex set, then the expectations of any
affine composition `x ↦ convexMollifier K ε (a • x + c)` differ by at most `D`. -/
theorem abs_integral_convexMollifier_sub_le
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    {ε : ℝ} (hε : 0 < ε)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ℝ} (hbound : ∀ C : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ C → MeasurableSet C →
      |μ.real C - ν.real C| ≤ D)
    (a : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    |∫ x, convexMollifier K ε (a • x + c) ∂μ - ∫ x, convexMollifier K ε (a • x + c) ∂ν| ≤ D := by
  let aff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => a • x + c
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => convexMollifier K ε (aff x)
  have haff_cont : Continuous aff := by fun_prop
  have hg_cont : Continuous g := (continuous_convexMollifier K ε).comp haff_cont
  have hg_Icc : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => convexMollifier_mem_Icc K ε (aff x)
  have hint : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      IntegrableOn (fun t : ℝ => ρ.real {x | t ≤ g x}) (Set.Ioc 0 1) volume := fun ρ _ =>
    Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
      (Antitone.measurable fun _ _ ht => measureReal_mono fun _ hx =>
        le_trans ht hx).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_eq_setIntegral_measureReal_Ioc μ hg_cont hg_Icc,
    integral_eq_setIntegral_measureReal_Ioc ν hg_cont hg_Icc, ← integral_sub (hint μ) (hint ν)]
  calc |∫ t in Set.Ioc (0 : ℝ) 1, (μ.real {x | t ≤ g x} - ν.real {x | t ≤ g x}) ∂volume|
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1, |μ.real {x | t ≤ g x} - ν.real {x | t ≤ g x}| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, D ∂volume := by
        refine setIntegral_mono_on ((hint μ).sub (hint ν)).abs
          (integrableOn_const (C := D) (hs := by simp)) measurableSet_Ioc fun t ht => ?_
        have hconv_A : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | t ≤ g x} := fun x hx y hy p q
            hp hq hpq => by
          change t ≤ convexMollifier K ε (a • (p • x + q • y) + c)
          rw [show a • (p • x + q • y) + c = p • (a • x + c) + q • (a • y + c) by
            calc a • (p • x + q • y) + c
                = p • (a • x) + q • (a • y) + (p + q) • c := by
                  rw [smul_add, smul_comm a p x, smul_comm a q y, hpq, one_smul]
              _ = p • (a • x + c) + q • (a • y + c) := by rw [add_smul, smul_add, smul_add]; abel]
          exact convex_superlevel_convexMollifier hK_ne hK_conv hε ht hx hy hp hq hpq
        exact hbound _ hconv_A
          ((isClosed_superlevel_convexMollifier K ε t).preimage haff_cont).measurableSet
    _ = D := by simp [Measure.real, Real.volume_Ioc]

/-! ### Private Non-Degenerate Witness on the Unit Disk in `ℝ^2` -/

private example :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 / 2 : ℝ)
    let x₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 : ℝ)
    convexMollifier K 1 0 = 1 ∧ convexMollifier K 1 x₁ = 1 / 2 ∧
      convexMollifier K 1 x₂ = 0 ∧ ‖convexMollifierGrad K 1 x₁‖ = 2 := by
  intro K x₁ x₂
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hK_closed : IsClosed K := Metric.isClosed_closedBall
  have hK_conv : Convex ℝ K := convex_closedBall 0 1
  have hnorm₁ : ‖x₁‖ = 3 / 2 := by simp [x₁, PiLp.norm_single]
  have hnorm₂ : ‖x₂‖ = 3 := by simp [x₂, PiLp.norm_single]
  have hlow : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ - 1 ≤ Metric.infDist x K := fun x =>
    (Metric.le_infDist hK_ne).mpr fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [dist_eq_norm]; linarith [norm_sub_norm_le x w]
  have hdist₁ : Metric.infDist x₁ K = 1 / 2 := le_antisymm (by
    calc Metric.infDist x₁ K
        ≤ dist x₁ (EuclideanSpace.single 0 (1 : ℝ)) := Metric.infDist_le_dist_of_mem (by
          simp [K, Metric.mem_closedBall, dist_zero_right, PiLp.norm_single])
      _ = ‖EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)‖ := by
          rw [dist_eq_norm]; congr 1; ext i; fin_cases i <;> simp [x₁]; norm_num
      _ = 1 / 2 := by simp [PiLp.norm_single]) (by linarith [hlow x₁])
  refine ⟨convexMollifier_eq_one_of_mem (Metric.mem_closedBall_self (by norm_num)), ?_, ?_, ?_⟩
  · unfold convexMollifier mollifierProfile; rw [hdist₁, div_one]; norm_num
  · exact convexMollifier_eq_zero_of_notMem_thickening hK_ne one_pos
      (by rw [Metric.mem_thickening_iff_infDist_lt hK_ne, not_lt]; linarith [hlow x₂])
  · unfold convexMollifierGrad; dsimp only; rw [hdist₁, ite_eq_right (by norm_num),
      ite_eq_left (by norm_num), norm_smul,
      norm_sub_convexProj_eq_infDist hK_ne hK_closed hK_conv x₁, hdist₁]; norm_num

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.ConvexDistanceMollifier
