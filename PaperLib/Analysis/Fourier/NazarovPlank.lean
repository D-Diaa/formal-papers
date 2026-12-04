module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Nazarov's Bang-Lemma Coefficient Theorem

Smooth convex potentials $\Phi_r$, the finite-indexed and countable-series Nazarov Bang-lemma
coefficient theorems for Bessel sequences with uniform $L^q$ lower bounds ($2 \le p \le \infty$),
and orthogonal Rademacher non-vacuity and sharpness witnesses.

## Main declarations

* `Fourier.nazarovPotentialDeriv`, `Fourier.nazarovPotential`,
  `Fourier.hasDerivAt_nazarovPotentialDeriv`, `Fourier.hasDerivAt_nazarovPotential`,
  `Fourier.nazarovPotential_sub_eq_taylor`, `Fourier.nazarovPotential_nonneg`,
  `Fourier.nazarovPotential_le_sq_div_two`, `Fourier.abs_nazarovPotential_sub_le`,
  `Fourier.abs_nazarovPotentialDeriv_le`: smooth convex potential $\Phi_r$ ($0 \le r \le 1/2$).
* `Fourier.nazarov_coefficient_finset`, `Fourier.nazarov_coefficient_fintype`,
  `Fourier.nazarov_coefficient_fintype_top`, `Fourier.nazarov_coefficient_nat`: finite-indexed,
  $L^\infty$, and countable-series Nazarov coefficient theorems.
* `Fourier.rademacherTwoCoordMeasure`, `Fourier.rademacherTwoCoord`,
  `Fourier.nazarov_rademacher_witness`, `Fourier.nazarov_zero_functional_counterexample`:
  orthogonal Rademacher witness and zero-functional sharpness counterexample.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Fourier

/-! ### 1. Smooth convex potential $\Phi_r$ and analytic estimates -/

section Potential

/-- First derivative $\Phi_r'(x) = \int_0^x (1 + t^2)^{2r - 1}\,\mathrm{d}t$ of Nazarov's
smooth convex potential $\Phi_r$. -/
def nazarovPotentialDeriv (r x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (1 + t ^ 2) ^ (2 * r - 1)

/-- Definitional unfolding of `Fourier.nazarovPotentialDeriv`. -/
theorem nazarovPotentialDeriv_def (r x : ℝ) :
    nazarovPotentialDeriv r x = ∫ t in (0 : ℝ)..x, (1 + t ^ 2) ^ (2 * r - 1) := rfl

/-- Nazarov's smooth convex potential $\Phi_r(x) = \int_0^x \Phi_r'(y)\,\mathrm{d}y$. -/
def nazarovPotential (r x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, nazarovPotentialDeriv r y

/-- Definitional unfolding of `Fourier.nazarovPotential`. -/
theorem nazarovPotential_def (r x : ℝ) :
    nazarovPotential r x = ∫ y in (0 : ℝ)..x, nazarovPotentialDeriv r y := rfl

@[simp] theorem nazarovPotentialDeriv_zero (r : ℝ) : nazarovPotentialDeriv r 0 = 0 := by
  simp [nazarovPotentialDeriv_def]

@[simp] theorem nazarovPotential_zero (r : ℝ) : nazarovPotential r 0 = 0 := by
  simp [nazarovPotential_def]

/-- Exact linear derivative evaluation $\Phi_{1/2}'(x) = x$. -/
theorem nazarovPotentialDeriv_one_half (x : ℝ) : nazarovPotentialDeriv (1 / 2) x = x := by
  simp [nazarovPotentialDeriv_def]

/-- Exact quadratic evaluation $\Phi_{1/2}(x) = x^2 / 2$. -/
theorem nazarovPotential_one_half (x : ℝ) : nazarovPotential (1 / 2) x = x ^ 2 / 2 := by
  rw [nazarovPotential_def]; simp_rw [nazarovPotentialDeriv_one_half]; simp

private lemma continuous_one_add_sq_rpow (r : ℝ) :
    Continuous (fun t : ℝ ↦ (1 + t ^ 2) ^ (2 * r - 1)) :=
  Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)

/-- Derivative of `nazarovPotentialDeriv r` at every `x : ℝ`:
$\frac{\mathrm{d}}{\mathrm{d}x}\Phi_r'(x) = (1 + x^2)^{2r - 1}$. -/
theorem hasDerivAt_nazarovPotentialDeriv (r x : ℝ) :
    HasDerivAt (nazarovPotentialDeriv r) ((1 + x ^ 2) ^ (2 * r - 1)) x :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_one_add_sq_rpow r).intervalIntegrable 0 x)
    ((continuous_one_add_sq_rpow r).stronglyMeasurableAtFilter _ _)
    (continuous_one_add_sq_rpow r).continuousAt

/-- Continuity of `nazarovPotentialDeriv r`. -/
theorem continuous_nazarovPotentialDeriv (r : ℝ) : Continuous (nazarovPotentialDeriv r) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_nazarovPotentialDeriv r x).continuousAt

/-- Derivative of `nazarovPotential r` at every `x : ℝ`:
$\frac{\mathrm{d}}{\mathrm{d}x}\Phi_r(x) = \Phi_r'(x)$. -/
theorem hasDerivAt_nazarovPotential (r x : ℝ) :
    HasDerivAt (nazarovPotential r) (nazarovPotentialDeriv r x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_nazarovPotentialDeriv r).intervalIntegrable 0 x)
    ((continuous_nazarovPotentialDeriv r).stronglyMeasurableAtFilter _ _)
    (continuous_nazarovPotentialDeriv r).continuousAt

/-- Continuity of `nazarovPotential r`. -/
theorem continuous_nazarovPotential (r : ℝ) : Continuous (nazarovPotential r) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_nazarovPotential r x).continuousAt

@[simp] theorem nazarovPotentialDeriv_neg (r x : ℝ) :
    nazarovPotentialDeriv r (-x) = -nazarovPotentialDeriv r x := by
  have h := intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ (1 + t ^ 2) ^ (2 * r - 1)) (a := 0) (b := x)
  simp only [neg_zero, neg_sq] at h
  rw [nazarovPotentialDeriv_def, nazarovPotentialDeriv_def, intervalIntegral.integral_symm, ← h]

@[simp] theorem nazarovPotential_neg (r x : ℝ) :
    nazarovPotential r (-x) = nazarovPotential r x := by
  have h := intervalIntegral.integral_comp_neg (nazarovPotentialDeriv r) (a := (0 : ℝ)) (b := x)
  simp only [neg_zero, nazarovPotentialDeriv_neg, intervalIntegral.integral_neg] at h
  rw [nazarovPotential_def, nazarovPotential_def, intervalIntegral.integral_symm, ← h, neg_neg]

@[simp] theorem nazarovPotential_abs (r x : ℝ) : nazarovPotential r |x| = nazarovPotential r x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, nazarovPotential_neg]

/-- Nonnegativity of `nazarovPotentialDeriv r x` for `0 ≤ x`. -/
theorem nazarovPotentialDeriv_nonneg_of_nonneg (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ nazarovPotentialDeriv r x :=
  nazarovPotentialDeriv_def r x ▸ intervalIntegral.integral_nonneg hx fun _ _ ↦ by positivity

/-- Identity `|Φ_r'(x)| = Φ_r'(|x|)`. -/
theorem abs_nazarovPotentialDeriv_eq (r x : ℝ) :
    |nazarovPotentialDeriv r x| = nazarovPotentialDeriv r |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (nazarovPotentialDeriv_nonneg_of_nonneg r hx)]
  · rw [abs_of_nonpos hx, ← neg_neg x, nazarovPotentialDeriv_neg, neg_neg, abs_neg,
      abs_of_nonneg (nazarovPotentialDeriv_nonneg_of_nonneg r (neg_nonneg.mpr hx))]

/-- Nonnegativity of `nazarovPotential r x` for all `x : ℝ`. -/
theorem nazarovPotential_nonneg (r x : ℝ) : 0 ≤ nazarovPotential r x :=
  nazarovPotential_abs r x ▸ nazarovPotential_def r |x| ▸ intervalIntegral.integral_nonneg
    (abs_nonneg x) fun _ hy ↦ nazarovPotentialDeriv_nonneg_of_nonneg r hy.1

/-- Linear pointwise bound `|Φ_r'(x)| ≤ |x|` when `r ≤ 1 / 2`. -/
theorem abs_nazarovPotentialDeriv_le_abs {r : ℝ} (hr : r ≤ 1 / 2) (x : ℝ) :
    |nazarovPotentialDeriv r x| ≤ |x| := by
  rw [abs_nazarovPotentialDeriv_eq, nazarovPotentialDeriv_def]
  refine (intervalIntegral.integral_mono_on (abs_nonneg x)
    ((continuous_one_add_sq_rpow r).intervalIntegrable _ _) intervalIntegrable_const fun t _ ↦
      (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg t]) (by linarith)).trans_eq
        (Real.one_rpow _)).trans_eq (by simp)

/-- Quadratic upper bound `Φ_r(x) ≤ x^2 / 2` when `r ≤ 1 / 2`. -/
theorem nazarovPotential_le_sq_div_two {r : ℝ} (hr : r ≤ 1 / 2) (x : ℝ) :
    nazarovPotential r x ≤ x ^ 2 / 2 := by
  rw [← nazarovPotential_abs, nazarovPotential_def]
  refine (intervalIntegral.integral_mono_on (abs_nonneg x)
    ((continuous_nazarovPotentialDeriv r).intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _) fun y hy ↦ (le_abs_self _).trans
      ((abs_nazarovPotentialDeriv_le_abs hr y).trans_eq (abs_of_nonneg hy.1))).trans_eq
    (by simp [sq_abs])

/-- Lipschitz-type bound `|Φ_r(x) - Φ_r(y)| ≤ (|x| + |y|) * |x - y|` when `r ≤ 1 / 2`. -/
theorem abs_nazarovPotential_sub_le {r : ℝ} (hr : r ≤ 1 / 2) (x y : ℝ) :
    |nazarovPotential r x - nazarovPotential r y| ≤ (|x| + |y|) * |x - y| := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  have hlt : min x y < max x y := min_lt_max.mpr hne
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (nazarovPotential r)
    (nazarovPotentialDeriv r) hlt (continuous_nazarovPotential r).continuousOn
    fun z _ ↦ hasDerivAt_nazarovPotential r z
  have hdiff : nazarovPotential r x - nazarovPotential r y =
      nazarovPotentialDeriv r ξ * (x - y) := by
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    rcases le_total x y with h | h <;> [rw [min_eq_left h, max_eq_right h] at hslope;
      rw [min_eq_right h, max_eq_left h] at hslope] <;> linarith
  have hξabs : |ξ| ≤ |x| + |y| := abs_le.mpr
    ⟨(le_min (by linarith [neg_abs_le x, abs_nonneg y])
      (by linarith [neg_abs_le y, abs_nonneg x])).trans hξ.1.le,
     hξ.2.le.trans (max_le (by linarith [le_abs_self x, abs_nonneg y])
      (by linarith [le_abs_self y, abs_nonneg x]))⟩
  rw [hdiff, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_nazarovPotentialDeriv_le_abs hr ξ).trans hξabs)
    (abs_nonneg _)

/-- Second-order Taylor MVT identity for `nazarovPotential r`:
there exists `ξ ∈ uIcc x y` such that
$\Phi_r(x) - \Phi_r(y) = \Phi_r'(x)(x - y) - \frac{1}{2}(1 + \xi^2)^{2r - 1}(x - y)^2$. -/
theorem nazarovPotential_sub_eq_taylor (r x y : ℝ) :
    ∃ ξ ∈ Set.uIcc x y,
      nazarovPotential r x - nazarovPotential r y =
        nazarovPotentialDeriv r x * (x - y) -
          (1 / 2) * (1 + ξ ^ 2) ^ (2 * r - 1) * (x - y) ^ 2 := by
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨x, Set.left_mem_uIcc, by simp⟩
  let h : ℝ → ℝ := fun t ↦
    nazarovPotential r y - nazarovPotential r t - nazarovPotentialDeriv r t * (y - t)
  let g : ℝ → ℝ := fun t ↦ (y - t) ^ 2
  have hh : ∀ t, HasDerivAt h (-((1 + t ^ 2) ^ (2 * r - 1) * (y - t))) t := fun t ↦
    (((hasDerivAt_const t _).sub (hasDerivAt_nazarovPotential r t)).sub
      ((hasDerivAt_nazarovPotentialDeriv r t).mul ((hasDerivAt_const t y).sub
        (hasDerivAt_id' t)))).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hg : ∀ t, HasDerivAt g (-2 * (y - t)) t := fun t ↦
    (((hasDerivAt_const t y).sub (hasDerivAt_id' t)).pow 2).congr_deriv (by simp)
  obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h _ (min_lt_max.mpr hne)
    (continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt).continuousOn (fun t _ ↦ hh t) g
    _ (continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt).continuousOn (fun t _ ↦ hg t)
  have hξne : y - ξ ≠ 0 := by
    rcases le_total x y with hxy | hyx <;>
      [rw [min_eq_left hxy, max_eq_right hxy] at hξ;
        rw [min_eq_right hyx, max_eq_left hyx] at hξ] <;> linarith [hξ.1, hξ.2]
  have hratio' : h x * (-2 * (y - ξ)) = g x * -((1 + ξ ^ 2) ^ (2 * r - 1) * (y - ξ)) := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy] at hratio
      have h1 := hratio.symm; simp only [h, g, sub_self, mul_zero, zero_sub] at h1; linarith
    · rw [min_eq_right hyx, max_eq_left hyx] at hratio
      simp only [h, g, sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at hratio ⊢; linarith
  have hx_eq : h x = (1 / 2) * (1 + ξ ^ 2) ^ (2 * r - 1) * (y - x) ^ 2 :=
    mul_right_cancel₀ (mul_ne_zero two_ne_zero hξne) (by simp only [g] at hratio'; linarith)
  refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
  simp only [h] at hx_eq; linarith [show (y - x) ^ 2 = (x - y) ^ 2 by ring]

/-- Key Hölder-type growth bound for `nazarovPotentialDeriv`:
for `0 ≤ r ≤ 1 / 2` and `x : ℝ`, $|\Phi_r'(x)| \le (\pi / 2)^{1 - 2r} |x|^{2r}$. -/
theorem abs_nazarovPotentialDeriv_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (x : ℝ) :
    |nazarovPotentialDeriv r x| ≤ (Real.pi / 2) ^ (1 - 2 * r) * |x| ^ (2 * r) := by
  rw [abs_nazarovPotentialDeriv_eq]
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp only [mul_zero, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, zero_sub,
      nazarovPotentialDeriv_def, show (fun t : ℝ ↦ (1 + t ^ 2) ^ (-1 : ℝ)) = fun t ↦ (1 + t ^ 2)⁻¹
        from funext fun _ ↦ Real.rpow_neg_one _, integral_inv_one_add_sq, Real.arctan_zero]
    exact (Real.arctan_lt_pi_div_two _).le
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · rw [nazarovPotentialDeriv_one_half]; simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (by linarith : 2 * r ≠ 0)]
  have hu : 0 < |x| := abs_pos.mpr hx
  let P : ℝ := (2 * r)⁻¹; let Q : ℝ := (1 - 2 * r)⁻¹
  have hPQ : P.HolderConjugate Q := Real.holderConjugate_iff.mpr
    ⟨by rw [one_lt_inv₀ (by linarith)]; linarith, by simp only [P, Q, inv_inv]; ring⟩
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 |x|)
  have hfin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hg : MemLp (fun t : ℝ ↦ (1 + t ^ 2) ^ (2 * r - 1)) (ENNReal.ofReal Q) ν :=
    MemLp.of_bound (continuous_one_add_sq_rpow r).aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg t])
        (by linarith)).trans_eq (Real.one_rpow _))
  have hint1 : (∫ t in Set.Ioc 0 |x|, (1 : ℝ) ^ P) ^ (1 / P) = |x| ^ (2 * r) := by
    simp [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal hu.le, P]
  have hint2 : (∫ t in Set.Ioc 0 |x|, ((1 + t ^ 2) ^ (2 * r - 1)) ^ Q) ^ (1 / Q) ≤
      (Real.pi / 2) ^ (1 - 2 * r) := by
    have hfn : ∀ t : ℝ, ((1 + t ^ 2) ^ (2 * r - 1)) ^ Q = (1 + t ^ 2)⁻¹ := fun t ↦ by
      rw [← Real.rpow_mul (by positivity), show (2 * r - 1) * Q = -1 by
        simp only [Q]; field_simp [(by linarith : 1 - 2 * r ≠ 0)]; ring, Real.rpow_neg_one]
    simp_rw [hfn]; rw [← intervalIntegral.integral_of_le hu.le, integral_inv_one_add_sq,
      Real.arctan_zero, sub_zero, show (1 : ℝ) / Q = 1 - 2 * r by simp [Q]]
    exact Real.rpow_le_rpow (Real.arctan_nonneg.mpr hu.le) (Real.arctan_lt_pi_div_two _).le
      (by linarith)
  rw [nazarovPotentialDeriv_def, intervalIntegral.integral_of_le hu.le,
    show ∫ t in Set.Ioc 0 |x|, (1 + t ^ 2) ^ (2 * r - 1) =
      ∫ t in Set.Ioc 0 |x|, (1 : ℝ) * (1 + t ^ 2) ^ (2 * r - 1) by simp]
  refine ((integral_mul_le_Lp_mul_Lq_of_nonneg hPQ (ae_of_all _ fun _ ↦ zero_le_one)
    (ae_of_all _ fun t ↦ by positivity) (memLp_const 1) hg).trans ?_).trans_eq (mul_comm _ _)
  exact hint1 ▸ mul_le_mul_of_nonneg_left hint2 (by positivity)

end Potential

/-! ### 2. Core $L^2 \to L^p$ potential bounds and Bang-lemma extraction -/

section Extraction

private lemma enorm_rpow_two (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [← ofReal_norm x, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (by norm_num)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma r_bounds_of_two_le {p : ℝ≥0∞} (hp : 2 ≤ p) :
    0 ≤ (p⁻¹).toReal ∧ (p⁻¹).toReal ≤ 1 / 2 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hinv : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp
  simpa using (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (by simp) hinv) (by simp)).mpr hinv

private lemma one_sub_two_mul_r_eq {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (hp : 2 ≤ p) :
    1 - 2 * (p⁻¹).toReal = 2 / q.toReal - 1 := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
  have hinvsum : (p⁻¹).toReal + (q⁻¹).toReal = 1 := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top (by simp) (ENNReal.inv_le_inv.mpr hp))
      (ENNReal.inv_ne_top.mpr hq0), hpq.inv_add_inv_eq_one, ENNReal.toReal_one]
  rw [ENNReal.toReal_inv, ENNReal.toReal_inv] at hinvsum
  rw [ENNReal.toReal_inv, div_eq_mul_inv]; linarith

private lemma lintegral_enorm_sq_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (hf1 : eLpNorm f 2 μ ≤ 1) :
    ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ ≤ 1 := by
  have h2 : eLpNorm f 2 μ = (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
      ENNReal.toReal_ofNat]
  exact (by rw [← ENNReal.rpow_mul]; norm_num :
    ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ = ((∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ▸
    (ENNReal.rpow_le_rpow (h2 ▸ hf1) (by norm_num)).trans_eq (by simp)

private lemma memLp_nazarovPotentialDeriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp : 2 ≤ p) {f : Ω → ℝ} (hf : MemLp f 2 μ) (hf1 : eLpNorm f 2 μ ≤ 1) :
    let r := (p⁻¹).toReal
    MemLp (fun ω ↦ nazarovPotentialDeriv r (f ω)) p μ ∧
      eLpNorm (fun ω ↦ nazarovPotentialDeriv r (f ω)) p μ ≤
        ENNReal.ofReal ((Real.pi / 2) ^ (1 - 2 * r)) := by
  intro r; have ⟨hr0, hr1⟩ := r_bounds_of_two_le hp
  set g : Ω → ℝ := fun ω ↦ nazarovPotentialDeriv r (f ω)
  have hae : AEStronglyMeasurable g μ :=
    (continuous_nazarovPotentialDeriv r).comp_aestronglyMeasurable hf.aestronglyMeasurable
  set C : ℝ := (Real.pi / 2) ^ (1 - 2 * r); have hC0 : 0 ≤ C := by positivity
  by_cases hptop : p = ⊤
  · subst hptop
    have hb : ∀ ω, ‖g ω‖ ≤ C := fun ω ↦ by
      rw [Real.norm_eq_abs]; simpa [g, r, C] using abs_nazarovPotentialDeriv_le hr0 hr1 (f ω)
    exact ⟨memLp_top_of_bound hae C (ae_of_all _ hb),
      (eLpNorm_le_of_ae_bound hae (ae_of_all _ hb)).trans_eq (by simp)⟩
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp_mul_r : 2 * r * p.toReal = 2 := by
    rw [show r = p.toReal⁻¹ by simp [r, ENNReal.toReal_inv], mul_assoc,
      inv_mul_cancel₀ hpr_pos.ne', mul_one]
  have hpt : ∀ ω, ‖g ω‖ₑ ^ p.toReal ≤ ENNReal.ofReal C ^ p.toReal * ‖f ω‖ₑ ^ (2 : ℝ) := fun ω ↦ by
    have h2 : ‖g ω‖ₑ ≤ ENNReal.ofReal C * ‖f ω‖ₑ ^ (2 * r) :=
      calc ‖g ω‖ₑ = ENNReal.ofReal |g ω| := by rw [← ofReal_norm, Real.norm_eq_abs]
        _ ≤ ENNReal.ofReal (C * |f ω| ^ (2 * r)) :=
            ENNReal.ofReal_le_ofReal (abs_nazarovPotentialDeriv_le hr0 hr1 (f ω))
        _ = ENNReal.ofReal C * ‖f ω‖ₑ ^ (2 * r) := by
            rw [ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
              (by linarith), ← Real.norm_eq_abs, ofReal_norm]
    calc ‖g ω‖ₑ ^ p.toReal ≤ (ENNReal.ofReal C * ‖f ω‖ₑ ^ (2 * r)) ^ p.toReal :=
          ENNReal.rpow_le_rpow h2 hpr_pos.le
      _ = ENNReal.ofReal C ^ p.toReal * ‖f ω‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le, ← ENNReal.rpow_mul, hp_mul_r]
  have he : eLpNorm g p μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hae]
    have he_pow : ∫⁻ ω, ‖g ω‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal C ^ p.toReal :=
      (lintegral_mono hpt).trans ((lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le ENNReal.ofReal_ne_top)).trans_le
        ((mul_le_mul_of_nonneg_left (lintegral_enorm_sq_le_one hf hf1) (by positivity)).trans_eq
          (mul_one _)))
    exact (ENNReal.rpow_le_rpow he_pow (by positivity)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one])
  exact ⟨he.trans_lt ENNReal.ofReal_lt_top, he⟩

private lemma integrable_nazarovPotential_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : r ≤ 1 / 2) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ nazarovPotential r (f ω)) μ :=
  (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).div_const 2).mono'
    ((continuous_nazarovPotential r).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (nazarovPotential_nonneg r _)).trans_le
      (nazarovPotential_le_sq_div_two hr (f ω)))

private lemma integral_sq_le_one_of_eLpNorm_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (hf1 : eLpNorm f 2 μ ≤ 1) :
    ∫ ω, f ω ^ 2 ∂μ ≤ 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((hf.aestronglyMeasurable.pow 2).mono_ac Measure.AbsolutelyContinuous.rfl)]
  simp_rw [← enorm_rpow_two]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using lintegral_enorm_sq_le_one hf hf1)

private lemma integrable_weight_mul_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : 2 * r - 1 ≤ 0) {ψ f_bar f_j : Ω → ℝ}
    (hψ2 : MemLp ψ 2 μ) (hfb : MemLp f_bar 2 μ) (hfj : MemLp f_j 2 μ) :
    Integrable (fun ω ↦ (1 + f_bar ω ^ 2 + f_j ω ^ 2) ^ (2 * r - 1) * ψ ω ^ 2) μ :=
  ((memLp_two_iff_integrable_sq hψ2.aestronglyMeasurable).mp hψ2).mono'
    ((((aestronglyMeasurable_const.add (hfb.aestronglyMeasurable.pow 2)).add
      (hfj.aestronglyMeasurable.pow 2)).aemeasurable.pow_const _).aestronglyMeasurable.mul
      (hψ2.aestronglyMeasurable.pow 2)) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) ((Real.rpow_le_rpow_of_nonpos zero_lt_one
        (by linarith [sq_nonneg (f_bar ω), sq_nonneg (f_j ω)]) hr).trans_eq (Real.one_rpow _)))

private lemma nazarov_holder_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {β : ℝ} (hβ : 0 < β) {ψ f_bar f_j : Ω → ℝ}
    (hψ2 : MemLp ψ 2 μ) (hψq : ENNReal.ofReal β ≤ eLpNorm ψ q μ)
    (hfb : MemLp f_bar 2 μ) (hfb1 : eLpNorm f_bar 2 μ ≤ 1)
    (hfj : MemLp f_j 2 μ) (hfj1 : eLpNorm f_j 2 μ ≤ 1) :
    (3 : ℝ) ^ (2 * (p⁻¹).toReal - 1) * β ^ 2 ≤
      ∫ ω, (1 + f_bar ω ^ 2 + f_j ω ^ 2) ^ (2 * (p⁻¹).toReal - 1) * ψ ω ^ 2 ∂μ := by
  set r := (p⁻¹).toReal; have ⟨_, hr1⟩ := r_bounds_of_two_le hp
  have hr2 : 2 * r - 1 ≤ 0 := by linarith
  set G : Ω → ℝ := fun ω ↦ f_bar ω ^ 2 + f_j ω ^ 2
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω ↦ by positivity
  have hfb2 := (memLp_two_iff_integrable_sq hfb.aestronglyMeasurable).mp hfb
  have hfj2 := (memLp_two_iff_integrable_sq hfj.aestronglyMeasurable).mp hfj
  have hG_int : Integrable G μ := hfb2.add hfj2
  have hG_bound : ∫ ω, 1 + G ω ∂μ ≤ 3 := by
    rw [integral_add (integrable_const 1) hG_int, integral_const, smul_eq_mul, Measure.real_def,
      measure_univ, ENNReal.toReal_one, mul_one, integral_add hfb2 hfj2]
    linarith [integral_sq_le_one_of_eLpNorm_le_one hfb hfb1,
      integral_sq_le_one_of_eLpNorm_le_one hfj hfj1]
  have hJ_int : Integrable (fun ω ↦ (1 + G ω) ^ (2 * r - 1) * ψ ω ^ 2) μ := by
    simpa only [G, add_assoc] using integrable_weight_mul_sq hr2 hψ2 hfb hfj
  by_cases hq2 : q = 2
  · subst hq2; have hp2 : p = 2 := hpq.symm.unique (q' := 2); subst hp2
    have h2 : eLpNorm ψ 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, ψ ω ^ 2 ∂μ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hψ2.aestronglyMeasurable,
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
        ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq
          hψ2.aestronglyMeasurable).mp hψ2) (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun ω ↦ enorm_rpow_two (ψ ω)
    simpa [r, G] using (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp <|
      by rw [← h2, ← Real.rpow_two β, ← ENNReal.ofReal_rpow_of_nonneg hβ.le (by norm_num)]
         exact ENNReal.rpow_le_rpow hψq (by norm_num)
  have hq_le2 : q ≤ 2 := by
    rw [← ENNReal.inv_le_inv, ← hpq.one_sub_inv]
    simpa using tsub_le_tsub_left (ENNReal.inv_le_inv.mpr hp) (1 : ℝ≥0∞)
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top (by simp) hq_le2
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hq_lt2 : q.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hqtop ENNReal.ofNat_ne_top).mpr
      (lt_of_le_of_ne hq_le2 hq2)
  let α : ℝ := (1 - q.toReal / 2)⁻¹; let γ : ℝ := (q.toReal / 2)⁻¹
  have hαγ : α.HolderConjugate γ := Real.holderConjugate_iff.mpr
    ⟨by rw [one_lt_inv₀ (by linarith)]; linarith, by simp only [α, γ, inv_inv]; ring⟩
  have hexp_eq : 1 - 2 * r = 2 / q.toReal - 1 := one_sub_two_mul_r_eq hpq hp
  have h_split : ∀ ω, ‖ψ ω‖ₑ ^ q.toReal = ENNReal.ofReal (1 + G ω) ^ (1 - q.toReal / 2) *
      ENNReal.ofReal ((1 + G ω) ^ (2 * r - 1) * ψ ω ^ 2) ^ (q.toReal / 2) := fun ω ↦ by
    have h1G : 0 < 1 + G ω := by linarith [hG0 ω]
    have hr_eq : (1 + G ω) ^ (1 - q.toReal / 2) *
        ((1 + G ω) ^ (2 * r - 1) * ψ ω ^ 2) ^ (q.toReal / 2) = (ψ ω ^ 2) ^ (q.toReal / 2) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← mul_assoc, ← Real.rpow_mul h1G.le,
        ← Real.rpow_add h1G, show (1 - q.toReal / 2) + (2 * r - 1) * (q.toReal / 2) = 0 by
          rw [show 2 * r - 1 = 1 - 2 / q.toReal by linarith]; field_simp [hq_pos.ne']; ring,
        Real.rpow_zero, one_mul]
    rw [ENNReal.ofReal_rpow_of_nonneg h1G.le (by linarith : 0 ≤ 1 - q.toReal / 2),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity : 0 ≤ q.toReal / 2),
      ← ENNReal.ofReal_mul (by positivity), hr_eq,
      ← ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity), ← enorm_rpow_two,
      ← ENNReal.rpow_mul, show (2 : ℝ) * (q.toReal / 2) = q.toReal by ring]
  have h_enn : ENNReal.ofReal (β ^ q.toReal) ≤
      (∫⁻ ω, ENNReal.ofReal (1 + G ω) ∂μ) ^ (1 / α) *
        (∫⁻ ω, ENNReal.ofReal ((1 + G ω) ^ (2 * r - 1) * ψ ω ^ 2) ∂μ) ^ (1 / γ) := by
    have h_lpow : ENNReal.ofReal (β ^ q.toReal) ≤ ∫⁻ ω, ‖ψ ω‖ₑ ^ q.toReal ∂μ := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hβ.le hq_pos.le]
      exact (by rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hψ2.aestronglyMeasurable,
        ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] :
        eLpNorm ψ q μ ^ q.toReal = ∫⁻ ω, ‖ψ ω‖ₑ ^ q.toReal ∂μ) ▸ ENNReal.rpow_le_rpow hψq hq_pos.le
    refine h_lpow.trans (lintegral_congr h_split ▸ (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hαγ
      (((hG_int.aestronglyMeasurable.const_add 1).aemeasurable.ennreal_ofReal).pow_const _)
      ((hJ_int.aemeasurable.ennreal_ofReal).pow_const _)).trans_eq ?_)
    simp_rw [← ENNReal.rpow_mul, show (1 - q.toReal / 2) * α = 1 by simp [α]; grind,
      show (q.toReal / 2) * γ = 1 by simp [γ]; grind, ENNReal.rpow_one]
  set J : ℝ := ∫ ω, (1 + G ω) ^ (2 * r - 1) * ψ ω ^ 2 ∂μ
  have hJ0 : 0 ≤ J := integral_nonneg fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal
      (by simpa using (integrable_const 1).add hG_int : Integrable (fun ω ↦ 1 + G ω) μ)
      (ae_of_all _ fun ω ↦ add_nonneg zero_le_one (hG0 ω)),
    ← ofReal_integral_eq_lintegral_ofReal hJ_int
      (ae_of_all _ fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _))] at h_enn
  have h_real : β ^ q.toReal ≤ 3 ^ (1 - q.toReal / 2) * J ^ (q.toReal / 2) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h_enn.trans ?_)
    rw [show (1 : ℝ) / α = 1 - q.toReal / 2 by simp [α],
      show (1 : ℝ) / γ = q.toReal / 2 by simp [γ], ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith),
      ← ENNReal.ofReal_rpow_of_nonneg hJ0 (by linarith)]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hG_bound) (by linarith)) (by positivity)
  have h_pow2 : β ^ 2 ≤ 3 ^ (1 - 2 * r) * J := by
    have hpow := Real.rpow_le_rpow (by positivity) h_real (by positivity : 0 ≤ 2 / q.toReal)
    rwa [← Real.rpow_mul hβ.le, mul_div_cancel₀ _ hq_pos.ne', Real.rpow_two,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul hJ0, show (1 - q.toReal / 2) * (2 / q.toReal) = 1 - 2 * r by
        rw [hexp_eq]; field_simp [hq_pos.ne'],
      show (q.toReal / 2) * (2 / q.toReal) = 1 by field_simp [hq_pos.ne'], Real.rpow_one] at hpow
  refine (mul_le_mul_of_nonneg_left h_pow2 (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    show (2 * r - 1) + (1 - 2 * r) = 0 by ring, Real.rpow_zero, one_mul]
  simp only [J, G, add_assoc]

private lemma nazarov_extraction_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {β : ℝ} (hβ : 0 < β) {ψ f_bar f_j : Ω → ℝ}
    (hψ2 : MemLp ψ 2 μ) (hψq : ENNReal.ofReal β ≤ eLpNorm ψ q μ)
    (hfb : MemLp f_bar 2 μ) (hfb1 : eLpNorm f_bar 2 μ ≤ 1)
    (hfj : MemLp f_j 2 μ) (hfj1 : eLpNorm f_j 2 μ ≤ 1)
    (hmax : ∫ ω, nazarovPotential (p⁻¹).toReal (f_j ω) ∂μ ≤
      ∫ ω, nazarovPotential (p⁻¹).toReal (f_bar ω) ∂μ)
    {σ a : ℝ} (hσ : σ ^ 2 = 1) (hae : ∀ᵐ ω ∂μ, f_bar ω - f_j ω = 2 * σ * a * ψ ω) :
    let r := (p⁻¹).toReal
    let F : Ω → ℝ := fun ω ↦ (3 ^ (1 - 2 * r) / β ^ 2) * nazarovPotentialDeriv r (f_bar ω)
    |a| ≤ |∫ ω, F ω * ψ ω ∂μ| := by
  intro r F; have ⟨_, hr1⟩ := r_bounds_of_two_le hp; have hr2 : 2 * r - 1 ≤ 0 := by linarith
  have hΦ'_l2 : MemLp (fun ω ↦ nazarovPotentialDeriv r (f_bar ω)) 2 μ :=
    hfb.mono ((continuous_nazarovPotentialDeriv r).comp_aestronglyMeasurable
      hfb.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_nazarovPotentialDeriv_le_abs hr1 (f_bar ω))
  have h_prod_int : Integrable (fun ω ↦ nazarovPotentialDeriv r (f_bar ω) * ψ ω) μ :=
    memLp_one_iff_integrable.mp (hΦ'_l2.mul hψ2)
  have h_ae_ineq : ∀ᵐ ω ∂μ, (2 * a ^ 2) *
      ((1 + f_bar ω ^ 2 + f_j ω ^ 2) ^ (2 * r - 1) * ψ ω ^ 2) ≤
      (2 * σ * a) * (nazarovPotentialDeriv r (f_bar ω) * ψ ω) -
        (nazarovPotential r (f_bar ω) - nazarovPotential r (f_j ω)) := by
    filter_upwards [hae] with ω hω
    obtain ⟨ξ, hξ, htay⟩ := nazarovPotential_sub_eq_taylor r (f_bar ω) (f_j ω)
    have hξ_sq : ξ ^ 2 ≤ f_bar ω ^ 2 + f_j ω ^ 2 := by
      rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases le_total 0 ξ with h0 | h0 <;>
        nlinarith [sq_nonneg (f_bar ω), sq_nonneg (f_j ω)]
    have hpt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith : 1 + ξ ^ 2 ≤ 1 + f_bar ω ^ 2 + f_j ω ^ 2) hr2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg (f_bar ω - f_j ω))
    rw [hω] at hpt htay
    have hsq : (1 / 2 : ℝ) * (1 + f_bar ω ^ 2 + f_j ω ^ 2) ^ (2 * r - 1) * (2 * σ * a * ψ ω) ^ 2 =
        (2 * a ^ 2) * ((1 + f_bar ω ^ 2 + f_j ω ^ 2) ^ (2 * r - 1) * ψ ω ^ 2) := by
      rw [show (2 * σ * a * ψ ω) ^ 2 = 4 * σ ^ 2 * a ^ 2 * ψ ω ^ 2 by ring, hσ]; ring
    linarith
  have hΦ_fb := integrable_nazarovPotential_comp hr1 hfb
  have hΦ_fj := integrable_nazarovPotential_comp hr1 hfj
  have h_int_ineq := integral_mono_ae ((integrable_weight_mul_sq hr2 hψ2 hfb hfj).const_mul _)
    ((h_prod_int.const_mul (2 * σ * a)).sub (hΦ_fb.sub hΦ_fj)) h_ae_ineq
  have h_rhs := integral_sub (h_prod_int.const_mul (2 * σ * a)) (hΦ_fb.sub hΦ_fj)
  dsimp only [Pi.sub_apply] at h_rhs
  rw [integral_const_mul, integral_sub hΦ_fb hΦ_fj] at h_rhs; rw [integral_const_mul] at h_int_ineq
  change _ ≤ ∫ ω, 2 * σ * a * (nazarovPotentialDeriv r (f_bar ω) * ψ ω) -
    (nazarovPotential r (f_bar ω) - nazarovPotential r (f_j ω)) ∂μ at h_int_ineq
  have h_main : 2 * a ^ 2 * ∫ ω, (1 + f_bar ω ^ 2 + f_j ω ^ 2) ^ (2 * r - 1) * ψ ω ^ 2 ∂μ ≤
      2 * σ * a * ∫ ω, nazarovPotentialDeriv r (f_bar ω) * ψ ω ∂μ := by linarith
  by_cases ha0 : a = 0
  · simp [ha0]
  have hσabs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have h_div : |a| * ∫ ω, (1 + f_bar ω ^ 2 + f_j ω ^ 2) ^ (2 * r - 1) * ψ ω ^ 2 ∂μ ≤
      |∫ ω, nazarovPotentialDeriv r (f_bar ω) * ψ ω ∂μ| :=
    le_of_mul_le_mul_left (by
      rw [show 2 * |a| * (|a| * ∫ ω, (1 + f_bar ω ^ 2 + f_j ω ^ 2) ^ (2 * r - 1) * ψ ω ^ 2 ∂μ) =
        2 * a ^ 2 * ∫ ω, (1 + f_bar ω ^ 2 + f_j ω ^ 2) ^ (2 * r - 1) * ψ ω ^ 2 ∂μ by
          rw [← sq_abs a]; ring]
      exact h_main.trans ((le_abs_self _).trans_eq (by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hσabs]; ring)))
      (by positivity : 0 < 2 * |a|)
  have hc0 : 0 ≤ 3 ^ (1 - 2 * r) / β ^ 2 := by positivity
  rw [show ∫ ω, F ω * ψ ω ∂μ = (3 ^ (1 - 2 * r) / β ^ 2) *
    ∫ ω, nazarovPotentialDeriv r (f_bar ω) * ψ ω ∂μ by
      simp only [F, mul_assoc]; exact integral_const_mul _ _, abs_mul, abs_of_nonneg hc0]
  refine le_trans (le_of_eq (by
    field_simp [hβ.ne']; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show (1 - 2 * r) + (2 * r - 1) = 0 by ring, Real.rpow_zero]))
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (nazarov_holder_lower hp hpq hβ hψ2 hψq hfb hfb1 hfj hfj1) (abs_nonneg a)).trans h_div) hc0)

private lemma nazarov_F_memLp_and_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp : 2 ≤ p) {β : ℝ} (hβ : 0 < β) {f_bar : Ω → ℝ}
    (hfb : MemLp f_bar 2 μ) (hfb1 : eLpNorm f_bar 2 μ ≤ 1) :
    let r := (p⁻¹).toReal
    let F : Ω → ℝ := fun ω ↦ (3 ^ (1 - 2 * r) / β ^ 2) * nazarovPotentialDeriv r (f_bar ω)
    MemLp F p μ ∧ eLpNorm F p μ ≤ ENNReal.ofReal ((3 * Real.pi / 2) ^ (1 - 2 * r) / β ^ 2) := by
  intro r F; obtain ⟨hm, he⟩ := memLp_nazarovPotentialDeriv hp hfb hfb1
  set c : ℝ := 3 ^ (1 - 2 * r) / β ^ 2; have hc0 : 0 ≤ c := by positivity
  refine ⟨hm.const_mul c, ?_⟩
  rw [show F = c • fun ω ↦ nazarovPotentialDeriv r (f_bar ω) from rfl, eLpNorm_const_smul,
    ← ofReal_norm, Real.norm_of_nonneg hc0]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc0, div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) (by positivity),
    show (3 : ℝ) * (Real.pi / 2) = 3 * Real.pi / 2 by ring]

end Extraction

/-! ### 3. Finite-indexed and countable-series Nazarov coefficient theorems -/

section Theorems

private def signVal (b : Bool) : ℝ := if b then 1 else -1

private lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> simp [signVal]

private lemma eLpNorm_sum_le_one {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {ψ : ι → Ω → ℝ} (hψ : ∀ i ∈ s, MemLp (ψ i) 2 μ)
    (hbessel : ∀ c : ι → ℝ, ∫ ω, (∑ i ∈ s, c i * ψ i ω) ^ 2 ∂μ ≤ ∑ i ∈ s, c i ^ 2)
    {c : ι → ℝ} (hc : ∑ i ∈ s, c i ^ 2 ≤ 1) :
    MemLp (fun ω ↦ ∑ i ∈ s, c i * ψ i ω) 2 μ ∧
      eLpNorm (fun ω ↦ ∑ i ∈ s, c i * ψ i ω) 2 μ ≤ 1 := by
  have hm : MemLp (fun ω ↦ ∑ i ∈ s, c i * ψ i ω) 2 μ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum s fun i hi ↦ (hψ i hi).const_mul (c i)
  refine ⟨hm, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hm.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow (y := 1) ?_ (by positivity)).trans_eq (by simp)
  simp_rw [enorm_rpow_two]
  rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq
    hm.aestronglyMeasurable).mp hm) (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal ((hbessel c).trans hc)).trans (by simp)

/-- **Finite-subset Nazarov Bang-lemma coefficient theorem**: for any `2 ≤ p ≤ ∞` with Hölder
conjugate `q`, a finite family `(ψ_i)_{i ∈ s}` in `L^2(μ)` on a probability space `(Ω, μ)`
satisfying the Bessel bound `∫ (∑ i ∈ s, c i * ψ i)^2 ≤ ∑ i ∈ s, c i^2` and uniform `L^q`
lower bound `β ≤ ‖ψ_i‖_q` (`β > 0`), and any `a` with `∑ i ∈ s, a i^2 ≤ 1`, there exists
`F ∈ L^p(μ)` with `‖F‖_p ≤ (3π / 2)^{1 - 2/p} / β^2` and `|a i| ≤ |∫ F * ψ i ∂μ|` for all
`i ∈ s`. -/
theorem nazarov_coefficient_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℝ≥0∞} (hp : 2 ≤ p) [hpq : p.HolderConjugate q]
    (s : Finset ι) {ψ : ι → Ω → ℝ} (hψ : ∀ i ∈ s, MemLp (ψ i) 2 μ)
    (hbessel : ∀ c : ι → ℝ, ∫ ω, (∑ i ∈ s, c i * ψ i ω) ^ 2 ∂μ ≤ ∑ i ∈ s, c i ^ 2)
    {β : ℝ} (hβ : 0 < β) (hψq : ∀ i ∈ s, ENNReal.ofReal β ≤ eLpNorm (ψ i) q μ)
    {a : ι → ℝ} (ha : ∑ i ∈ s, a i ^ 2 ≤ 1) :
    ∃ F : Ω → ℝ, MemLp F p μ ∧
      eLpNorm F p μ ≤ ENNReal.ofReal ((3 * Real.pi / 2) ^ (1 - 2 * (p⁻¹).toReal) / β ^ 2) ∧
      ∀ i ∈ s, |a i| ≤ |∫ ω, F ω * ψ i ω ∂μ| := by
  classical
  let r := (p⁻¹).toReal
  let f : (ι → Bool) → Ω → ℝ := fun ε ω ↦ ∑ i ∈ s, signVal (ε i) * a i * ψ i ω
  let I : (ι → Bool) → ℝ := fun ε ↦ ∫ ω, nazarovPotential r (f ε ω) ∂μ
  let dom : Finset (ι → Bool) := (s.pi fun _ ↦ Finset.univ).image
    fun g i ↦ if hi : i ∈ s then g i hi else true
  obtain ⟨ε_bar, _, hε_max⟩ := dom.exists_max_image I ⟨fun _ ↦ true, Finset.mem_image.mpr
    ⟨fun _ _ ↦ true, Finset.mem_pi.mpr fun _ _ ↦ Finset.mem_univ _, by ext i; simp⟩⟩
  let ε_res : ι → Bool := fun i ↦ if i ∈ s then ε_bar i else true
  have hf_l2 : ∀ ε : ι → Bool, MemLp (f ε) 2 μ ∧ eLpNorm (f ε) 2 μ ≤ 1 := fun ε ↦
    eLpNorm_sum_le_one hψ hbessel (c := fun i ↦ signVal (ε i) * a i)
      ((Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, signVal_sq, one_mul]).trans_le ha)
  obtain ⟨hfb, hfb1⟩ := hf_l2 ε_res
  obtain ⟨hFm, hFn⟩ := nazarov_F_memLp_and_norm hp hβ hfb hfb1
  refine ⟨fun ω ↦ (3 ^ (1 - 2 * r) / β ^ 2) * nazarovPotentialDeriv r (f ε_res ω), hFm, hFn, ?_⟩
  intro j hj
  let ε_j : ι → Bool := Function.update ε_res j (! ε_res j)
  have hε_j_mem : ε_j ∈ dom := Finset.mem_image.mpr ⟨fun i _ ↦ ε_j i,
    Finset.mem_pi.mpr fun _ _ ↦ Finset.mem_univ _, by
      ext i; by_cases hi : i ∈ s
      · simp [hi]
      · simp [hi, ε_j, Function.update_of_ne (fun h ↦ hi (h ▸ hj) : i ≠ j), ε_res]⟩
  have hmax : I ε_j ≤ I ε_res := (show I ε_res = I ε_bar by
    simp only [I, f]; congr 1; ext ω; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by simp [ε_res, hi]) ▸ hε_max ε_j hε_j_mem
  obtain ⟨hfj, hfj1⟩ := hf_l2 ε_j
  have hae : ∀ᵐ ω ∂μ, f ε_res ω - f ε_j ω = 2 * signVal (ε_res j) * a j * ψ j ω :=
    ae_of_all _ fun ω ↦ by
      simp only [f, ← Finset.sum_sub_distrib]; rw [Finset.sum_eq_single j]
      · simp only [ε_j, Function.update_self]; cases ε_res j <;> simp [signVal] <;> ring
      · intro i _ hij; simp [ε_j, Function.update_of_ne hij]
      · intro hjn; exact absurd hj hjn
  exact nazarov_extraction_step hp hpq hβ (hψ j hj) (hψq j hj) hfb hfb1 hfj hfj1 hmax
    (signVal_sq (ε_res j)) hae

/-- **Finite-type Nazarov Bang-lemma coefficient theorem**: `Fintype ι` specialization of
`Fourier.nazarov_coefficient_finset`. -/
theorem nazarov_coefficient_fintype {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℝ≥0∞} (hp : 2 ≤ p) [hpq : p.HolderConjugate q]
    [Fintype ι] {ψ : ι → Ω → ℝ} (hψ : ∀ i, MemLp (ψ i) 2 μ)
    (hbessel : ∀ c : ι → ℝ, ∫ ω, (∑ i, c i * ψ i ω) ^ 2 ∂μ ≤ ∑ i, c i ^ 2)
    {β : ℝ} (hβ : 0 < β) (hψq : ∀ i, ENNReal.ofReal β ≤ eLpNorm (ψ i) q μ)
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 ≤ 1) :
    ∃ F : Ω → ℝ, MemLp F p μ ∧
      eLpNorm F p μ ≤ ENNReal.ofReal ((3 * Real.pi / 2) ^ (1 - 2 * (p⁻¹).toReal) / β ^ 2) ∧
      ∀ i, |a i| ≤ |∫ ω, F ω * ψ i ω ∂μ| := by
  obtain ⟨F, hFm, hFn, hFint⟩ := nazarov_coefficient_finset hp Finset.univ
    (fun i _ ↦ hψ i) hbessel hβ (fun i _ ↦ hψq i) ha
  exact ⟨F, hFm, hFn, fun i ↦ hFint i (Finset.mem_univ i)⟩

/-- **$L^\infty$ (`p = ⊤, q = 1`) Nazarov Bang-lemma coefficient theorem**: produces
`F ∈ L^∞(μ)` with `‖F‖_∞ ≤ (3π / 2) / β^2` and `|a i| ≤ |∫ F * ψ i ∂μ|` for all `i : ι`. -/
theorem nazarov_coefficient_fintype_top {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {ψ : ι → Ω → ℝ} (hψ : ∀ i, MemLp (ψ i) 2 μ)
    (hbessel : ∀ c : ι → ℝ, ∫ ω, (∑ i, c i * ψ i ω) ^ 2 ∂μ ≤ ∑ i, c i ^ 2)
    {β : ℝ} (hβ : 0 < β) (hψ1 : ∀ i, ENNReal.ofReal β ≤ eLpNorm (ψ i) 1 μ)
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 ≤ 1) :
    ∃ F : Ω → ℝ, MemLp F ⊤ μ ∧
      eLpNorm F ⊤ μ ≤ ENNReal.ofReal ((3 * Real.pi / 2) / β ^ 2) ∧
      ∀ i, |a i| ≤ |∫ ω, F ω * ψ i ω ∂μ| := by
  simpa using nazarov_coefficient_fintype (p := ⊤) (q := 1) le_top hψ hbessel hβ hψ1 ha

private lemma coeFn_finset_sum_lp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp ℝ p μ) :
    (∑ i ∈ s, f i : Lp ℝ p μ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ p μ] with ω hω; simpa using hω
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma lp2_norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ ω, u ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq u, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])

private lemma continuous_potential_integral_Lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : r ≤ 1 / 2) :
    Continuous (fun g : Lp ℝ 2 μ ↦ ∫ ω, nazarovPotential r (g ω) ∂μ) := by
  rw [Metric.continuous_iff]; intro g ε hε
  let M : ℝ := Real.sqrt 2 * (2 * ‖g‖ + 1); have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (by positivity), fun {h} hdist ↦ ?_⟩
  have hh_norm : ‖h‖ ≤ ‖g‖ + 1 := by
    have h1 : ‖h - g‖ ≤ 1 := ((dist_eq_norm h g ▸ hdist).trans_le (min_le_left _ _)).le
    have h2 := norm_add_le g (h - g); rw [show g + (h - g) = h by abel] at h2; linarith
  have h_sum_l2 : MemLp (fun ω ↦ |h ω| + |g ω|) 2 μ := (Lp.memLp h).abs.add (Lp.memLp g).abs
  have h_sub_l2 : MemLp (fun ω ↦ |h ω - g ω|) 2 μ := ((Lp.memLp h).sub (Lp.memLp g)).abs
  have h_sum_bound : (∫ ω, (|h ω| + |g ω|) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * (‖h‖ + ‖g‖) := by
    have hh2 := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
    have hg2 := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    have hint_le : ∫ ω, (|h ω| + |g ω|) ^ 2 ∂μ ≤ 2 * (‖h‖ + ‖g‖) ^ 2 := by
      refine (integral_mono ((memLp_two_iff_integrable_sq h_sum_l2.aestronglyMeasurable).mp
        h_sum_l2) ((hh2.add hg2).const_mul 2) fun ω ↦ by
          dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (|h ω| - |g ω|), sq_abs (h ω),
            sq_abs (g ω)]).trans ?_
      rw [integral_const_mul]; dsimp only [Pi.add_apply]
      rw [integral_add hh2 hg2, ← lp2_norm_sq_eq_integral h, ← lp2_norm_sq_eq_integral g]
      nlinarith [norm_nonneg h, norm_nonneg g]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hint_le (by norm_num)).trans_eq
      (by rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (‖h‖ + ‖g‖) 2, ← Real.rpow_mul (by positivity)]; norm_num)
  have h_sub_bound : (∫ ω, |h ω - g ω| ^ 2 ∂μ) ^ (1 / 2 : ℝ) = ‖h - g‖ := by
    have hae : ∀ᵐ ω ∂μ, |h ω - g ω| ^ 2 = (h - g) ω ^ 2 :=
      (Lp.coeFn_sub h g).mono fun ω hω ↦ by rw [hω, Pi.sub_apply, sq_abs]
    rw [integral_congr_ae hae, ← lp2_norm_sq_eq_integral (h - g), ← Real.rpow_natCast ‖h - g‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]; norm_num
  calc dist (∫ ω, nazarovPotential r (h ω) ∂μ) (∫ ω, nazarovPotential r (g ω) ∂μ)
      = |∫ ω, (nazarovPotential r (h ω) - nazarovPotential r (g ω)) ∂μ| := by
        rw [Real.dist_eq, integral_sub (integrable_nazarovPotential_comp hr (Lp.memLp h))
          (integrable_nazarovPotential_comp hr (Lp.memLp g))]
    _ ≤ ∫ ω, (|h ω| + |g ω|) * |h ω - g ω| ∂μ := abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (memLp_one_iff_integrable.mp (h_sum_l2.mul h_sub_l2))
          (ae_of_all _ fun ω ↦ abs_nazarovPotential_sub_le hr (h ω) (g ω)))
    _ ≤ (∫ ω, (|h ω| + |g ω|) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫ ω, |h ω - g ω| ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        simpa only [Real.rpow_two] using integral_mul_le_Lp_mul_Lq_of_nonneg
          (Real.holderConjugate_iff.mpr (by norm_num) : (2 : ℝ).HolderConjugate 2)
          (ae_of_all _ fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
          (ae_of_all _ fun _ ↦ abs_nonneg _) (by simpa using h_sum_l2) (by simpa using h_sub_l2)
    _ ≤ M * ‖h - g‖ := (mul_le_mul_of_nonneg_right h_sum_bound (by positivity)).trans <| by
        rw [h_sub_bound]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)) (norm_nonneg _)
    _ < ε := (mul_lt_mul_of_pos_left ((dist_eq_norm h g ▸ hdist).trans_le (min_le_right _ _))
        hM).trans (by
          rw [show M * (ε / (2 * M)) = ε / 2 by field_simp [hM.ne']]; exact half_lt_self hε)

private lemma partialSum_lp_cauchy_and_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ψ : ℕ → Ω → ℝ} (hψ : ∀ n, MemLp (ψ n) 2 μ)
    (hbessel : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      ∫ ω, (∑ n ∈ s, c n * ψ n ω) ^ 2 ∂μ ≤ ∑ n ∈ s, c n ^ 2)
    {a : ℕ → ℝ} (ha_sum : Summable (fun n ↦ a n ^ 2)) (ha_le : ∑' n, a n ^ 2 ≤ 1) :
    let Ψ : ℕ → Lp ℝ 2 μ := fun n ↦ (hψ n).toLp (ψ n)
    let S : ℕ → (ℕ → Bool) → Lp ℝ 2 μ := fun N ε ↦
      ∑ n ∈ Finset.range N, (signVal (ε n) * a n) • Ψ n
    ∃ f_Lp : (ℕ → Bool) → Lp ℝ 2 μ, Continuous f_Lp ∧ (∀ ε, ‖f_Lp ε‖ ≤ 1) ∧
      (∀ ε, Tendsto (fun N ↦ S N ε) atTop (𝓝 (f_Lp ε))) := by
  intro Ψ S
  have hS_norm : ∀ (s : Finset ℕ) (ε : ℕ → Bool),
      ‖∑ n ∈ s, (signVal (ε n) * a n) • Ψ n‖ ^ 2 ≤ ∑ n ∈ s, a n ^ 2 := fun s ε ↦ by
    let g : Lp ℝ 2 μ := ∑ n ∈ s, (signVal (ε n) * a n) • Ψ n
    have hae : ∀ᵐ ω ∂μ, g ω = ∑ n ∈ s, (signVal (ε n) * a n) * ψ n ω := by
      have hall : ∀ᵐ ω ∂μ, ∀ n ∈ s, ((signVal (ε n) * a n) • Ψ n) ω =
          (signVal (ε n) * a n) * ψ n ω := (ae_ball_iff s.countable_toSet).mpr fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (signVal (ε n) * a n) (Ψ n), (hψ n).coeFn_toLp]
          with ω h1 h2; dsimp only [Ψ] at h1 ⊢; rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      filter_upwards [coeFn_finset_sum_lp s (fun n ↦ (signVal (ε n) * a n) • Ψ n), hall]
        with ω h1 h2; dsimp only [g]; rw [h1]; exact Finset.sum_congr rfl fun n hn ↦ h2 n hn
    rw [lp2_norm_sq_eq_integral g, integral_congr_ae (hae.mono fun _ hω ↦ congrArg (· ^ 2) hω)]
    exact (hbessel s _).trans_eq
      (Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow, signVal_sq, one_mul])
  let tail : ℕ → ℝ := fun M ↦ ∑' k, a (M + k) ^ 2
  have hS_diff : ∀ {M N : ℕ} (hMN : M ≤ N) (ε : ℕ → Bool),
      ‖S N ε - S M ε‖ ≤ Real.sqrt (tail M) := fun {M N} hMN ε ↦ by
    have hsub : S N ε - S M ε = ∑ n ∈ Finset.Ico M N, (signVal (ε n) * a n) • Ψ n := by
      simp only [S, ← Finset.sum_range_add_sum_Ico _ hMN]; abel
    refine Real.le_sqrt_of_sq_le (hsub ▸ (hS_norm (Finset.Ico M N) ε).trans ?_)
    rw [Finset.sum_Ico_eq_sum_range]
    exact (ha_sum.comp_injective fun _ _ h ↦ Nat.add_left_cancel h).sum_le_tsum _
      fun _ _ ↦ sq_nonneg _
  have hsqrt : Tendsto (fun M ↦ Real.sqrt (tail M)) atTop (𝓝 0) := by
    simpa [tail, Function.comp_def, Nat.add_comm] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_sum_nat_add (fun n ↦ a n ^ 2))
  have h_lim : ∀ ε : ℕ → Bool, ∃ f : Lp ℝ 2 μ, Tendsto (fun N ↦ S N ε) atTop (𝓝 f) := fun ε ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsqrt) (δ / 2) (half_pos hδ)
    refine ⟨M, fun m hm n hn ↦ (dist_triangle (S m ε) (S M ε) (S n ε)).trans_lt ?_⟩
    have hM' : Real.sqrt (tail M) < δ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM M le_rfl
    rw [dist_eq_norm, dist_comm (S M ε), dist_eq_norm]; linarith [hS_diff hm ε, hS_diff hn ε]
  let f_Lp : (ℕ → Bool) → Lp ℝ 2 μ := fun ε ↦ Classical.choose (h_lim ε)
  have hf_tend : ∀ ε, Tendsto (fun N ↦ S N ε) atTop (𝓝 (f_Lp ε)) :=
    fun ε ↦ Classical.choose_spec (h_lim ε)
  have hf_unif : TendstoUniformly S f_Lp atTop := by
    rw [Metric.tendstoUniformly_iff]; intro δ hδ
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hsqrt) δ hδ
    exact eventually_atTop.mpr ⟨M0, fun M hM ε ↦
      (le_of_tendsto ((hf_tend ε).dist tendsto_const_nhds) (eventually_atTop.mpr ⟨M, fun N hMN ↦ by
        rw [dist_eq_norm]; exact hS_diff hMN ε⟩)).trans_lt
        (by simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM0 M hM)⟩
  have hS_cont : ∀ N, Continuous (S N) := fun N ↦ by
    induction N with
    | zero => simpa [S] using continuous_const
    | succ N ih =>
      rw [show S (N + 1) = fun ε ↦ S N ε + (signVal (ε N) * a N) • Ψ N from
        funext fun ε ↦ by simp [S, Finset.sum_range_succ]]
      exact ih.add (Continuous.smul (((continuous_of_discreteTopology (f := signVal)).comp
        (continuous_apply N)).mul continuous_const) continuous_const)
  have hf_norm : ∀ ε, ‖f_Lp ε‖ ≤ 1 := fun ε ↦
    le_of_tendsto (hf_tend ε).norm (Eventually.of_forall fun N ↦ by
      have hsq := (hS_norm (Finset.range N) ε).trans
        ((ha_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans ha_le)
      nlinarith [norm_nonneg (S N ε)])
  exact ⟨f_Lp, hf_unif.continuous (Filter.Frequently.of_forall hS_cont), hf_norm, hf_tend⟩

/-- **Countable-series Nazarov Bang-lemma coefficient theorem**: for any `2 ≤ p ≤ ∞` with
Hölder conjugate `q`, a sequence `(ψ_n)_{n ∈ ℕ}` in `L^2(μ)` on a probability space `(Ω, μ)`
satisfying the finite-sum Bessel bound `∫ (∑ n ∈ s, c n * ψ n)^2 ≤ ∑ n ∈ s, c n^2` and
uniform `L^q` lower bound `β ≤ ‖ψ_n‖_q` (`β > 0`), and any `a : ℕ → ℝ` with `∑' n, a n^2 ≤ 1`,
there exists `F ∈ L^p(μ)` with `‖F‖_p ≤ (3π / 2)^{1 - 2/p} / β^2` and `|a n| ≤ |∫ F * ψ n ∂μ|`
for all `n : ℕ`. -/
theorem nazarov_coefficient_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℝ≥0∞} (hp : 2 ≤ p) [hpq : p.HolderConjugate q]
    {ψ : ℕ → Ω → ℝ} (hψ : ∀ n, MemLp (ψ n) 2 μ)
    (hbessel : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      ∫ ω, (∑ n ∈ s, c n * ψ n ω) ^ 2 ∂μ ≤ ∑ n ∈ s, c n ^ 2)
    {β : ℝ} (hβ : 0 < β) (hψq : ∀ n, ENNReal.ofReal β ≤ eLpNorm (ψ n) q μ)
    {a : ℕ → ℝ} (ha_sum : Summable (fun n ↦ a n ^ 2)) (ha_le : ∑' n, a n ^ 2 ≤ 1) :
    ∃ F : Ω → ℝ, MemLp F p μ ∧
      eLpNorm F p μ ≤ ENNReal.ofReal ((3 * Real.pi / 2) ^ (1 - 2 * (p⁻¹).toReal) / β ^ 2) ∧
      ∀ n, |a n| ≤ |∫ ω, F ω * ψ n ω ∂μ| := by
  let r := (p⁻¹).toReal; have ⟨_, hr1⟩ := r_bounds_of_two_le hp
  let Ψ : ℕ → Lp ℝ 2 μ := fun n ↦ (hψ n).toLp (ψ n)
  let S : ℕ → (ℕ → Bool) → Lp ℝ 2 μ := fun N ε ↦ ∑ n ∈ Finset.range N, (signVal (ε n) * a n) • Ψ n
  obtain ⟨f_Lp, hf_cont, hf_norm, hf_tend⟩ := partialSum_lp_cauchy_and_limit hψ hbessel ha_sum ha_le
  obtain ⟨ε_bar, _, hε_max⟩ := isCompact_univ.exists_isMaxOn ⟨fun _ ↦ true, Set.mem_univ _⟩
    ((continuous_potential_integral_Lp hr1).comp hf_cont).continuousOn
  have heLp_le : ∀ ε : ℕ → Bool, eLpNorm (f_Lp ε : Ω → ℝ) 2 μ ≤ 1 := fun ε ↦ by
    rw [← MeasureTheory.Lp.eNorm_def (f_Lp ε),
      ← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (hf_norm ε)
  obtain ⟨hFm, hFn⟩ := nazarov_F_memLp_and_norm hp hβ (Lp.memLp (f_Lp ε_bar)) (heLp_le ε_bar)
  refine ⟨fun ω ↦ (3 ^ (1 - 2 * r) / β ^ 2) *
    nazarovPotentialDeriv r ((f_Lp ε_bar : Ω → ℝ) ω), hFm, hFn, fun j ↦ ?_⟩
  let ε_j : ℕ → Bool := Function.update ε_bar j (! ε_bar j)
  have hdiff_lp : f_Lp ε_bar - f_Lp ε_j = (2 * signVal (ε_bar j) * a j) • Ψ j := by
    refine tendsto_nhds_unique ((hf_tend ε_bar).sub (hf_tend ε_j))
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨j + 1, fun N hN ↦ Eq.symm ?_⟩))
    simp only [← Finset.sum_sub_distrib]; rw [Finset.sum_eq_single j]
    · dsimp only [ε_j]; rw [Function.update_self, ← sub_smul]; congr 1
      cases ε_bar j <;> simp [signVal] <;> ring
    · intro n _ hnj; simp [ε_j, Function.update_of_ne hnj]
    · intro hj_not; exact absurd (Finset.mem_range.mpr (by omega)) hj_not
  have hae : ∀ᵐ ω ∂μ, (f_Lp ε_bar : Ω → ℝ) ω - (f_Lp ε_j : Ω → ℝ) ω =
      2 * signVal (ε_bar j) * a j * ψ j ω := by
    filter_upwards [Lp.coeFn_sub (f_Lp ε_bar) (f_Lp ε_j),
      Lp.coeFn_smul (2 * signVal (ε_bar j) * a j) (Ψ j), (hψ j).coeFn_toLp] with ω hω1 hω2 hω3
    have hω := congrFun (congrArg (fun u : Lp ℝ 2 μ ↦ (u : Ω → ℝ)) hdiff_lp) ω
    rw [hω1, Pi.sub_apply] at hω; rw [hω, hω2, Pi.smul_apply, smul_eq_mul, hω3]
  exact nazarov_extraction_step hp hpq hβ (hψ j) (hψq j) (Lp.memLp (f_Lp ε_bar))
    (heLp_le ε_bar) (Lp.memLp (f_Lp ε_j)) (heLp_le ε_j)
    (hε_max (Set.mem_univ ε_j)) (signVal_sq (ε_bar j)) hae

end Theorems

/-! ### 4. Orthogonal Rademacher non-vacuity and sharpness witnesses -/

section Witnesses

/-- Uniform probability measure on `Fin 2 → Bool`, assigning mass `1 / 4` to each point. -/
def rademacherTwoCoordMeasure : Measure (Fin 2 → Bool) := (4⁻¹ : ℝ≥0∞) • Measure.count

/-- Definitional unfolding of `Fourier.rademacherTwoCoordMeasure`. -/
theorem rademacherTwoCoordMeasure_def :
    rademacherTwoCoordMeasure = (4⁻¹ : ℝ≥0∞) • Measure.count := rfl

instance : IsProbabilityMeasure rademacherTwoCoordMeasure := by
  refine ⟨?_⟩
  rw [rademacherTwoCoordMeasure_def, smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Coordinate Rademacher function on `Fin 2 → Bool`: `±1` according to `ω i`. -/
def rademacherTwoCoord (i : Fin 2) (ω : Fin 2 → Bool) : ℝ := if ω i then 1 else -1

/-- Definitional unfolding of `Fourier.rademacherTwoCoord`. -/
theorem rademacherTwoCoord_def (i : Fin 2) (ω : Fin 2 → Bool) :
    rademacherTwoCoord i ω = if ω i then 1 else -1 := rfl

@[simp] theorem rademacherTwoCoord_abs (i : Fin 2) (ω : Fin 2 → Bool) :
    |rademacherTwoCoord i ω| = 1 := by rw [rademacherTwoCoord_def]; cases ω i <;> simp

theorem rademacherTwoCoord_norm (i : Fin 2) (ω : Fin 2 → Bool) :
    ‖rademacherTwoCoord i ω‖ = 1 := by rw [Real.norm_eq_abs, rademacherTwoCoord_abs]

/-- **Non-vacuity witness**: on `(Fin 2 → Bool, rademacherTwoCoordMeasure)`, the two
orthogonal Rademacher coordinates satisfy `MemLp 2`, exact Parseval equality
`∫ (∑ i, c i * ψ i)^2 = ∑ i, c i^2`, `eLpNorm (ψ i) q = 1`, and for `a = ![3 / 5, 4 / 5]`
(`∑ a i^2 = 1`), `Fourier.nazarov_coefficient_fintype` yields `F ∈ L^p` satisfying the
Nazarov norm bound and `|a i| ≤ |∫ F * ψ i|`. -/
theorem nazarov_rademacher_witness {p q : ℝ≥0∞} (hp : 2 ≤ p) [hpq : p.HolderConjugate q] :
    let μ := rademacherTwoCoordMeasure
    let ψ := rademacherTwoCoord
    let a : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    (∀ i, MemLp (ψ i) 2 μ) ∧
      (∀ c : Fin 2 → ℝ, ∫ ω, (∑ i, c i * ψ i ω) ^ 2 ∂μ = ∑ i, c i ^ 2) ∧
      (∀ i, eLpNorm (ψ i) q μ = 1) ∧
      (∑ i, a i ^ 2 = 1) ∧
      ∃ F : (Fin 2 → Bool) → ℝ, MemLp F p μ ∧
        eLpNorm F p μ ≤ ENNReal.ofReal ((3 * Real.pi / 2) ^ (1 - 2 * (p⁻¹).toReal)) ∧
        ∀ i, |a i| ≤ |∫ ω, F ω * ψ i ω ∂μ| := by
  intro μ ψ a
  have hψ2 : ∀ i, MemLp (ψ i) 2 μ := fun i ↦ MemLp.of_bound
    (measurable_of_finite _).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ (rademacherTwoCoord_norm i ω).le)
  have hbessel : ∀ c : Fin 2 → ℝ, ∫ ω, (∑ i, c i * ψ i ω) ^ 2 ∂μ = ∑ i, c i ^ 2 := fun c ↦ by
    rw [show μ = (4⁻¹ : ℝ≥0∞) • Measure.count from rademacherTwoCoordMeasure_def,
      integral_smul_measure, integral_count, Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ Bool) _
        (fun p : Bool × Bool ↦ (∑ i, c i * ψ i ![p.1, p.2]) ^ 2) fun ω ↦ by
          congr 2; ext i; fin_cases i <;> rfl]
    simp [Fintype.sum_prod_type, ψ, rademacherTwoCoord_def, Fin.sum_univ_two]; ring
  have hψq : ∀ i, eLpNorm (ψ i) q μ = 1 := fun i ↦ by
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hpq.symm.one_le).ne'
    calc eLpNorm (ψ i) q μ = eLpNorm (fun _ : Fin 2 → Bool ↦ (1 : ℝ)) q μ :=
          eLpNorm_congr_norm_ae (measurable_of_finite _).aestronglyMeasurable
            aestronglyMeasurable_const (ae_of_all _ fun ω ↦ by
              rw [rademacherTwoCoord_norm]; norm_num)
      _ = 1 := by simp [eLpNorm_const (1 : ℝ) hq0 (IsProbabilityMeasure.ne_zero μ), measure_univ]
  have ha : ∑ i, a i ^ 2 = 1 := by simp [a, Fin.sum_univ_two]; norm_num
  obtain ⟨F, hFm, hFn, hFint⟩ := nazarov_coefficient_fintype hp hψ2
    (fun c ↦ (hbessel c).le) one_pos (fun i ↦ by rw [hψq i]; simp) ha.le
  exact ⟨hψ2, hbessel, hψq, ha, F, hFm, by simpa using hFn, hFint⟩

/-- **Sharpness counterexample**: dropping the uniform `L^q` lower bound `0 < β` invalidates
the conclusion of Nazarov's theorem even on `(Fin 2 → Bool, rademacherTwoCoordMeasure)` with
`a = ![1, 0]`: the zero family `ψ ≡ 0` satisfies `MemLp 0 2 μ` and the Bessel inequality, yet
no `F` can satisfy `|a 0| ≤ |∫ ω, F ω * ψ 0 ω ∂μ|`. -/
theorem nazarov_zero_functional_counterexample :
    let μ := rademacherTwoCoordMeasure
    let ψ : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ _ ↦ 0
    let a : Fin 2 → ℝ := ![1, 0]
    (∀ i, MemLp (ψ i) 2 μ) ∧
      (∀ c : Fin 2 → ℝ, ∫ ω, (∑ i, c i * ψ i ω) ^ 2 ∂μ ≤ ∑ i, c i ^ 2) ∧
      (∑ i, a i ^ 2 ≤ 1) ∧
      ¬ ∃ F : (Fin 2 → Bool) → ℝ, ∀ i, |a i| ≤ |∫ ω, F ω * ψ i ω ∂μ| := by
  refine ⟨fun _ ↦ memLp_const 0, fun c ↦ ?_, by simp [Fin.sum_univ_two], ?_⟩
  · simp only [mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rintro ⟨F, hF⟩; linarith [show (1 : ℝ) ≤ 0 by simpa using hF 0]

end Witnesses

end Fourier
