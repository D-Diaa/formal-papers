module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Real Weber Parabolic Cylinder Function

This module defines the real Weber parabolic cylinder function `Real.parabolicCylinderD` ($D_p(z)$)
for negative real order $p < 0$ via its convergent Laplace--Gaussian integral representation
$$D_p(z) = \frac{e^{-z^2 / 4}}{\Gamma(-p)} \int_0^\infty t^{-p - 1} e^{-z t - t^2 / 2}\,dt,$$
and establishes its basic analytic and differential-equation properties under standard Lean axioms.

## Main declarations

* `Real.parabolicCylinderD`, `Real.parabolicCylinderD_def`: Laplace--Gaussian integral definition
  of $D_p(z)$ for $p < 0$ (totalized to $0$ for $p \ge 0$, where it does not extend the classical
  entire Weber function).
* `Real.parabolicCylinderD_pos`, `Real.parabolicCylinderD_ne_zero`: strict positivity and
  nonvanishing of $D_p(z)$ for all $p < 0$ and $z \in \mathbb{R}$.
* `Real.hasDerivAt_parabolicCylinderD`, `Real.differentiable_parabolicCylinderD`,
  `Real.continuous_parabolicCylinderD`, `Real.deriv_parabolicCylinderD`,
  `Real.contDiff_parabolicCylinderD`: derivative recurrence
  $D_p'(z) = -\frac{z}{2} D_p(z) + p D_{p - 1}(z)$, continuity, differentiability, and
  $C^\infty$-smoothness on $\mathbb{R}$ for $p < 0$.
* `Real.parabolicCylinderD_recurrence`, `Real.parabolicCylinderD_ode`,
  `Real.parabolicCylinderD_neg_ode`: three-term recurrence
  $D_p(z) = z D_{p - 1}(z) - (p - 1) D_{p - 2}(z)$ and second-order Weber differential equation
  $y''(z) + \bigl(p + \frac{1}{2} - \frac{z^2}{4}\bigr) y(z) = 0$ for $D_p(z)$ and its reflected
  companion $D_p(-z)$.
* `Real.parabolicCylinderD_deriv_zero_neg`, `Real.wronskian_parabolicCylinderD`,
  `Real.wronskian_parabolicCylinderD_pos`: strict negativity of $D_p'(0)$ and the constant positive
  Wronskian $W(D_p(z), D_p(-z)) = -2 p D_p(0) D_{p - 1}(0) > 0$.
* `Real.eq_zero_of_mul_parabolicCylinderD_add_mul_neg_eq_zero`,
  `Real.eq_mul_parabolicCylinderD_add_mul_neg_of_ode`: linear independence of $D_p(z)$ and
  $D_p(-z)$ and unique basis representation of every twice-differentiable solution to the Weber
  parabolic cylinder ODE on $\mathbb{R}$.
* `Real.parabolicCylinderD_neg_one_zero`: exact special value $D_{-1}(0) = \sqrt{\pi / 2}$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Real

/-! ### Private auxiliary integral, integrability, differentiation, and integration by parts -/

private def pcInt (q z : ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, t ^ (q - 1) * Real.exp (-z * t - t ^ 2 / 2)

private lemma pcExp_bound_clean {R t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : |x| ≤ R) :
    -x * t - t ^ 2 / 2 ≤ (R + 1) ^ 2 / 2 - t := by
  have hx1 : -x ≤ R := by linarith [neg_le_abs x]
  have hxt : -x * t ≤ R * t := mul_le_mul_of_nonneg_right hx1 ht
  nlinarith [sq_nonneg (t - (R + 1))]

private lemma integrableOn_pcIntegrand {q : ℝ} (hq : 0 < q) (z : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-z * t - t ^ 2 / 2))
      (Set.Ioi 0) volume := by
  have hG : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-t)) (Set.Ioi 0) volume := by
    refine (Real.GammaIntegral_convergent hq).congr_fun ?_ measurableSet_Ioi
    intro t _
    ring
  set C : ℝ := Real.exp ((|z| + 1) ^ 2 / 2)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-z * t - t ^ 2 / 2))
      (Set.Ioi 0) := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt (mem_Ioi.mp ht)
    exact ((Real.continuousAt_rpow_const t (q - 1) (Or.inl htne)).mul
      (by fun_prop)).continuousWithinAt
  refine (hG.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mem_Ioi] at ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
  have hexp : -z * t - t ^ 2 / 2 ≤ (|z| + 1) ^ 2 / 2 - t :=
    pcExp_bound_clean ht.le le_rfl
  calc
    t ^ (q - 1) * Real.exp (-z * t - t ^ 2 / 2)
        ≤ t ^ (q - 1) * Real.exp ((|z| + 1) ^ 2 / 2 - t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg ht.le _)
    _ = C * (t ^ (q - 1) * Real.exp (-t)) := by
          dsimp only [C]
          rw [show (|z| + 1) ^ 2 / 2 - t = (|z| + 1) ^ 2 / 2 + -t by ring, Real.exp_add]
          ring

private lemma pcInt_pos {q : ℝ} (hq : 0 < q) (z : ℝ) : 0 < pcInt q z := by
  dsimp only [pcInt]
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_pcIntegrand hq z)]
  · have hsub : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-z * t - t ^ 2 / 2)) := by
      intro t ht
      rw [mem_Ioi] at ht
      exact ne_of_gt (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))
    rw [inter_eq_right.mpr hsub]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mem_Ioi] at ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le

private lemma hasDerivAt_pcInt {q : ℝ} (hq : 0 < q) (z : ℝ) :
    HasDerivAt (pcInt q) (-pcInt (q + 1) z) z := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ (q - 1) * Real.exp (-x * t - t ^ 2 / 2)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -(t ^ ((q + 1) - 1) * Real.exp (-x * t - t ^ 2 / 2))
  set R : ℝ := |z| + 1
  set C : ℝ := Real.exp ((R + 1) ^ 2 / 2)
  have hball : Metric.ball z 1 ∈ 𝓝 z := Metric.ball_mem_nhds z zero_lt_one
  have hF_meas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi 0)) :=
    Eventually.of_forall fun x ↦ (integrableOn_pcIntegrand hq x).aestronglyMeasurable
  have hF_int : Integrable (F z) (volume.restrict (Set.Ioi 0)) := integrableOn_pcIntegrand hq z
  have hq1 : 0 < q + 1 := by linarith
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_pcIntegrand hq1 z).neg.aestronglyMeasurable
  have hbound_int : Integrable (fun t : ℝ ↦ C * (t ^ ((q + 1) - 1) * Real.exp (-t)))
      (volume.restrict (Set.Ioi 0)) := by
    have hG : IntegrableOn (fun t : ℝ ↦ t ^ ((q + 1) - 1) * Real.exp (-t))
        (Set.Ioi 0) volume := by
      refine (Real.GammaIntegral_convergent hq1).congr_fun ?_ measurableSet_Ioi
      intro t _
      ring
    exact hG.const_mul C
  have hbound : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi 0)), ∀ x ∈ Metric.ball z 1,
      ‖F' x t‖ ≤ C * (t ^ ((q + 1) - 1) * Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    rw [mem_Ioi] at ht
    have hx_abs : |x| ≤ R := by
      have hxz : |x - z| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have htri : |x| ≤ |x - z| + |z| := by
        simpa [sub_add_cancel] using abs_add_le (x - z) z
      dsimp only [R]
      linarith
    have hnonneg : 0 ≤ t ^ ((q + 1) - 1) * Real.exp (-x * t - t ^ 2 / 2) :=
      mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnonneg]
    have hexp : -x * t - t ^ 2 / 2 ≤ (R + 1) ^ 2 / 2 - t :=
      pcExp_bound_clean ht.le hx_abs
    calc
      t ^ ((q + 1) - 1) * Real.exp (-x * t - t ^ 2 / 2)
          ≤ t ^ ((q + 1) - 1) * Real.exp ((R + 1) ^ 2 / 2 - t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg ht.le _)
      _ = C * (t ^ ((q + 1) - 1) * Real.exp (-t)) := by
            dsimp only [C]
            rw [show (R + 1) ^ 2 / 2 - t = (R + 1) ^ 2 / 2 + -t by ring, Real.exp_add]
            ring
  have hderiv : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi 0)), ∀ x ∈ Metric.ball z 1,
      HasDerivAt (fun u : ℝ ↦ F u t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    rw [mem_Ioi] at ht
    dsimp only [F, F']
    have hlin : HasDerivAt (fun u : ℝ ↦ -u * t - t ^ 2 / 2) (-t) x := by
      have hid := hasDerivAt_id x
      exact (((hid.neg.mul_const t).sub_const (t ^ 2 / 2))).congr_deriv (by ring)
    refine (((Real.hasDerivAt_exp _).comp x hlin).const_mul _).congr_deriv ?_
    have hrpow : t ^ ((q + 1) - 1) = t ^ (q - 1) * t := by
      rw [show (q + 1) - 1 = (q - 1) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
    rw [hrpow]
    ring
  have hMain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    hbound hbound_int hderiv).2
  have heq : (fun x : ℝ ↦ ∫ t : ℝ in Set.Ioi 0, F x t) = pcInt q := rfl
  have hder : ∫ t : ℝ in Set.Ioi 0, F' z t = -pcInt (q + 1) z := by
    dsimp only [pcInt, F']
    rw [integral_neg]
  rw [heq, hder] at hMain
  exact hMain

private lemma pcInt_ibp {q : ℝ} (hq : 0 < q) (z : ℝ) :
    pcInt (q + 2) z = q * pcInt q z - z * pcInt (q + 1) z := by
  let f0 : ℝ → ℝ := fun t ↦ t ^ (q - 1) * Real.exp (-z * t - t ^ 2 / 2)
  let f1 : ℝ → ℝ := fun t ↦ t ^ ((q + 1) - 1) * Real.exp (-z * t - t ^ 2 / 2)
  let f2 : ℝ → ℝ := fun t ↦ t ^ ((q + 2) - 1) * Real.exp (-z * t - t ^ 2 / 2)
  let g : ℝ → ℝ := fun t ↦ t ^ q * Real.exp (-z * t - t ^ 2 / 2)
  let g' : ℝ → ℝ := fun t ↦ q * f0 t - z * f1 t - f2 t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    rw [mem_Ioi] at ht
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * t ^ (q - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (Or.inl ht.ne')
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-z * u - u ^ 2 / 2))
        ((-z - t) * Real.exp (-z * t - t ^ 2 / 2)) t := by
      have harg : HasDerivAt (fun u : ℝ ↦ -z * u - u ^ 2 / 2) (-z - t) t := by
        have hid := hasDerivAt_id t
        exact ((hid.const_mul (-z)).sub ((hid.pow 2).div_const 2)).congr_deriv (by simp)
      exact ((Real.hasDerivAt_exp _).comp t harg).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g', f0, f1, f2]
    have hq1 : (q + 1) - 1 = q := by ring
    have hq2 : (q + 2) - 1 = q + 1 := by ring
    have hrpow2 : t ^ (q + 1) = t ^ q * t := by
      rw [Real.rpow_add ht, Real.rpow_one]
    rw [hq1, hq2, hrpow2]
    ring
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [Real.zero_rpow hq.ne', zero_mul]
  have hcont0 : ContinuousWithinAt g (Set.Ici 0) 0 := by
    have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ q) 0 :=
      Real.continuousAt_rpow_const 0 q (Or.inr hq.le)
    have hexp : ContinuousAt (fun t : ℝ ↦ Real.exp (-z * t - t ^ 2 / 2)) 0 := by fun_prop
    exact (hrpow.mul hexp).continuousWithinAt
  have hg_top : Tendsto g atTop (𝓝 0) := by
    set C : ℝ := Real.exp ((|z| + 1) ^ 2 / 2)
    have h0 : Tendsto (fun t : ℝ ↦ t ^ q * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1 zero_lt_one
    have htop : Tendsto (fun t : ℝ ↦ C * (t ^ q * Real.exp (-t))) atTop (𝓝 0) := by
      simpa using h0.const_mul C
    refine squeeze_zero' ?_ ?_ htop
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [g]
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [g]
      have hexp : -z * t - t ^ 2 / 2 ≤ (|z| + 1) ^ 2 / 2 - t :=
        pcExp_bound_clean ht.le le_rfl
      calc
        t ^ q * Real.exp (-z * t - t ^ 2 / 2)
            ≤ t ^ q * Real.exp ((|z| + 1) ^ 2 / 2 - t) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg ht.le _)
        _ = C * (t ^ q * Real.exp (-t)) := by
              dsimp only [C]
              rw [show (|z| + 1) ^ 2 / 2 - t = (|z| + 1) ^ 2 / 2 + -t by ring, Real.exp_add]
              ring
  have hint0 : IntegrableOn f0 (Set.Ioi 0) volume := integrableOn_pcIntegrand hq z
  have hint1 : IntegrableOn f1 (Set.Ioi 0) volume :=
    integrableOn_pcIntegrand (by linarith : 0 < q + 1) z
  have hint2 : IntegrableOn f2 (Set.Ioi 0) volume :=
    integrableOn_pcIntegrand (by linarith : 0 < q + 2) z
  have hg'_int : IntegrableOn g' (Set.Ioi 0) volume :=
    ((hint0.const_mul q).sub (hint1.const_mul z)).sub hint2
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hg'_int hg_top
  rw [hg0, sub_self] at hFTC
  have hsplit : ∫ t : ℝ in Set.Ioi 0, g' t =
      q * pcInt q z - z * pcInt (q + 1) z - pcInt (q + 2) z := by
    have hAB : Integrable (fun t ↦ q * f0 t - z * f1 t) (volume.restrict (Set.Ioi 0)) :=
      (hint0.const_mul q).sub (hint1.const_mul z)
    dsimp only [g', pcInt]
    rw [integral_sub hAB hint2, integral_sub (hint0.const_mul q) (hint1.const_mul z),
      integral_const_mul, integral_const_mul]
  linarith [hFTC, hsplit]

/-! ### Definition and positivity -/

/-- The real Weber parabolic cylinder function $D_p(z)$ for real order $p < 0$, defined via its
convergent Laplace--Gaussian integral representation
$D_p(z) = \Gamma(-p)^{-1} e^{-z^2 / 4} \int_0^\infty t^{-p - 1} e^{-z t - t^2 / 2}\,dt$.
For $p \ge 0$, this integral representation is totalized to `0` and does not coincide with the
classical entire Weber function (e.g., classical $D_0(z) = e^{-z^2 / 4}$). -/
def parabolicCylinderD (p z : ℝ) : ℝ :=
  (Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) *
    ∫ t : ℝ in Set.Ioi 0, t ^ (-p - 1) * Real.exp (-z * t - t ^ 2 / 2)

/-- Definitional unfolding of `Real.parabolicCylinderD` (giving classical $D_p(z)$ for $p < 0$
and totalized to `0` for $p \ge 0$). -/
theorem parabolicCylinderD_def (p z : ℝ) :
    parabolicCylinderD p z = (Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) *
      ∫ t : ℝ in Set.Ioi 0, t ^ (-p - 1) * Real.exp (-z * t - t ^ 2 / 2) := by
  rfl

private lemma parabolicCylinderD_eq_pcInt (p z : ℝ) :
    parabolicCylinderD p z = (Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) * pcInt (-p) z := by
  rfl

/-- Strict positivity $D_p(z) > 0$ for every $p < 0$ and $z \in \mathbb{R}$. -/
theorem parabolicCylinderD_pos {p : ℝ} (hp : p < 0) (z : ℝ) : 0 < parabolicCylinderD p z := by
  have hq : 0 < -p := neg_pos.mpr hp
  rw [parabolicCylinderD_eq_pcInt]
  exact mul_pos (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hq)) (Real.exp_pos _))
    (pcInt_pos hq z)

/-- Nonvanishing $D_p(z) \ne 0$ for every $p < 0$ and $z \in \mathbb{R}$. -/
theorem parabolicCylinderD_ne_zero {p : ℝ} (hp : p < 0) (z : ℝ) : parabolicCylinderD p z ≠ 0 :=
  (parabolicCylinderD_pos hp z).ne'

/-! ### Derivative recurrence, regularity, and the Weber differential equation -/

/-- Differentiability and derivative recurrence for `Real.parabolicCylinderD`: for $p < 0$,
$D_p'(z) = -\frac{z}{2} D_p(z) + p D_{p - 1}(z)$. -/
theorem hasDerivAt_parabolicCylinderD {p : ℝ} (hp : p < 0) (z : ℝ) :
    HasDerivAt (parabolicCylinderD p)
      (-(z / 2) * parabolicCylinderD p z + p * parabolicCylinderD (p - 1) z) z := by
  have hq : 0 < -p := neg_pos.mpr hp
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 4)))
      (-(z / 2) * Real.exp (-(z ^ 2 / 4))) z := by
    have harg : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 4)) (-(z / 2)) z :=
      (((hasDerivAt_id z).pow 2).div_const 4).neg.congr_deriv (by simp; ring)
    exact ((Real.hasDerivAt_exp _).comp z harg).congr_deriv (by ring)
  have hmul : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 4)) * pcInt (-p) x)
      ((-(z / 2) * Real.exp (-(z ^ 2 / 4))) * pcInt (-p) z +
        Real.exp (-(z ^ 2 / 4)) * (-pcInt (-p + 1) z)) z :=
    hexp.mul (hasDerivAt_pcInt hq z)
  have heq : (fun x : ℝ ↦ (Real.Gamma (-p))⁻¹ * (Real.exp (-(x ^ 2 / 4)) * pcInt (-p) x)) =
      parabolicCylinderD p := by
    ext x
    rw [parabolicCylinderD_eq_pcInt]
    ring
  have hfull : HasDerivAt (parabolicCylinderD p)
      ((Real.Gamma (-p))⁻¹ * ((-(z / 2) * Real.exp (-(z ^ 2 / 4))) * pcInt (-p) z +
        Real.exp (-(z ^ 2 / 4)) * (-pcInt (-p + 1) z))) z := by
    rw [← heq]
    exact hmul.const_mul (Real.Gamma (-p))⁻¹
  refine hfull.congr_deriv ?_
  have hG1 : Real.Gamma (-(p - 1)) = (-p) * Real.Gamma (-p) := by
    rw [show -(p - 1) = -p + 1 by ring, Real.Gamma_add_one hq.ne']
  have hinv : p * ((-p) * Real.Gamma (-p))⁻¹ = -(Real.Gamma (-p))⁻¹ := by
    calc
      p * ((-p) * Real.Gamma (-p))⁻¹
          = -((-p) * ((-p)⁻¹ * (Real.Gamma (-p))⁻¹)) := by rw [mul_inv]; ring
      _ = -(((-p) * (-p)⁻¹) * (Real.Gamma (-p))⁻¹) := by ring
      _ = -(Real.Gamma (-p))⁻¹ := by rw [mul_inv_cancel₀ hq.ne', one_mul]
  rw [parabolicCylinderD_eq_pcInt, parabolicCylinderD_eq_pcInt, hG1,
    show -(p - 1) = -p + 1 by ring]
  calc
    (Real.Gamma (-p))⁻¹ * (-(z / 2) * Real.exp (-(z ^ 2 / 4)) * pcInt (-p) z +
        Real.exp (-(z ^ 2 / 4)) * -pcInt (-p + 1) z)
        = -(z / 2) * ((Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) * pcInt (-p) z) +
            -(Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) * pcInt (-p + 1) z := by ring
    _ = -(z / 2) * ((Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) * pcInt (-p) z) +
            p * (((-p) * Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) * pcInt (-p + 1) z) := by
          rw [← hinv]; ring

/-- Global differentiability of `Real.parabolicCylinderD p` on $\mathbb{R}$ for $p < 0$. -/
theorem differentiable_parabolicCylinderD {p : ℝ} (hp : p < 0) :
    Differentiable ℝ (parabolicCylinderD p) :=
  fun z ↦ (hasDerivAt_parabolicCylinderD hp z).differentiableAt

/-- Global continuity of `Real.parabolicCylinderD p` on $\mathbb{R}$ for $p < 0$. -/
theorem continuous_parabolicCylinderD {p : ℝ} (hp : p < 0) :
    Continuous (parabolicCylinderD p) :=
  (differentiable_parabolicCylinderD hp).continuous

/-- Derivative formula `deriv (Real.parabolicCylinderD p) z = -(z / 2) * D_p(z) + p * D_{p - 1}(z)`
for $p < 0$. -/
theorem deriv_parabolicCylinderD {p : ℝ} (hp : p < 0) (z : ℝ) :
    deriv (parabolicCylinderD p) z =
      -(z / 2) * parabolicCylinderD p z + p * parabolicCylinderD (p - 1) z :=
  (hasDerivAt_parabolicCylinderD hp z).deriv

private lemma contDiff_nat_parabolicCylinderD (n : ℕ) :
    ∀ {p : ℝ}, p < 0 → ContDiff ℝ n (parabolicCylinderD p) := by
  induction n with
  | zero =>
    intro p hp
    exact contDiff_zero.mpr (continuous_parabolicCylinderD hp)
  | succ n ih =>
    intro p hp
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨differentiable_parabolicCylinderD hp, by simp, ?_⟩
    have hderiv : deriv (parabolicCylinderD p) =
        fun z ↦ -(z / 2) * parabolicCylinderD p z + p * parabolicCylinderD (p - 1) z :=
      funext fun z ↦ deriv_parabolicCylinderD hp z
    rw [hderiv]
    exact ((contDiff_id.div_const 2).neg.mul (ih hp)).add
      (contDiff_const.mul (ih (by linarith : p - 1 < 0)))

/-- Global $C^\infty$-smoothness of `Real.parabolicCylinderD p` on $\mathbb{R}$ for $p < 0$. -/
theorem contDiff_parabolicCylinderD {p : ℝ} (hp : p < 0) :
    ContDiff ℝ ∞ (parabolicCylinderD p) :=
  contDiff_infty.mpr fun n ↦ contDiff_nat_parabolicCylinderD n hp

private lemma differentiable_deriv_parabolicCylinderD {p : ℝ} (hp : p < 0) :
    Differentiable ℝ (deriv (parabolicCylinderD p)) := by
  have hderiv : deriv (parabolicCylinderD p) =
      fun z ↦ -(z / 2) * parabolicCylinderD p z + p * parabolicCylinderD (p - 1) z :=
    funext fun z ↦ deriv_parabolicCylinderD hp z
  rw [hderiv]
  exact (((differentiable_id.div_const 2).neg).mul (differentiable_parabolicCylinderD hp)).add
    ((differentiable_parabolicCylinderD (by linarith : p - 1 < 0)).const_mul p)

private lemma parabolicCylinderD_recurrence {p : ℝ} (hp : p < 0) (z : ℝ) :
    p * (p - 1) * parabolicCylinderD (p - 2) z =
      -p * parabolicCylinderD p z + p * z * parabolicCylinderD (p - 1) z := by
  have hq : 0 < -p := neg_pos.mpr hp
  have hibp := pcInt_ibp hq z
  have hG1 : Real.Gamma (-(p - 1)) = (-p) * Real.Gamma (-p) := by
    rw [show -(p - 1) = -p + 1 by ring, Real.Gamma_add_one hq.ne']
  have hG2 : Real.Gamma (-(p - 2)) = (-p + 1) * (-p) * Real.Gamma (-p) := by
    rw [show -(p - 2) = (-p + 1) + 1 by ring, Real.Gamma_add_one (by linarith : -p + 1 ≠ 0),
      Real.Gamma_add_one hq.ne']
    ring
  have hinv1 : (-p) * ((-p) * Real.Gamma (-p))⁻¹ = (Real.Gamma (-p))⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  have hinv2 : p * (p - 1) * ((-p + 1) * (-p) * Real.Gamma (-p))⁻¹ = (Real.Gamma (-p))⁻¹ := by
    have hp1 : -p + 1 ≠ 0 := by linarith
    calc
      p * (p - 1) * ((-p + 1) * (-p) * Real.Gamma (-p))⁻¹
          = ((-p + 1) * (-p)) * (((-p + 1) * (-p))⁻¹ * (Real.Gamma (-p))⁻¹) := by
            rw [mul_inv]; ring
      _ = (((-p + 1) * (-p)) * ((-p + 1) * (-p))⁻¹) * (Real.Gamma (-p))⁻¹ := by ring
      _ = (Real.Gamma (-p))⁻¹ := by rw [mul_inv_cancel₀ (mul_ne_zero hp1 hq.ne'), one_mul]
  rw [parabolicCylinderD_eq_pcInt, parabolicCylinderD_eq_pcInt, parabolicCylinderD_eq_pcInt,
    hG1, hG2, show -(p - 1) = -p + 1 by ring, show -(p - 2) = -p + 2 by ring, hibp]
  calc
    p * (p - 1) * (((-p + 1) * (-p) * Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) *
        (-p * pcInt (-p) z - z * pcInt (-p + 1) z))
        = (p * (p - 1) * ((-p + 1) * (-p) * Real.Gamma (-p))⁻¹) * Real.exp (-(z ^ 2 / 4)) *
            (-p * pcInt (-p) z - z * pcInt (-p + 1) z) := by ring
    _ = (Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) *
            (-p * pcInt (-p) z - z * pcInt (-p + 1) z) := by rw [hinv2]
    _ = -p * ((Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) * pcInt (-p) z) +
          -z * ((-p) * ((-p) * Real.Gamma (-p))⁻¹) *
            Real.exp (-(z ^ 2 / 4)) * pcInt (-p + 1) z := by rw [hinv1]; ring
    _ = -p * ((Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) * pcInt (-p) z) +
          p * z * (((-p) * Real.Gamma (-p))⁻¹ * Real.exp (-(z ^ 2 / 4)) * pcInt (-p + 1) z) := by
          ring

/-- **Weber parabolic cylinder differential equation**: for $p < 0$ and all $z \in \mathbb{R}$,
$D_p''(z) + \bigl(p + \frac{1}{2} - \frac{z^2}{4}\bigr) D_p(z) = 0$. -/
theorem parabolicCylinderD_ode {p : ℝ} (hp : p < 0) (z : ℝ) :
    deriv (deriv (parabolicCylinderD p)) z +
      (p + 1 / 2 - z ^ 2 / 4) * parabolicCylinderD p z = 0 := by
  have hderiv_eq : deriv (parabolicCylinderD p) =
      fun x ↦ -(x / 2) * parabolicCylinderD p x + p * parabolicCylinderD (p - 1) x :=
    funext fun x ↦ deriv_parabolicCylinderD hp x
  have hd1 : HasDerivAt (fun x : ℝ ↦ -(x / 2)) (-(1 / 2)) z :=
    ((hasDerivAt_id z).div_const 2).neg.congr_deriv (by ring)
  have hd_term1 := hd1.mul (hasDerivAt_parabolicCylinderD hp z)
  have hd_term2 := (hasDerivAt_parabolicCylinderD (by linarith : p - 1 < 0) z).const_mul p
  have hd2 : HasDerivAt (deriv (parabolicCylinderD p))
      (-(1 / 2) * parabolicCylinderD p z +
        -(z / 2) * (-(z / 2) * parabolicCylinderD p z + p * parabolicCylinderD (p - 1) z) +
        p * (-(z / 2) * parabolicCylinderD (p - 1) z +
          (p - 1) * parabolicCylinderD (p - 1 - 1) z)) z := by
    rw [hderiv_eq]
    exact hd_term1.add hd_term2
  rw [hd2.deriv]
  have hrec := parabolicCylinderD_recurrence hp z
  rw [show p - 1 - 1 = p - 2 by ring]
  linear_combination hrec

private lemma hasDerivAt_neg_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) (s : ℝ) :
    HasDerivAt (fun t ↦ f (-t)) (-deriv f (-s)) s := by
  have h : HasDerivAt (f ∘ Neg.neg) (deriv f (-s) * -1) s :=
    (hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
  rw [mul_neg_one] at h
  exact h

/-- The reflected parabolic cylinder function $z \mapsto D_p(-z)$ solves the same Weber ODE
$y''(z) + \bigl(p + \frac{1}{2} - \frac{z^2}{4}\bigr) y(z) = 0$ on $\mathbb{R}$. -/
theorem parabolicCylinderD_neg_ode {p : ℝ} (hp : p < 0) (z : ℝ) :
    deriv (deriv (fun s ↦ parabolicCylinderD p (-s))) z +
      (p + 1 / 2 - z ^ 2 / 4) * parabolicCylinderD p (-z) = 0 := by
  have h1 : deriv (fun s ↦ parabolicCylinderD p (-s)) =
      fun s ↦ -deriv (parabolicCylinderD p) (-s) :=
    funext fun s ↦ (hasDerivAt_neg_comp (differentiable_parabolicCylinderD hp) s).deriv
  have hd2 : HasDerivAt (fun s ↦ -deriv (parabolicCylinderD p) (-s))
      (deriv (deriv (parabolicCylinderD p)) (-z)) z := by
    have hcomp := (hasDerivAt_neg_comp (differentiable_deriv_parabolicCylinderD hp) z).fun_neg
    simpa [neg_neg] using hcomp
  rw [h1, hd2.deriv]
  have hode := parabolicCylinderD_ode hp (-z)
  rwa [neg_sq] at hode

/-! ### Origin slope, Wronskian, linear independence, and ODE basis theorem -/

/-- Strict negativity of the slope at the origin: $D_p'(0) < 0$ for every $p < 0$. -/
theorem parabolicCylinderD_deriv_zero_neg {p : ℝ} (hp : p < 0) :
    deriv (parabolicCylinderD p) 0 < 0 := by
  rw [deriv_parabolicCylinderD hp 0]
  have hpos : 0 < parabolicCylinderD (p - 1) 0 := parabolicCylinderD_pos (by linarith) 0
  nlinarith [mul_neg_of_neg_of_pos hp hpos]

private lemma wronskian_eq_at_zero_weber {p : ℝ} {u v : ℝ → ℝ}
    (hu₁ : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hv₁ : Differentiable ℝ v) (hv₂ : Differentiable ℝ (deriv v))
    (hode_u : ∀ z, deriv (deriv u) z + (p + 1 / 2 - z ^ 2 / 4) * u z = 0)
    (hode_v : ∀ z, deriv (deriv v) z + (p + 1 / 2 - z ^ 2 / 4) * v z = 0) (z : ℝ) :
    u z * deriv v z - deriv u z * v z = u 0 * deriv v 0 - deriv u 0 * v 0 := by
  let W : ℝ → ℝ := fun w ↦ u w * deriv v w - deriv u w * v w
  have hW_deriv (w : ℝ) : HasDerivAt W 0 w := by
    refine (((hu₁ w).hasDerivAt.mul (hv₂ w).hasDerivAt).sub
      ((hu₂ w).hasDerivAt.mul (hv₁ w).hasDerivAt)).congr_deriv ?_
    linear_combination u w * hode_v w - v w * hode_u w
  exact is_const_of_deriv_eq_zero (fun w ↦ (hW_deriv w).differentiableAt)
    (fun w ↦ (hW_deriv w).deriv) z 0

private lemma differentiable_parabolicCylinderD_neg {p : ℝ} (hp : p < 0) :
    Differentiable ℝ (fun s ↦ parabolicCylinderD p (-s)) :=
  (differentiable_parabolicCylinderD hp).comp differentiable_neg

private lemma differentiable_deriv_parabolicCylinderD_neg {p : ℝ} (hp : p < 0) :
    Differentiable ℝ (deriv (fun s ↦ parabolicCylinderD p (-s))) := by
  have h1 : deriv (fun s ↦ parabolicCylinderD p (-s)) =
      fun s ↦ -deriv (parabolicCylinderD p) (-s) :=
    funext fun s ↦ (hasDerivAt_neg_comp (differentiable_parabolicCylinderD hp) s).deriv
  rw [h1]
  exact ((differentiable_deriv_parabolicCylinderD hp).comp differentiable_neg).neg

private lemma deriv_parabolicCylinderD_neg_zero {p : ℝ} (hp : p < 0) :
    deriv (fun s ↦ parabolicCylinderD p (-s)) 0 = -p * parabolicCylinderD (p - 1) 0 := by
  rw [(hasDerivAt_neg_comp (differentiable_parabolicCylinderD hp) 0).deriv, neg_zero,
    deriv_parabolicCylinderD hp 0]
  ring

/-- **Constant Wronskian of $D_p(z)$ and $D_p(-z)$**: for $p < 0$ and every $z \in \mathbb{R}$,
$W(D_p(z), D_p(-z)) = -2 p D_p(0) D_{p - 1}(0)$. -/
theorem wronskian_parabolicCylinderD {p : ℝ} (hp : p < 0) (z : ℝ) :
    parabolicCylinderD p z * deriv (fun s ↦ parabolicCylinderD p (-s)) z -
      deriv (parabolicCylinderD p) z * parabolicCylinderD p (-z) =
      -2 * p * parabolicCylinderD p 0 * parabolicCylinderD (p - 1) 0 := by
  rw [wronskian_eq_at_zero_weber (differentiable_parabolicCylinderD hp)
    (differentiable_deriv_parabolicCylinderD hp) (differentiable_parabolicCylinderD_neg hp)
    (differentiable_deriv_parabolicCylinderD_neg hp) (parabolicCylinderD_ode hp)
    (parabolicCylinderD_neg_ode hp) z]
  rw [deriv_parabolicCylinderD_neg_zero hp, deriv_parabolicCylinderD hp 0, neg_zero]
  ring

/-- Strict positivity of the Wronskian $W(D_p(z), D_p(-z)) > 0$ for $p < 0$ and
$z \in \mathbb{R}$. -/
theorem wronskian_parabolicCylinderD_pos {p : ℝ} (hp : p < 0) (z : ℝ) :
    0 < parabolicCylinderD p z * deriv (fun s ↦ parabolicCylinderD p (-s)) z -
      deriv (parabolicCylinderD p) z * parabolicCylinderD p (-z) := by
  rw [wronskian_parabolicCylinderD hp z]
  have h0 := parabolicCylinderD_pos hp 0
  have h1 := parabolicCylinderD_pos (by linarith : p - 1 < 0) 0
  have h2p : 0 < -2 * p := by linarith
  exact mul_pos (mul_pos h2p h0) h1

/-- Linear independence of $D_p(z)$ and $D_p(-z)$ on $\mathbb{R}$ for $p < 0$. -/
theorem eq_zero_of_mul_parabolicCylinderD_add_mul_neg_eq_zero {p : ℝ} (hp : p < 0)
    {c₁ c₂ : ℝ} (h : ∀ z, c₁ * parabolicCylinderD p z + c₂ * parabolicCylinderD p (-z) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let u : ℝ → ℝ := parabolicCylinderD p
  let v : ℝ → ℝ := fun s ↦ parabolicCylinderD p (-s)
  have hu := differentiable_parabolicCylinderD hp
  have hv := differentiable_parabolicCylinderD_neg hp
  have hder : c₁ * deriv u 0 + c₂ * deriv v 0 = 0 := by
    have hd := (((hu 0).hasDerivAt.const_mul c₁).add ((hv 0).hasDerivAt.const_mul c₂)).deriv
    rw [Pi.add_def, funext h, deriv_const] at hd
    exact hd.symm
  have hW : u 0 * deriv v 0 - deriv u 0 * v 0 ≠ 0 :=
    (wronskian_parabolicCylinderD_pos hp 0).ne'
  have hc1 : c₁ * (u 0 * deriv v 0 - deriv u 0 * v 0) = 0 := by
    linear_combination deriv v 0 * h 0 - v 0 * hder
  have hc2 : c₂ * (u 0 * deriv v 0 - deriv u 0 * v 0) = 0 := by
    linear_combination u 0 * hder - deriv u 0 * h 0
  exact ⟨(mul_eq_zero.mp hc1).resolve_right hW, (mul_eq_zero.mp hc2).resolve_right hW⟩

/-- **Basis representation for the Weber parabolic cylinder ODE**: for $p < 0$, every
twice-differentiable solution $y : \mathbb{R} \to \mathbb{R}$ of
$y''(z) + \bigl(p + \frac{1}{2} - \frac{z^2}{4}\bigr) y(z) = 0$ is uniquely a linear combination
$c_1 D_p(z) + c_2 D_p(-z)$. -/
theorem eq_mul_parabolicCylinderD_add_mul_neg_of_ode {p : ℝ} (hp : p < 0) {y : ℝ → ℝ}
    (hy₁ : Differentiable ℝ y) (hy₂ : Differentiable ℝ (deriv y))
    (hode : ∀ z, deriv (deriv y) z + (p + 1 / 2 - z ^ 2 / 4) * y z = 0) :
    ∃! c : ℝ × ℝ, ∀ z, y z = c.1 * parabolicCylinderD p z + c.2 * parabolicCylinderD p (-z) := by
  let u : ℝ → ℝ := parabolicCylinderD p
  let v : ℝ → ℝ := fun s ↦ parabolicCylinderD p (-s)
  let W₀ : ℝ := -2 * p * parabolicCylinderD p 0 * parabolicCylinderD (p - 1) 0
  have hW₀_pos : 0 < W₀ := by
    simpa only [W₀, wronskian_parabolicCylinderD hp 0] using wronskian_parabolicCylinderD_pos hp 0
  have hW₀_ne : W₀ ≠ 0 := hW₀_pos.ne'
  let c₁ : ℝ := (y 0 * deriv v 0 - deriv y 0 * v 0) / W₀
  let c₂ : ℝ := (u 0 * deriv y 0 - deriv u 0 * y 0) / W₀
  have hexist (z : ℝ) : y z = c₁ * u z + c₂ * v z := by
    have hWyv := wronskian_eq_at_zero_weber hy₁ hy₂ (differentiable_parabolicCylinderD_neg hp)
      (differentiable_deriv_parabolicCylinderD_neg hp) hode (parabolicCylinderD_neg_ode hp) z
    have hWuy := wronskian_eq_at_zero_weber (differentiable_parabolicCylinderD hp)
      (differentiable_deriv_parabolicCylinderD hp) hy₁ hy₂ (parabolicCylinderD_ode hp) hode z
    have hWuv := wronskian_parabolicCylinderD hp z
    have hWmul : W₀ * y z =
        (y 0 * deriv v 0 - deriv y 0 * v 0) * u z +
          (u 0 * deriv y 0 - deriv u 0 * y 0) * v z := by
      dsimp only [W₀, u, v] at hWuv ⊢
      linear_combination y z * hWuv.symm + u z * hWyv + v z * hWuy
    calc
      y z = (W₀ * y z) / W₀ := (mul_div_cancel_left₀ (y z) hW₀_ne).symm
      _ = ((y 0 * deriv v 0 - deriv y 0 * v 0) * u z +
            (u 0 * deriv y 0 - deriv u 0 * y 0) * v z) / W₀ := by rw [hWmul]
      _ = c₁ * u z + c₂ * v z := by dsimp only [c₁, c₂]; ring
  refine ⟨(c₁, c₂), hexist, ?_⟩
  rintro ⟨d₁, d₂⟩ hd
  have hdiff (z : ℝ) : (d₁ - c₁) * u z + (d₂ - c₂) * v z = 0 := by
    linarith [hd z, hexist z]
  obtain ⟨h1, h2⟩ := eq_zero_of_mul_parabolicCylinderD_add_mul_neg_eq_zero hp hdiff
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-! ### Exact origin value at order $p = -1$ -/

/-- Exact value of the parabolic cylinder function of order $-1$ at the origin:
$D_{-1}(0) = \sqrt{\pi / 2}$. -/
theorem parabolicCylinderD_neg_one_zero :
    parabolicCylinderD (-1) 0 = Real.sqrt (Real.pi / 2) := by
  rw [parabolicCylinderD_def]
  have hG : Real.Gamma (-(-1 : ℝ)) = 1 := by simp [Real.Gamma_one]
  have hexp : Real.exp (-((0 : ℝ) ^ 2 / 4)) = 1 := by simp
  have hint_eq : (∫ t : ℝ in Set.Ioi 0,
      t ^ (-(-1 : ℝ) - 1) * Real.exp (-0 * t - t ^ 2 / 2)) =
      ∫ t : ℝ in Set.Ioi 0, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show -(-1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, one_mul]
    congr 1
    ring
  rw [hG, inv_one, hexp, mul_one, one_mul, hint_eq, integral_gaussian_Ioi (1 / 2)]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  ring

end Real
