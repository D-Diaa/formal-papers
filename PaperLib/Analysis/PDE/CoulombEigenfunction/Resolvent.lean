/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Yukawa Resolvent Kernel and Exact 3D Yukawa–Coulomb Identities

Under standard Lean axioms, resolvent kernel machinery on finite-dimensional real inner product
spaces and exact 3D Yukawa–Coulomb convolution identities supporting multi-center $N$-particle
Coulomb Schrödinger regularity (`SingleParticleBounds.lean`).

## Main declarations

* `yukawaKernel`, `yukawaConv`: the Yukawa resolvent kernel
  $G_\lambda(z) = \int_0^\infty e^{-\lambda^2 t} K_t(z)\, dt$ on a finite-dimensional real inner
  product space $E$, with positivity, $\int G_\lambda = \lambda^{-2}$, exponential-weight bound
  $e^{\kappa \|z\|} G_\lambda(z) \le 2^{d/2 - 1} G_{\lambda/2}(z)$, fundamental solution identity
  $G_\lambda \star ((-\Delta + \lambda^2) \varphi) = \varphi$, and $C^1$ / Hölder estimates.
* `yukawaKernel_three`, `yukawaCoulombAux`, `integral_heatKernel_three_inv_norm`,
  `integral_yukawaKernel_three_inv_norm`: exact 3D Yukawa formula
  $G_\lambda^{(3)}(u) = e^{-\lambda \|u\|} / (4\pi \|u\|)$ and exact 3D Yukawa–Coulomb convolution
  $\int_{\mathbb{R}^3} G_\lambda^{(3)}(u - v) \|v\|^{-1}\, dv = (1 - e^{-\lambda \|u\|}) /
  (\lambda^2 \|u\|)$ with uniform $L^\infty$ bound $\lambda^{-1}$ and global Lipschitz bound $1/2$.

## Source correspondence

Standard Lean axioms Layer 3 resolvent infrastructure supporting Kato (1957) Lipschitz regularity
and Fournais–Sørensen (2018) single-particle derivative bounds (see `SingleParticleBounds.lean`).
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

/-! ### Elementary Time-Integral Bounds -/

theorem integrableOn_rpow_mul_exp_Ioi {a c : ℝ} (ha : -1 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-c * t)) (Ioi 0) volume := by
  have h01 : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-c * t)) (Ioc 0 1) volume := by
    refine (intervalIntegral.intervalIntegrable_rpow' ha).1.mono'
      (((continuousOn_id.rpow_const fun t (ht : t ∈ Ioc 0 1) ↦ Or.inl ht.1.ne').mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le)]
    exact mul_le_of_le_one_right (rpow_nonneg ht.1.le _) (exp_le_one_iff.mpr (by nlinarith [ht.1]))
  have h1i : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-c * t)) (Ioi 1) volume := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max a 0)
    have hma : a ≤ m := (le_max_left a 0).trans hm.le
    have hpow : ∀ t ∈ Ioi (1 : ℝ),
        t ^ a ≤ (Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m * Real.exp (c / 2 * t) := fun t ht ↦ by
      have h1t : (0 : ℝ) < t := zero_lt_one.trans ht
      have hle1 : t ^ a ≤ t ^ m := by
        simpa [rpow_natCast] using rpow_le_rpow_of_exponent_le ht.le hma
      have hexp := pow_div_factorial_le_exp (c / 2 * t) (by positivity) m
      rw [div_le_iff₀ (by positivity), mul_pow] at hexp
      have hinv : (c / 2)⁻¹ ^ m * (c / 2) ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
      calc t ^ a ≤ t ^ m := hle1
        _ = (c / 2)⁻¹ ^ m * ((c / 2) ^ m * t ^ m) := by rw [← mul_assoc, hinv, one_mul]
        _ ≤ (c / 2)⁻¹ ^ m * (Real.exp (c / 2 * t) * (Nat.factorial m : ℝ)) := by gcongr
        _ = (Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m * Real.exp (c / 2 * t) := by ring
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) 1).const_mul
        ((Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m)).mono'
      (((continuousOn_id.rpow_const fun t (ht : t ∈ Ioi (1 : ℝ)) ↦
        Or.inl (zero_lt_one.trans ht).ne').mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (zero_lt_one.trans ht).le _) (exp_pos _).le)]
    calc t ^ a * Real.exp (-c * t)
        ≤ ((Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m * Real.exp (c / 2 * t)) * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right (hpow t ht) (exp_pos _).le
      _ = (Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m * Real.exp (-(c / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1i

theorem integral_rpow_mul_exp_Ioi_eq {a c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi (0 : ℝ), t ^ a * Real.exp (-c * t)) =
      c ^ (-(a + 1)) * ∫ s in Ioi (0 : ℝ), s ^ a * Real.exp (-s) := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ s ^ a * Real.exp (-s)) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul] at hsub
  have heq : (∫ t in Ioi (0 : ℝ), (c * t) ^ a * Real.exp (-(c * t))) =
      c ^ a * ∫ t in Ioi (0 : ℝ), t ^ a * Real.exp (-c * t) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [mul_rpow hc.le ht.le, neg_mul]; ring
  rw [heq] at hsub
  have h1 : (∫ t in Ioi (0 : ℝ), t ^ a * Real.exp (-c * t)) =
      c⁻¹ * (c ^ a)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ a * Real.exp (-s) := by
    have := congrArg (fun x ↦ (c ^ a)⁻¹ * x) hsub
    rw [inv_mul_cancel_left₀ (rpow_pos_of_pos hc a).ne'] at this
    rw [this]; ring
  rw [h1, ← rpow_neg_one c, ← rpow_neg hc.le, ← rpow_add hc]; congr 2; ring

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) = c⁻¹ := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-c * s)))
      (Real.exp (-c * t)) t := fun t _ ↦ by
    refine (((hasDerivAt_id t).const_mul (-c)).exp.const_mul c⁻¹).neg.congr_deriv ?_
    simp only [id_eq]; field_simp [hc.ne']
  have hinf : Tendsto (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-c * s))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul c⁻¹).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0) hinf

/-! ### Yukawa Resolvent Kernel on a Euclidean Space -/

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Yukawa resolvent kernel** on a finite-dimensional real inner product space `E`:
`G_λ(z) = ∫₀^∞ e^{-λ² t} K_t(z) dt`, fundamental solution of `-Δ + λ²`. -/
def yukawaKernel (lam : ℝ) (z : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * heatKernel t z

theorem yukawaKernel_def (lam : ℝ) (z : E) :
    yukawaKernel lam z = ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * heatKernel t z := by
  rw [yukawaKernel]

theorem yukawaKernel_nonneg (lam : ℝ) (z : E) : 0 ≤ yukawaKernel lam z := by
  rw [yukawaKernel_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (exp_pos _).le (heatKernel_pos ht z).le

@[simp] theorem yukawaKernel_neg (lam : ℝ) (z : E) :
    yukawaKernel lam (-z) = yukawaKernel lam z := by
  simp [yukawaKernel_def]

private lemma measurable_exp_mul_heatKernel [MeasurableSpace E] [BorelSpace E] (lam : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (z : E) ↦
      Real.exp (-lam ^ 2 * t) * heatKernel t z) := by
  have hK : Measurable (Function.uncurry fun (t : ℝ) (z : E) ↦ heatKernel t z) := by
    simp only [heatKernel_apply]
    fun_prop
  exact (measurable_exp.comp (measurable_const.mul measurable_fst)).mul hK

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_prod_exp_mul_heatKernel {lam : ℝ} (hlam : 0 < lam) :
    Integrable (Function.uncurry fun (t : ℝ) (z : E) ↦
      Real.exp (-lam ^ 2 * t) * heatKernel t z)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
  refine (integrable_prod_iff (measurable_exp_mul_heatKernel (E := E) lam).aestronglyMeasurable).mpr
    ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Function.uncurry]
    exact (integrable_heatKernel (E := E) ht).const_mul _
  · have heq : ∀ t ∈ Ioi (0 : ℝ),
        (∫ z : E, ‖Real.exp (-lam ^ 2 * t) * heatKernel t z‖) = Real.exp (-lam ^ 2 * t) := by
      intro t ht
      simp_rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le)]
      rw [integral_const_mul, integral_heatKernel ht, mul_one]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0).congr_fun
      (fun t ht ↦ (heq t ht).symm) measurableSet_Ioi

theorem integrable_yukawaKernel {lam : ℝ} (hlam : 0 < lam) :
    Integrable (yukawaKernel lam : E → ℝ) volume :=
  (integrable_prod_exp_mul_heatKernel (E := E) hlam).integral_prod_right

theorem integral_yukawaKernel {lam : ℝ} (hlam : 0 < lam) :
    ∫ z : E, yukawaKernel lam z = (lam ^ 2)⁻¹ := by
  calc ∫ z : E, yukawaKernel lam z
      = ∫ z : E, ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * heatKernel t z := rfl
    _ = ∫ t in Ioi (0 : ℝ), ∫ z : E, Real.exp (-lam ^ 2 * t) * heatKernel t z :=
        (integral_integral_swap (integrable_prod_exp_mul_heatKernel (E := E) hlam)).symm
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [integral_const_mul, integral_heatKernel ht, mul_one]
    _ = (lam ^ 2)⁻¹ := integral_exp_neg_mul_Ioi (sq_pos_of_pos hlam)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise exponential weight absorption for the heat kernel:
`e^{κ ‖z‖} e^{-λ² t} K_t(z) ≤ 2^{d/2} e^{-(λ/2)² (2t)} K_{2t}(z)` whenever `0 ≤ κ` and `2κ ≤ λ`. -/
theorem exp_mul_heatKernel_le {lam κ t : ℝ} (hκ : 0 ≤ κ) (hlam : 2 * κ ≤ lam) (ht : 0 < t)
    (z : E) :
    Real.exp (κ * ‖z‖) * (Real.exp (-lam ^ 2 * t) * heatKernel t z) ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (Real.exp (-(lam / 2) ^ 2 * (2 * t)) * heatKernel (2 * t) z) := by
  have h1 : κ * ‖z‖ ≤ ‖z‖ ^ 2 / (8 * t) + 2 * κ ^ 2 * t := by
    have hsq : 0 ≤ (‖z‖ - 4 * κ * t) ^ 2 / (8 * t) := div_nonneg (sq_nonneg _) (by positivity)
    have heq : ‖z‖ ^ 2 / (8 * t) + 2 * κ ^ 2 * t - κ * ‖z‖ = (‖z‖ - 4 * κ * t) ^ 2 / (8 * t) := by
      field_simp; ring
    linarith
  have h2 : 2 * κ ^ 2 * t ≤ lam ^ 2 / 2 * t := mul_le_mul_of_nonneg_right (by nlinarith) ht.le
  have h3 : -(lam / 2) ^ 2 * (2 * t) = -(lam ^ 2 / 2 * t) := by ring
  have hneg : -‖z‖ ^ 2 / (8 * t) = -(‖z‖ ^ 2 / (8 * t)) := neg_div _ _
  have hexp : κ * ‖z‖ + (-lam ^ 2 * t) + (-‖z‖ ^ 2 / (8 * t)) ≤ -(lam / 2) ^ 2 * (2 * t) := by
    linarith
  rw [heatKernel_eq_mul_heatKernel_two_mul z]
  have hK : 0 ≤ heatKernel (2 * t) z := (heatKernel_pos (by positivity) z).le
  calc Real.exp (κ * ‖z‖) * (Real.exp (-lam ^ 2 * t) *
        ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (8 * t)) *
          heatKernel (2 * t) z))
      = (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (Real.exp (κ * ‖z‖ + (-lam ^ 2 * t) + (-‖z‖ ^ 2 / (8 * t))) * heatKernel (2 * t) z) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (Real.exp (-(lam / 2) ^ 2 * (2 * t)) * heatKernel (2 * t) z) := by gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Exponential-weight absorption for the Yukawa kernel**:
`e^{κ ‖z‖} G_λ(z) ≤ 2^{d/2 - 1} G_{λ/2}(z)` for all `z ≠ 0` (and a.e. `z`) when `0 ≤ κ`, `0 < λ`,
and `2κ ≤ λ`. -/
theorem exp_mul_yukawaKernel_le {lam κ : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam) (h2κ : 2 * κ ≤ lam)
    {z : E} (hz : z ≠ 0) :
    Real.exp (κ * ‖z‖) * yukawaKernel lam z ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) / 2 * yukawaKernel (lam / 2) z := by
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * s) * heatKernel s z)
      (Ioi 0) volume := by
    have hr : 0 < ‖z‖ ^ 2 / 4 := by positivity
    have hcontIoi : ContinuousOn (fun s : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * s) * heatKernel s z)
        (Ioi 0) := by
      refine (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      simp_rw [heatKernel_apply]
      refine ((continuousOn_const.mul continuousOn_id).rpow_const fun s (hs : s ∈ Ioi (0 : ℝ)) ↦
          Or.inl (mul_pos (mul_pos (by norm_num) pi_pos) hs).ne').mul
        (continuous_exp.comp_continuousOn (continuousOn_const.div
          (continuousOn_const.mul continuousOn_id)
          fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ (mul_pos (by norm_num) hs).ne'))
    have h01 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * s) * heatKernel s z)
        (Ioc 0 1) volume := by
      obtain ⟨m, hm⟩ := exists_nat_gt ((Module.finrank ℝ E : ℝ) / 2)
      set B : ℝ := (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (Nat.factorial m : ℝ) * (‖z‖ ^ 2 / 4)⁻¹ ^ m
      refine (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
        ((hcontIoi.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := hs.1
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos hs0 z).le)]
      have hexp : Real.exp (-‖z‖ ^ 2 / (4 * s)) ≤
          (Nat.factorial m : ℝ) * (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m := by
        have h := pow_div_factorial_le_exp (‖z‖ ^ 2 / (4 * s)) (by positivity) m
        rw [div_le_iff₀ (by positivity)] at h
        rw [show -‖z‖ ^ 2 / (4 * s) = -(‖z‖ ^ 2 / (4 * s)) by ring, Real.exp_neg,
          inv_le_iff_one_le_mul₀' (exp_pos _)]
        have h2 := mul_le_mul_of_nonneg_left h
          (by positivity : (0 : ℝ) ≤ (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m)
        have h1 : (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m * (‖z‖ ^ 2 / (4 * s)) ^ m = 1 := by
          rw [← mul_pow, ← mul_pow,
            show (‖z‖ ^ 2 / 4)⁻¹ * s * (‖z‖ ^ 2 / (4 * s)) = 1 by field_simp [hr.ne', hs0.ne'],
            one_pow]
        linarith
      have hs_pow : s ^ (-(Module.finrank ℝ E : ℝ) / 2) * s ^ m ≤ 1 := by
        rw [← rpow_natCast s m, ← rpow_add hs0]; exact rpow_le_one hs0.le hs.2 (by linarith)
      calc Real.exp (-(lam / 2) ^ 2 * s) * heatKernel s z
          ≤ 1 * heatKernel s z := by
            gcongr
            · exact (heatKernel_pos hs0 z).le
            · exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg (lam / 2)])
        _ = (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              (s ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * s))) := by
            rw [one_mul, heatKernel_apply, mul_rpow (by positivity) hs0.le]; ring
        _ ≤ B * (s ^ (-(Module.finrank ℝ E : ℝ) / 2) * s ^ m) := by
            calc _ ≤ (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                  (s ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                    ((Nat.factorial m : ℝ) * (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m)) := by gcongr
              _ = _ := by dsimp only [B]; ring
        _ ≤ B := mul_le_of_le_one_right (by positivity) hs_pow
    have h1i : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * s) * heatKernel s z)
        (Ioi 1) volume := by
      have hexp := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos (half_pos hlam))) 1
      refine (hexp.const_mul ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono'
        ((hcontIoi.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := zero_lt_one.trans hs
      have hpow : (4 * π * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤
          (4 * π * 1) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
        rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos, mem_Ioi.mp hs])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos hs0 z).le)]
      calc Real.exp (-(lam / 2) ^ 2 * s) * heatKernel s z
          ≤ Real.exp (-(lam / 2) ^ 2 * s) * (4 * π * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (heatKernel_le hs0 z) (exp_pos _).le
        _ ≤ Real.exp (-(lam / 2) ^ 2 * s) * (4 * π * 1) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpow (exp_pos _).le
        _ = _ := by rw [mul_one]; ring
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h01.union h1i
  have hint_sub : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * (2 * t)) * heatKernel (2 * t) z)
      (Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (((integrable_indicator_iff measurableSet_Ioi).mpr hint_rhs).comp_mul_left'
        two_ne_zero).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (mem_Ioi.mpr (mul_pos two_pos ht)),
        Set.indicator_of_mem (mem_Ioi.mpr ht)]
    · rw [Set.indicator_of_notMem (by simp only [mem_Ioi]; linarith : 2 * t ∉ Ioi (0 : ℝ)),
        Set.indicator_of_notMem (ht : t ∉ Ioi (0 : ℝ))]
  rw [yukawaKernel_def, yukawaKernel_def, ← integral_const_mul]
  refine (integral_mono_of_nonneg (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (heatKernel_pos ht z).le))
    (hint_sub.const_mul _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact exp_mul_heatKernel_le hκ h2κ ht z)).trans_eq ?_
  rw [integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * s) * heatKernel s z) (0 : ℝ) two_pos
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [hsub]; ring

theorem integrable_exp_mul_yukawaKernel {lam κ : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam)
    (h2κ : 2 * κ ≤ lam) :
    Integrable (fun z : E ↦ Real.exp (κ * ‖z‖) * yukawaKernel lam z) volume := by
  by_cases hE : Nontrivial E
  · have hne0 : ∀ᵐ z : E ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    refine ((integrable_yukawaKernel (E := E) (half_pos hlam)).const_mul
      ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) / 2)).mono' ?_ ?_
    · exact ((continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable.mul
        (integrable_yukawaKernel (E := E) hlam).aestronglyMeasurable)
    · filter_upwards [hne0] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (yukawaKernel_nonneg lam z))]
      exact exp_mul_yukawaKernel_le hκ hlam h2κ hz
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hconst : (fun z : E ↦ Real.exp (κ * ‖z‖) * yukawaKernel lam z) =
        fun z : E ↦ Real.exp (κ * ‖(0 : E)‖) * yukawaKernel lam z := funext fun z ↦ by
      rw [Subsingleton.elim z 0]
    rw [hconst]
    exact (integrable_yukawaKernel (E := E) hlam).const_mul _

/-- **Yukawa convolution operator** `(G_λ ⋆ g)(x) = ∫ y, G_λ(x - y) • g y`. -/
def yukawaConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (lam : ℝ) (g : E → F) (x : E) : F :=
  ∫ y : E, yukawaKernel lam (x - y) • g y

theorem yukawaConv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (lam : ℝ) (g : E → F) (x : E) :
    yukawaConv lam g x = ∫ y : E, yukawaKernel lam (x - y) • g y := by
  rw [yukawaConv]

theorem yukawaConv_eq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (lam : ℝ) (g : E → F) (x : E) :
    yukawaConv lam g x = ∫ z : E, yukawaKernel lam z • g (x - z) := by
  rw [yukawaConv_def]
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z : E ↦ yukawaKernel lam (x - z) • g z) volume x).symm

/-- Representation of `G_λ ⋆ g` as the Laplace transform of the heat semigroup `K_t ⋆ g`. -/
theorem yukawaConv_eq_integral_heatKernel_convolution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {lam M : ℝ} (hlam : 0 < lam) {g : E → F}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    yukawaConv lam g x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x := by
  have hM' : ∀ᵐ z : E ∂volume, ‖g (x - z)‖ ≤ M :=
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x).ae hM
  have hprod : Integrable (Function.uncurry fun (t : ℝ) (z : E) ↦
      (Real.exp (-lam ^ 2 * t) * heatKernel t z) • g (x - z))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    refine ((integrable_prod_exp_mul_heatKernel (E := E) hlam).mul_const M).mono' ?_ ?_
    · exact (measurable_exp_mul_heatKernel (E := E) lam).aestronglyMeasurable.smul
        (hg.comp_quasiMeasurePreserving
          ((quasiMeasurePreserving_sub_left_of_right_invariant volume x).comp
            Measure.quasiMeasurePreserving_snd))
    · have hprod_ae : ∀ᵐ p : ℝ × E ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)),
          0 < p.1 ∧ ‖g (x - p.2)‖ ≤ M :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
          (Measure.quasiMeasurePreserving_snd.ae hM')
      filter_upwards [hprod_ae] with p ⟨ht, hgp⟩
      rw [Function.uncurry_apply_pair, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos ht p.2).le)]
      exact mul_le_mul_of_nonneg_left hgp (mul_nonneg (exp_pos _).le (heatKernel_pos ht p.2).le)
  rw [yukawaConv_eq_sub]
  calc ∫ z : E, yukawaKernel lam z • g (x - z)
      = ∫ z : E, ∫ t in Ioi (0 : ℝ), (Real.exp (-lam ^ 2 * t) * heatKernel t z) • g (x - z) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [yukawaKernel_def, ← integral_smul_const]
    _ = ∫ t in Ioi (0 : ℝ), ∫ z : E, (Real.exp (-lam ^ 2 * t) * heatKernel t z) • g (x - z) :=
        (integral_integral_swap hprod).symm
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp_rw [mul_smul, integral_smul, convolution_def, ContinuousLinearMap.lsmul_apply]

theorem norm_yukawaConv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {lam M : ℝ} (hlam : 0 < lam) {g : E → F} (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    ‖yukawaConv lam g x‖ ≤ (lam ^ 2)⁻¹ * M := by
  have hM' : ∀ᵐ z : E ∂volume, ‖g (x - z)‖ ≤ M :=
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x).ae hM
  rw [yukawaConv_eq_sub]
  refine (norm_integral_le_of_norm_le ((integrable_yukawaKernel (E := E) hlam).mul_const M)
    (by
      filter_upwards [hM'] with z hz
      rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam z)]
      exact mul_le_mul_of_nonneg_left hz (yukawaKernel_nonneg lam z))).trans_eq ?_
  rw [integral_mul_const, integral_yukawaKernel hlam]

theorem holderWith_yukawaConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {lam M : ℝ} (hlam : 0 < lam) {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {H α : ℝ≥0} (hH : HolderWith H α g) (x y : E) :
    ‖yukawaConv lam g x - yukawaConv lam g y‖ ≤ (lam ^ 2)⁻¹ * H * ‖x - y‖ ^ (α : ℝ) := by
  have hint : ∀ u : E, Integrable (fun z : E ↦ yukawaKernel lam z • g (u - z)) volume := fun u ↦ by
    have hMu := (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) u).ae hM
    refine ((integrable_yukawaKernel (E := E) hlam).mul_const M).mono'
      ((integrable_yukawaKernel (E := E) hlam).aestronglyMeasurable.smul
        (hg.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume u))) ?_
    filter_upwards [hMu] with z hz
    rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam z)]
    exact mul_le_mul_of_nonneg_left hz (yukawaKernel_nonneg lam z)
  rw [yukawaConv_eq_sub, yukawaConv_eq_sub, ← integral_sub (hint x) (hint y)]
  have hsub : ∀ z : E, yukawaKernel lam z • g (x - z) - yukawaKernel lam z • g (y - z) =
      yukawaKernel lam z • (g (x - z) - g (y - z)) := fun z ↦ (smul_sub _ _ _).symm
  simp_rw [hsub]
  refine (norm_integral_le_of_norm_le
    ((integrable_yukawaKernel (E := E) hlam).mul_const ((H : ℝ) * ‖x - y‖ ^ (α : ℝ)))
    (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam z)]
    refine mul_le_mul_of_nonneg_left ?_ (yukawaKernel_nonneg lam z)
    have hd := hH.dist_le (x - z) (y - z)
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hd
  · rw [integral_mul_const, integral_yukawaKernel hlam, mul_assoc]

/-- **Fundamental solution identity for the Yukawa kernel**:
for every `φ ∈ C_c²(E, F)` and `λ > 0`, `G_λ ⋆ ((-Δ + λ²) φ) = φ`. -/
theorem yukawaConv_neg_laplacian_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {lam : ℝ} (hlam : 0 < lam) {φ : E → F} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (x : E) :
    yukawaConv lam (fun y ↦ -Δ φ y + lam ^ 2 • φ y) x = φ x := by
  obtain ⟨C₀, hC₀⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨C₂, hC₂⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support hφc.laplacian
  set g : E → F := fun y ↦ -Δ φ y + lam ^ 2 • φ y
  have hg_cont : Continuous g :=
    hφ.continuous_laplacian.neg.add (continuous_const.smul hφ.continuous)
  have hg_bdd : ∀ᵐ y, ‖g y‖ ≤ C₂ + lam ^ 2 * C₀ := ae_of_all _ fun y ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg lam)]
    exact add_le_add (hC₂ y) (mul_le_mul_of_nonneg_left (hC₀ y) (sq_nonneg lam))
  rw [yukawaConv_eq_integral_heatKernel_convolution hlam hg_cont.aestronglyMeasurable hg_bdd x]
  set h₀ : ℝ → F := fun t ↦ -(Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ φ) x)
  set h : ℝ → F := fun t ↦ if t = 0 then -φ x else h₀ t
  have hzero : Tendsto h₀ (𝓝[>] 0) (𝓝 (-φ x)) := by
    have ht1 : Tendsto (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) :=
        continuous_exp.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ ↦ (heatKernel t ⋆ φ) x) (𝓝[>] 0) (𝓝 (φ x)) :=
      (tendsto_heatKernel_convolution hφ.continuous.aestronglyMeasurable (ae_of_all _ hC₀)
        hφ.continuous.continuousAt).comp (tendsto_id.prodMk tendsto_const_nhds)
    simpa [h₀] using (ht1.smul ht2).neg
  have hcont : ContinuousWithinAt h (Ici 0) 0 := by
    have hIci : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
      ext s; simp [le_iff_lt_or_eq, eq_comm]
    rw [ContinuousWithinAt, show h 0 = -φ x by simp [h], hIci, nhdsWithin_union,
      nhdsWithin_singleton]
    refine Tendsto.sup ?_ (tendsto_pure_left.2 fun s hs ↦ by simpa [h] using mem_of_mem_nhds hs)
    exact hzero.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by simp [h, ht.ne'])
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt h (Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam ^ 2 * s))
        (-lam ^ 2 * Real.exp (-lam ^ 2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam ^ 2)).exp
    have h2 : HasDerivAt (fun s : ℝ ↦ (heatKernel s ⋆ φ) x) ((heatKernel t ⋆ Δ φ) x) t :=
      hasDerivAt_heatKernel_convolution_of_hasCompactSupport hφ hφc ht x
    have hprod := (h1.smul h2).neg
    have hlin : (heatKernel t ⋆ g) x =
        -(heatKernel t ⋆ Δ φ) x + lam ^ 2 • (heatKernel t ⋆ φ) x := by
      have hI1 : Integrable (fun z : E ↦ heatKernel t z • (-Δ φ (x - z))) volume := by
        refine ((integrable_heatKernel ht).mul_const C₂).mono'
          (((contDiff_heatKernel t (k := 0)).continuous.aestronglyMeasurable).smul
            (hφ.continuous_laplacian.neg.aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_left_of_right_invariant volume x)))
          (ae_of_all _ fun z ↦ by
            rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht z).le, norm_neg]
            exact mul_le_mul_of_nonneg_left (hC₂ _) (heatKernel_pos ht z).le)
      have hI2 : Integrable (fun z : E ↦ heatKernel t z • (lam ^ 2 • φ (x - z))) volume := by
        refine ((integrable_heatKernel ht).mul_const (lam ^ 2 * C₀)).mono'
          (((contDiff_heatKernel t (k := 0)).continuous.aestronglyMeasurable).smul
            ((continuous_const.smul hφ.continuous).aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_left_of_right_invariant volume x)))
          (ae_of_all _ fun z ↦ by
            rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht z).le, norm_smul,
              Real.norm_of_nonneg (sq_nonneg lam)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC₀ _) (sq_nonneg lam))
              (heatKernel_pos ht z).le)
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, g, smul_add]
      rw [integral_add hI1 hI2]
      simp_rw [smul_neg, integral_neg, smul_comm (heatKernel t _) (lam ^ 2), integral_smul]
    have heq_ev : h =ᶠ[𝓝 t] h₀ :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [h, hs.ne']
    refine (hprod.congr_of_eventuallyEq heq_ev).congr_deriv ?_
    rw [hlin, smul_add, smul_neg, smul_smul, neg_add]
    congr 1
    rw [← neg_smul, neg_mul, neg_neg, mul_comm]
  have hinf : Tendsto h atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * C₀) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [h, ht.ne', ↓reduceIte, h₀, norm_neg, norm_smul,
        Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht (ae_of_all _ hC₀) x)
        (exp_pos _).le
    · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hlam)))
      simpa using hexp0.mul_const C₀
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x)
      (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0).mul_const
      (C₂ + lam ^ 2 * C₀)).mono' ?_ ?_
    · have hsm : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x)
          (Ioi 0) := fun t ht ↦ by
        have hd := hasDerivAt_heatKernel_convolution ht hg_bdd x
        exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.smul
          hd.continuousAt).continuousWithinAt
      exact hsm.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht hg_bdd x) (exp_pos _).le
  simpa [h] using integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hinf

/-! ### First-Derivative Estimates for `yukawaConv` -/

theorem aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : AEStronglyMeasurable g volume) (M : ℝ) (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    (m : ℕ) (x : E) :
    AEStronglyMeasurable (fun t : ℝ ↦ iteratedFDeriv ℝ m (heatKernel t ⋆ g) x)
      (volume.restrict (Ioi 0)) := by
  have heq : (fun t : ℝ ↦ iteratedFDeriv ℝ m (heatKernel t ⋆ g) x) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ ∫ z : E,
        (t ^ (-(Module.finrank ℝ E + m : ℝ) / 2) •
          iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) (t ^ (-1 / 2 : ℝ) • z)).smulRight
          (g (x - z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [iteratedFDeriv_heatKernel_convolution ht hg hM m x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [iteratedFDeriv_heatKernel_eq_rpow_smul ht.le m z])
  refine AEStronglyMeasurable.congr ?_ heq.symm
  have h1 : ContinuousOn (fun p : ℝ × E ↦ p.1 ^ (-(Module.finrank ℝ E + m : ℝ) / 2) •
      iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) (p.1 ^ (-1 / 2 : ℝ) • p.2)) (Ioi 0 ×ˢ univ) := by
    refine (continuousOn_fst.rpow_const fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set E)) ↦
      Or.inl hp.1.ne').smul ?_
    refine ((contDiff_heatKernel (E := E) 1 (k := ⊤)).continuous_iteratedFDeriv le_top)
      |>.comp_continuousOn ?_
    exact (continuousOn_fst.rpow_const fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set E)) ↦
      Or.inl hp.1.ne').smul continuousOn_snd
  have h1m : AEStronglyMeasurable (fun p : ℝ × E ↦ p.1 ^ (-(Module.finrank ℝ E + m : ℝ) / 2) •
      iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) (p.1 ^ (-1 / 2 : ℝ) • p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
    exact h1.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have h2m : AEStronglyMeasurable (fun p : ℝ × E ↦ g (x - p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) :=
    hg.comp_quasiMeasurePreserving
      ((quasiMeasurePreserving_sub_left_of_right_invariant volume x).comp
        Measure.quasiMeasurePreserving_snd)
  exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ E) F).continuous₂
      |>.comp_aestronglyMeasurable (h1m.prodMk h2m)).integral_prod_right'

theorem aestronglyMeasurable_fderiv_heatKernel_convolution
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : AEStronglyMeasurable g volume) (M : ℝ) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    AEStronglyMeasurable (fun t : ℝ ↦ fderiv ℝ (heatKernel t ⋆ g) x)
      (volume.restrict (Ioi 0)) := by
  have heq : (fun t : ℝ ↦ fderiv ℝ (heatKernel t ⋆ g) x) = fun t : ℝ ↦
      (continuousMultilinearCurryFin1 ℝ E F) (iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x) :=
    funext fun t ↦ by ext v; simp
  rw [heq]
  exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hg M hM 1 x)

/-- **First-derivative bound for the Yukawa convolution**: for bounded measurable `g : E → F`,
`G_λ ⋆ g` is Fréchet differentiable everywhere with
`‖fderiv ℝ (G_λ ⋆ g) x‖ ≤ C * λ⁻¹ * M` and `[fderiv ℝ (G_λ ⋆ g)]_{1/2} ≤ C * λ⁻¹ * H` when `g` is
`1/2`-Hölder. -/
theorem exists_hasFDerivAt_yukawaConv :
    ∃ C > 0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {lam M : ℝ} (_ : 0 < lam) {g : E → F} (_ : AEStronglyMeasurable g volume)
      (_ : ∀ᵐ y, ‖g y‖ ≤ M),
      (∀ x : E, HasFDerivAt (yukawaConv lam g)
        (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) x) x) ∧
      (∀ x : E, ‖fderiv ℝ (yukawaConv lam g) x‖ ≤ C * lam⁻¹ * M) ∧
      (∀ {H : ℝ≥0} (_ : HolderWith H (1 / 2 : ℝ≥0) g) (x y : E),
        ‖fderiv ℝ (yukawaConv lam g) x - fderiv ℝ (yukawaConv lam g) y‖ ≤
          C * lam⁻¹ * H * ‖x - y‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  set C₁' := max C₁ 1
  have hC₁'_pos : 0 < C₁' := by positivity
  set I_half := ∫ s in Ioi (0 : ℝ), s ^ (-1 / 2 : ℝ) * Real.exp (-s)
  have hI_nonneg : 0 ≤ I_half :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le
  refine ⟨C₁' * (I_half + 1), by positivity, fun {F} _ _ _ {lam M} hlam {g} hg hM ↦ ?_⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨y, hy⟩ := hM.exists
    exact (norm_nonneg _).trans hy
  have hD1_le : ∀ {t : ℝ}, 0 < t → ∀ x : E,
      ‖fderiv ℝ (heatKernel t ⋆ g) x‖ ≤ C₁' * t ^ (-1 / 2 : ℝ) * M := fun {t} ht x ↦ by
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_heatKernel_convolution_le ht hM 1 x).trans ?_
    have h1 := hC₁ t ht
    rw [Nat.cast_one] at h1
    exact mul_le_mul_of_nonneg_right
      (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))) hM0
  have hbound_int : ∀ c : ℝ, 0 ≤ c →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * (C₁' * t ^ (-1 / 2 : ℝ) * c))
        (Ioi 0) volume := fun c _ ↦
    ((integrableOn_rpow_mul_exp_Ioi (a := -1 / 2) (c := lam ^ 2) (by norm_num)
      (sq_pos_of_pos hlam)).const_mul (C₁' * c)).congr (ae_of_all _ fun _ ↦ by ring)
  have hbound_eq : ∀ c : ℝ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * (C₁' * t ^ (-1 / 2 : ℝ) * c)) =
        C₁' * I_half * lam⁻¹ * c := fun c ↦ by
    have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * (C₁' * t ^ (-1 / 2 : ℝ) * c)) =
        C₁' * c * ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-lam ^ 2 * t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [heq, integral_rpow_mul_exp_Ioi_eq (sq_pos_of_pos hlam)]
    have hlam_pow : (lam ^ 2) ^ (-((-1 / 2 : ℝ) + 1)) = lam⁻¹ := by
      rw [show -((-1 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) by norm_num, rpow_neg (sq_nonneg lam),
        rpow_div_two_eq_sqrt _ (sq_nonneg lam), sqrt_sq hlam.le, rpow_one]
    rw [hlam_pow]; ring
  have hF'_meas : ∀ u : E, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u)
      (volume.restrict (Ioi 0)) := fun u ↦
    (continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_heatKernel_convolution hg M hM u)
  have hhasDeriv : ∀ x : E, HasFDerivAt (yukawaConv lam g)
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) x) x := by
    intro x
    have heq : yukawaConv lam g =
        fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) u :=
      funext fun u ↦ yukawaConv_eq_integral_heatKernel_convolution hlam hg hM u
    rw [heq]
    have hF_meas : ∀ u : E, AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) u)
        (volume.restrict (Ioi 0)) := fun u ↦ by
      have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) u)
          (Ioi 0) :=
        fun t ht ↦ ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.smul
          (hasDerivAt_heatKernel_convolution ht hM u).continuousAt).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hF_int : Integrable (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x)
        (volume.restrict (Ioi 0)) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0)
        |>.mul_const M).mono' (hF_meas x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht hM x) (exp_pos _).le
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x zero_lt_one)
      (F' := fun u t ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u)
      (Eventually.of_forall hF_meas) hF_int (hF'_meas x)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hD1_le ht u) (exp_pos _).le)
      (hbound_int M hM0)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
        exact ((contDiff_heatKernel_convolution ht hM).differentiable (by simp) u).hasFDerivAt
          |>.const_smul _)
  refine ⟨hhasDeriv, fun x ↦ ?_, fun {H} hH x y ↦ ?_⟩
  · rw [(hhasDeriv x).fderiv]
    refine (norm_integral_le_of_norm_le (hbound_int M hM0) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hD1_le ht x) (exp_pos _).le
    · rw [hbound_eq M]; gcongr; linarith
  · rw [(hhasDeriv x).fderiv, (hhasDeriv y).fderiv]
    have hint_D : ∀ u : E, IntegrableOn
        (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u) (Ioi 0) volume :=
      fun u ↦ (hbound_int M hM0).mono' (hF'_meas u) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hD1_le ht u) (exp_pos _).le)
    rw [← integral_sub (hint_D x) (hint_D y)]
    have hdiff_le : ∀ {t : ℝ}, 0 < t →
        ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ≤
          C₁' * t ^ (-1 / 2 : ℝ) * ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) := fun {t} ht ↦ by
      have hcurry : ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ =
          ‖iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x - iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) y‖ := by
        have h1 : fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y =
            (continuousMultilinearCurryFin1 ℝ E F)
              (iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x -
                iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) y) := by
          ext v; simp
        rw [h1, LinearIsometryEquiv.norm_map]
      rw [hcurry, iteratedFDeriv_heatKernel_convolution ht hg hM 1 x,
        iteratedFDeriv_heatKernel_convolution ht hg hM 1 y]
      have hint_z : ∀ u : E, Integrable (fun z : E ↦
          (iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (g (u - z))) volume := fun u ↦ by
        simpa only [ConvolutionExistsAt, ContinuousMultilinearMap.smulRightL_apply] using
          convolutionExists_of_integrable_of_ae_norm_le
            (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ E) F)
            (integrable_iteratedFDeriv_heatKernel ht 1) hg hM u
      rw [← integral_sub (hint_z x) (hint_z y)]
      have hsub_z : ∀ z : E,
          (iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (g (x - z)) -
            (iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (g (y - z)) =
          (iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (g (x - z) - g (y - z)) := fun z ↦ by
        ext v; simp [smul_sub]
      simp_rw [hsub_z]
      refine (norm_integral_le_of_norm_le
        ((integrable_iteratedFDeriv_heatKernel ht 1).norm.mul_const
          ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)))
        (ae_of_all _ fun z ↦ ?_)).trans ?_
      · rw [ContinuousMultilinearMap.norm_smulRight]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hd := hH.dist_le (x - z) (y - z)
        simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hd
      · rw [integral_mul_const]
        have h1 := hC₁ t ht
        rw [Nat.cast_one] at h1
        exact mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))) (by positivity)
    refine (norm_integral_le_of_norm_le
      (hbound_int ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) (by positivity)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hdiff_le ht) (exp_pos _).le
    · rw [hbound_eq ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ))]
      have h1 : C₁' * I_half * lam⁻¹ * ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) ≤
          C₁' * (I_half + 1) * lam⁻¹ * ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) := by gcongr; linarith
      simpa [mul_assoc] using h1

end GeneralSpace

/-! ### Exact 3D Yukawa Kernel and 3D Yukawa–Coulomb Convolution -/

section ThreeD

private lemma four_pi_rpow_neg_three_halves :
    (4 * π) ^ (-(3 : ℝ) / 2) = (8 * π * √π)⁻¹ := by
  have h4 : (4 * π : ℝ) = (2 * √π) ^ 2 := by rw [mul_pow, sq_sqrt pi_pos.le]; ring
  rw [h4, ← rpow_natCast (2 * √π) 2, ← rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -3 by norm_num, rpow_neg (by positivity),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  congr 1
  calc (2 * √π) ^ 3 = 8 * (√π ^ 2 * √π) := by ring
    _ = 8 * π * √π := by rw [sq_sqrt pi_pos.le]; ring

private lemma sq_inv_image_Ioi : (fun w : ℝ ↦ (w ^ 2)⁻¹) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext y; constructor
  · rintro ⟨w, hw, rfl⟩; exact inv_pos.mpr (sq_pos_of_pos hw)
  · intro hy; refine ⟨(√y)⁻¹, inv_pos.mpr (sqrt_pos.mpr hy), ?_⟩
    dsimp only; rw [inv_pow, sq_sqrt hy.le, inv_inv]

private lemma sq_inv_injOn_Ioi : InjOn (fun w : ℝ ↦ (w ^ 2)⁻¹) (Ioi 0) := fun _ ha _ hb h ↦ by
  have hsq : _ = _ := inv_injective h
  nlinarith [mem_Ioi.mp ha, mem_Ioi.mp hb]

private lemma hasDerivWithinAt_sq_inv {w : ℝ} (hw : w ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-2 / w ^ 3) (Ioi 0) w := by
  have hw0 : w ≠ 0 := (mem_Ioi.mp hw).ne'
  convert ((hasDerivAt_pow 2 w).inv (pow_ne_zero 2 hw0)).hasDerivWithinAt (s := Ioi 0) using 1
  field_simp [hw0]; ring

private lemma heatKernel_three_sq_inv {w : ℝ} (hw : 0 < w) (u : EuclideanSpace ℝ (Fin 3)) :
    |-2 / w ^ 3| * heatKernel (w ^ 2)⁻¹ u =
      2 * (4 * π) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖u‖ ^ 2 / 4) * w ^ 2) := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [heatKernel_apply, hfin, abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (pow_pos hw 3)),
    neg_div, neg_neg, show -‖u‖ ^ 2 / (4 * (w ^ 2)⁻¹) = -(‖u‖ ^ 2 / 4) * w ^ 2 by
      field_simp [hw.ne'],
    mul_rpow (by positivity) (inv_nonneg.mpr (sq_nonneg w)), inv_rpow (sq_nonneg w)]
  have hw3 : ((w ^ 2) ^ (-(3 : ℝ) / 2))⁻¹ = w ^ 3 := by
    rw [← rpow_natCast w 2, ← rpow_mul hw.le, show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -3 by norm_num,
      rpow_neg hw.le, inv_inv, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hw3]; field_simp [hw.ne']

/-- Exact 3D Coulomb kernel from the heat kernel:
`∫_{0}^{∞} K_t^{(3)}(u) dt = (4 π ‖u‖)⁻¹` for `u ≠ 0`. -/
theorem integral_heatKernel_three_Ioi {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    ∫ t in Ioi (0 : ℝ), heatKernel t u = (4 * π * ‖u‖)⁻¹ := by
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun w hw ↦ hasDerivWithinAt_sq_inv hw) sq_inv_injOn_Ioi (fun t ↦ heatKernel t u)
  rw [sq_inv_image_Ioi] at hchg; rw [hchg]
  have hcongr : (∫ w in Ioi (0 : ℝ), |-2 / w ^ 3| • heatKernel (w ^ 2)⁻¹ u) =
      2 * (4 * π) ^ (-(3 : ℝ) / 2) * ∫ w in Ioi (0 : ℝ), Real.exp (-(‖u‖ ^ 2 / 4) * w ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
      simpa [smul_eq_mul, mul_assoc] using heatKernel_three_sq_inv hw u
  rw [hcongr, integral_gaussian_Ioi (‖u‖ ^ 2 / 4), four_pi_rpow_neg_three_halves]
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsq : √(π / (‖u‖ ^ 2 / 4)) = 2 * √π / ‖u‖ := by
    rw [show π / (‖u‖ ^ 2 / 4) = (2 * √π / ‖u‖) ^ 2 by
      rw [div_pow, mul_pow, sq_sqrt pi_pos.le]; field_simp [hu0.ne']; ring, sqrt_sq (by positivity)]
  rw [hsq]; field_simp [pi_pos.ne', (sqrt_pos.mpr pi_pos).ne', hu0.ne']; ring

/-- Exact 3D Yukawa kernel: `G_λ^{(3)}(u) = e^{-λ ‖u‖} / (4 π ‖u‖)` for `λ > 0`, `u ≠ 0`. -/
theorem yukawaKernel_three {lam : ℝ} (hlam : 0 < lam) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    yukawaKernel lam u = Real.exp (-lam * ‖u‖) / (4 * π * ‖u‖) := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set a : ℝ := lam
  set b : ℝ := ‖u‖ / 2
  have ha : 0 < a := hlam
  have hb : 0 < b := half_pos hu0
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun w hw ↦ hasDerivWithinAt_sq_inv hw) sq_inv_injOn_Ioi
    (fun t ↦ Real.exp (-lam ^ 2 * t) * heatKernel t u)
  rw [sq_inv_image_Ioi] at hchg; rw [yukawaKernel_def, hchg]
  have hrew : (∫ w in Ioi (0 : ℝ), |-2 / w ^ 3| •
        (Real.exp (-lam ^ 2 * (w ^ 2)⁻¹) * heatKernel (w ^ 2)⁻¹ u)) =
      2 * (4 * π) ^ (-(3 : ℝ) / 2) * Real.exp (-lam * ‖u‖) *
        ∫ w in Ioi (0 : ℝ), Real.exp (-(b * w - a / w) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hw0 : 0 < w := hw
    have hexp : -lam ^ 2 * (w ^ 2)⁻¹ + -(‖u‖ ^ 2 / 4) * w ^ 2 =
        -lam * ‖u‖ + -(b * w - a / w) ^ 2 := by simp only [a, b]; field_simp [hw0.ne']; ring
    calc |-2 / w ^ 3| • (Real.exp (-lam ^ 2 * (w ^ 2)⁻¹) * heatKernel (w ^ 2)⁻¹ u)
        = Real.exp (-lam ^ 2 * (w ^ 2)⁻¹) * (|-2 / w ^ 3| * heatKernel (w ^ 2)⁻¹ u) := by
          simp [smul_eq_mul]; ring
      _ = 2 * (4 * π) ^ (-(3 : ℝ) / 2) *
            (Real.exp (-lam ^ 2 * (w ^ 2)⁻¹) * Real.exp (-(‖u‖ ^ 2 / 4) * w ^ 2)) := by
          rw [heatKernel_three_sq_inv hw0 u]; ring
      _ = 2 * (4 * π) ^ (-(3 : ℝ) / 2) * Real.exp (-lam * ‖u‖) *
            Real.exp (-(b * w - a / w) ^ 2) := by rw [← Real.exp_add, hexp, Real.exp_add]; ring
  set I : ℝ := ∫ w in Ioi (0 : ℝ), Real.exp (-(b * w - a / w) ^ 2)
  have hint1 : IntegrableOn (fun w : ℝ ↦ Real.exp (-(b * w - a / w) ^ 2)) (Ioi 0) volume := by
    refine ((integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (sq_pos_of_pos hb)).const_mul
        (Real.exp (2 * a * b))).mono'
      ((continuous_exp.comp_continuousOn
        (((continuousOn_const.mul continuousOn_id).sub
          (continuousOn_const.div continuousOn_id fun w hw ↦ (mem_Ioi.mp hw).ne')).pow 2).neg)
        |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_of_nonneg (exp_pos _).le, ← Real.exp_add]
    refine exp_le_exp.mpr ?_
    have hsq : 0 ≤ (a / w) ^ 2 := sq_nonneg _
    have hexp : -(b * w - a / w) ^ 2 = 2 * a * b + -b ^ 2 * w ^ 2 - (a / w) ^ 2 := by
      field_simp [(mem_Ioi.mp hw).ne']; ring
    linarith
  have hinv_img : (fun w : ℝ ↦ a / (b * w)) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact div_pos ha (mul_pos hb hw)
    · intro hy; exact ⟨a / (b * y), div_pos ha (mul_pos hb hy),
        by field_simp [ha.ne', hb.ne', hy.ne']⟩
  have hinv_inj : InjOn (fun w : ℝ ↦ a / (b * w)) (Ioi 0) := fun w₁ hw₁ w₂ hw₂ h ↦
    mul_left_cancel₀ hb.ne' (by
      have := (div_eq_div_iff (mul_pos hb hw₁).ne' (mul_pos hb hw₂).ne').mp h; nlinarith)
  have hinv_deriv : ∀ w ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ a / (b * x)) (-a / (b * w ^ 2)) (Ioi 0) w := fun w hw ↦ by
    have hd := ((hasDerivAt_id w).const_mul b |>.inv (mul_pos hb hw).ne' |>.const_mul a)
      |>.hasDerivWithinAt (s := Ioi 0)
    convert hd using 1
    · ext x; simp [div_eq_mul_inv]
    · simp only [id]; field_simp [hb.ne', (mem_Ioi.mp hw).ne']
  have hint2_eq : IntegrableOn (fun w : ℝ ↦ (a / (b * w ^ 2)) * Real.exp (-(b * w - a / w) ^ 2))
      (Ioi 0) volume ∧
      (∫ w in Ioi (0 : ℝ), (a / (b * w ^ 2)) * Real.exp (-(b * w - a / w) ^ 2)) = I := by
    have hcongr_fun : ∀ w ∈ Ioi (0 : ℝ),
        |-a / (b * w ^ 2)| • Real.exp (-(b * (a / (b * w)) - a / (a / (b * w))) ^ 2) =
          (a / (b * w ^ 2)) * Real.exp (-(b * w - a / w) ^ 2) := fun w hw ↦ by
      have hw0 : 0 < w := hw
      rw [smul_eq_mul, abs_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (by positivity)),
        neg_div, neg_neg]
      congr 2
      have : b * (a / (b * w)) - a / (a / (b * w)) = -(b * w - a / w) := by
        field_simp [ha.ne', hb.ne', hw0.ne']; ring
      rw [this, neg_sq]
    have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hinv_deriv
      hinv_inj (fun y ↦ Real.exp (-(b * y - a / y) ^ 2))).mp (by rwa [hinv_img])
    have he := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hinv_deriv
      hinv_inj (fun y ↦ Real.exp (-(b * y - a / y) ^ 2))
    rw [hinv_img] at he
    refine ⟨IntegrableOn.congr_fun hi hcongr_fun measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr_fun, ← he]
  have hsub_img : (fun w : ℝ ↦ b * w - a / w) '' Ioi (0 : ℝ) = univ := by
    ext y; simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    set s : ℝ := √(y ^ 2 + 4 * a * b)
    have hs_pos : 0 < y ^ 2 + 4 * a * b := by nlinarith [sq_nonneg y]
    have hs_gt : |y| < s := by
      rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg y) (by nlinarith)
    have hy_s : 0 < y + s := by linarith [neg_le_abs y]
    have hw_pos : 0 < (y + s) / (2 * b) := div_pos hy_s (by positivity)
    refine ⟨(y + s) / (2 * b), hw_pos, ?_⟩
    have hsq : s ^ 2 = y ^ 2 + 4 * a * b := sq_sqrt hs_pos.le
    field_simp [hb.ne', hw_pos.ne', hy_s.ne']; nlinarith
  have hsub_inj : InjOn (fun w : ℝ ↦ b * w - a / w) (Ioi 0) :=
    StrictMonoOn.injOn fun w₁ hw₁ w₂ hw₂ hlt ↦ by
      have h1 : b * w₁ < b * w₂ := mul_lt_mul_of_pos_left hlt hb
      have h2 : a / w₂ < a / w₁ := div_lt_div_of_pos_left ha hw₁ hlt
      linarith
  have hsub_deriv : ∀ w ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ b * x - a / x) (b + a / w ^ 2) (Ioi 0) w := fun w hw ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ b * x) b w := by simpa using (hasDerivAt_id w).const_mul b
    have hd2 : HasDerivAt (fun x : ℝ ↦ a / x) (-a / w ^ 2) w := by
      simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_inv (mem_Ioi.mp hw).ne').const_mul a)
    convert (hd1.sub hd2).hasDerivWithinAt (s := Ioi 0) using 1; ring
  have h2bI : 2 * b * I = √π := by
    have hchg2 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hsub_deriv hsub_inj (fun y ↦ Real.exp (-y ^ 2))
    rw [hsub_img, Measure.restrict_univ, show (∫ y : ℝ, Real.exp (-y ^ 2)) = √π by
      simpa using integral_gaussian (1 : ℝ)] at hchg2
    have hint_a : IntegrableOn (fun w : ℝ ↦ (a / w ^ 2) * Real.exp (-(b * w - a / w) ^ 2))
        (Ioi 0) volume :=
      IntegrableOn.congr_fun (hint2_eq.1.const_mul b)
        (fun w _ ↦ by field_simp [hb.ne']) measurableSet_Ioi
    have hcongr : (∫ w in Ioi (0 : ℝ), |b + a / w ^ 2| • Real.exp (-(b * w - a / w) ^ 2)) =
        ∫ w in Ioi (0 : ℝ), (b * Real.exp (-(b * w - a / w) ^ 2) +
          (a / w ^ 2) * Real.exp (-(b * w - a / w) ^ 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
        have hw0 : 0 < w := hw; rw [smul_eq_mul, abs_of_pos (by positivity)]; ring
    have h2eq : (∫ w in Ioi (0 : ℝ), (a / w ^ 2) * Real.exp (-(b * w - a / w) ^ 2)) = b * I := by
      rw [← hint2_eq.2, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by field_simp [hb.ne']
    rw [hcongr, integral_add (hint1.const_mul b) hint_a, integral_const_mul, h2eq] at hchg2
    linarith
  have hI : I = √π / ‖u‖ := by
    have : 2 * b = ‖u‖ := by simp only [b]; ring
    rw [this] at h2bI; exact (eq_div_iff hu0.ne').mpr (by linarith)
  rw [hrew, hI, four_pi_rpow_neg_three_halves]; simp only [a]
  field_simp [pi_pos.ne', (sqrt_pos.mpr pi_pos).ne', hu0.ne']; ring

/-- Profile function `h(s) = ∫₀¹ e^{-θ s} dθ = (1 - e^{-s}) / s` (`h(0) = 1`) appearing in the
exact 3D Yukawa–Coulomb convolution. -/
def yukawaCoulombAux (s : ℝ) : ℝ := ∫ θ in (0 : ℝ)..1, Real.exp (-θ * s)

@[simp]
theorem yukawaCoulombAux_zero : yukawaCoulombAux 0 = 1 := by simp [yukawaCoulombAux]

theorem yukawaCoulombAux_eq_of_pos {s : ℝ} (hs : 0 < s) :
    yukawaCoulombAux s = (1 - Real.exp (-s)) / s := by
  unfold yukawaCoulombAux
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -s⁻¹ * Real.exp (-x * s)) (Real.exp (-θ * s)) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x * s) (-s) θ := by
      simpa using ((hasDerivAt_id θ).neg).mul_const s
    convert (h1.exp.const_mul (-s⁻¹)) using 1; field_simp [hs.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x * s)).intervalIntegrable 0 1)]
  simp only [one_mul, neg_mul, zero_mul, neg_zero, Real.exp_zero]; field_simp [hs.ne']; ring

theorem yukawaCoulombAux_nonneg (s : ℝ) : 0 ≤ yukawaCoulombAux s :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (exp_pos _).le

theorem yukawaCoulombAux_le_one {s : ℝ} (hs : 0 ≤ s) : yukawaCoulombAux s ≤ 1 := by
  unfold yukawaCoulombAux
  calc ∫ θ in (0 : ℝ)..1, Real.exp (-θ * s)
      ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x * s)).intervalIntegrable 0 1)
          intervalIntegrable_const fun θ hθ ↦ exp_le_one_iff.mpr (by nlinarith [hθ.1])
    _ = 1 := by simp

theorem abs_yukawaCoulombAux_sub_le {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |yukawaCoulombAux s₁ - yukawaCoulombAux s₂| ≤ (1 / 2 : ℝ) * |s₁ - s₂| := by
  unfold yukawaCoulombAux
  have hint : ∀ s : ℝ, IntervalIntegrable (fun θ : ℝ ↦ Real.exp (-θ * s)) volume 0 1 := fun s ↦
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x * s)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub (hint s₁) (hint s₂)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have hle : ∀ θ ∈ Icc (0 : ℝ) 1,
      |Real.exp (-θ * s₁) - Real.exp (-θ * s₂)| ≤ θ * |s₁ - s₂| := fun θ hθ ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x : ℝ ↦ Real.exp (-x))
      (fun x _ ↦ ((hasDerivAt_id x).neg.exp).differentiableAt)
      (fun x (hx : 0 ≤ x) ↦ by
        have hd : deriv (fun y : ℝ ↦ Real.exp (-y)) x = -Real.exp (-x) :=
          (by simpa using (hasDerivAt_id x).neg.exp : HasDerivAt _ (-Real.exp (-x)) x).deriv
        rw [hd, Real.norm_eq_abs, abs_neg, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.mpr (neg_nonpos.mpr hx))
      (convex_Ici 0) (mul_nonneg hθ.1 hs₂) (mul_nonneg hθ.1 hs₁)
    simpa [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hθ.1, neg_mul] using hmvt
  calc ∫ θ in (0 : ℝ)..1, |Real.exp (-θ * s₁) - Real.exp (-θ * s₂)|
      ≤ ∫ θ in (0 : ℝ)..1, θ * |s₁ - s₂| :=
        intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous fun θ : ℝ ↦
            |Real.exp (-θ * s₁) - Real.exp (-θ * s₂)|).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun θ : ℝ ↦ θ * |s₁ - s₂|).intervalIntegrable 0 1) hle
    _ = (1 / 2 : ℝ) * |s₁ - s₂| := by
        rw [intervalIntegral.integral_mul_const, integral_id]; norm_num

/-- Exact 3D heat–Coulomb convolution and sharp `(π t)^(-1/2)` uniform bound. -/
theorem integral_heatKernel_three_inv_norm {t : ℝ} (ht : 0 < t)
    (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ heatKernel t (u - v) * ‖v‖⁻¹) volume ∧
    IntegrableOn (fun s : ℝ ↦ heatKernel (t + s) u) (Ioi 0) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin 3), heatKernel t (u - v) * ‖v‖⁻¹) =
      4 * π * ∫ s in Ioi (0 : ℝ), heatKernel (t + s) u ∧
    (∫ v : EuclideanSpace ℝ (Fin 3), heatKernel t (u - v) * ‖v‖⁻¹) ≤
      (π * t) ^ (-1 / 2 : ℝ) := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hbound_s : IntegrableOn (fun s : ℝ ↦ (4 * π * (t + s)) ^ (-(3 : ℝ) / 2)) (Ioi 0) volume ∧
      4 * π * ∫ s in Ioi (0 : ℝ), (4 * π * (t + s)) ^ (-(3 : ℝ) / 2) = (π * t) ^ (-1 / 2 : ℝ) := by
    have hshift : IntegrableOn (fun r : ℝ ↦ (4 * π * r) ^ (-(3 : ℝ) / 2)) (Ioi t) volume :=
      IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) ht).const_mul ((4 * π) ^ (-(3 : ℝ) / 2)))
        (fun r hr ↦ (mul_rpow (by positivity) (ht.trans hr).le).symm) measurableSet_Ioi
    have himg : (fun s : ℝ ↦ t + s) '' Ioi (0 : ℝ) = Ioi t := by
      ext r; constructor
      · rintro ⟨s, hs, rfl⟩; exact lt_add_of_pos_right t hs
      · intro hr; exact ⟨r - t, sub_pos.mpr hr, add_sub_cancel t r⟩
    have hdrv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ t + x) 1 (Ioi 0) s :=
      fun s _ ↦ ((hasDerivAt_id s).const_add t).hasDerivWithinAt
    have hinj : InjOn (fun s : ℝ ↦ t + s) (Ioi 0) := fun _ _ _ _ h ↦ add_left_cancel h
    have hint_s : IntegrableOn (fun s : ℝ ↦ (4 * π * (t + s)) ^ (-(3 : ℝ) / 2)) (Ioi 0) volume := by
      have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hdrv hinj
        (fun r : ℝ ↦ (4 * π * r) ^ (-(3 : ℝ) / 2))).mp (by rwa [himg])
      simpa using hi
    have heq_s : (∫ s in Ioi (0 : ℝ), (4 * π * (t + s)) ^ (-(3 : ℝ) / 2)) =
        (4 * π) ^ (-(3 : ℝ) / 2) * (2 * t ^ (-1 / 2 : ℝ)) := by
      have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hdrv
        hinj (fun r : ℝ ↦ (4 * π * r) ^ (-(3 : ℝ) / 2))
      rw [himg] at h1
      simp only [abs_one, one_smul] at h1
      rw [← h1]
      have h2 : (∫ r in Ioi t, (4 * π * r) ^ (-(3 : ℝ) / 2)) =
          (4 * π) ^ (-(3 : ℝ) / 2) * ∫ r in Ioi t, r ^ (-(3 : ℝ) / 2) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦
          mul_rpow (by positivity) (ht.trans hr).le
      rw [h2, integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) ht,
        show -(3 : ℝ) / 2 + 1 = (-1 / 2 : ℝ) by norm_num]; ring
    refine ⟨hint_s, ?_⟩
    rw [heq_s, four_pi_rpow_neg_three_halves, mul_rpow pi_pos.le ht.le,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg pi_pos.le,
      rpow_div_two_eq_sqrt _ pi_pos.le, rpow_one]
    field_simp [pi_pos.ne', (sqrt_pos.mpr pi_pos).ne']; ring
  have hint_K : IntegrableOn (fun s : ℝ ↦ heatKernel (t + s) u) (Ioi 0) volume := by
    refine hbound_s.1.mono' (by simp only [heatKernel_apply]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (heatKernel_pos (add_pos ht hs) u).le]
    simpa [hfin] using heatKernel_le (add_pos ht hs) u
  have hK_le : 4 * π * ∫ s in Ioi (0 : ℝ), heatKernel (t + s) u ≤ (π * t) ^ (-1 / 2 : ℝ) := by
    rw [← hbound_s.2]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hint_K hbound_s.1 measurableSet_Ioi fun s hs ↦ by
        simpa [hfin] using heatKernel_le (add_pos ht hs) u) (by positivity)
  have hmeas_K2 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ENNReal.ofReal (heatKernel t (u - p.1) * heatKernel p.2 p.1)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ heatKernel t (u - p.1)) := by
      simp only [heatKernel_apply]; fun_prop
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ heatKernel p.2 p.1) := by
      simp only [heatKernel_apply]; fun_prop
    exact h1.mul h2
  have hlint : (∫⁻ v : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (heatKernel t (u - v) * ‖v‖⁻¹)) =
      ENNReal.ofReal (4 * π * ∫ s in Ioi (0 : ℝ), heatKernel (t + s) u) := by
    have hae0 : ∀ᵐ v : EuclideanSpace ℝ (Fin 3) ∂volume, v ≠ 0 := by rw [ae_iff]; simp
    have hstep1 : (∫⁻ v : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (heatKernel t (u - v) * ‖v‖⁻¹)) =
        ENNReal.ofReal (4 * π) * ∫⁻ v : EuclideanSpace ℝ (Fin 3),
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (heatKernel t (u - v) * heatKernel s v) := by
      rw [← lintegral_const_mul'' _ hmeas_K2.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hae0] with v hv
      have hinv : ‖v‖⁻¹ = 4 * π * ∫ s in Ioi (0 : ℝ), heatKernel s v := by
        rw [integral_heatKernel_three_Ioi hv]; field_simp [pi_pos.ne', (norm_pos_iff.mpr hv).ne']
      have hint_sv : IntegrableOn (fun s : ℝ ↦ heatKernel s v) (Ioi 0) volume := by
        by_contra hni; have := integral_undef hni
        rw [integral_heatKernel_three_Ioi hv] at this
        exact (inv_pos.mpr (by positivity : 0 < 4 * π * ‖v‖)).ne' this
      have hlint_sv := ofReal_integral_eq_lintegral_ofReal hint_sv
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            exact (heatKernel_pos hs v).le)
      rw [hinv, show heatKernel t (u - v) * (4 * π * ∫ s in Ioi (0 : ℝ), heatKernel s v) =
          4 * π * (heatKernel t (u - v) * ∫ s in Ioi (0 : ℝ), heatKernel s v) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (heatKernel_pos ht _).le, hlint_sv,
        ← lintegral_const_mul'' _ (by simp only [heatKernel_apply]; fun_prop)]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [ENNReal.ofReal_mul (heatKernel_pos ht _).le]
    rw [hstep1, lintegral_lintegral_swap hmeas_K2.aemeasurable]
    have hconv : ∀ s ∈ Ioi (0 : ℝ),
        (∫⁻ v : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (heatKernel t (u - v) * heatKernel s v)) =
        ENNReal.ofReal (heatKernel (t + s) u) := fun s hs ↦ by
      have hconv_eq := congr_fun (heatKernel_convolution_heatKernel (E := EuclideanSpace ℝ (Fin 3))
        hs ht) u
      rw [convolution_def] at hconv_eq
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv_eq
      have hint_v : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
          heatKernel s v * heatKernel t (u - v)) volume :=
        ((integrable_heatKernel hs).mul_const ((4 * π * t) ^ (-(3 : ℝ) / 2))).mono'
          (by simp only [heatKernel_apply]; fun_prop)
          (ae_of_all _ fun v ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos hs v).le (heatKernel_pos ht _).le)]
            exact mul_le_mul_of_nonneg_left (by simpa [hfin] using heatKernel_le ht (u - v))
              (heatKernel_pos hs v).le)
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hint_v.congr (ae_of_all _ fun v ↦ mul_comm _ _))
        (ae_of_all _ fun v ↦ mul_nonneg (heatKernel_pos ht _).le (heatKernel_pos hs v).le)]
      congr 1
      rw [show (∫ v, heatKernel t (u - v) * heatKernel s v) =
          ∫ v, heatKernel s v * heatKernel t (u - v) from integral_congr_ae (ae_of_all _ fun _ ↦
            mul_comm _ _), hconv_eq, add_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hconv,
      ← ofReal_integral_eq_lintegral_ofReal hint_K
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            exact (heatKernel_pos (add_pos ht hs) u).le),
      ← ENNReal.ofReal_mul (by positivity)]
  have hmeas_v : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ heatKernel t (u - v) * ‖v‖⁻¹) volume := by
    have h1 : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ heatKernel t (u - v)) := by
      simp only [heatKernel_apply]; fun_prop
    exact (h1.mul continuous_norm.measurable.inv).aestronglyMeasurable
  have hnn_v : ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ heatKernel t (u - v) * ‖v‖⁻¹ := fun v ↦
    mul_nonneg (heatKernel_pos ht _).le (inv_nonneg.mpr (norm_nonneg v))
  have hint_v : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      heatKernel t (u - v) * ‖v‖⁻¹) volume :=
    ⟨hmeas_v, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn_v), hlint]; exact ENNReal.ofReal_lt_top⟩
  have heq_v : (∫ v : EuclideanSpace ℝ (Fin 3), heatKernel t (u - v) * ‖v‖⁻¹) =
      4 * π * ∫ s in Ioi (0 : ℝ), heatKernel (t + s) u := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ hnn_v)
    rw [hlint] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn_v)
      (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        (heatKernel_pos (add_pos ht hs) u).le))).mp h1
  exact ⟨hint_v, hint_K, heq_v, heq_v ▸ hK_le⟩

/-- **Exact 3D Yukawa–Coulomb convolution identity**: for all `λ > 0` and all `u ∈ ℝ³`,
`∫_{ℝ³} G_λ^{(3)}(u - v) ‖v‖⁻¹ dv = λ⁻¹ * yukawaCoulombAux (λ ‖u‖)`. -/
theorem integral_yukawaKernel_three_inv_norm {lam : ℝ} (hlam : 0 < lam)
    (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ yukawaKernel lam (u - v) * ‖v‖⁻¹) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin 3), yukawaKernel lam (u - v) * ‖v‖⁻¹) =
      lam⁻¹ * yukawaCoulombAux (lam * ‖u‖) := by
  have hmeas_tv : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (Real.exp (-lam ^ 2 * p.1) * heatKernel p.1 (u - p.2) * ‖p.2‖⁻¹)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hK : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ heatKernel p.1 (u - p.2)) := by
      simp only [heatKernel_apply]; fun_prop
    exact ((measurable_exp.comp (measurable_const.mul measurable_fst)).mul hK).mul
      ((continuous_norm.comp continuous_snd).measurable.inv)
  have hmeas_ts : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-lam ^ 2 * p.1) * heatKernel (p.1 + p.2) u)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hK : Measurable (fun p : ℝ × ℝ ↦ heatKernel (p.1 + p.2) u) := by
      simp only [heatKernel_apply]; fun_prop
    exact (measurable_exp.comp (measurable_const.mul measurable_fst)).mul hK
  have hstep_tr : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel (t + s) u)) =
      ENNReal.ofReal (lam ^ 2)⁻¹ * ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) * heatKernel r u) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        (∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel (t + s) u)) =
        ∫⁻ r in Ioi (0 : ℝ),
          (Ioi t).indicator (fun r ↦
            ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel r u)) r := fun t ht ↦ by
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi (mem_Ioi.mp ht).le),
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_left_eq_self (μ := volume)
          (fun r ↦ (Ioi t).indicator
            (fun x ↦ ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel x u)) r) t]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : 0 < s
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hs),
          Set.indicator_of_mem (mem_Ioi.mpr (by linarith : t < t + s))]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (by simp [mem_Ioi]; linarith)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hmeas_ind : Measurable (fun p : ℝ × ℝ ↦
        (Ioi p.1).indicator (fun r ↦
          ENNReal.ofReal (Real.exp (-lam ^ 2 * p.1) * heatKernel r u)) p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        (isOpen_lt continuous_fst continuous_snd).measurableSet
      have heq : (fun p : ℝ × ℝ ↦
          (Ioi p.1).indicator (fun r ↦
            ENNReal.ofReal (Real.exp (-lam ^ 2 * p.1) * heatKernel r u)) p.2) =
          Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p ↦
            ENNReal.ofReal (Real.exp (-lam ^ 2 * p.1) * heatKernel p.2 u)) := by
        ext ⟨t, r⟩; by_cases h : t < r <;> simp [h]
      rw [heq]
      refine Measurable.indicator (ENNReal.measurable_ofReal.comp ?_) hset
      have hK : Measurable (fun p : ℝ × ℝ ↦ heatKernel p.2 u) := by
        simp only [heatKernel_apply]; fun_prop
      exact (measurable_exp.comp (measurable_const.mul measurable_fst)).mul hK
    have hmeas_r : Measurable (fun r : ℝ ↦
        ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) * heatKernel r u)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hK : Measurable (fun r : ℝ ↦ heatKernel r u) := by
        simp only [heatKernel_apply]; fun_prop
      exact (measurable_const.sub
        (measurable_exp.comp (measurable_const.mul measurable_id))).mul hK
    rw [lintegral_lintegral_swap hmeas_ind.aemeasurable,
      ← lintegral_const_mul'' _ hmeas_r.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hind_r : (∫⁻ t in Ioi (0 : ℝ), (Ioi t).indicator (fun r' ↦
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel r' u)) r) =
        ∫⁻ t in Ioc 0 r, ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel r u) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ r := by rw [ae_iff]; simp
      refine lintegral_congr_ae ?_
      filter_upwards [hae_ne] with t hne
      by_cases h1 : 0 < t ∧ t < r
      · rw [Set.indicator_of_mem (mem_Ioi.mpr h1.1), Set.indicator_of_mem (mem_Ioi.mpr h1.2),
          Set.indicator_of_mem (mem_Ioc.mpr ⟨h1.1, h1.2.le⟩)]
      · have hnot : t ∉ Ioc 0 r := fun hmem ↦ h1 ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
        rw [Set.indicator_of_notMem hnot]
        by_cases ht0 : 0 < t
        · rw [Set.indicator_of_mem (mem_Ioi.mpr ht0),
            Set.indicator_of_notMem (by simp only [mem_Ioi]; exact fun h ↦ h1 ⟨ht0, h⟩)]
        · rw [Set.indicator_of_notMem ht0]
    rw [hind_r]
    have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) (Ioc 0 r) volume :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Ioc
    have heval_t : (∫ t in Ioc 0 r, Real.exp (-lam ^ 2 * t)) =
        (lam ^ 2)⁻¹ * (1 - Real.exp (-lam ^ 2 * r)) := by
      rw [← intervalIntegral.integral_of_le hr0.le]
      have hd : ∀ t ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun x : ℝ ↦ -(lam ^ 2)⁻¹ * Real.exp (-lam ^ 2 * x))
            (Real.exp (-lam ^ 2 * t)) t := fun t _ ↦ by
        convert (((hasDerivAt_id t).const_mul (-lam ^ 2)).exp.const_mul (-(lam ^ 2)⁻¹)) using 1
        · ext x; simp
        · simp only [id]; field_simp [hlam.ne']
      have hc : Continuous (fun x : ℝ ↦ Real.exp (-lam ^ 2 * x)) :=
        continuous_exp.comp (continuous_const.mul continuous_id)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 r),
        mul_zero, Real.exp_zero]
      field_simp [hlam.ne']; ring
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_t.mul_const _)
      (ae_of_all _ fun t ↦ mul_nonneg (exp_pos _).le (heatKernel_pos hr0 u).le),
      integral_mul_const, heval_t, mul_assoc, ENNReal.ofReal_mul (by positivity)]
  have hval_ne : ∀ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 →
      ENNReal.ofReal (4 * π) * (ENNReal.ofReal (lam ^ 2)⁻¹ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) * heatKernel r w)) =
      ENNReal.ofReal (lam⁻¹ * yukawaCoulombAux (lam * ‖w‖)) := fun w hw ↦ by
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hint_K : IntegrableOn (fun r : ℝ ↦ heatKernel r w) (Ioi 0) volume := by
      by_contra hni; have := integral_undef hni
      rw [integral_heatKernel_three_Ioi hw] at this
      exact (inv_pos.mpr (by positivity : 0 < 4 * π * ‖w‖)).ne' this
    have hint_Y : IntegrableOn (fun r : ℝ ↦ Real.exp (-lam ^ 2 * r) * heatKernel r w)
        (Ioi 0) volume := by
      by_contra hni; have := integral_undef hni
      rw [← yukawaKernel_def, yukawaKernel_three hlam hw] at this
      exact (div_pos (exp_pos _) (by positivity)).ne' this
    have hsub : IntegrableOn (fun r : ℝ ↦ (1 - Real.exp (-lam ^ 2 * r)) * heatKernel r w)
        (Ioi 0) volume :=
      IntegrableOn.congr_fun (hint_K.sub hint_Y)
        (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hsub
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
            (by nlinarith [sq_nonneg lam, mem_Ioi.mp hr]))) (heatKernel_pos hr _).le),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsplit : (∫ r in Ioi (0 : ℝ), (1 - Real.exp (-lam ^ 2 * r)) * heatKernel r w) =
        (∫ r in Ioi (0 : ℝ), heatKernel r w) -
          ∫ r in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * r) * heatKernel r w := by
      rw [← integral_sub hint_K hint_Y]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hsplit, integral_heatKernel_three_Ioi hw, ← yukawaKernel_def,
      yukawaKernel_three hlam hw, yukawaCoulombAux_eq_of_pos (mul_pos hlam hw0)]
    field_simp [pi_pos.ne', hw0.ne', hlam.ne']
  have hval_r : ENNReal.ofReal (4 * π) * (ENNReal.ofReal (lam ^ 2)⁻¹ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) * heatKernel r u)) =
      ENNReal.ofReal (lam⁻¹ * yukawaCoulombAux (lam * ‖u‖)) := by
    by_cases hu : u = 0
    · subst hu
      simp only [norm_zero, mul_zero, yukawaCoulombAux_zero, mul_one]
      let seq : ℕ → EuclideanSpace ℝ (Fin 3) :=
        fun n ↦ ((n + 1 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      have hseq_norm : ∀ n : ℕ, ‖seq n‖ = (n + 1 : ℝ)⁻¹ := fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.norm_eq]; simp
      have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := fun n h ↦ by
        have := hseq_norm n; rw [h, norm_zero] at this
        exact (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne this
      let f : ℕ → ℝ → ℝ≥0∞ := fun n r ↦
        ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) * heatKernel r (seq n))
      have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦ by
        refine ENNReal.measurable_ofReal.comp ?_
        have hK : Measurable (fun r : ℝ ↦ heatKernel r (seq n)) := by
          simp only [heatKernel_apply]; fun_prop
        exact (measurable_const.sub (measurable_exp.comp
          (measurable_const.mul measurable_id))).mul hK
      have hf_mono : Monotone fun n ↦ (Ioi (0 : ℝ)).indicator (f n) := fun m n hmn r ↦ by
        by_cases hr : r ∈ Ioi (0 : ℝ)
        · have hr0 : 0 < r := hr
          simp only [Set.indicator_of_mem hr, f]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
            (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam]))))
          simp only [heatKernel_apply, hseq_norm]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg (by positivity) _)
          have h1 : (n + 1 : ℝ)⁻¹ ≤ (m + 1 : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          have hsq : ((n + 1 : ℝ)⁻¹) ^ 2 ≤ ((m + 1 : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
        · simp [Set.indicator_of_notMem hr]
      have hf_sup : ∀ r ∈ Ioi (0 : ℝ), (⨆ n : ℕ, f n r) =
          ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) *
            heatKernel r (0 : EuclideanSpace ℝ (Fin 3))) := fun r hr ↦ by
        have hr0 : 0 < r := hr
        have hle : ∀ n : ℕ, f n r ≤ ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) *
            heatKernel r (0 : EuclideanSpace ℝ (Fin 3))) := fun n ↦
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
            simp only [heatKernel_apply, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div,
              Real.exp_zero, mul_one]
            exact mul_le_of_le_one_right (rpow_nonneg (by positivity) _)
              (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
                (by positivity))))
            (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam]))))
        refine le_antisymm (iSup_le hle) ?_
        have htend : Tendsto (fun n : ℕ ↦ f n r) atTop
            (𝓝 (ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) *
              heatKernel r (0 : EuclideanSpace ℝ (Fin 3))))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have hnorm0 : Tendsto (fun n : ℕ ↦ ‖seq n‖) atTop (𝓝 0) := by
            simp_rw [hseq_norm]
            exact tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hK0 : Tendsto (fun n : ℕ ↦ heatKernel r (seq n)) atTop
              (𝓝 (heatKernel r (0 : EuclideanSpace ℝ (Fin 3)))) := by
            simp only [heatKernel_apply, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div,
              Real.exp_zero, mul_one]
            have harg : Tendsto (fun n : ℕ ↦ -‖seq n‖ ^ 2 / (4 * r)) atTop (𝓝 0) := by
              simpa using ((hnorm0.pow 2).neg).div_const (4 * r)
            have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-‖seq n‖ ^ 2 / (4 * r))) atTop (𝓝 1) := by
              simpa only [Function.comp_def, Real.exp_zero] using
                (continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp harg
            simpa using hexp.const_mul ((4 * π * r) ^ (-(Module.finrank ℝ
              (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2))
          exact hK0.const_mul _
        exact le_of_tendsto htend (Eventually.of_forall fun n ↦ le_iSup (fun k ↦ f k r) n)
      have hsup_int : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) *
            heatKernel r (0 : EuclideanSpace ℝ (Fin 3)))) =
          ⨆ n : ℕ, ∫⁻ r in Ioi (0 : ℝ), f n r := by
        rw [← lintegral_indicator measurableSet_Ioi]
        have heq : (Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal ((1 - Real.exp (-lam ^ 2 * r)) *
              heatKernel r (0 : EuclideanSpace ℝ (Fin 3)))) =
            ⨆ n : ℕ, (Ioi (0 : ℝ)).indicator (f n) := by
          ext r; rw [iSup_apply]
          by_cases hr : r ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hr, ← hf_sup r hr]
            exact iSup_congr fun n ↦ (Set.indicator_of_mem hr _).symm
          · simp [Set.indicator_of_notMem hr]
        simp_rw [heq, iSup_apply]
        rw [lintegral_iSup (fun n ↦ (hf_meas n).indicator measurableSet_Ioi) hf_mono]
        exact iSup_congr fun n ↦ lintegral_indicator measurableSet_Ioi _
      rw [hsup_int, ENNReal.mul_iSup, ENNReal.mul_iSup]
      rw [iSup_congr fun n ↦ hval_ne (seq n) (hseq_ne n)]
      simp_rw [hseq_norm]
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (inv_nonneg.mpr hlam.le)
          (yukawaCoulombAux_le_one (by positivity)))) ?_
      have htend : Tendsto (fun n : ℕ ↦
            ENNReal.ofReal (lam⁻¹ * yukawaCoulombAux (lam * (n + 1 : ℝ)⁻¹)))
          atTop (𝓝 (ENNReal.ofReal lam⁻¹)) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have haux : Tendsto (fun n : ℕ ↦ yukawaCoulombAux (lam * (n + 1 : ℝ)⁻¹)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ ↦ lam * (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa using (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul lam
          rw [Metric.tendsto_atTop] at h0 ⊢
          intro ε hε; obtain ⟨N, hN⟩ := h0 (2 * ε) (by linarith)
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [Real.dist_eq]
          have h1 := abs_yukawaCoulombAux_sub_le
            (by positivity : (0 : ℝ) ≤ lam * (n + 1 : ℝ)⁻¹) le_rfl
          rw [yukawaCoulombAux_zero, sub_zero] at h1
          have h2 := hN n hn
          rw [Real.dist_eq, sub_zero] at h2; linarith
        simpa using haux.const_mul lam⁻¹
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦
        le_iSup (fun k : ℕ ↦ ENNReal.ofReal (lam⁻¹ * yukawaCoulombAux (lam * (k + 1 : ℝ)⁻¹))) n)
    · exact hval_ne u hu
  have hlint : (∫⁻ v : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (yukawaKernel lam (u - v) * ‖v‖⁻¹)) =
      ENNReal.ofReal (lam⁻¹ * yukawaCoulombAux (lam * ‖u‖)) := by
    have hae : ∀ᵐ v : EuclideanSpace ℝ (Fin 3) ∂volume, u - v ≠ 0 := by
      rw [ae_iff]
      have : {v : EuclideanSpace ℝ (Fin 3) | ¬u - v ≠ 0} = {u} := by
        ext v; simp [sub_eq_zero, eq_comm]
      rw [this]; exact measure_singleton u
    have hstep1 : (∫⁻ v : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (yukawaKernel lam (u - v) * ‖v‖⁻¹)) =
        ∫⁻ v : EuclideanSpace ℝ (Fin 3), ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel t (u - v) * ‖v‖⁻¹) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with v hv
      have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * heatKernel t (u - v))
          (Ioi 0) volume := by
        by_contra hni; have := integral_undef hni
        rw [← yukawaKernel_def, yukawaKernel_three hlam hv] at this
        exact (div_pos (exp_pos _) (by positivity)).ne' this
      rw [yukawaKernel_def, ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le),
        ofReal_integral_eq_lintegral_ofReal hint_t (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le),
        ← lintegral_mul_const'' _ (by simp only [heatKernel_apply]; fun_prop)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le)]
    rw [hstep1, ← lintegral_lintegral_swap hmeas_tv.aemeasurable]
    have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
        (∫⁻ v : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel t (u - v) * ‖v‖⁻¹)) =
        ENNReal.ofReal (4 * π) * ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel (t + s) u) := fun t ht ↦ by
      have ht0 : 0 < t := ht
      obtain ⟨hint_v, hint_K, heq_v, _⟩ := integral_heatKernel_three_inv_norm ht0 u
      have h1 : (∫⁻ v : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (Real.exp (-lam ^ 2 * t) * heatKernel t (u - v) * ‖v‖⁻¹)) =
          ENNReal.ofReal (Real.exp (-lam ^ 2 * t)) *
            ∫⁻ v : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (heatKernel t (u - v) * ‖v‖⁻¹) := by
        rw [← lintegral_const_mul'' _ (by simp only [heatKernel_apply]; fun_prop)]
        exact lintegral_congr fun v ↦ by rw [mul_assoc, ENNReal.ofReal_mul (exp_pos _).le]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_v
          (ae_of_all _ fun v ↦ mul_nonneg (heatKernel_pos ht0 _).le (by positivity)),
        heq_v, ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_comm (ENNReal.ofReal _),
        mul_assoc, ofReal_integral_eq_lintegral_ofReal hint_K
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              exact (heatKernel_pos (add_pos ht0 hs) u).le),
        ← lintegral_const_mul'' _ (by simp only [heatKernel_apply]; fun_prop)]
      congr 1; exact lintegral_congr fun s ↦ (ENNReal.ofReal_mul (exp_pos _).le).symm
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t,
      lintegral_const_mul'' _ hmeas_ts.lintegral_prod_right'.aemeasurable, hstep_tr, hval_r]
  have hmeas_v : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ yukawaKernel lam (u - v) * ‖v‖⁻¹) volume :=
    ((integrable_yukawaKernel (E := EuclideanSpace ℝ (Fin 3)) hlam).aestronglyMeasurable
      |>.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume u)).mul
      continuous_norm.measurable.inv.aestronglyMeasurable
  have hnn_v : ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ yukawaKernel lam (u - v) * ‖v‖⁻¹ := fun v ↦
    mul_nonneg (yukawaKernel_nonneg lam _) (by positivity)
  have hint_v : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      yukawaKernel lam (u - v) * ‖v‖⁻¹) volume :=
    ⟨hmeas_v, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn_v), hlint]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint_v, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn_v)
    (mul_nonneg (inv_nonneg.mpr hlam.le) (yukawaCoulombAux_nonneg _))).mp ?_⟩
  rw [← hlint]; exact ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ hnn_v)

theorem integral_yukawaKernel_three_inv_norm_of_ne_zero {lam : ℝ} (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    (∫ v : EuclideanSpace ℝ (Fin 3), yukawaKernel lam (u - v) * ‖v‖⁻¹) =
      (1 - Real.exp (-lam * ‖u‖)) / (lam ^ 2 * ‖u‖) := by
  rw [(integral_yukawaKernel_three_inv_norm hlam u).2,
    yukawaCoulombAux_eq_of_pos (mul_pos hlam (norm_pos_iff.mpr hu))]
  field_simp [hlam.ne', (norm_pos_iff.mpr hu).ne']

theorem integral_yukawaKernel_three_inv_norm_le {lam : ℝ} (hlam : 0 < lam)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (∫ v : EuclideanSpace ℝ (Fin 3), yukawaKernel lam (u - v) * ‖v‖⁻¹) ≤ lam⁻¹ := by
  rw [(integral_yukawaKernel_three_inv_norm hlam u).2]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hlam.le)
    (yukawaCoulombAux_le_one (mul_nonneg hlam.le (norm_nonneg u)))

theorem abs_integral_yukawaKernel_three_inv_norm_sub_le {lam : ℝ} (hlam : 0 < lam)
    (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    |(∫ v : EuclideanSpace ℝ (Fin 3), yukawaKernel lam (u₁ - v) * ‖v‖⁻¹) -
      (∫ v : EuclideanSpace ℝ (Fin 3), yukawaKernel lam (u₂ - v) * ‖v‖⁻¹)| ≤
      (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
  rw [(integral_yukawaKernel_three_inv_norm hlam u₁).2,
    (integral_yukawaKernel_three_inv_norm hlam u₂).2, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hlam)]
  calc lam⁻¹ * |yukawaCoulombAux (lam * ‖u₁‖) - yukawaCoulombAux (lam * ‖u₂‖)|
      ≤ lam⁻¹ * ((1 / 2 : ℝ) * |lam * ‖u₁‖ - lam * ‖u₂‖|) := by
        gcongr; exact abs_yukawaCoulombAux_sub_le (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) * |‖u₁‖ - ‖u₂‖| := by
        rw [← mul_sub, abs_mul, abs_of_pos hlam]; field_simp [hlam.ne']
    _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by gcongr; exact abs_norm_sub_norm_le u₁ u₂
end ThreeD
end CoulombEigenfunction
