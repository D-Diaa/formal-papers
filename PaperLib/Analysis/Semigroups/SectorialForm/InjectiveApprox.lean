/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.SectorialForm.InverseSemigroup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Injective Fractional-Power Resolvent Approximation for Closed Accretive Forms

For a closed densely defined accretive sesquilinear form `a : ClosedAccretiveForm H` on a complex
Hilbert space `H` whose associated operator `L = a.operator` is injective (`a.operator.ker = ⊥`),
this module constructs the bounded fractional-power resolvent approximation operators
`B_κ = L^α (L + κ I)^{-α}` for every `α ∈ (0, 1]` and `κ : ℝ≥0` via the Gamma-weighted Bochner
integral
`B_κ x = Γ(α)⁻¹ ∫₀^∞ t^{α-1} e^{-t} U(κ t) x dt`
against the inverse contraction semigroup `U(s) = e^{-s L⁻¹}` from
`PaperLib.Analysis.Semigroups.SectorialForm.InverseSemigroup`, and proves:

1. `B_0 = I` and `B_κ = I - κ (L + κ I)⁻¹` at `α = 1` (`0 < κ`),
2. contractivity: `‖B_κ‖ ≤ 1` for all `κ : ℝ≥0`,
3. strong convergence: `B_κ x → x` as `κ → 0⁺` for every `x ∈ H`,
4. intertwining: `B_κ ((L + κ I)^α u) = L^α u` for every `0 < κ` and `u ∈ D(L^α) = D((L + κ I)^α)`.

## Main declarations

* `PaperLib.SectorialForm.ClosedAccretiveForm.fracApproxOp`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracApproxOp_def`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracApproxOp_apply`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracApproxOp_zero`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracApproxOp_one`: the bounded approximation operator
  `B_κ = L^α (L + κ I)^{-α}` and its evaluation APIs.
* `PaperLib.SectorialForm.ClosedAccretiveForm.norm_fracApproxOp_le_one`: `‖B_κ‖ ≤ 1`.
* `PaperLib.SectorialForm.ClosedAccretiveForm.tendsto_fracApproxOp_apply`: strong convergence
  `B_κ x → x` as `κ → 0⁺`.
* `PaperLib.SectorialForm.ClosedAccretiveForm.fracApproxOp_fracPower_shift_apply`: intertwining
  identity `B_κ ((a.shift κ.coe_nonneg).fracPower hα u) = a.fracPower hα u` on
  `(a.fracPower hα).domain`.
* Non-vacuity witnesses on `ℂ` for `identityForm`
  (`PaperLib.SectorialForm.fracApproxOp_identityForm_norm_le_one`,
  `PaperLib.SectorialForm.fracApproxOp_identityForm_intertwine`).

## References

* T. Kato, *Fractional powers of dissipative operators*, J. Math. Soc. Japan (1961),
  doi:10.2969/jmsj/01330246.
* G. Dore and A. Venni, *Some results about complex powers of closed operators*, J. Math. Anal.
  Appl. 149 (1990), no. 1, 124–136, doi:10.1016/0022-247x(90)90290-v.
* E. M. Ouhabaz, *Analysis of Heat Equations on Domains*, Princeton Univ. Press, 2005,
  doi:10.1515/9781400826483.
* M. Haase, *The Functional Calculus for Sectorial Operators*, Birkhäuser, 2006,
  doi:10.1007/3-7643-7698-8.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.SectorialForm

namespace ClosedAccretiveForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The bounded approximation operator `B_κ = L^α (L + κ I)^{-α}` -/

private lemma integrableOn_gammaWeight_inverseSemigroup (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) {α : ℝ} (hα : 0 < α) (κ : ℝ) (x : H) :
    IntegrableOn
      (fun t : ℝ ↦ (t ^ (α - 1) * Real.exp (-t)) • a.inverseSemigroup hinj (κ * t).toNNReal x)
      (Set.Ioi (0 : ℝ)) volume := by
  have hgam : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-t)) (Set.Ioi 0) volume := by
    simpa only [mul_comm] using Real.GammaIntegral_convergent hα
  refine (hgam.mul_const ‖x‖).mono' ?_ ?_
  · have hcont : ContinuousOn
        (fun t : ℝ ↦ (t ^ (α - 1) * Real.exp (-t)) • a.inverseSemigroup hinj (κ * t).toNNReal x)
        (Set.Ioi (0 : ℝ)) := by
      refine ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).smul ?_
      exact (((a.inverseSemigroup hinj).continuous_orbit x).comp
        (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 ≤ t ^ (α - 1) * Real.exp (-t) :=
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (a.norm_inverseSemigroup_apply_le hinj _ x) hpos

private lemma norm_gammaIntegral_le (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) {α : ℝ} (hα : 0 < α) (κ : ℝ) (x : H) :
    ‖(Real.Gamma α)⁻¹ • ∫ t in Set.Ioi (0 : ℝ),
        (t ^ (α - 1) * Real.exp (-t)) • a.inverseSemigroup hinj (κ * t).toNNReal x‖ ≤ 1 * ‖x‖ := by
  have hGpos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hgam : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-t)) (Set.Ioi 0) volume := by
    simpa only [mul_comm] using Real.GammaIntegral_convergent hα
  rw [one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGpos.le)]
  calc (Real.Gamma α)⁻¹ * ‖∫ t in Set.Ioi (0 : ℝ),
          (t ^ (α - 1) * Real.exp (-t)) • a.inverseSemigroup hinj (κ * t).toNNReal x‖
      ≤ (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          ‖(t ^ (α - 1) * Real.exp (-t)) • a.inverseSemigroup hinj (κ * t).toNNReal x‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hGpos.le)
    _ ≤ (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          (t ^ (α - 1) * Real.exp (-t)) * ‖x‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hGpos.le)
        refine integral_mono_ae
          (a.integrableOn_gammaWeight_inverseSemigroup hinj hα κ x).norm
          (hgam.mul_const ‖x‖) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hpos : 0 ≤ t ^ (α - 1) * Real.exp (-t) :=
          mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _)
        rw [norm_smul, Real.norm_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left (a.norm_inverseSemigroup_apply_le hinj _ x) hpos
    _ = (Real.Gamma α)⁻¹ * (Real.Gamma α * ‖x‖) := by
        rw [integral_mul_const, Real.Gamma_eq_integral hα]
        congr 2
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
    _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hGpos.ne', one_mul]

/-- The bounded fractional-power resolvent approximation operator `B_κ = L^α (L + κ I)^{-α}` for an
injective closed accretive form `a`, `α ∈ (0, 1]`, and `κ : ℝ≥0`. -/
def fracApproxOp (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (κ : ℝ≥0) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (Real.Gamma α)⁻¹ •
        ∫ t in Set.Ioi (0 : ℝ),
          (t ^ (α - 1) * Real.exp (-t)) • a.inverseSemigroup hinj ((κ : ℝ) * t).toNNReal x
      map_add' := fun x y ↦ by
        simp_rw [map_add, smul_add]
        rw [integral_add (a.integrableOn_gammaWeight_inverseSemigroup hinj hα.1 (κ : ℝ) x)
          (a.integrableOn_gammaWeight_inverseSemigroup hinj hα.1 (κ : ℝ) y), smul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        have hsmul : ∀ t : ℝ,
            (t ^ (α - 1) * Real.exp (-t)) •
                a.inverseSemigroup hinj ((κ : ℝ) * t).toNNReal (c • x) =
              c • ((t ^ (α - 1) * Real.exp (-t)) •
                a.inverseSemigroup hinj ((κ : ℝ) * t).toNNReal x) := fun t ↦ by
          have hc := (a.isComplexLinear_inverseSemigroup hinj).map_smul ((κ : ℝ) * t).toNNReal c x
          rw [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply] at hc
          rw [hc, smul_comm]
        simp_rw [hsmul]
        rw [integral_smul, smul_comm] }
    1 (a.norm_gammaIntegral_le hinj hα.1 (κ : ℝ))

/-- Pointwise Bochner integral formula for `a.fracApproxOp hinj hα κ`. -/
@[grind =]
theorem fracApproxOp_apply (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (κ : ℝ≥0) (x : H) :
    a.fracApproxOp hinj hα κ x =
      (Real.Gamma α)⁻¹ • ∫ t in Set.Ioi (0 : ℝ),
        (t ^ (α - 1) * Real.exp (-t)) • a.inverseSemigroup hinj ((κ : ℝ) * t).toNNReal x := by
  rw [fracApproxOp, LinearMap.mkContinuous_apply]; rfl

/-- Untagged definitional equality for `a.fracApproxOp hinj hα κ` as a continuous linear map. -/
theorem fracApproxOp_def (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (κ : ℝ≥0) :
    (a.fracApproxOp hinj hα κ : H → H) = fun x ↦
      (Real.Gamma α)⁻¹ • ∫ t in Set.Ioi (0 : ℝ),
        (t ^ (α - 1) * Real.exp (-t)) • a.inverseSemigroup hinj ((κ : ℝ) * t).toNNReal x :=
  funext (a.fracApproxOp_apply hinj hα κ)

/-- At `κ = 0`, `a.fracApproxOp hinj hα 0` is the identity operator. -/
@[simp]
theorem fracApproxOp_zero (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    a.fracApproxOp hinj hα 0 = ContinuousLinearMap.id ℂ H := by
  ext x
  rw [fracApproxOp_apply, ContinuousLinearMap.id_apply]
  have hGpos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα.1
  have hcongr : ∫ t in Set.Ioi (0 : ℝ),
        (t ^ (α - 1) * Real.exp (-t)) • a.inverseSemigroup hinj (((0 : ℝ≥0) : ℝ) * t).toNNReal x =
      ∫ t in Set.Ioi (0 : ℝ), (t ^ (α - 1) * Real.exp (-t)) • x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [NNReal.coe_zero, zero_mul, Real.toNNReal_zero, a.inverseSemigroup_zero hinj,
      ContinuousLinearMap.id_apply]
  rw [hcongr, integral_smul_const, smul_smul]
  have hgam : ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-t) = Real.Gamma α := by
    rw [Real.Gamma_eq_integral hα.1]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
  rw [hgam, inv_mul_cancel₀ hGpos.ne', one_smul]

/-- At `α = 1` and `0 < κ`, `a.fracApproxOp` equals `I - κ (L + κ I)⁻¹`. -/
theorem fracApproxOp_one (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥)
    {κ : ℝ≥0} (hκ : (0 : ℝ) < κ) :
    a.fracApproxOp hinj (by norm_num : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) κ =
      ContinuousLinearMap.id ℂ H - ((κ : ℝ) : ℂ) • a.resolvent hκ := by
  ext x
  rw [fracApproxOp_apply, Real.Gamma_one, inv_one, one_smul, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ),
        (t ^ ((1 : ℝ) - 1) * Real.exp (-t)) • a.inverseSemigroup hinj ((κ : ℝ) * t).toNNReal x =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • a.inverseSemigroup hinj ((κ : ℝ) * t).toNNReal x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul]
  rw [hcongr]
  exact a.integral_exp_neg_inverseSemigroup_apply hinj hκ x

/-- Contractivity of the approximation operator: `‖B_κ‖ ≤ 1` for every `κ : ℝ≥0`. -/
theorem norm_fracApproxOp_le_one (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (κ : ℝ≥0) :
    ‖a.fracApproxOp hinj hα κ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (a.norm_gammaIntegral_le hinj hα.1 (κ : ℝ))

/-- Strong convergence `B_κ x → x` as `κ → 0⁺` for every `x ∈ H`. -/
theorem tendsto_fracApproxOp_apply (a : ClosedAccretiveForm H) (hinj : a.operator.ker = ⊥)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x : H) :
    Tendsto (fun κ : ℝ ↦ a.fracApproxOp hinj hα κ.toNNReal x) (𝓝[>] 0) (𝓝 x) := by
  set U := a.inverseSemigroup hinj
  have hGpos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα.1
  have hgam : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-t)) (Set.Ioi 0) volume := by
    simpa only [mul_comm] using Real.GammaIntegral_convergent hα.1
  let F : ℝ → ℝ → H := fun κ t ↦
    (t ^ (α - 1) * Real.exp (-t)) • U ((κ.toNNReal : ℝ) * t).toNNReal x
  have hmeas : ∀ᶠ κ : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F κ) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with κ _
    exact (a.integrableOn_gammaWeight_inverseSemigroup hinj hα.1 (κ.toNNReal : ℝ)
      x).aestronglyMeasurable
  have hbound : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ‖F κ t‖ ≤ (t ^ (α - 1) * Real.exp (-t)) * ‖x‖ := by
    filter_upwards [self_mem_nhdsWithin] with κ _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 ≤ t ^ (α - 1) * Real.exp (-t) :=
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _)
    dsimp only [F]
    rw [norm_smul, Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (a.norm_inverseSemigroup_apply_le hinj _ x) hpos
  have hlim_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun κ : ℝ ↦ F κ t) (𝓝[>] 0) (𝓝 ((t ^ (α - 1) * Real.exp (-t)) • x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hcont : Continuous (fun κ : ℝ ↦ U ((κ.toNNReal : ℝ) * t).toNNReal x) :=
      (U.continuous_orbit x).comp
        (continuous_real_toNNReal.comp
          ((continuous_subtype_val.comp continuous_real_toNNReal).mul continuous_const))
    have h0 : Tendsto (fun κ : ℝ ↦ U ((κ.toNNReal : ℝ) * t).toNNReal x) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Tendsto (fun κ : ℝ ↦ U ((κ.toNNReal : ℝ) * t).toNNReal x) (𝓝[>] 0)
          (𝓝 (U (((0 : ℝ).toNNReal : ℝ) * t).toNNReal x)) :=
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [Real.toNNReal_zero, NNReal.coe_zero, zero_mul, U,
        a.inverseSemigroup_zero hinj, ContinuousLinearMap.id_apply] using h1
    exact tendsto_const_nhds.smul h0
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (bound := fun t : ℝ ↦ (t ^ (α - 1) * Real.exp (-t)) * ‖x‖) hmeas hbound (hgam.mul_const ‖x‖)
    hlim_pt
  have hlim_val : ∫ t in Set.Ioi (0 : ℝ), (t ^ (α - 1) * Real.exp (-t)) • x =
      Real.Gamma α • x := by
    rw [integral_smul_const, Real.Gamma_eq_integral hα.1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
  have hscaled := hdom.const_smul (Real.Gamma α)⁻¹
  rw [hlim_val, smul_smul, inv_mul_cancel₀ hGpos.ne', one_smul] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ _
  simp only [fracApproxOp_apply, F, U]

/-! ### Scalar Beta / change-of-variables helpers for the intertwining identity -/

private lemma integral_Ioo_rpow_mul_sub_rpow {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hκ : 0 < κ) :
    ∫ lam in Set.Ioo (0 : ℝ) κ, lam ^ (α - 1) * (κ - lam) ^ (-α) =
      Real.pi / Real.sin (Real.pi * α) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hκ.le]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fun lam : ℝ ↦ lam ^ (α - 1) * (κ - lam) ^ (-α)) κ (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hcongr : ∫ x in (0 : ℝ)..1, (κ * x) ^ (α - 1) * (κ - κ * x) ^ (-α) =
      κ⁻¹ * ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ ((1 - α) - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [show κ - κ * x = κ * (1 - x) by ring, Real.mul_rpow hκ.le hx.1.le,
      Real.mul_rpow hκ.le (sub_pos.mpr hx.2).le, show (1 - α) - 1 = -α by ring]
    have hκpow : κ ^ (α - 1) * κ ^ (-α) = κ⁻¹ := by
      rw [← Real.rpow_add hκ, show α - 1 + -α = -1 by ring, Real.rpow_neg_one]
    calc κ ^ (α - 1) * x ^ (α - 1) * (κ ^ (-α) * (1 - x) ^ (-α))
        = (κ ^ (α - 1) * κ ^ (-α)) * (x ^ (α - 1) * (1 - x) ^ (-α)) := by ring
      _ = κ⁻¹ * (x ^ (α - 1) * (1 - x) ^ (-α)) := by rw [hκpow]
  rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow hα0 (sub_pos.mpr hα1),
    ProbabilityTheory.beta, show α + (1 - α) = 1 by ring, Real.Gamma_one, div_one,
    Real.Gamma_mul_Gamma_one_sub α, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at hsub
  exact hsub.symm

private lemma integrableOn_Ioo_rpow_mul_sub_rpow {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hκ : 0 < κ) :
    IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1) * (κ - lam) ^ (-α)) (Set.Ioo (0 : ℝ) κ) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioo_rpow_mul_sub_rpow hα0 hα1 hκ]
  have hsin : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  positivity

private lemma integral_Ioi_eq_integral_Ioo_div_sub_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : ℝ} (hκ : 0 < κ) (g : ℝ → E) :
    ∫ r in Set.Ioi (0 : ℝ), g r =
      ∫ lam in Set.Ioo (0 : ℝ) κ, (κ / lam ^ 2) • g (κ / lam - 1) := by
  let f : ℝ → ℝ := fun lam ↦ κ / lam - 1
  let f' : ℝ → ℝ := fun lam ↦ -(κ / lam ^ 2)
  have hf_deriv : ∀ lam ∈ Set.Ioo (0 : ℝ) κ, HasDerivWithinAt f (f' lam) (Set.Ioo 0 κ) lam := by
    intro lam hlam
    have h1 : HasDerivAt (fun t : ℝ ↦ κ * t⁻¹) (κ * -(lam ^ 2)⁻¹) lam :=
      (hasDerivAt_inv hlam.1.ne').const_mul κ
    have h2 : HasDerivAt f (f' lam) lam := by
      refine (h1.sub_const 1).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        |>.congr_deriv ?_
      · dsimp only [f]; rw [div_eq_mul_inv]
      · dsimp only [f']; ring
    exact h2.hasDerivWithinAt
  have hf_inj : Set.InjOn f (Set.Ioo 0 κ) := by
    intro lam₁ h₁ lam₂ h₂ heq
    have hdiv : κ / lam₁ = κ / lam₂ := by dsimp only [f] at heq; linarith
    have hmul : κ * lam₂ = κ * lam₁ := by
      have := (div_eq_div_iff h₁.1.ne' h₂.1.ne').mp hdiv; linarith
    exact (mul_left_cancel₀ hκ.ne' hmul).symm
  have hf_img : f '' Set.Ioo (0 : ℝ) κ = Set.Ioi (0 : ℝ) := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, f]
    refine ⟨?_, fun hr ↦ ⟨κ / (r + 1), ⟨div_pos hκ (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩, by field_simp; ring⟩⟩
    rintro ⟨lam, ⟨hlam0, hlamκ⟩, rfl⟩
    rwa [sub_pos, one_lt_div hlam0]
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf_deriv hf_inj g
  rw [hf_img] at hchg
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
  dsimp only [f, f']
  rw [abs_neg, abs_of_pos (div_pos hκ (sq_pos_of_pos hlam.1))]

private lemma integrableOn_Ioi_comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ f (x + b)) (Set.Ioi a) ↔ IntegrableOn f (Set.Ioi (a + b)) := by
  have himg : (fun x : ℝ ↦ x + b) '' Set.Ioi a = Set.Ioi (a + b) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ add_lt_add_left hx b,
      fun hy ↦ ⟨y - b, lt_sub_iff_add_lt.mpr hy, sub_add_cancel y b⟩⟩
  have hderiv : ∀ x ∈ Set.Ioi a, HasDerivWithinAt (fun t : ℝ ↦ t + b) 1 (Set.Ioi a) x :=
    fun x _ ↦ ((hasDerivAt_id x).add_const b).hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ ↦ t + b) (Set.Ioi a) :=
    fun _ _ _ _ h ↦ add_right_cancel h
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (F := E) measurableSet_Ioi
    hderiv hinj f
  rw [himg] at h
  simpa only [abs_one, one_smul] using h.symm

private lemma integral_Ioi_comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) :
    ∫ x in Set.Ioi a, f (x + b) = ∫ y in Set.Ioi (a + b), f y := by
  have himg : (fun x : ℝ ↦ x + b) '' Set.Ioi a = Set.Ioi (a + b) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ add_lt_add_left hx b,
      fun hy ↦ ⟨y - b, lt_sub_iff_add_lt.mpr hy, sub_add_cancel y b⟩⟩
  have hderiv : ∀ x ∈ Set.Ioi a, HasDerivWithinAt (fun t : ℝ ↦ t + b) 1 (Set.Ioi a) x :=
    fun x _ ↦ ((hasDerivAt_id x).add_const b).hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ ↦ t + b) (Set.Ioi a) :=
    fun _ _ _ _ h ↦ add_right_cancel h
  have h := integral_image_eq_integral_abs_deriv_smul (F := E) measurableSet_Ioi hderiv hinj f
  rw [himg] at h
  simpa only [abs_one, one_smul] using h.symm

/-- Resolvent integral representation of `B_κ x` for `α ∈ (0, 1)` and `κ > 0`. -/
private lemma fracApproxOp_eq_integral_Ioo_resolvent (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hαlt : α < 1)
    {κ : ℝ≥0} (hκ : (0 : ℝ) < κ) (x : H) :
    a.fracApproxOp hinj hα κ x =
      (Real.sin (Real.pi * α) / Real.pi) •
        ∫ lam in Set.Ioo (0 : ℝ) (κ : ℝ),
          (lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α)) •
            (if hlam : 0 < lam then x - (lam : ℂ) • a.resolvent hlam x else 0) := by
  set U := a.inverseSemigroup hinj
  have hint_g : IntegrableOn
      (fun t : ℝ ↦ t ^ (-(-α + 1)) • (Real.exp (-t) • U ((κ : ℝ) * t).toNNReal x)) (Set.Ioi 0) := by
    refine (a.integrableOn_gammaWeight_inverseSemigroup hinj hα.1 (κ : ℝ) x).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    rw [smul_smul, show -(-α + 1) = α - 1 by ring]
  have hfub := TauCeti.integral_Ioi_rpow_neg_smul (α := -α) (by linarith) hint_g
  rw [show -α + 1 = 1 - α by ring] at hfub
  have hB1 : a.fracApproxOp hinj hα κ x =
      (Real.sin (Real.pi * α) / Real.pi) •
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (-α) • ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-(t * r)) • (Real.exp (-t) • U ((κ : ℝ) * t).toNNReal x) := by
    rw [fracApproxOp_apply]
    have hcongr : ∫ t in Set.Ioi (0 : ℝ),
          (t ^ (α - 1) * Real.exp (-t)) • U ((κ : ℝ) * t).toNNReal x =
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (-(1 - α)) • (Real.exp (-t) • U ((κ : ℝ) * t).toNNReal x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [smul_smul, show -(1 - α) = α - 1 by ring]
    rw [hcongr, hfub, smul_smul, ← mul_inv, Real.Gamma_mul_Gamma_one_sub α, inv_div]
  have hinner : ∀ (r : ℝ) (hr : 0 < r),
      ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(t * r)) • (Real.exp (-t) • U ((κ : ℝ) * t).toNNReal x) =
        (r + 1)⁻¹ • (x - (((κ : ℝ) / (r + 1) : ℝ) : ℂ) •
          a.resolvent (div_pos hκ (add_pos hr one_pos)) x) := by
    intro r hr
    have hr1 : 0 < r + 1 := add_pos hr one_pos
    have hκr : 0 < (κ : ℝ) / (r + 1) := div_pos hκ hr1
    have hcomp := integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ Real.exp (-s) • U (((κ : ℝ) / (r + 1)) * s).toNNReal x) 0 hr1
    rw [mul_zero, a.integral_exp_neg_inverseSemigroup_apply hinj hκr x] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_smul, ← Real.exp_add, show -(t * r) + -t = -((r + 1) * t) by ring,
      show (κ : ℝ) / (r + 1) * ((r + 1) * t) = (κ : ℝ) * t by field_simp]
  have hB2 : a.fracApproxOp hinj hα κ x =
      (Real.sin (Real.pi * α) / Real.pi) •
        ∫ r in Set.Ioi (0 : ℝ),
          (r ^ (-α) / (r + 1)) •
            (if hlam : 0 < (κ : ℝ) / (r + 1) then
              x - (((κ : ℝ) / (r + 1) : ℝ) : ℂ) • a.resolvent hlam x
            else 0) := by
    rw [hB1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hκr : 0 < (κ : ℝ) / (r + 1) := div_pos hκ (add_pos hr one_pos)
    rw [hinner r hr, smul_smul, ← div_eq_mul_inv, dite_eq_left_of_eq_true (eq_true hκr)]
  rw [hB2, integral_Ioi_eq_integral_Ioo_div_sub_one hκ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
  have hlam0 : 0 < lam := hlam.1
  have hκlam : 0 < (κ : ℝ) - lam := sub_pos.mpr hlam.2
  have hf_val : (κ : ℝ) / lam - 1 = ((κ : ℝ) - lam) / lam := by field_simp
  have hf1 : (κ : ℝ) / lam - 1 + 1 = (κ : ℝ) / lam := by ring
  have hinv_f : (κ : ℝ) / ((κ : ℝ) / lam - 1 + 1) = lam := by rw [hf1]; field_simp
  rw [hinv_f, dite_eq_left_of_eq_true (eq_true hlam0), smul_smul, hf_val,
    show ((κ : ℝ) - lam) / lam + 1 = (κ : ℝ) / lam by field_simp; ring]
  congr 1
  rw [Real.div_rpow hκlam.le hlam0.le, Real.rpow_neg hlam0.le,
    show lam ^ (α - 1) = lam ^ α * lam⁻¹ by rw [Real.rpow_sub_one hlam0.ne', div_eq_mul_inv]]
  have hκne : (κ : ℝ) ≠ 0 := hκ.ne'
  have hlamne : lam ≠ 0 := hlam0.ne'
  have hpowne : lam ^ α ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
  field_simp

/-! ### Intertwining identity `B_κ ((L + κ I)^α u) = L^α u` -/

private lemma resolvent_shift_split_apply (a : ClosedAccretiveForm H)
    {κ : ℝ} (u : a.operator.domain) {mu lam : ℝ} (hmu : 0 < mu) (hκ : 0 < κ)
    (hlam0 : 0 < lam) (hlamκ : lam < κ) :
    let y : H := a.operator u + (κ : ℂ) • (u : H)
    a.resolvent (add_pos hmu hκ) y -
        (lam : ℂ) • a.resolvent hlam0 (a.resolvent (add_pos hmu hκ) y) =
      (mu / (mu + κ - lam)) • a.resolvent (add_pos hmu hκ) (a.operator u) +
        ((κ - lam) / (mu + κ - lam)) • a.resolvent hlam0 (a.operator u) := by
  intro y
  have hmk : 0 < mu + κ := add_pos hmu hκ
  have hden : 0 < mu + κ - lam := by linarith
  have hres_id := a.resolvent_sub_resolvent_apply hmk hlam0 y
  have hres_comm : a.resolvent hlam0 (a.resolvent hmk y) =
      ((mu + κ - lam)⁻¹ : ℝ) • (a.resolvent hlam0 y - a.resolvent hmk y) := by
    rw [Complex.coe_smul] at hres_id
    have h1 := congrArg (fun v : H ↦ (mu + κ - lam)⁻¹ • v) hres_id
    rw [smul_smul, inv_mul_cancel₀ hden.ne', one_smul] at h1
    exact h1.symm
  have hRmk_u : ((mu + κ : ℝ) : ℂ) • a.resolvent hmk (u : H) =
      (u : H) - a.resolvent hmk (a.operator u) := by
    have h1 := a.resolvent_operator_add_smul hmk u
    rw [map_add, map_smul] at h1
    exact eq_sub_of_add_eq' h1
  have hRlam_u : (lam : ℂ) • a.resolvent hlam0 (u : H) =
      (u : H) - a.resolvent hlam0 (a.operator u) := by
    have h1 := a.resolvent_operator_add_smul hlam0 u
    rw [map_add, map_smul] at h1
    exact eq_sub_of_add_eq' h1
  have h1 : (mu + κ) • a.resolvent hmk y =
      mu • a.resolvent hmk (a.operator u) + κ • (u : H) := by
    rw [← Complex.coe_smul, map_add, map_smul, smul_add, smul_comm ((mu + κ : ℝ) : ℂ) (κ : ℂ),
      hRmk_u, smul_sub, Complex.ofReal_add, add_smul, Complex.coe_smul, Complex.coe_smul,
      Complex.coe_smul]
    abel
  have h2 : lam • a.resolvent hlam0 y =
      (lam - κ) • a.resolvent hlam0 (a.operator u) + κ • (u : H) := by
    rw [← Complex.coe_smul, map_add, map_smul, smul_add, smul_comm (lam : ℂ) (κ : ℂ),
      hRlam_u, smul_sub, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, sub_smul]
    abel
  have h3 : (mu + κ - lam) •
      (a.resolvent hmk y - (lam : ℂ) • a.resolvent hlam0 (a.resolvent hmk y)) =
      mu • a.resolvent hmk (a.operator u) + (κ - lam) • a.resolvent hlam0 (a.operator u) := by
    rw [hres_comm, Complex.coe_smul, smul_smul, smul_sub, smul_smul,
      mul_comm (mu + κ - lam), mul_assoc, inv_mul_cancel₀ hden.ne', mul_one,
      sub_smul, smul_sub]
    calc (mu + κ) • a.resolvent hmk y - lam • a.resolvent hmk y -
          (lam • a.resolvent hlam0 y - lam • a.resolvent hmk y)
        = (mu + κ) • a.resolvent hmk y - lam • a.resolvent hlam0 y := by abel
      _ = (mu • a.resolvent hmk (a.operator u) + κ • (u : H)) -
            ((lam - κ) • a.resolvent hlam0 (a.operator u) + κ • (u : H)) := by rw [h1, h2]
      _ = mu • a.resolvent hmk (a.operator u) + (κ - lam) • a.resolvent hlam0 (a.operator u) := by
            rw [show (lam - κ) = -(κ - lam) by ring, neg_smul]; abel
  have h4 := congrArg (fun v : H ↦ (mu + κ - lam)⁻¹ • v) h3
  rw [smul_smul, inv_mul_cancel₀ hden.ne', one_smul, smul_add, smul_smul, smul_smul,
    ← div_eq_inv_mul, ← div_eq_inv_mul] at h4
  exact h4

private lemma integral_Ioo_term1_scalar {α κ mu : ℝ} (hα0 : 0 < α) (hαlt : α < 1)
    (hκ : 0 < κ) (hmu : 0 < mu) :
    (Real.sin (Real.pi * α) / Real.pi) * ∫ lam in Set.Ioo (0 : ℝ) κ,
        lam ^ (α - 1) * (κ - lam) ^ (-α) * (mu / (mu + κ - lam)) =
      (mu / (mu + κ)) ^ (1 - α) := by
  set c : ℝ := Real.sin (Real.pi * α) / Real.pi
  have hmk : 0 < mu + κ := add_pos hmu hκ
  have ha : 0 < mu / (mu + κ) := div_pos hmu hmk
  have hchg := integral_Ioi_eq_integral_Ioo_div_sub_one hκ
    (fun r : ℝ ↦ (mu / (mu + κ)) * (r ^ (-α) / (r + mu / (mu + κ))))
  have hcongr : ∫ lam in Set.Ioo (0 : ℝ) κ,
        lam ^ (α - 1) * (κ - lam) ^ (-α) * (mu / (mu + κ - lam)) =
      ∫ lam in Set.Ioo (0 : ℝ) κ,
        (κ / lam ^ 2) •
          ((mu / (mu + κ)) * ((κ / lam - 1) ^ (-α) / ((κ / lam - 1) + mu / (mu + κ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
    have hlam0 : 0 < lam := hlam.1
    have hκlam : 0 < κ - lam := sub_pos.mpr hlam.2
    have hden : 0 < mu + κ - lam := by linarith
    have hf_val : κ / lam - 1 = (κ - lam) / lam := by field_simp
    have hfa : (κ - lam) / lam + mu / (mu + κ) = (κ * (mu + κ - lam)) / (lam * (mu + κ)) := by
      have hlamne : lam ≠ 0 := hlam0.ne'
      have hmkne : mu + κ ≠ 0 := hmk.ne'
      field_simp; ring
    rw [smul_eq_mul, hf_val, Real.div_rpow hκlam.le hlam0.le, hfa,
      Real.rpow_neg hlam0.le,
      show lam ^ (α - 1) = lam ^ α * lam⁻¹ by rw [Real.rpow_sub_one hlam0.ne', div_eq_mul_inv]]
    have hlamne : lam ≠ 0 := hlam0.ne'
    have hκne : κ ≠ 0 := hκ.ne'
    have hmkne : mu + κ ≠ 0 := hmk.ne'
    have hdenne : mu + κ - lam ≠ 0 := hden.ne'
    have hpowne : lam ^ α ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
    field_simp
  rw [hcongr, ← hchg, integral_const_mul]
  have hval := TauCeti.integral_rpow_div_add (1 - α) (mu / (mu + κ)) (sub_pos.mpr hαlt)
    (by linarith) ha
  rw [show (1 - α) - 1 = -α by ring, mul_sub, mul_one, Real.sin_pi_sub] at hval
  rw [hval]
  have hsin : Real.sin (Real.pi * α) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])).ne'
  have hc1 : c * (Real.pi / Real.sin (Real.pi * α)) = 1 := by dsimp only [c]; field_simp
  have hpow1 : (mu / (mu + κ)) * (mu / (mu + κ)) ^ (-α) = (mu / (mu + κ)) ^ (1 - α) := by
    rw [← Real.rpow_one_add' ha.le (by linarith : (1 : ℝ) + (-α) ≠ 0),
      show (1 : ℝ) + -α = 1 - α by ring]
  calc c * (mu / (mu + κ) * ((mu / (mu + κ)) ^ (-α) * (Real.pi / Real.sin (Real.pi * α))))
      = (c * (Real.pi / Real.sin (Real.pi * α))) *
          ((mu / (mu + κ)) * (mu / (mu + κ)) ^ (-α)) := by ring
    _ = (mu / (mu + κ)) ^ (1 - α) := by rw [hc1, hpow1, one_mul]

/-- Intertwining identity on the operator domain `u ∈ D(L)` for `α ∈ (0, 1)`. -/
private lemma fracApproxOp_fracPower_shift_apply_core (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hαlt : α < 1)
    {κ : ℝ≥0} (hκ : (0 : ℝ) < κ) (u : a.operator.domain) :
    a.fracApproxOp hinj hα κ
        ((a.shift κ.coe_nonneg).fracPower hα
          ⟨u, (a.shift κ.coe_nonneg).operator_domain_le_fracPower_domain hα
            ((a.operator_shift_domain κ.coe_nonneg).symm ▸ u.2)⟩) =
      a.fracPower hα ⟨u, a.operator_domain_le_fracPower_domain hα u.2⟩ := by
  have hα0 : 0 < α := hα.1
  set c : ℝ := Real.sin (Real.pi * α) / Real.pi
  have hc_pos : 0 < c :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
      (by nlinarith [Real.pi_pos])) Real.pi_pos
  set y : H := a.operator u + ((κ : ℝ) : ℂ) • (u : H)
  have hu_sh : (u : H) ∈ (a.shift κ.coe_nonneg).operator.domain :=
    (a.operator_shift_domain κ.coe_nonneg).symm ▸ u.2
  have hshift_fp : (a.shift κ.coe_nonneg).fracPower hα
        ⟨u, (a.shift κ.coe_nonneg).operator_domain_le_fracPower_domain hα hu_sh⟩ =
      c • ∫ mu in Set.Ioi (0 : ℝ),
        if hmu : 0 < mu then mu ^ (α - 1) • a.resolvent (add_pos hmu hκ) y else 0 := by
    rw [(a.shift κ.coe_nonneg).fracPower_eq_balakrishnan_integral hα hαlt ⟨u, hu_sh⟩]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun mu (hmu : 0 < mu) ↦ ?_
    simp only [hmu, ↓reduceDIte, a.resolvent_shift_eq κ.coe_nonneg hmu]
    congr 2
    exact a.operator_shift_apply κ.coe_nonneg ⟨u, hu_sh⟩
  have hres_neg_cont := a.continuousOn_operator_resolvent_neg
  have hRLu_cont := a.continuousOn_resolvent_operator_apply u
  have hint_bal := a.integrableOn_balakrishnan_integrand hα0 hαlt u
  have hint_mu : IntegrableOn (fun mu : ℝ ↦
      if hmu : 0 < mu then mu ^ (α - 1) • a.resolvent (add_pos hmu hκ) y else 0) (Set.Ioi 0) := by
    have hdom := (TauCeti.integrableOn_rpow_div_add α (κ : ℝ) hα0 hαlt hκ).mul_const ‖y‖
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun mu : ℝ ↦ mu ^ (α - 1) • a.operator.resolvent (-((mu + (κ : ℝ) : ℝ) : ℂ)) (-y))
          (Set.Ioi 0) :=
        (continuousOn_id.rpow_const fun mu hmu ↦ Or.inl (mem_Ioi.mp hmu).ne').smul
          ((hres_neg_cont.comp (continuousOn_id.add continuousOn_const)
            fun mu hmu ↦ add_pos (mem_Ioi.mp hmu) hκ).clm_apply continuousOn_const)
      refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with mu (hmu : 0 < mu)
      simp only [hmu, ↓reduceDIte, a.resolvent_eq_neg_operator_resolvent (add_pos hmu hκ),
        neg_apply, map_neg]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with mu (hmu : 0 < mu)
      simp only [hmu, ↓reduceDIte]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hmu.le _), div_eq_mul_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hmu.le _)
      exact ((a.resolvent (add_pos hmu hκ)).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (a.norm_resolvent_le (add_pos hmu hκ)) (norm_nonneg y))
  have hpull : a.fracApproxOp hinj hα κ
        (c • ∫ mu in Set.Ioi (0 : ℝ),
          if hmu : 0 < mu then mu ^ (α - 1) • a.resolvent (add_pos hmu hκ) y else 0) =
      c • ∫ mu in Set.Ioi (0 : ℝ),
        a.fracApproxOp hinj hα κ
          (if hmu : 0 < mu then mu ^ (α - 1) • a.resolvent (add_pos hmu hκ) y else 0) := by
    let B_R : H →L[ℝ] H := (a.fracApproxOp hinj hα κ).restrictScalars ℝ
    change B_R (c • _) = _
    rw [B_R.map_smul, ← B_R.integral_comp_comm hint_mu]
    rfl
  rw [hshift_fp, hpull]
  let T1 : ℝ → H := fun mu ↦
    if hmu : 0 < mu then (mu + (κ : ℝ)) ^ (α - 1) • a.resolvent (add_pos hmu hκ) (a.operator u)
    else 0
  let F2 : ℝ → ℝ → H := fun mu lam ↦
    if h : 0 < mu ∧ lam ∈ Set.Ioo (0 : ℝ) (κ : ℝ) then
      (c * (mu ^ (α - 1) * lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (1 - α) / (mu + (κ : ℝ) - lam))) •
        a.resolvent h.2.1 (a.operator u)
    else 0
  have hpointwise : ∀ (mu : ℝ) (hmu : 0 < mu),
      a.fracApproxOp hinj hα κ (mu ^ (α - 1) • a.resolvent (add_pos hmu hκ) y) =
        T1 mu + ∫ lam in Set.Ioo (0 : ℝ) (κ : ℝ), F2 mu lam := by
    intro mu hmu
    have hmk : 0 < mu + (κ : ℝ) := add_pos hmu hκ
    have hsmul_B : a.fracApproxOp hinj hα κ (mu ^ (α - 1) • a.resolvent hmk y) =
        mu ^ (α - 1) • a.fracApproxOp hinj hα κ (a.resolvent hmk y) := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    rw [hsmul_B, a.fracApproxOp_eq_integral_Ioo_resolvent hinj hα hαlt hκ (a.resolvent hmk y)]
    have hIoo_int := integrableOn_Ioo_rpow_mul_sub_rpow hα0 hαlt hκ
    have hcont_w : ContinuousOn
        (fun lam : ℝ ↦ lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α)) (Set.Ioo (0 : ℝ) (κ : ℝ)) :=
      (continuousOn_id.rpow_const fun lam (hlam : lam ∈ Set.Ioo (0 : ℝ) (κ : ℝ)) ↦
        Or.inl hlam.1.ne').mul
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun lam (hlam : lam ∈ Set.Ioo (0 : ℝ) (κ : ℝ)) ↦ Or.inl (sub_pos.mpr hlam.2).ne')
    have hint_lam1 : IntegrableOn (fun lam : ℝ ↦
        (lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * (mu / (mu + (κ : ℝ) - lam))) •
          a.resolvent hmk (a.operator u)) (Set.Ioo 0 (κ : ℝ)) := by
      refine (hIoo_int.mul_const ‖a.resolvent hmk (a.operator u)‖).mono' ?_ ?_
      · have hcont : ContinuousOn (fun lam : ℝ ↦
            (lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * (mu / (mu + (κ : ℝ) - lam))) •
              a.resolvent hmk (a.operator u)) (Set.Ioo 0 (κ : ℝ)) :=
          (hcont_w.mul (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
            fun lam (hlam : lam ∈ Set.Ioo (0 : ℝ) (κ : ℝ)) ↦
              (by linarith [hlam.2] : mu + (κ : ℝ) - lam ≠ 0))).smul continuousOn_const
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with lam hlam
        have hpos1 : 0 ≤ lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) :=
          mul_nonneg (Real.rpow_nonneg hlam.1.le _) (Real.rpow_nonneg (sub_pos.mpr hlam.2).le _)
        have hpos2 : 0 ≤ mu / (mu + (κ : ℝ) - lam) := div_nonneg hmu.le (by linarith [hlam.2])
        have hle1 : mu / (mu + (κ : ℝ) - lam) ≤ 1 :=
          (div_le_one (by linarith [hlam.2])).mpr (by linarith [hlam.2])
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hpos1 hpos2)]
        calc lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * (mu / (mu + (κ : ℝ) - lam)) *
              ‖a.resolvent hmk (a.operator u)‖
            ≤ lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * 1 * ‖a.resolvent hmk (a.operator u)‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 hpos1) (norm_nonneg _)
          _ = lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * ‖a.resolvent hmk (a.operator u)‖ := by
                rw [mul_one]
    have hint_lam2 : IntegrableOn (fun lam : ℝ ↦
        if hlam : lam ∈ Set.Ioo (0 : ℝ) (κ : ℝ) then
          (lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * (((κ : ℝ) - lam) / (mu + (κ : ℝ) - lam))) •
            a.resolvent hlam.1 (a.operator u)
        else 0) (Set.Ioo 0 (κ : ℝ)) := by
      refine (hIoo_int.mul_const (2 * ‖(u : H)‖)).mono' ?_ ?_
      · have hcont : ContinuousOn (fun lam : ℝ ↦
            (lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * (((κ : ℝ) - lam) / (mu + (κ : ℝ) - lam))) •
              (if hlam : 0 < lam then a.resolvent hlam (a.operator u) else 0))
            (Set.Ioo 0 (κ : ℝ)) :=
          (hcont_w.mul ((continuousOn_const.sub continuousOn_id).div
            (continuousOn_const.sub continuousOn_id)
            fun lam (hlam : lam ∈ Set.Ioo (0 : ℝ) (κ : ℝ)) ↦
              (by linarith [hlam.2] : mu + (κ : ℝ) - lam ≠ 0))).smul
            (hRLu_cont.mono fun lam hlam ↦ hlam.1)
        refine (hcont.aestronglyMeasurable measurableSet_Ioo).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with lam hlam
        simp only [hlam, hlam.1, ↓reduceDIte]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with lam hlam
        simp only [hlam, ↓reduceDIte]
        have hpos1 : 0 ≤ lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) :=
          mul_nonneg (Real.rpow_nonneg hlam.1.le _) (Real.rpow_nonneg (sub_pos.mpr hlam.2).le _)
        have hpos2 : 0 ≤ ((κ : ℝ) - lam) / (mu + (κ : ℝ) - lam) :=
          div_nonneg (sub_pos.mpr hlam.2).le (by linarith [hlam.2])
        have hle1 : ((κ : ℝ) - lam) / (mu + (κ : ℝ) - lam) ≤ 1 :=
          (div_le_one (by linarith [hlam.2])).mpr (by linarith)
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hpos1 hpos2)]
        calc lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * (((κ : ℝ) - lam) / (mu + (κ : ℝ) - lam)) *
              ‖a.resolvent hlam.1 (a.operator u)‖
            ≤ lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * 1 * (2 * ‖(u : H)‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hle1 hpos1)
                (a.norm_resolvent_operator_le_two_mul u hlam.1)
                (norm_nonneg _) (by positivity)
          _ = lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * (2 * ‖(u : H)‖) := by rw [mul_one]
    have hsplit_lam : ∫ lam in Set.Ioo (0 : ℝ) (κ : ℝ),
          (lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α)) •
            (if hlam : 0 < lam then
              a.resolvent hmk y - (lam : ℂ) • a.resolvent hlam (a.resolvent hmk y)
            else 0) =
        (∫ lam in Set.Ioo (0 : ℝ) (κ : ℝ),
          (lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * (mu / (mu + (κ : ℝ) - lam))) •
            a.resolvent hmk (a.operator u)) +
        ∫ lam in Set.Ioo (0 : ℝ) (κ : ℝ),
          if hlam : lam ∈ Set.Ioo (0 : ℝ) (κ : ℝ) then
            (lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) * (((κ : ℝ) - lam) / (mu + (κ : ℝ) - lam))) •
              a.resolvent hlam.1 (a.operator u)
          else 0 := by
      rw [← integral_add hint_lam1 hint_lam2]
      refine setIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
      rw [dite_eq_left_of_eq_true (eq_true hlam.1), dite_eq_left_of_eq_true (eq_true hlam),
        a.resolvent_shift_split_apply u hmu hκ hlam.1 hlam.2, smul_add, smul_smul, smul_smul]
    rw [hsplit_lam, smul_add, smul_add]
    congr 1
    · dsimp only [T1]
      rw [dite_eq_left_of_eq_true (eq_true hmu), integral_smul_const, smul_smul, smul_smul]
      congr 1
      rw [mul_assoc, integral_Ioo_term1_scalar hα0 hαlt hκ hmu, Real.div_rpow hmu.le hmk.le,
        show mu ^ (α - 1) * (mu ^ (1 - α) / (mu + (κ : ℝ)) ^ (1 - α)) =
          (mu ^ (α - 1) * mu ^ (1 - α)) * ((mu + (κ : ℝ)) ^ (1 - α))⁻¹ by ring,
        ← Real.rpow_add hmu, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero, one_mul,
        ← Real.rpow_neg hmk.le, show -(1 - α) = α - 1 by ring]
    · rw [← integral_smul, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
      dsimp only [F2]
      simp only [hlam, hmu, and_self, ↓reduceDIte, smul_smul]
      congr 1
      have hκlam : 0 < (κ : ℝ) - lam := sub_pos.mpr hlam.2
      have hpow : ((κ : ℝ) - lam) ^ (-α) * ((κ : ℝ) - lam) = ((κ : ℝ) - lam) ^ (1 - α) := by
        rw [← Real.rpow_add_one hκlam.ne', show -α + 1 = 1 - α by ring]
      calc mu ^ (α - 1) * (c * (lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (-α) *
            (((κ : ℝ) - lam) / (mu + (κ : ℝ) - lam))))
          = c * (mu ^ (α - 1) * lam ^ (α - 1) * (((κ : ℝ) - lam) ^ (-α) * ((κ : ℝ) - lam)) /
              (mu + (κ : ℝ) - lam)) := by ring
        _ = c * (mu ^ (α - 1) * lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (1 - α) /
              (mu + (κ : ℝ) - lam)) := by rw [hpow]
  have hT1_int : IntegrableOn T1 (Set.Ioi 0) := by
    have h1 := hint_bal.mono_set (Set.Ioi_subset_Ioi κ.coe_nonneg)
    have hshift : IntegrableOn
        (fun mu : ℝ ↦ if hs : 0 < mu + (κ : ℝ) then
          (mu + (κ : ℝ)) ^ (α - 1) • a.resolvent hs (a.operator u) else 0) (Set.Ioi 0) :=
      (integrableOn_Ioi_comp_add_right
        (fun s : ℝ ↦ if hs : 0 < s then s ^ (α - 1) • a.resolvent hs (a.operator u) else 0)
        0 (κ : ℝ)).mpr (by simpa only [zero_add] using h1)
    refine IntegrableOn.congr_fun hshift (fun mu (hmu : 0 < mu) ↦ ?_) measurableSet_Ioi
    dsimp only [T1]
    simp only [hmu, add_pos hmu hκ, ↓reduceDIte]
  have hT1_val : ∫ mu in Set.Ioi (0 : ℝ), T1 mu =
      ∫ s in Set.Ioi (κ : ℝ),
        if hs : 0 < s then s ^ (α - 1) • a.resolvent hs (a.operator u) else 0 := by
    have hcomp := integral_Ioi_comp_add_right
      (fun s : ℝ ↦ if hs : 0 < s then s ^ (α - 1) • a.resolvent hs (a.operator u) else 0) 0 (κ : ℝ)
    rw [zero_add] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun mu (hmu : 0 < mu) ↦ ?_
    dsimp only [T1]
    simp only [hmu, add_pos hmu hκ, ↓reduceDIte]
  have hF2_prod : Integrable (Function.uncurry F2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) (κ : ℝ)))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (0 : ℝ) (κ : ℝ)))) := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
          (c * (p.1 ^ (α - 1) * p.2 ^ (α - 1) * ((κ : ℝ) - p.2) ^ (1 - α) /
            (p.1 + (κ : ℝ) - p.2))) •
            (if h : 0 < p.2 then a.resolvent h (a.operator u) else 0))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (κ : ℝ)) := by
        refine (continuousOn_const.mul ((((continuousOn_fst.rpow_const
            fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (κ : ℝ)) ↦
              Or.inl (mem_Ioi.mp hp.1).ne').mul
          (continuousOn_snd.rpow_const
            fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (κ : ℝ)) ↦
              Or.inl hp.2.1.ne')).mul
          ((continuousOn_const.sub continuousOn_snd).rpow_const
            fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (κ : ℝ)) ↦
              Or.inl (sub_pos.mpr hp.2.2).ne')).div
          ((continuousOn_fst.add continuousOn_const).sub continuousOn_snd)
          fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (κ : ℝ)) ↦
            (by linarith [mem_Ioi.mp hp.1, hp.2.2] : p.1 + (κ : ℝ) - p.2 ≠ 0))).smul ?_
        exact hRLu_cont.comp continuousOn_snd fun p hp ↦ hp.2.1
      have hprod_meas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (κ : ℝ)) :=
        measurableSet_Ioi.prod measurableSet_Ioo
      have h1 := hcont.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
        hprod_meas
      rw [Measure.prod_restrict]
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem hprod_meas] with p hp
      dsimp only [Function.uncurry, F2]
      have hp1 : 0 < p.1 := hp.1
      simp only [hp1, hp.2, hp.2.1, and_self, ↓reduceDIte]
    rw [integrable_prod_iff' hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with lam hlam
      have hκlam : 0 < (κ : ℝ) - lam := sub_pos.mpr hlam.2
      have hdom : IntegrableOn (fun mu : ℝ ↦
          (c * lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (1 - α) *
            (mu ^ (α - 1) / (mu + ((κ : ℝ) - lam)))) •
            a.resolvent hlam.1 (a.operator u)) (Set.Ioi 0) :=
        ((TauCeti.integrableOn_rpow_div_add α ((κ : ℝ) - lam) hα0 hαlt hκlam).const_mul
          (c * lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (1 - α))).smul_const
            (a.resolvent hlam.1 (a.operator u))
      refine IntegrableOn.congr_fun hdom (fun mu (hmu : 0 < mu) ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry, F2]
      simp only [hmu, hlam, and_self, ↓reduceDIte]
      congr 1
      ring
    · have hdom : IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1) * (2 * ‖(u : H)‖))
          (Set.Ioo 0 (κ : ℝ)) := by
        have hpow : IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1)) (Set.Ioo 0 (κ : ℝ)) := by
          rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
            ← intervalIntegrable_iff_integrableOn_Ioc_of_le κ.coe_nonneg]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact hpow.mul_const _
      refine hdom.mono' ?_ ?_
      · exact hmeas.norm.prod_swap.integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with lam hlam
        have hκlam : 0 < (κ : ℝ) - lam := sub_pos.mpr hlam.2
        have heval : ∫ mu in Set.Ioi (0 : ℝ), ‖F2 mu lam‖ =
            lam ^ (α - 1) * ‖a.resolvent hlam.1 (a.operator u)‖ := by
          have hcongr : ∫ mu in Set.Ioi (0 : ℝ), ‖F2 mu lam‖ =
              (c * lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (1 - α) *
                ‖a.resolvent hlam.1 (a.operator u)‖) *
                ∫ mu in Set.Ioi (0 : ℝ), mu ^ (α - 1) / (mu + ((κ : ℝ) - lam)) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun mu (hmu : 0 < mu) ↦ ?_
            dsimp only [F2]
            simp only [hmu, hlam, and_self, ↓reduceDIte, norm_smul]
            have hpos : 0 ≤ c * (mu ^ (α - 1) * lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (1 - α) /
                (mu + (κ : ℝ) - lam)) :=
              mul_nonneg hc_pos.le (div_nonneg
                (mul_nonneg (mul_nonneg (Real.rpow_nonneg hmu.le _) (Real.rpow_nonneg hlam.1.le _))
                  (Real.rpow_nonneg hκlam.le _)) (by linarith))
            rw [Real.norm_of_nonneg hpos, show mu + (κ : ℝ) - lam = mu + ((κ : ℝ) - lam) by ring]
            ring
          rw [hcongr, TauCeti.integral_rpow_div_add α ((κ : ℝ) - lam) hα0 hαlt hκlam]
          have hsin : Real.sin (Real.pi * α) ≠ 0 :=
            (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
              (by nlinarith [Real.pi_pos])).ne'
          have hc1 : c * (Real.pi / Real.sin (Real.pi * α)) = 1 := by dsimp only [c]; field_simp
          have hpow : ((κ : ℝ) - lam) ^ (1 - α) * ((κ : ℝ) - lam) ^ (α - 1) = 1 := by
            rw [← Real.rpow_add hκlam, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
          calc c * lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (1 - α) *
                ‖a.resolvent hlam.1 (a.operator u)‖ *
                (((κ : ℝ) - lam) ^ (α - 1) * (Real.pi / Real.sin (Real.pi * α)))
              = (c * (Real.pi / Real.sin (Real.pi * α))) *
                  (((κ : ℝ) - lam) ^ (1 - α) * ((κ : ℝ) - lam) ^ (α - 1)) *
                  (lam ^ (α - 1) * ‖a.resolvent hlam.1 (a.operator u)‖) := by ring
            _ = lam ^ (α - 1) * ‖a.resolvent hlam.1 (a.operator u)‖ := by
                  rw [hc1, hpow, one_mul, one_mul]
        rw [show (fun x ↦ ‖Function.uncurry F2 (x, lam)‖) = fun mu ↦ ‖F2 mu lam‖ from rfl,
          heval, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hlam.1.le _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (a.norm_resolvent_operator_le_two_mul u hlam.1)
          (Real.rpow_nonneg hlam.1.le _)
  have hF2_val : ∫ mu in Set.Ioi (0 : ℝ), ∫ lam in Set.Ioo (0 : ℝ) (κ : ℝ), F2 mu lam =
      ∫ lam in Set.Ioo (0 : ℝ) (κ : ℝ),
        if hlam : 0 < lam then lam ^ (α - 1) • a.resolvent hlam (a.operator u) else 0 := by
    rw [integral_integral_swap hF2_prod]
    refine setIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
    have hκlam : 0 < (κ : ℝ) - lam := sub_pos.mpr hlam.2
    simp only [hlam.1, ↓reduceDIte]
    have hcongr : ∫ mu in Set.Ioi (0 : ℝ), F2 mu lam =
        (∫ mu in Set.Ioi (0 : ℝ),
          c * lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (1 - α) * (mu ^ (α - 1) / (mu + ((κ : ℝ) - lam)))) •
          a.resolvent hlam.1 (a.operator u) := by
      rw [← integral_smul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun mu (hmu : 0 < mu) ↦ ?_
      dsimp only [F2]
      simp only [hmu, hlam, and_self, ↓reduceDIte]
      congr 1
      rw [show mu + (κ : ℝ) - lam = mu + ((κ : ℝ) - lam) by ring]
      ring
    rw [hcongr, integral_const_mul, TauCeti.integral_rpow_div_add α ((κ : ℝ) - lam) hα0 hαlt hκlam]
    congr 1
    have hsin : Real.sin (Real.pi * α) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])).ne'
    have hc1 : c * (Real.pi / Real.sin (Real.pi * α)) = 1 := by dsimp only [c]; field_simp
    have hpow : ((κ : ℝ) - lam) ^ (1 - α) * ((κ : ℝ) - lam) ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hκlam, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
    calc c * lam ^ (α - 1) * ((κ : ℝ) - lam) ^ (1 - α) *
          (((κ : ℝ) - lam) ^ (α - 1) * (Real.pi / Real.sin (Real.pi * α)))
        = (c * (Real.pi / Real.sin (Real.pi * α))) *
            (((κ : ℝ) - lam) ^ (1 - α) * ((κ : ℝ) - lam) ^ (α - 1)) * lam ^ (α - 1) := by ring
      _ = lam ^ (α - 1) := by rw [hc1, hpow, one_mul, one_mul]
  have hmain : ∫ mu in Set.Ioi (0 : ℝ),
        a.fracApproxOp hinj hα κ
          (if hmu : 0 < mu then mu ^ (α - 1) • a.resolvent (add_pos hmu hκ) y else 0) =
      ∫ s in Set.Ioi (0 : ℝ),
        if hs : 0 < s then s ^ (α - 1) • a.resolvent hs (a.operator u) else 0 := by
    have hcongr : ∫ mu in Set.Ioi (0 : ℝ),
          a.fracApproxOp hinj hα κ
            (if hmu : 0 < mu then mu ^ (α - 1) • a.resolvent (add_pos hmu hκ) y else 0) =
        ∫ mu in Set.Ioi (0 : ℝ), (T1 mu + ∫ lam in Set.Ioo (0 : ℝ) (κ : ℝ), F2 mu lam) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun mu (hmu : 0 < mu) ↦ ?_
      simp only [hmu, ↓reduceDIte]
      exact hpointwise mu hmu
    have hF2_left : IntegrableOn (fun mu : ℝ ↦ ∫ lam in Set.Ioo (0 : ℝ) (κ : ℝ), F2 mu lam)
        (Set.Ioi 0) := hF2_prod.integral_prod_left
    rw [hcongr, integral_add hT1_int hF2_left, hT1_val, hF2_val,
      add_comm, ← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_bal.mono_set Set.Ioc_subset_Ioi_self)
        (hint_bal.mono_set (Set.Ioi_subset_Ioi κ.coe_nonneg)),
      Set.Ioc_union_Ioi_eq_Ioi κ.coe_nonneg]
  rw [hmain, a.fracPower_eq_balakrishnan_integral hα hαlt u]

/-- **Intertwining identity** for `B_κ = a.fracApproxOp hinj hα κ`: for every `α ∈ (0, 1]`,
`κ : ℝ≥0` with `0 < (κ : ℝ)`, and `u ∈ D(L^α) = D((L + κ I)^α)`,
`B_κ ((L + κ I)^α u) = L^α u`. -/
theorem fracApproxOp_fracPower_shift_apply (a : ClosedAccretiveForm H)
    (hinj : a.operator.ker = ⊥) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {κ : ℝ≥0}
    (hκ : (0 : ℝ) < κ) (u : (a.fracPower hα).domain) :
    a.fracApproxOp hinj hα κ
        ((a.shift κ.coe_nonneg).fracPower hα
          ⟨u, by rw [a.fracPower_shift_domain_eq hα κ.coe_nonneg]; exact u.2⟩) =
      a.fracPower hα u := by
  by_cases hα1 : α = 1
  · subst hα1
    have huL : (u : H) ∈ a.operator.domain := (a.fracPower_one) ▸ u.2
    have hu_sh : (u : H) ∈ (a.shift κ.coe_nonneg).operator.domain :=
      (a.operator_shift_domain κ.coe_nonneg).symm ▸ huL
    have hfp1 : a.fracPower hα u = a.operator ⟨u, huL⟩ :=
      LinearPMap.congr_fun a.fracPower_one u.2 huL
    have hfp2 : (a.shift κ.coe_nonneg).fracPower hα
          ⟨u, by rw [a.fracPower_shift_domain_eq hα κ.coe_nonneg]; exact u.2⟩ =
        (a.shift κ.coe_nonneg).operator ⟨u, hu_sh⟩ :=
      LinearPMap.congr_fun (a.shift κ.coe_nonneg).fracPower_one _ hu_sh
    rw [hfp1, hfp2, a.operator_shift_apply κ.coe_nonneg ⟨u, hu_sh⟩, a.fracApproxOp_one hinj hκ,
      sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      a.resolvent_operator_add_smul hκ ⟨u, huL⟩, add_sub_cancel_right]
  · have hαlt : α < 1 := lt_of_le_of_ne hα.2 hα1
    let seq : ℕ → H := fun n ↦ ((n + 1 : ℝ) : ℂ) • a.resolvent (Nat.cast_add_one_pos n) (u : H)
    have hmemL : ∀ n, seq n ∈ a.operator.domain := fun n ↦
      a.operator.domain.smul_mem _ (a.resolvent_mem_operator_domain _ (u : H))
    have hlim_seq : ∀ x : H,
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) • a.resolvent (Nat.cast_add_one_pos n) x)
          atTop (𝓝 x) := fun x ↦ by
      have h := a.semigroup.toStronglyContinuousSemigroup.tendsto_smul_resolventFun_apply
        a.semigroup.hasGrowthBound x
      have hcomp := h.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))
      refine hcomp.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      rw [← a.semigroup.resolventFun_eq, a.semigroup.resolventFun_of_pos hpos,
        ← a.semigroup.generator_resolvent_eq hpos, a.generator_resolvent_eq_resolvent hpos,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    have hlim_u : Tendsto seq atTop (𝓝 (u : H)) := hlim_seq (u : H)
    have hlim_L : Tendsto (fun n ↦ a.fracPower hα
        ⟨seq n, a.operator_domain_le_fracPower_domain hα (hmemL n)⟩) atTop
        (𝓝 (a.fracPower hα u)) := by
      refine (hlim_seq (a.fracPower hα u)).congr fun n ↦ ?_
      rw [← a.fracPower_resolvent_apply hα (Nat.cast_add_one_pos n) u]
      exact ((a.fracPower hα).map_smul ((n + 1 : ℝ) : ℂ)
        ⟨a.resolvent (Nat.cast_add_one_pos n) (u : H),
          a.operator_domain_le_fracPower_domain hα
            (a.resolvent_mem_operator_domain _ (u : H))⟩).symm
    have hlim_sh : Tendsto (fun n ↦ (a.shift κ.coe_nonneg).fracPower hα
        ⟨seq n, (a.shift κ.coe_nonneg).operator_domain_le_fracPower_domain hα
          ((a.operator_shift_domain κ.coe_nonneg).symm ▸ hmemL n)⟩) atTop
        (𝓝 ((a.shift κ.coe_nonneg).fracPower hα
          ⟨u, by rw [a.fracPower_shift_domain_eq hα κ.coe_nonneg]; exact u.2⟩)) := by
      have hu_sh : (u : H) ∈ ((a.shift κ.coe_nonneg).fracPower hα).domain := by
        rw [a.fracPower_shift_domain_eq hα κ.coe_nonneg]; exact u.2
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhds.mp hlim_L (ε / 2) (half_pos hε)
      have h2 := Metric.tendsto_nhds.mp hlim_u (ε / (2 * (κ : ℝ) ^ α))
        (div_pos hε (mul_pos two_pos (Real.rpow_pos_of_pos hκ α)))
      filter_upwards [h1, h2] with n hn1 hn2
      rw [dist_eq_norm] at hn1 hn2 ⊢
      let d : (a.fracPower hα).domain :=
        ⟨seq n, a.operator_domain_le_fracPower_domain hα (hmemL n)⟩ - u
      have hd_sh : (a.shift κ.coe_nonneg).fracPower hα
            ⟨d, by rw [a.fracPower_shift_domain_eq hα κ.coe_nonneg]; exact d.2⟩ =
          (a.shift κ.coe_nonneg).fracPower hα
            ⟨seq n, (a.shift κ.coe_nonneg).operator_domain_le_fracPower_domain hα
              ((a.operator_shift_domain κ.coe_nonneg).symm ▸ hmemL n)⟩ -
          (a.shift κ.coe_nonneg).fracPower hα ⟨u, hu_sh⟩ :=
        ((a.shift κ.coe_nonneg).fracPower hα).map_sub
          ⟨seq n, (a.shift κ.coe_nonneg).operator_domain_le_fracPower_domain hα
            ((a.operator_shift_domain κ.coe_nonneg).symm ▸ hmemL n)⟩ ⟨u, hu_sh⟩
      have hd_L : a.fracPower hα d =
          a.fracPower hα ⟨seq n, a.operator_domain_le_fracPower_domain hα (hmemL n)⟩ -
            a.fracPower hα u :=
        (a.fracPower hα).map_sub _ _
      have hdiff := a.norm_fracPower_shift_sub_le hα κ.coe_nonneg d
      rw [hd_sh, hd_L] at hdiff
      have htri := norm_le_norm_sub_add
        ((a.shift κ.coe_nonneg).fracPower hα
          ⟨seq n, (a.shift κ.coe_nonneg).operator_domain_le_fracPower_domain hα
            ((a.operator_shift_domain κ.coe_nonneg).symm ▸ hmemL n)⟩ -
          (a.shift κ.coe_nonneg).fracPower hα ⟨u, hu_sh⟩)
        (a.fracPower hα ⟨seq n, a.operator_domain_le_fracPower_domain hα (hmemL n)⟩ -
          a.fracPower hα u)
      have hκ_mul : (κ : ℝ) ^ α * ‖(d : H)‖ < ε / 2 := by
        calc (κ : ℝ) ^ α * ‖(d : H)‖ < (κ : ℝ) ^ α * (ε / (2 * (κ : ℝ) ^ α)) :=
              mul_lt_mul_of_pos_left hn2 (Real.rpow_pos_of_pos hκ α)
          _ = ε / 2 := by field_simp
      linarith
    have hlim_B := ((a.fracApproxOp hinj hα κ).continuous.tendsto _).comp hlim_sh
    refine tendsto_nhds_unique (hlim_B.congr fun n ↦ ?_) hlim_L
    exact a.fracApproxOp_fracPower_shift_apply_core hinj hα hαlt hκ ⟨seq n, hmemL n⟩

end ClosedAccretiveForm

/-! ### Non-vacuity witnesses on `ℂ` -/

section Witness

/-- Non-vacuity witness on `ℂ`: the fractional-power approximation operators of `identityForm`
are contractions for every `α ∈ (0, 1]` and `κ : ℝ≥0`. -/
theorem fracApproxOp_identityForm_norm_le_one {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (κ : ℝ≥0) :
    ‖identityForm.fracApproxOp ker_operator_identityForm hα κ‖ ≤ 1 :=
  identityForm.norm_fracApproxOp_le_one ker_operator_identityForm hα κ

/-- Non-vacuity witness on `ℂ`: the fractional-power approximation operators of `identityForm`
intertwine `(I + κ I)^α` with `I^α` for every `α ∈ (0, 1]` and `0 < (κ : ℝ)`. -/
theorem fracApproxOp_identityForm_intertwine {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {κ : ℝ≥0}
    (hκ : (0 : ℝ) < κ) (u : (identityForm.fracPower hα).domain) :
    identityForm.fracApproxOp ker_operator_identityForm hα κ
        ((identityForm.shift κ.coe_nonneg).fracPower hα
          ⟨u, by rw [identityForm.fracPower_shift_domain_eq hα κ.coe_nonneg]; exact u.2⟩) =
      identityForm.fracPower hα u :=
  identityForm.fracApproxOp_fracPower_shift_apply ker_operator_identityForm hα hκ u

end Witness

end PaperLib.SectorialForm
