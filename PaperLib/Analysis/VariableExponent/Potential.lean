module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.GradientFlow.Nonautonomous.Defs
public import PaperLib.Analysis.VariableExponent.Sobolev

import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Variable-Exponent Energy Potentials and Compact Sublevels

Variational theory of the weighted variable-exponent Dirichlet–absorption energy
\[
  \Phi_{p, a}(u)
  = \int_{\Omega} \frac{a(x)}{p(x)} \|\nabla u(x)\|^{p(x)} \, \mathrm{d}\mu(x)
  + \int_{\Omega} \frac{1}{p(x)} |u(x)|^{p(x)} \, \mathrm{d}\mu(x)
\]
on $W^{1,p(\cdot)}(\Omega)$ and its extension by $+\infty$ to $L^2(\Omega)$ (proved under
standard Lean axioms):
* Weighted energy (`MeasureTheory.varWeightedEnergyVal`): integrability, convexity, and
  coercivity (`MeasureTheory.norm_toW1pTwoL_sq_le_varWeightedEnergyVal`,
  `MeasureTheory.norm_variableW1p_bound_of_varWeightedEnergyVal`).
* Extended-real $L^2(\Omega)$ potential (`MeasureTheory.varWeightedEnergy`): effective domain,
  convex epigraph, lower semicontinuity (`MeasureTheory.lowerSemicontinuous_varWeightedEnergy`),
  weak sublevel closedness, and bounded sublevel compactness on bounded Lipschitz domains
  (`MeasureTheory.isCompact_inter_closedBall_sublevel_varWeightedEnergy`,
  `MeasureTheory.hasCompactSublevelOnBounded_varWeightedEnergy`).
-/

public noncomputable section

open Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory

private lemma ae_one_mem_Icc {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    ∀ᵐ _ ∂ν, (1 : ℝ) ∈ Set.Icc (1 : ℝ) 1 :=
  Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩

section EnergyValue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- The real-valued weighted variable-exponent Dirichlet–absorption energy on
`VariableW1p p μ Ω`. -/
def varWeightedEnergyVal (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : E → ℝ)
    [IsBoundedVarExponent p (μ.restrict Ω)] (a : E → ℝ) (u : VariableW1p p μ Ω) : ℝ :=
  ∫ x in Ω, (a x / p x) * ‖VariableW1p.gradient u x‖ ^ p x ∂μ +
    ∫ x in Ω, (1 / p x) * |VariableW1p.value u x| ^ p x ∂μ

/-- Definitional unfolding of `MeasureTheory.varWeightedEnergyVal`. -/
theorem varWeightedEnergyVal_def (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : E → ℝ)
    [IsBoundedVarExponent p (μ.restrict Ω)] (a : E → ℝ) (u : VariableW1p p μ Ω) :
    varWeightedEnergyVal μ Ω p a u =
      ∫ x in Ω, (a x / p x) * ‖VariableW1p.gradient u x‖ ^ p x ∂μ +
        ∫ x in Ω, (1 / p x) * |VariableW1p.value u x| ^ p x ∂μ := by rfl

section BasicProperties

variable {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [hpvar : IsBoundedVarExponent p (μ.restrict Ω)] {pMin pMax α₀ M₀ : ℝ}

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma coeFn_smul_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s t : ℝ) (g₁ g₂ : VariableLp F p (μ.restrict Ω)) :
    ((s • g₁ + t • g₂ : VariableLp F p (μ.restrict Ω)) : E → F) =ᵐ[μ.restrict Ω]
      fun x ↦ s • g₁ x + t • g₂ x := by
  filter_upwards [VariableLp.coeFn_add (s • g₁) (t • g₂), VariableLp.coeFn_smul s g₁,
    VariableLp.coeFn_smul t g₂] with _ h1 h2 h3
  simpa only [Pi.add_apply, Pi.smul_apply, h2, h3] using h1

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma integrable_weighted_rpow_norm {F : Type*} [NormedAddCommGroup F]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (g : VariableLp F p (μ.restrict Ω)) :
    Integrable (fun x ↦ (a x / p x) * ‖g x‖ ^ p x) (μ.restrict Ω) := by
  refine (((memVarLp_iff_integrable_rpow hp).1 (VariableLp.memVarLp g)).2.const_mul
    (max M₀ 0 / pMin)).mono' ((ha_meas.aemeasurable.div hp.aemeasurable).mul
      ((VariableLp.aestronglyMeasurable g).norm.aemeasurable.pow
        hp.aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [hp.ae_pMin_le, ha_bd] with x hpx hax
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hα₀.trans hax.1) (hp.pMin_pos.trans_le hpx).le)
    (Real.rpow_nonneg (norm_nonneg _) _))]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (le_max_right M₀ 0) (hax.2.trans (le_max_left M₀ 0)) hp.pMin_pos hpx)
    (Real.rpow_nonneg (norm_nonneg _) _)

/-- Integrability of the weighted gradient energy density on `Ω`. -/
theorem integrable_varWeightedEnergyVal_grad (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (u : VariableW1p p μ Ω) :
    Integrable (fun x ↦ (a x / p x) * ‖VariableW1p.gradient u x‖ ^ p x) (μ.restrict Ω) :=
  integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ (VariableW1p.gradient u)

/-- Integrability of the absorption value energy density on `Ω`. -/
theorem integrable_varWeightedEnergyVal_val (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (u : VariableW1p p μ Ω) :
    Integrable (fun x ↦ (1 / p x) * |VariableW1p.value u x| ^ p x) (μ.restrict Ω) := by
  simpa only [Real.norm_eq_abs] using integrable_weighted_rpow_norm (α₀ := 1) (M₀ := 1) hp
    aestronglyMeasurable_const (ae_one_mem_Icc _) zero_le_one (VariableW1p.value u)

/-- Nonnegativity of `varWeightedEnergyVal` when `a ≥ 0` a.e. on `Ω`. -/
theorem varWeightedEnergyVal_nonneg (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a : E → ℝ} (ha_nn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ a x) (u : VariableW1p p μ Ω) :
    0 ≤ varWeightedEnergyVal μ Ω p a u :=
  add_nonneg
    (integral_nonneg_of_ae ((hp.ae_nonneg.and ha_nn).mono fun _ ⟨hpx, hax⟩ ↦
      mul_nonneg (div_nonneg hax hpx) (Real.rpow_nonneg (norm_nonneg _) _)))
    (integral_nonneg_of_ae (hp.ae_nonneg.mono fun _ hpx ↦
      mul_nonneg (div_nonneg zero_le_one hpx) (Real.rpow_nonneg (abs_nonneg _) _)))

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma integral_weighted_rpow_zero {F : Type*} [NormedAddCommGroup F] (c : E → ℝ) :
    ∫ x in Ω, (c x / p x) * ‖(0 : VariableLp F p (μ.restrict Ω)) x‖ ^ p x ∂μ = 0 := by
  refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [VariableLp.coeFn_zero (E := F) (p := p) (μ := μ.restrict Ω),
    hpvar.one_le] with x hx hpx
  rw [hx, Pi.zero_apply, norm_zero, Real.zero_rpow (zero_lt_one.trans_le hpx).ne', mul_zero]

/-- `varWeightedEnergyVal` vanishes at `0`. -/
@[simp]
theorem varWeightedEnergyVal_zero (a : E → ℝ) :
    varWeightedEnergyVal μ Ω p a (0 : VariableW1p p μ Ω) = 0 := by
  rw [varWeightedEnergyVal_def, VariableW1p.gradient_zero, VariableW1p.value_zero,
    integral_weighted_rpow_zero a, zero_add]
  simpa only [Real.norm_eq_abs] using integral_weighted_rpow_zero (F := ℝ) (fun _ ↦ 1)

/-- Monotonicity of `varWeightedEnergyVal` with respect to pointwise a.e. order on weights. -/
theorem varWeightedEnergyVal_mono_weight (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a b : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (hb_meas : AEStronglyMeasurable b (μ.restrict Ω))
    (hb_bd : ∀ᵐ x ∂μ.restrict Ω, b x ∈ Set.Icc α₀ M₀)
    (hab : ∀ᵐ x ∂μ.restrict Ω, a x ≤ b x) (u : VariableW1p p μ Ω) :
    varWeightedEnergyVal μ Ω p a u ≤ varWeightedEnergyVal μ Ω p b u :=
  add_le_add_left (integral_mono_ae
    (integrable_varWeightedEnergyVal_grad hp ha_meas ha_bd hα₀ u)
    (integrable_varWeightedEnergyVal_grad hp hb_meas hb_bd hα₀ u)
    ((hp.ae_nonneg.and hab).mono fun _ ⟨hpx, hle⟩ ↦ mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hle hpx) (Real.rpow_nonneg (norm_nonneg _) _))) _

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma integral_weighted_rpow_convex_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (w u v : VariableLp F p (μ.restrict Ω))
    (hw : (w : E → F) =ᵐ[μ.restrict Ω] fun x ↦ s • u x + t • v x) :
    ∫ x in Ω, (a x / p x) * ‖w x‖ ^ p x ∂μ ≤
      s * ∫ x in Ω, (a x / p x) * ‖u x‖ ^ p x ∂μ +
        t * ∫ x in Ω, (a x / p x) * ‖v x‖ ^ p x ∂μ := by
  have hu := (integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ u).const_mul s
  have hv := (integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ v).const_mul t
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hu hv]
  refine integral_mono_ae (integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ w) (hu.add hv) ?_
  filter_upwards [hw, hp.ae_one_le, ha_bd] with x hwx hpx hax
  have hnorm : ‖w x‖ ≤ s * ‖u x‖ + t * ‖v x‖ := hwx ▸ (norm_add_le _ _).trans
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
  have hr := (convexOn_rpow hpx).2 (mem_Ici.2 (norm_nonneg (u x)))
    (mem_Ici.2 (norm_nonneg (v x))) hs ht hst
  simp only [smul_eq_mul] at hr
  have hmul := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (norm_nonneg _) hnorm (zero_lt_one.trans_le hpx).le).trans hr)
    (div_nonneg (hα₀.trans hax.1) (zero_lt_one.trans_le hpx).le)
  linarith

/-- Convexity of `varWeightedEnergyVal` on `VariableW1p p μ Ω`. -/
theorem convexOn_varWeightedEnergyVal (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀) :
    ConvexOn ℝ Set.univ (varWeightedEnergyVal μ Ω p a) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
  have hg := integral_weighted_rpow_convex_le hp ha_meas ha_bd hα₀ hs ht hst
    (VariableW1p.gradient (s • u + t • v)) (VariableW1p.gradient u) (VariableW1p.gradient v)
    (by rw [VariableW1p.gradient_add, VariableW1p.gradient_smul, VariableW1p.gradient_smul]
        exact coeFn_smul_add_smul s t _ _)
  have hv := integral_weighted_rpow_convex_le (α₀ := 1) (M₀ := 1) hp aestronglyMeasurable_const
    (ae_one_mem_Icc _) zero_le_one hs ht hst
    (VariableW1p.value (s • u + t • v)) (VariableW1p.value u) (VariableW1p.value v)
    (by rw [VariableW1p.value_add, VariableW1p.value_smul, VariableW1p.value_smul]
        exact coeFn_smul_add_smul s t _ _)
  simp only [Real.norm_eq_abs, smul_eq_mul, varWeightedEnergyVal_def] at hv ⊢; linarith

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma mul_varLpModular_le_weighted_integral {F : Type*} [NormedAddCommGroup F]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (c : ℝ) (hc_le : ∀ᵐ x ∂μ.restrict Ω, c ≤ a x) (g : VariableLp F p (μ.restrict Ω)) :
    c * varLpModular p g (μ.restrict Ω) ≤ pMax * ∫ x in Ω, (a x / p x) * ‖g x‖ ^ p x ∂μ := by
  rw [varLpModular_def, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae (((memVarLp_iff_integrable_rpow hp).1 (VariableLp.memVarLp g)).2.const_mul
    _) ((integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ g).const_mul _) ?_
  filter_upwards [hp.ae_mem_Icc, ha_bd, hc_le] with x hpx hax hcx
  have h2x : a x ≤ pMax * (a x / p x) := by
    rw [← mul_div_assoc, le_div_iff₀ (hp.pMin_pos.trans_le hpx.1)]
    exact (mul_le_mul_of_nonneg_left hpx.2 (hα₀.trans hax.1)).trans_eq (mul_comm _ _)
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (hcx.trans h2x) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Modular sum bound in terms of `varWeightedEnergyVal`. -/
theorem varLpModular_add_le_varWeightedEnergyVal
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 < α₀)
    (u : VariableW1p p μ Ω) :
    min α₀ 1 * (varLpModular p (VariableW1p.gradient u) (μ.restrict Ω) +
        varLpModular p (VariableW1p.value u) (μ.restrict Ω)) ≤
      pMax * varWeightedEnergyVal μ Ω p a u := by
  have h1 := mul_varLpModular_le_weighted_integral hp ha_meas ha_bd hα₀.le (min α₀ 1)
    (ha_bd.mono fun _ hx ↦ (min_le_left _ _).trans hx.1) (VariableW1p.gradient u)
  have h2 := mul_varLpModular_le_weighted_integral (α₀ := 1) (M₀ := 1) hp
    aestronglyMeasurable_const (ae_one_mem_Icc _) zero_le_one
    (min α₀ 1) (Eventually.of_forall fun _ ↦ min_le_right α₀ 1) (VariableW1p.value u)
  simp only [Real.norm_eq_abs] at h2; rw [varWeightedEnergyVal_def]; linarith

private lemma half_norm_rpow_le_modular_add
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (u : VariableW1p p μ Ω)
    (hm : 1 ≤ max ‖VariableW1p.value u‖ ‖VariableW1p.gradient u‖) :
    (‖u‖ / 2) ^ pMin ≤
      varLpModular p (VariableW1p.gradient u) (μ.restrict Ω) +
        varLpModular p (VariableW1p.value u) (μ.restrict Ω) := by
  have heq := (half_norm_le_varW1pLuxemburgNorm_and_le_norm hp u).1
  rw [← VariableW1p.norm_eq_add u, varW1pLuxemburgNorm_eq_max hp u] at heq
  refine (Real.rpow_le_rpow (div_nonneg (norm_nonneg u) zero_le_two)
    (by linarith : ‖u‖ / 2 ≤ max ‖VariableW1p.value u‖ ‖VariableW1p.gradient u‖)
    hp.pMin_pos.le).trans ?_
  rcases le_total ‖VariableW1p.value u‖ ‖VariableW1p.gradient u‖ with h | h <;>
    [rw [max_eq_right h] at hm ⊢; rw [max_eq_left h] at hm ⊢] <;>
    linarith [(VariableLp.norm_rpow_le_modular_and_le_of_one_le hp hm).1,
      varLpModular_nonneg p (VariableW1p.value u) (μ.restrict Ω),
      varLpModular_nonneg p (VariableW1p.gradient u) (μ.restrict Ω)]

/-- Quantitative Luxemburg Sobolev norm bound from `varWeightedEnergyVal`. -/
theorem norm_variableW1p_bound_of_varWeightedEnergyVal
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 < α₀)
    (u : VariableW1p p μ Ω) :
    ‖u‖ ^ pMin ≤ 2 ^ pMin * (1 + (pMax / min α₀ 1) * varWeightedEnergyVal μ Ω p a u) := by
  have heq := (half_norm_le_varW1pLuxemburgNorm_and_le_norm hp u).1
  rw [← VariableW1p.norm_eq_add u, varW1pLuxemburgNorm_eq_max hp u] at heq
  set m := max ‖VariableW1p.value u‖ ‖VariableW1p.gradient u‖
  have hmin_pos : 0 < min α₀ 1 := lt_min hα₀ zero_lt_one
  have hmod_le : varLpModular p (VariableW1p.gradient u) (μ.restrict Ω) +
      varLpModular p (VariableW1p.value u) (μ.restrict Ω) ≤
      (pMax / min α₀ 1) * varWeightedEnergyVal μ Ω p a u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hmin_pos, mul_comm]
    exact varLpModular_add_le_varWeightedEnergyVal hp ha_meas ha_bd hα₀ u
  have hpow : (‖u‖ / 2) ^ pMin ≤ 1 + (pMax / min α₀ 1) * varWeightedEnergyVal μ Ω p a u := by
    rcases le_total m 1 with hm1 | hm1
    · have hnn := mul_nonneg (div_nonneg hp.pMax_pos.le hmin_pos.le)
        (varWeightedEnergyVal_nonneg hp (ha_bd.mono fun _ hx ↦ hα₀.le.trans hx.1) u)
      linarith [(Real.rpow_le_rpow (div_nonneg (norm_nonneg u) zero_le_two)
        (by linarith : ‖u‖ / 2 ≤ m) hp.pMin_pos.le).trans
        (Real.rpow_le_one (le_max_of_le_left (norm_nonneg _)) hm1 hp.pMin_pos.le)]
    · linarith [half_norm_rpow_le_modular_add hp u hm1]
  rw [Real.div_rpow (norm_nonneg u) zero_le_two] at hpow
  exact ((div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two pMin)).1 hpow).trans_eq (mul_comm _ _)

end BasicProperties

section HilbertSobolevBound

variable {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [IsBoundedVarExponent p (μ.restrict Ω)] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsFiniteMeasure (μ.restrict Ω)] {pMin pMax α₀ M₀ : ℝ}

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma norm_toL2L_sq_le_weighted_integral {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 < α₀)
    (g : VariableLp F p (μ.restrict Ω)) :
    ‖VariableLp.toL2L hp hp2 g‖ ^ 2 ≤
      μ.real Ω + (pMax / α₀) * ∫ x in Ω, (a x / p x) * ‖g x‖ ^ p x ∂μ := by
  have hmem : MemLp (g : E → F) 2 (μ.restrict Ω) := by
    simpa only [ENNReal.ofReal_ofNat] using
      VariableLp.memLp_of_le hp (by norm_num : (1 : ℝ) ≤ 2) hp2 g
  have hnorm_sq : ‖VariableLp.toL2L hp hp2 g‖ ^ 2 = ∫ x in Ω, ‖g x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((VariableLp.coeFn_toL2L hp hp2 g).mono fun _ hx ↦ by
      dsimp only; rw [hx, real_inner_self_eq_norm_sq])
  have hint_e := integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀.le g
  rw [hnorm_sq, show μ.real Ω = ∫ _ in Ω, (1 : ℝ) ∂μ by simp [integral_const],
    ← integral_const_mul, ← integral_add (integrable_const 1) (hint_e.const_mul (pMax / α₀))]
  refine integral_mono_ae hmem.norm.integrable_sq
    ((integrable_const 1).add (hint_e.const_mul (pMax / α₀))) ?_
  filter_upwards [hp.ae_mem_Icc, ha_bd] with x hpx hax
  have hr := Real.rpow_le_one_add_rpow (norm_nonneg (g x)) zero_le_two (hp2.trans hpx.1)
  rw [Real.rpow_two] at hr
  have h1 : (1 : ℝ) ≤ (pMax / α₀) * (a x / p x) := by
    rw [div_mul_div_comm, one_le_div (mul_pos hα₀ (hp.pMin_pos.trans_le hpx.1))]
    exact (mul_le_mul hax.1 hpx.2 (hp.pMin_pos.trans_le hpx.1).le
      (hα₀.le.trans hax.1)).trans_eq (mul_comm _ _)
  nlinarith [Real.rpow_nonneg (norm_nonneg (g x)) (p x)]

/-- Hilbert–Sobolev bound: `‖toW1pTwoL hp hp2 u‖ ^ 2 ≤ C * (μ.real Ω + varWeightedEnergyVal u)`.
-/
theorem norm_toW1pTwoL_sq_le_varWeightedEnergyVal
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ u : VariableW1p p μ Ω,
      ‖VariableW1p.toW1pTwoL hp hp2 u‖ ^ 2 ≤
        C * (μ.real Ω + varWeightedEnergyVal μ Ω p a u) := by
  refine ⟨max 2 (max pMax (pMax / α₀)), by positivity, fun u ↦ ?_⟩
  have hsq : ‖VariableW1p.toW1pTwoL hp hp2 u‖ ^ 2 =
      ‖VariableLp.toL2L hp hp2 (VariableW1p.value u)‖ ^ 2 +
        ‖VariableLp.toL2L hp hp2 (VariableW1p.gradient u)‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      VariableW1p.value_toW1pTwoL, VariableW1p.gradient_toW1pTwoL]
  have hval := norm_toL2L_sq_le_weighted_integral (α₀ := 1) (M₀ := 1) hp hp2
    aestronglyMeasurable_const (ae_one_mem_Icc _) zero_lt_one (VariableW1p.value u)
  simp only [div_one, Real.norm_eq_abs] at hval
  have hgrad :=
    norm_toL2L_sq_le_weighted_integral hp hp2 ha_meas ha_bd hα₀ (VariableW1p.gradient u)
  have hI1 : 0 ≤ ∫ x in Ω, (1 / p x) * |VariableW1p.value u x| ^ p x ∂μ :=
    integral_nonneg_of_ae (hp.ae_nonneg.mono fun _ hpx ↦
      mul_nonneg (div_nonneg zero_le_one hpx) (Real.rpow_nonneg (abs_nonneg _) _))
  have hI2 : 0 ≤ ∫ x in Ω, (a x / p x) * ‖VariableW1p.gradient u x‖ ^ p x ∂μ :=
    integral_nonneg_of_ae ((hp.ae_nonneg.and ha_bd).mono fun _ ⟨hpx, hax⟩ ↦
      mul_nonneg (div_nonneg (hα₀.le.trans hax.1) hpx) (Real.rpow_nonneg (norm_nonneg _) _))
  have hm1 := mul_le_mul_of_nonneg_right (le_max_left pMax (pMax / α₀)) hI1
  have hm2 := mul_le_mul_of_nonneg_right (le_max_right pMax (pMax / α₀)) hI2
  have hc1 := mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) (max pMax (pMax / α₀)))
    (measureReal_nonneg (μ := μ) (s := (Ω : Set E)))
  have hc2 := mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) (max pMax (pMax / α₀)))
    (add_nonneg hI2 hI1)
  rw [varWeightedEnergyVal_def]; linarith

end HilbertSobolevBound

end EnergyValue

section ExtendedEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} [hpvar : IsBoundedVarExponent p (μ.restrict Ω)]
  [IsFiniteMeasure (μ.restrict Ω)] {pMin pMax α₀ M₀ : ℝ}

/-- The extended-real variable-exponent energy potential on `Lp ℝ 2 (μ.restrict Ω)`. -/
def varWeightedEnergy (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    (a : E → ℝ) (v : Lp ℝ 2 (μ.restrict Ω)) : EReal :=
  @dite EReal (∃ u : VariableW1p p μ Ω, VariableW1p.toL2L hp hp2 u = v)
    (Classical.propDecidable _) (fun h ↦ (varWeightedEnergyVal μ Ω p a h.choose : EReal))
    (fun _ ↦ ⊤)

/-- Definitional unfolding of `MeasureTheory.varWeightedEnergy`. -/
theorem varWeightedEnergy_def (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    (a : E → ℝ) (v : Lp ℝ 2 (μ.restrict Ω)) :
    varWeightedEnergy hp hp2 a v =
      @dite EReal (∃ u : VariableW1p p μ Ω, VariableW1p.toL2L hp hp2 u = v)
        (Classical.propDecidable _) (fun h ↦ (varWeightedEnergyVal μ Ω p a h.choose : EReal))
        (fun _ ↦ ⊤) := by rfl

/-- Evaluation of `varWeightedEnergy` on elements of `VariableW1p p μ Ω`. -/
theorem varWeightedEnergy_toL2L (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp2 : 2 ≤ pMin) (a : E → ℝ) (u : VariableW1p p μ Ω) :
    varWeightedEnergy hp hp2 a (VariableW1p.toL2L hp hp2 u) =
      (varWeightedEnergyVal μ Ω p a u : EReal) := by
  rw [varWeightedEnergy_def]; split_ifs with h
  · rw [VariableW1p.toL2L_injective hp hp2 h.choose_spec]
  · exact absurd ⟨u, rfl⟩ h

/-- `varWeightedEnergy hp hp2 a v = ⊤` iff `v ∉ Set.range (VariableW1p.toL2L hp hp2)`. -/
theorem varWeightedEnergy_eq_top_iff (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp2 : 2 ≤ pMin) (a : E → ℝ) (v : Lp ℝ 2 (μ.restrict Ω)) :
    varWeightedEnergy hp hp2 a v = ⊤ ↔ v ∉ Set.range (VariableW1p.toL2L hp hp2) := by
  rw [varWeightedEnergy_def]; split_ifs with h
  · exact iff_of_false (EReal.coe_ne_top _) (not_not.2 h)
  · exact iff_of_true rfl h

/-- `varWeightedEnergy hp hp2 a v ≠ ⊤` iff `v ∈ Set.range (VariableW1p.toL2L hp hp2)`. -/
theorem varWeightedEnergy_ne_top_iff (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp2 : 2 ≤ pMin) (a : E → ℝ) (v : Lp ℝ 2 (μ.restrict Ω)) :
    varWeightedEnergy hp hp2 a v ≠ ⊤ ↔ v ∈ Set.range (VariableW1p.toL2L hp hp2) :=
  (varWeightedEnergy_eq_top_iff hp hp2 a v).not_left

/-- Effective domain of `varWeightedEnergy` is `Set.range (VariableW1p.toL2L hp hp2)`. -/
theorem effectiveDomain_varWeightedEnergy_eq_range_toL2L
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin) (a : E → ℝ) :
    {v : Lp ℝ 2 (μ.restrict Ω) | varWeightedEnergy hp hp2 a v ≠ ⊤} =
      Set.range (VariableW1p.toL2L hp hp2) :=
  Set.ext (varWeightedEnergy_ne_top_iff hp hp2 a)

/-- `varWeightedEnergy` never takes the value `⊥`. -/
theorem varWeightedEnergy_ne_bot (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp2 : 2 ≤ pMin) (a : E → ℝ) (v : Lp ℝ 2 (μ.restrict Ω)) :
    varWeightedEnergy hp hp2 a v ≠ ⊥ := by
  rw [varWeightedEnergy_def]; split_ifs <;> simp

/-- Nonnegativity of `varWeightedEnergy` when `a ≥ 0` a.e. on `Ω`. -/
theorem varWeightedEnergy_nonneg (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp2 : 2 ≤ pMin) {a : E → ℝ} (ha_nn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ a x)
    (v : Lp ℝ 2 (μ.restrict Ω)) :
    0 ≤ varWeightedEnergy hp hp2 a v := by
  rw [varWeightedEnergy_def]; split_ifs with h
  · exact EReal.coe_nonneg.2 (varWeightedEnergyVal_nonneg hp ha_nn h.choose)
  · exact le_top

/-- `varWeightedEnergy` vanishes at `0`. -/
@[simp]
theorem varWeightedEnergy_zero (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp2 : 2 ≤ pMin) (a : E → ℝ) :
    varWeightedEnergy hp hp2 a (0 : Lp ℝ 2 (μ.restrict Ω)) = 0 := by
  rw [← map_zero (VariableW1p.toL2L hp hp2), varWeightedEnergy_toL2L, varWeightedEnergyVal_zero,
    EReal.coe_zero]

/-- Convexity of the real epigraph of `varWeightedEnergy`. -/
theorem convex_epigraph_varWeightedEnergy
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀) :
    Convex ℝ {q : Lp ℝ 2 (μ.restrict Ω) × ℝ | varWeightedEnergy hp hp2 a q.1 ≤ q.2} := by
  rintro ⟨v₁, r₁⟩ hr₁ ⟨v₂, r₂⟩ hr₂ s t hs ht hst
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hr₁ hr₂ ⊢
  obtain ⟨u₁, rfl⟩ := (varWeightedEnergy_ne_top_iff hp hp2 a v₁).1 fun h ↦
    not_le_of_gt (EReal.coe_lt_top r₁) (h ▸ hr₁)
  obtain ⟨u₂, rfl⟩ := (varWeightedEnergy_ne_top_iff hp hp2 a v₂).1 fun h ↦
    not_le_of_gt (EReal.coe_lt_top r₂) (h ▸ hr₂)
  rw [varWeightedEnergy_toL2L, EReal.coe_le_coe_iff] at hr₁ hr₂
  rw [← map_smul, ← map_smul, ← map_add, varWeightedEnergy_toL2L, EReal.coe_le_coe_iff]
  have hc := (convexOn_varWeightedEnergyVal hp ha_meas ha_bd hα₀).2
    (mem_univ u₁) (mem_univ u₂) hs ht hst
  simp only [smul_eq_mul] at hc; exact hc.trans (by nlinarith)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  hpvar [IsFiniteMeasure (μ.restrict Ω)] in
private lemma eVarLpModular_le_const_mul_weighted {F : Type*} [NormedAddCommGroup F]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) {w : E → F} {a : E → ℝ}
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 < α₀) :
    ∀ᵐ x ∂μ.restrict Ω, ‖w x‖ₑ ^ p x ≤
      ENNReal.ofReal (pMax / α₀) * ENNReal.ofReal ((a x / p x) * ‖w x‖ ^ p x) := by
  filter_upwards [hp.ae_mem_Icc, ha_bd] with x hpx hax
  have hpx_pos : 0 < p x := hp.pMin_pos.trans_le hpx.1
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpx_pos.le,
    ← ENNReal.ofReal_mul (div_nonneg hp.pMax_pos.le hα₀.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ (pMax / α₀) * (a x / p x) := by
    rw [div_mul_div_comm, one_le_div (mul_pos hα₀ hpx_pos)]
    exact (mul_le_mul hax.1 hpx.2 hpx_pos.le (hα₀.le.trans hax.1)).trans_eq (mul_comm _ _)
  nlinarith [Real.rpow_nonneg (norm_nonneg (w x)) (p x)]

omit [FiniteDimensional ℝ E] [IsFiniteMeasure (μ.restrict Ω)] in
private lemma ofReal_varWeightedEnergyVal_eq
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀) (u : VariableW1p p μ Ω) :
    ENNReal.ofReal (varWeightedEnergyVal μ Ω p a u) =
      ∫⁻ x, ENNReal.ofReal ((a x / p x) * ‖VariableW1p.gradient u x‖ ^ p x) ∂(μ.restrict Ω) +
        ∫⁻ x, ENNReal.ofReal ((1 / p x) * |VariableW1p.value u x| ^ p x) ∂(μ.restrict Ω) := by
  have hg_nn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ (a x / p x) * ‖VariableW1p.gradient u x‖ ^ p x :=
    (hp.ae_nonneg.and ha_bd).mono fun _ ⟨hpx, hax⟩ ↦
      mul_nonneg (div_nonneg (hα₀.trans hax.1) hpx) (Real.rpow_nonneg (norm_nonneg _) _)
  have hv_nn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ (1 / p x) * |VariableW1p.value u x| ^ p x :=
    hp.ae_nonneg.mono fun _ hpx ↦
      mul_nonneg (div_nonneg zero_le_one hpx) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [varWeightedEnergyVal_def,
    ENNReal.ofReal_add (integral_nonneg_of_ae hg_nn) (integral_nonneg_of_ae hv_nn),
    ofReal_integral_eq_lintegral_ofReal
      (integrable_varWeightedEnergyVal_grad hp ha_meas ha_bd hα₀ u) hg_nn,
    ofReal_integral_eq_lintegral_ofReal (integrable_varWeightedEnergyVal_val hp u) hv_nn]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  hpvar [IsFiniteMeasure (μ.restrict Ω)] in
private lemma memVarLp_of_eVarLpModular_le {F : Type*} [NormedAddCommGroup F]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) {f : E → F}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) {C c : ℝ} {G : E → ℝ≥0∞}
    (hbd : ∀ᵐ x ∂μ.restrict Ω, ‖f x‖ₑ ^ p x ≤ ENNReal.ofReal C * G x)
    (hint : ∫⁻ x, G x ∂(μ.restrict Ω) ≤ ENNReal.ofReal c) : MemVarLp p f (μ.restrict Ω) := by
  refine (memVarLp_iff_eVarLpModular_lt_top hp).2 ⟨hf, ?_⟩
  rw [eVarLpModular_def]; refine (lintegral_mono_ae hbd).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hint.trans_lt ENNReal.ofReal_lt_top)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma ae_tendsto_of_toL2L_ae_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {g : ℕ → VariableLp F p (μ.restrict Ω)} {l : E → F}
    (hlim : ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun j ↦ (VariableLp.toL2L hp hp2 (g j)) x) atTop (𝓝 (l x))) :
    ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun j ↦ g j x) atTop (𝓝 (l x)) :=
  ((ae_all_iff.2 fun j ↦ VariableLp.coeFn_toL2L hp hp2 (g j)).and hlim).mono fun _ ⟨h1, h2⟩ ↦
    h2.congr h1

/-- **Lower semicontinuity of `varWeightedEnergy` on `Lp ℝ 2 (μ.restrict Ω)`**. -/
theorem lowerSemicontinuous_varWeightedEnergy
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 < α₀) :
    LowerSemicontinuous (varWeightedEnergy hp hp2 a) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  refine IsSeqClosed.isClosed fun vSeq v hvSeq hvlim ↦ ?_
  by_cases hy_bot : y = ⊥
  · subst hy_bot; exact False.elim (not_lt_of_ge ((varWeightedEnergy_nonneg hp hp2
      (ha_bd.mono fun _ hx ↦ hα₀.le.trans hx.1) (vSeq 0)).trans (hvSeq 0))
      (by decide : (⊥ : EReal) < 0))
  by_cases hy_top : y = ⊤
  · subst hy_top; simp
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, y = (c : EReal) := ⟨y.toReal, (EReal.coe_toReal hy_top hy_bot).symm⟩
  have hc_nn : 0 ≤ c := EReal.coe_le_coe_iff.1 ((varWeightedEnergy_nonneg hp hp2
    (ha_bd.mono fun _ hx ↦ hα₀.le.trans hx.1) (vSeq 0)).trans (hvSeq 0))
  have hfin : ∀ n, ∃ u : VariableW1p p μ Ω, VariableW1p.toL2L hp hp2 u = vSeq n ∧
      varWeightedEnergyVal μ Ω p a u ≤ c := fun n ↦ by
    obtain ⟨u, hu⟩ := (varWeightedEnergy_ne_top_iff hp hp2 a (vSeq n)).1 fun h ↦
      EReal.coe_ne_top c (top_unique (h ▸ hvSeq n))
    exact ⟨u, hu, by
      have hle : varWeightedEnergy hp hp2 a (vSeq n) ≤ (c : EReal) := hvSeq n
      rwa [← hu, varWeightedEnergy_toL2L, EReal.coe_le_coe_iff] at hle⟩
  choose uSeq hu_eq hu_energy using hfin
  let wSeq : ℕ → TauCeti.W1p μ Ω 2 := fun n ↦ VariableW1p.toW1pTwoL hp hp2 (uSeq n)
  obtain ⟨C, hC_pos, hC_bd⟩ := norm_toW1pTwoL_sq_le_varWeightedEnergyVal hp hp2 ha_meas ha_bd hα₀
  have hw_bd : Bornology.IsBounded (Set.range wSeq) := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨Real.sqrt (C * (μ.real Ω + c)), ?_⟩
    rintro _ ⟨n, rfl⟩; rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt ((hC_bd (uSeq n)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hu_energy n]) hC_pos.le))
  obtain ⟨w, φ, hφ_mono, hw_weak⟩ := TauCeti.W1p.exists_subseq_tendsto_toWeakSpace
    (mu := μ) (Omega := Ω) (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hw_bd
  have hw_val_eq : TauCeti.W1p.value w = v := by
    have hval_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (μ.restrict Ω)) (vSeq (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (μ.restrict Ω)) (TauCeti.W1p.valueL w))) := by
      have ht := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto).2 fun f ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak)
          (f.comp TauCeti.W1p.valueL)
      exact ht.congr fun k ↦ congrArg (toWeakSpace ℝ (Lp ℝ 2 (μ.restrict Ω))) (by
        dsimp only [wSeq]
        rw [ContinuousLinearMap.coe_coe, TauCeti.W1p.valueL_apply, VariableW1p.value_toW1pTwoL,
          ← VariableW1p.toL2L_apply hp hp2, hu_eq])
    have hv_eq := (toWeakSpace ℝ _).injective (tendsto_nhds_unique hval_weak
      (((toWeakSpaceCLM ℝ (Lp ℝ 2 (μ.restrict Ω))).continuous.tendsto v).comp
        (hvlim.comp hφ_mono.tendsto_atTop)))
    rwa [TauCeti.W1p.valueL_apply] at hv_eq
  obtain ⟨s, wt, hwt_nn, hwt_sum, hmazur⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hw_weak
  let uTilde : ℕ → VariableW1p p μ Ω := fun m ↦ ∑ i ∈ s m, wt m i • uSeq (φ (m + i))
  have hmazur_eq : ∀ m, VariableW1p.toW1pTwoL hp hp2 (uTilde m) =
      ∑ i ∈ s m, wt m i • wSeq (φ (m + i)) := fun m ↦ by
    simp only [uTilde, wSeq, map_sum, map_smul]
  have hval_tend : Tendsto (fun m ↦ TauCeti.W1p.value (VariableW1p.toW1pTwoL hp hp2 (uTilde m)))
      atTop (𝓝 (TauCeti.W1p.value w)) := by
    have ht := (TauCeti.W1p.valueL.continuous.tendsto w).comp hmazur
    simp only [Function.comp_def, TauCeti.W1p.valueL_apply] at ht
    exact ht.congr fun m ↦ congrArg TauCeti.W1p.value (hmazur_eq m).symm
  have hgrad_tend : Tendsto
      (fun m ↦ TauCeti.W1p.gradient (VariableW1p.toW1pTwoL hp hp2 (uTilde m)))
      atTop (𝓝 (TauCeti.W1p.gradient w)) := by
    have ht := (TauCeti.W1p.gradientL.continuous.tendsto w).comp hmazur
    simp only [Function.comp_def, TauCeti.W1p.gradientL_apply] at ht
    exact ht.congr fun m ↦ congrArg TauCeti.W1p.gradient (hmazur_eq m).symm
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
  obtain ⟨ψ₂, hψ₂_mono, hψ₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      (hgrad_tend.comp hψ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let σ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hval_ae_seq := ae_tendsto_of_toL2L_ae_tendsto hp hp2
    (g := fun j ↦ VariableW1p.value (uTilde (σ j)))
    (hψ₁_ae.mono fun _ hx ↦ (hx.comp hψ₂_mono.tendsto_atTop).congr fun j ↦ by
      simp only [Function.comp_def, σ, VariableW1p.value_toW1pTwoL])
  have hgrad_ae_seq := ae_tendsto_of_toL2L_ae_tendsto hp hp2
    (g := fun j ↦ VariableW1p.gradient (uTilde (σ j)))
    (hψ₂_ae.mono fun _ hx ↦ hx.congr fun j ↦ by
      simp only [Function.comp_def, σ, VariableW1p.gradient_toW1pTwoL])
  have huTilde_energy : ∀ m, varWeightedEnergyVal μ Ω p a (uTilde m) ≤ c := fun m ↦
    ((convexOn_varWeightedEnergyVal hp ha_meas ha_bd hα₀.le).map_sum_le
      (t := s m) (w := wt m) (p := fun i ↦ uSeq (φ (m + i))) (hwt_nn m) (hwt_sum m)
      (fun _ _ ↦ mem_univ _)).trans <|
      (Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hu_energy (φ (m + i))) (hwt_nn m i hi)).trans_eq
        (by rw [← Finset.sum_mul, hwt_sum m, one_mul])
  let Fg : (E → E) → E → ℝ≥0∞ := fun g x ↦ ENNReal.ofReal ((a x / p x) * ‖g x‖ ^ p x)
  let Fv : (E → ℝ) → E → ℝ≥0∞ := fun f x ↦ ENNReal.ofReal ((1 / p x) * |f x| ^ p x)
  have hlim_ae : ∀ᵐ x ∂μ.restrict Ω,
      Fg (TauCeti.W1p.gradient w) x + Fv (TauCeti.W1p.value w) x =
        liminf (fun j ↦ Fg (VariableW1p.gradient (uTilde (σ j))) x +
          Fv (VariableW1p.value (uTilde (σ j))) x) atTop := by
    filter_upwards [hgrad_ae_seq, hval_ae_seq, hp.ae_pos] with x hxg hxv hpx
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds
      (x := a x / p x)).mul (hxg.norm.rpow tendsto_const_nhds (Or.inr hpx)))).add
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds
        (x := 1 / p x)).mul (((continuous_abs.tendsto _).comp hxv).rpow tendsto_const_nhds
        (Or.inr hpx))))).liminf_eq.symm
  have hFg_meas : AEMeasurable (Fg (TauCeti.W1p.gradient w)) (μ.restrict Ω) :=
    ((ha_meas.aemeasurable.div hp.aemeasurable).mul
      ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)).norm.aemeasurable.pow
        hp.aemeasurable)).ennreal_ofReal
  have hsplit_le : ∫⁻ x, Fg (TauCeti.W1p.gradient w) x ∂(μ.restrict Ω) +
      ∫⁻ x, Fv (TauCeti.W1p.value w) x ∂(μ.restrict Ω) ≤ ENNReal.ofReal c := by
    rw [← lintegral_add_left' hFg_meas, lintegral_congr_ae hlim_ae]
    refine (lintegral_liminf_le' fun j ↦
      (integrable_varWeightedEnergyVal_grad hp ha_meas ha_bd hα₀.le
        (uTilde (σ j))).aemeasurable.ennreal_ofReal.add
        (integrable_varWeightedEnergyVal_val hp (uTilde (σ j))).aemeasurable.ennreal_ofReal).trans
      (liminf_le_of_frequently_le (Frequently.of_forall fun j ↦ ?_))
    simp only [Pi.add_apply]
    rw [lintegral_add_left' (integrable_varWeightedEnergyVal_grad hp ha_meas ha_bd hα₀.le
      (uTilde (σ j))).aemeasurable.ennreal_ofReal,
      ← ofReal_varWeightedEnergyVal_eq hp ha_meas ha_bd hα₀.le (uTilde (σ j))]
    exact ENNReal.ofReal_le_ofReal (huTilde_energy (σ j))
  have hw_grad_mem := memVarLp_of_eVarLpModular_le hp (Lp.aestronglyMeasurable _)
    (eVarLpModular_le_const_mul_weighted (w := (TauCeti.W1p.gradient w : E → E)) hp ha_bd hα₀)
    ((le_add_right le_rfl).trans hsplit_le)
  have hbd_v := eVarLpModular_le_const_mul_weighted (α₀ := 1) (M₀ := 1)
    (w := (TauCeti.W1p.value w : E → ℝ)) hp (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩)
    zero_lt_one
  simp only [div_one, Real.norm_eq_abs] at hbd_v
  have hw_val_mem := memVarLp_of_eVarLpModular_le hp (Lp.aestronglyMeasurable _)
    hbd_v ((le_add_left le_rfl).trans hsplit_le)
  let u : VariableW1p p μ Ω := VariableW1p.mk (hw_val_mem.toVariableLp _)
    (hw_grad_mem.toVariableLp _) <| ((TauCeti.W1p.hasWeakFDerivOn w).congr_ae
      (VariableLp.coeFn_toVariableLp hw_val_mem).symm).congr_ae_deriv
      ((VariableLp.coeFn_toVariableLp hw_grad_mem).symm.mono fun _ hx ↦ congrArg (innerSL ℝ) hx)
  have hu_l2 : VariableW1p.toL2L hp hp2 u = v := Lp.ext <| by
    rw [← hw_val_eq]
    filter_upwards [VariableW1p.coeFn_toL2L hp hp2 u,
      VariableLp.coeFn_toVariableLp hw_val_mem] with x h1 h2
    dsimp only [u] at h1; rw [VariableW1p.value_mk] at h1; exact h1.trans h2
  have hu_energy_le : varWeightedEnergyVal μ Ω p a u ≤ c :=
      (ENNReal.ofReal_le_ofReal_iff hc_nn).1 <| by
    rw [ofReal_varWeightedEnergyVal_eq hp ha_meas ha_bd hα₀.le u]
    have hgm : (VariableW1p.gradient u : E → E) =ᵐ[μ.restrict Ω]
        (TauCeti.W1p.gradient w : E → E) := by
      dsimp only [u]; rw [VariableW1p.gradient_mk]; exact VariableLp.coeFn_toVariableLp _
    have hvm : (VariableW1p.value u : E → ℝ) =ᵐ[μ.restrict Ω]
        (TauCeti.W1p.value w : E → ℝ) := by
      dsimp only [u]; rw [VariableW1p.value_mk]; exact VariableLp.coeFn_toVariableLp _
    rw [lintegral_congr_ae (hgm.mono fun x hx ↦
        congrArg (fun z ↦ ENNReal.ofReal ((a x / p x) * ‖z‖ ^ p x)) hx),
      lintegral_congr_ae (hvm.mono fun x hx ↦
        congrArg (fun z ↦ ENNReal.ofReal ((1 / p x) * |z| ^ p x)) hx)]
    exact hsplit_le
  change varWeightedEnergy hp hp2 a v ≤ (c : EReal)
  rw [← hu_l2, varWeightedEnergy_toL2L, EReal.coe_le_coe_iff]; exact hu_energy_le

/-- Weak sequential closedness of sublevel sets of `varWeightedEnergy`. -/
theorem isClosed_weak_sublevel_varWeightedEnergy
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 < α₀) (M : ℝ) :
    IsClosed {v : WeakSpace ℝ (Lp ℝ 2 (μ.restrict Ω)) |
      varWeightedEnergy hp hp2 a
        ((toWeakSpace ℝ (Lp ℝ 2 (μ.restrict Ω))).symm v) ≤ (M : EReal)} := by
  let S : Set (Lp ℝ 2 (μ.restrict Ω)) := {v | varWeightedEnergy hp hp2 a v ≤ (M : EReal)}
  have hS_closed : IsClosed S :=
    (lowerSemicontinuous_varWeightedEnergy hp hp2 ha_meas ha_bd hα₀).isClosed_preimage (M : EReal)
  have hS_conv : Convex ℝ S := fun v₁ hv₁ v₂ hv₂ s t hs ht hst ↦ by
    have hpt := (convex_epigraph_varWeightedEnergy hp hp2 ha_meas ha_bd hα₀.le)
      (show (v₁, M) ∈ _ from hv₁) (show (v₂, M) ∈ _ from hv₂) hs ht hst
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hpt
    exact hpt.trans_eq (by rw [← add_mul, hst, one_mul])
  have himg : {v : WeakSpace ℝ (Lp ℝ 2 (μ.restrict Ω)) |
      varWeightedEnergy hp hp2 a
        ((toWeakSpace ℝ (Lp ℝ 2 (μ.restrict Ω))).symm v) ≤ (M : EReal)} =
      toWeakSpace ℝ (Lp ℝ 2 (μ.restrict Ω)) '' S := by
    ext v; exact ⟨fun hv ↦ ⟨_, hv, (toWeakSpace ℝ _).apply_symm_apply v⟩,
      fun ⟨w, hw, hwv⟩ ↦ by simpa only [S, mem_ofPred_eq, ← hwv, LinearEquiv.symm_apply_apply]⟩
  rw [himg, ← hS_closed.closure_eq, hS_conv.toWeakSpace_closure (𝕜 := ℝ)]; exact isClosed_closure

end ExtendedEnergy

section CompactSublevel

variable {m : ℕ} {p : EuclideanSpace ℝ (Fin m) → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
  [IsBoundedVarExponent p (volume.restrict Ω)] {pMin pMax α₀ M₀ : ℝ}

/-- Bounded sublevel sets of `varWeightedEnergy` are compact in `L²(Ω)` on bounded Lipschitz
domains via Rellich–Kondrachov compactness. -/
theorem isCompact_inter_closedBall_sublevel_varWeightedEnergy
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp : IsBoundedExponent p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) pMin pMax)
    (hp2 : 2 ≤ pMin) {a : EuclideanSpace ℝ (Fin m) → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (ha_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))), a x ∈ Set.Icc α₀ M₀)
    (hα₀ : 0 < α₀) (M R : ℝ) :
    IsCompact {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) |
      varWeightedEnergy hp hp2 a w ≤ (M : EReal) ∧ ‖w‖ ≤ R} := by
  let S := {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) |
    varWeightedEnergy hp hp2 a w ≤ (M : EReal) ∧ ‖w‖ ≤ R}
  have hS_closed : IsClosed S := by
    rw [show S = (varWeightedEnergy hp hp2 a ⁻¹' Set.Iic (M : EReal)) ∩ Metric.closedBall 0 R by
      ext w; simp only [S, mem_inter_iff, mem_preimage, mem_Iic, Metric.mem_closedBall,
        dist_zero_right, mem_ofPred_eq]]
    exact ((lowerSemicontinuous_varWeightedEnergy hp hp2 ha_meas ha_bd hα₀).isClosed_preimage
      (M : EReal)).inter Metric.isClosed_closedBall
  obtain ⟨C, hC_pos, hC_bd⟩ := norm_toW1pTwoL_sq_le_varWeightedEnergyVal hp hp2 ha_meas ha_bd hα₀
  let R' := Real.sqrt (C * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin m))) + max M 0))
  have hsub : S ⊆
      closure (TauCeti.W1p.valueL '' Metric.closedBall (0 : TauCeti.W1p volume Ω 2) R') := by
    intro w ⟨hw_le, _⟩
    obtain ⟨u, rfl⟩ := (varWeightedEnergy_ne_top_iff hp hp2 a w).1 fun h ↦
      not_le_of_gt (EReal.coe_lt_top M) (h ▸ hw_le)
    rw [varWeightedEnergy_toL2L, EReal.coe_le_coe_iff] at hw_le
    refine subset_closure ⟨VariableW1p.toW1pTwoL hp hp2 u, ?_,
      (DFunLike.congr_fun (VariableW1p.toL2L_def hp hp2) u).symm⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt ((hC_bd u).trans
      (mul_le_mul_of_nonneg_left (by linarith [hw_le, le_max_left M 0]) hC_pos.le))
  exact ((PaperLib.Analysis.Sobolev.isCompactOperator_valueL_of_isBoundedLipschitzDomain
    (q := 2) hΩ).isCompact_closure_image_closedBall R').of_isClosed_subset hS_closed hsub

/-- Time-dependent weighted variable-exponent potentials satisfy
`GradientFlow.HasCompactSublevelOnBounded` on any bounded Lipschitz domain. -/
theorem hasCompactSublevelOnBounded_varWeightedEnergy
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp : IsBoundedExponent p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) pMin pMax)
    (hp2 : 2 ≤ pMin) (T : ℝ) (Z : Set ℝ) (a : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (ha_meas : ∀ t ∈ Set.Icc 0 T \ Z,
      AEStronglyMeasurable (a t) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (ha_bd : ∀ t ∈ Set.Icc 0 T \ Z,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))), a t x ∈ Set.Icc α₀ M₀)
    (hα₀ : 0 < α₀) :
    GradientFlow.HasCompactSublevelOnBounded T Z (fun t ↦ varWeightedEnergy hp hp2 (a t)) :=
  fun t ht M R ↦ isCompact_inter_closedBall_sublevel_varWeightedEnergy hΩ hp hp2
    (ha_meas t ht) (ha_bd t ht) hα₀ M R

end CompactSublevel

end MeasureTheory
