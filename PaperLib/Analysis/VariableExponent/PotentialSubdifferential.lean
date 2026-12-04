module

public import PaperLib.Analysis.VariableExponent.Potential
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Subdifferentials and Nonautonomous Potential Families for Variable-Exponent Energies

Subdifferential characterization and nonautonomous Yotsutani potential-family structure for the
weighted variable-exponent Dirichlet–absorption energy `MeasureTheory.varWeightedEnergy` on
$L^2(\Omega)$ (proved under standard Lean axioms):
* Continuous dual weak $p(\cdot)$-Laplacian + absorption operator
  (`MeasureTheory.varWeightedGradDual`): evaluation formula, convex subgradient inequality,
  monotonicity, coercivity (`MeasureTheory.varWeightedGradDual_coercive`), and hemicontinuity
  (`MeasureTheory.varWeightedGradDual_hemicontinuous`).
* $L^2(\Omega)$-subdifferential identification
  (`MeasureTheory.mem_subdifferential_varWeightedEnergy_iff`), single-valuedness
  (`MeasureTheory.subsingleton_subdifferential_varWeightedEnergy`), and zero subgradient at the
  origin (`MeasureTheory.zero_mem_subdifferential_varWeightedEnergy_zero`).
* Nonautonomous Yotsutani potential families (`MeasureTheory.varWeightedPotentialFamily`,
  `MeasureTheory.isYotsutaniPotentialFamily_varWeightedPotentialFamily`,
  `MeasureTheory.hasCompactSublevelOnBounded_varWeightedPotentialFamily`) and concrete witnesses
  on $(0, 1) \subseteq \mathbb{R}$, smooth test functions (`-\Delta \varphi + \varphi`), and
  the two-dimensional unit ball.
-/

public noncomputable section

open Filter Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace MeasureTheory

private lemma ae_one_mem_Icc {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    ∀ᵐ _ ∂ν, (1 : ℝ) ∈ Set.Icc (1 : ℝ) 1 :=
  Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩

private lemma rpow_sub_two_mul_self {r q : ℝ} (hr : 0 < r) : r ^ (q - 2) * r = r ^ (q - 1) := by
  conv_lhs => rhs; rw [← Real.rpow_one r]
  rw [← Real.rpow_add hr]; ring_nf

private lemma rpow_sub_two_mul_sq {r q : ℝ} (hr : 0 < r) : r ^ (q - 2) * r ^ 2 = r ^ q := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; ring_nf

section GradDualAndSubdifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [hpvar : IsBoundedVarExponent p (μ.restrict Ω)] {pMin pMax α₀ M₀ : ℝ}

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma coeFn_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g₁ g₂ : VariableLp F p (μ.restrict Ω)) (t : ℝ) :
    ((g₁ + t • g₂ : VariableLp F p (μ.restrict Ω)) : E → F) =ᵐ[μ.restrict Ω]
      fun x ↦ g₁ x + t • g₂ x := by
  filter_upwards [VariableLp.coeFn_add g₁ (t • g₂), VariableLp.coeFn_smul t g₂] with _ h1 h2
  simpa only [Pi.add_apply, Pi.smul_apply, h2] using h1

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

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] hpvar in
private lemma conjugate_ae_eq_one (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp1 : 1 < pMin) : ∀ᵐ x ∂μ.restrict Ω, 1 / p x + 1 / (p x / (p x - 1)) = 1 :=
  hp.ae_pMin_le.mono fun _ hpx ↦ by have h1 : 1 < p _ := hp1.trans_le hpx; field_simp; ring

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma memVarLp_dualWeighted {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (g : VariableLp F p (μ.restrict Ω)) :
    MemVarLp (fun x ↦ p x / (p x - 1))
      (fun x ↦ (a x * ‖g x‖ ^ (p x - 2)) • g x) (μ.restrict Ω) := by
  have hpc := hp.conjugate hp1 (conjugate_ae_eq_one hp hp1)
  have hsm : AEStronglyMeasurable (fun x ↦ (a x * ‖g x‖ ^ (p x - 2)) • g x) (μ.restrict Ω) :=
    ((ha_meas.aemeasurable.mul ((VariableLp.aestronglyMeasurable g).norm.aemeasurable.pow
      (hp.aemeasurable.sub aemeasurable_const))).aestronglyMeasurable).smul
      (VariableLp.aestronglyMeasurable g)
  refine (memVarLp_iff_integrable_rpow hpc).2 ⟨hsm, (((memVarLp_iff_integrable_rpow hp).1
    (VariableLp.memVarLp g)).2.const_mul ((max M₀ 1) ^ (pMin / (pMin - 1)))).mono'
    (hsm.norm.aemeasurable.pow hpc.aemeasurable).aestronglyMeasurable ?_⟩
  filter_upwards [hp.ae_mem_Icc, hpc.ae_mem_Icc, ha_bd] with x hpx hp'x hax
  have h1p : 1 < p x := hp1.trans_le hpx.1
  have hp'pos : 0 < p x / (p x - 1) := hpc.pMin_pos.trans_le hp'x.1
  have ha_nn : 0 ≤ a x := hα₀.trans hax.1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_smul,
    Real.norm_of_nonneg (mul_nonneg ha_nn (Real.rpow_nonneg (norm_nonneg _) _))]
  by_cases hg0 : ‖g x‖ = 0
  · simp [hg0, Real.zero_rpow hp'pos.ne', Real.zero_rpow (zero_lt_one.trans h1p).ne']
  have hg_pos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
  rw [mul_assoc, rpow_sub_two_mul_self hg_pos, Real.mul_rpow ha_nn (Real.rpow_nonneg hg_pos.le _),
    ← Real.rpow_mul hg_pos.le,
    show (p x - 1) * (p x / (p x - 1)) = p x by field_simp [(sub_pos.2 h1p).ne']]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow ha_nn (hax.2.trans (le_max_left M₀ 1))
    hp'pos.le).trans (Real.rpow_le_rpow_of_exponent_le (le_max_right M₀ 1) hp'x.2))
    (Real.rpow_nonneg hg_pos.le _)

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma integrable_dualWeighted_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (g w : VariableLp F p (μ.restrict Ω)) :
    Integrable (fun x ↦ a x * ‖g x‖ ^ (p x - 2) * ⟪g x, w x⟫_ℝ) (μ.restrict Ω) := by
  have : IsBoundedVarExponent (fun x ↦ p x / (p x - 1)) (μ.restrict Ω) :=
    (hp.conjugate hp1 (conjugate_ae_eq_one hp hp1)).isBoundedVarExponent
  have hg_mem := memVarLp_dualWeighted hp hp1 ha_meas ha_bd hα₀ g
  exact (VariableLp.integrable_inner hp hp1 (conjugate_ae_eq_one hp hp1) w
    (hg_mem.toVariableLp _)).congr ((VariableLp.coeFn_toVariableLp hg_mem).mono fun _ hx ↦ by
      dsimp only; rw [hx, real_inner_smul_right, real_inner_comm, mul_assoc])

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private def dualWeightedCLM {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (g : VariableLp F p (μ.restrict Ω)) : StrongDual ℝ (VariableLp F p (μ.restrict Ω)) :=
  let _ : IsBoundedVarExponent (fun x ↦ p x / (p x - 1)) (μ.restrict Ω) :=
    (hp.conjugate hp1 (conjugate_ae_eq_one hp hp1)).isBoundedVarExponent
  let hg_mem := memVarLp_dualWeighted hp hp1 ha_meas ha_bd hα₀ g
  let G := hg_mem.toVariableLp _
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ x in Ω, a x * ‖g x‖ ^ (p x - 2) * ⟪g x, w x⟫_ℝ ∂μ
      map_add' := fun w₁ w₂ ↦ by
        rw [← integral_add (integrable_dualWeighted_inner hp hp1 ha_meas ha_bd hα₀ g w₁)
          (integrable_dualWeighted_inner hp hp1 ha_meas ha_bd hα₀ g w₂)]
        exact integral_congr_ae ((VariableLp.coeFn_add w₁ w₂).mono fun _ hx ↦ by
          dsimp only; simp only [Pi.add_apply] at hx; rw [hx, inner_add_right, mul_add])
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]; rw [← integral_const_mul]
        exact integral_congr_ae ((VariableLp.coeFn_smul c w).mono fun _ hx ↦ by
          dsimp only; simp only [Pi.smul_apply] at hx; rw [hx, real_inner_smul_right]; ring) }
    ((1 + 1 / pMin - 1 / pMax) * ‖G‖) fun w ↦ by
      have heq : ∫ x in Ω, ‖a x * ‖g x‖ ^ (p x - 2) * ⟪g x, w x⟫_ℝ‖ ∂μ =
          ∫ x in Ω, |⟪w x, G x⟫_ℝ| ∂μ := integral_congr_ae
        ((VariableLp.coeFn_toVariableLp hg_mem).mono fun _ hx ↦ by
          dsimp only; rw [Real.norm_eq_abs, hx, real_inner_smul_right, real_inner_comm, mul_assoc])
      have hle := VariableLp.integral_abs_inner_le hp hp1 (conjugate_ae_eq_one hp hp1) w G
      exact (norm_integral_le_integral_norm _).trans (heq.trans_le (by linarith))

/-- The continuous dual weak $p(\cdot)$-Laplacian + absorption operator on `VariableW1p p μ Ω`. -/
def varWeightedGradDual (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp1 : 1 < pMin) {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (u : VariableW1p p μ Ω) : StrongDual ℝ (VariableW1p p μ Ω) :=
  (dualWeightedCLM hp hp1 ha_meas ha_bd hα₀ (VariableW1p.gradient u)).comp
      VariableW1p.gradientL +
    (dualWeightedCLM (α₀ := 1) (M₀ := 1) hp hp1 aestronglyMeasurable_const
      (ae_one_mem_Icc _) zero_le_one (VariableW1p.value u)).comp VariableW1p.valueL

/-- Evaluation formula for `MeasureTheory.varWeightedGradDual`. -/
@[simp]
theorem varWeightedGradDual_apply (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp1 : 1 < pMin) {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (u w : VariableW1p p μ Ω) :
    varWeightedGradDual hp hp1 ha_meas ha_bd hα₀ u w =
      ∫ x in Ω, a x * ‖VariableW1p.gradient u x‖ ^ (p x - 2) *
        ⟪VariableW1p.gradient u x, VariableW1p.gradient w x⟫_ℝ ∂μ +
      ∫ x in Ω, |VariableW1p.value u x| ^ (p x - 2) *
        (VariableW1p.value u x * VariableW1p.value w x) ∂μ := by
  simp only [varWeightedGradDual, add_apply, ContinuousLinearMap.comp_apply,
    VariableW1p.gradientL_apply, VariableW1p.valueL_apply, dualWeightedCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs,
    RCLike.inner_apply, conj_trivial]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [μ.IsAddHaarMeasure] hpvar in
private lemma inner_rpow_young_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {q : ℝ} (hq : 1 < q) (y z : F) :
    ‖y‖ ^ q / q + ‖y‖ ^ (q - 2) * ⟪y, z - y⟫_ℝ ≤ ‖z‖ ^ q / q := by
  by_cases hy : y = 0
  · subst hy; simp only [norm_zero, Real.zero_rpow (zero_lt_one.trans hq).ne', zero_div,
      inner_zero_left, mul_zero, add_zero]; positivity
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hyoung := Real.mul_le_rpow_div_add_rpow_div (norm_nonneg z)
    (Real.rpow_nonneg hy_pos.le (q - 1)) hq (div_pos (zero_lt_one.trans hq) (sub_pos.2 hq))
    (by field_simp; ring)
  rw [← Real.rpow_mul hy_pos.le, show (q - 1) * (q / (q - 1)) = q by field_simp] at hyoung
  have hinner : ‖y‖ ^ (q - 2) * ⟪y, z⟫_ℝ ≤ ‖z‖ * ‖y‖ ^ (q - 1) :=
    (mul_le_mul_of_nonneg_left (real_inner_le_norm y z) (Real.rpow_nonneg hy_pos.le _)).trans_eq
      (by rw [← mul_assoc, rpow_sub_two_mul_self hy_pos, mul_comm])
  have hq' : ‖y‖ ^ q / (q / (q - 1)) = ‖y‖ ^ q - ‖y‖ ^ q / q := by field_simp
  rw [inner_sub_right, mul_sub, real_inner_self_eq_norm_sq, rpow_sub_two_mul_sq hy_pos]; linarith

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma integral_rpow_young_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (g₁ g₂ : VariableLp F p (μ.restrict Ω)) :
    ∫ x in Ω, (a x / p x) * ‖g₁ x‖ ^ p x ∂μ +
        ∫ x in Ω, a x * ‖g₁ x‖ ^ (p x - 2) * ⟪g₁ x, (g₂ - g₁) x⟫_ℝ ∂μ ≤
      ∫ x in Ω, (a x / p x) * ‖g₂ x‖ ^ p x ∂μ := by
  have h1 := integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ g₁
  have h2 := integrable_dualWeighted_inner hp hp1 ha_meas ha_bd hα₀ g₁ (g₂ - g₁)
  rw [← integral_add h1 h2]
  refine integral_mono_ae (h1.add h2) (integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ g₂) ?_
  filter_upwards [hp.ae_pMin_le, ha_bd, VariableLp.coeFn_sub g₂ g₁] with x hpx hax hsub
  have hm := mul_le_mul_of_nonneg_left
    (inner_rpow_young_le (hp1.trans_le hpx) (g₁ x) (g₂ x)) (hα₀.trans hax.1)
  simp only [Pi.sub_apply] at hsub; rw [hsub]
  linarith [show a x * (‖g₁ x‖ ^ p x / p x) = (a x / p x) * ‖g₁ x‖ ^ p x by ring,
    show a x * (‖g₂ x‖ ^ p x / p x) = (a x / p x) * ‖g₂ x‖ ^ p x by ring]

/-- Convex subgradient inequality for `varWeightedEnergyVal` and `varWeightedGradDual`. -/
theorem varWeightedEnergyVal_add_gradDual_le
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (u v : VariableW1p p μ Ω) :
    varWeightedEnergyVal μ Ω p a u +
        varWeightedGradDual hp hp1 ha_meas ha_bd hα₀ u (v - u) ≤
      varWeightedEnergyVal μ Ω p a v := by
  rw [varWeightedEnergyVal_def, varWeightedEnergyVal_def, varWeightedGradDual_apply]
  have hg := integral_rpow_young_le hp hp1 ha_meas ha_bd hα₀
    (VariableW1p.gradient u) (VariableW1p.gradient v)
  have hv := integral_rpow_young_le (α₀ := 1) (M₀ := 1) hp hp1 aestronglyMeasurable_const
    (ae_one_mem_Icc _) zero_le_one (VariableW1p.value u) (VariableW1p.value v)
  simp only [one_mul, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial] at hv
  rw [VariableW1p.gradient_sub, VariableW1p.value_sub]
  have heq : ∫ x in Ω, |VariableW1p.value u x| ^ (p x - 2) *
        (VariableW1p.value u x * (VariableW1p.value v - VariableW1p.value u) x) ∂μ =
      ∫ x in Ω, |VariableW1p.value u x| ^ (p x - 2) *
        ((VariableW1p.value v - VariableW1p.value u) x * VariableW1p.value u x) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  linarith

/-- Monotonicity of `varWeightedGradDual`. -/
theorem varWeightedGradDual_monotone
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (u v : VariableW1p p μ Ω) :
    varWeightedGradDual hp hp1 ha_meas ha_bd hα₀ v (u - v) ≤
      varWeightedGradDual hp hp1 ha_meas ha_bd hα₀ u (u - v) := by
  have hneg : varWeightedGradDual hp hp1 ha_meas ha_bd hα₀ u (v - u) =
      -varWeightedGradDual hp hp1 ha_meas ha_bd hα₀ u (u - v) := by rw [← neg_sub u v, map_neg]
  linarith [varWeightedEnergyVal_add_gradDual_le hp hp1 ha_meas ha_bd hα₀ u v,
    varWeightedEnergyVal_add_gradDual_le hp hp1 ha_meas ha_bd hα₀ v u]

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma min_mul_varLpModular_le_integral_dual_self {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (c : ℝ) (hc_le : ∀ᵐ x ∂μ.restrict Ω, c ≤ a x) (g : VariableLp F p (μ.restrict Ω)) :
    c * varLpModular p g (μ.restrict Ω) ≤
      ∫ x in Ω, a x * ‖g x‖ ^ (p x - 2) * ⟪g x, g x⟫_ℝ ∂μ := by
  rw [varLpModular_def, ← integral_const_mul]
  refine integral_mono_ae (((memVarLp_iff_integrable_rpow hp).1
    (VariableLp.memVarLp g)).2.const_mul c)
    (integrable_dualWeighted_inner hp hp1 ha_meas ha_bd hα₀ g g) ?_
  filter_upwards [hp.ae_pMin_le, hc_le] with x hpx hcx
  rw [real_inner_self_eq_norm_sq]
  by_cases hg0 : ‖g x‖ = 0
  · simp [hg0, Real.zero_rpow (zero_lt_one.trans (hp1.trans_le hpx)).ne']
  have hg_pos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
  rw [mul_assoc, rpow_sub_two_mul_sq hg_pos]
  exact mul_le_mul_of_nonneg_right hcx (Real.rpow_nonneg hg_pos.le _)

/-- Coercivity of `varWeightedGradDual` on `VariableW1p p μ Ω` when `0 < α₀` and `1 < pMin`. -/
theorem varWeightedGradDual_coercive
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 < α₀) :
    Tendsto (fun u : VariableW1p p μ Ω ↦
        varWeightedGradDual hp hp1 ha_meas ha_bd hα₀.le u u / ‖u‖)
      (Bornology.cobounded (VariableW1p p μ Ω)) atTop := by
  have hmin_pos : 0 < min α₀ 1 := lt_min hα₀ zero_lt_one
  have hmod_le : ∀ u : VariableW1p p μ Ω,
      min α₀ 1 * (varLpModular p (VariableW1p.gradient u) (μ.restrict Ω) +
        varLpModular p (VariableW1p.value u) (μ.restrict Ω)) ≤
        varWeightedGradDual hp hp1 ha_meas ha_bd hα₀.le u u := fun u ↦ by
    have h1 := min_mul_varLpModular_le_integral_dual_self hp hp1 ha_meas ha_bd hα₀.le
      (min α₀ 1) (ha_bd.mono fun _ hx ↦ (min_le_left _ _).trans hx.1) (VariableW1p.gradient u)
    have h2 := min_mul_varLpModular_le_integral_dual_self (α₀ := 1) (M₀ := 1) hp hp1
      aestronglyMeasurable_const (ae_one_mem_Icc _) zero_le_one
      (min α₀ 1) (Eventually.of_forall fun _ ↦ min_le_right α₀ 1) (VariableW1p.value u)
    simp only [one_mul, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial] at h2
    rw [varWeightedGradDual_apply]; linarith
  have hlow : ∀ᶠ u : VariableW1p p μ Ω in Bornology.cobounded (VariableW1p p μ Ω),
      (min α₀ 1 / 2 ^ pMin) * ‖u‖ ^ (pMin - 1) ≤
        varWeightedGradDual hp hp1 ha_meas ha_bd hα₀.le u u / ‖u‖ := by
    refine (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 2)).mono fun u hu2 ↦ ?_
    have hu_pos : 0 < ‖u‖ := by linarith
    have heq := (half_norm_le_varW1pLuxemburgNorm_and_le_norm hp u).1
    rw [← VariableW1p.norm_eq_add u, varW1pLuxemburgNorm_eq_max hp u] at heq
    have hpow := half_norm_rpow_le_modular_add hp u (by linarith)
    rw [Real.div_rpow hu_pos.le zero_le_two] at hpow
    have hmul : (min α₀ 1 / 2 ^ pMin) * ‖u‖ ^ (pMin - 1) =
        (min α₀ 1 * (‖u‖ ^ pMin / 2 ^ pMin)) / ‖u‖ := by
      rw [Real.rpow_sub hu_pos, Real.rpow_one]; ring
    exact hmul.le.trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow hmin_pos.le).trans (hmod_le u)) hu_pos.le)
  exact tendsto_atTop_mono' _ hlow
    (((tendsto_rpow_atTop (sub_pos.2 hp1)).comp tendsto_norm_cobounded_atTop).const_mul_atTop
      (div_pos hmin_pos (Real.rpow_pos_of_pos zero_lt_two pMin)))

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [μ.IsAddHaarMeasure] hpvar in
private lemma continuous_rpow_sub_two_mul_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {q : ℝ} (hq : 1 < q) (w : F) :
    Continuous (fun y : F ↦ ‖y‖ ^ (q - 2) * ⟪y, w⟫_ℝ) := by
  rw [continuous_iff_continuousAt]; intro y₀
  by_cases hy₀ : y₀ = 0
  · subst hy₀
    rw [ContinuousAt, norm_zero, inner_zero_left, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hdom : ∀ y : F, ‖‖y‖ ^ (q - 2) * ⟪y, w⟫_ℝ‖ ≤ ‖y‖ ^ (q - 1) * ‖w‖ := fun y ↦ by
      by_cases hy : y = 0
      · simp [hy, Real.zero_rpow (sub_pos.2 hq).ne']
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y w)
        (Real.rpow_nonneg hy_pos.le _)).trans_eq
        (by rw [← mul_assoc, rpow_sub_two_mul_self hy_pos])
    have h0 : ‖(0 : F)‖ ^ (q - 1) * ‖w‖ = 0 := by simp [Real.zero_rpow (sub_pos.2 hq).ne']
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdom ((((continuous_norm.rpow_const
      (fun _ ↦ Or.inr (sub_pos.2 hq).le)).mul continuous_const).continuousAt.tendsto).trans_eq
      (congrArg 𝓝 h0))
  · exact ((Real.continuousAt_rpow_const ‖y₀‖ (q - 2) (Or.inl (norm_ne_zero_iff.2 hy₀))).comp
      continuous_norm.continuousAt).mul (continuousAt_id.inner continuousAt_const)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [μ.IsAddHaarMeasure] hpvar in
private lemma rpow_sub_one_mul_le {r s q : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hq : 1 < q) :
    r ^ (q - 1) * s ≤ r ^ q + s ^ q := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [Real.zero_rpow (sub_pos.2 hq).ne', zero_mul]; positivity
  have mul_eq : ∀ {t : ℝ}, 0 < t → t ^ (q - 1) * t = t ^ q := fun {t} ht ↦ by
    conv_lhs => rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht, sub_add_cancel]
  rcases le_total r s with hrs | hsr
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr hrs (sub_pos.2 hq).le) hs).trans
      ((mul_eq (hr_pos.trans_le hrs)).le.trans (le_add_of_nonneg_left (Real.rpow_nonneg hr _)))
  · exact (mul_le_mul_of_nonneg_left hsr (Real.rpow_nonneg hr _)).trans
      ((mul_eq hr_pos).le.trans (le_add_of_nonneg_right (Real.rpow_nonneg hs _)))

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure] in
private lemma continuous_integral_dualWeighted_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (g₁ g₂ g₃ : VariableLp F p (μ.restrict Ω)) :
    Continuous (fun t : ℝ ↦
      ∫ x in Ω, a x * ‖g₁ x + t • g₂ x‖ ^ (p x - 2) * ⟪g₁ x + t • g₂ x, g₃ x⟫_ℝ ∂μ) := by
  rw [continuous_iff_continuousAt]; intro t₀
  let T : ℝ := |t₀| + 1
  have hT1 : 1 ≤ T := le_add_of_nonneg_left (abs_nonneg t₀)
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  let bound : E → ℝ := fun x ↦ max M₀ 0 *
    (2 ^ pMax * (‖g₁ x‖ ^ p x + T ^ pMax * ‖g₂ x‖ ^ p x) + ‖g₃ x‖ ^ p x)
  refine continuousAt_of_dominated (bound := bound) (Eventually.of_forall fun t ↦ ?_) ?_ ?_ ?_
  · have hadd :=
      (VariableLp.aestronglyMeasurable g₁).add ((VariableLp.aestronglyMeasurable g₂).const_smul t)
    exact ((ha_meas.aemeasurable.mul (hadd.norm.aemeasurable.pow
      (hp.aemeasurable.sub aemeasurable_const))).mul
      (hadd.inner (VariableLp.aestronglyMeasurable g₃)).aemeasurable).aestronglyMeasurable
  · refine Filter.Eventually.mono (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦ ?_
    have ht_bd : |t| ≤ T := by
      have := mem_ball_iff_norm.1 ht; rw [Real.norm_eq_abs] at this
      linarith [abs_sub_abs_le_abs_sub t t₀]
    filter_upwards [hp.ae_mem_Icc, ha_bd] with x hpx hax
    have h1p : 1 < p x := hp1.trans_le hpx.1
    let M : ℝ := ‖g₁ x‖ + T * ‖g₂ x‖
    have hM0 : 0 ≤ M := add_nonneg (norm_nonneg _) (mul_nonneg hT0 (norm_nonneg _))
    have hnorm : ‖g₁ x + t • g₂ x‖ ≤ M := (norm_add_le _ _).trans <| by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_bd (norm_nonneg (g₂ x)))
    have hinner_bd : ‖a x * ‖g₁ x + t • g₂ x‖ ^ (p x - 2) * ⟪g₁ x + t • g₂ x, g₃ x⟫_ℝ‖ ≤
        max M₀ 0 * (M ^ (p x - 1) * ‖g₃ x‖) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hα₀.trans hax.1),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases h0 : g₁ x + t • g₂ x = 0
      · simp only [h0, norm_zero, inner_zero_left, abs_zero, mul_zero]; positivity
      have hpos : 0 < ‖g₁ x + t • g₂ x‖ := norm_pos_iff.2 h0
      have h1 := mul_le_mul (hax.2.trans (le_max_left M₀ 0)) (mul_le_mul_of_nonneg_left
        (abs_real_inner_le_norm (g₁ x + t • g₂ x) (g₃ x))
        (Real.rpow_nonneg hpos.le (p x - 2))) (by positivity) (le_max_right M₀ 0)
      rw [← mul_assoc (‖_‖ ^ _), rpow_sub_two_mul_self hpos, ← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hpos.le hnorm (sub_pos.2 h1p).le) (norm_nonneg _)) (le_max_right M₀ 0))
    have hmax : (max ‖g₁ x‖ (T * ‖g₂ x‖)) ^ p x ≤ ‖g₁ x‖ ^ p x + (T * ‖g₂ x‖) ^ p x := by
      rcases le_total ‖g₁ x‖ (T * ‖g₂ x‖) with hm | hm
      · rw [max_eq_right hm]; linarith [Real.rpow_nonneg (norm_nonneg (g₁ x)) (p x)]
      · rw [max_eq_left hm]; linarith [Real.rpow_nonneg (mul_nonneg hT0 (norm_nonneg (g₂ x))) (p x)]
    have hsum_rpow : M ^ p x ≤ 2 ^ pMax * (‖g₁ x‖ ^ p x + T ^ pMax * ‖g₂ x‖ ^ p x) := by
      have hle2 : M ≤ 2 * max ‖g₁ x‖ (T * ‖g₂ x‖) := by
        linarith [le_max_left ‖g₁ x‖ (T * ‖g₂ x‖), le_max_right ‖g₁ x‖ (T * ‖g₂ x‖)]
      have h1 := ((Real.rpow_le_rpow hM0 hle2 (zero_lt_one.trans h1p).le).trans_eq
        (Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _)))).trans
        (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpx.2) hmax
          (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _) (Real.rpow_nonneg zero_le_two _))
      rw [Real.mul_rpow hT0 (norm_nonneg _)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hT1 hpx.2) (Real.rpow_nonneg (norm_nonneg _) _)))
        (Real.rpow_nonneg zero_le_two _))
    have hsplit := rpow_sub_one_mul_le hM0 (norm_nonneg (g₃ x)) h1p
    exact hinner_bd.trans (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
  · exact (((((memVarLp_iff_integrable_rpow hp).1 (VariableLp.memVarLp g₁)).2.add
      (((memVarLp_iff_integrable_rpow hp).1 (VariableLp.memVarLp g₂)).2.const_mul
        (T ^ pMax))).const_mul (2 ^ pMax)).add
      ((memVarLp_iff_integrable_rpow hp).1 (VariableLp.memVarLp g₃)).2).const_mul (max M₀ 0)
  · filter_upwards [hp.ae_pMin_le] with x hpx
    have hc : Continuous (fun t : ℝ ↦ ‖g₁ x + t • g₂ x‖ ^ (p x - 2) *
        ⟪g₁ x + t • g₂ x, g₃ x⟫_ℝ) :=
      (continuous_rpow_sub_two_mul_inner (hp1.trans_le hpx) (g₃ x)).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    exact ((continuous_const (X := ℝ) (y := a x)).mul hc).continuousAt.congr
      (Eventually.of_forall fun t ↦ by simp only [Pi.mul_apply]; ring)

/-- Hemicontinuity of `varWeightedGradDual`: `t ↦ varWeightedGradDual (u + t • v) w` is
continuous on `ℝ`. -/
theorem varWeightedGradDual_hemicontinuous
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (u v w : VariableW1p p μ Ω) :
    Continuous (fun t : ℝ ↦ varWeightedGradDual hp hp1 ha_meas ha_bd hα₀ (u + t • v) w) := by
  have hF := continuous_integral_dualWeighted_inner hp hp1 ha_meas ha_bd hα₀
    (VariableW1p.gradient u) (VariableW1p.gradient v) (VariableW1p.gradient w)
  have hG := continuous_integral_dualWeighted_inner (α₀ := 1) (M₀ := 1) hp hp1
    aestronglyMeasurable_const (ae_one_mem_Icc _) zero_le_one
    (VariableW1p.value u) (VariableW1p.value v) (VariableW1p.value w)
  refine (hF.add hG).congr fun t ↦ ?_
  simp only [Pi.add_apply]; rw [varWeightedGradDual_apply]; congr 1
  · rw [VariableW1p.gradient_add, VariableW1p.gradient_smul]
    exact integral_congr_ae ((coeFn_add_smul (VariableW1p.gradient u)
      (VariableW1p.gradient v) t).mono fun _ hx ↦ by dsimp only; rw [hx])
  · rw [VariableW1p.value_add, VariableW1p.value_smul]
    exact integral_congr_ae ((coeFn_add_smul (VariableW1p.value u)
      (VariableW1p.value v) t).mono fun _ hx ↦ by
      dsimp only; rw [hx]; simp only [one_mul, Real.norm_eq_abs, RCLike.inner_apply,
        conj_trivial, mul_comm])

section Subdifferential

variable [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure (μ.restrict Ω)]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [μ.IsAddHaarMeasure] hpvar [FiniteDimensional ℝ E] [BorelSpace E]
  [IsFiniteMeasure (μ.restrict Ω)] in
private lemma tendsto_slope_rpow_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {q : ℝ} (hq : 1 < q) (y z : F) :
    Tendsto (fun t : ℝ ↦ ((1 / q) * ‖y + t • z‖ ^ q - (1 / q) * ‖y‖ ^ q) / t)
      (𝓝[≠] 0) (𝓝 (‖y‖ ^ (q - 2) * ⟪y, z⟫_ℝ)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 / q) * ‖y + t • z‖ ^ q)
      (‖y‖ ^ (q - 2) * ⟪y, z⟫_ℝ) 0 := by
    by_cases hy : y = 0
    · subst hy; simp only [zero_add, norm_zero, inner_zero_left, mul_zero]
      rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
      have hdom : ∀ t : ℝ, ‖slope (fun t : ℝ ↦ (1 / q) * ‖t • z‖ ^ q) 0 t‖ ≤
          (1 / q) * ‖z‖ ^ q * |t| ^ (q - 1) := fun t ↦ by
        simp only [slope_def_field, sub_zero, zero_smul, norm_zero,
          Real.zero_rpow (zero_lt_one.trans hq).ne', mul_zero]
        by_cases ht : t = 0
        · simp [ht, Real.zero_rpow (sub_pos.2 hq).ne']
        simp only [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _),
          abs_div, abs_mul, abs_of_nonneg (div_nonneg zero_le_one (zero_lt_one.trans hq).le),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact le_of_eq <| by
          rw [show (1 / q) * (|t| ^ q * ‖z‖ ^ q) / |t| =
              (1 / q) * ‖z‖ ^ q * (|t| ^ q / |t|) by ring,
            Real.rpow_sub (abs_pos.2 ht), Real.rpow_one]
      have h0 : (1 / q) * ‖z‖ ^ q * |(0 : ℝ)| ^ (q - 1) = 0 := by
        simp [Real.zero_rpow (sub_pos.2 hq).ne']
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hdom (((continuous_const.mul
        (continuous_abs.rpow_const
          (fun _ ↦ Or.inr (sub_pos.2 hq).le))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 h0))
    · let f : ℝ → ℝ := fun t ↦ ‖y‖ ^ 2 + 2 * ⟪y, z⟫_ℝ * t + ‖z‖ ^ 2 * t ^ 2
      have hf_eq : ∀ t : ℝ, ‖y + t • z‖ ^ q = (f t) ^ (q / 2) := fun t ↦ by
        have hsq : ‖y + t • z‖ ^ 2 = f t := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_right]; dsimp only [f]; ring
        rw [← hsq, ← Real.rpow_natCast ‖y + t • z‖ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
      have hf_deriv : HasDerivAt f (2 * ⟪y, z⟫_ℝ) 0 :=
        (((hasDerivAt_const (0 : ℝ) (‖y‖ ^ 2)).fun_add
          ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪y, z⟫_ℝ))).fun_add
          (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul (‖z‖ ^ 2))).congr_deriv (by simp)
      have hf0 : f 0 ≠ 0 := by dsimp only [f]; simp [norm_ne_zero_iff.2 hy]
      rw [show (fun t : ℝ ↦ (1 / q) * ‖y + t • z‖ ^ q) = fun t ↦ (1 / q) * (f t) ^ (q / 2) from
        funext fun t ↦ by rw [hf_eq t]]
      refine ((hf_deriv.rpow_const (Or.inl hf0) (p := q / 2)).const_mul (1 / q)).congr_deriv ?_
      rw [show f 0 = ‖y‖ ^ 2 by dsimp only [f]; simp, ← Real.rpow_natCast ‖y‖ 2,
        ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (q / 2 - 1) = q - 2 by norm_num; ring]
      field_simp [(zero_lt_one.trans hq).ne']
  exact (hasDerivAt_iff_tendsto_slope.1 hderiv).congr fun t ↦ by
    simp [slope_def_field, div_eq_inv_mul]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [μ.IsAddHaarMeasure] hpvar [FiniteDimensional ℝ E] [BorelSpace E]
  [IsFiniteMeasure (μ.restrict Ω)] in
private lemma convex_rpow_norm_slope_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ} (hq : 1 ≤ q) (y z : F) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |((1 / q) * ‖y + t • z‖ ^ q - (1 / q) * ‖y‖ ^ q) / t| ≤
      (1 / q) * ‖y + z‖ ^ q + (1 / q) * ‖y - z‖ ^ q + 2 * ((1 / q) * ‖y‖ ^ q) := by
  have hq0 : 0 ≤ 1 / q := div_nonneg zero_le_one (zero_le_one.trans hq)
  have h1t : 0 < 1 + t := by linarith
  have hconv : ∀ {c₁ c₂ : ℝ} {w₁ w₂ : F}, 0 ≤ c₁ → 0 ≤ c₂ → c₁ + c₂ = 1 →
      ‖c₁ • w₁ + c₂ • w₂‖ ^ q ≤ c₁ * ‖w₁‖ ^ q + c₂ * ‖w₂‖ ^ q := fun {c₁ c₂ w₁ w₂} h1 h2 hc ↦ by
    have hnorm := (norm_add_le (c₁ • w₁) (c₂ • w₂)).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2])
    have hr := (convexOn_rpow hq).2 (mem_Ici.2 (norm_nonneg w₁)) (mem_Ici.2 (norm_nonneg w₂))
      h1 h2 hc
    simp only [smul_eq_mul] at hr
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm (zero_le_one.trans hq)).trans hr
  have hupper : ‖y + t • z‖ ^ q ≤ (1 - t) * ‖y‖ ^ q + t * ‖y + z‖ ^ q := by
    rw [show y + t • z = (1 - t) • y + t • (y + z) by module]
    exact hconv (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
  have hlower : ‖y‖ ^ q ≤ (t / (1 + t)) * ‖y - z‖ ^ q + (1 / (1 + t)) * ‖y + t • z‖ ^ q := by
    have h1 : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp [h1t.ne']; ring
    have heq : (t / (1 + t)) • (y - z) + (1 / (1 + t)) • (y + t • z) = y := by
      rw [show (t / (1 + t)) • (y - z) + (1 / (1 + t)) • (y + t • z) =
        (t / (1 + t) + 1 / (1 + t)) • y + (1 / (1 + t) * t - t / (1 + t)) • z by module,
        h1, show 1 / (1 + t) * t - t / (1 + t) = 0 by field_simp [h1t.ne']; ring]; simp
    conv_lhs => rw [← heq]
    exact hconv (div_nonneg ht0.le h1t.le) (div_nonneg zero_le_one h1t.le) h1
  have hup_q : ((1 / q) * ‖y + t • z‖ ^ q - (1 / q) * ‖y‖ ^ q) / t ≤
      (1 / q) * ‖y + z‖ ^ q - (1 / q) * ‖y‖ ^ q := by
    rw [div_le_iff₀ ht0]; linarith [mul_le_mul_of_nonneg_left hupper hq0]
  have hlo_q : (1 / q) * ‖y‖ ^ q - (1 / q) * ‖y - z‖ ^ q ≤
      ((1 / q) * ‖y + t • z‖ ^ q - (1 / q) * ‖y‖ ^ q) / t := by
    rw [le_div_iff₀ ht0]
    have hm' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlower hq0) h1t.le
    rw [show (1 + t) * ((1 / q) * ((t / (1 + t)) * ‖y - z‖ ^ q +
        (1 / (1 + t)) * ‖y + t • z‖ ^ q)) =
        t * ((1 / q) * ‖y - z‖ ^ q) + (1 / q) * ‖y + t • z‖ ^ q by field_simp [h1t.ne']] at hm'
    linarith
  have hnn : 0 ≤ (1 / q) * ‖y‖ ^ q ∧ 0 ≤ (1 / q) * ‖y + z‖ ^ q ∧ 0 ≤ (1 / q) * ‖y - z‖ ^ q :=
    ⟨by positivity, by positivity, by positivity⟩
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure (μ.restrict Ω)] in
private lemma tendsto_integral_rpow_slope {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp1 : 1 < pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (g₁ g₂ : VariableLp F p (μ.restrict Ω)) :
    let tSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    Tendsto (fun n ↦
        (∫ x in Ω, (a x / p x) * ‖(g₁ + tSeq n • g₂) x‖ ^ p x ∂μ -
          ∫ x in Ω, (a x / p x) * ‖g₁ x‖ ^ p x ∂μ) / tSeq n)
      atTop (𝓝 (∫ x in Ω, a x * ‖g₁ x‖ ^ (p x - 2) * ⟪g₁ x, g₂ x⟫_ℝ ∂μ)) := by
  intro tSeq
  have ht_pos : ∀ n, 0 < tSeq n := fun n ↦ inv_pos.2 (by positivity)
  have ht_le1 : ∀ n, tSeq n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht_lim : Tendsto tSeq atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n ↦ (ht_pos n).ne'⟩
  let Fn : ℕ → E → ℝ := fun n x ↦
    ((a x / p x) * ‖(g₁ + tSeq n • g₂) x‖ ^ p x - (a x / p x) * ‖g₁ x‖ ^ p x) / tSeq n
  rw [show (fun n ↦ (∫ x in Ω, (a x / p x) * ‖(g₁ + tSeq n • g₂) x‖ ^ p x ∂μ -
      ∫ x in Ω, (a x / p x) * ‖g₁ x‖ ^ p x ∂μ) / tSeq n) = fun n ↦ ∫ x in Ω, Fn n x ∂μ from
    funext fun n ↦ by rw [← integral_sub
      (integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ (g₁ + tSeq n • g₂))
      (integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ g₁), ← integral_div]]
  let bound : E → ℝ := fun x ↦ (a x / p x) * ‖(g₁ + g₂) x‖ ^ p x +
    (a x / p x) * ‖(g₁ - g₂) x‖ ^ p x + 2 * ((a x / p x) * ‖g₁ x‖ ^ p x)
  refine tendsto_integral_of_dominated_convergence bound (fun n ↦
    ((integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ (g₁ + tSeq n • g₂)).sub
      (integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ g₁)).div_const (tSeq n)
      |>.aestronglyMeasurable)
    (((integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ (g₁ + g₂)).add
      (integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ (g₁ - g₂))).add
      ((integrable_weighted_rpow_norm hp ha_meas ha_bd hα₀ g₁).const_mul 2)) (fun n ↦ ?_) ?_
  · filter_upwards [hp.ae_pMin_le, ha_bd, coeFn_add_smul g₁ g₂ (tSeq n),
      VariableLp.coeFn_add g₁ g₂, VariableLp.coeFn_sub g₁ g₂] with x hpx hax h1 h2 h3
    have ha_nn : 0 ≤ a x := hα₀.trans hax.1
    dsimp only [Fn, bound]; simp only [Pi.add_apply, Pi.sub_apply] at h2 h3
    rw [h1, h2, h3, show ((a x / p x) * ‖g₁ x + tSeq n • g₂ x‖ ^ p x -
        (a x / p x) * ‖g₁ x‖ ^ p x) / tSeq n = a x * (((1 / p x) *
        ‖g₁ x + tSeq n • g₂ x‖ ^ p x - (1 / p x) * ‖g₁ x‖ ^ p x) / tSeq n) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg ha_nn]
    have hmul := mul_le_mul_of_nonneg_left
      (convex_rpow_norm_slope_bound (hp1.le.trans hpx) (g₁ x) (g₂ x) (ht_pos n) (ht_le1 n)) ha_nn
    linarith [show a x * ((1 / p x) * ‖g₁ x + g₂ x‖ ^ p x + (1 / p x) * ‖g₁ x - g₂ x‖ ^ p x +
        2 * ((1 / p x) * ‖g₁ x‖ ^ p x)) = (a x / p x) * ‖g₁ x + g₂ x‖ ^ p x +
        (a x / p x) * ‖g₁ x - g₂ x‖ ^ p x + 2 * ((a x / p x) * ‖g₁ x‖ ^ p x) by ring]
  · filter_upwards [hp.ae_pMin_le,
      ae_all_iff.2 fun n ↦ coeFn_add_smul g₁ g₂ (tSeq n)] with x hpx hrx
    refine (((tendsto_slope_rpow_norm (hp1.trans_le hpx) (g₁ x) (g₂ x)).comp ht_lim).const_mul
      (a x)).congr (fun n ↦ ?_) |>.trans_eq (congrArg 𝓝 (by ring))
    dsimp only [Function.comp_def, Fn]; rw [hrx n]; ring

/-- **Identification of the $L^2(\Omega)$-subdifferential of `varWeightedEnergy`**. -/
theorem mem_subdifferential_varWeightedEnergy_iff
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (f v : Lp ℝ 2 (μ.restrict Ω)) :
    f ∈ TauCeti.subdifferential (innerₗ (Lp ℝ 2 (μ.restrict Ω)))
        (varWeightedEnergy hp hp2 a) v ↔
      ∃ u : VariableW1p p μ Ω, VariableW1p.toL2L hp hp2 u = v ∧
        ∀ w : VariableW1p p μ Ω,
          varWeightedGradDual hp (one_lt_two.trans_le hp2) ha_meas ha_bd hα₀ u w =
            ⟪f, VariableW1p.toL2L hp hp2 w⟫_ℝ := by
  have hp1 : 1 < pMin := one_lt_two.trans_le hp2
  constructor
  · intro hf
    obtain ⟨u, hu_eq⟩ := (varWeightedEnergy_ne_top_iff hp hp2 a v).1
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ (Lp ℝ 2 (μ.restrict Ω))) hf)
    refine ⟨u, hu_eq, fun w ↦ ?_⟩
    have hineq : ∀ w' : VariableW1p p μ Ω,
        ⟪f, VariableW1p.toL2L hp hp2 w'⟫_ℝ ≤
          varWeightedGradDual hp hp1 ha_meas ha_bd hα₀ u w' := fun w' ↦ by
      let tSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      have hsec : ∀ n : ℕ, ⟪f, VariableW1p.toL2L hp hp2 w'⟫_ℝ ≤
          (varWeightedEnergyVal μ Ω p a (u + tSeq n • w') -
            varWeightedEnergyVal μ Ω p a u) / tSeq n := fun n ↦ by
        have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
          (innerₗ (Lp ℝ 2 (μ.restrict Ω))) hf (x' := VariableW1p.toL2L hp hp2 (u + tSeq n • w'))
          (by rw [varWeightedEnergy_toL2L]; exact EReal.coe_ne_top _)
        rw [← hu_eq, varWeightedEnergy_toL2L, varWeightedEnergy_toL2L, EReal.toReal_coe,
          EReal.toReal_coe, show innerₗ (Lp ℝ 2 (μ.restrict Ω))
            (VariableW1p.toL2L hp hp2 (u + tSeq n • w') - VariableW1p.toL2L hp hp2 u) f =
            ⟪VariableW1p.toL2L hp hp2 (u + tSeq n • w') -
              VariableW1p.toL2L hp hp2 u, f⟫_ℝ from rfl,
          ← map_sub, add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_comm] at hsub
        exact (le_div_iff₀ (inv_pos.2 (by positivity))).2 (by linarith)
      have hcongr : (fun n ↦ (varWeightedEnergyVal μ Ω p a (u + tSeq n • w') -
            varWeightedEnergyVal μ Ω p a u) / tSeq n) =
          fun n ↦ ((∫ x in Ω, (a x / p x) * ‖(VariableW1p.gradient u + tSeq n •
              VariableW1p.gradient w') x‖ ^ p x ∂μ -
              ∫ x in Ω, (a x / p x) * ‖VariableW1p.gradient u x‖ ^ p x ∂μ) / tSeq n) +
            ((∫ x in Ω, (1 / p x) * ‖(VariableW1p.value u + tSeq n •
              VariableW1p.value w') x‖ ^ p x ∂μ -
              ∫ x in Ω, (1 / p x) * ‖VariableW1p.value u x‖ ^ p x ∂μ) / tSeq n) := by
        ext1 n; simp only [varWeightedEnergyVal_def, VariableW1p.gradient_add,
          VariableW1p.gradient_smul, VariableW1p.value_add, VariableW1p.value_smul,
          Real.norm_eq_abs]; ring
      have hlim_tot : Tendsto (fun n ↦ (varWeightedEnergyVal μ Ω p a (u + tSeq n • w') -
            varWeightedEnergyVal μ Ω p a u) / tSeq n) atTop
          (𝓝 (varWeightedGradDual hp hp1 ha_meas ha_bd hα₀ u w')) := by
        rw [hcongr, varWeightedGradDual_apply]
        exact (tendsto_integral_rpow_slope hp hp1 ha_meas ha_bd hα₀
          (VariableW1p.gradient u) (VariableW1p.gradient w')).add
          ((tendsto_integral_rpow_slope (α₀ := 1) (M₀ := 1) hp hp1 aestronglyMeasurable_const
            (ae_one_mem_Icc _) zero_le_one (VariableW1p.value u)
            (VariableW1p.value w')).trans_eq (congrArg 𝓝 (integral_congr_ae
              (Eventually.of_forall fun _ ↦ by
                simp only [one_mul, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial,
                  mul_comm]))))
      exact ge_of_tendsto hlim_tot (Eventually.of_forall hsec)
    have hpos := hineq w; have hneg := hineq (-w)
    rw [map_neg, inner_neg_right, map_neg] at hneg; linarith
  · rintro ⟨u, rfl, hdual⟩
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (Lp ℝ 2 (μ.restrict Ω)))
      (fun _ ↦ varWeightedEnergy_ne_bot hp hp2 a _)
      (by rw [varWeightedEnergy_toL2L]; exact EReal.coe_ne_top _)]
    intro v' hv'; obtain ⟨u', rfl⟩ := (varWeightedEnergy_ne_top_iff hp hp2 a v').1 hv'
    rw [varWeightedEnergy_toL2L, varWeightedEnergy_toL2L, EReal.toReal_coe, EReal.toReal_coe,
      show innerₗ (Lp ℝ 2 (μ.restrict Ω))
        (VariableW1p.toL2L hp hp2 u' - VariableW1p.toL2L hp hp2 u) f =
        ⟪VariableW1p.toL2L hp hp2 u' - VariableW1p.toL2L hp hp2 u, f⟫_ℝ from rfl,
      ← map_sub, real_inner_comm, ← hdual (u' - u)]
    exact varWeightedEnergyVal_add_gradDual_le hp hp1 ha_meas ha_bd hα₀ u u'

/-- Single-valuedness of the subdifferential of `varWeightedEnergy` on `Lp ℝ 2 (μ.restrict Ω)`. -/
theorem subsingleton_subdifferential_varWeightedEnergy
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀)
    (v : Lp ℝ 2 (μ.restrict Ω)) :
    (TauCeti.subdifferential (innerₗ (Lp ℝ 2 (μ.restrict Ω)))
      (varWeightedEnergy hp hp2 a) v).Subsingleton := by
  intro f₁ hf₁ f₂ hf₂
  obtain ⟨u₁, hu₁, hd₁⟩ := (mem_subdifferential_varWeightedEnergy_iff hp hp2 ha_meas ha_bd hα₀
    f₁ v).1 hf₁
  obtain ⟨u₂, hu₂, hd₂⟩ := (mem_subdifferential_varWeightedEnergy_iff hp hp2 ha_meas ha_bd hα₀
    f₂ v).1 hf₂
  obtain rfl : u₁ = u₂ := VariableW1p.toL2L_injective hp hp2 (hu₁.trans hu₂.symm)
  have heq : Set.EqOn (fun y : Lp ℝ 2 (μ.restrict Ω) ↦ ⟪f₁ - f₂, y⟫_ℝ) 0
      (Set.range (VariableW1p.toL2L (E := E) hp hp2)) := by
    rintro _ ⟨w, rfl⟩; simp only [Pi.zero_apply, inner_sub_left, ← hd₁ w, ← hd₂ w, sub_self]
  have hcl := heq.closure (continuous_const.inner continuous_id) continuous_const
  rw [(VariableW1p.dense_range_toL2L hp hp2).closure_eq] at hcl
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (hcl (mem_univ (f₁ - f₂))))

/-- Zero belongs to the subdifferential of `varWeightedEnergy` at `0`. -/
theorem zero_mem_subdifferential_varWeightedEnergy_zero
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {a : E → ℝ} (ha_meas : AEStronglyMeasurable a (μ.restrict Ω))
    (ha_bd : ∀ᵐ x ∂μ.restrict Ω, a x ∈ Set.Icc α₀ M₀) (hα₀ : 0 ≤ α₀) :
    (0 : Lp ℝ 2 (μ.restrict Ω)) ∈ TauCeti.subdifferential (innerₗ (Lp ℝ 2 (μ.restrict Ω)))
      (varWeightedEnergy hp hp2 a) 0 := by
  rw [mem_subdifferential_varWeightedEnergy_iff hp hp2 ha_meas ha_bd hα₀]
  refine ⟨0, map_zero _, fun w ↦ ?_⟩
  have h1 : ∫ x in Ω, a x * ‖(0 : VariableLp E p (μ.restrict Ω)) x‖ ^ (p x - 2) *
      ⟪(0 : VariableLp E p (μ.restrict Ω)) x, VariableW1p.gradient w x⟫_ℝ ∂μ = 0 :=
    (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      ((VariableLp.coeFn_zero (E := E) (p := p) (μ := μ.restrict Ω)).mono fun _ hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, inner_zero_left, mul_zero])).trans (integral_zero _ _)
  have h2 : ∫ x in Ω, |(0 : VariableLp ℝ p (μ.restrict Ω)) x| ^ (p x - 2) *
      ((0 : VariableLp ℝ p (μ.restrict Ω)) x * VariableW1p.value w x) ∂μ = 0 :=
    (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      ((VariableLp.coeFn_zero (E := ℝ) (p := p) (μ := μ.restrict Ω)).mono fun _ hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, zero_mul, mul_zero])).trans (integral_zero _ _)
  rw [varWeightedGradDual_apply, VariableW1p.gradient_zero, VariableW1p.value_zero,
    h1, h2, add_zero, inner_zero_left]

end Subdifferential

end GradDualAndSubdifferential

section PotentialFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : E → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} [IsBoundedVarExponent p (μ.restrict Ω)] [IsFiniteMeasure (μ.restrict Ω)]
  {pMin pMax α₀ M₀ : ℝ}

/-- Time-dependent family of extended-real variable-exponent energy potentials on `L²(Ω)`. -/
def varWeightedPotentialFamily (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp2 : 2 ≤ pMin) (D : ℝ → E → ℝ) (t : ℝ) (v : Lp ℝ 2 (μ.restrict Ω)) : EReal :=
  varWeightedEnergy hp hp2 (D t) v

/-- Definitional unfolding of `MeasureTheory.varWeightedPotentialFamily`. -/
theorem varWeightedPotentialFamily_def (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp2 : 2 ≤ pMin) (D : ℝ → E → ℝ) :
    varWeightedPotentialFamily hp hp2 D = fun t ↦ varWeightedEnergy hp hp2 (D t) := by rfl

/-- Evaluation formula for `MeasureTheory.varWeightedPotentialFamily`. -/
@[simp]
theorem varWeightedPotentialFamily_apply (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax)
    (hp2 : 2 ≤ pMin) (D : ℝ → E → ℝ) (t : ℝ) (v : Lp ℝ 2 (μ.restrict Ω)) :
    varWeightedPotentialFamily hp hp2 D t v = varWeightedEnergy hp hp2 (D t) v := by rfl

/-- Nonincreasing bounded positive diffusion coefficients yield a `IsYotsutaniPotentialFamily`. -/
theorem isYotsutaniPotentialFamily_varWeightedPotentialFamily
    (hp : IsBoundedExponent p (μ.restrict Ω) pMin pMax) (hp2 : 2 ≤ pMin)
    {T α : ℝ} (hT : 0 < T) (hα : α ∈ Set.Icc 0 1) {Z : Set ℝ}
    (hZ : Z ⊆ Set.Ioc 0 T) (hZ_null : volume Z = 0) (D : ℝ → E → ℝ)
    (hD_meas : ∀ t ∈ Set.Icc 0 T \ Z, AEStronglyMeasurable (D t) (μ.restrict Ω))
    (hD_bd : ∀ t ∈ Set.Icc 0 T \ Z, ∀ᵐ x ∂μ.restrict Ω, D t x ∈ Set.Icc α₀ M₀) (hα₀ : 0 < α₀)
    (hD_anti : ∀ t ∈ Set.Icc 0 T \ Z, ∀ s ∈ Set.Icc t T \ Z,
      ∀ᵐ x ∂μ.restrict Ω, D s x ≤ D t x) :
    GradientFlow.IsYotsutaniPotentialFamily T Z α (varWeightedPotentialFamily hp hp2 D) where
  T_pos := hT
  alpha_mem := hα
  null_subset := hZ
  measure_null := hZ_null
  ne_bot _ _ v := varWeightedEnergy_ne_bot hp hp2 _ v
  proper_nonempty _ _ := ⟨0, by simp⟩
  lsc t ht := lowerSemicontinuous_varWeightedEnergy hp hp2 (hD_meas t ht) (hD_bd t ht) hα₀
  convex_epigraph t ht :=
    convex_epigraph_varWeightedEnergy hp hp2 (hD_meas t ht) (hD_bd t ht) hα₀.le
  regularity _ _ := by
    refine ⟨1, one_pos, fun _ ↦ 0, fun _ ↦ 0,
      (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval,
      by rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = 0 from funext fun _ ↦ deriv_const _ _]
         exact MemLp.zero,
      monotoneOn_const.boundedVariationOn (C := 0) fun _ _ ↦ by simp, fun t ht w hw ↦ ?_⟩
    obtain ⟨u, rfl⟩ := (varWeightedEnergy_ne_top_iff hp hp2 (D t) w).1 hw.1
    have hnn := varWeightedEnergyVal_nonneg hp ((hD_bd t ht).mono fun _ hx ↦ hα₀.le.trans hx.1) u
    refine ⟨by simp only [varWeightedPotentialFamily_apply, varWeightedEnergy_toL2L,
        EReal.toReal_coe]; linarith, fun s hs ↦ ?_⟩
    have hs0 : s ∈ Set.Icc 0 T \ Z := ⟨⟨ht.1.1.trans hs.1.1, hs.1.2⟩, hs.2⟩
    refine ⟨VariableW1p.toL2L hp hp2 u,
      by rw [varWeightedPotentialFamily_apply, varWeightedEnergy_toL2L]; exact EReal.coe_ne_top _,
      by simp, ?_⟩
    simpa only [varWeightedPotentialFamily_apply, varWeightedEnergy_toL2L, EReal.toReal_coe,
      sub_self, abs_zero, zero_mul, add_zero] using varWeightedEnergyVal_mono_weight hp
      (hD_meas s hs0) (hD_bd s hs0) hα₀.le (hD_meas t ht) (hD_bd t ht) (hD_anti t ht s hs) u

end PotentialFamily

section PotentialFamilyCompact

variable {m : ℕ} {p : EuclideanSpace ℝ (Fin m) → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
  [IsBoundedVarExponent p (volume.restrict Ω)] {pMin pMax α₀ M₀ : ℝ}

/-- Bounded sublevel compactness `GradientFlow.HasCompactSublevelOnBounded` for
`varWeightedPotentialFamily` on any bounded Lipschitz domain. -/
theorem hasCompactSublevelOnBounded_varWeightedPotentialFamily
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp : IsBoundedExponent p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) pMin pMax)
    (hp2 : 2 ≤ pMin) (T : ℝ) (Z : Set ℝ) (D : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hD_meas : ∀ t ∈ Set.Icc 0 T \ Z,
      AEStronglyMeasurable (D t) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hD_bd : ∀ t ∈ Set.Icc 0 T \ Z,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))), D t x ∈ Set.Icc α₀ M₀)
    (hα₀ : 0 < α₀) :
    GradientFlow.HasCompactSublevelOnBounded T Z (varWeightedPotentialFamily hp hp2 D) :=
  hasCompactSublevelOnBounded_varWeightedEnergy hΩ hp hp2 T Z D hD_meas hD_bd hα₀

end PotentialFamilyCompact

section ConcreteWitnesses

private def constOneSinVarW1p :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let p : ℝ → ℝ := fun x ↦ 2 + Real.sin x ^ 2
    VariableW1p p (volume : Measure ℝ) Ω :=
  let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  let p : ℝ → ℝ := fun x ↦ 2 + Real.sin x ^ 2
  let ν : Measure ℝ := volume.restrict (Ω : Set ℝ)
  have _ := VariableW1p.isFiniteMeasure_restrict (μ := volume) (Ω := Ω) (Metric.isBounded_Ioo 0 1)
  have hp := isBoundedExponent_two_add_sin_sq ν
  have hu : MemVarLp p (fun _ : ℝ ↦ (1 : ℝ)) ν := (memVarLp_iff_eVarLpModular_lt_top hp).2
    ⟨aestronglyMeasurable_const, by rw [eVarLpModular_def]; simp [ν, Ω, Real.volume_Ioo]⟩
  have hg : MemVarLp p (fun _ : ℝ ↦ (0 : ℝ)) ν := MemVarLp.zero hp.ae_pos
  have hw : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) Ω (fun _ : ℝ ↦ (1 : ℝ))
      (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) := by
    have h0 : (fderiv ℝ fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ →L[ℝ] ℝ) :=
      fderiv_const (1 : ℝ)
    rw [← h0]
    exact TauCeti.hasWeakFDerivOn_of_differentiableOn
      (by rw [h0]; exact locallyIntegrableOn_const (0 : ℝ →L[ℝ] ℝ))
      fun _ _ ↦ differentiableAt_const _
  VariableW1p.mk (hu.toVariableLp _) (hg.toVariableLp _) <|
    (hw.congr_ae (VariableLp.coeFn_toVariableLp hu).symm).congr_ae_deriv
      ((VariableLp.coeFn_toVariableLp hg).mono fun _ hx ↦
        ContinuousLinearMap.ext fun _ ↦ by simp [hx])

/-- **Positive non-vacuity witness** on `(0, 1) ⊆ ℝ` with `p(x) = 2 + sin²(x)`. -/
theorem varWeightedEnergyVal_pos_sin_Ioo :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let p : ℝ → ℝ := fun x ↦ 2 + Real.sin x ^ 2
    ∃ u : VariableW1p p (volume : Measure ℝ) Ω,
      0 < varWeightedEnergyVal (volume : Measure ℝ) Ω p (fun _ ↦ 1) u := by
  intro Ω p; let ν : Measure ℝ := volume.restrict (Ω : Set ℝ)
  have _ := VariableW1p.isFiniteMeasure_restrict (μ := volume) (Ω := Ω) (Metric.isBounded_Ioo 0 1)
  have hp := isBoundedExponent_two_add_sin_sq ν
  refine ⟨constOneSinVarW1p, ?_⟩; rw [varWeightedEnergyVal_def]
  have hg0 : 0 ≤ ∫ x in Ω, ((1 : ℝ) / p x) *
      ‖VariableW1p.gradient constOneSinVarW1p x‖ ^ p x ∂volume :=
    integral_nonneg_of_ae (hp.ae_nonneg.mono fun _ hpx ↦
      mul_nonneg (div_nonneg zero_le_one hpx) (Real.rpow_nonneg (norm_nonneg _) _))
  have hv_ae : (VariableW1p.value constOneSinVarW1p : ℝ → ℝ) =ᵐ[ν] fun _ ↦ 1 := by
    dsimp only [constOneSinVarW1p]; rw [VariableW1p.value_mk]
    exact VariableLp.coeFn_toVariableLp _
  have hv_ge : (1 / 3 : ℝ) ≤
      ∫ x in Ω, (1 / p x) * |VariableW1p.value constOneSinVarW1p x| ^ p x ∂volume := by
    rw [show (1 / 3 : ℝ) = ∫ _ in (Ω : Set ℝ), (1 / 3 : ℝ) ∂volume by simp [Ω]]
    refine integral_mono_ae (integrable_const _) (integrable_varWeightedEnergyVal_val hp _) ?_
    filter_upwards [hv_ae, hp.ae_mem_Icc] with x hx hpx
    rw [hx, abs_one, Real.one_rpow, mul_one]
    exact one_div_le_one_div_of_le (hp.pMin_pos.trans_le hpx.1) hpx.2
  linarith

/-- **Nonzero subdifferential witness** on `(0, 1)` with `p(x) = 2 + sin²(x)`. -/
theorem exists_nonzero_mem_subdifferential_varWeightedEnergy_sin :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let p : ℝ → ℝ := fun x ↦ 2 + Real.sin x ^ 2
    let ν : Measure ℝ := volume.restrict (Ω : Set ℝ)
    have _ : IsFiniteMeasure ν :=
      VariableW1p.isFiniteMeasure_restrict (μ := volume) (Ω := Ω) (Metric.isBounded_Ioo 0 1)
    let hp : IsBoundedExponent p ν 2 3 := isBoundedExponent_two_add_sin_sq ν
    ∃ v f : Lp ℝ 2 ν, f ≠ 0 ∧
      f ∈ TauCeti.subdifferential (innerₗ (Lp ℝ 2 ν))
        (varWeightedEnergy hp le_rfl (fun _ ↦ 1)) v := by
  intro Ω p ν _ hp
  let f : Lp ℝ 2 ν := (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 ν).toLp (fun _ ↦ 1)
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have : (ae ν).NeBot := ae_neBot.2 fun h0 ↦ (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
      (by simpa [ν, Ω, Real.volume_Ioo] using congrArg (· (Set.Ioo (0 : ℝ) 1)) h0)
    obtain ⟨_, hx⟩ := ((MemLp.coeFn_toLp (memLp_const (1 : ℝ))).symm.trans
      (by change (f : ℝ → ℝ) =ᵐ[ν] 0; rw [hf0]; exact Lp.coeFn_zero _ _ _)).exists
    exact one_ne_zero hx
  refine ⟨VariableW1p.toL2L hp le_rfl constOneSinVarW1p, f, hf_ne, ?_⟩
  rw [mem_subdifferential_varWeightedEnergy_iff hp le_rfl aestronglyMeasurable_const
    (ae_one_mem_Icc _) zero_le_one]
  refine ⟨constOneSinVarW1p, rfl, fun w ↦ ?_⟩
  have hg_ae : (VariableW1p.gradient constOneSinVarW1p : ℝ → ℝ) =ᵐ[ν] fun _ ↦ 0 := by
    dsimp only [constOneSinVarW1p]; rw [VariableW1p.gradient_mk]
    exact VariableLp.coeFn_toVariableLp _
  have hv_ae : (VariableW1p.value constOneSinVarW1p : ℝ → ℝ) =ᵐ[ν] fun _ ↦ 1 := by
    dsimp only [constOneSinVarW1p]; rw [VariableW1p.value_mk]
    exact VariableLp.coeFn_toVariableLp _
  rw [varWeightedGradDual_apply,
    integral_congr_ae (hg_ae.mono fun _ hx ↦ by rw [hx, inner_zero_left, mul_zero]),
    integral_zero, zero_add, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv_ae, MemLp.coeFn_toLp (memLp_const (1 : ℝ)),
    VariableW1p.coeFn_toL2L hp le_rfl w] with _ hx1 hf1 hw
  rw [hx1, abs_one, Real.one_rpow, one_mul, one_mul, hf1, hw, RCLike.inner_apply, conj_trivial,
    mul_one]

/-- **Test-function subdifferential witness for constant exponent `p = 2`**: `(-Δ + I) φ` lies in
`∂(varWeightedEnergy)(φ)`. -/
theorem mem_subdifferential_varWeightedEnergy_const_two_ofTestFunction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (Ω : Opens E) [IsFiniteMeasure (μ.restrict Ω)] (φ : 𝓓(Ω, ℝ)) :
    let p : E → ℝ := fun _ ↦ 2
    have hp : IsBoundedExponent p (μ.restrict Ω) 2 2 :=
      IsBoundedExponent.const (by norm_num) (μ.restrict Ω)
    have _ := hp.isBoundedVarExponent
    TauCeti.testFunctionLp (mu := μ) 2 (-LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) φ + φ) ∈
      TauCeti.subdifferential (innerₗ (Lp ℝ 2 (μ.restrict Ω)))
        (varWeightedEnergy hp le_rfl (fun _ ↦ 1))
        (TauCeti.testFunctionLp (mu := μ) 2 φ) := by
  intro p hp _
  rw [mem_subdifferential_varWeightedEnergy_iff hp le_rfl aestronglyMeasurable_const
    (ae_one_mem_Icc _) zero_le_one]
  let ψ := VariableW1p.ofTestFunctionₗ p μ Ω φ
  let Lφ := LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) φ
  refine ⟨ψ, VariableW1p.toL2L_ofTestFunctionₗ hp le_rfl φ, fun w ↦ ?_⟩
  have hg_lhs : ∫ x in Ω, (1 : ℝ) * ‖VariableW1p.gradient ψ x‖ ^ (p x - 2) *
      ⟪VariableW1p.gradient ψ x, VariableW1p.gradient w x⟫_ℝ ∂μ =
      ∫ x, ⟪∇ (φ : E → ℝ) x, VariableW1p.gradient w x⟫_ℝ ∂μ :=
    (integral_congr_ae ((VariableW1p.gradient_ofTestFunctionₗ_ae (p := p) φ).mono fun _ hx ↦ by
      simp only [p, ψ, sub_self, Real.rpow_zero, one_mul, mul_one]; rw [hx])).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [gradient, image_eq_zero_of_notMem_tsupport
          (fun h ↦ hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ h)))])
  have hibp := TauCeti.HasWeakFDerivOn.integral_laplacian_smul_eq_neg_integral_inner
    (VariableW1p.hasWeakFDerivOn w) φ
  have hg_lap : ∫ x, ⟪∇ (φ : E → ℝ) x, VariableW1p.gradient w x⟫_ℝ ∂μ =
      ∫ x in Ω, ((-Lφ : 𝓓(Ω, ℝ)) : E → ℝ) x * VariableW1p.value w x ∂μ := by
    rw [show ∫ x, ⟪∇ (φ : E → ℝ) x, VariableW1p.gradient w x⟫_ℝ ∂μ =
        -∫ x, Laplacian.laplacian (φ : E → ℝ) x • (VariableW1p.value w : E → ℝ) x ∂μ by linarith,
      ← integral_neg]
    have hcongr : ∫ x, -(Laplacian.laplacian (φ : E → ℝ) x • (VariableW1p.value w : E → ℝ) x) ∂μ =
        ∫ x, ((-Lφ : 𝓓(Ω, ℝ)) : E → ℝ) x * VariableW1p.value w x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp [Lφ, TestFunction.laplacianCLM_apply, smul_eq_mul])
    rw [hcongr]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ((-Lφ).tsupport_subset h)),
        zero_mul]).symm
  have hv_lhs : ∫ x in Ω, |VariableW1p.value ψ x| ^ (p x - 2) *
      (VariableW1p.value ψ x * VariableW1p.value w x) ∂μ =
      ∫ x in Ω, (φ : E → ℝ) x * VariableW1p.value w x ∂μ := integral_congr_ae
    ((VariableW1p.value_ofTestFunctionₗ_ae (p := p) φ).mono fun _ hx ↦ by
      simp only [p, ψ, sub_self, Real.rpow_zero, one_mul]; rw [hx])
  have hint : ∀ g : 𝓓(Ω, ℝ),
      Integrable (fun x ↦ (g : E → ℝ) x * VariableW1p.value w x) (μ.restrict Ω) := fun g ↦
    ((Lp.memLp (TauCeti.testFunctionLp (mu := μ) 2 g)).integrable_mul
      (Lp.memLp (VariableW1p.toL2L hp le_rfl w))).congr <|
      ((TauCeti.testFunctionLp_apply_ae (mu := μ) 2 g).and
        (VariableW1p.coeFn_toL2L hp le_rfl w)).mono fun _ ⟨h1, h2⟩ ↦ congrArg₂ (· * ·) h1 h2
  rw [varWeightedGradDual_apply, hg_lhs, hg_lap, hv_lhs, ← integral_add (hint (-Lφ)) (hint φ),
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := μ) 2 (-Lφ + φ),
    VariableW1p.coeFn_toL2L hp le_rfl w] with _ h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial]; simp only [FunLike.coe_add, Pi.add_apply]; ring

/-- **Concrete Yotsutani + compact-sublevel witness on the 2D unit ball**. -/
theorem isYotsutaniPotentialFamily_and_hasCompactSublevelOnBounded_ball_sin
    {T α : ℝ} (hT : 0 < T) (hα : α ∈ Set.Icc 0 1) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 + Real.sin (x 0) ^ 2
    let D : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t _ ↦ Real.exp (-t)
    have hp : IsBoundedExponent p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) 2 3 :=
      ⟨by norm_num, by norm_num,
        (continuous_const.add ((Real.continuous_sin.comp
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).pow 2)).measurable.aemeasurable,
        Eventually.of_forall fun x ↦ ⟨by nlinarith [sq_nonneg (Real.sin (x 0))],
          by linarith [Real.sin_sq_le_one (x 0)]⟩⟩
    have _ := hp.isBoundedVarExponent
    have _ := VariableW1p.isFiniteMeasure_restrict (μ := volume) (Ω := Ω) Metric.isBounded_ball
    GradientFlow.IsYotsutaniPotentialFamily T ∅ α (varWeightedPotentialFamily hp le_rfl D) ∧
      GradientFlow.HasCompactSublevelOnBounded T ∅ (varWeightedPotentialFamily hp le_rfl D) := by
  intro Ω p D hp _ _
  have hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by norm_num) le_rfl le_rfl zero_le_one one_pos
      0).isBoundedLipschitzDomain
  have hDm : ∀ t ∈ Set.Icc 0 T \ ∅,
      AEStronglyMeasurable (D t) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hDb : ∀ t ∈ Set.Icc 0 T \ ∅, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      D t x ∈ Set.Icc (Real.exp (-T)) 1 := fun t ht ↦ Eventually.of_forall fun _ ↦
    ⟨Real.exp_le_exp.2 (neg_le_neg ht.1.2), Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1.1)⟩
  exact ⟨isYotsutaniPotentialFamily_varWeightedPotentialFamily hp le_rfl hT hα
      (Set.empty_subset _) measure_empty D hDm hDb (Real.exp_pos (-T))
      (fun _ _ _ hs ↦ Eventually.of_forall fun _ ↦ Real.exp_le_exp.2 (neg_le_neg hs.1.1)),
    hasCompactSublevelOnBounded_varWeightedPotentialFamily hΩ hp le_rfl T ∅ D hDm hDb
      (Real.exp_pos (-T))⟩

end ConcreteWitnesses

end MeasureTheory
