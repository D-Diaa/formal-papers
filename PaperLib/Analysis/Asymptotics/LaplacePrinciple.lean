/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Zero-Temperature Helmholtz Free-Energy Laplace Principle

This module develops the general zero-temperature Laplace principle for the Helmholtz free energy
`MeasureTheory.helmholtzFreeEnergy` (`PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy`) on
topological probability spaces and continuous Euclidean densities:

1. **Topological support and infimum preservation for continuous densities**: when a reference
   measure $\nu$ is positive on nonempty open sets and $g : X \to \mathbb{R}$ is continuous and
   nonnegative, the topological support of $\nu$ weighted by $g$ equals
   $\overline{\{x \mid 0 < g(x)\}}$
   (`PaperLib.MeasureTheory.support_withDensity_ofReal_of_continuous`),
   and the infimum of any continuous $F$ over that support agrees with its infimum over
   $\{x \mid 0 < g(x)\}$ (`PaperLib.MeasureTheory.sInf_image_support_withDensity_ofReal`).
2. **Nonasymptotic Laplace sandwich bounds**: for any probability measure $\mu$ whose support is
   conull ($\mu(\mathrm{supp}(\mu)^c) = 0$) and any continuous $F$ bounded below on
   $\mathrm{supp}(\mu)$, the Boltzmann factor $\exp(-\beta F)$ is $\mu$-integrable for all
   $\beta \ge 0$, and at every $\beta > 0$ and $x_0 \in \mathrm{supp}(\mu)$, $\varepsilon > 0$,
   $$\inf_{\mathrm{supp}(\mu)} F \le F_\mu(\beta, F) \le
     F(x_0) + \varepsilon - \frac{\log \mu(\{x \mid F(x) < F(x_0) + \varepsilon\})}{\beta}.$$
3. **Asymptotic and zero-temperature Laplace principles**: on any hereditarily Lindelöf (in
   particular second-countable) topological space with open sets measurable, $F_\mu(\beta, F) \to
   \inf_{\mathrm{supp}(\mu)} F$ as $\beta \to +\infty$
   (`PaperLib.MeasureTheory.tendsto_helmholtzFreeEnergy_atTop_sInf_support`), specializing to
   $F(x^*)$ at a support minimizer $x^*$, and in the temperature parametrization
   $T = \beta^{-1} \to 0^+$,
   $-T \log \int \exp(-F(x)/T)\,d\mu(x) \to \inf_{\mathrm{supp}(\mu)} F$
   (`PaperLib.MeasureTheory.tendsto_neg_mul_log_integral_exp_nhdsWithin_zero`) as well as the
   weighted Lebesgue density form on `EuclideanSpace ℝ (Fin d)`.
4. **Base-case and sharpness witnesses**: exact evaluation on Dirac measures, the standard
   Gaussian `gaussianReal 0 1` with $F(x) = x^2$ (attaining limit $0$), and a sharpness witness
   with $F(x) = -x^2$ showing that failure of boundedness below on $\mathrm{supp}(\mu)$ causes
   non-integrability of $\exp(-\beta F)$ for $\beta \ge 1/2$ and collapses `helmholtzFreeEnergy`
   to its Bochner default value $0$.

## Main declarations

- `PaperLib.MeasureTheory.support_withDensity_ofReal_of_continuous`,
  `PaperLib.MeasureTheory.sInf_image_support_withDensity_ofReal`: support and infimum
  characterization for continuous nonnegative densities.
- `PaperLib.MeasureTheory.integrable_exp_neg_mul_of_bddBelow_support`,
  `PaperLib.MeasureTheory.sInf_support_le_helmholtzFreeEnergy`,
  `PaperLib.MeasureTheory.helmholtzFreeEnergy_le_add_div_of_mem_support`: exponential integrability
  and nonasymptotic Laplace sandwich bounds.
- `PaperLib.MeasureTheory.tendsto_helmholtzFreeEnergy_atTop_sInf_support`,
  `PaperLib.MeasureTheory.tendsto_helmholtzFreeEnergy_atTop_of_min`: asymptotic Laplace principle
  as $\beta \to +\infty$.
- `PaperLib.MeasureTheory.tendsto_neg_mul_log_integral_exp_nhdsWithin_zero`,
  `PaperLib.MeasureTheory.tendsto_neg_mul_log_integral_density_exp_nhdsWithin_zero`,
  `PaperLib.MeasureTheory.tendsto_neg_mul_log_integral_density_exp_nhdsWithin_zero_pos`:
  zero-temperature Laplace principle as $T \to 0^+$ on topological probability spaces and
  Euclidean spaces.
- `PaperLib.MeasureTheory.helmholtzFreeEnergy_dirac`,
  `PaperLib.MeasureTheory.tendsto_helmholtzFreeEnergy_dirac_atTop`,
  `PaperLib.MeasureTheory.support_gaussianReal_zero_one`,
  `PaperLib.MeasureTheory.tendsto_helmholtzFreeEnergy_gaussianReal_sq`,
  `PaperLib.MeasureTheory.tendsto_neg_mul_log_integral_gaussianReal_sq`,
  `PaperLib.MeasureTheory.not_bddBelow_neg_sq_image_support_gaussianReal`,
  `PaperLib.MeasureTheory.not_integrable_exp_neg_mul_neg_sq_gaussianReal`,
  `PaperLib.MeasureTheory.helmholtzFreeEnergy_gaussianReal_neg_sq`: Dirac, Gaussian, and
  unbounded-below sharpness witnesses.

## References

- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, Springer, 2010,
  `doi:10.1007/978-3-642-03311-7`.
- P. Dupuis and R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  Wiley, 1997, `doi:10.1002/9781118165904`.
- S. R. S. Varadhan, *Asymptotic probabilities and differential equations*, Comm. Pure Appl.
  Math. 19 (1966), 261–286, `doi:10.1002/cpa.3160190303`.
- F. Rassoul-Agha and T. Seppäläinen, *A Course on Large Deviations with an Introduction to Gibbs
  Measures*, AMS, 2015, `doi:10.1090/gsm/162`.
-/

public section

open _root_.MeasureTheory Filter Set Topology
open scoped ENNReal Real

namespace PaperLib.MeasureTheory

section ContinuousDensitySupport

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For an open-positive reference measure $\nu$ and a continuous nonnegative density
$g : X \to \mathbb{R}$, the topological support of $\nu$ weighted by `ENNReal.ofReal ∘ g` equals
the closure of the positivity set `{x | 0 < g x}`. -/
theorem support_withDensity_ofReal_of_continuous {ν : Measure X} [ν.IsOpenPosMeasure]
    {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))).support = closure {x | 0 < g x} := by
  refine Measure.support_withDensity_eq_closure hg.measurable.ennreal_ofReal
    (isOpen_lt continuous_const hg) ?_
  ext x
  simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ (hg0 x).lt_of_ne' fun h0 ↦ h h0.le, fun h ↦ h.not_ge⟩

/-- Under the hypotheses of `PaperLib.MeasureTheory.support_withDensity_ofReal_of_continuous`, for
any continuous function $F : X \to \mathbb{R}$ that is bounded below on `{x | 0 < g x}` (assumed
nonempty), the infimum of $F$ over the support of the weighted measure coincides with the infimum
of $F$ over `{x | 0 < g x}`. -/
theorem sInf_image_support_withDensity_ofReal {ν : Measure X} [ν.IsOpenPosMeasure]
    {g F : X → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (hF : Continuous F)
    (hne : {x | 0 < g x}.Nonempty) (hbdd : BddBelow (F '' {x | 0 < g x})) :
    sInf (F '' (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))).support) =
      sInf (F '' {x | 0 < g x}) := by
  rw [support_withDensity_ofReal_of_continuous hg hg0]
  set S : Set X := {x | 0 < g x}
  set m : ℝ := sInf (F '' S)
  have hS_ge : S ⊆ {x | m ≤ F x} := fun x hx ↦ csInf_le hbdd (mem_image_of_mem F hx)
  have hcl_ge : ∀ x ∈ closure S, m ≤ F x :=
    closure_minimal hS_ge (isClosed_le continuous_const hF)
  have hbdd_cl : BddBelow (F '' closure S) :=
    ⟨m, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hcl_ge x hx⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf hbdd_cl (hne.image F) (image_mono subset_closure)
  · exact le_csInf (hne.closure.image F) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hcl_ge x hx

end ContinuousDensitySupport

section SandwichBounds

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
private lemma support_nonempty_of_compl_eq_zero {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : μ (μ.support)ᶜ = 0) : μ.support.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h1 : μ (μ.support)ᶜ = 1 := by simp [hemp]
  rw [hsupp] at h1
  exact zero_ne_one h1

/-- Against a probability measure $\mu$ whose support is conull ($\mu(\mathrm{supp}(\mu)^c) = 0$),
the Boltzmann factor $x \mapsto \exp(-\beta F(x))$ is $\mu$-integrable for every $\beta \ge 0$ and
every continuous $F : X \to \mathbb{R}$ that is bounded below on `μ.support`. -/
theorem integrable_exp_neg_mul_of_bddBelow_support {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : μ (μ.support)ᶜ = 0) {β : ℝ} (hβ : 0 ≤ β) {F : X → ℝ} (hF : Continuous F)
    (hbdd : BddBelow (F '' μ.support)) :
    Integrable (fun x ↦ Real.exp (-(β * F x))) μ := by
  obtain ⟨m, hm⟩ := hbdd
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.exp (-(β * F x))) μ :=
    (Real.continuous_exp.comp (continuous_const.mul hF).neg).measurable.aestronglyMeasurable
  refine Integrable.of_bound hmeas (Real.exp (-(β * m))) ?_
  filter_upwards [mem_ae_iff.mpr hsupp] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (hm (mem_image_of_mem F hx)) hβ

/-- **Lower Laplace sandwich bound**: for a probability measure $\mu$ with conull support,
$\beta > 0$, and continuous $F : X \to \mathbb{R}$ bounded below on `μ.support`,
`sInf (F '' μ.support) ≤ helmholtzFreeEnergy μ β F`. -/
theorem sInf_support_le_helmholtzFreeEnergy {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : μ (μ.support)ᶜ = 0) {β : ℝ} (hβ : 0 < β) {F : X → ℝ} (hF : Continuous F)
    (hbdd : BddBelow (F '' μ.support)) :
    sInf (F '' μ.support) ≤ helmholtzFreeEnergy μ β F := by
  set m : ℝ := sInf (F '' μ.support)
  have hZ : Integrable (fun x ↦ Real.exp (-(β * F x))) μ :=
    integrable_exp_neg_mul_of_bddBelow_support hsupp hβ.le hF hbdd
  have hbound : (fun x ↦ Real.exp (-(β * F x))) ≤ᵐ[μ] fun _ ↦ Real.exp (-(β * m)) := by
    filter_upwards [mem_ae_iff.mpr hsupp] with x hx
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd (mem_image_of_mem F hx)) hβ.le
  have hint_le : gibbsPartition μ β F ≤ Real.exp (-(β * m)) := by
    rw [gibbsPartition_def]
    calc
      ∫ x, Real.exp (-(β * F x)) ∂μ ≤ ∫ _, Real.exp (-(β * m)) ∂μ :=
        integral_mono_ae hZ (integrable_const _) hbound
      _ = Real.exp (-(β * m)) := by simp
  have hlog : logPartition μ β F ≤ -(β * m) := by
    rw [logPartition_def, ← Real.log_exp (-(β * m))]
    exact Real.log_le_log (gibbsPartition_pos hZ) hint_le
  rw [helmholtzFreeEnergy_def, le_div_iff₀ hβ]
  linarith

/-- **Upper Laplace sandwich bound**: for a probability measure $\mu$ with conull support,
$\beta > 0$, continuous $F : X \to \mathbb{R}$ bounded below on `μ.support`,
$x_0 \in \mu.\mathrm{support}$, and $\varepsilon > 0$,
`helmholtzFreeEnergy μ β F ≤ F x₀ + ε - Real.log (μ.real {x | F x < F x₀ + ε}) / β`. -/
theorem helmholtzFreeEnergy_le_add_div_of_mem_support {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : μ (μ.support)ᶜ = 0) {β : ℝ} (hβ : 0 < β) {F : X → ℝ} (hF : Continuous F)
    (hbdd : BddBelow (F '' μ.support)) {x₀ : X} (hx₀ : x₀ ∈ μ.support) {ε : ℝ} (hε : 0 < ε) :
    helmholtzFreeEnergy μ β F ≤
      F x₀ + ε - Real.log (μ.real {x | F x < F x₀ + ε}) / β := by
  set U : Set X := {x | F x < F x₀ + ε}
  have hU_open : IsOpen U := isOpen_lt hF continuous_const
  have hx₀U : x₀ ∈ U := lt_add_of_pos_right (F x₀) hε
  have hμU_pos : 0 < μ U := (Measure.mem_support_iff_forall x₀).mp hx₀ U (hU_open.mem_nhds hx₀U)
  have hμU_real_pos : 0 < μ.real U := ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μ U)
  have hZ : Integrable (fun x ↦ Real.exp (-(β * F x))) μ :=
    integrable_exp_neg_mul_of_bddBelow_support hsupp hβ.le hF hbdd
  have hset_le : μ.real U * Real.exp (-(β * (F x₀ + ε))) ≤ gibbsPartition μ β F := by
    calc
      μ.real U * Real.exp (-(β * (F x₀ + ε)))
          = ∫ _ in U, Real.exp (-(β * (F x₀ + ε))) ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in U, Real.exp (-(β * F x)) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ U))
            hZ.integrableOn hU_open.measurableSet fun x hx ↦ ?_
          rw [Real.exp_le_exp, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left (le_of_lt hx) hβ.le
      _ ≤ ∫ x, Real.exp (-(β * F x)) ∂μ :=
          setIntegral_le_integral hZ (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ = gibbsPartition μ β F := (gibbsPartition_def μ β F).symm
  have hlog : Real.log (μ.real U) - β * (F x₀ + ε) ≤ logPartition μ β F := by
    have h1 := Real.log_le_log (mul_pos hμU_real_pos (Real.exp_pos _)) hset_le
    rw [Real.log_mul hμU_real_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← logPartition_def] at h1
    linarith
  rw [helmholtzFreeEnergy_def, div_le_iff₀ hβ, sub_mul, div_mul_cancel₀ _ hβ.ne']
  linarith

end SandwichBounds

section LaplacePrinciple

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma tendsto_helmholtzFreeEnergy_atTop_of_compl_support {μ : Measure X}
    [IsProbabilityMeasure μ] (hsupp : μ (μ.support)ᶜ = 0) {F : X → ℝ} (hF : Continuous F)
    (hbdd : BddBelow (F '' μ.support)) :
    Tendsto (fun β : ℝ ↦ helmholtzFreeEnergy μ β F) atTop (𝓝 (sInf (F '' μ.support))) := by
  set m : ℝ := sInf (F '' μ.support)
  have hne : (F '' μ.support).Nonempty := (support_nonempty_of_compl_eq_zero hsupp).image F
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact ha.trans_le (sInf_support_le_helmholtzFreeEnergy hsupp hβ hF hbdd)
  · set δ : ℝ := (b - m) / 3
    have hδ_eq : δ = (b - m) / 3 := rfl
    have hδ : 0 < δ := by rw [hδ_eq]; linarith
    have hm_lt : m < m + δ := lt_add_of_pos_right m hδ
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := exists_lt_of_csInf_lt hne hm_lt
    have hupper_lim : F x₀ + δ < b := by linarith
    have hlim : Tendsto (fun β : ℝ ↦
        F x₀ + δ - Real.log (μ.real {x | F x < F x₀ + δ}) / β) atTop (𝓝 (F x₀ + δ)) := by
      simpa only [sub_zero, id_eq] using
        (tendsto_const_nhds (x := F x₀ + δ)).sub
          ((tendsto_const_nhds (x := Real.log (μ.real {x | F x < F x₀ + δ}))).div_atTop
            tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds hupper_lim)] with β hβ hupper
    exact (helmholtzFreeEnergy_le_add_div_of_mem_support hsupp hβ hF hbdd hx₀ hδ).trans_lt hupper

/-- **Asymptotic Helmholtz free-energy Laplace principle**: on a hereditarily Lindelöf (e.g.
second-countable) topological measurable space with open sets measurable, for any probability
measure $\mu$ and continuous $F : X \to \mathbb{R}$ bounded below on `μ.support`,
`helmholtzFreeEnergy μ β F` converges to `sInf (F '' μ.support)` as $\beta \to +\infty$. -/
theorem tendsto_helmholtzFreeEnergy_atTop_sInf_support [HereditarilyLindelofSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ} (hF : Continuous F)
    (hbdd : BddBelow (F '' μ.support)) :
    Tendsto (fun β : ℝ ↦ helmholtzFreeEnergy μ β F) atTop (𝓝 (sInf (F '' μ.support))) :=
  tendsto_helmholtzFreeEnergy_atTop_of_compl_support Measure.measure_compl_support hF hbdd

/-- **Asymptotic Laplace principle at a support minimizer**: when $x^* \in \mu.\mathrm{support}$
minimizes $F$ on `μ.support`, `helmholtzFreeEnergy μ β F` converges to $F(x^*)$ as
$\beta \to +\infty$. -/
theorem tendsto_helmholtzFreeEnergy_atTop_of_min [HereditarilyLindelofSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ} (hF : Continuous F)
    {xStar : X} (hxStar : xStar ∈ μ.support) (hmin : ∀ x ∈ μ.support, F xStar ≤ F x) :
    Tendsto (fun β : ℝ ↦ helmholtzFreeEnergy μ β F) atTop (𝓝 (F xStar)) := by
  have hbdd : BddBelow (F '' μ.support) := ⟨F xStar, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hmin x hx⟩
  have hsInf : sInf (F '' μ.support) = F xStar :=
    le_antisymm (csInf_le hbdd (mem_image_of_mem F hxStar))
      (le_csInf ⟨F xStar, mem_image_of_mem F hxStar⟩ fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hmin x hx)
  rw [← hsInf]
  exact tendsto_helmholtzFreeEnergy_atTop_sInf_support hF hbdd

/-- **Zero-temperature Helmholtz free-energy Laplace principle** ($T \to 0^+$): on a hereditarily
Lindelöf topological measurable space with open sets measurable, for any probability measure $\mu$
and continuous $F : X \to \mathbb{R}$ bounded below on `μ.support`,
`-T * Real.log (∫ x, Real.exp (-(F x / T)) ∂μ)` converges to `sInf (F '' μ.support)` as
$T \to 0^+$. -/
theorem tendsto_neg_mul_log_integral_exp_nhdsWithin_zero [HereditarilyLindelofSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ} (hF : Continuous F)
    (hbdd : BddBelow (F '' μ.support)) :
    Tendsto (fun T : ℝ ↦ -T * Real.log (∫ x, Real.exp (-(F x / T)) ∂μ))
      (𝓝[>] 0) (𝓝 (sInf (F '' μ.support))) := by
  have hβ : Tendsto (fun T : ℝ ↦ helmholtzFreeEnergy μ T⁻¹ F) (𝓝[>] 0)
      (𝓝 (sInf (F '' μ.support))) :=
    (tendsto_helmholtzFreeEnergy_atTop_sInf_support hF hbdd).comp tendsto_inv_nhdsGT_zero
  refine hβ.congr' (eventually_mem_nhdsWithin.mono fun T _ ↦ ?_)
  dsimp only
  rw [helmholtzFreeEnergy_def, logPartition_def, gibbsPartition_def]
  have hdiv : (fun x ↦ Real.exp (-(T⁻¹ * F x))) = fun x ↦ Real.exp (-(F x / T)) := by
    ext x
    rw [div_eq_inv_mul]
  rw [hdiv, div_inv_eq_mul]
  ring

end LaplacePrinciple

section EuclideanDensity

private lemma isProbabilityMeasure_withDensity_ofReal_of_integral_eq_one {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∫ x, g x = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  have hg_int : Integrable g volume := by
    by_contra hnot
    rw [integral_undef hnot] at hg1
    exact zero_ne_one hg1
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg0), hg1,
    ENNReal.ofReal_one]

/-- **Zero-temperature Laplace principle for continuous Euclidean densities**: for a continuous
probability density $g : \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d) \to \mathbb{R}$
with $g \ge 0$ and $\int g = 1$, and any continuous $F$ bounded below on the support of
`volume.withDensity (fun x ↦ ENNReal.ofReal (g x))`, the rescaled free energy
`-T * Real.log (∫ x, g x * Real.exp (-(F x / T)))` converges as $T \to 0^+$ to the infimum of $F$
over that support. -/
theorem tendsto_neg_mul_log_integral_density_exp_nhdsWithin_zero {d : ℕ}
    {g F : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x = 1) (hF : Continuous F)
    (hbdd : BddBelow (F '' (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))).support)) :
    Tendsto (fun T : ℝ ↦ -T * Real.log (∫ x, g x * Real.exp (-(F x / T))))
      (𝓝[>] 0)
      (𝓝 (sInf (F '' (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))).support))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_ofReal_of_integral_eq_one hg0 hg1
  have hlim := tendsto_neg_mul_log_integral_exp_nhdsWithin_zero (μ := μ) hF hbdd
  refine hlim.congr fun T ↦ ?_
  have hint : ∫ x, Real.exp (-(F x / T)) ∂μ = ∫ x, g x * Real.exp (-(F x / T)) := by
    rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg0 x), smul_eq_mul]
  rw [hint]

/-- **Zero-temperature Laplace principle over the positivity locus of a continuous Euclidean
density**: under the hypotheses of
`PaperLib.MeasureTheory.tendsto_neg_mul_log_integral_density_exp_nhdsWithin_zero`, if $F$ is
bounded below on `{x | 0 < g x}`, then `-T * Real.log (∫ x, g x * Real.exp (-(F x / T)))`
converges as $T \to 0^+$ to `sInf (F '' {x | 0 < g x})`. -/
theorem tendsto_neg_mul_log_integral_density_exp_nhdsWithin_zero_pos {d : ℕ}
    {g F : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x = 1) (hF : Continuous F) (hbdd : BddBelow (F '' {x | 0 < g x})) :
    Tendsto (fun T : ℝ ↦ -T * Real.log (∫ x, g x * Real.exp (-(F x / T))))
      (𝓝[>] 0) (𝓝 (sInf (F '' {x | 0 < g x}))) := by
  have hne : {x | 0 < g x}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hg_zero : g = 0 := funext fun x ↦ by
      have hnot : ¬ (0 < g x) := by
        intro hx
        have hmem : x ∈ ({x | 0 < g x} : Set (EuclideanSpace ℝ (Fin d))) := hx
        rw [hemp] at hmem
        exact hmem
      exact le_antisymm (not_lt.mp hnot) (hg0 x)
    simp [hg_zero] at hg1
  have hEq : sInf (F '' (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))).support) =
      sInf (F '' {x | 0 < g x}) :=
    sInf_image_support_withDensity_ofReal hg hg0 hF hne hbdd
  have hbdd_supp :
      BddBelow (F '' (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))).support) := by
    rw [support_withDensity_ofReal_of_continuous hg hg0]
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m, fun _ ⟨x, hx, hxEq⟩ ↦ hxEq ▸ ?_⟩
    exact closure_minimal (fun y hy ↦ hm (mem_image_of_mem F hy))
      (isClosed_le continuous_const hF) hx
  rw [← hEq]
  exact tendsto_neg_mul_log_integral_density_exp_nhdsWithin_zero hg hg0 hg1 hF hbdd_supp

end EuclideanDensity

section Witnesses

/-- **Dirac free-energy identity**: for any point $x_0 \in X$, $\beta \ne 0$, and continuous
$F : X \to \mathbb{R}$, the Helmholtz free energy with respect to `Measure.dirac x₀` equals
$F(x_0)$ identically. -/
theorem helmholtzFreeEnergy_dirac {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) {β : ℝ} (hβ : β ≠ 0) {F : X → ℝ} (hF : Continuous F) :
    helmholtzFreeEnergy (Measure.dirac x₀) β F = F x₀ := by
  have hmeas : Measurable fun x ↦ Real.exp (-(β * F x)) :=
    (Real.continuous_exp.comp (continuous_const.mul hF).neg).measurable
  have hZ : gibbsPartition (Measure.dirac x₀) β F = Real.exp (-(β * F x₀)) := by
    rw [gibbsPartition_def, integral_dirac' _ x₀ hmeas.stronglyMeasurable]
  rw [helmholtzFreeEnergy_def, logPartition_def, hZ, Real.log_exp]
  field_simp

/-- **Dirac zero-temperature limit**: for any point $x_0 \in X$ and continuous
$F : X \to \mathbb{R}$, `helmholtzFreeEnergy (Measure.dirac x₀) β F` converges to $F(x_0)$ as
$\beta \to +\infty$. -/
theorem tendsto_helmholtzFreeEnergy_dirac_atTop {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) {F : X → ℝ} (hF : Continuous F) :
    Tendsto (fun β : ℝ ↦ helmholtzFreeEnergy (Measure.dirac x₀) β F) atTop (𝓝 (F x₀)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with β hβ
  exact (helmholtzFreeEnergy_dirac x₀ hβ hF).symm

/-- The standard real Gaussian `ProbabilityTheory.gaussianReal 0 1` has full topological support
`Set.univ`. -/
theorem support_gaussianReal_zero_one :
    (ProbabilityTheory.gaussianReal 0 1).support = Set.univ := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hcont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    fun_prop
  have hpos : ∀ x : ℝ, 0 < ProbabilityTheory.gaussianPDFReal 0 1 x := fun x ↦
    ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero
  have hsupp := support_withDensity_ofReal_of_continuous (ν := volume) hcont fun x ↦ (hpos x).le
  have hset : {x : ℝ | 0 < ProbabilityTheory.gaussianPDFReal 0 1 x} = Set.univ := by
    ext x
    simp [hpos x]
  simpa [ProbabilityTheory.gaussianPDF_def, hset] using hsupp

/-- **Gaussian quadratic base-case witness ($\beta \to +\infty$)**: for `gaussianReal 0 1` and
$F(x) = x^2$, the Helmholtz free energy converges to $0 = \inf_{x \in \mathbb{R}} x^2$ as
$\beta \to +\infty$. -/
theorem tendsto_helmholtzFreeEnergy_gaussianReal_sq :
    Tendsto (fun β : ℝ ↦ helmholtzFreeEnergy (ProbabilityTheory.gaussianReal 0 1) β (· ^ 2))
      atTop (𝓝 0) := by
  have hx₀ : (0 : ℝ) ∈ (ProbabilityTheory.gaussianReal 0 1).support := by
    rw [support_gaussianReal_zero_one]
    exact mem_univ 0
  simpa using tendsto_helmholtzFreeEnergy_atTop_of_min (μ := ProbabilityTheory.gaussianReal 0 1)
    (continuous_pow 2) hx₀ fun x _ ↦ by simpa using sq_nonneg x

/-- **Gaussian quadratic base-case witness ($T \to 0^+$)**: for `gaussianReal 0 1` and
$F(x) = x^2$, `-T * Real.log (∫ x, Real.exp (-(x ^ 2 / T)) ∂gaussianReal 0 1)` converges to $0$
as $T \to 0^+$. -/
theorem tendsto_neg_mul_log_integral_gaussianReal_sq :
    Tendsto (fun T : ℝ ↦
        -T * Real.log (∫ x, Real.exp (-(x ^ 2 / T)) ∂ProbabilityTheory.gaussianReal 0 1))
      (𝓝[>] 0) (𝓝 0) := by
  have hbdd :
      BddBelow ((fun x : ℝ ↦ x ^ 2) '' (ProbabilityTheory.gaussianReal 0 1).support) :=
    ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ sq_nonneg _⟩
  have hsInf :
      sInf ((fun x : ℝ ↦ x ^ 2) '' (ProbabilityTheory.gaussianReal 0 1).support) = 0 := by
    refine le_antisymm ?_ (le_csInf ⟨0, 0, by simp [support_gaussianReal_zero_one]⟩
      fun _ ⟨_, _, hx⟩ ↦ hx ▸ sq_nonneg _)
    exact csInf_le hbdd ⟨0, by simp [support_gaussianReal_zero_one], by norm_num⟩
  simpa [hsInf] using tendsto_neg_mul_log_integral_exp_nhdsWithin_zero
    (μ := ProbabilityTheory.gaussianReal 0 1) (continuous_pow 2) hbdd

/-- **Unbounded-below sharpness witness (failure of lower boundedness)**: for `gaussianReal 0 1`
and $F(x) = -x^2$, the image of `(gaussianReal 0 1).support` under $F$ is not bounded below. -/
theorem not_bddBelow_neg_sq_image_support_gaussianReal :
    ¬ BddBelow ((fun x : ℝ ↦ -(x ^ 2)) '' (ProbabilityTheory.gaussianReal 0 1).support) := by
  rw [support_gaussianReal_zero_one, image_univ]
  rintro ⟨m, hm⟩
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (max (-m) 1)
  have hm_lt : -m < (n : ℝ) := lt_of_le_of_lt (le_max_left (-m) 1) hn
  have h1_lt : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right (-m) 1) hn
  have h1 : m ≤ -((n : ℝ) ^ 2) := hm ⟨n, rfl⟩
  have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  linarith

/-- **Unbounded-below sharpness witness (loss of exponential integrability)**: for
`gaussianReal 0 1` and $F(x) = -x^2$, the Boltzmann factor $\exp(-\beta(-x^2)) = \exp(\beta x^2)$
fails to be integrable for every $\beta \ge 1/2$. -/
theorem not_integrable_exp_neg_mul_neg_sq_gaussianReal {β : ℝ} (hβ : (1 / 2 : ℝ) ≤ β) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (-(β * -(x ^ 2))))
      (ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ProbabilityTheory.gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul₀'
      (ProbabilityTheory.measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  intro hint
  have h_eq : (fun x : ℝ ↦ (ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x)).toReal •
      Real.exp (-(β * -(x ^ 2)))) =
      fun x : ℝ ↦ (√(2 * π * (1 : NNReal)))⁻¹ * Real.exp (-((1 / 2 - β) * x ^ 2)) := by
    ext x
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x), smul_eq_mul,
      ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  rw [h_eq] at hint
  have hconst_pos : 0 < √(2 * π * (1 : NNReal)) := by positivity
  have h_eq' : (fun x : ℝ ↦
      √(2 * π * (1 : NNReal)) * ((√(2 * π * (1 : NNReal)))⁻¹ *
        Real.exp (-((1 / 2 - β) * x ^ 2)))) =
      fun x : ℝ ↦ Real.exp (-((1 / 2 - β) * x ^ 2)) := by
    ext x
    rw [← mul_assoc, mul_inv_cancel₀ hconst_pos.ne', one_mul]
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-((1 / 2 - β) * x ^ 2))) volume := by
    have hmul := hint.const_mul (√(2 * π * (1 : NNReal)))
    exact h_eq' ▸ hmul
  have hint_exp' : Integrable (fun x : ℝ ↦ Real.exp (-((1 / 2 : ℝ) - β) * x ^ 2)) volume := by
    simpa only [neg_mul] using hint_exp
  have hpos : 0 < (1 / 2 : ℝ) - β := integrable_exp_neg_mul_sq_iff.mp hint_exp'
  linarith

/-- **Unbounded-below sharpness witness (collapse to Bochner default $0$)**: for `gaussianReal 0 1`
and $F(x) = -x^2$, `helmholtzFreeEnergy` collapses to $0$ for every $\beta \ge 1/2$, failing the
Laplace lower bound whenever $F$ is unbounded below on the support. -/
theorem helmholtzFreeEnergy_gaussianReal_neg_sq {β : ℝ} (hβ : (1 / 2 : ℝ) ≤ β) :
    helmholtzFreeEnergy (ProbabilityTheory.gaussianReal 0 1) β (fun x ↦ -(x ^ 2)) = 0 := by
  rw [helmholtzFreeEnergy_def, logPartition_def,
    gibbsPartition_of_not_integrable (not_integrable_exp_neg_mul_neg_sq_gaussianReal hβ),
    Real.log_zero, neg_zero, zero_div]

end Witnesses

end PaperLib.MeasureTheory
