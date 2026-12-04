/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Normalized Total Variation, GOE Normalization, Rescaled Wishart, and Bipartite Wishart Laws

This module develops normalized total variation distance `PaperLib.ProbabilityTheory.probTvDist`
(taking values in `[0, 1]` on probability measures, together with its eventwise characterization,
conditioning identity, Markov-kernel mixture and data-processing inequalities, density `L¹`
formula, Pinsker's inequality, and univariate Gaussian Kullback–Leibler divergence), followed by
the unscaled real symmetric GOE `PaperLib.ProbabilityTheory.unscaledGoeLaw`, the centered
`√n`-rescaled Gaussian Wishart law `PaperLib.ProbabilityTheory.rescaledWishartLaw`, and the
bipartite Wishart cross-product law `PaperLib.ProbabilityTheory.bipartiteWishartProdLaw` (the
`d × d` cross-product `n⁻¹/² Xᵀ Y` of two independent `n × d` standard Gaussian matrices). All
results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.probTvDist`: normalized total variation distance `tvDist μ ν / 2`.
* `PaperLib.ProbabilityTheory.unscaledGoeLaw`: unscaled real symmetric GOE ensemble `(A + Aᵀ) / √2`
  for `A ~ ginibreReal d d`, with diagonal variance `2` and off-diagonal variance `1`.
* `PaperLib.ProbabilityTheory.rescaledWishartLaw`: centered `√n`-rescaled Wishart ensemble
  `n⁻¹/² (Xᵀ X - n I_d)` for `X ~ ginibreReal n d`.
* `PaperLib.ProbabilityTheory.bipartiteWishartProdLaw`: bipartite Wishart cross-product ensemble
  `n⁻¹/² Xᵀ Y` for independent `X, Y ~ ginibreReal n d`.

## Main results

* `PaperLib.ProbabilityTheory.probTvDist_le_iff`,
  `PaperLib.ProbabilityTheory.probTvDist_cond_self`,
  `PaperLib.ProbabilityTheory.probTvDist_bind_le_integral_of_le`,
  `PaperLib.ProbabilityTheory.probTvDist_bind_bind_le`,
  `PaperLib.ProbabilityTheory.probTvDist_withDensity_eq_half_integral_abs_sub`,
  `PaperLib.ProbabilityTheory.probTvDist_le_sqrt_half_klDiv`,
  `PaperLib.ProbabilityTheory.toReal_klDiv_gaussianReal`,
  `PaperLib.ProbabilityTheory.probTvDist_gaussianReal_same_var_le`: metric, eventwise, mixture,
  data-processing, density, Pinsker, and univariate Gaussian KL/TV properties of `probTvDist`.
* `PaperLib.ProbabilityTheory.unscaledGoeLaw_map_conj_orthogonal`,
  `PaperLib.ProbabilityTheory.hasLaw_apply_self_unscaledGoeLaw`,
  `PaperLib.ProbabilityTheory.hasLaw_apply_ne_unscaledGoeLaw`,
  `PaperLib.ProbabilityTheory.unscaledGoeLaw_det_one_add_eq_zero_fin_two`: orthogonal invariance,
  entry laws, and nonsingularity of `W + I_2` under `unscaledGoeLaw`.
* `PaperLib.ProbabilityTheory.rescaledWishartLaw_eq_map_wishartGramMeasure`,
  `PaperLib.ProbabilityTheory.map_eval_rescaledWishartLaw_fin_one`,
  `PaperLib.ProbabilityTheory.rescaledWishartLaw_map_conj_orthogonal`: Wishart–Gram bridge,
  `d = 1` chi-squared representation, and orthogonal invariance of `rescaledWishartLaw`.
* `PaperLib.ProbabilityTheory.probTvDist_bipartiteWishartProdLaw_ginibreReal_fin_one_le`,
  `PaperLib.ProbabilityTheory.tendsto_probTvDist_bipartiteWishartProdLaw_ginibreReal_fin_one`,
  `PaperLib.ProbabilityTheory.probTvDist_bipartiteWishartProdLaw_ginibreReal_one_two`: quantitative
  `d = 1` convergence rate `2 √(2 / n)` and `(n = 1, d = 2)` rank-deficiency separation `= 1`.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025.
* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Normalized Total Variation Distance and Univariate Gaussian KL Divergence -/

section NormalizedTotalVariation

/-- Normalized total variation distance `d_TV(μ, ν) = tvDist μ ν / 2` between measures, taking
values in `[0, 1]` on probability measures. -/
def probTvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ := tvDist μ ν / 2

/-- Normalized total variation distance from a measure to itself vanishes. -/
@[simp]
theorem probTvDist_self {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    probTvDist μ μ = 0 := by simp [probTvDist]

/-- Symmetry of `probTvDist`. -/
theorem probTvDist_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    probTvDist μ ν = probTvDist ν μ := by rw [probTvDist, probTvDist, tvDist_comm]

/-- Nonnegativity of `probTvDist`. -/
theorem probTvDist_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ probTvDist μ ν := div_nonneg tvDist_nonneg zero_le_two

/-- Triangle inequality for `probTvDist` whenever the intermediate measure `ν` is finite. -/
theorem probTvDist_triangle {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsFiniteMeasure ν] :
    probTvDist μ ρ ≤ probTvDist μ ν + probTvDist ν ρ := by
  rw [probTvDist, probTvDist, probTvDist, ← add_div]
  exact div_le_div_of_nonneg_right (tvDist_triangle μ ν ρ) zero_le_two

/-- On probability measures, `probTvDist μ ν ≤ 1`. -/
theorem probTvDist_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : probTvDist μ ν ≤ 1 := by
  have hle : etvDist μ ν ≤ 2 := by
    calc etvDist μ ν ≤ μ univ + ν univ := etvDist_le_add
      _ = 2 := by simp [one_add_one_eq_two]
  have hreal : tvDist μ ν ≤ 2 := by
    simpa [tvDist] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hle
  rw [probTvDist]; linarith

/-- Eventwise upper bound: for probability measures `μ, ν` and any measurable set `s`,
`|μ.real s - ν.real s| ≤ probTvDist μ ν`. -/
theorem abs_measureReal_sub_le_probTvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ probTvDist μ ν := by
  have hmass : μ univ = ν univ := by simp
  have h1 : ∀ (ρ σ : Measure α) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ],
      ρ univ = σ univ → ρ.real s - σ.real s ≤ tvDist ρ σ / 2 := by
    intro ρ σ _ _ hm
    have heq : 2 * (etvDist ρ σ / 2) = etvDist ρ σ :=
      ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
    have hle := ((etvDist_le_two_mul_iff hm).mp (le_of_eq heq.symm)) s hs
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top σ s, ENNReal.div_ne_top (etvDist_ne_top ρ σ) two_ne_zero⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top σ s)
      (ENNReal.div_ne_top (etvDist_ne_top ρ σ) two_ne_zero),
      ENNReal.toReal_div, ENNReal.toReal_ofNat] at hr
    change ρ.real s ≤ σ.real s + tvDist ρ σ / 2 at hr
    linarith
  rw [probTvDist, abs_le]
  exact ⟨by linarith [h1 ν μ hmass.symm, tvDist_comm ν μ], h1 μ ν hmass⟩

/-- Eventwise characterization of `probTvDist μ ν ≤ c` (`0 ≤ c`) on probability measures. -/
theorem probTvDist_le_iff {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c) :
    probTvDist μ ν ≤ c ↔ ∀ s, MeasurableSet s → |μ.real s - ν.real s| ≤ c := by
  refine ⟨fun h s hs ↦ (abs_measureReal_sub_le_probTvDist μ ν hs).trans h, fun h ↦ ?_⟩
  have hmass : μ univ = ν univ := by simp
  have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
    refine (etvDist_le_two_mul_iff hmass).mpr fun s hs ↦ ?_
    have hs_le : μ.real s ≤ ν.real s + c := by linarith [(abs_le.mp (h s hs)).2]
    rw [← ofReal_measureReal (measure_ne_top μ s), ← ofReal_measureReal (measure_ne_top ν s),
      ← ENNReal.ofReal_add measureReal_nonneg hc]
    exact ENNReal.ofReal_le_ofReal hs_le
  have htv : tvDist μ ν ≤ 2 * c := by
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      hetv
    simpa [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using hr
  rw [probTvDist]
  linarith

/-- Pushforward contraction (data processing inequality) for `probTvDist` under measurable maps. -/
theorem probTvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) {f : α → β} (hf : Measurable f) :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  rw [probTvDist, probTvDist]
  exact div_le_div_of_nonneg_right (tvDist_map_le μ ν hf) zero_le_two

/-- Invariance of `probTvDist` under measurable equivalences. -/
theorem probTvDist_map_eq_of_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) :
    probTvDist (μ.map e) (ν.map e) = probTvDist μ ν := by
  rw [probTvDist, probTvDist, e.tvDist_map]

/-- Conditioning identity for `probTvDist`: for a probability measure `μ` and measurable event `s`
with `μ s ≠ 0`, `probTvDist (μ[|s]) μ = 1 - μ.real s`. -/
theorem probTvDist_cond_self {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) (hne : μ s ≠ 0) :
    probTvDist (μ[|s]) μ = 1 - μ.real s := by
  have : IsProbabilityMeasure (μ[|s]) := cond_isProbabilityMeasure hne
  apply le_antisymm
  · refine (probTvDist_le_iff (sub_nonneg.mpr measureReal_le_one)).mpr fun t ht ↦ ?_
    have hp_pos : 0 < μ.real s := ENNReal.toReal_pos hne (measure_ne_top μ s)
    have hp_le : μ.real s ≤ 1 := measureReal_le_one
    have hcond_eq : (μ[|s]).real t = (μ.real (s ∩ t)) / μ.real s := by
      rw [Measure.real, cond_apply hs μ t, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← Measure.real, ← Measure.real, div_eq_inv_mul]
    have hsplit : μ.real t = μ.real (s ∩ t) + μ.real (sᶜ ∩ t) := by
      have hdisj : Disjoint (s ∩ t) (sᶜ ∩ t) :=
        Disjoint.mono inf_le_left inf_le_left disjoint_compl_right
      have hunion : (s ∩ t) ∪ (sᶜ ∩ t) = t := by
        ext x; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
      rw [← measureReal_union hdisj (hs.compl.inter ht), hunion]
    have h1 : μ.real (s ∩ t) ≤ μ.real s := measureReal_mono inter_subset_left
    have h2 : μ.real (sᶜ ∩ t) ≤ 1 - μ.real s := by
      have hsc : μ.real sᶜ = 1 - μ.real s := probReal_compl_eq_one_sub hs
      exact (measureReal_mono inter_subset_left).trans_eq hsc
    rw [hcond_eq, abs_le]
    constructor
    · have hge : μ.real (s ∩ t) ≤ (μ.real (s ∩ t)) / μ.real s :=
        le_div_self measureReal_nonneg hp_pos hp_le
      linarith
    · have hdiv_le : (μ.real (s ∩ t)) / μ.real s - μ.real (s ∩ t) ≤ 1 - μ.real s := by
        have hnum : (μ.real (s ∩ t)) / μ.real s - μ.real (s ∩ t) =
            (μ.real (s ∩ t) * (1 - μ.real s)) / μ.real s := by
          field_simp [hp_pos.ne']
        rw [hnum, div_le_iff₀ hp_pos]
        exact (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hp_le)).trans_eq (mul_comm _ _)
      have hnn : 0 ≤ μ.real (sᶜ ∩ t) := measureReal_nonneg
      linarith
  · have hge := abs_measureReal_sub_le_probTvDist (μ[|s]) μ hs
    have hcond_s : (μ[|s]).real s = 1 := by
      rw [Measure.real, cond_apply hs μ s, Set.inter_self,
        ENNReal.inv_mul_cancel hne (measure_ne_top μ s), ENNReal.toReal_one]
    rw [hcond_s, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)] at hge
    exact hge

/-- Convexity of `probTvDist` under Markov-kernel mixtures: if `probTvDist (κ x) ν ≤ g x`
pointwise for an integrable nonnegative `g`, then `probTvDist (κ ∘ₘ μ) ν ≤ ∫ x, g x ∂μ`. -/
theorem probTvDist_bind_le_integral_of_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν] {g : α → ℝ}
    (hg_int : Integrable g μ) (hg_nn : ∀ x, 0 ≤ g x)
    (hpt : ∀ x, probTvDist (κ x) ν ≤ g x) :
    probTvDist (κ ∘ₘ μ) ν ≤ ∫ x, g x ∂μ := by
  refine (probTvDist_le_iff (integral_nonneg hg_nn)).mpr fun s hs ↦ ?_
  have hκ_meas : Measurable fun x ↦ (κ x).real s :=
    ENNReal.measurable_toReal.comp (Kernel.measurable_coe κ hs)
  have hκ_int : Integrable (fun x ↦ (κ x).real s) μ := by
    refine Integrable.of_bound hκ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hbind : (κ ∘ₘ μ).real s = ∫ x, (κ x).real s ∂μ := by
    rw [Measure.real, Measure.bind_apply hs κ.aemeasurable]
    have hfin : ∀ x, κ x s ≠ ∞ := fun x ↦ measure_ne_top (κ x) s
    have hof : ∫⁻ x, κ x s ∂μ = ∫⁻ x, ENNReal.ofReal ((κ x).real s) ∂μ :=
      lintegral_congr fun x ↦ (ENNReal.ofReal_toReal (hfin x)).symm
    rw [hof, ← ofReal_integral_eq_lintegral_ofReal hκ_int (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hconst : ν.real s = ∫ _x, ν.real s ∂μ := by simp
  rw [hbind, hconst, ← integral_sub hκ_int (integrable_const _)]
  calc |∫ x, ((κ x).real s - ν.real s) ∂μ|
      ≤ ∫ x, |(κ x).real s - ν.real s| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, g x ∂μ := by
        refine integral_mono (hκ_int.sub (integrable_const _)).abs hg_int fun x ↦ ?_
        exact (abs_measureReal_sub_le_probTvDist (κ x) ν hs).trans (hpt x)

/-- Markov-kernel data processing inequality for `probTvDist`: pushing two probability measures
through the same Markov kernel does not increase `probTvDist`. -/
theorem probTvDist_bind_bind_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ probTvDist μ ν := by
  refine (probTvDist_le_iff (probTvDist_nonneg μ ν)).mpr fun s hs ↦ ?_
  have hκ_meas : Measurable fun x ↦ (κ x).real s :=
    ENNReal.measurable_toReal.comp (Kernel.measurable_coe κ hs)
  have hκ_int : ∀ (ρ : Measure α) [IsFiniteMeasure ρ], Integrable (fun x ↦ (κ x).real s) ρ := by
    intro ρ _
    refine Integrable.of_bound hκ_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hbind : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ],
      (κ ∘ₘ ρ).real s = ∫ x, (κ x).real s ∂ρ := by
    intro ρ _
    rw [Measure.real, Measure.bind_apply hs κ.aemeasurable]
    have hof : ∫⁻ x, κ x s ∂ρ = ∫⁻ x, ENNReal.ofReal ((κ x).real s) ∂ρ :=
      lintegral_congr fun x ↦ (ENNReal.ofReal_toReal (measure_ne_top (κ x) s)).symm
    rw [hof,
      ← ofReal_integral_eq_lintegral_ofReal (hκ_int ρ) (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hone_side : ∀ (ρ₁ ρ₂ : Measure α) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
      (∫ x, (κ x).real s ∂ρ₁) - (∫ x, (κ x).real s ∂ρ₂) ≤ probTvDist ρ₁ ρ₂ := by
    intro ρ₁ ρ₂ _ _
    let ρ₀ := ρ₁ + ρ₂
    have hac₁ : ρ₁ ≪ ρ₀ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
    have hac₂ : ρ₂ ≪ ρ₀ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    let u : Set α := {x | ρ₁.rnDeriv ρ₀ x ≤ ρ₂.rnDeriv ρ₀ x}
    have hu : MeasurableSet u :=
      measurableSet_le (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
    have h_hahn : IsHahnDecomposition ρ₁ ρ₂ u := by
      refine ⟨hu, ?_, ?_⟩
      · conv_lhs => rw [← ρ₁.withDensity_rnDeriv_eq ρ₀ hac₁]
        conv_rhs => rw [← ρ₂.withDensity_rnDeriv_eq ρ₀ hac₂]
        rw [restrict_withDensity hu, restrict_withDensity hu]
        exact withDensity_mono (ae_restrict_of_forall_mem hu fun _ hx ↦ hx)
      · conv_lhs => rw [← ρ₂.withDensity_rnDeriv_eq ρ₀ hac₂]
        conv_rhs => rw [← ρ₁.withDensity_rnDeriv_eq ρ₀ hac₁]
        rw [restrict_withDensity hu.compl, restrict_withDensity hu.compl]
        exact withDensity_mono (ae_restrict_of_forall_mem hu.compl fun _ hx ↦ le_of_not_ge hx)
    rw [← integral_add_compl hu (hκ_int ρ₁), ← integral_add_compl hu (hκ_int ρ₂)]
    have hle_u : ∫ x in u, (κ x).real s ∂ρ₁ ≤ ∫ x in u, (κ x).real s ∂ρ₂ :=
      integral_mono_measure h_hahn.le_on (ae_of_all _ fun _ ↦ measureReal_nonneg)
        (hκ_int ρ₂).integrableOn
    have h1_int₁ : IntegrableOn (fun x ↦ 1 - (κ x).real s) uᶜ ρ₁ :=
      ((integrable_const (1 : ℝ)).sub (hκ_int ρ₁)).integrableOn
    have hle_uc : ∫ x in uᶜ, (1 - (κ x).real s) ∂ρ₂ ≤ ∫ x in uᶜ, (1 - (κ x).real s) ∂ρ₁ :=
      integral_mono_measure h_hahn.ge_on_compl
        (ae_of_all _ fun _ ↦ sub_nonneg.mpr measureReal_le_one) h1_int₁
    rw [integral_sub (integrable_const (1 : ℝ)).integrableOn (hκ_int ρ₂).integrableOn,
      integral_sub (integrable_const (1 : ℝ)).integrableOn (hκ_int ρ₁).integrableOn,
      setIntegral_one_eq_measureReal, setIntegral_one_eq_measureReal] at hle_uc
    have hdiff : ρ₁.real uᶜ - ρ₂.real uᶜ ≤ probTvDist ρ₁ ρ₂ :=
      (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist ρ₁ ρ₂ hu.compl)
    linarith
  rw [hbind μ, hbind ν, abs_le]
  exact ⟨by linarith [hone_side ν μ, probTvDist_comm ν μ], hone_side μ ν⟩

/-- Density `L¹` formula for `probTvDist`: for nonnegative `μ`-integrable functions `f, g`,
`probTvDist (μ.withDensity (ofReal ∘ f)) (μ.withDensity (ofReal ∘ g)) = (∫ |f - g| ∂μ) / 2`. -/
theorem probTvDist_withDensity_eq_half_integral_abs_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) :
    probTvDist (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      (∫ x, |f x - g x| ∂μ) / 2 := by
  let ef : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let eg : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  have hef_lt : ∫⁻ x, ef x ∂μ < ∞ :=
    (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)) ▸ ENNReal.ofReal_lt_top
  have heg_lt : ∫⁻ x, eg x ∂μ < ∞ :=
    (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)) ▸ ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (μ.withDensity ef) := isFiniteMeasure_withDensity hef_lt.ne
  have : IsFiniteMeasure (μ.withDensity eg) := isFiniteMeasure_withDensity heg_lt.ne
  let s : Set α := {x | f x ≤ g x}
  have hs : MeasurableSet s := measurableSet_le hf_meas hg_meas
  have hle_on : (μ.withDensity ef).restrict s ≤ (μ.withDensity eg).restrict s := by
    rw [restrict_withDensity hs, restrict_withDensity hs]
    exact withDensity_mono (ae_restrict_of_forall_mem hs fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
  have hge_on : (μ.withDensity eg).restrict sᶜ ≤ (μ.withDensity ef).restrict sᶜ := by
    rw [restrict_withDensity hs.compl, restrict_withDensity hs.compl]
    refine withDensity_mono (ae_restrict_of_forall_mem hs.compl fun x hx ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (le_of_not_ge hx)
  have h_hahn : IsHahnDecomposition (μ.withDensity ef) (μ.withDensity eg) s :=
    ⟨hs, hle_on, hge_on⟩
  have hreal_eq : ∀ (h : α → ℝ) (hh_nn : ∀ x, 0 ≤ h x) (hh_int : Integrable h μ)
      {u : Set α} (hu : MeasurableSet u),
      (μ.withDensity fun x ↦ ENNReal.ofReal (h x)).real u = ∫ x in u, h x ∂μ := by
    intro h hh_nn hh_int u hu
    rw [Measure.real, withDensity_apply _ hu,
      ← ofReal_integral_eq_lintegral_ofReal hh_int.integrableOn (ae_of_all _ hh_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hu fun x _ ↦ hh_nn x)]
  have htv : tvDist (μ.withDensity ef) (μ.withDensity eg) = ∫ x, |f x - g x| ∂μ := by
    rw [h_hahn.tvDist_eq, hreal_eq g hg_nn hg_int hs, hreal_eq f hf_nn hf_int hs,
      hreal_eq f hf_nn hf_int hs.compl, hreal_eq g hg_nn hg_int hs.compl,
      ← integral_sub hg_int.integrableOn hf_int.integrableOn,
      ← integral_sub hf_int.integrableOn hg_int.integrableOn]
    have hs1 : ∫ x in s, (g x - f x) ∂μ = ∫ x in s, |f x - g x| ∂μ := by
      refine setIntegral_congr_fun hs fun x hx ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]
    have hs2 : ∫ x in sᶜ, (f x - g x) ∂μ = ∫ x in sᶜ, |f x - g x| ∂μ := by
      refine setIntegral_congr_fun hs.compl fun x hx ↦ ?_
      have hge : g x ≤ f x := le_of_not_ge hx
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    rw [hs1, hs2]
    exact integral_add_compl hs (show Integrable (fun x ↦ |f x -
      g x|) μ from (hf_int.sub hg_int).abs)
  rw [probTvDist, htv]

/-- **Pinsker's inequality** for `probTvDist`: when `klDiv μ ν ≠ ∞`,
`probTvDist μ ν ≤ √((klDiv μ ν).toReal / 2)`. -/
theorem probTvDist_le_sqrt_half_klDiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞) :
    probTvDist μ ν ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := by
  have hetv := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin) hetv
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  change tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal at hreal
  have hsq : probTvDist μ ν ^ 2 ≤ (klDiv μ ν).toReal / 2 := by
    rw [probTvDist, div_pow]
    linarith
  rw [← Real.sqrt_sq (probTvDist_nonneg μ ν)]
  exact Real.sqrt_le_sqrt hsq

private def logGaussianPDF (μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  -(2 : ℝ)⁻¹ * Real.log (2 * π * (v : ℝ)) - (x - μ) ^ 2 / (2 * (v : ℝ))

private lemma exp_logGaussianPDF_eq {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Real.exp (logGaussianPDF μ v x) = gaussianPDFReal μ v x := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2πv : 0 < 2 * π * (v : ℝ) := by positivity
  dsimp only [logGaussianPDF]
  rw [sub_eq_add_neg, Real.exp_add, gaussianPDFReal_def]
  congr 1
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2πv, ← Real.exp_neg]
    congr 1
    ring
  · congr 1
    ring

private lemma llr_gaussianReal_ae_eq (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    llr (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) =ᵐ[gaussianReal μ₁ v₁]
      fun x ↦ logGaussianPDF μ₁ v₁ x - logGaussianPDF μ₂ v₂ x := by
  have h_dens : ∀ (m : ℝ) {v : ℝ≥0}, v ≠ 0 →
      gaussianReal m v =
        volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (logGaussianPDF m v x)) := by
    intro m v hv
    rw [gaussianReal_of_var_ne_zero m hv]
    congr 1
    funext x
    rw [gaussianPDF_def, exp_logGaussianPDF_eq hv]
  have hllr₁ : llr (gaussianReal μ₁ v₁) volume =ᵐ[volume] logGaussianPDF μ₁ v₁ := by
    rw [h_dens μ₁ hv₁]
    exact TauCeti.llr_withDensity_exp
      (show Measurable (logGaussianPDF μ₁ v₁) by unfold logGaussianPDF; fun_prop).aemeasurable
  have hllr₂ : llr (gaussianReal μ₂ v₂) volume =ᵐ[volume] logGaussianPDF μ₂ v₂ := by
    rw [h_dens μ₂ hv₂]
    exact TauCeti.llr_withDensity_exp
      (show Measurable (logGaussianPDF μ₂ v₂) by unfold logGaussianPDF; fun_prop).aemeasurable
  have hac₁ : gaussianReal μ₁ v₁ ≪ volume := gaussianReal_absolutelyContinuous μ₁ hv₁
  have hac₁₂ : gaussianReal μ₁ v₁ ≪ gaussianReal μ₂ v₂ :=
    hac₁.trans (gaussianReal_absolutelyContinuous' μ₂ hv₂)
  filter_upwards [TauCeti.llr_add_llr hac₁₂ hac₁, hac₁.ae_le hllr₁,
    hac₁.ae_le hllr₂] with x hch h1 h2
  change llr (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) x + llr (gaussianReal μ₂ v₂) volume x =
    llr (gaussianReal μ₁ v₁) volume x at hch
  linarith

private lemma integrable_llr_gaussianReal (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Integrable (llr (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂)) (gaussianReal μ₁ v₁) := by
  rw [integrable_congr (llr_gaussianReal_ae_eq μ₁ μ₂ hv₁ hv₂)]
  have hmem1 : MemLp (fun x : ℝ ↦ x - μ₁) 2 (gaussianReal μ₁ v₁) :=
    (memLp_id_gaussianReal 2).sub (memLp_const μ₁)
  have hmem2 : MemLp (fun x : ℝ ↦ x - μ₂) 2 (gaussianReal μ₁ v₁) :=
    (memLp_id_gaussianReal 2).sub (memLp_const μ₂)
  have hsq1 : Integrable (fun x : ℝ ↦ (x - μ₁) ^ 2 / (2 * (v₁ : ℝ))) (gaussianReal μ₁ v₁) :=
    hmem1.integrable_sq.div_const _
  have hsq2 : Integrable (fun x : ℝ ↦ (x - μ₂) ^ 2 / (2 * (v₂ : ℝ))) (gaussianReal μ₁ v₁) :=
    hmem2.integrable_sq.div_const _
  dsimp only [logGaussianPDF]
  exact ((integrable_const _).sub hsq1).sub ((integrable_const _).sub hsq2)

/-- Kullback–Leibler divergence between non-degenerate univariate Gaussians is finite. -/
theorem klDiv_gaussianReal_ne_top {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) ≠ ∞ :=
  klDiv_ne_top
    ((gaussianReal_absolutelyContinuous μ₁ hv₁).trans (gaussianReal_absolutelyContinuous' μ₂ hv₂))
    (integrable_llr_gaussianReal μ₁ μ₂ hv₁ hv₂)

/-- Exact formula for `(klDiv (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂)).toReal` (`v₁, v₂ ≠ 0`). -/
theorem toReal_klDiv_gaussianReal (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (klDiv (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂)).toReal =
      (2 : ℝ)⁻¹ * (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) +
        ((v₁ : ℝ) + (μ₁ - μ₂) ^ 2) / (v₂ : ℝ) - 1) := by
  have hac₁₂ : gaussianReal μ₁ v₁ ≪ gaussianReal μ₂ v₂ :=
    (gaussianReal_absolutelyContinuous μ₁ hv₁).trans (gaussianReal_absolutelyContinuous' μ₂ hv₂)
  rw [toReal_klDiv_of_measure_eq hac₁₂ (by simp),
    integral_congr_ae (llr_gaussianReal_ae_eq μ₁ μ₂ hv₁ hv₂)]
  have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hmem1 : MemLp (fun x : ℝ ↦ x - μ₁) 2 (gaussianReal μ₁ v₁) :=
    (memLp_id_gaussianReal 2).sub (memLp_const μ₁)
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal μ₁ v₁) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint_lin : Integrable (fun x : ℝ ↦ x - μ₁) (gaussianReal μ₁ v₁) :=
    hint_id.sub (integrable_const μ₁)
  have hint_sq1 : Integrable (fun x : ℝ ↦ (x - μ₁) ^ 2) (gaussianReal μ₁ v₁) :=
    hmem1.integrable_sq
  have hmean_lin : ∫ x, (x - μ₁) ∂gaussianReal μ₁ v₁ = 0 := by
    rw [integral_sub hint_id (integrable_const μ₁), integral_id_gaussianReal,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hvar1 : ∫ x, (x - μ₁) ^ 2 ∂gaussianReal μ₁ v₁ = (v₁ : ℝ) := by
    have hv := variance_fun_id_gaussianReal (μ := μ₁) (v := v₁)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    exact hv
  have hvar2 : ∫ x, (x - μ₂) ^ 2 ∂gaussianReal μ₁ v₁ = (v₁ : ℝ) + (μ₁ - μ₂) ^ 2 := by
    have hdecomp : (fun x : ℝ ↦ (x - μ₂) ^ 2) =
        fun x ↦ ((x - μ₁) ^ 2 + 2 * (μ₁ - μ₂) * (x - μ₁)) + (μ₁ - μ₂) ^ 2 := by
      funext x; ring
    have hint_mid : Integrable (fun x : ℝ ↦ 2 * (μ₁ - μ₂) * (x - μ₁)) (gaussianReal μ₁ v₁) :=
      hint_lin.const_mul _
    have hint_sum1 : Integrable (fun x : ℝ ↦ (x - μ₁) ^ 2 + 2 * (μ₁ - μ₂) * (x - μ₁))
        (gaussianReal μ₁ v₁) := hint_sq1.add hint_mid
    rw [hdecomp, integral_add hint_sum1 (integrable_const _),
      integral_add hint_sq1 hint_mid, integral_const_mul, hvar1, hmean_lin,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hlog_diff : -(2 : ℝ)⁻¹ * Real.log (2 * π * (v₁ : ℝ)) -
      (-(2 : ℝ)⁻¹ * Real.log (2 * π * (v₂ : ℝ))) =
      (2 : ℝ)⁻¹ * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) := by
    have h2π : 2 * π ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
    have hratio : (2 * π * (v₂ : ℝ)) / (2 * π * (v₁ : ℝ)) = (v₂ : ℝ) / (v₁ : ℝ) :=
      mul_div_mul_left _ _ h2π
    rw [← hratio, Real.log_div (by positivity) (by positivity)]
    ring
  have hfun : (fun x : ℝ ↦ logGaussianPDF μ₁ v₁ x - logGaussianPDF μ₂ v₂ x) =
      fun x ↦ ((2 : ℝ)⁻¹ * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) -
        (2 * (v₁ : ℝ))⁻¹ * (x - μ₁) ^ 2) + (2 * (v₂ : ℝ))⁻¹ * (x - μ₂) ^ 2 := by
    funext x
    dsimp only [logGaussianPDF]
    linarith [hlog_diff, div_eq_inv_mul ((x - μ₁) ^ 2) (2 * (v₁ : ℝ)),
      div_eq_inv_mul ((x - μ₂) ^ 2) (2 * (v₂ : ℝ))]
  have hint_sq2 : Integrable (fun x : ℝ ↦ (x - μ₂) ^ 2) (gaussianReal μ₁ v₁) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const μ₂)).integrable_sq
  have hint_part1 : Integrable
      (fun x : ℝ ↦ (2 : ℝ)⁻¹ * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) -
        (2 * (v₁ : ℝ))⁻¹ * (x - μ₁) ^ 2) (gaussianReal μ₁ v₁) :=
    (integrable_const _).sub (hint_sq1.const_mul _)
  rw [hfun,
    integral_add hint_part1 (hint_sq2.const_mul _),
    integral_sub (integrable_const _) (hint_sq1.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, hvar1, hvar2]
  field_simp [hv₁_pos.ne', hv₂_pos.ne']
  ring

/-- Equal-variance Gaussian shift bound: for `v ≠ 0`,
`probTvDist (gaussianReal μ₁ v) (gaussianReal μ₂ v) ≤ |μ₁ - μ₂| / (2 * √v)`. -/
theorem probTvDist_gaussianReal_same_var_le (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probTvDist (gaussianReal μ₁ v) (gaussianReal μ₂ v) ≤
      |μ₁ - μ₂| / (2 * Real.sqrt (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpinsk := probTvDist_le_sqrt_half_klDiv
    (klDiv_gaussianReal_ne_top (μ₁ := μ₁) (μ₂ := μ₂) hv hv)
  rw [toReal_klDiv_gaussianReal μ₁ μ₂ hv hv, div_self hv_pos.ne', Real.log_one, zero_add] at hpinsk
  have halg : (2 : ℝ)⁻¹ * (((v : ℝ) + (μ₁ - μ₂) ^ 2) / (v : ℝ) - 1) / 2 =
      (μ₁ - μ₂) ^ 2 / (4 * (v : ℝ)) := by
    field_simp [hv_pos.ne']
    ring
  rw [halg, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at hpinsk
  exact hpinsk

end NormalizedTotalVariation

/-! ### 2. Unscaled GOE Law `(A + Aᵀ) / √2` -/

section UnscaledGOE

private lemma measurable_entry_matrix (m n : ℕ) :
    Measurable fun X : Matrix (Fin m) (Fin n) ℝ ↦ fun p : Fin m × Fin n ↦ X p.1 p.2 :=
  measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply

private lemma measurable_of_pi_matrix (m n : ℕ) :
    Measurable fun z : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ z (i, j) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)

private lemma measurePreserving_of_pi_ginibreReal (m n : ℕ) :
    MeasurePreserving (fun z : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ z (i, j))
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) (ginibreReal m n) :=
  ⟨measurable_of_pi_matrix m n, (ginibreReal_eq_map_pi m n).symm⟩

private lemma measurePreserving_entry_ginibreReal (m n : ℕ) :
    MeasurePreserving (fun X : Matrix (Fin m) (Fin n) ℝ ↦ fun p : Fin m × Fin n ↦ X p.1 p.2)
      (ginibreReal m n) (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) := by
  refine ⟨measurable_entry_matrix m n, ?_⟩
  rw [ginibreReal_eq_map_pi m n,
    Measure.map_map (measurable_entry_matrix m n) (measurable_of_pi_matrix m n)]
  have hid : ((fun X : Matrix (Fin m) (Fin n) ℝ ↦ fun p : Fin m × Fin n ↦ X p.1 p.2) ∘
      fun z : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ z (i, j)) = id := by
    funext z; ext ⟨i, j⟩; rfl
  rw [hid, Measure.map_id]

private lemma measurePreserving_mul_right_ginibreReal (m : ℕ) {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hRtR : Rᵀ * R = 1) :
    MeasurePreserving (fun X : Matrix (Fin m) (Fin d) ℝ ↦ X * R)
      (ginibreReal m d) (ginibreReal m d) := by
  have hmeas : Measurable fun X : Matrix (Fin m) (Fin d) ℝ ↦ X * R :=
    (continuous_id.matrix_mul continuous_const).measurable
  refine ⟨hmeas, ?_⟩
  have haff := map_mul_mul_add_matrixNormalMeasure (0 : Matrix (Fin m) (Fin d) ℝ)
    Matrix.PosSemidef.one Matrix.PosSemidef.one (1 : Matrix (Fin m) (Fin m) ℝ) R 0
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.transpose_one,
    Matrix.mul_one, hRtR] at haff
  simpa [ginibreReal_def] using haff

private abbrev UpperIdx (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

private def symmFromUpper (d : ℕ) (z : UpperIdx d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.sqrt 2 * z ⟨(i, i), le_rfl⟩
    else z ⟨(min i j, max i j), min_le_max⟩

@[fun_prop]
private lemma measurable_symmFromUpper (d : ℕ) : Measurable (symmFromUpper d) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  dsimp only [symmFromUpper, Matrix.of_apply]
  split_ifs <;> fun_prop

/-- The unscaled real symmetric GOE ensemble `GOE(d)`, defined as the pushforward of
`TauCeti.Probability.ginibreReal d d` under `A ↦ (A + Aᵀ) / √2`, with diagonal variance `2` and
off-diagonal variance `1`. -/
def unscaledGoeLaw (d : ℕ) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (ginibreReal d d).map fun A ↦ (Real.sqrt 2)⁻¹ • (A + Aᵀ)

/-- Every `unscaledGoeLaw d` is a probability measure. -/
instance isProbabilityMeasure_unscaledGoeLaw (d : ℕ) :
    IsProbabilityMeasure (unscaledGoeLaw d) := by
  rw [unscaledGoeLaw]
  have hmeas : Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Real.sqrt 2)⁻¹ • (A + Aᵀ) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.mul (Matrix.measurable_apply.add Matrix.measurable_apply)
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Symmetrizing `ginibreReal d d` via `A ↦ (A + Aᵀ) / √2` has law `unscaledGoeLaw d`. -/
theorem hasLaw_symmetrize_ginibreReal (d : ℕ) :
    HasLaw (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Real.sqrt 2)⁻¹ • (A + Aᵀ))
      (unscaledGoeLaw d) (ginibreReal d d) :=
  ⟨(measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.mul (Matrix.measurable_apply.add Matrix.measurable_apply)).aemeasurable,
    rfl⟩

private lemma unscaledGoeLaw_eq_map_pi_upper (d : ℕ) :
    unscaledGoeLaw d =
      (Measure.pi fun _ : UpperIdx d ↦ gaussianReal 0 1).map (symmFromUpper d) := by
  let fiber : Fin d × Fin d → UpperIdx d := fun q ↦ ⟨(min q.1 q.2, max q.1 q.2), min_le_max⟩
  have hfp (p : UpperIdx d) : fiber p.1 = p :=
    Subtype.ext (Prod.ext (min_eq_left p.2) (max_eq_right p.2))
  have hfps (p : UpperIdx d) : fiber p.1.swap = p :=
    Subtype.ext (Prod.ext (min_eq_right p.2) (max_eq_left p.2))
  let gFun : ∀ p : UpperIdx d, ({q : Fin d × Fin d // fiber q = p} → ℝ) → ℝ := fun p u ↦
    if p.1.1 = p.1.2 then u ⟨p.1, hfp p⟩
    else (Real.sqrt 2)⁻¹ * (u ⟨p.1, hfp p⟩ + u ⟨p.1.swap, hfps p⟩)
  let proj : (Fin d × Fin d → ℝ) → UpperIdx d → ℝ := fun x p ↦
    if p.1.1 = p.1.2 then x p.1 else (Real.sqrt 2)⁻¹ * (x p.1 + x p.1.swap)
  have hcomp : (fun x : Fin d × Fin d → ℝ ↦
      (Real.sqrt 2)⁻¹ • ((Matrix.of fun i j ↦ x (i, j)) + (Matrix.of fun i j ↦ x (i, j))ᵀ)) =
      symmFromUpper d ∘ proj := by
    funext x
    ext i j
    simp only [Function.comp_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, smul_eq_mul, symmFromUpper]
    by_cases hij : i = j
    · subst hij
      simp only [proj, ↓reduceIte, ← two_mul]
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc (Real.sqrt 2)⁻¹ * (2 * x (i, i))
          = ((Real.sqrt 2)⁻¹ * 2) * x (i, i) := by ring
        _ = Real.sqrt 2 * x (i, i) := by
          congr 1
          calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
                rw [Real.mul_self_sqrt zero_le_two]
            _ = Real.sqrt 2 := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp only [proj, hij, ↓reduceIte, min_eq_left hlt.le, max_eq_right hlt.le, Prod.swap]
      · simp only [proj, hij, ↓reduceIte, min_eq_right hgt.le, max_eq_left hgt.le, hgt.ne,
          Prod.swap, add_comm]
  have hg_mp : ∀ p : UpperIdx d, MeasurePreserving (gFun p)
      (Measure.pi fun _ : {q : Fin d × Fin d // fiber q = p} ↦ gaussianReal 0 1)
      (gaussianReal 0 1) := by
    rintro ⟨⟨i, j⟩, hij⟩
    dsimp only [gFun]
    by_cases heq : i = j
    · simp only [heq, ↓reduceIte]
      exact measurePreserving_eval _ _
    · simp only [heq, ↓reduceIte]
      let μp : Measure ({q : Fin d × Fin d // fiber q = ⟨(i, j), hij⟩} → ℝ) :=
        Measure.pi fun _ ↦ gaussianReal 0 1
      let q₁ : {q : Fin d × Fin d // fiber q = ⟨(i, j), hij⟩} :=
        ⟨(i, j), hfp ⟨(i, j), hij⟩⟩
      let q₂ : {q : Fin d × Fin d // fiber q = ⟨(i, j), hij⟩} :=
        ⟨(j, i), hfps ⟨(i, j), hij⟩⟩
      have hne : q₁ ≠ q₂ := fun h ↦ heq (Prod.mk.inj (congrArg Subtype.val h)).1
      have hl1 : HasLaw (fun u ↦ u q₁) (gaussianReal 0 1) μp :=
        (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) q₁).hasLaw
      have hl2 : HasLaw (fun u ↦ u q₂) (gaussianReal 0 1) μp :=
        (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) q₂).hasLaw
      have hind2 : IndepFun (fun u ↦ u q₁) (fun u ↦ u q₂) μp :=
        (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).indepFun hne
      have hadd_map := gaussianReal_add_gaussianReal_of_indepFun hind2 hl1 hl2
      rw [zero_add, one_add_one_eq_two] at hadd_map
      have hadd : HasLaw (fun u ↦ u q₁ + u q₂) (gaussianReal 0 2) μp := ⟨by fun_prop, hadd_map⟩
      have hmul := gaussianReal_const_mul hadd (Real.sqrt 2)⁻¹
      have hlaw : HasLaw (fun u ↦ (Real.sqrt 2)⁻¹ * (u q₁ + u q₂)) (gaussianReal 0 1) μp := by
        convert hmul using 2
        · simp
        · exact NNReal.eq (by simp [Real.sq_sqrt zero_le_two])
      exact ⟨by fun_prop, hlaw.map_eq⟩
  have hproj_mp : MeasurePreserving proj
      (Measure.pi fun _ : Fin d × Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun _ : UpperIdx d ↦ gaussianReal 0 1) :=
    TauCeti.measurePreserving_pi_fiberwise fiber
      (fun _ : Fin d × Fin d ↦ gaussianReal 0 1)
      (fun _ : UpperIdx d ↦ gaussianReal 0 1) hg_mp
  have hmeas_symm : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Real.sqrt 2)⁻¹ • (A + Aᵀ)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.mul (Matrix.measurable_apply.add Matrix.measurable_apply)
  rw [unscaledGoeLaw, ginibreReal_eq_map_pi d d,
    Measure.map_map hmeas_symm (measurable_of_pi_matrix d d),
    show ((fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Real.sqrt 2)⁻¹ • (A + Aᵀ)) ∘
        fun z : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ z (i, j)) = symmFromUpper d ∘ proj from
      hcomp,
    ← Measure.map_map (measurable_symmFromUpper d) hproj_mp.measurable, hproj_mp.map_eq]

/-- Almost every sample from `unscaledGoeLaw d` is real Hermitian (symmetric). -/
theorem ae_isHermitian_unscaledGoeLaw (d : ℕ) :
    ∀ᵐ W ∂unscaledGoeLaw d, W.IsHermitian := by
  have hmeas_symm : Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Real.sqrt 2)⁻¹ • (A + Aᵀ) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.mul (Matrix.measurable_apply.add Matrix.measurable_apply)
  have hS : MeasurableSet {W : Matrix (Fin d) (Fin d) ℝ | W.IsHermitian} := by
    have heq : {W : Matrix (Fin d) (Fin d) ℝ | W.IsHermitian} =
        ⋂ i : Fin d, ⋂ j : Fin d, {W : Matrix (Fin d) (Fin d) ℝ | W j i = W i j} := by
      ext W
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact ⟨fun h i j ↦ by
          simpa [Matrix.transpose_apply] using
            congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) h,
        fun h ↦ Matrix.ext fun i j ↦ by simpa [Matrix.transpose_apply] using h i j⟩
    rw [heq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun Matrix.measurable_apply Matrix.measurable_apply
  rw [unscaledGoeLaw, ae_map_iff hmeas_symm.aemeasurable hS]
  refine ae_of_all _ fun A ↦ ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- **Orthogonal invariance of `unscaledGoeLaw`**: conjugating by any orthogonal matrix
`Q ∈ Matrix.orthogonalGroup (Fin d) ℝ` preserves `unscaledGoeLaw d`. -/
theorem unscaledGoeLaw_map_conj_orthogonal {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (unscaledGoeLaw d).map (fun W ↦ Q * W * Qᵀ) = unscaledGoeLaw d := by
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hmeas_conj : Measurable fun W : Matrix (Fin d) (Fin d) ℝ ↦ Q * W * Qᵀ :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hmeas_symm : Measurable fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Real.sqrt 2)⁻¹ • (A + Aᵀ) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.mul (Matrix.measurable_apply.add Matrix.measurable_apply)
  have hgin : (ginibreReal d d).map (fun A ↦ Q * A * Qᵀ) = ginibreReal d d := by
    have haff := map_mul_mul_add_matrixNormalMeasure (0 : Matrix (Fin d) (Fin d) ℝ)
      Matrix.PosSemidef.one Matrix.PosSemidef.one Q Qᵀ 0
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one,
      Matrix.transpose_transpose, hQQt] at haff
    simpa [ginibreReal_def] using haff
  have hcomm : (fun W : Matrix (Fin d) (Fin d) ℝ ↦ Q * W * Qᵀ) ∘
      (fun A ↦ (Real.sqrt 2)⁻¹ • (A + Aᵀ)) =
      (fun A ↦ (Real.sqrt 2)⁻¹ • (A + Aᵀ)) ∘ (fun A ↦ Q * A * Qᵀ) := by
    funext A
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [unscaledGoeLaw, Measure.map_map hmeas_conj hmeas_symm, hcomm,
    ← Measure.map_map hmeas_symm hmeas_conj, hgin]

/-- Every diagonal entry `W i i` under `unscaledGoeLaw d` has law `gaussianReal 0 2`. -/
theorem hasLaw_apply_self_unscaledGoeLaw (d : ℕ) (i : Fin d) :
    HasLaw (fun W : Matrix (Fin d) (Fin d) ℝ ↦ W i i) (gaussianReal 0 2) (unscaledGoeLaw d) := by
  refine ⟨Matrix.measurable_apply.aemeasurable, ?_⟩
  rw [unscaledGoeLaw_eq_map_pi_upper,
    Measure.map_map Matrix.measurable_apply (measurable_symmFromUpper d)]
  have hfun : ((fun W : Matrix (Fin d) (Fin d) ℝ ↦ W i i) ∘ symmFromUpper d) =
      fun z : UpperIdx d → ℝ ↦ Real.sqrt 2 * z ⟨(i, i), le_rfl⟩ := by
    funext z; simp [symmFromUpper]
  rw [hfun]
  have hcoord : HasLaw (fun z : UpperIdx d → ℝ ↦ z ⟨(i, i), le_rfl⟩) (gaussianReal 0 1)
      (Measure.pi fun _ : UpperIdx d ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : UpperIdx d ↦ gaussianReal 0 1) ⟨(i, i), le_rfl⟩).hasLaw
  have hlaw := gaussianReal_const_mul hcoord (Real.sqrt 2)
  convert hlaw.map_eq using 2
  · simp
  · exact NNReal.eq (by simp [Real.sq_sqrt zero_le_two])

/-- Every off-diagonal entry `W i j` (`i ≠ j`) under `unscaledGoeLaw d` has law
`gaussianReal 0 1`. -/
theorem hasLaw_apply_ne_unscaledGoeLaw (d : ℕ) {i j : Fin d} (hij : i ≠ j) :
    HasLaw (fun W : Matrix (Fin d) (Fin d) ℝ ↦ W i j) (gaussianReal 0 1) (unscaledGoeLaw d) := by
  refine ⟨Matrix.measurable_apply.aemeasurable, ?_⟩
  rw [unscaledGoeLaw_eq_map_pi_upper,
    Measure.map_map Matrix.measurable_apply (measurable_symmFromUpper d)]
  let idx : UpperIdx d := ⟨(min i j, max i j), min_le_max⟩
  have hfun : ((fun W : Matrix (Fin d) (Fin d) ℝ ↦ W i j) ∘ symmFromUpper d) =
      fun z : UpperIdx d → ℝ ↦ z idx := by
    funext z; simp [symmFromUpper, hij, idx]
  rw [hfun]
  exact (measurePreserving_eval (fun _ : UpperIdx d ↦ gaussianReal 0 1) idx).map_eq

/-- For `d = 1`, reading the single matrix entry pushes `unscaledGoeLaw 1` to `gaussianReal 0 2`. -/
theorem map_eval_unscaledGoeLaw_fin_one :
    (unscaledGoeLaw 1).map (fun W : Matrix (Fin 1) (Fin 1) ℝ ↦ W 0 0) = gaussianReal 0 2 :=
  (hasLaw_apply_self_unscaledGoeLaw 1 0).map_eq

/-- Under `unscaledGoeLaw 2`, the singular locus `{W | (W + 1).det = 0}` has measure zero. -/
theorem unscaledGoeLaw_det_one_add_eq_zero_fin_two :
    unscaledGoeLaw 2 {W : Matrix (Fin 2) (Fin 2) ℝ | (W + 1).det = 0} = 0 := by
  let S : Set (UpperIdx 2 → ℝ) :=
    {z | (Real.sqrt 2 * z ⟨(0, 0), le_rfl⟩ + 1) * (Real.sqrt 2 * z ⟨(1, 1), le_rfl⟩ + 1) -
      z ⟨(0, 1), Fin.zero_le 1⟩ ^ 2 = 0}
  have hpre : symmFromUpper 2 ⁻¹'
      {W : Matrix (Fin 2) (Fin 2) ℝ | (W + 1).det = 0} = S := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Matrix.det_fin_two, Matrix.add_apply,
      Matrix.one_apply_eq, S, symmFromUpper, Matrix.of_apply]
    simp [sq, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  have hdet_meas : Measurable (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ (W + 1).det) :=
    (continuous_id.add continuous_const :
      Continuous fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ W + 1).matrix_det.measurable
  rw [unscaledGoeLaw_eq_map_pi_upper,
    Measure.map_apply (measurable_symmFromUpper 2)
      (measurableSet_eq_fun hdet_meas measurable_const),
    hpre]
  let i₀ : UpperIdx 2 := ⟨(0, 0), le_rfl⟩
  let i₁ : UpperIdx 2 := ⟨(1, 1), le_rfl⟩
  let mp := TauCeti.measurePreserving_piSplitAt (fun _ : UpperIdx 2 ↦ gaussianReal 0 1) i₀
  have hmeas_split : Measurable (Equiv.piSplitAt i₀ fun _ : UpperIdx 2 ↦ ℝ) :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  have hS_eq : S = (Equiv.piSplitAt i₀ fun _ : UpperIdx 2 ↦ ℝ) ⁻¹'
      {q : ℝ × ({j : UpperIdx 2 // j ≠ i₀} → ℝ) |
        (Real.sqrt 2 * q.1 + 1) * (Real.sqrt 2 * q.2 ⟨i₁, by decide⟩ + 1) -
          q.2 ⟨⟨(0, 1), Fin.zero_le 1⟩, by decide⟩ ^ 2 = 0} := by
    ext z; rfl
  rw [hS_eq, ← Measure.map_apply hmeas_split (measurableSet_eq_fun (by fun_prop) measurable_const),
    mp.map_eq, Measure.prod_apply_symm (measurableSet_eq_fun (by fun_prop) measurable_const)]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_right
    (measurableSet_eq_fun (by fun_prop) measurable_const)) |>.mpr ?_
  have hae_ne : ∀ᵐ y ∂(Measure.pi fun _ : {j : UpperIdx 2 // j ≠ i₀} ↦ gaussianReal 0 1),
      Real.sqrt 2 * y ⟨i₁, by decide⟩ + 1 ≠ 0 := by
    have hlaw_y1 : HasLaw
        (fun y : {j : UpperIdx 2 // j ≠ i₀} → ℝ ↦ Real.sqrt 2 * y ⟨i₁, by decide⟩ + 1)
        (gaussianReal 1 2)
        (Measure.pi fun _ : {j : UpperIdx 2 // j ≠ i₀} ↦ gaussianReal 0 1) := by
      have hcoord : HasLaw (fun y : {j : UpperIdx 2 // j ≠ i₀} → ℝ ↦ y ⟨i₁, by decide⟩)
          (gaussianReal 0 1)
          (Measure.pi fun _ : {j : UpperIdx 2 // j ≠ i₀} ↦ gaussianReal 0 1) :=
        (measurePreserving_eval (fun _ : {j : UpperIdx 2 // j ≠ i₀} ↦ gaussianReal 0 1)
          ⟨i₁, by decide⟩).hasLaw
      have hmul := gaussianReal_const_add (gaussianReal_const_mul hcoord (Real.sqrt 2)) 1
      convert hmul using 2
      · ring
      · simp
      · exact NNReal.eq (by simp [Real.sq_sqrt zero_le_two])
    have hzero : (Measure.pi fun _ : {j : UpperIdx 2 // j ≠ i₀} ↦ gaussianReal 0 1)
        {y | Real.sqrt 2 * y ⟨i₁, by decide⟩ + 1 = 0} = 0 := by
      have hmeas_y1 : Measurable (fun y : {j : UpperIdx 2 // j ≠ i₀} → ℝ ↦
          Real.sqrt 2 * y ⟨i₁, by decide⟩ + 1) := by fun_prop
      rw [show {y : {j : UpperIdx 2 // j ≠ i₀} → ℝ | Real.sqrt 2 * y ⟨i₁, by decide⟩ + 1 = 0} =
          (fun y ↦ Real.sqrt 2 * y ⟨i₁, by decide⟩ + 1) ⁻¹' {0} from rfl,
        ← Measure.map_apply hmeas_y1 (measurableSet_singleton 0), hlaw_y1.map_eq]
      let _ : NullSingletonClass (gaussianReal 1 2) := nullSingletonClass_gaussianReal two_ne_zero
      exact measure_singleton 0
    exact ae_iff.mpr (by simpa using hzero)
  filter_upwards [hae_ne] with y hy
  let c : ℝ := (Real.sqrt 2)⁻¹ *
    (y ⟨⟨(0, 1), Fin.zero_le 1⟩, by decide⟩ ^ 2 / (Real.sqrt 2 * y ⟨i₁, by decide⟩ + 1) - 1)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpre_y : (fun x : ℝ ↦ (x, y)) ⁻¹' {q : ℝ × ({j : UpperIdx 2 // j ≠ i₀} → ℝ) |
      (Real.sqrt 2 * q.1 + 1) * (Real.sqrt 2 * q.2 ⟨i₁, by decide⟩ + 1) -
        q.2 ⟨⟨(0, 1), Fin.zero_le 1⟩, by decide⟩ ^ 2 = 0} = {c} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hmul_eq : (Real.sqrt 2 * x + 1) * (Real.sqrt 2 * y ⟨i₁, by decide⟩ + 1) =
          y ⟨⟨(0, 1), Fin.zero_le 1⟩, by decide⟩ ^ 2 := by linarith
      have hdiv : Real.sqrt 2 * x + 1 =
          y ⟨⟨(0, 1), Fin.zero_le 1⟩, by decide⟩ ^ 2 / (Real.sqrt 2 * y ⟨i₁, by decide⟩ + 1) :=
        (eq_div_iff hy).mpr hmul_eq
      dsimp only [c]
      rw [← hdiv, add_sub_cancel_right, inv_mul_cancel_left₀ hs2]
    · intro hx
      subst hx
      dsimp only [c]
      rw [mul_inv_cancel_left₀ hs2, sub_add_cancel, div_mul_cancel₀ _ hy, sub_self]
  rw [hpre_y]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact measure_singleton c

end UnscaledGOE

/-! ### 3. Centered Rescaled Wishart Law `n⁻¹/² (Xᵀ X - n I_d)` -/

section RescaledWishart

/-- The centered `√n`-rescaled Gaussian Wishart law: the pushforward of `ginibreReal n d` under
`X ↦ (Real.sqrt n)⁻¹ • (Xᵀ * X - (n : ℝ) • 1)`. -/
def rescaledWishartLaw (n d : ℕ) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (ginibreReal n d).map
    fun X ↦ (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * X - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))

private theorem measurable_rescaledWishartMap (n d : ℕ) :
    Measurable (fun X : Matrix (Fin n) (Fin d) ℝ ↦
      (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * X - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    exact measurable_const.mul ((Finset.measurable_sum _ fun _ _ ↦
      Matrix.measurable_apply.mul Matrix.measurable_apply).sub measurable_const)

/-- Every `rescaledWishartLaw n d` is a probability measure. -/
instance isProbabilityMeasure_rescaledWishartLaw (n d : ℕ) :
    IsProbabilityMeasure (rescaledWishartLaw n d) := by
  rw [rescaledWishartLaw]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_rescaledWishartMap n d).aemeasurable).mpr
    inferInstance

/-- Centering and scaling `Xᵀ * X` under `ginibreReal n d` has law `rescaledWishartLaw n d`. -/
theorem hasLaw_rescaledWishart_ginibreReal (n d : ℕ) :
    HasLaw (fun X : Matrix (Fin n) (Fin d) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * X - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (rescaledWishartLaw n d) (ginibreReal n d) :=
  ⟨(measurable_rescaledWishartMap n d).aemeasurable, rfl⟩

/-- At sample size `n = 0`, `rescaledWishartLaw 0 d` degenerates to `Measure.dirac 0`. -/
@[simp]
theorem rescaledWishartLaw_zero_samples (d : ℕ) :
    rescaledWishartLaw 0 d = Measure.dirac 0 := by
  rw [rescaledWishartLaw, ginibreReal_zero_left,
    Measure.map_dirac' (measurable_rescaledWishartMap 0 d)]
  simp

/-- For `0 < n`, `rescaledWishartLaw n d` coincides with the law of `√n (n⁻¹ Xᵀ X - I_d)`. -/
theorem rescaledWishartLaw_eq_sqrt_smul {n : ℕ} (hn : 0 < n) (d : ℕ) :
    rescaledWishartLaw n d =
      (ginibreReal n d).map
        fun X ↦ Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • (Xᵀ * X) - (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [rescaledWishartLaw]; congr 1; funext X
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
    calc Real.sqrt (n : ℝ) * (n : ℝ)⁻¹
        = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt hn0.le]
      _ = (Real.sqrt (n : ℝ))⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hsq2 : Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) := by
    calc Real.sqrt (n : ℝ)
        = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      _ = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) := by rw [Real.mul_self_sqrt hn0.le]
  rw [smul_sub, smul_sub, smul_smul, smul_smul, hsq, ← hsq2]

/-- **Wishart–Gram bridge**: `rescaledWishartLaw n d` equals the pushforward of
`TauCeti.Probability.wishartGramMeasure n 1` under centering and scaling by `(Real.sqrt n)⁻¹`. -/
theorem rescaledWishartLaw_eq_map_wishartGramMeasure (n d : ℕ) :
    rescaledWishartLaw n d =
      (TauCeti.Probability.wishartGramMeasure n (1 : Matrix (Fin d) (Fin d) ℝ)).map
        fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          (Real.sqrt (n : ℝ))⁻¹ •
            ((W : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let rows : Matrix (Fin n) (Fin d) ℝ → Fin n → EuclideanSpace ℝ (Fin d) :=
    fun X r ↦ WithLp.toLp 2 (X r)
  have hrows_meas : Measurable rows :=
    measurable_pi_iff.mpr fun _ ↦
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  have hrows_mp : MeasurePreserving rows (ginibreReal n d)
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    let entryMp := measurePreserving_entry_ginibreReal n d
    let e : (Fin n × Fin d) ≃ (r : Fin n) × Fin d :=
      ⟨fun p ↦ ⟨p.1, p.2⟩, fun q ↦ (q.1, q.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hreidx := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin d ↦ gaussianReal 0 1)
      e.symm).symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm)
    have hcurry := (TauCeti.measurePreserving_piCurry
      (fun (_ : Fin n) (_ : Fin d) ↦ gaussianReal 0 1)).comp hreidx
    have hpi : MeasurePreserving (fun (y : Fin n → Fin d → ℝ) r ↦ WithLp.toLp 2 (y r))
        (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      refine measurePreserving_pi _ _ fun _ ↦ ?_
      refine ⟨by fun_prop, ?_⟩
      rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
    have hcomp := (hpi.comp hcurry).comp entryMp
    refine hcomp.congr hrows_meas (ae_of_all _ fun X ↦ ?_)
    ext r j
    rfl
  have hgram : (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (Real.sqrt (n : ℝ))⁻¹ •
        ((W : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∘
      TauCeti.Probability.wishartGram ∘ rows =
      fun X : Matrix (Fin n) (Fin d) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * X - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    funext X
    apply congrArg ((Real.sqrt (n : ℝ))⁻¹ • ·)
    apply congrArg (· - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    ext i j
    simp only [Function.comp_def, coe_wishartGram, rows, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
  have hscale_meas : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (Real.sqrt (n : ℝ))⁻¹ •
        ((W : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    (continuous_const_smul _).measurable.comp
      ((continuous_subtype_val.sub continuous_const).measurable)
  rw [wishartGramMeasure_eq_map_pi, Measure.map_map hscale_meas measurable_wishartGram,
    ← hrows_mp.map_eq, Measure.map_map (hscale_meas.comp measurable_wishartGram) hrows_meas,
    Function.comp_assoc, hgram, rescaledWishartLaw]

/-- For `d = 1`, reading the single matrix entry pushes `rescaledWishartLaw n 1` forward to
`(chiSquaredMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * (x - n))`. -/
theorem map_eval_rescaledWishartLaw_fin_one (n : ℕ) :
    (rescaledWishartLaw n 1).map (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) =
      (chiSquaredMeasure n).map (fun x ↦ (Real.sqrt (n : ℝ))⁻¹ * (x - (n : ℝ))) := by
  let eval00 : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun M ↦ M 0 0
  have heval00 : Measurable eval00 := Matrix.measurable_apply
  let sub00 : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) → ℝ := fun W ↦ eval00 W
  have hsub_meas : Measurable sub00 := heval00.comp continuous_subtype_val.measurable
  have hgram :
      (TauCeti.Probability.wishartGramMeasure n (1 : Matrix (Fin 1) (Fin 1) ℝ)).map sub00 =
      chiSquaredMeasure n := by
    have hcomp_chi : (fun x : Fin n → ℝ ↦ ∑ r : Fin n, x r ^ 2) =
        sub00 ∘ TauCeti.Probability.wishartGram ∘
        fun (x : Fin n → ℝ) (r : Fin n) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x r) := by
      funext x
      simp [sub00, eval00, coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply, sq]
    have hpi : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun (x : Fin n → ℝ) (r : Fin n) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x r)) =
        Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      let g : Fin n → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ t ↦ WithLp.toLp 2 (fun _ ↦ t)
      have hg : ∀ r, MeasurePreserving (g r) (gaussianReal 0 1)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
        intro r
        let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
        have h1 : (gaussianReal 0 1).map (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) =
            stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
          rw [← map_pi_eq_stdGaussian,
            ← (measurePreserving_piUnique (fun _ : Fin 1 ↦ gaussianReal 0 1)).symm e1 |>.map_eq,
            Measure.map_map (by fun_prop) e1.symm.measurable]
          rfl
        refine ⟨by fun_prop, ?_⟩
        rw [h1, multivariateGaussian_zero_one]
      exact (measurePreserving_pi (fun _ : Fin n ↦ gaussianReal 0 1)
        (fun _ : Fin n ↦ multivariateGaussian 0 1) hg).map_eq
    have hsum_chi : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun x : Fin n → ℝ ↦ ∑ r : Fin n, x r ^ 2) = chiSquaredMeasure n := by
      simpa using map_sum_sq_pi_gaussianReal (ι := Fin n) 1
    rw [wishartGramMeasure_eq_map_pi, Measure.map_map hsub_meas measurable_wishartGram,
      ← hpi, Measure.map_map (hsub_meas.comp measurable_wishartGram)
        (measurable_pi_iff.mpr fun _ ↦ by fun_prop),
      Function.comp_assoc, ← hcomp_chi, hsum_chi]
  have hscale_meas : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
      (Real.sqrt (n : ℝ))⁻¹ •
        ((W : Matrix (Fin 1) (Fin 1) ℝ) - (n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) :=
    (continuous_const_smul _).measurable.comp
      (continuous_subtype_val.sub continuous_const).measurable
  have hscale : eval00 ∘ (fun W : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
      (Real.sqrt (n : ℝ))⁻¹ •
        ((W : Matrix (Fin 1) (Fin 1) ℝ) - (n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      (fun x : ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * (x - (n : ℝ))) ∘ sub00 := by
    funext W
    simp [eval00, sub00, smul_eq_mul]
  have hlin_meas : Measurable (fun x : ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * (x - (n : ℝ))) := by fun_prop
  change (rescaledWishartLaw n 1).map eval00 = _
  rw [rescaledWishartLaw_eq_map_wishartGramMeasure,
    Measure.map_map heval00 hscale_meas, hscale, ← Measure.map_map hlin_meas hsub_meas, hgram]

/-- **Orthogonal invariance of `rescaledWishartLaw`**: conjugating by any orthogonal matrix
`Q ∈ Matrix.orthogonalGroup (Fin d) ℝ` preserves `rescaledWishartLaw n d`. -/
theorem rescaledWishartLaw_map_conj_orthogonal (n : ℕ) {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (rescaledWishartLaw n d).map (fun M ↦ Q * M * Qᵀ) = rescaledWishartLaw n d := by
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hright := measurePreserving_mul_right_ginibreReal n
    (R := Qᵀ) (by simpa [Matrix.transpose_transpose] using hQQt)
  have hmeas_conj : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Q * M * Qᵀ) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hmeas_wish := measurable_rescaledWishartMap n d
  have hconj : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Q * M * Qᵀ) ∘
      (fun X : Matrix (Fin n) (Fin d) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * X - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      (fun X : Matrix (Fin n) (Fin d) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (Xᵀ * X - (n : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∘
      (fun X ↦ X * Qᵀ) := by
    funext X
    simp only [Function.comp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_one, hQQt]
    congr 2
    simp only [Matrix.mul_assoc]
  rw [rescaledWishartLaw, Measure.map_map hmeas_conj hmeas_wish, hconj,
    ← Measure.map_map hmeas_wish hright.measurable, hright.map_eq]

end RescaledWishart

/-! ### 4. Bipartite Wishart Cross-Product Law `n⁻¹/² Xᵀ Y` -/

section BipartiteWishart

/-- The bipartite Wishart cross-product law: the law of `(Real.sqrt n)⁻¹ • (Xᵀ * Y)` for
independent `X, Y ~ TauCeti.Probability.ginibreReal n d`. -/
def bipartiteWishartProdLaw (n d : ℕ) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  ((ginibreReal n d).prod (ginibreReal n d)).map
    fun p ↦ (Real.sqrt (n : ℝ))⁻¹ • (p.1ᵀ * p.2)

/-- Every `bipartiteWishartProdLaw n d` is a probability measure. -/
instance isProbabilityMeasure_bipartiteWishartProdLaw (n d : ℕ) :
    IsProbabilityMeasure (bipartiteWishartProdLaw n d) := by
  rw [bipartiteWishartProdLaw]
  have hmeas : Measurable
      (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (p.1ᵀ * p.2)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          (Matrix.measurable_apply.comp measurable_snd))
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Forming `n⁻¹/² Xᵀ Y` from independent `ginibreReal n d` matrices has law
`bipartiteWishartProdLaw n d`. -/
theorem hasLaw_crossProd_ginibreReal (n d : ℕ) :
    HasLaw (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (p.1ᵀ * p.2))
      (bipartiteWishartProdLaw n d) ((ginibreReal n d).prod (ginibreReal n d)) :=
  ⟨(measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          (Matrix.measurable_apply.comp measurable_snd))).aemeasurable,
    rfl⟩

/-- At sample size `n = 0`, `bipartiteWishartProdLaw 0 d` degenerates to `Measure.dirac 0`. -/
@[simp]
theorem bipartiteWishartProdLaw_zero_samples (d : ℕ) :
    bipartiteWishartProdLaw 0 d = Measure.dirac 0 := by
  have hmeas : Measurable
      (fun p : Matrix (Fin 0) (Fin d) ℝ × Matrix (Fin 0) (Fin d) ℝ ↦
        (Real.sqrt ((0 : ℕ) : ℝ))⁻¹ • (p.1ᵀ * p.2)) := by
    fun_prop
  rw [bipartiteWishartProdLaw, ginibreReal_zero_left, Measure.prod_dirac,
    Measure.map_map hmeas (by fun_prop), Measure.map_dirac' (by fun_prop)]
  simp

private lemma sub_one_sub_log_le_sq_sub_one {v : ℝ} (hv : 1 / 2 ≤ v) :
    v - 1 - Real.log v ≤ (v - 1) ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 - (t - 1 - Real.log t)
  have h1 : h 1 = 0 := by simp [h]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (2 * (t - 1) - (1 - t⁻¹)) t := by
    intro t ht
    have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have hd1 : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (t - 1)) t := by
      simpa using (((hasDerivAt_id t).sub_const 1).fun_pow 2)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u - 1 - Real.log u) (1 - t⁻¹) t :=
      ((hasDerivAt_id t).sub_const 1).sub (hasDerivAt_log ht0)
    exact hd1.sub hd2
  have hderiv_eq (t : ℝ) (ht : t ≠ 0) :
      2 * (t - 1) - (1 - t⁻¹) = (2 * t - 1) * (t - 1) / t := by
    field_simp [ht]
  rcases le_total v 1 with hv1 | hv1
  · have hanti : AntitoneOn h (Icc v 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc v 1) ?_ ?_ ?_
      · exact fun t ht ↦
          (hderiv t (lt_of_lt_of_le (by linarith) ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rcases ht with ⟨htv, _⟩
        exact (hderiv t (Set.mem_Ioi.mpr (by linarith))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rcases ht with ⟨htv, ht1⟩
        have ht0 : 0 < t := by linarith
        rw [(hderiv t ht0).deriv, hderiv_eq t ht0.ne']
        have hnum : (2 * t - 1) * (t - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        exact div_nonpos_of_nonpos_of_nonneg hnum ht0.le
    have hge := hanti ⟨le_rfl, hv1⟩ ⟨hv1, le_rfl⟩ hv1
    rw [h1] at hge
    dsimp only [h] at hge
    linarith
  · have hmono : MonotoneOn h (Icc 1 v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 v) ?_ ?_ ?_
      · exact fun t ht ↦
          (hderiv t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rcases ht with ⟨ht1, _⟩
        exact (hderiv t (Set.mem_Ioi.mpr (by linarith))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rcases ht with ⟨ht1, _⟩
        have ht0 : 0 < t := by linarith
        rw [(hderiv t ht0).deriv, hderiv_eq t ht0.ne']
        have hnum : 0 ≤ (2 * t - 1) * (t - 1) :=
          mul_nonneg (by linarith) (by linarith)
        exact div_nonneg hnum ht0.le
    have hge := hmono ⟨le_rfl, hv1⟩ ⟨hv1, le_rfl⟩ hv1
    rw [h1] at hge
    dsimp only [h] at hge
    linarith

private lemma probTvDist_gaussianReal_zero_le_two_mul_abs (v : ℝ≥0) :
    probTvDist (gaussianReal 0 v) (gaussianReal 0 1) ≤ 2 * |(v : ℝ) - 1| := by
  by_cases hv : (1 / 2 : ℝ) ≤ v
  · have hv0 : v ≠ 0 := by rintro rfl; norm_num at hv
    have hfin : klDiv (gaussianReal 0 v) (gaussianReal 0 1) ≠ ∞ :=
      klDiv_gaussianReal_ne_top hv0 one_ne_zero
    have hkl : (klDiv (gaussianReal 0 v) (gaussianReal 0 1)).toReal =
        (2 : ℝ)⁻¹ * ((v : ℝ) - 1 - Real.log v) := by
      rw [toReal_klDiv_gaussianReal 0 0 hv0 one_ne_zero]
      simp only [NNReal.coe_one, div_one, sub_self, zero_pow two_ne_zero, add_zero]
      rw [one_div, Real.log_inv]
      ring
    have hpinsk := probTvDist_le_sqrt_half_klDiv hfin
    rw [hkl] at hpinsk
    have hsq : ((2 : ℝ)⁻¹ * ((v : ℝ) - 1 - Real.log v)) / 2 ≤ ((v : ℝ) - 1) ^ 2 / 4 := by
      linarith [sub_one_sub_log_le_sq_sub_one hv]
    have hsqrt : Real.sqrt (((2 : ℝ)⁻¹ * ((v : ℝ) - 1 - Real.log v)) / 2) ≤ |(v : ℝ) - 1| / 2 := by
      calc Real.sqrt (((2 : ℝ)⁻¹ * ((v : ℝ) - 1 - Real.log v)) / 2)
          ≤ Real.sqrt (((v : ℝ) - 1) ^ 2 / 4) := Real.sqrt_le_sqrt hsq
        _ = |(v : ℝ) - 1| / 2 := by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    linarith [hpinsk.trans hsqrt, abs_nonneg ((v : ℝ) - 1)]
  · push Not at hv
    have h1 : (1 : ℝ) ≤ 2 * |(v : ℝ) - 1| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact (probTvDist_le_one _ _).trans h1

/-- **Quantitative `d = 1` bipartite Wishart CLT**: for all `1 ≤ n`,
`probTvDist (bipartiteWishartProdLaw n 1) (ginibreReal 1 1) ≤ 2 * Real.sqrt (2 / n)`. -/
theorem probTvDist_bipartiteWishartProdLaw_ginibreReal_fin_one_le {n : ℕ} (hn : 1 ≤ n) :
    probTvDist (bipartiteWishartProdLaw n 1) (ginibreReal 1 1) ≤
      2 * Real.sqrt (2 / (n : ℝ)) := by
  let e1 : Matrix (Fin 1) (Fin 1) ℝ ≃ᵐ ℝ :=
    { toFun := fun M ↦ M 0 0
      invFun := fun t ↦ Matrix.of fun _ _ ↦ t
      left_inv := fun M ↦ by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Matrix.measurable_apply
      measurable_invFun :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_id }
  have htv_eq : probTvDist (bipartiteWishartProdLaw n 1) (ginibreReal 1 1) =
      probTvDist ((bipartiteWishartProdLaw n 1).map e1) ((ginibreReal 1 1).map e1) :=
    (probTvDist_map_eq_of_measurableEquiv e1 _ _).symm
  have hgauss_one : (ginibreReal 1 1).map e1 = gaussianReal 0 1 :=
    map_apply_ginibreReal 1 1 0 0
  let rows₁ : Matrix (Fin n) (Fin 1) ℝ → (Fin n → ℝ) := fun X r ↦ X r 0
  have hrows_mp : MeasurePreserving rows₁ (ginibreReal n 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    let e : (Fin n × Fin 1) ≃ Fin n :=
      ⟨fun p ↦ p.1, fun r ↦ (r, 0), fun ⟨r, j⟩ ↦ by fin_cases j; rfl, fun _ ↦ rfl⟩
    have h1 := measurePreserving_entry_ginibreReal n 1
    have h2 := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin 1 ↦ gaussianReal 0 1)
      e.symm).symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm)
    refine (h2.comp h1).congr (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
      (ae_of_all _ fun X ↦ by ext r; rfl)
  let s : (Fin n → ℝ) → ℝ≥0 := fun x ↦ Real.toNNReal ((∑ r : Fin n, x r ^ 2) / (n : ℝ))
  let κ : Kernel (Fin n → ℝ) ℝ :=
    ⟨fun x ↦ gaussianReal 0 (s x),
      measurable_gaussianReal.comp (measurable_const.prodMk (by fun_prop))⟩
  have : IsMarkovKernel κ :=
    ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 (s x)))⟩
  let μπ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hbind : (bipartiteWishartProdLaw n 1).map e1 = κ ∘ₘ μπ := by
    have hprod_map : ((ginibreReal n 1).prod (ginibreReal n 1)).map
        (Prod.map rows₁ rows₁) = μπ.prod μπ :=
      (hrows_mp.prod hrows_mp).map_eq
    let f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
      fun q ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ r : Fin n, q.1 r * q.2 r
    have hmeas_bipart : Measurable
        (fun p : Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin n) (Fin 1) ℝ ↦
          (Real.sqrt (n : ℝ))⁻¹ • (p.1ᵀ * p.2)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
        exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
          (Matrix.measurable_apply.comp measurable_fst).mul
            (Matrix.measurable_apply.comp measurable_snd))
    have hmeas_f : Measurable f :=
      measurable_const.mul (Finset.measurable_sum _ fun r _ ↦
        ((measurable_pi_apply r).comp measurable_fst).mul
          ((measurable_pi_apply r).comp measurable_snd))
    have hcomp_f : ⇑e1 ∘ (fun p : Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin n) (Fin 1) ℝ ↦
        (Real.sqrt (n : ℝ))⁻¹ • (p.1ᵀ * p.2)) =
        f ∘ Prod.map rows₁ rows₁ := by
      funext p
      change ((Real.sqrt (n : ℝ))⁻¹ • (p.1ᵀ * p.2)) 0 0 =
        (Real.sqrt (n : ℝ))⁻¹ * ∑ r : Fin n, p.1 r 0 * p.2 r 0
      simp [Matrix.mul_apply, smul_eq_mul]
    rw [bipartiteWishartProdLaw, Measure.map_map e1.measurable hmeas_bipart, hcomp_f,
      ← Measure.map_map hmeas_f (hrows_mp.measurable.prodMap hrows_mp.measurable), hprod_map]
    ext s₀ hs₀
    rw [Measure.map_apply hmeas_f hs₀, Measure.prod_apply (hmeas_f hs₀),
      Measure.bind_apply hs₀ κ.aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    let Xx : Fin n → (Fin n → ℝ) → ℝ := fun r y ↦ (Real.sqrt (n : ℝ))⁻¹ * x r * y r
    let vx : Fin n → ℝ≥0 := fun r ↦ Real.toNNReal (((Real.sqrt (n : ℝ))⁻¹ * x r) ^ 2)
    have hXx_meas : ∀ r : Fin n, Measurable (Xx r) := fun r ↦ by dsimp only [Xx]; fun_prop
    have hx_meas : ∀ r : Fin n, HasLaw (Xx r) (gaussianReal 0 (vx r)) μπ := by
      intro r
      have hr := gaussianReal_const_mul
        ((measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) r).hasLaw)
        ((Real.sqrt (n : ℝ))⁻¹ * x r)
      convert hr using 2
      · simp
      · exact NNReal.eq (by simp [vx, Real.coe_toNNReal _ (sq_nonneg _)])
    have hind : iIndepFun Xx μπ :=
      (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).comp
        (fun r t ↦ (Real.sqrt (n : ℝ))⁻¹ * x r * t) (fun _ ↦ by fun_prop)
    have hsum_univ : ∀ t : Finset (Fin n),
        HasLaw (∑ r ∈ t, Xx r) (gaussianReal 0 (∑ r ∈ t, vx r)) μπ := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        refine ⟨measurable_const.aemeasurable, ?_⟩
        change Measure.map (fun _ ↦ (0 : ℝ)) μπ = Measure.dirac 0
        rw [Measure.map_const, measure_univ, one_smul]
      | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        have hadd_ind := (hind.indepFun_finsetSum_of_notMem hXx_meas ha).symm
        have hmap := gaussianReal_add_gaussianReal_of_indepFun hadd_ind (hx_meas a) ih
        rw [zero_add] at hmap
        have heq_t : (∑ r ∈ t, Xx r) = fun y ↦ ∑ r ∈ t, Xx r y := by ext y; simp
        have hmeas_sum : Measurable (Xx a + ∑ r ∈ t, Xx r) := by
          rw [heq_t]
          exact (hXx_meas a).add (Finset.measurable_sum t fun i _ ↦ hXx_meas i)
        exact ⟨hmeas_sum.aemeasurable, hmap⟩
    have hsum_law : HasLaw (fun y ↦ ∑ r : Fin n, Xx r y) (gaussianReal 0 (∑ r : Fin n,
      vx r)) μπ := by
      have heq_u : (fun y ↦ ∑ r : Fin n, Xx r y) = ∑ r : Fin n, Xx r := by ext y; simp
      rw [heq_u]
      exact hsum_univ Finset.univ
    have hf_eq : (fun y : Fin n → ℝ ↦ f (x, y)) = fun y ↦ ∑ r : Fin n, Xx r y := by
      funext y
      dsimp only [f, Xx]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_eq : (∑ r : Fin n, vx r) = s x := by
      apply NNReal.eq
      rw [NNReal.coe_sum]
      simp_rw [vx, Real.coe_toNNReal _ (sq_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n), ← Finset.mul_sum, ← div_eq_inv_mul]
      exact (Real.coe_toNNReal _ (by positivity)).symm
    rw [← hf_eq, hs_eq] at hsum_law
    have hmeas_fy : Measurable (fun y : Fin n → ℝ ↦ f (x, y)) :=
      hmeas_f.comp (measurable_const.prodMk measurable_id)
    change μπ ((fun y ↦ f (x, y)) ⁻¹' s₀) = (κ x) s₀
    rw [← Measure.map_apply hmeas_fy hs₀, hsum_law.map_eq]
    rfl
  have hchi_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ r : Fin n, x r ^ 2) :=
    Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).pow_const 2
  have hchi : HasLaw (fun x : Fin n → ℝ ↦ ∑ r : Fin n, x r ^ 2) (chiSquaredMeasure n) μπ :=
    ⟨hchi_meas.aemeasurable, by simpa [μπ] using map_sum_sq_pi_gaussianReal (ι := Fin n) 1⟩
  have hmem_s : MemLp (fun x : Fin n → ℝ ↦ (s x : ℝ) - 1) 2 μπ := by
    have : IsProbabilityMeasure (chiSquaredMeasure (n : ℝ)) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
    have hvar_id : MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure n) := by
      refine memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable ?_
      rw [variance_id_chiSquaredMeasure (by positivity)]
      positivity
    have hcomp_mem : MemLp (fun y : ℝ ↦ y / (n : ℝ) - 1) 2 (chiSquaredMeasure n) :=
      ((hvar_id.const_mul (n : ℝ)⁻¹).sub (memLp_const (1 : ℝ))).ae_eq
        (ae_of_all _ fun y ↦ by simp [div_eq_inv_mul])
    have hs_eq : (fun x : Fin n → ℝ ↦ (s x : ℝ) - 1) =
        (fun y : ℝ ↦ y / (n : ℝ) - 1) ∘ fun x ↦ ∑ r : Fin n, x r ^ 2 := by
      funext x
      simp [s, Real.coe_toNNReal _ (by positivity : 0 ≤ (∑ r : Fin n, x r ^ 2) / (n : ℝ))]
    rw [hs_eq]
    exact hcomp_mem.comp_measurePreserving ⟨hchi_meas, hchi.map_eq⟩
  have hint_abs : Integrable (fun x : Fin n → ℝ ↦ 2 * |(s x : ℝ) - 1|) μπ :=
    ((hmem_s.integrable one_le_two).abs).const_mul 2
  have hmix : probTvDist (bipartiteWishartProdLaw n 1) (ginibreReal 1 1) ≤
      2 * ∫ x, |(s x : ℝ) - 1| ∂μπ := by
    rw [htv_eq, hgauss_one, hbind]
    refine (probTvDist_bind_le_integral_of_le κ μπ (gaussianReal 0 1) hint_abs
      (fun _ ↦ by positivity)
      (fun x ↦ probTvDist_gaussianReal_zero_le_two_mul_abs (s x))).trans_eq ?_
    exact integral_const_mul 2 _
  have hcs : (∫ x, |(s x : ℝ) - 1| ∂μπ) ^ 2 ≤ ∫ x, ((s x : ℝ) - 1) ^ 2 ∂μπ := by
    have hvar : 0 ≤ Var[fun x ↦ |(s x : ℝ) - 1|; μπ] := variance_nonneg _ _
    have hmem_abs : MemLp (fun x : Fin n → ℝ ↦ |(s x : ℝ) - 1|) 2 μπ := hmem_s.abs
    rw [variance_eq_sub hmem_abs] at hvar
    have hsq_eq : (∫ x, ((fun y ↦ |(s y : ℝ) - 1|) ^ 2) x ∂μπ) =
        ∫ x, ((s x : ℝ) - 1) ^ 2 ∂μπ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [Pi.pow_apply, sq_abs]
    linarith
  have hvar_eval : ∫ x, ((s x : ℝ) - 1) ^ 2 ∂μπ = 2 / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs_eq : (fun x : Fin n → ℝ ↦ ((s x : ℝ) - 1) ^ 2) =
        (fun y : ℝ ↦ (y / (n : ℝ) - 1) ^ 2) ∘ fun x ↦ ∑ r : Fin n, x r ^ 2 := by
      funext x
      simp [s, Real.coe_toNNReal _ (by positivity : 0 ≤ (∑ r : Fin n, x r ^ 2) / (n : ℝ))]
    rw [hs_eq]
    change ∫ x, ((fun y : ℝ ↦ (y / (n : ℝ) - 1) ^ 2) ∘ fun x ↦ ∑ r : Fin n, x r ^ 2) x ∂μπ =
      2 / (n : ℝ)
    rw [hchi.integral_comp (Continuous.aestronglyMeasurable (by continuity))]
    have hmean := integral_id_chiSquaredMeasure (k := (n : ℝ)) (by positivity)
    have hvar := variance_id_chiSquaredMeasure (k := (n : ℝ)) (by positivity)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id_eq, hmean] at hvar
    have hsq_eq : (fun y : ℝ ↦ (y / (n : ℝ) - 1) ^ 2) =
        fun y ↦ (n : ℝ)⁻¹ ^ 2 * (y - (n : ℝ)) ^ 2 := by
      funext y; field_simp [hn0]
    simp_rw [hsq_eq, integral_const_mul, hvar]
    field_simp [hn0]
  have habs_le : ∫ x, |(s x : ℝ) - 1| ∂μπ ≤ Real.sqrt (2 / (n : ℝ)) := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact Real.sqrt_le_sqrt (hcs.trans_eq hvar_eval)
  exact hmix.trans (mul_le_mul_of_nonneg_left habs_le zero_le_two)

/-- Unconditional `d = 1` asymptotic convergence of `bipartiteWishartProdLaw n 1` to
`ginibreReal 1 1` in normalized total variation as `n → ∞` (under standard Lean axioms). -/
theorem tendsto_probTvDist_bipartiteWishartProdLaw_ginibreReal_fin_one :
    Tendsto (fun n : ℕ ↦ probTvDist (bipartiteWishartProdLaw n 1) (ginibreReal 1 1))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (2 / (n : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ probTvDist_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact probTvDist_bipartiteWishartProdLaw_ginibreReal_fin_one_le hn

/-- **Rank-deficiency sharpness at `n = 1, d = 2`**: `bipartiteWishartProdLaw 1 2` is supported on
rank-`≤ 1` singular matrices, whereas `ginibreReal 2 2` is nonsingular almost surely, so their
normalized total variation distance equals `1`. -/
theorem probTvDist_bipartiteWishartProdLaw_ginibreReal_one_two :
    probTvDist (bipartiteWishartProdLaw 1 2) (ginibreReal 2 2) = 1 := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | M.det = 0}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun continuous_id.matrix_det.measurable measurable_const
  have hmeas_bipart : Measurable
      (fun p : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        (Real.sqrt ((1 : ℕ) : ℝ))⁻¹ • (p.1ᵀ * p.2)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul
          (Matrix.measurable_apply.comp measurable_snd))
  have hleft : (bipartiteWishartProdLaw 1 2).real S = 1 := by
    rw [bipartiteWishartProdLaw, Measure.real, Measure.map_apply hmeas_bipart hS_meas]
    have hpre : (fun p : Matrix (Fin 1) (Fin 2) ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦
        (Real.sqrt ((1 : ℕ) : ℝ))⁻¹ • (p.1ᵀ * p.2)) ⁻¹' S = Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S,
        Matrix.det_fin_two, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_one, smul_eq_mul, Nat.cast_one, Real.sqrt_one, inv_one, one_mul]
      ring
    rw [hpre, measure_univ, ENNReal.toReal_one]
  have hright : (ginibreReal 2 2).real S = 0 := by
    let mp := measurePreserving_entry_ginibreReal 2 2
    have hpre : (fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ fun q : Fin 2 × Fin 2 ↦ G q.1 q.2) ⁻¹'
        {x : Fin 2 × Fin 2 → ℝ | x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0) = 0} = S := by
      ext G
      simp [S, Matrix.det_fin_two]
    have hm_meas : MeasurableSet
        {x : Fin 2 × Fin 2 → ℝ | x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0) = 0} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    rw [Measure.real, ← hpre, ← Measure.map_apply mp.measurable hm_meas, mp.map_eq]
    let mp2 := TauCeti.measurePreserving_piSplitAt
      (fun _ : Fin 2 × Fin 2 ↦ gaussianReal 0 1) (0, 0)
    let T : Set (ℝ × ({q : Fin 2 × Fin 2 // q ≠ (0, 0)} → ℝ)) :=
      {p | p.1 * p.2 ⟨(1, 1), by decide⟩ -
        p.2 ⟨(0, 1), by decide⟩ * p.2 ⟨(1, 0), by decide⟩ = 0}
    have hT_meas : MeasurableSet T := measurableSet_eq_fun (by fun_prop) measurable_const
    have hmeas_split : Measurable (Equiv.piSplitAt (0, 0) fun _ : Fin 2 × Fin 2 ↦ ℝ) :=
      (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
    have hsplit_pre : (Equiv.piSplitAt (0, 0) fun _ : Fin 2 × Fin 2 ↦ ℝ) ⁻¹' T =
        {x : Fin 2 × Fin 2 → ℝ | x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0) = 0} := rfl
    rw [← hsplit_pre, ← Measure.map_apply hmeas_split hT_meas, mp2.map_eq,
      Measure.prod_apply_symm hT_meas]
    have hzero :
        (lintegral (Measure.pi fun _ : {q : Fin 2 × Fin 2 // q ≠ (0, 0)} ↦ gaussianReal 0 1)
          fun y ↦ gaussianReal 0 1 ((fun x : ℝ ↦ (x, y)) ⁻¹' T)) = 0 := by
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hT_meas) |>.mpr ?_
      have hae : ∀ᵐ y
          ∂(Measure.pi fun _ : {q : Fin 2 × Fin 2 // q ≠ (0, 0)} ↦ gaussianReal 0 1),
          y ⟨(1, 1), by decide⟩ ≠ 0 := by
        have hlaw :
            HasLaw (fun y : {q : Fin 2 × Fin 2 // q ≠ (0, 0)} → ℝ ↦ y ⟨(1, 1), by decide⟩)
              (gaussianReal 0 1)
              (Measure.pi fun _ : {q : Fin 2 × Fin 2 // q ≠ (0, 0)} ↦ gaussianReal 0 1) :=
          (measurePreserving_eval
            (fun _ : {q : Fin 2 × Fin 2 // q ≠ (0, 0)} ↦ gaussianReal 0 1)
            ⟨(1, 1), by decide⟩).hasLaw
        have hz : (Measure.pi fun _ : {q : Fin 2 × Fin 2 // q ≠ (0, 0)} ↦ gaussianReal 0 1)
            {y | y ⟨(1, 1), by decide⟩ = 0} = 0 := by
          rw [show {y : {q : Fin 2 × Fin 2 // q ≠ (0, 0)} → ℝ | y ⟨(1, 1), by decide⟩ = 0} =
              (fun y ↦ y ⟨(1, 1), by decide⟩) ⁻¹' {0} from rfl,
            ← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton 0), hlaw.map_eq]
          let _ : NullSingletonClass (gaussianReal 0 1) :=
            nullSingletonClass_gaussianReal one_ne_zero
          exact measure_singleton 0
        exact ae_iff.mpr (by simpa using hz)
      filter_upwards [hae] with y hy
      let c : ℝ := y ⟨(0, 1), by decide⟩ * y ⟨(1, 0), by decide⟩ / y ⟨(1, 1), by decide⟩
      have hpre_y : (fun x : ℝ ↦ (x, y)) ⁻¹' T = {c} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, T, c]
        constructor
        · intro hx; exact (eq_div_iff hy).mpr (by linarith)
        · intro hx; subst hx; rw [div_mul_cancel₀ _ hy, sub_self]
      rw [hpre_y]
      let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton c
    rw [hzero, ENNReal.toReal_zero]
  have hge := abs_measureReal_sub_le_probTvDist (bipartiteWishartProdLaw 1 2)
    (ginibreReal 2 2) hS_meas
  rw [hleft, hright, sub_zero, abs_one] at hge
  exact le_antisymm (probTvDist_le_one _ _) hge

end BipartiteWishart

end PaperLib.ProbabilityTheory
