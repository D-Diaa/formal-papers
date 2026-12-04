module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.Probability.Distributions.Scheffe
import PaperLib.Analysis.Fourier.BochnerPlancherel
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Regularization
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.CharFun
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Multidimensional Fourier and Parseval–Plancherel Convergence in Total Variation

This module develops total-variation invariance and Fourier-analytic criteria for total-variation
convergence of probability measures on finite-dimensional real inner-product spaces under standard
Lean axioms:

1. **Translation and scaling invariance of `tvDist`**: pushforwards by translations `a + ·` and
   `· + a`, relative shifts between `v₁ + ·` and `v₂ + ·`, and nonzero scalings `c • ·` or `c * ·`
   preserve total-variation distance via `MeasureTheory.tvDist_map_eq_of_measurableEquiv`.
2. **Scheffé's lemma in `tvDist`**: an exact `L¹(ρ)` formula `tvDist_withDensity_ofReal` for
   measures with nonnegative integrable densities with respect to an arbitrary reference measure
   `ρ`, yielding `tendsto_tvDist_withDensity_of_tendsto_ae` along any countably generated filter.
3. **`L¹` Fourier convergence in `tvDist`**: under weak convergence `μs i → μ`, integrability of
   characteristic functions, and uniform `L¹` tail decay of `charFun (μs i)`, we obtain
   `∫ ‖charFun (μs i) - charFun μ‖ → 0` and `tvDist (μs i) μ → 0`.
4. **`L²` Fourier inversion and Parseval–Plancherel convergence in `tvDist`**: a finite measure `μ`
   with `charFun μ ∈ L²(volume)` admits a nonnegative density `f ∈ L¹(volume) ∩ L²(volume)` with
   `‖f‖₂ = (2π)^{-d/2} ‖charFun μ‖₂`, obtained by Gaussian regularization and weak convergence
   against compactly supported continuous functions. Combining the Parseval–Plancherel identity for
   density differences with Portmanteau bounds on balls gives `tvDist (μs i) μ → 0` from weak
   convergence and uniform `L²` tail decay of characteristic functions.
5. **Sharpness and concrete witnesses**: Gamma laws `gammaMeasure r θ` with shape `0 < r ≤ 1/2`
   have characteristic functions outside `L²(volume)` (and outside `L¹(volume)`), yet converge in
   total variation via Scheffé's lemma as the rate parameter converges; nondegenerate Gaussian laws
   illustrate the `L¹` Fourier criterion directly.

## Main declarations

* `MeasureTheory.tvDist_map_add_const_left`, `MeasureTheory.tvDist_map_add_const_right`,
  `MeasureTheory.tvDist_map_add_const_both`, `MeasureTheory.tvDist_map_add_const_both_right`,
  `MeasureTheory.tvDist_map_const_smul`, `MeasureTheory.tvDist_map_const_mul`
* `MeasureTheory.tvDist_withDensity_ofReal`,
  `MeasureTheory.tendsto_tvDist_withDensity_of_tendsto_ae`
* `MeasureTheory.tendsto_integral_norm_charFun_sub_of_integrable`,
  `MeasureTheory.tendsto_tvDist_of_tendsto_charFun_of_integrable`
* `MeasureTheory.eq_withDensity_of_memLp_charFun_two`,
  `MeasureTheory.eLpNorm_two_sub_eq_eLpNorm_charFun_sub`,
  `MeasureTheory.integral_sq_sub_eq_integral_norm_sq_charFun_sub`,
  `MeasureTheory.tendsto_eLpNorm_two_charFun_sub`,
  `MeasureTheory.tendsto_tvDist_of_tendsto_charFun_of_memLp_two`
* `MeasureTheory.tendsto_tvDist_gammaMeasure`,
  `MeasureTheory.tendsto_tvDist_gammaMeasure_of_r_lt_half`,
  `MeasureTheory.not_memLp_two_charFun_gammaMeasure_of_le_half`,
  `MeasureTheory.not_integrable_charFun_gammaMeasure_of_le_half`,
  `MeasureTheory.tendsto_tvDist_gaussianReal_of_tendsto`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexOrder ENNReal FourierTransform NNReal Real
open scoped RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Translation and scaling invariance of `tvDist` -/

section TranslationAndScaling

/-- Total-variation distance is invariant under simultaneous left translation. -/
theorem tvDist_map_add_const_left {α : Type*} [AddGroup α] [MeasurableSpace α]
    [MeasurableAdd α] (μ ν : Measure α) (a : α) :
    tvDist (μ.map (a + ·)) (ν.map (a + ·)) = tvDist μ ν := by
  simpa only [MeasurableEquiv.coe_addLeft] using
    tvDist_map_eq_of_measurableEquiv (MeasurableEquiv.addLeft a) μ ν

/-- Total-variation distance is invariant under simultaneous right translation. -/
theorem tvDist_map_add_const_right {α : Type*} [AddGroup α] [MeasurableSpace α]
    [MeasurableAdd α] (μ ν : Measure α) (a : α) :
    tvDist (μ.map (· + a)) (ν.map (· + a)) = tvDist μ ν := by
  simpa only [MeasurableEquiv.coe_addRight] using
    tvDist_map_eq_of_measurableEquiv (MeasurableEquiv.addRight a) μ ν

/-- Shifting two measures by `v₁` and `v₂` reduces total-variation distance to shifting the first
measure by `v₁ - v₂`. -/
theorem tvDist_map_add_const_both {α : Type*} [AddCommGroup α] [MeasurableSpace α]
    [MeasurableAdd α] (μ ν : Measure α) (v₁ v₂ : α) :
    tvDist (μ.map (v₁ + ·)) (ν.map (v₂ + ·)) = tvDist (μ.map ((v₁ - v₂) + ·)) ν := by
  have h1 : (μ.map (v₁ + ·)).map (-v₂ + ·) = μ.map ((v₁ - v₂) + ·) := by
    rw [Measure.map_map (measurable_const_add (-v₂)) (measurable_const_add v₁)]
    congr 1; ext x; dsimp only [Function.comp_apply]; abel
  have h2 : (ν.map (v₂ + ·)).map (-v₂ + ·) = ν := by
    rw [Measure.map_map (measurable_const_add (-v₂)) (measurable_const_add v₂)]
    have hid : ((-v₂ + ·) ∘ (v₂ + ·)) = id := by
      ext x; simp
    rw [hid, Measure.map_id]
  rw [← tvDist_map_add_const_left (μ.map (v₁ + ·)) (ν.map (v₂ + ·)) (-v₂), h1, h2]

/-- Shifting two measures by `v₁` and `v₂` reduces total-variation distance to shifting the second
measure by `v₂ - v₁`. -/
theorem tvDist_map_add_const_both_right {α : Type*} [AddCommGroup α] [MeasurableSpace α]
    [MeasurableAdd α] (μ ν : Measure α) (v₁ v₂ : α) :
    tvDist (μ.map (v₁ + ·)) (ν.map (v₂ + ·)) = tvDist μ (ν.map ((v₂ - v₁) + ·)) := by
  rw [tvDist_comm, tvDist_map_add_const_both, tvDist_comm]

/-- Total-variation distance is invariant under simultaneous nonzero scalar multiplication. -/
theorem tvDist_map_const_smul {G₀ α : Type*} [GroupWithZero G₀] [MulAction G₀ α]
    [MeasurableSpace α] [MeasurableConstSMul G₀ α] (μ ν : Measure α) {c : G₀} (hc : c ≠ 0) :
    tvDist (μ.map (c • ·)) (ν.map (c • ·)) = tvDist μ ν := by
  simpa only [MeasurableEquiv.coe_smul₀] using
    tvDist_map_eq_of_measurableEquiv (MeasurableEquiv.smul₀ c hc) μ ν

/-- Total-variation distance is invariant under simultaneous nonzero multiplication on a
measurable group with zero (such as `ℝ`). -/
theorem tvDist_map_const_mul {G₀ : Type*} [GroupWithZero G₀] [MeasurableSpace G₀]
    [MeasurableMul G₀] (μ ν : Measure G₀) {c : G₀} (hc : c ≠ 0) :
    tvDist (μ.map (c * ·)) (ν.map (c * ·)) = tvDist μ ν := by
  simpa only [MeasurableEquiv.coe_mulLeft₀] using
    tvDist_map_eq_of_measurableEquiv (MeasurableEquiv.mulLeft₀ c hc) μ ν

end TranslationAndScaling

/-! ### 2. Scheffé's lemma in `tvDist` -/

section ScheffeTV

private lemma isFiniteMeasure_withDensity_ofReal' {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {f : α → ℝ} (hf : Integrable f ρ) (hf_nn : 0 ≤ᵐ[ρ] f) :
    IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf hf_nn]
  exact ENNReal.ofReal_lt_top

private lemma withDensity_ofReal_real_eq_setIntegral {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {f : α → ℝ} (hf : Integrable f ρ) (hf_nn : 0 ≤ᵐ[ρ] f)
    {s : Set α} (hs : MeasurableSet s) :
    (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)).real s = ∫ x in s, f x ∂ρ := by
  rw [measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.restrict (ae_restrict_of_ae hf_nn)]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hf_nn))

/-- Exact `L¹(ρ)` formula for the total-variation distance between two measures with nonnegative
integrable densities with respect to an arbitrary reference measure `ρ`. -/
theorem tvDist_withDensity_ofReal {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {f g : α → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ)
    (hf_nn : 0 ≤ᵐ[ρ] f) (hg_nn : 0 ≤ᵐ[ρ] g) :
    tvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
      (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, |f x - g x| ∂ρ := by
  let f₁ : α → ℝ := fun x ↦ max (hf.aestronglyMeasurable.mk f x) 0
  let g₁ : α → ℝ := fun x ↦ max (hg.aestronglyMeasurable.mk g x) 0
  have hf_eq : f =ᵐ[ρ] f₁ := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, hf_nn] with x hx hnn
    have hmk : 0 ≤ hf.aestronglyMeasurable.mk f x := hx ▸ hnn
    exact hx.trans (max_eq_left hmk).symm
  have hg_eq : g =ᵐ[ρ] g₁ := by
    filter_upwards [hg.aestronglyMeasurable.ae_eq_mk, hg_nn] with x hx hnn
    have hmk : 0 ≤ hg.aestronglyMeasurable.mk g x := hx ▸ hnn
    exact hx.trans (max_eq_left hmk).symm
  have hf₁_meas : Measurable f₁ :=
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable).max measurable_const
  have hg₁_meas : Measurable g₁ :=
    (hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable).max measurable_const
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ le_max_right _ _
  have hg₁_nn : ∀ x, 0 ≤ g₁ x := fun x ↦ le_max_right _ _
  have hf₁_int : Integrable f₁ ρ := hf.congr hf_eq
  have hg₁_int : Integrable g₁ ρ := hg.congr hg_eq
  let μ₁ := ρ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  let μ₂ := ρ.withDensity fun x ↦ ENNReal.ofReal (g₁ x)
  have hμ₁_eq : ρ.withDensity (fun x ↦ ENNReal.ofReal (f x)) = μ₁ :=
    withDensity_congr_ae (hf_eq.mono fun x hx ↦ by simp [hx])
  have hμ₂_eq : ρ.withDensity (fun x ↦ ENNReal.ofReal (g x)) = μ₂ :=
    withDensity_congr_ae (hg_eq.mono fun x hx ↦ by simp [hx])
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal' hf₁_int (ae_of_all _ hf₁_nn)
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal' hg₁_int (ae_of_all _ hg₁_nn)
  let s : Set α := {x | g₁ x ≤ f₁ x}
  have hs : MeasurableSet s := measurableSet_le hg₁_meas hf₁_meas
  have hs_le : μ₂.restrict s ≤ μ₁.restrict s := by
    rw [restrict_withDensity hs, restrict_withDensity hs]
    refine withDensity_mono (ae_restrict_of_forall_mem hs fun x hx ↦ ?_)
    exact ENNReal.ofReal_le_ofReal hx
  have hsc_le : μ₁.restrict sᶜ ≤ μ₂.restrict sᶜ := by
    rw [restrict_withDensity hs.compl, restrict_withDensity hs.compl]
    refine withDensity_mono (ae_restrict_of_forall_mem hs.compl fun x hx ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (not_le.mp hx).le
  have htv_s : tvDist (μ₁.restrict s) (μ₂.restrict s) = ∫ x in s, |f₁ x - g₁ x| ∂ρ := by
    rw [tvDist_of_ge hs_le, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ,
      withDensity_ofReal_real_eq_setIntegral hf₁_int (ae_of_all _ hf₁_nn) hs,
      withDensity_ofReal_real_eq_setIntegral hg₁_int (ae_of_all _ hg₁_nn) hs,
      ← integral_sub hf₁_int.integrableOn hg₁_int.integrableOn]
    refine setIntegral_congr_fun hs fun x hx ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
  have htv_sc : tvDist (μ₁.restrict sᶜ) (μ₂.restrict sᶜ) = ∫ x in sᶜ, |f₁ x - g₁ x| ∂ρ := by
    rw [tvDist_of_le hsc_le, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ,
      withDensity_ofReal_real_eq_setIntegral hg₁_int (ae_of_all _ hg₁_nn) hs.compl,
      withDensity_ofReal_real_eq_setIntegral hf₁_int (ae_of_all _ hf₁_nn) hs.compl,
      ← integral_sub hg₁_int.integrableOn hf₁_int.integrableOn]
    refine setIntegral_congr_fun hs.compl fun x hx ↦ ?_
    have hle : f₁ x ≤ g₁ x := (not_le.mp hx).le
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h_split : ∫ x, |f₁ x - g₁ x| ∂ρ =
      (∫ x in s, |f₁ x - g₁ x| ∂ρ) + (∫ x in sᶜ, |f₁ x - g₁ x| ∂ρ) := by
    simpa only [Pi.sub_apply] using (integral_add_compl hs (hf₁_int.sub hg₁_int).abs).symm
  rw [hμ₁_eq, hμ₂_eq, ← tvDist_restrict_add_compl hs, htv_s, htv_sc, ← h_split]
  refine integral_congr_ae ?_
  filter_upwards [hf_eq, hg_eq] with x hfx hgx
  rw [hfx, hgx]

/-- **Scheffé's lemma in total variation.** Along any countably generated filter `l`, if finite
measures `μs i` and `μ` have nonnegative integrable densities `f i` and `g` with respect to a
reference measure `ρ` such that `f i → g` `ρ`-a.e. and `∫ f i ∂ρ → ∫ g ∂ρ`, then
`tvDist (μs i) μ → 0`. -/
theorem tendsto_tvDist_withDensity_of_tendsto_ae {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → Measure α} {μ : Measure α} {f : ι → α → ℝ} {g : α → ℝ}
    (hf : ∀ i, Integrable (f i) ρ) (hg : Integrable g ρ)
    (hf_nn : ∀ i, 0 ≤ᵐ[ρ] f i) (hg_nn : 0 ≤ᵐ[ρ] g)
    (hμs : ∀ i, μs i = ρ.withDensity fun x ↦ ENNReal.ofReal (f i x))
    (hμ : μ = ρ.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hlim : ∀ᵐ x ∂ρ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hint : Tendsto (fun i ↦ ∫ x, f i x ∂ρ) l (𝓝 (∫ x, g x ∂ρ))) :
    Tendsto (fun i ↦ tvDist (μs i) μ) l (𝓝 0) := by
  have hL1 := tendsto_integral_norm_sub_of_tendsto_integral hf hg hf_nn hlim hint
  have h_eq : ∀ i, tvDist (μs i) μ = ∫ x, ‖f i x - g x‖ ∂ρ := fun i ↦ by
    rw [hμs i, hμ, tvDist_withDensity_ofReal (hf i) hg (hf_nn i) hg_nn]
    rfl
  simpa only [h_eq] using hL1

end ScheffeTV

/-! ### 3. `L¹` Fourier convergence in total variation -/

section L1FourierTV

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
private lemma tendsto_charFun_of_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure V} {μ : ProbabilityMeasure V}
    (hconv : Tendsto μs l (𝓝 μ)) (z : V) :
    Tendsto (fun i ↦ charFun (μs i : Measure V) z) l (𝓝 (charFun (μ : Measure V) z)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hconv
  simp_rw [charFun_eq_integral_innerProbChar]
  exact hconv (BoundedContinuousFunction.innerProbChar z)

private lemma tendsto_setIntegral_compl_ball_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x) :
    Tendsto (fun n : ℕ ↦ ∫ x in (Metric.ball (0 : E) n)ᶜ, g x) atTop (𝓝 0) := by
  have hind : Tendsto (fun n : ℕ ↦
      ∫ x, (Metric.ball (0 : E) n)ᶜ.indicator g x) atTop (𝓝 (∫ _ : E, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n ↦ hg.aestronglyMeasurable.indicator (measurableSet_ball.compl)) hg
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hx : x ∈ (Metric.ball (0 : E) n)ᶜ
      · rw [indicator_of_mem hx, abs_of_nonneg (hg_nn x)]
      · rw [indicator_of_notMem hx, abs_zero]; exact hg_nn x
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      have hmem : x ∈ Metric.ball (0 : E) n := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hN.trans_le (Nat.cast_le.mpr hn)
      dsimp only
      rw [indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
  simp_rw [integral_indicator measurableSet_ball.compl] at hind
  simpa only [integral_zero] using hind

/-- If probability measures `μs i` converge weakly to `μ` along a countably generated filter `l`,
their characteristic functions are integrable, and their `L¹` tails vanish uniformly, then
`∫ ‖charFun (μs i) z - charFun μ z‖ dz → 0`. -/
theorem tendsto_integral_norm_charFun_sub_of_integrable
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure V} {μ : ProbabilityMeasure V}
    (hconv : Tendsto μs l (𝓝 μ))
    (h_int_s : ∀ i, Integrable (charFun (μs i : Measure V)) volume)
    (h_int : Integrable (charFun (μ : Measure V)) volume)
    (h_tail : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ i in l,
      ∫ z in {z : V | R ≤ ‖z‖}, ‖charFun (μs i : Measure V) z‖ < ε) :
    Tendsto (fun i ↦ ∫ z, ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖)
      l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_setIntegral_compl_ball_zero h_int.norm
    (fun _ ↦ norm_nonneg _)).eventually_lt_const (by linarith : (0 : ℝ) < ε / 4) |>.exists
  obtain ⟨R₂, hR₂⟩ := h_tail (ε / 4) (by positivity)
  let R : ℝ := max (N : ℝ) R₂
  have hcompl_eq : (Metric.ball (0 : V) R)ᶜ = {z : V | R ≤ ‖z‖} := by
    ext z; simp [Metric.mem_ball, dist_zero_right]
  have hsub₁ : (Metric.ball (0 : V) R)ᶜ ⊆ (Metric.ball (0 : V) N)ᶜ :=
    compl_subset_compl.mpr (Metric.ball_subset_ball (le_max_left _ _))
  have hsub₂ : (Metric.ball (0 : V) R)ᶜ ⊆ {z : V | R₂ ≤ ‖z‖} := by
    intro z hz
    rw [hcompl_eq] at hz
    exact (le_max_right (N : ℝ) R₂).trans hz
  have hμ_tail : ∫ z in (Metric.ball (0 : V) R)ᶜ, ‖charFun (μ : Measure V) z‖ < ε / 4 :=
    (setIntegral_mono_set h_int.norm.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
      hsub₁.eventuallySubset).trans_lt hN
  have h_ball : Tendsto
      (fun i ↦ ∫ z in Metric.ball (0 : V) R,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖) l (𝓝 0) := by
    have hbound : Integrable (fun _ : V ↦ (2 : ℝ)) (volume.restrict (Metric.ball (0 : V) R)) :=
      integrableOn_const measure_ball_lt_top.ne
    have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ : V ↦ (2 : ℝ))
      (Eventually.of_forall fun i ↦
        ((h_int_s i).sub h_int).norm.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun i ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        calc ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖
            ≤ ‖charFun (μs i : Measure V) z‖ + ‖charFun (μ : Measure V) z‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one z) (norm_charFun_le_one z)
          _ = 2 := by norm_num)
      hbound (ae_of_all _ fun z ↦ by
        simpa using (tendsto_charFun_of_tendsto hconv z).sub_const
          (charFun (μ : Measure V) z) |>.norm)
    simpa only [integral_zero, Pi.sub_apply] using hlim
  have h_ball_lt : ∀ᶠ i in l,
      ∫ z in Metric.ball (0 : V) R,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ < ε / 2 :=
    (Metric.tendsto_nhds.mp h_ball) (ε / 2) (by positivity) |>.mono fun i hi ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
        measurableSet_ball fun _ _ ↦ norm_nonneg _)] using hi
  filter_upwards [hR₂, h_ball_lt] with i hi_tail hi_ball
  have hi_tail' :
      ∫ z in (Metric.ball (0 : V) R)ᶜ, ‖charFun (μs i : Measure V) z‖ < ε / 4 :=
    (setIntegral_mono_set (h_int_s i).norm.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
      hsub₂.eventuallySubset).trans_lt hi_tail
  have h_out :
      ∫ z in (Metric.ball (0 : V) R)ᶜ,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ < ε / 2 := by
    have hle :
        ∫ z in (Metric.ball (0 : V) R)ᶜ,
          ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ≤
        ∫ z in (Metric.ball (0 : V) R)ᶜ,
          (‖charFun (μs i : Measure V) z‖ + ‖charFun (μ : Measure V) z‖) :=
      setIntegral_mono_on ((h_int_s i).sub h_int).norm.integrableOn
        ((h_int_s i).norm.add h_int.norm).integrableOn measurableSet_ball.compl
        fun z _ ↦ norm_sub_le _ _
    rw [integral_add (h_int_s i).norm.integrableOn h_int.norm.integrableOn] at hle
    linarith
  have h_split :
      ∫ z, ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ =
      (∫ z in Metric.ball (0 : V) R,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖) +
      (∫ z in (Metric.ball (0 : V) R)ᶜ,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖) :=
    (integral_add_compl measurableSet_ball ((h_int_s i).sub h_int).norm).symm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h_split]
  linarith

/-- **`L¹` Fourier convergence in total variation.** Under weak convergence `μs i → μ`,
integrability of characteristic functions, and uniform `L¹` tail decay of `charFun (μs i)`, the
total-variation distances `tvDist (μs i) μ` converge to `0`. -/
theorem tendsto_tvDist_of_tendsto_charFun_of_integrable
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure V} {μ : ProbabilityMeasure V}
    (hconv : Tendsto μs l (𝓝 μ))
    (h_int_s : ∀ i, Integrable (charFun (μs i : Measure V)) volume)
    (h_int : Integrable (charFun (μ : Measure V)) volume)
    (h_tail : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ i in l,
      ∫ z in {z : V | R ≤ ‖z‖}, ‖charFun (μs i : Measure V) z‖ < ε) :
    Tendsto (fun i ↦ tvDist (μs i : Measure V) (μ : Measure V)) l (𝓝 0) := by
  let F : ProbabilityMeasure V → V → ℂ := fun ν v ↦ charFun (ν : Measure V) ((-2 * π) • v)
  let dens : ProbabilityMeasure V → V → ℝ := fun ν x ↦ (𝓕⁻ (F ν) x).re
  have hF_int : ∀ ν : ProbabilityMeasure V, Integrable (charFun (ν : Measure V)) volume →
      Integrable (F ν) volume := fun ν hν ↦ hν.comp_smul TauCeti.neg_two_pi_ne_zero
  have hF_pd : ∀ ν : ProbabilityMeasure V, Matrix.PosSemidef fun a b : V ↦ F ν (a - b) :=
    fun ν ↦ TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
  have hF_cont : ∀ ν : ProbabilityMeasure V, Continuous (F ν) :=
    fun ν ↦ continuous_charFun.comp (continuous_const_smul _)
  have hdens_nn : ∀ ν : ProbabilityMeasure V, ∀ x, 0 ≤ dens ν x := fun ν x ↦
    TauCeti.fourierInv_re_nonneg_of_posSemidef (F ν) (hF_pd ν) (hF_cont ν) x
  have hdens_int : ∀ ν : ProbabilityMeasure V, Integrable (charFun (ν : Measure V)) volume →
      Integrable (dens ν) volume := fun ν hν ↦
    (TauCeti.integrable_fourierInv_of_posSemidef (F ν) (hF_pd ν) (hF_int ν hν)
      (hF_cont ν)).re
  have h_eq : ∀ ν : ProbabilityMeasure V, Integrable (charFun (ν : Measure V)) volume →
      (ν : Measure V) = volume.withDensity fun x ↦ ENNReal.ofReal (dens ν x) :=
    fun ν hν ↦ Measure.eq_withDensity_re_fourierInv_charFun hν
  have h_int_one : ∀ ν : ProbabilityMeasure V, Integrable (charFun (ν : Measure V)) volume →
      ∫ x, dens ν x = 1 := fun ν hν ↦ by
    have huniv : (ν : Measure V) Set.univ = 1 := measure_univ
    rw [h_eq ν hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hdens_int ν hν) (ae_of_all _ (hdens_nn ν))] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  have hL1 := tendsto_integral_norm_charFun_sub_of_integrable hconv h_int_s h_int h_tail
  have hdens_lim : ∀ x : V, Tendsto (fun i ↦ dens (μs i) x) l (𝓝 (dens μ x)) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa only [mul_zero] using
        hL1.const_mul |((-2 * π) ^ Module.finrank ℝ V)⁻¹|)
    have hdiff_int : Integrable (fun v ↦ F (μs i) v - F μ v) volume :=
      (hF_int (μs i) (h_int_s i)).sub (hF_int μ h_int)
    have hsub_eq : dens (μs i) x - dens μ x = (𝓕⁻ (fun v ↦ F (μs i) v - F μ v) x).re := by
      simp only [dens]
      rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
        Real.fourierInv_eq_fourier_neg]
      have hf := (hF_int (μs i) (h_int_s i)).fourier_sub (hF_int μ h_int)
      have hpt : (𝓕 (F (μs i)) (-x) - 𝓕 (F μ) (-x)) = 𝓕 (F (μs i) - F μ) (-x) :=
        (congrFun hf (-x)).symm
      rw [← Complex.sub_re, hpt]; rfl
    rw [Real.norm_eq_abs, hsub_eq]
    calc |(𝓕⁻ (fun v ↦ F (μs i) v - F μ v) x).re|
        ≤ ‖𝓕⁻ (fun v ↦ F (μs i) v - F μ v) x‖ := Complex.abs_re_le_norm _
      _ = ‖∫ v, Real.fourierChar ⟪v, x⟫ • (F (μs i) v - F μ v)‖ := by
          rw [Real.fourierInv_eq]
      _ ≤ ∫ v, ‖Real.fourierChar ⟪v, x⟫ • (F (μs i) v - F μ v)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v, ‖F (μs i) v - F μ v‖ := by
          refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
          dsimp only
          exact Circle.norm_smul _ _
      _ = |((-2 * π) ^ Module.finrank ℝ V)⁻¹| *
          ∫ z, ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ := by
          simpa only [F, smul_eq_mul] using Measure.integral_comp_smul volume
            (fun z ↦ ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖) (-2 * π)
  refine tendsto_tvDist_withDensity_of_tendsto_ae (fun i ↦ hdens_int (μs i) (h_int_s i))
    (hdens_int μ h_int) (fun i ↦ ae_of_all _ (hdens_nn (μs i))) (ae_of_all _ (hdens_nn μ))
    (fun i ↦ h_eq (μs i) (h_int_s i)) (h_eq μ h_int) (ae_of_all _ hdens_lim) ?_
  simp_rw [h_int_one _ (h_int_s _), h_int_one μ h_int]
  exact tendsto_const_nhds

end L1FourierTV

/-! ### 4. `L²` Fourier inversion and Parseval–Plancherel convergence in `tvDist` -/

section L2FourierTV

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma coeFn_fourierInv_toLp {f : V → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    ⇑(𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume] 𝓕⁻ f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

private lemma fourier_ofReal_density_eq_charFun {μ : Measure V}
    {f : V → ℝ} (hf_nn : 0 ≤ᵐ[volume] f) (hf_int : Integrable f volume)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (a : V) :
    𝓕 (fun q : V ↦ (f q : ℂ)) a = charFun μ ((-2 * π) • a) := by
  rw [TauCeti.fourier_eq_integral_fourierAtom_mul,
    ← TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul a, hμ,
    integral_withDensity_eq_integral_toReal_smul₀ (f := fun x ↦ ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hf_nn.mono fun q hq ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hq, Complex.real_smul, mul_comm]

private lemma eLpNorm_ofReal_eq {f : V → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x ↦ (f x : ℂ)) 2 volume = eLpNorm f 2 volume := by
  refine eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (ae_of_all _ fun x ↦ ?_)
  simp [Complex.norm_real]

/-- **Parseval–Plancherel identity for density differences.** If `μ₁, μ₂` are finite measures
with nonnegative `L¹ ∩ L²` Lebesgue densities `f₁, f₂`, then the `L²` norm of `f₁ - f₂` equals
`(2π)^{-dim(V)/2}` times the `L²` norm of `charFun μ₁ - charFun μ₂`. -/
theorem eLpNorm_two_sub_eq_eLpNorm_charFun_sub
    {μ₁ μ₂ : Measure V} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f₁ f₂ : V → ℝ}
    (hf₁_nn : 0 ≤ᵐ[volume] f₁) (hf₂_nn : 0 ≤ᵐ[volume] f₂)
    (hf₁_int : Integrable f₁ volume) (hf₂_int : Integrable f₂ volume)
    (hf₁_L2 : MemLp f₁ 2 volume) (hf₂_L2 : MemLp f₂ 2 volume)
    (hμ₁ : μ₁ = volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    (hμ₂ : μ₂ = volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) :
    eLpNorm (fun x ↦ f₁ x - f₂ x) 2 volume =
      ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)) *
        eLpNorm (fun z ↦ charFun μ₁ z - charFun μ₂ z) 2 volume := by
  have h1c_int : Integrable (fun q : V ↦ (f₁ q : ℂ)) volume := hf₁_int.ofReal
  have h2c_int : Integrable (fun q : V ↦ (f₂ q : ℂ)) volume := hf₂_int.ofReal
  have hsub_int : Integrable (fun q : V ↦ ((f₁ q - f₂ q : ℝ) : ℂ)) volume :=
    (hf₁_int.sub hf₂_int).ofReal
  have hsub_L2 : MemLp (fun q : V ↦ ((f₁ q - f₂ q : ℝ) : ℂ)) 2 volume :=
    memLp_iff.2 ((eLpNorm_ofReal_eq (hf₁_L2.sub hf₂_L2).aestronglyMeasurable).symm ▸
      (hf₁_L2.sub hf₂_L2).eLpNorm_lt_top)
  have hft_eq : 𝓕 (fun q : V ↦ ((f₁ q - f₂ q : ℝ) : ℂ)) =
      fun a ↦ charFun μ₁ ((-2 * π) • a) - charFun μ₂ ((-2 * π) • a) := by
    have hsub_fn : (fun q : V ↦ ((f₁ q - f₂ q : ℝ) : ℂ)) =
        (fun q : V ↦ (f₁ q : ℂ)) - (fun q : V ↦ (f₂ q : ℂ)) := by
      ext q; simp
    rw [hsub_fn, h1c_int.fourier_sub h2c_int]
    ext a
    simp only [Pi.sub_apply,
      fourier_ofReal_density_eq_charFun hf₁_nn hf₁_int hμ₁ a,
      fourier_ofReal_density_eq_charFun hf₂_nn hf₂_int hμ₂ a]
  have hmeas_diff : AEStronglyMeasurable (fun z : V ↦ charFun μ₁ z - charFun μ₂ z) volume :=
    (continuous_charFun.sub continuous_charFun).aestronglyMeasurable
  calc eLpNorm (fun x ↦ f₁ x - f₂ x) 2 volume
      = eLpNorm (fun x : V ↦ ((f₁ x - f₂ x : ℝ) : ℂ)) 2 volume :=
        (eLpNorm_ofReal_eq (hf₁_L2.sub hf₂_L2).aestronglyMeasurable).symm
    _ = eLpNorm (𝓕 (fun x : V ↦ ((f₁ x - f₂ x : ℝ) : ℂ))) 2 volume :=
        (hsub_int.eLpNorm_fourier_two_eq hsub_L2).symm
    _ = eLpNorm (fun a ↦ charFun μ₁ ((-2 * π) • a) - charFun μ₂ ((-2 * π) • a)) 2 volume := by
        rw [hft_eq]
    _ = ENNReal.ofReal (|-2 * π| ^ (-(Module.finrank ℝ V : ℝ) / 2)) *
          eLpNorm (fun z ↦ charFun μ₁ z - charFun μ₂ z) 2 volume :=
        eLpNorm_comp_smul_two hmeas_diff TauCeti.neg_two_pi_ne_zero
    _ = ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)) *
          eLpNorm (fun z ↦ charFun μ₁ z - charFun μ₂ z) 2 volume := by
        have habs : |-2 * π| = 2 * π := by
          rw [abs_of_neg (by linarith [Real.pi_pos])]; ring
        rw [habs]

private lemma integral_norm_sq_eq_eLpNorm_two_sq {E : Type*} [NormedAddCommGroup E]
    {g : V → E} (hg : MemLp g 2 volume) :
    ∫ x, ‖g x‖ ^ 2 = (eLpNorm g 2 volume).toReal ^ 2 := by
  have hsq : ∫ x, ‖g x‖ ^ 2 = ENNReal.toReal (∫⁻ x, (‖g x‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) := by
    have hint_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint_sq.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two]
  have hel : eLpNorm g 2 volume = (∫⁻ x, (‖g x‖ₑ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
        hg.aestronglyMeasurable
  rw [hsq, hel, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Integral form of the Parseval–Plancherel identity for density differences:
`∫ (f₁ - f₂)² = (2π)^{-dim(V)} ∫ ‖charFun μ₁ - charFun μ₂‖²`. -/
theorem integral_sq_sub_eq_integral_norm_sq_charFun_sub
    {μ₁ μ₂ : Measure V} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f₁ f₂ : V → ℝ}
    (hf₁_nn : 0 ≤ᵐ[volume] f₁) (hf₂_nn : 0 ≤ᵐ[volume] f₂)
    (hf₁_int : Integrable f₁ volume) (hf₂_int : Integrable f₂ volume)
    (hf₁_L2 : MemLp f₁ 2 volume) (hf₂_L2 : MemLp f₂ 2 volume)
    (hμ₁ : μ₁ = volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    (hμ₂ : μ₂ = volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) :
    ∫ x, (f₁ x - f₂ x) ^ 2 =
      (2 * π) ^ (-(Module.finrank ℝ V : ℝ)) *
        ∫ z, ‖charFun μ₁ z - charFun μ₂ z‖ ^ 2 := by
  have hsub_L2 : MemLp (fun x ↦ f₁ x - f₂ x) 2 volume := hf₁_L2.sub hf₂_L2
  have hel := eLpNorm_two_sub_eq_eLpNorm_charFun_sub hf₁_nn hf₂_nn hf₁_int hf₂_int hf₁_L2 hf₂_L2
    hμ₁ hμ₂
  have hc_pos : 0 < (2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hc_ne : ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)) ≠ 0 :=
    ENNReal.ofReal_pos.mpr hc_pos |>.ne'
  have hφ_L2 : MemLp (fun z ↦ charFun μ₁ z - charFun μ₂ z) 2 volume := by
    rw [memLp_iff]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hmul_top : eLpNorm (fun x ↦ f₁ x - f₂ x) 2 volume = ⊤ := by
      rw [hel, htop, ENNReal.mul_top hc_ne]
    exact hsub_L2.eLpNorm_lt_top.ne hmul_top
  have h1 : ∫ x, (f₁ x - f₂ x) ^ 2 = (eLpNorm (fun x ↦ f₁ x - f₂ x) 2 volume).toReal ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sq_eq_eLpNorm_two_sq hsub_L2
  have h2 : ∫ z, ‖charFun μ₁ z - charFun μ₂ z‖ ^ 2 =
      (eLpNorm (fun z ↦ charFun μ₁ z - charFun μ₂ z) 2 volume).toReal ^ 2 :=
    integral_norm_sq_eq_eLpNorm_two_sq hφ_L2
  rw [h1, h2, hel, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le, mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

omit [FiniteDimensional ℝ V] [BorelSpace V] in
private lemma charFun_smul_real_measure {μ : Measure V} {c : ℝ} (hc : 0 ≤ c) (t : V) :
    charFun ((ENNReal.ofReal c) • μ) t = (c : ℂ) * charFun μ t := by
  rw [charFun_apply, charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal hc,
    Complex.real_smul]

/-- **`L²` Fourier inversion for finite measures.** A finite measure `μ` on a finite-dimensional
real inner-product space whose characteristic function lies in `L²(volume)` admits a nonnegative
density `f ∈ L¹(volume) ∩ L²(volume)` with `μ = volume.withDensity (ENNReal.ofReal ∘ f)` and
`‖f‖₂ = (2π)^{-dim(V)/2} ‖charFun μ‖₂`. -/
theorem eq_withDensity_of_memLp_charFun_two {μ : Measure V} [IsFiniteMeasure μ]
    (hμ : MemLp (charFun μ) 2 volume) :
    ∃ f : V → ℝ, 0 ≤ᵐ[volume] f ∧ Integrable f volume ∧ MemLp f 2 volume ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      eLpNorm f 2 volume =
        ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)) *
          eLpNorm (charFun μ) 2 volume := by
  by_cases hμ0 : μ = 0
  · refine ⟨0, ae_of_all _ fun _ ↦ le_rfl, integrable_zero _ _ _, MemLp.zero, ?_, ?_⟩
    · simp [hμ0]
    · rw [hμ0, show charFun (0 : Measure V) = 0 from funext fun _ ↦ charFun_zero_measure]
      simp
  have hc_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hμ0).ne' (measure_ne_top _ _)
  let c : ℝ := μ.real Set.univ
  let F : V → ℂ := fun v ↦ charFun μ ((-2 * π) • v)
  have hF_cont : Continuous F := continuous_charFun.comp (continuous_const_smul _)
  have hF_bdd : ∀ v, ‖F v‖ ≤ c := fun v ↦ norm_charFun_le _
  have hF_pd : Matrix.PosSemidef fun a b : V ↦ F (a - b) :=
    TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
  have hF_L2 : MemLp F 2 volume := by
    rw [memLp_iff, eLpNorm_comp_smul_two hμ.aestronglyMeasurable TauCeti.neg_two_pi_ne_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.eLpNorm_lt_top
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let Fₙ : ℕ → V → ℂ := fun n ↦ TauCeti.gaussianRegularize F (ε n)
  have hFn_pd : ∀ n, Matrix.PosSemidef fun a b : V ↦ Fₙ n (a - b) := fun n ↦
    TauCeti.posSemidef_gaussianRegularize hF_pd (hε_pos n).le
  have hFn_cont : ∀ n, Continuous (Fₙ n) := fun n ↦
    TauCeti.continuous_gaussianRegularize hF_cont (ε n)
  have hFn_int : ∀ n, Integrable (Fₙ n) volume := fun n ↦
    TauCeti.integrable_gaussianRegularize hF_bdd hF_cont.aestronglyMeasurable (hε_pos n)
  have hFn_le_F : ∀ n v, ‖Fₙ n v‖ ≤ ‖F v‖ := fun n v ↦ by
    simp only [Fₙ, TauCeti.gaussianRegularize_apply, norm_mul, Complex.norm_exp]
    have hre : (-(↑(ε n * ‖v‖ ^ 2) : ℂ)).re ≤ 0 := by
      simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
      positivity
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
  have hFn_L2 : ∀ n, MemLp (Fₙ n) 2 volume := fun n ↦
    hF_L2.mono (hFn_cont n).aestronglyMeasurable (ae_of_all _ (hFn_le_F n))
  let gₙ : ℕ → V → ℝ := fun n x ↦ (𝓕⁻ (Fₙ n) x).re
  have hgₙ_nn : ∀ n x, 0 ≤ gₙ n x := fun n x ↦
    TauCeti.fourierInv_re_nonneg_of_posSemidef (Fₙ n) (hFn_pd n) (hFn_cont n) x
  have hgₙ_real : ∀ n x, 𝓕⁻ (Fₙ n) x = ((gₙ n x : ℝ) : ℂ) := fun n x ↦
    TauCeti.fourierInv_eq_re_of_posSemidef (Fₙ n) (hFn_pd n) x
  have hgₙ_cont : ∀ n, Continuous (gₙ n) := fun n ↦
    Complex.continuous_re.comp (hFn_int n).continuous_fourierInv
  have hgₙ_int : ∀ n, Integrable (gₙ n) volume := fun n ↦
    (TauCeti.integrable_fourierInv_of_posSemidef (Fₙ n) (hFn_pd n) (hFn_int n) (hFn_cont n)).re
  let νₙ : ℕ → Measure V := fun n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (gₙ n x)
  have hνₙ_rep : ∀ n v, ∫ q, TauCeti.fourierAtom v q ∂(νₙ n) = Fₙ n v := fun n v ↦
    TauCeti.integral_fourierAtom_withDensity_re_fourierInv (Fₙ n) (hFn_pd n) (hFn_int n)
      (hFn_cont n) v
  have hνₙ_univ : ∀ n, (νₙ n) Set.univ = ENNReal.ofReal c := fun n ↦ by
    have h0 := hνₙ_rep n 0
    simp only [TauCeti.fourierAtom_zero_left, integral_const] at h0
    have hF0 : Fₙ n 0 = (c : ℂ) := by
      simp [Fₙ, F, c, Measure.real]
    rw [hF0, Complex.real_smul, mul_one] at h0
    have : IsFiniteMeasure (νₙ n) := isFiniteMeasure_withDensity_ofReal' (hgₙ_int n)
      (ae_of_all _ (hgₙ_nn n))
    have hreal : (νₙ n).real Set.univ = c :=
      Complex.ofReal_injective (by simpa only [Measure.real] using h0)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (νₙ n) Set.univ), ← measureReal_def, hreal]
  let uₙ : ℕ → Lp ℂ 2 (volume : Measure V) := fun n ↦ (hFn_L2 n).toLp (Fₙ n)
  let u : Lp ℂ 2 (volume : Measure V) := hF_L2.toLp F
  have hu_tendsto : Tendsto uₙ atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_sq_tendsto : Tendsto (fun n ↦ ‖uₙ n - u‖ ^ 2) atTop (𝓝 0) := by
      have h_eq : ∀ n, ‖uₙ n - u‖ ^ 2 = ∫ v, ‖Fₙ n v - F v‖ ^ 2 := fun n ↦ by
        have hdiff_L2 : MemLp (Fₙ n - F) 2 volume := (hFn_L2 n).sub hF_L2
        have hLp_eq : uₙ n - u = hdiff_L2.toLp (Fₙ n - F) :=
          (MemLp.toLp_sub (hFn_L2 n) hF_L2).symm
        rw [hLp_eq, Lp.norm_def, eLpNorm_congr_ae hdiff_L2.coeFn_toLp,
          ← integral_norm_sq_eq_eLpNorm_two_sq hdiff_L2]
        rfl
      simp_rw [h_eq]
      have hdom : Integrable (fun v ↦ (2 * ‖F v‖) ^ 2) volume :=
        (((memLp_two_iff_integrable_sq_norm
          hF_L2.aestronglyMeasurable).mp hF_L2).const_mul 4).congr
            (ae_of_all _ fun v ↦ by ring)
      have hlim : Tendsto (fun n ↦ ∫ v, ‖Fₙ n v - F v‖ ^ 2) atTop (𝓝 (∫ _ : V, (0 : ℝ))) :=
        tendsto_integral_of_dominated_convergence (fun v ↦ (2 * ‖F v‖) ^ 2)
          (fun n ↦ ((hFn_cont n).sub hF_cont).norm.pow 2 |>.aestronglyMeasurable) hdom
          (fun n ↦ ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 : ‖Fₙ n v - F v‖ ≤ 2 * ‖F v‖ :=
              (norm_sub_le _ _).trans (by linarith [hFn_le_F n v])
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
          (ae_of_all _ fun v ↦ by
            simpa only [Fₙ, Function.comp_apply, sub_self, norm_zero,
              zero_pow (by norm_num : 2 ≠ 0)] using
              (((TauCeti.tendsto_gaussianRegularize F v).comp hε_lim).sub_const
                (F v)).norm.pow 2)
      simpa only [integral_zero] using hlim
    have h_sqrt : Tendsto (fun n ↦ √(‖uₙ n - u‖ ^ 2)) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp h_sq_tendsto
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h_sqrt
  let wₙ : ℕ → Lp ℂ 2 (volume : Measure V) := fun n ↦ 𝓕⁻ (uₙ n)
  let w : Lp ℂ 2 (volume : Measure V) := 𝓕⁻ u
  have hw_tendsto : Tendsto wₙ atTop (𝓝 w) :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.continuous.continuousAt.tendsto.comp hu_tendsto
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hw_tendsto).exists_seq_tendsto_ae
  have hwn_eq : ∀ n, (wₙ n : V → ℂ) =ᵐ[volume] fun x ↦ ((gₙ n x : ℝ) : ℂ) := fun n ↦ by
    filter_upwards [coeFn_fourierInv_toLp (hFn_int n) (hFn_L2 n)] with x hx
    rw [hx, hgₙ_real n x]
  have hns_complex : ∀ᵐ x ∂volume,
      Tendsto (fun k ↦ ((gₙ (ns k) x : ℝ) : ℂ)) atTop (𝓝 (w x)) := by
    have hall : ∀ᵐ x ∂volume, ∀ k, wₙ (ns k) x = ((gₙ (ns k) x : ℝ) : ℂ) :=
      ae_all_iff.mpr fun k ↦ hwn_eq (ns k)
    filter_upwards [hns_ae, hall] with x hx hkx
    exact hx.congr fun k ↦ hkx k
  let f : V → ℝ := fun x ↦ max (w x).re 0
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ le_max_right _ _
  have hlim_re : ∀ᵐ x ∂volume, Tendsto (fun k ↦ gₙ (ns k) x) atTop (𝓝 (f x)) := by
    filter_upwards [hns_complex] with x hx
    have hre : Tendsto (fun k ↦ gₙ (ns k) x) atTop (𝓝 (w x).re) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hx).congr fun _ ↦ Complex.ofReal_re _
    have hw_nn : 0 ≤ (w x).re := ge_of_tendsto hre (Eventually.of_forall fun k ↦ hgₙ_nn (ns k) x)
    rwa [show f x = (w x).re from max_eq_left hw_nn]
  have hf_complex_ae : (fun x ↦ (f x : ℂ)) =ᵐ[volume] w := by
    filter_upwards [hns_complex] with x hx
    have hre : Tendsto (fun k ↦ gₙ (ns k) x) atTop (𝓝 (w x).re) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hx).congr fun _ ↦ Complex.ofReal_re _
    have him : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (w x).im) :=
      (Complex.continuous_im.continuousAt.tendsto.comp hx).congr fun _ ↦ Complex.ofReal_im _
    have hw_nn : 0 ≤ (w x).re := ge_of_tendsto hre (Eventually.of_forall fun k ↦ hgₙ_nn (ns k) x)
    have hw_im : (w x).im = 0 := tendsto_nhds_unique him tendsto_const_nhds
    apply Complex.ext
    · simp only [Complex.ofReal_re, f, max_eq_left hw_nn]
    · simp only [Complex.ofReal_im, hw_im]
  have hf_meas : AEStronglyMeasurable f volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable w)).sup aestronglyMeasurable_const
  have hf_L2 : MemLp f 2 volume := by
    rw [memLp_iff, ← eLpNorm_ofReal_eq hf_meas, eLpNorm_congr_ae hf_complex_ae]
    exact (Lp.memLp w).eLpNorm_lt_top
  have hf_int : Integrable f volume := by
    refine ⟨hf_L2.aestronglyMeasurable, ?_⟩
    have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂volume ≤ ENNReal.ofReal c := by
      have hlim_en : ∀ᵐ x ∂volume,
          liminf (fun k ↦ ENNReal.ofReal (gₙ (ns k) x)) atTop = ENNReal.ofReal (f x) := by
        filter_upwards [hlim_re] with x hx
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq
      calc ∫⁻ x, ENNReal.ofReal (f x) ∂volume
          = ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (gₙ (ns k) x)) atTop ∂volume :=
            lintegral_congr_ae (EventuallyEq.symm hlim_en)
        _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (gₙ (ns k) x) ∂volume) atTop :=
            lintegral_liminf_le' fun k ↦
              (ENNReal.measurable_ofReal.comp (hgₙ_cont (ns k)).measurable).aemeasurable
        _ = ENNReal.ofReal c := by
            have hconst : ∀ k, ∫⁻ x, ENNReal.ofReal (gₙ (ns k) x) ∂volume = ENNReal.ofReal c :=
              fun k ↦ by simpa only [νₙ, withDensity_apply _ MeasurableSet.univ,
                Measure.restrict_univ] using hνₙ_univ (ns k)
            simp_rw [hconst, liminf_const]
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  let σ : Measure V := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal' hf_int (ae_of_all _ hf_nn)
  let Pₙ : ℕ → ProbabilityMeasure V := fun n ↦
    ⟨(ENNReal.ofReal c⁻¹) • νₙ n, ⟨by
      rw [smul_apply, smul_eq_mul, hνₙ_univ n, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]⟩⟩
  let P : ProbabilityMeasure V :=
    ⟨(ENNReal.ofReal c⁻¹) • μ, ⟨by
      rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
        ← measureReal_def, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one]⟩⟩
  have hP_conv : Tendsto Pₙ atTop (𝓝 P) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    have hchar_n : ∀ n, charFun (Pₙ n : Measure V) t =
        (c⁻¹ : ℂ) * Fₙ n ((-2 * π)⁻¹ • t) := fun n ↦ by
      change charFun ((ENNReal.ofReal c⁻¹) • νₙ n) t = _
      rw [charFun_smul_real_measure (inv_nonneg.mpr hc_pos.le)]
      have ht_eq : t = (-2 * π) • ((-2 * π)⁻¹ • t) := by
        rw [smul_smul, mul_inv_cancel₀ TauCeti.neg_two_pi_ne_zero, one_smul]
      conv_lhs => rw [ht_eq]
      rw [← TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul,
        hνₙ_rep n ((-2 * π)⁻¹ • t), Complex.ofReal_inv]
    have hchar_P : charFun (P : Measure V) t = (c⁻¹ : ℂ) * F ((-2 * π)⁻¹ • t) := by
      change charFun ((ENNReal.ofReal c⁻¹) • μ) t = _
      rw [charFun_smul_real_measure (inv_nonneg.mpr hc_pos.le)]
      simp only [c, F, smul_smul, mul_inv_cancel₀ TauCeti.neg_two_pi_ne_zero, one_smul,
        Complex.ofReal_inv]
    simp_rw [hchar_n, hchar_P]
    exact tendsto_const_nhds.mul ((TauCeti.tendsto_gaussianRegularize F _).comp hε_lim)
  have hμ_eq : μ = σ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun ψ ↦ ?_
    let φ : V →ᵇ ℝ := ψ.toBoundedContinuousFunction
    have h_weak : Tendsto (fun k ↦ ∫ x, ψ x ∂(νₙ (ns k))) atTop (𝓝 (∫ x, ψ x ∂μ)) := by
      have hφ_lim : Tendsto (fun n ↦ ∫ x, φ x ∂(Pₙ n : Measure V)) atTop
          (𝓝 (∫ x, φ x ∂(P : Measure V))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_conv) φ
      have h_scale : Tendsto (fun n ↦ c * ∫ x, φ x ∂(Pₙ n : Measure V)) atTop
          (𝓝 (c * ∫ x, φ x ∂(P : Measure V))) := tendsto_const_nhds.mul hφ_lim
      have h_lhs : ∀ n, c * ∫ x, φ x ∂(Pₙ n : Measure V) = ∫ x, ψ x ∂(νₙ n) := fun n ↦ by
        change c * ∫ x, ψ x ∂((ENNReal.ofReal c⁻¹) • νₙ n) = _
        rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      have h_rhs : c * ∫ x, φ x ∂(P : Measure V) = ∫ x, ψ x ∂μ := by
        change c * ∫ x, ψ x ∂((ENNReal.ofReal c⁻¹) • μ) = _
        rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      simp_rw [h_lhs, h_rhs] at h_scale
      exact h_scale.comp hns_mono.tendsto_atTop
    have h_L2_side : Tendsto (fun k ↦ ∫ x, ψ x ∂(νₙ (ns k))) atTop (𝓝 (∫ x, ψ x ∂σ)) := by
      have hψ_L2 : MemLp (fun x ↦ ψ x) 2 volume := by
        have hsq_int : Integrable (fun x ↦ (ψ x) ^ 2) volume :=
          ((ψ.continuous.mul ψ.continuous).integrable_of_hasCompactSupport
            ψ.hasCompactSupport.mul_left).congr (ae_of_all _ fun x ↦ (sq (ψ x)).symm)
        exact (memLp_two_iff_integrable_sq ψ.continuous.aestronglyMeasurable).mpr hsq_int
      have hgₙ_L2 : ∀ n, MemLp (gₙ n) 2 volume := fun n ↦ by
        have hmeas : AEStronglyMeasurable (gₙ n) volume := (hgₙ_cont n).aestronglyMeasurable
        have hmem_w : MemLp (wₙ n : V → ℂ) 2 volume := Lp.memLp _
        have h_ae : (fun x ↦ (gₙ n x : ℂ)) =ᵐ[volume] (wₙ n : V → ℂ) := (hwn_eq n).symm
        rw [memLp_iff, ← eLpNorm_ofReal_eq hmeas, eLpNorm_congr_ae h_ae]
        exact hmem_w.eLpNorm_lt_top
      have h_int_ν : ∀ k, ∫ x, ψ x ∂(νₙ (ns k)) = ∫ x, gₙ (ns k) x * ψ x := fun k ↦ by
        rw [integral_withDensity_eq_integral_toReal_smul₀
          (f := fun x ↦ ENNReal.ofReal (gₙ (ns k) x))
          (ENNReal.measurable_ofReal.comp (hgₙ_cont (ns k)).measurable).aemeasurable
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hgₙ_nn (ns k) x), smul_eq_mul]
      have h_int_σ : ∫ x, ψ x ∂σ = ∫ x, f x * ψ x := by
        rw [integral_withDensity_eq_integral_toReal_smul₀
          (f := fun x ↦ ENNReal.ofReal (f x))
          (ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hf_nn x), smul_eq_mul]
      simp_rw [h_int_ν, h_int_σ]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_diff_L2_lim : Tendsto (fun k ↦ ‖(hgₙ_L2 (ns k)).toLp (gₙ (ns k)) - hf_L2.toLp f‖)
          atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.mp (hw_tendsto.comp hns_mono.tendsto_atTop))
        have h_eq1 : ‖(hgₙ_L2 (ns k)).toLp (gₙ (ns k)) - hf_L2.toLp f‖ =
            (eLpNorm (fun x ↦ gₙ (ns k) x - f x) 2 volume).toReal := by
          have hsub := (hgₙ_L2 (ns k)).sub hf_L2
          rw [← MemLp.toLp_sub, Lp.norm_def, eLpNorm_congr_ae hsub.coeFn_toLp]
          rfl
        have hae : (⇑(wₙ (ns k) - w) : V → ℂ) =ᵐ[volume] fun x ↦ wₙ (ns k) x - w x :=
          Lp.coeFn_sub _ _
        have h_eq2 : ‖wₙ (ns k) - w‖ =
            (eLpNorm (fun x ↦ (wₙ (ns k) x - w x)) 2 volume).toReal := by
          rw [Lp.norm_def, eLpNorm_congr_ae hae]
        have hw_ne_top : eLpNorm (fun x ↦ wₙ (ns k) x - w x) 2 volume ≠ ⊤ := by
          rw [← eLpNorm_congr_ae hae]
          exact Lp.eLpNorm_ne_top _
        dsimp only [Function.comp_apply]
        rw [h_eq1, h_eq2]
        refine ENNReal.toReal_mono hw_ne_top ?_
        have hae_le : ∀ᵐ x ∂volume, ‖gₙ (ns k) x - f x‖ ≤ ‖wₙ (ns k) x - w x‖ := by
          filter_upwards [hwn_eq (ns k), hf_complex_ae] with x hwx hfx
          have hre : gₙ (ns k) x - f x = (wₙ (ns k) x - w x).re := by
            rw [hwx, ← hfx]; simp
          rw [hre, Real.norm_eq_abs]
          exact Complex.abs_re_le_norm _
        exact eLpNorm_mono_ae ((hgₙ_L2 (ns k)).sub hf_L2).aestronglyMeasurable hae_le
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [zero_mul] using h_diff_L2_lim.mul_const ‖hψ_L2.toLp (fun x ↦ ψ x)‖)
      have h_int_sub : (∫ x, gₙ (ns k) x * ψ x) - ∫ x, f x * ψ x =
          ⟪(hgₙ_L2 (ns k)).toLp (gₙ (ns k)) - hf_L2.toLp f,
            hψ_L2.toLp (fun x ↦ ψ x)⟫ := by
        have h1 : Integrable (fun x ↦ gₙ (ns k) x * ψ x) volume :=
          L2.integrable_inner ((hgₙ_L2 (ns k)).toLp (gₙ (ns k))) (hψ_L2.toLp _) |>.congr
            (by filter_upwards [(hgₙ_L2 (ns k)).coeFn_toLp, hψ_L2.coeFn_toLp] with x h1 h2
                simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm])
        have h2 : Integrable (fun x ↦ f x * ψ x) volume :=
          L2.integrable_inner (hf_L2.toLp f) (hψ_L2.toLp _) |>.congr
            (by filter_upwards [hf_L2.coeFn_toLp, hψ_L2.coeFn_toLp] with x h1 h2
                simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm])
        rw [← integral_sub h1 h2, L2.inner_def]
        refine integral_congr_ae ?_
        have hae_sub : (⇑((hgₙ_L2 (ns k)).toLp (gₙ (ns k)) - hf_L2.toLp f) : V → ℝ) =ᵐ[volume]
            fun x ↦ gₙ (ns k) x - f x := by
          filter_upwards [Lp.coeFn_sub ((hgₙ_L2 (ns k)).toLp (gₙ (ns k))) (hf_L2.toLp f),
            (hgₙ_L2 (ns k)).coeFn_toLp, hf_L2.coeFn_toLp] with x hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, h2]
        filter_upwards [hae_sub, hψ_L2.coeFn_toLp] with x hx1 hx2
        simp only [RCLike.inner_apply, conj_trivial, hx1, hx2]
        ring
      rw [h_int_sub, Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    exact tendsto_nhds_unique h_weak h_L2_side
  refine ⟨f, ae_of_all _ hf_nn, hf_int, hf_L2, hμ_eq, ?_⟩
  have hel := eLpNorm_two_sub_eq_eLpNorm_charFun_sub (μ₁ := μ) (μ₂ := 0)
    (ae_of_all _ hf_nn) (ae_of_all _ fun _ ↦ le_rfl) hf_int (integrable_zero _ _ _)
    hf_L2 MemLp.zero hμ_eq (by simp)
  simpa only [Pi.zero_apply, sub_zero, charFun_zero_measure] using hel

/-- If probability measures `μs i` converge weakly to `μ` along a countably generated filter `l`,
their characteristic functions lie in `L²(volume)`, and their `L²` tails vanish uniformly, then
`∫ ‖charFun (μs i) z - charFun μ z‖² dz → 0`. -/
theorem tendsto_eLpNorm_two_charFun_sub
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure V} {μ : ProbabilityMeasure V}
    (hconv : Tendsto μs l (𝓝 μ))
    (h_L2_s : ∀ i, MemLp (charFun (μs i : Measure V)) 2 volume)
    (h_L2 : MemLp (charFun (μ : Measure V)) 2 volume)
    (h_tail : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ i in l,
      ∫ z in {z : V | R ≤ ‖z‖}, ‖charFun (μs i : Measure V) z‖ ^ 2 < ε) :
    Tendsto (fun i ↦ ∫ z, ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2)
      l (𝓝 0) := by
  have hμ_sq : Integrable (fun z ↦ ‖charFun (μ : Measure V) z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm h_L2.aestronglyMeasurable).mp h_L2
  have hμs_sq : ∀ i, Integrable (fun z ↦ ‖charFun (μs i : Measure V) z‖ ^ 2) volume := fun i ↦
    (memLp_two_iff_integrable_sq_norm (h_L2_s i).aestronglyMeasurable).mp (h_L2_s i)
  have hdiff_sq : ∀ i,
      Integrable (fun z ↦ ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2)
        volume := fun i ↦
    (memLp_two_iff_integrable_sq_norm ((h_L2_s i).sub h_L2).aestronglyMeasurable).mp
      ((h_L2_s i).sub h_L2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_setIntegral_compl_ball_zero hμ_sq
    (fun _ ↦ sq_nonneg _)).eventually_lt_const (by linarith : (0 : ℝ) < ε / 8) |>.exists
  obtain ⟨R₂, hR₂⟩ := h_tail (ε / 8) (by positivity)
  let R : ℝ := max (N : ℝ) R₂
  have hcompl_eq : (Metric.ball (0 : V) R)ᶜ = {z : V | R ≤ ‖z‖} := by
    ext z; simp [Metric.mem_ball, dist_zero_right]
  have hsub₁ : (Metric.ball (0 : V) R)ᶜ ⊆ (Metric.ball (0 : V) N)ᶜ :=
    compl_subset_compl.mpr (Metric.ball_subset_ball (le_max_left _ _))
  have hsub₂ : (Metric.ball (0 : V) R)ᶜ ⊆ {z : V | R₂ ≤ ‖z‖} := by
    intro z hz
    rw [hcompl_eq] at hz
    exact (le_max_right (N : ℝ) R₂).trans hz
  have hμ_tail : ∫ z in (Metric.ball (0 : V) R)ᶜ, ‖charFun (μ : Measure V) z‖ ^ 2 < ε / 8 :=
    (setIntegral_mono_set hμ_sq.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsub₁.eventuallySubset).trans_lt hN
  have h_ball : Tendsto
      (fun i ↦ ∫ z in Metric.ball (0 : V) R,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2) l (𝓝 0) := by
    have hbound : Integrable (fun _ : V ↦ (4 : ℝ)) (volume.restrict (Metric.ball (0 : V) R)) :=
      integrableOn_const measure_ball_lt_top.ne
    have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ : V ↦ (4 : ℝ))
      (Eventually.of_forall fun i ↦ (hdiff_sq i).aestronglyMeasurable.restrict)
      (Eventually.of_forall fun i ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ≤ 2 := by
          calc ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖
              ≤ ‖charFun (μs i : Measure V) z‖ + ‖charFun (μ : Measure V) z‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one z) (norm_charFun_le_one z)
            _ = 2 := by norm_num
        calc ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2
            ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = 4 := by norm_num)
      hbound (ae_of_all _ fun z ↦ by
        simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
          ((tendsto_charFun_of_tendsto hconv z).sub_const
            (charFun (μ : Measure V) z)).norm.pow 2)
    simpa only [integral_zero] using hlim
  have h_ball_lt : ∀ᶠ i in l,
      ∫ z in Metric.ball (0 : V) R,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2 < ε / 2 :=
    (Metric.tendsto_nhds.mp h_ball) (ε / 2) (by positivity) |>.mono fun i hi ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
        measurableSet_ball fun _ _ ↦ sq_nonneg _)] using hi
  filter_upwards [hR₂, h_ball_lt] with i hi_tail hi_ball
  have hi_tail' :
      ∫ z in (Metric.ball (0 : V) R)ᶜ, ‖charFun (μs i : Measure V) z‖ ^ 2 < ε / 8 :=
    (setIntegral_mono_set (hμs_sq i).integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsub₂.eventuallySubset).trans_lt hi_tail
  have h_out :
      ∫ z in (Metric.ball (0 : V) R)ᶜ,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2 < ε / 2 := by
    have hle :
        ∫ z in (Metric.ball (0 : V) R)ᶜ,
          ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2 ≤
        ∫ z in (Metric.ball (0 : V) R)ᶜ,
          (2 * ‖charFun (μs i : Measure V) z‖ ^ 2 + 2 * ‖charFun (μ : Measure V) z‖ ^ 2) :=
      setIntegral_mono_on (hdiff_sq i).integrableOn
        (((hμs_sq i).const_mul 2).add (hμ_sq.const_mul 2)).integrableOn
        measurableSet_ball.compl fun z _ ↦ by
          have h1 : ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ≤
              ‖charFun (μs i : Measure V) z‖ + ‖charFun (μ : Measure V) z‖ := norm_sub_le _ _
          nlinarith [norm_nonneg (charFun (μs i : Measure V) z - charFun (μ : Measure V) z),
            sq_nonneg (‖charFun (μs i : Measure V) z‖ - ‖charFun (μ : Measure V) z‖)]
    rw [integral_add ((hμs_sq i).const_mul 2).integrableOn (hμ_sq.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at hle
    linarith
  have h_split :
      ∫ z, ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2 =
      (∫ z in Metric.ball (0 : V) R,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2) +
      (∫ z in (Metric.ball (0 : V) R)ᶜ,
        ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2) :=
    (integral_add_compl measurableSet_ball (hdiff_sq i)).symm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), h_split]
  linarith

/-- **`L²` Fourier / Parseval–Plancherel convergence in total variation.** Under weak convergence
`μs i → μ`, `L²(volume)` membership of characteristic functions, and uniform `L²` tail decay of
`charFun (μs i)`, the total-variation distances `tvDist (μs i) μ` converge to `0`. -/
theorem tendsto_tvDist_of_tendsto_charFun_of_memLp_two
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure V} {μ : ProbabilityMeasure V}
    (hconv : Tendsto μs l (𝓝 μ))
    (h_L2_s : ∀ i, MemLp (charFun (μs i : Measure V)) 2 volume)
    (h_L2 : MemLp (charFun (μ : Measure V)) 2 volume)
    (h_tail : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ i in l,
      ∫ z in {z : V | R ≤ ‖z‖}, ‖charFun (μs i : Measure V) z‖ ^ 2 < ε) :
    Tendsto (fun i ↦ tvDist (μs i : Measure V) (μ : Measure V)) l (𝓝 0) := by
  choose f hf_nn hf_int hf_L2 hf_eq _ using fun i ↦
    eq_withDensity_of_memLp_charFun_two (h_L2_s i)
  obtain ⟨g, hg_nn, hg_int, hg_L2, hg_eq, _⟩ := eq_withDensity_of_memLp_charFun_two h_L2
  have h_tv : ∀ i, tvDist (μs i : Measure V) (μ : Measure V) = ∫ x, |f i x - g x| := fun i ↦ by
    rw [hf_eq i, hg_eq, tvDist_withDensity_ofReal (hf_int i) hg_int (hf_nn i) hg_nn]
  have hL2_lim := tendsto_eLpNorm_two_charFun_sub hconv h_L2_s h_L2 h_tail
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain rfl | hl := l.eq_or_neBot
  · simp
  let δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right ε 1
  have hδ_le_ε : δ ≤ ε := min_le_left ε 1
  have hball_tendsto : Tendsto (fun n : ℕ ↦ (μ : Measure V).real (Metric.ball (0 : V) n)ᶜ)
      atTop (𝓝 0) := by
    have hind : Tendsto (fun n : ℕ ↦
        ∫ x, (Metric.ball (0 : V) n)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x ∂(μ : Measure V))
        atTop (𝓝 (∫ _ : V, (0 : ℝ) ∂(μ : Measure V))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (aestronglyMeasurable_const.indicator measurableSet_ball.compl))
        (integrable_const 1)
        (fun n ↦ ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ (Metric.ball (0 : V) n)ᶜ
          · simp [hx]
          · simp [hx])
        (ae_of_all _ fun x ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
          have hmem : x ∈ Metric.ball (0 : V) n := by
            rw [Metric.mem_ball, dist_zero_right]
            exact hN.trans_le (Nat.cast_le.mpr hn)
          dsimp only
          rw [indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)])
    simp_rw [integral_indicator measurableSet_ball.compl, setIntegral_const, smul_eq_mul,
      mul_one] at hind
    simpa only [integral_zero] using hind
  obtain ⟨N, hN⟩ := (hball_tendsto.eventually_lt_const (by linarith : (0 : ℝ) < δ / 5)).exists
  let R : ℝ := N
  have hμ_compl_lt : (μ : Measure V).real (Metric.ball (0 : V) R)ᶜ < δ / 5 := hN
  have hμ_ball_gt : 1 - δ / 5 < (μ : Measure V).real (Metric.ball (0 : V) R) := by
    have hcompl : (μ : Measure V).real (Metric.ball (0 : V) R)ᶜ =
        1 - (μ : Measure V).real (Metric.ball (0 : V) R) := by
      rw [measureReal_compl measurableSet_ball, probReal_univ]
    linarith
  have h_open : (μ : Measure V) (Metric.ball (0 : V) R) ≤
      l.liminf (fun i ↦ (μs i : Measure V) (Metric.ball (0 : V) R)) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv Metric.isOpen_ball
  have h_lt_enn : ENNReal.ofReal (1 - δ / 5) < (μ : Measure V) (Metric.ball (0 : V) R) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hμ_ball_gt
  have h_ev_ball : ∀ᶠ i in l,
      ENNReal.ofReal (1 - δ / 5) < (μs i : Measure V) (Metric.ball (0 : V) R) :=
    eventually_lt_of_lt_liminf (h_lt_enn.trans_le h_open)
  have h_ev_compl : ∀ᶠ i in l, (μs i : Measure V).real (Metric.ball (0 : V) R)ᶜ < δ / 5 := by
    filter_upwards [h_ev_ball] with i hi
    have hgt : 1 - δ / 5 < (μs i : Measure V).real (Metric.ball (0 : V) R) := by
      by_contra hle
      push Not at hle
      have : (μs i : Measure V) (Metric.ball (0 : V) R) ≤ ENNReal.ofReal (1 - δ / 5) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal hle
      exact (not_le_of_gt hi) this
    rw [measureReal_compl measurableSet_ball, probReal_univ]
    linarith
  let C : ℝ := √(volume.real (Metric.ball (0 : V) R)) * (2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  have hC_nn : 0 ≤ C := by positivity
  have h_sqrt_lim : Tendsto
      (fun i ↦ C * √(∫ z, ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2))
      l (𝓝 0) := by
    have h0 : C * √0 = 0 := by simp
    rw [← h0]
    exact tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hL2_lim)
  have h_ev_in : ∀ᶠ i in l,
      C * √(∫ z, ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2) < δ / 2 :=
    (Metric.tendsto_nhds.mp h_sqrt_lim) (δ / 2) (by positivity) |>.mono fun i hi ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (Real.sqrt_nonneg _))]
        using hi
  have hball_ind_L2 : MemLp ((Metric.ball (0 : V) R).indicator (fun _ ↦ (1 : ℝ))) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_const.indicator measurableSet_ball)).mpr ?_
    have h_sq_eq : (fun x ↦ ((Metric.ball (0 : V) R).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2) =
        (Metric.ball (0 : V) R).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ Metric.ball (0 : V) R <;> simp [hx]
    rw [h_sq_eq]
    exact integrableOn_const measure_ball_lt_top.ne |>.integrable_indicator
      measurableSet_ball
  have hball_ind_norm : ‖hball_ind_L2.toLp _‖ = √(volume.real (Metric.ball (0 : V) R)) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hball_ind_L2.coeFn_toLp]
    have h_sq : ∫ x, ((Metric.ball (0 : V) R).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 =
        (eLpNorm ((Metric.ball (0 : V) R).indicator (fun _ ↦ (1 : ℝ))) 2 volume).toReal ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sq_eq_eLpNorm_two_sq hball_ind_L2
    have h_val : ∫ x, ((Metric.ball (0 : V) R).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 =
        volume.real (Metric.ball (0 : V) R) := by
      have h_sq_eq : (fun x ↦ ((Metric.ball (0 : V) R).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2) =
          (Metric.ball (0 : V) R).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ Metric.ball (0 : V) R <;> simp [hx]
      rw [h_sq_eq, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
    rw [← h_val, h_sq, Real.sqrt_sq ENNReal.toReal_nonneg]
  filter_upwards [h_ev_compl, h_ev_in] with i hi_compl hi_in
  have h_in_bound : ∫ x in Metric.ball (0 : V) R, |f i x - g x| < δ / 2 := by
    have hdiff_L2 : MemLp (fun x ↦ f i x - g x) 2 volume := (hf_L2 i).sub hg_L2
    have habs_L2 : MemLp (fun x ↦ |f i x - g x|) 2 volume := hdiff_L2.abs
    have h_cs : ∫ x in Metric.ball (0 : V) R, |f i x - g x| =
        ⟪hball_ind_L2.toLp _, habs_L2.toLp _⟫ := by
      rw [L2.inner_def, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae ?_
      filter_upwards [hball_ind_L2.coeFn_toLp, habs_L2.coeFn_toLp] with x hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial, hx1, hx2]
      by_cases hx : x ∈ Metric.ball (0 : V) R <;> simp [hx]
    have hnorm_abs : ‖habs_L2.toLp _‖ = √(∫ x, (f i x - g x) ^ 2) := by
      rw [Lp.norm_def, eLpNorm_congr_ae habs_L2.coeFn_toLp]
      have h_sq : ∫ x, (f i x - g x) ^ 2 =
          (eLpNorm (fun x ↦ |f i x - g x|) 2 volume).toReal ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sq_eq_eLpNorm_two_sq habs_L2
      rw [h_sq, Real.sqrt_sq ENNReal.toReal_nonneg]
    have h_le : ∫ x in Metric.ball (0 : V) R, |f i x - g x| ≤
        √(volume.real (Metric.ball (0 : V) R)) * √(∫ x, (f i x - g x) ^ 2) := by
      rw [h_cs, ← hball_ind_norm, ← hnorm_abs]
      exact real_inner_le_norm _ _
    have h_pl := integral_sq_sub_eq_integral_norm_sq_charFun_sub (hf_nn i) hg_nn (hf_int i) hg_int
      (hf_L2 i) hg_L2 (hf_eq i) hg_eq
    have h_mul_eq : √(volume.real (Metric.ball (0 : V) R)) * √(∫ x, (f i x - g x) ^ 2) =
        C * √(∫ z, ‖charFun (μs i : Measure V) z - charFun (μ : Measure V) z‖ ^ 2) := by
      rw [h_pl, Real.sqrt_mul (Real.rpow_nonneg (by positivity) _)]
      have h_rpow : √((2 * π) ^ (-(Module.finrank ℝ V : ℝ))) =
          (2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        ring_nf
      rw [h_rpow, mul_assoc]
    linarith [h_le, h_mul_eq, hi_in]
  have h_out_bound : ∫ x in (Metric.ball (0 : V) R)ᶜ, |f i x - g x| < 2 * δ / 5 := by
    have hae_le : (fun x ↦ |(f i - g) x|) ≤ᵐ[volume.restrict (Metric.ball (0 : V) R)ᶜ]
        (f i + g) := by
      filter_upwards [ae_restrict_of_ae (hf_nn i), ae_restrict_of_ae hg_nn] with x hfx hgx
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hfx, abs_of_nonneg hgx]; rfl)
    have hle := setIntegral_mono_ae_restrict ((hf_int i).sub hg_int).abs.integrableOn
      ((hf_int i).add hg_int).integrableOn hae_le
    simp only [Pi.sub_apply, Pi.add_apply] at hle
    rw [integral_add (hf_int i).integrableOn hg_int.integrableOn] at hle
    have hf_real : ∫ x in (Metric.ball (0 : V) R)ᶜ, f i x =
        (μs i : Measure V).real (Metric.ball (0 : V) R)ᶜ := by
      rw [hf_eq i, withDensity_ofReal_real_eq_setIntegral (hf_int i) (hf_nn i)
        measurableSet_ball.compl]
    have hg_real : ∫ x in (Metric.ball (0 : V) R)ᶜ, g x =
        (μ : Measure V).real (Metric.ball (0 : V) R)ᶜ := by
      rw [hg_eq, withDensity_ofReal_real_eq_setIntegral hg_int hg_nn measurableSet_ball.compl]
    linarith
  have h_split : ∫ x, |f i x - g x| =
      (∫ x in Metric.ball (0 : V) R, |f i x - g x|) +
      (∫ x in (Metric.ball (0 : V) R)ᶜ, |f i x - g x|) := by
    simpa only [Pi.sub_apply] using
      (integral_add_compl measurableSet_ball ((hf_int i).sub hg_int).abs).symm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg, h_tv i, h_split]
  linarith

end L2FourierTV

/-! ### 5. Sharpness and concrete witnesses -/

section SharpnessAndWitnesses

/-- Total-variation convergence for Gamma measures with fixed positive shape `r` and converging
positive rates `θs n → θ`, proved by Scheffé's lemma. -/
theorem tendsto_tvDist_gammaMeasure {r θ : ℝ} {θs : ℕ → ℝ}
    (hr₀ : 0 < r) (hθ : 0 < θ) (hθs_pos : ∀ n, 0 < θs n)
    (hθs : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun n ↦ tvDist (ProbabilityTheory.gammaMeasure r (θs n))
      (ProbabilityTheory.gammaMeasure r θ)) atTop (𝓝 0) := by
  have hf_int : ∀ n, Integrable (ProbabilityTheory.gammaPDFReal r (θs n)) volume := fun n ↦
    TauCeti.Probability.integrable_gammaPDFReal hr₀ (hθs_pos n)
  have hg_int : Integrable (ProbabilityTheory.gammaPDFReal r θ) volume :=
    TauCeti.Probability.integrable_gammaPDFReal hr₀ hθ
  have hf_nn : ∀ n, 0 ≤ᵐ[volume] ProbabilityTheory.gammaPDFReal r (θs n) := fun n ↦
    ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg hr₀ (hθs_pos n))
  have hg_nn : 0 ≤ᵐ[volume] ProbabilityTheory.gammaPDFReal r θ :=
    ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg hr₀ hθ)
  have hf_eq : ∀ n, ProbabilityTheory.gammaMeasure r (θs n) =
      volume.withDensity fun x ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal r (θs n) x) :=
    fun n ↦ TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal r (θs n)
  have hg_eq : ProbabilityTheory.gammaMeasure r θ =
      volume.withDensity fun x ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal r θ x) :=
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal r θ
  have hf_one : ∀ n, ∫ x, ProbabilityTheory.gammaPDFReal r (θs n) x = 1 := fun n ↦ by
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure r (θs n)) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure hr₀ (hθs_pos n)
    have huniv : ProbabilityTheory.gammaMeasure r (θs n) Set.univ = 1 := measure_univ
    rw [hf_eq n, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf_int n) (hf_nn n)] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  have hg_one : ∫ x, ProbabilityTheory.gammaPDFReal r θ x = 1 := by
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure r θ) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure hr₀ hθ
    have huniv : ProbabilityTheory.gammaMeasure r θ Set.univ = 1 := measure_univ
    rw [hg_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  have hlim : ∀ x : ℝ, Tendsto (fun n ↦ ProbabilityTheory.gammaPDFReal r (θs n) x) atTop
      (𝓝 (ProbabilityTheory.gammaPDFReal r θ x)) := by
    intro x
    by_cases hx : 0 ≤ x
    · simp_rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx]
      have hpow : Tendsto (fun n ↦ θs n ^ r) atTop (𝓝 (θ ^ r)) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl hθ.ne')).tendsto.comp hθs
      have hexp : Tendsto (fun n ↦ Real.exp (-(θs n * x))) atTop (𝓝 (Real.exp (-(θ * x)))) :=
        (Real.continuous_exp.continuousAt.tendsto.comp ((hθs.mul_const x).neg))
      exact ((hpow.div_const (Real.Gamma r)).mul_const (x ^ (r - 1))).mul hexp
    · have hx_lt : x < 0 := not_le.mp hx
      have h0 : ∀ a t, ProbabilityTheory.gammaPDFReal a t x = 0 := fun a t ↦ by
        rw [ProbabilityTheory.gammaPDFReal, ite_eq_right_iff]
        intro hle
        exact (hx_lt.not_ge hle).elim
      simp_rw [h0]
      exact tendsto_const_nhds
  refine tendsto_tvDist_withDensity_of_tendsto_ae hf_int hg_int hf_nn hg_nn hf_eq hg_eq
    (ae_of_all _ hlim) ?_
  simp_rw [hf_one, hg_one]
  exact tendsto_const_nhds

/-- For `0 < r ≤ 1 / 2` and `0 < θ`, the characteristic function of `gammaMeasure r θ` does not
lie in `L²(volume)`. -/
theorem not_memLp_two_charFun_gammaMeasure_of_le_half {r θ : ℝ}
    (hr₀ : 0 < r) (hr : r ≤ 1 / 2) (hθ : 0 < θ) :
    ¬ MemLp (charFun (ProbabilityTheory.gammaMeasure r θ)) 2 volume := by
  intro hL2
  have hsq : Integrable (fun t : ℝ ↦ ‖charFun (ProbabilityTheory.gammaMeasure r θ) t‖ ^ 2)
      volume :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  let a : ℝ := max 1 θ
  have hsq_on : IntegrableOn
      (fun t : ℝ ↦ ‖charFun (ProbabilityTheory.gammaMeasure r θ) t‖ ^ 2) (Set.Ioi a) :=
    hsq.integrableOn
  let c : ℝ := (2 / θ ^ 2) ^ (-r)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have h_lower : IntegrableOn (fun t : ℝ ↦ c * t ^ (-1 : ℝ)) (Set.Ioi a) := by
    refine (hsq_on.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : 1 < t := (le_max_left 1 θ).trans_lt ht
    have htθ : θ < t := (le_max_right 1 θ).trans_lt ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg ht_pos.le _))]
    have hnorm : ‖charFun (ProbabilityTheory.gammaMeasure r θ) t‖ ^ 2 =
        (1 + (t / θ) ^ 2) ^ (-r) := by
      have hsq_norm : ‖1 - Complex.I * t / θ‖ ^ 2 = 1 + (t / θ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [mul_div_assoc]
        ring
      rw [TauCeti.Probability.charFun_gammaMeasure hr₀ hθ t,
        show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_real, ← Real.rpow_two (‖1 - Complex.I * t / θ‖ ^ (-r)),
        ← Real.rpow_mul (norm_nonneg _), mul_comm (-r) 2, Real.rpow_mul (norm_nonneg _),
        Real.rpow_two, hsq_norm]
    rw [hnorm]
    have h_one_le : (1 : ℝ) ≤ (t / θ) ^ 2 := by
      have : 1 ≤ t / θ := (one_le_div hθ).mpr htθ.le
      nlinarith
    have h_sum_le : 1 + (t / θ) ^ 2 ≤ (2 / θ ^ 2) * t ^ 2 := by
      linarith [show (t / θ) ^ 2 + (t / θ) ^ 2 = (2 / θ ^ 2) * t ^ 2 by ring]
    have h_rpow_ge : ((2 / θ ^ 2) * t ^ 2) ^ (-r) ≤ (1 + (t / θ) ^ 2) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h_sum_le (by linarith)
    have h_split : ((2 / θ ^ 2) * t ^ 2) ^ (-r) = c * t ^ (-2 * r) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg t), ← Real.rpow_natCast t 2,
        ← Real.rpow_mul ht_pos.le]
      simp only [c]
      push_cast
      ring_nf
    have h_exp_le : t ^ (-1 : ℝ) ≤ t ^ (-2 * r) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    calc c * t ^ (-1 : ℝ) ≤ c * t ^ (-2 * r) := mul_le_mul_of_nonneg_left h_exp_le hc_pos.le
      _ = ((2 / θ ^ 2) * t ^ 2) ^ (-r) := h_split.symm
      _ ≤ (1 + (t / θ) ^ 2) ^ (-r) := h_rpow_ge
  have h_rpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioi a) := by
    refine (h_lower.const_mul c⁻¹).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := a) (s := (-1 : ℝ)) le_rfl h_rpow_int

/-- For `0 < r ≤ 1 / 2` and `0 < θ`, the characteristic function of `gammaMeasure r θ` is not
integrable on `ℝ`. -/
theorem not_integrable_charFun_gammaMeasure_of_le_half {r θ : ℝ}
    (hr₀ : 0 < r) (hr : r ≤ 1 / 2) (hθ : 0 < θ) :
    ¬ Integrable (charFun (ProbabilityTheory.gammaMeasure r θ)) volume := by
  intro hint
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure r θ) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hr₀ hθ
  apply not_memLp_two_charFun_gammaMeasure_of_le_half hr₀ hr hθ
  refine (memLp_two_iff_integrable_sq_norm continuous_charFun.aestronglyMeasurable).mpr ?_
  refine hint.norm.mono' (continuous_charFun.norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one t)

/-- For Gamma laws with `0 < r < 1 / 2`, total-variation distance still converges to `0` as the
rate parameter converges, even though the characteristic function lies outside `L²(volume)` and
`L¹(volume)`. -/
theorem tendsto_tvDist_gammaMeasure_of_r_lt_half {r θ : ℝ} {θs : ℕ → ℝ}
    (hr₀ : 0 < r) (hr : r < 1 / 2) (hθ : 0 < θ) (hθs_pos : ∀ n, 0 < θs n)
    (hθs : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun n ↦ tvDist (ProbabilityTheory.gammaMeasure r (θs n))
      (ProbabilityTheory.gammaMeasure r θ)) atTop (𝓝 0) ∧
      ¬ MemLp (charFun (ProbabilityTheory.gammaMeasure r θ)) 2 volume ∧
      ¬ Integrable (charFun (ProbabilityTheory.gammaMeasure r θ)) volume :=
  ⟨tendsto_tvDist_gammaMeasure hr₀ hθ hθs_pos hθs,
    not_memLp_two_charFun_gammaMeasure_of_le_half hr₀ hr.le hθ,
    not_integrable_charFun_gammaMeasure_of_le_half hr₀ hr.le hθ⟩

/-- Concrete positive witness for `L¹` Fourier total-variation convergence: nondegenerate real
Gaussian laws `N(μs n, v)` converge in total variation to `N(μ, v)` whenever `μs n → μ` and
`0 < v`. -/
theorem tendsto_tvDist_gaussianReal_of_tendsto {μs : ℕ → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ tvDist (ProbabilityTheory.gaussianReal (μs n) v)
      (ProbabilityTheory.gaussianReal μ v)) atTop (𝓝 0) := by
  let Ps : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨ProbabilityTheory.gaussianReal (μs n) v, inferInstance⟩
  let P : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal μ v, inferInstance⟩
  have h_norm : ∀ m t : ℝ,
      ‖charFun (ProbabilityTheory.gaussianReal m v) t‖ = Real.exp (-((v : ℝ) * t ^ 2 / 2)) := by
    intro m t
    rw [ProbabilityTheory.charFun_gaussianReal, Complex.norm_exp]
    congr 1
    have h1 : ((t : ℂ) * (m : ℂ) * I).re = 0 := by
      rw [← Complex.ofReal_mul]; simp
    have h2 : ((v : ℂ) * (t : ℂ) ^ 2 / 2).re = (v : ℝ) * t ^ 2 / 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [Complex.sub_re, h1, h2, zero_sub]
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h_gauss_int : Integrable (fun t : ℝ ↦ Real.exp (-((v : ℝ) / 2 * t ^ 2))) volume := by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < (v : ℝ) / 2)
  have h_int_m : ∀ m : ℝ, Integrable (charFun (ProbabilityTheory.gaussianReal m v)) volume :=
    fun m ↦ h_gauss_int.mono' continuous_charFun.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [h_norm]
        exact le_of_eq (by ring_nf))
  have hconv : Tendsto Ps atTop (𝓝 P) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    change Tendsto (fun n ↦ charFun (ProbabilityTheory.gaussianReal (μs n) v) t) atTop
      (𝓝 (charFun (ProbabilityTheory.gaussianReal μ v) t))
    simp_rw [ProbabilityTheory.charFun_gaussianReal]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hμ)).mul
        tendsto_const_nhds)).sub tendsto_const_nhds)
  have h_tail : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      ∫ t in {t : ℝ | R ≤ ‖t‖}, ‖charFun (Ps n : Measure ℝ) t‖ < ε := by
    intro ε hε
    have h_env_int : Integrable (fun t : ℝ ↦ Real.exp (-((v : ℝ) * t ^ 2 / 2))) volume :=
      h_gauss_int.congr (ae_of_all _ fun t ↦ by ring_nf)
    obtain ⟨N, hN⟩ := (tendsto_setIntegral_compl_ball_zero h_env_int
      (fun _ ↦ (Real.exp_pos _).le)).eventually_lt_const hε |>.exists
    refine ⟨N, Eventually.of_forall fun n ↦ ?_⟩
    have hset : {t : ℝ | (N : ℝ) ≤ ‖t‖} = (Metric.ball (0 : ℝ) N)ᶜ := by
      ext t; simp [Metric.mem_ball, dist_zero_right]
    rw [hset]
    simpa only [Ps, ProbabilityMeasure.coe_mk, h_norm] using hN
  exact tendsto_tvDist_of_tendsto_charFun_of_integrable hconv (fun n ↦ h_int_m (μs n)) (h_int_m μ)
    h_tail

end SharpnessAndWitnesses

end MeasureTheory

end
