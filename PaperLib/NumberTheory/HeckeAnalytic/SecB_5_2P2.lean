module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_2P2.ContinuousSandwich
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_2P2.OrbitClosureEquidistribution

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multi-Dimensional Kronecker–Weyl Equidistribution Theorem (Section B.5.2, Part 2)

This module completes the multi-dimensional Kronecker–Weyl equidistribution theory on the
`N`-dimensional unit torus `UnitAddTorus ι = (ℝ / ℤ)^ι` (for any finite index type `ι`) and on the
orbit closure `G = UnitAddTorus.linearFlowClosure τ` of the one-parameter subgroup
`γ_τ(t) = (t τ₁, …, t τ_N) mod ℤ^ι`, equipped with its volume-1 Haar probability measure
`μ_G = UnitAddTorus.linearFlowHaar τ`:

1. **Kronecker–Weyl equidistribution for Riemann-integrable functions**:
   For any `τ : ι → ℝ`, both the one-sided time averages `T⁻¹ ∫₀ᵀ u(γ_τ(t)) dt` and the two-sided
   time averages `(2T)⁻¹ ∫_{-T}^{T} u(γ_τ(t)) dt` of any bounded, `μ_G`-almost everywhere
   continuous, Borel-measurable real- or complex-valued function `u` on `G` converge to
   `∫ x, u x ∂μ_G`. When `τ` is `ℚ`-linearly independent (nonresonant), `G = ⊤` and `μ_G`
   identifies with the canonical volume-1 Haar measure `volume` on `UnitAddTorus ι`.
2. **Uniform distribution of visiting times**:
   For every Borel measurable subset `S ⊆ G` (in particular, the trace `Û ∩ G` of the torus image
   `Û = torusMk '' U` of an open subset `U ⊆ [0, 1)^ι`) whose relative boundary satisfies
   `μ_G (frontier S) = 0`, the visiting-time proportions
   `λ([0, T]_S) / T` and `λ([-T, T]_S) / (2T)` both converge to `μ_G.real S` as `T → +∞`.
3. **Discrete-time Kronecker–Weyl and uniform distribution**:
   For any `τ : ι → ℝ`, the discrete Cesàro averages along `n ↦ n • torusMk τ` converge to
   `∫ x, u x ∂(discreteOrbitHaar τ)` for all bounded `μ`-a.e.-continuous real- and complex-valued
   functions on `discreteOrbitClosure τ`, and the visiting-step proportions converge to
   `(discreteOrbitHaar τ).real S` for all `μ`-null-frontier Borel sets `S`.
4. **Concrete non-vacuity and sharpness witnesses**:
   - Full-torus nonresonant flow (`τ = ![1, √2]` on `Fin 2`) where `linearFlowClosure τ = ⊤`.
   - Proper-subtorus resonant flow (`τ = ![1, 2]` on `Fin 2`) where `linearFlowClosure τ ≠ ⊤`
     and the limiting Haar average genuinely depends on `G` rather than ambient `volume`.
   - Non-trivial open-arc uniform-distribution witness on `UnitAddTorus (Fin 1)`.

## Main declarations

* `UnitAddTorus.kroneckerWeyl_oneSided_real`, `UnitAddTorus.kroneckerWeyl_twoSided_real`:
  real-valued Kronecker–Weyl equidistribution on `linearFlowClosure τ`.
* `UnitAddTorus.kroneckerWeyl_oneSided_complex`, `UnitAddTorus.kroneckerWeyl_twoSided_complex`:
  complex-valued Kronecker–Weyl equidistribution on `linearFlowClosure τ`.
* `UnitAddTorus.kroneckerWeyl_oneSided_nonresonant`,
  `UnitAddTorus.kroneckerWeyl_twoSided_nonresonant`,
  `UnitAddTorus.kroneckerWeyl_oneSided_complex_nonresonant`,
  `UnitAddTorus.kroneckerWeyl_twoSided_complex_nonresonant`:
  specializations to `ℚ`-linearly independent `τ` against `volume` on `UnitAddTorus ι`.
* `UnitAddTorus.visitingSet`, `UnitAddTorus.uniformDistribution_oneSided`,
  `UnitAddTorus.uniformDistribution_twoSided`,
  `UnitAddTorus.uniformDistribution_openCube_image`:
  uniform distribution of visiting times for null-frontier Borel sets and open-cube images.
* `UnitAddTorus.kroneckerWeyl_discrete_real`, `UnitAddTorus.kroneckerWeyl_discrete_complex`,
  `UnitAddTorus.uniformDistribution_discrete`:
  discrete-time equidistribution and uniform distribution on `discreteOrbitClosure τ`.
* `UnitAddTorus.linearFlowClosure_eq_top_of_linearIndependent`,
  `UnitAddTorus.linearFlowClosure_one_sqrt_two_eq_top`,
  `UnitAddTorus.linearFlowClosure_one_two_ne_top`,
  `UnitAddTorus.integral_mFourier_linearFlowHaar_one_two_ne_volume`,
  `UnitAddTorus.uniformDistribution_one_fin_one_half_arc`:
  non-vacuity and resonant-vs-nonresonant witnesses.

## Source correspondence

Corresponds to Section B.5.2 (part 2/2): Lemma B.5.2.2 (continuous sandwich reduction),
(B.5.2.9)–(B.5.2.14) (character algebra Stone–Weierstrass density, oscillatory integrals, and
Poisson-summation / character-orthogonality Haar identification), Theorem B.5.2.1,
Corollary B.5.2.4, and Remark B.5.2.5.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Real

namespace UnitAddTorus

section PrivateHelpers

private lemma intervalIntegrable_comp_linearFlow_of_bounded {ι : Type*} [Finite ι] {τ : ι → ℝ}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {u : linearFlowClosure τ → E} (hu_bdd : ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C)
    (hu_meas : Measurable u) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ u (linearFlowInClosure τ t)) volume a b := by
  cases nonempty_fintype ι
  obtain ⟨C, hC⟩ := hu_bdd
  refine ⟨?_, ?_⟩
  · exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C))
      (hu_meas.comp (continuous_linearFlowInClosure τ).measurable).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ hC (linearFlowInClosure τ t))
  · exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C))
      (hu_meas.comp (continuous_linearFlowInClosure τ).measurable).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ hC (linearFlowInClosure τ t))

private lemma complex_integral_eq_re_add_im {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℂ} (hu : Integrable u μ) :
    (∫ x, u x ∂μ) = ((∫ x, (u x).re ∂μ : ℝ) : ℂ) + ((∫ x, (u x).im ∂μ : ℝ) : ℂ) * Complex.I := by
  have hre : (∫ x, u x ∂μ).re = ∫ x, (u x).re ∂μ := (Complex.reCLM.integral_comp_comm hu).symm
  have him : (∫ x, u x ∂μ).im = ∫ x, (u x).im ∂μ := (Complex.imCLM.integral_comp_comm hu).symm
  apply Complex.ext
  · simp [hre]
  · simp [him]

private lemma complex_intervalIntegral_eq_re_add_im {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t) =
      ((∫ t in a..b, (f t).re : ℝ) : ℂ) + ((∫ t in a..b, (f t).im : ℝ) : ℂ) * Complex.I := by
  have hre : (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hf).symm
  have him : (∫ t in a..b, f t).im = ∫ t in a..b, (f t).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hf).symm
  apply Complex.ext
  · simp [hre]
  · simp [him]

private lemma tendsto_complex_of_re_im {α : Type*} {l : Filter α} {f : α → ℂ}
    {Lre Lim : ℝ} (hre : Tendsto (fun a ↦ (f a).re) l (𝓝 Lre))
    (him : Tendsto (fun a ↦ (f a).im) l (𝓝 Lim)) :
    Tendsto f l (𝓝 ((Lre : ℂ) + (Lim : ℂ) * Complex.I)) := by
  have hcomb : Tendsto (fun a ↦ ((f a).re : ℂ) + ((f a).im : ℂ) * Complex.I) l
      (𝓝 ((Lre : ℂ) + (Lim : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
  refine hcomb.congr fun a ↦ ?_
  exact Complex.re_add_im (f a)

end PrivateHelpers

section KroneckerWeylMain

variable {ι : Type*} [Fintype ι]

/-- **Real one-sided Kronecker–Weyl equidistribution on the orbit closure**: for any `τ : ι → ℝ`
and any Borel-measurable function `u : linearFlowClosure τ → ℝ` that is bounded and
`linearFlowHaar τ`-almost everywhere continuous,
`T⁻¹ * ∫ t in 0..T, u (linearFlowInClosure τ t) → ∫ x, u x ∂(linearFlowHaar τ)` as `T → +∞`. -/
theorem kroneckerWeyl_oneSided_real (τ : ι → ℝ) {u : linearFlowClosure τ → ℝ}
    (hu : IsCompactRiemannIntegrable u (linearFlowHaar τ)) (hm : Measurable u) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, u (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) := by
  refine tendsto_of_forall_continuousMap_tendsto
    (L := fun T (f : linearFlowClosure τ → ℝ) ↦
      T⁻¹ * ∫ t in (0 : ℝ)..T, f (linearFlowInClosure τ t))
    (tendsto_oneSided_continuousMap_real_linearFlow τ) hu ?_ ?_
  · intro g hgu
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
    exact intervalIntegral.integral_mono hT.le
      ((g.continuous.comp (continuous_linearFlowInClosure τ)).intervalIntegrable 0 T)
      (intervalIntegrable_comp_linearFlow_of_bounded hu.1 hm 0 T)
      (fun t ↦ hgu (linearFlowInClosure τ t))
  · intro h huh
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
    exact intervalIntegral.integral_mono hT.le
      (intervalIntegrable_comp_linearFlow_of_bounded hu.1 hm 0 T)
      ((h.continuous.comp (continuous_linearFlowInClosure τ)).intervalIntegrable 0 T)
      (fun t ↦ huh (linearFlowInClosure τ t))

/-- **Real two-sided Kronecker–Weyl equidistribution on the orbit closure**: for any `τ : ι → ℝ`
and any Borel-measurable function `u : linearFlowClosure τ → ℝ` that is bounded and
`linearFlowHaar τ`-almost everywhere continuous,
`(2 * T)⁻¹ * ∫ t in (-T)..T, u (linearFlowInClosure τ t) → ∫ x, u x ∂(linearFlowHaar τ)`
as `T → +∞`. -/
theorem kroneckerWeyl_twoSided_real (τ : ι → ℝ) {u : linearFlowClosure τ → ℝ}
    (hu : IsCompactRiemannIntegrable u (linearFlowHaar τ)) (hm : Measurable u) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, u (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) := by
  refine tendsto_of_forall_continuousMap_tendsto
    (L := fun T (f : linearFlowClosure τ → ℝ) ↦
      (2 * T)⁻¹ * ∫ t in (-T)..T, f (linearFlowInClosure τ t))
    (tendsto_twoSided_continuousMap_real_linearFlow τ) hu ?_ ?_
  · intro g hgu
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity : 0 ≤ 2 * T))
    exact intervalIntegral.integral_mono (by linarith)
      ((g.continuous.comp (continuous_linearFlowInClosure τ)).intervalIntegrable (-T) T)
      (intervalIntegrable_comp_linearFlow_of_bounded hu.1 hm (-T) T)
      (fun t ↦ hgu (linearFlowInClosure τ t))
  · intro h huh
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity : 0 ≤ 2 * T))
    exact intervalIntegral.integral_mono (by linarith)
      (intervalIntegrable_comp_linearFlow_of_bounded hu.1 hm (-T) T)
      ((h.continuous.comp (continuous_linearFlowInClosure τ)).intervalIntegrable (-T) T)
      (fun t ↦ huh (linearFlowInClosure τ t))

/-- **Complex one-sided Kronecker–Weyl equidistribution on the orbit closure**: for any
`τ : ι → ℝ` and any Borel-measurable function `u : linearFlowClosure τ → ℂ` that is bounded and
`linearFlowHaar τ`-almost everywhere continuous,
`T⁻¹ • ∫ t in 0..T, u (linearFlowInClosure τ t) → ∫ x, u x ∂(linearFlowHaar τ)` as `T → +∞`. -/
theorem kroneckerWeyl_oneSided_complex (τ : ι → ℝ) {u : linearFlowClosure τ → ℂ}
    (hu : IsCompactRiemannIntegrable u (linearFlowHaar τ)) (hm : Measurable u) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, u (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) := by
  obtain ⟨hu_re, hu_im⟩ := isCompactRiemannIntegrable_complex_iff.mp hu
  have hre := kroneckerWeyl_oneSided_real τ hu_re (Complex.continuous_re.measurable.comp hm)
  have him := kroneckerWeyl_oneSided_real τ hu_im (Complex.continuous_im.measurable.comp hm)
  rw [complex_integral_eq_re_add_im hu.integrable_complex]
  refine tendsto_complex_of_re_im ?_ ?_
  · refine hre.congr fun T ↦ ?_
    have hint := intervalIntegrable_comp_linearFlow_of_bounded hu.1 hm 0 T
    rw [complex_intervalIntegral_eq_re_add_im hint, Complex.real_smul]
    simp
  · refine him.congr fun T ↦ ?_
    have hint := intervalIntegrable_comp_linearFlow_of_bounded hu.1 hm 0 T
    rw [complex_intervalIntegral_eq_re_add_im hint, Complex.real_smul]
    simp

/-- **Complex two-sided Kronecker–Weyl equidistribution on the orbit closure**: for any
`τ : ι → ℝ` and any Borel-measurable function `u : linearFlowClosure τ → ℂ` that is bounded and
`linearFlowHaar τ`-almost everywhere continuous,
`(2 * T)⁻¹ • ∫ t in (-T)..T, u (linearFlowInClosure τ t) → ∫ x, u x ∂(linearFlowHaar τ)`
as `T → +∞`. -/
theorem kroneckerWeyl_twoSided_complex (τ : ι → ℝ) {u : linearFlowClosure τ → ℂ}
    (hu : IsCompactRiemannIntegrable u (linearFlowHaar τ)) (hm : Measurable u) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, u (linearFlowInClosure τ t))
      atTop (𝓝 (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ))) := by
  obtain ⟨hu_re, hu_im⟩ := isCompactRiemannIntegrable_complex_iff.mp hu
  have hre := kroneckerWeyl_twoSided_real τ hu_re (Complex.continuous_re.measurable.comp hm)
  have him := kroneckerWeyl_twoSided_real τ hu_im (Complex.continuous_im.measurable.comp hm)
  rw [complex_integral_eq_re_add_im hu.integrable_complex]
  refine tendsto_complex_of_re_im ?_ ?_
  · refine hre.congr fun T ↦ ?_
    have hint := intervalIntegrable_comp_linearFlow_of_bounded hu.1 hm (-T) T
    rw [complex_intervalIntegral_eq_re_add_im hint, Complex.real_smul]
    simp
  · refine him.congr fun T ↦ ?_
    have hint := intervalIntegrable_comp_linearFlow_of_bounded hu.1 hm (-T) T
    rw [complex_intervalIntegral_eq_re_add_im hint, Complex.real_smul]
    simp

end KroneckerWeylMain

section NonresonantFullTorus

/-- If `τ : ι → ℝ` is `ℚ`-linearly independent over a finite index type `ι`, then no nonzero
integer vector `k : ι → ℤ` satisfies `∑ i, (k i : ℝ) * τ i = 0`. -/
theorem nonresonant_of_linearIndependent {ι : Type*} [Fintype ι] {τ : ι → ℝ}
    (hτ : LinearIndependent ℚ τ) :
    ∀ k : ι → ℤ, ∑ i, (k i : ℝ) * τ i = 0 → k = 0 := by
  intro k hk
  have hq : ∑ i : ι, (k i : ℚ) • τ i = 0 := by
    simpa only [Rat.smul_def, Rat.cast_intCast] using hk
  have h0 := (Fintype.linearIndependent_iff.mp hτ) (fun i ↦ (k i : ℚ)) hq
  ext i
  exact_mod_cast h0 i

/-- If `τ : ι → ℝ` is `ℚ`-linearly independent over a finite index type `ι`, then `linearCurve τ`
has dense range in `UnitAddTorus ι`, so `linearFlowClosure τ` is the full torus. -/
theorem linearFlowClosure_eq_top_of_linearIndependent {ι : Type*} [Finite ι] {τ : ι → ℝ}
    (hτ : LinearIndependent ℚ τ) :
    (linearFlowClosure τ : Set (UnitAddTorus ι)) = Set.univ := by
  cases nonempty_fintype ι
  rw [coe_linearFlowClosure]
  have hd : DenseRange (linearCurve τ) := by
    have h := (TauCeti.AddCircle.denseRange_coe_add_mul_iff (p := (1 : ℝ)) one_ne_zero 0 τ).mpr
      (nonresonant_of_linearIndependent hτ)
    have hfun : (fun t : ℝ ↦ fun i : ι ↦ (((0 : ι → ℝ) i + τ i * t : ℝ) : AddCircle (1 : ℝ))) =
        linearCurve τ := by
      ext t i
      simp [linearCurve_apply, mul_comm]
    rwa [hfun] at h
  exact hd.closure_eq

variable {ι : Type*} [Fintype ι]

/-- The pushforward of `linearFlowHaar τ` along the inclusion `Subtype.val` equals the canonical
volume-1 Haar measure `volume` on `UnitAddTorus ι` whenever `τ` is `ℚ`-linearly independent. -/
theorem map_subtypeVal_linearFlowHaar_eq_volume {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ) :
    (linearFlowHaar τ).map (Subtype.val : linearFlowClosure τ → UnitAddTorus ι) = volume := by
  have huniv := linearFlowClosure_eq_top_of_linearIndependent hτ
  have hinv : (Measure.map (Subtype.val : linearFlowClosure τ → UnitAddTorus ι)
      (linearFlowHaar τ)).IsAddLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    have hg : g ∈ linearFlowClosure τ := by
      change g ∈ (linearFlowClosure τ : Set (UnitAddTorus ι))
      rw [huniv]
      trivial
    let g' : linearFlowClosure τ := ⟨g, hg⟩
    have hcomp : ((fun x : UnitAddTorus ι ↦ g + x) ∘ Subtype.val) =
        Subtype.val ∘ (fun x : linearFlowClosure τ ↦ g' + x) := by
      ext x i; rfl
    rw [Measure.map_map (measurable_const_add g) continuous_subtype_val.measurable, hcomp,
      ← Measure.map_map continuous_subtype_val.measurable (measurable_const_add g'),
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
  have hvol_prob : IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  have hvol_haar : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  refine Measure.isAddLeftInvariant_eq_of_measure_univ_eq _ _ ?_
  rw [Measure.map_apply continuous_subtype_val.measurable .univ, preimage_univ,
    measure_univ, measure_univ]

private lemma isCompactRiemannIntegrable_comp_subtypeVal {E : Type*} [NormedAddCommGroup E]
    {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ) {u : UnitAddTorus ι → E}
    (hu : IsCompactRiemannIntegrable u volume) :
    IsCompactRiemannIntegrable (fun x : linearFlowClosure τ ↦ u x) (linearFlowHaar τ) := by
  have hmap := map_subtypeVal_linearFlowHaar_eq_volume hτ
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.1
    exact ⟨C, fun x ↦ hC x.1⟩
  · have hae_map : ∀ᵐ y ∂((linearFlowHaar τ).map
        (Subtype.val : linearFlowClosure τ → UnitAddTorus ι)), ContinuousAt u y := by
      rw [hmap]
      exact hu.2
    have hae_sub : ∀ᵐ (x : linearFlowClosure τ) ∂linearFlowHaar τ,
        ContinuousAt u (x : UnitAddTorus ι) :=
      ae_of_ae_map (p := fun y : UnitAddTorus ι ↦ ContinuousAt u y)
        continuous_subtype_val.aemeasurable hae_map
    filter_upwards [hae_sub] with x hx
    exact hx.comp continuous_subtype_val.continuousAt

private lemma integral_linearFlowHaar_eq_integral_volume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ) {u : UnitAddTorus ι → E} (hm : Measurable u) :
    (∫ x : linearFlowClosure τ, u x ∂(linearFlowHaar τ)) = ∫ y : UnitAddTorus ι, u y := by
  rw [← map_subtypeVal_linearFlowHaar_eq_volume hτ,
    integral_map continuous_subtype_val.aemeasurable hm.aestronglyMeasurable]

/-- **Nonresonant full-torus one-sided Kronecker–Weyl (real)**: when `τ : ι → ℝ` is `ℚ`-linearly
independent and `u : UnitAddTorus ι → ℝ` is Borel-measurable, bounded, and `volume`-a.e.
continuous, `T⁻¹ * ∫ t in 0..T, u (linearCurve τ t) → ∫ x, u x`. -/
theorem kroneckerWeyl_oneSided_nonresonant {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ)
    {u : UnitAddTorus ι → ℝ} (hu : IsCompactRiemannIntegrable u volume) (hm : Measurable u) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, u (linearCurve τ t))
      atTop (𝓝 (∫ x : UnitAddTorus ι, u x)) := by
  rw [← integral_linearFlowHaar_eq_integral_volume hτ hm]
  exact kroneckerWeyl_oneSided_real τ
    (isCompactRiemannIntegrable_comp_subtypeVal hτ hu) (hm.comp continuous_subtype_val.measurable)

/-- **Nonresonant full-torus two-sided Kronecker–Weyl (real)**: when `τ : ι → ℝ` is `ℚ`-linearly
independent and `u : UnitAddTorus ι → ℝ` is Borel-measurable, bounded, and `volume`-a.e.
continuous, `(2 * T)⁻¹ * ∫ t in (-T)..T, u (linearCurve τ t) → ∫ x, u x`. -/
theorem kroneckerWeyl_twoSided_nonresonant {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ)
    {u : UnitAddTorus ι → ℝ} (hu : IsCompactRiemannIntegrable u volume) (hm : Measurable u) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, u (linearCurve τ t))
      atTop (𝓝 (∫ x : UnitAddTorus ι, u x)) := by
  rw [← integral_linearFlowHaar_eq_integral_volume hτ hm]
  exact kroneckerWeyl_twoSided_real τ
    (isCompactRiemannIntegrable_comp_subtypeVal hτ hu) (hm.comp continuous_subtype_val.measurable)

/-- **Nonresonant full-torus one-sided Kronecker–Weyl (complex)**: when `τ : ι → ℝ` is
`ℚ`-linearly independent and `u : UnitAddTorus ι → ℂ` is Borel-measurable, bounded, and
`volume`-a.e. continuous, `T⁻¹ • ∫ t in 0..T, u (linearCurve τ t) → ∫ x, u x`. -/
theorem kroneckerWeyl_oneSided_complex_nonresonant {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ)
    {u : UnitAddTorus ι → ℂ} (hu : IsCompactRiemannIntegrable u volume) (hm : Measurable u) :
    Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, u (linearCurve τ t))
      atTop (𝓝 (∫ x : UnitAddTorus ι, u x)) := by
  rw [← integral_linearFlowHaar_eq_integral_volume hτ hm]
  exact kroneckerWeyl_oneSided_complex τ
    (isCompactRiemannIntegrable_comp_subtypeVal hτ hu) (hm.comp continuous_subtype_val.measurable)

/-- **Nonresonant full-torus two-sided Kronecker–Weyl (complex)**: when `τ : ι → ℝ` is
`ℚ`-linearly independent and `u : UnitAddTorus ι → ℂ` is Borel-measurable, bounded, and
`volume`-a.e. continuous, `(2 * T)⁻¹ • ∫ t in (-T)..T, u (linearCurve τ t) → ∫ x, u x`. -/
theorem kroneckerWeyl_twoSided_complex_nonresonant {τ : ι → ℝ} (hτ : LinearIndependent ℚ τ)
    {u : UnitAddTorus ι → ℂ} (hu : IsCompactRiemannIntegrable u volume) (hm : Measurable u) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, u (linearCurve τ t))
      atTop (𝓝 (∫ x : UnitAddTorus ι, u x)) := by
  rw [← integral_linearFlowHaar_eq_integral_volume hτ hm]
  exact kroneckerWeyl_twoSided_complex τ
    (isCompactRiemannIntegrable_comp_subtypeVal hτ hu) (hm.comp continuous_subtype_val.measurable)

end NonresonantFullTorus

section VisitingSetDefs

variable {ι : Type*}

/-- The set of times `t ∈ I` for which the linear flow `linearFlowInClosure τ t` visits `S`. -/
def visitingSet (τ : ι → ℝ) (I : Set ℝ) (S : Set (linearFlowClosure τ)) : Set ℝ :=
  I ∩ (linearFlowInClosure τ) ⁻¹' S

/-- Definitional equality for `UnitAddTorus.visitingSet`. -/
lemma visitingSet_def (τ : ι → ℝ) (I : Set ℝ) (S : Set (linearFlowClosure τ)) :
    visitingSet τ I S = I ∩ (linearFlowInClosure τ) ⁻¹' S := rfl

/-- Membership characterization of `UnitAddTorus.visitingSet`. -/
@[simp, grind =]
lemma mem_visitingSet_iff {τ : ι → ℝ} {I : Set ℝ} {S : Set (linearFlowClosure τ)} {t : ℝ} :
    t ∈ visitingSet τ I S ↔ t ∈ I ∧ linearFlowInClosure τ t ∈ S := Iff.rfl

private lemma intervalIntegral_indicator_eq_volume_real [Finite ι] {τ : ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) {S : Set (linearFlowClosure τ)} (hS : MeasurableSet S) :
    (∫ t in a..b, S.indicator (fun _ : linearFlowClosure τ ↦ (1 : ℝ)) (linearFlowInClosure τ t)) =
      volume.real (visitingSet τ (Icc a b) S) := by
  cases nonempty_fintype ι
  have hpre : MeasurableSet ((linearFlowInClosure τ) ⁻¹' S) :=
    hS.preimage (continuous_linearFlowInClosure τ).measurable
  have hind : ∀ t : ℝ, S.indicator (fun _ : linearFlowClosure τ ↦ (1 : ℝ))
      (linearFlowInClosure τ t) =
      ((linearFlowInClosure τ) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) t := by
    intro t
    by_cases ht : linearFlowInClosure τ t ∈ S <;> simp [ht]
  simp_rw [hind]
  rw [intervalIntegral.integral_of_le hab, integral_indicator hpre, Measure.restrict_restrict hpre,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.real]
  congr 1
  have hae : (Ioc a b : Set ℝ) =ᵐ[volume] Icc a b := Ioc_ae_eq_Icc
  have h1 : (Ioc a b ∩ (linearFlowInClosure τ) ⁻¹' S) =ᵐ[volume]
      (Icc a b ∩ (linearFlowInClosure τ) ⁻¹' S) :=
    Filter.EventuallyEqSet.inter hae Filter.EventuallyEqSet.rfl
  rw [inter_comm]
  exact measure_congr h1

end VisitingSetDefs

section UniformDistribution

variable {ι : Type*} [Fintype ι]

/-- **One-sided uniform distribution of visiting times**: for any `τ : ι → ℝ` and any
Borel-measurable subset `S ⊆ linearFlowClosure τ` with `linearFlowHaar τ (frontier S) = 0`,
`volume.real (visitingSet τ (Icc 0 T) S) / T → (linearFlowHaar τ).real S` as `T → +∞`. -/
theorem uniformDistribution_oneSided (τ : ι → ℝ) {S : Set (linearFlowClosure τ)}
    (hS : MeasurableSet S) (hfr : linearFlowHaar τ (frontier S) = 0) :
    Tendsto (fun T : ℝ ↦ volume.real (visitingSet τ (Icc 0 T) S) / T)
      atTop (𝓝 ((linearFlowHaar τ).real S)) := by
  have hri := isCompactRiemannIntegrable_indicator_of_measure_frontier_eq_zero hfr
  have hm : Measurable (S.indicator (fun _ : linearFlowClosure τ ↦ (1 : ℝ))) :=
    measurable_const.indicator hS
  have hlim := kroneckerWeyl_oneSided_real τ hri hm
  have hint_eq : (∫ x : linearFlowClosure τ, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(linearFlowHaar τ)) =
      (linearFlowHaar τ).real S := by
    simp [integral_indicator hS, Measure.real]
  rw [hint_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral_indicator_eq_volume_real hT.le hS, div_eq_inv_mul]

/-- **Two-sided uniform distribution of visiting times**: for any `τ : ι → ℝ` and any
Borel-measurable subset `S ⊆ linearFlowClosure τ` with `linearFlowHaar τ (frontier S) = 0`,
`volume.real (visitingSet τ (Icc (-T) T) S) / (2 * T) → (linearFlowHaar τ).real S` as `T → +∞`. -/
theorem uniformDistribution_twoSided (τ : ι → ℝ) {S : Set (linearFlowClosure τ)}
    (hS : MeasurableSet S) (hfr : linearFlowHaar τ (frontier S) = 0) :
    Tendsto (fun T : ℝ ↦ volume.real (visitingSet τ (Icc (-T) T) S) / (2 * T))
      atTop (𝓝 ((linearFlowHaar τ).real S)) := by
  have hri := isCompactRiemannIntegrable_indicator_of_measure_frontier_eq_zero hfr
  have hm : Measurable (S.indicator (fun _ : linearFlowClosure τ ↦ (1 : ℝ))) :=
    measurable_const.indicator hS
  have hlim := kroneckerWeyl_twoSided_real τ hri hm
  have hint_eq : (∫ x : linearFlowClosure τ, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(linearFlowHaar τ)) =
      (linearFlowHaar τ).real S := by
    simp [integral_indicator hS, Measure.real]
  rw [hint_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral_indicator_eq_volume_real (by linarith) hS, div_eq_inv_mul]

/-- **Uniform distribution for images of open subsets of `ℝ^ι`**: for any open subset `U ⊆ ℝ^ι`
(in particular `U ⊆ [0, 1)^ι`), let `Û = torusMk '' U ⊆ UnitAddTorus ι` and let
`S = Subtype.val ⁻¹' Û ⊆ linearFlowClosure τ` be the trace `Û ∩ G`. If `μ_G (frontier S) = 0`,
then both the two-sided and one-sided visiting-time proportions converge to `μ_G.real S`. -/
theorem uniformDistribution_openCube_image (τ : ι → ℝ) {U : Set (ι → ℝ)} (hUo : IsOpen U)
    (hfr : linearFlowHaar τ (frontier (Subtype.val ⁻¹' (torusMk '' U) :
      Set (linearFlowClosure τ))) = 0) :
    Tendsto (fun T : ℝ ↦
        volume.real (visitingSet τ (Icc (-T) T) (Subtype.val ⁻¹' (torusMk '' U))) / (2 * T))
        atTop (𝓝 ((linearFlowHaar τ).real (Subtype.val ⁻¹' (torusMk '' U)))) ∧
    Tendsto (fun T : ℝ ↦
        volume.real (visitingSet τ (Icc 0 T) (Subtype.val ⁻¹' (torusMk '' U))) / T)
        atTop (𝓝 ((linearFlowHaar τ).real (Subtype.val ⁻¹' (torusMk '' U)))) := by
  have hopen_img : IsOpen (torusMk '' U) := isOpenQuotientMap_torusMk.isOpenMap U hUo
  have hmeas : MeasurableSet (Subtype.val ⁻¹' (torusMk '' U) : Set (linearFlowClosure τ)) :=
    (hopen_img.preimage continuous_subtype_val).measurableSet
  exact ⟨uniformDistribution_twoSided τ hmeas hfr, uniformDistribution_oneSided τ hmeas hfr⟩

end UniformDistribution

section DiscreteKroneckerWeyl

variable {ι : Type*} [Fintype ι]

/-- **Discrete real Kronecker–Weyl equidistribution on the orbit closure**: for any `τ : ι → ℝ`
and any bounded, `discreteOrbitHaar τ`-almost everywhere continuous function
`u : discreteOrbitClosure τ → ℝ`,
`(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u (n • discreteOrbitGen τ) → ∫ x, u x ∂(discreteOrbitHaar τ)`. -/
theorem kroneckerWeyl_discrete_real (τ : ι → ℝ) {u : discreteOrbitClosure τ → ℝ}
    (hu : IsCompactRiemannIntegrable u (discreteOrbitHaar τ)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u (n • discreteOrbitGen τ))
      atTop (𝓝 (∫ x : discreteOrbitClosure τ, u x ∂(discreteOrbitHaar τ))) := by
  refine tendsto_of_forall_continuousMap_tendsto
    (L := fun (N : ℕ) (f : discreteOrbitClosure τ → ℝ) ↦
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (n • discreteOrbitGen τ))
    (tendsto_cesaro_continuousMap_real_discreteOrbit τ) hu ?_ ?_
  · intro g hgu
    refine Eventually.of_forall fun N ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun n _ ↦ hgu (n • discreteOrbitGen τ)
  · intro h huh
    refine Eventually.of_forall fun N ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun n _ ↦ huh (n • discreteOrbitGen τ)

/-- **Discrete complex Kronecker–Weyl equidistribution on the orbit closure**: for any `τ : ι → ℝ`
and any bounded, `discreteOrbitHaar τ`-almost everywhere continuous function
`u : discreteOrbitClosure τ → ℂ`,
`(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, u (n • discreteOrbitGen τ) → ∫ x, u x ∂(discreteOrbitHaar τ)`. -/
theorem kroneckerWeyl_discrete_complex (τ : ι → ℝ) {u : discreteOrbitClosure τ → ℂ}
    (hu : IsCompactRiemannIntegrable u (discreteOrbitHaar τ)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, u (n • discreteOrbitGen τ))
      atTop (𝓝 (∫ x : discreteOrbitClosure τ, u x ∂(discreteOrbitHaar τ))) := by
  obtain ⟨hu_re, hu_im⟩ := isCompactRiemannIntegrable_complex_iff.mp hu
  have hre := kroneckerWeyl_discrete_real τ hu_re
  have him := kroneckerWeyl_discrete_real τ hu_im
  rw [complex_integral_eq_re_add_im hu.integrable_complex]
  refine tendsto_complex_of_re_im ?_ ?_
  · refine hre.congr fun N ↦ ?_
    simp [Complex.mul_re]
  · refine him.congr fun N ↦ ?_
    simp [Complex.mul_im]

/-- **Discrete uniform distribution on the orbit closure**: for any `τ : ι → ℝ` and any Borel
subset `S ⊆ discreteOrbitClosure τ` with `discreteOrbitHaar τ (frontier S) = 0`, the proportion of
steps `n < N` with `n • discreteOrbitGen τ ∈ S` converges to `(discreteOrbitHaar τ).real S`. -/
theorem uniformDistribution_discrete (τ : ι → ℝ) {S : Set (discreteOrbitClosure τ)}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    (hfr : discreteOrbitHaar τ (frontier S) = 0) :
    Tendsto (fun N : ℕ ↦
        (((Finset.range N).filter fun n ↦ n • discreteOrbitGen τ ∈ S).card : ℝ) / (N : ℝ))
      atTop (𝓝 ((discreteOrbitHaar τ).real S)) := by
  have hri := isCompactRiemannIntegrable_indicator_of_measure_frontier_eq_zero hfr
  have hlim := kroneckerWeyl_discrete_real τ hri
  have hint_eq : (∫ x : discreteOrbitClosure τ, S.indicator (fun _ ↦ (1 : ℝ)) x
      ∂(discreteOrbitHaar τ)) = (discreteOrbitHaar τ).real S := by
    simp [integral_indicator hS, Measure.real]
  rw [hint_eq] at hlim
  refine hlim.congr fun N ↦ ?_
  have hsum : (∑ n ∈ Finset.range N,
      S.indicator (fun _ : discreteOrbitClosure τ ↦ (1 : ℝ)) (n • discreteOrbitGen τ)) =
      (((Finset.range N).filter fun n ↦ n • discreteOrbitGen τ ∈ S).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n • discreteOrbitGen τ ∈ S <;> simp [hn]
  rw [hsum, div_eq_inv_mul]

end DiscreteKroneckerWeyl

section Witnesses

/-- Non-vacuity witness (nonresonant 2D flow): for `τ = ![1, √2]`, the coordinates are `ℚ`-linearly
independent, so `linearFlowClosure ![1, √2]` equals the entire 2-torus `UnitAddTorus (Fin 2)`. -/
theorem linearFlowClosure_one_sqrt_two_eq_top :
    (linearFlowClosure (![1, √2] : Fin 2 → ℝ) : Set (UnitAddTorus (Fin 2))) = Set.univ := by
  refine linearFlowClosure_eq_top_of_linearIndependent ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, mul_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    have h1R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    have hrat : √2 = (-(g 0) / g 1 : ℚ) := by
      push_cast
      exact eq_div_of_mul_eq h1R (by linarith)
    exact irrational_sqrt_two ⟨-(g 0) / g 1, hrat.symm⟩
  have hg0 : g 0 = 0 := by
    have h0R : (g 0 : ℝ) = 0 := by
      simpa [hg1] using hg
    exact Rat.cast_eq_zero.mp h0R
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Resonant proper-subtorus witness: for `τ = ![1, 2]`, the character `mFourier ![2, -1]` is
identically `1` on `linearFlowClosure ![1, 2]` while taking value `-1` at `torusMk ![0, 1/2]`,
demonstrating that `linearFlowClosure ![1, 2]` is a proper closed subgroup of
`UnitAddTorus (Fin 2)` and that its Haar average genuinely differs from ambient torus `volume`. -/
theorem linearFlowClosure_one_two_ne_top :
    (linearFlowClosure (![1, 2] : Fin 2 → ℝ) : Set (UnitAddTorus (Fin 2))) ≠ Set.univ := by
  intro huniv
  have hchar : ∀ x : linearFlowClosure (![1, 2] : Fin 2 → ℝ),
      mFourier (![2, -1] : Fin 2 → ℤ) x = 1 := by
    rw [mFourier_eq_one_on_linearFlowClosure_iff]
    rw [Fin.sum_univ_two]
    norm_num
  have hmem : torusMk (![0, 1 / 2] : Fin 2 → ℝ) ∈ linearFlowClosure (![1, 2] : Fin 2 → ℝ) := by
    change torusMk (![0, 1 / 2] : Fin 2 → ℝ) ∈
      (linearFlowClosure (![1, 2] : Fin 2 → ℝ) : Set (UnitAddTorus (Fin 2)))
    rw [huniv]
    trivial
  have hval := hchar ⟨torusMk (![0, 1 / 2] : Fin 2 → ℝ), hmem⟩
  rw [mFourier_torusMk, Fin.sum_univ_two] at hval
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, Complex.ofReal_zero, mul_zero, zero_add, neg_mul, one_mul] at hval
  have harg : 2 * (π : ℂ) * Complex.I * -(((1 / 2 : ℝ) : ℂ)) = -(π * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I] at hval
  norm_num at hval

/-- For the resonant velocity `τ = ![1, 2]`, the Haar average of `mFourier ![2, -1]` on
`linearFlowClosure ![1, 2]` is `1`, whereas its ambient torus integral over `UnitAddTorus (Fin 2)`
is `0`. -/
theorem integral_mFourier_linearFlowHaar_one_two_ne_volume :
    (∫ x : linearFlowClosure (![1, 2] : Fin 2 → ℝ),
        mFourier (![2, -1] : Fin 2 → ℤ) x ∂(linearFlowHaar ![1, 2])) = 1 ∧
    (∫ x : UnitAddTorus (Fin 2), mFourier (![2, -1] : Fin 2 → ℤ) x) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [integral_mFourier_linearFlowHaar, Fin.sum_univ_two]
    norm_num
  · rw [TauCeti.UnitAddTorus.integral_mFourier]
    have hne : (![2, -1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by
      have h0 := congr_fun h 0
      norm_num at h0
    simp [hne]

/-- Concrete uniform-distribution non-vacuity witness on a non-trivial open arc of the unit circle:
along the flow `τ = ![1]` on `Fin 1`, the visiting-time proportions in the open half-circle
`torusMk '' {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 (1 / 2)}` converge to its Haar measure (both two-sided
and one-sided). -/
theorem uniformDistribution_one_fin_one_half_arc :
    let U : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) (1 / 2)}
    let S : Set (linearFlowClosure (![1] : Fin 1 → ℝ)) := Subtype.val ⁻¹' (torusMk '' U)
    Tendsto (fun T : ℝ ↦ volume.real (visitingSet ![1] (Icc (-T) T) S) / (2 * T))
        atTop (𝓝 ((linearFlowHaar ![1]).real S)) ∧
    Tendsto (fun T : ℝ ↦ volume.real (visitingSet ![1] (Icc 0 T) S) / T)
        atTop (𝓝 ((linearFlowHaar ![1]).real S)) := by
  intro U S
  have hUo : IsOpen U := isOpen_Ioo.preimage (continuous_apply 0)
  have hli : LinearIndependent ℚ (![1] : Fin 1 → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    simp only [Matrix.cons_val_zero, Rat.smul_def, mul_one] at hg
    rw [Fin.eq_zero i]
    exact Rat.cast_eq_zero.mp hg
  have hmap := map_subtypeVal_linearFlowHaar_eq_volume hli
  have hfr_sub : frontier S ⊆
      Subtype.val ⁻¹' ({torusMk (![0] : Fin 1 → ℝ), torusMk (![1 / 2] : Fin 1 → ℝ)} :
        Set (UnitAddTorus (Fin 1))) := by
    intro ⟨x, hx⟩ hxf
    change x ∈ ({torusMk (![0] : Fin 1 → ℝ), torusMk (![1 / 2] : Fin 1 → ℝ)} :
      Set (UnitAddTorus (Fin 1)))
    have hcl_sub : closure S ⊆
        Subtype.val ⁻¹' (torusMk '' {y : Fin 1 → ℝ | y 0 ∈ Icc (0 : ℝ) (1 / 2)}) := by
      have hK_cpt : IsCompact ({y : Fin 1 → ℝ | y 0 ∈ Icc (0 : ℝ) (1 / 2)}) := by
        have heq : {y : Fin 1 → ℝ | y 0 ∈ Icc (0 : ℝ) (1 / 2)} =
            Set.univ.pi (fun _ : Fin 1 ↦ Icc (0 : ℝ) (1 / 2)) := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
          exact ⟨fun h (i : Fin 1) ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ h 0⟩
        rw [heq]
        exact isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hK_closed : IsClosed (torusMk '' {y : Fin 1 → ℝ | y 0 ∈ Icc (0 : ℝ) (1 / 2)}) :=
        (hK_cpt.image continuous_torusMk).isClosed
      refine (hK_closed.preimage continuous_subtype_val).closure_subset_iff.mpr ?_
      rintro ⟨z, hz⟩ ⟨y, hyU, hyz⟩
      exact ⟨y, Ioo_subset_Icc_self hyU, hyz⟩
    have hxcl : x ∈ torusMk '' {y : Fin 1 → ℝ | y 0 ∈ Icc (0 : ℝ) (1 / 2)} := hcl_sub hxf.1
    obtain ⟨y, hyIcc, rfl⟩ := hxcl
    have hopen_S : IsOpen S :=
      (isOpenQuotientMap_torusMk.isOpenMap U hUo).preimage continuous_subtype_val
    have hnot_S : ⟨torusMk y, hx⟩ ∉ S := by
      intro hmem
      exact hxf.2 (hopen_S.interior_eq.symm ▸ hmem)
    have hnot_Ioo : y 0 ∉ Ioo (0 : ℝ) (1 / 2) := fun hy0 ↦ hnot_S ⟨y, hy0, rfl⟩
    have hcases : y 0 = 0 ∨ y 0 = 1 / 2 := by
      rcases eq_or_lt_of_le hyIcc.1 with h0 | h0
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le hyIcc.2 with h1 | h1
        · exact Or.inr h1
        · exact False.elim (hnot_Ioo ⟨h0, h1⟩)
    rcases hcases with h0 | h1
    · left; congr 1; ext i; rw [Fin.eq_zero i, h0]; rfl
    · right; congr 1; ext i; rw [Fin.eq_zero i, h1]; rfl
  have hfr_zero : linearFlowHaar (![1] : Fin 1 → ℝ) (frontier S) = 0 := by
    refine measure_mono_null hfr_sub ?_
    have hsing_zero : ∀ p : UnitAddTorus (Fin 1),
        (volume : Measure (UnitAddTorus (Fin 1))) {p} = 0 := by
      intro p
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, Measure.pi_singleton, Fin.prod_univ_one]
      have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
      have hvol_eq : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
        simp [AddCircle.volume_eq_smul_haarAddCircle]
      rw [hvol_eq, ← hmp.map_eq, Measure.map_apply AddCircle.measurable_mk'
        (measurableSet_singleton _)]
      have hsub : ((↑) : ℝ → UnitAddCircle) ⁻¹' {p 0} ∩ Ioc (0 : ℝ) (0 + 1) ⊆
          {(AddCircle.equivIoc (1 : ℝ) 0 (p 0) : ℝ)} := by
        intro r ⟨hr1, hr2⟩
        simp only [mem_singleton_iff] at hr1 ⊢
        have hr_eq : AddCircle.equivIoc (1 : ℝ) 0 (r : UnitAddCircle) = ⟨r, hr2⟩ :=
          AddCircle.equivIoc_coe_eq hr2
        have hp_eq := congrArg (fun z : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ)) hr1
        rw [hr_eq] at hp_eq
        exact hp_eq
      rw [Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton _))]
      exact measure_mono_null hsub (measure_singleton _)
    have hpair_zero : (volume : Measure (UnitAddTorus (Fin 1)))
        ({torusMk (![0] : Fin 1 → ℝ), torusMk (![1 / 2] : Fin 1 → ℝ)} :
          Set (UnitAddTorus (Fin 1))) = 0 := by
      rw [show ({torusMk (![0] : Fin 1 → ℝ), torusMk (![1 / 2] : Fin 1 → ℝ)} :
          Set (UnitAddTorus (Fin 1))) =
          {torusMk (![0] : Fin 1 → ℝ)} ∪ {torusMk (![1 / 2] : Fin 1 → ℝ)} from rfl]
      exact measure_union_null (hsing_zero _) (hsing_zero _)
    have hmeas_pair : MeasurableSet
        ({torusMk (![0] : Fin 1 → ℝ), torusMk (![1 / 2] : Fin 1 → ℝ)} :
          Set (UnitAddTorus (Fin 1))) :=
      (isClosed_singleton.union isClosed_singleton).measurableSet
    have heq := Measure.map_apply (μ := linearFlowHaar (![1] : Fin 1 → ℝ))
      continuous_subtype_val.measurable hmeas_pair
    rw [hmap] at heq
    exact heq.symm.trans hpair_zero
  exact uniformDistribution_openCube_image ![1] hUo hfr_zero

end Witnesses

end UnitAddTorus
