/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Polar Decomposition and Scalar Integration for Hilbert-Valued Vector Measures

This module establishes the Radon–Nikodym polar decomposition and scalar-integrand Bochner
bridge for bounded-variation vector measures taking values in an arbitrary complete inner-product
space $Y$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

1. **Scalar-action vector-measure density bridge (`integral_lsmul_withDensityᵥ`)**: for any
   integrable Hilbert-valued density $g \in L^1(\nu; Y)$ and scalar integrand
   $f : X \to \mathbb{K}$, the paired vector-measure integral
   $\int^{\mathrm{v}} f(x) \, \mathrm{d}(\nu.\mathrm{withDensity}_v\,g)$ under
   `ContinuousLinearMap.lsmul ℝ 𝕜` coincides unconditionally with the Bochner integral
   $\int_X f(x) \cdot g(x) \, \mathrm{d}\nu(x)$ (matching zero outside integrability).
2. **Hilbert-space Radon–Nikodym and polar decomposition (`polarDensity`)**: via Riesz duality on
   the Hilbert space $L^2(|\mu|; Y)$, every bounded-variation vector measure $\mu : \Sigma \to Y$
   admits a strongly measurable polar density $h = \mathrm{polarDensity}\;\mathbb{K}\;\mu : X \to Y$
   satisfying $\|h(x)\| \le 1$ everywhere, $\|h(x)\| = 1$ $|\mu|$-almost everywhere, and
   $|\mu|.\mathrm{withDensity}_v\,h = \mu$.
3. **Normalized variation probability measure (`variationProb`)**: equips any nonzero
   bounded-variation vector measure $\mu$ with the probability law
   $p = |\mu|(X)^{-1} |\mu|$ and expresses scalar-integrand synthesis as
   $|\mu|(X) \int_X f(x) \cdot h(x) \, \mathrm{d}p(x)$, accompanied by an infinite-dimensional
   witness on $\ell^2(\mathbb{N}; \mathbb{C})$.

## Main declarations

- `MeasureTheory.VectorMeasure.integral_lsmul_withDensityᵥ`
- `MeasureTheory.VectorMeasure.polarDensity`
- `MeasureTheory.VectorMeasure.stronglyMeasurable_polarDensity`
- `MeasureTheory.VectorMeasure.norm_polarDensity_le_one`
- `MeasureTheory.VectorMeasure.integrable_polarDensity`
- `MeasureTheory.VectorMeasure.withDensityᵥ_polarDensity`
- `MeasureTheory.VectorMeasure.ae_norm_polarDensity_eq_one`
- `MeasureTheory.VectorMeasure.integral_lsmul_eq_bochner_polarDensity`
- `MeasureTheory.VectorMeasure.variationProb`
- `MeasureTheory.VectorMeasure.isProbabilityMeasure_variationProb`
- `MeasureTheory.VectorMeasure.integral_lsmul_eq_smul_integral_variationProb`
- `MeasureTheory.VectorMeasure.exists_polarDensity_lp2_witness`

## Source correspondence

- Section (`\label{sec:hilbert-vector-measure-polar}`):
  - Proposition (`\label{prop:vmpolar-lsmul-density}`): `integral_lsmul_withDensityᵥ`
  - Theorem (`\label{thm:vmpolar-hilbert-polar-decomposition}`): `polarDensity`, `polarDensity_def`,
    `polarDensity_of_not_hasBoundedVariation`, `stronglyMeasurable_polarDensity`,
    `norm_polarDensity_le_one`, `integrable_polarDensity`, `withDensityᵥ_polarDensity`,
    `ae_norm_polarDensity_eq_one`, `integral_lsmul_eq_bochner_polarDensity`
  - Definition & Corollary (`\label{cor:vmpolar-normalized-variation}`): `variationProb`,
    `variationProb_def`, `variationProb_apply`, `isProbabilityMeasure_variationProb`,
    `integral_lsmul_eq_smul_integral_variationProb`
  - Example (`\label{ex:vmpolar-lp2-witness}`): `exists_polarDensity_lp2_witness`
-/

public section

open MeasureTheory ContinuousLinearMap Set Filter
open scoped ENNReal NNReal InnerProductSpace lp

namespace MeasureTheory.VectorMeasure

/-! ### Unconditional scalar-multiplication bridge for `Measure.withDensityᵥ` -/

section LsmulWithDensity

variable {X 𝕜 Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
  [CompleteSpace Y]

/-- Integrating any scalar function `f : X → 𝕜` against `ν.withDensityᵥ g` via scalar
multiplication `ContinuousLinearMap.lsmul ℝ 𝕜` agrees unconditionally with the Bochner integral
`∫ x, f x • g x ∂ν`, including when `f` fails to be integrable against the variation. -/
theorem integral_lsmul_withDensityᵥ {ν : Measure X} {g : X → Y} (hg : Integrable g ν)
    (f : X → 𝕜) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.lsmul ℝ 𝕜; ν.withDensityᵥ g] = ∫ x, f x • g x ∂ν := by
  by_cases hf : (ν.withDensityᵥ g).Integrable f
  · simpa using integral_withDensityᵥ (ContinuousLinearMap.lsmul ℝ 𝕜) hg hf
  rw [integral_undef hf, eq_comm]
  refine MeasureTheory.integral_undef fun hfg ↦ hf ?_
  rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hg,
    integrable_withDensity_iff_integrable_smul₀' hg.aestronglyMeasurable.eNorm
      (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  simp only [toReal_eNorm]
  refine hfg.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · have heq : (fun x ↦ ‖g x‖ • f x) = fun x ↦ ‖g x‖⁻¹ • ⟪g x, f x • g x⟫_𝕜 := by
      ext x
      by_cases hx : g x = 0
      · simp [hx]
      · have hne : (‖g x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.real_smul_eq_coe_mul,
          RCLike.real_smul_eq_coe_mul]
        push_cast
        field_simp [hne]
    rw [heq]
    exact hg.aestronglyMeasurable.norm.inv₀.smul
      (hg.aestronglyMeasurable.inner hfg.aestronglyMeasurable)
  · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_smul, mul_comm]

end LsmulWithDensity

/-! ### Riesz polar decomposition for Hilbert-valued vector measures -/

section PolarDecomposition

private noncomputable def innerRevBilin (𝕜 Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] :
    Y →L[ℝ] Y →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦
        { toFun := fun w ↦ ⟪w, v⟫_𝕜
          map_add' := fun w₁ w₂ ↦ inner_add_left w₁ w₂ v
          map_smul' := fun r w ↦ by
            have hrw : r • w = (r : 𝕜) • w := (algebraMap_smul 𝕜 r w).symm
            rw [RingHom.id_apply, hrw, inner_smul_left, RCLike.conj_ofReal,
              RCLike.real_smul_eq_coe_mul] }
      map_add' := fun v₁ v₂ ↦ by
        ext w; exact inner_add_right w v₁ v₂
      map_smul' := fun r v ↦ by
        ext w
        have hrv : r • v = (r : 𝕜) • v := (algebraMap_smul 𝕜 r v).symm
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hrv,
          inner_smul_right, RCLike.real_smul_eq_coe_mul] }
    1
    (fun v w ↦ by
      simpa [one_mul, mul_comm] using norm_inner_le_norm w v)

private lemma innerRevBilin_apply (𝕜 Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (v w : Y) :
    innerRevBilin 𝕜 Y v w = ⟪w, v⟫_𝕜 := rfl

private lemma innerRevBilin_smul_left (𝕜 Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (c : 𝕜) (v w : Y) :
    innerRevBilin 𝕜 Y (c • v) w = c • innerRevBilin 𝕜 Y v w := by
  simp [innerRevBilin_apply, inner_smul_right]

private lemma norm_innerRevBilin_le (𝕜 Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] :
    ‖innerRevBilin 𝕜 Y‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

private noncomputable def rieszL2Functional (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X]
    [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation] :
    Lp Y 2 μ.variation →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ᵛ x, (f : X → Y) x ∂[innerRevBilin 𝕜 Y; μ]
      map_add' := fun f g ↦ by
        have hf : μ.Integrable f := (Lp.memLp f).integrable one_le_two
        have hg : μ.Integrable g := (Lp.memLp g).integrable one_le_two
        exact (integral_congr_ae (Lp.coeFn_add f g)).trans (integral_add hf hg)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        exact (integral_congr_ae (Lp.coeFn_smul c f)).trans
          (integral_fun_smul_of_smul_left (innerRevBilin_smul_left 𝕜 Y) c f) }
    (Real.sqrt (μ.variation.real Set.univ))
    (fun f ↦ by
      have hf_aesm : AEStronglyMeasurable (f : X → Y) μ.variation := Lp.aestronglyMeasurable f
      have h1 : ‖∫ᵛ x, (f : X → Y) x ∂[innerRevBilin 𝕜 Y; μ]‖ ≤
          ∫ x, ‖(f : X → Y) x‖ ∂μ.variation := by
        refine norm_integral_le_integral_norm.trans ?_
        exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _)
          (norm_innerRevBilin_le 𝕜 Y)
      have h2 : ∫ x, ‖(f : X → Y) x‖ ∂μ.variation ≤
          Real.sqrt (μ.variation.real Set.univ) * ‖f‖ := by
        have hl1 : eLpNorm (f : X → Y) 1 μ.variation ≤
            eLpNorm (f : X → Y) 2 μ.variation *
              μ.variation Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf_aesm
        have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
        rw [hexp, mul_comm (eLpNorm (f : X → Y) 2 μ.variation)] at hl1
        have hfin : μ.variation Set.univ ≠ ∞ := measure_ne_top μ.variation Set.univ
        have hl2 : eLpNorm (f : X → Y) 2 μ.variation ≠ ∞ := Lp.eLpNorm_ne_top f
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin) hl2) hl1
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
          ← Measure.real_def, ← Lp.norm_def] at htr
        have hint : ∫ x, ‖(f : X → Y) x‖ ∂μ.variation =
            (eLpNorm (f : X → Y) 1 μ.variation).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm,
            integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _) hf_aesm.norm]
          · congr 1
            exact lintegral_congr fun x ↦ ofReal_norm _
          · exact hf_aesm
        exact hint.trans_le htr
      exact h1.trans h2)

private noncomputable def rawL2Density (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation] :
    Lp Y 2 μ.variation :=
  (InnerProductSpace.toDual 𝕜 (Lp Y 2 μ.variation)).symm (rieszL2Functional 𝕜 μ)

private lemma setIntegral_rawL2Density (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation]
    {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, (rawL2Density 𝕜 μ : X → Y) x ∂μ.variation = μ s := by
  let h₂ := rawL2Density 𝕜 μ
  have hh₂_int : Integrable (h₂ : X → Y) μ.variation := (Lp.memLp h₂).integrable one_le_two
  apply ext_inner_right 𝕜
  intro v
  let indLp : Lp Y 2 μ.variation := indicatorConstLp 2 hs (measure_ne_top μ.variation s) v
  have hcoe : (indLp : X → Y) =ᵐ[μ.variation] s.indicator (fun _ ↦ v) :=
    indicatorConstLp_coeFn
  have hriesz : ⟪h₂, indLp⟫_𝕜 = rieszL2Functional 𝕜 μ indLp :=
    InnerProductSpace.toDual_symm_apply
  have hlhs : ⟪h₂, indLp⟫_𝕜 = ⟪∫ x in s, (h₂ : X → Y) x ∂μ.variation, v⟫_𝕜 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(h₂ : X → Y) x, (indLp : X → Y) x⟫_𝕜) =ᵐ[μ.variation]
        s.indicator (fun x ↦ ⟪(h₂ : X → Y) x, v⟫_𝕜) := by
      filter_upwards [hcoe] with x hx
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator hs]
    have hconj : ∫ x in s, ⟪(h₂ : X → Y) x, v⟫_𝕜 ∂μ.variation =
        starRingEnd 𝕜 (∫ x in s, ⟪v, (h₂ : X → Y) x⟫_𝕜 ∂μ.variation) := by
      rw [← integral_conj]
      exact MeasureTheory.setIntegral_congr_fun hs fun x _ ↦ (inner_conj_symm _ _).symm
    rw [hconj, integral_inner hh₂_int.integrableOn v, inner_conj_symm]
  have hrhs : rieszL2Functional 𝕜 μ indLp = ⟪μ s, v⟫_𝕜 := by
    change ∫ᵛ x, (indLp : X → Y) x ∂[innerRevBilin 𝕜 Y; μ] = ⟪μ s, v⟫_𝕜
    rw [integral_congr_ae hcoe, integral_indicator hs]
    change ∫ᵛ _, v ∂[innerRevBilin 𝕜 Y; μ.restrict s] = ⟪μ s, v⟫_𝕜
    rw [VectorMeasure.integral_const, μ.restrict_apply hs MeasurableSet.univ, Set.univ_inter,
      innerRevBilin_apply]
  exact hlhs.symm.trans (hriesz.trans hrhs)

private lemma withDensityᵥ_rawL2Density (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation] :
    μ.variation.withDensityᵥ (rawL2Density 𝕜 μ : X → Y) = μ := by
  have hh₂_int : Integrable (rawL2Density 𝕜 μ : X → Y) μ.variation :=
    (Lp.memLp (rawL2Density 𝕜 μ)).integrable one_le_two
  ext s hs
  rw [withDensityᵥ_apply hh₂_int hs, setIntegral_rawL2Density 𝕜 μ hs]

private lemma ae_norm_rawL2Density_eq_one (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation] :
    ∀ᵐ x ∂μ.variation, ‖(rawL2Density 𝕜 μ : X → Y) x‖ = 1 := by
  let h₂ := rawL2Density 𝕜 μ
  have hh₂_int : Integrable (h₂ : X → Y) μ.variation := (Lp.memLp h₂).integrable one_le_two
  have h1 : μ.variation.withDensity (fun x ↦ ‖(h₂ : X → Y) x‖ₑ) = μ.variation := by
    rw [← Measure.variation_withDensityᵥ hh₂_int, withDensityᵥ_rawL2Density 𝕜 μ]
  have hvar : μ.variation.withDensity (fun x ↦ ‖(h₂ : X → Y) x‖ₑ) =
      μ.variation.withDensity (fun _ ↦ 1) := by
    simpa using h1
  have hae := (withDensity_eq_iff_of_sigmaFinite
    hh₂_int.aestronglyMeasurable.eNorm measurable_const.aemeasurable).1 hvar
  filter_upwards [hae] with x hx
  simpa using congrArg ENNReal.toReal hx

private noncomputable def mkPolarDensityAux (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X]
    [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation] :
    X → Y :=
  let raw := (Lp.aestronglyMeasurable (rawL2Density 𝕜 μ)).mk (rawL2Density 𝕜 μ : X → Y)
  fun x ↦ if ‖raw x‖ ≤ 1 then raw x else 0

/-- **Polar Radon–Nikodym density of a Hilbert-valued vector measure.** For a bounded-variation
vector measure `μ : VectorMeasure X Y` into a complete `𝕜`-inner-product space `Y`,
`polarDensity 𝕜 μ : X → Y` is a strongly measurable representative satisfying
`‖polarDensity 𝕜 μ x‖ ≤ 1` everywhere, `‖polarDensity 𝕜 μ x‖ = 1` for `μ.variation`-almost every
`x`, and `μ.variation.withDensityᵥ (polarDensity 𝕜 μ) = μ`. Outside bounded variation it defaults
to `0`. -/
noncomputable def polarDensity (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) : X → Y :=
  @dite _ μ.HasBoundedVariation (Classical.propDecidable _)
    (fun h ↦ @mkPolarDensityAux 𝕜 X Y _ _ _ _ _ _ _ μ h)
    (fun _ ↦ 0)

/-- When `μ` does not have bounded variation, `polarDensity 𝕜 μ` totalizes to `0`. -/
theorem polarDensity_of_not_hasBoundedVariation (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X]
    [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] {μ : VectorMeasure X Y}
    (h : ¬ μ.HasBoundedVariation) : polarDensity 𝕜 μ = 0 :=
  dite_eq_right h

private lemma polarDensity_eq_aux (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) [h : μ.HasBoundedVariation] :
    polarDensity 𝕜 μ = @mkPolarDensityAux 𝕜 X Y _ _ _ _ _ _ _ μ h :=
  dite_eq_left h

/-- Totalization characterization of `polarDensity 𝕜 μ`: when `¬ μ.HasBoundedVariation`,
`polarDensity 𝕜 μ x = 0` at every point `x`. -/
theorem polarDensity_def (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) (x : X) :
    (¬ μ.HasBoundedVariation → polarDensity 𝕜 μ x = 0) :=
  fun h ↦ by simp [polarDensity_of_not_hasBoundedVariation 𝕜 h]

private lemma polarDensity_ae_eq_rawL2Density (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X]
    [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation] :
    polarDensity 𝕜 μ =ᵐ[μ.variation] (rawL2Density 𝕜 μ : X → Y) := by
  rw [polarDensity_eq_aux 𝕜 μ]
  have hmk := (Lp.aestronglyMeasurable (rawL2Density 𝕜 μ)).ae_eq_mk
  filter_upwards [hmk, ae_norm_rawL2Density_eq_one 𝕜 μ] with x hx hnorm
  have hnorm_mk : ‖(Lp.aestronglyMeasurable (rawL2Density 𝕜 μ)).mk
      (rawL2Density 𝕜 μ : X → Y) x‖ ≤ 1 := by
    rw [← hx, hnorm]
  dsimp only [mkPolarDensityAux]
  split_ifs with hle
  · exact hx.symm
  · exact (hle hnorm_mk).elim

/-- `polarDensity 𝕜 μ` is unconditionally `StronglyMeasurable`. -/
@[fun_prop]
theorem stronglyMeasurable_polarDensity (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) :
    StronglyMeasurable (polarDensity 𝕜 μ) := by
  by_cases h : μ.HasBoundedVariation
  · have : μ.HasBoundedVariation := h
    rw [polarDensity_eq_aux 𝕜 μ]
    dsimp only [mkPolarDensityAux]
    have hsm := (Lp.aestronglyMeasurable (rawL2Density 𝕜 μ)).stronglyMeasurable_mk
    exact StronglyMeasurable.piecewise (measurableSet_le hsm.norm.measurable measurable_const)
      hsm stronglyMeasurable_const
  · rw [polarDensity_of_not_hasBoundedVariation 𝕜 h]
    exact stronglyMeasurable_const

/-- `polarDensity 𝕜 μ` has pointwise norm at most `1` everywhere on `X`. -/
theorem norm_polarDensity_le_one (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) (x : X) :
    ‖polarDensity 𝕜 μ x‖ ≤ 1 := by
  by_cases h : μ.HasBoundedVariation
  · have : μ.HasBoundedVariation := h
    rw [polarDensity_eq_aux 𝕜 μ]
    dsimp only [mkPolarDensityAux]
    split_ifs with hle
    · exact hle
    · simp
  · simp [polarDensity_of_not_hasBoundedVariation 𝕜 h]

/-- Under `[μ.HasBoundedVariation]`, `polarDensity 𝕜 μ` is Bochner integrable against
`μ.variation`. -/
theorem integrable_polarDensity (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation] :
    Integrable (polarDensity 𝕜 μ) μ.variation :=
  Integrable.of_bound (stronglyMeasurable_polarDensity 𝕜 μ).aestronglyMeasurable 1
    (ae_of_all _ (norm_polarDensity_le_one 𝕜 μ))

/-- **Hilbert-space polar decomposition (`Γ = h |Γ|`).** Every bounded-variation vector measure
`μ : VectorMeasure X Y` into a complete `𝕜`-inner-product space `Y` is reconstructed from its
variation measure `μ.variation` via `polarDensity 𝕜 μ`. -/
@[simp]
theorem withDensityᵥ_polarDensity (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation] :
    μ.variation.withDensityᵥ (polarDensity 𝕜 μ) = μ := by
  have hh₂_int : Integrable (rawL2Density 𝕜 μ : X → Y) μ.variation :=
    (Lp.memLp (rawL2Density 𝕜 μ)).integrable one_le_two
  have hcongr : μ.variation.withDensityᵥ (polarDensity 𝕜 μ) =
      μ.variation.withDensityᵥ (rawL2Density 𝕜 μ : X → Y) :=
    ((integrable_polarDensity 𝕜 μ).withDensityᵥ_eq_iff hh₂_int).2
      (polarDensity_ae_eq_rawL2Density 𝕜 μ)
  exact hcongr.trans (withDensityᵥ_rawL2Density 𝕜 μ)

/-- Almost everywhere with respect to `μ.variation`, `polarDensity 𝕜 μ` is a unit vector in `Y`. -/
theorem ae_norm_polarDensity_eq_one (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation] :
    ∀ᵐ x ∂μ.variation, ‖polarDensity 𝕜 μ x‖ = 1 := by
  filter_upwards [polarDensity_ae_eq_rawL2Density 𝕜 μ,
    ae_norm_rawL2Density_eq_one 𝕜 μ] with x hx hnorm
  rw [hx, hnorm]

/-- **Polar Bochner representation of scalar-integrand vector-measure integrals.** Under
`[μ.HasBoundedVariation]`, for every scalar function `f : X → 𝕜`,
`∫ᵛ x, f x ∂[lsmul ℝ 𝕜; μ] = ∫ x, f x • polarDensity 𝕜 μ x ∂μ.variation`. -/
theorem integral_lsmul_eq_bochner_polarDensity (𝕜 : Type*) {X Y : Type*} [MeasurableSpace X]
    [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] (μ : VectorMeasure X Y) [μ.HasBoundedVariation]
    (f : X → 𝕜) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.lsmul ℝ 𝕜; μ] =
      ∫ x, f x • polarDensity 𝕜 μ x ∂μ.variation := by
  conv_lhs => rw [← withDensityᵥ_polarDensity 𝕜 μ]
  exact integral_lsmul_withDensityᵥ (integrable_polarDensity 𝕜 μ) f

end PolarDecomposition

/-! ### Normalized variation probability measure -/

section NormalizedVariation

/-- **Normalized variation measure `p = |μ| / |μ|(X)`.** Scales `μ.variation` by
`(μ.variation Set.univ)⁻¹`; forms a probability measure whenever `μ ≠ 0` and
`[μ.HasBoundedVariation]`. -/
noncomputable def variationProb {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    (μ : VectorMeasure X Y) : Measure X :=
  (μ.variation Set.univ)⁻¹ • μ.variation

/-- Unfolding identity for `variationProb`. -/
theorem variationProb_def {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    (μ : VectorMeasure X Y) :
    variationProb μ = (μ.variation Set.univ)⁻¹ • μ.variation := (rfl)

/-- Set evaluation of `variationProb`. -/
@[simp, grind =]
theorem variationProb_apply {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    (μ : VectorMeasure X Y) (s : Set X) :
    variationProb μ s = (μ.variation Set.univ)⁻¹ * μ.variation s := (rfl)

/-- When `μ ≠ 0` has bounded variation, `variationProb μ` is a Borel probability measure. -/
theorem isProbabilityMeasure_variationProb {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : VectorMeasure X Y} [μ.HasBoundedVariation]
    (hμ : μ ≠ 0) : IsProbabilityMeasure (variationProb μ) := by
  refine ⟨?_⟩
  rw [variationProb_apply]
  have hne0 : μ.variation Set.univ ≠ 0 := by
    intro h0
    have hv0 : μ.variation = 0 := Measure.measure_univ_eq_zero.1 h0
    exact hμ (variation_eq_zero.1 hv0)
  exact ENNReal.inv_mul_cancel hne0 (measure_ne_top μ.variation Set.univ)

/-- Expresses `∫ᵛ x, f x ∂[lsmul ℝ 𝕜; μ]` as total variation `μ.variation.real Set.univ` times
the expectation under `variationProb μ`. -/
theorem integral_lsmul_eq_smul_integral_variationProb (𝕜 : Type*) {X Y : Type*}
    [MeasurableSpace X] [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (μ : VectorMeasure X Y) [μ.HasBoundedVariation] (f : X → 𝕜) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.lsmul ℝ 𝕜; μ] =
      μ.variation.real Set.univ • ∫ x, f x • polarDensity 𝕜 μ x ∂variationProb μ := by
  by_cases h0 : μ.variation Set.univ = 0
  · have hv0 : μ.variation = 0 := Measure.measure_univ_eq_zero.1 h0
    have hμ0 : μ = 0 := variation_eq_zero.1 hv0
    simp [hμ0, Measure.real]
  · rw [integral_lsmul_eq_bochner_polarDensity 𝕜 μ f, variationProb_def,
      integral_smul_measure, smul_smul]
    have hfin : μ.variation Set.univ ≠ ∞ := measure_ne_top μ.variation Set.univ
    have hcancel : μ.variation.real Set.univ * ((μ.variation Set.univ)⁻¹).toReal = 1 := by
      rw [Measure.real, ENNReal.toReal_inv,
        mul_inv_cancel₀ (ENNReal.toReal_pos h0 hfin).ne']
    rw [hcancel, one_smul]

end NormalizedVariation

/-! ### Infinite-dimensional witness on `ℓ²(ℕ, ℂ)` -/

section Witness

/-- Non-vacuous infinite-dimensional witness: there exists a nonzero bounded-variation vector
measure on `ℕ` taking values in `ℓ²(ℕ, ℂ)` whose polar density is a unit vector almost everywhere
and reconstructs the measure identically. -/
theorem exists_polarDensity_lp2_witness :
    ∃ μ : VectorMeasure ℕ (lp (fun _ : ℕ ↦ ℂ) 2),
      μ ≠ 0 ∧ μ.HasBoundedVariation ∧
      μ.variation.withDensityᵥ (polarDensity ℂ μ) = μ ∧
      (∀ᵐ n ∂μ.variation, ‖polarDensity ℂ μ n‖ = 1) := by
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : (v : ℕ → ℂ) 0 = 0 := by simp [h0]
    simp [v] at h1
  let μ : VectorMeasure ℕ (lp (fun _ : ℕ ↦ ℂ) 2) := VectorMeasure.dirac 0 v
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have h1 : μ {0} = 0 := by simp [h0]
    simp [μ, hv_ne] at h1
  exact ⟨μ, hμ_ne, inferInstance, withDensityᵥ_polarDensity ℂ μ,
    ae_norm_polarDensity_eq_one ℂ μ⟩

end Witness

end MeasureTheory.VectorMeasure
