/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.ComplexMeasureDecomposition

import PaperLib.Analysis.Fourier.IdempotentMeasure.BohrCompactification
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.CantorFunction
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# The Gelfand Character Dichotomy and Wiener–Pitt Inversion Theorem

Develops the Gelfand theory of the convolution Banach algebra `MeasureTheory.ConvMeasureAlgebra ℝ`
relative to its closed absolutely-continuous ideal `ConvMeasureAlgebra.absContIdeal`, classifies
all characters not vanishing identically on `absContIdeal` as Fourier–Stieltjes evaluation
characters, establishes the Bohr-compactification lower bound for characters annihilating
`absContIdeal`, and proves the **Wiener–Pitt inversion theorem** for complex Borel measures on
`ℝ`, together with positive and negative sharpness witnesses, all under standard Lean axioms.

## Main declarations

* `MeasureTheory.ConvMeasureAlgebra.norm_algHom_le`,
  `MeasureTheory.ConvMeasureAlgebra.norm_algHom_dirac_one`: contractivity of complex algebra
  characters and unit modulus on point masses.
* `MeasureTheory.ConvMeasureAlgebra.dirac_mul_ofIntegrable`,
  `MeasureTheory.ConvMeasureAlgebra.norm_ofIntegrable_eq_integral_norm`,
  `MeasureTheory.ConvMeasureAlgebra.continuous_dirac_mul_ofIntegrable`,
  `MeasureTheory.ConvMeasureAlgebra.ofIntegrable_mul_eq_integral_dirac`: translation action of
  point masses on `L¹(ℝ)`, continuity of translation, and Bochner integral representation.
* `MeasureTheory.ComplexMeasure.eq_three_part_of_lebesgue_atomic`: uniqueness of the three-part
  Lebesgue decomposition for finite complex Borel measures on `ℝ`.
* `MeasureTheory.ConvMeasureAlgebra.existsUnique_algHom_eq_fourierStieltjes`,
  `MeasureTheory.ConvMeasureAlgebra.exists_mem_absContIdeal_ne_zero`,
  `MeasureTheory.ConvMeasureAlgebra.iInf_discretePart_sub_variation_le`,
  `MeasureTheory.ConvMeasureAlgebra.algHom_dichotomy`: Gelfand character dichotomy relative to
  `ConvMeasureAlgebra.absContIdeal`.
* `MeasureTheory.ConvMeasureAlgebra.isUnit_of_dominated_singular`,
  `MeasureTheory.exists_complexMeasure_fourierStieltjesReal_inv_of_dominated_singular`:
  Wiener–Pitt invertibility criteria in `ConvMeasureAlgebra ℝ` and on `ComplexMeasure ℝ`.
* `MeasureTheory.exists_isUnit_dirac_add_half_singularContinuous`,
  `MeasureTheory.ConvMeasureAlgebra.not_isUnit_one_sub_dirac_one`,
  `MeasureTheory.ConvMeasureAlgebra.exists_not_isUnit_dominated_singular_vanishing`:
  non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Complex Filter Set TopologicalSpace Topology DiscreteConvolution
open scoped MeasureTheory ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Character contractivity and `L¹` translation continuity -/

namespace ConvMeasureAlgebra

/-- Every unital `ℂ`-algebra character on `ConvMeasureAlgebra G` is norm-contractive. -/
theorem norm_algHom_le {G : Type*} [MeasurableSpace G] [AddMonoid G] [MeasurableAdd₂ G]
    (φ : ConvMeasureAlgebra G →ₐ[ℂ] ℂ) (a : ConvMeasureAlgebra G) : ‖φ a‖ ≤ ‖a‖ :=
  AlgHom.norm_apply_le_self φ a

/-- Every unital `ℂ`-algebra character takes values of modulus `1` on unit point masses. -/
theorem norm_algHom_dirac_one {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G]
    (φ : ConvMeasureAlgebra G →ₐ[ℂ] ℂ) (x : G) : ‖φ (dirac x 1)‖ = 1 := by
  have hmul : φ (dirac x 1) * φ (dirac (-x) 1) = 1 := by
    rw [← map_mul, dirac_mul_dirac, add_neg_cancel, mul_one, ← one_def, map_one]
  have h1 : ‖φ (dirac x 1)‖ ≤ 1 := (norm_algHom_le φ (dirac x 1)).trans_eq (by simp)
  have h2 : ‖φ (dirac (-x) 1)‖ ≤ 1 := (norm_algHom_le φ (dirac (-x) 1)).trans_eq (by simp)
  have hge : 1 ≤ ‖φ (dirac x 1)‖ := by
    calc (1 : ℝ) = ‖φ (dirac x 1) * φ (dirac (-x) 1)‖ := by rw [hmul, norm_one]
      _ = ‖φ (dirac x 1)‖ * ‖φ (dirac (-x) 1)‖ := norm_mul _ _
      _ ≤ ‖φ (dirac x 1)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖φ (dirac x 1)‖ := mul_one _
  exact le_antisymm h1 hge

/-- Convolution by `dirac y 1` translates densities in `ofIntegrable`:
`dirac y 1 * ofIntegrable f = ofIntegrable (fun x ↦ f (x - y))`. -/
theorem dirac_mul_ofIntegrable (y : ℝ) (f : ℝ → ℂ) :
    dirac y 1 * ofIntegrable f = ofIntegrable (fun x ↦ f (x - y)) := by
  by_cases hf : Integrable f volume
  · have hfs : Integrable (fun x : ℝ ↦ f (x - y)) volume := hf.comp_sub_right y
    refine eq_of_fourierStieltjesAlgHom_eq fun t ↦ ?_
    simp only [fourierStieltjesAlgHom_apply, toMeasure_mul, fourierStieltjesReal_conv,
      toMeasure_dirac, fourierStieltjesReal_dirac, one_mul,
      fourierStieltjesReal_ofIntegrable hf, fourierStieltjesReal_ofIntegrable hfs]
    rw [← integral_add_right_eq_self (fun x : ℝ ↦ f (x - y) *
      Complex.exp ((t * x : ℝ) * Complex.I)) y]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [add_sub_cancel_right]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  · have hfs : ¬ Integrable (fun x : ℝ ↦ f (x - y)) volume := by
      intro h
      exact hf (by simpa [add_sub_cancel_right] using h.comp_add_right y)
    have h0 : ofIntegrable f = 0 := toMeasure_injective <| by
      rw [toMeasure_ofIntegrable, Measure.withDensityᵥ, dite_eq_right hf]; rfl
    have h1 : ofIntegrable (fun x ↦ f (x - y)) = 0 := toMeasure_injective <| by
      rw [toMeasure_ofIntegrable, Measure.withDensityᵥ, dite_eq_right hfs]; rfl
    rw [h0, h1, mul_zero]

/-- For an integrable density `f : ℝ → ℂ`, `‖ofIntegrable f‖ = ∫ x : ℝ, ‖f x‖`. -/
theorem norm_ofIntegrable_eq_integral_norm {f : ℝ → ℂ} (hf : Integrable f volume) :
    ‖ofIntegrable f‖ = ∫ x : ℝ, ‖f x‖ := by
  rw [norm_def, toMeasure_ofIntegrable, measureReal_def,
    VectorMeasure.variation_withDensityᵥ_univ hf,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]

/-- For every `f : ℝ → ℂ`, the translation orbit `y ↦ dirac y 1 * ofIntegrable f` is continuous
in the total-variation norm of `ConvMeasureAlgebra ℝ`. -/
theorem continuous_dirac_mul_ofIntegrable (f : ℝ → ℂ) :
    Continuous (fun y : ℝ ↦ dirac y 1 * ofIntegrable f) := by
  by_cases hf : Integrable f volume
  · rw [continuous_iff_continuousAt]
    intro b
    have heq (y : ℝ) :
        dist (dirac y 1 * ofIntegrable f) (dirac b 1 * ofIntegrable f) =
          ∫ x : ℝ, ‖f (x - y) - f (x - b)‖ := by
      have hy : Integrable (fun x : ℝ ↦ f (x - y)) volume := hf.comp_sub_right y
      have hb : Integrable (fun x : ℝ ↦ f (x - b)) volume := hf.comp_sub_right b
      rw [dist_eq_norm, dirac_mul_ofIntegrable, dirac_mul_ofIntegrable]
      have hsub : ofIntegrable (fun x ↦ f (x - y)) - ofIntegrable (fun x ↦ f (x - b)) =
          ofIntegrable (fun x ↦ f (x - y) - f (x - b)) :=
        toMeasure_injective <| by
          simp only [toMeasure_sub, toMeasure_ofIntegrable]
          exact (withDensityᵥ_sub' hy hb).symm
      rw [hsub]
      exact norm_ofIntegrable_eq_integral_norm (hy.sub hb)
    have htend :
        Tendsto (fun y : ℝ ↦ dist (dirac y 1 * ofIntegrable f) (dirac b 1 * ofIntegrable f))
          (𝓝 b) (𝓝 0) := by
      simp_rw [heq]
      exact hf.tendsto_integral_norm_translate_sub tendsto_id
    exact tendsto_iff_dist_tendsto_zero.mpr htend
  · have h0 : ofIntegrable f = 0 := toMeasure_injective <| by
      rw [toMeasure_ofIntegrable, Measure.withDensityᵥ, dite_eq_right hf]; rfl
    simp_rw [h0, mul_zero]
    exact continuous_const

private lemma integrable_smul_dirac_mul_ofIntegrable {g : ℝ → ℂ}
    (hg : Integrable g volume) (f₀ : ℝ → ℂ) :
    Integrable (fun y : ℝ ↦ g y • (dirac y 1 * ofIntegrable f₀)) volume := by
  refine (hg.norm.const_mul ‖ofIntegrable f₀‖).mono'
    (hg.aestronglyMeasurable.smul (continuous_dirac_mul_ofIntegrable f₀).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, mul_comm ‖ofIntegrable f₀‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_mul_le (dirac y 1) (ofIntegrable f₀)).trans_eq (by simp)

/-- Bochner integral representation of multiplication by an `L¹` density measure against a
reference density measure `ofIntegrable f₀`. -/
theorem ofIntegrable_mul_eq_integral_dirac {g : ℝ → ℂ} (hg : Integrable g volume) (f₀ : ℝ → ℂ) :
    ofIntegrable g * ofIntegrable f₀ = ∫ y : ℝ, g y • (dirac y 1 * ofIntegrable f₀) := by
  refine eq_of_fourierStieltjesAlgHom_eq fun t ↦ ?_
  let L : ConvMeasureAlgebra ℝ →L[ℂ] ℂ := (fourierStieltjesAlgHom t).toContinuousLinearMap
  have hcomm := L.integral_comp_comm (integrable_smul_dirac_mul_ofIntegrable hg f₀)
  change L (ofIntegrable g * ofIntegrable f₀) = L (∫ y : ℝ, g y • (dirac y 1 * ofIntegrable f₀))
  rw [← hcomm]
  simp only [L, AlgHom.coe_toContinuousLinearMap, map_smul, map_mul, smul_eq_mul,
    fourierStieltjesAlgHom_apply, toMeasure_dirac, fourierStieltjesReal_dirac, one_mul]
  rw [fourierStieltjesReal_ofIntegrable hg t]
  have hpull :
      ∫ y : ℝ, g y * (Complex.exp ((t * y : ℝ) * Complex.I) *
        fourierStieltjesReal (ofIntegrable f₀).toMeasure t) =
      (∫ y : ℝ, g y * Complex.exp ((t * y : ℝ) * Complex.I)) *
        fourierStieltjesReal (ofIntegrable f₀).toMeasure t := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  exact hpull.symm

end ConvMeasureAlgebra

/-! ### 2. Continuous characters on `ℝ` and three-part decomposition uniqueness -/

private lemma continuous_character_eq_exp_mul_I {χ : ℝ → ℂ} (h0 : χ 0 = 1)
    (hadd : ∀ x y : ℝ, χ (x + y) = χ x * χ y) (hcont : Continuous χ)
    (hnorm : ∀ y : ℝ, ‖χ y‖ = 1) :
    ∃ ξ : ℝ, ∀ y : ℝ, χ y = Complex.exp ((ξ * y : ℝ) * Complex.I) := by
  obtain ⟨δ₀, hδ₀, hball⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (1 / 2 : ℝ) (by norm_num)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hre : ∀ t ∈ Set.Icc (0 : ℝ) δ, (1 / 2 : ℝ) ≤ (χ t).re := fun t ht ↦ by
    have hlt : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (half_lt_self hδ₀)
    have hnorm_lt : ‖χ t - 1‖ < 1 / 2 := by simpa [h0, dist_eq_norm] using hball hlt
    have habs : |(χ t).re - 1| ≤ ‖χ t - 1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (χ t - 1)
    linarith [(abs_le.mp (habs.trans hnorm_lt.le)).1]
  let C : ℂ := ∫ t in (0 : ℝ)..δ, χ t
  have hCre : 0 < C.re := by
    have hint : IntervalIntegrable χ volume 0 δ := hcont.intervalIntegrable 0 δ
    have hcomp := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomp
    have hle : ∫ t in (0 : ℝ)..δ, (1 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..δ, (χ t).re :=
      intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const
        ((Complex.continuous_re.comp hcont).intervalIntegrable 0 δ) hre
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    change (∫ t in (0 : ℝ)..δ, (χ t).re) = C.re at hcomp
    linarith [mul_pos hδ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hCne : C ≠ 0 := fun h ↦ by simp [h] at hCre
  let F : ℝ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..u, χ t
  have hFderiv (u : ℝ) : HasDerivAt F (χ u) u :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt
  have hCF (y : ℝ) : C * χ y = F (y + δ) - F y := by
    have hint1 : IntervalIntegrable χ volume 0 y := hcont.intervalIntegrable 0 y
    have hint2 : IntervalIntegrable χ volume y (y + δ) := hcont.intervalIntegrable y (y + δ)
    have hsplit : F y + ∫ t in y..(y + δ), χ t = F (y + δ) :=
      intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hcomp : ∫ t in (0 : ℝ)..δ, χ (t + y) = ∫ t in y..(y + δ), χ t := by
      simp [zero_add, add_comm y δ]
    have hmul : C * χ y = ∫ t in (0 : ℝ)..δ, χ (t + y) := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun t _ ↦ (hadd t y).symm
    rw [hmul, hcomp]
    exact eq_sub_of_add_eq' hsplit
  let c : ℂ := (χ δ - 1) / C
  have hderiv (y : ℝ) : HasDerivAt χ (c * χ y) y := by
    have hshift : HasDerivAt (fun z : ℝ ↦ F (z + δ)) (χ (y + δ)) y :=
      HasDerivAt.comp_add_const y δ (hFderiv (y + δ))
    have hdiff : HasDerivAt (fun z : ℝ ↦ F (z + δ) - F z) (χ (y + δ) - χ y) y :=
      hshift.sub (hFderiv y)
    have heq : (fun z : ℝ ↦ C⁻¹ * (F (z + δ) - F z)) = χ := funext fun z ↦ by
      rw [← hCF z, inv_mul_cancel_left₀ hCne]
    have hmul := hdiff.const_mul C⁻¹
    have hval : C⁻¹ * (χ (y + δ) - χ y) = c * χ y := by
      rw [hadd y δ]; simp only [c]; ring
    rw [heq] at hmul
    rwa [hval] at hmul
  have hzero (y : ℝ) : HasDerivAt (fun z : ℝ ↦ χ z * Complex.exp (-(c * z))) 0 y := by
    have hexp : HasDerivAt (fun z : ℝ ↦ Complex.exp (-(c * (z : ℂ))))
        (-c * Complex.exp (-(c * (y : ℂ)))) y := by
      have hin : HasDerivAt (fun z : ℝ ↦ -(c * (z : ℂ))) (-c) y := by
        have hlin := ((hasDerivAt_id y).ofReal_comp.const_mul c).neg
        simpa [Pi.neg_def] using hlin
      simpa [mul_comm] using hin.cexp
    have hprod := (hderiv y).mul hexp
    convert hprod using 1
    ring
  have hconst (y : ℝ) : χ y * Complex.exp (-(c * y)) = 1 := by
    have hdiff : Differentiable ℝ (fun z : ℝ ↦ χ z * Complex.exp (-(c * z))) :=
      fun z ↦ (hzero z).differentiableAt
    have hderiv0 : ∀ z : ℝ, deriv (fun z : ℝ ↦ χ z * Complex.exp (-(c * z))) z = 0 :=
      fun z ↦ (hzero z).deriv
    simpa [h0] using is_const_of_deriv_eq_zero hdiff hderiv0 y 0
  have hre_c : c.re = 0 := by
    have hexp1 : χ 1 = Complex.exp c := by
      have h1 : χ 1 * Complex.exp (-c) = 1 := by simpa using hconst 1
      calc χ 1 = χ 1 * Complex.exp (-c) * Complex.exp c := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = Complex.exp c := by rw [h1, one_mul]
    have hnorm1 : Real.exp c.re = Real.exp 0 := by
      rw [Real.exp_zero, ← Complex.norm_exp, ← hexp1, hnorm 1]
    exact Real.exp_injective hnorm1
  let ξ : ℝ := c.im
  have hc : c = (ξ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre_c, ξ]
  refine ⟨ξ, fun y ↦ ?_⟩
  have hy := hconst y
  calc χ y = χ y * Complex.exp (-(c * y)) * Complex.exp (c * y) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (c * y) := by rw [hy, one_mul]
    _ = Complex.exp ((ξ * y : ℝ) * Complex.I) := by
        rw [hc]; congr 1; push_cast; ring

private lemma isPurelyAtomicSignedMeasure_re {X : Type*} [MeasurableSpace X]
    {μ : ComplexMeasure X} (h : IsPurelyAtomicComplexMeasure μ) :
    IsPurelyAtomicSignedMeasure μ.re := by
  rw [isPurelyAtomicComplexMeasure_iff] at h
  obtain ⟨S, hSc, hS⟩ := h
  refine ⟨S, hSc, nonpos_iff_eq_zero.mp ?_⟩
  rw [SignedMeasure.totalVariation_eq_variation, ← VectorMeasure.scalarMeasureRealPart_eq_re]
  exact ((VectorMeasure.variation_scalarMeasureRealPart_le μ) Sᶜ).trans_eq hS

private lemma isPurelyAtomicSignedMeasure_im {X : Type*} [MeasurableSpace X]
    {μ : ComplexMeasure X} (h : IsPurelyAtomicComplexMeasure μ) :
    IsPurelyAtomicSignedMeasure μ.im := by
  rw [isPurelyAtomicComplexMeasure_iff] at h
  obtain ⟨S, hSc, hS⟩ := h
  refine ⟨S, hSc, nonpos_iff_eq_zero.mp ?_⟩
  rw [SignedMeasure.totalVariation_eq_variation, ← VectorMeasure.scalarMeasureImagPart_eq_im]
  exact ((VectorMeasure.variation_scalarMeasureImagPart_le μ) Sᶜ).trans_eq hS

private lemma isSingularContinuousSignedMeasure_re {μ : ComplexMeasure ℝ}
    (h : IsSingularContinuousComplexMeasure μ) :
    μ.re ⟂ᵥ (volume : Measure ℝ).toENNRealVectorMeasure ∧ IsDiffuseSignedMeasure μ.re := by
  rw [isSingularContinuousComplexMeasure_iff,
    mutuallySingular_ennreal_iff_variation_mutuallySingular, isDiffuseComplexMeasure_iff] at h
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
      SignedMeasure.totalVariation_eq_variation, ← VectorMeasure.scalarMeasureRealPart_eq_re]
    exact h.1.mono (VectorMeasure.variation_scalarMeasureRealPart_le μ) le_rfl
  · change (μ {x}).re = 0
    rw [h.2 x, Complex.zero_re]

private lemma isSingularContinuousSignedMeasure_im {μ : ComplexMeasure ℝ}
    (h : IsSingularContinuousComplexMeasure μ) :
    μ.im ⟂ᵥ (volume : Measure ℝ).toENNRealVectorMeasure ∧ IsDiffuseSignedMeasure μ.im := by
  rw [isSingularContinuousComplexMeasure_iff,
    mutuallySingular_ennreal_iff_variation_mutuallySingular, isDiffuseComplexMeasure_iff] at h
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
      SignedMeasure.totalVariation_eq_variation, ← VectorMeasure.scalarMeasureImagPart_eq_im]
    exact h.1.mono (VectorMeasure.variation_scalarMeasureImagPart_le μ) le_rfl
  · change (μ {x}).im = 0
    rw [h.2 x, Complex.zero_im]

/-- Uniqueness of the canonical three-part Lebesgue decomposition for finite complex Borel
measures on `ℝ`. -/
theorem ComplexMeasure.eq_three_part_of_lebesgue_atomic {μ μ_d μ_a μ_sc : ComplexMeasure ℝ}
    (hsum : μ_d + μ_a + μ_sc = μ) (hd : IsPurelyAtomicComplexMeasure μ_d)
    (ha : IsAbsContComplexMeasure μ_a) (hsc : IsSingularContinuousComplexMeasure μ_sc) :
    μ.discretePart = μ_d ∧ μ.acPart volume = μ_a ∧ μ.singularContinuousPart volume = μ_sc := by
  have hre_sum : μ_a.re + μ_sc.re + μ_d.re = μ.re := by
    have h := congrArg ComplexMeasure.re hsum
    simp only [map_add] at h
    rw [← h]; abel
  have him_sum : μ_a.im + μ_sc.im + μ_d.im = μ.im := by
    have h := congrArg ComplexMeasure.im hsum
    simp only [map_add] at h
    rw [← h]; abel
  have ha' := (ComplexMeasure.absolutelyContinuous_ennreal_iff μ_a _).mp
    ((isAbsContComplexMeasure_iff μ_a).mp ha)
  obtain ⟨hre_a, hre_sc, hre_d⟩ := SignedMeasure.eq_three_part_of_lebesgue_atomic hre_sum
    ha'.1 (isSingularContinuousSignedMeasure_re hsc).1
    (isSingularContinuousSignedMeasure_re hsc).2 (isPurelyAtomicSignedMeasure_re hd)
  obtain ⟨him_a, him_sc, him_d⟩ := SignedMeasure.eq_three_part_of_lebesgue_atomic him_sum
    ha'.2 (isSingularContinuousSignedMeasure_im hsc).1
    (isSingularContinuousSignedMeasure_im hsc).2 (isPurelyAtomicSignedMeasure_im hd)
  have hcm (η η' : ComplexMeasure ℝ) (h1 : η.re = η'.re) (h2 : η.im = η'.im) : η = η' := by
    rw [← η.toComplexMeasure_to_signedMeasure, ← η'.toComplexMeasure_to_signedMeasure, h1, h2]
  refine ⟨hcm _ _ ?_ ?_, hcm _ _ ?_ ?_, hcm _ _ ?_ ?_⟩
  · rw [ComplexMeasure.discretePart_def, SignedMeasure.re_toComplexMeasure, ← hre_d]
  · rw [ComplexMeasure.discretePart_def, SignedMeasure.im_toComplexMeasure, ← him_d]
  · rw [ComplexMeasure.acPart_def, SignedMeasure.re_toComplexMeasure, ← hre_a]
  · rw [ComplexMeasure.acPart_def, SignedMeasure.im_toComplexMeasure, ← him_a]
  · rw [ComplexMeasure.singularContinuousPart_def, SignedMeasure.re_toComplexMeasure, ← hre_sc]
  · rw [ComplexMeasure.singularContinuousPart_def, SignedMeasure.im_toComplexMeasure, ← him_sc]

/-! ### 3. Gelfand Character Dichotomy relative to `absContIdeal` -/

namespace ConvMeasureAlgebra

/-- **Case 1 of the Gelfand character dichotomy**: any character
`φ : ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ` that does not vanish identically on `absContIdeal` equals
`fourierStieltjesAlgHom ξ` for a unique frequency `ξ : ℝ`. -/
theorem existsUnique_algHom_eq_fourierStieltjes (φ : ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ)
    (hnonvan : ∃ b ∈ absContIdeal, φ b ≠ 0) :
    ∃! ξ : ℝ, φ = fourierStieltjesAlgHom ξ := by
  obtain ⟨b₀, hb₀, hφb₀⟩ := hnonvan
  rw [mem_absContIdeal_iff] at hb₀
  obtain ⟨f₀_lp, rfl⟩ := (mem_range_lpToConvMeasureAlgebra_iff b₀).mpr hb₀
  let f₀ : ℝ → ℂ := f₀_lp
  let b₀' : ConvMeasureAlgebra ℝ := ofIntegrable f₀
  have hb₀'_eq : lpToConvMeasureAlgebra f₀_lp = b₀' := lpToConvMeasureAlgebra_apply f₀_lp
  rw [hb₀'_eq] at hφb₀
  let χ : ℝ → ℂ := fun y ↦ φ (dirac y 1)
  have h0 : χ 0 = 1 := by simp [χ, ← one_def]
  have hadd (x y : ℝ) : χ (x + y) = χ x * χ y := by
    simp only [χ, ← map_mul, dirac_mul_dirac, mul_one]
  have hnorm (y : ℝ) : ‖χ y‖ = 1 := norm_algHom_dirac_one φ y
  have hcont_mul : Continuous (fun y : ℝ ↦ χ y * φ b₀') := by
    have heq : (fun y : ℝ ↦ χ y * φ b₀') = fun y : ℝ ↦ φ (dirac y 1 * b₀') := funext fun y ↦ by
      simp [χ]
    rw [heq]
    exact φ.toContinuousLinearMap.continuous.comp (continuous_dirac_mul_ofIntegrable f₀)
  have hcont : Continuous χ := by
    have heq : χ = fun y : ℝ ↦ (χ y * φ b₀') * (φ b₀')⁻¹ := funext fun y ↦ by
      rw [mul_assoc, mul_inv_cancel₀ hφb₀, mul_one]
    rw [heq]
    exact hcont_mul.mul continuous_const
  obtain ⟨ξ, hξ⟩ := continuous_character_eq_exp_mul_I h0 hadd hcont hnorm
  have hofInt {g : ℝ → ℂ} (hg : Integrable g volume) :
      φ (ofIntegrable g) = fourierStieltjesReal (ofIntegrable g).toMeasure ξ := by
    have hmul : φ (ofIntegrable g) * φ b₀' =
        fourierStieltjesReal (ofIntegrable g).toMeasure ξ * φ b₀' := by
      rw [← map_mul, ofIntegrable_mul_eq_integral_dirac hg f₀]
      have hcomm := φ.toContinuousLinearMap.integral_comp_comm
        (integrable_smul_dirac_mul_ofIntegrable hg f₀)
      change φ.toContinuousLinearMap (∫ y : ℝ, g y • (dirac y 1 * b₀')) = _
      rw [← hcomm]
      simp only [AlgHom.coe_toContinuousLinearMap, map_smul, map_mul, smul_eq_mul]
      have hsub : (fun y : ℝ ↦ g y * (φ (dirac y 1) * φ b₀')) =
          fun y : ℝ ↦ (g y * Complex.exp ((ξ * y : ℝ) * Complex.I)) * φ b₀' := funext fun y ↦ by
        change g y * (χ y * φ b₀') = _
        rw [hξ y, mul_assoc]
      rw [hsub, integral_mul_const, fourierStieltjesReal_ofIntegrable hg ξ]
    exact mul_right_cancel₀ hφb₀ hmul
  have hφ_eq : φ = fourierStieltjesAlgHom ξ := by
    ext a
    have hab : a * b₀' ∈ absContIdeal := by
      rw [mul_comm]
      exact ofIntegrable_mul_mem_absContIdeal f₀ a
    rw [mem_absContIdeal_iff] at hab
    obtain ⟨h_lp, hh⟩ := (mem_range_lpToConvMeasureAlgebra_iff (a * b₀')).mpr hab
    let h : ℝ → ℂ := h_lp
    have hh' : ofIntegrable h = a * b₀' := by rwa [lpToConvMeasureAlgebra_apply] at hh
    have hmul : φ a * φ b₀' = fourierStieltjesAlgHom ξ a * φ b₀' := by
      calc φ a * φ b₀' = φ (a * b₀') := (map_mul φ a b₀').symm
        _ = φ (ofIntegrable h) := by rw [← hh']
        _ = fourierStieltjesReal (ofIntegrable h).toMeasure ξ := hofInt (L1.integrable_coeFn h_lp)
        _ = fourierStieltjesReal (a * b₀').toMeasure ξ := by rw [hh']
        _ = fourierStieltjesAlgHom ξ a * fourierStieltjesReal b₀'.toMeasure ξ := by
          simp [fourierStieltjesAlgHom_apply]
        _ = fourierStieltjesAlgHom ξ a * φ b₀' := by
          rw [hofInt (L1.integrable_coeFn f₀_lp)]
    exact mul_right_cancel₀ hφb₀ hmul
  refine ⟨ξ, hφ_eq, fun η hη ↦ ?_⟩
  by_contra hne
  have hev := congrArg (fun ψ : ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ ↦
    ψ (dirac (Real.pi / (ξ - η)) 1)) (hφ_eq.symm.trans hη)
  simp only [fourierStieltjesAlgHom_apply, toMeasure_dirac, fourierStieltjesReal_dirac,
    one_mul] at hev
  have hdiv : Complex.exp ((ξ * (Real.pi / (ξ - η)) : ℝ) * Complex.I) /
      Complex.exp ((η * (Real.pi / (ξ - η)) : ℝ) * Complex.I) = 1 := by
    rw [hev, div_self (Complex.exp_ne_zero _)]
  rw [← Complex.exp_sub] at hdiv
  have hsub : ((ξ * (Real.pi / (ξ - η)) : ℝ) * Complex.I) -
      ((η * (Real.pi / (ξ - η)) : ℝ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
    have hdiff : ξ - η ≠ 0 := sub_ne_zero.mpr fun he ↦ hne he.symm
    have hreal : ξ * (Real.pi / (ξ - η)) - η * (Real.pi / (ξ - η)) = Real.pi := by
      field_simp [hdiff]
    calc ((ξ * (Real.pi / (ξ - η)) : ℝ) * Complex.I) -
          ((η * (Real.pi / (ξ - η)) : ℝ) * Complex.I)
        = ((ξ * (Real.pi / (ξ - η)) - η * (Real.pi / (ξ - η)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
      _ = (Real.pi : ℂ) * Complex.I := by rw [hreal]
  rw [hsub, Complex.exp_pi_mul_I] at hdiv
  norm_num at hdiv

/-- Every Fourier–Stieltjes character `fourierStieltjesAlgHom ξ` is nonzero on `absContIdeal`,
showing that the two branches of the Gelfand character dichotomy are mutually exclusive. -/
theorem exists_mem_absContIdeal_ne_zero (ξ : ℝ) :
    ∃ b ∈ absContIdeal, fourierStieltjesAlgHom ξ b ≠ 0 := by
  let g : ℝ → ℂ := fun x ↦
    Set.indicator (Set.Ioo (0 : ℝ) 1) (fun x ↦ Complex.exp (-(ξ * x : ℝ) * Complex.I)) x
  have hg_int : Integrable g volume := by
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (-(ξ * x : ℝ) * Complex.I) := by fun_prop
    exact (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).integrable_indicator
      measurableSet_Ioo
  refine ⟨ofIntegrable g, ?_, ?_⟩
  · rw [mem_absContIdeal_iff]
    exact (mem_range_lpToConvMeasureAlgebra_iff (ofIntegrable g)).mp
      ⟨hg_int.toL1 g, toMeasure_injective <| by
        rw [lpToConvMeasureAlgebra_apply, toMeasure_ofIntegrable, toMeasure_ofIntegrable]
        exact WithDensityᵥEq.congr_ae hg_int.coeFn_toL1⟩
  · rw [fourierStieltjesAlgHom_apply, fourierStieltjesReal_ofIntegrable hg_int ξ]
    have hsimp : (fun x : ℝ ↦ g x * Complex.exp ((ξ * x : ℝ) * Complex.I)) =
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) := funext fun x ↦ by
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · simp only [g, Set.indicator_of_mem hx, ← Complex.exp_add]
        simp
      · simp [g, hx]
    rw [hsimp, integral_indicator_const (1 : ℂ) measurableSet_Ioo, Complex.real_smul,
      Real.volume_real_Ioo]
    norm_num

/-- **Case 2 of the Gelfand character dichotomy**: if `φ : ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ` vanishes
identically on `absContIdeal`, then for every `a : ConvMeasureAlgebra ℝ`,
`⨅ t, ‖fourierStieltjesReal a.toMeasure.discretePart t‖ - ‖μ_sc‖ ≤ ‖φ a‖`. -/
theorem iInf_discretePart_sub_variation_le (φ : ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ)
    (hvan : ∀ b ∈ absContIdeal, φ b = 0) (a : ConvMeasureAlgebra ℝ) :
    (⨅ t : ℝ, ‖fourierStieltjesReal a.toMeasure.discretePart t‖) -
        (a.toMeasure.singularContinuousPart volume).variation.real Set.univ ≤
      ‖φ a‖ := by
  let μ := a.toMeasure
  let a_d : ConvMeasureAlgebra ℝ := toConv μ.discretePart
  let a_a : ConvMeasureAlgebra ℝ := toConv (μ.acPart volume)
  let a_s : ConvMeasureAlgebra ℝ := toConv (μ.singularContinuousPart volume)
  have ha_split : a = a_d + a_a + a_s := toMeasure_injective <| by
    simp [a_d, a_a, a_s, μ, ComplexMeasure.discretePart_add_acPart_add_singularContinuousPart]
  have ha_a : φ a_a = 0 := hvan a_a ((mem_absContIdeal_iff a_a).mpr (acPart_isAbsCont μ))
  have ha_s : ‖φ a_s‖ ≤ (μ.singularContinuousPart volume).variation.real Set.univ := by
    simpa [norm_def, a_s] using norm_algHom_le φ a_s
  have hdisc_bound : (⨅ t : ℝ, ‖fourierStieltjesReal μ.discretePart t‖) ≤ ‖φ a_d‖ := by
    let ψ : BohrReal :=
      { toFun x :=
          (⟨φ (dirac x 1), mem_sphere_zero_iff_norm.mpr (norm_algHom_dirac_one φ x)⟩ :
            Circle)
        map_zero' := Circle.ext <| by simp [← one_def]
        map_add' x y := Circle.ext <| by
          change φ (dirac (x + y) 1) = φ (dirac x 1) * φ (dirac y 1)
          rw [← map_mul, dirac_mul_dirac, mul_one] }
    obtain ⟨b, hb⟩ := (mem_range_discreteToConvMeasureAlgebra_iff a_d).mpr
      (discretePart_isPurelyAtomic μ)
    have hbdd : BddBelow (Set.range fun t : ℝ ↦ ‖fourierStieltjesReal μ.discretePart t‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε3 : 0 < ε / 3 := by positivity
    have hsum := Metric.tendsto_nhds.mp (AddLpOneAlgebra.hasSum_single b) (ε / 3) hε3
    obtain ⟨F₀, hF₀⟩ := hsum.exists
    let b_F : AddLpOneAlgebra ℝ := ∑ x ∈ F₀, AddLpOneAlgebra.single x (b.ofConv x)
    let a_F : ConvMeasureAlgebra ℝ := discreteToConvMeasureAlgebra b_F
    have hdist_b : ‖b_F - b‖ < ε / 3 := by simpa [b_F, dist_eq_norm] using hF₀
    have hdist_a : ‖a_d - a_F‖ < ε / 3 := by
      rw [← hb, ← map_sub, norm_discreteToConvMeasureAlgebra, norm_sub_rev]
      exact hdist_b
    let P : BohrReal → ℂ := fun χ ↦ ∑ x ∈ F₀, b.ofConv x * (χ x : ℂ)
    have hPcont : Continuous P := by
      change Continuous fun χ : BohrReal ↦ ∑ x ∈ F₀, b.ofConv x * (χ x : ℂ)
      fun_prop
    have hUopen : IsOpen {χ : BohrReal | ‖P χ - P ψ‖ < ε / 3} :=
      isOpen_lt (hPcont.sub continuous_const).norm continuous_const
    have hUne : ({χ : BohrReal | ‖P χ - P ψ‖ < ε / 3} : Set BohrReal).Nonempty :=
      ⟨ψ, by simpa using hε3⟩
    obtain ⟨s, hs⟩ := BohrReal.denseRange_realToBohr.exists_mem_open hUopen hUne
    let t : ℝ := 2 * Real.pi * s
    have hP_real : P (BohrReal.realToBohr s) = fourierStieltjesReal a_F.toMeasure t := by
      change ∑ x ∈ F₀, b.ofConv x * ((BohrReal.realToBohr s x : Circle) : ℂ) =
        fourierStieltjesAlgHom t a_F
      simp only [a_F, b_F, map_sum, discreteToConvMeasureAlgebra_single,
        fourierStieltjesAlgHom_apply, toMeasure_dirac, fourierStieltjesReal_dirac]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [BohrReal.realToBohr_apply, Real.fourierChar_apply]
      congr 2; simp only [t]; push_cast; ring
    have hP_ψ : P ψ = φ a_F := by
      simp only [P, a_F, b_F, map_sum, discreteToConvMeasureAlgebra_single]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsm : dirac x (b.ofConv x) = b.ofConv x • dirac x 1 := by
        simpa [mul_one] using dirac_smul x (b.ofConv x) (1 : ℂ)
      rw [hsm, map_smul, smul_eq_mul]
      rfl
    have hle_t : ‖fourierStieltjesReal μ.discretePart t‖ ≤ ‖φ a_d‖ + ε := by
      have h1 : ‖fourierStieltjesReal μ.discretePart t - fourierStieltjesReal a_F.toMeasure t‖ <
          ε / 3 := by
        have heq : fourierStieltjesReal μ.discretePart t - fourierStieltjesReal a_F.toMeasure t =
            fourierStieltjesReal (a_d - a_F).toMeasure t := by
          simp [a_d, fourierStieltjesReal_sub]
        rw [heq]
        exact (norm_fourierStieltjesReal_le (a_d - a_F).toMeasure t).trans_lt hdist_a
      have h2 : ‖P (BohrReal.realToBohr s) - P ψ‖ < ε / 3 := hs
      have h3 : ‖φ a_F - φ a_d‖ < ε / 3 := by
        rw [← map_sub]
        refine (norm_algHom_le φ (a_F - a_d)).trans_lt ?_
        rw [norm_sub_rev]
        exact hdist_a
      let d1 : ℂ := fourierStieltjesReal μ.discretePart t - fourierStieltjesReal a_F.toMeasure t
      let d2 : ℂ := P (BohrReal.realToBohr s) - P ψ
      let d3 : ℂ := φ a_F - φ a_d
      have hsum_eq : fourierStieltjesReal μ.discretePart t = d1 + d2 + d3 + φ a_d := by
        dsimp only [d1, d2, d3]
        rw [hP_real, hP_ψ]
        ring
      have ht1 := norm_add_le (d1 + d2 + d3) (φ a_d)
      have ht2 := norm_add_le (d1 + d2) d3
      have ht3 := norm_add_le d1 d2
      have hnorm_eq : ‖fourierStieltjesReal μ.discretePart t‖ = ‖d1 + d2 + d3 + φ a_d‖ := by
        rw [hsum_eq]
      linarith
    exact (ciInf_le hbdd t).trans hle_t
  have hsplit_φ : φ a_d = φ a - φ a_s := by
    have hφ : φ a = φ a_d + φ a_a + φ a_s := by
      conv_lhs => rw [ha_split]
      simp
    rw [ha_a, add_zero] at hφ
    exact eq_sub_of_add_eq hφ.symm
  have htri : ‖φ a_d‖ ≤ ‖φ a‖ + ‖φ a_s‖ := by
    rw [hsplit_φ]
    exact norm_sub_le _ _
  linarith

/-- **Gelfand Character Dichotomy on `ConvMeasureAlgebra ℝ`**: every character
`φ : ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ` either equals `fourierStieltjesAlgHom ξ` for a unique `ξ : ℝ`,
or annihilates `absContIdeal` and satisfies the Bohr-compactification lower bound
`⨅ t, ‖fourierStieltjesReal a.toMeasure.discretePart t‖ - ‖μ_sc‖ ≤ ‖φ a‖`. -/
theorem algHom_dichotomy (φ : ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ) :
    (∃! ξ : ℝ, φ = fourierStieltjesAlgHom ξ) ∨
      ((∀ b ∈ absContIdeal, φ b = 0) ∧
        ∀ a : ConvMeasureAlgebra ℝ,
          (⨅ t : ℝ, ‖fourierStieltjesReal a.toMeasure.discretePart t‖) -
            (a.toMeasure.singularContinuousPart volume).variation.real Set.univ ≤ ‖φ a‖) := by
  by_cases h : ∃ b ∈ absContIdeal, φ b ≠ 0
  · exact Or.inl (existsUnique_algHom_eq_fourierStieltjes φ h)
  · push Not at h
    exact Or.inr ⟨h, iInf_discretePart_sub_variation_le φ h⟩

/-! ### 4. The Wiener–Pitt Inversion Theorem -/

/-- **Wiener–Pitt Inversion Theorem in `ConvMeasureAlgebra ℝ`**: if `a : ConvMeasureAlgebra ℝ`
has non-vanishing Fourier–Stieltjes transform `fourierStieltjesReal a.toMeasure t ≠ 0` for all
`t : ℝ` and its singular continuous part has total variation strictly smaller than
`⨅ t : ℝ, ‖fourierStieltjesReal a.toMeasure.discretePart t‖`, then `a` is a unit in
`ConvMeasureAlgebra ℝ`. -/
theorem isUnit_of_dominated_singular {a : ConvMeasureAlgebra ℝ}
    (hne : ∀ t : ℝ, fourierStieltjesReal a.toMeasure t ≠ 0)
    (hdom : (a.toMeasure.singularContinuousPart volume).variation.real Set.univ <
      ⨅ t : ℝ, ‖fourierStieltjesReal a.toMeasure.discretePart t‖) :
    IsUnit a := by
  by_contra hnot
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnot
  let φ : ConvMeasureAlgebra ℝ →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.equivAlgHom χ
  have hφa : φ a = 0 := hχ
  rcases algHom_dichotomy φ with ⟨ξ, hξ, -⟩ | ⟨_, hbound⟩
  · have h0 : fourierStieltjesAlgHom ξ a = 0 := by rw [← hξ]; exact hφa
    exact hne ξ h0
  · have hle := hbound a
    rw [hφa, norm_zero] at hle
    linarith

end ConvMeasureAlgebra

/-- **Wiener–Pitt Inversion Theorem on `ComplexMeasure ℝ`**: if `μ : ComplexMeasure ℝ` has
non-vanishing Fourier–Stieltjes transform `fourierStieltjesReal μ t ≠ 0` for all `t : ℝ` and
`(μ.singularContinuousPart volume).variation.real Set.univ <`
`⨅ t : ℝ, ‖fourierStieltjesReal μ.discretePart t‖`, then there exists a finite complex Borel
measure `ν : ComplexMeasure ℝ` with `complexMeasureConv μ ν = VectorMeasure.dirac 0 1` and
`fourierStieltjesReal ν t = (fourierStieltjesReal μ t)⁻¹` for all `t : ℝ`. -/
theorem exists_complexMeasure_fourierStieltjesReal_inv_of_dominated_singular
    {μ : ComplexMeasure ℝ} (hne : ∀ t : ℝ, fourierStieltjesReal μ t ≠ 0)
    (hdom : (μ.singularContinuousPart volume).variation.real Set.univ <
      ⨅ t : ℝ, ‖fourierStieltjesReal μ.discretePart t‖) :
    ∃ ν : ComplexMeasure ℝ,
      complexMeasureConv μ ν = VectorMeasure.dirac 0 1 ∧
        ∀ t : ℝ, fourierStieltjesReal ν t = (fourierStieltjesReal μ t)⁻¹ := by
  obtain ⟨u, hu⟩ := ConvMeasureAlgebra.isUnit_of_dominated_singular
    (a := ConvMeasureAlgebra.toConv μ) hne hdom
  let b : ConvMeasureAlgebra ℝ := ↑u⁻¹
  have hmul : ConvMeasureAlgebra.toConv μ * b = 1 := by
    rw [← hu]; exact u.mul_inv
  have hm : complexMeasureConv μ b.toMeasure = VectorMeasure.dirac 0 1 := by
    have h := congrArg ConvMeasureAlgebra.toMeasure hmul
    simpa only [ConvMeasureAlgebra.toMeasure_mul, ConvMeasureAlgebra.toMeasure_toConv,
      ConvMeasureAlgebra.toMeasure_one] using h
  refine ⟨b.toMeasure, hm, fun t ↦ ?_⟩
  have hft : fourierStieltjesReal (complexMeasureConv μ b.toMeasure) t =
      fourierStieltjesReal (VectorMeasure.dirac 0 1) t := by rw [hm]
  rw [fourierStieltjesReal_conv, fourierStieltjesReal_dirac, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hft
  exact (inv_eq_of_mul_eq_one_right hft).symm

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- **Non-vacuity witness**: there exists a singular continuous complex Borel measure `μ_sc` on
`ℝ` of total variation `1` (the Cantor–Lebesgue measure) such that
`dirac 0 1 + (1 / 2) • toConv μ_sc` is a unit in `ConvMeasureAlgebra ℝ`. -/
theorem exists_isUnit_dirac_add_half_singularContinuous :
    ∃ μ_sc : ComplexMeasure ℝ,
      IsSingularContinuousComplexMeasure μ_sc ∧
        μ_sc.variation.real Set.univ = 1 ∧
        IsUnit (ConvMeasureAlgebra.dirac 0 1 + (1 / 2 : ℂ) • ConvMeasureAlgebra.toConv μ_sc) := by
  let ρ : Measure ℝ := TauCeti.cantorStieltjesFunction.measure
  let μ_sc : ComplexMeasure ℝ := ρ.toSignedMeasure.toComplexMeasure 0
  have hwd : μ_sc = ρ.withDensityᵥ (fun _ ↦ (1 : ℂ)) := by
    ext s hs
    simp [μ_sc, SignedMeasure.toComplexMeasure_apply, Measure.toSignedMeasure_apply_measurable hs,
      withDensityᵥ_one_apply hs, Complex.ext_iff]
  have hvar : μ_sc.variation = ρ := by
    rw [hwd, Measure.variation_withDensityᵥ_one]
  have hvar_univ : μ_sc.variation.real Set.univ = 1 := by
    rw [hvar, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hsc : IsSingularContinuousComplexMeasure μ_sc := by
    rw [isSingularContinuousComplexMeasure_iff,
      mutuallySingular_ennreal_iff_variation_mutuallySingular,
      isDiffuseComplexMeasure_iff_nullSingletonClass_variation, hvar]
    exact ⟨TauCeti.mutuallySingular_cantorStieltjesFunction_measure_volume, inferInstance⟩
  let a_d : ComplexMeasure ℝ := VectorMeasure.dirac 0 1
  let a_sc : ComplexMeasure ℝ := (1 / 2 : ℂ) • μ_sc
  have ha_d : IsPurelyAtomicComplexMeasure a_d := by
    rw [isPurelyAtomicComplexMeasure_iff]
    refine ⟨{0}, Set.countable_singleton 0, ?_⟩
    simp [a_d, VectorMeasure.variation_dirac]
  have ha_sc : IsSingularContinuousComplexMeasure a_sc := by
    rw [isSingularContinuousComplexMeasure_iff,
      mutuallySingular_ennreal_iff_variation_mutuallySingular,
      isDiffuseComplexMeasure_iff_nullSingletonClass_variation]
    have hvar_sc : a_sc.variation = ‖(1 / 2 : ℂ)‖₊ • μ_sc.variation := by
      rw [VectorMeasure.variation_smul]
    rw [hvar_sc]
    have hms : μ_sc.variation ⟂ₘ volume := by
      rw [hvar]
      exact TauCeti.mutuallySingular_cantorStieltjesFunction_measure_volume
    exact ⟨hms.smul_nnreal _, ⟨fun x ↦ by simp [hvar, measure_singleton]⟩⟩
  have ha_zero : IsAbsContComplexMeasure (0 : ComplexMeasure ℝ) := by
    rw [isAbsContComplexMeasure_iff]
    exact VectorMeasure.AbsolutelyContinuous.zero _
  let a : ConvMeasureAlgebra ℝ :=
    ConvMeasureAlgebra.dirac 0 1 + (1 / 2 : ℂ) • ConvMeasureAlgebra.toConv μ_sc
  have hparts := ComplexMeasure.eq_three_part_of_lebesgue_atomic
    (μ := a.toMeasure) (μ_d := a_d) (μ_a := 0) (μ_sc := a_sc)
    (by simp [a, a_d, a_sc]) ha_d ha_zero ha_sc
  have hne : ∀ t : ℝ, fourierStieltjesReal a.toMeasure t ≠ 0 := fun t ↦ by
    have hbd : ‖(1 / 2 : ℂ) * fourierStieltjesReal μ_sc t‖ ≤ 1 / 2 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      calc (1 / 2 : ℝ) * ‖fourierStieltjesReal μ_sc t‖
          ≤ (1 / 2 : ℝ) * μ_sc.variation.real Set.univ := by
            gcongr; exact norm_fourierStieltjesReal_le μ_sc t
        _ = 1 / 2 := by rw [hvar_univ, mul_one]
    intro h0
    have heq : fourierStieltjesReal a.toMeasure t =
        1 + (1 / 2 : ℂ) * fourierStieltjesReal μ_sc t := by
      simp [a, fourierStieltjesReal_add, fourierStieltjesReal_smul]
    rw [heq] at h0
    have hnorm1 : ‖(1 / 2 : ℂ) * fourierStieltjesReal μ_sc t‖ = 1 := by
      have : (1 / 2 : ℂ) * fourierStieltjesReal μ_sc t = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    linarith
  have hdom : (a.toMeasure.singularContinuousPart volume).variation.real Set.univ <
      ⨅ t : ℝ, ‖fourierStieltjesReal a.toMeasure.discretePart t‖ := by
    rw [hparts.2.2, hparts.1]
    have hsc_norm : a_sc.variation.real Set.univ = 1 / 2 := by
      simp [a_sc, VectorMeasure.variation_smul, measureReal_def, hvar, measure_univ]
    have hdisc_inf : (⨅ t : ℝ, ‖fourierStieltjesReal a_d t‖) = 1 := by
      simp [a_d, fourierStieltjesReal_dirac]
    rw [hsc_norm, hdisc_inf]
    norm_num
  exact ⟨μ_sc, hsc, hvar_univ, ConvMeasureAlgebra.isUnit_of_dominated_singular hne hdom⟩

namespace ConvMeasureAlgebra

/-- **Non-invertibility witness**: `dirac 0 1 - dirac 1 1` is not a unit in `ConvMeasureAlgebra ℝ`
because its Fourier–Stieltjes transform vanishes at `t = 0`. -/
theorem not_isUnit_one_sub_dirac_one :
    ¬ IsUnit (dirac (0 : ℝ) 1 - dirac (1 : ℝ) 1) := by
  intro hu
  have h0 : fourierStieltjesAlgHom 0 (dirac (0 : ℝ) 1 - dirac (1 : ℝ) 1) = 0 := by
    simp [fourierStieltjesAlgHom_apply]
  have hunit : IsUnit (fourierStieltjesAlgHom 0 (dirac (0 : ℝ) 1 - dirac (1 : ℝ) 1)) :=
    hu.map (fourierStieltjesAlgHom 0)
  rw [h0] at hunit
  exact not_isUnit_zero hunit

/-- **Sharpness of non-vanishing**: there exists `a : ConvMeasureAlgebra ℝ` satisfying the strict
singular-domination bound `‖μ_sc‖ < ⨅ t, ‖fourierStieltjesReal a.toMeasure.discretePart t‖` (with
`0 < 1`) which fails to be a unit because its Fourier–Stieltjes transform vanishes at `0`. -/
theorem exists_not_isUnit_dominated_singular_vanishing :
    ∃ a : ConvMeasureAlgebra ℝ,
      (a.toMeasure.singularContinuousPart volume).variation.real Set.univ <
        ⨅ t : ℝ, ‖fourierStieltjesReal a.toMeasure.discretePart t‖ ∧
      ¬ IsUnit a := by
  let g : ℝ → ℂ := Set.indicator (Set.Ioo (0 : ℝ) 1) 1
  have hg : Integrable g volume :=
    (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ∞)).integrable_indicator
      measurableSet_Ioo
  let a : ConvMeasureAlgebra ℝ := dirac 0 1 - ofIntegrable g
  have ha_d : IsPurelyAtomicComplexMeasure (VectorMeasure.dirac (0 : ℝ) 1) := by
    rw [isPurelyAtomicComplexMeasure_iff]
    refine ⟨{0}, Set.countable_singleton 0, ?_⟩
    simp [VectorMeasure.variation_dirac]
  have ha_a : IsAbsContComplexMeasure (-(volume.withDensityᵥ g)) := by
    rw [← toMeasure_ofIntegrable g, ← toMeasure_neg]
    refine (mem_range_lpToConvMeasureAlgebra_iff (-ofIntegrable g)).mp ⟨-hg.toL1 g, ?_⟩
    rw [map_neg, lpToConvMeasureAlgebra_apply]
    congr 1
    exact toMeasure_injective (by
      simpa only [toMeasure_ofIntegrable] using WithDensityᵥEq.congr_ae hg.coeFn_toL1)
  have hsc_0 : IsSingularContinuousComplexMeasure (0 : ComplexMeasure ℝ) := by
    rw [isSingularContinuousComplexMeasure_iff]
    exact ⟨VectorMeasure.MutuallySingular.zero_left,
      (isDiffuseComplexMeasure_iff _).mpr fun _ ↦ rfl⟩
  have hparts := ComplexMeasure.eq_three_part_of_lebesgue_atomic
    (μ := a.toMeasure) (μ_d := VectorMeasure.dirac 0 1) (μ_a := -(volume.withDensityᵥ g))
    (μ_sc := 0) (by simp [a, sub_eq_add_neg]) ha_d ha_a hsc_0
  refine ⟨a, ?_, ?_⟩
  · rw [hparts.2.2, hparts.1]
    simp [fourierStieltjesReal_dirac]
  · intro hu
    have h0 : fourierStieltjesAlgHom 0 a = 0 := by
      have hof : fourierStieltjesReal (volume.withDensityᵥ g) 0 = 1 := by
        rw [← toMeasure_ofIntegrable g, fourierStieltjesReal_ofIntegrable hg 0]
        simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, g]
        rw [show (Set.Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℂ) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) from rfl]
        rw [integral_indicator_const (1 : ℂ) measurableSet_Ioo, Complex.real_smul,
          Real.volume_real_Ioo]
        norm_num
      rw [fourierStieltjesAlgHom_apply]
      simp only [a, toMeasure_sub, toMeasure_dirac, toMeasure_ofIntegrable]
      rw [fourierStieltjesReal_sub, fourierStieltjesReal_dirac, hof]
      simp
    have hunit : IsUnit (fourierStieltjesAlgHom 0 a) := hu.map (fourierStieltjesAlgHom 0)
    rw [h0] at hunit
    exact not_isUnit_zero hunit

end ConvMeasureAlgebra

end MeasureTheory
