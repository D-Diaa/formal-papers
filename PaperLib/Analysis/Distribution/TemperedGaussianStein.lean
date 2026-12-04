module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Density
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Tempered Polynomial-Growth Functionals, Schwartz Gaussian Densities, and Distributional Stein

This module connects measurable functions of polynomial growth on finite-dimensional normed spaces
with tempered distributions, constructs the non-degenerate centered multivariate Gaussian density
and the 1D Gaussian density as Schwartz functions, and proves multivariate and linear-image
distributional Stein identities together with smooth and one-dimensional specializations.

## Main declarations

* `ProbabilityTheory.HasPolynomialGrowth.integrable_schwartzMap`: integrability of `φ x • f x`
  against `volume` for a Schwartz function `φ` and measurable polynomial-growth map `f`.
* `ProbabilityTheory.HasPolynomialGrowth.toRealTemperedFunctional`,
  `ProbabilityTheory.HasPolynomialGrowth.toTemperedDistribution`,
  `ProbabilityTheory.HasPolynomialGrowth.toComplexTemperedDistribution`: canonical continuous
  linear functionals on `𝓢(E, ℝ)` and tempered distributions in `𝓢'(E, F)` / `𝓢'(E, ℂ)`.
* `ProbabilityTheory.polyGrowthTemperedDeriv`: distributional directional derivative of a
  measurable polynomial-growth real function as a continuous linear functional on `𝓢(E, ℝ)`.
* `SchwartzMap.gaussianDensitySchwartz`, `SchwartzMap.gaussianDensitySchwartzComplex`,
  `SchwartzMap.gaussianPDFRealSchwartz`: non-degenerate centered multivariate and 1D Gaussian
  densities in Schwartz space, together with their directional derivatives.
* `ProbabilityTheory.integral_coord_mul_eq_matrix_mul_temperedDeriv_gaussian`,
  `ProbabilityTheory.integral_coord_mul_eq_matrix_mul_complexTemperedDeriv_gaussian`,
  `ProbabilityTheory.integral_coord_mul_eq_matrix_mul_integral_fderiv_gaussian`: multivariate
  distributional and `ContDiff ℝ 1` Gaussian Stein identities.
* `ProbabilityTheory.integral_mul_eq_var_mul_temperedDeriv_gaussianReal`,
  `ProbabilityTheory.integral_mul_eq_var_mul_integral_deriv_gaussianReal_of_contDiff`: 1D
  specializations on `gaussianReal 0 v`.
* `ProbabilityTheory.integral_coord_mul_comp_linear_eq_matrix_mul_temperedDeriv_gaussian`,
  `ProbabilityTheory.integral_coord_mul_comp_linear_eq_matrix_mul_integral_fderiv_gaussian`:
  Gaussian linear-image Stein reduction via conditional orthogonal residual decomposition.
* `TemperedDistribution.lineDerivOp_toComplexTemperedDistribution_apply`,
  `TemperedDistribution.smulLeftCLM_coord_toComplexTemperedDistribution_gaussian`:
  `TemperedDistribution` pairing and coordinate-multiplication Stein identities.
* `ProbabilityTheory.witnessCov2_posDef`, `ProbabilityTheory.witnessQuad_stein_gaussian`,
  `ProbabilityTheory.witnessLinear_stein_gaussian`: concrete `2 × 2` non-diagonal witnesses.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Matrix ProbabilityTheory SchwartzMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap

namespace ProbabilityTheory

/-! ### Polynomial-Growth Maps as Tempered Functionals and Distributions -/

section PolynomialGrowthClosure

/-- Lifting a real-valued polynomial-growth function to `ℂ` preserves
`ProbabilityTheory.HasPolynomialGrowth`. -/
theorem HasPolynomialGrowth.ofReal {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : HasPolynomialGrowth f) : HasPolynomialGrowth (fun x ↦ (f x : ℂ)) := by
  rw [hasPolynomialGrowth_iff] at hf ⊢
  obtain ⟨C, k, hC, hb⟩ := hf
  exact ⟨C, k, hC, fun x ↦ by simpa [Complex.norm_real] using hb x⟩

/-- Precomposing a polynomial-growth map with a continuous linear map preserves
`ProbabilityTheory.HasPolynomialGrowth`. -/
theorem HasPolynomialGrowth.comp_clm {E D F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup F'] [NormedSpace ℝ E] [NormedSpace ℝ D]
    (L : E →L[ℝ] D) {f : D → F'} (hf : HasPolynomialGrowth f) :
    HasPolynomialGrowth (fun x ↦ f (L x)) := by
  rw [hasPolynomialGrowth_iff] at hf ⊢
  obtain ⟨C, k, hC, hb⟩ := hf
  refine ⟨C * (1 + ‖L‖ ^ k), k, by positivity, fun x ↦ ?_⟩
  have hL : ‖L x‖ ^ k ≤ ‖L‖ ^ k * ‖x‖ ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) k
  have h1 : 1 + ‖L x‖ ^ k ≤ (1 + ‖L‖ ^ k) * (1 + ‖x‖ ^ k) := by
    nlinarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (norm_nonneg L) k]
  calc ‖f (L x)‖ ≤ C * (1 + ‖L x‖ ^ k) := hb (L x)
    _ ≤ C * ((1 + ‖L‖ ^ k) * (1 + ‖x‖ ^ k)) := mul_le_mul_of_nonneg_left h1 hC
    _ = C * (1 + ‖L‖ ^ k) * (1 + ‖x‖ ^ k) := (mul_assoc _ _ _).symm

/-- Every coordinate projection of a pi-valued polynomial-growth map has polynomial growth. -/
theorem HasPolynomialGrowth.eval_pi {E ι : Type*} {G : ι → Type*} [SeminormedAddCommGroup E]
    [Fintype ι] [∀ j, NormedAddCommGroup (G j)] {f : E → ∀ j, G j}
    (hf : HasPolynomialGrowth f) (j : ι) : HasPolynomialGrowth (fun x ↦ f x j) := by
  rw [hasPolynomialGrowth_iff] at hf ⊢
  obtain ⟨C, k, hC, hb⟩ := hf
  exact ⟨C, k, hC, fun x ↦ (norm_le_pi_norm (f x) j).trans (hb x)⟩

/-- Scalar multiplication by a real polynomial-growth function preserves
`ProbabilityTheory.HasPolynomialGrowth`. -/
theorem HasPolynomialGrowth.smul_real {E F' : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : E → ℝ} {f : E → F'}
    (hg : HasPolynomialGrowth g) (hf : HasPolynomialGrowth f) :
    HasPolynomialGrowth (fun x ↦ g x • f x) := by
  rw [hasPolynomialGrowth_iff] at hg hf ⊢
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := hg
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := hf
  refine ⟨4 * (C₁ * C₂), k₁ + k₂, by positivity, fun x ↦ ?_⟩
  have hpow : (1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂) ≤ 4 * (1 + ‖x‖ ^ (k₁ + k₂)) := by
    by_cases hx : ‖x‖ ≤ 1
    · have hm : (1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂) ≤ 2 * 2 := mul_le_mul
        (by linarith [pow_le_one₀ (norm_nonneg x) hx (n := k₁)])
        (by linarith [pow_le_one₀ (norm_nonneg x) hx (n := k₂)]) (by positivity) (by norm_num)
      linarith [pow_nonneg (norm_nonneg x) (k₁ + k₂)]
    · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
      have h1 : ‖x‖ ^ k₁ ≤ ‖x‖ ^ (k₁ + k₂) := pow_le_pow_right₀ hx1 (Nat.le_add_right k₁ k₂)
      have h2 : ‖x‖ ^ k₂ ≤ ‖x‖ ^ (k₁ + k₂) := pow_le_pow_right₀ hx1 (Nat.le_add_left k₂ k₁)
      have hprod : ‖x‖ ^ k₁ * ‖x‖ ^ k₂ = ‖x‖ ^ (k₁ + k₂) := (pow_add ‖x‖ k₁ k₂).symm
      calc (1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂)
          = 1 + ‖x‖ ^ k₁ + ‖x‖ ^ k₂ + ‖x‖ ^ (k₁ + k₂) := by rw [← hprod]; ring
        _ ≤ 4 * (1 + ‖x‖ ^ (k₁ + k₂)) := by linarith [pow_nonneg (norm_nonneg x) (k₁ + k₂)]
  rw [norm_smul]
  calc ‖g x‖ * ‖f x‖ ≤ C₁ * (1 + ‖x‖ ^ k₁) * (C₂ * (1 + ‖x‖ ^ k₂)) :=
        mul_le_mul (hb₁ x) (hb₂ x) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂)) := by ring
    _ ≤ C₁ * C₂ * (4 * (1 + ‖x‖ ^ (k₁ + k₂))) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₁ hC₂)
    _ = 4 * (C₁ * C₂) * (1 + ‖x‖ ^ (k₁ + k₂)) := by ring

/-- Multiplying a real polynomial-growth function on `EuclideanSpace ℝ ι` by a coordinate `x i`
preserves `ProbabilityTheory.HasPolynomialGrowth`. -/
theorem HasPolynomialGrowth.coord_mul {ι : Type*} [Fintype ι] (i : ι)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : HasPolynomialGrowth f) :
    HasPolynomialGrowth (fun x : EuclideanSpace ℝ ι ↦ x i * f x) := by
  have hcoord : HasPolynomialGrowth (fun x : EuclideanSpace ℝ ι ↦ x i) :=
    ⟨1, 1, zero_le_one, fun x ↦ by
      rw [pow_one, one_mul, Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans (by linarith)⟩
  simpa only [smul_eq_mul] using hcoord.smul_real hf

/-- Every function of temperate growth in the sense of `Function.HasTemperateGrowth` satisfies
`ProbabilityTheory.HasPolynomialGrowth`. -/
theorem HasPolynomialGrowth.of_hasTemperateGrowth {E F' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E → F'}
    (hf : f.HasTemperateGrowth) : HasPolynomialGrowth f := by
  obtain ⟨k, C, hC, h⟩ := hf.norm_iteratedFDeriv_le_uniform 0
  refine ⟨C * 2 ^ k, k, by positivity, fun x ↦ ?_⟩
  have h0 : ‖f x‖ ≤ C * (1 + ‖x‖) ^ k := by
    simpa [norm_iteratedFDeriv_zero] using h 0 le_rfl x
  have hpow : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    calc (1 + ‖x‖) ^ k ≤ (2 * max 1 ‖x‖) ^ k := by
          gcongr; linarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖]
      _ = 2 ^ k * (max 1 ‖x‖) ^ k := mul_pow 2 _ k
      _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_cases (1 : ℝ) ‖x‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
          · simp [pow_nonneg (norm_nonneg x) k]
          · linarith
  calc ‖f x‖ ≤ C * (1 + ‖x‖) ^ k := h0
    _ ≤ C * (2 ^ k * (1 + ‖x‖ ^ k)) := mul_le_mul_of_nonneg_left hpow hC
    _ = C * 2 ^ k * (1 + ‖x‖ ^ k) := (mul_assoc _ _ _).symm

end PolynomialGrowthClosure

section SchwartzIntegrability

/-- For any temperate-growth measure `μ` on a finite-dimensional real normed space `E`, pairing
a Schwartz function `φ : 𝓢(E, 𝕜)` with an `AEStronglyMeasurable` polynomial-growth map
`f : E → F` yields a `μ`-integrable function `x ↦ φ x • f x`. -/
theorem HasPolynomialGrowth.integrable_schwartzMap_measure {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (μ : Measure E) [μ.HasTemperateGrowth] {f : E → F}
    (hf_meas : AEStronglyMeasurable f μ) (hf_poly : HasPolynomialGrowth f) (φ : 𝓢(E, 𝕜)) :
    Integrable (fun x ↦ φ x • f x) μ := by
  obtain ⟨C, k, hC, hb⟩ := hf_poly
  have hdom : Integrable (fun x ↦ C * (‖φ x‖ + ‖x‖ ^ k * ‖φ x‖)) μ :=
    (((φ.integrable (μ := μ)).norm).add (φ.integrable_pow_mul μ k)).const_mul C
  refine hdom.mono' (φ.continuous.aestronglyMeasurable.smul hf_meas) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul]
  have h1 : ‖f x‖ ≤ C * (1 + ‖x‖ ^ k) := hb x
  calc ‖φ x‖ * ‖f x‖ ≤ ‖φ x‖ * (C * (1 + ‖x‖ ^ k)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = C * (‖φ x‖ + ‖x‖ ^ k * ‖φ x‖) := by ring

/-- Pairing a Schwartz function `φ : 𝓢(E, 𝕜)` with a `volume`-`AEStronglyMeasurable`
polynomial-growth map `f : E → F` is integrable with respect to `volume`. -/
theorem HasPolynomialGrowth.integrable_schwartzMap {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume (α := E)).HasTemperateGrowth] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (φ : 𝓢(E, 𝕜)) :
    Integrable (fun x ↦ φ x • f x) volume :=
  hf_poly.integrable_schwartzMap_measure volume hf_meas φ

/-- Scalar-multiplication variant of
`ProbabilityTheory.HasPolynomialGrowth.integrable_schwartzMap` for `𝕜`-valued Schwartz functions
and `𝕜`-valued polynomial-growth maps. -/
theorem HasPolynomialGrowth.integrable_schwartzMap_mul {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume (α := E)).HasTemperateGrowth] {f : E → 𝕜}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (φ : 𝓢(E, 𝕜)) :
    Integrable (fun x ↦ φ x * f x) volume := by
  simpa only [smul_eq_mul] using hf_poly.integrable_schwartzMap hf_meas φ

/-- Every `μ`-`AEStronglyMeasurable` map of polynomial growth on a finite-dimensional real normed
space `E` is integrable with respect to any Gaussian measure `μ` on `E`. -/
theorem IsGaussian.integrable_of_hasPolynomialGrowth {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] (μ : Measure E) [IsGaussian μ] {f : E → F}
    (hf_meas : AEStronglyMeasurable f μ) (hf_poly : HasPolynomialGrowth f) : Integrable f μ := by
  obtain ⟨C, k, hC, hb⟩ := hf_poly
  have hpow : Integrable (fun x : E ↦ ‖x‖ ^ k) μ := by
    simpa using (IsGaussian.memLp_id μ k (ENNReal.natCast_ne_top k)).integrable_norm_pow'
  exact (((integrable_const (1 : ℝ)).add hpow).const_mul C).mono' hf_meas (ae_of_all _ hb)

end SchwartzIntegrability

section TemperedFunctionals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume (α := E)).HasTemperateGrowth]

private lemma norm_integral_mul_polyGrowth_le {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    {f : E → F} (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) :
    ∃ (s : Finset (ℕ × ℕ)) (M : ℝ), 0 ≤ M ∧ ∀ φ : 𝓢(E, 𝕜),
      ‖∫ x, φ x • f x‖ ≤ M * s.sup (schwartzSeminormFamily 𝕜 E 𝕜) φ := by
  have ⟨C, k, hC, hb⟩ := hf_poly
  have hvol : (volume (α := E)).HasTemperateGrowth := inferInstance
  obtain ⟨n, hn⟩ := hvol.exists_integrable
  let m : ℕ × ℕ := (k + n, 0)
  let I : ℝ := ∫ x : E, (1 + ‖x‖) ^ (-(n : ℝ))
  have hI : 0 ≤ I := integral_nonneg fun x ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨Finset.Iic m, 2 * C * 2 ^ (k + n) * I, by positivity, fun φ ↦ ?_⟩
  let S : ℝ := (Finset.Iic m).sup (schwartzSeminormFamily 𝕜 E 𝕜) φ
  have hpt : ∀ x : E,
      ‖φ x • f x‖ ≤ (2 * C * 2 ^ (k + n) * S) * (1 + ‖x‖) ^ (-(n : ℝ)) := fun x ↦ by
    have hx1 : 0 < 1 + ‖x‖ := by positivity
    have hk : 1 + ‖x‖ ^ k ≤ 2 * (1 + ‖x‖) ^ k := by
      have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
      have h2 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
        pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
      linarith
    have hsemi : (1 + ‖x‖) ^ (k + n) * ‖φ x‖ ≤ 2 ^ (k + n) * S := by
      have hsup : (Finset.Iic m).sup (fun p ↦ SchwartzMap.seminorm 𝕜 p.1 p.2) =
          (Finset.Iic m).sup (schwartzSeminormFamily 𝕜 E 𝕜) :=
        Finset.sup_congr rfl fun ⟨a, b⟩ _ ↦ (schwartzSeminormFamily_apply 𝕜 E 𝕜 a b).symm
      simpa [S, m, norm_iteratedFDeriv_zero, hsup] using
        φ.one_add_le_sup_seminorm_apply (𝕜 := 𝕜) (m := m) le_rfl le_rfl x
    have hsplit : (1 + ‖x‖) ^ k = (1 + ‖x‖) ^ (-(n : ℝ)) * (1 + ‖x‖) ^ (k + n) := by
      rw [Real.rpow_neg hx1.le, Real.rpow_natCast, pow_add]
      field_simp
    rw [norm_smul]
    calc ‖φ x‖ * ‖f x‖ ≤ ‖φ x‖ * (C * (1 + ‖x‖ ^ k)) :=
          mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
      _ ≤ ‖φ x‖ * (C * (2 * (1 + ‖x‖) ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hC) (norm_nonneg _)
      _ = 2 * C * (1 + ‖x‖) ^ (-(n : ℝ)) * ((1 + ‖x‖) ^ (k + n) * ‖φ x‖) := by
          rw [hsplit]; ring
      _ ≤ 2 * C * (1 + ‖x‖) ^ (-(n : ℝ)) * (2 ^ (k + n) * S) :=
          mul_le_mul_of_nonneg_left hsemi
            (mul_nonneg (mul_nonneg zero_le_two hC) (Real.rpow_nonneg hx1.le _))
      _ = (2 * C * 2 ^ (k + n) * S) * (1 + ‖x‖) ^ (-(n : ℝ)) := by ring
  have hint_norm : Integrable (fun x ↦ ‖φ x • f x‖) volume :=
    (HasPolynomialGrowth.integrable_schwartzMap hf_meas hf_poly φ).norm
  calc ‖∫ x, φ x • f x‖ ≤ ∫ x, ‖φ x • f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (2 * C * 2 ^ (k + n) * S) * (1 + ‖x‖) ^ (-(n : ℝ)) :=
        integral_mono hint_norm (hn.const_mul _) hpt
    _ = (2 * C * 2 ^ (k + n) * I) * S := by rw [integral_const_mul]; ring

/-- Continuous `ℝ`-linear functional `φ ↦ ∫ x, φ x * f x` on `𝓢(E, ℝ)` induced by a measurable
polynomial-growth function `f : E → ℝ`. -/
def HasPolynomialGrowth.toRealTemperedFunctional (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) :
    𝓢(E, ℝ) →L[ℝ] ℝ :=
  SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℝ) (σ := RingHom.id ℝ)
    (fun φ ↦ ∫ x, φ x * f x)
    (fun φ ψ ↦ by
      have h1 := hf_poly.integrable_schwartzMap_mul hf_meas φ
      have h2 := hf_poly.integrable_schwartzMap_mul hf_meas ψ
      simpa only [add_apply, add_mul] using integral_add h1 h2)
    (fun c φ ↦ by
      simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply])
    (by simpa only [smul_eq_mul] using norm_integral_mul_polyGrowth_le (𝕜 := ℝ) hf_meas hf_poly)

/-- Function-level definitional equation for
`ProbabilityTheory.HasPolynomialGrowth.toRealTemperedFunctional`. -/
theorem HasPolynomialGrowth.toRealTemperedFunctional_def (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) :
    ⇑(HasPolynomialGrowth.toRealTemperedFunctional f hf_meas hf_poly) =
      fun φ ↦ ∫ x, φ x * f x := by rfl

/-- Evaluation of `ProbabilityTheory.HasPolynomialGrowth.toRealTemperedFunctional` on a real
Schwartz function `φ : 𝓢(E, ℝ)`. -/
@[simp, grind =]
theorem HasPolynomialGrowth.toRealTemperedFunctional_apply (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f)
    (φ : 𝓢(E, ℝ)) :
    HasPolynomialGrowth.toRealTemperedFunctional f hf_meas hf_poly φ = ∫ x, φ x * f x := by rfl

/-- Almost-everywhere congruence for
`ProbabilityTheory.HasPolynomialGrowth.toRealTemperedFunctional`. -/
theorem HasPolynomialGrowth.toRealTemperedFunctional_congr {f g : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f)
    (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g)
    (hfg : f =ᵐ[volume] g) :
    HasPolynomialGrowth.toRealTemperedFunctional f hf_meas hf_poly =
      HasPolynomialGrowth.toRealTemperedFunctional g hg_meas hg_poly := by
  ext φ
  simp only [toRealTemperedFunctional_apply]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with x hx
  rw [hx]

/-- Tempered distribution `φ ↦ ∫ x, φ x • f x` in `𝓢'(E, F)` induced by a measurable
polynomial-growth map `f : E → F` into a complex normed space `F`. -/
def HasPolynomialGrowth.toTemperedDistribution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    (f : E → F) (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) :
    𝓢'(E, F) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ <|
    SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
      (fun φ ↦ ∫ x, φ x • f x)
      (fun φ ψ ↦ by
        have h1 := HasPolynomialGrowth.integrable_schwartzMap hf_meas hf_poly φ
        have h2 := HasPolynomialGrowth.integrable_schwartzMap hf_meas hf_poly ψ
        simpa only [add_apply, add_smul] using integral_add h1 h2)
      (fun c φ ↦ by
        simp only [smul_apply, smul_eq_mul, ← smul_smul, integral_smul, RingHom.id_apply])
      (norm_integral_mul_polyGrowth_le (𝕜 := ℂ) hf_meas hf_poly)

/-- Function-level definitional equation for
`ProbabilityTheory.HasPolynomialGrowth.toTemperedDistribution`. -/
theorem HasPolynomialGrowth.toTemperedDistribution_def {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    (f : E → F) (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) :
    ⇑(HasPolynomialGrowth.toTemperedDistribution f hf_meas hf_poly) =
      fun φ ↦ ∫ x, φ x • f x := by rfl

/-- Evaluation of `ProbabilityTheory.HasPolynomialGrowth.toTemperedDistribution` on
`φ : 𝓢(E, ℂ)`. -/
@[simp, grind =]
theorem HasPolynomialGrowth.toTemperedDistribution_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    (f : E → F) (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f)
    (φ : 𝓢(E, ℂ)) :
    HasPolynomialGrowth.toTemperedDistribution f hf_meas hf_poly φ = ∫ x, φ x • f x := by rfl

/-- Complex tempered distribution `𝓢'(E, ℂ)` induced by a measurable real-valued polynomial-growth
function `f : E → ℝ` via `x ↦ (f x : ℂ)`. -/
def HasPolynomialGrowth.toComplexTemperedDistribution (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) : 𝓢'(E, ℂ) :=
  HasPolynomialGrowth.toTemperedDistribution (fun x ↦ (f x : ℂ))
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas) hf_poly.ofReal

/-- Definitional unfolding of
`ProbabilityTheory.HasPolynomialGrowth.toComplexTemperedDistribution`. -/
theorem HasPolynomialGrowth.toComplexTemperedDistribution_def (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) :
    HasPolynomialGrowth.toComplexTemperedDistribution f hf_meas hf_poly =
      HasPolynomialGrowth.toTemperedDistribution (fun x ↦ (f x : ℂ))
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas) hf_poly.ofReal := by rfl

/-- Evaluation of `ProbabilityTheory.HasPolynomialGrowth.toComplexTemperedDistribution` on
`φ : 𝓢(E, ℂ)`. -/
@[simp, grind =]
theorem HasPolynomialGrowth.toComplexTemperedDistribution_apply (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (φ : 𝓢(E, ℂ)) :
    HasPolynomialGrowth.toComplexTemperedDistribution f hf_meas hf_poly φ =
      ∫ x, φ x * (f x : ℂ) := by rfl

/-- Pairing `HasPolynomialGrowth.toComplexTemperedDistribution f` with the complexification of a
real Schwartz function `φ : 𝓢(E, ℝ)` recovers the real functional. -/
theorem HasPolynomialGrowth.toComplexTemperedDistribution_postcomp_ofRealCLM (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (φ : 𝓢(E, ℝ)) :
    HasPolynomialGrowth.toComplexTemperedDistribution f hf_meas hf_poly
        (φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM) =
      (HasPolynomialGrowth.toRealTemperedFunctional f hf_meas hf_poly φ : ℂ) := by
  rw [toComplexTemperedDistribution_apply, toRealTemperedFunctional_apply,
    ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [SchwartzMap.postcompCLM_apply]

/-- Distributional directional derivative of a measurable polynomial-growth function `f : E → ℝ`
along `v : E`, as a continuous `ℝ`-linear functional `𝓢(E, ℝ) →L[ℝ] ℝ` given by
`φ ↦ -(T_f (∂_v φ)) = -∫ x, lineDeriv ℝ φ x v * f x`. -/
def polyGrowthTemperedDeriv (f : E → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (hf_poly : HasPolynomialGrowth f) (v : E) : 𝓢(E, ℝ) →L[ℝ] ℝ :=
  -(HasPolynomialGrowth.toRealTemperedFunctional f hf_meas hf_poly).comp
    (LineDeriv.lineDerivOpCLM ℝ 𝓢(E, ℝ) v)

/-- Definitional equation for `ProbabilityTheory.polyGrowthTemperedDeriv`. -/
theorem polyGrowthTemperedDeriv_def (f : E → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (hf_poly : HasPolynomialGrowth f) (v : E) :
    polyGrowthTemperedDeriv f hf_meas hf_poly v =
      -(HasPolynomialGrowth.toRealTemperedFunctional f hf_meas hf_poly).comp
        (LineDeriv.lineDerivOpCLM ℝ 𝓢(E, ℝ) v) := by rfl

/-- Adjoint formula `polyGrowthTemperedDeriv f ... v φ = -(T_f (∂_{v} φ))`. -/
theorem polyGrowthTemperedDeriv_eq_neg_apply (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (v : E)
    (φ : 𝓢(E, ℝ)) :
    polyGrowthTemperedDeriv f hf_meas hf_poly v φ =
      -(HasPolynomialGrowth.toRealTemperedFunctional f hf_meas hf_poly (∂_{v} φ)) := by rfl

/-- Integral evaluation of `ProbabilityTheory.polyGrowthTemperedDeriv`. -/
@[simp, grind =]
theorem polyGrowthTemperedDeriv_apply (f : E → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (hf_poly : HasPolynomialGrowth f) (v : E) (φ : 𝓢(E, ℝ)) :
    polyGrowthTemperedDeriv f hf_meas hf_poly v φ =
      -∫ x, lineDeriv ℝ (φ : E → ℝ) x v * f x := by
  rw [polyGrowthTemperedDeriv_eq_neg_apply, HasPolynomialGrowth.toRealTemperedFunctional_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.lineDerivOp_apply]

/-- When `f` is differentiable and `x ↦ φ x * fderiv ℝ f x v` is integrable, the distributional
directional derivative agrees with pairing `φ` against `fderiv ℝ f · v`. -/
theorem polyGrowthTemperedDeriv_eq_integral_of_differentiable [(volume (α := E)).IsAddHaarMeasure]
    (f : E → ℝ) (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f)
    (hf_diff : Differentiable ℝ f) {v : E} {φ : 𝓢(E, ℝ)}
    (h_int : Integrable (fun x ↦ φ x * fderiv ℝ f x v) volume) :
    polyGrowthTemperedDeriv f hf_meas hf_poly v φ = ∫ x, φ x * fderiv ℝ f x v := by
  have h1 : Integrable (fun x ↦ fderiv ℝ (φ : E → ℝ) x v * f x) volume := by
    have hline : (fun x ↦ fderiv ℝ (φ : E → ℝ) x v * f x) = fun x ↦ (∂_{v} φ) x * f x := rfl
    rw [hline]
    exact hf_poly.integrable_schwartzMap_mul hf_meas (∂_{v} φ)
  have h2 : Integrable (fun x ↦ φ x * f x) volume :=
    hf_poly.integrable_schwartzMap_mul hf_meas φ
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) h1 h_int h2
    (fun x _ ↦ φ.differentiableAt) (fun x _ ↦ hf_diff x)
  have hline : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v * f x) =
      fun x ↦ fderiv ℝ (φ : E → ℝ) x v * f x := funext fun x ↦ by
    rw [φ.differentiableAt.lineDeriv_eq_fderiv]
  rw [polyGrowthTemperedDeriv_apply, integral_congr_ae (ae_of_all _ fun x ↦ congrFun hline x)]
  linarith

end TemperedFunctionals

end ProbabilityTheory

namespace TemperedDistribution

section PolyGrowthDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume (α := E)).HasTemperateGrowth]

/-- Evaluation of the `TemperedDistribution` directional derivative of
`ProbabilityTheory.HasPolynomialGrowth.toTemperedDistribution` on `φ : 𝓢(E, ℂ)`. -/
theorem lineDerivOp_toTemperedDistribution_of_hasPolynomialGrowth_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
    (f : E → F) (hf_meas : AEStronglyMeasurable f volume)
    (hf_poly : HasPolynomialGrowth f) (v : E) (φ : 𝓢(E, ℂ)) :
    (∂_{v} (HasPolynomialGrowth.toTemperedDistribution f hf_meas hf_poly)) φ =
      -∫ x, lineDeriv ℝ (φ : E → ℂ) x v • f x := by
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
    HasPolynomialGrowth.toTemperedDistribution_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.lineDerivOp_apply]

/-- Evaluation of the `TemperedDistribution` directional derivative
`∂_{v} (HasPolynomialGrowth.toComplexTemperedDistribution f ...)` on `φ : 𝓢(E, ℂ)`. -/
theorem lineDerivOp_toComplexTemperedDistribution_apply (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (v : E)
    (φ : 𝓢(E, ℂ)) :
    (∂_{v} (HasPolynomialGrowth.toComplexTemperedDistribution f hf_meas hf_poly)) φ =
      -∫ x, lineDeriv ℝ (φ : E → ℂ) x v * (f x : ℂ) := by
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
    HasPolynomialGrowth.toComplexTemperedDistribution_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.lineDerivOp_apply]

/-- Compatibility between `TemperedDistribution` directional differentiation of
`HasPolynomialGrowth.toComplexTemperedDistribution f` and `polyGrowthTemperedDeriv f` on
real Schwartz functions. -/
theorem lineDerivOp_toComplexTemperedDistribution_postcomp_ofRealCLM (f : E → ℝ)
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (v : E)
    (φ : 𝓢(E, ℝ)) :
    (∂_{v} (HasPolynomialGrowth.toComplexTemperedDistribution f hf_meas hf_poly))
        (φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM) =
      (polyGrowthTemperedDeriv f hf_meas hf_poly v φ : ℂ) := by
  have hcomm : ∂_{v} (φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM) =
      (∂_{v} φ).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM := by
    ext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hcoe : ((φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM : 𝓢(E, ℂ)) : E → ℂ) =
        Complex.ofRealCLM ∘ (φ : E → ℝ) := funext fun _ ↦ rfl
    rw [hcoe, (Complex.ofRealCLM.hasFDerivAt.comp x
      (φ.differentiableAt (x := x)).hasFDerivAt).fderiv]
    rfl
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, hcomm,
    HasPolynomialGrowth.toComplexTemperedDistribution_postcomp_ofRealCLM,
    polyGrowthTemperedDeriv_eq_neg_apply, Complex.ofReal_neg]

end PolyGrowthDeriv

end TemperedDistribution

/-! ### Multivariate and 1D Gaussian Densities in Schwartz Space -/

namespace SchwartzMap

section GaussianDensity

private lemma posDef_exists_pos_mul_norm_sq_le_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ ⟪x, B.toEuclideanLin x⟫ := by
  by_cases hne : Nonempty ι
  · let hBh := hB.isHermitian
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hBh.eigenvalues
    have hc : 0 < c :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hB.eigenvalues_pos i
    refine ⟨c, hc, fun x ↦ ?_⟩
    let b := hBh.eigenvectorBasis
    have hx : x = ∑ j : ι, b.repr x j • b j := by
      simpa [b.repr_apply_apply] using (b.sum_repr' x).symm
    have hinner : ⟪x, B.toEuclideanLin x⟫ = ∑ j : ι, hBh.eigenvalues j * (b.repr x j) ^ 2 := by
      conv_lhs => rw [hx]
      simpa [b, Real.norm_eq_abs, sq_abs] using
        hBh.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ b.repr x j)
    have h2 : ‖b.repr x‖ ^ 2 = ∑ j : ι, (b.repr x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hnorm : ‖x‖ ^ 2 = ∑ j : ι, (b.repr x j) ^ 2 := by rw [← h2, b.repr.norm_map]
    rw [hinner, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [Subsingleton.elim x 0]

private lemma hasTemperateGrowth_neg_half_inner_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) :
    (fun x : EuclideanSpace ℝ ι ↦
        ((-⟪x, K⁻¹.toEuclideanLin x⟫ / 2 : ℝ) : ℂ)).HasTemperateGrowth := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := K⁻¹.toEuclideanLin.toContinuousLinearMap
  have hinner : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, K⁻¹.toEuclideanLin x⟫).HasTemperateGrowth :=
    (innerSL ℝ).bilinear_hasTemperateGrowth
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).hasTemperateGrowth L.hasTemperateGrowth
  have hhalf :
      (fun x : EuclideanSpace ℝ ι ↦ -⟪x, K⁻¹.toEuclideanLin x⟫ / 2).HasTemperateGrowth := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ -⟪x, K⁻¹.toEuclideanLin x⟫ / 2) =
        fun x ↦ (-1 / 2 : ℝ) * ⟪x, K⁻¹.toEuclideanLin x⟫ := funext fun x ↦ by ring
    rw [heq]
    exact (Function.HasTemperateGrowth.const _).mul hinner
  exact Complex.hasTemperateGrowth_ofReal.comp hhalf

private lemma gaussianExp_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ ι,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n
        (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-⟪y, K⁻¹.toEuclideanLin y⟫ / 2)) x‖ ≤ C := by
  obtain ⟨c, hc_pos, hc_bound⟩ := posDef_exists_pos_mul_norm_sq_le_inner hK.inv
  let f : EuclideanSpace ℝ ι → ℂ := fun y ↦ ((-⟪y, K⁻¹.toEuclideanLin y⟫ / 2 : ℝ) : ℂ)
  have hf : f.HasTemperateGrowth := hasTemperateGrowth_neg_half_inner_inv K
  obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform n
  let a : ℝ := c / 2
  have ha : 0 < a := by positivity
  let m : ℕ := k + k₁ * n
  refine ⟨‖Complex.reCLM‖ *
      (Nat.factorial n * (1 + C₁) ^ n * (Nat.factorial m / (a / 2) ^ m * Real.exp a)),
    fun x ↦ ?_⟩
  have hfx : ‖Complex.exp (f x)‖ ≤ Real.exp (-a * ‖x‖ ^ 2) := by
    rw [Complex.norm_exp, show (f x).re = -⟪x, K⁻¹.toEuclideanLin x⟫ / 2 by simp [f]]
    exact Real.exp_le_exp.mpr (by have hcx := hc_bound x; dsimp only [a]; linarith)
  have hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i f x‖ ≤ ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ i := fun i hi hin ↦ by
    calc ‖iteratedFDeriv ℝ i f x‖ ≤ C₁ * (1 + ‖x‖) ^ k₁ := h₁ i hin x
      _ ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by gcongr; simp
      _ ≤ _ := le_self_pow₀
          (one_le_mul_of_one_le_of_one_le (by simp [hC₁]) (one_le_pow₀ (by simp))) (by omega)
  have hcomp := norm_iteratedFDeriv_comp_le Complex.contDiff_exp hf.1 (mod_cast le_top) x
    (fun i _ ↦ (TauCeti.norm_iteratedFDeriv_real_cexp i (f x)).le) hD
  have hre_fun : (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-⟪y, K⁻¹.toEuclideanLin y⟫ / 2)) =
      ⇑Complex.reCLM ∘ (fun y ↦ Complex.exp (f y)) := funext fun y ↦
    (Complex.exp_ofReal_re (-⟪y, K⁻¹.toEuclideanLin y⟫ / 2)).symm
  have hre_le : ‖iteratedFDeriv ℝ n
      (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-⟪y, K⁻¹.toEuclideanLin y⟫ / 2)) x‖ ≤
      ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ n (fun y ↦ Complex.exp (f y)) x‖ := by
    rw [hre_fun]
    exact Complex.reCLM.norm_iteratedFDeriv_comp_left
      (Complex.contDiff_exp.comp hf.1).contDiffAt (mod_cast le_top)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n
          (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-⟪y, K⁻¹.toEuclideanLin y⟫ / 2)) x‖
      ≤ ‖x‖ ^ k * (‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ n (fun y ↦ Complex.exp (f y)) x‖) :=
        mul_le_mul_of_nonneg_left hre_le (pow_nonneg (norm_nonneg x) k)
    _ ≤ (1 + ‖x‖) ^ k * (‖Complex.reCLM‖ *
          (Nat.factorial n * Real.exp (-a * ‖x‖ ^ 2) * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ n)) := by
        gcongr
        · simp
        · exact hcomp.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfx (by positivity)) (by positivity))
    _ = ‖Complex.reCLM‖ *
          (Nat.factorial n * (1 + C₁) ^ n * ((1 + ‖x‖) ^ m * Real.exp (-a * ‖x‖ ^ 2))) := by
        simp only [m, mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ ‖Complex.reCLM‖ *
          (Nat.factorial n * (1 + C₁) ^ n * (Nat.factorial m / (a / 2) ^ m * Real.exp a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le ha m) (by positivity))
          (norm_nonneg _)

private lemma contDiff_gaussianExp {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-⟪y, K⁻¹.toEuclideanLin y⟫ / 2)) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := K⁻¹.toEuclideanLin.toContinuousLinearMap
  have hq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ ι ↦ ⟪x, L x⟫) :=
    (innerSL ℝ).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk L.contDiff)
  exact Real.contDiff_exp.comp (hq.neg.div_const 2)

/-- Non-degenerate centered multivariate Gaussian density
`x ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 K x` as a real Schwartz function. -/
def gaussianDensitySchwartz {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : K.PosDef) : 𝓢(EuclideanSpace ℝ ι, ℝ) where
  toFun := TauCeti.Probability.multivariateGaussianPDFReal 0 K
  smooth' := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simpa only [sub_zero] using contDiff_const.mul (contDiff_gaussianExp K)
  decay' k n := by
    let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * K.det ^ (-(1 : ℝ) / 2)
    obtain ⟨C, hC⟩ := gaussianExp_decay hK k n
    have hfun : TauCeti.Probability.multivariateGaussianPDFReal 0 K =
        c₀ • fun x : EuclideanSpace ℝ ι ↦ Real.exp (-⟪x, K⁻¹.toEuclideanLin x⟫ / 2) := by
      ext x
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
      simp only [sub_zero, Pi.smul_apply, smul_eq_mul, c₀]
    refine ⟨|c₀| * C, fun x ↦ ?_⟩
    rw [hfun, iteratedFDeriv_const_smul_apply
      ((contDiff_gaussianExp K).of_le (by simp)).contDiffAt, norm_smul, Real.norm_eq_abs]
    calc ‖x‖ ^ k * (|c₀| * ‖iteratedFDeriv ℝ n
            (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-⟪y, K⁻¹.toEuclideanLin y⟫ / 2)) x‖)
        = |c₀| * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n
            (fun y : EuclideanSpace ℝ ι ↦
              Real.exp (-⟪y, K⁻¹.toEuclideanLin y⟫ / 2)) x‖) := by ring
      _ ≤ |c₀| * C := mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c₀)

/-- Function-level definitional equation for `SchwartzMap.gaussianDensitySchwartz`. -/
theorem gaussianDensitySchwartz_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) :
    ⇑(gaussianDensitySchwartz hK) = TauCeti.Probability.multivariateGaussianPDFReal 0 K := by rfl

/-- Pointwise evaluation of `SchwartzMap.gaussianDensitySchwartz`. -/
@[simp, grind =]
theorem gaussianDensitySchwartz_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (x : EuclideanSpace ℝ ι) :
    gaussianDensitySchwartz hK x = TauCeti.Probability.multivariateGaussianPDFReal 0 K x := by rfl

/-- Positivity of `SchwartzMap.gaussianDensitySchwartz` everywhere. -/
theorem gaussianDensitySchwartz_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (x : EuclideanSpace ℝ ι) :
    0 < gaussianDensitySchwartz hK x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hK.det_pos 0 x

/-- Nonnegativity of `SchwartzMap.gaussianDensitySchwartz` everywhere. -/
theorem gaussianDensitySchwartz_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (x : EuclideanSpace ℝ ι) :
    0 ≤ gaussianDensitySchwartz hK x :=
  (gaussianDensitySchwartz_pos hK x).le

/-- Fréchet derivative formula for `SchwartzMap.gaussianDensitySchwartz`. -/
theorem hasFDerivAt_gaussianDensitySchwartz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (gaussianDensitySchwartz hK : EuclideanSpace ℝ ι → ℝ)
      ((-(gaussianDensitySchwartz hK x)) • (innerSL ℝ (K⁻¹.toEuclideanLin x))) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := K⁻¹.toEuclideanLin.toContinuousLinearMap
  have hsym : ∀ u v : EuclideanSpace ℝ ι, ⟪u, L v⟫ = ⟪v, L u⟫ := fun u v ↦ by
    have hadj : (K⁻¹.toEuclideanLin).adjoint = K⁻¹.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, show (K⁻¹)ᵀ = K⁻¹ from hK.inv.isHermitian.eq]
    calc ⟪u, L v⟫ = ⟪(K⁻¹.toEuclideanLin).adjoint u, v⟫ := (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪K⁻¹.toEuclideanLin u, v⟫ := by rw [hadj]
      _ = ⟪v, L u⟫ := real_inner_comm _ _
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y, L y⟫)
      ((2 : ℝ) • innerSL ℝ (L x)) x :=
    ((hasFDerivAt_id x).inner ℝ L.hasFDerivAt).congr_fderiv <| by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, id_eq]
      rw [hsym x v, real_inner_comm v (L x)]
      ring
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ -⟪y, L y⟫ / 2) (-innerSL ℝ (L x)) x := by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (-1 / 2 : ℝ) * ⟪y, L y⟫)
        (-innerSL ℝ (L x)) x :=
      (hinner.const_mul (-1 / 2 : ℝ)).congr_fderiv <| by ext v; simp [smul_eq_mul]; ring
    rwa [show (fun y : EuclideanSpace ℝ ι ↦ (-1 / 2 : ℝ) * ⟪y, L y⟫) =
        fun y ↦ -⟪y, L y⟫ / 2 from funext fun y ↦ by ring] at h
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * K.det ^ (-(1 : ℝ) / 2)
  have heq : (fun y : EuclideanSpace ℝ ι ↦ c₀ * Real.exp (-⟪y, L y⟫ / 2)) =
      (gaussianDensitySchwartz hK : EuclideanSpace ℝ ι → ℝ) := funext fun y ↦ by
    rw [gaussianDensitySchwartz_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp [c₀, L]
  rw [← heq]
  refine (hq.exp.const_mul c₀).congr_fderiv ?_
  ext v
  simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, L,
    LinearMap.coe_toContinuousLinearMap']
  ring

/-- Directional derivative of `SchwartzMap.gaussianDensitySchwartz` along `v`. -/
theorem lineDeriv_gaussianDensitySchwartz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (x v : EuclideanSpace ℝ ι) :
    lineDeriv ℝ (gaussianDensitySchwartz hK : EuclideanSpace ℝ ι → ℝ) x v =
      -(⟪v, K⁻¹.toEuclideanLin x⟫) * gaussianDensitySchwartz hK x := by
  rw [(hasFDerivAt_gaussianDensitySchwartz hK x).differentiableAt.lineDeriv_eq_fderiv,
    (hasFDerivAt_gaussianDensitySchwartz hK x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm]
  ring

/-- Pointwise evaluation of `∂_{v} (SchwartzMap.gaussianDensitySchwartz hK)`. -/
@[simp]
theorem lineDerivOp_gaussianDensitySchwartz_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (v x : EuclideanSpace ℝ ι) :
    (∂_{v} (gaussianDensitySchwartz hK)) x =
      -(⟪v, K⁻¹.toEuclideanLin x⟫) * gaussianDensitySchwartz hK x := by
  rw [SchwartzMap.lineDerivOp_apply, lineDeriv_gaussianDensitySchwartz]

/-- Matrix-weighted divergence identity for `SchwartzMap.gaussianDensitySchwartz`:
`∑ k, K i k * ∂_{e_k} ρ_K(x) = -x_i * ρ_K(x)`. -/
theorem sum_matrix_mul_lineDeriv_gaussianDensitySchwartz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (i : ι) (x : EuclideanSpace ℝ ι) :
    ∑ k : ι, K i k *
        lineDeriv ℝ (gaussianDensitySchwartz hK : EuclideanSpace ℝ ι → ℝ) x
          (EuclideanSpace.single k (1 : ℝ)) =
      -(x i) * gaussianDensitySchwartz hK x := by
  have hdot : ∀ k : ι, ⟪EuclideanSpace.single k (1 : ℝ), K⁻¹.toEuclideanLin x⟫ =
      (K⁻¹ *ᵥ x.ofLp) k := fun k ↦ by
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; rfl
  simp_rw [lineDeriv_gaussianDensitySchwartz, hdot]
  have hmul : ∑ k : ι, K i k * (-(K⁻¹ *ᵥ x.ofLp) k * gaussianDensitySchwartz hK x) =
      -(∑ k : ι, K i k * (K⁻¹ *ᵥ x.ofLp) k) * gaussianDensitySchwartz hK x := by
    calc ∑ k : ι, K i k * (-(K⁻¹ *ᵥ x.ofLp) k * gaussianDensitySchwartz hK x)
        = -(∑ k : ι, K i k * (K⁻¹ *ᵥ x.ofLp) k * gaussianDensitySchwartz hK x) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = -(∑ k : ι, K i k * (K⁻¹ *ᵥ x.ofLp) k) * gaussianDensitySchwartz hK x := by
          rw [← Finset.sum_mul, neg_mul]
  rw [hmul]
  congr 1
  have hrow : ∑ k : ι, K i k * (K⁻¹ *ᵥ x.ofLp) k = (K *ᵥ (K⁻¹ *ᵥ x.ofLp)) i := rfl
  rw [hrow, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hK.det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- Complex-valued centered multivariate Gaussian density as a Schwartz function. -/
def gaussianDensitySchwartzComplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  (gaussianDensitySchwartz hK).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM

/-- Definitional equation for `SchwartzMap.gaussianDensitySchwartzComplex`. -/
theorem gaussianDensitySchwartzComplex_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) :
    gaussianDensitySchwartzComplex hK =
      (gaussianDensitySchwartz hK).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM := by rfl

/-- Pointwise evaluation of `SchwartzMap.gaussianDensitySchwartzComplex`. -/
@[simp, grind =]
theorem gaussianDensitySchwartzComplex_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (x : EuclideanSpace ℝ ι) :
    gaussianDensitySchwartzComplex hK x =
      (TauCeti.Probability.multivariateGaussianPDFReal 0 K x : ℂ) := by rfl

private def finOneVarMatrix (v : ℝ≥0) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (v : ℝ)

private lemma finOneVarMatrix_posDef {v : ℝ≥0} (hv : v ≠ 0) : (finOneVarMatrix v).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i; fin_cases j; rfl
  · have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hcalc : star x ⬝ᵥ finOneVarMatrix v *ᵥ x = (v : ℝ) * (x 0) ^ 2 := by
      simp [finOneVarMatrix, dotProduct, Matrix.mulVec, sq]; ring
    rw [hcalc]
    exact mul_pos hvpos (sq_pos_of_ne_zero hx0)

/-- Non-degenerate 1D centered Gaussian density `gaussianPDFReal 0 v` as a real Schwartz function
on `ℝ`. -/
def gaussianPDFRealSchwartz {v : ℝ≥0} (hv : v ≠ 0) : 𝓢(ℝ, ℝ) :=
  compCLMOfContinuousLinearEquiv ℝ
    EuclideanSpace.finOneEquivReal.symm.toContinuousLinearEquiv
    (gaussianDensitySchwartz (finOneVarMatrix_posDef hv))

/-- Definitional equation for `SchwartzMap.gaussianPDFRealSchwartz`. -/
theorem gaussianPDFRealSchwartz_def {v : ℝ≥0} (hv : v ≠ 0) :
    ⇑(gaussianPDFRealSchwartz hv) = ProbabilityTheory.gaussianPDFReal 0 v := by
  ext t
  have hval : gaussianPDFRealSchwartz hv t =
      gaussianDensitySchwartz (finOneVarMatrix_posDef hv)
        (EuclideanSpace.finOneEquivReal.symm t) := by
    rw [gaussianPDFRealSchwartz, compCLMOfContinuousLinearEquiv_apply]; rfl
  rw [hval, gaussianDensitySchwartz_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero, ProbabilityTheory.gaussianPDFReal_def]
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hdet : (finOneVarMatrix v).det = (v : ℝ) := by simp [finOneVarMatrix]
  have hinv : (finOneVarMatrix v)⁻¹ = Matrix.of fun _ _ ↦ (v : ℝ)⁻¹ := by
    ext i j; fin_cases i; fin_cases j
    simp [finOneVarMatrix]
  have hinner : ⟪EuclideanSpace.finOneEquivReal.symm t,
      (finOneVarMatrix v)⁻¹.toEuclideanLin (EuclideanSpace.finOneEquivReal.symm t)⟫ =
      t ^ 2 / (v : ℝ) := by
    simp only [EuclideanSpace.finOneEquivReal_symm_apply, hinv, PiLp.inner_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      PiLp.single_apply, RCLike.inner_apply, conj_trivial]
    simp; ring
  have hpow : (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
      (finOneVarMatrix v).det ^ (-(1 : ℝ) / 2) =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    rw [Fintype.card_fin, hdet, Real.sqrt_mul (by positivity), mul_inv,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.rpow_neg hvpos.le]
    simp only [Nat.cast_one, neg_div, one_div]
  rw [hinner, hpow]; congr 2; ring

/-- Pointwise evaluation of `SchwartzMap.gaussianPDFRealSchwartz`. -/
@[simp, grind =]
theorem gaussianPDFRealSchwartz_apply {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    gaussianPDFRealSchwartz hv t = ProbabilityTheory.gaussianPDFReal 0 v t :=
  congrFun (gaussianPDFRealSchwartz_def hv) t

/-- Derivative of `SchwartzMap.gaussianPDFRealSchwartz` on `ℝ`. -/
theorem deriv_gaussianPDFRealSchwartz {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    deriv (gaussianPDFRealSchwartz hv) t = -(t / (v : ℝ)) * gaussianPDFRealSchwartz hv t := by
  have hfun : (gaussianPDFRealSchwartz hv : ℝ → ℝ) = ProbabilityTheory.gaussianPDFReal 0 v :=
    gaussianPDFRealSchwartz_def hv
  nth_rw 1 [hfun]
  rw [(TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v t).deriv, sub_zero,
    gaussianPDFRealSchwartz_apply]
  ring

/-- Pointwise evaluation of `∂_{(1 : ℝ)} (SchwartzMap.gaussianPDFRealSchwartz hv)`. -/
@[simp]
theorem lineDerivOp_gaussianPDFRealSchwartz_apply {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (∂_{(1 : ℝ)} (gaussianPDFRealSchwartz hv)) t =
      -(t / (v : ℝ)) * gaussianPDFRealSchwartz hv t := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv,
    deriv_gaussianPDFRealSchwartz]

end GaussianDensity

end SchwartzMap

/-! ### Multivariate, Smooth, 1D, and Linear-Image Distributional Stein Identities -/

namespace ProbabilityTheory

section MultivariateStein

private lemma integral_multivariateGaussian_eq_integral_schwartz {ι F : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Matrix ι ι ℝ} (hK : K.PosDef)
    (g : EuclideanSpace ℝ ι → F) :
    ∫ x, g x ∂(multivariateGaussian 0 K) =
      ∫ x, (SchwartzMap.gaussianDensitySchwartz hK x) • g x := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hK 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 K)
      (ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 K x)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
    SchwartzMap.gaussianDensitySchwartz_apply]

/-- **Scalar multivariate distributional Stein's lemma**: for `K : Matrix ι ι ℝ` positive definite
and a measurable polynomial-growth function `f : EuclideanSpace ℝ ι → ℝ`,
`∫ x, x i * f x ∂(multivariateGaussian 0 K) = ∑ k, K i k * (∂_{e_k} T_f)(ρ_K)`. -/
theorem integral_coord_mul_eq_matrix_mul_polyGrowthTemperedDeriv_gaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_poly : HasPolynomialGrowth f) (i : ι) :
    ∫ x, x i * f x ∂(multivariateGaussian 0 K) =
      ∑ k : ι, K i k * polyGrowthTemperedDeriv f hf_meas hf_poly
        (EuclideanSpace.single k (1 : ℝ)) (SchwartzMap.gaussianDensitySchwartz hK) := by
  rw [integral_multivariateGaussian_eq_integral_schwartz hK]
  have hpt : (fun x : EuclideanSpace ℝ ι ↦
        SchwartzMap.gaussianDensitySchwartz hK x • (x i * f x)) =
      fun x ↦ ∑ k : ι, K i k •
        (-(lineDeriv ℝ (SchwartzMap.gaussianDensitySchwartz hK :
          EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single k (1 : ℝ)) * f x)) := by
    ext x
    have hsum := SchwartzMap.sum_matrix_mul_lineDeriv_gaussianDensitySchwartz hK i x
    have h1 : SchwartzMap.gaussianDensitySchwartz hK x • (x i * f x) =
        -((-(x i) * SchwartzMap.gaussianDensitySchwartz hK x) * f x) := by
      rw [smul_eq_mul]; ring
    rw [h1, ← hsum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; ring
  rw [hpt, integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul, integral_neg, smul_eq_mul, polyGrowthTemperedDeriv_apply]
  · intro k _
    have hint := hf_poly.integrable_schwartzMap_mul hf_meas
      (∂_{EuclideanSpace.single k (1 : ℝ)} (SchwartzMap.gaussianDensitySchwartz hK))
    have hcongr : (fun x : EuclideanSpace ℝ ι ↦ K i k •
          (-(lineDeriv ℝ (SchwartzMap.gaussianDensitySchwartz hK :
            EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single k (1 : ℝ)) * f x))) =
        fun x ↦ (-K i k) • ((∂_{EuclideanSpace.single k (1 : ℝ)}
          (SchwartzMap.gaussianDensitySchwartz hK)) x * f x) := funext fun x ↦ by
      rw [SchwartzMap.lineDerivOp_apply, smul_eq_mul, smul_eq_mul]; ring
    rw [hcongr]
    exact hint.smul (-K i k)

/-- **Multivariate distributional Stein's lemma** for vector-valued observables: for `K` positive
definite and `f : EuclideanSpace ℝ ι → (κ → ℝ)` measurable of polynomial growth,
`∫ x, x i * f x j ∂(multivariateGaussian 0 K)` equals `∑ k, K i k * (∂_{e_k} T_{f_j})(ρ_K)`. -/
theorem integral_coord_mul_eq_matrix_mul_temperedDeriv_gaussian {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {f : EuclideanSpace ℝ ι → (κ → ℝ)} (hf_meas : AEStronglyMeasurable f volume)
    (hf_poly : HasPolynomialGrowth f) (i : ι) (j : κ) :
    ∫ x, x i * f x j ∂(multivariateGaussian 0 K) =
      ∑ k : ι, K i k * (-(HasPolynomialGrowth.toRealTemperedFunctional (fun x ↦ f x j)
        ((continuous_apply j).comp_aestronglyMeasurable hf_meas) (hf_poly.eval_pi j)
        (LineDeriv.lineDerivOpCLM ℝ 𝓢(EuclideanSpace ℝ ι, ℝ) (EuclideanSpace.single k (1 : ℝ))
          (SchwartzMap.gaussianDensitySchwartz hK)))) := by
  simpa only [polyGrowthTemperedDeriv_def, neg_apply,
    ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply] using
    integral_coord_mul_eq_matrix_mul_polyGrowthTemperedDeriv_gaussian hK
      ((continuous_apply j).comp_aestronglyMeasurable hf_meas) (hf_poly.eval_pi j) i

/-- **Complex tempered-distribution form of multivariate Gaussian Stein's lemma**. -/
theorem integral_coord_mul_eq_matrix_mul_complexTemperedDeriv_gaussian {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {f : EuclideanSpace ℝ ι → (κ → ℝ)} (hf_meas : AEStronglyMeasurable f volume)
    (hf_poly : HasPolynomialGrowth f) (i : ι) (j : κ) :
    ((∫ x, x i * f x j ∂(multivariateGaussian 0 K) : ℝ) : ℂ) =
      ∑ k : ι, (K i k : ℂ) *
        (∂_{EuclideanSpace.single k (1 : ℝ)}
          (HasPolynomialGrowth.toComplexTemperedDistribution (fun x ↦ f x j)
            ((continuous_apply j).comp_aestronglyMeasurable hf_meas) (hf_poly.eval_pi j)))
          (SchwartzMap.gaussianDensitySchwartzComplex hK) := by
  have hreal := integral_coord_mul_eq_matrix_mul_polyGrowthTemperedDeriv_gaussian hK
    ((continuous_apply j).comp_aestronglyMeasurable hf_meas) (hf_poly.eval_pi j) i
  rw [hreal, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_mul, SchwartzMap.gaussianDensitySchwartzComplex_def,
    TemperedDistribution.lineDerivOp_toComplexTemperedDistribution_postcomp_ofRealCLM]

private lemma hasPolynomialGrowth_fderiv_eval {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hdg : HasPolynomialGrowth (fderiv ℝ g)) (v : E) :
    HasPolynomialGrowth (fun y ↦ fderiv ℝ g y v) := by
  obtain ⟨M, d, hM, hb⟩ := hdg
  refine ⟨M * ‖v‖, d, by positivity, fun y ↦ ?_⟩
  calc ‖fderiv ℝ g y v‖ ≤ ‖fderiv ℝ g y‖ * ‖v‖ := (fderiv ℝ g y).le_opNorm v
    _ ≤ M * (1 + ‖y‖ ^ d) * ‖v‖ := mul_le_mul_of_nonneg_right (hb y) (norm_nonneg v)
    _ = M * ‖v‖ * (1 + ‖y‖ ^ d) := by ring

/-- **Smooth (`ContDiff ℝ 1`) multivariate Gaussian Stein's lemma**: when `f` and `fderiv ℝ f`
have polynomial growth and `f` is `ContDiff ℝ 1`, the distributional derivative reduces to the
expectation of `fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single k 1)`. -/
theorem integral_coord_mul_eq_matrix_mul_integral_fderiv_gaussian {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {f : EuclideanSpace ℝ ι → (κ → ℝ)} (hf_diff : ContDiff ℝ 1 f)
    (hf_poly : HasPolynomialGrowth f) (hdf_poly : HasPolynomialGrowth (fderiv ℝ f))
    (i : ι) (j : κ) :
    ∫ x, x i * f x j ∂(multivariateGaussian 0 K) =
      ∑ k : ι, K i k *
        ∫ x, fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single k (1 : ℝ))
          ∂(multivariateGaussian 0 K) := by
  have hf_meas : AEStronglyMeasurable f volume := hf_diff.continuous.aestronglyMeasurable
  rw [integral_coord_mul_eq_matrix_mul_temperedDeriv_gaussian hK hf_meas hf_poly i j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hfj_cd : ContDiff ℝ 1 (fun y ↦ f y j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).contDiff.comp hf_diff
  have hfj_der_poly : HasPolynomialGrowth
      (fun x ↦ fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single k (1 : ℝ))) := by
    have heq : (fun x ↦ fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single k (1 : ℝ))) =
        fun x ↦ (fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) j := funext fun x ↦ by
      let pj : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hc := (pj.hasFDerivAt.comp x
        ((hf_diff.differentiable one_ne_zero x).hasFDerivAt)).fderiv
      exact congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1)) hc
    rw [heq]
    exact (hasPolynomialGrowth_fderiv_eval hdf_poly (EuclideanSpace.single k (1 : ℝ))).eval_pi j
  have hfj_der_meas : AEStronglyMeasurable
      (fun x ↦ fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single k (1 : ℝ))) volume :=
    ((hfj_cd.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have h_int : Integrable (fun x ↦ SchwartzMap.gaussianDensitySchwartz hK x *
      fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single k (1 : ℝ))) volume :=
    hfj_der_poly.integrable_schwartzMap_mul hfj_der_meas (SchwartzMap.gaussianDensitySchwartz hK)
  have hpd := polyGrowthTemperedDeriv_eq_integral_of_differentiable (fun x ↦ f x j)
    ((continuous_apply j).comp_aestronglyMeasurable hf_meas) (hf_poly.eval_pi j)
    (hfj_cd.differentiable one_ne_zero) h_int
  rw [polyGrowthTemperedDeriv_def] at hpd
  simp only [neg_apply, ContinuousLinearMap.comp_apply] at hpd
  rw [hpd, integral_multivariateGaussian_eq_integral_schwartz hK]
  rfl

end MultivariateStein

section OneDimStein

/-- **One-dimensional distributional Stein's lemma** on `gaussianReal 0 v` for nonzero variance
`v ≠ 0`. -/
theorem integral_mul_eq_var_mul_temperedDeriv_gaussianReal {v : ℝ≥0} (hv : v ≠ 0)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) :
    ∫ t, t * f t ∂(gaussianReal 0 v) =
      (v : ℝ) * (-(HasPolynomialGrowth.toRealTemperedFunctional f hf_meas hf_poly
        (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℝ) (1 : ℝ)
          (SchwartzMap.gaussianPDFRealSchwartz hv)))) := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianReal_of_var_ne_zero 0 hv,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun t : ℝ ↦ (gaussianPDF 0 v t).toReal • (t * f t)) =
      fun t ↦ (-(v : ℝ)) • ((∂_{(1 : ℝ)} (SchwartzMap.gaussianPDFRealSchwartz hv)) t * f t) :=
    funext fun t ↦ by
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v t),
        SchwartzMap.lineDerivOp_gaussianPDFRealSchwartz_apply,
        SchwartzMap.gaussianPDFRealSchwartz_apply, smul_eq_mul, smul_eq_mul]
      field_simp
  rw [hcongr, integral_smul, smul_eq_mul, HasPolynomialGrowth.toRealTemperedFunctional_apply,
    LineDeriv.lineDerivOpCLM_apply]
  ring

/-- **One-dimensional smooth (`ContDiff ℝ 1`) Stein's lemma** on `gaussianReal 0 v` for arbitrary
variance `v : ℝ≥0` (including `v = 0`). -/
theorem integral_mul_eq_var_mul_integral_deriv_gaussianReal_of_contDiff (v : ℝ≥0) {f : ℝ → ℝ}
    (hf_diff : ContDiff ℝ 1 f) (hf_poly : HasPolynomialGrowth f)
    (hdf_poly : HasPolynomialGrowth (deriv f)) :
    ∫ t, t * f t ∂(gaussianReal 0 v) = (v : ℝ) * ∫ t, deriv f t ∂(gaussianReal 0 v) := by
  have hxf_poly : HasPolynomialGrowth (fun t : ℝ ↦ t * f t) := by
    have hid : HasPolynomialGrowth (fun t : ℝ ↦ t) := ⟨1, 1, zero_le_one, fun t ↦ by simp⟩
    simpa only [smul_eq_mul] using hid.smul_real hf_poly
  have hxf_int : Integrable (fun t : ℝ ↦ (t - 0) * f t) (gaussianReal 0 v) := by
    have hcont : Continuous (fun t : ℝ ↦ t * f t) := continuous_id'.mul hf_diff.continuous
    simpa only [sub_zero] using IsGaussian.integrable_of_hasPolynomialGrowth (gaussianReal 0 v)
      hcont.aestronglyMeasurable hxf_poly
  have hdf_int : Integrable (deriv f) (gaussianReal 0 v) :=
    IsGaussian.integrable_of_hasPolynomialGrowth (gaussianReal 0 v)
      (hf_diff.continuous_deriv (by simp)).aestronglyMeasurable hdf_poly
  simpa only [sub_zero] using
    TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
      0 v f (hf_diff.differentiable one_ne_zero) hxf_int hdf_int

end OneDimStein

section LinearImageStein

/-- **Gaussian linear-image / conditional Stein reduction**: for `X ~ N(0, C)` with `C` positive
semidefinite and `L` such that `S := L C Lᵀ` is positive definite, for any measurable
polynomial-growth `F : EuclideanSpace ℝ κ → ℝ`,
`∫ x, x a * F (L.toEuclideanLin x) ∂(N(0, C)) = ∑ b, (C * Lᵀ) a b * (∂_{e_b} T_F)(ρ_S)`. -/
theorem integral_coord_mul_comp_linear_eq_matrix_mul_temperedDeriv_gaussian {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (L : Matrix κ ι ℝ)
    (hS : (L * C * Lᵀ).PosDef) {F : EuclideanSpace ℝ κ → ℝ}
    (hF_meas : AEStronglyMeasurable F volume) (hF_poly : HasPolynomialGrowth F) (a : ι) :
    ∫ x, x a * F (L.toEuclideanLin x) ∂(multivariateGaussian 0 C) =
      ∑ b : κ, (C * Lᵀ) a b * (-(HasPolynomialGrowth.toRealTemperedFunctional F hF_meas hF_poly
        (LineDeriv.lineDerivOpCLM ℝ 𝓢(EuclideanSpace ℝ κ, ℝ) (EuclideanSpace.single b (1 : ℝ))
          (SchwartzMap.gaussianDensitySchwartz hS)))) := by
  let S : Matrix κ κ ℝ := L * C * Lᵀ
  let M : Matrix ι κ ℝ := C * Lᵀ * S⁻¹
  let Rmat : Matrix ι ι ℝ := 1 - M * L
  let R : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := Rmat.toEuclideanLin
  let Y : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ := L.toEuclideanLin
  let μ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 C
  have hY_cont : Continuous Y := L.toEuclideanLin.toContinuousLinearMap.continuous
  have hR_cont : Continuous R := Rmat.toEuclideanLin.toContinuousLinearMap.continuous
  have hY_map : μ.map Y = multivariateGaussian 0 S := by
    simpa [μ, Y, S] using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) hC L 0
  have hF_meas_S : AEStronglyMeasurable F (multivariateGaussian 0 S) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
    exact hF_meas.mono_ac (withDensity_absolutelyContinuous _ _)
  have hF_poly_Y : HasPolynomialGrowth (fun x ↦ F (Y x)) :=
    hF_poly.comp_clm L.toEuclideanLin.toContinuousLinearMap
  let p : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (EuclideanSpace.proj a).comp Rmat.toEuclideanLin.toContinuousLinearMap
  have hR_poly : HasPolynomialGrowth (fun x ↦ R x a) :=
    HasPolynomialGrowth.of_hasTemperateGrowth p.hasTemperateGrowth
  have hFY_meas : AEStronglyMeasurable (fun x ↦ F (Y x)) μ :=
    (hY_map ▸ hF_meas_S).comp_aemeasurable hY_cont.measurable.aemeasurable
  have hRY_indep : IndepFun R Y μ := by
    let Tpair : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
      Rmat.toEuclideanLin.toContinuousLinearMap.prod L.toEuclideanLin.toContinuousLinearMap
    refine ((IsGaussian.hasGaussianLaw_id (μ := μ)).map Tpair).indepFun_of_covariance_inner
      fun u v ↦ ?_
    change cov[fun z ↦ ⟪u, Rmat.toEuclideanLin z⟫, fun z ↦ ⟪v, L.toEuclideanLin z⟫;
      multivariateGaussian 0 C] = 0
    rw [TauCeti.Probability.covariance_inner_matrix_multivariateGaussian 0 hC Rmat L u v]
    have hcov0 : Rmat * C * Lᵀ = 0 := by
      calc Rmat * C * Lᵀ = C * Lᵀ - C * Lᵀ * (S⁻¹ * (L * C * Lᵀ)) := by
            simp only [Rmat, M, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := by
            rw [show L * C * Lᵀ = S from rfl,
              Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit, Matrix.mul_one, sub_self]
    simp [hcov0]
  have hR_int_zero : ∫ x, R x a ∂μ = 0 := by
    change ∫ x, p x ∂μ = 0
    rw [p.integral_comp_id_comm (IsGaussian.integrable_id (μ := μ)),
      integral_id_multivariateGaussian, map_zero]
  have ha_cont : Continuous (fun z : EuclideanSpace ℝ ι ↦ z a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
  have hres_zero : ∫ x, R x a * F (Y x) ∂μ = 0 := by
    have hmul := hRY_indep.integral_fun_comp_mul_comp (f := fun z : EuclideanSpace ℝ ι ↦ z a)
      (g := F) hR_cont.measurable.aemeasurable hY_cont.measurable.aemeasurable
      ha_cont.aestronglyMeasurable (hY_map ▸ hF_meas_S)
    dsimp only at hmul
    rw [hmul, hR_int_zero, zero_mul]
  have hres_int : Integrable (fun x ↦ R x a * F (Y x)) μ :=
    IsGaussian.integrable_of_hasPolynomialGrowth μ
      ((ha_cont.comp hR_cont).aestronglyMeasurable.mul hFY_meas) (hR_poly.smul_real hF_poly_Y)
  have hlin_int : ∀ b : κ, Integrable (fun x ↦ M a b * (Y x b * F (Y x))) μ := fun b ↦ by
    let q : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      (EuclideanSpace.proj b).comp L.toEuclideanLin.toContinuousLinearMap
    have hYb_poly : HasPolynomialGrowth (fun x ↦ Y x b) :=
      HasPolynomialGrowth.of_hasTemperateGrowth q.hasTemperateGrowth
    have hYb_meas : AEStronglyMeasurable (fun x ↦ Y x b) μ := q.continuous.aestronglyMeasurable
    exact (IsGaussian.integrable_of_hasPolynomialGrowth μ (hYb_meas.mul hFY_meas)
      (hYb_poly.smul_real hF_poly_Y)).const_mul (M a b)
  have hdecomp : (fun x : EuclideanSpace ℝ ι ↦ x a * F (Y x)) =
      fun x ↦ R x a * F (Y x) + ∑ b : κ, M a b * (Y x b * F (Y x)) := funext fun x ↦ by
    have hRx : R x a = x a - ∑ b : κ, M a b * Y x b := by
      have h1 : R x a = ((1 - M * L) *ᵥ x.ofLp) a := rfl
      rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      simp [-Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Y]
    rw [hRx, sub_mul, Finset.sum_mul]
    simp only [mul_assoc]
    ring
  rw [hdecomp, integral_add hres_int (integrable_finsetSum Finset.univ fun b _ ↦ hlin_int b),
    hres_zero, zero_add, integral_finsetSum Finset.univ fun b _ ↦ hlin_int b]
  have hterm : ∀ b : κ, ∫ x, M a b * (Y x b * F (Y x)) ∂μ =
      M a b * ∫ y, y b * F y ∂(multivariateGaussian 0 S) := fun b ↦ by
    rw [integral_const_mul, ← hY_map, integral_map hY_cont.measurable.aemeasurable]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.aestronglyMeasurable).mul
      (hY_map ▸ hF_meas_S)
  simp_rw [hterm]
  have hstein : ∀ b : κ, ∫ y, y b * F y ∂(multivariateGaussian 0 S) =
      ∑ c : κ, S b c * polyGrowthTemperedDeriv F hF_meas hF_poly
        (EuclideanSpace.single c (1 : ℝ)) (SchwartzMap.gaussianDensitySchwartz hS) := fun b ↦
    integral_coord_mul_eq_matrix_mul_polyGrowthTemperedDeriv_gaussian hS hF_meas hF_poly b
  simp_rw [hstein, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsum_c : (∑ b : κ, M a b * (S b c * polyGrowthTemperedDeriv F hF_meas hF_poly
        (EuclideanSpace.single c (1 : ℝ)) (SchwartzMap.gaussianDensitySchwartz hS))) =
      (∑ b : κ, M a b * S b c) * polyGrowthTemperedDeriv F hF_meas hF_poly
        (EuclideanSpace.single c (1 : ℝ)) (SchwartzMap.gaussianDensitySchwartz hS) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hMS : ∑ b : κ, M a b * S b c = (C * Lᵀ) a c := by
    have hmat : M * S = C * Lᵀ := by
      dsimp only [M]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit, Matrix.mul_one]
    exact congrArg (fun A : Matrix ι κ ℝ ↦ A a c) hmat
  rw [hsum_c, hMS, polyGrowthTemperedDeriv_def]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply]

/-- **Smooth (`ContDiff ℝ 1`) Gaussian linear-image Stein reduction**: when `F` is `ContDiff ℝ 1`
and both `F` and `fderiv ℝ F` have polynomial growth, `∫ x, x a * F (L x) ∂(N(0, C))` equals
`∑ b, (C * Lᵀ) a b * ∫ y, fderiv ℝ F y e_b ∂(N(0, L C Lᵀ))`. -/
theorem integral_coord_mul_comp_linear_eq_matrix_mul_integral_fderiv_gaussian {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (L : Matrix κ ι ℝ)
    (hS : (L * C * Lᵀ).PosDef) {F : EuclideanSpace ℝ κ → ℝ}
    (hF_diff : ContDiff ℝ 1 F) (hF_poly : HasPolynomialGrowth F)
    (hdF_poly : HasPolynomialGrowth (fderiv ℝ F)) (a : ι) :
    ∫ x, x a * F (L.toEuclideanLin x) ∂(multivariateGaussian 0 C) =
      ∑ b : κ, (C * Lᵀ) a b *
        ∫ y, fderiv ℝ F y (EuclideanSpace.single b (1 : ℝ))
          ∂(multivariateGaussian 0 (L * C * Lᵀ)) := by
  have hF_meas : AEStronglyMeasurable F volume := hF_diff.continuous.aestronglyMeasurable
  rw [integral_coord_mul_comp_linear_eq_matrix_mul_temperedDeriv_gaussian hC L hS
    hF_meas hF_poly a]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  have hdFb_poly : HasPolynomialGrowth
      (fun y ↦ fderiv ℝ F y (EuclideanSpace.single b (1 : ℝ))) :=
    hasPolynomialGrowth_fderiv_eval hdF_poly (EuclideanSpace.single b (1 : ℝ))
  have hdFb_cont : Continuous (fun y ↦ fderiv ℝ F y (EuclideanSpace.single b (1 : ℝ))) :=
    (hF_diff.continuous_fderiv (by simp)).clm_apply continuous_const
  have h_int : Integrable (fun y ↦ SchwartzMap.gaussianDensitySchwartz hS y *
      fderiv ℝ F y (EuclideanSpace.single b (1 : ℝ))) volume :=
    hdFb_poly.integrable_schwartzMap_mul hdFb_cont.aestronglyMeasurable
      (SchwartzMap.gaussianDensitySchwartz hS)
  have hpd := polyGrowthTemperedDeriv_eq_integral_of_differentiable F hF_meas hF_poly
    (hF_diff.differentiable one_ne_zero) h_int
  rw [polyGrowthTemperedDeriv_def] at hpd
  simp only [neg_apply, ContinuousLinearMap.comp_apply] at hpd
  rw [hpd, integral_multivariateGaussian_eq_integral_schwartz hS]
  rfl

end LinearImageStein

end ProbabilityTheory

namespace TemperedDistribution

section GaussianStein

/-- **Tempered-distribution coordinate-multiplication Stein identity**: multiplying the complex
tempered distribution `T_{f_j}` by coordinate `x i` and pairing against the complex Schwartz
Gaussian density `ρ_K` equals the covariance-weighted sum of distributional derivatives
`∑ k, (K i k : ℂ) * (∂_{e_k} T_{f_j})(ρ_K)`. -/
theorem smulLeftCLM_coord_toComplexTemperedDistribution_gaussian {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {f : EuclideanSpace ℝ ι → (κ → ℝ)} (hf_meas : AEStronglyMeasurable f volume)
    (hf_poly : HasPolynomialGrowth f) (i : ι) (j : κ) :
    (TemperedDistribution.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ ι ↦ (x i : ℂ))
        (HasPolynomialGrowth.toComplexTemperedDistribution (fun x ↦ f x j)
          ((continuous_apply j).comp_aestronglyMeasurable hf_meas) (hf_poly.eval_pi j)))
        (SchwartzMap.gaussianDensitySchwartzComplex hK) =
      ∑ k : ι, (K i k : ℂ) *
        (∂_{EuclideanSpace.single k (1 : ℝ)}
          (HasPolynomialGrowth.toComplexTemperedDistribution (fun x ↦ f x j)
            ((continuous_apply j).comp_aestronglyMeasurable hf_meas) (hf_poly.eval_pi j)))
          (SchwartzMap.gaussianDensitySchwartzComplex hK) := by
  have hcoord_tg : (fun x : EuclideanSpace ℝ ι ↦ (x i : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  rw [TemperedDistribution.smulLeftCLM_apply_apply,
    HasPolynomialGrowth.toComplexTemperedDistribution_apply]
  have hLHS : (∫ x : EuclideanSpace ℝ ι,
        (SchwartzMap.smulLeftCLM ℂ (fun y : EuclideanSpace ℝ ι ↦ (y i : ℂ))
          (SchwartzMap.gaussianDensitySchwartzComplex hK)) x * (f x j : ℂ)) =
      ((∫ x : EuclideanSpace ℝ ι, x i * f x j ∂(multivariateGaussian 0 K) : ℝ) : ℂ) := by
    have hcongr : (fun x : EuclideanSpace ℝ ι ↦
          (SchwartzMap.smulLeftCLM ℂ (fun y : EuclideanSpace ℝ ι ↦ (y i : ℂ))
            (SchwartzMap.gaussianDensitySchwartzComplex hK)) x * (f x j : ℂ)) =
        fun x ↦ ((SchwartzMap.gaussianDensitySchwartz hK x * (x i * f x j) : ℝ) : ℂ) := by
      ext x
      rw [SchwartzMap.smulLeftCLM_apply_apply hcoord_tg,
        SchwartzMap.gaussianDensitySchwartzComplex_apply,
        SchwartzMap.gaussianDensitySchwartz_apply, smul_eq_mul]
      push_cast; ring
    rw [hcongr, integral_complex_ofReal]
    congr 1
    simpa only [smul_eq_mul] using
      (ProbabilityTheory.integral_multivariateGaussian_eq_integral_schwartz hK
        (fun x ↦ x i * f x j)).symm
  rw [hLHS]
  exact ProbabilityTheory.integral_coord_mul_eq_matrix_mul_complexTemperedDeriv_gaussian
    hK hf_meas hf_poly i j

end GaussianStein

end TemperedDistribution

/-! ### Non-trivial `2 × 2` Non-diagonal Covariance Witnesses -/

namespace ProbabilityTheory

section ConcreteWitness

/-- Concrete `2 × 2` non-diagonal symmetric positive-definite covariance matrix `!![2, 1; 1, 2]`.
-/
def witnessCov2 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- Definitional unfolding of `ProbabilityTheory.witnessCov2`. -/
theorem witnessCov2_def : witnessCov2 = !![2, 1; 1, 2] := by rfl

/-- `ProbabilityTheory.witnessCov2` is positive definite. -/
theorem witnessCov2_posDef : witnessCov2.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hsum : star x ⬝ᵥ witnessCov2 *ᵥ x =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [witnessCov2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsum]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]

/-- `ProbabilityTheory.witnessCov2` has nonzero off-diagonal coupling `(0, 1)`. -/
theorem witnessCov2_nondiag : witnessCov2 0 1 ≠ 0 := by simp [witnessCov2]

/-- Non-vacuity witness: the `2 × 2` Schwartz Gaussian density at the origin is strictly positive.
-/
theorem witnessDensitySchwartz_zero_pos :
    0 < SchwartzMap.gaussianDensitySchwartz witnessCov2_posDef 0 :=
  SchwartzMap.gaussianDensitySchwartz_pos witnessCov2_posDef 0

/-- Non-trivial concrete witness (`m = 2`, non-diagonal `K = witnessCov2`, `f(x) = x 0 ^ 2`):
the distributional Stein identity and smooth specialization evaluate explicitly to `0`. -/
theorem witnessQuad_stein_gaussian :
    let f : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) := fun x _ ↦ (x 0) ^ 2
    AEStronglyMeasurable f volume ∧ HasPolynomialGrowth f ∧
      (∀ (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f),
        ∫ x, x 0 * f x 0 ∂(multivariateGaussian 0 witnessCov2) =
          ∑ k : Fin 2, witnessCov2 0 k *
            (-(HasPolynomialGrowth.toRealTemperedFunctional (fun x ↦ f x 0)
              ((continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable hf_meas)
              (hf_poly.eval_pi 0)
              (LineDeriv.lineDerivOpCLM ℝ 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)
                (EuclideanSpace.single k (1 : ℝ))
                (SchwartzMap.gaussianDensitySchwartz witnessCov2_posDef))))) ∧
      ∫ x, x 0 * f x 0 ∂(multivariateGaussian 0 witnessCov2) = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) := fun x _ ↦ (x 0) ^ 2
  have hf_cd : ContDiff ℝ ∞ f :=
    contDiff_pi.mpr fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2
  have hf_meas : AEStronglyMeasurable f volume := hf_cd.continuous.aestronglyMeasurable
  have hf_poly : HasPolynomialGrowth f := by
    refine ⟨1, 2, zero_le_one, fun x ↦ ?_⟩
    rw [one_mul, pi_norm_le_iff_of_nonneg (by positivity)]
    intro _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    nlinarith [sq_abs (x 0), abs_nonneg (x 0), norm_nonneg x]
  have hdf_cd : ContDiff ℝ 1 f := hf_cd.of_le (by simp)
  have hdf_poly : HasPolynomialGrowth (fderiv ℝ f) := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    let c1 : ℝ →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    have hfd : ∀ x : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ f x = c1.comp (((2 : ℝ) * x 0) • p0) := fun x ↦ by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p0 y) ^ 2)
          (((2 : ℝ) * p0 x) • p0) x := by
        simpa [pow_two, smul_eq_mul, mul_assoc] using (p0.hasFDerivAt (x := x)).pow 2
      have h2 := hasFDerivAt_pi.mpr fun _ : Fin 1 ↦ h1
      rw [show (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ((2 : ℝ) * p0 x) • p0) =
          c1.comp (((2 : ℝ) * x 0) • p0) from by ext y i; rfl] at h2
      exact h2.fderiv
    refine ⟨2 * ‖c1‖ * ‖p0‖, 1, by positivity, fun x ↦ ?_⟩
    rw [hfd x, pow_one]
    calc ‖c1.comp (((2 : ℝ) * x 0) • p0)‖ ≤ ‖c1‖ * ‖((2 : ℝ) * x 0) • p0‖ :=
          c1.opNorm_comp_le _
      _ = ‖c1‖ * (|2 * x 0| * ‖p0‖) := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖c1‖ * (2 * ‖x‖ * ‖p0‖) := by
          gcongr
          rw [abs_mul, abs_of_pos zero_lt_two]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) zero_le_two
      _ ≤ 2 * ‖c1‖ * ‖p0‖ * (1 + ‖x‖) := by
          nlinarith [mul_nonneg (norm_nonneg c1) (norm_nonneg p0)]
  refine ⟨hf_meas, hf_poly, fun hm hp ↦
    integral_coord_mul_eq_matrix_mul_temperedDeriv_gaussian witnessCov2_posDef hm hp 0 0, ?_⟩
  rw [integral_coord_mul_eq_matrix_mul_integral_fderiv_gaussian witnessCov2_posDef hdf_cd hf_poly
    hdf_poly 0 0]
  have hder0 : ∀ k : Fin 2,
      ∫ x : EuclideanSpace ℝ (Fin 2),
          fderiv ℝ (fun y ↦ f y 0) x (EuclideanSpace.single k (1 : ℝ))
          ∂(multivariateGaussian 0 witnessCov2) = 0 := fun k ↦ by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hfd : ∀ x : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (fun y ↦ f y 0) x (EuclideanSpace.single k (1 : ℝ)) =
          2 * x 0 * p0 (EuclideanSpace.single k (1 : ℝ)) := fun x ↦ by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p0 y) ^ 2)
          (((2 : ℝ) * p0 x) • p0) x := by
        simpa [pow_two, smul_eq_mul] using (p0.hasFDerivAt (x := x)).pow 2
      rw [show (fun y ↦ f y 0) = fun y ↦ (p0 y) ^ 2 from rfl, h1.fderiv]
      simp [p0, smul_eq_mul]
    simp_rw [hfd]
    rw [integral_mul_const, integral_const_mul]
    have hmean : ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ∂(multivariateGaussian 0 witnessCov2) = 0 := by
      simp
    rw [hmean, mul_zero, zero_mul]
  simp [hder0]

/-- Non-degenerate off-diagonal Stein witness: under `multivariateGaussian 0 witnessCov2`,
`∫ x, x 1 * x 0 ∂(multivariateGaussian 0 witnessCov2) = 1`, witnessing the off-diagonal
covariance entry `witnessCov2 1 0 = 1`. -/
theorem witnessLinear_stein_gaussian :
    ∫ x : EuclideanSpace ℝ (Fin 2), x 1 * x 0 ∂(multivariateGaussian 0 witnessCov2) = 1 := by
  let f : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) := fun x _ ↦ x 0
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let c1 : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hf_cd : ContDiff ℝ 1 f := contDiff_pi.mpr fun _ ↦ p0.contDiff (n := 1)
  have hf_poly : HasPolynomialGrowth f := by
    refine ⟨1, 1, zero_le_one, fun x ↦ ?_⟩
    rw [pow_one, one_mul, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun _ ↦ (PiLp.norm_apply_le x 0).trans (by linarith)
  have hdf_poly : HasPolynomialGrowth (fderiv ℝ f) := by
    have hfd : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ f x = c1.comp p0 := fun x ↦ by
      have h1 := hasFDerivAt_pi.mpr fun _ : Fin 1 ↦ p0.hasFDerivAt (x := x)
      rw [show (ContinuousLinearMap.pi fun _ : Fin 1 ↦ p0) = c1.comp p0 from by ext y i; rfl] at h1
      exact h1.fderiv
    refine ⟨‖c1.comp p0‖, 0, norm_nonneg _, fun x ↦ ?_⟩
    rw [hfd x, pow_zero]
    linarith [norm_nonneg (c1.comp p0)]
  have h := integral_coord_mul_eq_matrix_mul_integral_fderiv_gaussian witnessCov2_posDef
    hf_cd hf_poly hdf_poly 1 0
  have h0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y 0) = fun _ ↦ p0 := funext fun x ↦
    p0.fderiv
  change ∫ x : EuclideanSpace ℝ (Fin 2), x 1 * f x 0 ∂(multivariateGaussian 0 witnessCov2) = 1
  rw [h, h0]
  simp [witnessCov2, p0, PiLp.single_apply, integral_const]

end ConcreteWitness

end ProbabilityTheory
