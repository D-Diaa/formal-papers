/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Minimax.Spectral.SpectralDensity
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Instances.Matrix

/-!
# Linear Spectral Estimation and Variational Wiener Optimality

General $L^2$-spectral theory for mean-square optimal linear estimation of integral functionals
$A_K \vec{\xi} = \iint_K \vec{a}(s, t)^\top \vec{\xi}(s, t)\,ds\,dt$ of multidimensional
homogeneous random fields on $\mathbb{R}^2$ from noisy observations on $\mathbb{R}^2 \setminus K$:

1. **2D spatial Fourier transform and inversion orthogonality**:
   `ProbabilityTheory.spatialFourierTransform2D` and Fourier-inversion annihilation on functions
   supported outside a closed target region $K$.
2. **Mean-square error functional and optimal Wiener spectral characteristic**:
   `ProbabilityTheory.spectralEstimationMSE`, `ProbabilityTheory.wienerSpectralCharacteristic`,
   exact dual quadratic-form MSE representation (for arbitrary $(F, G)$ given $(F^0, G^0)$), and
   variational optimality on the admissible subspace `ProbabilityTheory.admissibleSpectralSubspace`
   ($L_2^{K-}(F^0 + G^0)$) under the minimality condition.

## Main declarations

- `ProbabilityTheory.spatialFourierTransform2D`,
  `ProbabilityTheory.norm_spatialFourierTransform2D_le`,
  `ProbabilityTheory.integral_cexp_neg_smul_spatialFourierTransform2D_eq_zero`.
- `ProbabilityTheory.spectralEstimationMSE`, `ProbabilityTheory.HasFiniteSpectralMSE`,
  `ProbabilityTheory.wienerSpectralCharacteristic`, `ProbabilityTheory.wienerSignalDual`,
  `ProbabilityTheory.wienerNoiseDual`, `ProbabilityTheory.spectralEstimationMSE_wiener_eq`.
- `ProbabilityTheory.weightedSpectralNormSq`, `ProbabilityTheory.MemWeightedSpectralL2`,
  `ProbabilityTheory.outsideDomainHarmonicSpan`, `ProbabilityTheory.admissibleSpectralSubspace`,
  `ProbabilityTheory.commonAdmissibleSubspace`,
  `ProbabilityTheory.integrable_inv_quadForm_of_integrable_inv_trace`,
  `ProbabilityTheory.integral_dotProduct_star_eq_zero_of_mem_admissible`,
  `ProbabilityTheory.IsOptimalSpectralCharacteristic`,
  `ProbabilityTheory.isOptimalSpectralCharacteristic_wiener`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder FourierTransform Matrix RealInnerProductSpace Topology

namespace ProbabilityTheory

section SpatialFourier2D

variable {N : ℕ}

/-- Two-dimensional spatial Fourier transform on `K ⊆ ℝ × ℝ`:
`(λ, μ) ↦ ∬_K exp(I * (s * λ + t * μ)) • a (s, t) ds dt`. -/
noncomputable def spatialFourierTransform2D (K : Set (ℝ × ℝ))
    (a : ℝ × ℝ → (Fin N → ℂ)) (p : ℝ × ℝ) : Fin N → ℂ :=
  ∫ x in K, Complex.exp (Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) • a x

/-- Definitional unfolding of `ProbabilityTheory.spatialFourierTransform2D`. -/
lemma spatialFourierTransform2D_def (K : Set (ℝ × ℝ)) (a : ℝ × ℝ → (Fin N → ℂ)) (p : ℝ × ℝ) :
    spatialFourierTransform2D K a p =
      ∫ x in K, Complex.exp (Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) • a x :=
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.spatialFourierTransform2D`. -/
@[simp, grind =] lemma spatialFourierTransform2D_apply (K : Set (ℝ × ℝ))
    (a : ℝ × ℝ → (Fin N → ℂ)) (p : ℝ × ℝ) (i : Fin N) :
    spatialFourierTransform2D K a p i =
      (∫ x in K, Complex.exp (Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) • a x) i :=
  rfl

/-- Uniform bound on `spatialFourierTransform2D K a` by the `L¹(K)` norm of `a`. -/
lemma norm_spatialFourierTransform2D_le (K : Set (ℝ × ℝ)) (a : ℝ × ℝ → (Fin N → ℂ))
    (p : ℝ × ℝ) :
    ‖spatialFourierTransform2D K a p‖ ≤ ∫ x in K, ‖a x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
  dsimp only
  rw [norm_smul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]

private noncomputable def prodMeasEquivEuclideanTwo :
    (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_prodMeasEquivEuclideanTwo :
    MeasurePreserving prodMeasEquivEuclideanTwo volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
      volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact h2.comp h1

private lemma prodMeasEquivEuclideanTwo_inner (x w : ℝ × ℝ) :
    @inner ℝ _ _ (prodMeasEquivEuclideanTwo x) (prodMeasEquivEuclideanTwo w) =
      x.1 * w.1 + x.2 * w.2 := by
  simp [prodMeasEquivEuclideanTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Fourier inversion orthogonality: if `K ⊆ ℝ × ℝ` is closed, `c` is integrable on `K`, and its
2D Fourier transform `C = spatialFourierTransform2D K c` is integrable on `ℝ × ℝ`, then for every
`(s, t) ∉ K`, the inverse Fourier integral of `C` at `(s, t)` vanishes. -/
lemma integral_cexp_neg_smul_spatialFourierTransform2D_eq_zero
    {K : Set (ℝ × ℝ)} (hK : IsClosed K) {c : ℝ × ℝ → (Fin N → ℂ)}
    (hc : IntegrableOn c K volume)
    (hC : Integrable (spatialFourierTransform2D K c) volume)
    {s t : ℝ} (hst : (s, t) ∉ K) :
    ∫ p : ℝ × ℝ,
      Complex.exp (-Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ)) •
        spatialFourierTransform2D K c p = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → (Fin N → ℂ) :=
    fun v ↦ K.indicator c (prodMeasEquivEuclideanTwo.symm v)
  have hg_int : Integrable g volume := by
    have hind : Integrable (K.indicator c) volume := hc.integrable_indicator hK.measurableSet
    exact (measurePreserving_prodMeasEquivEuclideanTwo.symm.integrable_comp_emb
      prodMeasEquivEuclideanTwo.symm.measurableEmbedding).2 hind
  have h_fourierInv_eq : ∀ w : EuclideanSpace ℝ (Fin 2),
      (𝓕⁻ g) w =
        spatialFourierTransform2D K c (2 * Real.pi * w.ofLp 0, 2 * Real.pi * w.ofLp 1) := by
    intro w
    rw [Real.fourierInv_eq]
    have hmp := measurePreserving_prodMeasEquivEuclideanTwo
    have hcomp : (∫ v : EuclideanSpace ℝ (Fin 2),
        Real.fourierChar (@inner ℝ _ _ v w) • g v) =
        ∫ x : ℝ × ℝ, Real.fourierChar (@inner ℝ _ _ (prodMeasEquivEuclideanTwo x) w) •
          K.indicator c x := by
      rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [g]
    rw [hcomp]
    have hexp : (fun x : ℝ × ℝ ↦
        Real.fourierChar (@inner ℝ _ _ (prodMeasEquivEuclideanTwo x) w) •
          K.indicator c x) =
        K.indicator (fun x : ℝ × ℝ ↦ Complex.exp (Complex.I *
          ((x.1 * (2 * Real.pi * w.ofLp 0) +
            x.2 * (2 * Real.pi * w.ofLp 1) : ℝ) : ℂ)) • c x) := by
      ext x i
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        change (Real.fourierChar (@inner ℝ _ _ (prodMeasEquivEuclideanTwo x) w) : ℂ) * c x i =
          Complex.exp (Complex.I *
            ((x.1 * (2 * Real.pi * w.ofLp 0) +
              x.2 * (2 * Real.pi * w.ofLp 1) : ℝ) : ℂ)) * c x i
        rw [Real.fourierChar_apply]
        congr 2
        have hin : @inner ℝ _ _ (prodMeasEquivEuclideanTwo x) w =
            x.1 * w.ofLp 0 + x.2 * w.ofLp 1 := by
          have hw : prodMeasEquivEuclideanTwo (w.ofLp 0, w.ofLp 1) = w := by
            ext k
            fin_cases k <;> rfl
          have h1 : @inner ℝ _ _ (prodMeasEquivEuclideanTwo x)
              (prodMeasEquivEuclideanTwo (w.ofLp 0, w.ofLp 1)) =
              x.1 * w.ofLp 0 + x.2 * w.ofLp 1 :=
            prodMeasEquivEuclideanTwo_inner x (w.ofLp 0, w.ofLp 1)
          rwa [hw] at h1
        rw [hin]
        push_cast
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        change (Real.fourierChar (@inner ℝ _ _ (prodMeasEquivEuclideanTwo x) w) : ℂ) * 0 = 0
        exact mul_zero _
    rw [hexp, integral_indicator hK.measurableSet, spatialFourierTransform2D_def]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hC_euclid : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
      spatialFourierTransform2D K c (prodMeasEquivEuclideanTwo.symm w)) volume :=
    (measurePreserving_prodMeasEquivEuclideanTwo.symm.integrable_comp_emb
      prodMeasEquivEuclideanTwo.symm.measurableEmbedding).2 hC
  have hFg_int : Integrable (𝓕⁻ g) volume := by
    have h_eq : (𝓕⁻ g) = fun w : EuclideanSpace ℝ (Fin 2) ↦
        spatialFourierTransform2D K c (prodMeasEquivEuclideanTwo.symm ((2 * Real.pi) • w)) := by
      ext w
      rw [h_fourierInv_eq]
      rfl
    rw [h_eq]
    exact hC_euclid.comp_smul h2pi
  have hFg_int' : Integrable (𝓕 g) volume := by
    have heq : (𝓕 g) = fun v : EuclideanSpace ℝ (Fin 2) ↦ (𝓕⁻ g) ((-1 : ℝ) • v) := by
      ext v
      rw [neg_one_smul, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [heq]
    exact hFg_int.comp_smul (by norm_num)
  have hcont : ContinuousAt g (prodMeasEquivEuclideanTwo (s, t)) := by
    have hmem : prodMeasEquivEuclideanTwo (s, t) ∈
        prodMeasEquivEuclideanTwo.symm ⁻¹' Kᶜ := by
      simpa using hst
    have hcont_symm : Continuous (prodMeasEquivEuclideanTwo.symm :
        EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
    have hopen : IsOpen (prodMeasEquivEuclideanTwo.symm ⁻¹' Kᶜ) :=
      hK.isOpen_compl.preimage hcont_symm
    have hev : g =ᶠ[𝓝 (prodMeasEquivEuclideanTwo (s, t))] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with v hv
      simp [g, Set.indicator_of_notMem (by simpa using hv)]
    exact hev.continuousAt.congr (by simp [g])
  have hinv := hg_int.fourier_fourierInv_eq hFg_int' hcont
  have hg0 : g (prodMeasEquivEuclideanTwo (s, t)) = 0 := by
    simp [g, hst]
  rw [hg0, Real.fourier_eq] at hinv
  let F : EuclideanSpace ℝ (Fin 2) → (Fin N → ℂ) := fun w ↦
    Complex.exp (-Complex.I *
      ((s * (prodMeasEquivEuclideanTwo.symm w).1 +
        t * (prodMeasEquivEuclideanTwo.symm w).2 : ℝ) : ℂ)) •
      spatialFourierTransform2D K c (prodMeasEquivEuclideanTwo.symm w)
  have hscale : ∫ w : EuclideanSpace ℝ (Fin 2), F ((2 * Real.pi) • w) =
      |((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))⁻¹| •
        ∫ w : EuclideanSpace ℝ (Fin 2), F w :=
    Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin 2))) F (2 * Real.pi)
  have hF_eq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ F ((2 * Real.pi) • w)) =
      fun w : EuclideanSpace ℝ (Fin 2) ↦
        Real.fourierChar (-@inner ℝ _ _ w (prodMeasEquivEuclideanTwo (s, t))) • (𝓕⁻ g) w := by
    ext w i
    dsimp [F]
    rw [h_fourierInv_eq]
    change Complex.exp (-Complex.I *
      ((s * (prodMeasEquivEuclideanTwo.symm ((2 * Real.pi) • w)).1 +
        t * (prodMeasEquivEuclideanTwo.symm ((2 * Real.pi) • w)).2 : ℝ) : ℂ)) *
        spatialFourierTransform2D K c (prodMeasEquivEuclideanTwo.symm ((2 * Real.pi) • w)) i =
      (Real.fourierChar (-@inner ℝ _ _ w (prodMeasEquivEuclideanTwo (s, t))) : ℂ) *
        spatialFourierTransform2D K c (2 * Real.pi * w.ofLp 0, 2 * Real.pi * w.ofLp 1) i
    rw [Real.fourierChar_apply]
    have hin : @inner ℝ _ _ w (prodMeasEquivEuclideanTwo (s, t)) =
        w.ofLp 0 * s + w.ofLp 1 * t := by
      have hw : prodMeasEquivEuclideanTwo (w.ofLp 0, w.ofLp 1) = w := by
        ext k
        fin_cases k <;> rfl
      have h1 : @inner ℝ _ _ (prodMeasEquivEuclideanTwo (w.ofLp 0, w.ofLp 1))
          (prodMeasEquivEuclideanTwo (s, t)) = w.ofLp 0 * s + w.ofLp 1 * t :=
        prodMeasEquivEuclideanTwo_inner (w.ofLp 0, w.ofLp 1) (s, t)
      rwa [hw] at h1
    have hs0 : (prodMeasEquivEuclideanTwo.symm ((2 * Real.pi) • w)).1 = 2 * Real.pi * w.ofLp 0 :=
      rfl
    have hs1 : (prodMeasEquivEuclideanTwo.symm ((2 * Real.pi) • w)).2 = 2 * Real.pi * w.ofLp 1 :=
      rfl
    rw [hs0, hs1, hin]
    congr 2
    push_cast
    ring
  rw [hF_eq, hinv] at hscale
  have hnz_scale : |((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))⁻¹| ≠ 0 := by
    simp [h2pi]
  have hzero_euclid : ∫ w : EuclideanSpace ℝ (Fin 2), F w = 0 :=
    (smul_eq_zero.mp hscale.symm).resolve_left hnz_scale
  have hprod_eq : (fun p : ℝ × ℝ ↦
      Complex.exp (-Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ)) •
        spatialFourierTransform2D K c p) =
      fun p : ℝ × ℝ ↦ F (prodMeasEquivEuclideanTwo p) := by
    ext p
    dsimp [F]
    simp only [MeasurableEquiv.symm_apply_apply]
  rw [hprod_eq, measurePreserving_prodMeasEquivEuclideanTwo.integral_comp', hzero_euclid]

end SpatialFourier2D

section MeanSquareError

variable {N : ℕ}

/-- Integrability predicate ensuring the spectral mean-square error integral is finite. -/
def HasFiniteSpectralMSE (A h : ℝ × ℝ → (Fin N → ℂ))
    (F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Integrable (fun p : ℝ × ℝ ↦
    (Matrix.starQuadForm (F p) (A p - h p)).re + (Matrix.starQuadForm (G p) (h p)).re) volume

/-- Definitional unfolding of `ProbabilityTheory.HasFiniteSpectralMSE`. -/
lemma hasFiniteSpectralMSE_def (A h : ℝ × ℝ → (Fin N → ℂ))
    (F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :
    HasFiniteSpectralMSE A h F G ↔
      Integrable (fun p : ℝ × ℝ ↦
        (Matrix.starQuadForm (F p) (A p - h p)).re + (Matrix.starQuadForm (G p) (h p)).re) volume :=
  Iff.rfl

/-- Spectral mean-square error functional
`Δ(A; h; F, G) = (1 / (4π²)) ∬ ((A - h)ᵀ F (A - h)* + hᵀ G h*) dλ dμ`. -/
noncomputable def spectralEstimationMSE (A h : ℝ × ℝ → (Fin N → ℂ))
    (F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) *
    ∫ p : ℝ × ℝ,
      (Matrix.starQuadForm (F p) (A p - h p)).re + (Matrix.starQuadForm (G p) (h p)).re

/-- Definitional unfolding of `ProbabilityTheory.spectralEstimationMSE`. -/
lemma spectralEstimationMSE_def (A h : ℝ × ℝ → (Fin N → ℂ))
    (F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :
    spectralEstimationMSE A h F G =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ p : ℝ × ℝ,
          (Matrix.starQuadForm (F p) (A p - h p)).re + (Matrix.starQuadForm (G p) (h p)).re :=
  rfl

/-- Nonnegativity of `spectralEstimationMSE` when `F` and `G` are pointwise positive
semidefinite. -/
lemma spectralEstimationMSE_nonneg {A h : ℝ × ℝ → (Fin N → ℂ)}
    {F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF : ∀ p, (F p).PosSemidef) (hG : ∀ p, (G p).PosSemidef) :
    0 ≤ spectralEstimationMSE A h F G := by
  rw [spectralEstimationMSE_def]
  refine mul_nonneg (by positivity) (integral_nonneg fun p ↦ ?_)
  exact add_nonneg ((hF p).starQuadForm_re_nonneg _) ((hG p).starQuadForm_re_nonneg _)

/-- Optimal linear spectral characteristic formula:
`(h⁰)ᵀ = Aᵀ F (F + G)⁻¹ - Cᵀ (F + G)⁻¹`, represented as the column vector
`((F + G)⁻¹)ᵀ *ᵥ ((F)ᵀ *ᵥ A - C)`. -/
noncomputable def wienerSpectralCharacteristic (A C : ℝ × ℝ → (Fin N → ℂ))
    (F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ × ℝ) : Fin N → ℂ :=
  ((F p + G p)⁻¹)ᵀ *ᵥ ((F p)ᵀ *ᵥ A p - C p)

/-- Definitional unfolding of `ProbabilityTheory.wienerSpectralCharacteristic`. -/
lemma wienerSpectralCharacteristic_def (A C : ℝ × ℝ → (Fin N → ℂ))
    (F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ × ℝ) :
    wienerSpectralCharacteristic A C F G p =
      ((F p + G p)⁻¹)ᵀ *ᵥ ((F p)ᵀ *ᵥ A p - C p) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.wienerSpectralCharacteristic`. -/
@[simp, grind =] lemma wienerSpectralCharacteristic_apply (A C : ℝ × ℝ → (Fin N → ℂ))
    (F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ × ℝ) :
    wienerSpectralCharacteristic A C F G p =
      ((F p + G p)⁻¹)ᵀ *ᵥ ((F p)ᵀ *ᵥ A p - C p) :=
  rfl

/-- Dual signal vector `((F⁰ + G⁰)⁻¹)ᵀ *ᵥ ((G⁰)ᵀ *ᵥ A + C⁰)` appearing in the linear
representation of `Δ(h⁰; F, G)`. -/
noncomputable def wienerSignalDual (A C : ℝ × ℝ → (Fin N → ℂ))
    (F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ × ℝ) : Fin N → ℂ :=
  ((F₀ p + G₀ p)⁻¹)ᵀ *ᵥ ((G₀ p)ᵀ *ᵥ A p + C p)

/-- Definitional unfolding of `ProbabilityTheory.wienerSignalDual`. -/
lemma wienerSignalDual_def (A C : ℝ × ℝ → (Fin N → ℂ))
    (F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ × ℝ) :
    wienerSignalDual A C F₀ G₀ p =
      ((F₀ p + G₀ p)⁻¹)ᵀ *ᵥ ((G₀ p)ᵀ *ᵥ A p + C p) :=
  rfl

/-- Dual noise vector `((F⁰ + G⁰)⁻¹)ᵀ *ᵥ ((F⁰)ᵀ *ᵥ A - C⁰)` appearing in the linear
representation of `Δ(h⁰; F, G)`. -/
noncomputable def wienerNoiseDual (A C : ℝ × ℝ → (Fin N → ℂ))
    (F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ × ℝ) : Fin N → ℂ :=
  ((F₀ p + G₀ p)⁻¹)ᵀ *ᵥ ((F₀ p)ᵀ *ᵥ A p - C p)

/-- Definitional unfolding of `ProbabilityTheory.wienerNoiseDual`. -/
lemma wienerNoiseDual_def (A C : ℝ × ℝ → (Fin N → ℂ))
    (F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (p : ℝ × ℝ) :
    wienerNoiseDual A C F₀ G₀ p =
      ((F₀ p + G₀ p)⁻¹)ᵀ *ᵥ ((F₀ p)ᵀ *ᵥ A p - C p) :=
  rfl

/-- Definitional equality between `wienerNoiseDual` and `wienerSpectralCharacteristic`. -/
lemma wienerNoiseDual_eq_wienerSpectralCharacteristic (A C : ℝ × ℝ → (Fin N → ℂ))
    (F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :
    wienerNoiseDual A C F₀ G₀ = wienerSpectralCharacteristic A C F₀ G₀ :=
  rfl

/-- Pointwise residual identity: when `F₀ p + G₀ p` is invertible,
`A p - wienerSpectralCharacteristic A C F₀ G₀ p = wienerSignalDual A C F₀ G₀ p`. -/
lemma sub_wienerSpectralCharacteristic_eq_wienerSignalDual
    {A C : ℝ × ℝ → (Fin N → ℂ)} {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    {p : ℝ × ℝ} (hunit : IsUnit (F₀ p + G₀ p).det) :
    A p - wienerSpectralCharacteristic A C F₀ G₀ p = wienerSignalDual A C F₀ G₀ p := by
  rw [wienerSpectralCharacteristic_def, wienerSignalDual_def]
  have hid : ((F₀ p + G₀ p)⁻¹)ᵀ *ᵥ ((F₀ p + G₀ p)ᵀ *ᵥ A p) = A p := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv (F₀ p + G₀ p) hunit, Matrix.transpose_one, Matrix.one_mulVec]
  nth_rw 1 [← hid]
  rw [← Matrix.mulVec_sub]
  congr 1
  rw [Matrix.transpose_add, Matrix.add_mulVec]
  abel

/-- Exact linear-trace and quadratic-form representation of `Δ(h(F⁰, G⁰); F, G)` for arbitrary
spectral densities `(F, G)`. -/
lemma spectralEstimationMSE_wiener_eq
    {A C : ℝ × ℝ → (Fin N → ℂ)} {F₀ G₀ F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hunit : ∀ p, IsUnit (F₀ p + G₀ p).det) :
    spectralEstimationMSE A (wienerSpectralCharacteristic A C F₀ G₀) F G =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ p : ℝ × ℝ,
          ((Matrix.vecMulVec (star (wienerSignalDual A C F₀ G₀ p))
              (wienerSignalDual A C F₀ G₀ p) * F p).trace.re +
           (Matrix.vecMulVec (star (wienerNoiseDual A C F₀ G₀ p))
              (wienerNoiseDual A C F₀ G₀ p) * G p).trace.re) := by
  rw [spectralEstimationMSE_def]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [sub_wienerSpectralCharacteristic_eq_wienerSignalDual (hunit p),
    wienerNoiseDual_eq_wienerSpectralCharacteristic,
    Matrix.trace_vecMulVec_star_mul, Matrix.trace_vecMulVec_star_mul,
    ← Matrix.starQuadForm_def, ← Matrix.starQuadForm_def]

end MeanSquareError

section AdmissibleSubspace

variable {N : ℕ}

/-- Weighted `L²(Φ)` seminorm squared `∬ Re(h(p)ᵀ Φ(p) h(p)*) dp`. -/
noncomputable def weightedSpectralNormSq (Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)
    (h : ℝ × ℝ → (Fin N → ℂ)) : ℝ :=
  ∫ p : ℝ × ℝ, (Matrix.starQuadForm (Φ p) (h p)).re

/-- Definitional unfolding of `ProbabilityTheory.weightedSpectralNormSq`. -/
lemma weightedSpectralNormSq_def (Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)
    (h : ℝ × ℝ → (Fin N → ℂ)) :
    weightedSpectralNormSq Φ h = ∫ p : ℝ × ℝ, (Matrix.starQuadForm (Φ p) (h p)).re :=
  rfl

/-- Membership in the weighted `L²(Φ)` space of measurable vector functions on `ℝ × ℝ`. -/
def MemWeightedSpectralL2 (Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)
    (h : ℝ × ℝ → (Fin N → ℂ)) : Prop :=
  AEStronglyMeasurable h volume ∧
    Integrable (fun p : ℝ × ℝ ↦ (Matrix.starQuadForm (Φ p) (h p)).re) volume

/-- Definitional unfolding of `ProbabilityTheory.MemWeightedSpectralL2`. -/
lemma memWeightedSpectralL2_def (Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)
    (h : ℝ × ℝ → (Fin N → ℂ)) :
    MemWeightedSpectralL2 Φ h ↔
      AEStronglyMeasurable h volume ∧
        Integrable (fun p : ℝ × ℝ ↦ (Matrix.starQuadForm (Φ p) (h p)).re) volume :=
  Iff.rfl

/-- The `ℂ`-linear span of plane waves `(λ, μ) ↦ exp(I * (s * λ + t * μ)) • v` with
`(s, t) ∉ K`. -/
def outsideDomainHarmonicSpan (K : Set (ℝ × ℝ)) : Submodule ℂ (ℝ × ℝ → (Fin N → ℂ)) :=
  Submodule.span ℂ
    {g : ℝ × ℝ → (Fin N → ℂ) | ∃ x ∉ K, ∃ v : Fin N → ℂ,
      g = fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) • v}

/-- Definitional unfolding of `ProbabilityTheory.outsideDomainHarmonicSpan`. -/
lemma outsideDomainHarmonicSpan_def (K : Set (ℝ × ℝ)) :
    outsideDomainHarmonicSpan (N := N) K =
      Submodule.span ℂ
        {g : ℝ × ℝ → (Fin N → ℂ) | ∃ x ∉ K, ∃ v : Fin N → ℂ,
          g = fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) • v} :=
  rfl

/-- The admissible spectral characteristic subspace `L₂^{K-}(Φ)`: the `L²(Φ)`-closure of
`outsideDomainHarmonicSpan K`. -/
def admissibleSpectralSubspace (K : Set (ℝ × ℝ))
    (Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) : Set (ℝ × ℝ → (Fin N → ℂ)) :=
  {h | MemWeightedSpectralL2 Φ h ∧
    ∀ ε : ℝ, 0 < ε → ∃ g ∈ outsideDomainHarmonicSpan (N := N) K,
      MemWeightedSpectralL2 Φ g ∧ weightedSpectralNormSq Φ (h - g) < ε}

/-- Definitional unfolding of `ProbabilityTheory.admissibleSpectralSubspace`. -/
lemma admissibleSpectralSubspace_def (K : Set (ℝ × ℝ))
    (Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :
    admissibleSpectralSubspace K Φ =
      {h | MemWeightedSpectralL2 Φ h ∧
        ∀ ε : ℝ, 0 < ε → ∃ g ∈ outsideDomainHarmonicSpan (N := N) K,
          MemWeightedSpectralL2 Φ g ∧ weightedSpectralNormSq Φ (h - g) < ε} :=
  rfl

/-- Common admissible subspace `H_D = ⋂_{(F, G) ∈ D} L₂^{K-}(F + G)` for an uncertainty
class `D`. -/
def commonAdmissibleSubspace (K : Set (ℝ × ℝ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))) :
    Set (ℝ × ℝ → (Fin N → ℂ)) :=
  ⋂ p ∈ D, admissibleSpectralSubspace K (p.1 + p.2)

/-- Definitional unfolding of `ProbabilityTheory.commonAdmissibleSubspace`. -/
lemma commonAdmissibleSubspace_def (K : Set (ℝ × ℝ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))) :
    commonAdmissibleSubspace K D = ⋂ p ∈ D, admissibleSpectralSubspace K (p.1 + p.2) :=
  rfl

/-- Membership characterization for `ProbabilityTheory.commonAdmissibleSubspace`. -/
@[simp, grind =] lemma mem_commonAdmissibleSubspace_iff (K : Set (ℝ × ℝ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)))
    (h : ℝ × ℝ → (Fin N → ℂ)) :
    h ∈ commonAdmissibleSubspace K D ↔
      ∀ F G, (F, G) ∈ D → h ∈ admissibleSpectralSubspace K (F + G) := by
  simp [commonAdmissibleSubspace]

private lemma real_discriminant_le_zero (A B C : ℝ) (hA : 0 ≤ A)
    (hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C) :
    B ^ 2 ≤ A * C := by
  by_cases hA0 : A = 0
  · subst hA0
    rw [zero_mul]
    by_contra! hB
    have hlt : 0 < B ^ 2 := hB
    have hne : B ≠ 0 := sq_pos_iff.mp hlt
    have hneg := hquad (-(C + 1) / (2 * B))
    have hid : (-(C + 1) / (2 * B)) ^ 2 * 0 + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
      field_simp
      ring
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h := hquad (-B / A)
    have hid : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp
      ring
    rw [hid] at h
    have hmul : 0 ≤ (A * C - B ^ 2) / A * A := mul_nonneg h hApos.le
    rw [div_mul_cancel₀ _ hApos.ne'] at hmul
    linarith

private lemma hermitian_dotProduct_mulVec_star {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (x y : Fin N → ℂ) :
    star (x ⬝ᵥ (M *ᵥ star y)) = y ⬝ᵥ (M *ᵥ star x) := by
  rw [← Matrix.trace_vecMulVec_star_mul y x M, ← Matrix.trace_vecMulVec_star_mul x y M,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, Matrix.trace_mul_comm]
  congr 2
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma quadForm_add_hermitian {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (x y : Fin N → ℂ) :
    (M.starQuadForm (x + y)).re =
      (M.starQuadForm x).re + (M.starQuadForm y).re + 2 * (x ⬝ᵥ (M *ᵥ star y)).re := by
  have h1 : M.starQuadForm (x + y) =
      M.starQuadForm x + M.starQuadForm y + x ⬝ᵥ (M *ᵥ star y) + y ⬝ᵥ (M *ᵥ star x) := by
    simp only [Matrix.starQuadForm_def, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have hre : (y ⬝ᵥ (M *ᵥ star x)).re = (x ⬝ᵥ (M *ᵥ star y)).re := by
    rw [← hermitian_dotProduct_mulVec_star hM x y, Complex.star_def, Complex.conj_re]
  rw [h1]
  simp only [Complex.add_re, hre]
  ring

private lemma quadForm_sub_hermitian {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (x y : Fin N → ℂ) :
    (M.starQuadForm (x - y)).re =
      (M.starQuadForm x).re + (M.starQuadForm y).re - 2 * (x ⬝ᵥ (M *ᵥ star y)).re := by
  have h := quadForm_add_hermitian hM x (-y)
  have hneg1 : M.starQuadForm (-y) = M.starQuadForm y := by
    simp
  have hneg2 : x ⬝ᵥ (M *ᵥ star (-y)) = -(x ⬝ᵥ (M *ᵥ star y)) := by
    simp [Matrix.mulVec_neg]
  rw [sub_eq_add_neg, h, hneg1, hneg2, Complex.neg_re]
  ring

private lemma quadForm_smul_left {M : Matrix (Fin N) (Fin N) ℂ} (c : ℂ) (x : Fin N → ℂ) :
    M.starQuadForm (c • x) = (Complex.normSq c : ℂ) * M.starQuadForm x := by
  rw [Matrix.starQuadForm_apply, Matrix.starQuadForm_apply]
  have hterm : ∀ i j : Fin N,
      (c • x) i * (M i j * star ((c • x) j)) =
        (c * star c) * (x i * (M i j * star (x j))) := by
    intro i j
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    ring
  calc
    ∑ i, (c • x) i * ∑ j, M i j * star ((c • x) j)
      = ∑ i, ∑ j, (c • x) i * (M i j * star ((c • x) j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, (c * star c) * (x i * (M i j * star (x j))) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = (c * star c) * ∑ i, x i * ∑ j, M i j * star (x j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (Complex.normSq c : ℂ) * ∑ i, x i * ∑ j, M i j * star (x j) := by
        rw [Complex.star_def, Complex.mul_conj]

private lemma posSemidef_cauchy_schwarz {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.PosSemidef) (x y : Fin N → ℂ) :
    ‖x ⬝ᵥ (M *ᵥ star y)‖ ^ 2 ≤ (M.starQuadForm x).re * (M.starQuadForm y).re := by
  set z := x ⬝ᵥ (M *ᵥ star y)
  by_cases hz : z = 0
  · simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (hM.starQuadForm_re_nonneg x) (hM.starQuadForm_re_nonneg y)
  · set u : ℂ := z / (‖z‖ : ℂ)
    have hu_norm : Complex.normSq u = 1 := by
      rw [Complex.normSq_div, Complex.normSq_ofReal, ← sq, Complex.sq_norm]
      have hpos : (0 : ℝ) < Complex.normSq z := Complex.normSq_pos.mpr hz
      exact div_self hpos.ne'
    have hdisc := real_discriminant_le_zero
      ((M.starQuadForm (u • y)).re)
      ((u * (y ⬝ᵥ (M *ᵥ star x))).re)
      ((M.starQuadForm x).re)
      (hM.starQuadForm_re_nonneg (u • y)) (fun t : ℝ ↦ by
        have h0 := hM.starQuadForm_re_nonneg ((t : ℂ) • (u • y) + x)
        rw [quadForm_add_hermitian hM.isHermitian, quadForm_smul_left,
          Complex.normSq_ofReal] at h0
        have hcross : ((t : ℂ) • (u • y)) ⬝ᵥ (M *ᵥ star x) =
            (t : ℂ) * (u * (y ⬝ᵥ (M *ᵥ star x))) := by
          simp [smul_dotProduct]
        have hcross_re : (((t : ℂ) • (u • y)) ⬝ᵥ (M *ᵥ star x)).re =
            t * (u * (y ⬝ᵥ (M *ᵥ star x))).re := by
          rw [hcross, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hcross_re] at h0
        convert h0 using 1
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring_nf)
    have hyx : (u * (y ⬝ᵥ (M *ᵥ star x))).re = ‖z‖ := by
      have hyx_star : y ⬝ᵥ (M *ᵥ star x) = star z :=
        (hermitian_dotProduct_mulVec_star hM.isHermitian x y).symm
      have huz : u * (y ⬝ᵥ (M *ᵥ star x)) = (‖z‖ : ℂ) := by
        dsimp [u]
        rw [hyx_star, div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
          Complex.ofReal_pow]
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        field_simp [hnz]
      rw [huz, Complex.ofReal_re]
    rw [hyx, quadForm_smul_left, hu_norm, Complex.ofReal_one, one_mul, mul_comm] at hdisc
    exact hdisc

private lemma posSemidef_quadForm_le_mul_trace {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.PosSemidef) (c : Fin N → ℂ) :
    (P.starQuadForm c).re ≤ (N : ℝ) * (∑ i : Fin N, ‖c i‖ ^ 2) * P.trace.re := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      (P.starQuadForm (c i • Pi.single i 1 - c j • Pi.single j 1)).re :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP.starQuadForm_re_nonneg _
  have hterm : ∀ i j : Fin N,
      (P.starQuadForm (c i • Pi.single i 1 - c j • Pi.single j 1)).re =
        ‖c i‖ ^ 2 * (P i i).re + ‖c j‖ ^ 2 * (P j j).re -
          2 * (c i * P i j * star (c j)).re := by
    intro i j
    rw [quadForm_sub_hermitian hP.isHermitian, quadForm_smul_left, quadForm_smul_left]
    have h1 : P.starQuadForm (Pi.single i 1) = P i i := by
      simp [Matrix.starQuadForm_apply, Pi.single_apply]
    have h2 : P.starQuadForm (Pi.single j 1) = P j j := by
      simp [Matrix.starQuadForm_apply, Pi.single_apply]
    have h3 : (c i • Pi.single i (1 : ℂ)) ⬝ᵥ (P *ᵥ star (c j • Pi.single j 1)) =
        c i * P i j * star (c j) := by
      have hj : star (c j • Pi.single j (1 : ℂ)) = star (c j) • Pi.single j 1 := by
        ext k
        by_cases hk : k = j <;> simp [hk]
      rw [smul_dotProduct, smul_eq_mul, hj, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have h11 : (Pi.single i (1 : ℂ)) ⬝ᵥ (P *ᵥ Pi.single j 1) = P i j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [h11]
      ring
    rw [h1, h2, h3]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.normSq_eq_norm_sq]
  have hsum_eq : (∑ i : Fin N, ∑ j : Fin N,
      (P.starQuadForm (c i • Pi.single i 1 - c j • Pi.single j 1)).re) =
      2 * ((N : ℝ) * ∑ i : Fin N, ‖c i‖ ^ 2 * (P i i).re) - 2 * (P.starQuadForm c).re := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin N, ∑ _j : Fin N, ‖c i‖ ^ 2 * (P i i).re) =
        (N : ℝ) * ∑ i : Fin N, ‖c i‖ ^ 2 * (P i i).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs2 : (∑ _i : Fin N, ∑ j : Fin N, ‖c j‖ ^ 2 * (P j j).re) =
        (N : ℝ) * ∑ i : Fin N, ‖c i‖ ^ 2 * (P i i).re := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hs3 : (∑ i : Fin N, ∑ j : Fin N, 2 * (c i * P i j * star (c j)).re) =
        2 * (P.starQuadForm c).re := by
      rw [Matrix.starQuadForm_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc]
    rw [hs1, hs2, hs3]
    ring
  rw [hsum_eq] at hsum_nonneg
  have hdiag : ∑ i : Fin N, ‖c i‖ ^ 2 * (P i i).re ≤
      (∑ i : Fin N, ‖c i‖ ^ 2) * P.trace.re := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine Finset.single_le_sum (f := fun k : Fin N ↦ (P k k).re) (fun k _ ↦ ?_)
      (Finset.mem_univ i)
    have hk := hP.starQuadForm_re_nonneg (Pi.single k 1)
    simpa [Matrix.starQuadForm_apply, Pi.single_apply] using hk
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hmul : (N : ℝ) * ∑ i : Fin N, ‖c i‖ ^ 2 * (P i i).re ≤
      (N : ℝ) * ((∑ i : Fin N, ‖c i‖ ^ 2) * P.trace.re) :=
    mul_le_mul_of_nonneg_left hdiag hN
  linarith

private lemma memWeightedSpectralL2_add {Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ : ∀ p, (Φ p).PosSemidef)
    {f g : ℝ × ℝ → (Fin N → ℂ)}
    (hf : MemWeightedSpectralL2 Φ f) (hg : MemWeightedSpectralL2 Φ g) :
    MemWeightedSpectralL2 Φ (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hle : ∀ p, ‖((Φ p).starQuadForm (f p + g p)).re‖ ≤
      2 * ((Φ p).starQuadForm (f p)).re + 2 * ((Φ p).starQuadForm (g p)).re := by
    intro p
    have h1 := (hΦ p).starQuadForm_re_nonneg (f p)
    have h2 := (hΦ p).starQuadForm_re_nonneg (g p)
    have hsub := (hΦ p).starQuadForm_re_nonneg (f p - g p)
    have hpos : 0 ≤ ((Φ p).starQuadForm (f p + g p)).re := (hΦ p).starQuadForm_re_nonneg _
    rw [quadForm_add_hermitian (hΦ p).isHermitian] at hpos ⊢
    rw [quadForm_sub_hermitian (hΦ p).isHermitian] at hsub
    rw [Real.norm_of_nonneg hpos]
    linarith
  refine Integrable.mono' ((hf.2.const_mul 2).add (hg.2.const_mul 2)) ?_ (.of_forall hle)
  refine Complex.continuous_re.comp_aestronglyMeasurable ?_
  have hfg_meas : AEStronglyMeasurable (f + g) volume := hf.1.add hg.1
  have hterm : ∀ i j : Fin N,
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (f + g) p i * (Φ p i j * star ((f + g) p j))) volume :=
    fun i j ↦ ((continuous_apply i).comp_aestronglyMeasurable hfg_meas).mul
      ((((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hΦ_meas).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable
          ((continuous_apply j).comp_aestronglyMeasurable hfg_meas)))
  have heq : (fun p : ℝ × ℝ ↦ (Φ p).starQuadForm ((f + g) p)) =
      ∑ i : Fin N, ∑ j : Fin N,
        fun p : ℝ × ℝ ↦ (f + g) p i * (Φ p i j * star ((f + g) p j)) := by
    ext p
    simp [Matrix.starQuadForm_apply, Finset.mul_sum]
  rw [heq]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ hterm i j

private lemma memWeightedSpectralL2_smul {Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    {c : ℂ} {f : ℝ × ℝ → (Fin N → ℂ)} (hf : MemWeightedSpectralL2 Φ f) :
    MemWeightedSpectralL2 Φ (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  have heq : (fun p : ℝ × ℝ ↦ ((Φ p).starQuadForm ((c • f) p)).re) =
      fun p : ℝ × ℝ ↦ Complex.normSq c * ((Φ p).starQuadForm (f p)).re := by
    ext p
    rw [Pi.smul_apply, quadForm_smul_left, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [heq]
  exact hf.2.const_mul (Complex.normSq c)

private lemma memWeightedSpectralL2_sub {Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ : ∀ p, (Φ p).PosSemidef)
    {f g : ℝ × ℝ → (Fin N → ℂ)}
    (hf : MemWeightedSpectralL2 Φ f) (hg : MemWeightedSpectralL2 Φ g) :
    MemWeightedSpectralL2 Φ (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]
  exact memWeightedSpectralL2_add hΦ_meas hΦ hf (memWeightedSpectralL2_smul hg)

private lemma memWeightedSpectralL2_of_mem_outsideDomainHarmonicSpan
    {K : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hΦ : IsSpectralDensity2D Φ) {g : ℝ × ℝ → (Fin N → ℂ)}
    (hg : g ∈ outsideDomainHarmonicSpan (N := N) K) :
    MemWeightedSpectralL2 Φ g := by
  induction hg using Submodule.span_induction with
  | mem g hg_gen =>
    rcases hg_gen with ⟨x, _, v, rfl⟩
    refine ⟨?_, ?_⟩
    · refine (Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd))))).aestronglyMeasurable.smul
        aestronglyMeasurable_const
    · have heq : (fun p : ℝ × ℝ ↦
          ((Φ p).starQuadForm
            (Complex.exp (Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) • v)).re) =
          fun p : ℝ × ℝ ↦ ((Φ p).starQuadForm v).re := by
        ext p
        rw [quadForm_smul_left, Complex.normSq_eq_norm_sq, mul_comm Complex.I _,
          Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one, one_mul]
      rw [heq]
      refine Integrable.mono'
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            (hΦ.integrable_apply i j).norm.const_mul (‖v i‖ * ‖v j‖))
        ?_ (.of_forall fun p ↦ ?_)
      · refine Complex.continuous_re.comp_aestronglyMeasurable ?_
        have hterm : ∀ i j : Fin N,
            AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v i * (Φ p i j * star (v j))) volume :=
          fun i j ↦ aestronglyMeasurable_const.mul
            ((((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
              hΦ.1).mul aestronglyMeasurable_const)
        have hq : (fun p : ℝ × ℝ ↦ (Φ p).starQuadForm v) =
            ∑ i : Fin N, ∑ j : Fin N,
              fun p : ℝ × ℝ ↦ v i * (Φ p i j * star (v j)) := by
          ext p
          simp [Matrix.starQuadForm_apply, Finset.mul_sum]
        rw [hq]
        exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
          Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ hterm i j
      · rw [Real.norm_of_nonneg ((hΦ.posSemidef p).starQuadForm_re_nonneg v),
          Matrix.starQuadForm_apply]
        simp_rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        calc
          (v i * (Φ p i j * star (v j))).re ≤ ‖v i * (Φ p i j * star (v j))‖ :=
            Complex.re_le_norm _
          _ = ‖v i‖ * ‖v j‖ * ‖Φ p i j‖ := by
            rw [norm_mul, norm_mul, norm_star]
            ring
  | zero =>
    refine ⟨aestronglyMeasurable_zero, ?_⟩
    simp
  | add g₁ g₂ _ _ ih₁ ih₂ => exact memWeightedSpectralL2_add hΦ.1 hΦ.posSemidef ih₁ ih₂
  | smul c g _ ih => exact memWeightedSpectralL2_smul ih

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hfg : Integrable (fun x ↦ f x * g x) μ := by
    refine Integrable.mono' ((hf2.add hg2).const_mul (1 / 2)) (hf.mul hg) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 x) (hg0 x)), Pi.add_apply]
    nlinarith [sq_nonneg (f x - g x)]
  refine ⟨hfg, ?_⟩
  have hparam : ∀ t : ℝ, 0 < t →
      ∫ x, f x * g x ∂μ ≤ (1 / 2) * (t * ∫ x, f x ^ 2 ∂μ + t⁻¹ * ∫ x, g x ^ 2 ∂μ) := by
    intro t ht
    have hpw : ∀ x, f x * g x ≤ (1 / 2) * (t * f x ^ 2 + t⁻¹ * g x ^ 2) := fun x ↦ by
      have hsq : 0 ≤ (Real.sqrt t * f x - (Real.sqrt t)⁻¹ * g x) ^ 2 := sq_nonneg _
      have h1 : (Real.sqrt t * f x - (Real.sqrt t)⁻¹ * g x) ^ 2 =
          t * f x ^ 2 + t⁻¹ * g x ^ 2 - 2 * (f x * g x) := by
        have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
        calc
          (Real.sqrt t * f x - (Real.sqrt t)⁻¹ * g x) ^ 2
            = Real.sqrt t ^ 2 * f x ^ 2 + (Real.sqrt t)⁻¹ ^ 2 * g x ^ 2 -
                2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (f x * g x) := by ring
          _ = t * f x ^ 2 + t⁻¹ * g x ^ 2 - 2 * (f x * g x) := by
              rw [Real.sq_sqrt ht.le, inv_pow, Real.sq_sqrt ht.le, hst, mul_one]
      linarith
    have hint_rhs : Integrable (fun x ↦ (1 / 2) * (t * f x ^ 2 + t⁻¹ * g x ^ 2)) μ :=
      ((hf2.const_mul t).add (hg2.const_mul t⁻¹)).const_mul (1 / 2)
    calc
      ∫ x, f x * g x ∂μ ≤ ∫ x, (1 / 2) * (t * f x ^ 2 + t⁻¹ * g x ^ 2) ∂μ :=
        integral_mono hfg hint_rhs hpw
      _ = (1 / 2) * (t * ∫ x, f x ^ 2 ∂μ + t⁻¹ * ∫ x, g x ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_add (hf2.const_mul t) (hg2.const_mul t⁻¹),
          integral_const_mul, integral_const_mul]
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, g x ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB0 : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  by_cases hA : A = 0
  · rw [hA, Real.sqrt_zero, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    by_cases hB : B = 0
    · have h1 := hparam 1 zero_lt_one
      rw [hA, hB, mul_zero, mul_zero, add_zero, mul_zero] at h1
      linarith
    · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
      have h1 := hparam (B / (2 * ε)) (by positivity)
      rw [hA, mul_zero, zero_add] at h1
      have hid : (1 / 2) * ((B / (2 * ε))⁻¹ * B) = ε := by
        field_simp
      linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    by_cases hB : B = 0
    · rw [hB, Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have h1 := hparam ((2 * ε) / A) (by positivity)
      rw [hB, mul_zero, add_zero] at h1
      have hid : (1 / 2) * ((2 * ε / A) * A) = ε := by
        field_simp
      linarith
    · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
      set t := Real.sqrt B / Real.sqrt A
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
      have h1 := hparam t ht
      have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
      have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
      have hid : (1 / 2) * (t * A + t⁻¹ * B) = Real.sqrt A * Real.sqrt B := by
        dsimp [t]
        field_simp
        rw [Real.sq_sqrt hA0, Real.sq_sqrt hB0]
        ring
      linarith

private lemma norm_dotProduct_star_le_of_posDef {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.PosDef) (c y : Fin N → ℂ) :
    ‖c ⬝ᵥ star y‖ ≤
      Real.sqrt (((H⁻¹).starQuadForm c).re) * Real.sqrt ((H.starQuadForm y).re) := by
  have hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  set u : Fin N → ℂ := (H⁻¹)ᵀ *ᵥ c
  have hu : H *ᵥ star u = star c :=
    Matrix.hermitian_mulVec_star_inv_transpose hH.isHermitian hunit c
  have hdot : ‖c ⬝ᵥ star y‖ = ‖y ⬝ᵥ (H *ᵥ star u)‖ := by
    rw [← norm_star (c ⬝ᵥ star y)]
    congr 1
    rw [hu]
    simp [dotProduct, star_sum, mul_comm]
  have hcs := posSemidef_cauchy_schwarz hH.posSemidef y u
  have hquad_u : H.starQuadForm u = (H⁻¹).starQuadForm c := by
    rw [Matrix.starQuadForm_def, hu, Matrix.starQuadForm_def]
    dsimp [u]
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hsq_le : ‖c ⬝ᵥ star y‖ ^ 2 ≤ (((H⁻¹).starQuadForm c).re) * (H.starQuadForm y).re := by
    rw [hdot, ← hquad_u, mul_comm]
    exact hcs
  calc
    ‖c ⬝ᵥ star y‖ = Real.sqrt (‖c ⬝ᵥ star y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((((H⁻¹).starQuadForm c).re) * (H.starQuadForm y).re) :=
      Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (((H⁻¹).starQuadForm c).re) * Real.sqrt ((H.starQuadForm y).re) :=
      Real.sqrt_mul (hH.inv.posSemidef.starQuadForm_re_nonneg c) _

private lemma norm_integral_dotProduct_star_le {K : Set (ℝ × ℝ)} {c : ℝ × ℝ → (Fin N → ℂ)}
    (hC : Integrable (spatialFourierTransform2D K c) volume)
    {Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hΦ : IsPosDefSpectralDensity2D Φ)
    (hMin : Integrable
      (fun p : ℝ × ℝ ↦ (((Φ p)⁻¹).starQuadForm (spatialFourierTransform2D K c p)).re)
      volume)
    {y : ℝ × ℝ → (Fin N → ℂ)} (hy : MemWeightedSpectralL2 Φ y) :
    Integrable (fun p : ℝ × ℝ ↦ spatialFourierTransform2D K c p ⬝ᵥ star (y p)) volume ∧
      ‖∫ p : ℝ × ℝ, spatialFourierTransform2D K c p ⬝ᵥ star (y p)‖ ≤
        Real.sqrt (∫ p : ℝ × ℝ, (((Φ p)⁻¹).starQuadForm (spatialFourierTransform2D K c p)).re) *
          Real.sqrt (weightedSpectralNormSq Φ y) := by
  set C := spatialFourierTransform2D K c
  let f : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (((Φ p)⁻¹).starQuadForm (C p)).re
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt ((Φ p).starQuadForm (y p)).re
  have hf_meas : AEStronglyMeasurable f volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hMin.1
  have hg_meas : AEStronglyMeasurable g volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hy.2.1
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ Real.sqrt_nonneg _
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦ Real.sqrt_nonneg _
  have hf_sq : Integrable (fun p ↦ f p ^ 2) volume := by
    have heq : (fun p ↦ f p ^ 2) = fun p ↦ (((Φ p)⁻¹).starQuadForm (C p)).re := by
      ext p
      exact Real.sq_sqrt ((hΦ.posDef p).inv.posSemidef.starQuadForm_re_nonneg (C p))
    rw [heq]
    exact hMin
  have hg_sq : Integrable (fun p ↦ g p ^ 2) volume := by
    have heq : (fun p ↦ g p ^ 2) = fun p ↦ ((Φ p).starQuadForm (y p)).re := by
      ext p
      exact Real.sq_sqrt ((hΦ.1.posSemidef p).starQuadForm_re_nonneg (y p))
    rw [heq]
    exact hy.2
  obtain ⟨hfg_int, hfg_le⟩ :=
    integral_mul_le_sqrt_mul_sqrt hf_meas hg_meas hf_nonneg hg_nonneg hf_sq hg_sq
  have hdot_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ C p ⬝ᵥ star (y p)) volume := by
    have heq : (fun p : ℝ × ℝ ↦ C p ⬝ᵥ star (y p)) =
        ∑ i : Fin N, fun p : ℝ × ℝ ↦ C p i * star (y p i) := by
      ext p
      simp [dotProduct]
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_aestronglyMeasurable hC.1).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable
          ((continuous_apply i).comp_aestronglyMeasurable hy.1))
  have hpw : ∀ p, ‖C p ⬝ᵥ star (y p)‖ ≤ f p * g p :=
    fun p ↦ norm_dotProduct_star_le_of_posDef (hΦ.posDef p) (C p) (y p)
  have hdot_int : Integrable (fun p : ℝ × ℝ ↦ C p ⬝ᵥ star (y p)) volume :=
    Integrable.mono' hfg_int hdot_meas (.of_forall hpw)
  refine ⟨hdot_int, ?_⟩
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hdot_int.norm hfg_int hpw).trans ?_)
  refine hfg_le.trans_eq ?_
  have hf_int_eq : ∫ p, f p ^ 2 = ∫ p, (((Φ p)⁻¹).starQuadForm (C p)).re := by
    congr 1
    ext p
    exact Real.sq_sqrt ((hΦ.posDef p).inv.posSemidef.starQuadForm_re_nonneg (C p))
  have hg_int_eq : ∫ p, g p ^ 2 = weightedSpectralNormSq Φ y := by
    rw [weightedSpectralNormSq_def]
    congr 1
    ext p
    exact Real.sq_sqrt ((hΦ.1.posSemidef p).starQuadForm_re_nonneg (y p))
  rw [hf_int_eq, hg_int_eq]

/-- Trace minimality implies dual `L²(Φ⁻¹)` integrability of `spatialFourierTransform2D K c`. -/
lemma integrable_inv_quadForm_of_integrable_inv_trace
    (K : Set (ℝ × ℝ)) (c : ℝ × ℝ → (Fin N → ℂ))
    (hC : Integrable (spatialFourierTransform2D K c) volume)
    {Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} (hΦ : IsPosDefSpectralDensity2D Φ)
    (hTrace : Integrable (fun p : ℝ × ℝ ↦ ((Φ p)⁻¹.trace).re) volume) :
    Integrable (fun p : ℝ × ℝ ↦ (((Φ p)⁻¹).starQuadForm (spatialFourierTransform2D K c p)).re)
      volume := by
  set C := spatialFourierTransform2D K c
  set M₀ := ∫ x in K, ‖c x‖
  have hM₀ : 0 ≤ M₀ := integral_nonneg fun x ↦ norm_nonneg _
  have hC_bound : ∀ p, ‖C p‖ ≤ M₀ := norm_spatialFourierTransform2D_le K c
  have hdet_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ((Φ p).det)⁻¹) volume :=
    (continuous_id.matrix_det.comp_aestronglyMeasurable
      hΦ.1.1).aemeasurable.inv.aestronglyMeasurable
  have hadj_cont :
      Continuous (Matrix.adjugate : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) := by
    refine continuous_matrix fun i j ↦ ?_
    have heq : (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.adjugate i j) =
        fun A : Matrix (Fin N) (Fin N) ℂ ↦
          (Matrix.of fun r s ↦ if r = j then Pi.single i (1 : ℂ) s else A r s).det := by
      ext A
      rw [Matrix.adjugate_apply]
      congr 1
      ext r s
      rw [Matrix.updateRow_apply]
      rfl
    rw [heq]
    refine continuous_id.matrix_det.comp (continuous_matrix fun r s ↦ ?_)
    simp only [Matrix.of_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply s).comp (continuous_apply r)
  have hadj_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Φ p).adjugate) volume :=
    hadj_cont.comp_aestronglyMeasurable hΦ.1.1
  have hinv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Φ p)⁻¹) volume := by
    have heq : (fun p : ℝ × ℝ ↦ (Φ p)⁻¹) = fun p : ℝ × ℝ ↦ ((Φ p).det)⁻¹ • (Φ p).adjugate := by
      ext p
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact hdet_meas.smul hadj_meas
  have hq_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (((Φ p)⁻¹).starQuadForm (C p)).re) volume := by
    refine Complex.continuous_re.comp_aestronglyMeasurable ?_
    have heq : (fun p : ℝ × ℝ ↦ ((Φ p)⁻¹).starQuadForm (C p)) =
        ∑ i : Fin N, ∑ j : Fin N,
          fun p : ℝ × ℝ ↦ C p i * ((Φ p)⁻¹ i j * star (C p j)) := by
      ext p
      simp [Matrix.starQuadForm_apply, Finset.mul_sum]
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
        ((continuous_apply i).comp_aestronglyMeasurable hC.1).mul
          ((((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
            hinv_meas).mul
            (Complex.continuous_conj.comp_aestronglyMeasurable
              ((continuous_apply j).comp_aestronglyMeasurable hC.1)))
  refine Integrable.mono' (hTrace.const_mul ((N : ℝ) ^ 2 * M₀ ^ 2)) hq_meas (.of_forall fun p ↦ ?_)
  have hpos := (hΦ.posDef p).inv.posSemidef
  rw [Real.norm_of_nonneg (hpos.starQuadForm_re_nonneg (C p))]
  have h1 := posSemidef_quadForm_le_mul_trace hpos (C p)
  have hsum : ∑ i : Fin N, ‖C p i‖ ^ 2 ≤ (N : ℝ) * M₀ ^ 2 := by
    calc
      ∑ i : Fin N, ‖C p i‖ ^ 2 ≤ ∑ _i : Fin N, M₀ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (C p) i).trans (hC_bound p)) 2
      _ = (N : ℝ) * M₀ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have htr : 0 ≤ ((Φ p)⁻¹.trace).re := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa [Matrix.starQuadForm_apply, Pi.single_apply] using
      hpos.starQuadForm_re_nonneg (Pi.single i 1)
  have h2 : (N : ℝ) * (∑ i : Fin N, ‖C p i‖ ^ 2) * ((Φ p)⁻¹.trace).re ≤
      (N : ℝ) * ((N : ℝ) * M₀ ^ 2) * ((Φ p)⁻¹.trace).re := by
    gcongr
  nlinarith

/-- Orthogonality of `C = spatialFourierTransform2D K c` to `δh ∈ admissibleSpectralSubspace K Φ`
under the dual `L²(Φ⁻¹)` minimality condition `∫ p, Re(((Φ p)⁻¹).starQuadForm (C p)) dp < ∞`. -/
lemma integral_dotProduct_star_eq_zero_of_mem_admissible
    {K : Set (ℝ × ℝ)} (hK : IsClosed K) {c : ℝ × ℝ → (Fin N → ℂ)}
    (hc : IntegrableOn c K volume)
    (hC : Integrable (spatialFourierTransform2D K c) volume)
    {Φ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hΦ : IsPosDefSpectralDensity2D Φ)
    (hMin : Integrable
      (fun p : ℝ × ℝ ↦ (((Φ p)⁻¹).starQuadForm (spatialFourierTransform2D K c p)).re)
      volume)
    {δh : ℝ × ℝ → (Fin N → ℂ)} (hδh : δh ∈ admissibleSpectralSubspace K Φ) :
    ∫ p : ℝ × ℝ, spatialFourierTransform2D K c p ⬝ᵥ star (δh p) = 0 := by
  set C := spatialFourierTransform2D K c
  have hspan_zero : ∀ g ∈ outsideDomainHarmonicSpan (N := N) K,
      ∫ p : ℝ × ℝ, C p ⬝ᵥ star (g p) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg_gen =>
      rcases hg_gen with ⟨x, hxK, v, rfl⟩
      let f : ℝ × ℝ → (Fin N → ℂ) := fun p ↦
        Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) • C p
      have hexp_eq : (fun p : ℝ × ℝ ↦
          C p ⬝ᵥ star (Complex.exp (Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) • v)) =
          fun p : ℝ × ℝ ↦ f p ⬝ᵥ star v := by
        ext p
        have hconj : star (Complex.exp (Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ))) =
            Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          simp [Complex.conj_I, neg_mul]
        dsimp [f]
        simp only [smul_eq_mul, star_smul, hconj, dotProduct_smul, smul_dotProduct]
      rw [hexp_eq]
      have hint_exp : Integrable f volume := by
        refine Integrable.mono' hC.norm ?_ (.of_forall fun p ↦ ?_)
        · refine (Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_fst).add
              (continuous_const.mul continuous_snd))))).aestronglyMeasurable.smul hC.1
        · have hexp_arg : -Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ) =
              ((-(x.1 * p.1 + x.2 * p.2) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          dsimp [f]
          rw [norm_smul, hexp_arg, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hdot : (∫ p : ℝ × ℝ, f p ⬝ᵥ star v) = (∫ p : ℝ × ℝ, f p) ⬝ᵥ star v := by
        let L : Fin N → (Fin N → ℂ) →L[ℝ] ℂ := fun i ↦
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).restrictScalars ℝ
        have hi : ∀ i : Fin N, Integrable (fun p : ℝ × ℝ ↦ f p i * star (v i)) volume :=
          fun i ↦ ((L i).integrable_comp hint_exp).mul_const (star (v i))
        change ∫ p : ℝ × ℝ, ∑ i : Fin N, f p i * star (v i) =
          ∑ i : Fin N, (∫ p : ℝ × ℝ, f p) i * star (v i)
        rw [integral_finsetSum Finset.univ fun i _ ↦ hi i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 := integral_mul_const (μ := volume) (star (v i)) (fun p : ℝ × ℝ ↦ f p i)
        have h2 : (∫ p : ℝ × ℝ, f p i) = (∫ p : ℝ × ℝ, f p) i :=
          (L i).integral_comp_comm hint_exp
        rw [h1, h2]
      rw [hdot, integral_cexp_neg_smul_spatialFourierTransform2D_eq_zero hK hc hC hxK,
        zero_dotProduct]
    | zero => simp
    | add g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
      have hi₁ := (norm_integral_dotProduct_star_le hC hΦ hMin
        (memWeightedSpectralL2_of_mem_outsideDomainHarmonicSpan hΦ.1 hg₁)).1
      have hi₂ := (norm_integral_dotProduct_star_le hC hΦ hMin
        (memWeightedSpectralL2_of_mem_outsideDomainHarmonicSpan hΦ.1 hg₂)).1
      have hadd : (fun p : ℝ × ℝ ↦ C p ⬝ᵥ star ((g₁ + g₂) p)) =
          fun p : ℝ × ℝ ↦ C p ⬝ᵥ star (g₁ p) + C p ⬝ᵥ star (g₂ p) := by
        ext p
        simp [dotProduct_add]
      rw [hadd, integral_add hi₁ hi₂, ih₁, ih₂, add_zero]
    | smul a g _ ih =>
      have hsm : (fun p : ℝ × ℝ ↦ C p ⬝ᵥ star ((a • g) p)) =
          fun p : ℝ × ℝ ↦ star a * (C p ⬝ᵥ star (g p)) := by
        ext p
        simp [dotProduct_smul]
      rw [hsm, integral_const_mul, ih, mul_zero]
  set M := Real.sqrt (∫ p : ℝ × ℝ, (((Φ p)⁻¹).starQuadForm (C p)).re)
  have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
  have hnorm_zero : ‖∫ p : ℝ × ℝ, C p ⬝ᵥ star (δh p)‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set η := ε / (M + 1)
    have hη_pos : 0 < η := div_pos hε (by linarith)
    obtain ⟨g, hg_span, hg_L2, hg_dist⟩ := hδh.2 (η ^ 2) (sq_pos_of_pos hη_pos)
    have hsub_L2 := memWeightedSpectralL2_sub hΦ.1.1 hΦ.1.posSemidef hδh.1 hg_L2
    obtain ⟨hint_sub, hnorm_sub⟩ := norm_integral_dotProduct_star_le hC hΦ hMin hsub_L2
    obtain ⟨hint_g, _⟩ := norm_integral_dotProduct_star_le hC hΦ hMin hg_L2
    have hsplit : (fun p : ℝ × ℝ ↦ C p ⬝ᵥ star (δh p)) =
        fun p : ℝ × ℝ ↦ C p ⬝ᵥ star ((δh - g) p) + C p ⬝ᵥ star (g p) := by
      ext p
      simp [dotProduct_sub]
    rw [hsplit, integral_add hint_sub hint_g, hspan_zero g hg_span, add_zero]
    have hsqrt_le : Real.sqrt (weightedSpectralNormSq Φ (δh - g)) ≤ η := by
      calc
        Real.sqrt (weightedSpectralNormSq Φ (δh - g)) ≤ Real.sqrt (η ^ 2) :=
          Real.sqrt_le_sqrt hg_dist.le
        _ = η := Real.sqrt_sq hη_pos.le
    calc
      ‖∫ p : ℝ × ℝ, C p ⬝ᵥ star ((δh - g) p)‖ ≤
          M * Real.sqrt (weightedSpectralNormSq Φ (δh - g)) := hnorm_sub
      _ ≤ M * η := mul_le_mul_of_nonneg_left hsqrt_le hM_nonneg
      _ ≤ (M + 1) * η := by nlinarith
      _ = ε := by dsimp [η]; field_simp
  exact norm_eq_zero.mp hnorm_zero

/-- Predicate that `h` is a mean-square optimal linear spectral characteristic in `L₂^{K-}(F + G)`
for spectral densities `(F, G)`. -/
def IsOptimalSpectralCharacteristic (K : Set (ℝ × ℝ)) (A : ℝ × ℝ → (Fin N → ℂ))
    (F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (h : ℝ × ℝ → (Fin N → ℂ)) : Prop :=
  h ∈ admissibleSpectralSubspace K (F + G) ∧
    ∀ h' ∈ admissibleSpectralSubspace K (F + G),
      spectralEstimationMSE A h F G ≤ spectralEstimationMSE A h' F G

/-- Definitional unfolding of `ProbabilityTheory.IsOptimalSpectralCharacteristic`. -/
lemma isOptimalSpectralCharacteristic_def (K : Set (ℝ × ℝ)) (A : ℝ × ℝ → (Fin N → ℂ))
    (F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (h : ℝ × ℝ → (Fin N → ℂ)) :
    IsOptimalSpectralCharacteristic K A F G h ↔
      h ∈ admissibleSpectralSubspace K (F + G) ∧
        ∀ h' ∈ admissibleSpectralSubspace K (F + G),
          spectralEstimationMSE A h F G ≤ spectralEstimationMSE A h' F G :=
  Iff.rfl

/-- Variational optimality of the Wiener spectral characteristic
`h⁰ = wienerSpectralCharacteristic A C F₀ G₀`:
when `K` is closed, `C = spatialFourierTransform2D K c` satisfies the Fourier inversion and dual
`L²((F₀ + G₀)⁻¹)` minimality hypotheses, `HasFiniteSpectralMSE A h₀ F₀ G₀`, and
`h₀ ∈ admissibleSpectralSubspace K (F₀ + G₀)`, `h₀` minimizes `spectralEstimationMSE A · F₀ G₀`
over all `h ∈ admissibleSpectralSubspace K (F₀ + G₀)`. -/
theorem isOptimalSpectralCharacteristic_wiener
    {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    {A c : ℝ × ℝ → (Fin N → ℂ)}
    (hc : IntegrableOn c K volume)
    (hC : Integrable (spatialFourierTransform2D K c) volume)
    {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hF₀ : IsSpectralDensity2D F₀) (hG₀ : IsSpectralDensity2D G₀)
    (hPos : IsPosDefSpectralDensity2D (F₀ + G₀))
    (hMin : Integrable (fun p : ℝ × ℝ ↦
      (((F₀ + G₀) p)⁻¹).starQuadForm (spatialFourierTransform2D K c p) |>.re) volume)
    (hFin : HasFiniteSpectralMSE A (wienerSpectralCharacteristic A
      (spatialFourierTransform2D K c) F₀ G₀) F₀ G₀)
    (hMem : wienerSpectralCharacteristic A (spatialFourierTransform2D K c) F₀ G₀ ∈
      admissibleSpectralSubspace K (F₀ + G₀)) :
    IsOptimalSpectralCharacteristic K A F₀ G₀
      (wienerSpectralCharacteristic A (spatialFourierTransform2D K c) F₀ G₀) := by
  set C := spatialFourierTransform2D K c
  set h₀ := wienerSpectralCharacteristic A C F₀ G₀
  refine ⟨hMem, fun h hh ↦ ?_⟩
  set δh := h - h₀
  have hδh_mem : δh ∈ admissibleSpectralSubspace K (F₀ + G₀) := by
    refine ⟨memWeightedSpectralL2_sub hPos.1.1 hPos.1.posSemidef hh.1 hMem.1, fun ε hε ↦ ?_⟩
    obtain ⟨g₁, hg₁_span, hg₁_L2, hg₁_lt⟩ := hh.2 (ε / 4) (by positivity)
    obtain ⟨g₀, hg₀_span, hg₀_L2, hg₀_lt⟩ := hMem.2 (ε / 4) (by positivity)
    refine ⟨g₁ - g₀, Submodule.sub_mem _ hg₁_span hg₀_span,
      memWeightedSpectralL2_sub hPos.1.1 hPos.1.posSemidef hg₁_L2 hg₀_L2, ?_⟩
    have hsub_eq : δh - (g₁ - g₀) = (h - g₁) - (h₀ - g₀) := by
      dsimp [δh]
      abel
    rw [hsub_eq, weightedSpectralNormSq_def]
    have hle : ∀ p, (((F₀ + G₀) p).starQuadForm (((h - g₁) - (h₀ - g₀)) p)).re ≤
        2 * (((F₀ + G₀) p).starQuadForm ((h - g₁) p)).re +
          2 * (((F₀ + G₀) p).starQuadForm ((h₀ - g₀) p)).re := by
      intro p
      have hadd := (hPos.1.posSemidef p).starQuadForm_re_nonneg ((h - g₁) p + (h₀ - g₀) p)
      rw [quadForm_add_hermitian (hPos.1.isHermitian p)] at hadd
      rw [Pi.sub_apply, quadForm_sub_hermitian (hPos.1.isHermitian p)]
      linarith
    have hint1 := (memWeightedSpectralL2_sub hPos.1.1 hPos.1.posSemidef hh.1 hg₁_L2).2
    have hint2 := (memWeightedSpectralL2_sub hPos.1.1 hPos.1.posSemidef hMem.1 hg₀_L2).2
    have hint_diff := (memWeightedSpectralL2_sub hPos.1.1 hPos.1.posSemidef
      (memWeightedSpectralL2_sub hPos.1.1 hPos.1.posSemidef hh.1 hg₁_L2)
      (memWeightedSpectralL2_sub hPos.1.1 hPos.1.posSemidef hMem.1 hg₀_L2)).2
    have him := integral_mono hint_diff ((hint1.const_mul 2).add (hint2.const_mul 2)) hle
    have him2 : (∫ p, 2 * (((F₀ + G₀) p).starQuadForm ((h - g₁) p)).re +
        2 * (((F₀ + G₀) p).starQuadForm ((h₀ - g₀) p)).re) =
        2 * (∫ p, (((F₀ + G₀) p).starQuadForm ((h - g₁) p)).re) +
          2 * (∫ p, (((F₀ + G₀) p).starQuadForm ((h₀ - g₀) p)).re) := by
      rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
        integral_const_mul]
    rw [weightedSpectralNormSq_def] at hg₁_lt hg₀_lt
    have hlt : ∫ p, (((F₀ + G₀) p).starQuadForm (((h - g₁) - (h₀ - g₀)) p)).re < ε := by
      calc
        ∫ p, (((F₀ + G₀) p).starQuadForm (((h - g₁) - (h₀ - g₀)) p)).re ≤
            ∫ p, ((fun p ↦ 2 * (((F₀ + G₀) p).starQuadForm ((h - g₁) p)).re) +
              (fun p ↦ 2 * (((F₀ + G₀) p).starQuadForm ((h₀ - g₀) p)).re)) p := him
        _ = 2 * (∫ p, (((F₀ + G₀) p).starQuadForm ((h - g₁) p)).re) +
            2 * (∫ p, (((F₀ + G₀) p).starQuadForm ((h₀ - g₀) p)).re) := him2
        _ < 2 * (ε / 4) + 2 * (ε / 4) := by linarith
        _ = ε := by ring
    exact hlt
  have h_orth : ∫ p : ℝ × ℝ, C p ⬝ᵥ star (δh p) = 0 :=
    integral_dotProduct_star_eq_zero_of_mem_admissible hK hc hC hPos hMin hδh_mem
  have h_orth_re : ∫ p : ℝ × ℝ, (C p ⬝ᵥ star (δh p)).re = 0 := by
    have hint_c := (norm_integral_dotProduct_star_le hC hPos hMin hδh_mem.1).1
    have hre := (integral_re hint_c).symm
    simp only [RCLike.re_to_complex] at hre
    rw [h_orth, Complex.zero_re] at hre
    exact hre.symm
  have h_cross_cancel : ∀ p : ℝ × ℝ,
      ((F₀ p).starQuadForm (A p - h p)).re + ((G₀ p).starQuadForm (h p)).re =
        (((F₀ p).starQuadForm (A p - h₀ p)).re + ((G₀ p).starQuadForm (h₀ p)).re) +
          (((F₀ + G₀) p).starQuadForm (δh p)).re - 2 * (C p ⬝ᵥ star (δh p)).re := by
    intro p
    have hAh : A p - h p = (A p - h₀ p) - δh p := by
      dsimp [δh]
      abel
    have hh_eq : h p = h₀ p + δh p := by
      dsimp [δh]
      abel
    rw [hAh, hh_eq, quadForm_sub_hermitian (hF₀.isHermitian p),
      quadForm_add_hermitian (hG₀.isHermitian p)]
    have hPhi_eq : (((F₀ + G₀) p).starQuadForm (δh p)).re =
        ((F₀ p).starQuadForm (δh p)).re + ((G₀ p).starQuadForm (δh p)).re := by
      simp only [Pi.add_apply, Matrix.starQuadForm_add, Complex.add_re]
    have hcross_eq : (A p - h₀ p) ⬝ᵥ (F₀ p *ᵥ star (δh p)) -
        h₀ p ⬝ᵥ (G₀ p *ᵥ star (δh p)) = C p ⬝ᵥ star (δh p) := by
      have hunit := hPos.isUnit_det p
      have h1 : (A p - h₀ p) ⬝ᵥ (F₀ p *ᵥ star (δh p)) =
          ((F₀ p)ᵀ *ᵥ (A p - h₀ p)) ⬝ᵥ star (δh p) := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      have h2 : h₀ p ⬝ᵥ (G₀ p *ᵥ star (δh p)) =
          ((G₀ p)ᵀ *ᵥ h₀ p) ⬝ᵥ star (δh p) := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      rw [h1, h2, ← sub_dotProduct]
      congr 1
      have hsum_h0 : (F₀ p + G₀ p)ᵀ *ᵥ h₀ p = (F₀ p)ᵀ *ᵥ A p - C p := by
        dsimp [h₀, wienerSpectralCharacteristic]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul (F₀ p + G₀ p) hunit, Matrix.transpose_one, Matrix.one_mulVec]
      rw [Matrix.transpose_add, Matrix.add_mulVec] at hsum_h0
      rw [Matrix.mulVec_sub]
      calc
        (F₀ p)ᵀ *ᵥ A p - (F₀ p)ᵀ *ᵥ h₀ p - (G₀ p)ᵀ *ᵥ h₀ p =
            (F₀ p)ᵀ *ᵥ A p - ((F₀ p)ᵀ *ᵥ h₀ p + (G₀ p)ᵀ *ᵥ h₀ p) := by abel
        _ = (F₀ p)ᵀ *ᵥ A p - ((F₀ p)ᵀ *ᵥ A p - C p) := by rw [hsum_h0]
        _ = C p := by abel
    have hcross_re : ((A p - h₀ p) ⬝ᵥ (F₀ p *ᵥ star (δh p))).re -
        (h₀ p ⬝ᵥ (G₀ p *ᵥ star (δh p))).re = (C p ⬝ᵥ star (δh p)).re := by
      rw [← Complex.sub_re, hcross_eq]
    rw [hPhi_eq]
    linarith
  rw [spectralEstimationMSE_def, spectralEstimationMSE_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_c_re : Integrable (fun p : ℝ × ℝ ↦ 2 * (C p ⬝ᵥ star (δh p)).re) volume :=
    (norm_integral_dotProduct_star_le hC hPos hMin hδh_mem.1).1.re.const_mul 2
  have hint_sum : Integrable (fun p : ℝ × ℝ ↦
      (((F₀ p).starQuadForm (A p - h₀ p)).re + ((G₀ p).starQuadForm (h₀ p)).re) +
        (((F₀ + G₀) p).starQuadForm (δh p)).re) volume :=
    hFin.add hδh_mem.1.2
  have heq_fn : (fun p : ℝ × ℝ ↦
      ((F₀ p).starQuadForm (A p - h p)).re + ((G₀ p).starQuadForm (h p)).re) =
      fun p : ℝ × ℝ ↦
        (((F₀ p).starQuadForm (A p - h₀ p)).re + ((G₀ p).starQuadForm (h₀ p)).re) +
          (((F₀ + G₀) p).starQuadForm (δh p)).re - 2 * (C p ⬝ᵥ star (δh p)).re :=
    funext h_cross_cancel
  rw [heq_fn, integral_sub hint_sum hint_c_re, integral_add hFin hδh_mem.1.2,
    integral_const_mul, h_orth_re, mul_zero, sub_zero]
  have hnonneg : 0 ≤ ∫ p : ℝ × ℝ, (((F₀ + G₀) p).starQuadForm (δh p)).re :=
    integral_nonneg fun p ↦ (hPos.1.posSemidef p).starQuadForm_re_nonneg (δh p)
  linarith

end AdmissibleSubspace

end ProbabilityTheory
