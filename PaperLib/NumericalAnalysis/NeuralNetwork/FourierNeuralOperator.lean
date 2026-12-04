/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.PeriodicVector.SobolevBall
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Data.Matrix.Basic
import TauCeti.Analysis.Fourier.Monomial

/-!
# Fourier Neural Operators on Multidimensional Periodic Domains

This module formalizes Fourier Neural Operators (FNOs) acting on vector-valued periodic $L^2$
functions
`UnitAddTorus.TorusEuclideanL2 d_x d_out` ($L^2(\mathbb{T}^{d_x}; \mathbb{R}^{d_{\mathrm{out}}})$):
spectral convolution layers `NeuralNetwork.FourierNeuralLayer`, multilayer architectures
`NeuralNetwork.PeriodicFNO`, their $L^2$ realizations and global Lipschitz continuity, and
parameter- and output-constrained hypothesis classes `NeuralNetwork.fnoHypothesisClass` and
`NeuralNetwork.fnoConstrainedClass`.

## Main declarations

- `NeuralNetwork.exists_lipschitzWith_relu`: existence of a Lipschitz constant for `relu`.
- `NeuralNetwork.FourierNeuralLayer`, `NeuralNetwork.FourierNeuralLayer.spectralConv`,
  `NeuralNetwork.FourierNeuralLayer.spectralConvCLM`,
  `NeuralNetwork.FourierNeuralLayer.torusCosCoeff_spectralConvCLM`,
  `NeuralNetwork.FourierNeuralLayer.torusSinCoeff_spectralConvCLM`,
  `NeuralNetwork.FourierNeuralLayer.evalLp`,
  `NeuralNetwork.FourierNeuralLayer.exists_lipschitzWith_evalLp`:
  Fourier spectral convolution layers combining local pointwise mixing with truncated Fourier
  modewise multiplication.
- `NeuralNetwork.PeriodicFNO`, `NeuralNetwork.PeriodicFNO.realizeLp`,
  `NeuralNetwork.PeriodicFNO.exists_lipschitzWith_realizeLp`,
  `NeuralNetwork.PeriodicFNO.continuous_realizeLp`, `NeuralNetwork.PeriodicFNO.ParamBounded`:
  multilayer FNO architectures with affine lifting and projection, Lipschitz continuity on $L^2$,
  and uniform entrywise parameter bounds.
- `NeuralNetwork.FNOArchitectureSpec`, `NeuralNetwork.fnoHypothesisClass`,
  `NeuralNetwork.fnoConstrainedClass`, `NeuralNetwork.mem_fnoConstrainedClass_norm_le`,
  `NeuralNetwork.mem_fnoConstrainedClass_continuous`,
  `NeuralNetwork.neg_id_mem_fnoConstrainedClass`: unconstrained and Sobolev-ball output-constrained
  FNO hypothesis classes, plus an exact realization of the negation operator $u \mapsto -u$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace NeuralNetwork

/-! ### 1. Pointwise Lipschitz Composition and Affine `L²` Layers -/

section Helpers

private lemma norm_continuousMap_toLp_le {d_x : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopologyEither (UnitAddTorus (Fin d_x)) E]
    (f : C(UnitAddTorus (Fin d_x), E)) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ x, ‖f x‖ ≤ C) :
    ‖ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d_x))) ℝ f‖ ≤ C := by
  let u : TorusVectorL2 d_x E :=
    ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d_x))) ℝ f
  have hsq : ‖u‖ ^ 2 ≤ C ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (fun x ↦ ⟪(u : UnitAddTorus (Fin d_x) → E) x,
        (u : UnitAddTorus (Fin d_x) → E) x⟫_ℝ) =ᵐ[volume] fun x ↦ ‖f x‖ ^ 2 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume f] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hcongr]
    have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume : Measure (UnitAddTorus (Fin d_x))) :=
      (f.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ x : UnitAddTorus (Fin d_x), ‖f x‖ ^ 2
        ≤ ∫ _ : UnitAddTorus (Fin d_x), C ^ 2 :=
          integral_mono hint (integrable_const _) fun x ↦
            pow_le_pow_left₀ (norm_nonneg _) (hle x) 2
      _ = C ^ 2 := by rw [integral_const, MeasureTheory.probReal_univ, one_smul]
  nlinarith [norm_nonneg u, hC]

private lemma memLp_comp_of_lipschitz {d_x : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) (u : TorusVectorL2 d_x E) :
    MemLp (fun x ↦ f ((u : UnitAddTorus (Fin d_x) → E) x)) 2
      (volume : Measure (UnitAddTorus (Fin d_x))) := by
  have hsm : AEStronglyMeasurable (fun x ↦ f ((u : UnitAddTorus (Fin d_x) → E) x))
      (volume : Measure (UnitAddTorus (Fin d_x))) :=
    hf.continuous.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable
  have hbound : MemLp (fun x ↦ ‖f 0‖ + (K : ℝ) * ‖(u : UnitAddTorus (Fin d_x) → E) x‖) 2
      (volume : Measure (UnitAddTorus (Fin d_x))) :=
    (memLp_const ‖f 0‖).add ((Lp.memLp u).norm.const_mul (K : ℝ))
  refine hbound.mono hsm (Filter.Eventually.of_forall fun x ↦ ?_)
  have hdist : ‖f ((u : UnitAddTorus (Fin d_x) → E) x) - f 0‖ ≤
      (K : ℝ) * ‖(u : UnitAddTorus (Fin d_x) → E) x‖ := by
    simpa only [dist_eq_norm, sub_zero] using
      hf.dist_le_mul ((u : UnitAddTorus (Fin d_x) → E) x) 0
  have hnorm : ‖f ((u : UnitAddTorus (Fin d_x) → E) x)‖ ≤
      ‖f 0‖ + (K : ℝ) * ‖(u : UnitAddTorus (Fin d_x) → E) x‖ :=
    (norm_le_norm_sub_add (f ((u : UnitAddTorus (Fin d_x) → E) x)) (f 0)).trans (by linarith)
  simpa only [Real.norm_of_nonneg
    (by positivity : 0 ≤ ‖f 0‖ + (K : ℝ) * ‖(u : UnitAddTorus (Fin d_x) → E) x‖)] using hnorm

private def applyPointwiseLp {d_x : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : E → E) (hf : ∃ K : ℝ≥0, LipschitzWith K f) (u : TorusVectorL2 d_x E) :
    TorusVectorL2 d_x E :=
  (memLp_comp_of_lipschitz f hf.choose_spec u).toLp
    (fun x ↦ f ((u : UnitAddTorus (Fin d_x) → E) x))

private lemma coeFn_applyPointwiseLp {d_x : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : E → E) (hf : ∃ K : ℝ≥0, LipschitzWith K f) (u : TorusVectorL2 d_x E) :
    ((applyPointwiseLp f hf u : TorusVectorL2 d_x E) : UnitAddTorus (Fin d_x) → E) =ᵐ[volume]
      fun x ↦ f ((u : UnitAddTorus (Fin d_x) → E) x) :=
  (memLp_comp_of_lipschitz f hf.choose_spec u).coeFn_toLp

private lemma lipschitzWith_applyPointwiseLp {d_x : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → E} {K : ℝ≥0} (hK : LipschitzWith K f)
    (hf : ∃ K' : ℝ≥0, LipschitzWith K' f) :
    LipschitzWith K (applyPointwiseLp (d_x := d_x) f hf) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖applyPointwiseLp (d_x := d_x) f hf u₁ - applyPointwiseLp (d_x := d_x) f hf u₂‖ ^ 2 ≤
      ((K : ℝ) * ‖u₁ - u₂‖) ^ 2 := by
    have hnorm1 : ‖applyPointwiseLp (d_x := d_x) f hf u₁ -
        applyPointwiseLp (d_x := d_x) f hf u₂‖ ^ 2 =
        ∫ x : UnitAddTorus (Fin d_x),
          ‖f ((u₁ : _ → E) x) - f ((u₂ : _ → E) x)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (applyPointwiseLp f hf u₁) (applyPointwiseLp f hf u₂),
        coeFn_applyPointwiseLp f hf u₁, coeFn_applyPointwiseLp f hf u₂] with x hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq]
    have hnorm2 : ‖u₁ - u₂‖ ^ 2 =
        ∫ x : UnitAddTorus (Fin d_x), ‖(u₁ : _ → E) x - (u₂ : _ → E) x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₁ u₂] with x hs
      rw [hs, Pi.sub_apply, real_inner_self_eq_norm_sq]
    rw [hnorm1, mul_pow, hnorm2, ← integral_const_mul]
    have hi1 : Integrable (fun x : UnitAddTorus (Fin d_x) ↦
        ‖f ((u₁ : _ → E) x) - f ((u₂ : _ → E) x)‖ ^ 2) volume := by
      have hm := (Lp.memLp (applyPointwiseLp f hf u₁ - applyPointwiseLp f hf u₂)).norm.integrable_sq
      refine hm.congr ?_
      filter_upwards [Lp.coeFn_sub (applyPointwiseLp f hf u₁) (applyPointwiseLp f hf u₂),
        coeFn_applyPointwiseLp f hf u₁, coeFn_applyPointwiseLp f hf u₂] with x hs h1 h2
      simp only [hs, Pi.sub_apply, h1, h2]
    have hi2 : Integrable (fun x : UnitAddTorus (Fin d_x) ↦
        ‖(u₁ : _ → E) x - (u₂ : _ → E) x‖ ^ 2) volume := by
      refine (Lp.memLp (u₁ - u₂)).norm.integrable_sq.congr ?_
      filter_upwards [Lp.coeFn_sub u₁ u₂] with x hs
      simp only [hs, Pi.sub_apply]
    refine integral_mono hi1 (hi2.const_mul ((K : ℝ) ^ 2)) fun x ↦ ?_
    have hpt : ‖f ((u₁ : _ → E) x) - f ((u₂ : _ → E) x)‖ ≤
        (K : ℝ) * ‖(u₁ : _ → E) x - (u₂ : _ → E) x‖ := by
      simpa only [dist_eq_norm] using hK.dist_le_mul ((u₁ : _ → E) x) ((u₂ : _ → E) x)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hpt 2
  nlinarith [norm_nonneg (applyPointwiseLp (d_x := d_x) f hf u₁ - applyPointwiseLp f hf u₂),
    mul_nonneg K.coe_nonneg (norm_nonneg (u₁ - u₂))]

private def vecAct (act : ℝ → ℝ) {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ act (z.ofLp i)

private lemma lipschitzWith_vecAct {act : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K act)
    (d : ℕ) : LipschitzWith K (vecAct act (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖vecAct act z₁ - vecAct act z₂‖ ^ 2 ≤ ((K : ℝ) * ‖z₁ - z₂‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : |act (z₁.ofLp i) - act (z₂.ofLp i)| ≤ (K : ℝ) * |z₁.ofLp i - z₂.ofLp i| := by
      simpa only [Real.dist_eq] using hK.dist_le_mul (z₁.ofLp i) (z₂.ofLp i)
    simpa only [vecAct, Real.norm_eq_abs, PiLp.sub_apply, WithLp.ofLp_toLp, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) hi 2
  nlinarith [norm_nonneg (vecAct act z₁ - vecAct act z₂),
    mul_nonneg K.coe_nonneg (norm_nonneg (z₁ - z₂))]

private def matrixCLM {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  W.toEuclideanLin.toContinuousLinearMap

private def affineLayerLp {d_x d_in d_out : ℕ} (A : AffineLayer d_in d_out)
    (u : TorusEuclideanL2 d_x d_in) : TorusEuclideanL2 d_x d_out :=
  (matrixCLM A.weight).compLpL 2 volume u + Lp.const 2 volume (WithLp.toLp 2 A.bias)

private lemma coeFn_affineLayerLp {d_x d_in d_out : ℕ} (A : AffineLayer d_in d_out)
    (u : TorusEuclideanL2 d_x d_in) :
    ((affineLayerLp A u : TorusEuclideanL2 d_x d_out) :
      UnitAddTorus (Fin d_x) → EuclideanSpace ℝ (Fin d_out)) =ᵐ[volume]
      fun x ↦ WithLp.toLp 2 (A.weight.mulVec ((u : _ → EuclideanSpace ℝ (Fin d_in)) x).ofLp +
        A.bias) := by
  let L : TorusEuclideanL2 d_x d_in →L[ℝ] TorusEuclideanL2 d_x d_out :=
    (matrixCLM A.weight).compLpL 2 volume
  let b : TorusEuclideanL2 d_x d_out := Lp.const 2 volume (WithLp.toLp 2 A.bias)
  filter_upwards [Lp.coeFn_add (L u) b, (matrixCLM A.weight).coeFn_compLpL u,
    Lp.coeFn_const 2 (volume : Measure (UnitAddTorus (Fin d_x))) (WithLp.toLp 2 A.bias)] with
    x hadd hlin hbias
  dsimp only [affineLayerLp]
  rw [hadd, Pi.add_apply, hlin, hbias]
  rfl

private lemma exists_lipschitzWith_affineLayerLp {d_x d_in d_out : ℕ}
    (A : AffineLayer d_in d_out) :
    ∃ C : ℝ≥0, LipschitzWith C (affineLayerLp (d_x := d_x) A) := by
  let L : TorusEuclideanL2 d_x d_in →L[ℝ] TorusEuclideanL2 d_x d_out :=
    (matrixCLM A.weight).compLpL 2 volume
  refine ⟨‖L‖₊, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  simpa only [affineLayerLp, dist_add_right] using L.lipschitzWith.dist_le_mul u₁ u₂

private def vecComplexCoeff {d_x d_c : ℕ} (v : TorusEuclideanL2 d_x d_c)
    (k : Fin d_x → ℤ) (j : Fin d_c) : ℂ :=
  ⟨(torusCosCoeff v k).ofLp j, (torusSinCoeff v k).ofLp j⟩

private lemma vecComplexCoeff_neg {d_x d_c : ℕ} (v : TorusEuclideanL2 d_x d_c)
    (k : Fin d_x → ℤ) (j : Fin d_c) :
    vecComplexCoeff v (-k) j = star (vecComplexCoeff v k j) := by
  apply Complex.ext <;> simp [vecComplexCoeff]

private lemma norm_vecComplexCoeff_le {d_x d_c : ℕ} (v : TorusEuclideanL2 d_x d_c)
    (k : Fin d_x → ℤ) (j : Fin d_c) : ‖vecComplexCoeff v k j‖ ≤ ‖v‖ := by
  have hsq : ‖vecComplexCoeff v k j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hc : ((torusCosCoeff v k).ofLp j) ^ 2 ≤ ‖torusCosCoeff v k‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun r ↦ ‖(torusCosCoeff v k).ofLp r‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hs : ((torusSinCoeff v k).ofLp j) ^ 2 ≤ ‖torusSinCoeff v k‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun r ↦ ‖(torusSinCoeff v k).ofLp r‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    calc Complex.normSq (vecComplexCoeff v k j)
        = ((torusCosCoeff v k).ofLp j) ^ 2 + ((torusSinCoeff v k).ofLp j) ^ 2 := by
          simp [vecComplexCoeff, Complex.normSq_apply, sq]
      _ ≤ ‖torusCosCoeff v k‖ ^ 2 + ‖torusSinCoeff v k‖ ^ 2 := add_le_add hc hs
      _ ≤ ‖v‖ ^ 2 := norm_sq_torusCoeff_le_norm_sq v k
  nlinarith [norm_nonneg (vecComplexCoeff v k j), norm_nonneg v]

end Helpers

/-! ### 2. Fourier Neural Operator Layers and Realizations -/

section FNOArchitecture

/-- Existence of a Lipschitz constant for `NeuralNetwork.relu`. -/
theorem exists_lipschitzWith_relu : ∃ K : ℝ≥0, LipschitzWith K relu :=
  ⟨1, lipschitzWith_relu⟩

/-- A single Fourier neural operator layer over `UnitAddTorus (Fin d_x)` with `d_c` latent
channels and Fourier mode cutoff `k_max`. -/
structure FourierNeuralLayer (d_x d_c k_max : ℕ) where
  /-- Pointwise local linear weight matrix `W ∈ ℝ^{d_c × d_c}`. -/
  weight : Matrix (Fin d_c) (Fin d_c) ℝ
  /-- Channel bias vector `b ∈ ℝ^{d_c}`. -/
  bias : Fin d_c → ℝ
  /-- Modewise spectral convolution matrices `R(k) ∈ ℂ^{d_c × d_c}`. -/
  spectralWeight : (Fin d_x → ℤ) → Matrix (Fin d_c) (Fin d_c) ℂ
  /-- Conjugate symmetry `R(-k) = R(k)*_entrywise` ensuring real-valued physical outputs. -/
  spectralWeight_neg : ∀ k, spectralWeight (-k) = (spectralWeight k).map star

namespace FourierNeuralLayer

private def spectralModeOutput {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (v : TorusEuclideanL2 d_x d_c) (k : Fin d_x → ℤ) (i : Fin d_c) : ℂ :=
  ∑ j : Fin d_c, L.spectralWeight k i j * vecComplexCoeff v k j

private lemma spectralModeOutput_neg {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (v : TorusEuclideanL2 d_x d_c) (k : Fin d_x → ℤ) (i : Fin d_c) :
    L.spectralModeOutput v (-k) i = star (L.spectralModeOutput v k i) := by
  simp only [spectralModeOutput, star_sum, star_mul, vecComplexCoeff_neg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwt : L.spectralWeight (-k) i j = star (L.spectralWeight k i j) :=
    congrArg (fun M : Matrix _ _ ℂ ↦ M i j) (L.spectralWeight_neg k)
  rw [hwt, mul_comm]

/-- Spectral convolution operator `K_R v` as a continuous vector-valued trigonometric polynomial
on `UnitAddTorus (Fin d_x)` with cutoff box `[-k_max, k_max]^{d_x} = torusModeBox d_x (k_max + 1)`.
-/
def spectralConv {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (v : TorusEuclideanL2 d_x d_c) :
    C(UnitAddTorus (Fin d_x), EuclideanSpace ℝ (Fin d_c)) :=
  torusVectorTrigPoly (torusModeBox d_x (k_max + 1))
    (fun k ↦ WithLp.toLp 2 fun i ↦ (L.spectralModeOutput v k i).re)
    (fun k ↦ WithLp.toLp 2 fun i ↦ (L.spectralModeOutput v k i).im)

/-- Componentwise Fourier-series evaluation formula for `FourierNeuralLayer.spectralConv`. -/
theorem spectralConv_apply {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (v : TorusEuclideanL2 d_x d_c) (x : UnitAddTorus (Fin d_x)) (i : Fin d_c) :
    (L.spectralConv v x).ofLp i =
      ∑ k ∈ torusModeBox d_x (k_max + 1),
        ((∑ j : Fin d_c, L.spectralWeight k i j *
            ((torusCosCoeff v k).ofLp j + Complex.I * (torusSinCoeff v k).ofLp j)) *
          mFourier k x).re := by
  rw [spectralConv, torusVectorTrigPoly_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvc : ∀ j, vecComplexCoeff v k j =
      (torusCosCoeff v k).ofLp j + Complex.I * (torusSinCoeff v k).ofLp j := fun j ↦ by
    apply Complex.ext <;> simp [vecComplexCoeff]
  rw [spectralModeOutput]
  simp_rw [hvc]
  rw [Complex.mul_re]
  ring

@[simp]
theorem spectralConv_zero {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max) :
    L.spectralConv 0 = 0 := by
  ext x i
  rw [L.spectralConv_apply]
  change (∑ k ∈ torusModeBox d_x (k_max + 1),
    ((∑ j : Fin d_c, L.spectralWeight k i j *
        ((torusCosCoeff (0 : TorusEuclideanL2 d_x d_c) k).ofLp j +
          Complex.I * (torusSinCoeff (0 : TorusEuclideanL2 d_x d_c) k).ofLp j)) *
      mFourier k x).re) = 0
  simp_rw [torusCosCoeff_lp_zero, torusSinCoeff_lp_zero]
  simp

private lemma norm_spectralConv_le {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (v : TorusEuclideanL2 d_x d_c) (x : UnitAddTorus (Fin d_x)) :
    ‖L.spectralConv v x‖ ≤
      (∑ i : Fin d_c, ∑ k ∈ torusModeBox d_x (k_max + 1), ∑ j : Fin d_c,
        ‖L.spectralWeight k i j‖) * ‖v‖ := by
  have hpi : ‖L.spectralConv v x‖ ≤ ∑ i : Fin d_c, |(L.spectralConv v x).ofLp i| := by
    have hsq : ‖L.spectralConv v x‖ ^ 2 ≤ (∑ i : Fin d_c, |(L.spectralConv v x).ofLp i|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
    nlinarith [norm_nonneg (L.spectralConv v x),
      Finset.sum_nonneg (s := Finset.univ)
        (fun (i : Fin d_c) _ ↦ abs_nonneg ((L.spectralConv v x).ofLp i))]
  refine hpi.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [L.spectralConv_apply v x i, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mFourier_apply, mul_one, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hvc : ((torusCosCoeff v k).ofLp j : ℂ) + Complex.I * (torusSinCoeff v k).ofLp j =
      vecComplexCoeff v k j := by
    apply Complex.ext <;> simp [vecComplexCoeff]
  rw [hvc]
  exact norm_vecComplexCoeff_le v k j

/-- Continuous linear map realizing the spectral convolution `K_R` on
`TorusEuclideanL2 d_x d_c`. -/
def spectralConvCLM {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max) :
    TorusEuclideanL2 d_x d_c →L[ℝ] TorusEuclideanL2 d_x d_c :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ContinuousMap.toLp 2 volume ℝ (L.spectralConv v)
      map_add' := fun v₁ v₂ ↦ by
        rw [← map_add]
        congr 1
        ext x i
        simp only [ContinuousMap.coe_add, Pi.add_apply, PiLp.add_apply, spectralConv_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Complex.add_re, ← add_mul, ← Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcos : (torusCosCoeff (v₁ + v₂) k).ofLp j =
            (torusCosCoeff v₁ k).ofLp j + (torusCosCoeff v₂ k).ofLp j := by
          rw [torusCosCoeff_lp_add, PiLp.add_apply]
        have hsin : (torusSinCoeff (v₁ + v₂) k).ofLp j =
            (torusSinCoeff v₁ k).ofLp j + (torusSinCoeff v₂ k).ofLp j := by
          rw [torusSinCoeff_lp_add, PiLp.add_apply]
        rw [hcos, hsin, Complex.ofReal_add, Complex.ofReal_add]
        ring
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext x i
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
          spectralConv_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hscale : r * ((∑ j : Fin d_c, L.spectralWeight k i j *
              ((torusCosCoeff v k).ofLp j + Complex.I * (torusSinCoeff v k).ofLp j)) *
            mFourier k x).re =
            (((r : ℂ) * ∑ j : Fin d_c, L.spectralWeight k i j *
              ((torusCosCoeff v k).ofLp j + Complex.I * (torusSinCoeff v k).ofLp j)) *
            mFourier k x).re := by
          simp only [mul_assoc, Complex.re_ofReal_mul]
        rw [hscale, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcos : (torusCosCoeff (r • v) k).ofLp j = r * (torusCosCoeff v k).ofLp j := by
          rw [torusCosCoeff_lp_smul, PiLp.smul_apply, smul_eq_mul]
        have hsin : (torusSinCoeff (r • v) k).ofLp j = r * (torusSinCoeff v k).ofLp j := by
          rw [torusSinCoeff_lp_smul, PiLp.smul_apply, smul_eq_mul]
        rw [hcos, hsin, Complex.ofReal_mul, Complex.ofReal_mul]
        ring }
    (∑ i : Fin d_c, ∑ k ∈ torusModeBox d_x (k_max + 1), ∑ j : Fin d_c,
      ‖L.spectralWeight k i j‖)
    fun v ↦ norm_continuousMap_toLp_le (L.spectralConv v) (by positivity)
      (L.norm_spectralConv_le v)

/-- `L.spectralConvCLM v` agrees a.e. with the continuous trigonometric polynomial
`L.spectralConv v`. -/
@[simp]
theorem coeFn_spectralConvCLM {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (v : TorusEuclideanL2 d_x d_c) :
    ((L.spectralConvCLM v : TorusEuclideanL2 d_x d_c) :
      UnitAddTorus (Fin d_x) → EuclideanSpace ℝ (Fin d_c)) =ᵐ[volume] L.spectralConv v :=
  ContinuousMap.coeFn_toLp volume (L.spectralConv v)

/-- Cosine Fourier coefficients of `L.spectralConvCLM v`. -/
@[simp]
theorem torusCosCoeff_spectralConvCLM {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (v : TorusEuclideanL2 d_x d_c) (n : Fin d_x → ℤ) :
    torusCosCoeff (L.spectralConvCLM v) n =
      if n ∈ torusModeBox d_x (k_max + 1) then
        WithLp.toLp 2 fun i ↦ (∑ j : Fin d_c, L.spectralWeight n i j *
          ((torusCosCoeff v n).ofLp j + Complex.I * (torusSinCoeff v n).ofLp j)).re
      else 0 := by
  rw [torusCosCoeff_congr_ae (L.coeFn_spectralConvCLM v), spectralConv,
    torusCosCoeff_torusVectorTrigPoly (fun _ ↦ neg_mem_torusModeBox_iff)]
  · split_ifs with hn
    · ext i
      have hvc : ∀ j, vecComplexCoeff v n j =
          (torusCosCoeff v n).ofLp j + Complex.I * (torusSinCoeff v n).ofLp j := fun j ↦ by
        apply Complex.ext <;> simp [vecComplexCoeff]
      simp [spectralModeOutput, hvc]
    · rfl
  · intro k _
    ext i
    simpa only [WithLp.ofLp_toLp, Complex.star_def, Complex.conj_re] using
      congrArg Complex.re (L.spectralModeOutput_neg v k i)

/-- Sine Fourier coefficients of `L.spectralConvCLM v`. -/
@[simp]
theorem torusSinCoeff_spectralConvCLM {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (v : TorusEuclideanL2 d_x d_c) (n : Fin d_x → ℤ) :
    torusSinCoeff (L.spectralConvCLM v) n =
      if n ∈ torusModeBox d_x (k_max + 1) then
        WithLp.toLp 2 fun i ↦ (∑ j : Fin d_c, L.spectralWeight n i j *
          ((torusCosCoeff v n).ofLp j + Complex.I * (torusSinCoeff v n).ofLp j)).im
      else 0 := by
  rw [torusSinCoeff_congr_ae (L.coeFn_spectralConvCLM v), spectralConv,
    torusSinCoeff_torusVectorTrigPoly (fun _ ↦ neg_mem_torusModeBox_iff)]
  · split_ifs with hn
    · ext i
      have hvc : ∀ j, vecComplexCoeff v n j =
          (torusCosCoeff v n).ofLp j + Complex.I * (torusSinCoeff v n).ofLp j := fun j ↦ by
        apply Complex.ext <;> simp [vecComplexCoeff]
      simp [spectralModeOutput, hvc]
    · rfl
  · intro k _
    ext i
    simpa only [WithLp.ofLp_toLp, Complex.star_def, Complex.conj_im, PiLp.neg_apply] using
      congrArg Complex.im (L.spectralModeOutput_neg v k i)

/-- Action of a Fourier neural operator layer `v ↦ σ(W v + b + K_R v)` on
`TorusEuclideanL2 d_x d_c` for a Lipschitz scalar activation `act`. -/
def evalLp {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (act : ℝ → ℝ) (hact : ∃ K : ℝ≥0, LipschitzWith K act)
    (v : TorusEuclideanL2 d_x d_c) : TorusEuclideanL2 d_x d_c :=
  applyPointwiseLp (vecAct act) ⟨hact.choose, lipschitzWith_vecAct hact.choose_spec d_c⟩
    (affineLayerLp ⟨L.weight, L.bias⟩ v + L.spectralConvCLM v)

/-- Pointwise a.e. characterization of `FourierNeuralLayer.evalLp`. -/
theorem coeFn_evalLp {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (act : ℝ → ℝ) (hact : ∃ K : ℝ≥0, LipschitzWith K act)
    (v : TorusEuclideanL2 d_x d_c) :
    ((L.evalLp act hact v : TorusEuclideanL2 d_x d_c) :
      UnitAddTorus (Fin d_x) → EuclideanSpace ℝ (Fin d_c)) =ᵐ[volume]
      fun x ↦ WithLp.toLp 2 fun i ↦
        act ((L.weight.mulVec ((v : _ → EuclideanSpace ℝ (Fin d_c)) x).ofLp) i + L.bias i +
          (L.spectralConv v x).ofLp i) := by
  have hpre : ((affineLayerLp ⟨L.weight, L.bias⟩ v + L.spectralConvCLM v :
      TorusEuclideanL2 d_x d_c) : UnitAddTorus (Fin d_x) → EuclideanSpace ℝ (Fin d_c)) =ᵐ[volume]
      fun x ↦ WithLp.toLp 2 (L.weight.mulVec ((v : _ → EuclideanSpace ℝ (Fin d_c)) x).ofLp +
        L.bias) + L.spectralConv v x := by
    filter_upwards [Lp.coeFn_add (affineLayerLp ⟨L.weight, L.bias⟩ v) (L.spectralConvCLM v),
      coeFn_affineLayerLp ⟨L.weight, L.bias⟩ v, L.coeFn_spectralConvCLM v] with x hadd haff hsp
    rw [hadd, Pi.add_apply, haff, hsp]
  filter_upwards [coeFn_applyPointwiseLp (vecAct act)
      ⟨hact.choose, lipschitzWith_vecAct hact.choose_spec d_c⟩
      (affineLayerLp ⟨L.weight, L.bias⟩ v + L.spectralConvCLM v), hpre] with x hev hp
  dsimp only [evalLp]
  rw [hev, hp]
  rfl

/-- Every `FourierNeuralLayer.evalLp` is Lipschitz continuous on `TorusEuclideanL2 d_x d_c`. -/
theorem exists_lipschitzWith_evalLp {d_x d_c k_max : ℕ} (L : FourierNeuralLayer d_x d_c k_max)
    (act : ℝ → ℝ) (hact : ∃ K : ℝ≥0, LipschitzWith K act) :
    ∃ C : ℝ≥0, LipschitzWith C (L.evalLp act hact) := by
  let hvec : ∃ K : ℝ≥0, LipschitzWith K (vecAct act (d := d_c)) :=
    ⟨hact.choose, lipschitzWith_vecAct hact.choose_spec d_c⟩
  have hactLp : LipschitzWith hact.choose (applyPointwiseLp (d_x := d_x) (vecAct act) hvec) :=
    lipschitzWith_applyPointwiseLp (lipschitzWith_vecAct hact.choose_spec d_c) hvec
  let A : TorusEuclideanL2 d_x d_c →L[ℝ] TorusEuclideanL2 d_x d_c :=
    (matrixCLM L.weight).compLpL 2 volume + L.spectralConvCLM
  have hpre : LipschitzWith ‖A‖₊
      (fun v : TorusEuclideanL2 d_x d_c ↦
        affineLayerLp ⟨L.weight, L.bias⟩ v + L.spectralConvCLM v) := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    have heq (v : TorusEuclideanL2 d_x d_c) :
        affineLayerLp ⟨L.weight, L.bias⟩ v + L.spectralConvCLM v =
          A v + Lp.const 2 volume (WithLp.toLp 2 L.bias) := by
      simp only [A, affineLayerLp, add_apply]
      abel
    rw [heq v₁, heq v₂, dist_add_right]
    exact A.lipschitzWith.dist_le_mul v₁ v₂
  exact ⟨hact.choose * ‖A‖₊, hactLp.comp hpre⟩

end FourierNeuralLayer

/-- Multilayer Fourier Neural Operator (FNO) architecture on `UnitAddTorus (Fin d_x)` with
`d_out` input/output channels, `depth` Fourier layers of channel width `width`, and spectral mode
cutoff `k_max`. -/
structure PeriodicFNO (d_x d_out depth width k_max : ℕ) where
  /-- Pointwise affine lifting map `ℝ^{d_out} → ℝ^{width}`. -/
  lift : AffineLayer d_out width
  /-- Sequence of `depth` Fourier spectral convolution layers. -/
  layers : Fin depth → FourierNeuralLayer d_x width k_max
  /-- Pointwise affine projection map `ℝ^{width} → ℝ^{d_out}`. -/
  proj : AffineLayer width d_out

namespace PeriodicFNO

/-- $L^2(\mathbb{T}^{d_x}; \mathbb{R}^{d_{\mathrm{out}}})$ realization of a `PeriodicFNO` with
Lipschitz scalar activation `act`. -/
def realizeLp {d_x d_out depth width k_max : ℕ}
    (Φ : PeriodicFNO d_x d_out depth width k_max)
    (act : ℝ → ℝ) (hact : ∃ K : ℝ≥0, LipschitzWith K act)
    (u : TorusEuclideanL2 d_x d_out) : TorusEuclideanL2 d_x d_out :=
  let hidden := Fin.foldl depth
    (fun (acc : TorusEuclideanL2 d_x width) (ℓ : Fin depth) ↦ (Φ.layers ℓ).evalLp act hact acc)
    (affineLayerLp Φ.lift u)
  affineLayerLp Φ.proj hidden

/-- Every `PeriodicFNO.realizeLp` is Lipschitz continuous on `TorusEuclideanL2 d_x d_out`. -/
theorem exists_lipschitzWith_realizeLp {d_x d_out depth width k_max : ℕ}
    (Φ : PeriodicFNO d_x d_out depth width k_max)
    (act : ℝ → ℝ) (hact : ∃ K : ℝ≥0, LipschitzWith K act) :
    ∃ C : ℝ≥0, LipschitzWith C (Φ.realizeLp act hact) := by
  obtain ⟨C_lift, hC_lift⟩ := exists_lipschitzWith_affineLayerLp (d_x := d_x) Φ.lift
  obtain ⟨C_proj, hC_proj⟩ := exists_lipschitzWith_affineLayerLp (d_x := d_x) Φ.proj
  have hfold : ∀ (m : ℕ) (hm : m ≤ depth),
      ∃ C : ℝ≥0, LipschitzWith C (fun u : TorusEuclideanL2 d_x d_out ↦
        Fin.foldl m (fun acc (ℓ : Fin m) ↦
          (Φ.layers (ℓ.castLE hm)).evalLp act hact acc)
          (affineLayerLp (d_x := d_x) Φ.lift u)) := by
    intro m
    induction m with
    | zero =>
        intro hm
        exact ⟨C_lift, hC_lift⟩
    | succ m ih =>
        intro hm
        obtain ⟨C_prev, hC_prev⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨C_last, hC_last⟩ :=
          (Φ.layers ⟨m, hm⟩).exists_lipschitzWith_evalLp act hact
        refine ⟨C_last * C_prev, ?_⟩
        have heq : (fun u : TorusEuclideanL2 d_x d_out ↦
            Fin.foldl (m + 1) (fun acc (ℓ : Fin (m + 1)) ↦
              (Φ.layers (ℓ.castLE hm)).evalLp act hact acc)
              (affineLayerLp (d_x := d_x) Φ.lift u)) =
            (Φ.layers ⟨m, hm⟩).evalLp act hact ∘ fun u ↦
              Fin.foldl m (fun acc (ℓ : Fin m) ↦
                (Φ.layers (ℓ.castLE (Nat.le_of_succ_le hm))).evalLp act hact acc)
                (affineLayerLp (d_x := d_x) Φ.lift u) := by
          funext u
          rw [Fin.foldl_succ_last]
          rfl
        rw [heq]
        exact hC_last.comp hC_prev
  obtain ⟨C_mid, hC_mid⟩ := hfold depth le_rfl
  refine ⟨C_proj * C_mid, ?_⟩
  have heq : Φ.realizeLp act hact =
      affineLayerLp (d_x := d_x) Φ.proj ∘ fun u ↦
        Fin.foldl depth (fun acc (ℓ : Fin depth) ↦
          (Φ.layers (ℓ.castLE le_rfl)).evalLp act hact acc)
          (affineLayerLp (d_x := d_x) Φ.lift u) := rfl
  rw [heq]
  exact hC_proj.comp hC_mid

theorem continuous_realizeLp {d_x d_out depth width k_max : ℕ}
    (Φ : PeriodicFNO d_x d_out depth width k_max)
    (act : ℝ → ℝ) (hact : ∃ K : ℝ≥0, LipschitzWith K act) :
    Continuous (Φ.realizeLp act hact) :=
  (Φ.exists_lipschitzWith_realizeLp act hact).choose_spec.continuous

/-- Entrywise parameter-norm bound `≤ B` on all lifting, Fourier layer, and projection weights over
the box `[-k_max, k_max]^{d_x} = torusModeBox d_x (k_max + 1)`. -/
def ParamBounded {d_x d_out depth width k_max : ℕ}
    (Φ : PeriodicFNO d_x d_out depth width k_max) (B : ℝ) : Prop :=
  (∀ i j, |Φ.lift.weight i j| ≤ B) ∧ (∀ i, |Φ.lift.bias i| ≤ B) ∧
  (∀ ℓ i j, |(Φ.layers ℓ).weight i j| ≤ B) ∧ (∀ ℓ i, |(Φ.layers ℓ).bias i| ≤ B) ∧
  (∀ ℓ, ∀ k ∈ torusModeBox d_x (k_max + 1), ∀ i j,
    ‖(Φ.layers ℓ).spectralWeight k i j‖ ≤ B) ∧
  (∀ i j, |Φ.proj.weight i j| ≤ B) ∧ (∀ i, |Φ.proj.bias i| ≤ B)

end PeriodicFNO

/-- Hyperparameter specification `(depth, width, modeCutoff, paramBound)` for an FNO hypothesis
class. -/
structure FNOArchitectureSpec where
  /-- Number of Fourier layers `L`. -/
  depth : ℕ
  /-- Latent channel width `d_c`. -/
  width : ℕ
  /-- Fourier mode truncation cutoff `K_max`. -/
  modeCutoff : ℕ
  /-- Entrywise parameter magnitude bound `B`. -/
  paramBound : ℝ

/-- Unconstrained FNO realization class `ℱ(spec)` over `TorusEuclideanL2 d_x d_out`. -/
def fnoHypothesisClass (act : ℝ → ℝ) (hact : ∃ K : ℝ≥0, LipschitzWith K act)
    (d_x d_out : ℕ) (spec : FNOArchitectureSpec) :
    Set (TorusEuclideanL2 d_x d_out → TorusEuclideanL2 d_x d_out) :=
  {f | ∃ Φ : PeriodicFNO d_x d_out spec.depth spec.width spec.modeCutoff,
    Φ.ParamBounded spec.paramBound ∧ f = Φ.realizeLp act hact}

@[simp]
theorem mem_fnoHypothesisClass_iff {act : ℝ → ℝ}
    {hact : ∃ K : ℝ≥0, LipschitzWith K act} {d_x d_out : ℕ} {spec : FNOArchitectureSpec}
    {f : TorusEuclideanL2 d_x d_out → TorusEuclideanL2 d_x d_out} :
    f ∈ fnoHypothesisClass act hact d_x d_out spec ↔
      ∃ Φ : PeriodicFNO d_x d_out spec.depth spec.width spec.modeCutoff,
        Φ.ParamBounded spec.paramBound ∧ f = Φ.realizeLp act hact :=
  Iff.rfl

/-- Constrained FNO hypothesis class `ℱ(spec, R_out)` of `spec`-bounded FNOs whose outputs on
`euclideanSobolevBall d_x d_out a c_a` stay within the `L²` closed ball `Metric.closedBall 0 R_out`.
-/
def fnoConstrainedClass (act : ℝ → ℝ) (hact : ∃ K : ℝ≥0, LipschitzWith K act)
    (d_x d_out : ℕ) (spec : FNOArchitectureSpec) (a c_a R_out : ℝ) :
    Set (TorusEuclideanL2 d_x d_out → TorusEuclideanL2 d_x d_out) :=
  {f ∈ fnoHypothesisClass act hact d_x d_out spec |
    ∀ u ∈ euclideanSobolevBall d_x d_out a c_a, ‖f u‖ ≤ R_out}

@[simp]
theorem mem_fnoConstrainedClass_iff {act : ℝ → ℝ}
    {hact : ∃ K : ℝ≥0, LipschitzWith K act} {d_x d_out : ℕ} {spec : FNOArchitectureSpec}
    {a c_a R_out : ℝ} {f : TorusEuclideanL2 d_x d_out → TorusEuclideanL2 d_x d_out} :
    f ∈ fnoConstrainedClass act hact d_x d_out spec a c_a R_out ↔
      (∃ Φ : PeriodicFNO d_x d_out spec.depth spec.width spec.modeCutoff,
        Φ.ParamBounded spec.paramBound ∧ f = Φ.realizeLp act hact) ∧
      ∀ u ∈ euclideanSobolevBall d_x d_out a c_a, ‖f u‖ ≤ R_out :=
  Iff.rfl

theorem mem_fnoConstrainedClass_norm_le {act : ℝ → ℝ}
    {hact : ∃ K : ℝ≥0, LipschitzWith K act} {d_x d_out : ℕ} {spec : FNOArchitectureSpec}
    {a c_a R_out : ℝ} {f : TorusEuclideanL2 d_x d_out → TorusEuclideanL2 d_x d_out}
    (hf : f ∈ fnoConstrainedClass act hact d_x d_out spec a c_a R_out)
    {u : TorusEuclideanL2 d_x d_out} (hu : u ∈ euclideanSobolevBall d_x d_out a c_a) :
    ‖f u‖ ≤ R_out :=
  hf.2 u hu

theorem mem_fnoConstrainedClass_continuous {act : ℝ → ℝ}
    {hact : ∃ K : ℝ≥0, LipschitzWith K act} {d_x d_out : ℕ} {spec : FNOArchitectureSpec}
    {a c_a R_out : ℝ} {f : TorusEuclideanL2 d_x d_out → TorusEuclideanL2 d_x d_out}
    (hf : f ∈ fnoConstrainedClass act hact d_x d_out spec a c_a R_out) :
    Continuous f := by
  obtain ⟨⟨Φ, _, rfl⟩, _⟩ := hf
  exact Φ.continuous_realizeLp act hact

private def negIdFNO (d_x d_out : ℕ) : PeriodicFNO d_x d_out 1 (2 * d_out) 0 where
  lift :=
    { weight := Matrix.of fun i j ↦
        if i.1 < d_out then (if i.1 = j.1 then -1 else 0)
        else (if i.1 - d_out = j.1 then 1 else 0)
      bias := 0 }
  layers := fun _ ↦
    { weight := 1
      bias := 0
      spectralWeight := fun _ ↦ 0
      spectralWeight_neg := fun _ ↦ by ext; simp }
  proj :=
    { weight := Matrix.of fun i j ↦
        if j.1 = i.1 then 1 else if j.1 = d_out + i.1 then -1 else 0
      bias := 0 }

private lemma negIdFNO_paramBounded {d_x d_out : ℕ} {B : ℝ} (hB : 1 ≤ B) :
    (negIdFNO d_x d_out).ParamBounded B := by
  have h0 : 0 ≤ B := by linarith
  refine ⟨fun i j ↦ ?_, fun _ ↦ by simp [negIdFNO, h0], fun _ i j ↦ ?_,
    fun _ _ ↦ by simp [negIdFNO, h0], fun _ _ _ i j ↦ by simp [negIdFNO, h0],
    fun i j ↦ ?_, fun _ ↦ by simp [negIdFNO, h0]⟩
  · dsimp only [negIdFNO, Matrix.of_apply]
    split_ifs <;> norm_num <;> linarith
  · dsimp only [negIdFNO]
    rw [Matrix.one_apply]
    split_ifs <;> norm_num <;> linarith
  · dsimp only [negIdFNO, Matrix.of_apply]
    split_ifs <;> norm_num <;> linarith

private lemma negIdFNO_realizeLp (d_x d_out : ℕ) (u : TorusEuclideanL2 d_x d_out) :
    (negIdFNO d_x d_out).realizeLp relu exists_lipschitzWith_relu u = -u := by
  have hstep :
      (Fin.foldl 1 (fun acc (ℓ : Fin 1) ↦
          ((negIdFNO d_x d_out).layers ℓ).evalLp relu exists_lipschitzWith_relu acc)
        (affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).lift u)) =
      ((negIdFNO d_x d_out).layers 0).evalLp relu exists_lipschitzWith_relu
        (affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).lift u) := by
    simp [Fin.foldl_succ_last]
  unfold PeriodicFNO.realizeLp
  rw [hstep]
  apply Lp.ext
  have hae_lift : ((affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).lift u :
        TorusEuclideanL2 d_x (2 * d_out)) : UnitAddTorus (Fin d_x) → _) =ᵐ[volume]
      fun x ↦ WithLp.toLp 2 fun j : Fin (2 * d_out) ↦
        if h : j.1 < d_out then -((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp ⟨j.1, h⟩
        else ((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp ⟨j.1 - d_out, by omega⟩ := by
    filter_upwards [coeFn_affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).lift u] with x hx
    rw [hx]
    ext j
    simp only [negIdFNO, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    split_ifs with hlt
    · rw [Finset.sum_eq_single ⟨j.1, hlt⟩]
      · simp
      · intro k _ hk
        have hne : j.1 ≠ k.1 := fun heq ↦ hk (Fin.ext heq.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_single ⟨j.1 - d_out, by omega⟩]
      · simp
      · intro k _ hk
        have hne : j.1 - d_out ≠ k.1 := fun heq ↦ hk (Fin.ext heq.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hae_hid : ((((negIdFNO d_x d_out).layers 0).evalLp relu exists_lipschitzWith_relu
        (affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).lift u) :
          TorusEuclideanL2 d_x (2 * d_out)) : UnitAddTorus (Fin d_x) → _) =ᵐ[volume]
      fun x ↦ WithLp.toLp 2 fun j : Fin (2 * d_out) ↦
        relu (if h : j.1 < d_out then -((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp ⟨j.1, h⟩
          else ((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp ⟨j.1 - d_out, by omega⟩) := by
    filter_upwards [((negIdFNO d_x d_out).layers 0).coeFn_evalLp relu exists_lipschitzWith_relu
        (affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).lift u), hae_lift] with x hx hl
    rw [hx]
    ext j
    have hsp : (((negIdFNO d_x d_out).layers 0).spectralConv
        (affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).lift u) x).ofLp j = 0 := by
      rw [FourierNeuralLayer.spectralConv_apply]
      simp [negIdFNO]
    have hwt : (((negIdFNO d_x d_out).layers 0).weight.mulVec
        ((affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).lift u x).ofLp)) j =
        (affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).lift u x).ofLp j := by
      simp [negIdFNO]
    have hbias : ((negIdFNO d_x d_out).layers 0).bias j = 0 := rfl
    rw [WithLp.ofLp_toLp, hwt, hbias, hsp, add_zero, add_zero, hl]
  filter_upwards [coeFn_affineLayerLp (d_x := d_x) (negIdFNO d_x d_out).proj _,
    hae_hid, Lp.coeFn_neg u] with x hproj hhid hneg
  rw [hproj, hneg, Pi.neg_apply, hhid]
  ext i
  simp only [negIdFNO, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
    Matrix.of_apply, PiLp.neg_apply]
  let j₀ : Fin (2 * d_out) := ⟨i.1, by omega⟩
  let j₁ : Fin (2 * d_out) := ⟨d_out + i.1, by omega⟩
  have hjne : j₀ ≠ j₁ := fun h ↦ by
    have := congrArg Fin.val h
    simp only [j₀, j₁] at this
    omega
  let g : Fin (2 * d_out) → ℝ := fun j ↦
    (if j.1 = i.1 then (1 : ℝ) else if j.1 = d_out + i.1 then -1 else 0) *
      relu (if h : j.1 < d_out then -((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp ⟨j.1, h⟩
        else ((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp ⟨j.1 - d_out, by omega⟩)
  change ∑ j : Fin (2 * d_out), g j = -((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp i
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j₀),
    ← Finset.add_sum_erase (Finset.univ.erase j₀) g
      (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, g j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_erase] at hj
    have hj0 : j.1 ≠ i.1 := fun h ↦ hj.2.1 (Fin.ext h)
    have hj1 : j.1 ≠ d_out + i.1 := fun h ↦ hj.1 (Fin.ext h)
    simp [g, hj0, hj1]
  have hd_ne : d_out ≠ 0 := by have := i.isLt; omega
  have hlt0 : j₀.1 < d_out := i.isLt
  have hj0_eq : (⟨j₀.1, hlt0⟩ : Fin d_out) = i := Fin.ext rfl
  have hg0 : g j₀ = relu (-((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp i) := by
    simp [g, j₀, hlt0, hj0_eq]
  have hg1 : g j₁ = -relu (((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp i) := by
    simp [g, j₁, hd_ne]
  rw [hg0, hg1, hrest, add_zero, ← sub_eq_add_neg]
  simpa only [neg_neg] using relu_sub_relu_neg (-((u : _ → EuclideanSpace ℝ (Fin d_out)) x).ofLp i)

/-- The negation map `u ↦ -u` belongs to `fnoConstrainedClass relu` with `depth = 1`,
`width = 2 * d_out`, `modeCutoff = 0`, `paramBound ≥ 1`, and `R_out ≥ c_a`. -/
theorem neg_id_mem_fnoConstrainedClass {d_x d_out : ℕ} {a c_a R_out B : ℝ}
    (ha : 0 ≤ a) (hc : c_a ≤ R_out) (hB : 1 ≤ B) :
    (fun u : TorusEuclideanL2 d_x d_out ↦ -u) ∈
      fnoConstrainedClass relu exists_lipschitzWith_relu d_x d_out
        ⟨1, 2 * d_out, 0, B⟩ a c_a R_out := by
  refine ⟨⟨negIdFNO d_x d_out, negIdFNO_paramBounded hB, ?_⟩, fun u hu ↦ ?_⟩
  · funext u; exact (negIdFNO_realizeLp d_x d_out u).symm
  · rw [norm_neg]; exact (norm_le_of_mem_sobolevBall ha hu).trans hc

end FNOArchitecture

end NeuralNetwork
