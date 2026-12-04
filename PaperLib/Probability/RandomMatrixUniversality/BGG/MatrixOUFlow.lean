/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.SymmOUFlow
public import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylLocalized

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Matrix OU de Bruijn Identity, Entropy Decay, and Eigenvalue Flow Bounds

This module completes the matrix Ornstein-Uhlenbeck entropic regularization pipeline in Lean with
standard axioms:
1. **Symmetrized Gaussian IBP**:
   `∫ u * symmOUDensityDerivT N t μ₀ dγ_GOE`
   `= -(1 / N) * ∫ frobGradInner u (symmOUDensity N t μ₀) dγ_GOE`
   for every `C¹` test function `u` with quadratic growth in `symFrobSq`.
2. **Matrix relative entropy & exact de Bruijn identity**:
   `HasDerivAt (fun s ↦ matrixEntropy N (symmOUDensity N s μ₀))`
   `(-(1 / N) * matrixFisherInfo N (symmOUDensity N t μ₀)) t`.
3. **Sharp Fisher dissipation bounds via Mehler exponential contraction**:
   - `H_mat(p̃_t) + ((e^{t - t₀} - 1) / N) * I_mat(p̃_t) ≤ H_mat(p̃_{t₀})`
   - `I_mat(p̃_t) ≤ (N / (t - t₀)) * H_mat(p̃_{t₀})`
   - Taking `t₀ = t / 2`: `I_mat(p̃_t) ≤ (2 * N^3 / t) * (|log (1 - e^{-t/2})| + B₀^2)`.
4. **Eigenvalue density `ouEigDensity N t μ₀ x := symmOUDensity N t μ₀ (x, 0)`**:
   - Exact `O(N)`-spectral reduction `symmOUDensity N t μ₀ c = ouEigDensity N t μ₀ (λ(c))`.
   - Exact pushforward law:
     `(ouCoordMeasure N t μ₀).map λ = (goeEigenvalueMeasure N).withDensity (ofReal ∘ g_t)`.
   - Probability normalization, exact entropy identity, and eigenvalue Fisher contraction:
     `∫ sqGradNorm g_t / g_t dμ_GOE,eig ≤ matrixFisherInfo N (symmOUDensity N t μ₀)`.
5. **Exponential KL entropy decay via Bakry-Émery LSI (`goeLocalizedMeasure N 0`)**:
   `H_mat(p̃_t) ≤ e^{-(t - t₀)} * H_mat(p̃_{t₀})`.
6. **Master regularization theorem `ouEigDensity_entropy_fisher_bounds`**:
   All regularity, law, entropy, and Fisher bounds for `ouEigDensity N t μ₀`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ## Section 1: Symmetrized Gaussian Integration by Parts -/

private theorem integrable_one_add_symFrobSq_sq (N : ℕ) (A : ℝ) :
    Integrable
      (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
        A * (1 + symFrobSq c) ^ 2)
      (goeCoordMeasure N) := by
  have heq :
      (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
          A * (1 + symFrobSq c) ^ 2) =
        fun c ↦ A * (1 + 2 * symFrobSq c + (symFrobSq c) ^ 2) :=
    funext fun c ↦ by ring
  rw [heq]
  exact (((integrable_const (1 : ℝ)).add ((integrable_symFrobSq_goe N).const_mul 2)).add
    (integrable_symFrobSq_pow_goe N 2)).const_mul A

private lemma integrable_u_mul_derivT_prod {N : ℕ} (hN : 1 ≤ N) {t B₀ C : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {u : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    (hu_cont : Continuous u)
    (hu_bd : ∀ c, |u c| ≤ C * (1 + symFrobSq c)) :
    Integrable
      (fun p : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦
        u p.1 * ouMatrixDensityDerivT N t μ₀ (adSymCLM p.2 p.1))
      ((goeCoordMeasure N).prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ))) := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  set s := 1 - Real.exp (-t)
  set M := ouMatrixUpperBound N B₀ t
  set A1 := (N : ℝ) * (N : ℝ) / s ^ 2 * (1 + B₀ ^ 2)
  set A2 := 2 * (N : ℝ) / s ^ 2
  set A := C * M * (A1 + A2)
  have hm_d : Measurable (fun p :
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ ↦
      ouMatrixDensityDerivT N t μ₀ (adSymCLM p.2 p.1)) :=
    (measurable_ouMatrixDensityDerivT hN ht μ₀ hbd).comp
      ((continuous_adSymCLM_uncurry N).comp continuous_swap).measurable
  have hm : AEStronglyMeasurable (fun p :
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ ↦
      u p.1 * ouMatrixDensityDerivT N t μ₀ (adSymCLM p.2 p.1))
      ((goeCoordMeasure N).prod haar) :=
    ((hu_cont.comp continuous_fst).measurable.mul hm_d).aestronglyMeasurable
  have hdom : Integrable (fun p :
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ ↦
      A * (1 + symFrobSq p.1) ^ 2) ((goeCoordMeasure N).prod haar) :=
    (integrable_one_add_symFrobSq_sq N A).comp_fst haar
  refine hdom.mono' hm (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hd := abs_ouMatrixDensityDerivT_le hN ht μ₀ hbd (adSymCLM p.2 p.1)
  rw [symFrobSq_adSymCLM] at hd
  have hsf_nn := symFrobSq_nonneg p.1
  have hM_nn : 0 ≤ M := (ouMatrixUpperBound_pos ht N B₀).le
  have hA1_nn : 0 ≤ A1 := by positivity
  have hA2_nn : 0 ≤ A2 := by positivity
  have hd' : |ouMatrixDensityDerivT N t μ₀ (adSymCLM p.2 p.1)| ≤
      M * (A1 + A2) * (1 + symFrobSq p.1) := by
    refine hd.trans ?_
    have hfac : A1 + A2 * symFrobSq p.1 ≤ (A1 + A2) * (1 + symFrobSq p.1) := by
      have : 0 ≤ A1 * symFrobSq p.1 := mul_nonneg hA1_nn hsf_nn
      linarith
    calc ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1) * (A1 + A2 * symFrobSq p.1)
        ≤ M * (A1 + A2 * symFrobSq p.1) :=
          mul_le_mul_of_nonneg_right (ouMatrixDensity_le hN ht μ₀ hbd _)
            (add_nonneg hA1_nn (mul_nonneg hA2_nn hsf_nn))
      _ ≤ M * ((A1 + A2) * (1 + symFrobSq p.1)) := mul_le_mul_of_nonneg_left hfac hM_nn
      _ = M * (A1 + A2) * (1 + symFrobSq p.1) := by ring
  calc |u p.1| * |ouMatrixDensityDerivT N t μ₀ (adSymCLM p.2 p.1)|
      ≤ (C * (1 + symFrobSq p.1)) * (M * (A1 + A2) * (1 + symFrobSq p.1)) :=
        mul_le_mul (hu_bd p.1) hd' (abs_nonneg _) (by positivity)
    _ = A * (1 + symFrobSq p.1) ^ 2 := by dsimp only [A]; ring

private lemma frobGradInner_abs_le {N : ℕ}
    {f g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    |frobGradInner f g c| ≤ frobSqGrad f c + frobSqGrad g c := by
  rw [frobGradInner_def, frobSqGrad_eq_sum, frobSqGrad_eq_sum]
  have hd :
      |∑ i : Fin N, fderiv ℝ f c (Pi.single i 1, 0) * fderiv ℝ g c (Pi.single i 1, 0)| ≤
      (∑ i : Fin N, (fderiv ℝ f c (Pi.single i 1, 0)) ^ 2) +
        (∑ i : Fin N, (fderiv ℝ g c (Pi.single i 1, 0)) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul]
    nlinarith [sq_nonneg (|fderiv ℝ f c (Pi.single i 1, 0)| -
        |fderiv ℝ g c (Pi.single i 1, 0)|),
      sq_abs (fderiv ℝ f c (Pi.single i 1, 0)),
      sq_abs (fderiv ℝ g c (Pi.single i 1, 0))]
  have ho : |(1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      fderiv ℝ f c (0, Pi.single p 1) * fderiv ℝ g c (0, Pi.single p 1)| ≤
      (1 / 2 : ℝ) * (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          (fderiv ℝ f c (0, Pi.single p 1)) ^ 2) +
        (1 / 2 : ℝ) * (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          (fderiv ℝ g c (0, Pi.single p 1)) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have h1 : |∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        fderiv ℝ f c (0, Pi.single p 1) * fderiv ℝ g c (0, Pi.single p 1)| ≤
        (∑ p, (fderiv ℝ f c (0, Pi.single p 1)) ^ 2) +
          (∑ p, (fderiv ℝ g c (0, Pi.single p 1)) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|fderiv ℝ f c (0, Pi.single p 1)| -
          |fderiv ℝ g c (0, Pi.single p 1)|),
        sq_abs (fderiv ℝ f c (0, Pi.single p 1)), sq_abs (fderiv ℝ g c (0, Pi.single p 1))]
    linarith
  calc |(_ : ℝ) + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ _ := by linarith

private lemma continuous_frobGradInner_prod {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {u : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) :
    Continuous (fun p : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ ↦
      frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM p.2) p.1) := by
  have hp_c1 := contDiff_ouMatrixDensity hN ht μ₀ hbd
  have hrew : (fun p : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
      Matrix.unitaryGroup (Fin N) ℝ ↦
      frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM p.2) p.1) =
      fun p ↦
        (∑ i : Fin N, fderiv ℝ u p.1 (Pi.single i 1, 0) *
          fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM p.2 p.1)
            (adSymCLM p.2 (Pi.single i 1, 0))) +
        (1 / 2 : ℝ) * ∑ q : {ij : Fin N × Fin N // ij.1 < ij.2},
          fderiv ℝ u p.1 (0, Pi.single q 1) *
            fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM p.2 p.1)
              (adSymCLM p.2 (0, Pi.single q 1)) := by
    funext p
    rw [frobGradInner_def]
    have hfd : fderiv ℝ (ouMatrixDensity N t μ₀ ∘ adSymCLM p.2) p.1 =
        (fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM p.2 p.1)).comp (adSymCLM p.2) :=
      (((hp_c1.differentiable (by norm_num) (adSymCLM p.2 p.1)).hasFDerivAt).comp p.1
        (adSymCLM p.2).hasFDerivAt).fderiv
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply]
  rw [hrew]
  have hsum_cont : ∀ {ι : Type} (s : Finset ι) (f : ι →
      (((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ) → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
        funext fun x ↦ Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hfd_u : Continuous (fun p :
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ ↦ fderiv ℝ u p.1) :=
    (hu_c1.continuous_fderiv (by norm_num)).comp continuous_fst
  have hfd_p := (hp_c1.continuous_fderiv (by norm_num)).comp
    ((continuous_adSymCLM_uncurry N).comp continuous_swap)
  have hd_cont : Continuous (fun p :
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ ↦
      ∑ i : Fin N, fderiv ℝ u p.1 (Pi.single i 1, 0) *
        fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM p.2 p.1)
          (adSymCLM p.2 (Pi.single i 1, 0))) :=
    hsum_cont Finset.univ _ fun i _ ↦ by
      let ei : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
        (Pi.single i 1, 0)
      exact (hfd_u.clm_apply continuous_const).mul
        (hfd_p.clm_apply ((continuous_adSymCLM_apply ei).comp continuous_snd))
  have ho_cont : Continuous (fun p :
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ ↦
      ∑ q : {ij : Fin N × Fin N // ij.1 < ij.2}, fderiv ℝ u p.1 (0, Pi.single q 1) *
        fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM p.2 p.1)
          (adSymCLM p.2 (0, Pi.single q 1))) :=
    hsum_cont Finset.univ _ fun q _ ↦ by
      let eq : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
        (0, Pi.single q 1)
      exact (hfd_u.clm_apply continuous_const).mul
        (hfd_p.clm_apply ((continuous_adSymCLM_apply eq).comp continuous_snd))
  exact hd_cont.add (continuous_const.mul ho_cont)

/-- Symmetrized matrix Gaussian integration by parts:
for any `C¹` test function `u` with quadratic growth and gradient bound,
`∫ u * ∂_t p̃_t dγ_GOE = -(1 / N) * ∫ frobGradInner u p̃_t dγ_GOE`. -/
theorem integral_mul_symmOUDensityDerivT_eq {N : ℕ} (hN : 1 ≤ N) {t B₀ C : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {u : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u)
    (hu_bd : ∀ c, |u c| ≤ C * (1 + symFrobSq c))
    (hdu_bd : ∀ c, frobSqGrad u c ≤ C * (1 + symFrobSq c) ^ 2) :
    ∫ c, u c * symmOUDensityDerivT N t μ₀ c ∂(goeCoordMeasure N) =
      -(1 / (N : ℝ)) *
        ∫ c, frobGradInner u (symmOUDensity N t μ₀) c ∂(goeCoordMeasure N) := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  have hp_c1 := contDiff_ouMatrixDensity hN ht μ₀ hbd
  set s := 1 - Real.exp (-t)
  set M := ouMatrixUpperBound N B₀ t
  have hs : 0 < s := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hint_lhs : Integrable (fun p :
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ ↦
      u p.1 * ouMatrixDensityDerivT N t μ₀ (adSymCLM p.2 p.1))
      ((goeCoordMeasure N).prod haar) :=
    integrable_u_mul_derivT_prod hN ht hC μ₀ hbd hu_c1.continuous hu_bd
  have hint_rhs : Integrable (fun p :
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
        Matrix.unitaryGroup (Fin N) ℝ ↦
      frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM p.2) p.1)
      ((goeCoordMeasure N).prod haar) := by
    set B := C + M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + 1))
    refine ((integrable_one_add_symFrobSq_sq N B).comp_fst haar).mono'
      (continuous_frobGradInner_prod hN ht μ₀ hbd hu_c1).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsf_nn := symFrobSq_nonneg p.1
    have hfp : frobSqGrad (ouMatrixDensity N t μ₀ ∘ adSymCLM p.2) p.1 ≤
        M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + 1)) * (1 + symFrobSq p.1) ^ 2 := by
      rw [frobSqGrad_comp_adSymCLM p.2 (hp_c1.differentiable (by norm_num) (adSymCLM p.2 p.1))]
      have h1 := frobSqGrad_ouMatrixDensity_le hN ht μ₀ hbd (adSymCLM p.2 p.1)
      rw [symFrobSq_adSymCLM] at h1
      have hM2 : (ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (ouMatrixDensity_nonneg _ _ _ _)
          (ouMatrixDensity_le hN ht μ₀ hbd _) 2
      have hNB : 0 ≤ (N : ℝ) * B₀ ^ 2 := by positivity
      have hsq1 : 1 ≤ (1 + symFrobSq p.1) ^ 2 := by nlinarith
      have hsq2 : symFrobSq p.1 ≤ (1 + symFrobSq p.1) ^ 2 := by nlinarith
      have hlin : (N : ℝ) * B₀ ^ 2 + symFrobSq p.1 ≤
          ((N : ℝ) * B₀ ^ 2 + 1) * (1 + symFrobSq p.1) ^ 2 := by
        have h3 : (N : ℝ) * B₀ ^ 2 ≤ (N : ℝ) * B₀ ^ 2 * (1 + symFrobSq p.1) ^ 2 :=
          le_mul_of_one_le_right hNB hsq1
        linarith
      calc frobSqGrad (ouMatrixDensity N t μ₀) (adSymCLM p.2 p.1)
          ≤ (ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1)) ^ 2 *
              ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq p.1)) := h1
        _ ≤ M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 *
              (((N : ℝ) * B₀ ^ 2 + 1) * (1 + symFrobSq p.1) ^ 2)) :=
            mul_le_mul hM2 (mul_le_mul_of_nonneg_left hlin (by positivity))
              (by positivity) (sq_nonneg M)
        _ = _ := by ring
    calc |frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM p.2) p.1|
        ≤ frobSqGrad u p.1 + frobSqGrad (ouMatrixDensity N t μ₀ ∘ adSymCLM p.2) p.1 :=
          frobGradInner_abs_le p.1
      _ ≤ C * (1 + symFrobSq p.1) ^ 2 +
            M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + 1)) *
              (1 + symFrobSq p.1) ^ 2 :=
          add_le_add (hdu_bd p.1) hfp
      _ = B * (1 + symFrobSq p.1) ^ 2 := by dsimp only [B]; ring
  have hlhs_rew : ∀ c, u c * symmOUDensityDerivT N t μ₀ c =
      ∫ U, u c * ouMatrixDensityDerivT N t μ₀ (adSymCLM U c) ∂haar := fun c ↦ by
    rw [symmOUDensityDerivT_def, integral_const_mul]
  have hrhs_rew : ∀ c, frobGradInner u (symmOUDensity N t μ₀) c =
      ∫ U, frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c ∂haar := fun c ↦ by
    have hfd_U : ∀ (U : Matrix.unitaryGroup (Fin N) ℝ)
        (v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)),
        fderiv ℝ (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c v =
          fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c) (adSymCLM U v) := fun U v ↦ by
      have h := (((hp_c1.differentiable (by norm_num) (adSymCLM U c)).hasFDerivAt).comp c
        (adSymCLM U).hasFDerivAt).fderiv
      rw [h]; rfl
    have hterm_int : ∀ v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ),
        Integrable (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
          fderiv ℝ u c v *
            fderiv ℝ (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c v) haar := fun v ↦ by
      simp_rw [hfd_U]
      have hc : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
          fderiv ℝ u c v *
            fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c) (adSymCLM U v)) :=
        continuous_const.mul
          (((hp_c1.continuous_fderiv (by norm_num)).comp
            (continuous_adSymCLM_apply c)).clm_apply (continuous_adSymCLM_apply v))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hinner_eq : ∀ U : Matrix.unitaryGroup (Fin N) ℝ,
        frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c =
          (∑ i : Fin N, fderiv ℝ u c (Pi.single i 1, 0) *
              fderiv ℝ (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c (Pi.single i 1, 0)) +
            (1 / 2 : ℝ) * ∑ q : {ij : Fin N × Fin N // ij.1 < ij.2},
              fderiv ℝ u c (0, Pi.single q 1) *
                fderiv ℝ (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c (0, Pi.single q 1) :=
      fun U ↦ frobGradInner_def _ _ c
    simp_rw [hinner_eq]
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ hterm_int (Pi.single i 1, 0))
        ((integrable_finsetSum _ fun q _ ↦ hterm_int (0, Pi.single q 1)).const_mul (1 / 2 : ℝ)),
      integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hterm_int (Pi.single i 1, 0),
      integral_finsetSum _ fun q _ ↦ hterm_int (0, Pi.single q 1),
      frobGradInner_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, fderiv_symmOUDensity_apply hN ht μ₀ hbd c (Pi.single i 1, 0)]
      congr 1; exact integral_congr_ae (ae_of_all _ fun U ↦ (hfd_U U _).symm)
    · congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul, fderiv_symmOUDensity_apply hN ht μ₀ hbd c (0, Pi.single q 1)]
      congr 1; exact integral_congr_ae (ae_of_all _ fun U ↦ (hfd_U U _).symm)
  have hU_ibp : ∀ U : Matrix.unitaryGroup (Fin N) ℝ,
      ∫ c, u c * ouMatrixDensityDerivT N t μ₀ (adSymCLM U c) ∂(goeCoordMeasure N) =
        -(1 / (N : ℝ)) * ∫ c, frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c
          ∂(goeCoordMeasure N) := fun U ↦ by
    let uU : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ :=
      u ∘ adSymCLM U⁻¹
    have huU_c1 : ContDiff ℝ 1 uU := hu_c1.comp (adSymCLM U⁻¹).contDiff
    have huU_bd : ∀ z, |uU z| ≤ C * (1 + symFrobSq z) := fun z ↦ by
      dsimp only [uU, Function.comp]
      simpa only [symFrobSq_adSymCLM] using hu_bd (adSymCLM U⁻¹ z)
    have hduU_bd : ∀ z, frobSqGrad uU z ≤ C * (1 + symFrobSq z) ^ 2 := fun z ↦ by
      rw [frobSqGrad_comp_adSymCLM U⁻¹ (hu_c1.differentiable (by norm_num) (adSymCLM U⁻¹ z))]
      simpa only [symFrobSq_adSymCLM] using hdu_bd (adSymCLM U⁻¹ z)
    have hcomp_id : uU ∘ adSymCLM U = u := by
      funext c; dsimp only [uU, Function.comp]
      have h1 : adSymCLM (1 : Matrix.unitaryGroup (Fin N) ℝ) c = c := by
        rw [adSymCLM_def]; simp [symCoordOfReal_realSymOfCoord]
      rw [← adSymCLM_mul, inv_mul_cancel, h1]
    have hmp := measurePreserving_adSymCLM_goe hN U
    have hlhs_ch :
        ∫ c, u c * ouMatrixDensityDerivT N t μ₀ (adSymCLM U c) ∂(goeCoordMeasure N) =
          ∫ z, uU z * ouMatrixDensityDerivT N t μ₀ z ∂(goeCoordMeasure N) := by
      have hrew : (fun c ↦ u c * ouMatrixDensityDerivT N t μ₀ (adSymCLM U c)) =
          fun c ↦ (fun z ↦ uU z * ouMatrixDensityDerivT N t μ₀ z) (adSymCLM U c) := by
        funext c; exact congrArg (· * _) (congrFun hcomp_id.symm c)
      rw [hrew]
      have hmeas : AEStronglyMeasurable
          (fun z ↦ uU z * ouMatrixDensityDerivT N t μ₀ z)
          (Measure.map (adSymCLM U) (goeCoordMeasure N)) := by
        rw [hmp.map_eq]
        exact (huU_c1.continuous.measurable.mul
          (measurable_ouMatrixDensityDerivT hN ht μ₀ hbd)).aestronglyMeasurable
      calc ∫ c, (fun z ↦ uU z * ouMatrixDensityDerivT N t μ₀ z) (adSymCLM U c)
              ∂(goeCoordMeasure N)
          = ∫ z, uU z * ouMatrixDensityDerivT N t μ₀ z
              ∂(Measure.map (adSymCLM U) (goeCoordMeasure N)) :=
            (integral_map (adSymCLM U).continuous.measurable.aemeasurable hmeas).symm
        _ = ∫ z, uU z * ouMatrixDensityDerivT N t μ₀ z ∂(goeCoordMeasure N) := by
            rw [hmp.map_eq]
    have hrhs_ch :
        ∫ z, frobGradInner uU (ouMatrixDensity N t μ₀) z ∂(goeCoordMeasure N) =
          ∫ c, frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c
            ∂(goeCoordMeasure N) := by
      have hcont_f : Continuous (fun z ↦ frobGradInner uU (ouMatrixDensity N t μ₀) z) := by
        have hrew : (fun z ↦ frobGradInner uU (ouMatrixDensity N t μ₀) z) =
            fun z ↦ (frobGradInner uU (ouMatrixDensity N t μ₀ ∘
              adSymCLM (1 : Matrix.unitaryGroup (Fin N) ℝ)) z) := by
          funext z; congr 1; funext w; dsimp only [Function.comp]
          have hw : adSymCLM (1 : Matrix.unitaryGroup (Fin N) ℝ) w = w := by
            rw [adSymCLM_def]; simp [symCoordOfReal_realSymOfCoord]
          rw [hw]
        rw [hrew]
        exact (continuous_frobGradInner_prod hN ht μ₀ hbd huU_c1).comp
          (continuous_id.prodMk continuous_const)
      have hmeas : AEStronglyMeasurable
          (fun z ↦ frobGradInner uU (ouMatrixDensity N t μ₀) z)
          (Measure.map (adSymCLM U) (goeCoordMeasure N)) := by
        rw [hmp.map_eq]; exact hcont_f.aestronglyMeasurable
      calc ∫ z, frobGradInner uU (ouMatrixDensity N t μ₀) z ∂(goeCoordMeasure N)
          = ∫ z, frobGradInner uU (ouMatrixDensity N t μ₀) z
              ∂(Measure.map (adSymCLM U) (goeCoordMeasure N)) := by rw [hmp.map_eq]
        _ = ∫ c, frobGradInner uU (ouMatrixDensity N t μ₀) (adSymCLM U c)
              ∂(goeCoordMeasure N) :=
            integral_map (adSymCLM U).continuous.measurable.aemeasurable hmeas
        _ = ∫ c, frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c
              ∂(goeCoordMeasure N) := by
            refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
            dsimp only
            rw [← frobGradInner_comp_adSymCLM U
              (huU_c1.differentiable (by norm_num) (adSymCLM U c))
              (hp_c1.differentiable (by norm_num) (adSymCLM U c)), hcomp_id]
    rw [hlhs_ch, integral_mul_ouMatrixDensityDerivT_eq hN ht hC μ₀ hbd huU_c1 huU_bd hduU_bd,
      hrhs_ch]
  simp_rw [hlhs_rew, hrhs_rew]
  calc ∫ c, (∫ U, u c * ouMatrixDensityDerivT N t μ₀ (adSymCLM U c) ∂haar)
        ∂(goeCoordMeasure N)
      = ∫ U, (∫ c, u c * ouMatrixDensityDerivT N t μ₀ (adSymCLM U c)
          ∂(goeCoordMeasure N)) ∂haar := by
        rw [← integral_prod _ hint_lhs, integral_prod_symm _ hint_lhs]
    _ = ∫ U, (-(1 / (N : ℝ)) *
          ∫ c, frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c
            ∂(goeCoordMeasure N)) ∂haar :=
        integral_congr_ae (ae_of_all _ hU_ibp)
    _ = -(1 / (N : ℝ)) * ∫ U,
          (∫ c, frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c
            ∂(goeCoordMeasure N)) ∂haar := integral_const_mul _ _
    _ = -(1 / (N : ℝ)) * ∫ c,
          (∫ U, frobGradInner u (ouMatrixDensity N t μ₀ ∘ adSymCLM U) c ∂haar)
            ∂(goeCoordMeasure N) := by
        rw [← integral_prod_symm _ hint_rhs, integral_prod _ hint_rhs]

/-! ## Section 2: Matrix Relative Entropy and Exact de Bruijn Identity -/

/-- Matrix relative entropy `H_mat(f) := ∫ f log f dγ_GOE` under `goeCoordMeasure N`. -/
def matrixEntropy (N : ℕ)
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ) : ℝ :=
  ∫ c, f c * Real.log (f c) ∂(goeCoordMeasure N)

/-- Definitional expansion of `ProbabilityTheory.matrixEntropy`. -/
theorem matrixEntropy_def (N : ℕ)
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ) :
    matrixEntropy N f = ∫ c, f c * Real.log (f c) ∂(goeCoordMeasure N) := (rfl)

@[simp]
theorem matrixEntropy_one (N : ℕ) :
    matrixEntropy N (fun _ ↦ 1) = 0 := by
  simp [matrixEntropy_def]

/-- Nonnegativity of `matrixEntropy N (symmOUDensity N t μ₀)` via `x log x ≥ x - 1`. -/
theorem matrixEntropy_symmOUDensity_nonneg {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    0 ≤ matrixEntropy N (symmOUDensity N t μ₀) := by
  have hp_c1 := contDiff_symmOUDensity hN ht μ₀ hbd
  set M := ouMatrixUpperBound N B₀ t
  set s := 1 - Real.exp (-t)
  set Clog := (N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) *
    (-(1 / 2) * Real.log s + B₀ ^ 2 / 2 + B₀ ^ 2 / s)
  set Dlog := (N : ℝ) / (2 * s)
  have hint_p : Integrable (symmOUDensity N t μ₀) (goeCoordMeasure N) := by
    refine (integrable_const M).mono' hp_c1.continuous.aestronglyMeasurable
      (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_of_nonneg (symmOUDensity_nonneg _ _ _ _)]
    exact symmOUDensity_le hN ht μ₀ hbd c
  have hint_ent : Integrable
      (fun c ↦ symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c))
      (goeCoordMeasure N) := by
    have hcont : Continuous (fun c ↦ symmOUDensity N t μ₀ c *
        Real.log (symmOUDensity N t μ₀ c)) :=
      hp_c1.continuous.mul
        (hp_c1.continuous.log fun c ↦ (symmOUDensity_pos hN ht μ₀ hbd c).ne')
    have hdom : Integrable (fun c ↦ M * (Clog + Dlog * symFrobSq c)) (goeCoordMeasure N) :=
      ((integrable_const Clog).add ((integrable_symFrobSq_goe N).const_mul Dlog)).const_mul M
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symmOUDensity_nonneg _ _ _ _)]
    exact mul_le_mul (symmOUDensity_le hN ht μ₀ hbd c)
      (abs_log_symmOUDensity_le hN ht μ₀ hbd c) (abs_nonneg _)
      (ouMatrixUpperBound_pos ht N B₀).le
  have hpt : ∀ c, symmOUDensity N t μ₀ c - 1 ≤
      symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c) := fun c ↦ by
    have hx := symmOUDensity_pos hN ht μ₀ hbd c
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    have hmul : symmOUDensity N t μ₀ c * (-Real.log (symmOUDensity N t μ₀ c)) ≤
        symmOUDensity N t μ₀ c * ((symmOUDensity N t μ₀ c)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left h hx.le
    have hrew : symmOUDensity N t μ₀ c * ((symmOUDensity N t μ₀ c)⁻¹ - 1) =
        1 - symmOUDensity N t μ₀ c := by field_simp [hx.ne']
    linarith
  rw [matrixEntropy_def]
  calc (0 : ℝ) = ∫ c, (symmOUDensity N t μ₀ c - 1) ∂(goeCoordMeasure N) := by
          rw [integral_sub hint_p (integrable_const (1 : ℝ)),
            integral_symmOUDensity_eq_one hN ht μ₀ hbd]; simp
    _ ≤ ∫ c, symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c)
          ∂(goeCoordMeasure N) :=
        integral_mono (hint_p.sub (integrable_const (1 : ℝ))) hint_ent hpt

/-- Exact de Bruijn identity for the symmetrized matrix Ornstein-Uhlenbeck flow:
`d/dt H_mat(p̃_t) = -(1 / N) * I_mat(p̃_t)`. -/
theorem hasDerivAt_matrixEntropy_symmOUDensity {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    HasDerivAt (fun s ↦ matrixEntropy N (symmOUDensity N s μ₀))
      (-(1 / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N t μ₀)) t := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hs0 : 0 < 1 - Real.exp (-(t / 2)) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht2)]
  set s₀ := 1 - Real.exp (-(t / 2))
  set M₀ := ouMatrixUpperBound N B₀ (t / 2)
  have hM₀_nn : 0 ≤ M₀ := (ouMatrixUpperBound_pos ht2 N B₀).le
  have hmem : Set.Ioo (t / 2) (3 * t / 2) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  set K := Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}
  have hlog_s0 : Real.log s₀ ≤ 0 :=
    Real.log_nonpos hs0.le (by linarith [Real.exp_pos (-(t / 2))])
  set Clog0 := ((N : ℝ) + K) * (-(1 / 2) * Real.log s₀ + B₀ ^ 2 / 2 + B₀ ^ 2 / s₀) + 1
  set Dlog0 := (N : ℝ) / (2 * s₀)
  set A1 := (N : ℝ) * (N : ℝ) / s₀ ^ 2 * (1 + B₀ ^ 2)
  set A2 := 2 * (N : ℝ) / s₀ ^ 2
  set Bdom := M₀ * (Clog0 + Dlog0) * (A1 + A2)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun c ↦ symmOUDensity N s μ₀ c * Real.log (symmOUDensity N s μ₀ c))
      (goeCoordMeasure N) := by
    filter_upwards [hmem] with s hs_mem
    have hs_pos : 0 < s := lt_trans ht2 hs_mem.1
    have hc := (contDiff_symmOUDensity hN hs_pos μ₀ hbd).continuous
    exact (hc.mul
      (hc.log fun c ↦ (symmOUDensity_pos hN hs_pos μ₀ hbd c).ne')).aestronglyMeasurable
  have hF_int : Integrable
      (fun c ↦ symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c))
      (goeCoordMeasure N) := by
    have hc := (contDiff_symmOUDensity hN ht μ₀ hbd).continuous
    have hst : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
    set st := 1 - Real.exp (-t)
    set Cl := ((N : ℝ) + K) * (-(1 / 2) * Real.log st + B₀ ^ 2 / 2 + B₀ ^ 2 / st)
    set Dl := (N : ℝ) / (2 * st)
    refine (((integrable_const Cl).add ((integrable_symFrobSq_goe N).const_mul Dl)).const_mul
        (ouMatrixUpperBound N B₀ t)).mono'
      (hc.mul (hc.log fun c ↦ (symmOUDensity_pos hN ht μ₀ hbd c).ne')).aestronglyMeasurable
      (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symmOUDensity_nonneg _ _ _ _)]
    exact mul_le_mul (symmOUDensity_le hN ht μ₀ hbd c)
      (abs_log_symmOUDensity_le hN ht μ₀ hbd c) (abs_nonneg _)
      (ouMatrixUpperBound_pos ht N B₀).le
  have hF'_meas : AEStronglyMeasurable
      (fun c ↦ (Real.log (symmOUDensity N t μ₀ c) + 1) * symmOUDensityDerivT N t μ₀ c)
      (goeCoordMeasure N) := by
    have hlog_c : Continuous (fun c ↦ Real.log (symmOUDensity N t μ₀ c) + 1) :=
      ((contDiff_symmOUDensity hN ht μ₀ hbd).continuous.log
        fun c ↦ (symmOUDensity_pos hN ht μ₀ hbd c).ne').add continuous_const
    have hd_m : Measurable (symmOUDensityDerivT N t μ₀) := by
      let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
      have heq_d : symmOUDensityDerivT N t μ₀ = fun c ↦
          ∫ U, ouMatrixDensityDerivT N t μ₀ (adSymCLM U c) ∂haar :=
        funext fun c ↦ symmOUDensityDerivT_def N t μ₀ c
      rw [heq_d]
      have hm_prod : Measurable (fun p :
          ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
            Matrix.unitaryGroup (Fin N) ℝ ↦
          ouMatrixDensityDerivT N t μ₀ (adSymCLM p.2 p.1)) :=
        (measurable_ouMatrixDensityDerivT hN ht μ₀ hbd).comp
          ((continuous_adSymCLM_uncurry N).comp continuous_swap).measurable
      exact (hm_prod.stronglyMeasurable.integral_prod_right' (ν := haar)).measurable
    exact (hlog_c.measurable.mul hd_m).aestronglyMeasurable
  have hdiff : ∀ c, ∀ s ∈ Set.Ioo (t / 2) (3 * t / 2),
      HasDerivAt (fun r ↦ symmOUDensity N r μ₀ c * Real.log (symmOUDensity N r μ₀ c))
        ((Real.log (symmOUDensity N s μ₀ c) + 1) * symmOUDensityDerivT N s μ₀ c) s := by
    intro c s hs_mem
    have hs_pos : 0 < s := lt_trans ht2 hs_mem.1
    have hp := hasDerivAt_symmOUDensity_t hN hs_pos μ₀ hbd c
    have hp_pos := symmOUDensity_pos hN hs_pos μ₀ hbd c
    have hlog := (Real.hasDerivAt_log hp_pos.ne').comp s hp
    have hmul := hp.mul hlog
    refine hmul.congr_deriv ?_
    calc symmOUDensityDerivT N s μ₀ c * Real.log (symmOUDensity N s μ₀ c) +
          symmOUDensity N s μ₀ c *
            ((symmOUDensity N s μ₀ c)⁻¹ * symmOUDensityDerivT N s μ₀ c)
        = symmOUDensityDerivT N s μ₀ c * Real.log (symmOUDensity N s μ₀ c) +
            symmOUDensityDerivT N s μ₀ c := by rw [mul_inv_cancel_left₀ hp_pos.ne']
      _ = (Real.log (symmOUDensity N s μ₀ c) + 1) * symmOUDensityDerivT N s μ₀ c := by ring
  have hbound : ∀ c, ∀ s ∈ Set.Ioo (t / 2) (3 * t / 2),
      ‖(Real.log (symmOUDensity N s μ₀ c) + 1) * symmOUDensityDerivT N s μ₀ c‖ ≤
        Bdom * (1 + symFrobSq c) ^ 2 := by
    intro c s hs_mem
    have hs_pos : 0 < s := lt_trans ht2 hs_mem.1
    have hse : s₀ ≤ 1 - Real.exp (-s) := by
      have : Real.exp (-s) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.mpr (by linarith [hs_mem.1])
      linarith
    have hse_pos : 0 < 1 - Real.exp (-s) := lt_of_lt_of_le hs0 hse
    have hM_le : symmOUDensity N s μ₀ c ≤ M₀ :=
      (symmOUDensity_le hN hs_pos μ₀ hbd c).trans
        (ouMatrixUpperBound_anti ht2 hs_mem.1.le N B₀)
    have hsf_nn := symFrobSq_nonneg c
    have hlog_bd : |Real.log (symmOUDensity N s μ₀ c) + 1| ≤
        (Clog0 + Dlog0) * (1 + symFrobSq c) := by
      have h1 := abs_log_symmOUDensity_le hN hs_pos μ₀ hbd c
      have hinv1 : 1 / (1 - Real.exp (-s)) ≤ 1 / s₀ :=
        div_le_div_of_nonneg_left zero_le_one hs0 hse
      have hlogs : -Real.log (1 - Real.exp (-s)) ≤ -Real.log s₀ :=
        neg_le_neg (Real.log_le_log hs0 hse)
      have hB_le : B₀ ^ 2 / (1 - Real.exp (-s)) ≤ B₀ ^ 2 / s₀ :=
        div_le_div_of_nonneg_left (sq_nonneg B₀) hs0 hse
      have hD_le : (N : ℝ) / (2 * (1 - Real.exp (-s))) ≤ Dlog0 := by
        dsimp only [Dlog0]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hC_le : ((N : ℝ) + K) * (-(1 / 2) * Real.log (1 - Real.exp (-s)) + B₀ ^ 2 / 2 +
          B₀ ^ 2 / (1 - Real.exp (-s))) + 1 ≤ Clog0 := by
        dsimp only [Clog0]
        have hNK : (0 : ℝ) ≤ (N : ℝ) + K := by positivity
        nlinarith
      have hC0_nn : 0 ≤ Clog0 := by
        dsimp only [Clog0]
        have : 0 ≤ -(1 / 2) * Real.log s₀ := by linarith
        have : 0 ≤ ((N : ℝ) + K) *
            (-(1 / 2) * Real.log s₀ + B₀ ^ 2 / 2 + B₀ ^ 2 / s₀) :=
          mul_nonneg (by positivity) (by positivity)
        linarith
      have hD0_nn : 0 ≤ Dlog0 := by dsimp only [Dlog0]; positivity
      have habs : |Real.log (symmOUDensity N s μ₀ c) + 1| ≤
          |Real.log (symmOUDensity N s μ₀ c)| + 1 := by
        simpa using abs_add_le (Real.log (symmOUDensity N s μ₀ c)) 1
      calc |Real.log (symmOUDensity N s μ₀ c) + 1|
          ≤ Clog0 + Dlog0 * symFrobSq c := by
            have := mul_le_mul_of_nonneg_right hD_le hsf_nn
            linarith
        _ ≤ (Clog0 + Dlog0) * (1 + symFrobSq c) := by
            nlinarith [mul_nonneg hC0_nn hsf_nn]
    have hd_bd : |symmOUDensityDerivT N s μ₀ c| ≤ M₀ * (A1 + A2) * (1 + symFrobSq c) := by
      have h1 := abs_symmOUDensityDerivT_le hN hs_pos μ₀ hbd c
      have hinv2 : 1 / (1 - Real.exp (-s)) ^ 2 ≤ 1 / s₀ ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hs0) (pow_le_pow_left₀ hs0.le hse 2)
      have hA1 : (N : ℝ) * (N : ℝ) / (1 - Real.exp (-s)) ^ 2 * (1 + B₀ ^ 2) ≤ A1 := by
        dsimp only [A1]
        calc (N : ℝ) * (N : ℝ) / (1 - Real.exp (-s)) ^ 2 * (1 + B₀ ^ 2)
            = ((N : ℝ) * (N : ℝ) * (1 + B₀ ^ 2)) * (1 / (1 - Real.exp (-s)) ^ 2) := by ring
          _ ≤ ((N : ℝ) * (N : ℝ) * (1 + B₀ ^ 2)) * (1 / s₀ ^ 2) :=
              mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = (N : ℝ) * (N : ℝ) / s₀ ^ 2 * (1 + B₀ ^ 2) := by ring
      have hA2 : 2 * (N : ℝ) / (1 - Real.exp (-s)) ^ 2 ≤ A2 := by
        dsimp only [A2]
        calc 2 * (N : ℝ) / (1 - Real.exp (-s)) ^ 2
            = (2 * (N : ℝ)) * (1 / (1 - Real.exp (-s)) ^ 2) := by ring
          _ ≤ (2 * (N : ℝ)) * (1 / s₀ ^ 2) := mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = 2 * (N : ℝ) / s₀ ^ 2 := by ring
      have hA1_nn : 0 ≤ A1 := by positivity
      have hA2_nn : 0 ≤ A2 := by positivity
      refine h1.trans ?_
      calc symmOUDensity N s μ₀ c *
            ((N : ℝ) * (N : ℝ) / (1 - Real.exp (-s)) ^ 2 * (1 + B₀ ^ 2) +
              (2 * (N : ℝ) / (1 - Real.exp (-s)) ^ 2) * symFrobSq c)
          ≤ M₀ * (A1 + A2 * symFrobSq c) :=
            mul_le_mul hM_le
              (add_le_add hA1 (mul_le_mul_of_nonneg_right hA2 hsf_nn))
              (by positivity) hM₀_nn
        _ ≤ M₀ * ((A1 + A2) * (1 + symFrobSq c)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hA1_nn hsf_nn]) hM₀_nn
        _ = M₀ * (A1 + A2) * (1 + symFrobSq c) := by ring
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.log (symmOUDensity N s μ₀ c) + 1| * |symmOUDensityDerivT N s μ₀ c|
        ≤ ((Clog0 + Dlog0) * (1 + symFrobSq c)) * (M₀ * (A1 + A2) * (1 + symFrobSq c)) :=
          mul_le_mul hlog_bd hd_bd (abs_nonneg _) (by
            have : 0 ≤ -(1 / 2) * Real.log s₀ := by linarith
            have : 0 ≤ Clog0 := by
              dsimp only [Clog0]
              have : 0 ≤ ((N : ℝ) + K) *
                  (-(1 / 2) * Real.log s₀ + B₀ ^ 2 / 2 + B₀ ^ 2 / s₀) :=
                mul_nonneg (by positivity) (by positivity)
              linarith
            have : 0 ≤ Dlog0 := by dsimp only [Dlog0]; positivity
            positivity)
      _ = Bdom * (1 + symFrobSq c) ^ 2 := by dsimp only [Bdom]; ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem hF_meas hF_int hF'_meas
    (ae_of_all _ hbound) (integrable_one_add_symFrobSq_sq N Bdom) (ae_of_all _ hdiff)).2
  -- Now evaluate `∫ (log p̃_t + 1) * symmOUDensityDerivT = -(1/N) * matrixFisherInfo N p̃_t`!
  let u : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ :=
    fun c ↦ Real.log (symmOUDensity N t μ₀ c) + 1
  have hu_c1 : ContDiff ℝ 1 u := by
    have hlog_c1 : ContDiff ℝ 1 (fun c ↦ Real.log (symmOUDensity N t μ₀ c)) :=
      contDiff_iff_contDiffAt.mpr fun c ↦
        (Real.contDiffAt_log.mpr (symmOUDensity_pos hN ht μ₀ hbd c).ne').comp c
          (contDiff_symmOUDensity hN ht μ₀ hbd).contDiffAt
    exact hlog_c1.add contDiff_const
  set st := 1 - Real.exp (-t)
  have hst : 0 < st := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hlog_st : Real.log st ≤ 0 := Real.log_nonpos hst.le (by linarith [Real.exp_pos (-t)])
  set C1 := ((N : ℝ) + K) * (-(1 / 2) * Real.log st + B₀ ^ 2 / 2 + B₀ ^ 2 / st) + 1 +
    (N : ℝ) / (2 * st)
  set C2 := (N : ℝ) ^ 2 / st ^ 2 * ((N : ℝ) * B₀ ^ 2 + 1)
  set Cu := max C1 C2
  have hC1_nn : 0 ≤ C1 := by
    dsimp only [C1]
    have h1 : 0 ≤ -(1 / 2) * Real.log st := by linarith
    have : 0 ≤ ((N : ℝ) + K) * (-(1 / 2) * Real.log st + B₀ ^ 2 / 2 + B₀ ^ 2 / st) :=
      mul_nonneg (by positivity) (by positivity)
    have : 0 ≤ (N : ℝ) / (2 * st) := by positivity
    linarith
  have hCu_nn : 0 ≤ Cu := le_trans hC1_nn (le_max_left _ _)
  have hu_bd : ∀ c, |u c| ≤ Cu * (1 + symFrobSq c) := fun c ↦ by
    have h1 := abs_log_symmOUDensity_le hN ht μ₀ hbd c
    have hsf_nn := symFrobSq_nonneg c
    have habs : |u c| ≤ |Real.log (symmOUDensity N t μ₀ c)| + 1 := by
      simpa [u] using abs_add_le (Real.log (symmOUDensity N t μ₀ c)) 1
    have hC1_le : C1 ≤ Cu := le_max_left _ _
    have hbase_nn :
        0 ≤ ((N : ℝ) + K) * (-(1 / 2) * Real.log st + B₀ ^ 2 / 2 + B₀ ^ 2 / st) + 1 := by
      have : 0 ≤ -(1 / 2) * Real.log st := by linarith
      have : 0 ≤ ((N : ℝ) + K) * (-(1 / 2) * Real.log st + B₀ ^ 2 / 2 + B₀ ^ 2 / st) :=
        mul_nonneg (by positivity) (by positivity)
      linarith
    have hlin : |u c| ≤ C1 * (1 + symFrobSq c) := by
      have hterm1 : ((N : ℝ) + K) * (-(1 / 2) * Real.log st + B₀ ^ 2 / 2 + B₀ ^ 2 / st) + 1 +
          (N : ℝ) / (2 * st) * symFrobSq c ≤ C1 * (1 + symFrobSq c) := by
        dsimp only [C1]
        have : 0 ≤ (N : ℝ) / (2 * st) := by positivity
        nlinarith [mul_nonneg hbase_nn hsf_nn]
      linarith
    exact hlin.trans (mul_le_mul_of_nonneg_right hC1_le (by linarith))
  have hdu_bd : ∀ c, frobSqGrad u c ≤ Cu * (1 + symFrobSq c) ^ 2 := fun c ↦ by
    have heq_fd :
        fderiv ℝ u c = fderiv ℝ (fun x ↦ Real.log (symmOUDensity N t μ₀ x)) c := by
      have h1 : DifferentiableAt ℝ (fun x ↦ Real.log (symmOUDensity N t μ₀ x)) c :=
        (Real.hasDerivAt_log (symmOUDensity_pos hN ht μ₀ hbd c).ne').comp_hasFDerivAt c
          (hasFDerivAt_symmOUDensity hN ht μ₀ hbd c) |>.differentiableAt
      exact (h1.hasFDerivAt.add_const (1 : ℝ)).fderiv
    have hsf_nn := symFrobSq_nonneg c
    have hsq_eq : frobSqGrad u c =
        frobSqGrad (fun x ↦ Real.log (symmOUDensity N t μ₀ x)) c := by
      rw [← frobSqLin_fderiv, heq_fd, frobSqLin_fderiv]
    rw [hsq_eq]
    refine (frobSqGrad_log_symmOUDensity_le hN ht μ₀ hbd c).trans ?_
    have hNB : 0 ≤ (N : ℝ) * B₀ ^ 2 := by positivity
    have h1 : 1 ≤ (1 + symFrobSq c) ^ 2 := by nlinarith
    have h2 : symFrobSq c ≤ (1 + symFrobSq c) ^ 2 := by nlinarith
    have hlin : (N : ℝ) * B₀ ^ 2 + symFrobSq c ≤
        ((N : ℝ) * B₀ ^ 2 + 1) * (1 + symFrobSq c) ^ 2 := by
      have := le_mul_of_one_le_right hNB h1
      linarith
    calc (N : ℝ) ^ 2 / st ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)
        ≤ (N : ℝ) ^ 2 / st ^ 2 * (((N : ℝ) * B₀ ^ 2 + 1) * (1 + symFrobSq c) ^ 2) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = C2 * (1 + symFrobSq c) ^ 2 := by dsimp only [C2]; ring
      _ ≤ Cu * (1 + symFrobSq c) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hibp := integral_mul_symmOUDensityDerivT_eq hN ht hCu_nn μ₀ hbd hu_c1 hu_bd hdu_bd
  have hinner_eq : ∀ c, frobGradInner u (symmOUDensity N t μ₀) c =
      frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c := fun c ↦ by
    have hpos := symmOUDensity_pos hN ht μ₀ hbd c
    have hfd_u : fderiv ℝ u c =
        (symmOUDensity N t μ₀ c)⁻¹ • fderiv ℝ (symmOUDensity N t μ₀) c := by
      have hp_fd :=
        ((contDiff_symmOUDensity hN ht μ₀ hbd).differentiable (by norm_num) c).hasFDerivAt
      exact (((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt c hp_fd).add_const (1 : ℝ)).fderiv
    rw [frobGradInner_def, hfd_u, frobSqGrad_eq_sum]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hd_rew : ∑ i : Fin N,
        (symmOUDensity N t μ₀ c)⁻¹ *
          fderiv ℝ (symmOUDensity N t μ₀) c (Pi.single i 1, 0) *
          fderiv ℝ (symmOUDensity N t μ₀) c (Pi.single i 1, 0) =
        (symmOUDensity N t μ₀ c)⁻¹ *
          ∑ i : Fin N, (fderiv ℝ (symmOUDensity N t μ₀) c (Pi.single i 1, 0)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have ho_rew : ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        (symmOUDensity N t μ₀ c)⁻¹ *
          fderiv ℝ (symmOUDensity N t μ₀) c (0, Pi.single p 1) *
          fderiv ℝ (symmOUDensity N t μ₀) c (0, Pi.single p 1) =
        (symmOUDensity N t μ₀ c)⁻¹ *
          ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
            (fderiv ℝ (symmOUDensity N t μ₀) c (0, Pi.single p 1)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hd_rew, ho_rew]
    field_simp [hpos.ne']
  rw [show (∫ c, frobGradInner u (symmOUDensity N t μ₀) c ∂(goeCoordMeasure N)) =
      matrixFisherInfo N (symmOUDensity N t μ₀) from by
    rw [matrixFisherInfo_def]; exact integral_congr_ae (ae_of_all _ hinner_eq)] at hibp
  exact hderiv.congr_deriv hibp

/-! ## Section 3: Sharp Fisher Bounds via Exponential Contraction and MVT -/

/-- Sharp entropy-Fisher dissipation inequality via exponential Fisher contraction:
`H_mat(p̃_t) + ((e^{t - t₀} - 1) / N) * I_mat(p̃_t) ≤ H_mat(p̃_{t₀})`. -/
theorem matrixEntropy_add_fisher_exp_le {N : ℕ} (hN : 1 ≤ N) {t₀ t B₀ : ℝ}
    (ht₀ : 0 < t₀) (hle : t₀ ≤ t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    matrixEntropy N (symmOUDensity N t μ₀) +
        ((Real.exp (t - t₀) - 1) / (N : ℝ)) *
          matrixFisherInfo N (symmOUDensity N t μ₀) ≤
      matrixEntropy N (symmOUDensity N t₀ μ₀) := by
  set I := matrixFisherInfo N (symmOUDensity N t μ₀)
  let h : ℝ → ℝ := fun s ↦ matrixEntropy N (symmOUDensity N s μ₀) -
    ((Real.exp (t - s) - 1) / (N : ℝ)) * I
  have hderiv : ∀ s ∈ Set.Icc t₀ t,
      HasDerivAt h
        (-(1 / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N s μ₀) +
          (Real.exp (t - s) / (N : ℝ)) * I) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs.1
    have h1 := hasDerivAt_matrixEntropy_symmOUDensity hN hs_pos μ₀ hbd
    have h2 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := (hasDerivAt_id s).const_sub t
    have h3 : HasDerivAt (fun r ↦ Real.exp (t - r) - 1) (-Real.exp (t - s)) s := by
      simpa [mul_neg_one] using ((Real.hasDerivAt_exp (t - s)).comp s h2).sub_const 1
    have h4 := ((h3.div_const (N : ℝ)).mul_const I)
    exact (h1.sub h4).congr_deriv (by ring)
  have hcont : ContinuousOn h (Set.Icc t₀ t) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc t₀ t)) := fun s hs ↦
    (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ s ∈ interior (Set.Icc t₀ t), deriv h s ≤ 0 := by
    intro s hs
    have hmem := interior_subset hs
    rw [(hderiv s hmem).deriv]
    have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hmem.1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hcontr : Real.exp (t - s) * I ≤ matrixFisherInfo N (symmOUDensity N s μ₀) := by
      rcases hmem.2.eq_or_lt with rfl | hlt
      · simp [I]
      · have hdiff_pos : 0 < t - s := sub_pos.mpr hlt
        have hc := matrixFisherInfo_symmOUDensity_mehler_le hN hs_pos hdiff_pos μ₀ hbd
        rw [show s + (t - s) = t by ring] at hc
        have hmul := mul_le_mul_of_nonneg_left hc (Real.exp_pos (t - s)).le
        have hexp : Real.exp (t - s) * Real.exp (-(t - s)) = 1 := by
          rw [← Real.exp_add]; simp
        dsimp only [I]
        calc Real.exp (t - s) * matrixFisherInfo N (symmOUDensity N t μ₀)
            ≤ Real.exp (t - s) * (Real.exp (-(t - s)) *
                matrixFisherInfo N (symmOUDensity N s μ₀)) := hmul
          _ = (Real.exp (t - s) * Real.exp (-(t - s))) *
                matrixFisherInfo N (symmOUDensity N s μ₀) := by ring
          _ = matrixFisherInfo N (symmOUDensity N s μ₀) := by rw [hexp, one_mul]
    have hdiv := div_le_div_of_nonneg_right hcontr hNpos.le
    calc -(1 / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N s μ₀) +
          (Real.exp (t - s) / (N : ℝ)) * I
        = (Real.exp (t - s) * I -
            matrixFisherInfo N (symmOUDensity N s μ₀)) / (N : ℝ) := by ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hNpos.le
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hcont hdiff hnonpos
  have hle_val := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  dsimp only [h] at hle_val
  simp only [sub_self, Real.exp_zero, zero_div, zero_mul, sub_zero] at hle_val
  linarith

/-- Sharp upper bound on matrix Fisher info:
`I_mat(p̃_t) ≤ (N / (t - t₀)) * H_mat(p̃_{t₀})`. -/
theorem matrixFisherInfo_symmOUDensity_le_div {N : ℕ} (hN : 1 ≤ N) {t₀ t B₀ : ℝ}
    (ht₀ : 0 < t₀) (hlt : t₀ < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    matrixFisherInfo N (symmOUDensity N t μ₀) ≤
      ((N : ℝ) / (t - t₀)) * matrixEntropy N (symmOUDensity N t₀ μ₀) := by
  have ht : 0 < t := lt_trans ht₀ hlt
  have h1 := matrixEntropy_add_fisher_exp_le hN ht₀ hlt.le μ₀ hbd
  have h2 := matrixEntropy_symmOUDensity_nonneg hN ht μ₀ hbd
  have hexp : t - t₀ ≤ Real.exp (t - t₀) - 1 := by
    linarith [Real.add_one_le_exp (t - t₀)]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdt : 0 < t - t₀ := sub_pos.mpr hlt
  have hI_nn : 0 ≤ matrixFisherInfo N (symmOUDensity N t μ₀) :=
    matrixFisherInfo_nonneg N fun c ↦ symmOUDensity_nonneg _ _ _ c
  have h3 : ((t - t₀) / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N t μ₀) ≤
      matrixEntropy N (symmOUDensity N t₀ μ₀) := by
    have hmul : ((t - t₀) / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N t μ₀) ≤
        ((Real.exp (t - t₀) - 1) / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N t μ₀) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp hNpos.le) hI_nn
    linarith
  calc matrixFisherInfo N (symmOUDensity N t μ₀)
      = ((N : ℝ) / (t - t₀)) * (((t - t₀) / (N : ℝ)) *
          matrixFisherInfo N (symmOUDensity N t μ₀)) := by
        field_simp [hNpos.ne', hdt.ne']
    _ ≤ ((N : ℝ) / (t - t₀)) * matrixEntropy N (symmOUDensity N t₀ μ₀) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Explicit `O(N^3 / t)` matrix Fisher information bound for `symmOUDensity N t μ₀`. -/
theorem matrixFisherInfo_symmOUDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    matrixFisherInfo N (symmOUDensity N t μ₀) ≤
      (2 * (N : ℝ) ^ 3 / t) * (|Real.log (1 - Real.exp (-(t / 2)))| + B₀ ^ 2) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hlt : t / 2 < t := by linarith
  have h1 := matrixFisherInfo_symmOUDensity_le_div hN ht2 hlt μ₀ hbd
  have h2 : matrixEntropy N (symmOUDensity N (t / 2) μ₀) ≤
      (N : ℝ) ^ 2 * (|Real.log (1 - Real.exp (-(t / 2)))| + B₀ ^ 2) :=
    integral_symmOUDensity_mul_log_le hN ht2 μ₀ hbd
  have hrew : (N : ℝ) / (t - t / 2) = 2 * (N : ℝ) / t := by field_simp [ht.ne']; ring
  rw [hrew] at h1
  calc matrixFisherInfo N (symmOUDensity N t μ₀)
      ≤ (2 * (N : ℝ) / t) * matrixEntropy N (symmOUDensity N (t / 2) μ₀) := h1
    _ ≤ (2 * (N : ℝ) / t) *
          ((N : ℝ) ^ 2 * (|Real.log (1 - Real.exp (-(t / 2)))| + B₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 * (N : ℝ) ^ 3 / t) * (|Real.log (1 - Real.exp (-(t / 2)))| + B₀ ^ 2) := by ring

/-! ## Section 4: Eigenvalue Density `ouEigDensity` and Exact Weyl Reduction -/

/-- The `O(N)`-reduced eigenvalue density `g_t(x) := symmOUDensity N t μ₀ (x, 0)` with respect to
`goeEigenvalueMeasure N`. -/
def ouEigDensity (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (x : Fin N → ℝ) : ℝ :=
  symmOUDensity N t μ₀ (x, 0)

/-- Definitional expansion of `ProbabilityTheory.ouEigDensity`. -/
theorem ouEigDensity_def (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (x : Fin N → ℝ) :
    ouEigDensity N t μ₀ x = symmOUDensity N t μ₀ (x, 0) := (rfl)

theorem ouEigDensity_nonneg (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (x : Fin N → ℝ) :
    0 ≤ ouEigDensity N t μ₀ x :=
  symmOUDensity_nonneg N t μ₀ (x, 0)

theorem ouEigDensity_pos {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) (x : Fin N → ℝ) :
    0 < ouEigDensity N t μ₀ x :=
  symmOUDensity_pos hN ht μ₀ hbd (x, 0)

theorem ouEigDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) (x : Fin N → ℝ) :
    ouEigDensity N t μ₀ x ≤ ouMatrixUpperBound N B₀ t :=
  symmOUDensity_le hN ht μ₀ hbd (x, 0)

theorem contDiff_ouEigDensity {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ContDiff ℝ 1 (ouEigDensity N t μ₀) :=
  (contDiff_symmOUDensity hN ht μ₀ hbd).comp
    (ContinuousLinearMap.inl ℝ (Fin N → ℝ)
      ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)).contDiff

private lemma exists_adSymCLM_diag {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ∃ V : Matrix.unitaryGroup (Fin N) ℝ,
      c = adSymCLM V
        (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c), 0) := by
  obtain ⟨V, hV⟩ := exists_orthogonal_diag_realIncreasingEigenvalues
    (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  refine ⟨V, ?_⟩
  have hdiag : realSymOfCoord
      (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c),
        (0 : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) =
      Matrix.diagonal
        (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) := by
    ext i j
    rw [realSymOfCoord_def, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceDIte, Pi.zero_apply, Matrix.diagonal_apply_ne _ hij]
      split_ifs <;> rfl
  rw [adSymCLM_def, hdiag, ← hV, symCoordOfReal_realSymOfCoord]

/-- Exact spectral invariance: `symmOUDensity N t μ₀ c` depends only on the ordered eigenvalues
of `realSymOfCoord c`. -/
theorem symmOUDensity_eq_ouEigDensity_eigs (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symmOUDensity N t μ₀ c =
      ouEigDensity N t μ₀
        (realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) := by
  obtain ⟨V, hV⟩ := exists_adSymCLM_diag c
  conv_lhs => rw [hV]
  rw [symmOUDensity_comp_adSymCLM, ouEigDensity_def]

private lemma realIncreasingEigenvalues_congr {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    realIncreasingEigenvalues A hA = realIncreasingEigenvalues B hB := by
  subst h; rfl

/-- Exact eigenvalue pushforward law of the matrix Ornstein-Uhlenbeck process at time `t > 0`:
`(ouCoordMeasure N t μ₀).map λ = (goeEigenvalueMeasure N).withDensity (ofReal ∘ g_t)`. -/
theorem map_realIncreasingEigenvalues_ouCoord {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    (ouCoordMeasure N t μ₀).map
        (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) =
      (goeEigenvalueMeasure N).withDensity
        (fun x ↦ ENNReal.ofReal (ouEigDensity N t μ₀ x)) := by
  let eig := fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
    realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hm_eig : Measurable eig := (continuous_realIncreasingEigenvalues N).measurable
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  ext s hs
  rw [Measure.map_apply hm_eig hs, withDensity_apply _ hs,
    ouCoordMeasure_eq_withDensity hN ht μ₀, withDensity_apply _ (hm_eig hs)]
  have heig_inv : ∀ (U : Matrix.unitaryGroup (Fin N) ℝ) c,
      eig (adSymCLM U c) = eig c := fun U c ↦ by
    dsimp only [eig]
    have hmat : realSymOfCoord (adSymCLM U c) = U.1 * realSymOfCoord c * U.1ᵀ := by
      rw [adSymCLM_def, realSymOfCoord_symCoordOfReal]
      exact bgg_isHerm_conj_unitary (isHermitian_realSymOfCoord c) U
    exact (realIncreasingEigenvalues_congr (isHermitian_realSymOfCoord (adSymCLM U c))
      (bgg_isHerm_conj_unitary (isHermitian_realSymOfCoord c) U) hmat).trans
      (realIncreasingEigenvalues_conj (isHermitian_realSymOfCoord c) U)
  have hconst_U : ∀ U : Matrix.unitaryGroup (Fin N) ℝ,
      ∫⁻ c in eig ⁻¹' s,
          ENNReal.ofReal (ouMatrixDensity N t μ₀ c) ∂(goeCoordMeasure N) =
        ∫⁻ c in eig ⁻¹' s, ENNReal.ofReal (ouMatrixDensity N t μ₀ (adSymCLM U c))
          ∂(goeCoordMeasure N) := fun U ↦ by
    have hmp := measurePreserving_adSymCLM_goe hN U
    have hpre : adSymCLM U ⁻¹' (eig ⁻¹' s) = eig ⁻¹' s := by
      ext c; simp [heig_inv U c]
    have hmeas_g : Measurable (fun c ↦ (eig ⁻¹' s).indicator
        (fun c ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ c)) c) :=
      (ENNReal.measurable_ofReal.comp
        (contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.measurable).indicator (hm_eig hs)
    rw [← lintegral_indicator (hm_eig hs), ← lintegral_indicator (hm_eig hs)]
    calc ∫⁻ c, (eig ⁻¹' s).indicator
            (fun c ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ c)) c ∂(goeCoordMeasure N)
        = ∫⁻ c, (eig ⁻¹' s).indicator
            (fun c ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ c)) c
            ∂(Measure.map (adSymCLM U) (goeCoordMeasure N)) := by rw [hmp.map_eq]
      _ = ∫⁻ c, (eig ⁻¹' s).indicator
            (fun c ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ c)) (adSymCLM U c)
            ∂(goeCoordMeasure N) :=
          lintegral_map hmeas_g (adSymCLM U).continuous.measurable
      _ = ∫⁻ c, (eig ⁻¹' s).indicator
            (fun c ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ (adSymCLM U c))) c
            ∂(goeCoordMeasure N) := by
          refine lintegral_congr fun c ↦ ?_
          by_cases hc : eig c ∈ s
          · simp [Set.indicator_of_mem, hc, heig_inv U c]
          · simp [Set.indicator_of_notMem, hc, heig_inv U c]
  have hm_prod : Measurable (fun p :
      Matrix.unitaryGroup (Fin N) ℝ ×
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦
      (eig ⁻¹' s).indicator
        (fun c ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ (adSymCLM p.1 c))) p.2) := by
    have hms : MeasurableSet (Set.univ ×ˢ (eig ⁻¹' s) :
        Set (Matrix.unitaryGroup (Fin N) ℝ × _)) :=
      MeasurableSet.univ.prod (hm_eig hs)
    have heq : (fun p : Matrix.unitaryGroup (Fin N) ℝ ×
          ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦
        (eig ⁻¹' s).indicator
          (fun c ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ (adSymCLM p.1 c))) p.2) =
        (Set.univ ×ˢ (eig ⁻¹' s)).indicator
          (fun p ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ (adSymCLM p.1 p.2))) := by
      funext p; by_cases hp : p.2 ∈ eig ⁻¹' s <;> simp [hp]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp
      ((contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.comp
        (continuous_adSymCLM_uncurry N)).measurable).indicator hms
  calc ∫⁻ c in eig ⁻¹' s, ENNReal.ofReal (ouMatrixDensity N t μ₀ c) ∂(goeCoordMeasure N)
      = ∫⁻ U, (∫⁻ c in eig ⁻¹' s,
          ENNReal.ofReal (ouMatrixDensity N t μ₀ (adSymCLM U c))
            ∂(goeCoordMeasure N)) ∂haar := by
        simp_rw [← hconst_U]; simp [haar]
    _ = ∫⁻ c, (∫⁻ U, (eig ⁻¹' s).indicator
          (fun c ↦ ENNReal.ofReal (ouMatrixDensity N t μ₀ (adSymCLM U c))) c ∂haar)
          ∂(goeCoordMeasure N) := by
        simp_rw [← lintegral_indicator (hm_eig hs)]
        exact lintegral_lintegral_swap hm_prod.aemeasurable
    _ = ∫⁻ c in eig ⁻¹' s,
          ENNReal.ofReal (symmOUDensity N t μ₀ c) ∂(goeCoordMeasure N) := by
        rw [← lintegral_indicator (hm_eig hs)]
        refine lintegral_congr fun c ↦ ?_
        by_cases hc : c ∈ eig ⁻¹' s
        · simp only [Set.indicator_of_mem hc]
          have hint_c : Integrable (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
              ouMatrixDensity N t μ₀ (adSymCLM U c)) haar := by
            have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
                ouMatrixDensity N t μ₀ (adSymCLM U c)) :=
              (contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.comp
                (continuous_adSymCLM_apply c)
            exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [symmOUDensity_def]
          exact (ofReal_integral_eq_lintegral_ofReal hint_c
            (ae_of_all _ fun U ↦ ouMatrixDensity_nonneg _ _ _ _)).symm
        · simp [hc]
    _ = ∫⁻ c in eig ⁻¹' s,
          ENNReal.ofReal (ouEigDensity N t μ₀ (eig c)) ∂(goeCoordMeasure N) := by
        refine setLIntegral_congr_fun (hm_eig hs) fun c _ ↦ ?_
        rw [symmOUDensity_eq_ouEigDensity_eigs]
    _ = ∫⁻ x in s, ENNReal.ofReal (ouEigDensity N t μ₀ x) ∂(goeEigenvalueMeasure N) := by
        rw [← map_realIncreasingEigenvalues_goeCoord hN]
        exact (setLIntegral_map hs
          (ENNReal.measurable_ofReal.comp
            (contDiff_ouEigDensity hN ht μ₀ hbd).continuous.measurable)
          hm_eig).symm

/-- Probability normalization of `ouEigDensity N t μ₀` under `goeEigenvalueMeasure N`. -/
theorem integral_ouEigDensity_eq_one {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ∫ x, ouEigDensity N t μ₀ x ∂(goeEigenvalueMeasure N) = 1 := by
  let eig := fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
    realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hm_eig : Measurable eig := (continuous_realIncreasingEigenvalues N).measurable
  have hc := (contDiff_ouEigDensity hN ht μ₀ hbd).continuous
  rw [← map_realIncreasingEigenvalues_goeCoord hN,
    integral_map hm_eig.aemeasurable hc.aestronglyMeasurable]
  calc ∫ c, ouEigDensity N t μ₀ (eig c) ∂(goeCoordMeasure N)
      = ∫ c, symmOUDensity N t μ₀ c ∂(goeCoordMeasure N) :=
        integral_congr_ae (ae_of_all _ fun c ↦
          (symmOUDensity_eq_ouEigDensity_eigs N t μ₀ c).symm)
    _ = 1 := integral_symmOUDensity_eq_one hN ht μ₀ hbd

/-- Exact KL entropy identity between the eigenvalue density `ouEigDensity` and the symmetrized
matrix density `symmOUDensity`. -/
theorem integral_ouEigDensity_mul_log_eq {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ∫ x, ouEigDensity N t μ₀ x * Real.log (ouEigDensity N t μ₀ x)
        ∂(goeEigenvalueMeasure N) =
      matrixEntropy N (symmOUDensity N t μ₀) := by
  let eig := fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
    realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hm_eig : Measurable eig := (continuous_realIncreasingEigenvalues N).measurable
  have hc := (contDiff_ouEigDensity hN ht μ₀ hbd).continuous
  have hcont : Continuous
      (fun x ↦ ouEigDensity N t μ₀ x * Real.log (ouEigDensity N t μ₀ x)) :=
    hc.mul (hc.log fun x ↦ (ouEigDensity_pos hN ht μ₀ hbd x).ne')
  rw [← map_realIncreasingEigenvalues_goeCoord hN,
    integral_map hm_eig.aemeasurable hcont.aestronglyMeasurable, matrixEntropy_def]
  exact integral_congr_ae (ae_of_all _ fun c ↦ by
    dsimp only; rw [← symmOUDensity_eq_ouEigDensity_eigs N t μ₀ c])

/-- Eigenvalue Fisher information is bounded above by the matrix Fisher information:
`∫ sqGradNorm g_t / g_t dμ_GOE,eig ≤ matrixFisherInfo N (symmOUDensity N t μ₀)`. -/
theorem integral_sqGradNorm_div_ouEigDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    Integrable (fun x ↦ sqGradNorm (ouEigDensity N t μ₀) x / ouEigDensity N t μ₀ x)
      (goeEigenvalueMeasure N) ∧
    ∫ x, sqGradNorm (ouEigDensity N t μ₀) x / ouEigDensity N t μ₀ x
        ∂(goeEigenvalueMeasure N) ≤
      matrixFisherInfo N (symmOUDensity N t μ₀) := by
  let eig := fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
    realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hm_eig : Measurable eig := (continuous_realIncreasingEigenvalues N).measurable
  have hc1_g := contDiff_ouEigDensity hN ht μ₀ hbd
  have hc1_p := contDiff_symmOUDensity hN ht μ₀ hbd
  have hcont_sq : Continuous (sqGradNorm (ouEigDensity N t μ₀)) := by
    have heq : sqGradNorm (ouEigDensity N t μ₀) = fun x ↦
        ∑ i : Fin N, (fderiv ℝ (ouEigDensity N t μ₀) x (Pi.single i 1)) ^ 2 :=
      funext fun x ↦ sqGradNorm_def _ x
    rw [heq]
    have hsum : ∀ (s : Finset (Fin N)) (f : Fin N → (Fin N → ℝ) → ℝ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a t ha ih =>
        have hrew : (fun x ↦ ∑ i ∈ insert a t, f i x) =
            fun x ↦ f a x + ∑ i ∈ t, f i x :=
          funext fun x ↦ Finset.sum_insert ha
        rw [hrew]
        exact (hf a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hsum Finset.univ _ fun i _ ↦
      ((hc1_g.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2
  have hcont_f : Continuous
      (fun x ↦ sqGradNorm (ouEigDensity N t μ₀) x / ouEigDensity N t μ₀ x) :=
    hcont_sq.div hc1_g.continuous fun x ↦ (ouEigDensity_pos hN ht μ₀ hbd x).ne'
  have hpt : ∀ c, sqGradNorm (ouEigDensity N t μ₀) (eig c) / ouEigDensity N t μ₀ (eig c) ≤
      frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c := fun c ↦ by
    obtain ⟨V, hV⟩ := exists_adSymCLM_diag c
    have hgrad_le : sqGradNorm (ouEigDensity N t μ₀) (eig c) ≤
        frobSqGrad (symmOUDensity N t μ₀) (eig c, 0) := by
      exact sqGradNorm_restrict_diag_le_frobSqGrad
        (hc1_p.differentiable (by norm_num) (eig c, 0))
    have hgrad_inv : frobSqGrad (symmOUDensity N t μ₀) (eig c, 0) =
        frobSqGrad (symmOUDensity N t μ₀) c := by
      have hcomp_eq : symmOUDensity N t μ₀ ∘ adSymCLM V = symmOUDensity N t μ₀ :=
        funext fun z ↦ symmOUDensity_comp_adSymCLM N t μ₀ V z
      have h := frobSqGrad_comp_adSymCLM V
        (c := (eig c, 0)) (hc1_p.differentiable (by norm_num) (adSymCLM V (eig c, 0)))
      rw [hcomp_eq, ← hV] at h
      exact h
    rw [symmOUDensity_eq_ouEigDensity_eigs N t μ₀ c]
    exact div_le_div_of_nonneg_right (hgrad_le.trans_eq hgrad_inv)
      (ouEigDensity_nonneg N t μ₀ (eig c))
  have hint_mat := integrable_frobSqGrad_div_symmOUDensity hN ht μ₀ hbd
  have hint_comp : Integrable
      (fun c ↦ sqGradNorm (ouEigDensity N t μ₀) (eig c) / ouEigDensity N t μ₀ (eig c))
      (goeCoordMeasure N) := by
    refine hint_mat.mono'
      (hcont_f.comp (continuous_realIncreasingEigenvalues N)).aestronglyMeasurable
      (ae_of_all _ fun c ↦ ?_)
    have hnn_l :
        0 ≤ sqGradNorm (ouEigDensity N t μ₀) (eig c) / ouEigDensity N t μ₀ (eig c) :=
      div_nonneg (by rw [sqGradNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (ouEigDensity_nonneg _ _ _ _)
    rw [Real.norm_of_nonneg hnn_l]
    exact hpt c
  have hint_eig : Integrable
      (fun x ↦ sqGradNorm (ouEigDensity N t μ₀) x / ouEigDensity N t μ₀ x)
      (goeEigenvalueMeasure N) := by
    rw [← map_realIncreasingEigenvalues_goeCoord hN]
    exact (integrable_map_measure hcont_f.aestronglyMeasurable hm_eig.aemeasurable).mpr hint_comp
  refine ⟨hint_eig, ?_⟩
  rw [← map_realIncreasingEigenvalues_goeCoord hN,
    integral_map hm_eig.aemeasurable hcont_f.aestronglyMeasurable, matrixFisherInfo_def]
  exact integral_mono hint_comp hint_mat hpt

/-! ## Section 5: Exponential KL Entropy Decay via Bakry-Émery LSI -/

private lemma goeLocalizedMeasure_zero_eq {N : ℕ} (hN : 1 ≤ N) :
    goeLocalizedMeasure N 0 = goeEigenvalueMeasure N := by
  have huniv : goeEigenvalueMeasure N Set.univ = 1 :=
    (isProbabilityMeasure_goeEigenvalueMeasure hN).measure_univ
  have hZ : localizedZ N 0 = 1 := by
    rw [localizedZ_def]
    simp [huniv]
  rw [goeLocalizedMeasure_def, hZ]
  simp

/-- Bakry-Émery logarithmic Sobolev inequality for `symmOUDensity` via the eigenvalue LSI at
`A = 0`: `H_mat(p̃_t) ≤ (1 / N) * I_mat(p̃_t)`. -/
theorem matrixEntropy_le_inv_mul_matrixFisherInfo {N : ℕ} (hN : 1 ≤ N)
    {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    matrixEntropy N (symmOUDensity N t μ₀) ≤
      (1 / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N t μ₀) := by
  let eig := fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
    realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hm_eig : Measurable eig := (continuous_realIncreasingEigenvalues N).measurable
  have hg_c1 := contDiff_ouEigDensity hN ht μ₀ hbd
  have hg_pos := ouEigDensity_pos hN ht μ₀ hbd
  have hg_prob := integral_ouEigDensity_eq_one hN ht μ₀ hbd
  have hg_int : Integrable (ouEigDensity N t μ₀) (goeEigenvalueMeasure N) := by
    rw [← map_realIncreasingEigenvalues_goeCoord hN]
    refine (integrable_map_measure hg_c1.continuous.aestronglyMeasurable
      hm_eig.aemeasurable).mpr ?_
    refine (integrable_const (ouMatrixUpperBound N B₀ t)).mono'
      (hg_c1.continuous.comp (continuous_realIncreasingEigenvalues N)).aestronglyMeasurable
      (ae_of_all _ fun c ↦ ?_)
    dsimp only [Function.comp]
    rw [Real.norm_of_nonneg (ouEigDensity_nonneg _ _ _ _)]
    exact ouEigDensity_le hN ht μ₀ hbd (eig c)
  have hgent_int : Integrable
      (fun x ↦ ouEigDensity N t μ₀ x * Real.log (ouEigDensity N t μ₀ x))
      (goeEigenvalueMeasure N) := by
    have hcont : Continuous
        (fun x ↦ ouEigDensity N t μ₀ x * Real.log (ouEigDensity N t μ₀ x)) :=
      hg_c1.continuous.mul (hg_c1.continuous.log fun x ↦ (hg_pos x).ne')
    rw [← map_realIncreasingEigenvalues_goeCoord hN]
    refine (integrable_map_measure hcont.aestronglyMeasurable hm_eig.aemeasurable).mpr ?_
    have heq_f :
        (fun c ↦ ouEigDensity N t μ₀ (eig c) * Real.log (ouEigDensity N t μ₀ (eig c))) =
        fun c ↦ symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c) :=
      funext fun c ↦ by rw [← symmOUDensity_eq_ouEigDensity_eigs N t μ₀ c]
    change Integrable
      (fun c ↦ ouEigDensity N t μ₀ (eig c) * Real.log (ouEigDensity N t μ₀ (eig c)))
      (goeCoordMeasure N)
    rw [heq_f]
    set M := ouMatrixUpperBound N B₀ t
    set st := 1 - Real.exp (-t)
    set Cl := (N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) *
      (-(1 / 2) * Real.log st + B₀ ^ 2 / 2 + B₀ ^ 2 / st)
    set Dl := (N : ℝ) / (2 * st)
    have hpc := (contDiff_symmOUDensity hN ht μ₀ hbd).continuous
    refine (((integrable_const Cl).add ((integrable_symFrobSq_goe N).const_mul Dl)).const_mul
        M).mono'
      (hpc.mul (hpc.log fun c ↦ (symmOUDensity_pos hN ht μ₀ hbd c).ne')).aestronglyMeasurable
      (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symmOUDensity_nonneg _ _ _ _)]
    exact mul_le_mul (symmOUDensity_le hN ht μ₀ hbd c)
      (abs_log_symmOUDensity_le hN ht μ₀ hbd c) (abs_nonneg _)
      (ouMatrixUpperBound_pos ht N B₀).le
  obtain ⟨hfish_int, hfish_le⟩ := integral_sqGradNorm_div_ouEigDensity_le hN ht μ₀ hbd
  have hlsi := goeLocalizedMeasure_lsi_density hN (le_refl (0 : ℝ)) hg_c1 hg_pos
    (by rwa [goeLocalizedMeasure_zero_eq hN])
    (by rwa [goeLocalizedMeasure_zero_eq hN])
    (by rwa [goeLocalizedMeasure_zero_eq hN])
    (by rwa [goeLocalizedMeasure_zero_eq hN])
  rw [goeLocalizedMeasure_zero_eq hN] at hlsi
  have hconst : (1 / (2 * ((N : ℝ) / 2 + 0))) = 1 / (N : ℝ) := by ring
  rw [hconst, integral_ouEigDensity_mul_log_eq hN ht μ₀ hbd] at hlsi
  exact hlsi.trans (mul_le_mul_of_nonneg_left hfish_le (by positivity))

/-- Exponential KL entropy decay along the symmetrized matrix OU flow:
`H_mat(p̃_t) ≤ e^{-(t - t₀)} * H_mat(p̃_{t₀})` for all `0 < t₀ ≤ t`. -/
theorem matrixEntropy_symmOUDensity_exp_decay {N : ℕ} (hN : 1 ≤ N) {t₀ t B₀ : ℝ}
    (ht₀ : 0 < t₀) (hle : t₀ ≤ t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    matrixEntropy N (symmOUDensity N t μ₀) ≤
      Real.exp (-(t - t₀)) * matrixEntropy N (symmOUDensity N t₀ μ₀) := by
  let h : ℝ → ℝ := fun s ↦ Real.exp s * matrixEntropy N (symmOUDensity N s μ₀)
  have hderiv : ∀ s ∈ Set.Icc t₀ t,
      HasDerivAt h
        (Real.exp s * (matrixEntropy N (symmOUDensity N s μ₀) -
          (1 / (N : ℝ)) * matrixFisherInfo N (symmOUDensity N s μ₀))) s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs.1
    have h1 := Real.hasDerivAt_exp s
    have h2 := hasDerivAt_matrixEntropy_symmOUDensity hN hs_pos μ₀ hbd
    exact (h1.mul h2).congr_deriv (by ring)
  have hcont : ContinuousOn h (Set.Icc t₀ t) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc t₀ t)) := fun s hs ↦
    (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ s ∈ interior (Set.Icc t₀ t), deriv h s ≤ 0 := fun s hs ↦ by
    have hmem := interior_subset hs
    rw [(hderiv s hmem).deriv]
    have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hmem.1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le
      (sub_nonpos.mpr (matrixEntropy_le_inv_mul_matrixFisherInfo hN hs_pos μ₀ hbd))
  have hle_val := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hcont hdiff hnonpos
    ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  dsimp only [h] at hle_val
  have hmul := mul_le_mul_of_nonneg_left hle_val (Real.exp_pos (-t)).le
  calc matrixEntropy N (symmOUDensity N t μ₀)
      = Real.exp (-t) * (Real.exp t * matrixEntropy N (symmOUDensity N t μ₀)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-t) * (Real.exp t₀ * matrixEntropy N (symmOUDensity N t₀ μ₀)) := hmul
    _ = (Real.exp (-t) * Real.exp t₀) * matrixEntropy N (symmOUDensity N t₀ μ₀) := by ring
    _ = Real.exp (-(t - t₀)) * matrixEntropy N (symmOUDensity N t₀ μ₀) := by
        rw [← Real.exp_add]; congr 2; ring

/-! ## Section 6: Master Entropic Regularization Theorem for `ouEigDensity` -/

/-- Master entropic regularization theorem for the eigenvalue distribution of the matrix
Ornstein-Uhlenbeck process starting from independent entries bounded by `B₀ / √N`:
at every `t > 0`, `g_t := ouEigDensity N t μ₀` is `C¹` and strictly positive, equals the exact
Radon-Nikodym density of the ordered eigenvalues of `ouCoordMeasure N t μ₀` with respect to
`goeEigenvalueMeasure N`, integrates to `1`, and satisfies both the `O(N^2)` KL entropy bound
and the `O(N^3 / t)` eigenvalue Fisher information bound. -/
theorem ouEigDensity_entropy_fisher_bounds {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ContDiff ℝ 1 (ouEigDensity N t μ₀) ∧
    (∀ x, 0 < ouEigDensity N t μ₀ x) ∧
    ((ouCoordMeasure N t μ₀).map
        (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) =
      (goeEigenvalueMeasure N).withDensity
        (fun x ↦ ENNReal.ofReal (ouEigDensity N t μ₀ x))) ∧
    (∫ x, ouEigDensity N t μ₀ x ∂(goeEigenvalueMeasure N) = 1) ∧
    (0 ≤ ∫ x, ouEigDensity N t μ₀ x * Real.log (ouEigDensity N t μ₀ x)
        ∂(goeEigenvalueMeasure N)) ∧
    (∫ x, ouEigDensity N t μ₀ x * Real.log (ouEigDensity N t μ₀ x)
        ∂(goeEigenvalueMeasure N) ≤
      (N : ℝ) ^ 2 * (|Real.log (1 - Real.exp (-t))| + B₀ ^ 2)) ∧
    (Integrable (fun x ↦ sqGradNorm (ouEigDensity N t μ₀) x / ouEigDensity N t μ₀ x)
        (goeEigenvalueMeasure N)) ∧
    (∫ x, sqGradNorm (ouEigDensity N t μ₀) x / ouEigDensity N t μ₀ x
        ∂(goeEigenvalueMeasure N) ≤
      (2 * (N : ℝ) ^ 3 / t) * (|Real.log (1 - Real.exp (-(t / 2)))| + B₀ ^ 2)) := by
  obtain ⟨hfish_int, hfish_le⟩ := integral_sqGradNorm_div_ouEigDensity_le hN ht μ₀ hbd
  refine ⟨contDiff_ouEigDensity hN ht μ₀ hbd,
    ouEigDensity_pos hN ht μ₀ hbd,
    map_realIncreasingEigenvalues_ouCoord hN ht μ₀ hbd,
    integral_ouEigDensity_eq_one hN ht μ₀ hbd,
    ?_, ?_, hfish_int,
    hfish_le.trans (matrixFisherInfo_symmOUDensity_le hN ht μ₀ hbd)⟩
  · rw [integral_ouEigDensity_mul_log_eq hN ht μ₀ hbd]
    exact matrixEntropy_symmOUDensity_nonneg hN ht μ₀ hbd
  · rw [integral_ouEigDensity_mul_log_eq hN ht μ₀ hbd, matrixEntropy_def]
    exact integral_symmOUDensity_mul_log_le hN ht μ₀ hbd

end ProbabilityTheory
