/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.SymmOUDensity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Mehler Semigroup and Fisher Information Contraction for `symmOUDensity`

This module establishes the Mehler semigroup identity for `symmOUDensity`, Gaussian rotation
invariance of `goeCoordMeasure N`, spatial differentiation under the Mehler integral, and
exponential contraction of matrix Fisher information along the symmetrized Ornstein-Uhlenbeck
flow.

## Main definitions and results
- `integral_symmOUDensity_mehler`:
  `∫ y, p̃_t(e^{-s/2} c + √(1 - e^{-s}) y) dγ_GOE(y) = p̃_{t+s}(c)`.
- `measurePreserving_ouStep_goe`:
  Gaussian rotation invariance `(c, y) ↦ e^{-s/2} c + √(1 - e^{-s}) y` preserves `γ_GOE`.
- `matrixFisherInfo`: `I_mat(f) := ∫ frobSqGrad f / f dγ_GOE`.
- `integrable_frobSqGrad_div_symmOUDensity`: integrability of `frobSqGrad p̃_t / p̃_t`.
- `hasFDerivAt_symmOUDensity_mehler`: differentiation under the Mehler integral.
- `matrixFisherInfo_symmOUDensity_mehler_le`:
  `I_mat(p̃_{t+s}) ≤ e^{-s} * I_mat(p̃_t)`.
- `matrixFisherInfo_symmOUDensity_antitone`:
  `0 < t₁ ≤ t₂ → I_mat(p̃_{t₂}) ≤ I_mat(p̃_{t₁})`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ## Section 1: Private Quadratic Helper and Mehler Semigroup -/

private lemma symFrobSq_smul_add_smul_le {N : ℕ} {a b : ℝ}
    (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (c y : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symFrobSq (a • c + b • y) ≤ 2 * symFrobSq c + 2 * symFrobSq y := by
  have hquad : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v ↦ by
    have h1 : (a * u + b * v) ^ 2 ≤ 2 * (a * u) ^ 2 + 2 * (b * v) ^ 2 := by
      nlinarith [sq_nonneg (a * u - b * v)]
    have h2 : (a * u) ^ 2 = a ^ 2 * u ^ 2 := by ring
    have h3 : (b * v) ^ 2 = b ^ 2 * v ^ 2 := by ring
    nlinarith [sq_nonneg u, sq_nonneg v]
  rw [symFrobSq_def, symFrobSq_def, symFrobSq_def]
  have hd : ∑ i : Fin N, (a * c.1 i + b * y.1 i) ^ 2 ≤
      2 * ∑ i : Fin N, (c.1 i) ^ 2 + 2 * ∑ i : Fin N, (y.1 i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hquad (c.1 i) (y.1 i)
  have ho : ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (a * c.2 p + b * y.2 p) ^ 2 ≤
      2 * ∑ p, (c.2 p) ^ 2 + 2 * ∑ p, (y.2 p) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦ hquad (c.2 p) (y.2 p)
  change (∑ i : Fin N, (a * c.1 i + b * y.1 i) ^ 2) +
      2 * ∑ p, (a * c.2 p + b * y.2 p) ^ 2 ≤ _
  linarith

private lemma frobSqGrad_symmOUDensity_le_sq {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (z : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobSqGrad (symmOUDensity N t μ₀) z ≤
      (ouMatrixUpperBound N B₀ t) ^ 2 *
        ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq z)) := by
  have hdiv := frobSqGrad_symmOUDensity_div_le hN ht μ₀ hbd z
  have hpos := symmOUDensity_pos hN ht μ₀ hbd z
  have hmul : frobSqGrad (symmOUDensity N t μ₀) z ≤
      (symmOUDensity N t μ₀ z) ^ 2 *
        ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq z)) := by
    have h := (div_le_iff₀ hpos).mp hdiv
    nlinarith [sq (symmOUDensity N t μ₀ z)]
  have hM2 : (symmOUDensity N t μ₀ z) ^ 2 ≤ (ouMatrixUpperBound N B₀ t) ^ 2 :=
    pow_le_pow_left₀ (symmOUDensity_nonneg _ _ _ _)
      (symmOUDensity_le hN ht μ₀ hbd z) 2
  exact hmul.trans (mul_le_mul_of_nonneg_right hM2
    (by have := symFrobSq_nonneg z; positivity))

private lemma opNorm_fderiv_symmOUDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (z : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))
    {Z : ℝ} (hZ : (N : ℝ) * B₀ ^ 2 + symFrobSq z ≤ Z) :
    ‖fderiv ℝ (symmOUDensity N t μ₀) z‖ ≤
      (N : ℝ) * ouMatrixUpperBound N B₀ t * ((N : ℝ) / (1 - Real.exp (-t))) * (1 + Z) := by
  have hst : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  set st := 1 - Real.exp (-t)
  set M := ouMatrixUpperBound N B₀ t
  have hZ_nn : 0 ≤ Z := le_trans (by have := symFrobSq_nonneg z; positivity) hZ
  have hsq : frobSqGrad (symmOUDensity N t μ₀) z ≤
      (M * ((N : ℝ) / st) * (1 + Z)) ^ 2 := by
    calc frobSqGrad (symmOUDensity N t μ₀) z
        ≤ M ^ 2 * ((N : ℝ) ^ 2 / st ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq z)) :=
          frobSqGrad_symmOUDensity_le_sq hN ht μ₀ hbd z
      _ ≤ M ^ 2 * ((N : ℝ) ^ 2 / st ^ 2 * Z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ (by positivity)) (sq_nonneg M)
      _ ≤ M ^ 2 * ((N : ℝ) ^ 2 / st ^ 2 * (1 + Z) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
            (sq_nonneg M)
      _ = (M * ((N : ℝ) / st) * (1 + Z)) ^ 2 := by field_simp [hst.ne']
  have hsqrt : Real.sqrt (frobSqGrad (symmOUDensity N t μ₀) z) ≤
      M * ((N : ℝ) / st) * (1 + Z) := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by have := (ouMatrixUpperBound_pos ht N B₀).le; positivity)] at h
  calc ‖fderiv ℝ (symmOUDensity N t μ₀) z‖
      ≤ (N : ℝ) * Real.sqrt (frobSqGrad (symmOUDensity N t μ₀) z) := by
        simpa only [frobSqLin_fderiv] using
          opNorm_le_frobSqLin (fderiv ℝ (symmOUDensity N t μ₀) z)
    _ ≤ (N : ℝ) * (M * ((N : ℝ) / st) * (1 + Z)) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (N : ℝ) * M * ((N : ℝ) / st) * (1 + Z) := by ring

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x : X ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x : X ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]; exact h1.add h2

private lemma continuous_frobSqGrad_symmOUDensity {N : ℕ} (hN : 1 ≤ N)
    {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    Continuous (frobSqGrad (symmOUDensity N t μ₀)) := by
  have hc1 := contDiff_symmOUDensity hN ht μ₀ hbd
  have heq : frobSqGrad (symmOUDensity N t μ₀) = fun c ↦
      (∑ i : Fin N, (fderiv ℝ (symmOUDensity N t μ₀) c (Pi.single i 1, 0)) ^ 2) +
        (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          (fderiv ℝ (symmOUDensity N t μ₀) c (0, Pi.single p 1)) ^ 2 :=
    funext fun c ↦ frobSqGrad_eq_sum _ c
  rw [heq]
  have hfd := hc1.continuous_fderiv (by norm_num)
  refine (continuous_finset_sum_real _ fun i _ ↦ (hfd.clm_apply continuous_const).pow 2).add
    (continuous_const.mul (continuous_finset_sum_real _ fun p _ ↦
      (hfd.clm_apply continuous_const).pow 2))

/-- Matrix Mehler semigroup identity for the symmetrized density `symmOUDensity`. -/
theorem integral_symmOUDensity_mehler {N : ℕ} (hN : 1 ≤ N) {t s B₀ : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ∫ y, symmOUDensity N t μ₀
        (Real.exp (-s / 2) • c + Real.sqrt (1 - Real.exp (-s)) • y) ∂(goeCoordMeasure N) =
      symmOUDensity N (t + s) μ₀ c := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  set a := Real.exp (-s / 2)
  set b := Real.sqrt (1 - Real.exp (-s))
  have hint : Integrable
      (fun p : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦
        ouMatrixDensity N t μ₀ (adSymCLM p.2 (a • c + b • p.1)))
      ((goeCoordMeasure N).prod haar) := by
    have hmap_cont : Continuous (fun p :
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦ (p.2, a • c + b • p.1)) := by
      fun_prop
    have hc : Continuous (fun p :
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦
        ouMatrixDensity N t μ₀ (adSymCLM p.2 (a • c + b • p.1))) :=
      (contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.comp
        ((continuous_adSymCLM_uncurry N).comp hmap_cont)
    refine (integrable_const (ouMatrixUpperBound N B₀ t)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (ouMatrixDensity_nonneg _ _ _ _)]
    exact ouMatrixDensity_le hN ht μ₀ hbd _
  calc ∫ y, symmOUDensity N t μ₀ (a • c + b • y) ∂(goeCoordMeasure N)
      = ∫ y, (∫ U, ouMatrixDensity N t μ₀ (adSymCLM U (a • c + b • y)) ∂haar)
          ∂(goeCoordMeasure N) :=
        integral_congr_ae (ae_of_all _ fun y ↦ symmOUDensity_def _ _ _ _)
    _ = ∫ U, (∫ y, ouMatrixDensity N t μ₀ (adSymCLM U (a • c + b • y))
          ∂(goeCoordMeasure N)) ∂haar := by
        rw [← integral_prod _ hint, integral_prod_symm _ hint]
    _ = ∫ U, (∫ y, ouMatrixDensity N t μ₀ (a • adSymCLM U c + b • y)
          ∂(goeCoordMeasure N)) ∂haar := by
        refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
        have hlin : ∀ y, adSymCLM U (a • c + b • y) =
            a • adSymCLM U c + b • adSymCLM U y :=
          fun y ↦ by rw [map_add, map_smul, map_smul]
        simp_rw [hlin]
        have hmp := measurePreserving_adSymCLM_goe hN U
        let g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ :=
          fun y ↦ ouMatrixDensity N t μ₀ (a • adSymCLM U c + b • y)
        have hg_cont : Continuous g :=
          (contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.comp (by fun_prop)
        have hmeas : AEStronglyMeasurable g
            (Measure.map (adSymCLM U) (goeCoordMeasure N)) := by
          rw [hmp.map_eq]; exact hg_cont.aestronglyMeasurable
        calc ∫ y, g (adSymCLM U y) ∂(goeCoordMeasure N)
            = ∫ y, g y ∂(Measure.map (adSymCLM U) (goeCoordMeasure N)) :=
              (integral_map (adSymCLM U).continuous.measurable.aemeasurable hmeas).symm
          _ = ∫ y, g y ∂(goeCoordMeasure N) := by rw [hmp.map_eq]
    _ = ∫ U, ouMatrixDensity N (t + s) μ₀ (adSymCLM U c) ∂haar := by
        refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
        exact integral_ouMatrixDensity_mehler hN ht hs μ₀ hbd (adSymCLM U c)
    _ = symmOUDensity N (t + s) μ₀ c := (symmOUDensity_def _ _ _ _).symm

/-! ## Section 2: Gaussian Rotation Invariance of `goeCoordMeasure N` -/

private lemma measurePreserving_gaussian_rot {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (v : ℝ≥0) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) (gaussianReal 0 v) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) := by fun_prop
  refine ⟨hm, ?_⟩
  let f1 : ℝ → ℝ := fun x ↦ a * x
  let f2 : ℝ → ℝ := fun y ↦ b * y
  have hcomp : (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ (Prod.map f1 f2) := rfl
  have hm1 : Measurable f1 := by fun_prop
  have hm2 : Measurable f2 := by fun_prop
  have hmap_prod : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (Prod.map f1 f2) =
      ((gaussianReal 0 v).map f1).prod ((gaussianReal 0 v).map f2) :=
    (Measure.map_prod_map (gaussianReal 0 v) (gaussianReal 0 v) hm1 hm2).symm
  calc ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2)
      = (((gaussianReal 0 v).prod (gaussianReal 0 v)).map (Prod.map f1 f2)).map
          (fun q : ℝ × ℝ ↦ q.1 + q.2) := by
          rw [hcomp, ← Measure.map_map (by fun_prop) (hm1.prodMap hm2)]
    _ = (((gaussianReal 0 v).map f1).prod ((gaussianReal 0 v).map f2)).map
          (fun q : ℝ × ℝ ↦ q.1 + q.2) := by rw [hmap_prod]
    _ = ((gaussianReal 0 v).map f1) ∗ ((gaussianReal 0 v).map f2) := rfl
    _ = (gaussianReal 0 (⟨a ^ 2, sq_nonneg a⟩ * v)) ∗
          (gaussianReal 0 (⟨b ^ 2, sq_nonneg b⟩ * v)) := by
        have h1 : (gaussianReal 0 v).map f1 =
            gaussianReal (a * 0) (⟨a ^ 2, sq_nonneg a⟩ * v) := gaussianReal_map_const_mul a
        have h2 : (gaussianReal 0 v).map f2 =
            gaussianReal (b * 0) (⟨b ^ 2, sq_nonneg b⟩ * v) := gaussianReal_map_const_mul b
        rw [h1, h2, mul_zero, mul_zero]
    _ = gaussianReal (0 + 0) (⟨a ^ 2, sq_nonneg a⟩ * v + ⟨b ^ 2, sq_nonneg b⟩ * v) :=
        gaussianReal_conv_gaussianReal
    _ = gaussianReal 0 v := by
        congr 1
        · ring
        · ext
          change a ^ 2 * (v : ℝ) + b ^ 2 * (v : ℝ) = (v : ℝ)
          calc a ^ 2 * (v : ℝ) + b ^ 2 * (v : ℝ) = (a ^ 2 + b ^ 2) * (v : ℝ) := by ring
            _ = (v : ℝ) := by rw [hab, one_mul]

private lemma measurePreserving_pi_gaussian_rot {ι : Type*} [Fintype ι]
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (v : ℝ≥0) :
    MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) ↦ a • p.1 + b • p.2)
      ((Measure.pi fun _ : ι ↦ gaussianReal 0 v).prod
        (Measure.pi fun _ : ι ↦ gaussianReal 0 v))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 v) := by
  let γ : Measure ℝ := gaussianReal 0 v
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  let rot : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) := fun p ↦ a • p.1 + b • p.2
  have hm : Measurable rot := by
    rw [measurable_pi_iff]
    intro i
    change Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ a * p.1 i + b * p.2 i)
    exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hS : MeasurableSet (rot ⁻¹' Set.univ.pi s) := hm (MeasurableSet.univ_pi hs)
  have h1d := measurePreserving_gaussian_rot hab v
  have hne1 : (μ.prod μ) (rot ⁻¹' Set.univ.pi s) ≠ ⊤ := measure_ne_top _ _
  have hne2 : (∏ i : ι, γ (s i)) ≠ ⊤ :=
    ENNReal.prod_ne_top (fun i _ ↦ measure_ne_top γ (s i))
  rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, Measure.prod_apply hS]
  have hsec : ∀ x : ι → ℝ,
      μ (Prod.mk x ⁻¹' (rot ⁻¹' Set.univ.pi s)) =
        ∏ i : ι, γ {r : ℝ | a * x i + b * r ∈ s i} := fun x ↦ by
    have hset : Prod.mk x ⁻¹' (rot ⁻¹' Set.univ.pi s) =
        Set.univ.pi (fun i ↦ {r : ℝ | a * x i + b * r ∈ s i}) := by
      ext y; simp [rot, Set.mem_pi]
    rw [hset, Measure.pi_pi]
  simp_rw [hsec]
  have htoR_i : ∀ (i : ι) (u : ℝ),
      γ {r : ℝ | a * u + b * r ∈ s i} =
        ENNReal.ofReal (γ.real {r : ℝ | a * u + b * r ∈ s i}) :=
    fun i u ↦ (ENNReal.ofReal_toReal (measure_ne_top γ _)).symm
  have hm_sec : ∀ i : ι,
      Measurable (fun u : ℝ ↦ γ {r : ℝ | a * u + b * r ∈ s i}) := fun i ↦ by
    have hms : MeasurableSet ((fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) ⁻¹' s i) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) (hs i)
    exact measurable_measure_prodMk_left hms
  have hint_prod : Integrable (fun x : ι → ℝ ↦
      ∏ i : ι, γ.real {r : ℝ | a * x i + b * r ∈ s i}) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · refine (Finset.measurable_prod Finset.univ fun i _ ↦
        ENNReal.measurable_toReal.comp
          ((hm_sec i).comp (measurable_pi_apply i))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)]
      classical
      suffices ∀ t : Finset ι,
          ∏ i ∈ t, γ.real {r : ℝ | a * x i + b * r ∈ s i} ≤ 1 from this _
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih =>
        rw [Finset.prod_insert hi]
        exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
          ((measureReal_mono (Set.subset_univ _)).trans (by simp [γ, Measure.real]))).trans ih
  have hlin_eq : (∫⁻ x, (∏ i : ι, γ {r : ℝ | a * x i + b * r ∈ s i}) ∂μ) =
      ENNReal.ofReal (∫ x, (∏ i : ι, γ.real {r : ℝ | a * x i + b * r ∈ s i}) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_prod
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
    exact Finset.prod_congr rfl fun i _ ↦ htoR_i i (x i)
  rw [hlin_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg),
    integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ γ)
      (fun i u ↦ γ.real {r : ℝ | a * u + b * r ∈ s i}),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hms : MeasurableSet ((fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) ⁻¹' s i) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) (hs i)
  have hint_i : Integrable (fun u : ℝ ↦ γ.real {r : ℝ | a * u + b * r ∈ s i}) γ := by
    refine (integrable_const (1 : ℝ)).mono'
      (ENNReal.measurable_toReal.comp (hm_sec i)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [γ, Measure.real])
  have hEq : (γ.prod γ) ((fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) ⁻¹' s i) = γ (s i) := by
    rw [← Measure.map_apply h1d.measurable (hs i), h1d.map_eq]
  rw [← hEq, Measure.prod_apply hms]
  have hlin_i :
      (∫⁻ u, γ (Prod.mk u ⁻¹'
        ((fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) ⁻¹' s i)) ∂γ) =
      ENNReal.ofReal (∫ u, γ.real {r : ℝ | a * u + b * r ∈ s i} ∂γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_i (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    exact lintegral_congr fun u ↦ htoR_i i u
  rw [hlin_i, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- Gaussian rotation invariance of `goeCoordMeasure N`:
`(c, y) ↦ e^{-s/2} • c + √(1 - e^{-s}) • y` preserves the GOE product measure. -/
theorem measurePreserving_ouStep_goe (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    MeasurePreserving
      (fun p : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦
        Real.exp (-s / 2) • p.1 + Real.sqrt (1 - Real.exp (-s)) • p.2)
      ((goeCoordMeasure N).prod (goeCoordMeasure N)) (goeCoordMeasure N) := by
  set a := Real.exp (-s / 2)
  set b := Real.sqrt (1 - Real.exp (-s))
  have hsub : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    rw [Real.sq_sqrt hsub, sq, ← Real.exp_add]
    have : -s / 2 + -s / 2 = -s := by ring
    rw [this]; ring
  let μd := goeDiagMeasure N
  let μo := goeOffDiagMeasure N
  have hd : MeasurePreserving (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ a • p.1 + b • p.2)
      (μd.prod μd) μd := by
    rw [show μd = Measure.pi (fun _ : Fin N ↦
        gaussianReal 0 (Real.toNNReal (2 / (N : ℝ)))) from goeDiagMeasure_def N]
    exact measurePreserving_pi_gaussian_rot hab _
  have ho : MeasurePreserving
      (fun p : ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ×
          ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦ a • p.1 + b • p.2)
      (μo.prod μo) μo := by
    rw [show μo = Measure.pi (fun _ : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
        gaussianReal 0 (Real.toNNReal (1 / (N : ℝ)))) from goeOffDiagMeasure_def N]
    exact measurePreserving_pi_gaussian_rot hab _
  have hsw : MeasurePreserving
      (fun p : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦
        ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μd.prod μo).prod (μd.prod μo)) ((μd.prod μd).prod (μo.prod μo)) := by
    have e1 := measurePreserving_prodAssoc μd μo (μd.prod μo)
    have e2 := (MeasurePreserving.id μd).prod
      ((measurePreserving_prodAssoc μo μd μo).symm)
    have e3 := (MeasurePreserving.id μd).prod
      ((Measure.measurePreserving_swap (μ := μo) (ν := μd)).prod (MeasurePreserving.id μo))
    have e4 := (MeasurePreserving.id μd).prod (measurePreserving_prodAssoc μd μo μo)
    have e5 := (measurePreserving_prodAssoc μd μd (μo.prod μo)).symm
    exact e5.comp (e4.comp (e3.comp (e2.comp e1)))
  have hcomp := (hd.prod ho).comp hsw
  rw [goeCoordMeasure_eq_prod]
  exact hcomp

/-! ## Section 3: Matrix Fisher Information and Exponential Contraction -/

/-- Matrix Fisher information `I_mat(f) := ∫ frobSqGrad f / f dγ_GOE`. -/
def matrixFisherInfo (N : ℕ)
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ) : ℝ :=
  ∫ c, frobSqGrad f c / f c ∂(goeCoordMeasure N)

/-- Definitional expansion of `ProbabilityTheory.matrixFisherInfo`. -/
theorem matrixFisherInfo_def (N : ℕ)
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ) :
    matrixFisherInfo N f = ∫ c, frobSqGrad f c / f c ∂(goeCoordMeasure N) := (rfl)

@[simp]
theorem matrixFisherInfo_const (N : ℕ) (a : ℝ) :
    matrixFisherInfo N (fun _ ↦ a) = 0 := by
  simp [matrixFisherInfo_def]

theorem matrixFisherInfo_nonneg (N : ℕ)
    {f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    (hf : ∀ c, 0 ≤ f c) : 0 ≤ matrixFisherInfo N f := by
  rw [matrixFisherInfo_def]
  exact integral_nonneg fun c ↦ div_nonneg (frobSqGrad_nonneg f c) (hf c)

/-- Integrability of `frobSqGrad (symmOUDensity N t μ₀) / symmOUDensity N t μ₀` under
`goeCoordMeasure N`. -/
theorem integrable_frobSqGrad_div_symmOUDensity {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    Integrable (fun c ↦ frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c)
      (goeCoordMeasure N) := by
  have hc1 := contDiff_symmOUDensity hN ht μ₀ hbd
  have hcont : Continuous
      (fun c ↦ frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c) :=
    (continuous_frobSqGrad_symmOUDensity hN ht μ₀ hbd).div hc1.continuous
      fun c ↦ (symmOUDensity_pos hN ht μ₀ hbd c).ne'
  set M := ouMatrixUpperBound N B₀ t
  set C := M * ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2)
  have hdom : Integrable (fun c ↦ C * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)) (goeCoordMeasure N) :=
    ((integrable_const ((N : ℝ) * B₀ ^ 2)).add (integrable_symFrobSq_goe N)).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (frobSqGrad_nonneg _ c) (symmOUDensity_nonneg _ _ _ c))]
  refine (frobSqGrad_symmOUDensity_div_le hN ht μ₀ hbd c).trans ?_
  calc symmOUDensity N t μ₀ c *
        ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c))
      ≤ M * ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)) :=
        mul_le_mul_of_nonneg_right (symmOUDensity_le hN ht μ₀ hbd c)
          (by have := symFrobSq_nonneg c; positivity)
    _ = C * ((N : ℝ) * B₀ ^ 2 + symFrobSq c) := by dsimp only [C]; ring

/-- Differentiation under the Gaussian Mehler integral:
`fderiv p̃_{t+s} c = ∫ y, e^{-s/2} • fderiv p̃_t (e^{-s/2} c + √(1 - e^{-s}) y) dγ_GOE`. -/
theorem hasFDerivAt_symmOUDensity_mehler {N : ℕ} (hN : 1 ≤ N) {t s B₀ : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c₀ : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    HasFDerivAt (symmOUDensity N (t + s) μ₀)
      (∫ y, Real.exp (-s / 2) • fderiv ℝ (symmOUDensity N t μ₀)
          (Real.exp (-s / 2) • c₀ + Real.sqrt (1 - Real.exp (-s)) • y)
        ∂(goeCoordMeasure N)) c₀ := by
  have hp_c1 := contDiff_symmOUDensity hN ht μ₀ hbd
  set st := 1 - Real.exp (-t)
  set a := Real.exp (-s / 2)
  set b := Real.sqrt (1 - Real.exp (-s))
  set M := ouMatrixUpperBound N B₀ t
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_le : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hb2 : b ^ 2 ≤ 1 := by
    have hsub : 0 ≤ 1 - Real.exp (-s) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)]
    rw [show b ^ 2 = 1 - Real.exp (-s) from Real.sq_sqrt hsub]
    linarith [Real.exp_pos (-s)]
  have heq : symmOUDensity N (t + s) μ₀ = fun c ↦
      ∫ y, symmOUDensity N t μ₀ (a • c + b • y) ∂(goeCoordMeasure N) :=
    funext fun c ↦ (integral_symmOUDensity_mehler hN ht hs μ₀ hbd c).symm
  rw [heq]
  let F := fun c y ↦ symmOUDensity N t μ₀ (a • c + b • y)
  let F' := fun c y ↦ a • fderiv ℝ (symmOUDensity N t μ₀) (a • c + b • y)
  have hF_meas : ∀ᶠ c in 𝓝 c₀, AEStronglyMeasurable (F c) (goeCoordMeasure N) :=
    Eventually.of_forall fun c ↦
      (hp_c1.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F c₀) (goeCoordMeasure N) := by
    refine (integrable_const M).mono'
      (hp_c1.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (symmOUDensity_nonneg _ _ _ _)]
    exact symmOUDensity_le hN ht μ₀ hbd _
  have hF'_meas : AEStronglyMeasurable (F' c₀) (goeCoordMeasure N) :=
    ((continuous_const_smul a).comp ((hp_c1.continuous_fderiv (by norm_num)).comp
      (by fun_prop))).aestronglyMeasurable
  set R₀ := ((N : ℝ) * (‖c₀‖ + 1)) ^ 2
  set K := (N : ℝ) * M * ((N : ℝ) / st)
  let bound : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ :=
    fun y ↦ K * (1 + (N : ℝ) * B₀ ^ 2 + 2 * R₀ + 2 * symFrobSq y)
  have hbound_int : Integrable bound (goeCoordMeasure N) :=
    ((integrable_const (1 + (N : ℝ) * B₀ ^ 2 + 2 * R₀)).add
      ((integrable_symFrobSq_goe N).const_mul 2)).const_mul K
  have hdiff : ∀ y, ∀ c ∈ Metric.ball c₀ 1,
      HasFDerivAt (F · y) (F' c y) c := fun y c _ ↦ by
    have haff : HasFDerivAt (fun x ↦ a • x + b • y)
        (a • ContinuousLinearMap.id ℝ _) c := by
      simpa using ((hasFDerivAt_id c).const_smul a).add_const (b • y)
    have hcomp := ((hp_c1.differentiable (by norm_num) (a • c + b • y)).hasFDerivAt).comp c haff
    refine hcomp.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by simp [F']
  have hbound : ∀ y, ∀ c ∈ Metric.ball c₀ 1, ‖F' c y‖ ≤ bound y := by
    intro y c hc
    have hnorm_c : ‖c‖ ≤ ‖c₀‖ + 1 := by
      have : ‖c - c₀‖ < 1 := by simpa [dist_eq_norm] using hc
      linarith [norm_sub_norm_le c c₀]
    have hsf_c : symFrobSq c ≤ R₀ :=
      (symFrobSq_le_sq_norm c).trans
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm_c (by positivity)) 2)
    have hsf_sum : symFrobSq (a • c + b • y) ≤ 2 * R₀ + 2 * symFrobSq y :=
      (symFrobSq_smul_add_smul_le ha2 hb2 c y).trans (by linarith)
    calc ‖F' c y‖ = |a| * ‖fderiv ℝ (symmOUDensity N t μ₀) (a • c + b • y)‖ := by
            simp [F', norm_smul]
      _ ≤ 1 * ‖fderiv ℝ (symmOUDensity N t μ₀) (a • c + b • y)‖ := by
            rw [abs_of_pos ha_pos]
            exact mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)
      _ = ‖fderiv ℝ (symmOUDensity N t μ₀) (a • c + b • y)‖ := one_mul _
      _ ≤ K * (1 + ((N : ℝ) * B₀ ^ 2 + 2 * R₀ + 2 * symFrobSq y)) :=
            opNorm_fderiv_symmOUDensity_le hN ht μ₀ hbd _ (by linarith)
      _ = bound y := by dsimp only [bound]; ring
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds c₀ zero_lt_one) hF_meas hF_int hF'_meas
    (ae_of_all _ hbound) hbound_int (ae_of_all _ hdiff)

/-- Exponential contraction of matrix Fisher information along the symmetrized OU semigroup:
`I_mat(p̃_{t+s}) ≤ e^{-s} * I_mat(p̃_t)`. -/
theorem matrixFisherInfo_symmOUDensity_mehler_le {N : ℕ} (hN : 1 ≤ N) {t s B₀ : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    matrixFisherInfo N (symmOUDensity N (t + s) μ₀) ≤
      Real.exp (-s) * matrixFisherInfo N (symmOUDensity N t μ₀) := by
  have hp_c1 := contDiff_symmOUDensity hN ht μ₀ hbd
  set a := Real.exp (-s / 2)
  set b := Real.sqrt (1 - Real.exp (-s))
  set γ := goeCoordMeasure N
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_le : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hb2 : b ^ 2 ≤ 1 := by
    have hsub : 0 ≤ 1 - Real.exp (-s) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)]
    rw [show b ^ 2 = 1 - Real.exp (-s) from Real.sq_sqrt hsub]
    linarith [Real.exp_pos (-s)]
  have ha_sq : a ^ 2 = Real.exp (-s) := by
    dsimp only [a]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hts : 0 < t + s := by linarith
  set M := ouMatrixUpperBound N B₀ t
  have hmp := measurePreserving_ouStep_goe N hs.le
  let g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ :=
    fun z ↦ frobSqGrad (symmOUDensity N t μ₀) z / symmOUDensity N t μ₀ z
  have hg_int : Integrable g γ := integrable_frobSqGrad_div_symmOUDensity hN ht μ₀ hbd
  have hprod_int : Integrable (fun p : _ × _ ↦ g (a • p.1 + b • p.2)) (γ.prod γ) :=
    hmp.integrable_comp_of_integrable hg_int
  have hpw : ∀ c,
      frobSqGrad (symmOUDensity N (t + s) μ₀) c / symmOUDensity N (t + s) μ₀ c ≤
        Real.exp (-s) * ∫ y, g (a • c + b • y) ∂γ := fun c ↦ by
    let αf := fun y ↦ symmOUDensity N t μ₀ (a • c + b • y)
    let Lf := fun y ↦ a • fderiv ℝ (symmOUDensity N t μ₀) (a • c + b • y)
    have hα_pos : ∀ y, 0 < αf y := fun y ↦ symmOUDensity_pos hN ht μ₀ hbd _
    have hα_int : Integrable αf γ := by
      refine (integrable_const M).mono'
        (hp_c1.continuous.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (symmOUDensity_nonneg _ _ _ _)]
      exact symmOUDensity_le hN ht μ₀ hbd _
    have hL_int : Integrable Lf γ := by
      set K := (N : ℝ) * M * ((N : ℝ) / (1 - Real.exp (-t)))
      have hdom : Integrable (fun y ↦
          K * (1 + (N : ℝ) * B₀ ^ 2 + 2 * symFrobSq c + 2 * symFrobSq y)) γ :=
        ((integrable_const _).add ((integrable_symFrobSq_goe N).const_mul 2)).const_mul K
      refine hdom.mono'
        ((continuous_const_smul a).comp ((hp_c1.continuous_fderiv (by norm_num)).comp
          (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      have hsf_sum := symFrobSq_smul_add_smul_le ha2 hb2 c y
      calc ‖Lf y‖ = |a| * ‖fderiv ℝ (symmOUDensity N t μ₀) (a • c + b • y)‖ := by
              simp [Lf, norm_smul]
        _ ≤ 1 * ‖fderiv ℝ (symmOUDensity N t μ₀) (a • c + b • y)‖ := by
              rw [abs_of_pos ha_pos]
              exact mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)
        _ = ‖fderiv ℝ (symmOUDensity N t μ₀) (a • c + b • y)‖ := one_mul _
        _ ≤ K * (1 + ((N : ℝ) * B₀ ^ 2 + 2 * symFrobSq c + 2 * symFrobSq y)) :=
              opNorm_fderiv_symmOUDensity_le hN ht μ₀ hbd _ (by linarith)
        _ = K * (1 + (N : ℝ) * B₀ ^ 2 + 2 * symFrobSq c + 2 * symFrobSq y) := by ring
    have hfrac_eq : (fun y ↦ frobSqLin (Lf y) / αf y) =
        fun y ↦ Real.exp (-s) * g (a • c + b • y) := by
      funext y
      dsimp only [Lf, αf, g]
      rw [frobSqLin_smul, frobSqLin_fderiv, ha_sq, mul_div_assoc]
    have hfrac_int : Integrable (fun y ↦ frobSqLin (Lf y) / αf y) γ := by
      rw [hfrac_eq]
      have hdom_g : Integrable (fun y ↦
          M * ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2) *
            ((N : ℝ) * B₀ ^ 2 + 2 * symFrobSq c + 2 * symFrobSq y)) γ :=
        ((integrable_const _).add ((integrable_symFrobSq_goe N).const_mul 2)).const_mul _
      have hg_cont : Continuous (fun y ↦ g (a • c + b • y)) :=
        ((continuous_frobSqGrad_symmOUDensity hN ht μ₀ hbd).div hp_c1.continuous
          fun z ↦ (symmOUDensity_pos hN ht μ₀ hbd z).ne').comp (by fun_prop)
      refine (hdom_g.const_mul (Real.exp (-s))).mono'
        (continuous_const.mul hg_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (div_nonneg (frobSqGrad_nonneg _ _) (symmOUDensity_nonneg _ _ _ _)))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hsf_sum := symFrobSq_smul_add_smul_le ha2 hb2 c y
      refine (frobSqGrad_symmOUDensity_div_le hN ht μ₀ hbd (a • c + b • y)).trans ?_
      calc symmOUDensity N t μ₀ (a • c + b • y) *
            ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 *
              ((N : ℝ) * B₀ ^ 2 + symFrobSq (a • c + b • y)))
          ≤ M * ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 *
              ((N : ℝ) * B₀ ^ 2 + 2 * symFrobSq c + 2 * symFrobSq y)) :=
            mul_le_mul (symmOUDensity_le hN ht μ₀ hbd _)
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (by have := symFrobSq_nonneg (a • c + b • y); positivity)
              (ouMatrixUpperBound_pos ht N B₀).le
        _ = _ := by ring
    have hcs := frobSqLin_integral_div_le hα_pos hα_int hL_int hfrac_int
    rw [← (hasFDerivAt_symmOUDensity_mehler hN ht hs μ₀ hbd c).fderiv,
      frobSqLin_fderiv] at hcs
    have hα_eq : ∫ y, αf y ∂γ = symmOUDensity N (t + s) μ₀ c :=
      integral_symmOUDensity_mehler hN ht hs μ₀ hbd c
    rw [hα_eq, hfrac_eq, integral_const_mul] at hcs
    exact hcs
  rw [matrixFisherInfo_def, matrixFisherInfo_def]
  calc ∫ c, frobSqGrad (symmOUDensity N (t + s) μ₀) c / symmOUDensity N (t + s) μ₀ c ∂γ
      ≤ ∫ c, Real.exp (-s) * (∫ y, g (a • c + b • y) ∂γ) ∂γ :=
        integral_mono (integrable_frobSqGrad_div_symmOUDensity hN hts μ₀ hbd)
          (hprod_int.integral_prod_left.const_mul _) hpw
    _ = Real.exp (-s) * ∫ c, (∫ y, g (a • c + b • y) ∂γ) ∂γ := integral_const_mul _ _
    _ = Real.exp (-s) * ∫ p, g (a • p.1 + b • p.2) ∂(γ.prod γ) := by
        rw [integral_prod _ hprod_int]
    _ = Real.exp (-s) * ∫ z, g z ∂γ := by
        congr 1
        have hmeas : AEStronglyMeasurable g
            (Measure.map (fun p : _ × _ ↦ a • p.1 + b • p.2) (γ.prod γ)) := by
          rw [hmp.map_eq]; exact hg_int.aestronglyMeasurable
        calc ∫ p, g (a • p.1 + b • p.2) ∂(γ.prod γ)
            = ∫ z, g z ∂(Measure.map (fun p : _ × _ ↦ a • p.1 + b • p.2) (γ.prod γ)) :=
              (integral_map hmp.measurable.aemeasurable hmeas).symm
          _ = ∫ z, g z ∂γ := by rw [hmp.map_eq]

/-- Monotonicity (antitonicity) of `matrixFisherInfo` along the symmetrized OU flow. -/
theorem matrixFisherInfo_symmOUDensity_antitone {N : ℕ} (hN : 1 ≤ N) {t₁ t₂ B₀ : ℝ}
    (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    matrixFisherInfo N (symmOUDensity N t₂ μ₀) ≤
      matrixFisherInfo N (symmOUDensity N t₁ μ₀) := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hs : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have h := matrixFisherInfo_symmOUDensity_mehler_le hN ht₁ hs μ₀ hbd
    rw [show t₁ + (t₂ - t₁) = t₂ by ring] at h
    have hexp : Real.exp (-(t₂ - t₁)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact h.trans (mul_le_of_le_one_left
      (matrixFisherInfo_nonneg N fun c ↦ symmOUDensity_nonneg _ _ _ c) hexp)

end ProbabilityTheory
