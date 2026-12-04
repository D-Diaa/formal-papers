/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.FrobeniusGradient

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Growth Bounds and Gaussian Integration by Parts for the Matrix OU Density

This module establishes `O(N)`-invariant polynomial growth bounds on the Frobenius gradient and
time derivative of `ouMatrixDensity`, and proves exact Gaussian integration by parts on the real
symmetric matrix coordinate space `SymCoord N` under `goeCoordMeasure N`.

## Main results
- `frobSqGrad_ouMatrixDensity_le`:
  `frobSqGrad p_t c ≤ (p_t c)^2 * C(N, t) * (N * B₀^2 + ‖c‖_F^2)`.
- `abs_ouMatrixDensityDerivT_le`: `|∂_t p_t(c)| ≤ p_t(c) * (C₁ + C₂ * ‖c‖_F^2)`.
- `integral_mul_ouMatrixDensityDerivT_eq`: exact Gaussian IBP identity
  `∫ u * ∂_t p_t dγ_GOE = -(1 / N) * ∫ frobGradInner u p_t dγ_GOE`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ## Section 1: Private 1D Continuity, Growth, and Gaussian Integrability Helpers -/

private theorem integrable_gauss_poly {v : ℝ} (hv : 0 < v) (A0 A1 A2 A3 A4 : ℝ) :
    Integrable (fun x : ℝ ↦ A0 + A1 * |x| + A2 * x ^ 2 + A3 * |x| ^ 3 + A4 * x ^ 4)
      (gaussianReal 0 (Real.toNNReal v)) := by
  have hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ k)
      (gaussianReal 0 (Real.toNNReal v)) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp
    · have hmem := memLp_id_gaussianReal (μ := 0) (v := Real.toNNReal v) (k : ℝ≥0)
      have hne0 : (((k : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by positivity
      refine (hmem.integrable_norm_rpow hne0 ENNReal.coe_ne_top).mono'
        (by fun_prop : Continuous fun x : ℝ ↦ |x| ^ k).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have htr : (((k : ℝ≥0) : ℝ≥0∞)).toReal = (k : ℝ) := by
        rw [ENNReal.coe_toReal, NNReal.coe_natCast]
      rw [htr, Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) k), id_eq, Real.norm_eq_abs,
        Real.rpow_natCast]
  have hx1 : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 (Real.toNNReal v)) := by
    simpa using hpow 1
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 (Real.toNNReal v)) := by
    have heq : (fun x : ℝ ↦ |x| ^ 2) = fun x ↦ x ^ 2 := funext fun x ↦ sq_abs x
    rw [← heq]; exact hpow 2
  have hx4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 (Real.toNNReal v)) := by
    have heq : (fun x : ℝ ↦ |x| ^ 4) = fun x ↦ x ^ 4 := funext fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [← heq]; exact hpow 4
  have _ := hv
  exact ((((integrable_const A0).add (hx1.const_mul A1)).add (hx2.const_mul A2)).add
    ((hpow 3).const_mul A3)).add (hx4.const_mul A4)

private theorem continuous_ouDensity1DDeriv {v t B : ℝ} (hv : 0 < v) (ht : 0 < t)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hbd : ∀ᵐ z ∂ν, |z| ≤ B) :
    Continuous (ouDensity1DDerivX v t ν) ∧ Continuous (ouDensity1DDerivXX v t ν) := by
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  set s := 1 - Real.exp (-t)
  refine ⟨(Differentiable.continuous fun x ↦
      (hasDerivAt_ouDensity1DDerivX_x hv ht hbd x).differentiableAt), ?_⟩
  have heq : ouDensity1DDerivXX v t ν = fun x ↦ ∫ z, ouKernel1DDerivXX v t x z ∂ν :=
    funext fun x ↦ ouDensity1DDerivXX_def v t ν x
  rw [heq, continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated (F := fun x z ↦ ouKernel1DDerivXX v t x z)
    (bound := fun _ ↦ (Real.sqrt s)⁻¹ * Real.exp (B ^ 2 / (2 * v)) *
      (((B + (|x₀| + 1)) / (v * s)) ^ 2 + 1 / (v * s))) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun x ↦
      (by simp_rw [ouKernel1DDerivXX_def, ouKernel1D_def]; fun_prop :
        Continuous fun z ↦ ouKernel1DDerivXX v t x z).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [hbd] with z hz
    rw [Real.norm_eq_abs]
    have hx_le : |x| ≤ |x₀| + 1 := by
      have : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    have hB_nn : 0 ≤ B := (abs_nonneg z).trans hz
    refine (abs_ouKernel1DDerivXX_le hv ht hz).trans ?_
    refine mul_le_mul (ouKernel1D_le_of_abs_le hv ht hz) ?_
      (by positivity) (by positivity)
    have hnum : (B + |x|) / (v * s) ≤ (B + (|x₀| + 1)) / (v * s) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    gcongr
  · exact ae_of_all _ fun z ↦
      (by simp_rw [ouKernel1DDerivXX_def, ouKernel1D_def]; fun_prop :
        Continuous fun x ↦ ouKernel1DDerivXX v t x z).continuousAt

private theorem abs_ou1d_gen_le {v t B : ℝ} (hv : 0 < v) (ht : 0 < t)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hbd : ∀ᵐ z ∂ν, |z| ≤ B) (x : ℝ) :
    |(v / 2) * ouDensity1DDerivXX v t ν x - (x / 2) * ouDensity1DDerivX v t ν x| ≤
      ouDensity1D v t ν x *
        ((1 / (2 * (1 - Real.exp (-t)) ^ 2) +
          2 * B ^ 2 / (v * (1 - Real.exp (-t)) ^ 2)) +
          2 / (v * (1 - Real.exp (-t)) ^ 2) * x ^ 2) := by
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hs1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  set s := 1 - Real.exp (-t)
  have hdx := abs_ouDensity1DDerivX_le hv ht hbd x
  have hdxx := abs_ouDensity1DDerivXX_le hv ht hbd x
  have h2sq : (B + |x|) ^ 2 ≤ 2 * (B ^ 2 + x ^ 2) := by
    have := sq_nonneg (B - |x|); nlinarith [sq_abs x]
  have hprod_x : |x| * (B + |x|) ≤ B ^ 2 + 2 * x ^ 2 := by
    have := sq_nonneg (B - |x|); nlinarith [sq_abs x]
  have hss : s ^ 2 ≤ s := by nlinarith
  have hinv_s : 1 / s ≤ 1 / s ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hs) hss
  have hinv_vs : 1 / (v * s) ≤ 1 / (v * s ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hss hv.le)
  have hab1 : |(v / 2) * ouDensity1DDerivXX v t ν x| =
      (v / 2) * |ouDensity1DDerivXX v t ν x| := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < v / 2 by positivity)]
  have hab2 : |(x / 2) * ouDensity1DDerivX v t ν x| =
      (|x| / 2) * |ouDensity1DDerivX v t ν x| := by
    rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two)]
  calc |(v / 2) * ouDensity1DDerivXX v t ν x - (x / 2) * ouDensity1DDerivX v t ν x|
      ≤ |(v / 2) * ouDensity1DDerivXX v t ν x| + |(x / 2) * ouDensity1DDerivX v t ν x| :=
        abs_sub _ _
    _ = (v / 2) * |ouDensity1DDerivXX v t ν x| + (|x| / 2) * |ouDensity1DDerivX v t ν x| := by
        rw [hab1, hab2]
    _ ≤ (v / 2) * (ouDensity1D v t ν x * (((B + |x|) / (v * s)) ^ 2 + 1 / (v * s))) +
          (|x| / 2) * (ouDensity1D v t ν x * ((B + |x|) / (v * s))) :=
        add_le_add (mul_le_mul_of_nonneg_left hdxx (by positivity))
          (mul_le_mul_of_nonneg_left hdx (by positivity))
    _ = ouDensity1D v t ν x *
          ((v / 2) * ((B + |x|) ^ 2 / (v * s) ^ 2) + (v / 2) * (1 / (v * s)) +
            (|x| * (B + |x|)) / (2 * (v * s))) := by
        rw [div_pow]; field_simp [hv.ne', hs.ne']
    _ ≤ ouDensity1D v t ν x *
          ((1 / (2 * s ^ 2) + 2 * B ^ 2 / (v * s ^ 2)) + 2 / (v * s ^ 2) * x ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (ouDensity1D_nonneg _ _ _ _)
        have h1 : (v / 2) * ((B + |x|) ^ 2 / (v * s) ^ 2) ≤ (B ^ 2 + x ^ 2) / (v * s ^ 2) := by
          calc (v / 2) * ((B + |x|) ^ 2 / (v * s) ^ 2)
              ≤ (v / 2) * ((2 * (B ^ 2 + x ^ 2)) / (v * s) ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2sq (sq_nonneg _))
                  (by positivity)
            _ = (B ^ 2 + x ^ 2) / (v * s ^ 2) := by field_simp [hv.ne', hs.ne']
        have h2 : (v / 2) * (1 / (v * s)) ≤ 1 / (2 * s ^ 2) := by
          have : (v / 2) * (1 / (v * s)) = (1 / 2) * (1 / s) := by field_simp [hv.ne', hs.ne']
          rw [this]
          calc (1 / 2) * (1 / s) ≤ (1 / 2) * (1 / s ^ 2) :=
                mul_le_mul_of_nonneg_left hinv_s (by positivity)
            _ = 1 / (2 * s ^ 2) := by field_simp [hs.ne']
        have h3 : (|x| * (B + |x|)) / (2 * (v * s)) ≤ (B ^ 2 + x ^ 2) / (v * s ^ 2) := by
          calc (|x| * (B + |x|)) / (2 * (v * s))
              ≤ (B ^ 2 + 2 * x ^ 2) / (2 * (v * s)) :=
                div_le_div_of_nonneg_right hprod_x (by positivity)
            _ = (1 / 2) * (B ^ 2 + 2 * x ^ 2) * (1 / (v * s)) := by field_simp [hv.ne', hs.ne']
            _ ≤ (1 / 2) * (B ^ 2 + 2 * x ^ 2) * (1 / (v * s ^ 2)) :=
                mul_le_mul_of_nonneg_left hinv_vs (by positivity)
            _ ≤ (B ^ 2 + x ^ 2) * (1 / (v * s ^ 2)) :=
                mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B, sq_nonneg x]) (by positivity)
            _ = (B ^ 2 + x ^ 2) / (v * s ^ 2) := by ring
        have h4 : (B ^ 2 + x ^ 2) / (v * s ^ 2) + (B ^ 2 + x ^ 2) / (v * s ^ 2) =
            2 * B ^ 2 / (v * s ^ 2) + 2 / (v * s ^ 2) * x ^ 2 := by ring
        linarith

private theorem continuous_update_coord {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    Continuous (fun r : ℝ ↦ Function.update x i r) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    have heq : (fun r : ℝ ↦ Function.update x j r j) = id :=
      funext fun r ↦ Function.update_self _ _ _
    rw [heq]; exact continuous_id
  · have heq : (fun r : ℝ ↦ Function.update x i r j) = fun _ ↦ x j :=
      funext fun r ↦ Function.update_of_ne hj _ _
    rw [heq]; exact continuous_const

private theorem integrable_one_add_symFrobSq_sq (N : ℕ) (A : ℝ) :
    Integrable (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      A * (1 + symFrobSq c) ^ 2) (goeCoordMeasure N) := by
  have heq : (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
      A * (1 + symFrobSq c) ^ 2) = fun c ↦
      A * (1 + 2 * symFrobSq c + (symFrobSq c) ^ 2) := funext fun c ↦ by ring
  rw [heq]
  exact (((integrable_const (1 : ℝ)).add ((integrable_symFrobSq_goe N).const_mul 2)).add
    (integrable_symFrobSq_pow_goe N 2)).const_mul A

/-! ## Section 2: `O(N)`-Invariant Gradient and Time-Derivative Growth Bounds -/

private lemma ou_pos_params {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    (0 : ℝ) < (N : ℝ) ∧ 0 < 1 - Real.exp (-t) ∧
      (0 : ℝ) < 2 / (N : ℝ) ∧ (0 : ℝ) < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  exact ⟨hNpos, by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)],
    by positivity, by positivity⟩

private def diagRest {N : ℕ} (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (i : Fin N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (∏ j ∈ Finset.univ.erase i,
      ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
    (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))

private lemma diagRest_nonneg {N : ℕ} (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (i : Fin N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    0 ≤ diagRest t μ₀ i c :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ouDensity1D_nonneg _ _ _ _)
    (Finset.prod_nonneg fun _ _ ↦ ouDensity1D_nonneg _ _ _ _)

private lemma diagRest_mul_self {N : ℕ} (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (i : Fin N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * diagRest t μ₀ i c =
      ouMatrixDensity N t μ₀ c := by
  rw [ouMatrixDensity_def, diagRest, ← mul_assoc]
  congr 1
  exact Finset.mul_prod_erase Finset.univ
    (fun j : Fin N ↦ ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j))
    (Finset.mem_univ i)

private def offRest {N : ℕ} (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (p : {ij : Fin N × Fin N // ij.1 < ij.2})
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
    (∏ q ∈ Finset.univ.erase p,
      ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q))

private lemma offRest_nonneg {N : ℕ} (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (p : {ij : Fin N × Fin N // ij.1 < ij.2})
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    0 ≤ offRest t μ₀ p c :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ouDensity1D_nonneg _ _ _ _)
    (Finset.prod_nonneg fun _ _ ↦ ouDensity1D_nonneg _ _ _ _)

private lemma offRest_mul_self {N : ℕ} (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (p : {ij : Fin N × Fin N // ij.1 < ij.2})
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * offRest t μ₀ p c =
      ouMatrixDensity N t μ₀ c := by
  rw [ouMatrixDensity_def, offRest]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
      ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q)) (Finset.mem_univ p)]
  ring

private lemma continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x : X ↦ ∏ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x : X ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [heq]; exact h1.mul h2

/-- Explicit `O(N)`-invariant upper bound on `frobSqGrad (ouMatrixDensity N t μ₀) c`. -/
theorem frobSqGrad_ouMatrixDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobSqGrad (ouMatrixDensity N t μ₀) c ≤
      (ouMatrixDensity N t μ₀ c) ^ 2 *
        ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)) := by
  obtain ⟨hNpos, hs, hv_d, hv_o⟩ := ou_pos_params hN ht
  set s := 1 - Real.exp (-t)
  set B := B₀ / Real.sqrt N
  have hBsq : B ^ 2 = B₀ ^ 2 / (N : ℝ) := by rw [div_pow, Real.sq_sqrt hNpos.le]
  have hB_nn : 0 ≤ B := by
    obtain ⟨z, hz⟩ := (hbd ⟨(⟨0, hN⟩, ⟨0, hN⟩), le_rfl⟩).exists
    exact (abs_nonneg z).trans hz
  have hdiag_term : ∀ i : Fin N,
      (fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) ^ 2 ≤
        (ouMatrixDensity N t μ₀ c) ^ 2 *
          ((N : ℝ) ^ 2 / (2 * s ^ 2) * (B ^ 2 + (c.1 i) ^ 2)) := fun i ↦ by
    rw [fderiv_ouMatrixDensity_diag hN ht μ₀ hbd c i, ouMatrixDensityDerivDiag_def]
    have hdx := abs_ouDensity1DDerivX_le hv_d ht (hbd ⟨(i, i), le_rfl⟩) (c.1 i)
    set rest := diagRest t μ₀ i c
    have hrest_nn : 0 ≤ rest := diagRest_nonneg t μ₀ i c
    have hp_eq : ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * rest =
        ouMatrixDensity N t μ₀ c := diagRest_mul_self t μ₀ i c
    have habs :
        |ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * rest| ≤
          ouMatrixDensity N t μ₀ c * ((B + |c.1 i|) / ((2 / (N : ℝ)) * s)) := by
      rw [abs_mul, abs_of_nonneg hrest_nn, ← hp_eq]
      calc |ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)| * rest
          ≤ (ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) *
              ((B + |c.1 i|) / ((2 / (N : ℝ)) * s))) * rest :=
            mul_le_mul_of_nonneg_right hdx hrest_nn
        _ = (ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * rest) *
              ((B + |c.1 i|) / ((2 / (N : ℝ)) * s)) := by ring
    have hsq_le :
        (ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * rest) ^ 2 ≤
          (ouMatrixDensity N t μ₀ c * ((B + |c.1 i|) / ((2 / (N : ℝ)) * s))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [show ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) *
        (∏ j ∈ Finset.univ.erase i,
          ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
        (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) =
        ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * rest from by
      dsimp only [rest, diagRest]; ring]
    calc (ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * rest) ^ 2
        ≤ (ouMatrixDensity N t μ₀ c) ^ 2 *
            (((B + |c.1 i|) / ((2 / (N : ℝ)) * s)) ^ 2) := by
          simpa [mul_pow] using hsq_le
      _ ≤ (ouMatrixDensity N t μ₀ c) ^ 2 *
            ((N : ℝ) ^ 2 / (2 * s ^ 2) * (B ^ 2 + (c.1 i) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h2ab : (B + |c.1 i|) ^ 2 ≤ 2 * (B ^ 2 + (c.1 i) ^ 2) := by
            have := sq_nonneg (B - |c.1 i|); nlinarith [sq_abs (c.1 i)]
          rw [div_pow]
          calc (B + |c.1 i|) ^ 2 / ((2 / (N : ℝ)) * s) ^ 2
              ≤ (2 * (B ^ 2 + (c.1 i) ^ 2)) / ((2 / (N : ℝ)) * s) ^ 2 :=
                div_le_div_of_nonneg_right h2ab (sq_nonneg _)
            _ = (N : ℝ) ^ 2 / (2 * s ^ 2) * (B ^ 2 + (c.1 i) ^ 2) := by
                field_simp [hNpos.ne', hs.ne']
  have hoff_term : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      (fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)) ^ 2 ≤
        (ouMatrixDensity N t μ₀ c) ^ 2 *
          (2 * (N : ℝ) ^ 2 / s ^ 2 * (B ^ 2 + (c.2 p) ^ 2)) := fun p ↦ by
    rw [fderiv_ouMatrixDensity_offDiag hN ht μ₀ hbd c p, ouMatrixDensityDerivOffDiag_def]
    have hdx := abs_ouDensity1DDerivX_le hv_o ht (hbd ⟨p.1, p.2.le⟩) (c.2 p)
    set rest := offRest t μ₀ p c
    have hrest_nn : 0 ≤ rest := offRest_nonneg t μ₀ p c
    have hp_eq : ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * rest =
        ouMatrixDensity N t μ₀ c := offRest_mul_self t μ₀ p c
    have habs :
        |ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * rest| ≤
          ouMatrixDensity N t μ₀ c * ((B + |c.2 p|) / ((1 / (N : ℝ)) * s)) := by
      rw [abs_mul, abs_of_nonneg hrest_nn, ← hp_eq]
      calc |ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)| * rest
          ≤ (ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) *
              ((B + |c.2 p|) / ((1 / (N : ℝ)) * s))) * rest :=
            mul_le_mul_of_nonneg_right hdx hrest_nn
        _ = (ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * rest) *
              ((B + |c.2 p|) / ((1 / (N : ℝ)) * s)) := by ring
    have hsq_le :
        (ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * rest) ^ 2 ≤
          (ouMatrixDensity N t μ₀ c * ((B + |c.2 p|) / ((1 / (N : ℝ)) * s))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [show (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) *
          ∏ q ∈ Finset.univ.erase p,
            ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q)) =
        ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * rest from by
      dsimp only [rest, offRest]; ring]
    calc (ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * rest) ^ 2
        ≤ (ouMatrixDensity N t μ₀ c) ^ 2 *
            (((B + |c.2 p|) / ((1 / (N : ℝ)) * s)) ^ 2) := by
          simpa [mul_pow] using hsq_le
      _ ≤ (ouMatrixDensity N t μ₀ c) ^ 2 *
            (2 * (N : ℝ) ^ 2 / s ^ 2 * (B ^ 2 + (c.2 p) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h2ab : (B + |c.2 p|) ^ 2 ≤ 2 * (B ^ 2 + (c.2 p) ^ 2) := by
            have := sq_nonneg (B - |c.2 p|); nlinarith [sq_abs (c.2 p)]
          rw [div_pow]
          calc (B + |c.2 p|) ^ 2 / ((1 / (N : ℝ)) * s) ^ 2
              ≤ (2 * (B ^ 2 + (c.2 p) ^ 2)) / ((1 / (N : ℝ)) * s) ^ 2 :=
                div_le_div_of_nonneg_right h2ab (sq_nonneg _)
            _ = 2 * (N : ℝ) ^ 2 / s ^ 2 * (B ^ 2 + (c.2 p) ^ 2) := by
                field_simp [hNpos.ne', hs.ne']
  rw [frobSqGrad_eq_sum]
  have hsd : (∑ i : Fin N, (fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) ^ 2) ≤
      (ouMatrixDensity N t μ₀ c) ^ 2 * ((N : ℝ) ^ 2 / (2 * s ^ 2) *
        ((N : ℝ) * B ^ 2 + ∑ i : Fin N, (c.1 i) ^ 2)) := by
    calc (∑ i : Fin N, (fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) ^ 2)
        ≤ ∑ i : Fin N, (ouMatrixDensity N t μ₀ c) ^ 2 *
            ((N : ℝ) ^ 2 / (2 * s ^ 2) * (B ^ 2 + (c.1 i) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hdiag_term i
      _ = (ouMatrixDensity N t μ₀ c) ^ 2 * ((N : ℝ) ^ 2 / (2 * s ^ 2) *
            ((N : ℝ) * B ^ 2 + ∑ i : Fin N, (c.1 i) ^ 2)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  have hso : (1 / 2 : ℝ) *
      (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        (fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)) ^ 2) ≤
      (ouMatrixDensity N t μ₀ c) ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 *
        ((Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) * B ^ 2 +
          ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2)) := by
    calc (1 / 2 : ℝ) *
          (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
            (fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)) ^ 2)
        ≤ (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
            (ouMatrixDensity N t μ₀ c) ^ 2 *
              (2 * (N : ℝ) ^ 2 / s ^ 2 * (B ^ 2 + (c.2 p) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hoff_term p) (by positivity)
      _ = (ouMatrixDensity N t μ₀ c) ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 *
            ((Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) * B ^ 2 +
              ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
  refine (add_le_add hsd hso).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [card_strictUpper_cast, hBsq, symFrobSq_def]
  have hsd_nn : 0 ≤ ∑ i : Fin N, (c.1 i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hso_nn : 0 ≤ ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep :
      (N : ℝ) ^ 2 / (2 * s ^ 2) *
          ((N : ℝ) * (B₀ ^ 2 / (N : ℝ)) + ∑ i : Fin N, (c.1 i) ^ 2) +
        (N : ℝ) ^ 2 / s ^ 2 *
          ((N : ℝ) * ((N : ℝ) - 1) / 2 * (B₀ ^ 2 / (N : ℝ)) +
            ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2) =
      (N : ℝ) ^ 2 / s ^ 2 *
        (((N : ℝ) / 2) * B₀ ^ 2 + (1 / 2 : ℝ) * (∑ i : Fin N, (c.1 i) ^ 2) +
          ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2) := by
    field_simp [hNpos.ne', hs.ne']; ring
  rw [hstep]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) * B₀ ^ 2 := by positivity
  nlinarith

/-- Explicit `O(N)`-invariant upper bound on `|ouMatrixDensityDerivT N t μ₀ c|`. -/
theorem abs_ouMatrixDensityDerivT_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    |ouMatrixDensityDerivT N t μ₀ c| ≤
      ouMatrixDensity N t μ₀ c *
        ((N : ℝ) * (N : ℝ) / (1 - Real.exp (-t)) ^ 2 * (1 + B₀ ^ 2) +
          (2 * (N : ℝ) / (1 - Real.exp (-t)) ^ 2) * symFrobSq c) := by
  obtain ⟨hNpos, hs, hv_d, hv_o⟩ := ou_pos_params hN ht
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set s := 1 - Real.exp (-t)
  set B := B₀ / Real.sqrt N
  have hBsq : B ^ 2 = B₀ ^ 2 / (N : ℝ) := by rw [div_pow, Real.sq_sqrt hNpos.le]
  rw [ouMatrixDensityDerivT_def]
  have hsum_d :
      |∑ i : Fin N,
        ((1 / (N : ℝ)) *
            ouDensity1DDerivXX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) -
          (c.1 i / 2) *
            ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (∏ j ∈ Finset.univ.erase i,
          ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
        (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))| ≤
      ouMatrixDensity N t μ₀ c *
        ((N : ℝ) / (2 * s ^ 2) +
          (N : ℝ) / s ^ 2 * ((N : ℝ) * B ^ 2 + ∑ i : Fin N, (c.1 i) ^ 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |_ * _ * _|
        ≤ ∑ i : Fin N, ouMatrixDensity N t μ₀ c *
            (1 / (2 * s ^ 2) + (N : ℝ) * (B ^ 2 + (c.1 i) ^ 2) / s ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          set rest := diagRest t μ₀ i c
          have hrest_nn : 0 ≤ rest := diagRest_nonneg t μ₀ i c
          have hp_eq : ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * rest =
              ouMatrixDensity N t μ₀ c := diagRest_mul_self t μ₀ i c
          set g_i := (1 / (N : ℝ)) *
              ouDensity1DDerivXX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) -
            (c.1 i / 2) *
              ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)
          have hbd_i : |g_i| ≤
              ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) *
                (1 / (2 * s ^ 2) + (N : ℝ) * (B ^ 2 + (c.1 i) ^ 2) / s ^ 2) := by
            have h := abs_ou1d_gen_le hv_d ht (hbd ⟨(i, i), le_rfl⟩) (c.1 i)
            have heq1 : (2 / (N : ℝ)) / 2 = 1 / (N : ℝ) := by ring
            have heq2 : (1 / (2 * s ^ 2) + 2 * B ^ 2 / ((2 / (N : ℝ)) * s ^ 2)) +
                2 / ((2 / (N : ℝ)) * s ^ 2) * (c.1 i) ^ 2 =
                1 / (2 * s ^ 2) + (N : ℝ) * (B ^ 2 + (c.1 i) ^ 2) / s ^ 2 := by
              field_simp [hNpos.ne', hs.ne']; ring
            rw [heq1, heq2] at h
            exact h
          have hterm_eq : g_i *
              (∏ j ∈ Finset.univ.erase i,
                ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
              (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
                ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) = g_i * rest := by
            dsimp only [rest, diagRest]; ring
          change |g_i * _ * _| ≤ _
          rw [hterm_eq, abs_mul, abs_of_nonneg hrest_nn, ← hp_eq]
          calc |g_i| * rest
              ≤ (ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) *
                  (1 / (2 * s ^ 2) + (N : ℝ) * (B ^ 2 + (c.1 i) ^ 2) / s ^ 2)) * rest :=
                mul_le_mul_of_nonneg_right hbd_i hrest_nn
            _ = (ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * rest) *
                  (1 / (2 * s ^ 2) + (N : ℝ) * (B ^ 2 + (c.1 i) ^ 2) / s ^ 2) := by ring
      _ = ouMatrixDensity N t μ₀ c *
            ((N : ℝ) / (2 * s ^ 2) +
              (N : ℝ) / s ^ 2 * ((N : ℝ) * B ^ 2 + ∑ i : Fin N, (c.1 i) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          congr 1
          have hrew : ∀ i : Fin N, (N : ℝ) * (B ^ 2 + (c.1 i) ^ 2) / s ^ 2 =
              ((N : ℝ) / s ^ 2) * (B ^ 2 + (c.1 i) ^ 2) := fun _ ↦ by ring
          simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsum_o :
      |∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (((1 / (2 * (N : ℝ))) *
            ouDensity1DDerivXX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) -
          (c.2 p / 2) *
            ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) *
        (∏ q ∈ Finset.univ.erase p,
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q)))| ≤
      ouMatrixDensity N t μ₀ c *
        ((Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) / (2 * s ^ 2) +
          2 * (N : ℝ) / s ^ 2 *
            ((Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) * B ^ 2 +
              ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, |_ * (_ * _)|
        ≤ ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, ouMatrixDensity N t μ₀ c *
            (1 / (2 * s ^ 2) + 2 * (N : ℝ) * (B ^ 2 + (c.2 p) ^ 2) / s ^ 2) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          set rest := offRest t μ₀ p c
          have hrest_nn : 0 ≤ rest := offRest_nonneg t μ₀ p c
          have hp_eq : ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * rest =
              ouMatrixDensity N t μ₀ c := offRest_mul_self t μ₀ p c
          set g_p := (1 / (2 * (N : ℝ))) *
              ouDensity1DDerivXX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) -
            (c.2 p / 2) *
              ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)
          have hbd_p : |g_p| ≤
              ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) *
                (1 / (2 * s ^ 2) + 2 * (N : ℝ) * (B ^ 2 + (c.2 p) ^ 2) / s ^ 2) := by
            have h := abs_ou1d_gen_le hv_o ht (hbd ⟨p.1, p.2.le⟩) (c.2 p)
            have heq1 : (1 / (N : ℝ)) / 2 = 1 / (2 * (N : ℝ)) := by ring
            have heq2 : (1 / (2 * s ^ 2) + 2 * B ^ 2 / ((1 / (N : ℝ)) * s ^ 2)) +
                2 / ((1 / (N : ℝ)) * s ^ 2) * (c.2 p) ^ 2 =
                1 / (2 * s ^ 2) + 2 * (N : ℝ) * (B ^ 2 + (c.2 p) ^ 2) / s ^ 2 := by
              field_simp [hNpos.ne', hs.ne']; ring
            rw [heq1, heq2] at h
            exact h
          have hterm_eq :
              (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
                (g_p * ∏ q ∈ Finset.univ.erase p,
                  ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q)) =
                g_p * rest := by
            dsimp only [rest, offRest]; ring
          change |_ * (g_p * _)| ≤ _
          rw [hterm_eq, abs_mul, abs_of_nonneg hrest_nn, ← hp_eq]
          calc |g_p| * rest
              ≤ (ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) *
                  (1 / (2 * s ^ 2) + 2 * (N : ℝ) * (B ^ 2 + (c.2 p) ^ 2) / s ^ 2)) * rest :=
                mul_le_mul_of_nonneg_right hbd_p hrest_nn
            _ = (ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * rest) *
                  (1 / (2 * s ^ 2) + 2 * (N : ℝ) * (B ^ 2 + (c.2 p) ^ 2) / s ^ 2) := by ring
      _ = ouMatrixDensity N t μ₀ c *
            ((Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) / (2 * s ^ 2) +
              2 * (N : ℝ) / s ^ 2 *
                ((Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) * B ^ 2 +
                  ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          congr 1
          have hrew : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
              2 * (N : ℝ) * (B ^ 2 + (c.2 p) ^ 2) / s ^ 2 =
                (2 * (N : ℝ) / s ^ 2) * (B ^ 2 + (c.2 p) ^ 2) := fun _ ↦ by ring
          simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          ring
  refine (abs_add_le _ _).trans ((add_le_add hsum_d hsum_o).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (ouMatrixDensity_nonneg _ _ _ _)
  rw [card_strictUpper_cast, hBsq, symFrobSq_def]
  have hsd_nn : 0 ≤ ∑ i : Fin N, (c.1 i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hso_nn : 0 ≤ ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsimp :
      (N : ℝ) / (2 * s ^ 2) + (N : ℝ) / s ^ 2 * ((N : ℝ) * (B₀ ^ 2 / (N : ℝ)) +
          ∑ i : Fin N, (c.1 i) ^ 2) +
        ((N : ℝ) * ((N : ℝ) - 1) / 2 / (2 * s ^ 2) +
          2 * (N : ℝ) / s ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2 * (B₀ ^ 2 / (N : ℝ)) +
            ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2)) =
      (1 / s ^ 2) * (((N : ℝ) * ((N : ℝ) + 1) / 4) + (N : ℝ) ^ 2 * B₀ ^ 2 +
        (N : ℝ) * (∑ i : Fin N, (c.1 i) ^ 2) +
        2 * (N : ℝ) * (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2)) := by
    field_simp [hNpos.ne', hs.ne']; ring
  rw [hsimp]
  have hrhs :
      (N : ℝ) * (N : ℝ) / s ^ 2 * (1 + B₀ ^ 2) +
        (2 * (N : ℝ) / s ^ 2) * ((∑ i : Fin N, (c.1 i) ^ 2) +
          2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2) =
      (1 / s ^ 2) * ((N : ℝ) ^ 2 + (N : ℝ) ^ 2 * B₀ ^ 2 +
        2 * (N : ℝ) * (∑ i : Fin N, (c.1 i) ^ 2) +
        4 * (N : ℝ) * (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2)) := by
    ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

/-! ## Section 3: Matrix Gaussian Integration by Parts under `goeCoordMeasure N` -/

private theorem ouMatrix_ibp_1d_check {v t B c0 c2 d0 d2 : ℝ} (hv : 0 < v) (ht : 0 < t)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hbd : ∀ᵐ z ∂ν, |z| ≤ B)
    {ux ux' : ℝ → ℝ} (hux : ∀ r, HasDerivAt ux (ux' r) r)
    (hc_ux : Continuous ux) (hc_ux' : Continuous ux')
    (hux_bd : ∀ r, |ux r| ≤ c0 + c2 * r ^ 2) (hc0 : 0 ≤ c0) (hc2 : 0 ≤ c2)
    (hux'_bd : ∀ r, |ux' r| ≤ d0 + d2 * r ^ 2) (hd0 : 0 ≤ d0) (hd2 : 0 ≤ d2) :
    ∫ r, ux r * ((v / 2) * ouDensity1DDerivXX v t ν r -
        (r / 2) * ouDensity1DDerivX v t ν r) ∂(gaussianReal 0 (Real.toNNReal v)) =
      -(v / 2) * ∫ r, ux' r * ouDensity1DDerivX v t ν r
        ∂(gaussianReal 0 (Real.toNNReal v)) := by
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  set s := 1 - Real.exp (-t)
  set γ := gaussianReal 0 (Real.toNNReal v)
  set M1 := (Real.sqrt s)⁻¹ * Real.exp (B ^ 2 / (2 * v))
  have hM1_nn : 0 ≤ M1 := by positivity
  have hB_nn : 0 ≤ B := by obtain ⟨z, hz⟩ := hbd.exists; exact (abs_nonneg z).trans hz
  have hc_g := continuous_ouDensity1DDeriv hv ht hbd
  set K1 := M1 / (v * s)
  have hK1_nn : 0 ≤ K1 := by positivity
  have hq'_bd : ∀ r, |ouDensity1DDerivX v t ν r| ≤ K1 * (B + |r|) := fun r ↦ by
    have h1 := (abs_ouDensity1DDerivX_le hv ht hbd r).trans
      (mul_le_mul_of_nonneg_right (ouDensity1D_le hv ht hbd r) (by positivity))
    simpa [M1, K1, s, mul_div_assoc', div_mul_eq_mul_div] using h1
  have hint1 : Integrable (fun r ↦ ux r * ouDensity1DDerivX v t ν r) γ := by
    refine (integrable_gauss_poly hv (c0 * (K1 * B)) (c0 * K1) (c2 * (K1 * B)) (c2 * K1) 0).mono'
      (hc_ux.mul hc_g.1).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ux r| * |ouDensity1DDerivX v t ν r|
        ≤ (c0 + c2 * r ^ 2) * (K1 * (B + |r|)) :=
          mul_le_mul (hux_bd r) (hq'_bd r) (abs_nonneg _) (by positivity)
      _ = c0 * (K1 * B) + c0 * K1 * |r| + c2 * (K1 * B) * r ^ 2 +
            c2 * K1 * |r| ^ 3 + 0 * r ^ 4 := by
          have h3 : |r| ^ 3 = r ^ 2 * |r| := by rw [pow_succ, sq_abs]
          rw [h3]; ring
  have hint2 : Integrable (fun r ↦ ux' r * ouDensity1DDerivX v t ν r) γ := by
    refine (integrable_gauss_poly hv (d0 * (K1 * B)) (d0 * K1) (d2 * (K1 * B)) (d2 * K1) 0).mono'
      (hc_ux'.mul hc_g.1).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ux' r| * |ouDensity1DDerivX v t ν r|
        ≤ (d0 + d2 * r ^ 2) * (K1 * (B + |r|)) :=
          mul_le_mul (hux'_bd r) (hq'_bd r) (abs_nonneg _) (by positivity)
      _ = d0 * (K1 * B) + d0 * K1 * |r| + d2 * (K1 * B) * r ^ 2 +
            d2 * K1 * |r| ^ 3 + 0 * r ^ 4 := by
          have h3 : |r| ^ 3 = r ^ 2 * |r| := by rw [pow_succ, sq_abs]
          rw [h3]; ring
  have hint3 : Integrable (fun r ↦ ux r * ((v / 2) * ouDensity1DDerivXX v t ν r -
      (r / 2) * ouDensity1DDerivX v t ν r)) γ := by
    set A0 := M1 * (1 / (2 * s ^ 2) + 2 * B ^ 2 / (v * s ^ 2))
    set A2 := M1 * (2 / (v * s ^ 2))
    refine (integrable_gauss_poly hv (c0 * A0) 0 (c0 * A2 + c2 * A0) 0 (c2 * A2)).mono'
      (hc_ux.mul ((hc_g.2.const_mul _).sub
        ((continuous_id.div_const 2).mul hc_g.1))).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hgen : |(v / 2) * ouDensity1DDerivXX v t ν r - (r / 2) * ouDensity1DDerivX v t ν r| ≤
        A0 + A2 * r ^ 2 := by
      have h := (abs_ou1d_gen_le hv ht hbd r).trans
        (mul_le_mul_of_nonneg_right (ouDensity1D_le hv ht hbd r) (by positivity))
      calc |_| ≤ M1 * ((1 / (2 * s ^ 2) + 2 * B ^ 2 / (v * s ^ 2)) +
            2 / (v * s ^ 2) * r ^ 2) := h
        _ = A0 + A2 * r ^ 2 := by dsimp only [A0, A2]; ring
    calc |ux r| * |_|
        ≤ (c0 + c2 * r ^ 2) * (A0 + A2 * r ^ 2) :=
          mul_le_mul (hux_bd r) hgen (abs_nonneg _) (by positivity)
      _ = c0 * A0 + 0 * |r| + (c0 * A2 + c2 * A0) * r ^ 2 + 0 * |r| ^ 3 + c2 * A2 * r ^ 4 := by
          ring
  exact integral_mul_ouGen1D_eq hv hux
    (fun r ↦ hasDerivAt_ouDensity1DDerivX_x hv ht hbd r) hint1 hint2 hint3

private def diagGenTerm {N : ℕ} (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (i : Fin N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  ((1 / (N : ℝ)) * ouDensity1DDerivXX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) -
    (c.1 i / 2) * ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
  (∏ j ∈ Finset.univ.erase i,
    ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
  (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
    ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))

private def offGenTerm {N : ℕ} (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (p : {ij : Fin N × Fin N // ij.1 < ij.2})
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
  (((1 / (2 * (N : ℝ))) * ouDensity1DDerivXX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) -
    (c.2 p / 2) * ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) *
  (∏ q ∈ Finset.univ.erase p,
    ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q)))

private theorem ibp_diag_coord {N : ℕ} (hN : 1 ≤ N) {t B₀ C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {u : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) (hu_bd : ∀ c, |u c| ≤ C * (1 + symFrobSq c))
    (hdu_bd : ∀ c, frobSqGrad u c ≤ C * (1 + symFrobSq c) ^ 2) (i : Fin N) :
    Integrable (fun c ↦ u c * diagGenTerm t μ₀ i c) (goeCoordMeasure N) ∧
    Integrable (fun c ↦ fderiv ℝ u c (Pi.single i 1, 0) *
        fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) (goeCoordMeasure N) ∧
    ∫ c, u c * diagGenTerm t μ₀ i c ∂(goeCoordMeasure N) =
      -(1 / (N : ℝ)) * ∫ c, fderiv ℝ u c (Pi.single i 1, 0) *
        fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0) ∂(goeCoordMeasure N) := by
  obtain ⟨hNpos, hs, hv_d, hv_o⟩ := ou_pos_params hN ht
  set s := 1 - Real.exp (-t)
  set B := B₀ / Real.sqrt N
  set M := ouMatrixUpperBound N B₀ t
  have hM_nn : 0 ≤ M := (ouMatrixUpperBound_pos ht N B₀).le
  have hcont_g : Continuous (diagGenTerm t μ₀ i) := by
    have hc := continuous_ouDensity1DDeriv hv_d ht (hbd ⟨(i, i), le_rfl⟩)
    have hc_d : ∀ j : Fin N,
        Continuous (ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩)) :=
      fun j ↦ (contDiff_ouDensity1D hv_d ht (hbd _)).continuous
    have hc_o : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        Continuous (ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩)) :=
      fun p ↦ (contDiff_ouDensity1D hv_o ht (hbd _)).continuous
    refine (((hc.2.comp (continuous_apply i |>.comp continuous_fst)).const_mul _).sub
      (((continuous_apply i |>.comp continuous_fst).div_const 2).mul
        (hc.1.comp (continuous_apply i |>.comp continuous_fst)))).mul ?_ |>.mul ?_
    · exact continuous_finset_prod_real _ fun j _ ↦
        (hc_d j).comp (continuous_apply j |>.comp continuous_fst)
    · exact continuous_finset_prod_real _ fun p _ ↦
        (hc_o p).comp (continuous_apply p |>.comp continuous_snd)
  have hint_lhs : Integrable (fun c ↦ u c * diagGenTerm t μ₀ i c) (goeCoordMeasure N) := by
    let A := C * M * (1 / (2 * s ^ 2) + (N : ℝ) * B ^ 2 / s ^ 2 + (N : ℝ) / s ^ 2)
    refine (integrable_one_add_symFrobSq_sq N A).mono'
      (hu_c1.continuous.mul hcont_g).aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    set rest := diagRest t μ₀ i c
    have hrest_nn : 0 ≤ rest := diagRest_nonneg t μ₀ i c
    have hp_eq : ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * rest =
        ouMatrixDensity N t μ₀ c := diagRest_mul_self t μ₀ i c
    have hdg : |diagGenTerm t μ₀ i c| ≤ M *
        ((1 / (2 * s ^ 2) + (N : ℝ) * B ^ 2 / s ^ 2) + (N : ℝ) / s ^ 2 * (c.1 i) ^ 2) := by
      have h1 := abs_ou1d_gen_le hv_d ht (hbd ⟨(i, i), le_rfl⟩) (c.1 i)
      have h1' : (2 / (N : ℝ)) / 2 = 1 / (N : ℝ) := by ring
      have h2' : 2 * B ^ 2 / ((2 / (N : ℝ)) * s ^ 2) = (N : ℝ) * B ^ 2 / s ^ 2 := by
        field_simp [hNpos.ne', hs.ne']
      have h3' : 2 / ((2 / (N : ℝ)) * s ^ 2) = (N : ℝ) / s ^ 2 := by
        field_simp [hNpos.ne', hs.ne']
      rw [h1', h2', h3'] at h1
      rw [show diagGenTerm t μ₀ i c =
          ((1 / (N : ℝ)) *
              ouDensity1DDerivXX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) -
            (c.1 i / 2) *
              ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
            rest from by dsimp only [diagGenTerm, rest, diagRest]; ring,
        abs_mul, abs_of_nonneg hrest_nn]
      calc |_| * rest
          ≤ (ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) * _) * rest :=
            mul_le_mul_of_nonneg_right h1 hrest_nn
        _ = ouMatrixDensity N t μ₀ c * _ := by rw [← hp_eq]; ring
        _ ≤ M * _ := mul_le_mul_of_nonneg_right (ouMatrixDensity_le hN ht μ₀ hbd c)
            (by positivity)
    have hci : (c.1 i) ^ 2 ≤ symFrobSq c := by
      rw [symFrobSq_def]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (mul_nonneg zero_le_two
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hsf_nn := symFrobSq_nonneg c
    have hdg' : |diagGenTerm t μ₀ i c| ≤
        M * (1 / (2 * s ^ 2) + (N : ℝ) * B ^ 2 / s ^ 2 + (N : ℝ) / s ^ 2) *
          (1 + symFrobSq c) := by
      refine hdg.trans ?_
      have hfactor :
          (1 / (2 * s ^ 2) + (N : ℝ) * B ^ 2 / s ^ 2) + (N : ℝ) / s ^ 2 * (c.1 i) ^ 2 ≤
          (1 / (2 * s ^ 2) + (N : ℝ) * B ^ 2 / s ^ 2 + (N : ℝ) / s ^ 2) *
            (1 + symFrobSq c) := by
        have h1 : (N : ℝ) / s ^ 2 * (c.1 i) ^ 2 ≤ (N : ℝ) / s ^ 2 * symFrobSq c :=
          mul_le_mul_of_nonneg_left hci (by positivity)
        have h2 : 0 ≤ (1 / (2 * s ^ 2) + (N : ℝ) * B ^ 2 / s ^ 2) * symFrobSq c := by positivity
        have h3 : 0 ≤ (N : ℝ) / s ^ 2 := by positivity
        linarith
      calc M * _ ≤ M * ((1 / (2 * s ^ 2) + (N : ℝ) * B ^ 2 / s ^ 2 + (N : ℝ) / s ^ 2) *
            (1 + symFrobSq c)) := mul_le_mul_of_nonneg_left hfactor hM_nn
        _ = _ := by ring
    calc |u c| * |diagGenTerm t μ₀ i c|
        ≤ (C * (1 + symFrobSq c)) * _ :=
          mul_le_mul (hu_bd c) hdg' (abs_nonneg _) (by positivity)
      _ = A * (1 + symFrobSq c) ^ 2 := by dsimp only [A]; ring
  have hint_rhs : Integrable (fun c ↦ fderiv ℝ u c (Pi.single i 1, 0) *
      fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) (goeCoordMeasure N) := by
    have hcont_r : Continuous (fun c ↦ fderiv ℝ u c (Pi.single i 1, 0) *
        fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) :=
      ((hu_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
        (((contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous_fderiv
          (by norm_num)).clm_apply continuous_const)
    let A := C + M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + 1))
    refine (integrable_one_add_symFrobSq_sq N A).mono'
      hcont_r.aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsf_nn := symFrobSq_nonneg c
    have hu_i : (fderiv ℝ u c (Pi.single i 1, 0)) ^ 2 ≤ frobSqGrad u c := by
      rw [frobSqGrad_eq_sum]
      exact (Finset.single_le_sum
        (f := fun k : Fin N ↦ (fderiv ℝ u c (Pi.single k 1, 0)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hp_i : (fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) ^ 2 ≤
        frobSqGrad (ouMatrixDensity N t μ₀) c := by
      rw [frobSqGrad_eq_sum]
      exact (Finset.single_le_sum
        (f := fun k : Fin N ↦ (fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single k 1, 0)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hab : |fderiv ℝ u c (Pi.single i 1, 0) *
        fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)| ≤
        (fderiv ℝ u c (Pi.single i 1, 0)) ^ 2 +
          (fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) ^ 2 := by
      have := sq_nonneg (|fderiv ℝ u c (Pi.single i 1, 0)| -
        |fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)|)
      rw [abs_mul]; nlinarith [sq_abs (fderiv ℝ u c (Pi.single i 1, 0)),
        sq_abs (fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0))]
    have hterm_p : frobSqGrad (ouMatrixDensity N t μ₀) c ≤
        M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + 1)) * (1 + symFrobSq c) ^ 2 := by
      refine (frobSqGrad_ouMatrixDensity_le hN ht μ₀ hbd c).trans ?_
      have hM2 : (ouMatrixDensity N t μ₀ c) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (ouMatrixDensity_nonneg _ _ _ _)
          (ouMatrixDensity_le hN ht μ₀ hbd c) 2
      have hNB : 0 ≤ (N : ℝ) * B₀ ^ 2 := by positivity
      have h1 : 1 ≤ (1 + symFrobSq c) ^ 2 := by nlinarith
      have h2 : symFrobSq c ≤ (1 + symFrobSq c) ^ 2 := by nlinarith
      have hlin : (N : ℝ) * B₀ ^ 2 + symFrobSq c ≤
          ((N : ℝ) * B₀ ^ 2 + 1) * (1 + symFrobSq c) ^ 2 := by
        have h3 : (N : ℝ) * B₀ ^ 2 ≤ (N : ℝ) * B₀ ^ 2 * (1 + symFrobSq c) ^ 2 :=
          le_mul_of_one_le_right hNB h1
        linarith
      calc (ouMatrixDensity N t μ₀ c) ^ 2 *
            ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c))
          ≤ M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * (((N : ℝ) * B₀ ^ 2 + 1) *
              (1 + symFrobSq c) ^ 2)) :=
            mul_le_mul hM2 (mul_le_mul_of_nonneg_left hlin (by positivity))
              (by positivity) (sq_nonneg M)
        _ = _ := by ring
    calc |fderiv ℝ u c (Pi.single i 1, 0) *
          fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)|
        ≤ frobSqGrad u c + frobSqGrad (ouMatrixDensity N t μ₀) c := by linarith
      _ ≤ C * (1 + symFrobSq c) ^ 2 + _ := add_le_add (hdu_bd c) hterm_p
      _ = A * (1 + symFrobSq c) ^ 2 := by dsimp only [A]; ring
  refine ⟨hint_lhs, hint_rhs, ?_⟩
  rw [goeCoordMeasure_eq_prod] at hint_lhs hint_rhs ⊢
  rw [integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hint_lhs.prod_left_ae, hint_rhs.prod_left_ae] with y hyl hyr
  rw [goeDiagMeasure_def] at hyl hyr ⊢
  rw [bgg_int_pi_update_eq _ i hyl, bgg_int_pi_update_eq _ i hyr, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  set rest := diagRest t μ₀ i (x, y)
  let ux : ℝ → ℝ := fun r ↦ u (Function.update x i r, y)
  let ux' : ℝ → ℝ := fun r ↦ fderiv ℝ u (Function.update x i r, y) (Pi.single i 1, 0)
  have hux : ∀ r, HasDerivAt ux (ux' r) r := fun r ↦ by
    let v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) := (Pi.single i 1, 0)
    let γ : ℝ → (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
      fun r' ↦ (Function.update x i r', y)
    have hγ_eq : γ = fun r' ↦ (Function.update x i 0, y) + r' • v := by
      funext r'; ext j
      · by_cases hj : j = i
        · subst hj; simp [γ, v, Function.update]
        · simp [γ, v, Function.update, hj]
      · simp [γ, v]
    have hγ : HasDerivAt γ v r := by
      rw [hγ_eq]
      exact (((hasDerivAt_id r).smul_const v).const_add
        (Function.update x i 0, y)).congr_deriv (one_smul ℝ v)
    exact ((hu_c1.differentiable (by norm_num) (γ r)).hasFDerivAt).comp_hasDerivAt r hγ
  set S₀ := symFrobSq (Function.update x i 0, y)
  have hS₀_nn : 0 ≤ S₀ := symFrobSq_nonneg _
  have hsf_upd : ∀ r, symFrobSq (Function.update x i r, y) = S₀ + r ^ 2 := fun r ↦ by
    dsimp only [S₀]
    rw [symFrobSq_def, symFrobSq_def]
    have hsame : ∑ j ∈ Finset.univ.erase i, (Function.update x i r j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (Function.update x i 0 j) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
          Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hsum_r : ∑ j : Fin N, (Function.update x i r j) ^ 2 =
        r ^ 2 + ∑ j ∈ Finset.univ.erase i, (Function.update x i r j) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin N ↦ (Function.update x i r j) ^ 2) (Finset.mem_univ i), Function.update_self]
    have hsum_0 : ∑ j : Fin N, (Function.update x i 0 j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (Function.update x i 0 j) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin N ↦ (Function.update x i 0 j) ^ 2) (Finset.mem_univ i),
        Function.update_self, zero_pow two_ne_zero, zero_add]
    change (∑ j : Fin N, (Function.update x i r j) ^ 2) + 2 * ∑ p, (y p) ^ 2 =
      ((∑ j : Fin N, (Function.update x i 0 j) ^ 2) + 2 * ∑ p, (y p) ^ 2) + r ^ 2
    rw [hsum_r, hsum_0, hsame]; ring
  have hux_bd : ∀ r, |ux r| ≤ C * (1 + S₀) + C * r ^ 2 := fun r ↦ by
    have h := hu_bd (Function.update x i r, y)
    rw [hsf_upd r] at h; linarith
  have hux'_bd : ∀ r, |ux' r| ≤ (C + 1) * (1 + S₀) + (C + 1) * r ^ 2 := fun r ↦ by
    have h1 : (ux' r) ^ 2 ≤ frobSqGrad u (Function.update x i r, y) := by
      rw [frobSqGrad_eq_sum]
      exact (Finset.single_le_sum
        (f := fun k : Fin N ↦ (fderiv ℝ u (Function.update x i r, y) (Pi.single k 1, 0)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have h2 := hdu_bd (Function.update x i r, y)
    rw [hsf_upd r] at h2
    have h3 : (ux' r) ^ 2 ≤ ((C + 1) * (1 + (S₀ + r ^ 2))) ^ 2 := by
      have : C ≤ (C + 1) ^ 2 := by nlinarith
      rw [mul_pow]
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right this (sq_nonneg _))
    have h4 : |ux' r| ≤ (C + 1) * (1 + (S₀ + r ^ 2)) :=
      abs_le_of_sq_le_sq h3 (by positivity)
    linarith
  have hc_ux : Continuous ux :=
    hu_c1.continuous.comp ((continuous_update_coord x i).prodMk continuous_const)
  have hc_ux' : Continuous ux' :=
    ((hu_c1.continuous_fderiv (by norm_num)).comp
      ((continuous_update_coord x i).prodMk continuous_const)).clm_apply continuous_const
  have hibp := ouMatrix_ibp_1d_check hv_d ht (hbd ⟨(i, i), le_rfl⟩) hux hc_ux hc_ux'
    hux_bd (by positivity) hC hux'_bd (by positivity) (by positivity)
  have hdiag_rew : ∀ r, u (Function.update x i r, y) *
      diagGenTerm t μ₀ i (Function.update x i r, y) =
      rest * (ux r * ((2 / (N : ℝ)) / 2 *
        ouDensity1DDerivXX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) r -
        r / 2 * ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) r)) := fun r ↦ by
    dsimp only [diagGenTerm, ux, rest, diagRest]
    simp only [Function.update_self]
    have hsame : (∏ j ∈ Finset.univ.erase i,
        ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (Function.update x i r j)) =
        ∏ j ∈ Finset.univ.erase i,
          ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (x j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsame]; ring
  have hrhs_rew : ∀ r, fderiv ℝ u (Function.update x i r, y) (Pi.single i 1, 0) *
      fderiv ℝ (ouMatrixDensity N t μ₀) (Function.update x i r, y) (Pi.single i 1, 0) =
      rest * (ux' r * ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) r) := by
    intro r
    rw [fderiv_ouMatrixDensity_diag hN ht μ₀ hbd (Function.update x i r, y) i,
      ouMatrixDensityDerivDiag_def]
    dsimp only [ux', rest, diagRest]
    simp only [Function.update_self]
    have hsame : (∏ j ∈ Finset.univ.erase i,
        ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (Function.update x i r j)) =
        ∏ j ∈ Finset.univ.erase i,
          ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (x j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsame]; ring
  simp_rw [hdiag_rew, hrhs_rew, integral_const_mul]
  rw [hibp]
  ring

private theorem ibp_offDiag_coord {N : ℕ} (hN : 1 ≤ N) {t B₀ C : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {u : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) (hu_bd : ∀ c, |u c| ≤ C * (1 + symFrobSq c))
    (hdu_bd : ∀ c, frobSqGrad u c ≤ C * (1 + symFrobSq c) ^ 2)
    (p : {ij : Fin N × Fin N // ij.1 < ij.2}) :
    Integrable (fun c ↦ u c * offGenTerm t μ₀ p c) (goeCoordMeasure N) ∧
    Integrable (fun c ↦ fderiv ℝ u c (0, Pi.single p 1) *
        fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)) (goeCoordMeasure N) ∧
    ∫ c, u c * offGenTerm t μ₀ p c ∂(goeCoordMeasure N) =
      -(1 / (2 * (N : ℝ))) * ∫ c, fderiv ℝ u c (0, Pi.single p 1) *
        fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1) ∂(goeCoordMeasure N) := by
  obtain ⟨hNpos, hs, hv_d, hv_o⟩ := ou_pos_params hN ht
  set s := 1 - Real.exp (-t)
  set B := B₀ / Real.sqrt N
  set M := ouMatrixUpperBound N B₀ t
  have hM_nn : 0 ≤ M := (ouMatrixUpperBound_pos ht N B₀).le
  have hcont_g : Continuous (offGenTerm t μ₀ p) := by
    have hc := continuous_ouDensity1DDeriv hv_o ht (hbd ⟨p.1, p.2.le⟩)
    have hc_d : ∀ i : Fin N,
        Continuous (ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩)) :=
      fun i ↦ (contDiff_ouDensity1D hv_d ht (hbd _)).continuous
    have hc_o : ∀ q : {ij : Fin N × Fin N // ij.1 < ij.2},
        Continuous (ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩)) :=
      fun q ↦ (contDiff_ouDensity1D hv_o ht (hbd _)).continuous
    refine (continuous_finset_prod_real _ fun i _ ↦
        (hc_d i).comp (continuous_apply i |>.comp continuous_fst)).mul
      ((((hc.2.comp (continuous_apply p |>.comp continuous_snd)).const_mul _).sub
        (((continuous_apply p |>.comp continuous_snd).div_const 2).mul
          (hc.1.comp (continuous_apply p |>.comp continuous_snd)))).mul
        (continuous_finset_prod_real _ fun q _ ↦
          (hc_o q).comp (continuous_apply q |>.comp continuous_snd)))
  have hint_lhs : Integrable (fun c ↦ u c * offGenTerm t μ₀ p c) (goeCoordMeasure N) := by
    let A := C * M * (1 / (2 * s ^ 2) + 2 * (N : ℝ) * B ^ 2 / s ^ 2 + (N : ℝ) / s ^ 2)
    refine (integrable_one_add_symFrobSq_sq N A).mono'
      (hu_c1.continuous.mul hcont_g).aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    set rest := offRest t μ₀ p c
    have hrest_nn : 0 ≤ rest := offRest_nonneg t μ₀ p c
    have hp_eq : ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * rest =
        ouMatrixDensity N t μ₀ c := offRest_mul_self t μ₀ p c
    have hdg : |offGenTerm t μ₀ p c| ≤ M *
        ((1 / (2 * s ^ 2) + 2 * (N : ℝ) * B ^ 2 / s ^ 2) +
          2 * (N : ℝ) / s ^ 2 * (c.2 p) ^ 2) := by
      have h1 := abs_ou1d_gen_le hv_o ht (hbd ⟨p.1, p.2.le⟩) (c.2 p)
      have h1' : (1 / (N : ℝ)) / 2 = 1 / (2 * (N : ℝ)) := by ring
      have h2' : 2 * B ^ 2 / ((1 / (N : ℝ)) * s ^ 2) = 2 * (N : ℝ) * B ^ 2 / s ^ 2 := by
        field_simp [hNpos.ne', hs.ne']
      have h3' : 2 / ((1 / (N : ℝ)) * s ^ 2) = 2 * (N : ℝ) / s ^ 2 := by
        field_simp [hNpos.ne', hs.ne']
      rw [h1', h2', h3'] at h1
      rw [show offGenTerm t μ₀ p c =
          ((1 / (2 * (N : ℝ))) *
              ouDensity1DDerivXX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) -
            (c.2 p / 2) * ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) *
            rest from by dsimp only [offGenTerm, rest, offRest]; ring,
        abs_mul, abs_of_nonneg hrest_nn]
      calc |_| * rest
          ≤ (ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) * _) * rest :=
            mul_le_mul_of_nonneg_right h1 hrest_nn
        _ = ouMatrixDensity N t μ₀ c * _ := by rw [← hp_eq]; ring
        _ ≤ M * _ := mul_le_mul_of_nonneg_right (ouMatrixDensity_le hN ht μ₀ hbd c)
            (by positivity)
    have hcp : 2 * (c.2 p) ^ 2 ≤ symFrobSq c := by
      rw [symFrobSq_def]
      exact (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)) zero_le_two).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hsf_nn := symFrobSq_nonneg c
    have hdg' : |offGenTerm t μ₀ p c| ≤
        M * (1 / (2 * s ^ 2) + 2 * (N : ℝ) * B ^ 2 / s ^ 2 + (N : ℝ) / s ^ 2) *
          (1 + symFrobSq c) := by
      refine hdg.trans ?_
      have hfactor :
          (1 / (2 * s ^ 2) + 2 * (N : ℝ) * B ^ 2 / s ^ 2) +
            2 * (N : ℝ) / s ^ 2 * (c.2 p) ^ 2 ≤
          (1 / (2 * s ^ 2) + 2 * (N : ℝ) * B ^ 2 / s ^ 2 + (N : ℝ) / s ^ 2) *
            (1 + symFrobSq c) := by
        have h1 : 2 * (N : ℝ) / s ^ 2 * (c.2 p) ^ 2 =
            (N : ℝ) / s ^ 2 * (2 * (c.2 p) ^ 2) := by ring
        have h2 : (N : ℝ) / s ^ 2 * (2 * (c.2 p) ^ 2) ≤ (N : ℝ) / s ^ 2 * symFrobSq c :=
          mul_le_mul_of_nonneg_left hcp (by positivity)
        have h3 : 0 ≤ (1 / (2 * s ^ 2) + 2 * (N : ℝ) * B ^ 2 / s ^ 2) * symFrobSq c := by
          positivity
        have h4 : 0 ≤ (N : ℝ) / s ^ 2 := by positivity
        linarith
      calc M * _ ≤ M * ((1 / (2 * s ^ 2) + 2 * (N : ℝ) * B ^ 2 / s ^ 2 + (N : ℝ) / s ^ 2) *
            (1 + symFrobSq c)) := mul_le_mul_of_nonneg_left hfactor hM_nn
        _ = _ := by ring
    calc |u c| * |offGenTerm t μ₀ p c|
        ≤ (C * (1 + symFrobSq c)) * _ :=
          mul_le_mul (hu_bd c) hdg' (abs_nonneg _) (by positivity)
      _ = A * (1 + symFrobSq c) ^ 2 := by dsimp only [A]; ring
  have hint_rhs : Integrable (fun c ↦ fderiv ℝ u c (0, Pi.single p 1) *
      fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)) (goeCoordMeasure N) := by
    have hcont_r : Continuous (fun c ↦ fderiv ℝ u c (0, Pi.single p 1) *
        fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)) :=
      ((hu_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
        (((contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous_fderiv
          (by norm_num)).clm_apply continuous_const)
    let A := 2 * C + 2 * (M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + 1)))
    refine (integrable_one_add_symFrobSq_sq N A).mono'
      hcont_r.aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsf_nn := symFrobSq_nonneg c
    have hu_p : (fderiv ℝ u c (0, Pi.single p 1)) ^ 2 ≤ 2 * frobSqGrad u c := by
      rw [frobSqGrad_eq_sum]
      have h1 : (fderiv ℝ u c (0, Pi.single p 1)) ^ 2 ≤
          ∑ q : {ij : Fin N × Fin N // ij.1 < ij.2}, (fderiv ℝ u c (0, Pi.single q 1)) ^ 2 :=
        Finset.single_le_sum
          (f := fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
            (fderiv ℝ u c (0, Pi.single q 1)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
      have h2 : 0 ≤ ∑ i : Fin N, (fderiv ℝ u c (Pi.single i 1, 0)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hp_p : (fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)) ^ 2 ≤
        2 * frobSqGrad (ouMatrixDensity N t μ₀) c := by
      rw [frobSqGrad_eq_sum]
      have h1 : (fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)) ^ 2 ≤
          ∑ q : {ij : Fin N × Fin N // ij.1 < ij.2},
            (fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single q 1)) ^ 2 :=
        Finset.single_le_sum
          (f := fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
            (fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single q 1)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
      have h2 : 0 ≤ ∑ i : Fin N,
          (fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hab : |fderiv ℝ u c (0, Pi.single p 1) *
        fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)| ≤
        (fderiv ℝ u c (0, Pi.single p 1)) ^ 2 +
          (fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)) ^ 2 := by
      have := sq_nonneg (|fderiv ℝ u c (0, Pi.single p 1)| -
        |fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)|)
      rw [abs_mul]; nlinarith [sq_abs (fderiv ℝ u c (0, Pi.single p 1)),
        sq_abs (fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1))]
    have hterm_p : frobSqGrad (ouMatrixDensity N t μ₀) c ≤
        M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + 1)) * (1 + symFrobSq c) ^ 2 := by
      refine (frobSqGrad_ouMatrixDensity_le hN ht μ₀ hbd c).trans ?_
      have hM2 : (ouMatrixDensity N t μ₀ c) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (ouMatrixDensity_nonneg _ _ _ _)
          (ouMatrixDensity_le hN ht μ₀ hbd c) 2
      have hNB : 0 ≤ (N : ℝ) * B₀ ^ 2 := by positivity
      have h1 : 1 ≤ (1 + symFrobSq c) ^ 2 := by nlinarith
      have h2 : symFrobSq c ≤ (1 + symFrobSq c) ^ 2 := by nlinarith
      have hlin : (N : ℝ) * B₀ ^ 2 + symFrobSq c ≤
          ((N : ℝ) * B₀ ^ 2 + 1) * (1 + symFrobSq c) ^ 2 := by
        have h3 : (N : ℝ) * B₀ ^ 2 ≤ (N : ℝ) * B₀ ^ 2 * (1 + symFrobSq c) ^ 2 :=
          le_mul_of_one_le_right hNB h1
        linarith
      calc (ouMatrixDensity N t μ₀ c) ^ 2 *
            ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c))
          ≤ M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * (((N : ℝ) * B₀ ^ 2 + 1) *
              (1 + symFrobSq c) ^ 2)) :=
            mul_le_mul hM2 (mul_le_mul_of_nonneg_left hlin (by positivity))
              (by positivity) (sq_nonneg M)
        _ = _ := by ring
    calc |fderiv ℝ u c (0, Pi.single p 1) *
          fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1)|
        ≤ 2 * frobSqGrad u c + 2 * frobSqGrad (ouMatrixDensity N t μ₀) c := by linarith
      _ ≤ 2 * (C * (1 + symFrobSq c) ^ 2) + _ :=
          add_le_add (mul_le_mul_of_nonneg_left (hdu_bd c) zero_le_two)
            (mul_le_mul_of_nonneg_left hterm_p zero_le_two)
      _ = A * (1 + symFrobSq c) ^ 2 := by dsimp only [A]; ring
  refine ⟨hint_lhs, hint_rhs, ?_⟩
  rw [goeCoordMeasure_eq_prod] at hint_lhs hint_rhs ⊢
  rw [integral_prod _ hint_lhs, integral_prod _ hint_rhs, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hint_lhs.prod_right_ae, hint_rhs.prod_right_ae] with x hxl hxr
  rw [goeOffDiagMeasure_def] at hxl hxr ⊢
  rw [bgg_int_pi_update_eq _ p hxl, bgg_int_pi_update_eq _ p hxr, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  set rest := offRest t μ₀ p (x, y)
  let uy : ℝ → ℝ := fun r ↦ u (x, Function.update y p r)
  let uy' : ℝ → ℝ := fun r ↦ fderiv ℝ u (x, Function.update y p r) (0, Pi.single p 1)
  have huy : ∀ r, HasDerivAt uy (uy' r) r := fun r ↦ by
    let v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) := (0, Pi.single p 1)
    let γ : ℝ → (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
      fun r' ↦ (x, Function.update y p r')
    have hγ_eq : γ = fun r' ↦ (x, Function.update y p 0) + r' • v := by
      funext r'; ext q
      · simp [γ, v]
      · by_cases hq : q = p
        · subst hq; simp [γ, v, Function.update]
        · simp [γ, v, Function.update, hq]
    have hγ : HasDerivAt γ v r := by
      rw [hγ_eq]
      exact (((hasDerivAt_id r).smul_const v).const_add
        (x, Function.update y p 0)).congr_deriv (one_smul ℝ v)
    exact ((hu_c1.differentiable (by norm_num) (γ r)).hasFDerivAt).comp_hasDerivAt r hγ
  set S₀ := symFrobSq (x, Function.update y p 0)
  have hS₀_nn : 0 ≤ S₀ := symFrobSq_nonneg _
  have hsf_upd : ∀ r, symFrobSq (x, Function.update y p r) = S₀ + 2 * r ^ 2 := fun r ↦ by
    dsimp only [S₀]
    rw [symFrobSq_def, symFrobSq_def]
    have hsame : ∑ q ∈ Finset.univ.erase p, (Function.update y p r q) ^ 2 =
        ∑ q ∈ Finset.univ.erase p, (Function.update y p 0 q) ^ 2 :=
      Finset.sum_congr rfl fun q hq ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hq),
          Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    have hsum_r : ∑ q : {ij : Fin N × Fin N // ij.1 < ij.2}, (Function.update y p r q) ^ 2 =
        r ^ 2 + ∑ q ∈ Finset.univ.erase p, (Function.update y p r q) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦ (Function.update y p r q) ^ 2)
        (Finset.mem_univ p), Function.update_self]
    have hsum_0 : ∑ q : {ij : Fin N × Fin N // ij.1 < ij.2}, (Function.update y p 0 q) ^ 2 =
        ∑ q ∈ Finset.univ.erase p, (Function.update y p 0 q) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦ (Function.update y p 0 q) ^ 2)
        (Finset.mem_univ p), Function.update_self, zero_pow two_ne_zero, zero_add]
    change (∑ i : Fin N, (x i) ^ 2) + 2 * ∑ q, (Function.update y p r q) ^ 2 =
      ((∑ i : Fin N, (x i) ^ 2) + 2 * ∑ q, (Function.update y p 0 q) ^ 2) + 2 * r ^ 2
    rw [hsum_r, hsum_0, hsame]; ring
  have huy_bd : ∀ r, |uy r| ≤ C * (1 + S₀) + (2 * C) * r ^ 2 := fun r ↦ by
    have h := hu_bd (x, Function.update y p r)
    rw [hsf_upd r] at h; linarith
  have huy'_bd : ∀ r, |uy' r| ≤ 2 * (C + 1) * (1 + S₀) + 4 * (C + 1) * r ^ 2 := fun r ↦ by
    have h1 : (uy' r) ^ 2 ≤ 2 * frobSqGrad u (x, Function.update y p r) := by
      rw [frobSqGrad_eq_sum]
      have h1' : (uy' r) ^ 2 ≤ ∑ q : {ij : Fin N × Fin N // ij.1 < ij.2},
          (fderiv ℝ u (x, Function.update y p r) (0, Pi.single q 1)) ^ 2 :=
        Finset.single_le_sum
          (f := fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
            (fderiv ℝ u (x, Function.update y p r) (0, Pi.single q 1)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
      have h2' : 0 ≤ ∑ i : Fin N,
          (fderiv ℝ u (x, Function.update y p r) (Pi.single i 1, 0)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have h2 := hdu_bd (x, Function.update y p r)
    rw [hsf_upd r] at h2
    have h3 : (uy' r) ^ 2 ≤ (2 * (C + 1) * (1 + (S₀ + 2 * r ^ 2))) ^ 2 := by
      have h2C : 2 * C ≤ (2 * (C + 1)) ^ 2 := by nlinarith
      calc (uy' r) ^ 2
          ≤ 2 * (C * (1 + (S₀ + 2 * r ^ 2)) ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
        _ = (2 * C) * (1 + (S₀ + 2 * r ^ 2)) ^ 2 := by ring
        _ ≤ (2 * (C + 1)) ^ 2 * (1 + (S₀ + 2 * r ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right h2C (sq_nonneg _)
        _ = (2 * (C + 1) * (1 + (S₀ + 2 * r ^ 2))) ^ 2 := by ring
    have h4 : |uy' r| ≤ 2 * (C + 1) * (1 + (S₀ + 2 * r ^ 2)) :=
      abs_le_of_sq_le_sq h3 (by positivity)
    linarith
  have hc_uy : Continuous uy :=
    hu_c1.continuous.comp (continuous_const.prodMk (continuous_update_coord y p))
  have hc_uy' : Continuous uy' :=
    ((hu_c1.continuous_fderiv (by norm_num)).comp
      (continuous_const.prodMk (continuous_update_coord y p))).clm_apply continuous_const
  have hibp := ouMatrix_ibp_1d_check hv_o ht (hbd ⟨p.1, p.2.le⟩) huy hc_uy hc_uy'
    huy_bd (by positivity) (by positivity) huy'_bd (by positivity) (by positivity)
  have hoff_rew : ∀ r, u (x, Function.update y p r) *
      offGenTerm t μ₀ p (x, Function.update y p r) =
      rest * (uy r * ((1 / (N : ℝ)) / 2 *
        ouDensity1DDerivXX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) r -
        r / 2 * ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) r)) := fun r ↦ by
    dsimp only [offGenTerm, uy, rest, offRest]
    simp only [Function.update_self]
    have hsame : (∏ q ∈ Finset.univ.erase p,
        ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (Function.update y p r q)) =
        ∏ q ∈ Finset.univ.erase p,
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (y q) :=
      Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hsame]; ring
  have hrhs_rew : ∀ r, fderiv ℝ u (x, Function.update y p r) (0, Pi.single p 1) *
      fderiv ℝ (ouMatrixDensity N t μ₀) (x, Function.update y p r) (0, Pi.single p 1) =
      rest * (uy' r * ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) r) := by
    intro r
    rw [fderiv_ouMatrixDensity_offDiag hN ht μ₀ hbd (x, Function.update y p r) p,
      ouMatrixDensityDerivOffDiag_def]
    dsimp only [uy', rest, offRest]
    simp only [Function.update_self]
    have hsame : (∏ q ∈ Finset.univ.erase p,
        ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (Function.update y p r q)) =
        ∏ q ∈ Finset.univ.erase p,
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (y q) :=
      Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hsame]; ring
  simp_rw [hoff_rew, hrhs_rew, integral_const_mul]
  rw [hibp]
  ring

/-- Exact Gaussian integration by parts on `SymCoord N` under `goeCoordMeasure N`:
for any `C¹` function `u` with polynomial growth `|u c| ≤ C (1 + symFrobSq c)` and
`frobSqGrad u c ≤ C (1 + symFrobSq c)^2`,
`∫ u * ∂_t p_t dγ_GOE = -(1 / N) * ∫ frobGradInner u p_t dγ_GOE`. -/
theorem integral_mul_ouMatrixDensityDerivT_eq {N : ℕ} (hN : 1 ≤ N) {t B₀ C : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    {u : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u)
    (hu_bd : ∀ c, |u c| ≤ C * (1 + symFrobSq c))
    (hdu_bd : ∀ c, frobSqGrad u c ≤ C * (1 + symFrobSq c) ^ 2) :
    ∫ c, u c * ouMatrixDensityDerivT N t μ₀ c ∂(goeCoordMeasure N) =
      -(1 / (N : ℝ)) *
        ∫ c, frobGradInner u (ouMatrixDensity N t μ₀) c ∂(goeCoordMeasure N) := by
  have hdiag_ibp := fun i : Fin N ↦ ibp_diag_coord hN ht hC μ₀ hbd hu_c1 hu_bd hdu_bd i
  have hoff_ibp := fun p : {ij : Fin N × Fin N // ij.1 < ij.2} ↦
    ibp_offDiag_coord hN ht hC μ₀ hbd hu_c1 hu_bd hdu_bd p
  have hlhs_eq : (fun c ↦ u c * ouMatrixDensityDerivT N t μ₀ c) = fun c ↦
      (∑ i : Fin N, u c * diagGenTerm t μ₀ i c) +
        (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, u c * offGenTerm t μ₀ p c) := by
    funext c
    rw [ouMatrixDensityDerivT_def, mul_add, Finset.mul_sum, Finset.mul_sum]
    rfl
  have hrhs_eq : (fun c ↦ frobGradInner u (ouMatrixDensity N t μ₀) c) = fun c ↦
      (∑ i : Fin N, fderiv ℝ u c (Pi.single i 1, 0) *
          fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0)) +
        (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          fderiv ℝ u c (0, Pi.single p 1) *
            fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1) :=
    funext fun c ↦ frobGradInner_def _ _ c
  rw [hlhs_eq, hrhs_eq,
    integral_add (integrable_finsetSum _ fun i _ ↦ (hdiag_ibp i).1)
      (integrable_finsetSum _ fun p _ ↦ (hoff_ibp p).1),
    integral_add (integrable_finsetSum _ fun i _ ↦ (hdiag_ibp i).2.1)
      ((integrable_finsetSum _ fun p _ ↦ (hoff_ibp p).2.1).const_mul (1 / 2 : ℝ)),
    integral_const_mul,
    integral_finsetSum _ fun i _ ↦ (hdiag_ibp i).1,
    integral_finsetSum _ fun p _ ↦ (hoff_ibp p).1,
    integral_finsetSum _ fun i _ ↦ (hdiag_ibp i).2.1,
    integral_finsetSum _ fun p _ ↦ (hoff_ibp p).2.1]
  have hd_sum : (∑ i : Fin N, ∫ c, u c * diagGenTerm t μ₀ i c ∂(goeCoordMeasure N)) =
      -(1 / (N : ℝ)) * ∑ i : Fin N, ∫ c, fderiv ℝ u c (Pi.single i 1, 0) *
        fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0) ∂(goeCoordMeasure N) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hdiag_ibp i).2.2
  have ho_sum : (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ∫ c, u c * offGenTerm t μ₀ p c ∂(goeCoordMeasure N)) =
      -(1 / (2 * (N : ℝ))) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ∫ c, fderiv ℝ u c (0, Pi.single p 1) *
          fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1) ∂(goeCoordMeasure N) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ (hoff_ibp p).2.2
  rw [hd_sum, ho_sum]
  ring

end ProbabilityTheory
