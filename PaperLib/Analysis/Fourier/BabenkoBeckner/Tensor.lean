/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BabenkoBeckner.SharpBound

import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Multidimensional Sharp Hausdorff–Young Inequality and Gaussian Extremizer

This module proves Beckner's (1975) multidimensional sharp Hausdorff–Young inequality on every
finite-dimensional real inner product space `E`, proves equality on the multidimensional self-dual
Gaussian `MeasureTheory.gaussianPiInnerProduct`, and determines the exact operator norm
`‖fourierTransformLp E p hp₂‖ = babenkoBecknerConst p.toReal ^ Module.finrank ℝ E` for every
`1 ≤ p ≤ 2`.

The proof proceeds by dimension induction on `EuclideanSpace ℝ (Fin d)` via Schwartz slicing
(`EuclideanSpace.consEquivL`), Fubini's theorem, the one-dimensional sharp Babenko–Beckner
inequality (`MeasureTheory.Integrable.rpow_integral_norm_fourier_le_babenkoBeckner`), and
Minkowski's integral inequality (`MeasureTheory.lintegral_rpow_lintegral_le`), followed by dense
extension from Schwartz space to `L^p` and isometric transfer along
`(stdOrthonormalBasis ℝ E).repr`.

## Main declarations

* `MeasureTheory.norm_fourierTransformLp_euclidean_le_babenkoBeckner`:
  sharp bound on `Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))`.
* `MeasureTheory.norm_fourierTransformLp_le_babenkoBeckner`,
  `MeasureTheory.eLpNorm_fourierTransformLp_le_babenkoBeckner`:
  sharp Babenko–Beckner bounds on `fourierTransformLp E p hp₂` for `1 ≤ p ≤ 2`.
* `MeasureTheory.Integrable.eLpNorm_fourier_le_babenkoBeckner`,
  `MeasureTheory.Integrable.rpow_integral_norm_fourier_le_babenkoBeckner_innerProductSpace`,
  `MeasureTheory.Integrable.rpow_integral_norm_fourier_le_of_holderConjugate`:
  sharp `eLpNorm` and `rpow` integral bounds for `L¹(E) ∩ Lᵖ(E)`.
* `MeasureTheory.gaussianPiInnerProduct`, `MeasureTheory.gaussianPiInnerProduct_def`,
  `MeasureTheory.gaussianPiInnerProduct_apply`, `MeasureTheory.gaussianPiInnerProduct_eq_ofReal`,
  `MeasureTheory.continuous_gaussianPiInnerProduct`,
  `MeasureTheory.integrable_gaussianPiInnerProduct`,
  `MeasureTheory.memLp_gaussianPiInnerProduct`,
  `MeasureTheory.fourier_gaussianPiInnerProduct`,
  `MeasureTheory.rpow_integral_norm_gaussianPiInnerProduct_eq`,
  `MeasureTheory.rpow_integral_norm_fourier_gaussianPiInnerProduct_eq`:
  the self-dual multidimensional Gaussian extremizer and its exact `Lʳ` and Fourier norms.
* `MeasureTheory.opNorm_fourierTransformLp_eq_babenkoBeckner`:
  exact operator norm `‖fourierTransformLp E p hp₂‖ = babenkoBecknerConst p.toReal ^ finrank ℝ E`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set SchwartzMap
open scoped ENNReal NNReal BigOperators FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Schwartz Slicing and Fubini Factorization on `EuclideanSpace` -/

section SchwartzSlicing

private lemma norm_sq_consEquivL {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖EuclideanSpace.consEquivL ℝ n (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

private lemma abs_fst_le_norm_consEquivL {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    |t| ≤ ‖EuclideanSpace.consEquivL ℝ n (t, y)‖ := by
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (norm_nonneg _))
  rw [norm_sq_consEquivL]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_snd_le_norm_consEquivL {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖EuclideanSpace.consEquivL ℝ n (t, y)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_consEquivL]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma inner_consEquivL {n : ℕ} (t τ : ℝ) (y η : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.consEquivL ℝ n (t, y), EuclideanSpace.consEquivL ℝ n (τ, η)⟫_ℝ =
      t * τ + ⟪y, η⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]

private lemma antilipschitzWith_consEquivL_slice {n : ℕ} (t : ℝ) :
    AntilipschitzWith 1
      (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.consEquivL ℝ n (t, y)) := by
  intro y₁ y₂
  simp only [edist_dist, dist_eq_norm, ENNReal.coe_one, one_mul]
  have hsub : EuclideanSpace.consEquivL ℝ n (t, y₁) - EuclideanSpace.consEquivL ℝ n (t, y₂) =
      EuclideanSpace.consEquivL ℝ n (0, y₁ - y₂) := by
    rw [← (EuclideanSpace.consEquivL ℝ n).map_sub]
    simp
  rw [hsub]
  have hnorm : ‖EuclideanSpace.consEquivL ℝ n (0, y₁ - y₂)‖ = ‖y₁ - y₂‖ := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [norm_sq_consEquivL, sq, zero_mul, zero_add]
  rw [hnorm]

private lemma hasTemperateGrowth_consEquivL_slice {n : ℕ} (t : ℝ) :
    Function.HasTemperateGrowth
      (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.consEquivL ℝ n (t, y)) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.consEquivL ℝ n (t, y)) =
      fun y ↦ EuclideanSpace.consEquivL ℝ n (t, 0) +
        ((EuclideanSpace.consEquivL ℝ n).toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) y := by
    ext y i
    simp [← map_add]
  rw [heq]
  exact (Function.HasTemperateGrowth.const _).add
    (ContinuousLinearMap.hasTemperateGrowth _)

private def sliceSchwartz {n : ℕ} (t : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_consEquivL_slice t)
    (antilipschitzWith_consEquivL_slice t) φ

private lemma sliceSchwartz_apply {n : ℕ} (t : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) (y : EuclideanSpace ℝ (Fin n)) :
    sliceSchwartz t φ y = φ (EuclideanSpace.consEquivL ℝ n (t, y)) :=
  rfl

private lemma fourier_consEquivL {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) (τ : ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) (EuclideanSpace.consEquivL ℝ n (τ, η)) =
      𝓕 (fun t : ℝ ↦ 𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η) τ := by
  let c := EuclideanSpace.consEquivL ℝ n
  have hmp := EuclideanSpace.measurePreserving_consEquivL n
  have hemb := c.toHomeomorph.measurableEmbedding
  have hint_x : Integrable
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ 𝐞 (-⟪x, c (τ, η)⟫_ℝ) • φ x) volume :=
    (Real.fourierIntegral_convergent_iff (c (τ, η))).mpr φ.integrable
  have hint_prod : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪c p, c (τ, η)⟫_ℝ) • φ (c p)) volume :=
    (hmp.integrable_comp_emb hemb).mpr hint_x
  have hlhs : 𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) (c (τ, η)) =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin n), 𝐞 (-⟪c p, c (τ, η)⟫_ℝ) • φ (c p) := by
    rw [Real.fourier_eq, ← hmp.integral_comp hemb]
  rw [hlhs]
  have hrew : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪c p, c (τ, η)⟫_ℝ) • φ (c p)) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((𝐞 (-(p.1 * τ)) : Circle) : ℂ) * (𝐞 (-⟪p.2, η⟫_ℝ) • φ (c (p.1, p.2))) := by
    ext p
    have hinner : ⟪c p, c (τ, η)⟫_ℝ = p.1 * τ + ⟪p.2, η⟫_ℝ := by
      simpa only [c] using inner_consEquivL p.1 τ p.2 η
    rw [hinner, neg_add, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, smul_eq_mul]
  rw [hrew] at hint_prod ⊢
  rw [Measure.volume_eq_prod] at hint_prod
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  rw [Real.fourier_real_eq]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [integral_const_mul, Circle.smul_def, smul_eq_mul]
  congr 1

private lemma exists_bound_sliceSchwartz {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      (∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)),
        ‖φ (EuclideanSpace.consEquivL ℝ n (t, y))‖ ≤
          C * (1 + ‖y‖) ^ (-((volume : Measure (EuclideanSpace ℝ (Fin n))).integrablePower : ℝ))) ∧
      (∀ (t : ℝ) (η : EuclideanSpace ℝ (Fin n)),
        ‖𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η‖ ≤
          A * (1 + |t|) ^ (-((volume : Measure ℝ).integrablePower : ℝ))) := by
  let K : ℕ := (volume : Measure ℝ).integrablePower
  let N : ℕ := (volume : Measure (EuclideanSpace ℝ (Fin n))).integrablePower
  let C : ℝ := 2 ^ (K + N) *
    (Finset.Iic (K + N, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hC : 0 ≤ C := by positivity
  let A : ℝ := C * ∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-(N : ℝ))
  have hA : 0 ≤ A := mul_nonneg hC (integral_nonneg fun _ ↦ by positivity)
  have hmain : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      (1 + |t|) ^ K * (1 + ‖y‖) ^ N * ‖φ (EuclideanSpace.consEquivL ℝ n (t, y))‖ ≤ C := by
    intro t y
    have ht_le : (1 + |t|) ^ K ≤ (1 + ‖EuclideanSpace.consEquivL ℝ n (t, y)‖) ^ K :=
      pow_le_pow_left₀ (by positivity) (by linarith [abs_fst_le_norm_consEquivL t y]) K
    have hy_le : (1 + ‖y‖) ^ N ≤ (1 + ‖EuclideanSpace.consEquivL ℝ n (t, y)‖) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [norm_snd_le_norm_consEquivL t y]) N
    have hprod_le : (1 + |t|) ^ K * (1 + ‖y‖) ^ N ≤
        (1 + ‖EuclideanSpace.consEquivL ℝ n (t, y)‖) ^ (K + N) := by
      rw [pow_add]
      exact mul_le_mul ht_le hy_le (by positivity) (by positivity)
    have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (K + N, 0))
      (k := K + N) (n := 0) le_rfl le_rfl φ (EuclideanSpace.consEquivL ℝ n (t, y))
    simp only [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_map,
      Function.comp_apply] at hsem
    exact (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans hsem
  refine ⟨C, A, hC, hA, ?_, ?_⟩
  · intro t y
    have h1 : 1 ≤ (1 + |t|) ^ K := one_le_pow₀ (by linarith [abs_nonneg t])
    have hy_pos : 0 < (1 + ‖y‖) ^ N := by positivity
    have hmul : (1 + ‖y‖) ^ N * ‖φ (EuclideanSpace.consEquivL ℝ n (t, y))‖ ≤ C :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h1)
        (norm_nonneg _)).trans (by simpa [mul_comm, mul_assoc] using hmain t y)
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hy_pos]
    simpa [mul_comm] using hmul
  · intro t η
    have h_norm_le := Real.norm_fourier_le_integral_norm
      (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η
    have h_int_pow : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖y‖) ^ (-(N : ℝ))) volume :=
      Measure.integrable_pow_neg_integrablePower volume
    have h_pt : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖sliceSchwartz t φ y‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)) * (1 + ‖y‖) ^ (-(N : ℝ)) := by
      intro y
      rw [sliceSchwartz_apply]
      have ht_pos : 0 < (1 + |t|) ^ K := by positivity
      have hy_pos : 0 < (1 + ‖y‖) ^ N := by positivity
      have hdiv : ‖φ (EuclideanSpace.consEquivL ℝ n (t, y))‖ ≤
          C / ((1 + |t|) ^ K * (1 + ‖y‖) ^ N) := by
        rw [le_div_iff₀ (mul_pos ht_pos hy_pos)]
        simpa [mul_comm] using hmain t y
      refine hdiv.trans_eq ?_
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_natCast, Real.rpow_natCast]
      ring
    have h_int_mono : ∫ y : EuclideanSpace ℝ (Fin n), ‖sliceSchwartz t φ y‖ ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          C * (1 + |t|) ^ (-(K : ℝ)) * (1 + ‖y‖) ^ (-(N : ℝ)) := by
      refine integral_mono (sliceSchwartz t φ).integrable.norm (h_int_pow.const_mul _) h_pt
    refine h_norm_le.trans (h_int_mono.trans_eq ?_)
    rw [integral_const_mul]
    dsimp only [A]
    ring

private lemma continuous_fourier_sliceSchwartz {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      𝓕 (sliceSchwartz p.1 φ : EuclideanSpace ℝ (Fin n) → ℂ) p.2) := by
  obtain ⟨C, _, _, _, hbound, _⟩ := exists_bound_sliceSchwartz φ
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      C * (1 + ‖y‖) ^ (-((volume : Measure (EuclideanSpace ℝ (Fin n))).integrablePower : ℝ)))
      volume :=
    (Measure.integrable_pow_neg_integrablePower volume).const_mul C
  simp_rw [Real.fourier_eq, sliceSchwartz_apply]
  refine continuous_of_dominated ?_ ?_ hint ?_
  · intro p
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        𝐞 (-⟪y, p.2⟫_ℝ) • φ (EuclideanSpace.consEquivL ℝ n (p.1, y))) := by
      fun_prop
    exact hc.aestronglyMeasurable
  · intro p
    refine ae_of_all _ fun y ↦ ?_
    rw [Circle.norm_smul]
    exact hbound p.1 y
  · refine ae_of_all _ fun y ↦ ?_
    fun_prop

private lemma integrable_fourier_sliceSchwartz {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) (η : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun t : ℝ ↦ 𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η) volume := by
  obtain ⟨_, A, _, _, _, hbound⟩ := exists_bound_sliceSchwartz φ
  have hint_K : Integrable (fun t : ℝ ↦
      A * (1 + |t|) ^ (-((volume : Measure ℝ).integrablePower : ℝ))) volume :=
    ((Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).const_mul A).congr
      (.of_forall fun t ↦ by dsimp only; rw [Real.norm_eq_abs])
  have hc : Continuous (fun t : ℝ ↦ 𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η) :=
    (continuous_fourier_sliceSchwartz φ).comp (f := fun t : ℝ ↦ (t, η)) (by fun_prop)
  refine hint_K.mono' hc.aestronglyMeasurable (ae_of_all _ fun t ↦ hbound t η)

private lemma memLp_fourier_sliceSchwartz {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) (η : EuclideanSpace ℝ (Fin n))
    {p : ℝ} (hp : 1 ≤ p) :
    MemLp (fun t : ℝ ↦ 𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η)
      (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hc : Continuous (fun t : ℝ ↦ 𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η) :=
    (continuous_fourier_sliceSchwartz φ).comp (f := fun t : ℝ ↦ (t, η)) (by fun_prop)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η‖ ^ p) volume :=
    (hc.norm.rpow_const (fun _ ↦ Or.inr hp0.le)).aestronglyMeasurable
  obtain ⟨_, A, _, hA, _, hbound⟩ := exists_bound_sliceSchwartz φ
  have hint_K : Integrable (fun t : ℝ ↦
      A ^ p * (1 + |t|) ^ (-((volume : Measure ℝ).integrablePower : ℝ))) volume :=
    ((Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).const_mul (A ^ p)).congr
      (.of_forall fun t ↦ by dsimp only; rw [Real.norm_eq_abs])
  have hint_p : Integrable (fun t : ℝ ↦
      ‖𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η‖ ^ p) volume := by
    refine hint_K.mono' hmeas (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hbt := (Real.rpow_le_rpow (norm_nonneg _) (hbound t η) hp0.le).trans_eq
      (Real.mul_rpow hA (Real.rpow_nonneg (by positivity) _))
    refine hbt.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA _))
    have hle1 : (1 + |t|) ^ (-((volume : Measure ℝ).integrablePower : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity), inv_le_one_iff₀]
      right
      exact Real.one_le_rpow (by linarith [abs_nonneg t]) (Nat.cast_nonneg _)
    have hpos : 0 < (1 + |t|) ^ (-((volume : Measure ℝ).integrablePower : ℝ)) := by positivity
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp
  have h1 : MemLp (fun t : ℝ ↦
      ‖𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η‖ ^ (ENNReal.ofReal p).toReal)
      (ENNReal.ofReal p / ENNReal.ofReal p) volume := by
    rwa [ENNReal.div_self hpe0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le,
      memLp_one_iff_integrable]
  exact (memLp_norm_rpow_iff hc.aestronglyMeasurable hpe0 ENNReal.ofReal_ne_top).mp h1

end SchwartzSlicing

/-! ### Section 2: Dimension Induction and Sharp Hausdorff–Young on `E` -/

section DimensionInduction

private lemma integrable_norm_rpow_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ‖f x‖ ^ r) μ := by
  have hre0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have h1 := (memLp_norm_rpow_iff hf.aestronglyMeasurable hre0 ENNReal.ofReal_ne_top).mpr hf
  rw [ENNReal.div_self hre0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le] at h1
  exact memLp_one_iff_integrable.mp h1

private theorem schwartz_rpow_integral_norm_fourier_euclidean_le (d : ℕ) {p : ℝ} (hp1 : 1 < p)
    (hp2 : p ≤ 2) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫ ξ : EuclideanSpace ℝ (Fin d),
        ‖𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      babenkoBecknerConst p ^ d *
        (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp_sub
  have hAp_pos : 0 < babenkoBecknerConst p := babenkoBecknerConst_pos hp1.le
  induction d with
  | zero =>
    have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
      have hm := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet
      have hpi : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by ext x; simp,
          volume_pi_pi]
        exact Finset.prod_eq_one fun i _ ↦ Fin.elim0 i
      simpa [hpi] using hm.symm
    have hint_eq : ∀ g : EuclideanSpace ℝ (Fin 0) → ℝ, ∫ x, g x = g 0 := fun g ↦ by
      rw [show g = fun _ ↦ g 0 from funext fun x ↦ congrArg g (Subsingleton.elim x 0),
        integral_const, Measure.real_def, huniv, ENNReal.toReal_one, one_smul]
    have hF0 : 𝓕 (φ : EuclideanSpace ℝ (Fin 0) → ℂ) 0 = φ 0 := by
      rw [Real.fourier_eq]
      have hconst : (fun v : EuclideanSpace ℝ (Fin 0) ↦ 𝐞 (-⟪v, 0⟫_ℝ) • φ v) =
          fun _ ↦ φ 0 := funext fun v ↦ by
        rw [Subsingleton.elim v 0, inner_zero_left, neg_zero, AddChar.map_zero_eq_one,
          one_smul]
      rw [hconst, integral_const, Measure.real_def, huniv, ENNReal.toReal_one, one_smul]
    simp only [hint_eq, hF0, pow_zero, one_mul, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hq0.ne', mul_one_div_cancel hp0.ne', Real.rpow_one, le_rfl]
  | succ n ih =>
    have hr1 : 1 ≤ q / p := by
      have hqp : q / p = (p - 1)⁻¹ := by
        dsimp only [q]
        field_simp [hp0.ne', hp_sub.ne']
      rw [hqp]
      exact (one_le_inv₀ hp_sub).mpr (by linarith)
    let G : ℝ → EuclideanSpace ℝ (Fin n) → ℂ :=
      fun t η ↦ 𝓕 (sliceSchwartz t φ : EuclideanSpace ℝ (Fin n) → ℂ) η
    have hG_cont : Continuous (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦ G w.1 w.2) :=
      continuous_fourier_sliceSchwartz φ
    let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun w ↦ ENNReal.ofReal (‖G w.1 w.2‖ ^ p)
    have hF_meas : Measurable F :=
      (ENNReal.continuous_ofReal.comp
        ((hG_cont.norm).rpow_const (fun _ ↦ Or.inr hp0.le))).measurable
    have hmp := EuclideanSpace.measurePreserving_consEquivL n
    have hemb := (EuclideanSpace.consEquivL ℝ n).toHomeomorph.measurableEmbedding
    have hint_phi_p : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖φ x‖ ^ p) volume :=
      integrable_norm_rpow_of_memLp hp0 (φ.memLp (ENNReal.ofReal p) volume)
    have hint_F_q : Integrable
        (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ‖𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ξ‖ ^ q) volume := by
      have hmem : MemLp (𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ)) (ENNReal.ofReal q) volume := by
        simpa only [SchwartzMap.fourier_coe] using
          (𝓕 φ).memLp (ENNReal.ofReal q) volume
      exact integrable_norm_rpow_of_memLp hq0 hmem
    have hlhs_enn : ENNReal.ofReal
        (∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          ‖𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ξ‖ ^ q) =
        ∫⁻ η : EuclideanSpace ℝ (Fin n), ∫⁻ τ : ℝ,
          ENNReal.ofReal (‖𝓕 (fun t : ℝ ↦ G t η) τ‖ ^ q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_F_q
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      rw [← hmp.lintegral_comp_emb hemb]
      rw [Measure.volume_eq_prod, lintegral_prod_symm]
      · refine lintegral_congr fun η ↦ lintegral_congr fun τ ↦ ?_
        dsimp only [Function.comp_apply, G]
        rw [fourier_consEquivL φ τ η]
      · have hc : Continuous (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦
            ENNReal.ofReal
              (‖𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
                (EuclideanSpace.consEquivL ℝ n w)‖ ^ q)) := by
          have hf_cont : Continuous (𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ)) :=
            φ.integrable.continuous_fourier
          exact ENNReal.continuous_ofReal.comp
            (((hf_cont.comp (EuclideanSpace.consEquivL ℝ n).continuous).norm).rpow_const
              (fun _ ↦ Or.inr hq0.le))
        exact hc.aemeasurable
    have hrhs_enn : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin (n + 1)), ‖φ x‖ ^ p) =
        ∫⁻ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖sliceSchwartz t φ y‖ ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_phi_p
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      rw [← hmp.lintegral_comp_emb hemb, Measure.volume_eq_prod, lintegral_prod]
      · rfl
      · have hc : Continuous (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦
            ENNReal.ofReal (‖φ (EuclideanSpace.consEquivL ℝ n w)‖ ^ p)) :=
          ENNReal.continuous_ofReal.comp
            (((φ.continuous.comp (EuclideanSpace.consEquivL ℝ n).continuous).norm).rpow_const
              (fun _ ↦ Or.inr hp0.le))
        exact hc.aemeasurable
    have hslice_eta : ∀ η : EuclideanSpace ℝ (Fin n),
        ∫⁻ τ : ℝ, ENNReal.ofReal (‖𝓕 (fun t : ℝ ↦ G t η) τ‖ ^ q) ≤
          ENNReal.ofReal (babenkoBecknerConst p) ^ q *
            (∫⁻ t : ℝ, F (t, η)) ^ (q / p) := fun η ↦ by
      have hg_int : Integrable (fun t : ℝ ↦ G t η) volume :=
        integrable_fourier_sliceSchwartz φ η
      have hg_mem : MemLp (fun t : ℝ ↦ G t η) (ENNReal.ofReal p) volume :=
        memLp_fourier_sliceSchwartz φ η hp1.le
      have hpe1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
      have hpe2 : ENNReal.ofReal p ≤ 2 := ENNReal.ofReal_le_ofNat.mpr hp2
      have hconj_eq : (ENNReal.ofReal p).conjExponent = ENNReal.ofReal q := by
        have h1 : 1 < ENNReal.ofReal p := by
          simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
        have hpc : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p).conjExponent :=
          ENNReal.HolderConjugate.conjExponent hpe1
        have htop : (ENNReal.ofReal p).conjExponent ≠ ∞ :=
          ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ _).mpr h1).ne
        have htr := (hpc.toReal (by rwa [ENNReal.toReal_ofReal hp0.le])).conjugate_eq
        rw [ENNReal.toReal_ofReal hp0.le] at htr
        rw [← ENNReal.ofReal_toReal htop, htr]
      have hF_mem_q : MemLp (𝓕 (fun t : ℝ ↦ G t η)) (ENNReal.ofReal q) volume := by
        rw [← hconj_eq]
        exact hg_int.memLp_fourier hg_mem hpe1 hpe2
      have hF_int_q : Integrable (fun τ : ℝ ↦ ‖𝓕 (fun t : ℝ ↦ G t η) τ‖ ^ q) volume :=
        integrable_norm_rpow_of_memLp hq0 hF_mem_q
      have hg_int_p : Integrable (fun t : ℝ ↦ ‖G t η‖ ^ p) volume :=
        integrable_norm_rpow_of_memLp hp0 hg_mem
      have h1d := hg_int.rpow_integral_norm_fourier_le_babenkoBeckner hp1 hp2 hg_mem
      have h1d_pow : ∫ τ : ℝ, ‖𝓕 (fun t : ℝ ↦ G t η) τ‖ ^ q ≤
          babenkoBecknerConst p ^ q * (∫ t : ℝ, ‖G t η‖ ^ p) ^ (q / p) := by
        have hnonneg_L : 0 ≤ (∫ τ : ℝ, ‖𝓕 (fun t : ℝ ↦ G t η) τ‖ ^ q) ^ (1 / q) :=
          Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
        have hpow := Real.rpow_le_rpow hnonneg_L h1d hq0.le
        rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one,
          Real.mul_rpow hAp_pos.le (Real.rpow_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_eq_div] at hpow
        exact hpow
      rw [← ofReal_integral_eq_lintegral_ofReal hF_int_q
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine (ENNReal.ofReal_le_ofReal h1d_pow).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hAp_pos.le _),
        ← ENNReal.ofReal_rpow_of_nonneg hAp_pos.le hq0.le,
        ← ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (div_pos hq0 hp0).le,
        ofReal_integral_eq_lintegral_ofReal hg_int_p
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hmink := lintegral_rpow_lintegral_le (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hr1 hF_meas
    have hslice_t : ∀ t : ℝ,
        (∫⁻ η : EuclideanSpace ℝ (Fin n), F (t, η) ^ (q / p)) ^ (1 / (q / p)) ≤
          ENNReal.ofReal (babenkoBecknerConst p) ^ (n * p) *
            ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖sliceSchwartz t φ y‖ ^ p) := by
      intro t
      have hih := ih (sliceSchwartz t φ)
      have hpow_ih : ((∫ η : EuclideanSpace ℝ (Fin n), ‖G t η‖ ^ q) ^ (1 / q)) ^ p ≤
          (babenkoBecknerConst p ^ n) ^ p *
            ∫ y : EuclideanSpace ℝ (Fin n), ‖sliceSchwartz t φ y‖ ^ p := by
        have hnonneg_L : 0 ≤ (∫ η : EuclideanSpace ℝ (Fin n), ‖G t η‖ ^ q) ^ (1 / q) :=
          Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
        have hnonneg_R : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖sliceSchwartz t φ y‖ ^ p :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
        calc ((∫ η : EuclideanSpace ℝ (Fin n), ‖G t η‖ ^ q) ^ (1 / q)) ^ p
            ≤ (babenkoBecknerConst p ^ n *
                (∫ y : EuclideanSpace ℝ (Fin n), ‖sliceSchwartz t φ y‖ ^ p) ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow hnonneg_L hih hp0.le
          _ = (babenkoBecknerConst p ^ n) ^ p *
                ∫ y : EuclideanSpace ℝ (Fin n), ‖sliceSchwartz t φ y‖ ^ p := by
              rw [Real.mul_rpow (pow_nonneg hAp_pos.le _) (Real.rpow_nonneg hnonneg_R _),
                ← Real.rpow_mul hnonneg_R, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hG_mem_q : MemLp (fun η ↦ G t η) (ENNReal.ofReal q) volume := by
        simpa only [G, SchwartzMap.fourier_coe] using
          (𝓕 (sliceSchwartz t φ)).memLp (ENNReal.ofReal q) volume
      have hG_int_q : Integrable (fun η ↦ ‖G t η‖ ^ q) volume :=
        integrable_norm_rpow_of_memLp hq0 hG_mem_q
      have hsl_int_p : Integrable
          (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖sliceSchwartz t φ y‖ ^ p) volume :=
        integrable_norm_rpow_of_memLp hp0 ((sliceSchwartz t φ).memLp (ENNReal.ofReal p) volume)
      have hlhs_eq : (∫⁻ η : EuclideanSpace ℝ (Fin n), F (t, η) ^ (q / p)) ^ (1 / (q / p)) =
          ENNReal.ofReal (((∫ η : EuclideanSpace ℝ (Fin n), ‖G t η‖ ^ q) ^ (1 / q)) ^ p) := by
        have hF_rpow : ∀ η, F (t, η) ^ (q / p) = ENNReal.ofReal (‖G t η‖ ^ q) := fun η ↦ by
          dsimp only [F]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (div_pos hq0 hp0).le,
            ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne']
        simp_rw [hF_rpow]
        have hG_nonneg : 0 ≤ ∫ η : EuclideanSpace ℝ (Fin n), ‖G t η‖ ^ q :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
        rw [← ofReal_integral_eq_lintegral_ofReal hG_int_q
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg hG_nonneg (one_div_nonneg.mpr (div_pos hq0 hp0).le),
          ← Real.rpow_mul hG_nonneg,
          show (1 / (q / p) : ℝ) = (1 / q) * p by field_simp [hq0.ne', hp0.ne'],
          Real.rpow_mul hG_nonneg]
      rw [hlhs_eq]
      refine (ENNReal.ofReal_le_ofReal hpow_ih).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hAp_pos.le _) _),
        ofReal_integral_eq_lintegral_ofReal hsl_int_p
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hAp_pos.le _) hp0.le,
        ENNReal.ofReal_pow hAp_pos.le,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (n : ℝ) * (p : ℝ) = (n * p : ℝ) by rfl]
    have hlhs_rpow : (ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        ‖𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ξ‖ ^ q)) ^ (1 / q) ≤
        ENNReal.ofReal (babenkoBecknerConst p) ^ (n + 1 : ℕ) *
          (ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin (n + 1)), ‖φ x‖ ^ p)) ^ (1 / p) := by
      have hstep1 : ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          ‖𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ξ‖ ^ q) ≤
          ENNReal.ofReal (babenkoBecknerConst p) ^ q *
            ∫⁻ η : EuclideanSpace ℝ (Fin n), (∫⁻ t : ℝ, F (t, η)) ^ (q / p) := by
        rw [hlhs_enn, ← lintegral_const_mul _ (((hF_meas.lintegral_prod_left').pow_const (q / p)))]
        exact lintegral_mono hslice_eta
      have hstep2 : (ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          ‖𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ξ‖ ^ q)) ^ (1 / q) ≤
          ENNReal.ofReal (babenkoBecknerConst p) *
            (∫⁻ η : EuclideanSpace ℝ (Fin n), (∫⁻ t : ℝ, F (t, η)) ^ (q / p)) ^ (1 / q) := by
        refine (ENNReal.rpow_le_rpow hstep1 (one_div_nonneg.mpr hq0.le)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      have hstep3 : (∫⁻ η : EuclideanSpace ℝ (Fin n),
          (∫⁻ t : ℝ, F (t, η)) ^ (q / p)) ^ (1 / q) ≤
          ENNReal.ofReal (babenkoBecknerConst p) ^ n *
            (ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin (n + 1)), ‖φ x‖ ^ p)) ^ (1 / p) := by
        have hmink_p :
            ((∫⁻ η : EuclideanSpace ℝ (Fin n),
                (∫⁻ t : ℝ, F (t, η)) ^ (q / p)) ^ (1 / (q / p))) ^ (1 / p) ≤
              (∫⁻ t : ℝ, (∫⁻ η : EuclideanSpace ℝ (Fin n),
                F (t, η) ^ (q / p)) ^ (1 / (q / p))) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hmink (one_div_nonneg.mpr hp0.le)
        rw [← ENNReal.rpow_mul,
          show (1 / (q / p)) * (1 / p) = 1 / q by field_simp [hq0.ne', hp0.ne']] at hmink_p
        refine hmink_p.trans ?_
        have h_int_mono : ∫⁻ t : ℝ, (∫⁻ η : EuclideanSpace ℝ (Fin n),
            F (t, η) ^ (q / p)) ^ (1 / (q / p)) ≤
            ENNReal.ofReal (babenkoBecknerConst p) ^ (n * p) *
              ∫⁻ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin n),
                ENNReal.ofReal (‖sliceSchwartz t φ y‖ ^ p) := by
          have hm_rhs : Measurable (fun t : ℝ ↦
              ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖sliceSchwartz t φ y‖ ^ p)) := by
            have hm_pair : Measurable (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦
                ENNReal.ofReal (‖sliceSchwartz w.1 φ w.2‖ ^ p)) := by
              have hc : Continuous (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦
                  ENNReal.ofReal (‖φ (EuclideanSpace.consEquivL ℝ n w)‖ ^ p)) :=
                ENNReal.continuous_ofReal.comp
                  (((φ.continuous.comp (EuclideanSpace.consEquivL ℝ n).continuous).norm).rpow_const
                    (fun _ ↦ Or.inr hp0.le))
              exact hc.measurable
            exact hm_pair.lintegral_prod_right'
          rw [← lintegral_const_mul _ hm_rhs]
          exact lintegral_mono hslice_t
        refine (ENNReal.rpow_le_rpow h_int_mono (one_div_nonneg.mpr hp0.le)).trans_eq ?_
        rw [← hrhs_enn, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
          ← ENNReal.rpow_mul, show ((n : ℝ) * p) * (1 / p) = n by
            field_simp [hp0.ne'],
          ENNReal.rpow_natCast]
      refine hstep2.trans ((mul_le_mul_right hstep3 _).trans_eq ?_)
      rw [← mul_assoc, ← pow_succ']
    have hlhs_ofReal : (ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        ‖𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ξ‖ ^ q)) ^ (1 / q) =
        ENNReal.ofReal ((∫ ξ : EuclideanSpace ℝ (Fin (n + 1)),
          ‖𝓕 (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) ξ‖ ^ q) ^ (1 / q)) :=
      ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (one_div_nonneg.mpr hq0.le)
    have hrhs_ofReal : ENNReal.ofReal (babenkoBecknerConst p) ^ (n + 1 : ℕ) *
        (ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin (n + 1)), ‖φ x‖ ^ p)) ^ (1 / p) =
        ENNReal.ofReal (babenkoBecknerConst p ^ (n + 1) *
          (∫ x : EuclideanSpace ℝ (Fin (n + 1)), ‖φ x‖ ^ p) ^ (1 / p)) := by
      rw [← ENNReal.ofReal_pow hAp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (one_div_nonneg.mpr hp0.le),
        ← ENNReal.ofReal_mul (pow_nonneg hAp_pos.le _)]
    rw [hlhs_ofReal, hrhs_ofReal] at hlhs_rpow
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hAp_pos.le _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))).mp
      hlhs_rpow

private theorem schwartz_rpow_integral_norm_fourier_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (φ : 𝓢(E, ℂ)) :
    (∫ ξ : E, ‖𝓕 (φ : E → ℂ) ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      babenkoBecknerConst p ^ Module.finrank ℝ E * (∫ x : E, ‖φ x‖ ^ p) ^ (1 / p) := by
  let d := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv φ
  have hmp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have hemb : MeasurableEmbedding ⇑e.symm.toHomeomorph := e.symm.toHomeomorph.measurableEmbedding
  have hL : ∫ ξ : E, ‖𝓕 (φ : E → ℂ) ξ‖ ^ (p / (p - 1)) =
      ∫ η : EuclideanSpace ℝ (Fin d), ‖𝓕 (ψ : EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ (p / (p - 1)) := by
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    have hcomp : (ψ : EuclideanSpace ℝ (Fin d) → ℂ) =
        (φ : E → ℂ) ∘ (e.symm : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E) := rfl
    rw [hcomp, Real.fourier_comp_linearIsometry e.symm (φ : E → ℂ) η]
  have hR : ∫ x : E, ‖φ x‖ ^ p = ∫ y : EuclideanSpace ℝ (Fin d), ‖ψ y‖ ^ p := by
    rw [← hmp.integral_comp hemb]
    rfl
  rw [hL, hR]
  exact schwartz_rpow_integral_norm_fourier_euclidean_le d hp1 hp2 ψ

private lemma conjExponent_data {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    p.conjExponent ≠ 0 ∧ p.conjExponent ≠ ∞ ∧
      p.conjExponent.toReal = p.toReal / (p.toReal - 1) := by
  have hpq : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  have hp_real_gt1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  exact ⟨ENNReal.HolderConjugate.ne_zero p.conjExponent p,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p).mpr hp1).ne,
    (Real.holderConjugate_iff_eq_conjExponent hp_real_gt1).mp (hpq.toReal hp_real_gt1)⟩

private lemma lp_norm_eq_rpow_integral {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    (u : Lp ℂ q μ) {g : E → ℂ} (hgu : (u : E → ℂ) =ᵐ[μ] g) :
    ‖u‖ = (∫ x : E, ‖g x‖ ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpow := Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top u
  rw [integral_congr_ae (hgu.mono fun x hx ↦ by rw [hx])] at hpow
  have hrp := congrArg (fun x : ℝ ↦ x ^ (1 / q.toReal)) hpow
  rw [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hqr.ne', Real.rpow_one] at hrp
  exact hrp.symm

/-- **Beckner's Sharp Multidimensional Hausdorff–Young Inequality on `L^p(E)`**: for every
finite-dimensional real inner product space `E`, `1 ≤ p ≤ 2`, and `f ∈ L^p(E, ℂ)`,
`‖fourierTransformLp E p hp₂ f‖ ≤ babenkoBecknerConst p.toReal ^ Module.finrank ℝ E * ‖f‖`. -/
theorem norm_fourierTransformLp_le_babenkoBeckner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure E)) :
    ‖fourierTransformLp E p hp₂ f‖ ≤ babenkoBecknerConst p.toReal ^ Module.finrank ℝ E * ‖f‖ := by
  rcases hp.out.eq_or_lt with rfl | hp1
  · simp only [ENNReal.toReal_one, babenkoBecknerConst_one, one_pow, one_mul]
    exact (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_fourierTransformLp_le hp₂))
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real_gt1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  have hp_real_le2 : p.toReal ≤ 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp₂
  obtain ⟨hq_pos, hq_top, hq_real⟩ := conjExponent_data hp1 hp_top
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) hp_top).induction (fun v hv ↦ ?_)
    (isClosed_le (by fun_prop) (by fun_prop)) f
  rcases hv with ⟨φ, rfl⟩
  simp only [SchwartzMap.toLpCLM_apply, fourierTransformLp_toLp_schwartz hp₂ φ]
  have hF_ae : ((𝓕 φ).toLp p.conjExponent volume : E → ℂ) =ᵐ[volume] 𝓕 (φ : E → ℂ) :=
    (SchwartzMap.coeFn_toLp (𝓕 φ) p.conjExponent volume).trans
      (ae_of_all _ fun ξ ↦ congrFun (SchwartzMap.fourier_coe φ) ξ)
  rw [lp_norm_eq_rpow_integral hq_pos hq_top _ hF_ae,
    lp_norm_eq_rpow_integral (zero_lt_one.trans hp1).ne' hp_top _
      (SchwartzMap.coeFn_toLp φ p volume),
    hq_real]
  exact schwartz_rpow_integral_norm_fourier_le hp_real_gt1 hp_real_le2 φ

/-- **Beckner's Sharp Multidimensional Hausdorff–Young Inequality on `L^p(ℝ^d)`**: for every
`d : ℕ`, `1 ≤ p ≤ 2`, and `f ∈ L^p(EuclideanSpace ℝ (Fin d), ℂ)`,
`‖fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ f‖ ≤ babenkoBecknerConst p.toReal ^ d * ‖f‖`.
-/
theorem norm_fourierTransformLp_euclidean_le_babenkoBeckner (d : ℕ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ f‖ ≤
      babenkoBecknerConst p.toReal ^ d * ‖f‖ := by
  simpa only [finrank_euclideanSpace_fin] using norm_fourierTransformLp_le_babenkoBeckner hp₂ f

/-- **Extended `eLpNorm` form of Beckner's Sharp Multidimensional Hausdorff–Young Inequality on
`L^p(E)`**: for `1 ≤ p ≤ 2` and `f ∈ L^p(E, ℂ)`,
`eLpNorm (fourierTransformLp E p hp₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal (...) * eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformLp_le_babenkoBeckner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure E)) :
    eLpNorm (fourierTransformLp E p hp₂ f) p.conjExponent volume ≤
      ENNReal.ofReal (babenkoBecknerConst p.toReal ^ Module.finrank ℝ E) * eLpNorm f p volume := by
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real_ge1 : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp.out
  have hC_nn : 0 ≤ babenkoBecknerConst p.toReal ^ Module.finrank ℝ E :=
    pow_nonneg (babenkoBecknerConst_pos hp_real_ge1).le _
  have hnorm := norm_fourierTransformLp_le_babenkoBeckner hp₂ f
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  have h_rhs_ne : ENNReal.ofReal (babenkoBecknerConst p.toReal ^ Module.finrank ℝ E) *
      eLpNorm f p volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  refine (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) h_rhs_ne).mp ?_
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] using hnorm

/-- **Sharp `eLpNorm` Hausdorff–Young Inequality on `L¹(E) ∩ L^p(E)`**: for every `1 ≤ p ≤ 2` and
`f ∈ L¹(E, ℂ)`, `eLpNorm (𝓕 f) p.conjExponent volume` is bounded by
`ENNReal.ofReal (babenkoBecknerConst p.toReal ^ finrank ℝ E) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_fourier_le_babenkoBeckner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf₁ : Integrable f volume) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 f) p.conjExponent volume ≤
      ENNReal.ofReal (babenkoBecknerConst p.toReal ^ Module.finrank ℝ E) * eLpNorm f p volume := by
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real_ge1 : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp₁
  have hC_pos : 0 < babenkoBecknerConst p.toReal ^ Module.finrank ℝ E :=
    pow_pos (babenkoBecknerConst_pos hp_real_ge1) _
  rcases eq_or_ne (eLpNorm f p volume) ⊤ with htop | hne
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  have hfp : MemLp f p volume := lt_top_iff_ne_top.mpr hne
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  have hlp := eLpNorm_fourierTransformLp_le_babenkoBeckner hp₂ (hfp.toLp f)
  rwa [eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp₂ hf₁ hfp),
    eLpNorm_congr_ae hfp.coeFn_toLp] at hlp

/-- **Beckner's Sharp Multidimensional Hausdorff–Young Inequality on `L¹(E) ∩ L^p(E)`**:
for `1 < p ≤ 2` and `f ∈ L¹(E, ℂ) ∩ L^p(E, ℂ)`, the `L^{p'}` norm of `𝓕 f` is bounded by
`babenkoBecknerConst p ^ Module.finrank ℝ E * (∫ x : E, ‖f x‖ ^ p) ^ (1 / p)`. -/
theorem Integrable.rpow_integral_norm_fourier_le_babenkoBeckner_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {f : E → ℂ} (hf₁ : Integrable f volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∫ ξ : E, ‖𝓕 f ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      babenkoBecknerConst p ^ Module.finrank ℝ E * (∫ x : E, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set pe : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ pe) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have hpe_gt1 : 1 < pe := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
  have hpe2 : pe ≤ 2 := ENNReal.ofReal_le_ofNat.mpr hp2
  obtain ⟨hq_pos, hq_top, hq_real⟩ := conjExponent_data hpe_gt1 ENNReal.ofReal_ne_top
  have : Fact (1 ≤ pe.conjExponent) := ⟨ENNReal.HolderConjugate.one_le pe.conjExponent pe⟩
  have hbound := norm_fourierTransformLp_le_babenkoBeckner hpe2 (hfp.toLp f)
  rwa [lp_norm_eq_rpow_integral hq_pos hq_top _ (fourierTransformLp_eq_fourier_ae hpe2 hf₁ hfp),
    lp_norm_eq_rpow_integral (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top _ hfp.coeFn_toLp, hq_real, ENNReal.toReal_ofReal hp0.le] at hbound

/-- **Beckner's Sharp Multidimensional Hausdorff–Young Inequality (`HolderConjugate` form)**:
for `1 < p ≤ 2`, `p.HolderConjugate q`, and `f ∈ L¹(E, ℂ) ∩ L^p(E, ℂ)`,
`(∫ ξ : E, ‖𝓕 f ξ‖ ^ q) ^ (1 / q) ≤`
`babenkoBecknerConst p ^ Module.finrank ℝ E * (∫ x : E, ‖f x‖ ^ p) ^ (1 / p)`. -/
theorem Integrable.rpow_integral_norm_fourier_le_of_holderConjugate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) {f : E → ℂ} (hf₁ : Integrable f volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∫ ξ : E, ‖𝓕 f ξ‖ ^ q) ^ (1 / q) ≤
      babenkoBecknerConst p ^ Module.finrank ℝ E * (∫ x : E, ‖f x‖ ^ p) ^ (1 / p) := by
  have hq : q = p / (p - 1) := (Real.holderConjugate_iff_eq_conjExponent hp1).mp hpq
  rw [hq]
  exact hf₁.rpow_integral_norm_fourier_le_babenkoBeckner_innerProductSpace hp1 hp2 hfp

end DimensionInduction

/-! ### Section 3: Multidimensional Self-Dual Gaussian Extremizer and Exact Operator Norm -/

section GaussianExtremizer

/-- The normalized self-dual Gaussian $x \mapsto e^{-\pi \|x\|^2}$ on a seminormed additive group
`E`. -/
@[expose]
def gaussianPiInnerProduct {E : Type*} [SeminormedAddCommGroup E] (x : E) : ℂ :=
  Complex.exp (-(Real.pi * ‖x‖ ^ 2 : ℝ))

/-- Definitional unfolding of `MeasureTheory.gaussianPiInnerProduct` as a function. -/
theorem gaussianPiInnerProduct_def {E : Type*} [SeminormedAddCommGroup E] :
    (gaussianPiInnerProduct : E → ℂ) = fun x ↦ Complex.exp (-(Real.pi * ‖x‖ ^ 2 : ℝ)) :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.gaussianPiInnerProduct`. -/
theorem gaussianPiInnerProduct_apply {E : Type*} [SeminormedAddCommGroup E]
    (x : E) : gaussianPiInnerProduct x = Complex.exp (-(Real.pi * ‖x‖ ^ 2 : ℝ)) :=
  rfl

/-- Real-exponential representation of `MeasureTheory.gaussianPiInnerProduct`. -/
theorem gaussianPiInnerProduct_eq_ofReal {E : Type*}
    [SeminormedAddCommGroup E] (x : E) :
    gaussianPiInnerProduct x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) := by
  rw [gaussianPiInnerProduct_apply, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Continuity of `MeasureTheory.gaussianPiInnerProduct`. -/
@[fun_prop]
theorem continuous_gaussianPiInnerProduct {E : Type*}
    [SeminormedAddCommGroup E] :
    Continuous (gaussianPiInnerProduct : E → ℂ) := by
  rw [gaussianPiInnerProduct_def]
  fun_prop

/-- Integrability of `MeasureTheory.gaussianPiInnerProduct` on any finite-dimensional real inner
product space. -/
theorem integrable_gaussianPiInnerProduct {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Integrable (gaussianPiInnerProduct : E → ℂ) volume := by
  have hg : (gaussianPiInnerProduct : E → ℂ) =
      (SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) Real.pi_pos : E → ℂ) := by
    ext x
    rw [gaussianPiInnerProduct_apply, SchwartzMap.gaussian_apply]
    congr 1
    push_cast
    ring
  rw [hg]
  exact (SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) Real.pi_pos).integrable

/-- `L^p` membership of `MeasureTheory.gaussianPiInnerProduct` for every `p : ℝ≥0∞`. -/
theorem memLp_gaussianPiInnerProduct {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} :
    MemLp (gaussianPiInnerProduct : E → ℂ) p volume := by
  have hg : (gaussianPiInnerProduct : E → ℂ) =
      (SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) Real.pi_pos : E → ℂ) := by
    ext x
    rw [gaussianPiInnerProduct_apply, SchwartzMap.gaussian_apply]
    congr 1
    push_cast
    ring
  rw [hg]
  exact (SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) Real.pi_pos).memLp p volume

/-- Self-duality of `MeasureTheory.gaussianPiInnerProduct` under the Fourier transform on any
finite-dimensional real inner product space `E`:
`𝓕 (gaussianPiInnerProduct : E → ℂ) = gaussianPiInnerProduct`. -/
@[simp, grind =]
theorem fourier_gaussianPiInnerProduct {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    𝓕 (gaussianPiInnerProduct : E → ℂ) = gaussianPiInnerProduct := by
  ext w
  have hb : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  have hg := fourier_gaussian_innerProductSpace (V := E) hb w
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (fun v : E ↦ Complex.exp (-(Real.pi : ℂ) * ‖v‖ ^ 2)) =
      (gaussianPiInnerProduct : E → ℂ) from funext fun v ↦ by
    rw [gaussianPiInnerProduct_apply]; congr 1; push_cast; ring] at hg
  rw [hg, div_self hpi, Complex.one_cpow, one_mul]
  rw [gaussianPiInnerProduct_apply]
  congr 1
  push_cast
  field_simp [hpi]

/-- Exact $L^r(E)$ norm of `gaussianPiInnerProduct` for `r > 0`:
`(∫ x : E, ‖gaussianPiInnerProduct x‖ ^ r) ^ (1 / r) = r ^ (-(Module.finrank ℝ E : ℝ) / (2 * r))`.
-/
theorem rpow_integral_norm_gaussianPiInnerProduct_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : 0 < r) :
    (∫ x : E, ‖gaussianPiInnerProduct x‖ ^ r) ^ (1 / r) =
      r ^ (-(Module.finrank ℝ E : ℝ) / (2 * r)) := by
  have hint : ∫ x : E, ‖gaussianPiInnerProduct x‖ ^ r =
      r ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [show (fun x : E ↦ ‖gaussianPiInnerProduct x‖ ^ r) =
        fun x ↦ Real.exp (-(r * Real.pi) * ‖x‖ ^ 2) from funext fun x ↦ by
      rw [gaussianPiInnerProduct_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 1
      ring]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := r * Real.pi)
        (mul_pos hr Real.pi_pos),
      show Real.pi / (r * Real.pi) = r⁻¹ by field_simp [Real.pi_ne_zero],
      ← Real.rpow_neg_one, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hint, ← Real.rpow_mul hr.le]
  congr 1
  ring

/-- **Multidimensional Gaussian Extremizer**: for every finite-dimensional real inner
product space `E` and `1 < p`, `gaussianPiInnerProduct` attains equality in Beckner's sharp
Hausdorff–Young inequality with strictly positive `L^p(E)` norm. -/
theorem rpow_integral_norm_fourier_gaussianPiInnerProduct_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp1 : 1 < p) :
    (∫ ξ : E, ‖𝓕 (gaussianPiInnerProduct : E → ℂ) ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) =
        babenkoBecknerConst p ^ Module.finrank ℝ E *
          (∫ x : E, ‖gaussianPiInnerProduct x‖ ^ p) ^ (1 / p) ∧
      0 < (∫ x : E, ‖gaussianPiInnerProduct x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ := p / (p - 1)
  have hp'0 : 0 < p' := div_pos hp0 (sub_pos.mpr hp1)
  rw [fourier_gaussianPiInnerProduct, rpow_integral_norm_gaussianPiInnerProduct_eq hp'0,
    rpow_integral_norm_gaussianPiInnerProduct_eq hp0]
  refine ⟨?_, Real.rpow_pos_of_pos hp0 _⟩
  obtain ⟨h1d, _⟩ := rpow_integral_norm_fourier_gaussianPi_eq hp1
  rw [fourier_gaussianPi, rpow_integral_norm_gaussianPi_eq hp'0,
    rpow_integral_norm_gaussianPi_eq hp0] at h1d
  have hpow := congrArg (fun x : ℝ ↦ x ^ Module.finrank ℝ E) h1d
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp'0.le,
    ← Real.rpow_natCast (p ^ (-(1 / (2 * p)))), ← Real.rpow_mul hp0.le] at hpow
  simpa only [show -(1 / (2 * p')) * (Module.finrank ℝ E : ℝ) =
      -(Module.finrank ℝ E : ℝ) / (2 * p') by ring,
    show -(1 / (2 * p)) * (Module.finrank ℝ E : ℝ) =
      -(Module.finrank ℝ E : ℝ) / (2 * p) by ring] using hpow

/-- **Exact Operator Norm of `fourierTransformLp E p hp₂`**: for every finite-dimensional real inner
product space `E` and every `1 ≤ p ≤ 2`,
`‖fourierTransformLp E p hp₂‖ = babenkoBecknerConst p.toReal ^ Module.finrank ℝ E`. -/
theorem opNorm_fourierTransformLp_eq_babenkoBeckner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ‖fourierTransformLp E p hp₂‖ = babenkoBecknerConst p.toReal ^ Module.finrank ℝ E := by
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp1_real : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp.out
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _
    (pow_nonneg (babenkoBecknerConst_pos hp1_real).le _)
    (norm_fourierTransformLp_le_babenkoBeckner hp₂)) ?_
  have hg1 : Integrable (gaussianPiInnerProduct : E → ℂ) volume :=
    integrable_gaussianPiInnerProduct
  have hgp : MemLp (gaussianPiInnerProduct : E → ℂ) p volume :=
    memLp_gaussianPiInnerProduct
  let f := hgp.toLp (gaussianPiInnerProduct : E → ℂ)
  have hbound := ContinuousLinearMap.le_opNorm (fourierTransformLp E p hp₂) f
  rcases hp.out.eq_or_lt with rfl | hp1
  · simp only [ENNReal.toReal_one, babenkoBecknerConst_one, one_pow]
    have hf1 : ‖f‖ = 1 := by
      rw [lp_norm_eq_rpow_integral one_ne_zero ENNReal.one_ne_top f hgp.coeFn_toLp,
        ENNReal.toReal_one, rpow_integral_norm_gaussianPiInnerProduct_eq zero_lt_one]
      norm_num
    have hFf : ‖fourierTransformLp E 1 hp₂ f‖ = 1 := by
      rw [Lp.norm_def, eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp₂ hg1 hgp),
        show (1 : ℝ≥0∞).conjExponent = ∞ from
          ENNReal.HolderConjugate.conjExponent_eq (h := .one_top),
        fourier_gaussianPiInnerProduct,
        eLpNorm_exponent_top continuous_gaussianPiInnerProduct.aestronglyMeasurable]
      have hle_top : eLpNormEssSup (gaussianPiInnerProduct : E → ℂ) volume ≤ 1 :=
        (eLpNormEssSup_le_of_ae_bound (C := 1) (ae_of_all _ fun x ↦ by
          rw [gaussianPiInnerProduct_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          nlinarith [Real.pi_pos, sq_nonneg ‖x‖])).trans_eq ENNReal.ofReal_one
      have hge_top : 1 ≤ eLpNormEssSup (gaussianPiInnerProduct : E → ℂ) volume := by
        by_contra hlt
        push Not at hlt
        let c := (eLpNormEssSup (gaussianPiInnerProduct : E → ℂ) volume).toReal
        have hc_lt : c < 1 := by
          simpa only [c, ENNReal.toReal_one] using
            ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
        have hsub : {x : E | c < ‖gaussianPiInnerProduct x‖} ⊆
            {x : E | ¬ ‖gaussianPiInnerProduct x‖ₑ ≤
              eLpNormEssSup (gaussianPiInnerProduct : E → ℂ) volume} := fun x hx hle_e ↦ by
          have hle_r := ENNReal.toReal_mono (hlt.trans ENNReal.one_lt_top).ne hle_e
          rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle_r
          exact hx.not_ge hle_r
        exact ((isOpen_lt continuous_const continuous_gaussianPiInnerProduct.norm).measure_pos
          volume ⟨0, by simpa [gaussianPiInnerProduct_apply] using hc_lt⟩).ne'
          (measure_mono_null hsub
            (ae_iff.mp (ae_le_eLpNormEssSup (f := (gaussianPiInnerProduct : E → ℂ))
              (μ := volume))))
      rw [le_antisymm hle_top hge_top, ENNReal.toReal_one]
    rwa [hf1, hFf, mul_one] at hbound
  · have hp_real_gt1 : 1 < p.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
    obtain ⟨hq_pos, hq_top, hq_real⟩ := conjExponent_data hp1 hp_top
    have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
    rw [lp_norm_eq_rpow_integral hq_pos hq_top _ (fourierTransformLp_eq_fourier_ae hp₂ hg1 hgp),
      lp_norm_eq_rpow_integral (zero_lt_one.trans hp1).ne' hp_top _ hgp.coeFn_toLp, hq_real]
      at hbound
    obtain ⟨heq, hpos⟩ := rpow_integral_norm_fourier_gaussianPiInnerProduct_eq (E := E) hp_real_gt1
    rw [heq] at hbound
    exact le_of_mul_le_mul_right hbound hpos

end GaussianExtremizer

end MeasureTheory
