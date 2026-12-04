/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.Basic
public import PaperLib.Analysis.PolydiscDirichletSpace.Interpolation
public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicAlgebra

import PaperLib.Analysis.PolydiscDirichletSpace.WeightedBergman
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Bounded $H^\infty(\mathbb{D}^n)$ Multipliers on Polydisc Dirichlet Spaces

This module proves that every bounded holomorphic function $h \in H^\infty(\mathbb{D}^n)$
(`HInftyAlg (unitPolydisc n)`) acts as a bounded linear multiplication operator on
`Complex.PolydiscDirichletSpace α` whenever `∀ i, α i ≤ 0`:

1. **Multiplier norm bound**: `Complex.PolydiscDirichletSpace.exists_multiplier_bound_of_nonpos`.
2. **Multiplier element and operator**: `Complex.PolydiscDirichletSpace.mulHInfinity`,
   `mulHInfinity_apply_of_mem`, `multiplierCLM`, and `multiplierCLM_apply_of_mem`.

## Main declarations

* `Complex.PolydiscDirichletSpace.exists_multiplier_bound_of_nonpos`
* `Complex.PolydiscDirichletSpace.mulHInfinity`
* `Complex.PolydiscDirichletSpace.mulHInfinity_apply_of_mem`
* `Complex.PolydiscDirichletSpace.multiplierCLM`
* `Complex.PolydiscDirichletSpace.multiplierCLM_apply_of_mem`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex.PolydiscDirichletSpace

open Complex
open PaperLib.Analysis.PolydiscDirichletSpace (SatisfiesPolydiscDirichletBound)

private def nonposCoordMeasure (a : ℝ) : Measure ℂ :=
  if a < 0 then weightedDiskProbMeasure (-a - 1)
  else
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    (AddCircle.haarAddCircle (T := (1 : ℝ))).map PolydiscHardyCore.circleChar

private lemma isProbabilityMeasure_nonposCoordMeasure {a : ℝ} (_ : a ≤ 0) :
    IsProbabilityMeasure (nonposCoordMeasure a) := by
  dsimp only [nonposCoordMeasure]
  split_ifs with hlt
  · exact isProbabilityMeasure_weightedDiskProbMeasure (by linarith)
  · let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    exact (Measure.isProbabilityMeasure_map_iff
      PolydiscHardyCore.continuous_circleChar.aemeasurable).mpr inferInstance

private lemma ae_mem_closedBall_nonposCoordMeasure {a : ℝ} (_ : a ≤ 0) :
    ∀ᵐ z ∂nonposCoordMeasure a, ‖z‖ ≤ 1 := by
  dsimp only [nonposCoordMeasure]
  split_ifs with hlt
  · exact (ae_mem_ball_weightedDiskProbMeasure (by linarith)).mono fun z hz ↦
      (mem_ball_zero_iff.mp hz).le
  · let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    refine ae_iff.mpr ?_
    have hset : {z : ℂ | ¬ ‖z‖ ≤ 1} = (closedBall (0 : ℂ) 1)ᶜ := by ext; simp
    rw [hset, Measure.map_apply PolydiscHardyCore.continuous_circleChar.measurable
      measurableSet_closedBall.compl]
    have hpre : PolydiscHardyCore.circleChar ⁻¹' (closedBall (0 : ℂ) 1)ᶜ = ∅ := by
      ext θ; simp [PolydiscHardyCore.norm_circleChar]
    rw [hpre, measure_empty]

private lemma integral_nonposCoordMeasure_ortho {a : ℝ} (_ : a ≤ 0) :
    ∀ j k : ℕ, ∫ z : ℂ, star (z ^ j) * z ^ k ∂nonposCoordMeasure a =
      if j = k then
        ((if a < 0 then Real.Gamma (k + 1) * Real.Gamma (1 - a) / Real.Gamma (k + 1 - a)
          else 1 : ℝ) : ℂ)
      else 0 := by
  intro j k
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    by_cases hlt : a < 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      rw [nonposCoordMeasure, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      have h := integral_star_pow_mul_pow_weightedDiskProbMeasure (β := -a - 1) (by linarith) j j
      simpa only [↓reduceIte, show (-a - 1) + 2 = 1 - a by ring,
        show (j : ℝ) + (-a - 1) + 2 = (j : ℝ) + 1 - a by ring] using h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      rw [nonposCoordMeasure, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      rw [integral_map PolydiscHardyCore.continuous_circleChar.aemeasurable (by fun_prop)]
      have heq : (fun θ : AddCircle (1 : ℝ) ↦
          star (PolydiscHardyCore.circleChar θ ^ j) * PolydiscHardyCore.circleChar θ ^ j) =
          fun _ ↦ (1 : ℂ) := funext fun θ ↦ by
        rw [PolydiscHardyCore.circleChar_pow, Complex.star_def, ← fourier_neg, ← fourier_add]
        simp
      rw [heq, integral_const, MeasureTheory.probReal_univ, one_smul, Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hjk]
    by_cases hlt : a < 0
    · rw [nonposCoordMeasure, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      have h := integral_star_pow_mul_pow_weightedDiskProbMeasure (β := -a - 1) (by linarith) j k
      simpa only [ite_eq_right_iff.mpr fun hc ↦ absurd hc hjk, Complex.ofReal_zero] using h
    · rw [nonposCoordMeasure, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      rw [integral_map PolydiscHardyCore.continuous_circleChar.aemeasurable (by fun_prop)]
      have heq : (fun θ : AddCircle (1 : ℝ) ↦
          star (PolydiscHardyCore.circleChar θ ^ j) * PolydiscHardyCore.circleChar θ ^ k) =
          fun θ ↦ (fourier (T := 1) ((k : ℤ) - (j : ℤ)) θ : ℂ) := funext fun θ ↦ by
        rw [PolydiscHardyCore.circleChar_pow, PolydiscHardyCore.circleChar_pow, Complex.star_def,
          ← fourier_neg, sub_eq_add_neg, fourier_add]
        exact mul_comm _ _
      rw [heq]
      have hc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-((k : ℤ) - (j : ℤ)))
      rw [Pi.single_eq_of_ne (by omega)] at hc
      simpa [fourierCoeff, fourier_neg, smul_eq_mul] using hc

/-- Existence of a bounded constant for `H^∞(unitPolydisc n)` multiplication on
`PolydiscDirichletSpace α` when `∀ i, α i ≤ 0`. -/
theorem exists_multiplier_bound_of_nonpos {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : HInftyAlg (unitPolydisc n)) (f : PolydiscDirichletSpace α),
      SatisfiesPolydiscDirichletBound α (fun z ↦ bcfZeroExtendOn (unitPolydisc n) h.1 z * f z) ∧
      ∑' k : Fin n → ℕ, polydiscDirichletWeight α k *
          ‖holomorphicTaylorCoeff (fun z ↦ bcfZeroExtendOn (unitPolydisc n) h.1 z * f z) 0 k‖ ^ 2
        ≤ (C * ‖h‖) ^ 2 * ‖f‖ ^ 2 := by
  let w : Fin n → ℕ → ℝ := fun i m ↦
    if α i < 0 then Real.Gamma (m + 1) * Real.Gamma (1 - α i) / Real.Gamma (m + 1 - α i) else 1
  have hw_bounds : ∀ i : Fin n, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ m : ℕ, c₁ * ((m : ℝ) + 1) ^ (α i) ≤ w i m ∧ w i m ≤ c₂ * ((m : ℝ) + 1) ^ (α i) := by
    intro i
    by_cases hlt : α i < 0
    · obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ :=
        exists_bounds_bergmanMonomialWeight (α := fun _ : Fin 1 ↦ α i) (fun _ ↦ hlt)
      refine ⟨c₁, c₂, hc₁, hc₂, fun m ↦ ?_⟩
      have h1 := hbd (fun _ ↦ m)
      have hw_eq : PolydiscWeightedBergmanSpace.bergmanMonomialWeight
          (fun _ : Fin 1 ↦ -(α i) - 1) (fun _ ↦ m) = w i m := by
        rw [PolydiscWeightedBergmanSpace.bergmanMonomialWeight_def, Fin.prod_univ_one]
        simp only [w, hlt, ↓reduceIte, show -(α i) - 1 + 2 = 1 - α i by ring,
          show (m : ℝ) + (-(α i) - 1) + 2 = (m : ℝ) + 1 - α i by ring]
      simpa only [hw_eq, polydiscDirichletWeight_def, Fin.prod_univ_one] using h1
    · have h0 : α i = 0 := le_antisymm (hα i) (not_lt.mp hlt)
      refine ⟨1, 1, zero_lt_one, zero_lt_one, fun m ↦ ?_⟩
      simp [w, h0]
  choose c₁ c₂ hc₁ hc₂ hbd_i using hw_bounds
  let C₁ : ℝ := ∏ i : Fin n, c₁ i
  let C₂ : ℝ := ∏ i : Fin n, c₂ i
  have hC₁_pos : 0 < C₁ := Finset.prod_pos fun i _ ↦ hc₁ i
  have hC₂_pos : 0 < C₂ := Finset.prod_pos fun i _ ↦ hc₂ i
  have hW_bd : ∀ k : Fin n → ℕ,
      C₁ * polydiscDirichletWeight α k ≤ (∏ i : Fin n, w i (k i)) ∧
      (∏ i : Fin n, w i (k i)) ≤ C₂ * polydiscDirichletWeight α k := fun k ↦ by
    have h1 : C₁ * polydiscDirichletWeight α k =
        ∏ i : Fin n, (c₁ i * ((k i : ℝ) + 1) ^ (α i)) := by
      simp [C₁, polydiscDirichletWeight_def, Finset.prod_mul_distrib]
    have h2 : C₂ * polydiscDirichletWeight α k =
        ∏ i : Fin n, (c₂ i * ((k i : ℝ) + 1) ^ (α i)) := by
      simp [C₂, polydiscDirichletWeight_def, Finset.prod_mul_distrib]
    rw [h1, h2]
    refine ⟨Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (hc₁ i).le (by positivity))
        (fun i _ ↦ (hbd_i i (k i)).1),
      Finset.prod_le_prod₀ (fun i _ ↦
        (mul_nonneg (hc₁ i).le (by positivity)).trans (hbd_i i (k i)).1)
        (fun i _ ↦ (hbd_i i (k i)).2)⟩
  let C : ℝ := Real.sqrt (C₂ / C₁)
  refine ⟨C, Real.sqrt_pos.mpr (div_pos hC₂_pos hC₁_pos), fun h f ↦ ?_⟩
  let g : (Fin n → ℂ) → ℂ := fun z ↦ bcfZeroExtendOn (unitPolydisc n) h.1 z * f z
  have hg_diff : DifferentiableOn ℂ g (unitPolydisc n) :=
    (h.2).mul f.differentiableOn
  let μ : Measure (Fin n → ℂ) := Measure.pi fun i ↦ nonposCoordMeasure (α i)
  have hprob : ∀ i, IsProbabilityMeasure (nonposCoordMeasure (α i)) :=
    fun i ↦ isProbabilityMeasure_nonposCoordMeasure (hα i)
  have hball : ∀ i, ∀ᵐ z ∂nonposCoordMeasure (α i), ‖z‖ ≤ 1 :=
    fun i ↦ ae_mem_closedBall_nonposCoordMeasure (hα i)
  have hortho : ∀ i j k, ∫ z : ℂ, star (z ^ j) * z ^ k ∂nonposCoordMeasure (α i) =
      if j = k then (w i k : ℂ) else 0 := fun i j k ↦ by
    simpa [w] using integral_nonposCoordMeasure_ortho (hα i) j k
  have hg_dil : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      HasSum (fun k : Fin n → ℕ ↦
          (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2)
        (∫ z : Fin n → ℂ, ‖g ((r : ℂ) • z)‖ ^ 2 ∂μ) := fun hr0 hr1 ↦
    hasSum_norm_sq_dilate_pi hprob hball hortho hg_diff hr0 hr1
  have hf_dil : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      HasSum (fun k : Fin n → ℕ ↦
          (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
        (∫ z : Fin n → ℂ, ‖f ((r : ℂ) • z)‖ ^ 2 ∂μ) := fun hr0 hr1 ↦
    hasSum_norm_sq_dilate_pi hprob hball hortho f.differentiableOn hr0 hr1
  have hw_nn : ∀ k : Fin n → ℕ, 0 ≤ ∏ i, w i (k i) := fun k ↦
    (mul_nonneg hC₁_pos.le (polydiscDirichletWeight_nonneg α k)).trans (hW_bd k).1
  have hfin_le : ∀ S : Finset (Fin n → ℕ),
      ∑ k ∈ S, (∏ i, w i (k i)) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 ≤
        C₂ * ‖h‖ ^ 2 * ‖f‖ ^ 2 := fun S ↦ by
    have hlim : Tendsto (fun r : ℝ ↦ ∑ k ∈ S,
        (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2)
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑ k ∈ S, (∏ i, w i (k i)) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2)) := by
      have h1 : Tendsto (fun r : ℝ ↦ ∑ k ∈ S,
          (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2)
          (𝓝 (1 : ℝ))
          (𝓝 (∑ k ∈ S, (∏ i, w i (k i)) * (1 : ℝ) ^ (2 * ∑ i, k i) *
            ‖holomorphicTaylorCoeff g 0 k‖ ^ 2)) :=
        tendsto_finsetSum S fun k _ ↦
          ((continuous_const.mul (continuous_pow (2 * ∑ i, k i))).mul continuous_const).tendsto 1
      simpa only [one_pow, mul_one] using h1.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hg_sum_le := (hg_dil hr0 hr1).summable.sum_le_tsum S fun k _ ↦
      mul_nonneg (mul_nonneg (hw_nn k) (pow_nonneg hr0 _)) (sq_nonneg _)
    rw [(hg_dil hr0 hr1).tsum_eq] at hg_sum_le
    have hS_meas : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall
    have hae_z : ∀ᵐ z ∂μ, z ∈ Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1 := by
      rw [ae_iff]
      refine (prob_compl_eq_zero_iff hS_meas).mpr ?_
      dsimp [μ]; rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun i _ ↦ (prob_compl_eq_zero_iff measurableSet_closedBall).mp ?_
      have hi : (nonposCoordMeasure (α i)) {z | ¬‖z‖ ≤ 1} = 0 := ae_iff.mp (hball i)
      convert hi using 2; ext z; simp
    have hpt : ∀ᵐ z ∂μ, ‖g ((r : ℂ) • z)‖ ^ 2 ≤ ‖h‖ ^ 2 * ‖f ((r : ℂ) • z)‖ ^ 2 :=
      hae_z.mono fun z _ ↦ by
        have h1 : ‖bcfZeroExtendOn (unitPolydisc n) h.1 ((r : ℂ) • z)‖ ≤ ‖h‖ :=
          norm_bcfZeroExtendOn_le (unitPolydisc n) h.1 ((r : ℂ) • z)
        dsimp only [g]
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
    have hdil_mem : ∀ z ∈ Set.univ.pi (fun _ : Fin n ↦ closedBall (0 : ℂ) 1),
        (r : ℂ) • z ∈ unitPolydisc n := fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp (hz i trivial))).trans_lt hr1
    have hint_g : Integrable (fun z : Fin n → ℂ ↦ ‖g ((r : ℂ) • z)‖ ^ 2) μ := by
      have hg_cont : ContinuousOn (fun z : Fin n → ℂ ↦ ‖g ((r : ℂ) • z)‖ ^ 2)
          (Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1) :=
        (hg_diff.continuousOn.comp (continuous_pi fun i ↦ continuous_const.mul
          (continuous_apply i)).continuousOn hdil_mem).norm.pow 2
      have hbd : IsCompact (Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
      obtain ⟨M, hM⟩ := hbd.exists_bound_of_continuousOn hg_cont
      have hasm : AEStronglyMeasurable (fun z : Fin n → ℂ ↦ ‖g ((r : ℂ) • z)‖ ^ 2) μ := by
        have h1 := hg_cont.aestronglyMeasurable (μ := μ) hS_meas
        rwa [Measure.restrict_eq_self_of_ae_mem hae_z] at h1
      refine Integrable.of_bound hasm (max M 0) (hae_z.mono fun z hz ↦ ?_)
      have hMz := hM z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)] at hMz ⊢
      exact hMz.trans (le_max_left _ _)
    have hint_f : Integrable (fun z : Fin n → ℂ ↦ ‖f ((r : ℂ) • z)‖ ^ 2) μ := by
      have hf_cont : ContinuousOn (fun z : Fin n → ℂ ↦ ‖f ((r : ℂ) • z)‖ ^ 2)
          (Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1) :=
        (f.continuousOn.comp (continuous_pi fun i ↦ continuous_const.mul
          (continuous_apply i)).continuousOn hdil_mem).norm.pow 2
      have hbd : IsCompact (Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
      obtain ⟨M, hM⟩ := hbd.exists_bound_of_continuousOn hf_cont
      have hasm : AEStronglyMeasurable (fun z : Fin n → ℂ ↦ ‖f ((r : ℂ) • z)‖ ^ 2) μ := by
        have h1 := hf_cont.aestronglyMeasurable (μ := μ) hS_meas
        rwa [Measure.restrict_eq_self_of_ae_mem hae_z] at h1
      refine Integrable.of_bound hasm (max M 0) (hae_z.mono fun z hz ↦ ?_)
      have hMz := hM z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)] at hMz ⊢
      exact hMz.trans (le_max_left _ _)
    have hint_le : ∫ z : Fin n → ℂ, ‖g ((r : ℂ) • z)‖ ^ 2 ∂μ ≤
        ‖h‖ ^ 2 * ∫ z : Fin n → ℂ, ‖f ((r : ℂ) • z)‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono_ae hint_g (hint_f.const_mul _) hpt
    have hf_tsum_le : ∫ z : Fin n → ℂ, ‖f ((r : ℂ) • z)‖ ^ 2 ∂μ ≤ C₂ * ‖f‖ ^ 2 := by
      rw [← (hf_dil hr0 hr1).tsum_eq, norm_sq_eq_tsum f]
      have hsum_rhs : Summable fun k : Fin n → ℕ ↦
          C₂ * (polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2) := by
        simpa [taylorCoeff_def] using f.summable_weight_mul_sq.mul_left C₂
      have hle_k : ∀ k : Fin n → ℕ,
          (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 ≤
            C₂ * (polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2) := fun k ↦ by
        rw [taylorCoeff_def]
        calc (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2
            ≤ (∏ i, w i (k i)) * 1 * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1.le) (hw_nn k)
          _ ≤ (C₂ * polydiscDirichletWeight α k) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (hW_bd k).2 (sq_nonneg _)
          _ = C₂ * (polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2) := by ring
      calc (∑' k : Fin n → ℕ,
            (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2)
          ≤ ∑' k : Fin n → ℕ, C₂ * (polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2) :=
            (hf_dil hr0 hr1).summable.tsum_le_tsum hle_k hsum_rhs
        _ = C₂ * ∑' k : Fin n → ℕ, polydiscDirichletWeight α k * ‖taylorCoeff f k‖ ^ 2 :=
            tsum_mul_left
    calc ∑ k ∈ S, (∏ i, w i (k i)) * r ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2
        ≤ ∫ z : Fin n → ℂ, ‖g ((r : ℂ) • z)‖ ^ 2 ∂μ := hg_sum_le
      _ ≤ ‖h‖ ^ 2 * ∫ z : Fin n → ℂ, ‖f ((r : ℂ) • z)‖ ^ 2 ∂μ := hint_le
      _ ≤ ‖h‖ ^ 2 * (C₂ * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hf_tsum_le (sq_nonneg _)
      _ = C₂ * ‖h‖ ^ 2 * ‖f‖ ^ 2 := by ring
  have hw_sum : Summable fun k : Fin n → ℕ ↦
      (∏ i, w i (k i)) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 :=
    summable_of_sum_le (fun k ↦ mul_nonneg (hw_nn k) (sq_nonneg _)) hfin_le
  have hg_sum : SatisfiesPolydiscDirichletBound α g := by
    refine (hw_sum.mul_left C₁⁻¹).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (polydiscDirichletWeight_nonneg _ _) (sq_nonneg _)) fun k ↦ ?_
    have h1 := (hW_bd k).1
    rw [← mul_le_mul_iff_right₀ hC₁_pos]
    calc C₁ * (polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2)
        = (C₁ * polydiscDirichletWeight α k) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 := by ring
      _ ≤ (∏ i, w i (k i)) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = C₁ * (C₁⁻¹ * ((∏ i, w i (k i)) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hC₁_pos.ne', one_mul]
  refine ⟨hg_sum, ?_⟩
  have htsum_le : ∑' k : Fin n → ℕ,
      (∏ i, w i (k i)) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 ≤ C₂ * ‖h‖ ^ 2 * ‖f‖ ^ 2 :=
    hw_sum.tsum_le_of_sum_le hfin_le
  have hle_C1 : C₁ * ∑' k : Fin n → ℕ,
      polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 ≤
      C₂ * ‖h‖ ^ 2 * ‖f‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine (hg_sum.mul_left C₁).tsum_le_tsum (fun k ↦ ?_) hw_sum |>.trans htsum_le
    calc C₁ * (polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2)
        = (C₁ * polydiscDirichletWeight α k) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 := by ring
      _ ≤ (∏ i, w i (k i)) * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hW_bd k).1 (sq_nonneg _)
  have hsqC : C ^ 2 = C₂ / C₁ := Real.sq_sqrt (div_pos hC₂_pos hC₁_pos).le
  rw [mul_pow, hsqC]
  calc ∑' k : Fin n → ℕ, polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2
      = C₁⁻¹ * (C₁ * ∑' k : Fin n → ℕ,
          polydiscDirichletWeight α k * ‖holomorphicTaylorCoeff g 0 k‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hC₁_pos.ne', one_mul]
    _ ≤ C₁⁻¹ * (C₂ * ‖h‖ ^ 2 * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle_C1 (inv_nonneg.mpr hC₁_pos.le)
    _ = C₂ / C₁ * ‖h‖ ^ 2 * ‖f‖ ^ 2 := by ring

/-- Pointwise multiplication of `f : PolydiscDirichletSpace α` by `h : HInftyAlg (unitPolydisc n)`
when `∀ i, α i ≤ 0`. -/
def mulHInfinity {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i ≤ 0)
    (h : HInftyAlg (unitPolydisc n)) (f : PolydiscDirichletSpace α) :
    PolydiscDirichletSpace α :=
  mkOfDifferentiableOn α (fun z ↦ bcfZeroExtendOn (unitPolydisc n) h.1 z * f z)
    (h.2.mul f.differentiableOn)
    ((exists_multiplier_bound_of_nonpos hα).choose_spec.2 h f).1

@[simp, grind =]
theorem mulHInfinity_apply_of_mem {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i ≤ 0)
    (h : HInftyAlg (unitPolydisc n)) (f : PolydiscDirichletSpace α)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    mulHInfinity hα h f z = h.1 ⟨z, hz⟩ * f z := by
  dsimp [mulHInfinity]; simp [hz]

/-- Every `h : HInftyAlg (unitPolydisc n)` acts as a bounded linear multiplier on
`PolydiscDirichletSpace α` whenever `∀ i, α i ≤ 0`. -/
def multiplierCLM {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i ≤ 0)
    (h : HInftyAlg (unitPolydisc n)) :
    PolydiscDirichletSpace α →L[ℂ] PolydiscDirichletSpace α :=
  let C := (exists_multiplier_bound_of_nonpos hα).choose
  let hC := (exists_multiplier_bound_of_nonpos hα).choose_spec
  let T : PolydiscDirichletSpace α →ₗ[ℂ] PolydiscDirichletSpace α :=
    { toFun := mulHInfinity hα h
      map_add' := fun f g ↦ by ext z hz; simp [mulHInfinity_apply_of_mem, hz, mul_add]
      map_smul' := fun c f ↦ by
        ext z hz; simp only [mulHInfinity_apply_of_mem, hz, smul_apply, RingHom.id_apply]; ring }
  LinearMap.mkContinuous T (C * ‖h‖) fun f ↦ by
    have hnn : 0 ≤ C * ‖h‖ * ‖f‖ := mul_nonneg (mul_nonneg hC.1.le (norm_nonneg _)) (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) hnn, mul_pow]
    change ‖mulHInfinity hα h f‖ ^ 2 ≤ (C * ‖h‖) ^ 2 * ‖f‖ ^ 2
    rw [norm_sq_eq_tsum (mulHInfinity hα h f)]
    have hcongr : (∑' k : Fin n → ℕ, polydiscDirichletWeight α k *
          ‖taylorCoeff (mulHInfinity hα h f) k‖ ^ 2) =
        ∑' k : Fin n → ℕ, polydiscDirichletWeight α k *
          ‖holomorphicTaylorCoeff (fun z ↦ bcfZeroExtendOn (unitPolydisc n) h.1 z * f z) 0 k‖ ^ 2 :=
      tsum_congr fun k ↦ by rw [show taylorCoeff (mulHInfinity hα h f) k =
        holomorphicTaylorCoeff (fun z ↦ bcfZeroExtendOn (unitPolydisc n) h.1 z * f z) 0 k from
        taylorCoeff_mkOfDifferentiableOn _ _ _ _ k]
    rw [hcongr]
    exact (hC.2 h f).2

@[simp, grind =]
theorem multiplierCLM_apply_of_mem {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i ≤ 0)
    (h : HInftyAlg (unitPolydisc n)) (f : PolydiscDirichletSpace α)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    multiplierCLM hα h f z = h.1 ⟨z, hz⟩ * f z := by
  dsimp [multiplierCLM]; exact mulHInfinity_apply_of_mem hα h f hz

end Complex.PolydiscDirichletSpace
