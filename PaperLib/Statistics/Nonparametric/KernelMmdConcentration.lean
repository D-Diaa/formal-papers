/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.KernelMmd
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Mathlib.Probability.Moments.SubGaussian

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.McDiarmid.Basic

/-!
# Non-Asymptotic Concentration and Rademacher Complexity for Kernel MMD

Hilbert-space $L^2$ and $L^1$ risk bounds for the empirical kernel mean embedding, McDiarmid
sub-Gaussian tail inequalities for one-sample mean embeddings, uniform witness sup-norms, and
two-sample empirical MMD, together with dimension-free $B / \sqrt{n}$ empirical and population
Rademacher complexity bounds for the RKHS unit ball via
`PaperLib.Probability.EmpiricalProcess.Symmetrization`. All results in this module are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.rkhsUnitBall`: the RKHS closed unit ball viewed as a function class on `X`.

## Main results

- `ProbabilityTheory.integral_norm_rkhsMeanMap_empirical_sub_sq_le`,
  `ProbabilityTheory.integral_norm_rkhsMeanMap_empirical_sub_le`: $B^2 / n$ expected squared
  Hilbert error and $B / \sqrt{n}$ expected Hilbert error of the empirical kernel mean embedding.
- `ProbabilityTheory.hasSubgaussianMGF_norm_rkhsMeanMap_empirical_sub`,
  `ProbabilityTheory.measureReal_norm_rkhsMeanMap_empirical_sub_ge_le`,
  `ProbabilityTheory.measureReal_sup_rkhsMeanMap_empirical_sub_ge_le`: McDiarmid sub-Gaussian tail
  bounds for the empirical kernel mean embedding and uniform witness deviation.
- `ProbabilityTheory.measureReal_abs_kernelMmd_twoSample_sub_ge_le`,
  `ProbabilityTheory.measureReal_abs_kernelMmd_twoSample_eq_sub_ge_le`: two-sample empirical MMD
  concentration inequalities.
- `ProbabilityTheory.empiricalRademacherComplexity_rkhsUnitBall_eq`,
  `ProbabilityTheory.empiricalRademacherComplexity_rkhsUnitBall_le_sqrt_sum`,
  `ProbabilityTheory.empiricalRademacherComplexity_rkhsUnitBall_le`,
  `ProbabilityTheory.populationRademacherComplexity_rkhsUnitBall_le`,
  `ProbabilityTheory.populationRademacherComplexity_fin_rkhsUnitBall_le`: exact Hilbert-norm
  identity and dimension-free $B / \sqrt{|\kappa|}$ Rademacher complexity bounds for
  `rkhsUnitBall`.

## References

* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf, and A. Smola (2012), *A kernel
  two-sample test*, Journal of Machine Learning Research **13**, 723–773,
  `doi:10.5555/2188385.2188410`.
* K. Muandet, K. Fukumizu, B. Sriperumbudur, and B. Schölkopf (2017), *Kernel Mean Embedding of
  Distributions: A Review and Beyond*, Foundations and Trends in Machine Learning **10**,
  no. 1–2, 1–141, `doi:10.1561/2200000060`, `arXiv:1605.09522`.
* S. Boucheron, G. Lugosi, and P. Massart (2013), *Concentration Inequalities: A Nonasymptotic
  Theory of Independence*, Oxford University Press, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace Function Set
open scoped NNReal BigOperators

namespace ProbabilityTheory

/-! ### Hilbert $L^2$ risk and McDiarmid concentration for empirical mean embeddings and MMD -/

section Concentration

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X]

private lemma stronglyMeasurable_norm_empirical_sub {n : ℕ} [NeZero n] (P : Measure X)
    (hsm : StronglyMeasurable (kernelFeature H)) :
    StronglyMeasurable (fun x : Fin n → X ↦
      ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
        rkhsMeanMap H P‖) := by
  have heq : (fun x : Fin n → X ↦
      ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
        rkhsMeanMap H P‖) = fun x : Fin n → X ↦
      ‖((n : ℝ)⁻¹ • ∑ i : Fin n, kernelFeature H (x i)) - rkhsMeanMap H P‖ := by
    ext x; rw [rkhsMeanMap_empiricalMeasureOfFintype hsm, Fintype.card_fin]
  rw [heq]
  exact (((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    hsm.comp_measurable (measurable_pi_apply i)).const_smul (n : ℝ)⁻¹).sub
    stronglyMeasurable_const).norm

omit [CompleteSpace H] [RKHS ℝ H X ℝ] in
private lemma integrable_inner_pi {n : ℕ} (P : Measure X) [IsProbabilityMeasure P] {g : X → H}
    (hg_sm : StronglyMeasurable g) {C : ℝ} (hg_bd : ∀ y, ‖g y‖ ≤ C) (i j : Fin n) :
    Integrable (fun x : Fin n → X ↦ ⟪g (x i), g (x j)⟫_ℝ) (Measure.pi fun _ : Fin n ↦ P) := by
  have hc : Continuous (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) := continuous_inner
  have hsm_ij : StronglyMeasurable (fun x : Fin n → X ↦ ⟪g (x i), g (x j)⟫_ℝ) :=
    hc.comp_stronglyMeasurable ((hg_sm.comp_measurable (measurable_pi_apply i)).prodMk
      (hg_sm.comp_measurable (measurable_pi_apply j)))
  refine .of_bound hsm_ij.aestronglyMeasurable (C ^ 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hg_bd (x i)) (hg_bd (x j))
    (norm_nonneg _) ((norm_nonneg _).trans (hg_bd (x i)))).trans_eq (sq C).symm)

omit [RKHS ℝ H X ℝ] in
private lemma integral_cross_centered_eq_zero {n : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    {g : X → H} (hg_sm : StronglyMeasurable g) {C : ℝ} (hg_bd : ∀ y, ‖g y‖ ≤ C)
    (hg_int : Integrable g P) (hg_mean : ∫ y, g y ∂P = 0) {i j : Fin n} (hij : i ≠ j) :
    ∫ x : Fin n → X, ⟪g (x i), g (x j)⟫_ℝ ∂(Measure.pi fun _ : Fin n ↦ P) = 0 := by
  rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : Fin n ↦ P) hij
    (integrable_inner_pi P hg_sm hg_bd i j)]
  have hc : Continuous (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) := continuous_inner
  have hp_int : Integrable (fun p : X × X ↦ ⟪g p.1, g p.2⟫_ℝ) (P.prod P) :=
    (hg_int.norm.mul_prod hg_int.norm).mono' (hc.comp_aestronglyMeasurable₂
      (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hinner : ∫ p : X × X, ⟪g p.1, g p.2⟫_ℝ ∂(P.prod P) = 0 := by
    rw [integral_prod _ hp_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x₁ ↦ ?_)
    dsimp only
    have hL := ((toDual ℝ H (g x₁)).integral_comp_comm hg_int).symm
    simp only [toDual_apply_apply] at hL
    rw [← hL, hg_mean, inner_zero_right]; rfl
  have hconst : ∀ z : Fin n → X, (∫ p : X × X, ⟪g (update (update z i p.1) j p.2 i),
      g (update (update z i p.1) j p.2 j)⟫_ℝ ∂(P.prod P)) = 0 := fun z ↦ by
    have heq : (fun p : X × X ↦ ⟪g (update (update z i p.1) j p.2 i),
        g (update (update z i p.1) j p.2 j)⟫_ℝ) = fun p ↦ ⟪g p.1, g p.2⟫_ℝ :=
      funext fun p ↦ by simp [hij]
    rw [heq, hinner]
  simp_rw [hconst, integral_zero]

private lemma integral_sub_mean_sq_le (P : Measure X) [IsProbabilityMeasure P]
    (hsm : StronglyMeasurable (kernelFeature H)) {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) :
    ∫ y, ‖kernelFeature H y - rkhsMeanMap H P‖ ^ 2 ∂P ≤ B ^ 2 := by
  let μ := rkhsMeanMap H P
  have hint1 : Integrable (fun y ↦ ‖kernelFeature H y‖ ^ 2) P :=
    .of_bound (hsm.norm.pow 2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 2)
  have hint2 : Integrable (fun y ↦ 2 * ⟪kernelFeature H y, μ⟫_ℝ) P :=
    ((integrable_coe_of_integrable_kernelFeature
      (integrable_kernelFeature_of_stronglyMeasurable hsm hB) μ).congr
      (ae_of_all _ fun y ↦ (kernelFeature_inner y μ).symm)).const_mul 2
  have h_int_eq : ∫ y, ‖kernelFeature H y - μ‖ ^ 2 ∂P =
      ∫ y, ‖kernelFeature H y‖ ^ 2 ∂P - ‖μ‖ ^ 2 := by
    simp_rw [show ∀ y, ‖kernelFeature H y - μ‖ ^ 2 = ‖kernelFeature H y‖ ^ 2 -
        2 * ⟪kernelFeature H y, μ⟫_ℝ + ‖μ‖ ^ 2 from fun _ ↦ norm_sub_sq_real _ _]
    rw [integral_add (f := fun y ↦ ‖kernelFeature H y‖ ^ 2 - 2 * ⟪kernelFeature H y, μ⟫_ℝ)
        (hint1.sub hint2) (integrable_const _), integral_sub hint1 hint2, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      show (∫ y, ⟪kernelFeature H y, μ⟫_ℝ ∂P) = ‖μ‖ ^ 2 by
        rw [show (fun y ↦ ⟪kernelFeature H y, μ⟫_ℝ) = fun y ↦ μ y from
            funext fun y ↦ kernelFeature_inner y μ,
          integral_apply_eq_inner_rkhsMeanMap
            (integrable_kernelFeature_of_stronglyMeasurable hsm hB), real_inner_self_eq_norm_sq]]
    ring
  have hint_le : ∫ y, ‖kernelFeature H y‖ ^ 2 ∂P ≤ B ^ 2 :=
    (integral_mono hint1 (integrable_const _) fun y ↦
      pow_le_pow_left₀ (norm_nonneg _) (hB y) 2).trans_eq (by simp)
  linarith [h_int_eq, sq_nonneg ‖μ‖]

/-- Expected squared Hilbert error of the empirical kernel mean embedding is at most
`B ^ 2 / n`. -/
theorem integral_norm_rkhsMeanMap_empirical_sub_sq_le {n : ℕ} [NeZero n]
    (P : Measure X) [IsProbabilityMeasure P] (hsm : StronglyMeasurable (kernelFeature H))
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) :
    ∫ x : Fin n → X, ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
        rkhsMeanMap H P‖ ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P) ≤ B ^ 2 / n := by
  -- Step 1: center the feature vectors at `μ = rkhsMeanMap H P` and expand the squared norm.
  let π : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ P
  set μ := rkhsMeanMap H P
  let g : X → H := fun y ↦ kernelFeature H y - μ
  have hg_int : Integrable g P :=
    (integrable_kernelFeature_of_stronglyMeasurable hsm hB).sub (integrable_const _)
  have hg_mean : ∫ y, g y ∂P = 0 := by
    rw [integral_sub (integrable_kernelFeature_of_stronglyMeasurable hsm hB) (integrable_const _)]
    simp [μ, rkhsMeanMap_def]
  have hg_sm : StronglyMeasurable g := hsm.sub stronglyMeasurable_const
  have hg_bd : ∀ y, ‖g y‖ ≤ 2 * B := fun y ↦
    (norm_sub_le _ _).trans (by linarith [hB y, norm_rkhsMeanMap_le (H := H) hB (μ := P)])
  have h_expand : ∀ x : Fin n → X,
      ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) - μ‖ ^ 2 =
        ((n : ℝ)⁻¹ ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ⟪g (x i), g (x j)⟫_ℝ := fun x ↦ by
    have hdiff : rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) - μ =
        (n : ℝ)⁻¹ • ∑ i : Fin n, g (x i) := by
      rw [rkhsMeanMap_empiricalMeasureOfFintype hsm, Fintype.card_fin, Finset.sum_sub_distrib,
        smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ n μ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _)
  -- Step 2: eliminate off-diagonal cross terms using independence and zero mean.
  simp_rw [h_expand]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_inner_pi P hg_sm hg_bd i j]
  have hsum_eq : (∑ i : Fin n, ∫ x, ∑ j : Fin n, ⟪g (x i), g (x j)⟫_ℝ ∂π) =
      ∑ i : Fin n, ∫ x, ‖g (x i)‖ ^ 2 ∂π :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_finsetSum _ fun j _ ↦ integrable_inner_pi P hg_sm hg_bd i j,
        Finset.sum_eq_single i]
      · simp_rw [real_inner_self_eq_norm_sq]; rfl
      · intro j _ hji
        exact integral_cross_centered_eq_zero P hg_sm hg_bd hg_int hg_mean (Ne.symm hji)
      · simp
  -- Step 3: bound each diagonal term by `B ^ 2` via marginal pushforward.
  have hdiag : ∀ i : Fin n, ∫ x : Fin n → X, ‖g (x i)‖ ^ 2 ∂π ≤ B ^ 2 := fun i ↦ by
    have hcomp := (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw.integral_comp
      (hg_sm.norm.pow 2).aestronglyMeasurable
    dsimp only [Function.comp_def, eval] at hcomp
    exact hcomp.trans_le (integral_sub_mean_sq_le P hsm hB)
  have hle_sum : ∑ i : Fin n, ∫ x, ‖g (x i)‖ ^ 2 ∂π ≤ n * B ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hdiag i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [hsum_eq]; exact (mul_le_mul_of_nonneg_left hle_sum (sq_nonneg _)).trans_eq (by field_simp)

/-- Expected Hilbert error of the empirical kernel mean embedding is at most `B / √n`. -/
theorem integral_norm_rkhsMeanMap_empirical_sub_le {n : ℕ} [NeZero n]
    (P : Measure X) [IsProbabilityMeasure P] (hsm : StronglyMeasurable (kernelFeature H))
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) :
    ∫ x : Fin n → X, ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
        rkhsMeanMap H P‖ ∂(Measure.pi fun _ : Fin n ↦ P) ≤ B / √n := by
  let π : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ P
  let f : (Fin n → X) → ℝ := fun x ↦
    ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
      rkhsMeanMap H P‖
  have hf_bd : ∀ x, |f x| ≤ 2 * B := fun x ↦ by
    have h1 := norm_rkhsMeanMap_le (H := H) hB
      (μ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X))
    have h2 := norm_rkhsMeanMap_le (H := H) hB (μ := P)
    rw [abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith)
  have h1_mem : MemLp (fun _ : Fin n → X ↦ (1 : ℝ)) 2 π := memLp_const (1 : ℝ)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_of_bounded (ae_of_all _ fun x ↦ abs_le.1 (hf_bd x))
      (stronglyMeasurable_norm_empirical_sub P hsm).aestronglyMeasurable 2) h1_mem
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsq : (∫ x, f x ∂π) ^ 2 ≤ (B / √n) ^ 2 :=
    hcs.trans ((integral_norm_rkhsMeanMap_empirical_sub_sq_le P hsm hB).trans_eq
      (by rw [div_pow, Real.sq_sqrt hn_pos.le]))
  have := nonempty_of_isProbabilityMeasure P
  exact le_of_sq_le_sq hsq (div_nonneg ((norm_nonneg _).trans (hB (Classical.arbitrary X)))
    (Real.sqrt_nonneg _))

/-- McDiarmid sub-Gaussian concentration for the empirical kernel mean embedding error. -/
theorem hasSubgaussianMGF_norm_rkhsMeanMap_empirical_sub {n : ℕ} [NeZero n]
    (P : Measure X) [IsProbabilityMeasure P] (hsm : StronglyMeasurable (kernelFeature H))
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) :
    HasSubgaussianMGF (fun x : Fin n → X ↦
        ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
          rkhsMeanMap H P‖ -
        ∫ y : Fin n → X,
          ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X) -
            rkhsMeanMap H P‖ ∂(Measure.pi fun _ : Fin n ↦ P))
      ((n : ℝ≥0) * ((2 * B / n).toNNReal / 2) ^ 2) (Measure.pi fun _ : Fin n ↦ P) := by
  refine TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin (fun _ ↦ P) _
    (stronglyMeasurable_norm_empirical_sub P hsm).measurable (2 * B / n) fun x i b ↦ ?_
  have hdiff : rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype (update x i b) :
      Measure X) - rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) =
      (n : ℝ)⁻¹ • (kernelFeature H b - kernelFeature H (x i)) := by
    rw [rkhsMeanMap_empiricalMeasureOfFintype hsm, rkhsMeanMap_empiricalMeasureOfFintype hsm,
      Fintype.card_fin, ← smul_sub]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ kernelFeature H (update x i b j))
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ kernelFeature H (x j)) (Finset.mem_univ i),
      update_self, Finset.sum_congr rfl fun j hj ↦ by
        rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
    abel
  calc |‖rkhsMeanMap H
          (TauCeti.Probability.empiricalMeasureOfFintype (update x i b) : Measure X) -
          rkhsMeanMap H P‖ -
        ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
          rkhsMeanMap H P‖|
      ≤ ‖(rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype (update x i b) :
            Measure X) - rkhsMeanMap H P) -
          (rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
            rkhsMeanMap H P)‖ := abs_norm_sub_norm_le _ _
    _ = (n : ℝ)⁻¹ * ‖kernelFeature H b - kernelFeature H (x i)‖ := by
        rw [sub_sub_sub_cancel_right, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
    _ ≤ (n : ℝ)⁻¹ * (B + B) := by gcongr; exact (norm_sub_le _ _).trans (add_le_add (hB b) (hB _))
    _ = 2 * B / n := by ring

private lemma coe_mmd_var_proxy {n : ℕ} [NeZero n] {B : ℝ} (hB0 : 0 ≤ B) :
    (((n : ℝ≥0) * ((2 * B / n).toNNReal / 2) ^ 2 : ℝ≥0) : ℝ) = B ^ 2 / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * B / n)]
  field_simp

/-- Non-asymptotic McDiarmid tail bound for the empirical kernel mean embedding error:
`P(‖μ̂_P - μ_P‖ ≥ B / √n + t) ≤ exp (-n t^2 / (2 B^2))`. -/
theorem measureReal_norm_rkhsMeanMap_empirical_sub_ge_le {n : ℕ} [NeZero n]
    (P : Measure X) [IsProbabilityMeasure P] (hsm : StronglyMeasurable (kernelFeature H))
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → X |
        B / √n + t ≤ ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
          rkhsMeanMap H P‖} ≤ Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2)) := by
  have := nonempty_of_isProbabilityMeasure P
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary X))
  have hsubG := hasSubgaussianMGF_norm_rkhsMeanMap_empirical_sub (n := n) P hsm hB
  have hmean := integral_norm_rkhsMeanMap_empirical_sub_le (n := n) P hsm hB
  have hincl : {x : Fin n → X | B / √n + t ≤
      ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
        rkhsMeanMap H P‖} ⊆ {x : Fin n → X | t ≤
        ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
          rkhsMeanMap H P‖ -
        ∫ y : Fin n → X,
          ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X) -
            rkhsMeanMap H P‖ ∂(Measure.pi fun _ : Fin n ↦ P)} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx ⊢; linarith
  refine (measureReal_mono hincl).trans ((hsubG.measure_ge_le ht).trans_eq ?_)
  rw [coe_mmd_var_proxy hB0]; congr 1
  by_cases hB_eq : B = 0
  · simp [hB_eq]
  · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n); field_simp

/-- Uniform sup-norm concentration for the empirical mean embedding function. -/
theorem measureReal_sup_rkhsMeanMap_empirical_sub_ge_le {n : ℕ} [NeZero n]
    (P : Measure X) [IsProbabilityMeasure P] (hsm : StronglyMeasurable (kernelFeature H))
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → X |
        ∃ z : X, B * (B / √n + t) <
          |(rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)) z -
            (rkhsMeanMap H P) z|} ≤ Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2)) := by
  have := nonempty_of_isProbabilityMeasure P
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary X))
  have hsub : {x : Fin n → X | ∃ z : X, B * (B / √n + t) <
      |(rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)) z -
        (rkhsMeanMap H P) z|} ⊆ {x : Fin n → X | B / √n + t ≤
        ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
          rkhsMeanMap H P‖} := fun x ⟨z, hz⟩ ↦ by
    rw [Set.mem_ofPred_eq]
    have hbd := abs_rkhsMeanMap_empirical_apply_sub_le hB P x z
    by_contra hlt; push Not at hlt
    linarith [mul_le_mul_of_nonneg_left hlt.le hB0]
  exact (measureReal_mono hsub).trans (measureReal_norm_rkhsMeanMap_empirical_sub_ge_le P hsm hB ht)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
  [MeasurableSpace X] in
private lemma hasSubgaussianMGF_comp_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {f : β → ℝ} {c : ℝ≥0}
    (hf : HasSubgaussianMGF f c ν) :
    HasSubgaussianMGF (fun x ↦ f (φ x)) c μ := by
  rw [← hφ.map_eq] at hf
  exact hf.of_map hφ.measurable.aemeasurable

/-- Non-asymptotic concentration for the two-sample empirical MMD with sample sizes `n, m`. -/
theorem measureReal_abs_kernelMmd_twoSample_sub_ge_le {n m : ℕ} [NeZero n] [NeZero m]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hsm : StronglyMeasurable (kernelFeature H)) {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q)).real
        {p : (Fin n → X) × (Fin m → X) | B / √n + B / √m + t ≤
            |kernelMmd H (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure X)
                (TauCeti.Probability.empiricalMeasureOfFintype p.2 : Measure X) -
              kernelMmd H P Q|} ≤ Real.exp (-t ^ 2 / (2 * (B ^ 2 / n + B ^ 2 / m))) := by
  have := nonempty_of_isProbabilityMeasure P
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary X))
  -- Step 1: lift the one-sample sub-Gaussian bounds to the product measure `π₁.prod π₂`.
  let π₁ : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ P
  let π₂ : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ Q
  let f₁ : (Fin n → X) → ℝ := fun x ↦
    ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
      rkhsMeanMap H P‖
  let f₂ : (Fin m → X) → ℝ := fun y ↦
    ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X) -
      rkhsMeanMap H Q‖
  have hsg₁ : HasSubgaussianMGF (fun p : (Fin n → X) × (Fin m → X) ↦ f₁ p.1 - ∫ x, f₁ x ∂π₁)
      ((n : ℝ≥0) * ((2 * B / n).toNNReal / 2) ^ 2) (π₁.prod π₂) :=
    hasSubgaussianMGF_comp_measurePreserving (MeasureTheory.measurePreserving_fst)
      (hasSubgaussianMGF_norm_rkhsMeanMap_empirical_sub (n := n) P hsm hB)
  have hsg₂ : HasSubgaussianMGF (fun p : (Fin n → X) × (Fin m → X) ↦ f₂ p.2 - ∫ y, f₂ y ∂π₂)
      ((m : ℝ≥0) * ((2 * B / m).toNNReal / 2) ^ 2) (π₁.prod π₂) :=
    hasSubgaussianMGF_comp_measurePreserving (MeasureTheory.measurePreserving_snd)
      (hasSubgaussianMGF_norm_rkhsMeanMap_empirical_sub (n := m) Q hsm hB)
  -- Step 2: deduce independence of centered deviations and bound MMD error by their sum.
  have hind : IndepFun (fun p : (Fin n → X) × (Fin m → X) ↦ f₁ p.1 - ∫ x, f₁ x ∂π₁)
      (fun p : (Fin n → X) × (Fin m → X) ↦ f₂ p.2 - ∫ y, f₂ y ∂π₂) (π₁.prod π₂) :=
    ProbabilityTheory.indepFun_prod₀ (μ := π₁) (ν := π₂)
      ((stronglyMeasurable_norm_empirical_sub P hsm).measurable.sub_const _).aemeasurable
      ((stronglyMeasurable_norm_empirical_sub Q hsm).measurable.sub_const _).aemeasurable
  have hm₁ := integral_norm_rkhsMeanMap_empirical_sub_le (n := n) P hsm hB
  have hm₂ := integral_norm_rkhsMeanMap_empirical_sub_le (n := m) Q hsm hB
  have hincl : {p : (Fin n → X) × (Fin m → X) |
      B / √n + B / √m + t ≤
        |kernelMmd H (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure X)
            (TauCeti.Probability.empiricalMeasureOfFintype p.2 : Measure X) -
          kernelMmd H P Q|} ⊆
      {p : (Fin n → X) × (Fin m → X) |
        t ≤ (f₁ p.1 - ∫ x, f₁ x ∂π₁) + (f₂ p.2 - ∫ y, f₂ y ∂π₂)} := fun p hp ↦ by
    rw [Set.mem_ofPred_eq] at hp ⊢
    have htri : |kernelMmd H (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure X)
          (TauCeti.Probability.empiricalMeasureOfFintype p.2 : Measure X) - kernelMmd H P Q| ≤
        f₁ p.1 + f₂ p.2 := by
      rw [kernelMmd_def, kernelMmd_def]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show (rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure X) -
            rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype p.2 : Measure X)) -
          (rkhsMeanMap H P - rkhsMeanMap H Q) =
          (rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure X) -
            rkhsMeanMap H P) -
          (rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype p.2 : Measure X) -
            rkhsMeanMap H Q) by abel]
      exact norm_sub_le _ _
    linarith
  -- Step 3: apply the independent-sum Chernoff tail bound.
  refine (measureReal_mono hincl).trans
    (((hsg₁.add_of_indepFun hsg₂ hind).measure_ge_le ht).trans_eq ?_)
  simp only [NNReal.coe_add, coe_mmd_var_proxy hB0]

/-- Two-sample equal-size empirical MMD concentration:
`P(|kernelMmd H P̂_n Q̂_n - kernelMmd H P Q| ≥ 2 B / √n + t) ≤ 2 exp (-n t^2 / (4 B^2))`. -/
theorem measureReal_abs_kernelMmd_twoSample_eq_sub_ge_le {n : ℕ} [NeZero n]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hsm : StronglyMeasurable (kernelFeature H)) {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)).real
        {p : (Fin n → X) × (Fin n → X) | 2 * B / √n + t ≤
            |kernelMmd H (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure X)
                (TauCeti.Probability.empiricalMeasureOfFintype p.2 : Measure X) -
              kernelMmd H P Q|} ≤ 2 * Real.exp (-(n : ℝ) * t ^ 2 / (4 * B ^ 2)) := by
  have h := measureReal_abs_kernelMmd_twoSample_sub_ge_le (n := n) (m := n) P Q hsm hB ht
  rw [show B / √n + B / √n = 2 * B / √n by ring,
    show Real.exp (-t ^ 2 / (2 * (B ^ 2 / n + B ^ 2 / n))) =
      Real.exp (-(n : ℝ) * t ^ 2 / (4 * B ^ 2)) by
    congr 1; by_cases hB_eq : B = 0
    · simp [hB_eq]
    · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n); field_simp; ring] at h
  exact h.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))

end Concentration

/-! ### Rademacher complexity of the RKHS unit ball -/

section Rademacher

section RademacherDefs

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

/-- The closed unit ball of `H` viewed as a class of real-valued functions on `X`. -/
def rkhsUnitBall : Set (X → ℝ) := (fun f : H ↦ (f : X → ℝ)) '' Metric.closedBall 0 1

/-- Definitional expansion of `rkhsUnitBall`. -/
theorem rkhsUnitBall_def :
    rkhsUnitBall H = (fun f : H ↦ (f : X → ℝ)) '' Metric.closedBall 0 1 := by
  rw [rkhsUnitBall]

variable {H}

/-- Membership characterization for `rkhsUnitBall H`. -/
@[simp, grind =]
theorem mem_rkhsUnitBall_iff {g : X → ℝ} :
    g ∈ rkhsUnitBall H ↔ ∃ f : H, ‖f‖ ≤ 1 ∧ ⇑f = g := by simp [rkhsUnitBall_def]

/-- The zero function belongs to `rkhsUnitBall H`. -/
theorem zero_mem_rkhsUnitBall : (0 : X → ℝ) ∈ rkhsUnitBall H :=
  mem_rkhsUnitBall_iff.2 ⟨0, by simp, RKHS.coe_zero⟩

/-- `rkhsUnitBall H` is symmetric under negation. -/
theorem rkhsUnitBall_symm {g : X → ℝ} (hg : g ∈ rkhsUnitBall H) : -g ∈ rkhsUnitBall H := by
  obtain ⟨f, hf, rfl⟩ := mem_rkhsUnitBall_iff.1 hg
  exact mem_rkhsUnitBall_iff.2 ⟨-f, by simpa using hf, RKHS.coe_neg f⟩

end RademacherDefs

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

private lemma sSup_rkhsUnitBall_eq_norm {κ : Type*} [Fintype κ] (σ : κ → ℝ) (x : κ → X) :
    sSup ((fun f : X → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, σ i * f (x i)) ''
        rkhsUnitBall H) =
      (Fintype.card κ : ℝ)⁻¹ * ‖∑ i : κ, σ i • kernelFeature H (x i)‖ := by
  set v : H := ∑ i : κ, σ i • kernelFeature H (x i)
  have heval : ∀ f : H, (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, σ i * f (x i) =
      (Fintype.card κ : ℝ)⁻¹ * ⟪f, v⟫_ℝ := fun f ↦ by
    simp only [v, inner_sum, real_inner_smul_right, inner_kernelFeature]
  have hub : ∀ r ∈ (fun f : X → ℝ ↦
        (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, σ i * f (x i)) '' rkhsUnitBall H,
      r ≤ (Fintype.card κ : ℝ)⁻¹ * ‖v‖ := by
    rintro r ⟨g, hg, rfl⟩
    obtain ⟨f, hf, rfl⟩ := mem_rkhsUnitBall_iff.1 hg; dsimp only; rw [heval f]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_real_inner_le_norm f v).trans
      (mul_le_of_le_one_left (norm_nonneg v) hf))) (by positivity)
  have hmem0 : (0 : ℝ) ∈ (fun f : X → ℝ ↦
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, σ i * f (x i)) '' rkhsUnitBall H :=
    ⟨0, zero_mem_rkhsUnitBall, by simp⟩
  refine le_antisymm (csSup_le ⟨0, hmem0⟩ hub) ?_
  by_cases hv : v = 0
  · simp only [hv, norm_zero, mul_zero]; exact le_csSup ⟨(Fintype.card κ : ℝ)⁻¹ * ‖v‖, hub⟩ hmem0
  · set w : H := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    refine le_csSup ⟨(Fintype.card κ : ℝ)⁻¹ * ‖v‖, hub⟩
      ⟨w, mem_rkhsUnitBall_iff.2 ⟨w, hw_norm, rfl⟩, ?_⟩
    dsimp only; rw [heval w, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
    field_simp [norm_ne_zero_iff.2 hv]

/-- Exact Hilbert-norm formula for the empirical Rademacher complexity of `rkhsUnitBall H`. -/
theorem empiricalRademacherComplexity_rkhsUnitBall_eq {κ : Type*} [Fintype κ] (x : κ → X) :
    let _ := Classical.decEq κ
    empiricalRademacherComplexity (rkhsUnitBall H) x =
      (Fintype.card κ : ℝ)⁻¹ *
        𝔼 ε : κ → ℤˣ, ‖∑ i : κ, ((ε i : ℤ) : ℝ) • kernelFeature H (x i)‖ := by
  let _ := Classical.decEq κ
  rw [empiricalRademacherComplexity_def]
  simp_rw [sSup_rkhsUnitBall_eq_norm]
  rw [← Finset.mul_expect]

private lemma expect_sign_mul_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ) :
    (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
    have h1 : ∀ ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp_rw [h1]
    exact Finset.expect_const Finset.univ_nonempty 1
  · simp only [hij, ite_false]
    let flip : (κ → ℤˣ) ≃ (κ → ℤˣ) :=
      { toFun := fun ε ↦ update ε i (-ε i)
        invFun := fun ε ↦ update ε i (-ε i)
        left_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    have hneg : (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
        -(𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
      rw [← Finset.expect_neg_distrib]
      exact Fintype.expect_equiv flip _ _ fun ε ↦ by
        simp [flip, update_self, update_of_ne (Ne.symm hij)]
    linarith

private lemma sq_expect_le_expect_sq {ι : Type*} [Fintype ι] [Nonempty ι] (F : ι → ℝ) :
    (𝔼 ε : ι, F ε) ^ 2 ≤ 𝔼 ε : ι, F ε ^ 2 := by
  simpa [Finset.expect_const Finset.univ_nonempty] using
    Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) F 1

/-- Empirical Rademacher complexity of `rkhsUnitBall H` bounded by the trace square root. -/
theorem empiricalRademacherComplexity_rkhsUnitBall_le_sqrt_sum {κ : Type*} [Fintype κ]
    (x : κ → X) :
    empiricalRademacherComplexity (rkhsUnitBall H) x ≤
      (Fintype.card κ : ℝ)⁻¹ * √(∑ i : κ, scalarKernel H (x i) (x i)) := by
  -- Step 1: compute the second moment over Rademacher signs using orthogonality.
  let _ := Classical.decEq κ
  let F : (κ → ℤˣ) → ℝ := fun ε ↦ ‖∑ i : κ, ((ε i : ℤ) : ℝ) • kernelFeature H (x i)‖
  have hsq : (𝔼 ε : κ → ℤˣ, F ε) ^ 2 ≤ 𝔼 ε : κ → ℤˣ, F ε ^ 2 := sq_expect_le_expect_sq F
  have hexp_sq : (𝔼 ε : κ → ℤˣ, F ε ^ 2) = ∑ i : κ, scalarKernel H (x i) (x i) := by
    have h_expand : ∀ ε : κ → ℤˣ, F ε ^ 2 = ∑ i : κ, ∑ j : κ,
        (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * scalarKernel H (x i) (x j) := fun ε ↦ by
      simp only [F, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, inner_kernelFeature_kernelFeature]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [scalarKernel_symm]; ring
    simp_rw [h_expand, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [← Finset.expect_mul, expect_sign_mul_eq i i,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, one_mul]
    · intro j _ hji
      rw [← Finset.expect_mul, expect_sign_mul_eq i j,
        ite_eq_right_iff.mpr fun h ↦ (hji h.symm).elim, zero_mul]
    · simp
  -- Step 2: apply Cauchy–Schwarz on the sign cube.
  have hle_sqrt : (𝔼 ε : κ → ℤˣ, F ε) ≤ √(∑ i : κ, scalarKernel H (x i) (x i)) :=
    Real.le_sqrt_of_sq_le (hsq.trans_eq hexp_sq)
  rw [empiricalRademacherComplexity_rkhsUnitBall_eq]
  exact mul_le_mul_of_nonneg_left hle_sqrt (by positivity)

/-- Uniform `B / √|κ|` bound on the empirical Rademacher complexity of `rkhsUnitBall H`. -/
theorem empiricalRademacherComplexity_rkhsUnitBall_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) (x : κ → X) :
    empiricalRademacherComplexity (rkhsUnitBall H) x ≤ B / √(Fintype.card κ : ℝ) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (x (Classical.arbitrary κ)))
  have hκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hsum_le : ∑ i : κ, scalarKernel H (x i) (x i) ≤ Fintype.card κ * B ^ 2 := by
    calc ∑ i : κ, scalarKernel H (x i) (x i)
        = ∑ i : κ, ‖kernelFeature H (x i)‖ ^ 2 := by simp_rw [norm_kernelFeature_sq]
      _ ≤ ∑ _ : κ, B ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hB (x i)) 2
      _ = Fintype.card κ * B ^ 2 := by simp
  calc empiricalRademacherComplexity (rkhsUnitBall H) x
      ≤ (Fintype.card κ : ℝ)⁻¹ * √(∑ i : κ, scalarKernel H (x i) (x i)) :=
        empiricalRademacherComplexity_rkhsUnitBall_le_sqrt_sum x
    _ ≤ (Fintype.card κ : ℝ)⁻¹ * √(Fintype.card κ * B ^ 2) := by gcongr
    _ = B / √(Fintype.card κ : ℝ) := by
        rw [Real.sqrt_mul hκ_pos.le, Real.sqrt_sq hB0, div_eq_mul_inv]
        have hsqrt : √(Fintype.card κ : ℝ) ≠ 0 := (Real.sqrt_pos.2 hκ_pos).ne'
        calc (Fintype.card κ : ℝ)⁻¹ * (√(Fintype.card κ : ℝ) * B)
            = (√(Fintype.card κ : ℝ) * √(Fintype.card κ : ℝ))⁻¹ *
                (√(Fintype.card κ : ℝ) * B) := by rw [Real.mul_self_sqrt hκ_pos.le]
          _ = B * (√(Fintype.card κ : ℝ))⁻¹ := by field_simp

/-- Population Rademacher complexity of a bounded RKHS unit ball is at most `B / √|κ|`. -/
theorem populationRademacherComplexity_rkhsUnitBall_le {κ : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) :
    populationRademacherComplexity κ P (rkhsUnitBall H) ≤ B / √(Fintype.card κ : ℝ) := by
  have := nonempty_of_isProbabilityMeasure P
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary X))
  let π : Measure (κ → X) := Measure.pi fun _ : κ ↦ P
  rw [populationRademacherComplexity_def]
  by_cases hint : Integrable
      (fun x : κ → X ↦ empiricalRademacherComplexity (rkhsUnitBall H) x) π
  · exact (integral_mono hint (integrable_const _)
      (empiricalRademacherComplexity_rkhsUnitBall_le hB)).trans_eq (by simp)
  · rw [integral_undef hint]; exact div_nonneg hB0 (Real.sqrt_nonneg _)

/-- Population Rademacher complexity of a bounded RKHS unit ball over `Fin n` is at most
`B / √n`. -/
theorem populationRademacherComplexity_fin_rkhsUnitBall_le {n : ℕ} [NeZero n] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) :
    populationRademacherComplexity (Fin n) P (rkhsUnitBall H) ≤ B / √n := by
  simpa [Fintype.card_fin] using populationRademacherComplexity_rkhsUnitBall_le (κ := Fin n) P hB

end Rademacher

end ProbabilityTheory
