/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.HyperplaneTessellation.Basic

import PaperLib.Probability.GenericChaining.GaussianChaosTail
import PaperLib.Probability.GenericChaining.MajorizingMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Random Hyperplane Tessellations: Local Hamming Continuity Upper Bound

Establishes the Dirksen–Finke–Genzel uniform local Hamming continuity upper bound for random
threshold layers across `M` Euclidean clusters controlled by their Gaussian widths.

## Main results

* `PaperLib.ProbabilityTheory.exists_randomThresholdLayer_upper_bound`: uniform local Hamming
  continuity bound `‖Ψ(c_m) - Ψ(x)‖₁ ≤ C_ub s_m λ⁻¹ K` across `m ∈ Fin M` and `x ∈ X_m` under
  per-cluster Gaussian-width sample complexity.
* `PaperLib.ProbabilityTheory.exists_randomThresholdLayer_upper_bound_of_pos`: minimum-scale
  specialization with `s = min_m s_m` for nonempty cluster collections (`0 < M`).

## References

* S. Dirksen and S. Mendelson, *Non-Gaussian hyperplane tessellations and robust one-bit
  compressed sensing*, J. Eur. Math. Soc. **23** (2021), 2913–2947, DOI: 10.4171/jems/1066.
* Y. Plan and R. Vershynin, *Dimension reduction by random hyperplane tessellations*, Discrete
  Comput. Geom. **51** (2014), 438–461, DOI: 10.1007/s00454-013-9561-6.
* R. Vershynin, *High-Dimensional Probability*, Cambridge Univ. Press, 2018,
  DOI: 10.1017/9781108231596.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Block-Diagonal Matrix Embedding and Binomial Subset Bound -/

section ChaosHelpers

private def blockRowMatrix (ℓ d : ℕ) (t : Fin d → ℝ) : Matrix (Fin ℓ) (Fin ℓ × Fin d) ℝ :=
  Matrix.of fun a (b, i) ↦ if a = b then t i else 0

private lemma blockRowMatrix_mulVec (ℓ d : ℕ) (t : Fin d → ℝ) (ξ : Fin ℓ × Fin d → ℝ)
    (a : Fin ℓ) :
    (blockRowMatrix ℓ d t).mulVec ξ a = ∑ i : Fin d, t i * ξ (a, i) := by
  change ∑ x : Fin ℓ × Fin d, (if a = x.1 then t x.2 else 0) * ξ x = _
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Ne.symm hba]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma norm_toLp_blockRowMatrix_mulVec_sq (ℓ d : ℕ) (t : Fin d → ℝ)
    (ξ : Fin ℓ × Fin d → ℝ) :
    ‖WithLp.toLp 2 ((blockRowMatrix ℓ d t).mulVec ξ)‖ ^ 2 =
      ∑ a : Fin ℓ, (∑ i : Fin d, t i * ξ (a, i)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [blockRowMatrix_mulVec, Real.norm_eq_abs, sq_abs]

private lemma matrixFrobNorm_blockRowMatrix_sq (ℓ d : ℕ) (t : Fin d → ℝ) :
    Matrix.matrixFrobNorm (blockRowMatrix ℓ d t) ^ 2 = (ℓ : ℝ) * ∑ i : Fin d, t i ^ 2 := by
  rw [Matrix.matrixFrobNorm_sq]
  simp only [blockRowMatrix, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  have hrow : ∀ a : Fin ℓ, (∑ x : Fin ℓ × Fin d, (if a = x.1 then t x.2 else 0) ^ 2) =
      ∑ i : Fin d, t i ^ 2 := by
    intro a
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Ne.symm hba]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma l2_opNorm_blockRowMatrix_sub_le (ℓ d : ℕ) (t s : Fin d → ℝ) :
    ‖blockRowMatrix ℓ d t - blockRowMatrix ℓ d s‖ ≤ euclideanDist d t s := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (euclideanDist_nonneg d t s) fun v ↦ ?_
  set A : Matrix (Fin ℓ) (Fin ℓ × Fin d) ℝ := blockRowMatrix ℓ d t - blockRowMatrix ℓ d s
  have hsub : ∀ a : Fin ℓ, (A.mulVec v.ofLp a) ^ 2 =
      (∑ i : Fin d, (t i - s i) * v.ofLp (a, i)) ^ 2 := by
    intro a
    rw [Matrix.sub_mulVec, Pi.sub_apply, blockRowMatrix_mulVec, blockRowMatrix_mulVec,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcs : ∀ a : Fin ℓ, (∑ i : Fin d, (t i - s i) * v.ofLp (a, i)) ^ 2 ≤
      (∑ i : Fin d, (t i - s i) ^ 2) * ∑ i : Fin d, v.ofLp (a, i) ^ 2 :=
    fun a ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ t i - s i) (fun i ↦ v.ofLp (a, i))
  have hnorm_sq : ‖WithLp.toLp 2 (A.mulVec v.ofLp)‖ ^ 2 ≤
      euclideanDist d t s ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, euclideanDist_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type]
    simp_rw [hsub]
    calc ∑ a : Fin ℓ, (∑ i : Fin d, (t i - s i) * v.ofLp (a, i)) ^ 2
        ≤ ∑ a : Fin ℓ, (∑ i : Fin d, (t i - s i) ^ 2) * ∑ i : Fin d, v.ofLp (a, i) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ hcs a
      _ = (∑ i : Fin d, (t i - s i) ^ 2) * ∑ a : Fin ℓ, ∑ i : Fin d, v.ofLp (a, i) ^ 2 := by
          rw [← Finset.mul_sum]
  have hsq : ‖WithLp.toLp 2 (A.mulVec v.ofLp)‖ ^ 2 ≤
      (euclideanDist d t s * ‖v‖) ^ 2 := by
    nlinarith
  exact abs_le_of_sq_le_sq' hsq (mul_nonneg (euclideanDist_nonneg d t s) (norm_nonneg _)) |>.2

private lemma l2_opNorm_blockRowMatrix_le (ℓ d : ℕ) (t : Fin d → ℝ) :
    ‖blockRowMatrix ℓ d t‖ ≤ euclideanDist d t 0 := by
  have h0 : blockRowMatrix ℓ d (0 : Fin d → ℝ) = 0 := by
    ext a ⟨b, i⟩
    simp [blockRowMatrix]
  simpa [h0] using l2_opNorm_blockRowMatrix_sub_le ℓ d t 0

private lemma gammaFunctional_two_euclideanDist_le_gaussianWidth (d : ℕ)
    (T : Finset (Fin d → ℝ)) :
    gammaFunctional 2 (T : Set (Fin d → ℝ)) (euclideanDist d) ≤
      (200000000 : ℝ) * gaussianWidth d T := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have h1 := gammaFunctional_two_le_integral_sSup_weighted
    (μ := fun _ : Fin d ↦ (1 : ℝ)) (T := (T : Set (Fin d → ℝ)))
    (fun _ ↦ zero_le_one) (Finset.coe_nonempty.mpr hT) T.finite_toSet.isBounded
  have hweq : weightedEuclideanDist (fun _ : Fin d ↦ (1 : ℝ)) = euclideanDist d :=
    funext₂ weightedEuclideanDist_one
  rw [hweq] at h1
  simp only [Real.toNNReal_one] at h1
  have hsSup : ∀ g : Fin d → ℝ,
      sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' (T : Set (Fin d → ℝ))) =
        T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i) :=
    fun g ↦ (Finset.sup'_eq_csSup_image T hT fun t ↦ ∑ i : Fin d, g i * t i).symm
  simp_rw [hsSup] at h1
  rw [gaussianWidth_def, dite_eq_left hT]
  exact h1

private lemma gammaFunctional_two_blockRowMatrix_le (ℓ d : ℕ) (T : Finset (Fin d → ℝ)) :
    gammaFunctional 2 (blockRowMatrix ℓ d '' (T : Set (Fin d → ℝ))) matrixOpDist ≤
      (200000000 : ℝ) * gaussianWidth d T := by
  have hfin : ennrealGamma 2 (T : Set (Fin d → ℝ))
      (fun x y ↦ ENNReal.ofReal (euclideanDist d x y)) ≠ ⊤ := by
    simpa [weightedEuclideanDist_one] using
      ennrealGamma_two_weighted_ne_top_of_isBounded (d := d) (fun _ ↦ zero_le_one)
        T.finite_toSet.isBounded
  have himg := gammaFunctional_two_matrixOpDist_image_le (T := (T : Set (Fin d → ℝ)))
    (d := euclideanDist d) (f := blockRowMatrix ℓ d) (L := 1) zero_le_one
    (fun x _ y _ ↦ by simpa using l2_opNorm_blockRowMatrix_sub_le ℓ d x y) hfin
  rw [one_mul] at himg
  exact himg.trans (gammaFunctional_two_euclideanDist_le_gaussianWidth d T)

private lemma binomial_choose_le {K ℓ : ℕ} (h1ℓ : 1 ≤ ℓ) (hℓK : ℓ ≤ K) :
    (Nat.choose K ℓ : ℝ) ≤ (Real.exp 1 * K / ℓ) ^ ℓ := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (h1ℓ.trans hℓK))
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1ℓ)
  set x : ℝ := (ℓ : ℝ) / K
  have hx_pos : 0 < x := div_pos hℓ_pos hK_pos
  have hbin : (Nat.choose K ℓ : ℝ) * x ^ ℓ ≤ (1 + x) ^ K := by
    rw [add_comm, add_pow]
    have hmem : ℓ ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hℓK)
    have hsingle := Finset.single_le_sum
      (f := fun j ↦ x ^ j * (1 : ℝ) ^ (K - j) * (Nat.choose K j : ℝ))
      (fun j _ ↦ by positivity) hmem
    simpa [mul_comm, mul_assoc] using hsingle
  have hexp : (1 + x) ^ K ≤ Real.exp ℓ := by
    have hx_exp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc (1 + x) ^ K
        ≤ (Real.exp x) ^ K := pow_le_pow_left₀ (by positivity) hx_exp K
      _ = Real.exp (K * x) := (Real.exp_nat_mul x K).symm
      _ = Real.exp ℓ := by
          congr 1
          dsimp only [x]
          field_simp
  have hle : (Nat.choose K ℓ : ℝ) * x ^ ℓ ≤ Real.exp ℓ := hbin.trans hexp
  rw [← le_div_iff₀ (pow_pos hx_pos ℓ)] at hle
  refine hle.trans_eq ?_
  rw [show (ℓ : ℝ) = (ℓ : ℝ) * 1 from (mul_one _).symm, Real.exp_nat_mul]
  dsimp only [x]
  rw [div_pow, div_div_eq_mul_div, mul_one, ← mul_pow, ← div_pow]

end ChaosHelpers

/-! ### 2. Slab Chernoff Bound and Gaussian Chaos Tail Bound -/

section SingleCluster

private lemma measurable_slab_sum {d K : ℕ} (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    Measurable (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
      ∑ k : Fin K, if |⟪p.1 k, c⟫ + p.2 k| ≤ u then (1 : ℝ) else 0) := by
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hinner : Measurable
      (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ ⟪p.1 k, c⟫) := by
    have hcont : Continuous
        (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ ⟪c, p.1 k⟫) :=
      (innerSL ℝ c).continuous.comp ((continuous_apply k).comp continuous_fst)
    simpa [real_inner_comm] using hcont.measurable
  refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const
  exact continuous_abs.measurable.comp (hinner.add ((measurable_pi_apply k).comp measurable_snd))

private lemma measurable_l1_diff_sum {d K : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
      ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 c k -
        randomThresholdLayer d K p.1 p.2 x k|) := by
  have hterm : ∀ z : EuclideanSpace ℝ (Fin d), ∀ k : Fin K,
      Measurable (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
        randomThresholdLayer d K p.1 p.2 z k) := by
    intro z k
    have hinner : Measurable
        (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ ⟪p.1 k, z⟫) := by
      have hcont : Continuous
          (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ ⟪z, p.1 k⟫) :=
        (innerSL ℝ z).continuous.comp ((continuous_apply k).comp continuous_fst)
      simpa [real_inner_comm] using hcont.measurable
    simp_rw [randomThresholdLayer_apply, thresholdActivation_def]
    refine Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
    exact hinner.add ((measurable_pi_apply k).comp measurable_snd)
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    continuous_abs.measurable.comp ((hterm c k).sub (hterm x k))

private def slabIndicator {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (u : ℝ)
    (q : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  if |⟪q.1, c⟫ + q.2| ≤ u then 1 else 0

private lemma measurable_slabIndicator {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    Measurable (slabIndicator c u) := by
  have hqc_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ |⟪q.1, c⟫ + q.2|) := by
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ |⟪c, q.1⟫ + q.2|) :=
      (((innerSL ℝ c).continuous.comp continuous_fst).add continuous_snd).abs
    simpa [real_inner_comm] using hcont.measurable
  exact Measurable.ite (measurableSet_le hqc_meas measurable_const)
    measurable_const measurable_const

private lemma slabIndicator_eq_zero_or_one {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (u : ℝ)
    (q : EuclideanSpace ℝ (Fin d) × ℝ) :
    slabIndicator c u q = 0 ∨ slabIndicator c u q = 1 := by
  dsimp only [slabIndicator]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma integral_slabIndicator_le {d K : ℕ} {s lam : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (c : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    ∫ p, slabIndicator c (s / 2) (p.1 k, p.2 k) ∂(randomThresholdLaw d K lam) ≤ s / (2 * lam) := by
  have hu_pos : 0 < s / 2 := by positivity
  have hf_meas : Measurable (slabIndicator c (s / 2)) := measurable_slabIndicator c (s / 2)
  have hcoord_meas : Measurable
      (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ (p.1 k, p.2 k)) :=
    ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  have hmap_k : (randomThresholdLaw d K lam).map
      (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ (p.1 k, p.2 k)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (symmetricUniformMeasure lam) := by
    rw [randomThresholdLaw_def]
    exact ((measurePreserving_eval (fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) k).prod
      (measurePreserving_eval (fun _ : Fin K ↦ symmetricUniformMeasure lam) k)).map_eq
  have hf_int : Integrable (slabIndicator c (s / 2))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (symmetricUniformMeasure lam)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ by
      rcases slabIndicator_eq_zero_or_one c (s / 2) q with h0 | h1
      · simp [h0]
      · simp [h1])
  rw [← integral_map hcoord_meas.aemeasurable hf_meas.aestronglyMeasurable, hmap_k,
    integral_prod _ hf_int]
  have hinner : ∀ g : EuclideanSpace ℝ (Fin d),
      ∫ τ, slabIndicator c (s / 2) (g, τ) ∂(symmetricUniformMeasure lam) ≤ s / (2 * lam) := by
    intro g
    have hset : (fun τ ↦ slabIndicator c (s / 2) (g, τ)) =
        Set.indicator {τ : ℝ | |⟪g, c⟫ + τ| ≤ s / 2} 1 := by
      ext τ
      by_cases h : |⟪g, c⟫ + τ| ≤ s / 2 <;> simp [slabIndicator, Set.indicator, h]
    have hmeas_set : MeasurableSet {τ : ℝ | |⟪g, c⟫ + τ| ≤ s / 2} :=
      measurableSet_le (continuous_abs.measurable.comp (measurable_const.add measurable_id))
        measurable_const
    rw [hset, integral_indicator_one hmeas_set]
    exact (symmetricUniformMeasure_Icc_sub_le hlam ⟪g, c⟫ hu_pos.le).trans_eq (by ring)
  calc ∫ g, (∫ τ, slabIndicator c (s / 2) (g, τ) ∂(symmetricUniformMeasure lam))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
      ≤ ∫ _g : EuclideanSpace ℝ (Fin d), (s / 2) / lam
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        refine integral_mono hf_int.integral_prod_left (integrable_const _) fun g ↦ ?_
        exact (hinner g).trans_eq (by ring)
    _ = s / (2 * lam) := by simp; ring

private lemma single_cluster_term1_bound {d K : ℕ} {s lam t : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (ht : 0 < t)
    (hK : 2 * (s⁻¹ * lam * t) ≤ K) (c : EuclideanSpace ℝ (Fin d)) :
    (randomThresholdLaw d K lam).real {p |
      (3 / 2 : ℝ) * s * lam⁻¹ * K <
        ∑ k : Fin K, if |⟪p.1 k, c⟫ + p.2 k| ≤ s / 2 then (1 : ℝ) else 0} ≤ Real.exp (-t) := by
  have hf_meas : Measurable (slabIndicator c (s / 2)) := measurable_slabIndicator c (s / 2)
  have hcoord_meas : ∀ k : Fin K, Measurable
      (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ (p.1 k, p.2 k)) :=
    fun k ↦ ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  have hexp_k : ∀ k : Fin K,
      ∫ p, Real.exp (slabIndicator c (s / 2) (p.1 k, p.2 k)) ∂(randomThresholdLaw d K lam) ≤
        Real.exp (s / lam) := by
    intro k
    have hint_yk : Integrable
        (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
          slabIndicator c (s / 2) (p.1 k, p.2 k)) (randomThresholdLaw d K lam) :=
      Integrable.of_bound (hf_meas.comp (hcoord_meas k)).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by
          rcases slabIndicator_eq_zero_or_one c (s / 2) (p.1 k, p.2 k) with h0 | h1
          · simp [h0]
          · simp [h1])
    have hlin : (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
          Real.exp (slabIndicator c (s / 2) (p.1 k, p.2 k))) =
        fun p ↦ 1 + (Real.exp 1 - 1) * slabIndicator c (s / 2) (p.1 k, p.2 k) := by
      ext p
      rcases slabIndicator_eq_zero_or_one c (s / 2) (p.1 k, p.2 k) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hlin, integral_add (integrable_const 1) (hint_yk.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have he1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have hYk_nn : 0 ≤ ∫ p, slabIndicator c (s / 2) (p.1 k, p.2 k) ∂(randomThresholdLaw d K lam) :=
      integral_nonneg fun p ↦ by
        rcases slabIndicator_eq_zero_or_one c (s / 2) (p.1 k, p.2 k) with h0 | h1
        · simp [h0]
        · simp [h1]
    have h1 : 1 + (Real.exp 1 - 1) *
        (∫ p, slabIndicator c (s / 2) (p.1 k, p.2 k) ∂(randomThresholdLaw d K lam)) ≤
        1 + 2 * (s / (2 * lam)) := by
      nlinarith [integral_slabIndicator_le hlam hs c k]
    have h2 : 1 + 2 * (s / (2 * lam)) = 1 + s / lam := by
      field_simp [hlam.ne']
    exact (h1.trans_eq h2).trans (by linarith [Real.add_one_le_exp (s / lam)])
  have hindep : iIndepFun
      (fun (k : Fin K) (p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) ↦
        slabIndicator c (s / 2) (p.1 k, p.2 k))
      (randomThresholdLaw d K lam) :=
    (iIndepFun_randomThresholdLaw_coord d K lam).comp (fun _ q ↦ slabIndicator c (s / 2) q)
      fun _ ↦ hf_meas
  have hprod_int : (∫ p, ∏ k : Fin K, Real.exp (slabIndicator c (s / 2) (p.1 k, p.2 k))
        ∂(randomThresholdLaw d K lam)) =
      ∏ k : Fin K, ∫ p, Real.exp (slabIndicator c (s / 2) (p.1 k, p.2 k))
        ∂(randomThresholdLaw d K lam) :=
    iIndepFun.integral_fun_prod_comp (f := fun (_ : Fin K) (x : ℝ) ↦ Real.exp x)
      hindep (fun k ↦ (hf_meas.comp (hcoord_meas k)).aemeasurable)
      fun _ ↦ measurable_exp.aestronglyMeasurable
  have hprod_le : (∫ p, Real.exp (∑ k : Fin K, slabIndicator c (s / 2) (p.1 k, p.2 k))
        ∂(randomThresholdLaw d K lam)) ≤ Real.exp (s * lam⁻¹ * K) := by
    have hrew : (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
          Real.exp (∑ k : Fin K, slabIndicator c (s / 2) (p.1 k, p.2 k))) =
        fun p ↦ ∏ k : Fin K, Real.exp (slabIndicator c (s / 2) (p.1 k, p.2 k)) := by
      ext p; exact Real.exp_sum Finset.univ _
    rw [hrew, hprod_int]
    have hprod_bound :
        ∏ k : Fin K, ∫ p, Real.exp (slabIndicator c (s / 2) (p.1 k, p.2 k))
          ∂(randomThresholdLaw d K lam) ≤
        ∏ _k : Fin K, Real.exp (s / lam) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin K)) (by simp) fun a s_set ha ih ↦ ?_
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hexp_k a) ih
        (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le
    calc ∏ k : Fin K, ∫ p, Real.exp (slabIndicator c (s / 2) (p.1 k, p.2 k))
            ∂(randomThresholdLaw d K lam)
        ≤ ∏ _k : Fin K, Real.exp (s / lam) := hprod_bound
      _ = Real.exp (s / lam) ^ K := by simp
      _ = Real.exp (K * (s / lam)) := (Real.exp_nat_mul _ K).symm
      _ = Real.exp (s * lam⁻¹ * K) := by congr 1; ring
  have hsub_markov : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
      (3 / 2 : ℝ) * s * lam⁻¹ * K <
        ∑ k : Fin K, slabIndicator c (s / 2) (p.1 k, p.2 k)} ⊆
      {p | Real.exp ((3 / 2 : ℝ) * s * lam⁻¹ * K) ≤
        Real.exp (∑ k : Fin K, slabIndicator c (s / 2) (p.1 k, p.2 k))} :=
    fun _ hp ↦ Real.exp_le_exp.mpr (le_of_lt hp)
  have hint_sum : Integrable
      (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
        Real.exp (∑ k : Fin K, slabIndicator c (s / 2) (p.1 k, p.2 k)))
      (randomThresholdLaw d K lam) := by
    refine Integrable.of_bound
      ((Finset.measurable_sum Finset.univ fun k _ ↦
        hf_meas.comp (hcoord_meas k)).exp).aestronglyMeasurable
      (Real.exp K) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    calc ∑ k : Fin K, slabIndicator c (s / 2) (p.1 k, p.2 k)
        ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          rcases slabIndicator_eq_zero_or_one c (s / 2) (p.1 k, p.2 k) with h0 | h1
          · rw [h0]; exact zero_le_one
          · rw [h1]
      _ = K := by simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := randomThresholdLaw d K lam)
    (ae_of_all _ fun p ↦ (Real.exp_pos _).le) hint_sum
    (Real.exp ((3 / 2 : ℝ) * s * lam⁻¹ * K))
  have hmeas_le : (randomThresholdLaw d K lam).real
      {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
        (3 / 2 : ℝ) * s * lam⁻¹ * K <
          ∑ k : Fin K, if |⟪p.1 k, c⟫ + p.2 k| ≤ s / 2 then (1 : ℝ) else 0} ≤
      Real.exp (-((3 / 2 : ℝ) * s * lam⁻¹ * K)) * Real.exp (s * lam⁻¹ * K) := by
    have h1 : Real.exp ((3 / 2 : ℝ) * s * lam⁻¹ * K) *
        (randomThresholdLaw d K lam).real
          {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
            (3 / 2 : ℝ) * s * lam⁻¹ * K <
              ∑ k : Fin K, slabIndicator c (s / 2) (p.1 k, p.2 k)} ≤
        Real.exp (s * lam⁻¹ * K) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub_markov)
        (Real.exp_pos _).le).trans (hmarkov.trans hprod_le)
    rw [← mul_le_mul_iff_of_pos_left (Real.exp_pos ((3 / 2 : ℝ) * s * lam⁻¹ * K))]
    calc Real.exp ((3 / 2 : ℝ) * s * lam⁻¹ * K) *
          (randomThresholdLaw d K lam).real
            {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
              (3 / 2 : ℝ) * s * lam⁻¹ * K <
                ∑ k : Fin K, if |⟪p.1 k, c⟫ + p.2 k| ≤ s / 2 then (1 : ℝ) else 0}
        ≤ Real.exp (s * lam⁻¹ * K) := h1
      _ = Real.exp ((3 / 2 : ℝ) * s * lam⁻¹ * K) *
            (Real.exp (-((3 / 2 : ℝ) * s * lam⁻¹ * K)) * Real.exp (s * lam⁻¹ * K)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine hmeas_le.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hrew : -((3 / 2 : ℝ) * s * lam⁻¹ * K) + s * lam⁻¹ * K =
      -(1 / 2 : ℝ) * (s * lam⁻¹ * K) := by ring
  rw [hrew]
  have ht_le : t ≤ (1 / 2 : ℝ) * (s * lam⁻¹ * K) := by
    have h1 : 2 * t ≤ s * lam⁻¹ * K := by
      calc 2 * t = (s * lam⁻¹) * (2 * (s⁻¹ * lam * t)) := by
            field_simp [hs.ne', hlam.ne']
        _ ≤ (s * lam⁻¹) * K := mul_le_mul_of_nonneg_left hK (by positivity)
        _ = s * lam⁻¹ * K := by ring
    linarith
  linarith

private lemma two_mul_sq_add_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma chaos_exponent_le {γ₂ dF d₂ w r s L : ℝ} {ℓ : ℕ}
    (hs : 0 < s) (hr : 0 < r) (hL : 0 < L) (h1ℓ : 1 ≤ ℓ)
    (hγ₂_nn : 0 ≤ γ₂) (hd₂_pos : 0 < d₂) (hd₂_le_dF : d₂ ≤ dF)
    (hγ₂_le : γ₂ ≤ 200000000 * w) (hdF_le : dF ≤ Real.sqrt ℓ * r) (hd₂_le : d₂ ≤ r)
    (hw_sq_le : w ^ 2 ≤ (1 / (3 * 10 ^ 25 : ℝ)) * (ℓ : ℝ) * s ^ 2)
    (hr_sq_le : r ^ 2 ≤ (1 / 10 ^ 10 : ℝ) * s ^ 2)
    (hr_sq_L : r ^ 2 * L ≤ (1 / 10 ^ 10 : ℝ) * s ^ 2) :
    252000 * (γ₂ * (γ₂ + dF) + dF * d₂) + (ℓ : ℝ) * s ^ 2 / 16 ≤ (ℓ : ℝ) * s ^ 2 / 8 ∧
      7 * (ℓ : ℝ) * L ≤ (1 / 5000000 : ℝ) *
        min (((ℓ : ℝ) * s ^ 2 / 16) ^ 2 / (d₂ * (γ₂ + dF)) ^ 2)
            (((ℓ : ℝ) * s ^ 2 / 16) / d₂ ^ 2) := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1ℓ)
  have h1ℓ_real : (1 : ℝ) ≤ ℓ := by exact_mod_cast h1ℓ
  have hw2_nn : 0 ≤ 200000000 * w := hγ₂_nn.trans hγ₂_le
  have hγdF_nn : 0 ≤ γ₂ + dF := by linarith
  have hsq_r : (Real.sqrt ℓ * r) ^ 2 = (ℓ : ℝ) * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
  have hrℓ_le : (ℓ : ℝ) * r ^ 2 ≤ (1 / 10 ^ 10 : ℝ) * (ℓ : ℝ) * s ^ 2 := by
    calc (ℓ : ℝ) * r ^ 2 ≤ (ℓ : ℝ) * ((1 / 10 ^ 10 : ℝ) * s ^ 2) :=
          mul_le_mul_of_nonneg_left hr_sq_le (Nat.cast_nonneg ℓ)
      _ = (1 / 10 ^ 10 : ℝ) * (ℓ : ℝ) * s ^ 2 := by ring
  have hr_le_ℓ : r ^ 2 ≤ (1 / 10 ^ 10 : ℝ) * (ℓ : ℝ) * s ^ 2 := by
    calc r ^ 2 ≤ 1 * ((1 / 10 ^ 10 : ℝ) * s ^ 2) := by simpa using hr_sq_le
      _ ≤ (ℓ : ℝ) * ((1 / 10 ^ 10 : ℝ) * s ^ 2) :=
          mul_le_mul_of_nonneg_right h1ℓ_real (by positivity)
      _ = (1 / 10 ^ 10 : ℝ) * (ℓ : ℝ) * s ^ 2 := by ring
  have hE_bound : 252000 * (γ₂ * (γ₂ + dF) + dF * d₂) + (ℓ : ℝ) * s ^ 2 / 16 ≤
      (ℓ : ℝ) * s ^ 2 / 8 := by
    have hE1 : γ₂ * (γ₂ + dF) + dF * d₂ ≤
        (200000000 * w) * (200000000 * w + Real.sqrt ℓ * r) + (Real.sqrt ℓ * r) * r := by
      gcongr
    have hcross1 : (200000000 * w) * (Real.sqrt ℓ * r) ≤
        (200000000 * w) ^ 2 + (Real.sqrt ℓ * r) ^ 2 := by
      nlinarith [sq_nonneg (200000000 * w - Real.sqrt ℓ * r)]
    have hcross2 : (Real.sqrt ℓ * r) * r ≤ (Real.sqrt ℓ * r) ^ 2 + r ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt ℓ * r - r)]
    have hcoef : (8 : ℝ) * 10 ^ 16 * (1 / (3 * 10 ^ 25)) +
        2 * (1 / 10 ^ 10) + 1 / 10 ^ 10 ≤ 3 / 10 ^ 9 := by norm_num
    have hE2 : γ₂ * (γ₂ + dF) + dF * d₂ ≤ (3 / 10 ^ 9 : ℝ) * (ℓ : ℝ) * s ^ 2 := by
      calc γ₂ * (γ₂ + dF) + dF * d₂
          ≤ 2 * (200000000 * w) ^ 2 + 2 * (Real.sqrt ℓ * r) ^ 2 + r ^ 2 := by linarith
        _ = 8 * 10 ^ 16 * w ^ 2 + 2 * ((ℓ : ℝ) * r ^ 2) + r ^ 2 := by rw [hsq_r]; ring
        _ ≤ 8 * 10 ^ 16 * ((1 / (3 * 10 ^ 25 : ℝ)) * (ℓ : ℝ) * s ^ 2) +
              2 * ((1 / 10 ^ 10 : ℝ) * (ℓ : ℝ) * s ^ 2) +
              ((1 / 10 ^ 10 : ℝ) * (ℓ : ℝ) * s ^ 2) := by gcongr
        _ = ((8 : ℝ) * 10 ^ 16 * (1 / (3 * 10 ^ 25)) +
              2 * (1 / 10 ^ 10) + 1 / 10 ^ 10) * ((ℓ : ℝ) * s ^ 2) := by ring
        _ ≤ (3 / 10 ^ 9 : ℝ) * ((ℓ : ℝ) * s ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (3 / 10 ^ 9 : ℝ) * (ℓ : ℝ) * s ^ 2 := by ring
    have hls_nn : 0 ≤ (ℓ : ℝ) * s ^ 2 := by positivity
    linarith
  refine ⟨hE_bound, ?_⟩
  set τ : ℝ := (ℓ : ℝ) * s ^ 2 / 16
  have hτ_pos : 0 < τ := by positivity
  set V : ℝ := d₂ * (γ₂ + dF)
  set U : ℝ := d₂ ^ 2
  have hV_pos : 0 < V := mul_pos hd₂_pos (by linarith)
  have hV_sq_le : V ^ 2 ≤ r ^ 2 * (ℓ : ℝ) * s ^ 2 := by
    have hV1 : V ≤ r * (200000000 * w + Real.sqrt ℓ * r) := by
      dsimp only [V]; gcongr
    have hV2 : V ^ 2 ≤ (r * (200000000 * w + Real.sqrt ℓ * r)) ^ 2 :=
      pow_le_pow_left₀ hV_pos.le hV1 2
    have hsq2 := two_mul_sq_add_sq (200000000 * w) (Real.sqrt ℓ * r)
    have hcoef : (8 : ℝ) * 10 ^ 16 * (1 / (3 * 10 ^ 25)) + 2 * (1 / 10 ^ 10) ≤ 1 := by norm_num
    have hbr : (200000000 * w + Real.sqrt ℓ * r) ^ 2 ≤ (ℓ : ℝ) * s ^ 2 := by
      calc (200000000 * w + Real.sqrt ℓ * r) ^ 2
          ≤ 8 * 10 ^ 16 * w ^ 2 + 2 * ((ℓ : ℝ) * r ^ 2) := by
            refine hsq2.trans_eq ?_; rw [hsq_r]; ring
        _ ≤ 8 * 10 ^ 16 * ((1 / (3 * 10 ^ 25 : ℝ)) * (ℓ : ℝ) * s ^ 2) +
              2 * ((1 / 10 ^ 10 : ℝ) * (ℓ : ℝ) * s ^ 2) := by gcongr
        _ = ((8 : ℝ) * 10 ^ 16 * (1 / (3 * 10 ^ 25)) + 2 * (1 / 10 ^ 10)) *
              ((ℓ : ℝ) * s ^ 2) := by ring
        _ ≤ 1 * ((ℓ : ℝ) * s ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (ℓ : ℝ) * s ^ 2 := one_mul _
    calc V ^ 2
        ≤ r ^ 2 * (200000000 * w + Real.sqrt ℓ * r) ^ 2 := by simpa [mul_pow] using hV2
      _ ≤ r ^ 2 * ((ℓ : ℝ) * s ^ 2) := mul_le_mul_of_nonneg_left hbr (sq_nonneg r)
      _ = r ^ 2 * (ℓ : ℝ) * s ^ 2 := by ring
  have hV_sq_pos : 0 < V ^ 2 := sq_pos_of_pos hV_pos
  have hU_pos : 0 < U := sq_pos_of_pos hd₂_pos
  have hU_le : U ≤ r ^ 2 := pow_le_pow_left₀ hd₂_pos.le hd₂_le 2
  have hsr_ge : (10 ^ 10 : ℝ) * L ≤ s ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr)]
    nlinarith
  have htermV : 7 * (ℓ : ℝ) * L ≤ (1 / 5000000 : ℝ) * (τ ^ 2 / V ^ 2) := by
    have hdivV : τ ^ 2 / (r ^ 2 * (ℓ : ℝ) * s ^ 2) ≤ τ ^ 2 / V ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg τ) hV_sq_pos hV_sq_le
    have hcalc : τ ^ 2 / (r ^ 2 * (ℓ : ℝ) * s ^ 2) = ((ℓ : ℝ) / 256) * (s ^ 2 / r ^ 2) := by
      dsimp only [τ]
      field_simp [hr.ne', hℓ_pos.ne', hs.ne']
      ring
    have hcoefV : (7 : ℝ) ≤ (1 / 5000000 : ℝ) * ((1 / 256 : ℝ) * 10 ^ 10) := by norm_num
    have hℓL_nn : 0 ≤ (ℓ : ℝ) * L := by positivity
    calc 7 * (ℓ : ℝ) * L = 7 * ((ℓ : ℝ) * L) := by ring
      _ ≤ ((1 / 5000000 : ℝ) * ((1 / 256 : ℝ) * 10 ^ 10)) * ((ℓ : ℝ) * L) :=
          mul_le_mul_of_nonneg_right hcoefV hℓL_nn
      _ = (1 / 5000000 : ℝ) * (((ℓ : ℝ) / 256) * ((10 ^ 10 : ℝ) * L)) := by ring
      _ ≤ (1 / 5000000 : ℝ) * (((ℓ : ℝ) / 256) * (s ^ 2 / r ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsr_ge (by positivity))
            (by positivity)
      _ = (1 / 5000000 : ℝ) * (τ ^ 2 / (r ^ 2 * (ℓ : ℝ) * s ^ 2)) := by rw [hcalc]
      _ ≤ (1 / 5000000 : ℝ) * (τ ^ 2 / V ^ 2) := mul_le_mul_of_nonneg_left hdivV (by positivity)
  have htermU : 7 * (ℓ : ℝ) * L ≤ (1 / 5000000 : ℝ) * (τ / U) := by
    have hdivU : τ / r ^ 2 ≤ τ / U := div_le_div_of_nonneg_left hτ_pos.le hU_pos hU_le
    have hcalc : τ / r ^ 2 = ((ℓ : ℝ) / 16) * (s ^ 2 / r ^ 2) := by
      dsimp only [τ]
      field_simp [hr.ne']
    have hcoefU : (7 : ℝ) ≤ (1 / 5000000 : ℝ) * ((1 / 16 : ℝ) * 10 ^ 10) := by norm_num
    have hℓL_nn : 0 ≤ (ℓ : ℝ) * L := by positivity
    calc 7 * (ℓ : ℝ) * L = 7 * ((ℓ : ℝ) * L) := by ring
      _ ≤ ((1 / 5000000 : ℝ) * ((1 / 16 : ℝ) * 10 ^ 10)) * ((ℓ : ℝ) * L) :=
          mul_le_mul_of_nonneg_right hcoefU hℓL_nn
      _ = (1 / 5000000 : ℝ) * (((ℓ : ℝ) / 16) * ((10 ^ 10 : ℝ) * L)) := by ring
      _ ≤ (1 / 5000000 : ℝ) * (((ℓ : ℝ) / 16) * (s ^ 2 / r ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsr_ge (by positivity))
            (by positivity)
      _ = (1 / 5000000 : ℝ) * (τ / r ^ 2) := by rw [hcalc]
      _ ≤ (1 / 5000000 : ℝ) * (τ / U) := mul_le_mul_of_nonneg_left hdivU (by positivity)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min htermV htermU

private lemma one_lt_log_exp_mul_div {s lam : ℝ} (hs : 0 < s) (hslam : s < lam) :
    1 < Real.log (Real.exp 1 * lam / s) := by
  have harg : Real.exp 1 < Real.exp 1 * lam / s := by
    have h1 : 1 < lam / s := (one_lt_div hs).mpr hslam
    calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
      _ < Real.exp 1 * (lam / s) := mul_lt_mul_of_pos_left h1 (Real.exp_pos 1)
      _ = Real.exp 1 * lam / s := by ring
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) harg

private lemma single_cluster_single_subset_chaos_bound {d K ℓ : ℕ} {s r lam : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (hslam : s < lam) (hr : 0 < r) (h1ℓ : 1 ≤ ℓ)
    {c : EuclideanSpace ℝ (Fin d)} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_ne : X.Nonempty) (hXc : ∀ x ∈ X, ‖x - c‖ ≤ r)
    (hr_rad : r ≤ (1 / 100000 : ℝ) * (s / Real.sqrt (Real.log (Real.exp 1 * lam / s))))
    (hℓ_lb : (3 / 2 : ℝ) * s * lam⁻¹ * K ≤ ℓ)
    (hK_gw : (2 * 10 ^ 25 : ℝ) *
      (lam * (s ^ 3)⁻¹ * gaussianWidth d (X.image WithLp.ofLp) ^ 2) ≤ K)
    (J : Finset (Fin K)) (hJ : J.card = ℓ) :
    (randomThresholdLaw d K lam).real {p |
      ∃ x ∈ X, (ℓ : ℝ) * (s / 2) ^ 2 < ∑ k ∈ J, ⟪p.1 k, x - c⟫ ^ 2} ≤
      2 * Real.exp (-7 * (ℓ : ℝ) * Real.log (Real.exp 1 * lam / s)) := by
  classical
  set L : ℝ := Real.log (Real.exp 1 * lam / s)
  have hL_gt1 : 1 < L := one_lt_log_exp_mul_div hs hslam
  have hsqrtL_gt1 : 1 < Real.sqrt L := (Real.lt_sqrt zero_le_one).mpr (by simpa using hL_gt1)
  have hr_le_cs : r ≤ (1 / 100000 : ℝ) * s := by
    have hdiv : s / Real.sqrt L ≤ s := div_le_self hs.le hsqrtL_gt1.le
    exact hr_rad.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
  have hr_sq_le : r ^ 2 ≤ (1 / 10 ^ 10 : ℝ) * s ^ 2 := by
    have h2 := pow_le_pow_left₀ hr.le hr_le_cs 2
    nlinarith
  have hr_sq_L : r ^ 2 * L ≤ (1 / 10 ^ 10 : ℝ) * s ^ 2 := by
    have h1 : r * Real.sqrt L ≤ (1 / 100000 : ℝ) * s := by
      calc r * Real.sqrt L
          ≤ ((1 / 100000 : ℝ) * (s / Real.sqrt L)) * Real.sqrt L :=
            mul_le_mul_of_nonneg_right hr_rad (Real.sqrt_nonneg L)
        _ = (1 / 100000 : ℝ) * s := by
            rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
    have hsq : (r * Real.sqrt L) ^ 2 ≤ ((1 / 100000 : ℝ) * s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    nlinarith
  set T : Finset (Fin d → ℝ) := X.image (fun x ↦ WithLp.ofLp (x - c))
  have hT_ne : T.Nonempty := hX_ne.image _
  let 𝒜 : Set (Matrix (Fin ℓ) (Fin ℓ × Fin d) ℝ) :=
    blockRowMatrix ℓ d '' (T : Set (Fin d → ℝ))
  have h𝒜_ne : 𝒜.Nonempty := (Finset.coe_nonempty.mpr hT_ne).image _
  have h𝒜_bdd : Bornology.IsBounded 𝒜 := (T.finite_toSet.image (blockRowMatrix ℓ d)).isBounded
  rcases eq_or_lt_of_le (matrixOpRadius_nonneg 𝒜) with hd₂0 | hd₂_pos
  · have hemp : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
        ∃ x ∈ X, (ℓ : ℝ) * (s / 2) ^ 2 < ∑ k ∈ J, ⟪p.1 k, x - c⟫ ^ 2} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro x hx
      have hA_mem : blockRowMatrix ℓ d (WithLp.ofLp (x - c)) ∈ 𝒜 :=
        ⟨WithLp.ofLp (x - c), Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩
      have hA_norm0 : ‖blockRowMatrix ℓ d (WithLp.ofLp (x - c))‖ = 0 :=
        le_antisymm ((l2_opNorm_le_matrixOpRadius h𝒜_bdd hA_mem).trans hd₂0.symm.le)
          (norm_nonneg _)
      have hA0 : blockRowMatrix ℓ d (WithLp.ofLp (x - c)) = 0 := norm_eq_zero.mp hA_norm0
      have hxc0 : x - c = 0 := by
        ext i
        have ha0 : (⟨0, h1ℓ⟩ : Fin ℓ) = ⟨0, h1ℓ⟩ := rfl
        have hentry := congrArg (fun M : Matrix (Fin ℓ) (Fin ℓ × Fin d) ℝ ↦
          M ⟨0, h1ℓ⟩ (⟨0, h1ℓ⟩, i)) hA0
        simpa [blockRowMatrix, ha0] using hentry
      simp only [hxc0, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
    rw [hemp, measureReal_empty]
    positivity
  let fJ : Fin ℓ ↪ Fin K := (J.orderEmbOfFin hJ).toEmbedding
  have hφ_mp := measurePreserving_subBlock_randomThresholdLaw (d := d) (K := K) lam fJ
  have hT_norm_sq : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, (x - c).ofLp i ^ 2 = ‖x - c‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hT_dist_le : ∀ tvec ∈ T, euclideanDist d tvec 0 ≤ r := by
    intro tvec htvec
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp htvec
    rw [euclideanDist_def]
    simp only [Pi.zero_apply, sub_zero]
    rw [hT_norm_sq x, Real.sqrt_sq (norm_nonneg _)]
    exact hXc x hx
  have hJ_sum_eq : ∀ p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ),
      ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ k ∈ J, ⟪p.1 k, x - c⟫ ^ 2 =
        ‖WithLp.toLp 2 ((blockRowMatrix ℓ d (WithLp.ofLp (x - c))).mulVec
          (fun a : Fin ℓ × Fin d ↦ (p.1 (fJ a.1)).ofLp a.2))‖ ^ 2 := by
    intro p x
    rw [norm_toLp_blockRowMatrix_mulVec_sq]
    refine (Finset.sum_bij (fun a _ ↦ fJ a)
      (fun a _ ↦ J.orderEmbOfFin_mem hJ a)
      (fun _ _ _ _ h ↦ fJ.injective h)
      (fun k hk ↦ ?_)
      (fun a _ ↦ ?_)).symm
    · refine ⟨(J.orderIsoOfFin hJ).symm ⟨k, hk⟩, Finset.mem_univ _, ?_⟩
      exact Subtype.ext_iff.mp ((J.orderIsoOfFin hJ).apply_symm_apply ⟨k, hk⟩)
    · congr 1
  have hFrob_le : ∀ tvec ∈ T, Matrix.matrixFrobNorm (blockRowMatrix ℓ d tvec) ^ 2 ≤
      (ℓ : ℝ) * s ^ 2 / 8 := by
    intro tvec htvec
    rw [matrixFrobNorm_blockRowMatrix_sq]
    have hsum_le : ∑ i : Fin d, tvec i ^ 2 ≤ r ^ 2 := by
      have hd := hT_dist_le tvec htvec
      rw [euclideanDist_def] at hd
      simp only [Pi.zero_apply, sub_zero] at hd
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    have hr_sq_s : r ^ 2 ≤ s ^ 2 / 8 := by nlinarith [sq_nonneg s]
    calc (ℓ : ℝ) * ∑ i : Fin d, tvec i ^ 2
        ≤ (ℓ : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg ℓ)
      _ ≤ (ℓ : ℝ) * (s ^ 2 / 8) := mul_le_mul_of_nonneg_left hr_sq_s (Nat.cast_nonneg ℓ)
      _ = (ℓ : ℝ) * s ^ 2 / 8 := by ring
  have hw_eq : gaussianWidth d T = gaussianWidth d (X.image WithLp.ofLp) := by
    have himg : T = (X.image WithLp.ofLp).image (fun v i ↦ v i - c.ofLp i) := by
      rw [Finset.image_image]
      rfl
    rw [himg, gaussianWidth_sub_const]
  have hγ₂_le : gammaFunctional 2 𝒜 matrixOpDist ≤
      (200000000 : ℝ) * gaussianWidth d (X.image WithLp.ofLp) := by
    simpa [𝒜, hw_eq] using gammaFunctional_two_blockRowMatrix_le ℓ d T
  have hdF_le : matrixFrobRadius 𝒜 ≤ Real.sqrt ℓ * r := by
    refine (matrixFrobRadius_le_iff h𝒜_ne h𝒜_bdd).mpr ?_
    rintro A ⟨tvec, htvec, rfl⟩
    have hsq : Matrix.matrixFrobNorm (blockRowMatrix ℓ d tvec) ^ 2 ≤ (Real.sqrt ℓ * r) ^ 2 := by
      rw [matrixFrobNorm_blockRowMatrix_sq]
      have hd := hT_dist_le tvec htvec
      rw [euclideanDist_def] at hd
      simp only [Pi.zero_apply, sub_zero] at hd
      have hdsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hdsq
      have h1 : (ℓ : ℝ) * ∑ i : Fin d, tvec i ^ 2 ≤ (ℓ : ℝ) * r ^ 2 :=
        mul_le_mul_of_nonneg_left hdsq (Nat.cast_nonneg ℓ)
      simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)] using h1
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hd₂_le : matrixOpRadius 𝒜 ≤ r := by
    refine (matrixOpRadius_le_iff h𝒜_ne h𝒜_bdd).mpr ?_
    rintro A ⟨tvec, htvec, rfl⟩
    exact (l2_opNorm_blockRowMatrix_le ℓ d tvec).trans (hT_dist_le tvec htvec)
  have hw_sq_le : gaussianWidth d (X.image WithLp.ofLp) ^ 2 ≤
      (1 / (3 * 10 ^ 25 : ℝ)) * (ℓ : ℝ) * s ^ 2 := by
    have h1 : (3 * 10 ^ 25 : ℝ) * s⁻¹ ^ 2 * gaussianWidth d (X.image WithLp.ofLp) ^ 2 ≤ ℓ := by
      calc (3 * 10 ^ 25 : ℝ) * s⁻¹ ^ 2 * gaussianWidth d (X.image WithLp.ofLp) ^ 2
          = ((3 / 2 : ℝ) * s * lam⁻¹) *
              ((2 * 10 ^ 25 : ℝ) * (lam * (s ^ 3)⁻¹ *
                gaussianWidth d (X.image WithLp.ofLp) ^ 2)) := by
            field_simp [hs.ne', hlam.ne']
        _ ≤ ((3 / 2 : ℝ) * s * lam⁻¹) * K :=
            mul_le_mul_of_nonneg_left hK_gw (by positivity)
        _ ≤ ℓ := hℓ_lb
    calc gaussianWidth d (X.image WithLp.ofLp) ^ 2
        = ((1 / (3 * 10 ^ 25 : ℝ)) * s ^ 2) *
            ((3 * 10 ^ 25 : ℝ) * s⁻¹ ^ 2 * gaussianWidth d (X.image WithLp.ofLp) ^ 2) := by
          field_simp [hs.ne']
      _ ≤ ((1 / (3 * 10 ^ 25 : ℝ)) * s ^ 2) * ℓ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / (3 * 10 ^ 25 : ℝ)) * (ℓ : ℝ) * s ^ 2 := by ring
  have hd₂_le_dF : matrixOpRadius 𝒜 ≤ matrixFrobRadius 𝒜 := by
    refine (matrixOpRadius_le_iff h𝒜_ne h𝒜_bdd).mpr fun A hA ↦ ?_
    exact (Matrix.l2_opNorm_le_matrixFrobNorm A).trans
      (matrixFrobNorm_le_matrixFrobRadius h𝒜_bdd hA)
  obtain ⟨hE_le, hmin_le⟩ := chaos_exponent_le hs hr (by linarith) h1ℓ
    (gammaFunctional_nonneg _ _ _) hd₂_pos hd₂_le_dF
    hγ₂_le hdF_le hd₂_le hw_sq_le hr_sq_le hr_sq_L
  have hτ_pos : 0 < (ℓ : ℝ) * s ^ 2 / 16 :=
    div_pos (mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1ℓ)) (sq_pos_of_pos hs))
      (by norm_num)
  have htail := gaussianChaos_real_tail_le h𝒜_bdd hτ_pos
  dsimp only at htail
  have hsub_chaos : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
      ∃ x ∈ X, (ℓ : ℝ) * (s / 2) ^ 2 < ∑ k ∈ J, ⟪p.1 k, x - c⟫ ^ 2} ⊆
      (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
        fun a : Fin ℓ × Fin d ↦ (p.1 (fJ a.1)).ofLp a.2) ⁻¹'
        {ξ : Fin ℓ × Fin d → ℝ |
          252000 * (gammaFunctional 2 𝒜 matrixOpDist *
            (gammaFunctional 2 𝒜 matrixOpDist + matrixFrobRadius 𝒜) +
            matrixFrobRadius 𝒜 * matrixOpRadius 𝒜) + (ℓ : ℝ) * s ^ 2 / 16 ≤
          matrixChaosSup 𝒜 ξ} := by
    rintro p ⟨x, hx, hsum⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have htvec : WithLp.ofLp (x - c) ∈ T := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    set A := blockRowMatrix ℓ d (WithLp.ofLp (x - c))
    have hA_mem : A ∈ 𝒜 := ⟨WithLp.ofLp (x - c), htvec, rfl⟩
    have hnorm_sq : ‖WithLp.toLp 2 (A.mulVec
        (fun a : Fin ℓ × Fin d ↦ (p.1 (fJ a.1)).ofLp a.2))‖ ^ 2 =
        ∑ k ∈ J, ⟪p.1 k, x - c⟫ ^ 2 := (hJ_sum_eq p x).symm
    have hFrob := hFrob_le (WithLp.ofLp (x - c)) htvec
    have hchaos_ge : (ℓ : ℝ) * s ^ 2 / 8 ≤
        matrixChaosSup 𝒜 (fun a : Fin ℓ × Fin d ↦ (p.1 (fJ a.1)).ofLp a.2) := by
      have h1 : (ℓ : ℝ) * s ^ 2 / 8 ≤
          |‖WithLp.toLp 2 (A.mulVec (fun a : Fin ℓ × Fin d ↦ (p.1 (fJ a.1)).ofLp a.2))‖ ^ 2 -
            Matrix.matrixFrobNorm A ^ 2| := by
        have hdiff : (ℓ : ℝ) * s ^ 2 / 8 ≤
            ‖WithLp.toLp 2 (A.mulVec (fun a : Fin ℓ × Fin d ↦ (p.1 (fJ a.1)).ofLp a.2))‖ ^ 2 -
              Matrix.matrixFrobNorm A ^ 2 := by
          have hquarter : (ℓ : ℝ) * (s / 2) ^ 2 = (ℓ : ℝ) * s ^ 2 / 4 := by ring
          linarith [hquarter]
        exact hdiff.trans (le_abs_self _)
      exact h1.trans (abs_norm_sq_sub_frob_le_matrixChaosSup h𝒜_bdd hA_mem _)
    exact hE_le.trans hchaos_ge
  have hmeas_chaos : MeasurableSet
      {ξ : Fin ℓ × Fin d → ℝ |
        252000 * (gammaFunctional 2 𝒜 matrixOpDist *
          (gammaFunctional 2 𝒜 matrixOpDist + matrixFrobRadius 𝒜) +
          matrixFrobRadius 𝒜 * matrixOpRadius 𝒜) + (ℓ : ℝ) * s ^ 2 / 16 ≤
        matrixChaosSup 𝒜 ξ} :=
    measurableSet_le measurable_const (measurable_matrixChaosSup h𝒜_bdd)
  have hprob_le : (randomThresholdLaw d K lam).real {p |
      ∃ x ∈ X, (ℓ : ℝ) * (s / 2) ^ 2 < ∑ k ∈ J, ⟪p.1 k, x - c⟫ ^ 2} ≤
      2 * Real.exp (-(1 / 5000000 : ℝ) *
        min (((ℓ : ℝ) * s ^ 2 / 16) ^ 2 /
              (matrixOpRadius 𝒜 *
                (gammaFunctional 2 𝒜 matrixOpDist + matrixFrobRadius 𝒜)) ^ 2)
            (((ℓ : ℝ) * s ^ 2 / 16) / matrixOpRadius 𝒜 ^ 2)) := by
    calc (randomThresholdLaw d K lam).real {p |
          ∃ x ∈ X, (ℓ : ℝ) * (s / 2) ^ 2 < ∑ k ∈ J, ⟪p.1 k, x - c⟫ ^ 2}
        ≤ (randomThresholdLaw d K lam).real
            ((fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
              fun a : Fin ℓ × Fin d ↦ (p.1 (fJ a.1)).ofLp a.2) ⁻¹'
              {ξ : Fin ℓ × Fin d → ℝ |
                252000 * (gammaFunctional 2 𝒜 matrixOpDist *
                  (gammaFunctional 2 𝒜 matrixOpDist + matrixFrobRadius 𝒜) +
                  matrixFrobRadius 𝒜 * matrixOpRadius 𝒜) + (ℓ : ℝ) * s ^ 2 / 16 ≤
                matrixChaosSup 𝒜 ξ}) :=
          measureReal_mono hsub_chaos
      _ = (Measure.pi fun _ : Fin ℓ × Fin d ↦ gaussianReal 0 1).real
            {ξ : Fin ℓ × Fin d → ℝ |
              252000 * (gammaFunctional 2 𝒜 matrixOpDist *
                (gammaFunctional 2 𝒜 matrixOpDist + matrixFrobRadius 𝒜) +
                matrixFrobRadius 𝒜 * matrixOpRadius 𝒜) + (ℓ : ℝ) * s ^ 2 / 16 ≤
              matrixChaosSup 𝒜 ξ} := by
          rw [measureReal_def, measureReal_def,
            hφ_mp.measure_preimage hmeas_chaos.nullMeasurableSet]
      _ ≤ 2 * Real.exp (-(1 / 5000000 : ℝ) *
            min (((ℓ : ℝ) * s ^ 2 / 16) ^ 2 /
                  (matrixOpRadius 𝒜 *
                    (gammaFunctional 2 𝒜 matrixOpDist + matrixFrobRadius 𝒜)) ^ 2)
                (((ℓ : ℝ) * s ^ 2 / 16) / matrixOpRadius 𝒜 ^ 2)) := htail
  refine hprob_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hneg : -(1 / 5000000 : ℝ) *
      min (((ℓ : ℝ) * s ^ 2 / 16) ^ 2 /
            (matrixOpRadius 𝒜 *
              (gammaFunctional 2 𝒜 matrixOpDist + matrixFrobRadius 𝒜)) ^ 2)
          (((ℓ : ℝ) * s ^ 2 / 16) / matrixOpRadius 𝒜 ^ 2) ≤
      -(7 * (ℓ : ℝ) * L) := by
    linarith
  exact hneg.trans_eq (by ring)

private lemma single_cluster_term2_bound {d K : ℕ} {s r lam t : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (hslam : s < lam) (hr : 0 < r) (ht : 0 < t)
    {c : EuclideanSpace ℝ (Fin d)} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ x ∈ X, ‖x - c‖ ≤ r)
    (hr_rad : r ≤ (1 / 100000 : ℝ) * (s / Real.sqrt (Real.log (Real.exp 1 * lam / s))))
    (hK : (2 * 10 ^ 25 : ℝ) *
      (s⁻¹ * lam * t + lam * (s ^ 3)⁻¹ * gaussianWidth d (X.image WithLp.ofLp) ^ 2) ≤ K) :
    (randomThresholdLaw d K lam).real {p | ∃ x ∈ X, (3 / 2 : ℝ) * s * lam⁻¹ * K <
      ∑ k : Fin K, if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0} ≤ 2 * Real.exp (-t) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp only [Finset.notMem_empty, false_and, exists_const, Set.ofPred_false, measureReal_empty]
    positivity
  set P := randomThresholdLaw d K lam
  set L : ℝ := Real.log (Real.exp 1 * lam / s)
  have hL_gt1 : 1 < L := one_lt_log_exp_mul_div hs hslam
  have hK_t : (2 * 10 ^ 25 : ℝ) * (s⁻¹ * lam * t) ≤ K := by
    have h1 : 0 ≤ lam * (s ^ 3)⁻¹ * gaussianWidth d (X.image WithLp.ofLp) ^ 2 := by positivity
    nlinarith
  have hK_gw : (2 * 10 ^ 25 : ℝ) *
      (lam * (s ^ 3)⁻¹ * gaussianWidth d (X.image WithLp.ofLp) ^ 2) ≤ K := by
    have h1 : 0 ≤ s⁻¹ * lam * t := by positivity
    nlinarith
  have hK_pos_real : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK_t
  set α : ℝ := (3 / 2 : ℝ) * s * lam⁻¹ * K
  have hα_pos : 0 < α := by positivity
  set ℓ : ℕ := Nat.ceil α
  have h1ℓ : 1 ≤ ℓ := Nat.one_le_ceil_iff.mpr hα_pos
  have hα_le_ℓ : α ≤ ℓ := Nat.le_ceil α
  have ht_le_ℓ : t ≤ ℓ := by
    have h1 : t ≤ α := by
      calc t = ((3 / 2 : ℝ) * s * lam⁻¹) * ((2 / 3 : ℝ) * (s⁻¹ * lam * t)) := by
            field_simp [hs.ne', hlam.ne']
        _ ≤ ((3 / 2 : ℝ) * s * lam⁻¹) * ((2 * 10 ^ 25 : ℝ) * (s⁻¹ * lam * t)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [show (0 : ℝ) < s⁻¹ * lam * t by positivity]
        _ ≤ ((3 / 2 : ℝ) * s * lam⁻¹) * K :=
            mul_le_mul_of_nonneg_left hK_t (by positivity)
        _ = α := rfl
    exact h1.trans hα_le_ℓ
  rcases lt_or_ge K ℓ with hKℓ | hℓK
  · have hK_lt_α : (K : ℝ) < α := Nat.lt_ceil.mp hKℓ
    have hemp : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
        ∃ x ∈ X, α < ∑ k : Fin K, if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro x _
      have hsum_le : ∑ k : Fin K, (if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0) ≤ K := by
        calc ∑ k : Fin K, (if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0)
            ≤ ∑ _k : Fin K, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = K := by simp
      exact hsum_le.trans hK_lt_α.le
    rw [hemp, measureReal_empty]
    positivity
  · let 𝒥 : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard ℓ
    let badJ : Finset (Fin K) →
        Set ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) := fun J ↦
      {p | ∃ x ∈ X, (ℓ : ℝ) * (s / 2) ^ 2 < ∑ k ∈ J, ⟪p.1 k, x - c⟫ ^ 2}
    have hcov : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
        ∃ x ∈ X, α < ∑ k : Fin K, if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0} ⊆
        ⋃ J ∈ 𝒥, badJ J := by
      rintro p ⟨x, hx, hsum⟩
      let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ s / 2 < |⟪p.1 k, x - c⟫|
      have hcard_eq : (S.card : ℝ) =
          ∑ k : Fin K, if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0 := by
        simp [S, Finset.sum_boole]
      have hα_lt_card : α < (S.card : ℝ) := hcard_eq ▸ hsum
      have hℓS : ℓ ≤ S.card := by
        by_contra hlt
        push Not at hlt
        exact not_lt.mpr (Nat.lt_ceil.mp hlt).le hα_lt_card
      obtain ⟨J, hJS, hJcard⟩ := Finset.exists_subset_card_eq hℓS
      refine Set.mem_iUnion₂.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩,
        x, hx, ?_⟩
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      have hlt_terms : ∀ k ∈ J, (s / 2) ^ 2 < ⟪p.1 k, x - c⟫ ^ 2 := by
        intro k hk
        have hkS : s / 2 < |⟪p.1 k, x - c⟫| := (Finset.mem_filter.mp (hJS hk)).2
        have hsq := pow_lt_pow_left₀ hkS (by positivity) (by norm_num : 2 ≠ 0)
        simpa [sq_abs] using hsq
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hJne hlt_terms
      simpa [hJcard] using hsum_lt
    have hunion_enn : P {p | ∃ x ∈ X, α < ∑ k : Fin K,
        if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0} ≤ ∑ J ∈ 𝒥, P (badJ J) :=
      (measure_mono hcov).trans (measure_biUnion_finset_le 𝒥 badJ)
    have hunion_real : P.real {p | ∃ x ∈ X, α < ∑ k : Fin K,
        if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0} ≤ ∑ J ∈ 𝒥, P.real (badJ J) := by
      have hfin : ∑ J ∈ 𝒥, P (badJ J) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
      simpa only [measureReal_def,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)] using
        ENNReal.toReal_mono hfin hunion_enn
    have hJ_bound : ∀ J ∈ 𝒥, P.real (badJ J) ≤ 2 * Real.exp (-7 * (ℓ : ℝ) * L) := by
      intro J hJ
      exact single_cluster_single_subset_chaos_bound hlam hs hslam hr h1ℓ hX_ne hXc hr_rad
        hα_le_ℓ hK_gw J (Finset.mem_powersetCard.mp hJ).2
    have hcard_𝒥 : 𝒥.card = Nat.choose K ℓ := by
      simp [𝒥]
    have hchoose_le : (Nat.choose K ℓ : ℝ) ≤ Real.exp ((ℓ : ℝ) * L) := by
      have h1 := binomial_choose_le h1ℓ hℓK
      have hbase : Real.exp 1 * K / ℓ ≤ Real.exp L := by
        rw [Real.exp_log (by positivity)]
        have h23 : Real.exp 1 * K ≤ (3 / 2 : ℝ) * (Real.exp 1 * K) := by
          have : 0 ≤ Real.exp 1 * K := by positivity
          linarith
        have hdiv : (3 / 2 : ℝ) * (Real.exp 1 * K) / ℓ ≤ Real.exp 1 * lam / s := by
          rw [div_le_div_iff₀ (by positivity) hs]
          calc (3 / 2 : ℝ) * (Real.exp 1 * K) * s
              = (Real.exp 1 * lam) * ((3 / 2 : ℝ) * s * lam⁻¹ * K) := by
                field_simp [hlam.ne']
            _ ≤ (Real.exp 1 * lam) * ℓ :=
                mul_le_mul_of_nonneg_left hα_le_ℓ (by positivity)
        exact (div_le_div_of_nonneg_right h23 (by positivity)).trans hdiv
      calc (Nat.choose K ℓ : ℝ)
          ≤ (Real.exp 1 * K / ℓ) ^ ℓ := h1
        _ ≤ (Real.exp L) ^ ℓ := pow_le_pow_left₀ (by positivity) hbase ℓ
        _ = Real.exp ((ℓ : ℝ) * L) := (Real.exp_nat_mul L ℓ).symm
    calc P.real {p | ∃ x ∈ X, α < ∑ k : Fin K,
            if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0}
        ≤ ∑ J ∈ 𝒥, P.real (badJ J) := hunion_real
      _ ≤ ∑ _J ∈ 𝒥, 2 * Real.exp (-7 * (ℓ : ℝ) * L) :=
          Finset.sum_le_sum fun J hJ ↦ hJ_bound J hJ
      _ = (Nat.choose K ℓ : ℝ) * (2 * Real.exp (-7 * (ℓ : ℝ) * L)) := by
          simp [hcard_𝒥]
      _ ≤ Real.exp ((ℓ : ℝ) * L) * (2 * Real.exp (-7 * (ℓ : ℝ) * L)) :=
          mul_le_mul_of_nonneg_right hchoose_le (by positivity)
      _ = 2 * Real.exp (-6 * (ℓ : ℝ) * L) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      _ ≤ 2 * Real.exp (-t) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
          have hℓ_le_ℓL : (ℓ : ℝ) ≤ (ℓ : ℝ) * L :=
            le_mul_of_one_le_right (Nat.cast_nonneg ℓ) hL_gt1.le
          linarith

private lemma single_cluster_upper_bound {d K : ℕ} {s r lam t : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (hr0 : 0 ≤ r) (ht : 0 < t)
    {c : EuclideanSpace ℝ (Fin d)} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ x ∈ X, ‖x - c‖ ≤ r)
    (hr_rad : r ≤ (1 / 100000 : ℝ) * (s / Real.sqrt (max 1 (Real.log (Real.exp 1 * lam / s)))))
    (hK : (2 * 10 ^ 25 : ℝ) *
      (s⁻¹ * lam * t + lam * (s ^ 3)⁻¹ * gaussianWidth d (X.image WithLp.ofLp) ^ 2) ≤ K) :
    (randomThresholdLaw d K lam).real {p |
      ∃ x ∈ X, 3 * s * lam⁻¹ * K <
        ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 c k -
          randomThresholdLayer d K p.1 p.2 x k|} ≤ 4 * Real.exp (-t) := by
  classical
  set P := randomThresholdLaw d K lam
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hemp : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
        ∃ x ∈ X, 3 * s * lam⁻¹ * K <
          ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 c k -
            randomThresholdLayer d K p.1 p.2 x k|} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro x hx
      have hxc : x = c := sub_eq_zero.mp (norm_le_zero_iff.mp (hXc x hx))
      subst hxc
      simp only [sub_self, abs_zero, Finset.sum_const_zero]
      positivity
    rw [hemp, measureReal_empty]
    positivity
  rcases le_or_gt lam s with hslam | hslam
  · have hemp : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
        ∃ x ∈ X, 3 * s * lam⁻¹ * K <
          ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 c k -
            randomThresholdLayer d K p.1 p.2 x k|} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro x _
      have hsum_le : ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 c k -
          randomThresholdLayer d K p.1 p.2 x k| ≤ K := by
        calc ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 c k -
                randomThresholdLayer d K p.1 p.2 x k|
            ≤ ∑ _k : Fin K, (1 : ℝ) := by
              simp_rw [randomThresholdLayer_apply]
              exact Finset.sum_le_sum fun k _ ↦ abs_thresholdActivation_sub_le_one _ _
          _ = K := by simp
      have h1 : (1 : ℝ) ≤ s * lam⁻¹ := (one_le_div hlam).mpr hslam
      have h2 : (K : ℝ) ≤ 3 * s * lam⁻¹ * K := by
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      exact hsum_le.trans h2
    rw [hemp, measureReal_empty]
    positivity
  have hlog_gt1 : 1 < Real.log (Real.exp 1 * lam / s) := one_lt_log_exp_mul_div hs hslam
  have hr_rad' : r ≤ (1 / 100000 : ℝ) * (s / Real.sqrt (Real.log (Real.exp 1 * lam / s))) := by
    simpa [max_eq_right hlog_gt1.le] using hr_rad
  have hK_t : 2 * (s⁻¹ * lam * t) ≤ K := by
    have h1 : 0 ≤ lam * (s ^ 3)⁻¹ * gaussianWidth d (X.image WithLp.ofLp) ^ 2 :=
      by positivity
    have h2 : 0 ≤ s⁻¹ * lam * t := by positivity
    linarith [h1, h2]
  set B1 : Set ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) :=
    {p | (3 / 2 : ℝ) * s * lam⁻¹ * K <
      ∑ k : Fin K, if |⟪p.1 k, c⟫ + p.2 k| ≤ s / 2 then (1 : ℝ) else 0}
  set B2 : Set ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) :=
    {p | ∃ x ∈ X, (3 / 2 : ℝ) * s * lam⁻¹ * K <
      ∑ k : Fin K, if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0}
  have hsub : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
      ∃ x ∈ X, 3 * s * lam⁻¹ * K <
        ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 c k -
          randomThresholdLayer d K p.1 p.2 x k|} ⊆ B1 ∪ B2 := by
    intro p hp
    by_cases h1 : p ∈ B1
    · exact Or.inl h1
    · refine Or.inr ?_
      simp only [B1, Set.mem_ofPred_eq, not_lt] at h1
      obtain ⟨x, hx, hsum⟩ := hp
      refine ⟨x, hx, ?_⟩
      have hpt : ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 c k -
          randomThresholdLayer d K p.1 p.2 x k| ≤
          (∑ k : Fin K, if |⟪p.1 k, c⟫ + p.2 k| ≤ s / 2 then (1 : ℝ) else 0) +
          (∑ k : Fin K, if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hrew : ⟪p.1 k, c⟫ + p.2 k + ⟪p.1 k, x - c⟫ = ⟪p.1 k, x⟫ + p.2 k := by
          rw [inner_sub_right]; ring
        rw [randomThresholdLayer_apply, randomThresholdLayer_apply, ← hrew]
        exact abs_thresholdActivation_sub_le (⟪p.1 k, c⟫ + p.2 k) (⟪p.1 k, x - c⟫) (s / 2)
      change (3 / 2 : ℝ) * s * lam⁻¹ * K <
        ∑ k : Fin K, if s / 2 < |⟪p.1 k, x - c⟫| then (1 : ℝ) else 0
      linarith
  have hm1 := single_cluster_term1_bound hlam hs ht hK_t c
  have hm2 := single_cluster_term2_bound hlam hs hslam hr_pos ht hXc hr_rad' hK
  calc P.real {p | ∃ x ∈ X, 3 * s * lam⁻¹ * K <
          ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 c k -
            randomThresholdLayer d K p.1 p.2 x k|}
      ≤ P.real (B1 ∪ B2) := measureReal_mono hsub
    _ ≤ P.real B1 + P.real B2 := measureReal_union_le B1 B2
    _ ≤ Real.exp (-t) + 2 * Real.exp (-t) := add_le_add hm1 hm2
    _ ≤ 4 * Real.exp (-t) := by linarith [Real.exp_pos (-t)]

end SingleCluster

/-! ### 3. Multi-Cluster Local Hamming Continuity Upper Bound -/

section UpperBoundTheorem

/-- **Dirksen–Finke–Genzel Local Hamming Continuity Upper Bound**: with high probability over
`(g, τ)`, for all `m ∈ Fin M` and `x ∈ X_m`,
`‖Ψ(c_m) - Ψ(x)‖₁ ≤ C_ub * s_m * λ⁻¹ * K`. -/
theorem exists_randomThresholdLayer_upper_bound :
    ∃ c_rad > 0, ∃ C_K > 0, ∃ C_ub > 0,
      ∀ {d M K : ℕ} {c : Fin M → EuclideanSpace ℝ (Fin d)}
        {s r : Fin M → ℝ} {X : Fin M → Finset (EuclideanSpace ℝ (Fin d))}
        {lam η : ℝ},
        (∀ m, 0 < s m) →
        (∀ m, 0 ≤ r m) →
        0 < lam →
        0 < η →
        (∀ m, r m ≤ c_rad * (s m / Real.sqrt (max 1 (Real.log (Real.exp 1 * lam / s m))))) →
        (∀ m, ∀ x ∈ X m, ‖x - c m‖ ≤ r m) →
        (∀ m, C_K * ((s m)⁻¹ * lam * Real.log (2 * (M : ℝ) / η) +
          lam * ((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2) ≤ K) →
        (randomThresholdLaw d K lam).real {p |
          ∀ m : Fin M, ∀ x ∈ X m,
            ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 (c m) k -
              randomThresholdLayer d K p.1 p.2 x k| ≤ C_ub * s m * lam⁻¹ * K} ≥ 1 - η := by
  refine ⟨1 / 100000, by norm_num, 4 * 10 ^ 25, by norm_num, 3, by norm_num, ?_⟩
  intro d M K c s r X lam η hs hr0 hlam hη hr_rad hXc hK
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have huniv : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
        ∀ m : Fin 0, ∀ x ∈ X m,
          ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 (c m) k -
            randomThresholdLayer d K p.1 p.2 x k| ≤ 3 * s m * lam⁻¹ * K} = Set.univ := by
      ext p
      simp
    rw [huniv, probReal_univ]
    linarith
  rcases le_or_gt η 1 with _ | _
  · set t : ℝ := Real.log (4 * (M : ℝ) / η)
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have harg_ge4 : 4 ≤ 4 * (M : ℝ) / η := by
      rw [le_div_iff₀ hη]
      nlinarith
    have ht_pos : 0 < t := Real.log_pos (by linarith)
    have ht_le : t ≤ 2 * Real.log (2 * (M : ℝ) / η) := by
      have harg2 : 2 ≤ 2 * (M : ℝ) / η := by
        rw [le_div_iff₀ hη]
        nlinarith
      have hlog2 : Real.log 2 ≤ Real.log (2 * (M : ℝ) / η) :=
        Real.log_le_log (by norm_num) harg2
      have hmul : 4 * (M : ℝ) / η = 2 * (2 * (M : ℝ) / η) := by ring
      rw [show t = Real.log (4 * (M : ℝ) / η) from rfl, hmul,
        Real.log_mul (by norm_num) (by positivity)]
      linarith
    let bad : Fin M → Set ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) := fun m ↦
      {p | ∃ x ∈ X m, 3 * s m * lam⁻¹ * K <
        ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 (c m) k -
          randomThresholdLayer d K p.1 p.2 x k|}
    have hbad_m : ∀ m : Fin M, (randomThresholdLaw d K lam).real (bad m) ≤ η / (M : ℝ) := by
      intro m
      have hKm : (2 * 10 ^ 25 : ℝ) *
          ((s m)⁻¹ * lam * t + lam * ((s m) ^ 3)⁻¹ *
            gaussianWidth d ((X m).image WithLp.ofLp) ^ 2) ≤ K := by
        have hsm_nn : 0 ≤ (s m)⁻¹ := inv_nonneg.mpr (hs m).le
        have hterm1 : (s m)⁻¹ * lam * t ≤
            2 * ((s m)⁻¹ * lam * Real.log (2 * (M : ℝ) / η)) := by
          have hnn : 0 ≤ (s m)⁻¹ * lam := mul_nonneg hsm_nn hlam.le
          nlinarith
        have hterm2 : 0 ≤ lam * ((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2 :=
          mul_nonneg (mul_nonneg hlam.le (inv_nonneg.mpr (pow_nonneg (hs m).le 3))) (sq_nonneg _)
        have hcomb : (s m)⁻¹ * lam * t +
            lam * ((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2 ≤
            2 * ((s m)⁻¹ * lam * Real.log (2 * (M : ℝ) / η) +
              lam * ((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2) := by
          linarith
        have hKm' := hK m
        calc (2 * 10 ^ 25 : ℝ) *
              ((s m)⁻¹ * lam * t + lam * ((s m) ^ 3)⁻¹ *
                gaussianWidth d ((X m).image WithLp.ofLp) ^ 2)
            ≤ (2 * 10 ^ 25 : ℝ) *
                (2 * ((s m)⁻¹ * lam * Real.log (2 * (M : ℝ) / η) +
                  lam * ((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2)) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
          _ = (4 * 10 ^ 25 : ℝ) *
                ((s m)⁻¹ * lam * Real.log (2 * (M : ℝ) / η) +
                  lam * ((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2) := by
              ring
          _ ≤ K := hKm'
      have h1 := single_cluster_upper_bound hlam (hs m) (hr0 m) ht_pos (hXc m) (hr_rad m) hKm
      have hexp : 4 * Real.exp (-t) = η / (M : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        have hM0 : (M : ℝ) ≠ 0 := by positivity
        field_simp
      exact h1.trans_eq hexp
    let good : Set ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) :=
      {p | ∀ m : Fin M, ∀ x ∈ X m,
        ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 (c m) k -
          randomThresholdLayer d K p.1 p.2 x k| ≤ 3 * s m * lam⁻¹ * K}
    have hcomp : goodᶜ ⊆ ⋃ m ∈ (Finset.univ : Finset (Fin M)), bad m := by
      intro p hp
      simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hp
      obtain ⟨m, x, hx, hlt⟩ := hp
      exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_univ m, x, hx, hlt⟩
    have hunion_enn : (randomThresholdLaw d K lam) (goodᶜ) ≤
        ∑ m : Fin M, (randomThresholdLaw d K lam) (bad m) :=
      (measure_mono hcomp).trans (measure_biUnion_finset_le Finset.univ bad)
    have hunion_real : (randomThresholdLaw d K lam).real (goodᶜ) ≤
        ∑ m : Fin M, (randomThresholdLaw d K lam).real (bad m) := by
      have hfin : ∑ m : Fin M, (randomThresholdLaw d K lam) (bad m) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top (randomThresholdLaw d K lam) _
      simpa only [measureReal_def,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top (randomThresholdLaw d K lam) _)] using
        ENNReal.toReal_mono hfin hunion_enn
    have hbad_sum : ∑ m : Fin M, (randomThresholdLaw d K lam).real (bad m) ≤ η := by
      calc ∑ m : Fin M, (randomThresholdLaw d K lam).real (bad m)
          ≤ ∑ _m : Fin M, η / (M : ℝ) := Finset.sum_le_sum fun m _ ↦ hbad_m m
        _ = (M : ℝ) * (η / (M : ℝ)) := by simp
        _ = η := mul_div_cancel₀ η (by positivity)
    have hgood_meas : MeasurableSet good := by
      have heq : good = ⋂ m : Fin M, ⋂ x ∈ X m,
          {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
            ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 (c m) k -
              randomThresholdLayer d K p.1 p.2 x k| ≤ 3 * s m * lam⁻¹ * K} := by
        ext p
        simp [good]
      rw [heq]
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.biInter (X m).countable_toSet fun x _ ↦ ?_
      exact measurableSet_le (measurable_l1_diff_sum (c m) x) measurable_const
    have hprob_comp : (randomThresholdLaw d K lam).real good =
        1 - (randomThresholdLaw d K lam).real (goodᶜ) := by
      rw [measureReal_compl hgood_meas, probReal_univ]
      ring
    linarith
  · have h1_sub_le : 1 - η ≤ 0 := by linarith
    exact h1_sub_le.trans measureReal_nonneg

/-- Minimum-scale form of `exists_randomThresholdLayer_upper_bound` using `s_min = min_m s_m`
for nonempty cluster collections (`0 < M`). -/
theorem exists_randomThresholdLayer_upper_bound_of_pos :
    ∃ c_rad > 0, ∃ C_K > 0, ∃ C_ub > 0,
      ∀ {d M K : ℕ} (hM : 0 < M) {c : Fin M → EuclideanSpace ℝ (Fin d)}
        {s r : Fin M → ℝ} {X : Fin M → Finset (EuclideanSpace ℝ (Fin d))}
        {lam η : ℝ},
        (∀ m, 0 < s m) →
        (∀ m, 0 ≤ r m) →
        0 < lam →
        0 < η →
        (∀ m, r m ≤ c_rad * (s m / Real.sqrt (max 1 (Real.log (Real.exp 1 * lam / s m))))) →
        (∀ m, ∀ x ∈ X m, ‖x - c m‖ ≤ r m) →
        let s_min := (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ s
        let w_max := (Finset.univ : Finset (Fin M)).sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun m ↦ ((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2)
        C_K * (s_min⁻¹ * lam * Real.log (2 * (M : ℝ) / η) + lam * w_max) ≤ K →
        (randomThresholdLaw d K lam).real {p |
          ∀ m : Fin M, ∀ x ∈ X m,
            ∑ k : Fin K, |randomThresholdLayer d K p.1 p.2 (c m) k -
              randomThresholdLayer d K p.1 p.2 x k| ≤ C_ub * s m * lam⁻¹ * K} ≥ 1 - η := by
  obtain ⟨c_rad, hc, C_K, hCK, C_ub, hCub, hmain⟩ :=
    exists_randomThresholdLayer_upper_bound
  refine ⟨c_rad, hc, C_K, hCK, C_ub, hCub, ?_⟩
  intro d M K hM c s r X lam η hs hr0 hlam hη hr_rad hXc s_min w_max hK
  rcases le_or_gt η 1 with _ | _
  · refine hmain hs hr0 hlam hη hr_rad hXc fun m ↦ ?_
    have hsmin_pos : 0 < s_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hs i
    have hsmin_le : s_min ≤ s m := Finset.inf'_le s (Finset.mem_univ m)
    have hinv_le : (s m)⁻¹ ≤ s_min⁻¹ := inv_anti₀ hsmin_pos hsmin_le
    have hw_le : ((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2 ≤ w_max :=
      Finset.le_sup' (fun i ↦ ((s i) ^ 3)⁻¹ * gaussianWidth d ((X i).image WithLp.ofLp) ^ 2)
        (Finset.mem_univ m)
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ) / η) :=
      Real.log_nonneg (by rw [le_div_iff₀ hη]; nlinarith)
    have h1 : (s m)⁻¹ * lam * Real.log (2 * (M : ℝ) / η) ≤
        s_min⁻¹ * lam * Real.log (2 * (M : ℝ) / η) := by
      gcongr
    have h2 : lam * (((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2) ≤
        lam * w_max :=
      mul_le_mul_of_nonneg_left hw_le hlam.le
    have h3 : (s m)⁻¹ * lam * Real.log (2 * (M : ℝ) / η) +
        lam * ((s m) ^ 3)⁻¹ * gaussianWidth d ((X m).image WithLp.ofLp) ^ 2 ≤
        s_min⁻¹ * lam * Real.log (2 * (M : ℝ) / η) + lam * w_max := by
      linarith
    exact (mul_le_mul_of_nonneg_left h3 hCK.le).trans hK
  · exact (by linarith : 1 - η ≤ 0).trans measureReal_nonneg

end UpperBoundTheorem

end PaperLib.ProbabilityTheory
