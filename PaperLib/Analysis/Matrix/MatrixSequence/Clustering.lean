/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MatrixSequence.Approximation

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Spectral Clustering, Schatten Criteria, Low-Rank Approximation, and Sampling

Develops the clustering theory of square matrix sequences
`A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜` over `[RCLike 𝕜]` and connects asymptotic spectral
distributions to strong/weak clustering, Schatten `p`-quasinorms, low-rank approximation, kernel
discretizations, and diagonal sampling:

1. **Constant-symbol distributions and weak clustering**: equivalence between constant-symbol
   spectral distributions and weak clustering, domain invariance, and `C_c([0, ∞), ℝ)` test
   functions.
2. **Low-rank SVD approximation and identity shifts**: truncated-SVD rank bounds via
   `Matrix.singularValueCountOut`, uniform low-rank approximation, and `1 - A_N` clustering at `1`.
3. **Schatten `p`-norm criteria and Weyl transfer**: Markov–Weyl tail bounds, `O(1)` and
   `o(d_N^{1/p})` Schatten clustering criteria, norm-bounded singular-to-eigenvalue transfer, and
   an explicit unbounded real sharpness counterexample (`d_N = N + 2`).
4. **Kernel sampling, Peano–Jordan domains, and diagonal sampling**: Schatten `2`-norm bounds and
   strong clustering at `0` for `1 / N`-scaled kernel sampling matrices on `[0, 1]²`, Peano–Jordan
   measurability of multidimensional boxes, box Riemann-sum convergence via dominated convergence,
   and spectral distributions of diagonal sampling matrices for a.e.-continuous symbols.

## Main declarations

- `Matrix.hasEigenvalueDistrib_const_iff_isWeakEigenvalueCluster`,
  `Matrix.hasSingularValueDistrib_const_iff_isWeakSingularValueCluster`,
  `Matrix.hasEigenvalueDistrib_const_iff_domain`, `Matrix.hasSingularValueDistrib_const_iff_domain`,
  `Matrix.hasSingularValueDistrib_iff_nonneg`.
- `Matrix.exists_low_rank_approx_of_isStrongSingularValueCluster_zero`,
  `Matrix.isStrongEigenvalueCluster_one_sub_iff`, `Matrix.isWeakEigenvalueCluster_one_sub_iff`,
  `Matrix.isStrongSingularValueCluster_one_sub_of_zero`,
  `Matrix.isWeakSingularValueCluster_one_sub_of_zero`.
- `Matrix.isStrongSingularValueCluster_zero_of_schattenNorm_le`,
  `Matrix.isStrongEigenvalueCluster_zero_of_schattenNorm_le`,
  `Matrix.isWeakSingularValueCluster_zero_of_schattenNorm_littleO`,
  `Matrix.isWeakEigenvalueCluster_zero_of_schattenNorm_littleO`,
  `Matrix.isWeakEigenvalueCluster_zero_of_isWeakSingularValueCluster_of_norm_le`,
  `Matrix.exists_weakSingularValueCluster_zero_not_weakEigenvalueCluster_zero`.
- `Matrix.kernelSamplingMatrix`, `MeasureTheory.IsPeanoJordanMeasurable`,
  `MeasureTheory.tendsto_boxRiemannSum_of_ae_continuousAt`,
  `Matrix.hasSingularValueDistrib_diagonal_sampling`,
  `Matrix.hasEigenvalueDistrib_diagonal_sampling`. -/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology
open CompactlySupportedContinuousMap
  (tentMap tentMap_le_one tentMap_self tentMap_eq_zero_of_le_dist)
open scoped BigOperators CompactlySupported ENNReal Finset Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

namespace Matrix

/-! ### 1. Constant-Symbol Distributions, Domain Invariance, and Nonnegative Test Functions -/

section ConstSymbolAndNonneg

private lemma inv_measureReal_mul_setIntegral_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} (hK0 : 0 < μ K) (hKtop : μ K < ⊤) (v : ℝ) :
    (μ.real K)⁻¹ * ∫ _x in K, v ∂μ = v := by
  have hpos : 0 < μ.real K := ENNReal.toReal_pos hK0.ne' hKtop.ne
  rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

/-- Domain invariance for constant-symbol eigenvalue distributions across any two domains `(μ, K)`
and `(μ', K')` of positive finite measure. -/
theorem hasEigenvalueDistrib_const_iff_domain {𝕜 Ω Ω' : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {K : Set Ω} (hK0 : 0 < μ K) (hKtop : μ K < ⊤)
    {μ' : Measure Ω'} {K' : Set Ω'} (hK'0 : 0 < μ' K') (hK'top : μ' K' < ⊤)
    (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (c : ℂ) :
    HasEigenvalueDistrib μ K d A (fun _ ↦ c) ↔ HasEigenvalueDistrib μ' K' d A (fun _ ↦ c) := by
  rw [hasEigenvalueDistrib_def, hasEigenvalueDistrib_def]
  refine ⟨fun ⟨_, _, _, hF⟩ ↦ ⟨hK'0, hK'top, aestronglyMeasurable_const, fun F ↦ ?_⟩,
    fun ⟨_, _, _, hF⟩ ↦ ⟨hK0, hKtop, aestronglyMeasurable_const, fun F ↦ ?_⟩⟩ <;>
    simpa only [inv_measureReal_mul_setIntegral_const hK0 hKtop,
      inv_measureReal_mul_setIntegral_const hK'0 hK'top] using hF F

/-- Domain invariance for constant-symbol singular-value distributions across any two domains
`(μ, K)` and `(μ', K')` of positive finite measure. -/
theorem hasSingularValueDistrib_const_iff_domain {𝕜 Ω Ω' : Type*} [RCLike 𝕜]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {K : Set Ω} (hK0 : 0 < μ K) (hKtop : μ K < ⊤)
    {μ' : Measure Ω'} {K' : Set Ω'} (hK'0 : 0 < μ' K') (hK'top : μ' K' < ⊤)
    (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (c : ℂ) :
    HasSingularValueDistrib μ K d A (fun _ ↦ c) ↔
      HasSingularValueDistrib μ' K' d A (fun _ ↦ c) := by
  rw [hasSingularValueDistrib_def, hasSingularValueDistrib_def]
  refine ⟨fun ⟨_, _, _, hF⟩ ↦ ⟨hK'0, hK'top, aestronglyMeasurable_const, fun F ↦ ?_⟩,
    fun ⟨_, _, _, hF⟩ ↦ ⟨hK0, hKtop, aestronglyMeasurable_const, fun F ↦ ?_⟩⟩ <;>
    simpa only [inv_measureReal_mul_setIntegral_const hK0 hKtop,
      inv_measureReal_mul_setIntegral_const hK'0 hK'top] using hF F

private lemma multiset_countP_add_sum_tentMap_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (m : Multiset E) (c : E) {ε : ℝ} (hε : 0 < ε) :
    ((m.countP fun z ↦ ¬ dist z c < ε) : ℝ) + (m.map (tentMap c hε)).sum ≤ (m.card : ℝ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_add, Nat.cast_one]
    by_cases ha : ¬ dist a c < ε
    · simp only [ha, not_false_eq_true, ↓reduceIte, Nat.cast_one,
        tentMap_eq_zero_of_le_dist c hε (not_lt.mp ha)]
      linarith
    · simp only [ha, ↓reduceIte, Nat.cast_zero]; linarith [tentMap_le_one c hε a]

private lemma abs_multiset_sum_sub_card_mul_le {E : Type*} [PseudoMetricSpace E]
    (m : Multiset E) (F : E → ℝ) (c : E) {ε δ B : ℝ}
    (hnear : ∀ z : E, dist z c < ε → |F z - F c| ≤ δ) (hfar : ∀ z : E, |F z - F c| ≤ δ + B) :
    |(m.map F).sum - (m.card : ℝ) * F c| ≤
      (m.card : ℝ) * δ + B * ((m.countP fun z ↦ ¬ dist z c < ε) : ℝ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.countP_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      show (F a + (t.map F).sum) - ((t.card : ℝ) * F c + F c) =
        (F a - F c) + ((t.map F).sum - (t.card : ℝ) * F c) by ring]
    refine (abs_add_le _ _).trans ?_
    by_cases ha : ¬ dist a c < ε
    · simp only [ha, not_false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]; linarith [hfar a]
    · simp only [ha, ↓reduceIte, Nat.cast_add, Nat.cast_zero]; linarith [hnear a (not_not.mp ha)]

private lemma tendsto_multiset_mean_const_iff_countP {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (m : ℕ → Multiset E) (hcard : ∀ N, (m N).card = d N) (c : E) :
    (∀ F : C_c(E, ℝ), Tendsto (fun N ↦ ((m N).map F).sum / (d N : ℝ)) atTop (𝓝 (F c))) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N ↦ (((m N).countP fun z ↦ ¬ dist z c < ε) : ℝ) / (d N : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro hF ε hε
    have hg : Tendsto (fun N ↦ ((m N).map (tentMap c hε)).sum / (d N : ℝ)) atTop (𝓝 1) := by
      simpa only [tentMap_self] using hF (tentMap c hε)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (g := fun N ↦ 1 - ((m N).map (tentMap c hε)).sum / (d N : ℝ)) ?_
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hg)
    filter_upwards [hd.eventually_gt_atTop 0] with N hdN
    rw [le_sub_iff_add_le, ← add_div, div_le_one (Nat.cast_pos.mpr hdN), ← hcard N]
    exact multiset_countP_add_sum_tentMap_le (m N) c hε
  · intro hw F; rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨ε, hε, hmem⟩ :=
      Metric.continuousAt_iff.mp F.continuous.continuousAt (δ / 2) (half_pos hδ)
    have hnear : ∀ z : E, dist z c < ε → |F z - F c| ≤ δ / 2 :=
      fun z hz ↦ (by simpa [Real.dist_eq] using hmem hz : |F z - F c| < δ / 2).le
    let B : ℝ := ‖F.toBoundedContinuousFunction‖ + |F c| + 1
    have hB_pos : 0 < B := by positivity
    have hfar : ∀ z : E, |F z - F c| ≤ δ / 2 + B := fun z ↦ by
      have : |F z| ≤ ‖F.toBoundedContinuousFunction‖ := by
        simpa [Real.norm_eq_abs] using F.toBoundedContinuousFunction.norm_coe_le_norm z
      linarith [abs_sub (F z) (F c)]
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hw ε hε) (δ / (2 * B)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := (hd.eventually_gt_atTop 0).exists_forall_of_atTop
    refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
    have hd_pos : (0 : ℝ) < d N := Nat.cast_pos.mpr (hN₁ N ((le_max_right _ _).trans hN))
    have hfrac : (((m N).countP fun z ↦ ¬ dist z c < ε) : ℝ) / (d N : ℝ) < δ / (2 * B) := by
      simpa [Real.dist_eq, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd_pos.le)] using
        hN₀ N ((le_max_left _ _).trans hN)
    have hm := abs_multiset_sum_sub_card_mul_le (m N) F c hnear hfar
    rw [hcard N] at hm
    have hmean : |((m N).map F).sum / (d N : ℝ) - F c| ≤
        δ / 2 + B * ((((m N).countP fun z ↦ ¬ dist z c < ε) : ℝ) / (d N : ℝ)) := by
      rw [show ((m N).map F).sum / (d N : ℝ) - F c =
          (((m N).map F).sum - (d N : ℝ) * F c) / (d N : ℝ) by field_simp [hd_pos.ne'],
        abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hrhs : (δ / 2 + B * ((((m N).countP fun z ↦ ¬ dist z c < ε) : ℝ) / (d N : ℝ))) *
          (d N : ℝ) = (d N : ℝ) * (δ / 2) + B * (((m N).countP fun z ↦ ¬ dist z c < ε) : ℝ) := by
        field_simp [hd_pos.ne']
      linarith
    have hBmul : B * ((((m N).countP fun z ↦ ¬ dist z c < ε) : ℝ) / (d N : ℝ)) < δ / 2 := by
      have := mul_lt_mul_of_pos_left hfrac hB_pos
      have heq : B * (δ / (2 * B)) = δ / 2 := by field_simp [hB_pos.ne']
      linarith
    rw [Real.dist_eq]; linarith

/-- For `d N → ∞` and any domain `(μ, K)` of positive finite measure, `{A_N}` has constant
eigenvalue distribution symbol `c : ℂ` if and only if `{A_N}` is weakly clustered at `c` in
eigenvalues. -/
theorem hasEigenvalueDistrib_const_iff_isWeakEigenvalueCluster
    {𝕜 Ω : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} (hK0 : 0 < μ K) (hKtop : μ K < ⊤)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (c : ℂ) :
    HasEigenvalueDistrib μ K d A (fun _ ↦ c) ↔ IsWeakEigenvalueCluster d A c := by
  rw [hasEigenvalueDistrib_def, isWeakEigenvalueCluster_def]
  have hiff := tendsto_multiset_mean_const_iff_countP hd (fun N ↦ eigenvalueMultiset (A N))
    (fun N ↦ by rw [card_eigenvalueMultiset, Fintype.card_fin]) c
  simp only [eigMean_def, Fintype.card_fin, inv_measureReal_mul_setIntegral_const hK0 hKtop,
    eigenvalueCountOut_def] at hiff ⊢
  exact ⟨fun ⟨_, _, _, hF⟩ ↦ hiff.mp hF,
    fun hw ↦ ⟨hK0, hKtop, aestronglyMeasurable_const, hiff.mpr hw⟩⟩

/-- A matrix sequence is zero-distributed in eigenvalues (`{A_N} ~_λ 0`) if and only if it is
weakly clustered at `0` in eigenvalues (`d N → ∞`). -/
theorem isZeroEigenvalueDistrib_iff_isWeakEigenvalueCluster_zero
    {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) :
    IsZeroEigenvalueDistrib d A ↔ IsWeakEigenvalueCluster d A 0 := by
  rw [isZeroEigenvalueDistrib_def]
  exact hasEigenvalueDistrib_const_iff_isWeakEigenvalueCluster
    (by rw [Real.volume_Icc]; norm_num)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hd A 0

private lemma svMean_fin_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (F : ℝ → ℝ)
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    svMean F M = (∑ i : Fin n, F (M.toEuclideanLin.singularValues i)) / (n : ℝ) := by
  rw [svMean_def]; congr 1
  · exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun _ ↦ rfl
  · rw [Fintype.card_fin]

/-- For `d N → ∞`, `0 ≤ c`, and any domain `(μ, K)` of positive finite measure, `{A_N}` has
constant singular-value distribution symbol `c` if and only if `{A_N}` is weakly clustered at `c`
in singular values. -/
theorem hasSingularValueDistrib_const_iff_isWeakSingularValueCluster
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} (hK0 : 0 < μ K) (hKtop : μ K < ⊤)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) {c : ℝ} (hc : 0 ≤ c) :
    HasSingularValueDistrib μ K d A (fun _ ↦ (c : ℂ)) ↔ IsWeakSingularValueCluster d A c := by
  have hnorm_c : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc]
  let m : ℕ → Multiset ℝ := fun N ↦
    Finset.univ.val.map fun i : Fin (d N) ↦ (A N).toEuclideanLin.singularValues i
  have hiff := tendsto_multiset_mean_const_iff_countP hd m (fun N ↦ by simp [m]) c
  have hmean (F : C_c(ℝ, ℝ)) (N : ℕ) : ((m N).map F).sum / (d N : ℝ) = svMean F (A N) := by
    rw [svMean_fin_eq]; simp [m, Function.comp_def, Finset.sum_eq_multiset_sum]
  have hcnt (ε : ℝ) (N : ℕ) :
      ((m N).countP fun z ↦ ¬ dist z c < ε) = singularValueCountOut c ε (A N) := by
    change ((Finset.univ.val.map _).countP _) = _
    rw [Multiset.countP_map, singularValueCountOut_def, ← Finset.filter_val]; rfl
  rw [hasSingularValueDistrib_def, isWeakSingularValueCluster_def]
  simp_rw [hnorm_c, inv_measureReal_mul_setIntegral_const hK0 hKtop]
  simp_rw [hmean, hcnt] at hiff
  exact ⟨fun ⟨_, _, _, hF⟩ ↦ hiff.mp hF,
    fun hw ↦ ⟨hK0, hKtop, aestronglyMeasurable_const, hiff.mpr hw⟩⟩

/-- Characterization of `Matrix.HasSingularValueDistrib` via compactly supported continuous test
functions `G : C_c(Set.Ici (0 : ℝ), ℝ)` on `[0, ∞)`. -/
theorem hasSingularValueDistrib_iff_nonneg {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Set Ω) (d : ℕ → ℕ)
    (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜) (h : Ω → ℂ) :
    HasSingularValueDistrib μ K d A h ↔
      0 < μ K ∧ μ K < ⊤ ∧ AEStronglyMeasurable h (μ.restrict K) ∧
        ∀ G : C_c(Set.Ici (0 : ℝ), ℝ),
          Tendsto
            (fun N ↦
              (∑ i : Fin (d N),
                G ⟨(A N).toEuclideanLin.singularValues i,
                  (A N).toEuclideanLin.singularValues_nonneg i⟩) / (d N : ℝ))
            atTop
            (𝓝 ((μ.real K)⁻¹ * ∫ x in K, G ⟨‖h x‖, norm_nonneg (h x)⟩ ∂μ)) := by
  rw [hasSingularValueDistrib_def]
  constructor
  · rintro ⟨hK0, hKtop, hm, hF⟩
    refine ⟨hK0, hKtop, hm, fun G ↦ ?_⟩
    obtain ⟨K₀, hK₀_comp, hK₀_supp⟩ := exists_compact_iff_hasCompactSupport.mpr G.hasCompactSupport
    obtain ⟨R, hR⟩ := (hK₀_comp.image continuous_subtype_val).isBounded.subset_closedBall 0
    let F : C_c(ℝ, ℝ) :=
      { toFun := fun x ↦ G ⟨|x|, abs_nonneg x⟩
        continuous_toFun := G.continuous.comp (continuous_abs.subtype_mk _)
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : ℝ) R) fun x hx ↦ by
            rw [Function.mem_support] at hx
            have hmem : (⟨|x|, abs_nonneg x⟩ : Set.Ici (0 : ℝ)) ∈ K₀ := by
              by_contra hnot; exact hx (hK₀_supp _ hnot)
            simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
              hR ⟨_, hmem, rfl⟩ }
    have hmean (N : ℕ) : svMean F (A N) =
        (∑ i : Fin (d N), G ⟨(A N).toEuclideanLin.singularValues i,
          (A N).toEuclideanLin.singularValues_nonneg i⟩) / (d N : ℝ) := by
      rw [svMean_fin_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrArg G (Subtype.ext (abs_of_nonneg ((A N).toEuclideanLin.singularValues_nonneg i)))
    have hint : (∫ x in K, F ‖h x‖ ∂μ) = ∫ x in K, G ⟨‖h x‖, norm_nonneg (h x)⟩ ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦
        congrArg G (Subtype.ext (abs_of_nonneg (norm_nonneg (h x)))))
    simpa only [hmean, hint] using hF F
  · rintro ⟨hK0, hKtop, hm, hG⟩
    refine ⟨hK0, hKtop, hm, fun F ↦ ?_⟩
    let G : C_c(Set.Ici (0 : ℝ), ℝ) :=
      { toFun := fun x ↦ F x.1
        continuous_toFun := F.continuous.comp continuous_subtype_val
        hasCompactSupport' :=
          F.hasCompactSupport.comp_isClosedEmbedding isClosed_Ici.isClosedEmbedding_subtypeVal }
    exact (hG G).congr fun N ↦ (svMean_fin_eq F (A N)).symm

end ConstSymbolAndNonneg

/-! ### 2. Low-Rank SVD Truncation and Identity Shift (`1 - A_N` Clustering at `1`) -/

section LowRankAndOneSub

private lemma lt_of_card_filter_le_antitone {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f)
    {ε : ℝ} {i : Fin n} (hi : #{j : Fin n | ε ≤ f j} ≤ (i : ℕ)) : f i < ε := by
  by_contra! hge
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ (i : ℕ)
  have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ ε ≤ f j) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge.trans (hf (Fin.le_def.mpr
      (Finset.mem_filter.mp hj).2))⟩
  let emb : Fin ((i : ℕ) + 1) → S := fun k ↦
    ⟨⟨k.1, by have := k.isLt; have := i.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := k.isLt; omega⟩⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Fin.ext (congrArg (fun x : S ↦ (x.1 : ℕ)) hab)
  have hcardS : (i : ℕ) + 1 ≤ S.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective emb hemb
  have hle_card := Finset.card_le_card hsub
  omega

private lemma le_of_lt_card_filter_antitone {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f)
    {ε : ℝ} {i : Fin n} (hi : (i : ℕ) < #{j : Fin n | ε ≤ f j}) : ε ≤ f i := by
  by_contra! hlt
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ)
  have hsub : Finset.univ.filter (fun j : Fin n ↦ ε ≤ f j) ⊆ S := fun j hj ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra! hge
    exact hlt.not_ge ((Finset.mem_filter.mp hj).2.trans (hf (Fin.le_def.mpr hge)))
  let g : S → Fin (i : ℕ) := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
  have hg : Function.Injective g := fun a b hab ↦
    Subtype.ext (Fin.ext (congrArg (fun z : Fin (i : ℕ) ↦ z.1) hab))
  have hcardS : S.card ≤ (i : ℕ) := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hg
  exact hi.not_ge ((Finset.card_le_card hsub).trans hcardS)

/-- Truncating the singular value decomposition of `M` at threshold `ε > 0` yields a matrix `R` of
rank at most `singularValueCountOut 0 ε M` satisfying `‖M - R‖ ≤ ε`. -/
theorem exists_rank_le_singularValueCountOut_and_norm_sub_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Matrix (Fin n) (Fin n) 𝕜,
      R.rank ≤ singularValueCountOut 0 ε M ∧ ‖M - R‖ ≤ ε := by
  obtain ⟨U, V, hM⟩ := exists_unitary_mul_diagonal_mul_unitary M
  set r : ℕ := singularValueCountOut 0 ε M
  set σ : Fin n → ℝ := fun i ↦ M.toEuclideanLin.singularValues i
  let dR : Fin n → 𝕜 := fun i ↦ if (i : ℕ) < r then (σ i : 𝕜) else 0
  let dN : Fin n → 𝕜 := fun i ↦ if (i : ℕ) < r then 0 else (σ i : 𝕜)
  let R : Matrix (Fin n) (Fin n) 𝕜 :=
    (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal dR * (V : Matrix (Fin n) (Fin n) 𝕜)
  let N_mat : Matrix (Fin n) (Fin n) 𝕜 :=
    (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal dN * (V : Matrix (Fin n) (Fin n) 𝕜)
  have hsub : M - R = N_mat := by
    have hd_sum : diagonal (fun i : Fin n ↦ (σ i : 𝕜)) = diagonal dR + diagonal dN := by
      ext i j; by_cases hij : i = j <;> simp [hij, dR, dN]; split_ifs <;> simp
    have hsplit : M = R + N_mat := by
      rw [hM]; change (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i : Fin n ↦ (σ i : 𝕜)) *
        (V : Matrix (Fin n) (Fin n) 𝕜) = R + N_mat
      rw [hd_sum, mul_add, add_mul]
    rw [hsplit, add_sub_cancel_left]
  refine ⟨R, ?_, ?_⟩
  · have hr1 : R.rank ≤ (diagonal dR).rank :=
      (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    rw [rank_diagonal] at hr1
    let f : {i : Fin n // dR i ≠ 0} → Fin r := fun x ↦
      ⟨x.1.1, by by_contra hge; exact x.2 (by simp [dR, hge])⟩
    have hf : Function.Injective f := fun a b hab ↦
      Subtype.ext (Fin.ext (congrArg (fun z : Fin r ↦ z.1) hab))
    exact hr1.trans (by simpa using Fintype.card_le_of_injective f hf)
  · rw [hsub]; dsimp [N_mat]
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hε.le).mpr fun i ↦ ?_
    dsimp [dN]; split_ifs with hi
    · simp [hε.le]
    · rw [RCLike.norm_of_nonneg (M.toEuclideanLin.singularValues_nonneg i)]
      have hge : #{j : Fin n | ε ≤ σ j} ≤ (i : ℕ) :=
        (singularValueCountOut_zero_eq_gt ε M).symm ▸ not_lt.mp hi
      exact (lt_of_card_filter_le_antitone
        (fun _ _ hij ↦ M.toEuclideanLin.singularValues_antitone hij) hge).le

/-- Every matrix sequence strongly clustered at `0` in singular values admits a uniform-rank
matrix approximation within any operator-norm tolerance `ε > 0`. -/
theorem exists_low_rank_approx_of_isStrongSingularValueCluster_zero
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (h : IsStrongSingularValueCluster d A 0) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∀ N,
      ∃ B : Matrix (Fin (d N)) (Fin (d N)) 𝕜, B.rank ≤ r ∧ ‖A N - B‖ ≤ ε := by
  intro ε hε
  obtain ⟨r, hr⟩ := isStrongSingularValueCluster_iff_forall.mp h ε hε
  exact ⟨r, fun N ↦ let ⟨B, hBr, hBn⟩ :=
    exists_rank_le_singularValueCountOut_and_norm_sub_le (A N) hε
    ⟨B, hBr.trans (hr N), hBn⟩⟩

/-- Shifting a matrix `M` to `1 - M` reflects eigenvalue outlier counts around `s ↦ 1 - s`. -/
@[simp]
theorem eigenvalueCountOut_one_sub {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] {n : ℕ}
    (s : ℂ) (ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    eigenvalueCountOut (1 - s) ε (1 - M) = eigenvalueCountOut s ε M := by
  rw [eigenvalueCountOut_def, eigenvalueCountOut_def, eigenvalueMultiset_one_sub,
    Multiset.countP_map, Multiset.countP_eq_card_filter]
  congr 2; ext z
  simp only [dist_eq_norm, show (1 - z) - (1 - s) = -(z - s) by ring, norm_neg]

/-- `{1 - A_N}` is strongly clustered at `1` in eigenvalues if and only if `{A_N}` is strongly
clustered at `0` in eigenvalues. -/
theorem isStrongEigenvalueCluster_one_sub_iff {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ]
    {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} :
    IsStrongEigenvalueCluster d (fun N ↦ 1 - A N) 1 ↔ IsStrongEigenvalueCluster d A 0 := by
  have heq (ε : ℝ) (N : ℕ) : eigenvalueCountOut 1 ε (1 - A N) = eigenvalueCountOut 0 ε (A N) := by
    simpa using eigenvalueCountOut_one_sub (0 : ℂ) ε (A N)
  rw [isStrongEigenvalueCluster_def, isStrongEigenvalueCluster_def]; simp_rw [heq]

/-- `{1 - A_N}` is weakly clustered at `1` in eigenvalues if and only if `{A_N}` is weakly
clustered at `0` in eigenvalues. -/
theorem isWeakEigenvalueCluster_one_sub_iff {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ]
    {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} :
    IsWeakEigenvalueCluster d (fun N ↦ 1 - A N) 1 ↔ IsWeakEigenvalueCluster d A 0 := by
  have heq (ε : ℝ) (N : ℕ) : eigenvalueCountOut 1 ε (1 - A N) = eigenvalueCountOut 0 ε (A N) := by
    simpa using eigenvalueCountOut_one_sub (0 : ℂ) ε (A N)
  rw [isWeakEigenvalueCluster_def, isWeakEigenvalueCluster_def]; simp_rw [heq]

private lemma singularValues_one_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (i : Fin n) :
    (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin.singularValues i = 1 :=
  singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (1 : Matrix (Fin n) (Fin n) 𝕜) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ _ _ ↦ le_rfl) 1 1 (by simp) i

/-- For any square matrix `M` and `ε > 0`, the number of singular values of `1 - M` outside
`(1 - ε, 1 + ε)` is at most `2 * singularValueCountOut 0 (ε / 2) M`. -/
theorem singularValueCountOut_one_sub_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) {ε : ℝ} (hε : 0 < ε) :
    singularValueCountOut 1 ε (1 - M) ≤ 2 * singularValueCountOut 0 (ε / 2) M := by
  set r := singularValueCountOut 0 (ε / 2) M
  obtain ⟨R, hR, hN⟩ := exists_rank_le_singularValueCountOut_and_norm_sub_le M (half_pos hε)
  set N_mat := M - R
  have hM_eq : M = R + N_mat := by dsimp [N_mat]; abel
  have hEq1 : 1 - M = (1 : Matrix (Fin n) (Fin n) 𝕜) + (-R) + (-N_mat) := by rw [hM_eq]; abel
  have hEq2 : (1 : Matrix (Fin n) (Fin n) 𝕜) = (1 - M) + R + N_mat := by rw [hM_eq]; abel
  have hR_neg : (-R).rank ≤ r := by
    rw [show (-R) = (-1 : Matrix (Fin n) (Fin n) 𝕜) * R by simp]
    exact (rank_mul_le_right (-1) R).trans hR
  have hN_neg : ‖-N_mat‖ ≤ ε / 2 := by simpa [norm_neg] using hN
  let sLt : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < r
  let sHi : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ n ≤ (k : ℕ) + r
  have hsub : Finset.univ.filter
      (fun k : Fin n ↦ ¬ dist ((1 - M).toEuclideanLin.singularValues k) 1 < ε) ⊆ sLt ∪ sHi := by
    intro k hk; by_contra hnot
    have hk_lt_n := k.isLt
    have hnot_lt : ¬ (k : ℕ) < r := fun h ↦
      hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hnot_hi : ¬ n ≤ (k : ℕ) + r := fun h ↦
      hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    let m₁ : Fin n := ⟨(k : ℕ) - r, by omega⟩
    have h1 := singularValues_add_rank_le hEq1 hR_neg hN_neg (m₁ : ℕ)
    rw [show (m₁ : ℕ) + r = (k : ℕ) by dsimp [m₁]; omega, singularValues_one_apply m₁] at h1
    let m₂ : Fin n := ⟨(k : ℕ) + r, by omega⟩
    have h2 := singularValues_add_rank_le hEq2 hR hN (k : ℕ)
    change (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin.singularValues m₂ ≤ _ at h2
    rw [singularValues_one_apply m₂] at h2
    exact (Finset.mem_filter.mp hk).2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hcard_lt : sLt.card ≤ r := by
    let f : sLt → Fin r := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
    have hf : Function.Injective f := fun a b h ↦
      Subtype.ext (Fin.ext (congrArg (fun z : Fin r ↦ z.1) h))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hcard_hi : sHi.card ≤ r := by
    let f : sHi → Fin r := fun x ↦
      ⟨n - 1 - x.1.1, by have := (Finset.mem_filter.mp x.2).2; have := x.1.isLt; omega⟩
    have hf : Function.Injective f := fun a b h ↦ by
      have hval : n - 1 - a.1.1 = n - 1 - b.1.1 := congrArg (fun z : Fin r ↦ z.1) h
      have := a.1.isLt; have := b.1.isLt; exact Subtype.ext (Fin.ext (by omega))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  rw [singularValueCountOut_def]
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    ((add_le_add hcard_lt hcard_hi).trans_eq (two_mul r).symm)

/-- If `{A_N}` is strongly clustered at `0` in singular values, then `{1 - A_N}` is strongly
clustered at `1` in singular values. -/
theorem isStrongSingularValueCluster_one_sub_of_zero {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (h : IsStrongSingularValueCluster d A 0) :
    IsStrongSingularValueCluster d (fun N ↦ 1 - A N) 1 := by
  rw [isStrongSingularValueCluster_def] at h ⊢
  intro ε hε; obtain ⟨q, hq⟩ := h (ε / 2) (half_pos hε)
  exact ⟨2 * q, hq.mono fun N hN ↦
    (singularValueCountOut_one_sub_le (A N) hε).trans (Nat.mul_le_mul_left 2 hN)⟩

/-- If `{A_N}` is weakly clustered at `0` in singular values, then `{1 - A_N}` is weakly
clustered at `1` in singular values. -/
theorem isWeakSingularValueCluster_one_sub_of_zero {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (h : IsWeakSingularValueCluster d A 0) :
    IsWeakSingularValueCluster d (fun N ↦ 1 - A N) 1 := by
  rw [isWeakSingularValueCluster_def] at h ⊢; intro ε hε
  refine squeeze_zero (g := fun N ↦ 2 * ((singularValueCountOut 0 (ε / 2) (A N) : ℝ) / (d N : ℝ)))
    (fun _ ↦ by positivity) (fun N ↦ ?_)
    (by simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (h (ε / 2) (half_pos hε)))
  have hle : (singularValueCountOut 1 ε (1 - A N) : ℝ) ≤
      2 * (singularValueCountOut 0 (ε / 2) (A N) : ℝ) := by
    exact_mod_cast singularValueCountOut_one_sub_le (A N) hε
  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

end LowRankAndOneSub

/-! ### 3. Schatten `p`-Norm Criteria, Bounded-Norm Spectral Transfer, and Sharpness Witness -/

section SchattenClustering

private lemma algebraMap_star_complex {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] (x : 𝕜) :
    algebraMap 𝕜 ℂ (star x) = star (algebraMap 𝕜 ℂ x) := by
  have hre (r : ℝ) : algebraMap 𝕜 ℂ (r : 𝕜) = (r : ℂ) := by
    change algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 r) = _
    rw [← IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ, Complex.coe_algebraMap]
  have hx : x = (RCLike.re x : 𝕜) + (RCLike.im x : 𝕜) * (RCLike.I : 𝕜) :=
    (RCLike.re_add_im x).symm
  have hstar_x : star x = (RCLike.re x : 𝕜) - (RCLike.im x : 𝕜) * (RCLike.I : 𝕜) := by
    rw [RCLike.star_def]; conv_lhs => rw [hx]
    rw [map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.conj_I]; ring
  rcases RCLike.I_mul_I_ax (K := 𝕜) with hI0 | hI2
  · conv_lhs => rw [hstar_x]
    conv_rhs => rw [hx]
    rw [hI0, mul_zero, add_zero, sub_zero, hre, Complex.star_def, Complex.conj_ofReal]
  · set w : ℂ := algebraMap 𝕜 ℂ (RCLike.I : 𝕜)
    have hw_sq : w * w = -1 := by dsimp [w]; rw [← map_mul, hI2, map_neg, map_one]
    have hw_cases : w = Complex.I ∨ w = -Complex.I :=
      (mul_eq_zero.mp (by linear_combination hw_sq - Complex.I_mul_I)).imp
        sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp
    have hstar_w : star w = -w := by rcases hw_cases with hw | hw <;> simp [hw]
    have hlhs : algebraMap 𝕜 ℂ (star x) = (RCLike.re x : ℂ) - (RCLike.im x : ℂ) * w := by
      conv_lhs => rw [hstar_x]
      rw [map_sub, map_mul, hre, hre]
    have hrhs : star (algebraMap 𝕜 ℂ x) = (RCLike.re x : ℂ) - (RCLike.im x : ℂ) * w := by
      conv_lhs => rw [hx]
      rw [map_add, map_mul, hre, hre, star_add, star_mul', hstar_w]
      simp only [Complex.star_def, Complex.conj_ofReal]; ring
    rw [hlhs, hrhs]

private lemma norm_algebraMap_complex {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] (x : 𝕜) : ‖algebraMap 𝕜 ℂ x‖ = ‖x‖ := by
  have hsq : ‖algebraMap 𝕜 ℂ x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : star x * x = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
    have h2 := congrArg (algebraMap 𝕜 ℂ) h1
    rw [map_mul, algebraMap_star_complex] at h2
    have h3 : algebraMap 𝕜 ℂ ((‖x‖ ^ 2 : ℝ) : 𝕜) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      change algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 (‖x‖ ^ 2)) = _
      rw [← IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ, Complex.coe_algebraMap]
    rw [h3, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow] at h2
    exact_mod_cast h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma continuous_algebraMap_complex {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] : Continuous (algebraMap 𝕜 ℂ) :=
  (AddMonoidHomClass.isometry_of_norm (algebraMap 𝕜 ℂ) norm_algebraMap_complex).continuous

private lemma singularValues_map_algebraMap_complex {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) :
    (toEuclideanLin (M.map (algebraMap 𝕜 ℂ))).singularValues =
      (toEuclideanLin M).singularValues := by
  have hmem_u {U : Matrix (Fin n) (Fin n) 𝕜} (hU : U ∈ unitaryGroup (Fin n) 𝕜) :
      U.map (algebraMap 𝕜 ℂ) ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff] at hU ⊢
    have hstar : star (U.map (algebraMap 𝕜 ℂ)) = (star U).map (algebraMap 𝕜 ℂ) := by
      ext i j; rw [star_apply, Matrix.map_apply, Matrix.map_apply, star_apply,
        algebraMap_star_complex]
    rw [hstar]
    change RingHom.mapMatrix (algebraMap 𝕜 ℂ) U *
      RingHom.mapMatrix (algebraMap 𝕜 ℂ) (star U) = 1
    rw [← map_mul, hU, map_one]
  obtain ⟨U, V, hM⟩ := exists_unitary_mul_diagonal_mul_unitary M
  let Uc : unitaryGroup (Fin n) ℂ := ⟨U.1.map (algebraMap 𝕜 ℂ), hmem_u U.2⟩
  let Vc : unitaryGroup (Fin n) ℂ := ⟨V.1.map (algebraMap 𝕜 ℂ), hmem_u V.2⟩
  have hMc : M.map (algebraMap 𝕜 ℂ) = (Uc : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun j : Fin n ↦ (((toEuclideanLin M).singularValues j : ℝ) : ℂ)) * Vc := by
    have hmap := congrArg (RingHom.mapMatrix (algebraMap 𝕜 ℂ)) hM
    simp only [map_mul, RingHom.mapMatrix_apply] at hmap
    change M.map (algebraMap 𝕜 ℂ) = _; rw [hmap]; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.map_apply, diagonal_apply_eq]
      change algebraMap 𝕜 ℂ (algebraMap ℝ 𝕜 _) = _
      rw [← IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ, Complex.coe_algebraMap]
    · simp [hij]
  ext i
  by_cases hi : i < n
  · exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (M.map (algebraMap 𝕜 ℂ)) (fun j : Fin n ↦ (toEuclideanLin M).singularValues j)
      (fun j ↦ (toEuclideanLin M).singularValues_nonneg j)
      (fun _ _ hab ↦ (toEuclideanLin M).singularValues_antitone hab) Uc Vc hMc ⟨i, hi⟩
  · push Not at hi
    rw [(toEuclideanLin (M.map (algebraMap 𝕜 ℂ))).singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace] using hi),
      (toEuclideanLin M).singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace] using hi)]

private lemma eigenvalueCountOut_zero_eq_card_eigenModuli {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    {n : ℕ} (ε : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    eigenvalueCountOut 0 ε M =
      #{j : Fin n | ε ≤ Matrix.eigenModuli (M.map (algebraMap 𝕜 ℂ)) j} := by
  rw [eigenvalueCountOut_def, Multiset.countP_eq_card_filter]
  simp only [dist_zero_right, not_lt]
  rw [← Multiset.countP_map norm, eigenvalueMultiset_map_norm, Multiset.countP_map,
    ← Finset.filter_val]
  rfl

private lemma schattenNorm_rpow_eq_sum {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {p : ℝ} (hp : 0 < p)
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    schattenNorm p M ^ p = ∑ i : Fin n, (M.toEuclideanLin.singularValues i) ^ p := by
  have hsum : 0 ≤ ∑ i : Fin (Fintype.card (Fin n)), (M.toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (M.toEuclideanLin.singularValues_nonneg i) p
  rw [schattenNorm_def, ← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one]
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun _ ↦ rfl

private lemma card_filter_le_mul_rpow_le_sum {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) :
    (#{i : Fin n | ε ≤ f i} : ℝ) * ε ^ p ≤ ∑ i : Fin n, f i ^ p :=
  calc (#{i : Fin n | ε ≤ f i} : ℝ) * ε ^ p
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ε ≤ f i), ε ^ p := by simp
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ε ≤ f i), f i ^ p :=
        Finset.sum_le_sum fun _ hi ↦ Real.rpow_le_rpow hε (Finset.mem_filter.mp hi).2 hp.le
    _ ≤ ∑ i : Fin n, f i ^ p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
          Real.rpow_nonneg (hf i) p

/-- **Markov inequality for singular values**: for `p > 0` and `ε ≥ 0`,
`(singularValueCountOut 0 ε M) * ε^p ≤ ‖M‖_p^p`. -/
theorem singularValueCountOut_zero_mul_rpow_le_schattenNorm_rpow {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (M : Matrix (Fin n) (Fin n) 𝕜) :
    (singularValueCountOut 0 ε M : ℝ) * ε ^ p ≤ schattenNorm p M ^ p := by
  rw [singularValueCountOut_zero_eq_gt, schattenNorm_rpow_eq_sum hp]
  exact card_filter_le_mul_rpow_le_sum (fun i ↦ M.toEuclideanLin.singularValues_nonneg i) hp hε

/-- **Markov–Weyl power inequality for eigenvalues**: for `p > 0` and `ε ≥ 0`,
`(eigenvalueCountOut 0 ε M) * ε^p ≤ ‖M‖_p^p`. -/
theorem eigenvalueCountOut_zero_mul_rpow_le_schattenNorm_rpow {𝕜 : Type*} [RCLike 𝕜]
    [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] {n : ℕ}
    {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (M : Matrix (Fin n) (Fin n) 𝕜) :
    (eigenvalueCountOut 0 ε M : ℝ) * ε ^ p ≤ schattenNorm p M ^ p := by
  set Mc := M.map (algebraMap 𝕜 ℂ)
  rw [eigenvalueCountOut_zero_eq_card_eigenModuli, schattenNorm_rpow_eq_sum hp]
  have hweyl := sum_eigenModuli_rpow_le_sum_singularValues_rpow (le_refl n) Mc hp
  rw [singularValues_map_algebraMap_complex] at hweyl
  exact (card_filter_le_mul_rpow_le_sum (eigenModuli_nonneg Mc) hp hε).trans
    (by simpa only [Fin.castLE_refl] using hweyl)

private lemma eventually_count_le_of_mul_rpow_le {c : ℕ → ℕ} {s : ℕ → ℝ}
    (hs_nonneg : ∀ N, 0 ≤ s N) {p ε C : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hmarkov : ∀ N, (c N : ℝ) * ε ^ p ≤ s N ^ p) (hC : ∀ᶠ N in atTop, s N ≤ C) :
    ∃ q : ℕ, ∀ᶠ N in atTop, c N ≤ q := by
  obtain ⟨q, hq⟩ := exists_nat_ge ((max C 0) ^ p / ε ^ p)
  refine ⟨q, hC.mono fun N hN ↦ ?_⟩
  have hle : (c N : ℝ) ≤ (q : ℝ) :=
    ((le_div_iff₀ (Real.rpow_pos_of_pos hε p)).mpr ((hmarkov N).trans
      (Real.rpow_le_rpow (hs_nonneg N) (hN.trans (le_max_left C 0)) hp.le))).trans hq
  exact_mod_cast hle

/-- **Schatten `p`-norm criterion for strong singular-value clustering at `0`**: if `p > 0` and
`schattenNorm p (A N)` is eventually bounded, then `{A_N}` is strongly clustered at `0` in
singular values. -/
theorem isStrongSingularValueCluster_zero_of_schattenNorm_le {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {p C : ℝ} (hp : 0 < p) (h : ∀ᶠ N in atTop, schattenNorm p (A N) ≤ C) :
    IsStrongSingularValueCluster d A 0 := by
  rw [isStrongSingularValueCluster_def]
  exact fun ε hε ↦ eventually_count_le_of_mul_rpow_le (fun N ↦ schattenNorm_nonneg p (A N))
    hp hε (fun N ↦ singularValueCountOut_zero_mul_rpow_le_schattenNorm_rpow hp hε.le (A N)) h

/-- **Schatten `p`-norm criterion for strong eigenvalue clustering at `0`**: if `p > 0` and
`schattenNorm p (A N)` is eventually bounded, then `{A_N}` is strongly clustered at `0` in
eigenvalues. -/
theorem isStrongEigenvalueCluster_zero_of_schattenNorm_le {𝕜 : Type*} [RCLike 𝕜]
    [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
    {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    {p C : ℝ} (hp : 0 < p) (h : ∀ᶠ N in atTop, schattenNorm p (A N) ≤ C) :
    IsStrongEigenvalueCluster d A 0 := by
  rw [isStrongEigenvalueCluster_def]
  exact fun ε hε ↦ eventually_count_le_of_mul_rpow_le (fun N ↦ schattenNorm_nonneg p (A N))
    hp hε (fun N ↦ eigenvalueCountOut_zero_mul_rpow_le_schattenNorm_rpow hp hε.le (A N)) h

private lemma tendsto_count_div_zero_of_mul_rpow_le_of_littleO
    {d c : ℕ → ℕ} (hle_d : ∀ N, c N ≤ d N) {s : ℕ → ℝ} (hs_nonneg : ∀ N, 0 ≤ s N)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (hmarkov : ∀ N, (c N : ℝ) * ε ^ p ≤ s N ^ p)
    (ho : s =o[atTop] fun N ↦ (d N : ℝ) ^ (1 / p)) :
    Tendsto (fun N ↦ (c N : ℝ) / (d N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  let κ : ℝ := ε * (δ / 2) ^ (1 / p)
  have hκ : 0 < κ := mul_pos hε (Real.rpow_pos_of_pos (half_pos hδ) _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ho.bound hκ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  rcases Nat.eq_zero_or_pos (d N) with hd0 | hd_pos
  · simpa [Nat.eq_zero_of_le_zero ((hle_d N).trans_eq hd0), hd0] using hδ
  · have hdR : (0 : ℝ) < d N := Nat.cast_pos.mpr hd_pos
    have hs_le : s N ≤ κ * (d N : ℝ) ^ (1 / p) := by
      have h1 := hN₀ N hN
      rwa [Real.norm_of_nonneg (hs_nonneg N),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h1
    have hsp_le : s N ^ p ≤ ε ^ p * (δ / 2) * (d N : ℝ) := by
      calc s N ^ p ≤ (κ * (d N : ℝ) ^ (1 / p)) ^ p := Real.rpow_le_rpow (hs_nonneg N) hs_le hp.le
        _ = κ ^ p * ((d N : ℝ) ^ (1 / p)) ^ p :=
            Real.mul_rpow hκ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = ε ^ p * (δ / 2) * (d N : ℝ) := by
            dsimp [κ]; rw [Real.mul_rpow hε.le (Real.rpow_nonneg (half_pos hδ).le _),
              ← Real.rpow_mul (half_pos hδ).le, ← Real.rpow_mul (Nat.cast_nonneg _),
              one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one]
    have hdiv : (c N : ℝ) / (d N : ℝ) ≤ δ / 2 := by
      rw [div_le_iff₀ hdR]; have := (hmarkov N).trans hsp_le; nlinarith
    linarith

/-- **Schatten `p`-norm `o(d_N^{1/p})` criterion for weak singular-value clustering at `0`**. -/
theorem isWeakSingularValueCluster_zero_of_schattenNorm_littleO {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {p : ℝ} (hp : 0 < p)
    (h : (fun N ↦ schattenNorm p (A N)) =o[atTop] fun N ↦ (d N : ℝ) ^ (1 / p)) :
    IsWeakSingularValueCluster d A 0 := by
  rw [isWeakSingularValueCluster_def]
  exact fun ε hε ↦ tendsto_count_div_zero_of_mul_rpow_le_of_littleO
    (fun N ↦ singularValueCountOut_le 0 ε (A N)) (fun N ↦ schattenNorm_nonneg p (A N)) hp hε
    (fun N ↦ singularValueCountOut_zero_mul_rpow_le_schattenNorm_rpow hp hε.le (A N)) h

/-- **Schatten `p`-norm `o(d_N^{1/p})` criterion for weak eigenvalue clustering at `0`**. -/
theorem isWeakEigenvalueCluster_zero_of_schattenNorm_littleO {𝕜 : Type*} [RCLike 𝕜]
    [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
    {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜} {p : ℝ} (hp : 0 < p)
    (h : (fun N ↦ schattenNorm p (A N)) =o[atTop] fun N ↦ (d N : ℝ) ^ (1 / p)) :
    IsWeakEigenvalueCluster d A 0 := by
  rw [isWeakEigenvalueCluster_def]
  exact fun ε hε ↦ tendsto_count_div_zero_of_mul_rpow_le_of_littleO
    (fun N ↦ eigenvalueCountOut_le 0 ε (A N)) (fun N ↦ schattenNorm_nonneg p (A N)) hp hε
    (fun N ↦ eigenvalueCountOut_zero_mul_rpow_le_schattenNorm_rpow hp hε.le (A N)) h

/-- **Operator-norm boundedness transfers weak singular-value clustering at `0` to weak eigenvalue
clustering at `0`** via Weyl's multiplicative inequality. -/
theorem isWeakEigenvalueCluster_zero_of_isWeakSingularValueCluster_of_norm_le
    {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
    {d : ℕ → ℕ} {A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) 𝕜}
    (hsv : IsWeakSingularValueCluster d A 0) {C : ℝ} (hnorm : ∀ᶠ N in atTop, ‖A N‖ ≤ C) :
    IsWeakEigenvalueCluster d A 0 := by
  rw [isWeakEigenvalueCluster_def]; intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  set B : ℝ := max 2 (max C 1 / δ)
  have hB_pos : 0 < B := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge_one : 1 ≤ Real.log B / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log zero_lt_two (le_max_left _ _))
  have hC_le : C ≤ B * δ := (le_max_left C 1).trans ((div_le_iff₀ hδ).mp (le_max_right _ _))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (g := fun N ↦
      (Real.log B / Real.log 2) * ((singularValueCountOut 0 δ (A N) : ℝ) / (d N : ℝ)))
    ?_ (by simpa using (tendsto_const_nhds (x := Real.log B / Real.log 2)).mul (hsv δ hδ))
  filter_upwards [hnorm] with N hAN
  suffices hk_le : (eigenvalueCountOut 0 ε (A N) : ℝ) ≤
      (Real.log B / Real.log 2) * (singularValueCountOut 0 δ (A N) : ℝ) by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hk_le (Nat.cast_nonneg _)
  set n := d N; set M := A N; set Mc := M.map (algebraMap 𝕜 ℂ)
  set k := eigenvalueCountOut 0 ε M; set m := singularValueCountOut 0 δ M
  rcases le_or_gt k m with hkm | hmk
  · exact ((Nat.cast_le.mpr hkm).trans_eq (one_mul _).symm).trans
      (mul_le_mul_of_nonneg_right hlog_ge_one (Nat.cast_nonneg _))
  · have hk_le_n : k ≤ n := eigenvalueCountOut_le 0 ε M
    have hweyl := prod_eigenModuli_le_prod_singularValues hk_le_n Mc
    rw [singularValues_map_algebraMap_complex] at hweyl
    have hk_eq : k = #{i : Fin n | ε ≤ eigenModuli Mc i} :=
      eigenvalueCountOut_zero_eq_card_eigenModuli ε M
    have hm_eq : m = #{i : Fin n | δ ≤ M.toEuclideanLin.singularValues i} :=
      singularValueCountOut_zero_eq_gt δ M
    have hlhs : ε ^ k ≤ ∏ j : Fin k, eigenModuli Mc (Fin.castLE hk_le_n j) := by
      calc ε ^ k = ∏ _j : Fin k, ε := by simp
        _ ≤ ∏ j : Fin k, eigenModuli Mc (Fin.castLE hk_le_n j) := by
          gcongr with j _
          exact le_of_lt_card_filter_antitone (eigenModuli_antitone Mc) (hk_eq ▸ j.isLt)
    let sHead : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < m
    let sTail : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ ¬ (j : ℕ) < m
    have hcard_head : sHead.card = m := by
      let eqv : Fin m ≃ sHead :=
        { toFun := fun i ↦ ⟨⟨i.1, i.isLt.trans hmk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
          invFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      simpa [Fintype.card_coe] using (Fintype.card_congr eqv).symm
    have hcard_tail : sTail.card = k - m := by
      have htot : sHead.card + sTail.card = k := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : Fin k ↦ (j : ℕ) < m)
      omega
    have hprod_head :
        (∏ j ∈ sHead, M.toEuclideanLin.singularValues (Fin.castLE hk_le_n j)) ≤ (B * δ) ^ m := by
      calc ∏ j ∈ sHead, M.toEuclideanLin.singularValues (Fin.castLE hk_le_n j)
          ≤ ∏ _j ∈ sHead, (B * δ) := by
            gcongr with j _
            · exact fun _ _ ↦ M.toEuclideanLin.singularValues_nonneg _
            · exact (M.toEuclideanLin.singularValues_antitone (Nat.zero_le _)).trans
                (by rw [singularValues_zero_eq_l2OpNorm, l2_opNorm_toEuclideanCLM]
                    exact hAN.trans hC_le)
        _ = (B * δ) ^ m := by rw [Finset.prod_const, hcard_head]
    have hprod_tail :
        (∏ j ∈ sTail, M.toEuclideanLin.singularValues (Fin.castLE hk_le_n j)) ≤ δ ^ (k - m) := by
      calc ∏ j ∈ sTail, M.toEuclideanLin.singularValues (Fin.castLE hk_le_n j)
          ≤ ∏ _j ∈ sTail, δ := by
            gcongr with j hj
            · exact fun _ _ ↦ M.toEuclideanLin.singularValues_nonneg _
            · have hj_ge : m ≤ (Fin.castLE hk_le_n j : ℕ) :=
                not_lt.mp (by simpa using (Finset.mem_filter.mp hj).2)
              exact (lt_of_card_filter_le_antitone
                (fun _ _ hij ↦ M.toEuclideanLin.singularValues_antitone hij)
                (by rwa [← hm_eq])).le
        _ = δ ^ (k - m) := by rw [Finset.prod_const, hcard_tail]
    have hrhs : (∏ j : Fin k, M.toEuclideanLin.singularValues (Fin.castLE hk_le_n j)) ≤
        B ^ m * δ ^ k := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ (j : ℕ) < m)]
      exact (mul_le_mul hprod_head hprod_tail
        (Finset.prod_nonneg fun _ _ ↦ M.toEuclideanLin.singularValues_nonneg _)
        (by positivity)).trans_eq
          (by rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hmk.le])
    have h2pow : (2 : ℝ) ^ k * δ ^ k ≤ B ^ m * δ ^ k := by
      have htot := (hlhs.trans hweyl).trans hrhs
      rwa [show ε = 2 * δ by dsimp [δ]; ring, mul_pow] at htot
    have hlog_ineq : (k : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log B := by
      simpa [Real.log_pow] using
        Real.log_le_log (pow_pos zero_lt_two k) (le_of_mul_le_mul_right h2pow (pow_pos hδ k))
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith

private def cyclicShiftNext (n : ℕ) (i : Fin (n + 2)) : Fin (n + 2) :=
  ⟨((i : ℕ) + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩

private lemma cyclicShiftNext_injective (n : ℕ) : Function.Injective (cyclicShiftNext n) := by
  intro a b h
  have hval : ((a : ℕ) + 1) % (n + 2) = ((b : ℕ) + 1) % (n + 2) := congrArg Fin.val h
  have ha := a.isLt; have hb := b.isLt
  by_cases ha1 : (a : ℕ) + 1 < n + 2 <;> by_cases hb1 : (b : ℕ) + 1 < n + 2
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hval; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt ha1, show (b : ℕ) + 1 = n + 2 by omega, Nat.mod_self] at hval; omega
  · rw [show (a : ℕ) + 1 = n + 2 by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hval; omega
  · exact Fin.ext (by omega)

private def cyclicShiftPermMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ if j = cyclicShiftNext n i then 1 else 0

private lemma cyclicShiftPermMatrix_mem_unitaryGroup (n : ℕ) :
    cyclicShiftPermMatrix n ∈ unitaryGroup (Fin (n + 2)) ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, cyclicShiftPermMatrix,
    of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (cyclicShiftNext n i)]
  · simp only [↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show cyclicShiftNext n i ≠ cyclicShiftNext n j from
        fun h ↦ hij (cyclicShiftNext_injective n h)]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Sharpness of operator-norm boundedness**: there exists a real matrix sequence `A` of growing
dimension `d N = N + 2` that is strongly (hence weakly) clustered at `0` in singular values, yet
every eigenvalue of `A N` has modulus `1`, so `A` is not weakly clustered at `0` in eigenvalues. -/
theorem exists_weakSingularValueCluster_zero_not_weakEigenvalueCluster_zero :
    ∃ (d : ℕ → ℕ) (A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) ℝ),
      Tendsto d atTop atTop ∧ IsStrongSingularValueCluster d A 0 ∧
      IsWeakSingularValueCluster d A 0 ∧ (∀ N, ∀ z ∈ eigenvalueMultiset (A N), ‖z‖ = 1) ∧
      ¬ IsWeakEigenvalueCluster d A 0 := by
  let d : ℕ → ℕ := fun N ↦ N + 2
  have hd : Tendsto d atTop atTop := tendsto_add_atTop_nat 2
  let D_gl : ∀ N, GL (Fin (d N)) ℝ := fun N ↦
    { val := diagonal fun i : Fin (d N) ↦ ((d N : ℝ)) ^ (i : ℕ)
      inv := diagonal fun i : Fin (d N) ↦ (((d N : ℝ)) ^ (i : ℕ))⁻¹
      val_inv := by
        rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
        exact mul_inv_cancel₀ (pow_ne_zero _ (by dsimp [d]; positivity))
      inv_val := by
        rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
        exact inv_mul_cancel₀ (pow_ne_zero _ (by dsimp [d]; positivity)) }
  let A : ∀ N, Matrix (Fin (d N)) (Fin (d N)) ℝ := fun N ↦
    (D_gl N : Matrix (Fin (d N)) (Fin (d N)) ℝ) * cyclicShiftPermMatrix N *
      (((D_gl N)⁻¹ : GL (Fin (d N)) ℝ) : Matrix (Fin (d N)) (Fin (d N)) ℝ)
  have hstrong : IsStrongSingularValueCluster d A 0 := by
    rw [isStrongSingularValueCluster_def]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨1, eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩⟩
    have hd_pos : (0 : ℝ) < d N := by dsimp [d]; positivity
    let R : Matrix (Fin (d N)) (Fin (d N)) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = N + 1 ∧ j = 0 then ((d N : ℝ)) ^ (N + 1) else 0
    let S : Matrix (Fin (d N)) (Fin (d N)) ℝ :=
      Matrix.of fun i j ↦
        if (i : ℕ) < N + 1 ∧ j = cyclicShiftNext N i then (d N : ℝ)⁻¹ else 0
    have hA_eq : A N = 0 + R + S := by
      rw [zero_add]; ext i j
      change (diagonal (fun k : Fin (d N) ↦ ((d N : ℝ)) ^ (k : ℕ)) * cyclicShiftPermMatrix N *
        diagonal (fun k : Fin (d N) ↦ (((d N : ℝ)) ^ (k : ℕ))⁻¹)) i j = R i j + S i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; dsimp [cyclicShiftPermMatrix, R, S]
      by_cases hj : j = cyclicShiftNext N i
      · subst hj; simp only [↓reduceIte]
        by_cases hi : (i : ℕ) < N + 1
        · have hi_ne : (i : ℕ) ≠ N + 1 := by omega
          have hval : (cyclicShiftNext N i : ℕ) = (i : ℕ) + 1 :=
            Nat.mod_eq_of_lt (by omega)
          simp only [hi, hi_ne, false_and, true_and, ↓reduceIte, zero_add, hval, pow_succ, mul_one]
          field_simp [hd_pos.ne']
        · have hi_eq : (i : ℕ) = N + 1 := by have := i.isLt; dsimp [d] at this; omega
          have hc0 : cyclicShiftNext N i = 0 := by
            ext; simp [cyclicShiftNext, hi_eq, show N + 1 + 1 = N + 2 by omega]
          simp [hi_eq, hc0]
      · have hnot0 : ¬ ((i : ℕ) = N + 1 ∧ j = 0) := by
          rintro ⟨hi_eq, rfl⟩
          exact hj (by ext; simp [cyclicShiftNext, hi_eq, show N + 1 + 1 = N + 2 by omega])
        simp [hj, hnot0]
    have hR_rank : R.rank ≤ 1 := by
      let U_col : Matrix (Fin (d N)) (Fin 1) ℝ :=
        Matrix.of fun i _ ↦ if (i : ℕ) = N + 1 then ((d N : ℝ)) ^ (N + 1) else 0
      let V_row : Matrix (Fin 1) (Fin (d N)) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
      have hR_prod : R = U_col * V_row := by
        ext i j; simp only [R, U_col, V_row, of_apply, Matrix.mul_apply, Fin.sum_univ_one]
        by_cases hi : (i : ℕ) = N + 1 <;> by_cases hj : j = 0 <;> simp [hi, hj]
      rw [hR_prod]
      exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans_eq (Fintype.card_fin 1))
    have hS_lt : ‖S‖ < ε := by
      have hsq : schattenNorm 2 S ^ 2 ≤ (d N : ℝ)⁻¹ := by
        rw [schattenNorm_two_sq_eq_sum_norm_sq]
        have hrow (i : Fin (d N)) : ∑ j : Fin (d N), ‖S i j‖ ^ 2 ≤ ((d N : ℝ)⁻¹) ^ 2 := by
          rw [Finset.sum_eq_single (cyclicShiftNext N i)]
          · dsimp [S]; split_ifs <;> simp
          · intro j _ hj; simp [S, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        calc ∑ i : Fin (d N), ∑ j : Fin (d N), ‖S i j‖ ^ 2
            ≤ ∑ _i : Fin (d N), ((d N : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
          _ = (d N : ℝ) * ((d N : ℝ)⁻¹) ^ 2 := by simp
          _ = (d N : ℝ)⁻¹ := by field_simp [hd_pos.ne']
      have hd_inv_lt : (d N : ℝ)⁻¹ < ε ^ 2 :=
        inv_lt_of_inv_lt₀ (sq_pos_of_pos hε)
          ((by rwa [one_div] at hN₀ : (ε ^ 2)⁻¹ < (N₀ : ℝ)).trans
            (by exact_mod_cast (by omega : N₀ < N + 2)))
      exact (l2_opNorm_le_schattenNorm zero_lt_two S).trans_lt
        ((sq_lt_sq₀ (schattenNorm_nonneg 2 S) hε.le).mp (hsq.trans_lt hd_inv_lt))
    rw [singularValueCountOut_zero_eq_gt]
    have hsub : Finset.univ.filter (fun i : Fin (d N) ↦ ε ≤ (A N).toEuclideanLin.singularValues i)
        ⊆ {⟨0, by dsimp [d]; omega⟩} := fun i hi ↦ by
      rw [Finset.mem_singleton]; by_contra hne0
      have hk : (i : ℕ) = ((i : ℕ) - 1) + 1 := by
        have : (i : ℕ) ≠ 0 := fun h ↦ hne0 (Fin.ext h); omega
      have hsv_le := singularValues_add_rank_le hA_eq hR_rank (le_refl ‖S‖) ((i : ℕ) - 1)
      rw [← hk] at hsv_le; simp only [map_zero, LinearMap.singularValues_zero,
        Finsupp.coe_zero, Pi.zero_apply, zero_add] at hsv_le
      linarith [(Finset.mem_filter.mp hi).2]
    exact (Finset.card_le_card hsub).trans (by simp)
  have heig_mod : ∀ N, ∀ z ∈ eigenvalueMultiset (A N), ‖z‖ = 1 := by
    intro N z hz; dsimp [A] at hz
    rw [eigenvalueMultiset_conj (D_gl N) (cyclicShiftPermMatrix N), eigenvalueMultiset_def] at hz
    set P := cyclicShiftPermMatrix N
    let Pu : unitaryGroup (Fin (d N)) ℝ := ⟨P, cyclicShiftPermMatrix_mem_unitaryGroup N⟩
    have hP_sv (i : Fin (d N)) : (toEuclideanLin P).singularValues i = 1 :=
      singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary P
        (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) Pu 1 (by simp [Pu]) i
    have hroot : (P.map Complex.ofReal).charpoly.IsRoot z := by
      have hr := Polynomial.isRoot_of_mem_roots hz
      rwa [show P.map (algebraMap ℝ ℂ) = P.map Complex.ofReal by
        ext i j; simp [Complex.coe_algebraMap]] at hr
    have hdN_pos : 0 < d N := by dsimp [d]; omega
    have hle1 : ‖z‖ ≤ 1 := by
      have h1 := norm_le_singularValues_zero_of_isRoot_charpoly hroot
      rw [singularValues_map_real_complex] at h1; simpa [hP_sv ⟨0, hdN_pos⟩] using h1
    have hge1 : 1 ≤ ‖z‖ := by
      have h1 := singularValues_last_le_norm_of_isRoot_charpoly hdN_pos hroot
      rw [singularValues_map_real_complex] at h1; simpa [hP_sv ⟨d N - 1, by omega⟩] using h1
    exact le_antisymm hle1 hge1
  have hnot_weak : ¬ IsWeakEigenvalueCluster d A 0 := by
    intro hw
    have hhalf := hw (1 / 2) (by norm_num)
    have heq_one (N : ℕ) : (eigenvalueCountOut 0 (1 / 2) (A N) : ℝ) / (d N : ℝ) = 1 := by
      have hall : ∀ z ∈ eigenvalueMultiset (A N), ¬ dist z 0 < (1 / 2 : ℝ) := fun z hz ↦ by
        rw [dist_zero_right, heig_mod N z hz]; norm_num
      have hd_pos : (0 : ℝ) < d N := by dsimp [d]; positivity
      rw [eigenvalueCountOut_def, Multiset.countP_eq_card.mpr hall, card_eigenvalueMultiset,
        Fintype.card_fin, div_self hd_pos.ne']
    exact zero_ne_one (tendsto_nhds_unique hhalf
      (by simpa only [heq_one] using tendsto_const_nhds (x := (1 : ℝ))))
  exact ⟨d, A, hd, hstrong, hstrong.isWeakSingularValueCluster hd, heig_mod, hnot_weak⟩

end SchattenClustering

/-! ### 4. Kernel Sampling Matrices, Peano–Jordan Domains, and Multidimensional Sampling -/

/-- `N × N` integral-kernel sampling matrix with `(i, j)` entry `(1 / N) * k (i / N) (j / N)`. -/
def kernelSamplingMatrix {𝕜 : Type*} [RCLike 𝕜] (k : ℝ → ℝ → 𝕜) (N : ℕ) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  Matrix.of fun i j : Fin N ↦ ((1 / (N : ℝ) : ℝ) : 𝕜) * k ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ))

/-- Definitional expansion of `Matrix.kernelSamplingMatrix`. -/
theorem kernelSamplingMatrix_def {𝕜 : Type*} [RCLike 𝕜] (k : ℝ → ℝ → 𝕜) (N : ℕ) :
    kernelSamplingMatrix k N = Matrix.of fun i j : Fin N ↦
      ((1 / (N : ℝ) : ℝ) : 𝕜) * k ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) := rfl

@[simp, grind =]
theorem kernelSamplingMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (k : ℝ → ℝ → 𝕜) {N : ℕ} (i j : Fin N) :
    kernelSamplingMatrix k N i j =
      ((1 / (N : ℝ) : ℝ) : 𝕜) * k ((i : ℝ) / (N : ℝ)) ((j : ℝ) / (N : ℝ)) := rfl

/-- If `‖k x y‖ ≤ M` on `[0, 1] × [0, 1]`, then `schattenNorm 2 (kernelSamplingMatrix k N) ≤ M`
for every `N : ℕ`. -/
theorem schattenNorm_two_kernelSamplingMatrix_le {𝕜 : Type*} [RCLike 𝕜] (k : ℝ → ℝ → 𝕜) {M : ℝ}
    (hk : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖k x y‖ ≤ M) (N : ℕ) :
    schattenNorm 2 (kernelSamplingMatrix k N) ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (k 0 0)).trans
    (hk 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · rw [Subsingleton.elim (kernelSamplingMatrix k 0) 0, schattenNorm_zero zero_lt_two]; exact hM
  · have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    refine (sq_le_sq₀ (schattenNorm_nonneg 2 _) hM).mp ?_
    rw [schattenNorm_two_sq_eq_sum_norm_sq]
    have hentry (i j : Fin N) : ‖kernelSamplingMatrix k N i j‖ ^ 2 ≤ M ^ 2 / (N : ℝ) ^ 2 := by
      have hi_mem : (i : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNR).mpr (by exact_mod_cast i.isLt.le)⟩
      have hj_mem : (j : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNR).mpr (by exact_mod_cast j.isLt.le)⟩
      have hn : ‖kernelSamplingMatrix k N i j‖ ≤ M / (N : ℝ) := by
        rw [kernelSamplingMatrix_apply, norm_mul, RCLike.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hk _ hi_mem _ hj_mem) (by positivity)).trans_eq
          (one_div_mul_eq_div (N : ℝ) M)
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (div_pow M (N : ℝ) 2)
    calc ∑ i : Fin N, ∑ j : Fin N, ‖kernelSamplingMatrix k N i j‖ ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, M ^ 2 / (N : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (N : ℝ) * ((N : ℝ) * (M ^ 2 / (N : ℝ) ^ 2)) := by simp
      _ = M ^ 2 := by field_simp [hNR.ne']

/-- If `k` is bounded on `[0, 1] × [0, 1]`, then `kernelSamplingMatrix k` is strongly clustered at
`0` in singular values. -/
theorem isStrongSingularValueCluster_kernelSamplingMatrix {𝕜 : Type*} [RCLike 𝕜]
    (k : ℝ → ℝ → 𝕜) {M : ℝ} (hk : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖k x y‖ ≤ M) :
    IsStrongSingularValueCluster (fun N ↦ N) (kernelSamplingMatrix k) 0 :=
  isStrongSingularValueCluster_zero_of_schattenNorm_le zero_lt_two
    (Eventually.of_forall (schattenNorm_two_kernelSamplingMatrix_le k hk))

/-- If `k` is continuous on `[0, 1] × [0, 1]`, then `kernelSamplingMatrix k` is strongly clustered
at `0` in singular values. -/
theorem isStrongSingularValueCluster_kernelSamplingMatrix_of_continuousOn {𝕜 : Type*} [RCLike 𝕜]
    (k : ℝ → ℝ → 𝕜)
    (hk : ContinuousOn (Function.uncurry k) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    IsStrongSingularValueCluster (fun N ↦ N) (kernelSamplingMatrix k) 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hk
  exact isStrongSingularValueCluster_kernelSamplingMatrix k fun x hx y hy ↦ hM (x, y) ⟨hx, hy⟩

/-- If `k` is bounded on `[0, 1] × [0, 1]`, then `kernelSamplingMatrix k` is strongly clustered at
`0` in eigenvalues. -/
theorem isStrongEigenvalueCluster_kernelSamplingMatrix {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] (k : ℝ → ℝ → 𝕜) {M : ℝ}
    (hk : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖k x y‖ ≤ M) :
    IsStrongEigenvalueCluster (fun N ↦ N) (kernelSamplingMatrix k) 0 :=
  isStrongEigenvalueCluster_zero_of_schattenNorm_le zero_lt_two
    (Eventually.of_forall (schattenNorm_two_kernelSamplingMatrix_le k hk))

/-- If `k` is continuous on `[0, 1] × [0, 1]`, then `kernelSamplingMatrix k` is strongly clustered
at `0` in eigenvalues. -/
theorem isStrongEigenvalueCluster_kernelSamplingMatrix_of_continuousOn {𝕜 : Type*} [RCLike 𝕜]
    [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] (k : ℝ → ℝ → 𝕜)
    (hk : ContinuousOn (Function.uncurry k) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    IsStrongEigenvalueCluster (fun N ↦ N) (kernelSamplingMatrix k) 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hk
  exact isStrongEigenvalueCluster_kernelSamplingMatrix k fun x hx y hy ↦ hM (x, y) ⟨hx, hy⟩

end Matrix

namespace MeasureTheory

/-- A subset `K ⊆ ℝ^m` (`Fin m → ℝ`) is **Peano–Jordan measurable** if it is bounded and its
topological boundary `frontier K` has Lebesgue measure zero. -/
def IsPeanoJordanMeasurable {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  Bornology.IsBounded K ∧ volume (frontier K) = 0

/-- Definitional expansion of `MeasureTheory.IsPeanoJordanMeasurable`. -/
theorem isPeanoJordanMeasurable_def {m : ℕ} (K : Set (Fin m → ℝ)) :
    IsPeanoJordanMeasurable K ↔ Bornology.IsBounded K ∧ volume (frontier K) = 0 := Iff.rfl

private lemma volume_coord_eq_zero {m : ℕ} (i : Fin m) (c : ℝ) :
    volume {x : Fin m → ℝ | x i = c} = 0 := by
  have heq : {x : Fin m → ℝ | x i = c} =
      Set.pi Set.univ fun j : Fin m ↦ if j = i then ({c} : Set ℝ) else Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    exact ⟨fun h j ↦ by split_ifs with hji <;> simp [hji, h], fun h ↦ by simpa using h i⟩
  rw [heq, volume_pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Every closed coordinate box `∏_{j : Fin m} [a j, b j]` in `Fin m → ℝ` is Peano–Jordan
measurable. -/
theorem isPeanoJordanMeasurable_pi_Icc {m : ℕ} (a b : Fin m → ℝ) :
    IsPeanoJordanMeasurable (Set.pi Set.univ fun j : Fin m ↦ Set.Icc (a j) (b j)) := by
  set B : Set (Fin m → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)
  rw [isPeanoJordanMeasurable_def]
  refine ⟨(isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded, ?_⟩
  have hclosed : IsClosed B := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hint : interior B = Set.pi Set.univ fun j : Fin m ↦ Set.Ioo (a j) (b j) := by
    rw [interior_pi_set Set.finite_univ]; simp_rw [interior_Icc]
  have hsub : frontier B ⊆
      ⋃ i : Fin m, ({x : Fin m → ℝ | x i = a i} ∪ {x : Fin m → ℝ | x i = b i}) := by
    intro x hx
    rw [frontier, hclosed.closure_eq, hint] at hx
    have hxB := Set.mem_univ_pi.mp hx.1
    have hx_not_int := hx.2
    rw [Set.mem_univ_pi] at hx_not_int; push Not at hx_not_int
    obtain ⟨i, hi_not⟩ := hx_not_int
    have hxi := Set.mem_Icc.mp (hxB i); rw [Set.mem_Ioo] at hi_not
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rcases eq_or_lt_of_le hxi.1 with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (le_antisymm hxi.2 (not_lt.mp fun h2 ↦ hi_not ⟨h1, h2⟩))
  exact measure_mono_null hsub (measure_iUnion_null fun i ↦
    measure_union_null (volume_coord_eq_zero i (a i)) (volume_coord_eq_zero i (b i)))

private lemma exists_fin_grid_cell {M : ℕ} (hM : 0 < M) {a b t : ℝ} (ht : t ∈ Set.Ioo a b) :
    ∃ k : Fin M, t ∈ Set.Ico (a + (k : ℝ) / (M : ℝ) * (b - a))
      (a + ((k : ℝ) + 1) / (M : ℝ) * (b - a)) := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let S : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦
    t < a + ((k : ℝ) + 1) / (M : ℝ) * (b - a)
  have hS : S.Nonempty := ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
      simp only [hm1, div_self hMR.ne', one_mul]; linarith [ht.2]⟩⟩
  obtain ⟨k, hk_mem, hk_min⟩ := S.exists_min_image Fin.val hS
  refine ⟨k, ?_, (Finset.mem_filter.mp hk_mem).2⟩
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
  · simp only [hk0, Nat.cast_zero, zero_div, zero_mul, add_zero]; exact ht.1.le
  · by_contra! hlt
    let k' : Fin M := ⟨(k : ℕ) - 1, by omega⟩
    have hmin := hk_min k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hk1 : ((k' : ℕ) : ℝ) + 1 = (k : ℝ) := by
        dsimp [k']; exact_mod_cast Nat.sub_add_cancel hkpos
      simpa [hk1] using hlt⟩)
    dsimp [k'] at hmin; omega

private abbrev gridSubbox {m : ℕ} (a b : Fin m → ℝ) (gn : Fin m → ℕ)
    (idx : ∀ j, Fin (gn j)) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Ico (a j + (idx j : ℝ) / (gn j : ℝ) * (b j - a j))
    (a j + ((idx j : ℝ) + 1) / (gn j : ℝ) * (b j - a j))

private lemma disjoint_grid_cells {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j < b j)
    {grid_n : Fin m → ℕ} (hpos : ∀ j, 0 < grid_n j)
    {idx₁ idx₂ : ∀ j : Fin m, Fin (grid_n j)} (hne : idx₁ ≠ idx₂) :
    Disjoint (gridSubbox a b grid_n idx₁) (gridSubbox a b grid_n idx₂) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin m, idx₁ j ≠ idx₂ j := by by_contra! hall; exact hne (funext hall)
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have h1 := Set.mem_Ico.mp (hx₁ j (Set.mem_univ j))
  have h2 := Set.mem_Ico.mp (hx₂ j (Set.mem_univ j))
  have hlen : 0 < b j - a j := sub_pos.mpr (hab j)
  have hgR : (0 : ℝ) < grid_n j := Nat.cast_pos.mpr (hpos j)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
  · have : ((idx₁ j : ℝ) + 1) ≤ (idx₂ j : ℝ) := by exact_mod_cast hlt
    have : a j + ((idx₁ j : ℝ) + 1) / (grid_n j : ℝ) * (b j - a j) ≤
        a j + (idx₂ j : ℝ) / (grid_n j : ℝ) * (b j - a j) := by gcongr
    linarith
  · have : ((idx₂ j : ℝ) + 1) ≤ (idx₁ j : ℝ) := by exact_mod_cast hgt
    have : a j + ((idx₂ j : ℝ) + 1) / (grid_n j : ℝ) * (b j - a j) ≤
        a j + (idx₁ j : ℝ) / (grid_n j : ℝ) * (b j - a j) := by gcongr
    linarith

private lemma volume_pi_Icc_props {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j < b j) :
    let B := Set.pi Set.univ fun j : Fin m ↦ Set.Icc (a j) (b j)
    0 < volume B ∧ volume B < ⊤ ∧ volume.real B = ∏ j : Fin m, (b j - a j) := by
  intro B
  have hvol : volume B = ENNReal.ofReal (∏ j : Fin m, (b j - a j)) := by
    dsimp [B]; rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (sub_pos.mpr (hab j)).le]
    exact Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc
  exact ⟨hvol ▸ ENNReal.ofReal_pos.mpr (Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab j)),
    hvol ▸ ENNReal.ofReal_lt_top,
    by simp [Measure.real, hvol, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun j _ ↦ (sub_pos.mpr (hab j)).le)]⟩

private lemma tendsto_ae_boxStepFn {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {a b : Fin m → ℝ} (hab : ∀ j, a j < b j) {gn : ℕ → Fin m → ℕ} (hgn_pos : ∀ k j, 0 < gn k j)
    (hgn_tend : ∀ j, Tendsto (fun k ↦ gn k j) atTop atTop)
    {pt : ∀ k, (∀ j, Fin (gn k j)) → (Fin m → ℝ)}
    (hpt : ∀ k idx j, pt k idx j ∈ Set.Icc (a j + (idx j : ℝ) / (gn k j : ℝ) * (b j - a j))
      (a j + ((idx j : ℝ) + 1) / (gn k j : ℝ) * (b j - a j)))
    {γ : (Fin m → ℝ) → E}
    (hγ : ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))),
      ContinuousAt γ x) :
    ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))),
      Tendsto (fun k ↦ ∑ idx : (∀ j, Fin (gn k j)),
        (gridSubbox a b (gn k) idx).indicator (fun _ ↦ γ (pt k idx)) x) atTop (𝓝 (γ x)) := by
  set B : Set (Fin m → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)
  have hint_ae : ∀ᵐ x ∂(volume.restrict B), x ∈ interior B := by
    rw [ae_iff, Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    have hsub : (interior B)ᶜ ∩ B ⊆ frontier B := fun _ ⟨hnint, hxB⟩ ↦ ⟨subset_closure hxB, hnint⟩
    exact measure_mono_null hsub (isPeanoJordanMeasurable_pi_Icc a b).2
  filter_upwards [hint_ae, hγ] with x hx_int hx_cont
  have hx_Ioo : ∀ j : Fin m, x j ∈ Set.Ioo (a j) (b j) := by
    have hint_eq : interior B = Set.pi Set.univ fun j : Fin m ↦ Set.Ioo (a j) (b j) := by
      dsimp [B]; rw [interior_pi_set Set.finite_univ]; simp_rw [interior_Icc]
    rw [hint_eq] at hx_int; exact fun j ↦ hx_int j (Set.mem_univ j)
  let idxOf : ∀ k, (∀ j, Fin (gn k j)) := fun k j ↦
    (exists_fin_grid_cell (hgn_pos k j) (hx_Ioo j)).choose
  have hx_cell (k : ℕ) (j : Fin m) :
      x j ∈ Set.Ico (a j + (idxOf k j : ℝ) / (gn k j : ℝ) * (b j - a j))
        (a j + ((idxOf k j : ℝ) + 1) / (gn k j : ℝ) * (b j - a j)) :=
    (exists_fin_grid_cell (hgn_pos k j) (hx_Ioo j)).choose_spec
  have hstep_eq (k : ℕ) : (∑ idx : (∀ j, Fin (gn k j)),
      (gridSubbox a b (gn k) idx).indicator (fun _ ↦ γ (pt k idx)) x) = γ (pt k (idxOf k)) := by
    rw [Finset.sum_eq_single (idxOf k)]
    · exact Set.indicator_of_mem (Set.mem_univ_pi.mpr (hx_cell k)) _
    · intro idx _ hne
      exact Set.indicator_of_notMem (Set.disjoint_left.mp
        (disjoint_grid_cells hab (hgn_pos k) hne.symm) (Set.mem_univ_pi.mpr (hx_cell k))) _
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hstep_eq]
  refine hx_cont.tendsto.comp (tendsto_pi_nhds.mpr fun j ↦ ?_)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlen : 0 < b j - a j := sub_pos.mpr (hab j)
  have hdiv_zero : Tendsto (fun k ↦ (b j - a j) / (gn k j : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := b j - a j)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (hgn_tend j)))
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hdiv_zero ε hε
  refine ⟨K₁, fun k hk ↦ ?_⟩
  have hxc := Set.mem_Ico.mp (hx_cell k j)
  have hsc := Set.mem_Icc.mp (hpt k (idxOf k) j)
  have hgR : (0 : ℝ) < gn k j := Nat.cast_pos.mpr (hgn_pos k j)
  have hwidth : (a j + ((idxOf k j : ℝ) + 1) / (gn k j : ℝ) * (b j - a j)) -
      (a j + (idxOf k j : ℝ) / (gn k j : ℝ) * (b j - a j)) = (b j - a j) / (gn k j : ℝ) := by
    field_simp [hgR.ne']; ring
  have hdist_le : dist (pt k (idxOf k) j) (x j) ≤ (b j - a j) / (gn k j : ℝ) :=
    (Real.dist_eq _ _).trans_le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hk_lt := hK₁ k hk
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hlen hgR)] at hk_lt
  exact hdist_le.trans_lt hk_lt

/-- **Multidimensional box Riemann-sum convergence**: for any nondegenerate coordinate box
`B = ∏_j [a j, b j] ⊆ ℝ^m`, any sequence of grid refinements `grid n j → ∞`, any sample points
`sample n idx` lying in the corresponding grid subboxes, and any bounded `volume.restrict B`-a.e.
continuous function `g : (Fin m → ℝ) → ℝ`, the normalized Riemann sums of `g` converge to the
normalized Lebesgue integral `(volume.real B)⁻¹ * ∫ x in B, g x`. -/
theorem tendsto_boxRiemannSum_of_ae_continuousAt {m : ℕ}
    {a b : Fin m → ℝ} (hab : ∀ j, a j < b j)
    {grid : ℕ → Fin m → ℕ} (hgrid : ∀ j, Tendsto (fun n ↦ grid n j) atTop atTop)
    {sample : ∀ n, (∀ j, Fin (grid n j)) → (Fin m → ℝ)}
    (hsample : ∀ n idx j, sample n idx j ∈ Set.Icc
      (a j + (idx j : ℝ) / (grid n j : ℝ) * (b j - a j))
      (a j + ((idx j : ℝ) + 1) / (grid n j : ℝ) * (b j - a j)))
    {g : (Fin m → ℝ) → ℝ} {C : ℝ}
    (hg_bd : ∀ x ∈ Set.pi Set.univ (fun j ↦ Set.Icc (a j) (b j)), |g x| ≤ C)
    (hg_cont : ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))),
      ContinuousAt g x) :
    Tendsto (fun n ↦ (∏ j : Fin m, (grid n j : ℝ))⁻¹ * ∑ idx, g (sample n idx)) atTop
      (𝓝 ((volume.real (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)))⁻¹ *
        ∫ x in Set.pi Set.univ (fun j ↦ Set.Icc (a j) (b j)), g x)) := by
  set B : Set (Fin m → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)
  obtain ⟨hB_pos, hB_top, hB_real⟩ := volume_pi_Icc_props hab
  have hC_nonneg : 0 ≤ C := (abs_nonneg (g a)).trans
    (hg_bd a (Set.mem_univ_pi.mpr fun j ↦ ⟨le_rfl, (hab j).le⟩))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_all.mpr fun j ↦ (hgrid j).eventually_gt_atTop 0)
  rw [← tendsto_add_atTop_iff_nat N₀]
  let gn : ℕ → Fin m → ℕ := fun k j ↦ grid (k + N₀) j
  have hgn_pos (k : ℕ) (j : Fin m) : 0 < gn k j := hN₀ (k + N₀) (Nat.le_add_left N₀ k) j
  let cell : ∀ k, (∀ j, Fin (gn k j)) → Set (Fin m → ℝ) := fun k idx ↦ gridSubbox a b (gn k) idx
  have hcell_meas (k : ℕ) (idx : ∀ j, Fin (gn k j)) : MeasurableSet (cell k idx) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hbounds (k : ℕ) (idx : ∀ j, Fin (gn k j)) (j : Fin m) :
      a j ≤ a j + (idx j : ℝ) / (gn k j : ℝ) * (b j - a j) ∧
        a j + ((idx j : ℝ) + 1) / (gn k j : ℝ) * (b j - a j) ≤ b j := by
    have hlen : 0 < b j - a j := sub_pos.mpr (hab j)
    have hgR : (0 : ℝ) < gn k j := Nat.cast_pos.mpr (hgn_pos k j)
    have : 0 ≤ (idx j : ℝ) / (gn k j : ℝ) * (b j - a j) := by positivity
    have : ((idx j : ℝ) + 1) / (gn k j : ℝ) ≤ 1 :=
      (div_le_one hgR).mpr (by exact_mod_cast (idx j).isLt)
    exact ⟨by linarith, by nlinarith⟩
  have hcell_sub (k : ℕ) (idx : ∀ j, Fin (gn k j)) : cell k idx ⊆ B := fun x hx j _ ↦ by
    have hxj := Set.mem_Ico.mp (hx j (Set.mem_univ j))
    exact ⟨(hbounds k idx j).1.trans hxj.1, hxj.2.le.trans (hbounds k idx j).2⟩
  have hsample_mem (k : ℕ) (idx : ∀ j, Fin (gn k j)) : sample (k + N₀) idx ∈ B :=
    Set.mem_univ_pi.mpr fun j ↦ by
      have hs := Set.mem_Icc.mp (hsample (k + N₀) idx j)
      exact ⟨(hbounds k idx j).1.trans hs.1, hs.2.trans (hbounds k idx j).2⟩
  let stepFn : ℕ → (Fin m → ℝ) → ℝ := fun k x ↦
    ∑ idx : (∀ j, Fin (gn k j)), (cell k idx).indicator (fun _ ↦ g (sample (k + N₀) idx)) x
  have hstep_meas (k : ℕ) : AEStronglyMeasurable (stepFn k) (volume.restrict B) :=
    Finset.univ.aestronglyMeasurable_fun_sum fun idx _ ↦
      aestronglyMeasurable_const.indicator (hcell_meas k idx)
  have hstep_bd (k : ℕ) (x : Fin m → ℝ) : ‖stepFn k x‖ ≤ C := by
    rw [Real.norm_eq_abs]
    by_cases hex : ∃ idx : (∀ j, Fin (gn k j)), x ∈ cell k idx
    · obtain ⟨idx₀, hidx₀⟩ := hex
      have heq : stepFn k x = g (sample (k + N₀) idx₀) := by
        dsimp [stepFn]; rw [Finset.sum_eq_single idx₀]
        · exact Set.indicator_of_mem hidx₀ _
        · intro idx _ hne
          exact Set.indicator_of_notMem
            (Set.disjoint_left.mp (disjoint_grid_cells hab (hgn_pos k) hne.symm) hidx₀) _
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]; exact hg_bd _ (hsample_mem k idx₀)
    · push Not at hex
      rw [show stepFn k x = 0 from Finset.sum_eq_zero fun idx _ ↦
        Set.indicator_of_notMem (hex idx) _, abs_zero]
      exact hC_nonneg
  have hfin : Fact (volume B < ⊤) := ⟨hB_top⟩
  have hint_tend : Tendsto (fun k ↦ ∫ x in B, stepFn k x) atTop (𝓝 (∫ x in B, g x)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C) hstep_meas (integrable_const C)
      (fun k ↦ ae_of_all _ (hstep_bd k))
      (tendsto_ae_boxStepFn hab hgn_pos
        (fun j ↦ (hgrid j).comp (tendsto_add_atTop_nat N₀))
        (fun k idx j ↦ hsample (k + N₀) idx j) hg_cont)
  have hsum_eq (k : ℕ) :
      (volume.real B)⁻¹ * ∫ x in B, stepFn k x =
        (∏ j : Fin m, (gn k j : ℝ))⁻¹ * ∑ idx : (∀ j, Fin (gn k j)), g (sample (k + N₀) idx) := by
    rw [show (∫ x in B, stepFn k x) = ∑ idx : (∀ j, Fin (gn k j)),
        ∫ x in B, (cell k idx).indicator (fun _ ↦ g (sample (k + N₀) idx)) x from
      integral_finsetSum Finset.univ fun idx _ ↦
        (integrable_const _).indicator (hcell_meas k idx)]
    have hcell_int (idx : ∀ j, Fin (gn k j)) :
        (∫ x in B, (cell k idx).indicator (fun _ ↦ g (sample (k + N₀) idx)) x) =
          volume.real B * (∏ j : Fin m, (gn k j : ℝ))⁻¹ * g (sample (k + N₀) idx) := by
      rw [setIntegral_indicator (hcell_meas k idx), Set.inter_eq_right.mpr (hcell_sub k idx),
        setIntegral_const, smul_eq_mul]; congr 1
      have hvol_cell : volume (cell k idx) =
          ENNReal.ofReal (∏ j : Fin m, ((b j - a j) / (gn k j : ℝ))) := by
        dsimp [cell]
        rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg fun j _ ↦
          div_nonneg (sub_pos.mpr (hab j)).le (Nat.cast_nonneg _)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Real.volume_Ico]; congr 1
        have hgR : (gn k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hgn_pos k j).ne'
        field_simp [hgR]; ring
      rw [Measure.real, hvol_cell, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦
        div_nonneg (sub_pos.mpr (hab j)).le (Nat.cast_nonneg _)),
        Finset.prod_div_distrib, ← hB_real, div_eq_mul_inv]
    simp_rw [hcell_int, ← Finset.mul_sum]
    have hB_ne : volume.real B ≠ 0 := (ENNReal.toReal_pos hB_pos.ne' hB_top.ne).ne'
    field_simp [hB_ne]
  simpa only [hsum_eq] using (tendsto_const_nhds (x := (volume.real B)⁻¹)).mul hint_tend

end MeasureTheory

namespace Matrix

/-- Singular-value test average of a diagonal matrix equals the average of `F ‖d i‖`. -/
@[simp]
theorem svMean_diagonal {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (F : ℝ → ℝ) (d : ι → 𝕜) :
    svMean F (diagonal d) = (∑ i : ι, F ‖d i‖) / (Fintype.card ι : ℝ) := by
  rw [svMean_def]; congr 1
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let π : Fin (Fintype.card ι) ≃ ι :=
    (Tuple.sort fun k : Fin (Fintype.card ι) ↦ -‖d (e₀ k)‖).trans e₀
  have hanti : Antitone fun k : Fin (Fintype.card ι) ↦ ‖d (π k)‖ := fun _ _ hij ↦
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun k : Fin (Fintype.card ι) ↦ -‖d (e₀ k)‖) hij)
  have hsv (k : Fin (Fintype.card ι)) :
      ((diagonal d).toEuclideanLin).singularValues k = ‖d (π k)‖ := by
    simpa only [toEuclideanLin_eq_toLin_orthonormal] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun ι 𝕜) d π hanti k
  simp_rw [hsv]; exact Fintype.sum_equiv π _ _ fun _ ↦ rfl

/-- Eigenvalue test average of a diagonal matrix equals `(card ι)⁻¹ ∑ i, F (d i)`. -/
@[simp]
theorem eigMean_diagonal {𝕜 ι : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] [Fintype ι] [DecidableEq ι]
    (F : ℂ → ℝ) (d : ι → 𝕜) :
    eigMean F (diagonal d) = (∑ i : ι, F (algebraMap 𝕜 ℂ (d i))) / (Fintype.card ι : ℝ) := by
  rw [eigMean_def, eigenvalueMultiset_diagonal, Multiset.map_map, Function.comp_def,
    Finset.sum_eq_multiset_sum]

private lemma aestronglyMeasurable_of_ae_continuousAt_box {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {a b : Fin m → ℝ} (hab : ∀ j, a j < b j) {γ : (Fin m → ℝ) → E}
    (hγ : ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))),
      ContinuousAt γ x) :
    AEStronglyMeasurable γ (volume.restrict (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))) := by
  let pt : ∀ n : ℕ, (∀ _j : Fin m, Fin (n + 1)) → (Fin m → ℝ) := fun n idx j ↦
    a j + (idx j : ℝ) / ((n + 1 : ℕ) : ℝ) * (b j - a j)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ Finset.univ.aestronglyMeasurable_fun_sum fun idx _ ↦
      aestronglyMeasurable_const.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico))
    (tendsto_ae_boxStepFn hab (fun n _ ↦ Nat.succ_pos n) (fun _ ↦ tendsto_add_atTop_nat 1)
      (pt := pt) (fun n idx j ↦ ⟨le_rfl, ?_⟩) hγ)
  have hlen : 0 < b j - a j := sub_pos.mpr (hab j)
  have hle : (idx j : ℝ) ≤ (idx j : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  dsimp [pt]; gcongr

private lemma tendsto_diagonal_sampling_mean {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j < b j)
    {grid : ℕ → Fin m → ℕ} (hgrid : ∀ j, Tendsto (fun n ↦ grid n j) atTop atTop)
    {sample : ∀ n, (∀ j, Fin (grid n j)) → (Fin m → ℝ)}
    (hsample : ∀ n idx j, sample n idx j ∈ Set.Icc
      (a j + (idx j : ℝ) / (grid n j : ℝ) * (b j - a j))
      (a j + ((idx j : ℝ) + 1) / (grid n j : ℝ) * (b j - a j)))
    {d : ℕ → ℕ} (e : ∀ n, Fin (d n) ≃ (∀ j, Fin (grid n j))) {g : (Fin m → ℝ) → ℝ} {C : ℝ}
    (hg_bd : ∀ x ∈ Set.pi Set.univ (fun j ↦ Set.Icc (a j) (b j)), |g x| ≤ C)
    (hg_cont : ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))),
      ContinuousAt g x) :
    Tendsto (fun n ↦ (∑ i : Fin (d n), g (sample n (e n i))) / (d n : ℝ)) atTop
      (𝓝 ((volume.real (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)))⁻¹ *
        ∫ x in Set.pi Set.univ (fun j ↦ Set.Icc (a j) (b j)), g x)) := by
  refine (tendsto_boxRiemannSum_of_ae_continuousAt hab hgrid hsample hg_bd hg_cont).congr fun n ↦ ?_
  have hc : d n = ∏ j : Fin m, grid n j := by
    simpa [Fintype.card_fin, Fintype.card_pi] using Fintype.card_congr (e n)
  rw [show (d n : ℝ) = ∏ j, (grid n j : ℝ) by exact_mod_cast hc, div_eq_inv_mul]; congr 1
  exact (Fintype.sum_equiv (e n) _ _ fun _ ↦ rfl).symm

/-- **Singular-value distribution of multidimensional diagonal sampling matrices** for any
(possibly unbounded) `volume.restrict B`-a.e. continuous symbol `γ : (Fin m → ℝ) → 𝕜`. -/
theorem hasSingularValueDistrib_diagonal_sampling {𝕜 : Type*} [RCLike 𝕜]
    [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j < b j)
    {grid : ℕ → Fin m → ℕ} (hgrid : ∀ j, Tendsto (fun n ↦ grid n j) atTop atTop)
    {sample : ∀ n, (∀ j, Fin (grid n j)) → (Fin m → ℝ)}
    (hsample : ∀ n idx j, sample n idx j ∈ Set.Icc
      (a j + (idx j : ℝ) / (grid n j : ℝ) * (b j - a j))
      (a j + ((idx j : ℝ) + 1) / (grid n j : ℝ) * (b j - a j)))
    {d : ℕ → ℕ} (e : ∀ n, Fin (d n) ≃ (∀ j, Fin (grid n j))) {γ : (Fin m → ℝ) → 𝕜}
    (hγ : ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))),
      ContinuousAt γ x) :
    HasSingularValueDistrib volume (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)) d
      (fun n ↦ diagonal (fun i : Fin (d n) ↦ γ (sample n (e n i))))
      (fun x ↦ algebraMap 𝕜 ℂ (γ x)) := by
  obtain ⟨hB_pos, hB_top, _⟩ := volume_pi_Icc_props hab
  have hcont_c := hγ.mono fun _ hx ↦ continuous_algebraMap_complex.continuousAt.comp hx
  rw [hasSingularValueDistrib_def]
  refine ⟨hB_pos, hB_top, aestronglyMeasurable_of_ae_continuousAt_box hab hcont_c, fun F ↦ ?_⟩
  refine (tendsto_diagonal_sampling_mean hab hgrid hsample e
    (C := ‖F.toBoundedContinuousFunction‖)
    (fun _ _ ↦ by simpa [Real.norm_eq_abs] using F.toBoundedContinuousFunction.norm_coe_le_norm _)
    (hcont_c.mono fun _ hx ↦ (F.continuous.comp continuous_norm).continuousAt.comp hx)).congr
    fun n ↦ ?_
  simp [svMean_diagonal, norm_algebraMap_complex]

/-- **Eigenvalue distribution of multidimensional diagonal sampling matrices** for any (possibly
unbounded) `volume.restrict B`-a.e. continuous symbol `γ : (Fin m → ℝ) → 𝕜`. -/
theorem hasEigenvalueDistrib_diagonal_sampling {𝕜 : Type*} [RCLike 𝕜]
    [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j < b j)
    {grid : ℕ → Fin m → ℕ} (hgrid : ∀ j, Tendsto (fun n ↦ grid n j) atTop atTop)
    {sample : ∀ n, (∀ j, Fin (grid n j)) → (Fin m → ℝ)}
    (hsample : ∀ n idx j, sample n idx j ∈ Set.Icc
      (a j + (idx j : ℝ) / (grid n j : ℝ) * (b j - a j))
      (a j + ((idx j : ℝ) + 1) / (grid n j : ℝ) * (b j - a j)))
    {d : ℕ → ℕ} (e : ∀ n, Fin (d n) ≃ (∀ j, Fin (grid n j))) {γ : (Fin m → ℝ) → 𝕜}
    (hγ : ∀ᵐ x ∂(volume.restrict (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))),
      ContinuousAt γ x) :
    HasEigenvalueDistrib volume (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)) d
      (fun n ↦ diagonal (fun i : Fin (d n) ↦ γ (sample n (e n i))))
      (fun x ↦ algebraMap 𝕜 ℂ (γ x)) := by
  obtain ⟨hB_pos, hB_top, _⟩ := volume_pi_Icc_props hab
  have hcont_c := hγ.mono fun _ hx ↦ continuous_algebraMap_complex.continuousAt.comp hx
  rw [hasEigenvalueDistrib_def]
  refine ⟨hB_pos, hB_top, aestronglyMeasurable_of_ae_continuousAt_box hab hcont_c, fun F ↦ ?_⟩
  refine (tendsto_diagonal_sampling_mean hab hgrid hsample e
    (C := ‖F.toBoundedContinuousFunction‖)
    (fun _ _ ↦ by simpa [Real.norm_eq_abs] using F.toBoundedContinuousFunction.norm_coe_le_norm _)
    (hcont_c.mono fun _ hx ↦ F.continuous.continuousAt.comp hx)).congr fun n ↦ ?_
  simp [eigMean_diagonal]

end Matrix
