/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.Statistics.HighDimensional.WeightedLasso

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import PaperLib.Statistics.HighDimensional.SparsePacking
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Gaussian Sparse Restricted Isometry, Cross-Inner-Product Tail, and Mixed Sparse REC

Non-asymptotic restricted isometry, cross-inner-product concentration, and mixed sparse extended
restricted eigenvalue guarantees for standard Gaussian sensing matrices
$G \sim \mathrm{stdGaussianMatrixMeasure}\;n\;p$ scaled by $1 / \sqrt{n}$:

1. **Mixed sparse extended restricted eigenvalue condition
   (`Matrix.HasMixedSparseRestrictedEigenvalue`)**:
   global lower bound
   $\kappa (\|u\|_2 + \|v\|_2) - \kappa_1 \|u\|_1 - \kappa_2 \|v\|_1 \le \|A u + v\|_2$
   simultaneously governing sparse signals $u \in \mathbb{R}^J$ and sparse corruptions
   $v \in \mathbb{R}^m$, together with the deterministic RIP-plus-cross-inner-product bridge
   (`Matrix.IsRestrictedIsometry.hasMixedSparseRestrictedEigenvalue_of_crossInner_le`) via
   decreasing coordinate block partitions and constructive `Fin 2 × Fin 2` witnesses.
2. **Gaussian sparse Restricted Isometry Property and additive REC**:
   chi-squared concentration on unit vectors combined with bilinear $(1/4)$-nets on $s$-sparse
   spheres yields `ProbabilityTheory.stdGaussianMatrixMeasure_isRestrictedIsometry_tail`
   ($C_\delta = 2304 / \delta^2$, $c_\delta = \delta^2 / 256$) and
   `ProbabilityTheory.stdGaussianMatrixMeasure_hasAdditiveRestrictedEigenvalue_tail`
   ($C = 4096$, $c = 9 / 4096$).
3. **Sparse cross-inner-product concentration**:
   bilinear $(1/4)$-net discretization (`ContinuousLinearMap.opNorm_le_of_isCover_sphere`) and
   Gaussian linear-form Chernoff concentration yield
   `ProbabilityTheory.stdGaussianMatrixMeasure_sparse_crossInner_tail` with $C = 1280$, $c = 1/256$.
4. **High-probability mixed sparse extended REC**:
   combining sparse RIP and sparse cross-inner-product concentration gives
   `ProbabilityTheory.stdGaussianMatrixMeasure_hasMixedSparseRE_tail` and
   `ProbabilityTheory.stdGaussianMatrixMeasure_hasMixedSparseRE_prob_ge` with $C = 4096$,
   $c = 9 / 4096$.

## Main declarations

* `Matrix.HasMixedSparseRestrictedEigenvalue`,
  `Matrix.hasMixedSparseRestrictedEigenvalue_def`,
  `Matrix.hasMixedSparseRestrictedEigenvalue_iff`,
  `Matrix.HasMixedSparseRestrictedEigenvalue.mono`,
  `Matrix.HasMixedSparseRestrictedEigenvalue.hasAdditiveRestrictedEigenvalue`,
  `Matrix.IsRestrictedIsometry.hasMixedSparseRestrictedEigenvalue_of_crossInner_le`,
  `Matrix.exists_hasMixedSparseRestrictedEigenvalue_and_not_fin2`.
* `ProbabilityTheory.stdGaussianMatrixMeasure_isRestrictedIsometry_tail`,
  `ProbabilityTheory.stdGaussianMatrixMeasure_hasAdditiveRestrictedEigenvalue_tail`,
  `ProbabilityTheory.stdGaussianMatrixMeasure_sparse_crossInner_tail`,
  `ProbabilityTheory.stdGaussianMatrixMeasure_hasMixedSparseRE_tail`,
  `ProbabilityTheory.stdGaussianMatrixMeasure_hasMixedSparseRE_prob_ge`.
-/

public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Mixed Sparse Extended Restricted Eigenvalue Condition and Deterministic RIP Bridge -/

section MixedSparseREDefs

variable {m J : Type*} [Fintype m] [Fintype J]

/-- Mixed sparse extended restricted eigenvalue condition for `A : Matrix m J ℝ`:
$\kappa (\|u\|_2 + \|v\|_2) - \kappa_1 \|u\|_1 - \kappa_2 \|v\|_1 \le \|A u + v\|_2$
for every $(u, v) \in \mathbb{R}^J \times \mathbb{R}^m$. -/
@[expose] def HasMixedSparseRestrictedEigenvalue (A : Matrix m J ℝ) (κ₁ κ₂ κ : ℝ) : Prop :=
  ∀ (u : J → ℝ) (v : m → ℝ),
    κ * (vecL2Norm u + vecL2Norm v) - κ₁ * vecL1Norm u - κ₂ * vecL1Norm v ≤
      vecL2Norm (A *ᵥ u + v)

/-- Definitional unfolding of `Matrix.HasMixedSparseRestrictedEigenvalue`. -/
lemma hasMixedSparseRestrictedEigenvalue_def (A : Matrix m J ℝ) (κ₁ κ₂ κ : ℝ) :
    A.HasMixedSparseRestrictedEigenvalue κ₁ κ₂ κ =
      (∀ (u : J → ℝ) (v : m → ℝ),
        κ * (vecL2Norm u + vecL2Norm v) - κ₁ * vecL1Norm u - κ₂ * vecL1Norm v ≤
          vecL2Norm (A *ᵥ u + v)) := rfl

/-- Characterization of `Matrix.HasMixedSparseRestrictedEigenvalue`. -/
@[simp, grind =]
lemma hasMixedSparseRestrictedEigenvalue_iff {A : Matrix m J ℝ} {κ₁ κ₂ κ : ℝ} :
    A.HasMixedSparseRestrictedEigenvalue κ₁ κ₂ κ ↔
      ∀ (u : J → ℝ) (v : m → ℝ),
        κ * (vecL2Norm u + vecL2Norm v) - κ₁ * vecL1Norm u - κ₂ * vecL1Norm v ≤
          vecL2Norm (A *ᵥ u + v) := Iff.rfl

/-- Monotonicity of `Matrix.HasMixedSparseRestrictedEigenvalue`: increasing $\kappa_1, \kappa_2$
or decreasing $\kappa$ preserves the condition. -/
theorem HasMixedSparseRestrictedEigenvalue.mono {A : Matrix m J ℝ}
    {κ₁ κ₁' κ₂ κ₂' κ κ' : ℝ} (hκ₁ : κ₁ ≤ κ₁') (hκ₂ : κ₂ ≤ κ₂') (hκ : κ' ≤ κ)
    (hA : A.HasMixedSparseRestrictedEigenvalue κ₁ κ₂ κ) :
    A.HasMixedSparseRestrictedEigenvalue κ₁' κ₂' κ' := fun u v ↦ by
  have h1 : κ' * (vecL2Norm u + vecL2Norm v) ≤ κ * (vecL2Norm u + vecL2Norm v) :=
    mul_le_mul_of_nonneg_right hκ (add_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg v))
  have h2 : κ₁ * vecL1Norm u ≤ κ₁' * vecL1Norm u :=
    mul_le_mul_of_nonneg_right hκ₁ (vecL1Norm_nonneg u)
  have h3 : κ₂ * vecL1Norm v ≤ κ₂' * vecL1Norm v :=
    mul_le_mul_of_nonneg_right hκ₂ (vecL1Norm_nonneg v)
  linarith [hA u v]

/-- Setting $v = 0$ specializes `Matrix.HasMixedSparseRestrictedEigenvalue` to
`Matrix.HasAdditiveRestrictedEigenvalue`. -/
theorem HasMixedSparseRestrictedEigenvalue.hasAdditiveRestrictedEigenvalue
    {A : Matrix m J ℝ} {κ₁ κ₂ κ : ℝ}
    (hA : A.HasMixedSparseRestrictedEigenvalue κ₁ κ₂ κ) :
    A.HasAdditiveRestrictedEigenvalue κ₁ κ := fun u ↦ by
  simpa only [vecL2Norm_zero, add_zero, vecL1Norm_zero, mul_zero, sub_zero] using hA u 0

end MixedSparseREDefs

section MixedSparseREBridge

private lemma vecRestrict_block_sum_eq {α : Type*} [DecidableEq α] (x : α → ℝ)
    (L : List (Finset α)) (hpair : L.Pairwise Disjoint) (hcov : ∀ j : α, ∃ B ∈ L, j ∈ B) :
    (L.map fun B ↦ vecRestrict B x).sum = x := by
  have helper : ∀ (M : List (Finset α)), M.Pairwise Disjoint → ∀ j : α,
      (M.map fun B ↦ vecRestrict B x).sum j = if ∃ B ∈ M, j ∈ B then x j else 0 := by
    intro M hM j
    induction M with
    | nil => simp
    | cons B rest ih =>
        rw [List.pairwise_cons] at hM
        rw [List.map_cons, List.sum_cons, Pi.add_apply, vecRestrict_apply, ih hM.2]
        by_cases hjB : j ∈ B
        · have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
            Finset.disjoint_left.mp (hM.1 B' hB') hjB hjB'
          simp [hjB, hnot]
        · simp [hjB]
  ext j; simp [helper L hpair j, hcov j]

private lemma vecL2Norm_block_list_le {α : Type*} [Fintype α] (L : List (α → ℝ)) :
    vecL2Norm L.sum ≤ (L.map vecL2Norm).sum := by
  induction L with
  | nil => simp
  | cons u us ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact (vecL2Norm_add_le u us.sum).trans (add_le_add le_rfl ih)

private lemma mulVec_block_list {m J : Type*} [Fintype J]
    (A : Matrix m J ℝ) (L : List (J → ℝ)) : A *ᵥ L.sum = (L.map (A *ᵥ ·)).sum := by
  induction L with
  | nil => simp
  | cons u us ih => rw [List.sum_cons, mulVec_add, ih, List.map_cons, List.sum_cons]

private lemma exists_top_finset_subset {α : Type*} [DecidableEq α] (s : ℕ) (x : α → ℝ)
    (R : Finset α) :
    ∃ B : Finset α, B ⊆ R ∧ B.card = min s R.card ∧ ∀ i ∈ B, ∀ j ∈ R \ B, |x j| ≤ |x i| := by
  obtain ⟨S, hS⟩ := exists_isTopMagnitudeSupport s (fun i : R ↦ x i.1)
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  refine ⟨S.map (Function.Embedding.subtype _), fun u hu ↦ ?_, ?_, fun i hi j hj ↦ ?_⟩
  · rcases Finset.mem_map.mp hu with ⟨a, _, rfl⟩; exact a.2
  · rw [Finset.card_map, hScard, Fintype.card_coe]
  · rcases Finset.mem_map.mp hi with ⟨a, haS, rfl⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjR, hjB⟩
    exact hSmax a haS ⟨j, hjR⟩ fun hm ↦ hjB (Finset.mem_map.mpr ⟨⟨j, hjR⟩, hm, rfl⟩)

private lemma exists_decreasing_block_decomp {α : Type*} [Fintype α]
    {s : ℕ} (hs : 0 < s) (x : α → ℝ) :
    ∃ (x₀ : α → ℝ) (tail : List (α → ℝ)),
      IsSparseVec s x₀ ∧ (∀ w ∈ tail, IsSparseVec s w) ∧ x = x₀ + tail.sum ∧
      vecL2Norm x ≤ vecL2Norm x₀ + (tail.map vecL2Norm).sum ∧
      (tail.map vecL2Norm).sum ≤ vecL1Norm x / Real.sqrt s := by
  classical
  have hpart : ∀ (R : Finset α),
      ∃ L : List (Finset α),
        (∀ B ∈ L, B ⊆ R ∧ B.card ≤ s) ∧ L.Pairwise Disjoint ∧ (∀ j ∈ R, ∃ B ∈ L, j ∈ B) ∧
        (L.tail.map fun B ↦ vecL2Norm (vecRestrict B x)).sum ≤
          vecL1NormOn R x / Real.sqrt s := by
    intro R
    induction hcard : R.card using Nat.strong_induction_on generalizing R with
    | ind k ih =>
        by_cases hR : R = ∅
        · exact ⟨[], by simp [hR], List.Pairwise.nil, by simp [hR], by simp [hR]⟩
        by_cases hle : R.card ≤ s
        · refine ⟨[R], fun B hB ↦ ?_, List.pairwise_singleton _ _,
            fun j hj ↦ ⟨R, by simp, hj⟩, div_nonneg (vecL1NormOn_nonneg R x) (Real.sqrt_nonneg _)⟩
          rw [List.mem_singleton.mp hB]; exact ⟨Finset.Subset.rfl, hle⟩
        have hlt : s < R.card := Nat.lt_of_not_ge hle
        obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_max⟩ := exists_top_finset_subset s x R
        have hB₁_eq : B₁.card = s := by rw [hB₁_card, min_eq_left hlt.le]
        set R' : Finset α := R \ B₁
        have hR'_card : R'.card < k := by
          rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega
        have hR'_ne : R'.Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega)
        obtain ⟨L', hL'_sub, hL'_disj, hL'_cov, hL'_sum⟩ := ih R'.card hR'_card R' rfl
        cases L' with
        | nil =>
            obtain ⟨j₀, hj₀⟩ := hR'_ne
            rcases hL'_cov j₀ hj₀ with ⟨_, hmem, _⟩; exact (List.not_mem_nil hmem).elim
        | cons B₂ rest =>
            have hB₂_sub : B₂ ⊆ R' := (hL'_sub B₂ (List.mem_cons_self ..)).1
            have hB₂_card : B₂.card ≤ s := (hL'_sub B₂ (List.mem_cons_self ..)).2
            have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
            have hB₂_le : vecL2Norm (vecRestrict B₂ x) ≤ vecL1NormOn B₁ x / Real.sqrt s := by
              have hpt : ∀ j ∈ B₂, |x j| ≤ vecL1NormOn B₁ x / s := fun j hj ↦ by
                rw [le_div_iff₀ hs_pos]
                have hsum := Finset.card_nsmul_le_sum B₁ (fun i ↦ |x i|) |x j| fun i hi ↦
                  hB₁_max i hi j (hB₂_sub hj)
                simp only [nsmul_eq_mul, hB₁_eq] at hsum; rw [vecL1NormOn_def]; linarith
              have hsq : vecL2NormSq (vecRestrict B₂ x) ≤
                  (vecL1NormOn B₁ x / Real.sqrt s) ^ 2 := by
                rw [vecL2NormSq_vecRestrict, div_pow, Real.sq_sqrt hs_pos.le]
                calc ∑ j ∈ B₂, x j ^ 2
                  _ ≤ ∑ _j ∈ B₂, (vecL1NormOn B₁ x / s) ^ 2 :=
                      Finset.sum_le_sum fun j hj ↦ by
                        rw [← sq_abs (x j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
                  _ = B₂.card * (vecL1NormOn B₁ x / s) ^ 2 := by simp
                  _ ≤ s * (vecL1NormOn B₁ x / s) ^ 2 :=
                      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB₂_card) (sq_nonneg _)
                  _ = (vecL1NormOn B₁ x) ^ 2 / s := by field_simp [hs_pos.ne']
              rw [vecL2Norm_def]
              exact (Real.sqrt_le_sqrt hsq).trans_eq
                (Real.sqrt_sq (div_nonneg (vecL1NormOn_nonneg B₁ x) (Real.sqrt_nonneg _)))
            refine ⟨B₁ :: B₂ :: rest, ?_, ?_, ?_, ?_⟩
            · intro B hB; rcases List.mem_cons.mp hB with rfl | hB'
              · exact ⟨hB₁_sub, hB₁_eq.le⟩
              · exact ⟨(hL'_sub B hB').1.trans Finset.sdiff_subset, (hL'_sub B hB').2⟩
            · exact List.pairwise_cons.mpr ⟨fun B hB ↦ Finset.disjoint_left.mpr fun j hjB₁ hjB ↦
                (Finset.mem_sdiff.mp ((hL'_sub B hB).1 hjB)).2 hjB₁, hL'_disj⟩
            · intro j hj; by_cases hjB₁ : j ∈ B₁
              · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
              · obtain ⟨B, hB, hjB⟩ := hL'_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
                exact ⟨B, List.mem_cons_of_mem _ hB, hjB⟩
            · have hsplit : vecL1NormOn B₁ x + vecL1NormOn R' x = vecL1NormOn R x := by
                rw [vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def,
                  ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
              rw [List.tail_cons, List.map_cons, List.sum_cons]
              rw [List.tail_cons] at hL'_sum
              exact (add_le_add hB₂_le hL'_sum).trans_eq (by rw [← add_div, hsplit])
  obtain ⟨L, hL_sub, hL_disj, hL_cov, hL_sum⟩ := hpart (Finset.univ : Finset α)
  cases L with
  | nil =>
      have hEmp : IsEmpty α := ⟨fun j ↦ by
        rcases hL_cov j (Finset.mem_univ j) with ⟨_, hmem, _⟩; exact List.not_mem_nil hmem⟩
      have hx0 : x = 0 := funext fun j ↦ hEmp.elim j
      subst hx0; exact ⟨0, [], isSparseVec_zero s, by simp, by simp, by simp, by simp⟩
  | cons B₀ rest =>
      let x₀ : α → ℝ := vecRestrict B₀ x
      let tail : List (α → ℝ) := rest.map fun B ↦ vecRestrict B x
      have hx_eq : x = x₀ + tail.sum := by
        have hfull := vecRestrict_block_sum_eq x (B₀ :: rest) hL_disj
          (fun j ↦ hL_cov j (Finset.mem_univ j))
        simpa only [x₀, tail, List.map_cons, List.sum_cons] using hfull.symm
      refine ⟨x₀, tail, (isSparseVec_vecRestrict B₀ x).mono (hL_sub B₀ (List.mem_cons_self ..)).2,
        ?_, hx_eq, ?_, ?_⟩
      · intro w hw; rcases List.mem_map.mp hw with ⟨B, hB, rfl⟩
        exact (isSparseVec_vecRestrict B x).mono (hL_sub B (List.mem_cons_of_mem _ hB)).2
      · calc vecL2Norm x = vecL2Norm (x₀ + tail.sum) := by rw [← hx_eq]
          _ ≤ vecL2Norm x₀ + vecL2Norm tail.sum := vecL2Norm_add_le _ _
          _ ≤ vecL2Norm x₀ + (tail.map vecL2Norm).sum :=
              add_le_add le_rfl (vecL2Norm_block_list_le tail)
      · simpa only [tail, List.tail_cons, List.map_map, Function.comp_def, vecL1NormOn_univ] using
          hL_sum

private lemma head_mixed_norm_lower_bound {m J : Type*} [Fintype m] [Fintype J]
    {A : Matrix m J ℝ} {s h : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry s δ) (hδ : δ ≤ 3 / 4)
    (hcross : ∀ (u₀ : J → ℝ) (v₀ : m → ℝ), IsSparseVec s u₀ → IsSparseVec h v₀ →
      |dotProduct (A *ᵥ u₀) v₀| ≤ (1 / 4) * vecL2Norm u₀ * vecL2Norm v₀)
    {u₀ : J → ℝ} {v₀ : m → ℝ} (hu₀ : IsSparseVec s u₀) (hv₀ : IsSparseVec h v₀) :
    (1 / 4 : ℝ) * (vecL2Norm u₀ + vecL2Norm v₀) ≤ vecL2Norm (A *ᵥ u₀ + v₀) := by
  have hu0_nn : 0 ≤ vecL2Norm u₀ := vecL2Norm_nonneg u₀
  have hv0_nn : 0 ≤ vecL2Norm v₀ := vecL2Norm_nonneg v₀
  have hAu₀_sq : (1 / 4 : ℝ) * vecL2NormSq u₀ ≤ vecL2NormSq (A *ᵥ u₀) := by
    have hlow := hA.lower_bound hu₀
    have hu_nn := vecL2NormSq_nonneg u₀
    nlinarith
  have habs := hcross u₀ v₀ hu₀ hv₀
  have hdot_low : -(1 / 4 : ℝ) * vecL2Norm u₀ * vecL2Norm v₀ ≤ dotProduct (A *ᵥ u₀) v₀ := by
    linarith [(abs_le.mp habs).1]
  have hsq_expand := vecL2NormSq_add (A *ᵥ u₀) v₀
  have hu_sq : (vecL2Norm u₀) ^ 2 = vecL2NormSq u₀ := sq_vecL2Norm u₀
  have hv_sq : (vecL2Norm v₀) ^ 2 = vecL2NormSq v₀ := sq_vecL2Norm v₀
  have hquad1 : 0 ≤ (vecL2Norm u₀ - (5 / 3 : ℝ) * vecL2Norm v₀) ^ 2 := sq_nonneg _
  have hv_sq_nn : 0 ≤ (vecL2Norm v₀) ^ 2 := sq_nonneg _
  have hid : ((1 / 4 : ℝ) * (vecL2Norm u₀ + vecL2Norm v₀)) ^ 2 +
      (3 / 16 : ℝ) * (vecL2Norm u₀ - (5 / 3 : ℝ) * vecL2Norm v₀) ^ 2 +
      (5 / 12 : ℝ) * (vecL2Norm v₀) ^ 2 =
      (1 / 4 : ℝ) * (vecL2Norm u₀) ^ 2 - (1 / 2 : ℝ) * vecL2Norm u₀ * vecL2Norm v₀ +
        (vecL2Norm v₀) ^ 2 := by ring
  have hsq_low : ((1 / 4 : ℝ) * (vecL2Norm u₀ + vecL2Norm v₀)) ^ 2 ≤
      vecL2NormSq (A *ᵥ u₀ + v₀) := by
    linarith
  rw [vecL2Norm_def (A *ᵥ u₀ + v₀),
    Real.le_sqrt (mul_nonneg (by norm_num) (add_nonneg hu0_nn hv0_nn)) (vecL2NormSq_nonneg _)]
  exact hsq_low

/-- **Deterministic RIP and sparse cross-inner-product bridge to mixed sparse extended REC**:
if $A \in \mathbb{R}^{m \times J}$ satisfies `IsRestrictedIsometry s δ` with $s \ge 1$ and
$\delta \le 3/4$, and every $(s, h)$-sparse pair $(u_0, v_0)$ ($h \ge 1$) satisfies
$|\langle A u_0, v_0 \rangle| \le \frac{1}{4} \|u_0\|_2 \|v_0\|_2$, then for all
$(u, v) \in \mathbb{R}^J \times \mathbb{R}^m$,
$$\|A u + v\|_2 \ge \frac{1}{4}(\|u\|_2 + \|v\|_2) - \frac{9}{4}\frac{\|u\|_1}{\sqrt{s}} -
\frac{9}{4}\frac{\|v\|_1}{\sqrt{h}}.$$ -/
theorem IsRestrictedIsometry.hasMixedSparseRestrictedEigenvalue_of_crossInner_le
    {m J : Type*} [Fintype m] [Fintype J] {A : Matrix m J ℝ} {s h : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry s δ) (hs : 0 < s) (hh : 0 < h) (hδ : δ ≤ 3 / 4)
    (hcross : ∀ (u₀ : J → ℝ) (v₀ : m → ℝ), IsSparseVec s u₀ → IsSparseVec h v₀ →
      |dotProduct (A *ᵥ u₀) v₀| ≤ (1 / 4) * vecL2Norm u₀ * vecL2Norm v₀) :
    A.HasMixedSparseRestrictedEigenvalue
      ((9 / 4) / Real.sqrt s) ((9 / 4) / Real.sqrt h) (1 / 4) := by
  intro u v
  obtain ⟨u₀, utail, hu₀_sp, hutail_sp, hu_eq, hu_norm, hu_tail_sum⟩ :=
    exists_decreasing_block_decomp hs u
  obtain ⟨v₀, vtail, hv₀_sp, _, hv_eq, hv_norm, hv_tail_sum⟩ :=
    exists_decreasing_block_decomp hh v
  have hhead := head_mixed_norm_lower_bound hA hδ hcross hu₀_sp hv₀_sp
  have hAutail_upp : vecL2Norm (A *ᵥ utail.sum) ≤ 2 * (utail.map vecL2Norm).sum := by
    rw [mulVec_block_list]
    refine (vecL2Norm_block_list_le (utail.map (A *ᵥ ·))).trans ?_
    rw [List.map_map]
    have hsqrt_le : Real.sqrt (1 + δ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hlist : ∀ (rs : List (J → ℝ)), (∀ w ∈ rs, IsSparseVec s w) →
        (rs.map (fun w ↦ vecL2Norm (A *ᵥ w))).sum ≤ 2 * (rs.map vecL2Norm).sum := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons w ws ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          have hw := (hA.vecL2Norm_mulVec_le (hrs w (List.mem_cons_self ..))).trans
            (mul_le_mul_of_nonneg_right hsqrt_le (vecL2Norm_nonneg w))
          exact add_le_add hw (ih fun w' hw' ↦ hrs w' (List.mem_cons_of_mem _ hw'))
    simpa only [Function.comp_def] using hlist utail hutail_sp
  have hvtail_upp : vecL2Norm vtail.sum ≤ (vtail.map vecL2Norm).sum :=
    vecL2Norm_block_list_le vtail
  have hdecomp : A *ᵥ u + v = (A *ᵥ u₀ + v₀) + (A *ᵥ utail.sum + vtail.sum) := by
    rw [hu_eq, hv_eq, mulVec_add]; abel
  have htri : vecL2Norm (A *ᵥ u₀ + v₀) -
      (vecL2Norm (A *ᵥ utail.sum) + vecL2Norm vtail.sum) ≤ vecL2Norm (A *ᵥ u + v) := by
    have h1 := vecL2Norm_add_le (A *ᵥ u + v) (-(A *ᵥ utail.sum + vtail.sum))
    have hsum : (A *ᵥ u + v) + (-(A *ᵥ utail.sum + vtail.sum)) = A *ᵥ u₀ + v₀ := by
      rw [hdecomp]; abel
    rw [hsum, vecL2Norm_neg] at h1
    have h2 := vecL2Norm_add_le (A *ᵥ utail.sum) vtail.sum
    linarith
  have hv_nn : 0 ≤ (vtail.map vecL2Norm).sum := List.sum_nonneg fun w hw ↦ by
    rcases List.mem_map.mp hw with ⟨y, _, rfl⟩; exact vecL2Norm_nonneg y
  have h1 : (1 / 4 : ℝ) * (vecL2Norm u + vecL2Norm v) ≤
      (1 / 4 : ℝ) * (vecL2Norm u₀ + vecL2Norm v₀) +
        (1 / 4 : ℝ) * (utail.map vecL2Norm).sum + (1 / 4 : ℝ) * (vtail.map vecL2Norm).sum := by
    linarith
  have h2 : (9 / 4 : ℝ) * (utail.map vecL2Norm).sum ≤
      ((9 / 4 : ℝ) / Real.sqrt s) * vecL1Norm u := by
    calc (9 / 4 : ℝ) * (utail.map vecL2Norm).sum
        ≤ (9 / 4 : ℝ) * (vecL1Norm u / Real.sqrt s) :=
          mul_le_mul_of_nonneg_left hu_tail_sum (by norm_num)
      _ = ((9 / 4 : ℝ) / Real.sqrt s) * vecL1Norm u := by ring
  have h3 : (9 / 4 : ℝ) * (vtail.map vecL2Norm).sum ≤
      ((9 / 4 : ℝ) / Real.sqrt h) * vecL1Norm v := by
    calc (9 / 4 : ℝ) * (vtail.map vecL2Norm).sum
        ≤ (9 / 4 : ℝ) * (vecL1Norm v / Real.sqrt h) :=
          mul_le_mul_of_nonneg_left hv_tail_sum (by norm_num)
      _ = ((9 / 4 : ℝ) / Real.sqrt h) * vecL1Norm v := by ring
  linarith

end MixedSparseREBridge

section Witnesses

/-- Constructive positive and negative witnesses on `Fin 2 × Fin 2` for
`Matrix.HasMixedSparseRestrictedEigenvalue`: the identity matrix `1` has orthonormal columns and
satisfies `HasMixedSparseRestrictedEigenvalue ((9 / 4) / √1) ((9 / 4) / √1) (1 / 4)`, whereas `0`
violates `HasMixedSparseRestrictedEigenvalue (1 / 16) (1 / 16) (1 / 4)`. -/
theorem exists_hasMixedSparseRestrictedEigenvalue_and_not_fin2 :
    (∃ W : Matrix (Fin 2) (Fin 2) ℝ, W.IsOrthonormalCols ∧
      W.HasMixedSparseRestrictedEigenvalue
        ((9 / 4) / Real.sqrt 1) ((9 / 4) / Real.sqrt 1) (1 / 4)) ∧
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).HasMixedSparseRestrictedEigenvalue
        (1 / 16) (1 / 16) (1 / 4) := by
  refine ⟨⟨1, isOrthonormalCols_one, ?_⟩, fun h0 ↦ ?_⟩
  · rw [hasMixedSparseRestrictedEigenvalue_iff]
    intro u v
    simp only [Real.sqrt_one, div_one]
    have hu := vecL2Norm_le_vecL1Norm u
    have hv := vecL2Norm_le_vecL1Norm v
    have hw := vecL2Norm_nonneg ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u + v)
    linarith [vecL1Norm_nonneg u, vecL1Norm_nonneg v]
  · rw [hasMixedSparseRestrictedEigenvalue_iff] at h0
    have hspec := h0 (![1, 0] : Fin 2 → ℝ) (0 : Fin 2 → ℝ)
    rw [zero_mulVec, zero_add, vecL2Norm_zero, vecL1Norm_zero] at hspec
    have hu2 : vecL2Norm (![1, 0] : Fin 2 → ℝ) = 1 := by
      rw [vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]; norm_num
    have hu1 : vecL1Norm (![1, 0] : Fin 2 → ℝ) = 1 := by
      rw [vecL1Norm_def, Fin.sum_univ_two]; norm_num
    rw [hu2, hu1] at hspec
    linarith

end Witnesses

end Matrix

/-! ### 2. Gaussian Sparse Restricted Isometry and Additive REC Tail Bounds -/

namespace ProbabilityTheory

section GaussianSparseHelpers

private def embedFinset {α : Type*} [DecidableEq α]
    (S : Finset α) (x : EuclideanSpace ℝ S) (j : α) : ℝ :=
  if hj : j ∈ S then x.ofLp ⟨j, hj⟩ else 0

private lemma vecL2NormSq_embedFinset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {x : EuclideanSpace ℝ S} (hx : ‖x‖ = 1) :
    PaperLib.Matrix.vecL2NormSq (embedFinset S x) = 1 := by
  rw [PaperLib.Matrix.vecL2NormSq_def, ← Finset.sum_add_sum_compl S]
  have hcomp : ∑ j ∈ Sᶜ, embedFinset S x j ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
    simp [embedFinset, Finset.mem_compl.mp hj]
  have hsumS : ∑ j ∈ S, embedFinset S x j ^ 2 = ∑ j : S, x.ofLp j ^ 2 := by
    rw [← Finset.sum_attach S fun j ↦ embedFinset S x j ^ 2]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [embedFinset, j.2]
  rw [hcomp, add_zero, hsumS]
  simpa [Real.norm_eq_abs, sq_abs, hx] using (EuclideanSpace.norm_sq_eq x).symm

private lemma measureReal_stdGaussianMatrixMeasure_eq {n p : ℕ}
    {E : Set (Matrix (Fin n) (Fin p) ℝ)} (hE : MeasurableSet E) :
    (stdGaussianMatrixMeasure n p).real E =
      (Measure.pi fun _ : Fin n × Fin p ↦ gaussianReal (0 : ℝ) 1).real
        ((fun f : Fin n × Fin p → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) ⁻¹' E) := by
  have hmeas : Measurable (fun f : Fin n × Fin p → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
      simpa [Matrix.of_apply] using measurable_pi_apply (i, j)
  rw [stdGaussianMatrixMeasure_def, measureReal_def, Measure.map_apply hmeas hE, measureReal_def]

private lemma log_exp_div_ge_one {p s : ℕ} (hs : 1 ≤ s) (hsp : s ≤ p) :
    1 ≤ Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  conv_lhs => rw [← Real.log_exp 1]
  refine Real.log_le_log (Real.exp_pos 1) ?_
  rw [le_div_iff₀ hs_pos]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsp) (Real.exp_nonneg 1)

private lemma log_mul_exp_div_le {p s k : ℕ} {C : ℝ} (hs : 1 ≤ s) (hsp : s ≤ p)
    (hC0 : 0 < C) (hCk : C ≤ (2 : ℝ) ^ k) :
    Real.log (C * Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤
      ((k : ℝ) + 1) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hs.trans hsp)
  have hlog_ge := log_exp_div_ge_one hs hsp
  have hsplit : Real.log (C * Real.exp 1 * (p : ℝ) / (s : ℝ)) =
      Real.log C + Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) := by
    rw [show C * Real.exp 1 * (p : ℝ) / (s : ℝ) = C * (Real.exp 1 * (p : ℝ) / (s : ℝ)) by ring,
      Real.log_mul hC0.ne' (by positivity)]
  have hlogC : Real.log C ≤ (k : ℝ) * Real.log 2 := by
    calc Real.log C ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log hC0 hCk
      _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
  have hlog2 : Real.log 2 ≤ 1 := by
    conv_rhs => rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private lemma exists_superset_card_eq {α : Type*} [Fintype α]
    {S : Finset α} {k : ℕ} (hSk : S.card ≤ k) (hk : k ≤ Fintype.card α) :
    ∃ T : Finset α, S ⊆ T ∧ T.card = k := by
  classical
  have hcompl : k - S.card ≤ Sᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hcompl
  refine ⟨S ∪ U, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun j hjS hjU ↦
    (Finset.mem_compl.mp (hU_sub hjU)) hjS
  rw [Finset.card_union_of_disjoint hdisj, hU_card]; omega

private def sphereQuarterNet (α : Type*) [Fintype α] : Finset (EuclideanSpace ℝ α) :=
  Classical.choose (TauCeti.exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ α) (by norm_num : (1 / 4 : ℝ≥0) ≠ 0))

private lemma sphereQuarterNet_spec (α : Type*) [Fintype α] :
    ((sphereQuarterNet α : Set (EuclideanSpace ℝ α)) ⊆ sphere 0 1) ∧
    IsCover (1 / 4 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ α) 1) (sphereQuarterNet α) ∧
    ((sphereQuarterNet α).card : ℝ) ≤ (9 : ℝ) ^ Fintype.card α := by
  have h := Classical.choose_spec (TauCeti.exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ α) (by norm_num : (1 / 4 : ℝ≥0) ≠ 0))
  refine ⟨h.1, h.2.1, ?_⟩
  simpa only [sphereQuarterNet, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    show (1 + 2 / (1 / 4 : ℝ) : ℝ) = 9 by norm_num, finrank_euclideanSpace] using h.2.2

private lemma abs_dotProduct_mulVec_le_of_quarter_net {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β α ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hnet : ∀ x ∈ sphereQuarterNet α, ∀ y ∈ sphereQuarterNet β,
      |dotProduct y.ofLp (M *ᵥ x.ofLp)| ≤ ε)
    (u : α → ℝ) (v : β → ℝ) :
    |dotProduct v (M *ᵥ u)| ≤ (2 * ε) * Matrix.vecL2Norm u * Matrix.vecL2Norm v := by
  classical
  let B : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
    LinearMap.toContinuousLinearMap M.toEuclideanLin
  have hinner : ∀ (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β),
      ⟪y, B x⟫_ℝ = dotProduct y.ofLp (M *ᵥ x.ofLp) := fun x y ↦ by
    simp only [B, LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change (M *ᵥ x.ofLp) i * y.ofLp i = y.ofLp i * (M *ᵥ x.ofLp) i; ring
  have hop : ‖B‖ ≤ 2 * ε := by
    have h := ContinuousLinearMap.opNorm_le_of_isCover_sphere B
      (by norm_num : (1 / 4 : ℝ≥0) < (1 / 2 : ℝ≥0)) hε
      ((sphereQuarterNet_spec β).1.trans sphere_subset_closedBall)
      (fun x hx y hy ↦ by rw [hinner x y]; exact hnet x hx y hy)
      (sphereQuarterNet_spec α).2.1 (sphereQuarterNet_spec β).2.1
    norm_num at h; linarith
  let x : EuclideanSpace ℝ α := WithLp.toLp 2 u
  let y : EuclideanSpace ℝ β := WithLp.toLp 2 v
  have hx_norm : ‖x‖ = Matrix.vecL2Norm u := by
    rw [EuclideanSpace.norm_eq, Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def]
    simp [x, Real.norm_eq_abs, sq_abs]
  have hy_norm : ‖y‖ = Matrix.vecL2Norm v := by
    rw [EuclideanSpace.norm_eq, Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def]
    simp [y, Real.norm_eq_abs, sq_abs]
  calc |dotProduct v (M *ᵥ u)| = |⟪y, B x⟫_ℝ| := by rw [hinner x y]
    _ ≤ ‖y‖ * ‖B x‖ := abs_real_inner_le_norm y (B x)
    _ ≤ ‖y‖ * (‖B‖ * ‖x‖) := mul_le_mul_of_nonneg_left (B.le_opNorm x) (norm_nonneg y)
    _ ≤ ‖y‖ * ((2 * ε) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hop (norm_nonneg x)) (norm_nonneg y)
    _ = (2 * ε) * Matrix.vecL2Norm u * Matrix.vecL2Norm v := by
        rw [hx_norm, hy_norm]; ring

private lemma rip_of_bilinear_quarter_net {m J : Type*} [Fintype m] [Fintype J]
    [DecidableEq J] (Mω : Matrix m J ℝ) {s : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hsJ : s ≤ Fintype.card J)
    (hgood : ∀ T ∈ (Finset.univ : Finset J).powersetCard s,
      ∀ x ∈ sphereQuarterNet T, ∀ y ∈ sphereQuarterNet T,
      |dotProduct (Mω *ᵥ embedFinset T x) (Mω *ᵥ embedFinset T y) -
        dotProduct (embedFinset T x) (embedFinset T y)| ≤ δ / 2) :
    Mω.IsRestrictedIsometry s δ := by
  rw [Matrix.isRestrictedIsometry_iff]
  refine ⟨hδ, fun v hv ↦ ?_⟩
  rcases hv with ⟨S, hScard, hSsupp⟩
  obtain ⟨T, hST, hTcard⟩ := exists_superset_card_eq hScard hsJ
  have hTsupp : ∀ j ∉ T, v j = 0 := fun j hjT ↦ hSsupp j fun hjS ↦ hjT (hST hjS)
  have hTmem : T ∈ (Finset.univ : Finset J).powersetCard s :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
  let M_T : Matrix m T ℝ := Matrix.of fun i j ↦ Mω i j.1
  have hmul_T : ∀ z : T → ℝ, M_T *ᵥ z = Mω *ᵥ (fun j ↦ if hj : j ∈ T then z ⟨j, hj⟩ else 0) :=
    fun z ↦ by
      ext i; simp only [Matrix.mulVec, dotProduct, M_T, Matrix.of_apply]
      rw [← Finset.sum_add_sum_compl T]
      have hc : ∑ j ∈ Tᶜ, Mω i j * (if hj : j ∈ T then z ⟨j, hj⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_compl.mp hj]
      rw [hc, add_zero, ← Finset.sum_attach T fun j ↦
        Mω i j * (if hj : j ∈ T then z ⟨j, hj⟩ else 0)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hgram : ∀ a b : T → ℝ,
      dotProduct b ((M_Tᵀ * M_T - 1) *ᵥ a) =
        dotProduct (M_T *ᵥ a) (M_T *ᵥ b) - dotProduct a b := fun a b ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, x]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have hdot_emb : ∀ x y : EuclideanSpace ℝ T,
      dotProduct x.ofLp y.ofLp = dotProduct (embedFinset T x) (embedFinset T y) := fun x y ↦ by
    simp only [dotProduct, embedFinset]
    rw [← Finset.sum_add_sum_compl T]
    have hc : ∑ j ∈ Tᶜ, (if hj : j ∈ T then x.ofLp ⟨j, hj⟩ else 0) *
        (if hj : j ∈ T then y.ofLp ⟨j, hj⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_compl.mp hj]
    rw [hc, add_zero, ← Finset.sum_attach T fun j ↦
      (if hj : j ∈ T then x.ofLp ⟨j, hj⟩ else 0) * (if hj : j ∈ T then y.ofLp ⟨j, hj⟩ else 0)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  let v_T : T → ℝ := fun j ↦ v j.1
  have hvT_sq : PaperLib.Matrix.vecL2NormSq v_T = PaperLib.Matrix.vecL2NormSq v := by
    simp only [PaperLib.Matrix.vecL2NormSq_def, v_T]
    rw [← Finset.sum_add_sum_compl T]
    have hc : ∑ j ∈ Tᶜ, v j ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [hTsupp j (Finset.mem_compl.mp hj)]; norm_num
    rw [hc, add_zero]
    exact Finset.sum_attach T fun j ↦ v j ^ 2
  have hMv : M_T *ᵥ v_T = Mω *ᵥ v := by
    rw [hmul_T v_T]; congr 1; ext j; by_cases hj : j ∈ T <;> simp [v_T, hj, hTsupp]
  have hop := abs_dotProduct_mulVec_le_of_quarter_net (M_Tᵀ * M_T - 1) (by positivity : 0 ≤ δ / 2)
    (fun x hx y hy ↦ by
      rw [hgram, hmul_T x.ofLp, hmul_T y.ofLp, hdot_emb x y]
      exact hgood T hTmem x hx y hy) v_T v_T
  rw [hgram, hMv, ← PaperLib.Matrix.vecL2NormSq_eq_dotProduct (Mω *ᵥ v),
    ← PaperLib.Matrix.vecL2NormSq_eq_dotProduct v_T, hvT_sq,
    show 2 * (δ / 2) * Matrix.vecL2Norm v_T * Matrix.vecL2Norm v_T =
      δ * PaperLib.Matrix.vecL2NormSq v by
      rw [mul_assoc (2 * (δ / 2)), ← sq, Matrix.sq_vecL2Norm, hvT_sq]; ring] at hop
  rcases abs_sub_le_iff.mp hop with ⟨hupp, hlow⟩
  exact ⟨by linarith, by linarith⟩

private lemma gaussian_fixed_unit_vector_tail {n p : ℕ} (hn : 1 ≤ n)
    (u : Fin p → ℝ) (hu : PaperLib.Matrix.vecL2NormSq u =
      1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 3 / 4) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          η < |PaperLib.Matrix.vecL2NormSq (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) - 1|} ≤
      2 * Real.exp (-(η ^ 2 / 8) * (n : ℝ)) := by
  let μ₀ : Measure (Fin n × Fin p → ℝ) := Measure.pi fun _ : Fin n × Fin p ↦ gaussianReal (0 : ℝ) 1
  let φ : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun f ↦ Matrix.of fun i j ↦ f (i, j)
  let Y : Fin n → (Fin n × Fin p → ℝ) → ℝ := fun i f ↦ ∑ j : Fin p, u j * f (i, j)
  have hpi_indep : iIndepFun (fun (q : Fin n × Fin p) (f : Fin n × Fin p → ℝ) ↦ f q) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hpi_law : ∀ q : Fin n × Fin p,
      HasLaw (fun f : Fin n × Fin p → ℝ ↦ f q) (gaussianReal 0 1) μ₀ := fun q ↦
    ⟨(measurable_pi_apply q).aemeasurable, (measurePreserving_eval _ q).map_eq⟩
  have hY_meas : ∀ i : Fin n, Measurable (Y i) := fun _ ↦ by fun_prop
  have hY_indep : iIndepFun Y μ₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
        have hbi : (⋂ k ∈ insert i S, Y k ⁻¹' sets k) =
            (Y i ⁻¹' sets i) ∩ ⋂ k ∈ S, Y k ⁻¹' sets k := by
          ext f; simp
        rw [hbi, Finset.prod_insert hi, ← ih (fun k hk ↦ hsets k (by simp [hk]))]
        let A : Finset (Fin n × Fin p) := Finset.univ.image (fun j : Fin p ↦ (i, j))
        let B : Finset (Fin n × Fin p) :=
          S.biUnion fun k ↦ Finset.univ.image fun j : Fin p ↦ (k, j)
        have hAB : Disjoint A B := Finset.disjoint_left.mpr fun q hqA hqB ↦ by
          rcases Finset.mem_image.mp hqA with ⟨j₁, _, rfl⟩
          rcases Finset.mem_biUnion.mp hqB with ⟨k, hkS, hqk⟩
          rcases Finset.mem_image.mp hqk with ⟨j₂, _, hqeq⟩
          exact hi ((Prod.mk.inj hqeq).1 ▸ hkS)
        have hind_AB := hpi_indep.indepFun_finset A B hAB (fun _ ↦ measurable_pi_apply _)
        let φA : (A → ℝ) → ℝ := fun g ↦
          ∑ j : Fin p, u j * g ⟨(i, j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        let φB : (B → ℝ) → (S → ℝ) := fun g k ↦
          ∑ j : Fin p, u j * g ⟨(k.1, j), Finset.mem_biUnion.mpr
            ⟨k.1, k.2, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩
        have hind_pair : IndepFun (Y i) (fun f (k : S) ↦ Y k.1 f) μ₀ :=
          hind_AB.comp (φ := φA) (ψ := φB) (by fun_prop) (by fun_prop)
        have hmeas_S : MeasurableSet {x : S → ℝ | ∀ k : S, x k ∈ sets k.1} := by
          have : {x : S → ℝ | ∀ k : S, x k ∈ sets k.1} =
              ⋂ k : S, (fun x : S → ℝ ↦ x k) ⁻¹' sets k.1 := by
            ext x; simp
          rw [this]
          exact MeasurableSet.iInter fun k ↦
            (measurable_pi_apply k) (hsets k.1 (by simp))
        have hpre_S : (fun f (k : S) ↦ Y k.1 f) ⁻¹' {x : S → ℝ | ∀ k : S, x k ∈ sets k.1} =
            ⋂ k ∈ S, Y k ⁻¹' sets k := by
          ext f
          constructor
          · intro hf; rw [Set.mem_iInter]; intro k; rw [Set.mem_iInter]; intro hk
            exact hf ⟨k, hk⟩
          · intro hf ⟨k, hk⟩
            have h1 := Set.mem_iInter.mp hf k
            exact Set.mem_iInter.mp h1 hk
        rw [← hpre_S]
        exact hind_pair.measure_inter_preimage_eq_mul
          (sets i) {x : S → ℝ | ∀ k : S, x k ∈ sets k.1} (hsets i (by simp)) hmeas_S
  have hY_law : ∀ i : Fin n, HasLaw (Y i) (gaussianReal 0 1) μ₀ := fun i ↦ by
    have hrow_indep :
        iIndepFun (fun j : Fin p ↦ fun f : Fin n × Fin p → ℝ ↦ u j * f (i, j)) μ₀ :=
      (hpi_indep.precomp fun _ _ h ↦ (Prod.mk.inj h).2).comp
        (fun j x ↦ u j * x) (fun _ ↦ measurable_const.mul measurable_id)
    have hrow_term : ∀ j : Fin p,
        HasLaw (fun f : Fin n × Fin p → ℝ ↦ u j * f (i, j))
          (gaussianReal 0 (NNReal.mk (u j ^ 2) (sq_nonneg _))) μ₀ := fun j ↦ by
      have hm := gaussianReal_mul_const (hpi_law (i, j)) (u j)
      have hcomm : (fun ω : Fin n × Fin p → ℝ ↦ ω (i, j) * u j) =
          (fun f : Fin n × Fin p → ℝ ↦ u j * f (i, j)) := funext fun _ ↦ mul_comm _ _
      rw [hcomm, mul_zero, mul_one] at hm
      exact hm
    have hvar : (∑ j : Fin p, NNReal.mk (u j ^ 2) (sq_nonneg _)) = 1 :=
      NNReal.eq (by
        rw [NNReal.coe_sum, NNReal.coe_one]
        simp only [NNReal.coe_mk]
        rw [← PaperLib.Matrix.vecL2NormSq_def]
        exact hu)
    have hsum := hrow_indep.hasLaw_sum_gaussianReal hrow_term
    convert hsum using 2
    · exact Finset.sum_const_zero.symm
    · exact hvar.symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnorm_eq : ∀ f : Fin n × Fin p → ℝ,
      PaperLib.Matrix.vecL2NormSq (((Real.sqrt (n : ℝ))⁻¹ • φ f) *ᵥ u) =
        (∑ i : Fin n, Y i f ^ 2) / (n : ℝ) := fun f ↦ by
    rw [PaperLib.Matrix.vecL2NormSq_def]
    have hrow1 : ∀ i : Fin n,
        (((Real.sqrt (n : ℝ))⁻¹ • φ f) *ᵥ u) i = (Real.sqrt (n : ℝ))⁻¹ * Y i f := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, φ, Matrix.of_apply, smul_eq_mul,
        Y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hrow : ∀ i : Fin n,
        (((Real.sqrt (n : ℝ))⁻¹ • φ f) *ᵥ u) i ^ 2 = (n : ℝ)⁻¹ * Y i f ^ 2 := fun i ↦ by
      rw [hrow1 i, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    simp_rw [hrow, ← Finset.mul_sum, div_eq_inv_mul]
  have hchi := @iIndepFun.measureReal_sum_sq_gaussian_div_two_sided_le_exp
    _ (Fin n) _ _ (Fin.pos_iff_nonempty.mp hn) μ₀ Y η hY_indep hY_law hη0 (by linarith)
  simp only [Fintype.card_fin] at hchi
  let badE : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {G | η < |PaperLib.Matrix.vecL2NormSq (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) - 1|}
  have hbad_meas : MeasurableSet badE := by
    have hsmul : Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ • G) :=
      continuous_id.const_smul (Real.sqrt (n : ℝ))⁻¹
    have hmv : Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        ((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) := hsmul.matrix_mulVec continuous_const
    have hsq : Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        PaperLib.Matrix.vecL2NormSq (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u)) := by
      simp only [PaperLib.Matrix.vecL2NormSq_def]
      exact continuous_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).comp hmv).pow 2
    exact (isOpen_lt continuous_const
      (continuous_abs.comp (hsq.sub continuous_const))).measurableSet
  have hpre : φ ⁻¹' badE =
      {f : Fin n × Fin p → ℝ |
        (∑ i : Fin n, Y i f ^ 2) / (n : ℝ) < 1 - η ∨
          1 + η < (∑ i : Fin n, Y i f ^ 2) / (n : ℝ)} := by
    ext f; simp only [badE, mem_preimage, Set.mem_ofPred_eq, hnorm_eq f, lt_abs, lt_sub_iff_add_lt]
    constructor
    · rintro (h | h) <;> [right; left] <;> linarith
    · rintro (h | h) <;> [right; left] <;> linarith
  have hexp_le :
      2 * Real.exp (-(n : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2) ≤
        2 * Real.exp (-(η ^ 2 / 8) * (n : ℝ)) := by
    gcongr
    have hquad : η ^ 2 / 4 ≤ η ^ 2 / 2 - η ^ 3 / 3 := by
      have : η ^ 3 ≤ (3 / 4 : ℝ) * η ^ 2 := by
        calc η ^ 3 = η * η ^ 2 := by ring
          _ ≤ (3 / 4 : ℝ) * η ^ 2 := mul_le_mul_of_nonneg_right hη1 (sq_nonneg η)
      linarith
    nlinarith
  change (stdGaussianMatrixMeasure n p).real badE ≤ _
  rw [measureReal_stdGaussianMatrixMeasure_eq hbad_meas]
  change μ₀.real (φ ⁻¹' badE) ≤ _
  rw [hpre]
  exact hchi.trans hexp_le

private lemma gaussian_fixed_pair_bilin_quad_tail {n p : ℕ} (hn : 1 ≤ n)
    (u v : Fin p →
      ℝ) (hu : PaperLib.Matrix.vecL2NormSq u = 1) (hv : PaperLib.Matrix.vecL2NormSq v = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 3 / 4) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          δ / 2 < |dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u)
            (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ v) - dotProduct u v|} ≤
      4 * Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ)) := by
  let A : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ :=
    fun G ↦ (Real.sqrt (n : ℝ))⁻¹ • G
  have hδ4_nn : 0 ≤ δ / 4 := by linarith
  have hδ4_le : δ / 4 ≤ 3 / 4 := by linarith
  by_cases huv : u + v = 0 ∨ u - v = 0
  · rcases huv with hadd | hsub
    · have hv_eq : v = -u := eq_neg_of_add_eq_zero_right hadd
      rw [hv_eq]
      have hsub_eq : ∀ G,
          |dotProduct (A G *ᵥ u) (A G *ᵥ (-u)) - dotProduct u (-u)| =
            |PaperLib.Matrix.vecL2NormSq (A G *ᵥ u) - 1| := fun G ↦ by
        rw [Matrix.mulVec_neg, dotProduct_neg, dotProduct_neg,
          ← PaperLib.Matrix.vecL2NormSq_eq_dotProduct, ← PaperLib.Matrix.vecL2NormSq_eq_dotProduct,
            hu,
          show -PaperLib.Matrix.vecL2NormSq (A G *ᵥ u) - -1 =
            -(PaperLib.Matrix.vecL2NormSq (A G *ᵥ u) - 1) by ring,
          abs_neg]
      have hset :
          {G : Matrix (Fin n) (Fin p) ℝ |
            δ / 2 < |dotProduct (A G *ᵥ u) (A G *ᵥ (-u)) - dotProduct u (-u)|} ⊆
          {G : Matrix (Fin n) (Fin p) ℝ |
            δ / 4 < |PaperLib.Matrix.vecL2NormSq (A G *ᵥ u) - 1|} := fun G hG ↦ by
        simp only [Set.mem_ofPred_eq] at hG ⊢; rw [hsub_eq G] at hG; linarith
      refine (measureReal_mono hset (measure_ne_top _ _)).trans
        ((gaussian_fixed_unit_vector_tail hn u hu hδ4_nn hδ4_le).trans ?_)
      have hexp_nn : 0 ≤ Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ)) := Real.exp_nonneg _
      linarith
    · have hu_eq : u = v := sub_eq_zero.mp hsub
      rw [hu_eq]
      have hsub_eq : ∀ G,
          |dotProduct (A G *ᵥ v) (A G *ᵥ v) - dotProduct v v| =
            |PaperLib.Matrix.vecL2NormSq (A G *ᵥ v) - 1| := fun G ↦ by
        rw [← PaperLib.Matrix.vecL2NormSq_eq_dotProduct,
          ← PaperLib.Matrix.vecL2NormSq_eq_dotProduct, hv]
      have hset :
          {G : Matrix (Fin n) (Fin p) ℝ |
            δ / 2 < |dotProduct (A G *ᵥ v) (A G *ᵥ v) - dotProduct v v|} ⊆
          {G : Matrix (Fin n) (Fin p) ℝ |
            δ / 4 < |PaperLib.Matrix.vecL2NormSq (A G *ᵥ v) - 1|} := fun G hG ↦ by
        simp only [Set.mem_ofPred_eq] at hG ⊢; rw [hsub_eq G] at hG; linarith
      refine (measureReal_mono hset (measure_ne_top _ _)).trans
        ((gaussian_fixed_unit_vector_tail hn v hv hδ4_nn hδ4_le).trans ?_)
      have hexp_nn : 0 ≤ Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ)) := Real.exp_nonneg _
      linarith
  push Not at huv
  rcases huv with ⟨hadd_ne, hsub_ne⟩
  let na : ℝ := Matrix.vecL2Norm (u + v)
  let ns : ℝ := Matrix.vecL2Norm (u - v)
  have hna_pos : 0 < na := lt_of_le_of_ne (Matrix.vecL2Norm_nonneg _)
    (fun h ↦ hadd_ne (Matrix.vecL2Norm_eq_zero_iff.mp h.symm))
  have hns_pos : 0 < ns := lt_of_le_of_ne (Matrix.vecL2Norm_nonneg _)
    (fun h ↦ hsub_ne (Matrix.vecL2Norm_eq_zero_iff.mp h.symm))
  let ua : Fin p → ℝ := na⁻¹ • (u + v)
  let us : Fin p → ℝ := ns⁻¹ • (u - v)
  have hua : PaperLib.Matrix.vecL2NormSq ua = 1 := by
    rw [PaperLib.Matrix.vecL2NormSq_smul, inv_pow, ← Matrix.sq_vecL2Norm,
      inv_mul_cancel₀ (sq_pos_of_pos hna_pos).ne']
  have hus : PaperLib.Matrix.vecL2NormSq us = 1 := by
    rw [PaperLib.Matrix.vecL2NormSq_smul, inv_pow, ← Matrix.sq_vecL2Norm,
      inv_mul_cancel₀ (sq_pos_of_pos hns_pos).ne']
  have hpar : na ^ 2 + ns ^ 2 = 4 := by
    rw [Matrix.sq_vecL2Norm, Matrix.sq_vecL2Norm, PaperLib.Matrix.vecL2NormSq_add,
      Matrix.vecL2NormSq_sub,
      hu, hv]; ring
  let Eadd : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {G | δ / 4 < |PaperLib.Matrix.vecL2NormSq (A G *ᵥ ua) - 1|}
  let Esub : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {G | δ / 4 < |PaperLib.Matrix.vecL2NormSq (A G *ᵥ us) - 1|}
  have hsub :
      {G : Matrix (Fin n) (Fin p) ℝ |
        δ / 2 < |dotProduct (A G *ᵥ u) (A G *ᵥ v) - dotProduct u v|} ⊆ Eadd ∪ Esub := by
    intro G hG
    by_contra hnot
    simp only [Eadd, Esub, mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot hG
    have ha_eq : na ^ 2 * (PaperLib.Matrix.vecL2NormSq (A G *ᵥ ua) - 1) =
        PaperLib.Matrix.vecL2NormSq (A G *ᵥ (u + v)) - PaperLib.Matrix.vecL2NormSq (u + v) := by
      simp only [ua, Matrix.mulVec_smul, PaperLib.Matrix.vecL2NormSq_smul, inv_pow]
      have hsq : na ^ 2 = PaperLib.Matrix.vecL2NormSq (u + v) := Matrix.sq_vecL2Norm (u + v)
      field_simp [hna_pos.ne']; rw [hsq]
    have hs_eq : ns ^ 2 * (PaperLib.Matrix.vecL2NormSq (A G *ᵥ us) - 1) =
        PaperLib.Matrix.vecL2NormSq (A G *ᵥ (u - v)) - PaperLib.Matrix.vecL2NormSq (u - v) := by
      simp only [us, Matrix.mulVec_smul, PaperLib.Matrix.vecL2NormSq_smul, inv_pow]
      have hsq : ns ^ 2 = PaperLib.Matrix.vecL2NormSq (u - v) := Matrix.sq_vecL2Norm (u - v)
      field_simp [hns_pos.ne']; rw [hsq]
    have hpol : 4 * (dotProduct (A G *ᵥ u) (A G *ᵥ v) - dotProduct u v) =
        na ^ 2 * (PaperLib.Matrix.vecL2NormSq (A G *ᵥ ua) - 1) -
          ns ^ 2 * (PaperLib.Matrix.vecL2NormSq (A G *ᵥ us) - 1) := by
      rw [ha_eq, hs_eq, Matrix.mulVec_add, Matrix.mulVec_sub, PaperLib.Matrix.vecL2NormSq_add,
        Matrix.vecL2NormSq_sub, PaperLib.Matrix.vecL2NormSq_add, Matrix.vecL2NormSq_sub]; ring
    have h4 : 4 * |dotProduct (A G *ᵥ u) (A G *ᵥ v) - dotProduct u v| ≤ 4 * (δ / 2) := by
      calc 4 * |dotProduct (A G *ᵥ u) (A G *ᵥ v) - dotProduct u v|
          = |4 * (dotProduct (A G *ᵥ u) (A G *ᵥ v) - dotProduct u v)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ |na ^ 2 * (PaperLib.Matrix.vecL2NormSq (A G *ᵥ ua) - 1)| +
              |ns ^ 2 * (PaperLib.Matrix.vecL2NormSq (A G *ᵥ us) - 1)| := by
            rw [hpol]; exact abs_sub _ _
        _ = na ^ 2 * |PaperLib.Matrix.vecL2NormSq (A G *ᵥ ua) - 1| +
              ns ^ 2 * |PaperLib.Matrix.vecL2NormSq (A G *ᵥ us) - 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg na), abs_of_nonneg (sq_nonneg ns)]
        _ ≤ na ^ 2 * (δ / 4) + ns ^ 2 * (δ / 4) :=
            add_le_add (mul_le_mul_of_nonneg_left hnot.1 (sq_nonneg na))
              (mul_le_mul_of_nonneg_left hnot.2 (sq_nonneg ns))
        _ = (na ^ 2 + ns ^ 2) * (δ / 4) := by ring
        _ ≤ 4 * (δ / 2) := by rw [hpar]; linarith
    linarith
  have h1 := gaussian_fixed_unit_vector_tail hn ua hua hδ4_nn hδ4_le
  have h2 := gaussian_fixed_unit_vector_tail hn us hus hδ4_nn hδ4_le
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le Eadd Esub).trans (by linarith))

end GaussianSparseHelpers

section GaussianSparseRIP

/-- **Gaussian sparse Restricted Isometry Property**: if $1 \le s \le p$, $0 < \delta \le 3/4$, and
$$n \ge \frac{2304}{\delta^2}\, s \log\!\left(\frac{e p}{s}\right),$$
then under `MeasureTheory.stdGaussianMatrixMeasure n p`, the rescaled matrix
$(\sqrt{n})^{-1} \bullet G$ fails `Matrix.IsRestrictedIsometry s δ` with probability at most
$2 \exp\!\left(-\frac{\delta^2}{256} n\right)$. -/
theorem stdGaussianMatrixMeasure_isRestrictedIsometry_tail {n p s : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hsp : s ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 3 / 4)
    (hn : (2304 / δ ^ 2) * (s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤ (n : ℝ)) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).IsRestrictedIsometry s δ)} ≤
      2 * Real.exp (-(δ ^ 2 / 256) * (n : ℝ)) := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hs.trans hsp)
  have hlog_ge := log_exp_div_ge_one hs hsp
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < (2304 / δ ^ 2) * (s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) := by
      positivity
    linarith
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos_real)
  let supports := (Finset.univ : Finset (Fin p)).powersetCard s
  let idxSet : Finset (Σ T : Finset (Fin p), EuclideanSpace ℝ T × EuclideanSpace ℝ T) :=
    supports.sigma fun T ↦ sphereQuarterNet T ×ˢ sphereQuarterNet T
  let badTriple :
      (Σ T : Finset (Fin p), EuclideanSpace ℝ T × EuclideanSpace ℝ T) →
      Set (Matrix (Fin n) (Fin p) ℝ) := fun ⟨T, x, y⟩ ↦
    {G | δ / 2 < |dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ embedFinset T x)
      (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ embedFinset T y) -
        dotProduct (embedFinset T x) (embedFinset T y)|}
  have hidx_card :
      (idxSet.card : ℝ) ≤ (81 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc ∑ T ∈ supports, ((sphereQuarterNet T ×ˢ sphereQuarterNet T).card : ℝ)
        ≤ ∑ T ∈ supports, (81 : ℝ) ^ T.card := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          rw [Finset.card_product, Nat.cast_mul, ← sq,
            show (81 : ℝ) ^ T.card = ((9 : ℝ) ^ T.card) ^ 2 by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          simpa only [Fintype.card_coe] using
            pow_le_pow_left₀ (Nat.cast_nonneg _) (sphereQuarterNet_spec T).2.2 2
      _ = ∑ _T ∈ supports, (81 : ℝ) ^ s :=
          Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
      _ = ((Nat.choose p s : ℕ) : ℝ) * (81 : ℝ) ^ s := by
          simp [supports, Finset.card_powersetCard]
      _ ≤ ((Real.exp 1 * (p : ℝ)) / (s : ℝ)) ^ s * (81 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow hs) (by positivity)
      _ = (81 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s := by
          rw [mul_comm, ← mul_pow]; congr 1; ring
  have hsub :
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).IsRestrictedIsometry s δ)} ⊆
      ⋃ q ∈ idxSet, badTriple q := by
    intro G hG; by_contra hnot; simp only [Set.mem_iUnion, not_exists] at hnot
    apply hG
    exact rip_of_bilinear_quarter_net ((Real.sqrt (n : ℝ))⁻¹ • G) hδ0.le
      (by simpa [Fintype.card_fin] using hsp) fun T hT x hx y hy ↦ not_lt.mp
        (hnot ⟨T, x, y⟩ (Finset.mem_sigma.mpr ⟨hT, Finset.mk_mem_product hx hy⟩))
  have hterm : ∀ q ∈ idxSet,
      (stdGaussianMatrixMeasure n p).real (badTriple q) ≤
        4 * Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ)) := fun ⟨T, x, y⟩ hq ↦ by
    rcases Finset.mem_product.mp (Finset.mem_sigma.mp hq).2 with ⟨hx, hy⟩
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp ((sphereQuarterNet_spec T).1 hx)
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp ((sphereQuarterNet_spec T).1 hy)
    exact gaussian_fixed_pair_bilin_quad_tail hn1 (embedFinset T x) (embedFinset T y)
      (vecL2NormSq_embedFinset T hx1) (vecL2NormSq_embedFinset T hy1) hδ0 hδ1
  have hexp_bound :
      2 * (81 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s *
          Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ)) ≤
        Real.exp (-(δ ^ 2 / 256) * (n : ℝ)) := by
    have hpow : (81 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s =
        Real.exp ((s : ℝ) * Real.log (81 * Real.exp 1 * (p : ℝ) / (s : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1_le_s : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    have h1_le_sp : (1 : ℝ) ≤ (s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) := by nlinarith
    rw [hpow]
    calc 2 * Real.exp ((s : ℝ) * Real.log (81 * Real.exp 1 * (p : ℝ) / (s : ℝ))) *
            Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ))
        ≤ Real.exp 1 * Real.exp ((s : ℝ) * Real.log (81 * Real.exp 1 * (p : ℝ) / (s : ℝ))) *
            Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))
            (Real.exp_nonneg _)
      _ = Real.exp (1 + (s : ℝ) * Real.log (81 * Real.exp 1 * (p : ℝ) / (s : ℝ)) +
            (-((δ / 4) ^ 2 / 8) * (n : ℝ))) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-(δ ^ 2 / 256) * (n : ℝ)) := by
          rw [Real.exp_le_exp]
          have hlog81 := log_mul_exp_div_le (C := 81) (k := 7) hs hsp (by norm_num) (by norm_num)
          have h8 : (s : ℝ) * Real.log (81 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤
              8 * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ))) := by
            calc (s : ℝ) * Real.log (81 * Real.exp 1 * (p : ℝ) / (s : ℝ))
                ≤ (s : ℝ) * ((7 + 1) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ))) :=
                  mul_le_mul_of_nonneg_left hlog81 hs_pos.le
              _ = 8 * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ))) := by ring
          have hn_scaled : 9 * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ))) ≤
              (δ ^ 2 / 256) * (n : ℝ) := by
            calc 9 * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)))
                = (δ ^ 2 / 256) * ((2304 / δ ^ 2) * (s : ℝ) *
                    Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ))) := by
                  field_simp [hδ0.ne']; ring
              _ ≤ (δ ^ 2 / 256) * (n : ℝ) := mul_le_mul_of_nonneg_left hn (by positivity)
          have hquad_eq : -((δ / 4) ^ 2 / 8) * (n : ℝ) = -(δ ^ 2 / 128) * (n : ℝ) := by ring
          linarith
  calc (stdGaussianMatrixMeasure n p).real
          {G | ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).IsRestrictedIsometry s δ)}
      ≤ (stdGaussianMatrixMeasure n p).real (⋃ q ∈ idxSet, badTriple q) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ q ∈ idxSet, (stdGaussianMatrixMeasure n p).real (badTriple q) :=
        measureReal_biUnion_finset_le idxSet badTriple
    _ ≤ ∑ _q ∈ idxSet, (4 * Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (idxSet.card : ℝ) * (4 * Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ))) := by simp
    _ ≤ (81 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s *
          (4 * Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hidx_card (by positivity)
    _ = 2 * (2 * (81 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s *
          Real.exp (-((δ / 4) ^ 2 / 8) * (n : ℝ))) := by ring
    _ ≤ 2 * Real.exp (-(δ ^ 2 / 256) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_bound (by norm_num)

/-- **Gaussian additive restricted eigenvalue tail bound**: if $1 \le s \le p$ and
$n \ge 4096\, s \log(e p / s)$, then under `MeasureTheory.stdGaussianMatrixMeasure n p`,
$(\sqrt{n})^{-1} \bullet G$ fails `Matrix.HasAdditiveRestrictedEigenvalue (2 / √s) (1 / 4)` with
probability at most $2 \exp\!\left(-\frac{9}{4096} n\right)$. -/
theorem stdGaussianMatrixMeasure_hasAdditiveRestrictedEigenvalue_tail {n p s : ℕ}
    (hs : 1 ≤ s) (hsp : s ≤ p)
    (hn : 4096 * (s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤ (n : ℝ)) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).HasAdditiveRestrictedEigenvalue
            (2 / Real.sqrt s) (1 / 4))} ≤
      2 * Real.exp (-(9 / 4096) * (n : ℝ)) := by
  have hsub :
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).HasAdditiveRestrictedEigenvalue
          (2 / Real.sqrt s) (1 / 4))} ⊆
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).IsRestrictedIsometry s (3 / 4))} := fun G hG hrip ↦
    hG (hrip.hasAdditiveRestrictedEigenvalue_quarter hs le_rfl)
  have hrip := stdGaussianMatrixMeasure_isRestrictedIsometry_tail (n := n) (δ := 3 / 4) hs hsp
    (by norm_num) le_rfl (by linarith)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  simpa only [show ((3 / 4 : ℝ) ^ 2 / 256) = 9 / 4096 by norm_num] using hrip

end GaussianSparseRIP

/-! ### 3. Sparse Cross-Inner-Product Concentration for Standard Gaussian Matrices -/

section GaussianSparseCrossInner

private lemma gaussian_fixed_bilinear_tail {n p : ℕ} (hn : 1 ≤ n)
    (u : Fin p → ℝ) (v : Fin n → ℝ) (hu : PaperLib.Matrix.vecL2NormSq u = 1)
    (hv : PaperLib.Matrix.vecL2NormSq v = 1) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          1 / 8 < |dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) v|} ≤
      2 * Real.exp (-(n : ℝ) / 128) := by
  let μ₀ : Measure (Fin n × Fin p → ℝ) := Measure.pi fun _ : Fin n × Fin p ↦ gaussianReal (0 : ℝ) 1
  let φ : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun f ↦ Matrix.of fun i j ↦ f (i, j)
  let a : Fin n × Fin p → ℝ := fun q ↦ (v q.1 * u q.2) / Real.sqrt (n : ℝ)
  have hpi_indep : iIndepFun (fun (q : Fin n × Fin p) (f : Fin n × Fin p → ℝ) ↦ f q) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hpi_law : ∀ q : Fin n × Fin p,
      HasLaw (fun f : Fin n × Fin p → ℝ ↦ f q) (gaussianReal 0 1) μ₀ := fun q ↦
    ⟨(measurable_pi_apply q).aemeasurable, (measurePreserving_eval _ q).map_eq⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_var : ∑ q ∈ (Finset.univ : Finset (Fin n × Fin p)),
      (a q) ^ 2 * ((1 : ℝ≥0) : ℝ) ≤ (n : ℝ)⁻¹ := by
    simp only [NNReal.coe_one, mul_one, a, div_pow, Real.sq_sqrt hn_pos.le, ← Finset.sum_div]
    rw [Fintype.sum_prod_type]
    have hprod : (∑ i : Fin n, ∑ j : Fin p, (v i * u j) ^ 2) = 1 := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← PaperLib.Matrix.vecL2NormSq_def, hv,
        hu]
      norm_num
    rw [hprod, one_div]
  have hlin := measureReal_abs_sum_mul_ge_le_of_hasLaw_gaussianReal hpi_indep hpi_law a Finset.univ
    (t := 1 / 8) (V := (n : ℝ)⁻¹) (by norm_num) (inv_pos.mpr hn_pos) hsum_var
  have hdot_eq : ∀ f : Fin n × Fin p → ℝ,
      dotProduct (((Real.sqrt (n : ℝ))⁻¹ • φ f) *ᵥ u) v =
        ∑ q ∈ (Finset.univ : Finset (Fin n × Fin p)), a q * f q := fun f ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, φ, Matrix.of_apply, smul_eq_mul,
      Finset.sum_mul, Fintype.sum_prod_type, a]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let badE : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {G | 1 / 8 < |dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) v|}
  have hbad_meas : MeasurableSet badE := by
    have hsmul : Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ • G) :=
      continuous_id.const_smul (Real.sqrt (n : ℝ))⁻¹
    have hmv : Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        ((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) := hsmul.matrix_mulVec continuous_const
    have hdot : Continuous (fun G : Matrix (Fin n) (Fin p) ℝ ↦
        dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) v) := by
      simp only [dotProduct]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        ((continuous_apply i).comp hmv).mul continuous_const
    exact (isOpen_lt continuous_const (continuous_abs.comp hdot)).measurableSet
  have hpre : φ ⁻¹' badE ⊆
      {f : Fin n × Fin p → ℝ |
        (1 / 8 : ℝ) ≤ |∑ q ∈ (Finset.univ : Finset (Fin n × Fin p)), a q * f q|} := fun f hf ↦ by
    simp only [badE, mem_preimage, Set.mem_ofPred_eq, hdot_eq f] at hf ⊢; exact hf.le
  have hexp_eq :
      2 * Real.exp (-((1 / 8 : ℝ) ^ 2) / (2 * (n : ℝ)⁻¹)) = 2 * Real.exp (-(n : ℝ) / 128) := by
    congr 2; field_simp [hn_pos.ne']; ring
  change (stdGaussianMatrixMeasure n p).real badE ≤ _
  rw [measureReal_stdGaussianMatrixMeasure_eq hbad_meas]
  change μ₀.real (φ ⁻¹' badE) ≤ _
  exact (measureReal_mono hpre (measure_ne_top _ _)).trans (hlin.trans_eq hexp_eq)

/-- **Sparse cross-inner-product concentration for standard Gaussian matrices**: if $1 \le s \le p$,
$1 \le h \le n$, and
$$n \ge 1280\left(s \log\!\left(\frac{e p}{s}\right) + h \log\!\left(\frac{e n}{h}\right)\right),$$
then under `MeasureTheory.stdGaussianMatrixMeasure n p`, outside an event of probability at most
$2 \exp(-n / 256)$, every $s$-sparse $u \in \mathbb{R}^p$ and $h$-sparse $v \in \mathbb{R}^n$
satisfy $|\langle (\sqrt{n})^{-1} G u, v \rangle| \le \frac{1}{4}\|u\|_2 \|v\|_2$. -/
theorem stdGaussianMatrixMeasure_sparse_crossInner_tail {n p s h : ℕ}
    (hs : 1 ≤ s) (hsp : s ≤ p) (hh : 1 ≤ h) (hhn : h ≤ n)
    (hn : 1280 * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) +
      (h : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (h : ℝ))) ≤ (n : ℝ)) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          ¬ ∀ (u : Fin p → ℝ) (v : Fin n → ℝ),
            Matrix.IsSparseVec s u → Matrix.IsSparseVec h v →
              |dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) v| ≤
                (1 / 4) * Matrix.vecL2Norm u * Matrix.vecL2Norm v} ≤
      2 * Real.exp (-(n : ℝ) / 256) := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hs.trans hsp)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hh.trans hhn)
  let suppU := (Finset.univ : Finset (Fin p)).powersetCard s
  let suppV := (Finset.univ : Finset (Fin n)).powersetCard h
  let idxSet : Finset (Σ SH : Finset (Fin p) × Finset (Fin n),
      EuclideanSpace ℝ SH.1 × EuclideanSpace ℝ SH.2) :=
    (suppU ×ˢ suppV).sigma fun SH ↦ sphereQuarterNet SH.1 ×ˢ sphereQuarterNet SH.2
  let badQuad : (Σ SH : Finset (Fin p) × Finset (Fin n),
      EuclideanSpace ℝ SH.1 × EuclideanSpace ℝ SH.2) →
      Set (Matrix (Fin n) (Fin p) ℝ) := fun ⟨⟨S, H⟩, x, y⟩ ↦
    {G | 1 / 8 < |dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ embedFinset S x)
      (embedFinset H y)|}
  have hidx_card :
      (idxSet.card : ℝ) ≤
        (9 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s *
          (9 * Real.exp 1 * (n : ℝ) / (h : ℝ)) ^ h := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc ∑ SH ∈ suppU ×ˢ suppV, ((sphereQuarterNet SH.1 ×ˢ sphereQuarterNet SH.2).card : ℝ)
        ≤ ∑ SH ∈ suppU ×ˢ suppV, (9 : ℝ) ^ SH.1.card * (9 : ℝ) ^ SH.2.card := by
          refine Finset.sum_le_sum fun SH _ ↦ ?_
          rw [Finset.card_product, Nat.cast_mul]
          simpa only [Fintype.card_coe] using
            mul_le_mul (sphereQuarterNet_spec SH.1).2.2 (sphereQuarterNet_spec SH.2).2.2
              (Nat.cast_nonneg _) (by positivity)
      _ = ∑ _SH ∈ suppU ×ˢ suppV, (9 : ℝ) ^ s * (9 : ℝ) ^ h :=
          Finset.sum_congr rfl fun SH hSH ↦ by
            rcases Finset.mem_product.mp hSH with ⟨hS, hH⟩
            rw [(Finset.mem_powersetCard.mp hS).2, (Finset.mem_powersetCard.mp hH).2]
      _ = ((Nat.choose p s : ℕ) : ℝ) * (9 : ℝ) ^ s *
            (((Nat.choose n h : ℕ) : ℝ) * (9 : ℝ) ^ h) := by
          simp [suppU, suppV, Finset.card_product, Finset.card_powersetCard]; ring
      _ ≤ ((Real.exp 1 * (p : ℝ)) / (s : ℝ)) ^ s * (9 : ℝ) ^ s *
            (((Real.exp 1 * (n : ℝ)) / (h : ℝ)) ^ h * (9 : ℝ) ^ h) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow hs) (by positivity))
            (mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow hh) (by positivity))
            (by positivity) (by positivity)
      _ = (9 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s *
            (9 * Real.exp 1 * (n : ℝ) / (h : ℝ)) ^ h := by
          rw [mul_comm _ ((9 : ℝ) ^ s), ← mul_pow, mul_comm _ ((9 : ℝ) ^ h), ← mul_pow]
          congr 1 <;> congr 1 <;> ring
  have hsub :
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ ∀ (u : Fin p → ℝ) (v : Fin n → ℝ),
          Matrix.IsSparseVec s u → Matrix.IsSparseVec h v →
            |dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) v| ≤
              (1 / 4) * Matrix.vecL2Norm u * Matrix.vecL2Norm v} ⊆
      ⋃ q ∈ idxSet, badQuad q := by
    intro G hG; by_contra hnot; simp only [Set.mem_iUnion, not_exists] at hnot
    apply hG
    intro u v ⟨Su, hSu_card, hSu_supp⟩ ⟨Hv, hHv_card, hHv_supp⟩
    obtain ⟨S, hSuS, hScard⟩ := exists_superset_card_eq hSu_card (by simpa using hsp)
    obtain ⟨H, hHvH, hHcard⟩ := exists_superset_card_eq hHv_card (by simpa using hhn)
    have hSsupp : ∀ j ∉ S, u j = 0 := fun j hj ↦ hSu_supp j fun h' ↦ hj (hSuS h')
    have hHsupp : ∀ i ∉ H, v i = 0 := fun i hi ↦ hHv_supp i fun h' ↦ hi (hHvH h')
    have hSH_mem : (S, H) ∈ suppU ×ˢ suppV := Finset.mk_mem_product
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hHcard⟩)
    let A : Matrix (Fin n) (Fin p) ℝ := (Real.sqrt (n : ℝ))⁻¹ • G
    let M_HS : Matrix H S ℝ := Matrix.of fun i j ↦ A i.1 j.1
    have hdot_sub : ∀ (a : S → ℝ) (b : H → ℝ),
        dotProduct b (M_HS *ᵥ a) =
          dotProduct (A *ᵥ fun j ↦ if hj : j ∈ S then a ⟨j, hj⟩ else 0)
            (fun i ↦ if hi : i ∈ H then b ⟨i, hi⟩ else 0) := fun a b ↦ by
      simp only [dotProduct, Matrix.mulVec, M_HS, Matrix.of_apply]
      rw [← Finset.sum_add_sum_compl H]
      have hcH : ∑ i ∈ Hᶜ, (∑ j : Fin p, A i j * (if hj : j ∈ S then a ⟨j, hj⟩ else 0)) *
          (if hi : i ∈ H then b ⟨i, hi⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_compl.mp hi]
      rw [hcH, add_zero, ← Finset.sum_attach H fun i ↦
        (∑ j : Fin p, A i j * (if hj : j ∈ S then a ⟨j, hj⟩ else 0)) *
          (if hi : i ∈ H then b ⟨i, hi⟩ else 0)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [i.2, ↓reduceDIte]
      rw [mul_comm, ← Finset.sum_add_sum_compl S]
      have hcS : ∑ j ∈ Sᶜ, A i.1 j * (if hj : j ∈ S then a ⟨j, hj⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_compl.mp hj]
      rw [hcS, add_zero, ← Finset.sum_attach S fun j ↦
        A i.1 j * (if hj : j ∈ S then a ⟨j, hj⟩ else 0)]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp
    let u_S : S → ℝ := fun j ↦ u j.1
    let v_H : H → ℝ := fun i ↦ v i.1
    have huS_norm : Matrix.vecL2Norm u_S = Matrix.vecL2Norm u := by
      rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def]; congr 1
      simp only [PaperLib.Matrix.vecL2NormSq_def, u_S]
      rw [← Finset.sum_add_sum_compl S]
      have hc : ∑ j ∈ Sᶜ, u j ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [hSsupp j (Finset.mem_compl.mp hj)]; norm_num
      rw [hc, add_zero]
      exact Finset.sum_attach S fun j ↦ u j ^ 2
    have hvH_norm : Matrix.vecL2Norm v_H = Matrix.vecL2Norm v := by
      rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def]; congr 1
      simp only [PaperLib.Matrix.vecL2NormSq_def, v_H]
      rw [← Finset.sum_add_sum_compl H]
      have hc : ∑ i ∈ Hᶜ, v i ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [hHsupp i (Finset.mem_compl.mp hi)]; norm_num
      rw [hc, add_zero]
      exact Finset.sum_attach H fun i ↦ v i ^ 2
    have hdot_uv : dotProduct v_H (M_HS *ᵥ u_S) = dotProduct (A *ᵥ u) v := by
      rw [hdot_sub]
      congr 1
      · congr 1; ext j; by_cases hj : j ∈ S <;> simp [u_S, hj, hSsupp]
      · ext i; by_cases hi : i ∈ H <;> simp [v_H, hi, hHsupp]
    have hnet := abs_dotProduct_mulVec_le_of_quarter_net M_HS (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (fun x hx y hy ↦ by
        rw [hdot_sub]
        exact not_lt.mp (hnot ⟨(S, H), x, y⟩
          (Finset.mem_sigma.mpr ⟨hSH_mem, Finset.mk_mem_product hx hy⟩))) u_S v_H
    rw [hdot_uv, huS_norm, hvH_norm] at hnet
    linarith
  have hterm : ∀ q ∈ idxSet,
      (stdGaussianMatrixMeasure n p).real (badQuad q) ≤ 2 * Real.exp (-(n : ℝ) / 128) :=
    fun ⟨⟨S, H⟩, x, y⟩ hq ↦ by
      rcases Finset.mem_product.mp (Finset.mem_sigma.mp hq).2 with ⟨hx, hy⟩
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp ((sphereQuarterNet_spec S).1 hx)
      have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp ((sphereQuarterNet_spec H).1 hy)
      exact gaussian_fixed_bilinear_tail (hh.trans hhn) (embedFinset S x) (embedFinset H y)
        (vecL2NormSq_embedFinset S hx1) (vecL2NormSq_embedFinset H hy1)
  have hexp_bound :
      (9 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s * (9 * Real.exp 1 * (n : ℝ) / (h : ℝ)) ^ h *
          (2 * Real.exp (-(n : ℝ) / 128)) ≤
        2 * Real.exp (-(n : ℝ) / 256) := by
    have hpow1 : (9 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s =
        Real.exp ((s : ℝ) * Real.log (9 * Real.exp 1 * (p : ℝ) / (s : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hpow2 : (9 * Real.exp 1 * (n : ℝ) / (h : ℝ)) ^ h =
        Real.exp ((h : ℝ) * Real.log (9 * Real.exp 1 * (n : ℝ) / (h : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hpow1, hpow2]
    calc Real.exp ((s : ℝ) * Real.log (9 * Real.exp 1 * (p : ℝ) / (s : ℝ))) *
            Real.exp ((h : ℝ) * Real.log (9 * Real.exp 1 * (n : ℝ) / (h : ℝ))) *
            (2 * Real.exp (-(n : ℝ) / 128))
        = 2 * Real.exp ((s : ℝ) * Real.log (9 * Real.exp 1 * (p : ℝ) / (s : ℝ)) +
            (h : ℝ) * Real.log (9 * Real.exp 1 * (n : ℝ) / (h : ℝ)) + -(n : ℝ) / 128) := by
          rw [mul_comm 2, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-(n : ℝ) / 256) := by
          gcongr
          have hlog1 := log_mul_exp_div_le (k := 4) (C := 9) hs hsp (by norm_num) (by norm_num)
          have hlog2 := log_mul_exp_div_le (k := 4) (C := 9) hh hhn (by norm_num) (by norm_num)
          have h5 : (s : ℝ) * Real.log (9 * Real.exp 1 * (p : ℝ) / (s : ℝ)) +
              (h : ℝ) * Real.log (9 * Real.exp 1 * (n : ℝ) / (h : ℝ)) ≤
              5 * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) +
                (h : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (h : ℝ))) := by
            nlinarith
          linarith
  calc (stdGaussianMatrixMeasure n p).real
          {G | ¬ ∀ (u : Fin p → ℝ) (v : Fin n → ℝ),
            Matrix.IsSparseVec s u → Matrix.IsSparseVec h v →
              |dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) v| ≤
                (1 / 4) * Matrix.vecL2Norm u * Matrix.vecL2Norm v}
      ≤ (stdGaussianMatrixMeasure n p).real (⋃ q ∈ idxSet, badQuad q) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ q ∈ idxSet, (stdGaussianMatrixMeasure n p).real (badQuad q) :=
        measureReal_biUnion_finset_le idxSet badQuad
    _ ≤ ∑ _q ∈ idxSet, (2 * Real.exp (-(n : ℝ) / 128)) := Finset.sum_le_sum hterm
    _ = (idxSet.card : ℝ) * (2 * Real.exp (-(n : ℝ) / 128)) := by simp
    _ ≤ (9 * Real.exp 1 * (p : ℝ) / (s : ℝ)) ^ s * (9 * Real.exp 1 * (n : ℝ) / (h : ℝ)) ^ h *
          (2 * Real.exp (-(n : ℝ) / 128)) :=
        mul_le_mul_of_nonneg_right hidx_card (by positivity)
    _ ≤ 2 * Real.exp (-(n : ℝ) / 256) := hexp_bound

end GaussianSparseCrossInner

/-! ### 4. High-Probability Mixed Sparse Extended REC for Standard Gaussian Matrices -/

section GaussianMixedSparseRE

/-- **High-probability mixed sparse extended REC failure bound**: if $1 \le s \le p$,
$1 \le h \le n$, and
$$n \ge 4096\left(s \log\!\left(\frac{e p}{s}\right) + h \log\!\left(\frac{e n}{h}\right)\right),$$
then under `MeasureTheory.stdGaussianMatrixMeasure n p`, the rescaled matrix
$(\sqrt{n})^{-1} \bullet G$ fails
`Matrix.HasMixedSparseRestrictedEigenvalue ((9 / 4) / √s) ((9 / 4) / √h) (1 / 4)` with
probability at most $4 \exp\!\left(-\frac{9}{4096} n\right)$. -/
theorem stdGaussianMatrixMeasure_hasMixedSparseRE_tail {n p s h : ℕ}
    (hs : 1 ≤ s) (hsp : s ≤ p) (hh : 1 ≤ h) (hhn : h ≤ n)
    (hn : 4096 * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) +
      (h : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (h : ℝ))) ≤ (n : ℝ)) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).HasMixedSparseRestrictedEigenvalue
            ((9 / 4) / Real.sqrt s) ((9 / 4) / Real.sqrt h) (1 / 4))} ≤
      4 * Real.exp (-(9 / 4096) * (n : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hlog_s := log_exp_div_ge_one hs hsp
  have hlog_h := log_exp_div_ge_one hh hhn
  have hn_rip : (2304 / (3 / 4 : ℝ) ^ 2) * (s : ℝ) *
      Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤ (n : ℝ) := by
    have : 2304 / (3 / 4 : ℝ) ^ 2 = 4096 := by norm_num
    nlinarith
  have hn_cross : 1280 * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) +
      (h : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (h : ℝ))) ≤ (n : ℝ) := by nlinarith
  let E_rip : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {G | ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).IsRestrictedIsometry s (3 / 4))}
  let E_cross : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {G | ¬ ∀ (u : Fin p → ℝ) (v : Fin n → ℝ),
      Matrix.IsSparseVec s u → Matrix.IsSparseVec h v →
        |dotProduct (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ u) v| ≤
          (1 / 4) * Matrix.vecL2Norm u * Matrix.vecL2Norm v}
  have hsub :
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).HasMixedSparseRestrictedEigenvalue
          ((9 / 4) / Real.sqrt s) ((9 / 4) / Real.sqrt h) (1 / 4))} ⊆ E_rip ∪ E_cross := by
    intro G hG; by_contra hnot
    simp only [E_rip, E_cross, mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot hG
    exact hG (hnot.1.hasMixedSparseRestrictedEigenvalue_of_crossInner_le hs hh le_rfl hnot.2)
  have h1 := stdGaussianMatrixMeasure_isRestrictedIsometry_tail (δ := 3 / 4) hs hsp
    (by norm_num) le_rfl hn_rip
  rw [show ((3 / 4 : ℝ) ^ 2 / 256) = 9 / 4096 by norm_num] at h1
  have h2 := stdGaussianMatrixMeasure_sparse_crossInner_tail hs hsp hh hhn hn_cross
  have hexp_le : Real.exp (-(n : ℝ) / 256) ≤ Real.exp (-(9 / 4096) * (n : ℝ)) := by
    gcongr; have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le E_rip E_cross).trans (by linarith))

/-- **High-probability mixed sparse extended REC event bound**: under the hypotheses of
`ProbabilityTheory.stdGaussianMatrixMeasure_hasMixedSparseRE_tail`, the good event holds with
`MeasureTheory.stdGaussianMatrixMeasure n p` probability at least
$1 - 4 \exp\!\left(-\frac{9}{4096} n\right)$. -/
theorem stdGaussianMatrixMeasure_hasMixedSparseRE_prob_ge {n p s h : ℕ}
    (hs : 1 ≤ s) (hsp : s ≤ p) (hh : 1 ≤ h) (hhn : h ≤ n)
    (hn : 4096 * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) +
      (h : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (h : ℝ))) ≤ (n : ℝ)) :
    1 - 4 * Real.exp (-(9 / 4096) * (n : ℝ)) ≤
      (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          (((Real.sqrt (n : ℝ))⁻¹ • G).HasMixedSparseRestrictedEigenvalue
            ((9 / 4) / Real.sqrt s) ((9 / 4) / Real.sqrt h) (1 / 4))} := by
  let κ₁ : ℝ := (9 / 4) / Real.sqrt s
  let κ₂ : ℝ := (9 / 4) / Real.sqrt h
  let κ : ℝ := 1 / 4
  let good : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {G | (((Real.sqrt (n : ℝ))⁻¹ • G).HasMixedSparseRestrictedEigenvalue κ₁ κ₂ κ)}
  let D : Set (Matrix (Fin n) (Fin p) ℝ) :=
    ⋂ (uv : (Fin p → ℚ) × (Fin n → ℚ)),
      {G | κ * (Matrix.vecL2Norm (fun j ↦ (uv.1 j : ℝ)) +
              Matrix.vecL2Norm (fun i ↦ (uv.2 i : ℝ))) -
            κ₁ * PaperLib.Matrix.vecL1Norm (fun j ↦ (uv.1 j : ℝ)) -
            κ₂ * PaperLib.Matrix.vecL1Norm (fun i ↦ (uv.2 i : ℝ)) ≤
          Matrix.vecL2Norm
            (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ (fun j ↦ (uv.1 j : ℝ)) +
              (fun i ↦ (uv.2 i : ℝ)))}
  have hgood_eq : good = D := by
    ext G
    simp only [good, D, Set.mem_ofPred_eq, Set.mem_iInter, Prod.forall,
      Matrix.hasMixedSparseRestrictedEigenvalue_iff]
    refine ⟨fun h uq vq ↦ h _ _, fun h u v ↦ ?_⟩
    have hcont : Continuous (fun uv : (Fin p → ℝ) × (Fin n → ℝ) ↦
        κ * (Matrix.vecL2Norm uv.1 + Matrix.vecL2Norm uv.2) -
          κ₁ * PaperLib.Matrix.vecL1Norm uv.1 - κ₂ * PaperLib.Matrix.vecL1Norm uv.2 -
          Matrix.vecL2Norm (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ uv.1 + uv.2)) := by
      have hL2u : Continuous (fun w : Fin p → ℝ ↦ Matrix.vecL2Norm w) := by
        simp only [Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def]
        exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_apply j).pow 2)
      have hL2v : Continuous (fun w : Fin n → ℝ ↦ Matrix.vecL2Norm w) := by
        simp only [Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def]
        exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).pow 2)
      have hL1u : Continuous (fun w : Fin p → ℝ ↦ PaperLib.Matrix.vecL1Norm w) := by
        simp only [PaperLib.Matrix.vecL1Norm_def]
        exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_abs.comp (continuous_apply j)
      have hL1v : Continuous (fun w : Fin n → ℝ ↦ PaperLib.Matrix.vecL1Norm w) := by
        simp only [PaperLib.Matrix.vecL1Norm_def]
        exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_abs.comp (continuous_apply i)
      have hMat : Continuous (fun uv : (Fin p → ℝ) × (Fin n → ℝ) ↦
          Matrix.vecL2Norm (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ uv.1 + uv.2)) := by
        simp only [Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def, Pi.add_apply,
          Matrix.mulVec,
          dotProduct]
        fun_prop
      exact (((continuous_const.mul ((hL2u.comp continuous_fst).add (hL2v.comp continuous_snd))).sub
        (continuous_const.mul (hL1u.comp continuous_fst))).sub
        (continuous_const.mul (hL1v.comp continuous_snd))).sub hMat
    have hclosed : IsClosed {uv : (Fin p → ℝ) × (Fin n → ℝ) |
        κ * (Matrix.vecL2Norm uv.1 + Matrix.vecL2Norm uv.2) -
          κ₁ * PaperLib.Matrix.vecL1Norm uv.1 - κ₂ * PaperLib.Matrix.vecL1Norm uv.2 -
          Matrix.vecL2Norm (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ uv.1 + uv.2) ≤ 0} :=
      isClosed_le hcont continuous_const
    have hdense_u : DenseRange (fun (uq : Fin p → ℚ) (j : Fin p) ↦ (uq j : ℝ)) :=
      DenseRange.piMap (f := fun _ : Fin p ↦ ((↑) : ℚ → ℝ)) fun _ ↦ Rat.denseRange_cast
    have hdense_v : DenseRange (fun (vq : Fin n → ℚ) (i : Fin n) ↦ (vq i : ℝ)) :=
      DenseRange.piMap (f := fun _ : Fin n ↦ ((↑) : ℚ → ℝ)) fun _ ↦ Rat.denseRange_cast
    have hmem : (u, v) ∈ {uv : (Fin p → ℝ) × (Fin n → ℝ) |
        κ * (Matrix.vecL2Norm uv.1 + Matrix.vecL2Norm uv.2) -
          κ₁ * PaperLib.Matrix.vecL1Norm uv.1 - κ₂ * PaperLib.Matrix.vecL1Norm uv.2 -
          Matrix.vecL2Norm (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ uv.1 + uv.2) ≤ 0} :=
      (hdense_u.prodMap hdense_v).induction_on (u, v) hclosed fun ⟨uq, vq⟩ ↦ by
        simp only [Set.mem_ofPred_eq, Prod.map_apply]
        linarith [h uq vq]
    simp only [Set.mem_ofPred_eq] at hmem
    linarith
  have hD_meas : MeasurableSet D := by
    refine MeasurableSet.iInter fun ⟨uq, vq⟩ ↦ measurableSet_le measurable_const ?_
    simp only [Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def, Pi.add_apply, Matrix.mulVec,
      dotProduct, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hgood_meas : MeasurableSet good := hgood_eq ▸ hD_meas
  have hcompl : (stdGaussianMatrixMeasure n p).real good =
      1 - (stdGaussianMatrixMeasure n p).real goodᶜ := by
    rw [probReal_compl_eq_one_sub hgood_meas]; ring
  have htail : (stdGaussianMatrixMeasure n p).real goodᶜ ≤
      4 * Real.exp (-(9 / 4096) * (n : ℝ)) :=
    stdGaussianMatrixMeasure_hasMixedSparseRE_tail hs hsp hh hhn hn
  change 1 - 4 * Real.exp (-(9 / 4096) * (n : ℝ)) ≤ (stdGaussianMatrixMeasure n p).real good
  linarith

end GaussianMixedSparseRE

end ProbabilityTheory
