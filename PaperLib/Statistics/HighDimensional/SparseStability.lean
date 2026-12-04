/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Compression.TopK
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import PaperLib.Optimization.FirstOrder.OptimalThresholding.RestrictedIsometry

/-!
# Restricted Isometry Sparse Approximation Stability

This module establishes the deterministic restricted isometry sparse approximation stability
inequality (Foucart–Rauhut 2013, Needell–Tropp 2009) on arbitrary finite coordinate index types
under standard Lean axioms, together with a private non-degenerate underdetermined witness.

For an even sparsity level $k \ge 2$ with $k \le |n|$ and a sensing matrix
$A \in \mathbb{R}^{m \times n}$ satisfying the Restricted Isometry Property of order $k$ with
constant $\delta < 1$, any approximation $x' \in \mathbb{R}^n$ whose distance to the top-$k$
coordinate restriction $x_S$ obeys $\|x_S - x'\|_2 \le \tau \|A x_{S^c} + \nu\|_2 + \xi$
($\tau > 0$, $\xi \ge 0$) satisfies
$$\|x - x'\|_2 \le \frac{1 + 2\sqrt{2}\tau}{\sqrt{k/2}}\,\|x - x_{k/2}\|_1 +
2\tau\|\nu\|_2 + 2\xi,$$
where $x_{k/2}$ denotes a best $(k/2)$-term sparse approximation of $x$.

## Main results

- `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_sub_le_of_vecRestrict_sub`: deterministic
  restricted isometry sparse approximation stability bound in $\ell_2 / \ell_1$.

## References

- Simon Foucart and Holger Rauhut (2013), *A Mathematical Introduction to Compressive Sensing*,
  Birkhäuser, New York, doi:10.1007/978-0-8176-4948-7.
- Deanna Needell and Joel A. Tropp (2009), *CoSaMP: Iterative signal recovery from incomplete and
  inaccurate samples*, Appl. Comput. Harmon. Anal. **26**(3), 301–321,
  doi:10.1016/j.acha.2008.07.002.

## Tags

restricted isometry property, sparse approximation, stability, compressed sensing
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

private lemma exists_top_subset_of_set {n : Type*} [DecidableEq n]
    (s : ℕ) (x : n → ℝ) (R : Finset n) :
    ∃ B : Finset n, B ⊆ R ∧ B.card = min s R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |x j| ≤ |x i| := by
  classical
  let e := R.equivFin
  let xR : EuclideanSpace ℝ (Fin R.card) := WithLp.toLp 2 fun r ↦ x (e.symm r).1
  let L : Finset (Fin R.card) := Optimization.topKSupport (Fin R.card) s xR
  refine ⟨L.image (fun r ↦ (e.symm r).1), ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    exact (e.symm r).2
  · rw [Finset.card_image_of_injective _ fun a b hab ↦ e.symm.injective (Subtype.ext hab)]
    simpa [L] using Optimization.card_topKSupport (Fin R.card) s xR
  · intro i hi j hj
    rcases Finset.mem_image.mp hi with ⟨ri, hriL, rfl⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjR, hjImg⟩
    let rj : Fin R.card := e ⟨j, hjR⟩
    have hrj_nL : rj ∉ L := by
      intro hrjL
      apply hjImg
      exact Finset.mem_image.mpr ⟨rj, hrjL, by simp [rj]⟩
    have habs := Optimization.abs_le_abs_of_mem_topKSupport hriL hrj_nL
    simpa [xR, rj] using habs

private lemma vecL2Norm_vecRestrict_le_vecL1NormOn_div_sqrt {n : Type*} [Fintype n]
    [DecidableEq n] {s : ℕ} (hs : 0 < s) (x : n → ℝ) {A B : Finset n}
    (hA_card : A.card = s) (hB_card : B.card ≤ s)
    (hdom : ∀ i ∈ A, ∀ j ∈ B, |x j| ≤ |x i|) :
    vecL2Norm (vecRestrict B x) ≤ vecL1NormOn A x / Real.sqrt s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hpt : ∀ j ∈ B, |x j| ≤ vecL1NormOn A x / s := by
    intro j hj
    rw [le_div_iff₀ hs_pos]
    have hsum := Finset.card_nsmul_le_sum A (fun i ↦ |x i|) |x j| fun i hi ↦ hdom i hi j hj
    simp only [nsmul_eq_mul, hA_card] at hsum
    rw [vecL1NormOn_def]
    linarith
  have hsq : vecL2NormSq (vecRestrict B x) ≤ (vecL1NormOn A x / Real.sqrt s) ^ 2 := by
    rw [vecL2NormSq_vecRestrict, div_pow, Real.sq_sqrt hs_pos.le]
    calc ∑ j ∈ B, x j ^ 2
      _ ≤ ∑ _j ∈ B, (vecL1NormOn A x / s) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [← sq_abs (x j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
      _ = B.card * (vecL1NormOn A x / s) ^ 2 := by simp
      _ ≤ s * (vecL1NormOn A x / s) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB_card) (sq_nonneg _)
      _ = (vecL1NormOn A x) ^ 2 / s := by field_simp [hs_pos.ne']
  rw [vecL2Norm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (div_nonneg (vecL1NormOn_nonneg A x) (Real.sqrt_nonneg _)))

private lemma exists_block_partition_set {n : Type*} [Fintype n] [DecidableEq n]
    {s : ℕ} (hs : 0 < s) (x : n → ℝ) (R : Finset n) :
    ∃ L : List (Finset n),
      (∀ B ∈ L, B ⊆ R ∧ B.card ≤ s) ∧
      L.Pairwise Disjoint ∧
      (∀ j ∈ R, ∃ B ∈ L, j ∈ B) ∧
      (L.tail.map fun B ↦ vecL2Norm (vecRestrict B x)).sum ≤
        vecL1NormOn R x / Real.sqrt s := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
      by_cases hR : R = ∅
      · exact ⟨[], by simp [hR], List.Pairwise.nil, by simp [hR], by simp [hR]⟩
      by_cases hle : R.card ≤ s
      · refine ⟨[R], fun B hB ↦ ?_, List.pairwise_singleton _ _,
          fun j hj ↦ ⟨R, by simp, hj⟩,
          div_nonneg (vecL1NormOn_nonneg R x) (Real.sqrt_nonneg _)⟩
        rw [List.mem_singleton.mp hB]
        exact ⟨Finset.Subset.rfl, hle⟩
      have hlt : s < R.card := Nat.lt_of_not_ge hle
      obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_max⟩ := exists_top_subset_of_set s x R
      have hB₁_eq : B₁.card = s := by rw [hB₁_card, min_eq_left hlt.le]
      let R' : Finset n := R \ B₁
      have hR'_card : R'.card < m := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega
      have hR'_ne : R'.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega)
      obtain ⟨L', hL'_sub, hL'_disj, hL'_cov, hL'_sum⟩ := ih R'.card hR'_card R' rfl
      cases L' with
      | nil =>
          obtain ⟨j₀, hj₀⟩ := hR'_ne
          rcases hL'_cov j₀ hj₀ with ⟨_, hmem, _⟩
          exact (List.not_mem_nil hmem).elim
      | cons B₂ rest =>
          have hB₂_sub : B₂ ⊆ R' := (hL'_sub B₂ (List.mem_cons_self ..)).1
          have hB₂_card : B₂.card ≤ s := (hL'_sub B₂ (List.mem_cons_self ..)).2
          have hB₂_le : vecL2Norm (vecRestrict B₂ x) ≤
              vecL1NormOn B₁ x / Real.sqrt s :=
            vecL2Norm_vecRestrict_le_vecL1NormOn_div_sqrt hs x hB₁_eq hB₂_card
              fun i hi j hj ↦ hB₁_max i hi j (hB₂_sub hj)
          refine ⟨B₁ :: B₂ :: rest, ?_, ?_, ?_, ?_⟩
          · intro B hB
            rcases List.mem_cons.mp hB with rfl | hB'
            · exact ⟨hB₁_sub, hB₁_eq.le⟩
            · exact ⟨(hL'_sub B hB').1.trans Finset.sdiff_subset, (hL'_sub B hB').2⟩
          · refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, hL'_disj⟩
            exact Finset.disjoint_left.mpr fun j hjB₁ hjB ↦
              (Finset.mem_sdiff.mp ((hL'_sub B hB).1 hjB)).2 hjB₁
          · intro j hj
            by_cases hjB₁ : j ∈ B₁
            · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
            · obtain ⟨B, hB, hjB⟩ := hL'_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
              exact ⟨B, List.mem_cons_of_mem _ hB, hjB⟩
          · have hsplit : vecL1NormOn B₁ x + vecL1NormOn R' x = vecL1NormOn R x := by
              rw [vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def,
                ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
            rw [List.tail_cons, List.map_cons, List.sum_cons]
            rw [List.tail_cons] at hL'_sum
            exact (add_le_add hB₂_le hL'_sum).trans_eq (by rw [← add_div, hsplit])

private lemma vecRestrict_list_sum_eq {n : Type*} [DecidableEq n]
    (x : n → ℝ) (L : List (Finset n)) (hL_disj : L.Pairwise Disjoint) (j : n) :
    (L.map fun B ↦ vecRestrict B x).sum j =
      if ∃ B ∈ L, j ∈ B then x j else 0 := by
  induction L with
  | nil => simp
  | cons B rest ih =>
      rw [List.pairwise_cons] at hL_disj
      rw [List.map_cons, List.sum_cons, Pi.add_apply, vecRestrict_apply, ih hL_disj.2]
      by_cases hjB : j ∈ B
      · have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
          Finset.disjoint_left.mp (hL_disj.1 B' hB') hjB hjB'
        simp [hjB, hnot]
      · simp [hjB]

private lemma vecL2Norm_list_sum_le {n : Type*} [Fintype n] (L : List (n → ℝ)) :
    vecL2Norm L.sum ≤ (L.map vecL2Norm).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact (vecL2Norm_add_le x xs.sum).trans (add_le_add le_rfl ih)

private lemma vecL1Norm_sub_vecRestrict_topK_le {n : Type*} [Fintype n] [DecidableEq n]
    {s : ℕ} (hs_le : s ≤ Fintype.card n) (x : n → ℝ) :
    vecL1Norm (x - vecRestrict (Optimization.topKSupport n s (WithLp.toLp 2 x)) x) ≤
      vecL1Norm (x - bestSparseApprox s x) := by
  let S₁ : Finset n := Optimization.topKSupport n s (WithLp.toLp 2 x)
  have hS₁_card : S₁.card = s := Optimization.card_topKSupport_of_le hs_le (WithLp.toLp 2 x)
  obtain ⟨T, hT_card, hu0⟩ := isSparseVec_bestSparseApprox s x
  have hle1 : vecL1NormCompl T x ≤ vecL1Norm (x - bestSparseApprox s x) := by
    rw [← vecL1NormCompl_sub_eq_of_support_subset hu0]
    exact sub_le_self _ (vecL1NormOn_nonneg T _)
  have hT_le : T.card ≤ S₁.card := hS₁_card ▸ hT_card
  have hsdiff_card : (T \ S₁).card ≤ (S₁ \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S₁
    have h2 := Finset.card_sdiff_add_card_inter S₁ T
    rw [Finset.inter_comm S₁ T] at h2
    omega
  have hsdiff_le : (∑ i ∈ T \ S₁, |x i|) ≤ ∑ j ∈ S₁ \ T, |x j| := by
    by_cases hemp : T \ S₁ = ∅
    · rw [hemp, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    obtain ⟨i₀, hi₀, hmax⟩ :=
      Finset.exists_max_image (T \ S₁) (fun i ↦ |x i|) (Finset.nonempty_iff_ne_empty.mpr hemp)
    exact ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
      (nsmul_le_nsmul_left (abs_nonneg _) hsdiff_card)).trans
      (Finset.card_nsmul_le_sum (S₁ \ T) (fun j ↦ |x j|) |x i₀| fun j hj ↦
        Optimization.abs_le_abs_of_mem_topKSupport (K := s) (u := WithLp.toLp 2 x)
          (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hi₀).2)
  have hsum_on : vecL1NormOn T x ≤ vecL1NormOn S₁ x := by
    rw [vecL1NormOn_def, vecL1NormOn_def]
    have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T S₁) (f := fun i ↦ |x i|)).symm
    have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter S₁ T) (f := fun i ↦ |x i|)).symm
    rw [Finset.sdiff_union_inter] at h1 h2
    rw [Finset.inter_comm S₁ T] at h2
    linarith
  rw [vecL1Norm_sub_vecRestrict, vecL1NormCompl_def]
  rw [vecL1NormCompl_def] at hle1
  linarith [vecL1NormOn_add_vecL1NormCompl T x, vecL1NormOn_add_vecL1NormCompl S₁ x]

private lemma exists_block_partition_compl_topK {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} (heven : Even k) (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card n) (x : n → ℝ) :
    let S := Optimization.topKSupport n k (WithLp.toLp 2 x)
    ∃ L : List (Finset n),
      (∀ B ∈ L, B.card ≤ k) ∧
      vecRestrict Sᶜ x = (L.map fun B ↦ vecRestrict B x).sum ∧
      (L.map fun B ↦ vecL2Norm (vecRestrict B x)).sum ≤
        vecL1Norm (x - bestSparseApprox (k / 2) x) / Real.sqrt ((k / 2 : ℕ) : ℝ) := by
  obtain ⟨s, hk_eq⟩ := heven
  have hs_eq : k / 2 = s := by omega
  have hs_pos : 0 < s := by omega
  have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hsqrt_s : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_real
  let S : Finset n := Optimization.topKSupport n k (WithLp.toLp 2 x)
  have hS_card : S.card = k := Optimization.card_topKSupport_of_le hk_le (WithLp.toLp 2 x)
  obtain ⟨L, hL_sub, hL_disj, hL_cov, hL_sum⟩ := exists_block_partition_set hs_pos x Sᶜ
  refine ⟨L, fun B hB ↦ (hL_sub B hB).2.trans (by omega), ?_, ?_⟩
  · ext j
    rw [vecRestrict_list_sum_eq x L hL_disj j, vecRestrict_apply]
    change (if j ∈ Sᶜ then x j else 0) = if ∃ B ∈ L, j ∈ B then x j else 0
    by_cases hj : j ∈ Sᶜ
    · simp [hj, hL_cov j hj]
    · have hnot : ¬ ∃ B ∈ L, j ∈ B := fun ⟨B, hB, hjB⟩ ↦ hj ((hL_sub B hB).1 hjB)
      simp [hj, hnot]
  · let S₁ : Finset n := Optimization.topKSupport n s (WithLp.toLp 2 x)
    have hS₁_card : S₁.card = s :=
      Optimization.card_topKSupport_of_le (by omega) (WithLp.toLp 2 x)
    have hS₁_sub_S : S₁ ⊆ S := by
      intro i hiS₁
      dsimp only [S₁, S] at hiS₁ ⊢
      rw [Optimization.mem_topKSupport] at hiS₁ ⊢
      omega
    let S₂ : Finset n := S \ S₁
    have hS₂_card : S₂.card = s := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₁_sub_S, hS_card, hS₁_card]
      omega
    have hL_tot : (L.map fun B ↦ vecL2Norm (vecRestrict B x)).sum ≤
        (vecL1NormOn S₂ x + vecL1NormOn Sᶜ x) / Real.sqrt (s : ℝ) := by
      cases L with
      | nil =>
          simp only [List.map_nil, List.sum_nil]
          exact div_nonneg (add_nonneg (vecL1NormOn_nonneg _ _) (vecL1NormOn_nonneg _ _))
            hsqrt_s.le
      | cons B₁ rest =>
          have hB₁_sub : B₁ ⊆ Sᶜ := (hL_sub B₁ (List.mem_cons_self ..)).1
          have hB₁_card : B₁.card ≤ s := (hL_sub B₁ (List.mem_cons_self ..)).2
          have hB₁_le : vecL2Norm (vecRestrict B₁ x) ≤
              vecL1NormOn S₂ x / Real.sqrt (s : ℝ) :=
            vecL2Norm_vecRestrict_le_vecL1NormOn_div_sqrt hs_pos x hS₂_card hB₁_card
              fun i hi j hj ↦
                Optimization.abs_le_abs_of_mem_topKSupport (K := k) (u := WithLp.toLp 2 x)
                  (Finset.mem_sdiff.mp hi).1 (Finset.mem_compl.mp (hB₁_sub hj))
          rw [List.map_cons, List.sum_cons]
          rw [List.tail_cons] at hL_sum
          exact (add_le_add hB₁_le hL_sum).trans_eq (by rw [← add_div])
    have hS₁c_eq : vecL1NormOn S₂ x + vecL1NormOn Sᶜ x =
        vecL1Norm (x - vecRestrict S₁ x) := by
      have hdisj : Disjoint S₂ Sᶜ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_compl.mp hj2) (Finset.mem_sdiff.mp hj1).1
      have hunion : S₂ ∪ Sᶜ = S₁ᶜ := by
        ext j
        simp only [S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
        constructor
        · rintro (⟨_, hnj⟩ | hnj)
          · exact hnj
          · exact fun hj1 ↦ hnj (hS₁_sub_S hj1)
        · intro hnj
          by_cases hjS : j ∈ S
          · exact Or.inl ⟨hjS, hnj⟩
          · exact Or.inr hjS
      rw [vecL1NormOn_def, vecL1NormOn_def, ← Finset.sum_union hdisj, hunion,
        vecL1Norm_sub_vecRestrict, vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn_def]
    rw [hS₁c_eq] at hL_tot
    rw [hs_eq]
    exact hL_tot.trans
      (div_le_div_of_nonneg_right (vecL1Norm_sub_vecRestrict_topK_le (by omega) x) hsqrt_s.le)

/-- **Restricted isometry sparse approximation stability bound**: let $k \ge 2$ be an even
integer with $k \le |n|$ and suppose $A \in \mathbb{R}^{m \times n}$ satisfies the Restricted
Isometry Property of order $k$ with constant $\delta < 1$. Given $\tau > 0$, $\xi \ge 0$, and
$\nu \in \mathbb{R}^m$, if $x, x' \in \mathbb{R}^n$ satisfy
$$\|x_S - x'\|_2 \le \tau \|A x_{S^c} + \nu\|_2 + \xi$$
where $S$ is the top-$k$ magnitude support `Optimization.topKSupport n k (WithLp.toLp 2 x)` of $x$,
then
$$\|x - x'\|_2 \le \frac{1 + 2\sqrt{2}\tau}{\sqrt{k / 2}}\,\|x - x_{k/2}\|_1 +
2\tau\|\nu\|_2 + 2\xi,$$
where $x_{k/2} = \mathrm{bestSparseApprox}\,(k / 2)\,x$ denotes a best $(k / 2)$-term sparse
approximation of $x$. -/
theorem IsRestrictedIsometry.vecL2Norm_sub_le_of_vecRestrict_sub
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {k : ℕ} (heven : Even k) (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card n)
    {δ : ℝ} (hA : A.IsRestrictedIsometry k δ) (hδ : δ < 1)
    {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 ≤ ξ) (ν : m → ℝ)
    {x x' : n → ℝ}
    (hbound :
      vecL2Norm (vecRestrict (Optimization.topKSupport n k (WithLp.toLp 2 x)) x - x') ≤
        τ * vecL2Norm
          (A *ᵥ vecRestrict (Optimization.topKSupport n k (WithLp.toLp 2 x))ᶜ x + ν) +
          ξ) :
    vecL2Norm (x - x') ≤
      ((1 + 2 * Real.sqrt 2 * τ) / Real.sqrt ((k / 2 : ℕ) : ℝ)) *
          vecL1Norm (x - bestSparseApprox (k / 2) x) +
        2 * τ * vecL2Norm ν + 2 * ξ := by
  let S : Finset n := Optimization.topKSupport n k (WithLp.toLp 2 x)
  let err : ℝ := vecL1Norm (x - bestSparseApprox (k / 2) x)
  let sqK : ℝ := Real.sqrt ((k / 2 : ℕ) : ℝ)
  have herr_nonneg : 0 ≤ err := vecL1Norm_nonneg _
  -- Step 1: Partition `Sᶜ` into blocks of size `≤ k / 2` and bound `∑ ‖x_B‖₂`.
  obtain ⟨L, hL_card, hSCompl_eq, hL_sum⟩ :=
    exists_block_partition_compl_topK heven hk_pos hk_le x
  change vecRestrict Sᶜ x = (L.map fun B ↦ vecRestrict B x).sum at hSCompl_eq
  change (L.map fun B ↦ vecL2Norm (vecRestrict B x)).sum ≤ err / sqK at hL_sum
  -- Step 2: Bound `‖x_{Sᶜ}‖₂` and `‖A x_{Sᶜ}‖₂` via RIP of order `k`.
  have hSCompl_norm : vecL2Norm (vecRestrict Sᶜ x) ≤ err / sqK := by
    rw [hSCompl_eq]
    have h1 := vecL2Norm_list_sum_le (L.map fun B ↦ vecRestrict B x)
    rw [List.map_map] at h1
    exact h1.trans hL_sum
  have hASCompl_norm : vecL2Norm (A *ᵥ vecRestrict Sᶜ x) ≤ Real.sqrt 2 * (err / sqK) := by
    rw [hSCompl_eq]
    have hterm : ∀ B ∈ L,
        vecL2Norm (A *ᵥ vecRestrict B x) ≤ Real.sqrt 2 * vecL2Norm (vecRestrict B x) := by
      intro B hB
      have hspB : IsSparseVec k (vecRestrict B x) :=
        (isSparseVec_vecRestrict B x).mono (hL_card B hB)
      exact (hA.vecL2Norm_mulVec_le hspB).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (vecL2Norm_nonneg _))
    calc vecL2Norm (A *ᵥ (L.map fun B ↦ vecRestrict B x).sum)
      _ = vecL2Norm (L.map fun B ↦ A *ᵥ vecRestrict B x).sum := by
            change vecL2Norm (mulVecLin A (L.map fun B ↦ vecRestrict B x).sum) = _
            rw [map_list_sum (mulVecLin A), List.map_map]; rfl
      _ ≤ ((L.map fun B ↦ A *ᵥ vecRestrict B x).map vecL2Norm).sum := vecL2Norm_list_sum_le _
      _ = (L.map fun B ↦ vecL2Norm (A *ᵥ vecRestrict B x)).sum := by
            rw [List.map_map]; rfl
      _ ≤ (L.map fun B ↦ Real.sqrt 2 * vecL2Norm (vecRestrict B x)).sum :=
            List.sum_le_sum hterm
      _ = Real.sqrt 2 * (L.map fun B ↦ vecL2Norm (vecRestrict B x)).sum :=
            List.sum_map_mul_left L _ _
      _ ≤ Real.sqrt 2 * (err / sqK) :=
            mul_le_mul_of_nonneg_left hL_sum (Real.sqrt_nonneg 2)
  -- Step 3: Decompose `x - x' = (x_S - x') + x_{Sᶜ}` and combine with the assumed bound.
  have hsplit_x : x - x' = (vecRestrict S x - x') + vecRestrict Sᶜ x := by
    have h := vecRestrict_add_compl S x
    calc x - x' = (vecRestrict S x + vecRestrict Sᶜ x) - x' := by rw [h]
      _ = (vecRestrict S x - x') + vecRestrict Sᶜ x := by abel
  calc vecL2Norm (x - x')
    _ ≤ vecL2Norm (vecRestrict S x - x') + vecL2Norm (vecRestrict Sᶜ x) := by
        rw [hsplit_x]; exact vecL2Norm_add_le _ _
    _ ≤ (τ * vecL2Norm (A *ᵥ vecRestrict Sᶜ x + ν) + ξ) + err / sqK :=
        add_le_add hbound hSCompl_norm
    _ ≤ (τ * (vecL2Norm (A *ᵥ vecRestrict Sᶜ x) + vecL2Norm ν) + ξ) + err / sqK := by
        gcongr; exact vecL2Norm_add_le _ _
    _ ≤ (τ * (Real.sqrt 2 * (err / sqK) + vecL2Norm ν) + ξ) + err / sqK := by
        gcongr
    _ = ((1 + Real.sqrt 2 * τ) / sqK) * err + τ * vecL2Norm ν + ξ := by
        ring
    _ ≤ ((1 + 2 * Real.sqrt 2 * τ) / sqK) * err + 2 * τ * vecL2Norm ν + 2 * ξ := by
        have h1 : ((1 + Real.sqrt 2 * τ) / sqK) * err ≤
            ((1 + 2 * Real.sqrt 2 * τ) / sqK) * err := by
          gcongr; linarith [Real.sqrt_nonneg 2]
        have h2 : τ * vecL2Norm ν ≤ 2 * τ * vecL2Norm ν :=
          mul_le_mul_of_nonneg_right (by linarith) (vecL2Norm_nonneg ν)
        linarith

-- Concrete non-degenerate intended-domain witness for
-- `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_sub_le_of_vecRestrict_sub` on `ℝ^{3 × 4}`
-- using `PaperLib.Matrix.augmentedIdentityDesign 3` with `k = 2`, `δ = 1 / √3 ∈ (0, 1)`, a
-- non-2-sparse signal `x` having strictly positive 1-term `ℓ₁` approximation error, and
-- nonzero noise `ν ≠ 0`.
private theorem exists_sparseStability_witness :
    ∃ (A : Matrix (Fin 3) (Fin 4) ℝ) (k : ℕ) (δ τ ξ : ℝ) (ν : Fin 3 → ℝ)
      (x x' : Fin 4 → ℝ),
      Even k ∧ 0 < k ∧ k ≤ Fintype.card (Fin 4) ∧
      A.IsRestrictedIsometry k δ ∧ 0 < δ ∧ δ < 1 ∧
      0 < τ ∧ 0 ≤ ξ ∧
      ¬ IsSparseVec k x ∧
      0 < vecL1Norm (x - bestSparseApprox (k / 2) x) ∧
      ν ≠ 0 ∧
      vecL2Norm (vecRestrict (Optimization.topKSupport (Fin 4) k (WithLp.toLp 2 x)) x - x') ≤
        τ * vecL2Norm
          (A *ᵥ vecRestrict (Optimization.topKSupport (Fin 4) k (WithLp.toLp 2 x))ᶜ x + ν) +
          ξ ∧
      vecL2Norm (x - x') ≤
        ((1 + 2 * Real.sqrt 2 * τ) / Real.sqrt ((k / 2 : ℕ) : ℝ)) *
            vecL1Norm (x - bestSparseApprox (k / 2) x) +
          2 * τ * vecL2Norm ν + 2 * ξ := by
  let A : Matrix (Fin 3) (Fin 4) ℝ := augmentedIdentityDesign 3
  let k : ℕ := 2
  let δ : ℝ := 1 / Real.sqrt 3
  let τ : ℝ := 1
  let ξ : ℝ := 1 / 4
  let ν : Fin 3 → ℝ := ![1, 0, 0]
  let x : Fin 4 → ℝ := ![4, 3, 2, 1]
  let S : Finset (Fin 4) := Optimization.topKSupport (Fin 4) k (WithLp.toLp 2 x)
  let x' : Fin 4 → ℝ := vecRestrict S x + ![1 / 4, 0, 0, 0]
  have heven : Even k := ⟨1, rfl⟩
  have hk_pos : 0 < k := by decide
  have hk_le : k ≤ Fintype.card (Fin 4) := by decide
  have hA : A.IsRestrictedIsometry k δ := by
    convert isRestrictedIsometry_augmentedIdentityDesign
      (m := 3) (s := 2) (by decide) (by decide) using 1
    norm_num [δ]
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_one (by linarith)).mpr hsqrt3
  have hτ : 0 < τ := zero_lt_one
  have hξ : 0 ≤ ξ := by norm_num
  have hx_not_sparse : ¬ IsSparseVec k x := by
    rw [isSparseVec_iff_card_sparseSupport_le]
    have hsup : sparseSupport x = Finset.univ := by
      ext i
      fin_cases i <;> simp [x]
    rw [hsup, Finset.card_univ, Fintype.card_fin]
    omega
  have herr_pos : 0 < vecL1Norm (x - bestSparseApprox (k / 2) x) := by
    rcases lt_or_eq_of_le (vecL1Norm_nonneg (x - bestSparseApprox (k / 2) x)) with
      hpos | heq
    · exact hpos
    · exfalso
      apply hx_not_sparse
      have hx_eq : x = bestSparseApprox (k / 2) x :=
        sub_eq_zero.mp (vecL1Norm_eq_zero_iff.mp heq.symm)
      rw [hx_eq]
      exact (isSparseVec_bestSparseApprox (k / 2) x).mono (by decide)
  have hν : ν ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [ν] at h0
  have hbound :
      vecL2Norm (vecRestrict (Optimization.topKSupport (Fin 4) k (WithLp.toLp 2 x)) x - x') ≤
        τ * vecL2Norm
          (A *ᵥ vecRestrict (Optimization.topKSupport (Fin 4) k (WithLp.toLp 2 x))ᶜ x + ν) +
          ξ := by
    change vecL2Norm (vecRestrict S x - x') ≤
      τ * vecL2Norm (A *ᵥ vecRestrict Sᶜ x + ν) + ξ
    have hdiff : vecRestrict S x - x' = -![1 / 4, 0, 0, 0] := by
      simp [x']
    have hnorm_diff : vecL2Norm (vecRestrict S x - x') = 1 / 4 := by
      rw [hdiff, vecL2Norm_neg, vecL2Norm_def]
      have hsq : vecL2NormSq (![1 / 4, 0, 0, 0] : Fin 4 → ℝ) = (1 / 4) ^ 2 := by
        rw [vecL2NormSq_def, Fin.sum_univ_four]
        norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hnonneg : 0 ≤ vecL2Norm (A *ᵥ vecRestrict Sᶜ x + ν) := vecL2Norm_nonneg _
    dsimp only [τ, ξ]
    linarith
  have hstab := IsRestrictedIsometry.vecL2Norm_sub_le_of_vecRestrict_sub
    heven hk_pos hk_le hA hδ_lt hτ hξ ν hbound
  exact ⟨A, k, δ, τ, ξ, ν, x, x', heven, hk_pos, hk_le, hA, hδ_pos, hδ_lt, hτ, hξ,
    hx_not_sparse, herr_pos, hν, hbound, hstab⟩

end PaperLib.Matrix
