module

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import PaperLib.Statistics.HighDimensional.SubgaussianCovariance

import PaperLib.Statistics.HighDimensional.RestrictedIsometry
import PaperLib.Statistics.HighDimensional.SparsePacking

/-!
# Deterministic Sparse-Eigenvalue Reduction and Sub-Gaussian Restricted Eigenvalue Theorem

This module establishes the deterministic reduction from sparse eigenvalues to the restricted
eigenvalue (RE) condition of Bickel–Ritov–Tsybakov (2009) and Rudelson–Zhou (2013), together with
high-probability RE certification for random design matrices with independent sub-Gaussian rows:

1. **Deterministic block-sorting reduction
   (`HasRestrictedEigenvalue Matrix.of_sparseEigenvalues`)**:
   If $A \in \mathbb{R}^{M \times J}$ satisfies lower sparse eigenvalue bound $\gamma > 0$ on
   $(|S| + m_0)$-sparse vectors and upper sparse eigenvalue bound $\Lambda > 0$ on $m_0$-sparse
   vectors with $36 \Lambda |S| \le \gamma m_0$ and $m_0 \ge 1$, then $A$ satisfies the restricted
   eigenvalue condition `HasRestrictedEigenvalue Matrix A S 3 (γ / 8)`.
2. **Population second-moment spectral bound
   (`ProbabilityTheory.dotProduct_popSecondMoment_le_of_isSubgaussianTailVec`,
   `ProbabilityTheory.IsSubgaussianTailVec.dotProduct_popSecondMoment_le`)**:
   Any family of sub-Gaussian tail vectors with parameter $K > 0$ has population second-moment
   quadratic form bounded above by $2 K^2 \|u\|_2^2$.
3. **Sub-Gaussian empirical restricted eigenvalue theorem
   (`ProbabilityTheory.subgaussian_hasRestrictedEigenvalue_prob_ge`)**:
   For $n$ independent $K$-sub-Gaussian rows in $\mathbb{R}^m$ whose population second moment
   $\Sigma_\mu$ has $k$-sparse minimum eigenvalue at least $\lambda_0 > 0$ where
   $m_0 = \max\{1, \lceil 144 (2 K^2 / \lambda_0) s \rceil\}$ and $k = \min(m, s + m_0)$,
   sample size $n \ge 864^2 \cdot 64 (K^4 / \lambda_0^2)(k \log(e m / k) + \log(2 / \delta))$
   guarantees uniform restricted eigenvalue constant $\lambda_0 / 16$ at cone aperture
   $\alpha = 3$ over all $|S| \le s$ with probability at least $1 - \delta$.
4. **Constructive non-vacuity witnesses on `Fin 2`**:
   Deterministic Hadamard vs. overparameterized design witness
   (`Matrix.exists_hasRestrictedEigenvalue_of_sparseEigenvalues_and_not_fin2`) and i.i.d.
   Rademacher design witness
   (`ProbabilityTheory.exists_subgaussian_hasRestrictedEigenvalue_witness_fin2`).

## Main declarations

- `HasRestrictedEigenvalue Matrix.of_sparseEigenvalues`
- `Matrix.exists_hasRestrictedEigenvalue_of_sparseEigenvalues_and_not_fin2`
- `ProbabilityTheory.dotProduct_popSecondMoment_le_of_isSubgaussianTailVec`
- `ProbabilityTheory.IsSubgaussianTailVec.dotProduct_popSecondMoment_le`
- `ProbabilityTheory.subgaussian_hasRestrictedEigenvalue_prob_ge`
- `ProbabilityTheory.exists_subgaussian_hasRestrictedEigenvalue_witness_fin2`
-/

public section

open MeasureTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory

/-! ### 1. Deterministic Sparse-Eigenvalue Reduction to Restricted Eigenvalues -/

namespace Matrix

open PaperLib.Matrix

section BlockSortingHelpers

private lemma exists_top_subset_finset {J : Type*} [DecidableEq J] (s : ℕ) (h : J → ℝ)
    (R : Finset J) :
    ∃ B : Finset J, B ⊆ R ∧ B.card = min s R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |h j| ≤ |h i| := by
  classical
  have hex : ∃ B : Finset J, B ⊆ R ∧ B.card = min s R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |h j| ≤ |h i| := by
    induction hcard : R.card using Nat.strong_induction_on generalizing R s with
    | ind n ih =>
        by_cases hs0 : s = 0
        · exact ⟨∅, Finset.empty_subset R, by simp [hs0],
            fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
        by_cases hR : R = ∅
        · subst hR
          simp only [Finset.card_empty] at hcard
          exact ⟨∅, Finset.Subset.rfl, by simp [← hcard],
            fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
        obtain ⟨i₀, hi₀R, hi₀max⟩ := Finset.exists_max_image R (fun j ↦ |h j|)
          (Finset.nonempty_iff_ne_empty.mpr hR)
        set R' : Finset J := R.erase i₀
        have hR'_card : R'.card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hi₀R
        obtain ⟨B', hB'_sub, hB'_card, hB'_max⟩ := ih R'.card hR'_card (s - 1) R' rfl
        have hi₀_not_B' : i₀ ∉ B' := fun hm ↦ (Finset.mem_erase.mp (hB'_sub hm)).1 rfl
        refine ⟨insert i₀ B', Finset.insert_subset hi₀R (hB'_sub.trans (Finset.erase_subset _ _)),
          ?_, fun i hi j hj ↦ ?_⟩
        · rw [Finset.card_insert_of_notMem hi₀_not_B', hB'_card,
            Finset.card_erase_of_mem hi₀R]
          omega
        · rcases Finset.mem_sdiff.mp hj with ⟨hjR, hj_not⟩
          have hj_ne : j ≠ i₀ := fun hjeq ↦ hj_not (hjeq ▸ Finset.mem_insert_self i₀ B')
          have hjR' : j ∈ R' := Finset.mem_erase.mpr ⟨hj_ne, hjR⟩
          have hj_not_B' : j ∉ B' := fun hm ↦ hj_not (Finset.mem_insert_of_mem hm)
          rcases Finset.mem_insert.mp hi with rfl | hiB'
          · exact hi₀max j hjR
          · exact hB'_max i hiB' j (Finset.mem_sdiff.mpr ⟨hjR', hj_not_B'⟩)
  exact hex

private lemma exists_decreasing_block_list {J : Type*} [Fintype J] [DecidableEq J] {m₀ : ℕ}
    (hm₀ : 0 < m₀) (h : J → ℝ) (R : Finset J) :
    ∃ L : List (Finset J),
      (∀ B ∈ L, B ⊆ R ∧ B.card ≤ m₀) ∧
      L.Pairwise Disjoint ∧
      (∀ j ∈ R, ∃ B ∈ L, j ∈ B) ∧
      (L.tail.map fun B ↦ vecL2Norm (vecRestrict B h)).sum ≤
        vecL1NormOn R h / Real.sqrt m₀ := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind k ih =>
      by_cases hR : R = ∅
      · subst hR
        exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp⟩
      by_cases hle : R.card ≤ m₀
      · refine ⟨[R], fun B hB ↦ ?_, List.pairwise_singleton _ _,
          fun j hj ↦ ⟨R, by simp, hj⟩,
          div_nonneg (vecL1NormOn_nonneg R h) (Real.sqrt_nonneg _)⟩
        rw [List.mem_singleton.mp hB]; exact ⟨Finset.Subset.rfl, hle⟩
      have hlt : m₀ < R.card := Nat.lt_of_not_ge hle
      obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_max⟩ := exists_top_subset_finset m₀ h R
      have hB₁_eq : B₁.card = m₀ := by rw [hB₁_card, min_eq_left hlt.le]
      set R' : Finset J := R \ B₁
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
          have hB₂_card : B₂.card ≤ m₀ := (hL'_sub B₂ (List.mem_cons_self ..)).2
          have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
          have hB₂_le : vecL2Norm (vecRestrict B₂ h) ≤ vecL1NormOn B₁ h / Real.sqrt m₀ := by
            have hpt : ∀ j ∈ B₂, |h j| ≤ vecL1NormOn B₁ h / m₀ := fun j hj ↦ by
              rw [le_div_iff₀ hm₀_pos]
              have hsum := Finset.card_nsmul_le_sum B₁ (fun i ↦ |h i|) |h j| fun i hi ↦
                hB₁_max i hi j (hB₂_sub hj)
              simp only [nsmul_eq_mul, hB₁_eq] at hsum; rw [vecL1NormOn_def]; linarith
            have hsq : vecL2NormSq (vecRestrict B₂ h) ≤
                (vecL1NormOn B₁ h / Real.sqrt m₀) ^ 2 := by
              rw [vecL2NormSq_vecRestrict, div_pow, Real.sq_sqrt hm₀_pos.le]
              calc ∑ j ∈ B₂, h j ^ 2
                _ ≤ ∑ _j ∈ B₂, (vecL1NormOn B₁ h / m₀) ^ 2 :=
                    Finset.sum_le_sum fun j hj ↦ by
                      rw [← sq_abs (h j)]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
                _ = B₂.card * (vecL1NormOn B₁ h / m₀) ^ 2 := by simp
                _ ≤ m₀ * (vecL1NormOn B₁ h / m₀) ^ 2 :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB₂_card) (sq_nonneg _)
                _ = (vecL1NormOn B₁ h) ^ 2 / m₀ := by field_simp [hm₀_pos.ne']
            rw [vecL2Norm_def]
            exact (Real.sqrt_le_sqrt hsq).trans_eq
              (Real.sqrt_sq (div_nonneg (vecL1NormOn_nonneg B₁ h) (Real.sqrt_nonneg _)))
          refine ⟨B₁ :: B₂ :: rest, ?_, ?_, ?_, ?_⟩
          · intro B hB; rcases List.mem_cons.mp hB with rfl | hB'
            · exact ⟨hB₁_sub, hB₁_eq.le⟩
            · exact ⟨(hL'_sub B hB').1.trans Finset.sdiff_subset, (hL'_sub B hB').2⟩
          · refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, hL'_disj⟩
            exact Finset.disjoint_left.mpr fun j hjB₁ hjB ↦
              (Finset.mem_sdiff.mp ((hL'_sub B hB).1 hjB)).2 hjB₁
          · intro j hj; by_cases hjB₁ : j ∈ B₁
            · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
            · obtain ⟨B, hB, hjB⟩ := hL'_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
              exact ⟨B, List.mem_cons_of_mem _ hB, hjB⟩
          · have hsplit : vecL1NormOn B₁ h + vecL1NormOn R' h = vecL1NormOn R h := by
              rw [vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def,
                ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
            rw [List.tail_cons, List.map_cons, List.sum_cons]
            rw [List.tail_cons] at hL'_sum
            exact (add_le_add hB₂_le hL'_sum).trans_eq (by rw [← add_div, hsplit])

private lemma vecRestrict_list_sum_apply {J : Type*} [DecidableEq J] (h : J → ℝ) :
    ∀ L : List (Finset J), L.Pairwise Disjoint → ∀ j : J,
      (L.map (fun B ↦ vecRestrict B h)).sum j = if ∃ B ∈ L, j ∈ B then h j else 0
  | [], _, j => by simp
  | B :: rest, hpair, j => by
      rw [List.pairwise_cons] at hpair
      rw [List.map_cons, List.sum_cons, Pi.add_apply, vecRestrict_apply,
        vecRestrict_list_sum_apply h rest hpair.2 j]
      by_cases hjB : j ∈ B
      · have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
          Finset.disjoint_left.mp (hpair.1 B' hB') hjB hjB'
        simp [hjB, hnot]
      · simp [hjB]

private lemma vecL2NormSq_disjoint_add {J : Type*} [Fintype J] {u v : J → ℝ}
    (hdisj : ∀ j : J, u j = 0 ∨ v j = 0) :
    vecL2NormSq (u + v) = vecL2NormSq u + vecL2NormSq v := by
  rw [vecL2NormSq_def, vecL2NormSq_def, vecL2NormSq_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hdisj j with h | h <;> simp [h]

private lemma vecL2NormSq_list_sum_disjoint {J : Type*} [Fintype J] [DecidableEq J]
    (h : J → ℝ) :
    ∀ L : List (Finset J), L.Pairwise Disjoint →
      vecL2NormSq (L.map fun B ↦ vecRestrict B h).sum =
        (L.map fun B ↦ vecL2NormSq (vecRestrict B h)).sum
  | [], _ => by simp
  | B :: rest, hpair => by
      rw [List.pairwise_cons] at hpair
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        vecL2NormSq_disjoint_add, vecL2NormSq_list_sum_disjoint h rest hpair.2]
      intro j
      by_cases hjB : j ∈ B
      · right
        rw [vecRestrict_list_sum_apply h rest hpair.2 j]
        have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
          Finset.disjoint_left.mp (hpair.1 B' hB') hjB hjB'
        simp [hnot]
      · left; simp [hjB]

private lemma list_sum_sq_le_sq_sum :
    ∀ xs : List ℝ, (∀ x ∈ xs, 0 ≤ x) → (xs.map (· ^ 2)).sum ≤ xs.sum ^ 2
  | [], _ => by simp
  | x :: xs, hnn => by
      have hx : 0 ≤ x := hnn x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ hnn y (List.mem_cons_of_mem _ hy)
      have hsum : 0 ≤ xs.sum := List.sum_nonneg hxs
      rw [List.map_cons, List.sum_cons, List.sum_cons]
      have ih := list_sum_sq_le_sq_sum xs hxs
      nlinarith

private lemma mulVec_list_sum {M J : Type*} [Fintype J]
    (A : Matrix M J ℝ) (L : List (J → ℝ)) : A *ᵥ L.sum = (L.map (A *ᵥ ·)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => rw [List.sum_cons, mulVec_add, ih, List.map_cons, List.sum_cons]

private lemma designNorm_list_sum_le {M J : Type*} [Fintype M] [Fintype J] [Nonempty M]
    (A : Matrix M J ℝ) :
    ∀ L : List (J → ℝ),
      Real.sqrt (designNormSq A L.sum) ≤ (L.map fun v ↦ Real.sqrt (designNormSq A v)).sum
  | [] => by simp
  | v :: vs => by
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      have htri : Real.sqrt (designNormSq A (v + vs.sum)) ≤
          Real.sqrt (designNormSq A v) + Real.sqrt (designNormSq A vs.sum) := by
        have hM_pos : (0 : ℝ) < Real.sqrt (Fintype.card M) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
        have hsqrt_eq : ∀ u : J → ℝ,
            Real.sqrt (designNormSq A u) =
              (Real.sqrt (Fintype.card M))⁻¹ * vecL2Norm (A *ᵥ u) := fun u ↦ by
          rw [designNormSq_def, one_div, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
            Real.sqrt_inv, ← vecL2NormSq_def, vecL2Norm_def]
        rw [hsqrt_eq, hsqrt_eq, hsqrt_eq, ← mul_add, mulVec_add]
        exact mul_le_mul_of_nonneg_left (vecL2Norm_add_le _ _) (inv_nonneg.mpr hM_pos.le)
      exact htri.trans (add_le_add le_rfl (designNorm_list_sum_le A vs))

private lemma block_tail_decomposition {J : Type*} [Fintype J] [DecidableEq J]
    {m₀ : ℕ} (hm₀ : 0 < m₀) (S : Finset J) (Δ : J → ℝ) :
    ∃ (T₁ : Finset J) (tail : List (Finset J)),
      Disjoint S T₁ ∧ T₁.card ≤ m₀ ∧
      (∀ B ∈ tail, B.card ≤ m₀ ∧ Disjoint S B ∧ Disjoint T₁ B) ∧
      tail.Pairwise Disjoint ∧
      Δ = vecRestrict (S ∪ T₁) Δ + (tail.map fun B ↦ vecRestrict B Δ).sum ∧
      (tail.map fun B ↦ vecL2Norm (vecRestrict B Δ)).sum ≤
        vecL1NormCompl S Δ / Real.sqrt m₀ := by
  obtain ⟨L, hL_sub, hL_disj, hL_cov, hL_sum⟩ := exists_decreasing_block_list hm₀ Δ Sᶜ
  set T₁ : Finset J := L.headD ∅
  set tail : List (Finset J) := L.tail
  have hT₁_sub : T₁ ⊆ Sᶜ := by
    cases L with
    | nil => exact Finset.empty_subset _
    | cons B _ => exact (hL_sub B (List.mem_cons_self ..)).1
  have hT₁_card : T₁.card ≤ m₀ := by
    cases L with
    | nil => simp [T₁]
    | cons B _ => exact (hL_sub B (List.mem_cons_self ..)).2
  have hdisj01 : Disjoint S T₁ :=
    Finset.disjoint_right.mpr fun j hj₁ ↦ Finset.mem_compl.mp (hT₁_sub hj₁)
  refine ⟨T₁, tail, hdisj01, hT₁_card, ?_, ?_, ?_, ?_⟩
  · intro B hB; cases L with
    | nil => exact (List.not_mem_nil hB).elim
    | cons _ _ =>
        simp only [tail, List.tail_cons] at hB
        have hB' := hL_sub B (List.mem_cons_of_mem _ hB)
        exact ⟨hB'.2, Finset.disjoint_right.mpr fun j hj ↦ Finset.mem_compl.mp (hB'.1 hj),
          (List.pairwise_cons.mp hL_disj).1 B hB⟩
  · cases L with
    | nil => exact List.Pairwise.nil
    | cons _ _ => exact (List.pairwise_cons.mp hL_disj).2
  · have hL_eq : vecRestrict Sᶜ Δ = (L.map fun B ↦ vecRestrict B Δ).sum := by
      ext j; rw [vecRestrict_list_sum_apply Δ L hL_disj j, vecRestrict_apply]
      by_cases hj : j ∈ Sᶜ
      · simp [hj, hL_cov j hj]
      · have hnot : ¬ ∃ B ∈ L, j ∈ B := fun ⟨B, hB, hjB⟩ ↦ hj ((hL_sub B hB).1 hjB)
        simp [hj, hnot]
    have hsplit : vecRestrict (S ∪ T₁) Δ = vecRestrict S Δ + vecRestrict T₁ Δ := by
      ext j; by_cases hj0 : j ∈ S <;> by_cases hj1 : j ∈ T₁
      · exact (Finset.disjoint_left.mp hdisj01 hj0 hj1).elim
      · simp [hj0, hj1]
      · simp [hj0, hj1]
      · simp [hj0, hj1]
    have hht : (L.map fun B ↦ vecRestrict B Δ).sum =
        vecRestrict T₁ Δ + (tail.map fun B ↦ vecRestrict B Δ).sum := by
      cases L <;> simp [T₁, tail]
    calc Δ = vecRestrict S Δ + vecRestrict Sᶜ Δ := (vecRestrict_add_compl S Δ).symm
      _ = vecRestrict S Δ + (vecRestrict T₁ Δ + (tail.map fun B ↦ vecRestrict B Δ).sum) := by
          rw [hL_eq, hht]
      _ = vecRestrict (S ∪ T₁) Δ + (tail.map fun B ↦ vecRestrict B Δ).sum := by
          rw [hsplit, add_assoc]
  · rwa [vecL1NormCompl_eq_vecL1NormOn_compl]

end BlockSortingHelpers

section SparseEigenvalueReduction

/-- **Deterministic sparse-eigenvalue reduction to the restricted eigenvalue condition**
(Bickel–Ritov–Tsybakov 2009, Lemma 4.1; Rudelson–Zhou 2013, Theorem 1):
if $A \in \mathbb{R}^{M \times J}$ satisfies lower sparse eigenvalue $\gamma > 0$ on
$(|S| + m_0)$-sparse vectors and upper sparse eigenvalue $\Lambda > 0$ on $m_0$-sparse vectors
with $36 \Lambda |S| \le \gamma m_0$ and $m_0 \ge 1$, then $A$ satisfies
`HasRestrictedEigenvalue Matrix A S 3 (γ / 8)`. -/
theorem HasRestrictedEigenvalue.of_sparseEigenvalues
    {M J : Type*} [Fintype M] [Fintype J] {A : Matrix M J ℝ}
    {γ Λ : ℝ} (hγ : 0 < γ) (hΛ : 0 < Λ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {S : Finset J} (hcond : 36 * Λ * (S.card : ℝ) ≤ γ * (m₀ : ℝ))
    (hlower : ∀ T : Finset J, T.card ≤ S.card + m₀ → ∀ v : J → ℝ, (∀ j ∉ T, v j = 0) →
      γ * vecL2NormSq v ≤ designNormSq A v)
    (hupper : ∀ T : Finset J, T.card ≤ m₀ → ∀ w : J → ℝ, (∀ j ∉ T, w j = 0) →
      designNormSq A w ≤ Λ * vecL2NormSq w) :
    HasRestrictedEigenvalue A S 3 (γ / 8) := by
  classical
  intro Δ hΔ
  by_cases hS_empty : S = ∅
  · subst hS_empty
    have hcone := mem_compatibilityCone_iff.mp hΔ
    rw [vecL1NormOn_empty, mul_zero, vecL1NormCompl_empty] at hcone
    have hΔ0 : Δ = 0 := vecL1Norm_eq_zero_iff.mp (le_antisymm hcone (vecL1Norm_nonneg Δ))
    simp [hΔ0]
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  have hM_ne : Nonempty M := by
    by_contra hM_not
    have hM_empty : IsEmpty M := not_nonempty_iff.mp hM_not
    obtain ⟨j₀, hj₀⟩ := hS_ne
    let e : J → ℝ := fun j ↦ if j = j₀ then 1 else 0
    have he_supp : ∀ j ∉ ({j₀} : Finset J), e j = 0 := fun j hj ↦ by
      simp [e, Finset.notMem_singleton.mp hj]
    have he_card : ({j₀} : Finset J).card ≤ S.card + m₀ := by simp; omega
    have he_l2 : vecL2NormSq e = 1 := by simp [vecL2NormSq_def, e]
    have he_des : designNormSq A e = 0 := by simp [designNormSq_def, Fintype.card_eq_zero]
    have hlow := hlower {j₀} he_card e he_supp
    rw [he_l2, he_des, mul_one] at hlow
    linarith
  have hγ_le_Λ : γ ≤ Λ := by
    obtain ⟨j₀, hj₀⟩ := hS_ne
    let e : J → ℝ := fun j ↦ if j = j₀ then 1 else 0
    have he_supp : ∀ j ∉ ({j₀} : Finset J), e j = 0 := fun j hj ↦ by
      simp [e, Finset.notMem_singleton.mp hj]
    have he_l2 : vecL2NormSq e = 1 := by simp [vecL2NormSq_def, e]
    have h1 := hlower {j₀} (by simp; omega) e he_supp
    have h2 := hupper {j₀} (by simp; omega) e he_supp
    rw [he_l2, mul_one] at h1 h2
    linarith
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hsm₀_le : (S.card : ℝ) / (m₀ : ℝ) ≤ 1 / 36 := by
    rw [div_le_div_iff₀ hm₀_pos (by norm_num : (0 : ℝ) < 36)]
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  obtain ⟨T₁, tail, hdisj01, hT₁_card, htail_props, htail_disj, hdecomp, hL_sum⟩ :=
    block_tail_decomposition hm₀ S Δ
  set Δ₀ : J → ℝ := vecRestrict (S ∪ T₁) Δ
  set Δ_tail : J → ℝ := (tail.map fun B ↦ vecRestrict B Δ).sum
  set R : ℝ := (tail.map fun B ↦ vecL2Norm (vecRestrict B Δ)).sum
  have hR_nonneg : 0 ≤ R := List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact vecL2Norm_nonneg _
  have hΔ₀_le_norm : vecL2Norm (vecRestrict S Δ) ≤ vecL2Norm Δ₀ := by
    rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ ↦ sq_nonneg _)
  have hR_bound : R ≤ 3 * Real.sqrt ((S.card : ℝ) / (m₀ : ℝ)) * vecL2Norm Δ₀ := by
    have hcone : vecL1NormCompl S Δ ≤ 3 * vecL1NormOn S Δ := mem_compatibilityCone_iff.mp hΔ
    have hcs : vecL1NormOn S Δ ≤ Real.sqrt S.card * vecL2Norm (vecRestrict S Δ) := by
      simpa only [vecL1NormOn_vecRestrict] using
        vecL1NormOn_le_sqrt_card_mul_vecL2Norm S (vecRestrict S Δ)
    have hcs' : vecL1NormOn S Δ ≤ Real.sqrt S.card * vecL2Norm Δ₀ :=
      hcs.trans (mul_le_mul_of_nonneg_left hΔ₀_le_norm (Real.sqrt_nonneg _))
    calc R
      _ ≤ vecL1NormCompl S Δ / Real.sqrt m₀ := hL_sum
      _ ≤ (3 * (Real.sqrt S.card * vecL2Norm Δ₀)) / Real.sqrt m₀ :=
          div_le_div_of_nonneg_right (hcone.trans (mul_le_mul_of_nonneg_left hcs' (by norm_num)))
            (Real.sqrt_nonneg _)
      _ = 3 * (Real.sqrt S.card / Real.sqrt m₀) * vecL2Norm Δ₀ := by ring
      _ = 3 * Real.sqrt ((S.card : ℝ) / (m₀ : ℝ)) * vecL2Norm Δ₀ := by
          rw [Real.sqrt_div (Nat.cast_nonneg _)]
  have hR_half : R ≤ (1 / 2) * vecL2Norm Δ₀ := by
    have hsqrt_le : Real.sqrt ((S.card : ℝ) / (m₀ : ℝ)) ≤ 1 / 6 := by
      calc Real.sqrt ((S.card : ℝ) / (m₀ : ℝ))
        _ ≤ Real.sqrt (1 / 36) := Real.sqrt_le_sqrt hsm₀_le
        _ = 1 / 6 := by
            rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hR_bound.trans (mul_le_mul_of_nonneg_right (by linarith) (vecL2Norm_nonneg _))
  have hΛR_le : Real.sqrt Λ * R ≤ (Real.sqrt γ / 2) * vecL2Norm Δ₀ := by
    have hprod_le : Λ * ((S.card : ℝ) / (m₀ : ℝ)) ≤ γ / 36 := by
      rw [mul_div_assoc', div_le_div_iff₀ hm₀_pos (by norm_num : (0 : ℝ) < 36)]
      linarith
    have hsqrt_prod : Real.sqrt Λ * Real.sqrt ((S.card : ℝ) / (m₀ : ℝ)) ≤ Real.sqrt γ / 6 := by
      rw [← Real.sqrt_mul hΛ.le, show Real.sqrt γ / 6 = Real.sqrt (γ / 36) by
        rw [Real.sqrt_div hγ.le,
          show Real.sqrt 36 = 6 by
            rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]]
      exact Real.sqrt_le_sqrt hprod_le
    calc Real.sqrt Λ * R
      _ ≤ Real.sqrt Λ * (3 * Real.sqrt ((S.card : ℝ) / (m₀ : ℝ)) * vecL2Norm Δ₀) :=
          mul_le_mul_of_nonneg_left hR_bound (Real.sqrt_nonneg _)
      _ = 3 * (Real.sqrt Λ * Real.sqrt ((S.card : ℝ) / (m₀ : ℝ))) * vecL2Norm Δ₀ := by ring
      _ ≤ 3 * (Real.sqrt γ / 6) * vecL2Norm Δ₀ :=
          mul_le_mul_of_nonneg_right (by linarith) (vecL2Norm_nonneg _)
      _ = (Real.sqrt γ / 2) * vecL2Norm Δ₀ := by ring
  have hdes_Δ₀ : Real.sqrt γ * vecL2Norm Δ₀ ≤ Real.sqrt (designNormSq A Δ₀) := by
    have hST₁_card : (S ∪ T₁).card ≤ S.card + m₀ := by
      rw [Finset.card_union_of_disjoint hdisj01]; omega
    have hlow := hlower (S ∪ T₁) hST₁_card Δ₀ (fun j hj ↦ by simp [Δ₀, hj])
    rw [vecL2Norm_def, ← Real.sqrt_mul hγ.le]
    exact Real.sqrt_le_sqrt hlow
  have hdes_tail : Real.sqrt (designNormSq A Δ_tail) ≤ Real.sqrt Λ * R := by
    have h1 : Real.sqrt (designNormSq A Δ_tail) ≤
        (tail.map fun B ↦ Real.sqrt (designNormSq A (vecRestrict B Δ))).sum := by
      simpa only [Δ_tail, List.map_map, Function.comp_def] using
        designNorm_list_sum_le A (tail.map fun B ↦ vecRestrict B Δ)
    have hlist : ∀ (xs : List (Finset J)),
        (∀ B ∈ xs, B.card ≤ m₀) →
        (xs.map fun B ↦ Real.sqrt (designNormSq A (vecRestrict B Δ))).sum ≤
          Real.sqrt Λ * (xs.map fun B ↦ vecL2Norm (vecRestrict B Δ)).sum := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons B rest ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
          have hB_up : Real.sqrt (designNormSq A (vecRestrict B Δ)) ≤
              Real.sqrt Λ * vecL2Norm (vecRestrict B Δ) := by
            rw [vecL2Norm_def, ← Real.sqrt_mul hΛ.le]
            exact Real.sqrt_le_sqrt (hupper B (hxs B (List.mem_cons_self ..)) _
              (fun j hj ↦ by simp [hj]))
          exact add_le_add hB_up (ih fun B' hB' ↦ hxs B' (List.mem_cons_of_mem _ hB'))
    exact h1.trans (hlist tail fun B hB ↦ (htail_props B hB).1)
  have hdes_Δ : (Real.sqrt γ / 2) * vecL2Norm Δ₀ ≤ Real.sqrt (designNormSq A Δ) := by
    have hM_pos : (0 : ℝ) < Real.sqrt (Fintype.card M) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hsqrt_eq : ∀ u : J → ℝ,
        Real.sqrt (designNormSq A u) =
          (Real.sqrt (Fintype.card M))⁻¹ * vecL2Norm (A *ᵥ u) := fun u ↦ by
      rw [designNormSq_def, one_div, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        Real.sqrt_inv, ← vecL2NormSq_def, vecL2Norm_def]
    have htri : Real.sqrt (designNormSq A Δ₀) ≤
        Real.sqrt (designNormSq A Δ) + Real.sqrt (designNormSq A Δ_tail) := by
      rw [hsqrt_eq, hsqrt_eq, hsqrt_eq, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM_pos.le)
      have heq : A *ᵥ Δ₀ = A *ᵥ Δ - A *ᵥ Δ_tail := by
        have hsub : Δ₀ = Δ - Δ_tail := eq_sub_of_add_eq hdecomp.symm
        rw [hsub, mulVec_sub]
      rw [heq]
      exact vecL2Norm_sub_le _ _
    linarith
  have hpyth : vecL2NormSq Δ ≤ (5 / 4) * vecL2NormSq Δ₀ := by
    have hdisj_main : ∀ j : J, Δ₀ j = 0 ∨ Δ_tail j = 0 := fun j ↦ by
      by_cases hj : j ∈ S ∪ T₁
      · right
        dsimp only [Δ_tail]
        rw [vecRestrict_list_sum_apply Δ tail htail_disj j]
        have hnot : ¬ ∃ B ∈ tail, j ∈ B := fun ⟨B, hB, hjB⟩ ↦ by
          rcases Finset.mem_union.mp hj with hjS | hjT₁
          · exact Finset.disjoint_left.mp (htail_props B hB).2.1 hjS hjB
          · exact Finset.disjoint_left.mp (htail_props B hB).2.2 hjT₁ hjB
        simp [hnot]
      · left; simp [Δ₀, hj]
    have hsq_split : vecL2NormSq Δ = vecL2NormSq Δ₀ + vecL2NormSq Δ_tail := by
      rw [hdecomp, vecL2NormSq_disjoint_add hdisj_main]
    have htail_sq : vecL2NormSq Δ_tail ≤ R ^ 2 := by
      have h1 : vecL2NormSq Δ_tail = (tail.map fun B ↦ vecL2NormSq (vecRestrict B Δ)).sum :=
        vecL2NormSq_list_sum_disjoint Δ tail htail_disj
      have h2 : (tail.map fun B ↦ vecL2NormSq (vecRestrict B Δ)).sum =
          ((tail.map fun B ↦ vecL2Norm (vecRestrict B Δ)).map (· ^ 2)).sum := by
        rw [List.map_map]
        congr 1
        exact List.map_congr_left fun B _ ↦ (sq_vecL2Norm _).symm
      rw [h1, h2]
      exact list_sum_sq_le_sq_sum _ fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact vecL2Norm_nonneg _
    have hR_sq : R ^ 2 ≤ (1 / 4) * vecL2NormSq Δ₀ := by
      have h := pow_le_pow_left₀ hR_nonneg hR_half 2
      rw [mul_pow, sq_vecL2Norm] at h
      linarith
    linarith
  have hsq_des : (γ / 4) * vecL2NormSq Δ₀ ≤ designNormSq A Δ := by
    have h := pow_le_pow_left₀
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) zero_le_two) (vecL2Norm_nonneg _)) hdes_Δ 2
    rw [mul_pow, div_pow, Real.sq_sqrt hγ.le, sq_vecL2Norm,
      Real.sq_sqrt (designNormSq_nonneg A Δ)] at h
    linarith
  calc (γ / 8) * vecL2NormSq Δ
    _ ≤ (γ / 8) * ((5 / 4) * vecL2NormSq Δ₀) :=
        mul_le_mul_of_nonneg_left hpyth (by positivity)
    _ ≤ (γ / 4) * vecL2NormSq Δ₀ := by nlinarith [vecL2NormSq_nonneg Δ₀]
    _ ≤ designNormSq A Δ := hsq_des

end SparseEigenvalueReduction

section DeterministicWitness

/-- **Constructive deterministic witnesses on `Fin 2`** for
`HasRestrictedEigenvalue Matrix.of_sparseEigenvalues`: `Matrix.hadamardTwo` satisfies the sparse
eigenvalue hypotheses on `S = {0}` with $\gamma = \Lambda = 1$ and $m_0 = 36$ and hence obeys
`HasRestrictedEigenvalue {0} 3 (1 / 8)`, whereas `Matrix.overparamDesign` fails
`HasRestrictedEigenvalue {1} 3 κ` for every $\kappa > 0$. -/
theorem exists_hasRestrictedEigenvalue_of_sparseEigenvalues_and_not_fin2 :
    HasRestrictedEigenvalue hadamardTwo ({0} : Finset (Fin 2)) 3 (1 / 8) ∧
      ∀ κ : ℝ, 0 < κ →
        ¬ HasRestrictedEigenvalue overparamDesign ({1} : Finset (Fin 3)) 3 κ := by
  refine ⟨?_, fun κ hκ hRE ↦
    not_overparamDesign_hasRestrictedEigenvalue_singleton_one (by norm_num) hκ hRE⟩
  have hquad : ∀ v : Fin 2 → ℝ, designNormSq hadamardTwo v = vecL2NormSq v := fun v ↦ by
    have h := hadamardTwo_hasBoundedMutualCoherence_zero.abs_designNormSq_sub_vecL2NormSq_le v
    rw [zero_mul] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  exact HasRestrictedEigenvalue.of_sparseEigenvalues (γ := 1) (Λ := 1) (m₀ := 36)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (fun _ _ v _ ↦ by rw [hquad, one_mul])
    (fun _ _ w _ ↦ by rw [hquad, one_mul])

end DeterministicWitness

end Matrix

/-! ### 2. Sub-Gaussian Population Bound and Empirical Restricted Eigenvalue Concentration -/

namespace ProbabilityTheory

section SubgaussianRECHelpers

private lemma dotProduct_popSecondMoment_mulVec_eq {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ k, AEStronglyMeasurable (X k) P)
    (hX_subg : ∀ k, IsSubgaussianTailVec (X k) K P)
    (u : Fin d → ℝ) :
    dotProduct u ((popSecondMoment X P) *ᵥ u) =
      (m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, ⟪X k ω, WithLp.toLp 2 u⟫_ℝ ^ 2 ∂P := by
  let u_lp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  have hmeas_coord : ∀ k (i : Fin d), AEStronglyMeasurable (fun ω ↦ (X k ω).ofLp i) P := fun k i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).aestronglyMeasurable).comp_aemeasurable
      (hX_meas k).aemeasurable
  have hInt : ∀ k (i j : Fin d), Integrable (fun ω ↦ (X k ω).ofLp i * (X k ω).ofLp j) P := by
    intro k i j
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hXi : AEStronglyMeasurable (fun ω ↦ ⟪X k ω, ei⟫_ℝ) P :=
      (continuous_id.inner continuous_const).aestronglyMeasurable.comp_aemeasurable
        (hX_meas k).aemeasurable
    have hYj : AEStronglyMeasurable (fun ω ↦ ⟪X k ω, ej⟫_ℝ) P :=
      (continuous_id.inner continuous_const).aestronglyMeasurable.comp_aemeasurable
        (hX_meas k).aemeasurable
    refine ((hX_subg k).integrable_inner_mul_inner (hX_subg k) ei ej hXi hYj).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [ei, ej, EuclideanSpace.inner_single_right]
  have hinner_eq : ∀ k ω,
      ⟪X k ω, u_lp⟫_ℝ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, u i * u j * ((X k ω).ofLp i * (X k ω).ofLp j) := by
    intro k ω
    simp only [sq, PiLp.inner_apply, u_lp, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hstep : ∀ k, ∫ ω, ⟪X k ω, u_lp⟫_ℝ ^ 2 ∂P =
      ∑ i : Fin d, ∑ j : Fin d, u i * u j * ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P := fun k ↦ by
    simp_rw [hinner_eq k]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hInt k i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hInt k i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  dsimp only [u_lp] at hstep
  simp only [dotProduct, Matrix.mulVec, popSecondMoment_apply]
  simp_rw [hstep]
  calc
    ∑ i : Fin d, u i *
        ∑ j : Fin d, ((m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P) * u j
        = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin m,
            (m : ℝ)⁻¹ * (u i * u j * ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : Fin d, ∑ k : Fin m, ∑ j : Fin d,
          (m : ℝ)⁻¹ * (u i * u j * ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (m : ℝ)⁻¹ * ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d,
          u i * u j * ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

private lemma norm_toLp_sq_eq_vecL2NormSq {d : ℕ} (u : Fin d → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ^ 2 = PaperLib.Matrix.vecL2NormSq u := by
  rw [EuclideanSpace.norm_sq_eq, PaperLib.Matrix.vecL2NormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]

private noncomputable def restrictSubvec {d k : ℕ} (e : Fin k ↪ Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun r : Fin k ↦ x.ofLp (e r))

private lemma measurable_restrictSubvec {d k : ℕ} (e : Fin k ↪ Fin d) :
    Measurable (restrictSubvec (d := d) (k := k) e) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun r ↦ ?_)
  exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (e r)).measurable

private lemma isSubgaussianTailVec_restrictSubvec {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ} {P : Measure Ω}
    (hX : IsSubgaussianTailVec X K P) (e : Fin k ↪ Fin d) :
    IsSubgaussianTailVec (fun ω ↦ restrictSubvec e (X ω)) K P := by
  classical
  refine ⟨hX.pos, fun u hu t ht ↦ ?_⟩
  let u_ext : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j : Fin d ↦
      if hj : ∃ r : Fin k, e r = j then u.ofLp (Classical.choose hj) else 0
  have hu_ext_inner : ∀ ω, ⟪restrictSubvec e (X ω), u⟫_ℝ = ⟪X ω, u_ext⟫_ℝ := fun ω ↦ by
    simp only [restrictSubvec, u_ext, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsum_range : ∑ j : Fin d,
        (if hj : ∃ r : Fin k, e r = j then u.ofLp (Classical.choose hj) else 0) *
          (X ω).ofLp j =
        ∑ j ∈ Finset.univ.image e,
          (if hj : ∃ r : Fin k, e r = j then u.ofLp (Classical.choose hj) else 0) *
            (X ω).ofLp j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
      have hno : ¬ ∃ r : Fin k, e r = j := fun ⟨r, hr⟩ ↦
        hj_not (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      simp [hno]
    rw [hsum_range, Finset.sum_image e.injective.injOn]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h
    · rw [e.injective (Classical.choose_spec h)]
    · exact (h ⟨r, rfl⟩).elim
  have hu_ext_norm : ‖u_ext‖ = 1 := by
    have hsq : ‖u_ext‖ ^ 2 = ‖u‖ ^ 2 := by
      simp only [u_ext, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hsum_range : ∑ j : Fin d,
          (if hj : ∃ r : Fin k, e r = j then u.ofLp (Classical.choose hj) else 0) ^ 2 =
          ∑ j ∈ Finset.univ.image e,
            (if hj : ∃ r : Fin k, e r = j then u.ofLp (Classical.choose hj) else 0) ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
        have hno : ¬ ∃ r : Fin k, e r = j := fun ⟨r, hr⟩ ↦
          hj_not (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
        simp [hno]
      rw [hsum_range, Finset.sum_image e.injective.injOn]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h
      · rw [e.injective (Classical.choose_spec h)]
      · exact (h ⟨r, rfl⟩).elim
    nlinarith [norm_nonneg u_ext, norm_nonneg u]
  have hset : {ω | t < |⟪restrictSubvec e (X ω), u⟫_ℝ|} = {ω | t < |⟪X ω, u_ext⟫_ℝ|} := by
    ext ω; simp [hu_ext_inner]
  rw [hset]
  exact hX.2 u_ext hu_ext_norm t ht

private lemma dotProduct_empSecondMoment_restrictSubvec {Ω : Type*} {n m k : ℕ}
    (ψ : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (e : Fin k ↪ Fin m) (ω : Ω)
    (v_sub : Fin k → ℝ) (v : Fin m → ℝ)
    (hv_eq : ∀ r : Fin k, v (e r) = v_sub r)
    (hv_zero : ∀ j : Fin m, j ∉ Set.range e → v j = 0) :
    dotProduct v_sub ((empSecondMoment (fun i ω' ↦ restrictSubvec e (ψ i ω')) ω) *ᵥ v_sub) =
      dotProduct v ((empSecondMoment ψ ω) *ᵥ v) := by
  classical
  simp only [dotProduct, Matrix.mulVec, empSecondMoment_apply, restrictSubvec]
  have hcollapse : ∀ (f : Fin m → ℝ), (∀ j, j ∉ Set.range e → f j = 0) →
      ∑ j : Fin m, f j = ∑ r : Fin k, f (e r) := by
    intro f hf
    have h1 : ∑ j : Fin m, f j = ∑ j ∈ Finset.univ.image e, f j :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦
        hf j fun ⟨r, hr⟩ ↦ hj_not (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)).symm
    rw [h1, Finset.sum_image e.injective.injOn]
  rw [hcollapse _ fun j hj ↦ by simp [hv_zero j hj]]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [hv_eq r₁]
  congr 1
  rw [hcollapse _ fun j hj ↦ by simp [hv_zero j hj]]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [hv_eq r₂]

private lemma dotProduct_popSecondMoment_restrictSubvec {Ω : Type*} [MeasurableSpace Ω]
    {n m k : ℕ} (ψ : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (e : Fin k ↪ Fin m) (P : Measure Ω)
    (v_sub : Fin k → ℝ) (v : Fin m → ℝ)
    (hv_eq : ∀ r : Fin k, v (e r) = v_sub r)
    (hv_zero : ∀ j : Fin m, j ∉ Set.range e → v j = 0) :
    dotProduct v_sub ((popSecondMoment (fun i ω' ↦ restrictSubvec e (ψ i ω')) P) *ᵥ v_sub) =
      dotProduct v ((popSecondMoment ψ P) *ᵥ v) := by
  classical
  simp only [dotProduct, Matrix.mulVec, popSecondMoment_apply, restrictSubvec]
  have hcollapse : ∀ (f : Fin m → ℝ), (∀ j, j ∉ Set.range e → f j = 0) →
      ∑ j : Fin m, f j = ∑ r : Fin k, f (e r) := by
    intro f hf
    have h1 : ∑ j : Fin m, f j = ∑ j ∈ Finset.univ.image e, f j :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦
        hf j fun ⟨r, hr⟩ ↦ hj_not (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)).symm
    rw [h1, Finset.sum_image e.injective.injOn]
  rw [hcollapse _ fun j hj ↦ by simp [hv_zero j hj]]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [hv_eq r₁]
  congr 1
  rw [hcollapse _ fun j hj ↦ by simp [hv_zero j hj]]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [hv_eq r₂]

private lemma abs_dotProduct_matrix_mulVec_le_spectralNorm {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    |dotProduct v (M *ᵥ v)| ≤ Matrix.spectralNorm M * PaperLib.Matrix.vecL2NormSq v := by
  by_cases hv0 : v = 0
  · simp [hv0, PaperLib.Matrix.vecL2NormSq_zero]
  let v_lp : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v
  have hv_norm_pos : 0 < ‖v_lp‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hv0
    ext r
    have := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp r) h0
    simpa [v_lp] using this
  let u : EuclideanSpace ℝ (Fin k) := ‖v_lp‖⁻¹ • v_lp
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_norm_pos.ne']
  have hdot : dotProduct v (M *ᵥ v) = ‖v_lp‖ ^ 2 * ⟪u, M.toEuclideanLin u⟫_ℝ := by
    have hinner : ⟪u, M.toEuclideanLin u⟫_ℝ = dotProduct u.ofLp (M *ᵥ u.ofLp) := by
      change ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫_ℝ = dotProduct u.ofLp (M *ᵥ u.ofLp)
      exact Matrix.inner_toEuclideanCLM M u u
    rw [hinner]
    simp only [u, WithLp.ofLp_smul, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul]
    have hv_ofLp : v_lp.ofLp = v := rfl
    rw [hv_ofLp]
    field_simp [hv_norm_pos.ne']
  have habs_inner : |⟪u, M.toEuclideanLin u⟫_ℝ| ≤ Matrix.spectralNorm M := by
    have h1 := abs_real_inner_le_norm u (M.toEuclideanLin u)
    have h2 := Matrix.norm_toEuclideanLin_le_spectralNorm M u
    rw [hu, mul_one] at h2
    exact h1.trans (by simpa [hu] using h2)
  rw [hdot, abs_mul, abs_of_nonneg (sq_nonneg ‖v_lp‖), norm_toLp_sq_eq_vecL2NormSq, mul_comm]
  exact mul_le_mul_of_nonneg_right habs_inner (PaperLib.Matrix.vecL2NormSq_nonneg v)

private lemma measurableSet_spectralNorm_secondMoment_sub
    {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (ψ : Fin n → Ω → EuclideanSpace ℝ (Fin k))
    (hψ_meas : ∀ i, Measurable (ψ i))
    (P : Measure Ω) (c : ℝ) :
    MeasurableSet {ω | c < Matrix.spectralNorm (empSecondMoment ψ ω - popSecondMoment ψ P)} := by
  let toMat : (Fin k × Fin k → ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let toOp : (Fin k × Fin k → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin.toLinearMap.comp toMat)
  have hcont : Continuous (fun f : Fin k × Fin k → ℝ ↦ ‖toOp f‖) :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional toOp)
  let diffVec : Ω → (Fin k × Fin k → ℝ) := fun ω p ↦
    empSecondMoment ψ ω p.1 p.2 - popSecondMoment ψ P p.1 p.2
  have hdiff_meas : Measurable diffVec := by
    refine Measurable.of_eval fun p ↦ ?_
    dsimp only [diffVec]
    refine Measurable.sub ?_ measurable_const
    simp only [empSecondMoment_apply]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have h1 : Measurable fun ω ↦ (ψ i ω).ofLp p.1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) p.1).measurable.comp (hψ_meas i)
    have h2 : Measurable fun ω ↦ (ψ i ω).ofLp p.2 :=
      (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) p.2).measurable.comp (hψ_meas i)
    exact h1.mul h2
  have heq : (fun ω ↦ ‖toOp (diffVec ω)‖) =
      fun ω ↦ Matrix.spectralNorm (empSecondMoment ψ ω - popSecondMoment ψ P) := by
    ext ω
    rfl
  exact measurableSet_lt measurable_const (heq ▸ hcont.measurable.comp hdiff_meas)

end SubgaussianRECHelpers

section PopulationAndEmpiricalREC

/-- **Population second-moment quadratic form bound** for families of sub-Gaussian tail vectors:
if each $X_k$ satisfies `IsSubgaussianTailVec (X k) K P`, then
$u^\top \Sigma_X(P) u \le 2 K^2 \|u\|_2^2$ for every $u \in \mathbb{R}^d$. -/
theorem dotProduct_popSecondMoment_le_of_isSubgaussianTailVec
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ}
    (hX_meas : ∀ k, AEStronglyMeasurable (X k) P)
    (hX_subg : ∀ k, IsSubgaussianTailVec (X k) K P)
    (u : Fin d → ℝ) :
    dotProduct u ((popSecondMoment X P) *ᵥ u) ≤ 2 * K ^ 2 * PaperLib.Matrix.vecL2NormSq u := by
  by_cases hu0 : u = 0
  · simp [hu0, PaperLib.Matrix.vecL2NormSq_zero]
  let u_lp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  have hu_norm_pos : 0 < ‖u_lp‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hu0
    ext i
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) h0
    simpa [u_lp] using this
  let v : EuclideanSpace ℝ (Fin d) := ‖u_lp‖⁻¹ • u_lp
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hu_norm_pos.ne']
  have hterm : ∀ k : Fin m, ∫ ω, ⟪X k ω, u_lp⟫_ℝ ^ 2 ∂P ≤
    2 * K ^ 2 * PaperLib.Matrix.vecL2NormSq u := by
    intro k
    have hv_meas : AEStronglyMeasurable (fun ω ↦ ⟪X k ω, v⟫_ℝ) P :=
      (continuous_id.inner continuous_const).aestronglyMeasurable.comp_aemeasurable
        (hX_meas k).aemeasurable
    have hsq_eq : (fun ω ↦ ⟪X k ω, u_lp⟫_ℝ ^ 2) = fun ω ↦ ‖u_lp‖ ^ 2 * ⟪X k ω, v⟫_ℝ ^ 2 := by
      ext ω
      have hu_eq : u_lp = ‖u_lp‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hu_norm_pos.ne']
      nth_rw 1 [hu_eq]
      rw [real_inner_smul_right, mul_pow]
    rw [hsq_eq, integral_const_mul, norm_toLp_sq_eq_vecL2NormSq,
      mul_comm (PaperLib.Matrix.vecL2NormSq u)]
    exact mul_le_mul_of_nonneg_right ((hX_subg k).integral_sq_inner_le hv hv_meas)
      (PaperLib.Matrix.vecL2NormSq_nonneg u)
  rw [dotProduct_popSecondMoment_mulVec_eq hX_meas hX_subg u]
  calc
    (m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, ⟪X k ω, u_lp⟫_ℝ ^ 2 ∂P
        ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, (2 * K ^ 2 * PaperLib.Matrix.vecL2NormSq u) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((m : ℝ)⁻¹ * (m : ℝ)) * (2 * K ^ 2 * PaperLib.Matrix.vecL2NormSq u) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (2 * K ^ 2 * PaperLib.Matrix.vecL2NormSq u) := by
          have hinv_le : (m : ℝ)⁻¹ * (m : ℝ) ≤ 1 := by
            by_cases hm : m = 0
            · simp [hm]
            · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm)]
          exact mul_le_mul_of_nonneg_right hinv_le
            (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg K))
              (PaperLib.Matrix.vecL2NormSq_nonneg u))
    _ = 2 * K ^ 2 * PaperLib.Matrix.vecL2NormSq u := one_mul _

/-- **Single-vector specialization of the population second-moment bound**:
if `IsSubgaussianTailVec X K P`, then $u^\top \Sigma_X(P) u \le 2 K^2 \|u\|_2^2$. -/
theorem IsSubgaussianTailVec.dotProduct_popSecondMoment_le
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSubgaussianTailVec X K P) (hX_meas : AEStronglyMeasurable X P)
    (u : Fin d → ℝ) :
    dotProduct u ((popSecondMoment (fun _ : Fin 1 ↦ X) P) *ᵥ u) ≤
      2 * K ^ 2 * PaperLib.Matrix.vecL2NormSq u :=
  dotProduct_popSecondMoment_le_of_isSubgaussianTailVec (fun _ ↦ hX_meas) (fun _ ↦ hX) u

/-- **Sub-Gaussian empirical restricted eigenvalue theorem**:
for $n \ge 1$ independent rows $\psi_1, \dots, \psi_n \in \mathbb{R}^m$ ($m \ge 1$) satisfying
`IsSubgaussianTailVec (ψ i) K P` whose population second moment
$\Sigma_\mu =$ `popSecondMoment ψ P` has $k$-sparse minimum eigenvalue at least $\lambda_0 > 0$
with $m_0 = \max\{1, \lceil 144 (2 K^2 / \lambda_0) s \rceil\}$ and $k = \min(m, s + m_0)$,
sample size $n \ge 864^2 \cdot 64 (K^4 / \lambda_0^2)(k \log(e m / k) + \log(2 / \delta))$
implies that the empirical design matrix $X(\omega)_{i, j} = (\psi_i(\omega))_j$ satisfies
`HasRestrictedEigenvalue S 3 (λ₀ / 16)` simultaneously for all $|S| \le s$ with probability at
least $1 - \delta$. -/
theorem subgaussian_hasRestrictedEigenvalue_prob_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m s : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    {K lam₀ δ : ℝ} (hK : 0 < K) (hlam₀ : 0 < lam₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ψ : Fin n → Ω → EuclideanSpace ℝ (Fin m)}
    (hψ_indep : iIndepFun ψ P)
    (hψ_meas : ∀ i, Measurable (ψ i))
    (hψ_subg : ∀ i, IsSubgaussianTailVec (ψ i) K P)
    (hpop :
      let m₀ := max 1 ⌈144 * (2 * K ^ 2 / lam₀) * s⌉₊
      let k := min m (s + m₀)
      ∀ T : Finset (Fin m), T.card ≤ k →
        ∀ v : Fin m → ℝ, (∀ j ∉ T, v j = 0) →
          lam₀ * PaperLib.Matrix.vecL2NormSq v ≤ dotProduct v (popSecondMoment ψ P *ᵥ v))
    (hn :
      let m₀ := max 1 ⌈144 * (2 * K ^ 2 / lam₀) * s⌉₊
      let k := min m (s + m₀)
      864 ^ 2 * 64 * (K ^ 4 / lam₀ ^ 2) *
        ((k : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (k : ℝ)) + Real.log (2 / δ)) ≤ (n : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ S : Finset (Fin m), S.card ≤ s →
      PaperLib.Matrix.HasRestrictedEigenvalue (Matrix.of fun i j ↦ (ψ i ω).ofLp j) S 3 (lam₀ / 16)}
        := by
  classical
  dsimp only at hpop hn
  set m₀ : ℕ := max 1 ⌈144 * (2 * K ^ 2 / lam₀) * s⌉₊
  set k : ℕ := min m (s + m₀)
  have hm₀_ge1 : 1 ≤ m₀ := le_max_left 1 _
  have hk_ge1 : 1 ≤ k := le_min hm1 (by omega)
  have hk_le_m : k ≤ m := min_le_left m (s + m₀)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlam₀_le_2K2 : lam₀ ≤ 2 * K ^ 2 := by
    let j₀ : Fin m := ⟨0, hm1⟩
    let e : Fin m → ℝ := fun j ↦ if j = j₀ then 1 else 0
    have he_supp : ∀ j ∉ ({j₀} : Finset (Fin m)), e j = 0 := fun j hj ↦ by
      simp [e, Finset.notMem_singleton.mp hj]
    have he_l2 : PaperLib.Matrix.vecL2NormSq e = 1 := by simp [PaperLib.Matrix.vecL2NormSq_def, e]
    have h1 := hpop {j₀} (by simp; omega) e he_supp
    have h2 := dotProduct_popSecondMoment_le_of_isSubgaussianTailVec
      (fun i ↦ (hψ_meas i).aestronglyMeasurable) hψ_subg e
    rw [he_l2, mul_one] at h1 h2
    linarith
  set log_term : ℝ := Real.log (Real.exp 1 * (m : ℝ) / (k : ℝ))
  have hlog_ge1 : 1 ≤ log_term := by
    have hge_e : Real.exp 1 ≤ Real.exp 1 * (m : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_le_m) (Real.exp_pos 1).le
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hge_e
  have hlog_del : 0 < Real.log (2 / δ) := by
    apply Real.log_pos
    rw [one_lt_div hδ0]
    linarith
  set x : ℝ := (k : ℝ) * log_term + Real.log (2 / δ)
  have hx_pos : 0 < x := by
    have : 1 ≤ (k : ℝ) * log_term := (one_mul (1 : ℝ)).symm ▸
      mul_le_mul (by exact_mod_cast hk_ge1) hlog_ge1 zero_le_one hk_pos.le
    linarith
  have hkx_le : (k : ℝ) + x ≤ 2 * x := by
    have hk_le_kl : (k : ℝ) ≤ (k : ℝ) * log_term :=
      le_mul_of_one_le_right hk_pos.le hlog_ge1
    dsimp only [x]
    linarith
  have hthresh_le :
      864 * K ^ 2 * (Real.sqrt (((k : ℝ) + x) / (n : ℝ)) + ((k : ℝ) + x) / (n : ℝ)) ≤
        lam₀ / 2 := by
    have hdiv_le : ((k : ℝ) + x) / (n : ℝ) ≤ (lam₀ / (4 * 864 * K ^ 2)) ^ 2 := by
      rw [div_le_iff₀ hn_pos]
      have h1 : ((k : ℝ) + x) ≤ 2 * x := hkx_le
      have h2 : 864 ^ 2 * 64 * (K ^ 4 / lam₀ ^ 2) * x ≤ (n : ℝ) := hn
      have h3 : (lam₀ / (4 * 864 * K ^ 2)) ^ 2 * (864 ^ 2 * 64 * (K ^ 4 / lam₀ ^ 2) * x) =
          4 * x := by
        field_simp [hlam₀.ne', hK.ne']; ring
      have h4 : (lam₀ / (4 * 864 * K ^ 2)) ^ 2 * (n : ℝ) ≥ 4 * x := by
        nlinarith [sq_nonneg (lam₀ / (4 * 864 * K ^ 2))]
      linarith
    have hsqrt_le : Real.sqrt (((k : ℝ) + x) / (n : ℝ)) ≤ lam₀ / (4 * 864 * K ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ lam₀ / (4 * 864 * K ^ 2))]
      exact Real.sqrt_le_sqrt hdiv_le
    have hratio_le_one : lam₀ / (4 * 864 * K ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg K]
    have hlin_le : ((k : ℝ) + x) / (n : ℝ) ≤ lam₀ / (4 * 864 * K ^ 2) := by
      have hsq_le : (lam₀ / (4 * 864 * K ^ 2)) ^ 2 ≤ lam₀ / (4 * 864 * K ^ 2) := by
        nlinarith [show 0 ≤ lam₀ / (4 * 864 * K ^ 2) by positivity]
      exact hdiv_le.trans hsq_le
    calc
      864 * K ^ 2 * (Real.sqrt (((k : ℝ) + x) / (n : ℝ)) + ((k : ℝ) + x) / (n : ℝ))
          ≤ 864 * K ^ 2 * (lam₀ / (4 * 864 * K ^ 2) + lam₀ / (4 * 864 * K ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hsqrt_le hlin_le) (by positivity)
      _ = lam₀ / 2 := by field_simp [hK.ne']; ring
  let powT : Finset (Finset (Fin m)) := Finset.univ.powersetCard k
  let bad (T : Finset (Fin m)) : Set Ω :=
    if hT : T.card = k then
      {ω | lam₀ / 2 < Matrix.spectralNorm
        (empSecondMoment
          (fun i ω' ↦ restrictSubvec (T.orderEmbOfFin hT).toEmbedding (ψ i ω')) ω -
         popSecondMoment
          (fun i ω' ↦ restrictSubvec (T.orderEmbOfFin hT).toEmbedding (ψ i ω')) P)}
    else ∅
  have hbad_le : ∀ T ∈ powT, P.real (bad T) ≤ 2 * Real.exp (-x) := by
    intro T hTmem
    have hT : T.card = k := (Finset.mem_powersetCard.mp hTmem).2
    dsimp only [bad]
    split_ifs
    let eT : Fin k ↪ Fin m := (T.orderEmbOfFin hT).toEmbedding
    let ψ_T : Fin n → Ω → EuclideanSpace ℝ (Fin k) := fun i ω ↦ restrictSubvec eT (ψ i ω)
    have hψT_indep : iIndepFun ψ_T P :=
      hψ_indep.comp (fun _ z ↦ restrictSubvec eT z) (fun _ ↦ measurable_restrictSubvec eT)
    have hψT_meas : ∀ i, Measurable (ψ_T i) := fun i ↦
      (measurable_restrictSubvec eT).comp (hψ_meas i)
    have hψT_subg : ∀ i, IsSubgaussianTailVec (ψ_T i) K P := fun i ↦
      isSubgaussianTailVec_restrictSubvec (hψ_subg i) eT
    have hsub :
        {ω | lam₀ / 2 < Matrix.spectralNorm (empSecondMoment ψ_T ω - popSecondMoment ψ_T P)} ⊆
        {ω | 864 * K ^ 2 * (Real.sqrt (((k : ℝ) + x) / (n : ℝ)) + ((k : ℝ) + x) / (n : ℝ)) <
          Matrix.spectralNorm (empSecondMoment ψ_T ω - popSecondMoment ψ_T P)} :=
      fun ω hω ↦ hthresh_le.trans_lt hω
    exact (measureReal_mono hsub).trans
      (subgaussian_secondMoment_tail hn1 hx_pos hψT_indep hψT_meas hψT_subg).le
  let G : Set Ω := (⋃ T ∈ powT, bad T)ᶜ
  have hGc_le : P.real (⋃ T ∈ powT, bad T) ≤ δ := by
    have hchoose : (powT.card : ℝ) ≤ Real.exp ((k : ℝ) * log_term) := by
      have hcard : powT.card = m.choose k := by simp [powT]
      rw [hcard]
      refine (choose_le_exp_mul_div_pow hk_ge1).trans_eq ?_
      have hbase_pos : 0 < Real.exp 1 * (m : ℝ) / (k : ℝ) := by positivity
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
    calc
      P.real (⋃ T ∈ powT, bad T)
          ≤ ∑ T ∈ powT, P.real (bad T) := measureReal_biUnion_finset_le powT bad
      _ ≤ ∑ _T ∈ powT, (2 * Real.exp (-x)) := Finset.sum_le_sum hbad_le
      _ = (powT.card : ℝ) * (2 * Real.exp (-x)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((k : ℝ) * log_term) * (2 * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = 2 * Real.exp (-Real.log (2 / δ)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          dsimp only [x]
          ring
      _ = 2 * (δ / 2) := by
          rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]
      _ = δ := by ring
  have hG_ge : 1 - δ ≤ P.real G := by
    have hunion_meas : MeasurableSet (⋃ T ∈ powT, bad T) := by
      refine Finset.measurableSet_biUnion powT fun T hTmem ↦ ?_
      have hT : T.card = k := (Finset.mem_powersetCard.mp hTmem).2
      dsimp only [bad]
      split_ifs
      let eT : Fin k ↪ Fin m := (T.orderEmbOfFin hT).toEmbedding
      exact measurableSet_spectralNorm_secondMoment_sub
        (fun i ω ↦ restrictSubvec eT (ψ i ω))
        (fun i ↦ (measurable_restrictSubvec eT).comp (hψ_meas i))
        P (lam₀ / 2)
    have hcompl : P.real G = 1 - P.real (⋃ T ∈ powT, bad T) := by
      dsimp only [G]
      rw [probReal_compl_eq_one_sub hunion_meas]
    exact hcompl ▸ sub_le_sub_left hGc_le 1
  have hG_sub : G ⊆ {ω | ∀ S : Finset (Fin m), S.card ≤ s →
      PaperLib.Matrix.HasRestrictedEigenvalue (Matrix.of fun i j ↦ (ψ i ω).ofLp j) S 3 (lam₀ / 16)}
        := by
    intro ω hω
    have hnot_bad : ∀ T : Finset (Fin m), (hT : T.card = k) →
        Matrix.spectralNorm
          (empSecondMoment
            (fun i ω' ↦ restrictSubvec (T.orderEmbOfFin hT).toEmbedding (ψ i ω')) ω -
           popSecondMoment
            (fun i ω' ↦ restrictSubvec (T.orderEmbOfFin hT).toEmbedding (ψ i ω')) P) ≤
          lam₀ / 2 := by
      intro T hT
      by_contra hgt
      push Not at hgt
      apply hω
      refine Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩, ?_⟩
      dsimp only [bad]
      split_ifs
      exact hgt
    let X_ω : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ (ψ i ω).ofLp j
    have hX_des : ∀ v : Fin m → ℝ,
        PaperLib.Matrix.designNormSq X_ω v = dotProduct v ((empSecondMoment ψ ω) *ᵥ v) := by
      intro v
      rw [PaperLib.Matrix.designNormSq_eq_dotProduct_empiricalGram]
      congr 2
      ext j₁ j₂
      simp [X_ω, PaperLib.Matrix.empiricalGram_apply, empSecondMoment_apply, Fintype.card_fin]
    have hk_spec : ∀ T : Finset (Fin m), T.card ≤ k →
        ∀ v : Fin m → ℝ, (∀ j ∉ T, v j = 0) →
          |PaperLib.Matrix.designNormSq X_ω v - dotProduct v (popSecondMoment ψ P *ᵥ v)| ≤
            (lam₀ / 2) * PaperLib.Matrix.vecL2NormSq v := by
      intro T hT_le v hv
      obtain ⟨T', hTT', hT'_card⟩ := Finset.exists_superset_card_eq hT_le (by simp [hk_le_m])
      let eT' : Fin k ↪ Fin m := (T'.orderEmbOfFin hT'_card).toEmbedding
      have hrange_eq : Set.range eT' = (T' : Set (Fin m)) := T'.range_orderEmbOfFin hT'_card
      let v_sub : Fin k → ℝ := fun r ↦ v (eT' r)
      have hv'_zero : ∀ j : Fin m, j ∉ Set.range eT' → v j = 0 := fun j hj ↦ by
        rw [hrange_eq, Finset.mem_coe] at hj
        exact hv j fun hjT ↦ hj (hTT' hjT)
      have hl2_eq : PaperLib.Matrix.vecL2NormSq v_sub = PaperLib.Matrix.vecL2NormSq v := by
        simp only [PaperLib.Matrix.vecL2NormSq_def, v_sub]
        have h1 : ∑ j : Fin m, v j ^ 2 = ∑ j ∈ Finset.univ.image eT', v j ^ 2 :=
          (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ by
            have hjr : j ∉ Set.range eT' := fun ⟨r, hr⟩ ↦
              hj_not (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
            simp [hv'_zero j hjr]).symm
        rw [h1, Finset.sum_image eT'.injective.injOn]
      have hemp_eq :=
        dotProduct_empSecondMoment_restrictSubvec ψ eT' ω v_sub v (fun _ ↦ rfl) hv'_zero
      have hpop_eq :=
        dotProduct_popSecondMoment_restrictSubvec ψ eT' P v_sub v (fun _ ↦ rfl) hv'_zero
      rw [hX_des v, ← hemp_eq, ← hpop_eq, ← hl2_eq, ← dotProduct_sub, ← Matrix.sub_mulVec]
      exact (abs_dotProduct_matrix_mulVec_le_spectralNorm _ v_sub).trans
        (mul_le_mul_of_nonneg_right (hnot_bad T' hT'_card)
          (PaperLib.Matrix.vecL2NormSq_nonneg v_sub))
    have hcond_re : 36 * (4 * K ^ 2) * (s : ℝ) ≤ (lam₀ / 2) * (m₀ : ℝ) := by
      have hceil : 144 * (2 * K ^ 2 / lam₀) * (s : ℝ) ≤ (m₀ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hceil' : 144 * (2 * K ^ 2 / lam₀) * (s : ℝ) * lam₀ ≤ (m₀ : ℝ) * lam₀ :=
        mul_le_mul_of_nonneg_right hceil hlam₀.le
      have hmul : 288 * K ^ 2 * (s : ℝ) ≤ lam₀ * (m₀ : ℝ) := by
        have hrew : 144 * (2 * K ^ 2 / lam₀) * (s : ℝ) * lam₀ = 288 * K ^ 2 * (s : ℝ) := by
          field_simp [hlam₀.ne']
          ring
        linarith
      linarith
    intro S hS
    have hcond_S : 36 * (4 * K ^ 2) * (S.card : ℝ) ≤ (lam₀ / 2) * (m₀ : ℝ) :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS) (by positivity)).trans hcond_re
    have hlower_emp : ∀ T : Finset (Fin m), T.card ≤ S.card + m₀ →
        ∀ v : Fin m → ℝ, (∀ j ∉ T, v j = 0) →
          (lam₀ / 2) * PaperLib.Matrix.vecL2NormSq v ≤ PaperLib.Matrix.designNormSq X_ω v := by
      intro T hT v hv
      have hTk : T.card ≤ k := le_min (Finset.card_le_univ T |>.trans (by simp)) (by omega)
      have habs := hk_spec T hTk v hv
      have hpop_v := hpop T hTk v hv
      linarith [(neg_le_abs _).trans habs]
    have hupper_emp : ∀ T : Finset (Fin m), T.card ≤ m₀ →
        ∀ w : Fin m → ℝ, (∀ j ∉ T, w j = 0) →
          PaperLib.Matrix.designNormSq X_ω w ≤ (4 * K ^ 2) * PaperLib.Matrix.vecL2NormSq w := by
      intro T hT w hw
      have hTk : T.card ≤ k := le_min (Finset.card_le_univ T |>.trans (by simp)) (by omega)
      have habs := hk_spec T hTk w hw
      have hpop_w := dotProduct_popSecondMoment_le_of_isSubgaussianTailVec
        (fun i ↦ (hψ_meas i).aestronglyMeasurable) hψ_subg w
      have hcoef : 2 * K ^ 2 + lam₀ / 2 ≤ 4 * K ^ 2 := by linarith [sq_nonneg K]
      nlinarith [PaperLib.Matrix.vecL2NormSq_nonneg w, (le_abs_self _).trans habs]
    have hRE := Matrix.HasRestrictedEigenvalue.of_sparseEigenvalues
      (by positivity : 0 < lam₀ / 2) (by positivity : 0 < 4 * K ^ 2) hm₀_ge1
      hcond_S hlower_emp hupper_emp
    simpa only [show (lam₀ / 2) / 8 = lam₀ / 16 by ring] using hRE
  exact hG_ge.trans (measureReal_mono hG_sub)

end PopulationAndEmpiricalREC

section ProbabilisticWitness

/-- **Constructive i.i.d. Rademacher design witness on `Fin 2`** for
`ProbabilityTheory.subgaussian_hasRestrictedEigenvalue_prob_ge`: for
$n = 864^2 \cdot 64 \cdot 16 \cdot 4$ independent symmetric Rademacher vectors in $\mathbb{R}^2$,
the empirical design matrix satisfies `HasRestrictedEigenvalue S 3 (1 / 16)` uniformly over all
$|S| \le 1$ with probability at least $1 / 2$. -/
theorem exists_subgaussian_hasRestrictedEigenvalue_witness_fin2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n : ℕ) (ψ : Fin n → Ω → EuclideanSpace ℝ (Fin 2)),
      1 ≤ n ∧
      (∀ i, IsSubgaussianTailVec (ψ i) 2 P) ∧
      (1 / 2 : ℝ) ≤ P.real {ω | ∀ S : Finset (Fin 2), S.card ≤ 1 →
        PaperLib.Matrix.HasRestrictedEigenvalue (Matrix.of fun i j ↦ (ψ i ω).ofLp j) S 3 (1 / 16)}
          := by
  let μBool : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμBool : IsProbabilityMeasure μBool := ⟨by
    simp only [μBool, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem, Set.mem_univ, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩
  let μ₀ : Measure (Bool × Bool) := μBool.prod μBool
  have hμ₀ : IsProbabilityMeasure μ₀ := inferInstance
  let X₀ : Bool × Bool → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ if (if j = 0 then b.1 else b.2) then 1 else -1)
  have hX₀_subg : IsSubgaussianTailVec X₀ 2 μ₀ := by
    refine ⟨zero_lt_two, fun u hu t ht ↦ ?_⟩
    have hX₀_norm_sq : ∀ b : Bool × Bool, ‖X₀ b‖ ^ 2 = 2 := fun b ↦ by
      simp only [X₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hs : ∀ p : Bool, (if p = true then (1 : ℝ) else -1) ^ 2 = 1 := fun p ↦ by
        cases p <;> norm_num
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, hs]
      norm_num
    have hinner_sq_le : ∀ b : Bool × Bool, ⟪X₀ b, u⟫_ℝ ^ 2 ≤ 2 := fun b ↦ by
      have hcs := abs_real_inner_le_norm (X₀ b) u
      rw [hu, mul_one] at hcs
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, hX₀_norm_sq b] at hsq
      exact hsq
    by_cases ht2 : 2 ≤ t ^ 2
    · have hemp : {b : Bool × Bool | t < |⟪X₀ b, u⟫_ℝ|} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hsq : |⟪X₀ b, u⟫_ℝ| ^ 2 ≤ t ^ 2 := by
          rw [sq_abs]; exact (hinner_sq_le b).trans ht2
        by_contra hlt
        push Not at hlt
        nlinarith [ht, abs_nonneg ⟪X₀ b, u⟫_ℝ]
      rw [hemp, measureReal_empty]
      positivity
    · push Not at ht2
      have hprob_le : μ₀.real {b : Bool × Bool | t < |⟪X₀ b, u⟫_ℝ|} ≤ 1 := measureReal_le_one
      have hexp_ge : 1 ≤ 2 * Real.exp (-((t / 2) ^ 2)) := by
        have hsq_lt : (t / 2) ^ 2 ≤ 1 / 2 := by linarith
        have he_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-((t / 2) ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
        linarith
      exact hprob_le.trans hexp_ge
  let n : ℕ := 864 ^ 2 * 64 * 16 * 4
  let Ω := Fin n → Bool × Bool
  let P : Measure Ω := Measure.pi (fun _ : Fin n ↦ μ₀)
  let ψ : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ X₀ (ω i)
  have hψ_indep : iIndepFun ψ P :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ μ₀) (X := fun _ b ↦ X₀ b)
      (fun _ ↦ (Measurable.of_discrete (f := X₀)).aemeasurable))
  have hψ_meas : ∀ i, Measurable (ψ i) := fun i ↦
    (Measurable.of_discrete (f := X₀)).comp (measurable_pi_apply i)
  have hψ_subg : ∀ i, IsSubgaussianTailVec (ψ i) 2 P := by
    intro i
    have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ₀) i
    refine ⟨zero_lt_two, fun u hu t ht ↦ ?_⟩
    have hpre :
        (fun ω : Ω ↦ ω i) ⁻¹' {b | t < |⟪X₀ b, u⟫_ℝ|} = {ω | t < |⟪ψ i ω, u⟫_ℝ|} := rfl
    rw [← hpre, Measure.real, hpres.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    exact hX₀_subg.2 u hu t ht
  have hpop :
      let m₀ := max 1 ⌈144 * (2 * (2 : ℝ) ^ 2 / 1) * (1 : ℕ)⌉₊
      let k := min 2 (1 + m₀)
      ∀ T : Finset (Fin 2), T.card ≤ k →
        ∀ v : Fin 2 → ℝ, (∀ j ∉ T, v j = 0) →
          1 * PaperLib.Matrix.vecL2NormSq v ≤ dotProduct v (popSecondMoment ψ P *ᵥ v) := by
    dsimp only
    intro T _ v _
    have hμ_t : μBool.real {true} = 1 / 2 := by
      simp [μBool, Measure.real, add_apply, smul_apply]
    have hμ_f : μBool.real {false} = 1 / 2 := by
      simp [μBool, Measure.real, add_apply, smul_apply]
    have hint_bool : ∀ g : Bool → ℝ, ∫ b, g b ∂μBool = (1 / 2) * g true + (1 / 2) * g false := by
      intro g
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
        hμ_t, hμ_f]
    have hEntry : ∀ i (j₁ j₂ : Fin 2),
        ∫ ω, (ψ i ω).ofLp j₁ * (ψ i ω).ofLp j₂ ∂P = if j₁ = j₂ then 1 else 0 := by
      intro i j₁ j₂
      have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ₀) i
      have heq : ∫ ω, (ψ i ω).ofLp j₁ * (ψ i ω).ofLp j₂ ∂P =
          ∫ b, (X₀ b).ofLp j₁ * (X₀ b).ofLp j₂ ∂μ₀ := by
        rw [← hpres.map_eq, integral_map (measurable_pi_apply i).aemeasurable
          (Measurable.of_discrete
            (f := fun b ↦ (X₀ b).ofLp j₁ * (X₀ b).ofLp j₂)).aestronglyMeasurable]
      rw [heq, integral_prod _ Integrable.of_finite]
      simp_rw [hint_bool]
      fin_cases j₁ <;> fin_cases j₂ <;> simp [X₀] <;> norm_num
    have hpop_eq : popSecondMoment ψ P = 1 := by
      ext j₁ j₂
      simp only [popSecondMoment_apply, hEntry, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply]
      by_cases h12 : j₁ = j₂
      · subst h12; norm_num [n]
      · simp [h12]
    rw [hpop_eq, Matrix.one_mulVec, one_mul, PaperLib.Matrix.vecL2NormSq_eq_dotProduct]
  have hn_cond :
      let m₀ := max 1 ⌈144 * (2 * (2 : ℝ) ^ 2 / 1) * (1 : ℕ)⌉₊
      let k := min 2 (1 + m₀)
      864 ^ 2 * 64 * ((2 : ℝ) ^ 4 / 1 ^ 2) *
        ((k : ℝ) * Real.log (Real.exp 1 * (2 : ℝ) / (k : ℝ)) +
          Real.log (2 / (1 / 2))) ≤ (n : ℝ) := by
    dsimp only
    have hm₀_eq : max 1 ⌈144 * (2 * (2 : ℝ) ^ 2 / 1) * (1 : ℕ)⌉₊ = 1152 := by
      norm_num
    have hk_eq : min 2 (1 + max 1 ⌈144 * (2 * (2 : ℝ) ^ 2 / 1) * (1 : ℕ)⌉₊) = 2 := by
      rw [hm₀_eq]; norm_num
    rw [hk_eq]
    have hlog4 : Real.log (2 / (1 / 2 : ℝ)) ≤ 2 := by
      rw [show (2 / (1 / 2 : ℝ)) = 4 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
      have he2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hsq : (2 : ℝ) ^ 2 < Real.exp 2 :=
        (pow_lt_pow_left₀ he2 zero_le_two (by norm_num)).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num)
      linarith
    have hlog_e : (2 : ℝ) * Real.log (Real.exp 1 * (2 : ℝ) / (2 : ℝ)) = 2 := by
      rw [mul_div_cancel_right₀ _ (by norm_num), Real.log_exp]; ring
    dsimp only [n]
    push_cast
    nlinarith
  refine ⟨Ω, inferInstance, P, inferInstance, n, ψ, by norm_num [n], hψ_subg, ?_⟩
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    subgaussian_hasRestrictedEigenvalue_prob_ge (by norm_num [n]) (by norm_num)
      zero_lt_two zero_lt_one (by norm_num) (by norm_num) hψ_indep hψ_meas hψ_subg hpop hn_cond

end ProbabilisticWitness

end ProbabilityTheory
