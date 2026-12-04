/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Quadratic Matrices, Maximal Off-Diagonal Blocks, and Schur Reduction

This module provides the symmetric-matrix and Schur-complement decomposition infrastructure for
multivariate quadratic polynomials over `ZMod p`: splitting a quadratic polynomial across a variable
partition, extracting a maximal invertible off-diagonal block, and eliminating all remaining
off-diagonal terms outside `I ∪ J` by a rank-`k` bilinear Schur complement.

## Main declarations

* `ZMod.quadMatrix`, `ZMod.quadMatrix_def`, `ZMod.quadMatrix_apply`, `ZMod.quadMatrix_isSymm`:
  associated symmetric matrix `A` of `P : MvPolynomial (Fin n) (ZMod p)`, with diagonal entries
  `2 * coeff (single i 2)` and off-diagonal entries `coeff (single i 1 + single j 1)`.
* `ZMod.HasInvOffDiagBlock`, `ZMod.hasInvOffDiagBlock_def`, `ZMod.hasInvOffDiagBlock_iff`:
  existence of disjoint `k`-tuples of row and column indices spanning an invertible `k × k` block.
* `ZMod.quad_split_finset`: splits a polynomial of total degree at most `2` across `U` and `Uᶜ`.
* `ZMod.exists_max_offDiagBlock`: extracts a maximal invertible off-diagonal block of `A`.
* `ZMod.quad_schur_decomposition`: reduces a quadratic polynomial over `ZMod p` (`3 ≤ p` prime)
  modulo a maximal invertible `k × k` off-diagonal block to `3 * k` degree-`1` products plus
  diagonal squares and an affine term supported on the complement `K`.
-/

open MvPolynomial Finset Matrix

namespace ZMod

section QuadMatrix

/-- Associated symmetric matrix of a multivariate polynomial `P : MvPolynomial (Fin n) (ZMod p)`:
its `(i, j)` entry is `2 * P.coeff (Finsupp.single i 2)` when `i = j` and
`P.coeff (Finsupp.single i 1 + Finsupp.single j 1)` when `i ≠ j`. -/
@[expose] public noncomputable def quadMatrix {p n : ℕ} (P : MvPolynomial (Fin n) (ZMod p)) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j ↦
    if i = j then 2 * P.coeff (Finsupp.single i 2)
    else P.coeff (Finsupp.single i 1 + Finsupp.single j 1)

/-- Definitional unfolding of `ZMod.quadMatrix`. -/
public theorem quadMatrix_def {p n : ℕ} (P : MvPolynomial (Fin n) (ZMod p)) :
    quadMatrix P =
      Matrix.of fun i j ↦
        if i = j then 2 * P.coeff (Finsupp.single i 2)
        else P.coeff (Finsupp.single i 1 + Finsupp.single j 1) :=
  rfl

/-- Entrywise evaluation of `ZMod.quadMatrix`. -/
@[simp, grind =]
public theorem quadMatrix_apply {p n : ℕ} (P : MvPolynomial (Fin n) (ZMod p)) (i j : Fin n) :
    quadMatrix P i j =
      if i = j then 2 * P.coeff (Finsupp.single i 2)
      else P.coeff (Finsupp.single i 1 + Finsupp.single j 1) :=
  rfl

/-- The quadratic matrix `ZMod.quadMatrix P` is symmetric. -/
public theorem quadMatrix_isSymm {p n : ℕ} (P : MvPolynomial (Fin n) (ZMod p)) :
    (quadMatrix P).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, quadMatrix_apply, quadMatrix_apply]
  split_ifs with h1 h2 h2
  · rw [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [add_comm]

end QuadMatrix

section QuadDecomposition

private lemma support_monomial_deg_le_two {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree ≤ 2) :
    m = 0 ∨ (∃ i : Fin n, m = Finsupp.single i 1) ∨ (∃ i : Fin n, m = Finsupp.single i 2) ∨
      ∃ i j : Fin n, i < j ∧ m = Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  rcases Nat.eq_zero_or_pos m.degree with h0 | hpos
  · left; ext i; exact Nat.eq_zero_of_le_zero ((m.le_degree i).trans_eq h0)
  · rcases eq_or_lt_of_le (by omega : 1 ≤ m.degree) with h1 | hgt1
    · obtain ⟨i, hi⟩ := (Set.ext_iff.mp Finsupp.range_single_one m).mpr h1.symm
      exact Or.inr (Or.inl ⟨i, hi.symm⟩)
    · have h2 : m.degree = 2 := by omega
      have hne0 : m ≠ 0 := fun h ↦ by simp [h] at h2
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne0
      let m' := m - Finsupp.single i 1
      have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hm_eq : m = Finsupp.single i 1 + m' := by
        ext k; by_cases hk : k = i
        · subst hk; simp [m']; omega
        · simp [m', hk]
      have hm'_deg : m'.degree = 1 := by
        have hsum := congrArg Finsupp.degree hm_eq
        rw [map_add, Finsupp.degree_single] at hsum; omega
      obtain ⟨j, hj⟩ := (Set.ext_iff.mp Finsupp.range_single_one m').mpr hm'_deg
      rw [← hj] at hm_eq
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inr (Or.inr (Or.inr ⟨i, j, hij, hm_eq⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i, by rw [hm_eq, ← Finsupp.single_add]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, i, hji, by rw [hm_eq, add_comm]⟩))

/-- Splits a polynomial `P` of total degree at most `2` across a coordinate subset `U` and its
complement `V = Finset.univ \ U` into
`P_U + P_V + ∑ u ∈ U, ∑ v ∈ V, C (quadMatrix P u v) * (X u * X v)`. -/
public theorem quad_split_finset {p n : ℕ} (U : Finset (Fin n))
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2) :
    ∃ P_U P_V : MvPolynomial (Fin n) (ZMod p),
      (∀ x y : Fin n → ZMod p, (∀ i ∈ U, x i = y i) → eval x P_U = eval y P_U) ∧
      (∀ x y : Fin n → ZMod p, (∀ i ∈ Finset.univ \ U, x i = y i) → eval x P_V = eval y P_V) ∧
      P = P_U + P_V +
        ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, C (quadMatrix P u v) * (X u * X v) := by
  classical
  let V : Finset (Fin n) := Finset.univ \ U
  let S_U := P.support.filter fun m ↦ m.support ⊆ U
  let S_V := P.support.filter fun m ↦ ¬ (m.support ⊆ U) ∧ m.support ⊆ V
  let S_M := P.support.filter fun m ↦ ¬ (m.support ⊆ U) ∧ ¬ (m.support ⊆ V)
  let P_U : MvPolynomial (Fin n) (ZMod p) := ∑ m ∈ S_U, monomial m (P.coeff m)
  let P_V : MvPolynomial (Fin n) (ZMod p) := ∑ m ∈ S_V, monomial m (P.coeff m)
  refine ⟨P_U, P_V, ?_, ?_, ?_⟩
  · intro x y hxy; simp only [P_U, eval_sum, eval_monomial]
    exact Finset.sum_congr rfl fun m hm ↦ congrArg _
      (Finsupp.prod_congr fun i hi ↦ by rw [hxy i ((Finset.mem_filter.mp hm).2 hi)])
  · intro x y hxy; simp only [P_V, eval_sum, eval_monomial]
    exact Finset.sum_congr rfl fun m hm ↦ congrArg _
      (Finsupp.prod_congr fun i hi ↦ by rw [hxy i ((Finset.mem_filter.mp hm).2.2 hi)])
  · have hpart : P.support = S_U ∪ (S_V ∪ S_M) := by
      ext m; simp only [S_U, S_V, S_M, Finset.mem_union, Finset.mem_filter]; tauto
    have hd1 : Disjoint S_U (S_V ∪ S_M) := Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [S_U, S_V, S_M, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2 <;> exact h2.2.1 h1.2
    have hd2 : Disjoint S_V S_M := Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [S_V, S_M, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    have hP_as_sum : P = P_U + P_V + ∑ m ∈ S_M, monomial m (P.coeff m) := by
      conv_lhs => rw [P.as_sum, hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2]; simp [P_U, P_V, add_assoc]
    nth_rw 1 [hP_as_sum]; congr 1
    let g : Fin n × Fin n → Fin n →₀ ℕ := fun uv ↦ Finsupp.single uv.1 1 + Finsupp.single uv.2 1
    have hg_inj : Set.InjOn g (U ×ˢ V : Finset (Fin n × Fin n)) := by
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have hu₁ := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1
      have hv₁ := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2
      have hu₂ := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1
      have hv₂ := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2
      have hne₁ : u₁ ≠ v₁ := fun h ↦ (Finset.mem_sdiff.mp hv₁).2 (h ▸ hu₁)
      have hu_eq : u₁ = u₂ := by
        by_contra hne
        have hv_eq : u₁ = v₂ := by
          by_contra hne'; have := congrArg (fun f ↦ f u₁) heq; simp [g, hne₁, hne, hne'] at this
        exact (Finset.mem_sdiff.mp hv₂).2 (hv_eq ▸ hu₁)
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        have hu_eq' : v₁ = u₂ := by
          by_contra hne'
          have := congrArg (fun f ↦ f v₁) heq; simp [g, hne₁.symm, hne, hne'] at this
        exact (Finset.mem_sdiff.mp hv₁).2 (hu_eq' ▸ hu₂)
      exact Prod.ext hu_eq hv_eq
    have hSM_sub : S_M ⊆ (U ×ˢ V).image g := by
      intro m hm
      have hnotU := (Finset.mem_filter.mp hm).2.1; have hnotV := (Finset.mem_filter.mp hm).2.2
      have hdeg := (le_totalDegree (Finset.mem_filter.mp hm).1).trans hP
      rcases support_monomial_deg_le_two hdeg with
        rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
      · exact absurd (by simp) hnotU
      · by_cases hi : i ∈ U
        · exact absurd (by simp [hi]) hnotU
        · exact absurd (by simp [V, hi]) hnotV
      · by_cases hi : i ∈ U
        · exact absurd (by simp [hi]) hnotU
        · exact absurd (by simp [V, hi]) hnotV
      · have hij_supp : (Finsupp.single i 1 + Finsupp.single j 1).support = {i, j} := by
          ext k; by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, hij.ne, hij.ne']
        by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
        · exact absurd (fun x hx ↦ by
            rw [hij_supp] at hx; rcases Finset.mem_insert.mp hx with rfl | h <;>
              [exact hi; exact (Finset.mem_singleton.mp h) ▸ hj]) hnotU
        · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
            ⟨hi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(j, i), Finset.mem_product.mpr
            ⟨hj, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩, add_comm _ _⟩
        · exact absurd (fun x hx ↦ by
            rw [hij_supp] at hx; rcases Finset.mem_insert.mp hx with rfl | h
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
            · exact (Finset.mem_singleton.mp h) ▸
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩) hnotV
    have hSM_eq : ∑ m ∈ S_M, monomial m (P.coeff m) =
        ∑ m ∈ (U ×ˢ V).image g, monomial m (P.coeff m) := by
      refine Finset.sum_subset hSM_sub fun m hm hmS ↦ ?_
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hm
      have hu := (Finset.mem_product.mp huv).1; have hv := (Finset.mem_product.mp huv).2
      have huv_ne : u ≠ v := fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ hu)
      have hnotU : ¬ (g (u, v)).support ⊆ U := fun h ↦ (Finset.mem_sdiff.mp hv).2
        (h (Finsupp.mem_support_iff.mpr (by simp [g, huv_ne])))
      have hnotV : ¬ (g (u, v)).support ⊆ V := fun h ↦ (Finset.mem_sdiff.mp
        (h (Finsupp.mem_support_iff.mpr (by simp [g, huv_ne.symm])))).2 hu
      simp [notMem_support_iff.mp fun h ↦ hmS (Finset.mem_filter.mpr ⟨h, hnotU, hnotV⟩)]
    rw [hSM_eq, Finset.sum_image hg_inj, Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ hu)
    rw [quadMatrix_apply, ite_eq_right huv, show (X u * X v : MvPolynomial (Fin n) (ZMod p)) =
      monomial (g (u, v)) 1 by simp [g, X, monomial_mul_monomial], C_mul_monomial, mul_one]

private lemma decompose_at_finset {p n : ℕ} (U : Finset (Fin n))
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2) :
    ∃ (L : U → MvPolynomial (Fin n) (ZMod p)) (P_rest : MvPolynomial (Fin n) (ZMod p)),
      (∀ u, (L u).totalDegree ≤ 1) ∧ P_rest.totalDegree ≤ 2 ∧
      (∀ m ∈ P_rest.support, m.support ⊆ Finset.univ \ U) ∧
      (∀ m : Fin n →₀ ℕ, m.support ⊆ Finset.univ \ U → P_rest.coeff m = P.coeff m) ∧
      P = (∑ u : U, X u.1 * L u) + P_rest := by
  classical
  let V : Finset (Fin n) := Finset.univ \ U
  let P_rest := ∑ m ∈ P.support.filter (fun m ↦ m.support ⊆ V), monomial m (P.coeff m)
  let S_rem := P.support.filter (fun m ↦ ¬ m.support ⊆ V)
  let S_u (u : U) := S_rem.filter (fun m ↦ u.1 ∈ m.support ∧ ∀ v ∈ m.support ∩ U, u.1 ≤ v)
  let L (u : U) := ∑ m ∈ S_u u, monomial (m - Finsupp.single u.1 1) (P.coeff m)
  refine ⟨L, P_rest, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; refine totalDegree_finsetSum_le fun m hm ↦ ?_
    have hm_supp := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hmu : 1 ≤ m u.1 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).2.1)
    have hsplit : m = Finsupp.single u.1 1 + (m - Finsupp.single u.1 1) := by
      ext k; by_cases hk : k = u.1
      · subst hk; simp; omega
      · simp [hk]
    have hdeg : (m - Finsupp.single u.1 1).degree ≤ 1 := by
      have h1 : m.degree = 1 + (m - Finsupp.single u.1 1).degree := by
        nth_rw 1 [hsplit, map_add, Finsupp.degree_single]
      have h2 : m.degree ≤ 2 := (le_totalDegree hm_supp).trans hP
      omega
    exact (totalDegree_monomial_le _ _).trans
      (by simpa [Finsupp.sum, Finsupp.degree_apply] using hdeg)
  · exact totalDegree_finsetSum_le fun m hm ↦
      (totalDegree_monomial_le _ _).trans ((le_totalDegree (Finset.mem_filter.mp hm).1).trans hP)
  · intro m hm
    rw [mem_support_iff, coeff_sum] at hm
    obtain ⟨m', hm', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at hne; split_ifs at hne with heq
    · subst heq; exact (Finset.mem_filter.mp hm').2
    · exact absurd rfl hne
  · intro m hmV
    rw [coeff_sum]
    by_cases hmP : m ∈ P.support
    · rw [Finset.sum_eq_single m (fun m' _ hne ↦ by simp [coeff_monomial, hne])
        (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hmP, hmV⟩) h)]
      simp
    · rw [notMem_support_iff.mp hmP]
      refine Finset.sum_eq_zero fun m' hm' ↦ ?_
      rw [coeff_monomial]; split_ifs with heq
      · subst heq; exact absurd (Finset.mem_filter.mp hm').1 hmP
      · rfl
  · have hsum_u (u : U) : X u.1 * L u = ∑ m ∈ S_u u, monomial m (P.coeff m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmu : 1 ≤ m u.1 :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).2.1)
      have hsplit : Finsupp.single u.1 1 + (m - Finsupp.single u.1 1) = m := by
        ext k; by_cases hk : k = u.1
        · subst hk; simp; omega
        · simp [hk]
      rw [show (X u.1 : MvPolynomial (Fin n) (ZMod p)) = monomial (Finsupp.single u.1 1) 1 from rfl,
        monomial_mul_monomial, one_mul, hsplit]
    have hdisj : (↑(Finset.univ : Finset U) : Set U).PairwiseDisjoint S_u :=
      fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun m h1 h2 ↦ hne (Subtype.ext (le_antisymm
        ((Finset.mem_filter.mp h1).2.2 u₂.1
          (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2.1, u₂.2⟩))
        ((Finset.mem_filter.mp h2).2.2 u₁.1
          (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2.1, u₁.2⟩))))
    have hbiUnion : (Finset.univ : Finset U).biUnion S_u = S_rem := by
      ext m; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨u, hu⟩ ↦ (Finset.mem_filter.mp hu).1, fun hm ↦ ?_⟩
      obtain ⟨w, hw_supp, hwV⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hm).2
      have hwU : w ∈ U := by_contra fun h ↦ hwV (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩)
      have hu₀ := Finset.min'_mem _ ⟨w, Finset.mem_inter.mpr ⟨hw_supp, hwU⟩⟩
      exact ⟨⟨_, (Finset.mem_inter.mp hu₀).2⟩, Finset.mem_filter.mpr
        ⟨hm, (Finset.mem_inter.mp hu₀).1, fun v hv ↦ Finset.min'_le _ v hv⟩⟩
    have hdisj_all : Disjoint S_rem (P.support.filter fun m ↦ m.support ⊆ V) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hpart_all : S_rem ∪ P.support.filter (fun m ↦ m.support ⊆ V) = P.support := by
      ext m; simp only [S_rem, Finset.mem_union, Finset.mem_filter]; tauto
    simp_rw [hsum_u]; rw [← Finset.sum_biUnion hdisj, hbiUnion]
    dsimp only [P_rest]; rw [← Finset.sum_union hdisj_all, hpart_all]; exact P.as_sum

private lemma quad_K_expansion {p n : ℕ} (K : Finset (Fin n))
    {P_K : MvPolynomial (Fin n) (ZMod p)} (hdeg : P_K.totalDegree ≤ 2)
    (hsupp : ∀ m ∈ P_K.support, m.support ⊆ K) :
    P_K =
      (C (P_K.coeff 0) + ∑ u ∈ K, C (P_K.coeff (Finsupp.single u 1)) * X u) +
        ∑ u ∈ K, C (P_K.coeff (Finsupp.single u 2)) * X u ^ 2 +
        ∑ u ∈ K, ∑ v ∈ K.filter (fun v ↦ u < v),
          C (P_K.coeff (Finsupp.single u 1 + Finsupp.single v 1)) * (X u * X v) := by
  classical
  let K_lt : Finset (Fin n × Fin n) := (K ×ˢ K).filter fun p ↦ p.1 < p.2
  let g_lt : Fin n × Fin n → Fin n →₀ ℕ := fun p ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1
  let T₁ := K.image (fun u ↦ Finsupp.single u 1)
  let T₂ := K.image (fun u ↦ Finsupp.single u 2)
  let T₃ := K_lt.image g_lt
  have hsub : P_K.support ⊆ insert (0 : Fin n →₀ ℕ) (T₁ ∪ (T₂ ∪ T₃)) := by
    intro m hm
    have hm_deg : m.degree ≤ 2 := (le_totalDegree hm).trans hdeg
    have hmK : m.support ⊆ K := hsupp m hm
    rcases support_monomial_deg_le_two hm_deg with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, hmK (by simp), rfl⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, hmK (by simp), rfl⟩)))
    · have hiK : i ∈ K := hmK (Finsupp.mem_support_iff.mpr (by simp [hij.ne]))
      have hjK : j ∈ K := hmK (Finsupp.mem_support_iff.mpr (by simp [hij.ne']))
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hiK, hjK⟩, hij⟩, rfl⟩)))
  have h0_not : (0 : Fin n →₀ ℕ) ∉ T₁ ∪ (T₂ ∪ T₃) := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h23
    · obtain ⟨_, _, hu⟩ := Finset.mem_image.mp h1
      have := congrArg Finsupp.degree hu; simp at this
    · rcases Finset.mem_union.mp h23 with h2 | h3
      · obtain ⟨_, _, hu⟩ := Finset.mem_image.mp h2
        have := congrArg Finsupp.degree hu; simp at this
      · obtain ⟨_, _, hp⟩ := Finset.mem_image.mp h3
        have := congrArg Finsupp.degree hp; simp [g_lt, map_add] at this
  have hd1 : Disjoint T₁ (T₂ ∪ T₃) := Finset.disjoint_left.mpr fun m h1 h23 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    rcases Finset.mem_union.mp h23 with h2 | h3
    · obtain ⟨_, _, hv⟩ := Finset.mem_image.mp h2
      have := congrArg Finsupp.degree hv; simp at this
    · obtain ⟨_, _, hp⟩ := Finset.mem_image.mp h3
      have := congrArg Finsupp.degree hp; simp [g_lt, map_add] at this
  have hd2 : Disjoint T₂ T₃ := Finset.disjoint_left.mpr fun m h2 h3 ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2; obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp h3
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    by_cases hu : u = p.1
    · subst hu; have := congrArg (fun f ↦ f p.2) hpeq; simp [g_lt, hlt.ne] at this
    · have := congrArg (fun f ↦ f p.1) hpeq; simp [g_lt, hu, hlt.ne] at this
  have hg_inj : Set.InjOn g_lt (K_lt : Set (Fin n × Fin n)) := by
    rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    have hlt₁ : u₁ < v₁ := (Finset.mem_filter.mp h1).2
    have hlt₂ : u₂ < v₂ := (Finset.mem_filter.mp h2).2
    have hm₁ : u₁ = u₂ ∨ u₁ = v₂ := by
      by_contra hnot; push Not at hnot
      have := congrArg (fun f ↦ f u₁) heq; simp [g_lt, hlt₁.ne, hnot.1, hnot.2] at this
    have hm₂ : v₁ = u₂ ∨ v₁ = v₂ := by
      by_contra hnot; push Not at hnot
      have := congrArg (fun f ↦ f v₁) heq; simp [g_lt, hlt₁.ne', hnot.1, hnot.2] at this
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;> first | exact rfl | omega
  have hP_sum :
      P_K = ∑ m ∈ insert (0 : Fin n →₀ ℕ) (T₁ ∪ (T₂ ∪ T₃)), monomial m (P_K.coeff m) := by
    rw [← Finset.sum_subset hsub fun m _ hm ↦ by simp [notMem_support_iff.mp hm]]; exact P_K.as_sum
  nth_rw 1 [hP_sum]
  rw [Finset.sum_insert h0_not, Finset.sum_union hd1, Finset.sum_union hd2,
    Finset.sum_image (fun _ _ _ _ h ↦ (Finsupp.single_left_inj one_ne_zero).mp h),
    Finset.sum_image (fun _ _ _ _ h ↦ (Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0)).mp h),
    Finset.sum_image hg_inj]
  have hT₁ : ∑ u ∈ K, monomial (Finsupp.single u 1) (P_K.coeff (Finsupp.single u 1)) =
      ∑ u ∈ K, C (P_K.coeff (Finsupp.single u 1)) * X u :=
    Finset.sum_congr rfl fun u _ ↦ by simp [X, C_mul_monomial]
  have hT₂ : ∑ u ∈ K, monomial (Finsupp.single u 2) (P_K.coeff (Finsupp.single u 2)) =
      ∑ u ∈ K, C (P_K.coeff (Finsupp.single u 2)) * X u ^ 2 := Finset.sum_congr rfl fun u _ ↦ by
    rw [show Finsupp.single u 2 = Finsupp.single u 1 + Finsupp.single u 1 by
      rw [← Finsupp.single_add]]
    simp [X, C_mul_monomial, pow_two, monomial_mul_monomial]
  have hT₃ : ∑ p ∈ K_lt, monomial (g_lt p) (P_K.coeff (g_lt p)) =
      ∑ u ∈ K, ∑ v ∈ K.filter (fun v ↦ u < v),
        C (P_K.coeff (Finsupp.single u 1 + Finsupp.single v 1)) * (X u * X v) := by
    dsimp only [K_lt, g_lt]; rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> [simp [X, C_mul_monomial, monomial_mul_monomial]; rfl]
  rw [show monomial (0 : Fin n →₀ ℕ) (P_K.coeff 0) = C (P_K.coeff 0) from rfl,
    hT₁, hT₂, hT₃, add_assoc, add_assoc]

end QuadDecomposition

section MaximalOffDiagBlock

/-- Existence of disjoint `k`-tuples of row and column indices spanning an invertible `k × k`
submatrix of `A`. -/
@[expose] public def HasInvOffDiagBlock {p n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (k : ℕ) : Prop :=
  ∃ ιI ιJ : Fin k → Fin n,
    Function.Injective ιI ∧ Function.Injective ιJ ∧
      (∀ a b, ιI a ≠ ιJ b) ∧ IsUnit ((A.submatrix ιI ιJ).det)

/-- Definitional unfolding of `ZMod.HasInvOffDiagBlock`. -/
public theorem hasInvOffDiagBlock_def {p n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) (k : ℕ) :
    HasInvOffDiagBlock A k =
      (∃ ιI ιJ : Fin k → Fin n,
        Function.Injective ιI ∧ Function.Injective ιJ ∧
          (∀ a b, ιI a ≠ ιJ b) ∧ IsUnit ((A.submatrix ιI ιJ).det)) :=
  rfl

/-- Characterization of `ZMod.HasInvOffDiagBlock`. -/
public theorem hasInvOffDiagBlock_iff {p n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod p)} {k : ℕ} :
    HasInvOffDiagBlock A k ↔
      ∃ ιI ιJ : Fin k → Fin n,
        Function.Injective ιI ∧ Function.Injective ιJ ∧
          (∀ a b, ιI a ≠ ιJ b) ∧ IsUnit ((A.submatrix ιI ιJ).det) :=
  Iff.rfl

/-- Extracts a maximal invertible off-diagonal block of `A` (possibly of size `0`). -/
public theorem exists_max_offDiagBlock {p n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    ∃ (k : ℕ) (ιI ιJ : Fin k → Fin n),
      Function.Injective ιI ∧ Function.Injective ιJ ∧
        (∀ a b, ιI a ≠ ιJ b) ∧ IsUnit ((A.submatrix ιI ιJ).det) ∧
        ¬ HasInvOffDiagBlock A (k + 1) := by
  classical
  let S_k : Finset ℕ := (Finset.range (n + 1)).filter (HasInvOffDiagBlock A)
  have h0_has : HasInvOffDiagBlock A 0 := by
    rw [hasInvOffDiagBlock_iff]
    refine ⟨Fin.elim0, Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a,
      fun a ↦ Fin.elim0 a, ?_⟩
    rw [Matrix.det_isEmpty]
    exact isUnit_one
  have hS_ne : S_k.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0_has⟩⟩
  let k : ℕ := S_k.max' hS_ne
  have hk_mem : k ∈ S_k := Finset.max'_mem S_k hS_ne
  obtain ⟨ιI, ιJ, hιI, hιJ, hdisj, hdet⟩ :=
    hasInvOffDiagBlock_iff.mp (Finset.mem_filter.mp hk_mem).2
  refine ⟨k, ιI, ιJ, hιI, hιJ, hdisj, hdet, fun hnext ↦ ?_⟩
  obtain ⟨ιI', ιJ', hιI', hιJ', hdisj', hdet'⟩ := hasInvOffDiagBlock_iff.mp hnext
  have hle : k + 1 ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective ιI' hιI'
  have hmem' : k + 1 ∈ S_k :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hasInvOffDiagBlock_iff.mpr ⟨ιI', ιJ', hιI', hιJ', hdisj', hdet'⟩⟩
  have hmax := Finset.le_max' S_k (k + 1) hmem'
  omega

private lemma schur_complement_eq_quadMatrix {p n k : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) (ZMod p)} {ιI ιJ : Fin k → Fin n}
    (hιI : Function.Injective ιI) (hιJ : Function.Injective ιJ) (hdisj : ∀ a b, ιI a ≠ ιJ b)
    (hdet : IsUnit ((A.submatrix ιI ιJ).det)) (hmax : ¬ HasInvOffDiagBlock A (k + 1))
    {u v : Fin n} (huI : ∀ a, ιI a ≠ u) (huJ : ∀ b, ιJ b ≠ u)
    (hvI : ∀ a, ιI a ≠ v) (hvJ : ∀ b, ιJ b ≠ v) (huv : u ≠ v) :
    A u v =
      ((Matrix.of fun (_ : Fin 1) (b : Fin k) ↦ A u (ιJ b)) *
        (A.submatrix ιI ιJ)⁻¹ *
        (Matrix.of fun (a : Fin k) (_ : Fin 1) ↦ A (ιI a) v)) 0 0 := by
  let A_IJ : Matrix (Fin k) (Fin k) (ZMod p) := A.submatrix ιI ιJ
  let col_v : Matrix (Fin k) (Fin 1) (ZMod p) := Matrix.of fun a _ ↦ A (ιI a) v
  let row_u : Matrix (Fin 1) (Fin k) (ZMod p) := Matrix.of fun _ b ↦ A u (ιJ b)
  let D_uv : Matrix (Fin 1) (Fin 1) (ZMod p) := Matrix.of fun _ _ ↦ A u v
  let ιI' : Fin (k + 1) → Fin n := Sum.elim ιI (fun _ : Fin 1 ↦ u) ∘ finSumFinEquiv.symm
  let ιJ' : Fin (k + 1) → Fin n := Sum.elim ιJ (fun _ : Fin 1 ↦ v) ∘ finSumFinEquiv.symm
  have hιI' : Function.Injective ιI' := Function.Injective.comp (fun x y hxy ↦ by
    rcases x with a | a <;> rcases y with b | b
    · exact congrArg Sum.inl (hιI hxy)
    · exact absurd hxy (huI a)
    · exact absurd hxy.symm (huI b)
    · exact congrArg Sum.inr (Subsingleton.elim a b)) finSumFinEquiv.symm.injective
  have hιJ' : Function.Injective ιJ' := Function.Injective.comp (fun x y hxy ↦ by
    rcases x with a | a <;> rcases y with b | b
    · exact congrArg Sum.inl (hιJ hxy)
    · exact absurd hxy (hvJ a)
    · exact absurd hxy.symm (hvJ b)
    · exact congrArg Sum.inr (Subsingleton.elim a b)) finSumFinEquiv.symm.injective
  have hdisj' : ∀ a b, ιI' a ≠ ιJ' b := fun a b h ↦ by
    rcases ha : finSumFinEquiv.symm a with x | x <;>
      rcases hb : finSumFinEquiv.symm b with y | y <;>
      simp only [ιI', ιJ', Function.comp_apply, ha, hb, Sum.elim_inl, Sum.elim_inr] at h
    exacts [hdisj x y h, hvI x h, huJ y h.symm, huv h]
  have hdet_zero : (A.submatrix ιI' ιJ').det = 0 := by
    by_contra hne
    exact hmax (hasInvOffDiagBlock_iff.mpr ⟨ιI', ιJ', hιI', hιJ', hdisj', Ne.isUnit hne⟩)
  have hsub_eq :
      (A.submatrix ιI' ιJ').submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks A_IJ col_v row_u D_uv := by
    ext i j
    rcases i with a | a <;> rcases j with b | b <;> simp [A_IJ, col_v, row_u, D_uv, ιI', ιJ']
  have hdet_block : (Matrix.fromBlocks A_IJ col_v row_u D_uv).det = 0 := by
    rw [← hsub_eq, Matrix.det_submatrix_equiv_self finSumFinEquiv, hdet_zero]
  cases (A_IJ.isUnit_iff_isUnit_det.mpr hdet).nonempty_invertible with
  | intro inv =>
    have hschur := Matrix.det_fromBlocks₁₁ A_IJ col_v row_u D_uv
    rw [hdet_block, Matrix.invOf_eq_nonsing_inv] at hschur
    have hschur0 := hdet.mul_right_eq_zero.mp hschur.symm
    rw [Matrix.det_unique] at hschur0; exact sub_eq_zero.mp hschur0

private lemma sum_prod_split_lt {n : ℕ} {M : Type*} [AddCommMonoid M] (K : Finset (Fin n))
    (f : Fin n → Fin n → M) :
    ∑ u ∈ K, ∑ v ∈ K, f u v =
      ∑ u ∈ K, f u u + ∑ u ∈ K, ∑ v ∈ K.filter (fun v ↦ u < v), (f u v + f v u) := by
  have h0 : ∑ u ∈ K, ∑ v ∈ K, f u v =
      ∑ u ∈ K, ∑ v ∈ K, ((if u = v then f u v else 0) + (if u < v then f u v else 0) +
        (if v < u then f u v else 0)) :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rcases lt_trichotomy u v with h | rfl | h
      · simp [h, h.ne, h.asymm]
      · simp
      · simp [h, h.ne.symm, h.asymm]
  rw [h0]; simp only [Finset.sum_add_distrib]
  have h1 : ∑ u ∈ K, ∑ v ∈ K, (if u = v then f u v else 0) = ∑ u ∈ K, f u u :=
    Finset.sum_congr rfl fun u hu ↦ by rw [Finset.sum_ite_eq]; simp only [hu, ↓reduceIte]
  rw [h1, Finset.sum_congr rfl (fun u _ ↦ (Finset.sum_filter _ _).symm),
    Finset.sum_comm (s := K),
    Finset.sum_congr rfl (fun u _ ↦ (Finset.sum_filter _ _).symm),
    add_assoc, ← Finset.sum_add_distrib]

private lemma linearComb_supp_sub {p n : ℕ} (K : Finset (Fin n)) (a : Fin n → ZMod p)
    (c₀ : ZMod p) :
    ∀ m ∈ (C c₀ + ∑ u ∈ K, C (a u) * X u).support, m.support ⊆ K := by
  classical
  intro m hm
  rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_sum] at hm
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [ite_eq_right (Ne.symm hm0), zero_add] at hm
    obtain ⟨u, huK, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_C_mul, coeff_X] at hu
    split_ifs at hu with heq
    · subst heq; simpa using huK
    · simp at hu

private noncomputable def equivImage {n k : ℕ} (ι : Fin k → Fin n) (hι : Function.Injective ι) :
    Fin k ≃ Finset.univ.image ι :=
  Equiv.ofBijective (fun a ↦ ⟨ι a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
    ⟨fun _ _ h ↦ hι (congrArg Subtype.val h), fun ⟨_, hi⟩ ↦
      let ⟨a, _, ha⟩ := Finset.mem_image.mp hi; ⟨a, Subtype.ext ha⟩⟩

/-- Schur complement rank-`3 * k` decomposition of a quadratic polynomial `P` over `ZMod p`
(`3 ≤ p` prime) around a maximal invertible off-diagonal block `(ιI, ιJ)` of `quadMatrix P`. -/
public theorem quad_schur_decomposition {p n k : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {ιI ιJ : Fin k → Fin n} (hιI : Function.Injective ιI) (hιJ : Function.Injective ιJ)
    (hdisj : ∀ a b, ιI a ≠ ιJ b)
    (hdet : IsUnit (((quadMatrix P).submatrix ιI ιJ).det))
    (hmax : ¬ HasInvOffDiagBlock (quadMatrix P) (k + 1)) :
    let I : Finset (Fin n) := Finset.univ.image ιI
    let J : Finset (Fin n) := Finset.univ.image ιJ
    let K : Finset (Fin n) := Finset.univ \ (I ∪ J)
    ∃ (L M y z : Fin k → MvPolynomial (Fin n) (ZMod p))
      (c : Fin n → ZMod p) (L₀ : MvPolynomial (Fin n) (ZMod p)),
      (∀ r, (L r).totalDegree ≤ 1) ∧
      (∀ r, (M r).totalDegree ≤ 1) ∧
      (∀ r, (y r).totalDegree ≤ 1) ∧
      (∀ r, (z r).totalDegree ≤ 1) ∧
      (∀ r, ∀ m ∈ (y r).support, m.support ⊆ K) ∧
      (∀ r, ∀ m ∈ (z r).support, m.support ⊆ K) ∧
      L₀.totalDegree ≤ 1 ∧
      (∀ m ∈ L₀.support, m.support ⊆ K) ∧
      P = ∑ r : Fin k, X (ιI r) * L r + ∑ r : Fin k, X (ιJ r) * M r +
        ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r +
        ∑ u ∈ K, C (c u) * X u ^ 2 + L₀ := by
  classical
  let A : Matrix (Fin n) (Fin n) (ZMod p) := quadMatrix P
  let I : Finset (Fin n) := Finset.univ.image ιI
  let J : Finset (Fin n) := Finset.univ.image ιJ
  let K : Finset (Fin n) := Finset.univ \ (I ∪ J)
  obtain ⟨L_I, P_V, hL_I_deg, hP_V_deg, hP_V_supp, hP_V_coeff, hP_splitI⟩ :=
    decompose_at_finset I hP
  obtain ⟨M_J, P_K, hM_J_deg, hP_K_deg, hP_K_supp, hP_K_coeff, hP_splitJ⟩ :=
    decompose_at_finset J hP_V_deg
  let hI_bij : Fin k ≃ I := equivImage ιI hιI
  let hJ_bij : Fin k ≃ J := equivImage ιJ hιJ
  let L := fun r ↦ L_I (hI_bij r)
  let M := fun r ↦ M_J (hJ_bij r)
  have hsumI : ∑ i : I, X i.1 * L_I i = ∑ r : Fin k, X (ιI r) * L r :=
    (Equiv.sum_comp hI_bij fun i ↦ X i.1 * L_I i).symm
  have hsumJ : ∑ j : J, X j.1 * M_J j = ∑ r : Fin k, X (ιJ r) * M r :=
    (Equiv.sum_comp hJ_bij fun j ↦ X j.1 * M_J j).symm
  have hP_K_supp' : ∀ m ∈ P_K.support, m.support ⊆ K := fun m hm ↦ by
    have hmJ := hP_K_supp m hm
    have hmI := hP_V_supp m (mem_support_iff.mpr (by
      rw [← hP_K_coeff m hmJ]; exact mem_support_iff.mp hm))
    exact fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hIJ ↦
      (Finset.mem_union.mp hIJ).elim (Finset.mem_sdiff.mp (hmI hx)).2
        (Finset.mem_sdiff.mp (hmJ hx)).2⟩
  have hP_K_coeff' : ∀ m : Fin n →₀ ℕ, m.support ⊆ K → P_K.coeff m = P.coeff m := fun m hmK ↦
    (hP_K_coeff m fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxJ ↦
      (Finset.mem_sdiff.mp (hmK hx)).2 (Finset.mem_union_right I hxJ)⟩).trans
      (hP_V_coeff m fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxI ↦
        (Finset.mem_sdiff.mp (hmK hx)).2 (Finset.mem_union_left J hxI)⟩)
  let A_IJ : Matrix (Fin k) (Fin k) (ZMod p) := A.submatrix ιI ιJ
  let KSub := {u : Fin n // u ∈ K}
  let A_IK : Matrix (Fin k) KSub (ZMod p) := Matrix.of fun a v ↦ A (ιI a) v.1
  let A_JK : Matrix (Fin k) KSub (ZMod p) := Matrix.of fun b u ↦ A (ιJ b) u.1
  let A_KJ : Matrix KSub (Fin k) (ZMod p) := Matrix.of fun u b ↦ A u.1 (ιJ b)
  have hA_KJ_eq : A_KJ = A_JKᵀ := by ext u b; exact (quadMatrix_isSymm P).apply (ιJ b) u.1
  let Bmat : Matrix KSub KSub (ZMod p) := A_KJ * A_IJ⁻¹ * A_IK
  let B (u v : Fin n) : ZMod p :=
    if hu : u ∈ K then if hv : v ∈ K then Bmat ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0
  have hB_uv {u v : Fin n} (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v) : B u v = A u v := by
    have hu_not := (Finset.mem_sdiff.mp hu).2; have hv_not := (Finset.mem_sdiff.mp hv).2
    have hsc := schur_complement_eq_quadMatrix hιI hιJ hdisj hdet hmax
      (fun a h ↦ hu_not (Finset.mem_union_left J (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)))
      (fun b h ↦ hu_not (Finset.mem_union_right I (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h⟩)))
      (fun a h ↦ hv_not (Finset.mem_union_left J (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)))
      (fun b h ↦ hv_not (Finset.mem_union_right I (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h⟩)))
      huv
    change B u v = quadMatrix P u v; rw [hsc]
    simp [B, hu, hv, Bmat, A_KJ, A_IK, A_IJ, A, Matrix.mul_apply, Finset.sum_mul]
  let y (r : Fin k) : MvPolynomial (Fin n) (ZMod p) := ∑ v : KSub, C (A_IK r v) * X v.1
  let z (r : Fin k) : MvPolynomial (Fin n) (ZMod p) :=
    ∑ u : KSub, C ((A_IJ⁻¹ᵀ * A_JK) r u) * X u.1
  let c (u : Fin n) : ZMod p := P.coeff (Finsupp.single u 2) - 2⁻¹ * B u u
  let L₀ : MvPolynomial (Fin n) (ZMod p) :=
    C (P_K.coeff 0) + ∑ u ∈ K, C (P_K.coeff (Finsupp.single u 1)) * X u
  have hy_eq (r : Fin k) :
      y r = C 0 + ∑ u ∈ K, C (if h : u ∈ K then A_IK r ⟨u, h⟩ else 0) * X u := by
    rw [map_zero, zero_add, ← Finset.sum_coe_sort K]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
  have hz_eq (r : Fin k) : z r =
      C 0 + ∑ u ∈ K, C (if h : u ∈ K then (A_IJ⁻¹ᵀ * A_JK) r ⟨u, h⟩ else 0) * X u := by
    rw [map_zero, zero_add, ← Finset.sum_coe_sort K]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
  refine ⟨L, M, y, z, c, L₀, fun r ↦ hL_I_deg (hI_bij r), fun r ↦ hM_J_deg (hJ_bij r),
    fun _ ↦ totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_mul _ _).trans (by simp),
    fun _ ↦ totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_mul _ _).trans (by simp),
    fun r m hm ↦ linearComb_supp_sub K _ 0 m (by rwa [← hy_eq r]),
    fun r m hm ↦ linearComb_supp_sub K _ 0 m (by rwa [← hz_eq r]),
    (totalDegree_add _ _).trans (max_le (by simp)
      (totalDegree_finsetSum_le fun u _ ↦ (totalDegree_mul _ _).trans (by simp))),
    linearComb_supp_sub K _ (P_K.coeff 0), ?_⟩
  · have hp2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
      omega
    have h2_mul : (2⁻¹ : ZMod p) * 2 = 1 := inv_mul_cancel₀ hp2
    have hzy_sum :
        ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r =
          ∑ u ∈ K, C (2⁻¹ * B u u) * X u ^ 2 +
            ∑ u ∈ K, ∑ v ∈ K.filter (fun v ↦ u < v), C (A u v) * (X u * X v) := by
      have hprod_sum :
          ∑ r : Fin k, z r * y r = ∑ u ∈ K, ∑ v ∈ K, C (B u v) * (X u * X v) := by
        have hstep (r : Fin k) : z r * y r = ∑ u : KSub, ∑ v : KSub,
            C ((A_IJ⁻¹ᵀ * A_JK) r u * A_IK r v) * (X u.1 * X v.1) := by
          dsimp only [z, y]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by simp only [map_mul]; ring
        simp_rw [hstep]
        rw [Finset.sum_comm, ← Finset.sum_coe_sort K]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm, ← Finset.sum_coe_sort K]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_mul, ← map_sum]; congr 2
        have hBT : Bmat = (A_IJ⁻¹ᵀ * A_JK)ᵀ * A_IK := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← hA_KJ_eq]
        dsimp only [B]; simp only [u.2, v.2, ↓reduceDIte]
        rw [hBT]; simp only [Matrix.mul_apply, Matrix.transpose_apply]; rfl
      have hoff : ∑ u ∈ K, ∑ v ∈ K.filter (fun v ↦ u < v),
            (C (B u v) * (X u * X v) + C (B v u) * (X v * X u)) =
          ∑ u ∈ K, ∑ v ∈ K.filter (fun v ↦ u < v), C (2 * A u v) * (X u * X v) :=
        Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
          have hlt := (Finset.mem_filter.mp hv).2; have hv_mem := (Finset.mem_filter.mp hv).1
          rw [hB_uv hu hv_mem hlt.ne, hB_uv hv_mem hu hlt.ne.symm]
          dsimp only [A]
          rw [(quadMatrix_isSymm P).apply u v, mul_comm (X v) (X u), ← add_mul, ← map_add, two_mul]
      calc ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r
          = C (2⁻¹ : ZMod p) * ∑ r : Fin k, z r * y r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = C (2⁻¹ : ZMod p) * (∑ u ∈ K, C (B u u) * X u ^ 2 +
              ∑ u ∈ K, ∑ v ∈ K.filter (fun v ↦ u < v), C (2 * A u v) * (X u * X v)) := by
            rw [hprod_sum, sum_prod_split_lt, hoff]; simp_rw [pow_two]
        _ = _ := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
            · exact Finset.sum_congr rfl fun u _ ↦ by rw [← mul_assoc, ← map_mul]
            · refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ ↦ by
                rw [← mul_assoc, ← map_mul, ← mul_assoc (2⁻¹ : ZMod p), h2_mul, one_mul]
    rw [hP_splitI, hsumI, hP_splitJ, hsumJ, quad_K_expansion K hP_K_deg hP_K_supp']
    have hcoeff_uv :
        ∑ u ∈ K, ∑ v ∈ K.filter (fun v ↦ u < v),
            C (P_K.coeff (Finsupp.single u 1 + Finsupp.single v 1)) * (X u * X v) =
          ∑ u ∈ K, ∑ v ∈ K.filter (fun v ↦ u < v), C (A u v) * (X u * X v) :=
      Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
        have hsub : (Finsupp.single u 1 + Finsupp.single v 1).support ⊆ K := fun x hx ↦ by
          rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h <;>
            rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
          exacts [hu, (Finset.mem_filter.mp hv).1]
        dsimp only [A]
        rw [hP_K_coeff' _ hsub, quadMatrix_apply, ite_eq_right (Finset.mem_filter.mp hv).2.ne]
    have hsum_sq :
        ∑ u ∈ K, C (P_K.coeff (Finsupp.single u 2)) * X u ^ 2 =
          ∑ u ∈ K, C (2⁻¹ * B u u) * X u ^ 2 + ∑ u ∈ K, C (c u) * X u ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hP_K_coeff' _ fun x hx ↦ by
        rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]]
      simp only [c, ← add_mul, ← map_add]; congr 2; ring
    rw [hcoeff_uv, hsum_sq]
    change _ = ∑ r : Fin k, X (ιI r) * L r + ∑ r : Fin k, X (ιJ r) * M r +
      ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r + ∑ u ∈ K, C (c u) * X u ^ 2 + L₀
    rw [hzy_sum]; dsimp only [L₀]; abel

end MaximalOffDiagBlock

end ZMod
