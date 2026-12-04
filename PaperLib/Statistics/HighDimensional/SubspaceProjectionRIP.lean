/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection
public import PaperLib.Optimization.Convex.SparseRecovery.Basic
public import PaperLib.Statistics.HighDimensional.PolytopeRecovery

/-!
# Restricted Isometry Subadditivity, Submatrix Gram Bounds, and Subspace Projections

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
quantitative restricted isometry subadditivity and column-subspace orthogonal projection bounds
for real matrices over arbitrary finite index types, building on `Matrix.ripConstant` from
`PaperLib.Statistics.HighDimensional.PolytopeRecovery`, `PaperLib.Optimization.colSubmatrix` from
`PaperLib.Optimization.Convex.SparseRecovery.Basic`, and `Matrix.orthColProjMatrix` /
`Matrix.orthComplementProjMatrix` from `PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection`:

1. **Order-$t$ RIP upper bound and Needell–Tropp subadditivity**:
   `PaperLib.Matrix.ripConstant_le_of_isRestrictedIsometry` and the Needell–Tropp subadditivity
   bound $\delta_{c r}(A) \le c\,\delta_{2 r}(A)$
   (`PaperLib.Matrix.ripConstant_mul_le_mul_two_mul`).
2. **Column-submatrix Gram positive definiteness**: positive definiteness of $(A_S)^\top A_S$
   under $\delta_{|S|}(A) < 1$ (`PaperLib.Matrix.IsRestrictedIsometry.posDef_colSubmatrix_gram`),
   identification of `Matrix.orthColProjMatrix (PaperLib.Optimization.colSubmatrix A S)` with
   $A_S (A_S^\top A_S)^{-1} A_S^\top$
   (`PaperLib.Matrix.IsRestrictedIsometry.colSubmatrix_mul_pinv_eq`), and inverse Gram $\ell_2$
   operator bounds
   (`PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_inv_colSubmatrix_gram_mulVec_le`).
3. **Disjoint-support projection and Schur-complement bounds**: the Dai–Milenkovic projected RIP
   bounds $\|P_{A_L} A_S a\|_2 \le \frac{\delta}{\sqrt{1 - \delta}} \|a\|_2$ and
   $\|A_Q^\top P_{A_L} A_S a\|_2 \le \frac{\delta_1 \delta_2}{1 - \delta_L} \|a\|_2$
   (`PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_colProj_colSubmatrix_mulVec_le`,
   `PaperLib.Matrix.IsRestrictedIsometry.vecL2Norm_colSubmatrix_transpose_colProj_le`), together
   with positive definiteness and quadratic-form bounds for the Schur complement
   $A_{S_1}^\top (I - P_{A_{S_2}}) A_{S_1}$
   (`PaperLib.Matrix.IsRestrictedIsometry.posDef_schurComplement_colSubmatrix`,
   `PaperLib.Matrix.IsRestrictedIsometry.inv_schurComplement_colSubmatrix_quadratic_ge`).

## Main definitions

No new public definitions; this module proves results about `Matrix.ripConstant`,
`Matrix.IsRestrictedIsometry`, `PaperLib.Optimization.colSubmatrix`, `Matrix.orthColProjMatrix`,
and `Matrix.orthComplementProjMatrix`.

## Main results

Inside `namespace PaperLib.Matrix`:

- `ripConstant_le_of_isRestrictedIsometry`, `ripConstant_mul_le_mul_two_mul`.
- `IsRestrictedIsometry.posDef_colSubmatrix_gram`,
  `IsRestrictedIsometry.colSubmatrix_mul_pinv_eq`,
  `IsRestrictedIsometry.vecL2Norm_inv_colSubmatrix_gram_mulVec_le`,
  `IsRestrictedIsometry.vecL2Norm_colProj_colSubmatrix_mulVec_le`,
  `IsRestrictedIsometry.vecL2Norm_colSubmatrix_transpose_colProj_le`,
  `IsRestrictedIsometry.posDef_schurComplement_colSubmatrix`,
  `IsRestrictedIsometry.inv_schurComplement_colSubmatrix_quadratic_ge`.

## References

- W. Dai and O. Milenkovic, *Subspace pursuit for compressive sensing signal reconstruction*,
  IEEE Trans. Inform. Theory **55** (2009), no. 5, 2230–2249, `doi:10.1109/tit.2009.2016006`.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, New York, 2013, `doi:10.1007/978-0-8176-4948-7`.
- D. Needell and J. A. Tropp, *CoSaMP: Iterative signal recovery from incomplete and inaccurate
  samples*, Appl. Comput. Harmon. Anal. **26** (2009), no. 3, 301–321,
  `doi:10.1016/j.acha.2008.07.002`.

## Tags

restricted isometry property, compressive sensing, subspace projection, Schur complement,
Gram matrix
-/

public section

open Matrix
open PaperLib.Optimization (colSubmatrix colSubmatrix_apply)

namespace PaperLib.Matrix

/-! ### 1. Order-$t$ Restricted Isometry Constant Subadditivity -/

section RipConstant

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Any valid RIP distortion $\delta$ upper-bounds `Matrix.ripConstant A t`. -/
theorem ripConstant_le_of_isRestrictedIsometry {A : Matrix m n ℝ} {t : ℕ} {δ : ℝ}
    (h : A.IsRestrictedIsometry t δ) : A.ripConstant t ≤ δ :=
  (ripConstant_le_iff A t δ).mpr ⟨h.delta_nonneg, h⟩

private lemma exists_finset_partition_le {α : Type*} [DecidableEq α] (r : ℕ) :
    ∀ (c : ℕ) (S : Finset α), S.card ≤ c * r →
      ∃ B : Fin c → Finset α,
        (∀ i, (B i).card ≤ r) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        (Finset.univ.biUnion B = S)
  | 0, S, hS => by
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hS))
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp [hS0]⟩
  | c + 1, S, hS => by
      obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right r S.card)
      have hrem_card : (S \ B₀).card ≤ c * r := by
        rw [Finset.card_sdiff_of_subset hB₀_sub, hB₀_card]
        have hmin : min r S.card = r ∨ min r S.card = S.card := min_choice r S.card
        have hmul : (c + 1) * r = c * r + r := Nat.succ_mul c r
        omega
      obtain ⟨B', hB'_card, hB'_disj, hB'_union⟩ :=
        exists_finset_partition_le r c (S \ B₀) hrem_card
      have hdisj₀ : ∀ j', Disjoint B₀ (B' j') := by
        intro j'
        refine Finset.disjoint_left.mpr fun x hx₀ hxj ↦ ?_
        have hx_sdiff : x ∈ S \ B₀ := hB'_union ▸ Finset.mem_biUnion.mpr
          ⟨j', Finset.mem_univ j', hxj⟩
        exact (Finset.mem_sdiff.mp hx_sdiff).2 hx₀
      refine ⟨Fin.cons B₀ B', ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hB₀_card.trans_le (Nat.min_le_left r S.card)
        · intro j; exact hB'_card j
      · intro i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · intro hij; exact (hij rfl).elim
        · intro j' _
          rw [Fin.cons_zero, Fin.cons_succ]
          exact hdisj₀ j'
        · intro i' _
          rw [Fin.cons_succ, Fin.cons_zero]
          exact (hdisj₀ i').symm
        · intro i' j' hij
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hB'_disj j' i' (fun h ↦ hij (congrArg Fin.succ h))
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hxi⟩
          refine Fin.cases ?_ ?_ i hxi
          · intro hx₀; exact hB₀_sub hx₀
          · intro j hxj
            have hx_sdiff : x ∈ S \ B₀ := hB'_union ▸ Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_univ j, hxj⟩
            exact (Finset.mem_sdiff.mp hx_sdiff).1
        · intro hxS
          by_cases hx₀ : x ∈ B₀
          · exact ⟨0, hx₀⟩
          · have hx_sdiff : x ∈ S \ B₀ := Finset.mem_sdiff.mpr ⟨hxS, hx₀⟩
            rw [← hB'_union, Finset.mem_biUnion] at hx_sdiff
            obtain ⟨j, _, hxj⟩ := hx_sdiff
            exact ⟨j.succ, hxj⟩

/-- **Needell–Tropp (2009) *CoSaMP* Corollary 3.4**: for all integers $c, r \ge 0$,
$\delta_{c r}(A) \le c \cdot \delta_{2 r}(A)$. -/
theorem ripConstant_mul_le_mul_two_mul (A : Matrix m n ℝ) (c r : ℕ) :
    A.ripConstant (c * r) ≤ (c : ℝ) * A.ripConstant (2 * r) := by
  classical
  set δ₂ : ℝ := A.ripConstant (2 * r)
  have hRIP₂ : A.IsRestrictedIsometry (2 * r) δ₂ := A.isRestrictedIsometry_ripConstant (2 * r)
  refine ripConstant_le_of_isRestrictedIsometry ?_
  rw [isRestrictedIsometry_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg c) hRIP₂.delta_nonneg, fun v hv ↦ ?_⟩
  -- Step 1: partition the support of `v` into `c` disjoint blocks of cardinality at most `r`
  obtain ⟨S, hS, hv0⟩ := hv
  obtain ⟨B, hB_card, hB_disj, hB_union⟩ := exists_finset_partition_le r c S hS
  let u : Fin c → (n → ℝ) := fun i ↦ vecRestrict (B i) v
  have hv_sum : v = ∑ i : Fin c, u i := by
    ext j
    rw [Finset.sum_apply]
    by_cases hjS : j ∈ S
    · rw [← hB_union, Finset.mem_biUnion] at hjS
      obtain ⟨i₀, _, hji₀⟩ := hjS
      rw [Finset.sum_eq_single i₀]
      · simp [u, hji₀]
      · intro i _ hne
        have hnot : j ∉ B i := Finset.disjoint_left.mp (hB_disj i₀ i hne.symm) hji₀
        simp [u, hnot]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    · rw [hv0 j hjS, Finset.sum_eq_zero]
      intro i _
      have hnot : j ∉ B i := fun h ↦ hjS (hB_union ▸ Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, h⟩)
      simp [u, hnot]
  -- Step 2: orthogonal decomposition of `‖v‖₂²` and bilinear expansion of `‖A v‖₂²`
  have hdot_zero : ∀ i j : Fin c, i ≠ j → dotProduct (u i) (u j) = 0 := by
    intro i j hij
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k ∈ B i
    · have hkj : k ∉ B j := Finset.disjoint_left.mp (hB_disj i j hij) hki
      simp [u, hkj]
    · simp [u, hki]
  have hnorm_sq_v : vecL2NormSq v = ∑ i : Fin c, vecL2NormSq (u i) := by
    conv_lhs => rw [hv_sum]
    simp only [vecL2NormSq_eq_dotProduct, sum_dotProduct, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hne; exact hdot_zero j i hne
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hAv_sum : A *ᵥ v = ∑ i : Fin c, A *ᵥ (u i) := by
    conv_lhs => rw [hv_sum]
    rw [mulVec_sum]
  have hnorm_sq_Av : vecL2NormSq (A *ᵥ v) =
      ∑ i : Fin c, ∑ j : Fin c, dotProduct (A *ᵥ u i) (A *ᵥ u j) := by
    rw [hAv_sum]
    simp only [vecL2NormSq_eq_dotProduct, sum_dotProduct, dotProduct_sum]
    exact Finset.sum_comm
  -- Step 3: diagonal and off-diagonal order-`2r` RIP bounds
  have hdiag : ∀ i : Fin c,
      |vecL2NormSq (A *ᵥ u i) - vecL2NormSq (u i)| ≤ δ₂ * vecL2NormSq (u i) := by
    intro i
    have hsp : IsSparseVec (2 * r) (u i) :=
      (isSparseVec_vecRestrict (B i) v).mono ((hB_card i).trans (by omega))
    exact abs_le.mpr ⟨by linarith [hRIP₂.lower_bound hsp], by linarith [hRIP₂.upper_bound hsp]⟩
  have hoff : ∀ i j : Fin c, i ≠ j →
      |dotProduct (A *ᵥ u i) (A *ᵥ u j)| ≤ δ₂ * vecL2Norm (u i) * vecL2Norm (u j) := by
    intro i j hij
    have hcard : (B i ∪ B j).card ≤ 2 * r :=
      (Finset.card_union_le _ _).trans (by have := hB_card i; have := hB_card j; omega)
    exact hRIP₂.abs_dotProduct_mulVec_le_of_disjoint (hB_disj i j hij) hcard
      (fun k hk ↦ by simp [u, hk]) (fun k hk ↦ by simp [u, hk])
  -- Step 4: combine via Cauchy–Schwarz `(∑ ‖u_i‖₂)² ≤ c ∑ ‖u_i‖₂²`
  have hdiff : |vecL2NormSq (A *ᵥ v) - vecL2NormSq v| ≤ (c : ℝ) * δ₂ * vecL2NormSq v := by
    have hsplit : vecL2NormSq (A *ᵥ v) - vecL2NormSq v =
        ∑ i : Fin c, ∑ j : Fin c,
          (if i = j then vecL2NormSq (A *ᵥ u i) - vecL2NormSq (u i)
           else dotProduct (A *ᵥ u i) (A *ᵥ u j)) := by
      rw [hnorm_sq_Av, hnorm_sq_v, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, vecL2NormSq_eq_dotProduct]
      rw [add_sub_right_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hne]
    have hterm : ∀ i j : Fin c,
        |if i = j then vecL2NormSq (A *ᵥ u i) - vecL2NormSq (u i)
         else dotProduct (A *ᵥ u i) (A *ᵥ u j)| ≤
          δ₂ * vecL2Norm (u i) * vecL2Norm (u j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        calc |vecL2NormSq (A *ᵥ u i) - vecL2NormSq (u i)|
          _ ≤ δ₂ * vecL2NormSq (u i) := hdiag i
          _ = δ₂ * vecL2Norm (u i) * vecL2Norm (u i) := by
              rw [← sq_vecL2Norm, sq, mul_assoc]
      · simp only [hij, ↓reduceIte]
        exact hoff i j hij
    have hcs : (∑ i : Fin c, vecL2Norm (u i)) ^ 2 ≤ (c : ℝ) * ∑ i : Fin c, vecL2NormSq (u i) := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_vecL2Norm] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin c ↦ (1 : ℝ))
          (fun i ↦ vecL2Norm (u i))
    rw [hsplit]
    calc |∑ i : Fin c, ∑ j : Fin c,
            (if i = j then vecL2NormSq (A *ᵥ u i) - vecL2NormSq (u i)
             else dotProduct (A *ᵥ u i) (A *ᵥ u j))|
      _ ≤ ∑ i : Fin c, ∑ j : Fin c,
            |if i = j then vecL2NormSq (A *ᵥ u i) - vecL2NormSq (u i)
             else dotProduct (A *ᵥ u i) (A *ᵥ u j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin c, ∑ j : Fin c, δ₂ * vecL2Norm (u i) * vecL2Norm (u j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = δ₂ * (∑ i : Fin c, vecL2Norm (u i)) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ δ₂ * ((c : ℝ) * ∑ i : Fin c, vecL2NormSq (u i)) :=
          mul_le_mul_of_nonneg_left hcs hRIP₂.delta_nonneg
      _ = (c : ℝ) * δ₂ * vecL2NormSq v := by rw [← hnorm_sq_v]; ring
  rw [abs_le] at hdiff
  exact ⟨by linarith, by linarith⟩

end RipConstant

/-! ### 2. Column Submatrices, Gram Positive Definiteness, and Orthogonal Projections -/

section ColSubmatrixDefs

private noncomputable def extendSubVec {n : Type*} [DecidableEq n] (S : Finset n) (a : S → ℝ) :
    n → ℝ :=
  fun j ↦ if hj : j ∈ S then a ⟨j, hj⟩ else 0

private lemma extendSubVec_mem {n : Type*} [DecidableEq n] (S : Finset n) (a : S → ℝ) (j : S) :
    extendSubVec S a j.1 = a j := by
  simp [extendSubVec, j.2]

private lemma extendSubVec_not_mem {n : Type*} [DecidableEq n] (S : Finset n) (a : S → ℝ) {j : n}
    (hj : j ∉ S) : extendSubVec S a j = 0 := by
  simp [extendSubVec, hj]

private lemma isSparseVec_extendSubVec {n : Type*} [DecidableEq n] (S : Finset n) (a : S → ℝ) :
    IsSparseVec S.card (extendSubVec S a) :=
  ⟨S, le_rfl, fun _ hj ↦ extendSubVec_not_mem S a hj⟩

private lemma vecL2NormSq_extendSubVec {n : Type*} [Fintype n] [DecidableEq n] (S : Finset n)
    (a : S → ℝ) : vecL2NormSq (extendSubVec S a) = vecL2NormSq a := by
  rw [vecL2NormSq_def, vecL2NormSq_def,
    ← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by
      rw [extendSubVec_not_mem S a hj]; norm_num),
    ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [extendSubVec_mem]

private lemma vecL2Norm_extendSubVec {n : Type*} [Fintype n] [DecidableEq n] (S : Finset n)
    (a : S → ℝ) : vecL2Norm (extendSubVec S a) = vecL2Norm a := by
  rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_extendSubVec]

private lemma mulVec_extendSubVec {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (S : Finset n) (a : S → ℝ) : A *ᵥ extendSubVec S a = (colSubmatrix A S) *ᵥ a := by
  ext i
  simp only [mulVec, dotProduct, colSubmatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by
      rw [extendSubVec_not_mem S a hj, mul_zero]),
    ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [extendSubVec_mem]

private lemma colSubmatrix_gram_quadratic {m n : Type*} [Fintype m] (A : Matrix m n ℝ)
    (S : Finset n) (a : S → ℝ) :
    dotProduct a (((colSubmatrix A S)ᵀ * colSubmatrix A S) *ᵥ a) =
      vecL2NormSq ((colSubmatrix A S) *ᵥ a) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec, vecL2NormSq_eq_dotProduct]

private lemma vecL2NormSq_pos_of_ne_zero {J : Type*} [Fintype J] {a : J → ℝ} (ha : a ≠ 0) :
    0 < vecL2NormSq a := by
  rw [← sq_vecL2Norm]
  exact sq_pos_of_ne_zero fun h ↦ ha (vecL2Norm_eq_zero_iff.mp h)

private lemma le_of_sq_le_mul_nonneg {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hsq : x ^ 2 ≤ c * x) :
    x ≤ c := by
  rcases eq_or_lt_of_le hx with hx0 | hx_pos
  · rw [← hx0]; exact hc
  · nlinarith

private lemma posDef_mulVec_nonsing_inv {J : Type*} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℝ} (hM : M.PosDef) (u : J → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ u) = u := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, one_mulVec]

private lemma dotProduct_mulVec_eq_of_isSymm_idem {m : Type*} [Fintype m]
    {P : Matrix m m ℝ} (hPsym : P.IsSymm) (hPidem : P * P = P) (u v : m → ℝ) :
    dotProduct u (P *ᵥ v) = dotProduct (P *ᵥ u) (P *ᵥ v) := by
  calc dotProduct u (P *ᵥ v)
    _ = dotProduct u ((Pᵀ * P) *ᵥ v) := by rw [hPsym.eq, hPidem]
    _ = dotProduct u (Pᵀ *ᵥ (P *ᵥ v)) := by rw [← mulVec_mulVec]
    _ = dotProduct (P *ᵥ v) (P *ᵥ u) := dotProduct_transpose_mulVec P u (P *ᵥ v)
    _ = dotProduct (P *ᵥ u) (P *ᵥ v) := dotProduct_comm _ _

private lemma vecL2NormSq_mulVec_of_isSymm_idem {m : Type*} [Fintype m]
    {P : Matrix m m ℝ} (hPsym : P.IsSymm) (hPidem : P * P = P) (v : m → ℝ) :
    vecL2NormSq (P *ᵥ v) = dotProduct v (P *ᵥ v) := by
  rw [vecL2NormSq_eq_dotProduct, ← dotProduct_mulVec_eq_of_isSymm_idem hPsym hPidem]

private lemma colSubmatrix_conj_quadratic {m n : Type*} [Fintype m] (A : Matrix m n ℝ)
    (S : Finset n) (M : Matrix m m ℝ) (a : S → ℝ) :
    dotProduct a (((colSubmatrix A S)ᵀ * M * colSubmatrix A S) *ᵥ a) =
      dotProduct ((colSubmatrix A S) *ᵥ a) (M *ᵥ ((colSubmatrix A S) *ᵥ a)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

end ColSubmatrixDefs

section ColumnSubmatrices

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Under $\mathrm{RIP}(|S|, \delta)$ with $\delta < 1$, the column-submatrix Gram matrix
$(A_S)^\top A_S$ is positive definite. -/
theorem IsRestrictedIsometry.posDef_colSubmatrix_gram
    {A : Matrix m n ℝ} {S : Finset n} {δ : ℝ}
    (hA : A.IsRestrictedIsometry S.card δ) (hδ : δ < 1) :
    ((colSubmatrix A S)ᵀ * colSubmatrix A S).PosDef := by
  classical
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, Matrix.transpose_mul], fun a ha ↦ ?_⟩
  simp only [star_trivial]
  have ha_sq : 0 < vecL2NormSq a := vecL2NormSq_pos_of_ne_zero ha
  have hlow := hA.lower_bound (isSparseVec_extendSubVec S a)
  rw [mulVec_extendSubVec, vecL2NormSq_extendSubVec, ← colSubmatrix_gram_quadratic] at hlow
  have hpos : 0 < (1 - δ) * vecL2NormSq a := mul_pos (by linarith) ha_sq
  linarith

private lemma colSubmatrix_mulVec_injective {A : Matrix m n ℝ} {S : Finset n} {δ : ℝ}
    (hA : A.IsRestrictedIsometry S.card δ) (hδ : δ < 1) :
    Function.Injective (colSubmatrix A S).mulVec := by
  classical
  have hpd := posDef_iff_dotProduct_mulVec.mp
    (IsRestrictedIsometry.posDef_colSubmatrix_gram hA hδ)
  intro a b hab
  have h0 : ((colSubmatrix A S)ᵀ * colSubmatrix A S) *ᵥ (a - b) = 0 := by
    rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, hab, sub_self]
  by_contra hne
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hpd.2 hsub_ne
  rw [h0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Under $\mathrm{RIP}(|S|, \delta)$ with $\delta < 1$, the orthogonal projection
`Matrix.orthColProjMatrix (PaperLib.Optimization.colSubmatrix A S)` onto the column space of $A_S$
equals $A_S (A_S^\top A_S)^{-1} A_S^\top$. -/
theorem IsRestrictedIsometry.colSubmatrix_mul_pinv_eq [DecidableEq n]
    {A : Matrix m n ℝ} {S : Finset n} {δ : ℝ}
    (hA : A.IsRestrictedIsometry S.card δ) (hδ : δ < 1) :
    orthColProjMatrix (colSubmatrix A S) =
      colSubmatrix A S * ((colSubmatrix A S)ᵀ * colSubmatrix A S)⁻¹ * (colSubmatrix A S)ᵀ := by
  have hinj := colSubmatrix_mulVec_injective hA hδ
  rw [orthColProjMatrix_def, pinv_eq_of_mulVec_injective hinj,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Under $\mathrm{RIP}(|S|, \delta)$ with $\delta < 1$, the inverse Gram matrix satisfies
$\|((A_S)^\top A_S)^{-1} u\|_2 \le (1 - \delta)^{-1} \|u\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_inv_colSubmatrix_gram_mulVec_le [DecidableEq n]
    {A : Matrix m n ℝ} {S : Finset n} {δ : ℝ}
    (hA : A.IsRestrictedIsometry S.card δ) (hδ : δ < 1) (u : S → ℝ) :
    vecL2Norm (((colSubmatrix A S)ᵀ * colSubmatrix A S)⁻¹ *ᵥ u) ≤ (1 - δ)⁻¹ * vecL2Norm u := by
  set G : Matrix S S ℝ := (colSubmatrix A S)ᵀ * colSubmatrix A S
  set z : S → ℝ := G⁻¹ *ᵥ u
  have hGz : G *ᵥ z = u :=
    posDef_mulVec_nonsing_inv (IsRestrictedIsometry.posDef_colSubmatrix_gram hA hδ) u
  have hlow := hA.lower_bound (isSparseVec_extendSubVec S z)
  rw [mulVec_extendSubVec, vecL2NormSq_extendSubVec, ← colSubmatrix_gram_quadratic] at hlow
  change (1 - δ) * vecL2NormSq z ≤ dotProduct z (G *ᵥ z) at hlow
  rw [hGz] at hlow
  have hcs : dotProduct z u ≤ vecL2Norm z * vecL2Norm u :=
    (le_abs_self _).trans (abs_dotProduct_le_vecL2Norm_mul z u)
  have h1δ : 0 < 1 - δ := by linarith
  have hsq : (vecL2Norm z) ^ 2 ≤ ((1 - δ)⁻¹ * vecL2Norm u) * vecL2Norm z := by
    have hmul : (1 - δ) * (vecL2Norm z) ^ 2 ≤ vecL2Norm z * vecL2Norm u := by
      rw [sq_vecL2Norm]; linarith
    calc (vecL2Norm z) ^ 2
      _ = (1 - δ)⁻¹ * ((1 - δ) * (vecL2Norm z) ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1δ.ne', one_mul]
      _ ≤ (1 - δ)⁻¹ * (vecL2Norm z * vecL2Norm u) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1δ.le)
      _ = ((1 - δ)⁻¹ * vecL2Norm u) * vecL2Norm z := by ring
  exact le_of_sq_le_mul_nonneg (vecL2Norm_nonneg z)
    (mul_nonneg (inv_nonneg.mpr h1δ.le) (vecL2Norm_nonneg u)) hsq

end ColumnSubmatrices

/-! ### 3. Disjoint-Support Orthogonal Projections and Schur Complement Bounds -/

section DisjointProjections

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma vecL2Norm_colProj_colSubmatrix_mulVec_le_of_rip
    {A : Matrix m n ℝ} {S L : Finset n} {δS δL : ℝ}
    (hSL : Disjoint S L)
    (hAS : A.IsRestrictedIsometry (S.card + L.card) δS)
    (hAL : A.IsRestrictedIsometry L.card δL)
    (hδL : δL < 1) (a : S → ℝ) :
    vecL2Norm (orthColProjMatrix (colSubmatrix A L) *ᵥ ((colSubmatrix A S) *ᵥ a)) ≤
      (δS / Real.sqrt (1 - δL)) * vecL2Norm a := by
  classical
  set P : Matrix m m ℝ := orthColProjMatrix (colSubmatrix A L)
  set G : Matrix L L ℝ := (colSubmatrix A L)ᵀ * colSubmatrix A L
  set v : m → ℝ := (colSubmatrix A S) *ᵥ a
  set u : L → ℝ := (colSubmatrix A L)ᵀ *ᵥ v
  -- Step 1: bound `‖A_Lᵀ A_S a‖₂ ≤ δ_S ‖a‖₂` by disjoint-support near-orthogonality
  have hu_bound : vecL2Norm u ≤ δS * vecL2Norm a := by
    have hcard : (L ∪ S).card ≤ S.card + L.card :=
      (Finset.card_union_le L S).trans (by rw [Nat.add_comm])
    have hdot : ∀ z : L → ℝ, |dotProduct z u| ≤ δS * vecL2Norm z * vecL2Norm a := by
      intro z
      have heq : dotProduct z u =
          dotProduct (A *ᵥ extendSubVec L z) (A *ᵥ extendSubVec S a) := by
        rw [mulVec_extendSubVec, mulVec_extendSubVec, dotProduct_transpose_mulVec, dotProduct_comm]
      rw [heq]
      simpa only [vecL2Norm_extendSubVec] using
        hAS.abs_dotProduct_mulVec_le_of_disjoint hSL.symm hcard
          (fun j hj ↦ extendSubVec_not_mem L z hj)
          (fun j hj ↦ extendSubVec_not_mem S a hj)
    have hsq : (vecL2Norm u) ^ 2 ≤ (δS * vecL2Norm a) * vecL2Norm u := calc
      (vecL2Norm u) ^ 2 = dotProduct u u := by rw [sq_vecL2Norm, vecL2NormSq_eq_dotProduct]
      _ ≤ |dotProduct u u| := le_abs_self _
      _ ≤ δS * vecL2Norm u * vecL2Norm a := hdot u
      _ = (δS * vecL2Norm a) * vecL2Norm u := by ring
    exact le_of_sq_le_mul_nonneg (vecL2Norm_nonneg u)
      (mul_nonneg hAS.delta_nonneg (vecL2Norm_nonneg a)) hsq
  -- Step 2: rewrite `‖P v‖₂² = u ⬝ᵥ (G⁻¹ u)` and combine with the inverse Gram bound
  have h1δL : 0 < 1 - δL := by linarith
  have hproj_sq : vecL2NormSq (P *ᵥ v) = dotProduct u (G⁻¹ *ᵥ u) := by
    have hP_eq : P = colSubmatrix A L * G⁻¹ * (colSubmatrix A L)ᵀ :=
      IsRestrictedIsometry.colSubmatrix_mul_pinv_eq hAL hδL
    calc vecL2NormSq (P *ᵥ v)
      _ = dotProduct v (P *ᵥ v) :=
          vecL2NormSq_mulVec_of_isSymm_idem
            (isSymm_orthColProjMatrix _) (orthColProjMatrix_mul_self _) v
      _ = dotProduct v (colSubmatrix A L *ᵥ (G⁻¹ *ᵥ u)) := by
          rw [hP_eq, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = dotProduct u (G⁻¹ *ᵥ u) := by
          rw [← dotProduct_transpose_mulVec (colSubmatrix A L), dotProduct_comm]
  rw [vecL2Norm_def, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (div_nonneg hAS.delta_nonneg (Real.sqrt_nonneg _)) (vecL2Norm_nonneg a), ?_⟩
  rw [hproj_sq]
  calc dotProduct u (G⁻¹ *ᵥ u)
    _ ≤ |dotProduct u (G⁻¹ *ᵥ u)| := le_abs_self _
    _ ≤ vecL2Norm u * vecL2Norm (G⁻¹ *ᵥ u) := abs_dotProduct_le_vecL2Norm_mul _ _
    _ ≤ vecL2Norm u * ((1 - δL)⁻¹ * vecL2Norm u) :=
        mul_le_mul_of_nonneg_left
          (IsRestrictedIsometry.vecL2Norm_inv_colSubmatrix_gram_mulVec_le hAL hδL u)
          (vecL2Norm_nonneg u)
    _ = (1 - δL)⁻¹ * (vecL2Norm u) ^ 2 := by ring
    _ ≤ (1 - δL)⁻¹ * (δS * vecL2Norm a) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (vecL2Norm_nonneg u) hu_bound 2) (inv_nonneg.mpr h1δL.le)
    _ = ((δS / Real.sqrt (1 - δL)) * vecL2Norm a) ^ 2 := by
        have hsq_rt : Real.sqrt (1 - δL) ^ 2 = 1 - δL := Real.sq_sqrt h1δL.le
        have hrt_ne : Real.sqrt (1 - δL) ≠ 0 := (Real.sqrt_pos.mpr h1δL).ne'
        field_simp [h1δL.ne', hrt_ne]
        rw [hsq_rt]
        ring

/-- **Dai–Milenkovic (2009) Lemma 2 (Part 1)**: for disjoint supports $S, L \subseteq n$ and
$A$ satisfying $\mathrm{RIP}(|S| + |L|, \delta)$ with $\delta < 1$,
$\|P_{A_L} A_S a\|_2 \le \frac{\delta}{\sqrt{1 - \delta}} \|a\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_colProj_colSubmatrix_mulVec_le
    {A : Matrix m n ℝ} {S L : Finset n} {δ : ℝ}
    (hdisj : Disjoint S L) (hA : A.IsRestrictedIsometry (S.card + L.card) δ) (hδ : δ < 1)
    (a : S → ℝ) :
    vecL2Norm (orthColProjMatrix (colSubmatrix A L) *ᵥ ((colSubmatrix A S) *ᵥ a)) ≤
      (δ / Real.sqrt (1 - δ)) * vecL2Norm a :=
  vecL2Norm_colProj_colSubmatrix_mulVec_le_of_rip hdisj hA (hA.mono (Nat.le_add_left _ _) le_rfl)
    hδ a

/-- **Dai–Milenkovic (2009) Lemma 2 (Part 2)**: for supports $S, Q \subseteq n$ both disjoint from
$L \subseteq n$, if $A$ satisfies $\mathrm{RIP}(|S| + |L|, \delta_1)$,
$\mathrm{RIP}(|Q| + |L|, \delta_2)$, and $\mathrm{RIP}(|L|, \delta_L)$ with $\delta_L < 1$, then
$\|A_Q^\top P_{A_L} A_S a\|_2 \le \frac{\delta_1 \delta_2}{1 - \delta_L} \|a\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_colSubmatrix_transpose_colProj_le
    {A : Matrix m n ℝ} {S Q L : Finset n} {δ₁ δ₂ δL : ℝ}
    (hSL : Disjoint S L) (hQL : Disjoint Q L)
    (hA₁ : A.IsRestrictedIsometry (S.card + L.card) δ₁)
    (hA₂ : A.IsRestrictedIsometry (Q.card + L.card) δ₂)
    (hAL : A.IsRestrictedIsometry L.card δL)
    (hδL : δL < 1) (a : S → ℝ) :
    vecL2Norm ((colSubmatrix A Q)ᵀ *ᵥ
      (orthColProjMatrix (colSubmatrix A L) *ᵥ ((colSubmatrix A S) *ᵥ a))) ≤
      (δ₁ * δ₂ / (1 - δL)) * vecL2Norm a := by
  set P : Matrix m m ℝ := orthColProjMatrix (colSubmatrix A L)
  set v : m → ℝ := (colSubmatrix A S) *ᵥ a
  set w : Q → ℝ := (colSubmatrix A Q)ᵀ *ᵥ (P *ᵥ v)
  have h1δL : 0 < 1 - δL := by linarith
  have hdot : ∀ b : Q → ℝ, |dotProduct b w| ≤ (δ₁ * δ₂ / (1 - δL)) * vecL2Norm b * vecL2Norm a := by
    intro b
    set ub : m → ℝ := (colSubmatrix A Q) *ᵥ b
    have heq : dotProduct b w = dotProduct (P *ᵥ ub) (P *ᵥ v) := by
      calc dotProduct b w
        _ = dotProduct (P *ᵥ v) ub := dotProduct_transpose_mulVec (colSubmatrix A Q) b (P *ᵥ v)
        _ = dotProduct ub (P *ᵥ v) := dotProduct_comm _ _
        _ = dotProduct (P *ᵥ ub) (P *ᵥ v) :=
            dotProduct_mulVec_eq_of_isSymm_idem
              (isSymm_orthColProjMatrix _) (orthColProjMatrix_mul_self _) ub v
    rw [heq]
    have hb_sharp := vecL2Norm_colProj_colSubmatrix_mulVec_le_of_rip hQL hA₂ hAL hδL b
    have ha_sharp := vecL2Norm_colProj_colSubmatrix_mulVec_le_of_rip hSL hA₁ hAL hδL a
    calc |dotProduct (P *ᵥ ub) (P *ᵥ v)|
      _ ≤ vecL2Norm (P *ᵥ ub) * vecL2Norm (P *ᵥ v) := abs_dotProduct_le_vecL2Norm_mul _ _
      _ ≤ ((δ₂ / Real.sqrt (1 - δL)) * vecL2Norm b) *
            ((δ₁ / Real.sqrt (1 - δL)) * vecL2Norm a) :=
          mul_le_mul hb_sharp ha_sharp (vecL2Norm_nonneg _)
            (mul_nonneg (div_nonneg hA₂.delta_nonneg (Real.sqrt_nonneg _)) (vecL2Norm_nonneg b))
      _ = (δ₁ * δ₂ / (Real.sqrt (1 - δL)) ^ 2) * vecL2Norm b * vecL2Norm a := by ring
      _ = (δ₁ * δ₂ / (1 - δL)) * vecL2Norm b * vecL2Norm a := by rw [Real.sq_sqrt h1δL.le]
  have hsq : (vecL2Norm w) ^ 2 ≤ ((δ₁ * δ₂ / (1 - δL)) * vecL2Norm a) * vecL2Norm w := calc
    (vecL2Norm w) ^ 2 = dotProduct w w := by rw [sq_vecL2Norm, vecL2NormSq_eq_dotProduct]
    _ ≤ |dotProduct w w| := le_abs_self _
    _ ≤ (δ₁ * δ₂ / (1 - δL)) * vecL2Norm w * vecL2Norm a := hdot w
    _ = ((δ₁ * δ₂ / (1 - δL)) * vecL2Norm a) * vecL2Norm w := by ring
  exact le_of_sq_le_mul_nonneg (vecL2Norm_nonneg w)
    (mul_nonneg (div_nonneg (mul_nonneg hA₁.delta_nonneg hA₂.delta_nonneg) h1δL.le)
      (vecL2Norm_nonneg a)) hsq

/-- Positive definiteness of the projected Gram Schur complement
$(A_{S_1})^\top (I - P_{A_{S_2}}) A_{S_1}$ for disjoint supports $S_1, S_2 \subseteq n$ under
$\mathrm{RIP}(|S_1| + |S_2|, \delta)$ with $\delta < 1$. -/
theorem IsRestrictedIsometry.posDef_schurComplement_colSubmatrix [DecidableEq m]
    {A : Matrix m n ℝ} {S₁ S₂ : Finset n} {δ : ℝ}
    (hdisj : Disjoint S₁ S₂) (hA : A.IsRestrictedIsometry (S₁.card + S₂.card) δ)
    (hδ : δ < 1) :
    ((colSubmatrix A S₁)ᵀ *
      orthComplementProjMatrix (colSubmatrix A S₂) *
      colSubmatrix A S₁).PosDef := by
  classical
  set P : Matrix m m ℝ := orthColProjMatrix (colSubmatrix A S₂)
  set C : Matrix m m ℝ := orthComplementProjMatrix (colSubmatrix A S₂)
  set Ψ : Matrix S₁ S₁ ℝ := (colSubmatrix A S₁)ᵀ * C * colSubmatrix A S₁
  have hS₂ : A.IsRestrictedIsometry S₂.card δ := hA.mono (Nat.le_add_left _ _) le_rfl
  have hC_def : C = 1 - P := orthComplementProjMatrix_def _
  have hC_sym : C.IsSymm := isSymm_orthComplementProjMatrix _
  have hΨ_sym : Ψᵀ = Ψ := by
    calc Ψᵀ
      _ = (colSubmatrix A S₁)ᵀ * ((colSubmatrix A S₁)ᵀ * C)ᵀ := Matrix.transpose_mul _ _
      _ = (colSubmatrix A S₁)ᵀ * (Cᵀ * colSubmatrix A S₁) := by
          rw [Matrix.transpose_mul, transpose_transpose]
      _ = (colSubmatrix A S₁)ᵀ * (C * colSubmatrix A S₁) := by rw [hC_sym.eq]
      _ = Ψ := (Matrix.mul_assoc _ _ _).symm
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hΨ_sym,
    fun z₁ hz₁ ↦ ?_⟩
  simp only [star_trivial]
  have hz₁_sq : 0 < vecL2NormSq z₁ := vecL2NormSq_pos_of_ne_zero hz₁
  -- Step 1: realize `(I - P_{S₂}) A_{S₁} z₁` as `A (z₁ + z₂)` supported on `S₁ ∪ S₂`
  set v : m → ℝ := (colSubmatrix A S₁) *ᵥ z₁
  set G₂ : Matrix S₂ S₂ ℝ := (colSubmatrix A S₂)ᵀ * colSubmatrix A S₂
  set z₂ : S₂ → ℝ := -(G₂⁻¹ *ᵥ ((colSubmatrix A S₂)ᵀ *ᵥ v))
  have hP_eq : P = colSubmatrix A S₂ * G₂⁻¹ * (colSubmatrix A S₂)ᵀ :=
    IsRestrictedIsometry.colSubmatrix_mul_pinv_eq hS₂ hδ
  have hcomb_mulVec :
      C *ᵥ v = A *ᵥ (extendSubVec S₁ z₁ + extendSubVec S₂ z₂) := by
    rw [hC_def, mulVec_add, mulVec_extendSubVec, mulVec_extendSubVec, sub_mulVec, one_mulVec]
    have hPz₁ : P *ᵥ v = -((colSubmatrix A S₂) *ᵥ z₂) := by
      rw [show z₂ = -(G₂⁻¹ *ᵥ ((colSubmatrix A S₂)ᵀ *ᵥ v)) from rfl,
        mulVec_neg, neg_neg, hP_eq, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hPz₁, sub_neg_eq_add]
  have hquad : dotProduct z₁ (Ψ *ᵥ z₁) = vecL2NormSq (C *ᵥ v) := by
    rw [colSubmatrix_conj_quadratic A S₁ C z₁,
      vecL2NormSq_mulVec_of_isSymm_idem hC_sym (orthComplementProjMatrix_mul_self _) v]
  -- Step 2: apply the order-`(|S₁| + |S₂|)` RIP lower bound and orthogonality of supports
  have hsp : IsSparseVec (S₁.card + S₂.card) (extendSubVec S₁ z₁ + extendSubVec S₂ z₂) := by
    refine ⟨S₁ ∪ S₂, Finset.card_union_le S₁ S₂, fun j hj ↦ ?_⟩
    have hj₁ : j ∉ S₁ := fun h ↦ hj (Finset.mem_union_left S₂ h)
    have hj₂ : j ∉ S₂ := fun h ↦ hj (Finset.mem_union_right S₁ h)
    simp [extendSubVec_not_mem S₁ z₁ hj₁, extendSubVec_not_mem S₂ z₂ hj₂]
  have horth : dotProduct (extendSubVec S₁ z₁) (extendSubVec S₂ z₂) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj₁ : j ∈ S₁
    · have hj₂ : j ∉ S₂ := Finset.disjoint_left.mp hdisj hj₁
      simp [extendSubVec_not_mem S₂ z₂ hj₂]
    · simp [extendSubVec_not_mem S₁ z₁ hj₁]
  have hnorm_sum : vecL2NormSq (extendSubVec S₁ z₁ + extendSubVec S₂ z₂) =
      vecL2NormSq z₁ + vecL2NormSq z₂ := by
    rw [vecL2NormSq_add, horth, mul_zero, add_zero, vecL2NormSq_extendSubVec,
      vecL2NormSq_extendSubVec]
  have hlow := hA.lower_bound hsp
  rw [← hcomb_mulVec, hnorm_sum] at hlow
  have h1δ : 0 < 1 - δ := by linarith
  have hge : (1 - δ) * vecL2NormSq z₁ ≤ (1 - δ) * (vecL2NormSq z₁ + vecL2NormSq z₂) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (vecL2NormSq_nonneg z₂)) h1δ.le
  rw [hquad]
  linarith [mul_pos h1δ hz₁_sq]

/-- Lower quadratic bound for the inverse projected Schur complement
$\big(A_{S_1}^\top (I - P_{A_{S_2}}) A_{S_1}\big)^{-1} \succeq (1 + \delta_1)^{-1} I_{|S_1|}$
under $\mathrm{RIP}(|S_1| + |S_2|, \delta)$ ($\delta < 1$) and $\mathrm{RIP}(|S_1|, \delta_1)$. -/
theorem IsRestrictedIsometry.inv_schurComplement_colSubmatrix_quadratic_ge
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {S₁ S₂ : Finset n} {δ δ₁ : ℝ}
    (hdisj : Disjoint S₁ S₂)
    (hA : A.IsRestrictedIsometry (S₁.card + S₂.card) δ)
    (hS₁ : A.IsRestrictedIsometry S₁.card δ₁)
    (hδ : δ < 1) (u : S₁ → ℝ) :
    (1 + δ₁)⁻¹ * vecL2NormSq u ≤
      dotProduct u
        (((colSubmatrix A S₁)ᵀ *
          orthComplementProjMatrix (colSubmatrix A S₂) *
          colSubmatrix A S₁)⁻¹ *ᵥ u) := by
  set P : Matrix m m ℝ := orthColProjMatrix (colSubmatrix A S₂)
  set C : Matrix m m ℝ := orthComplementProjMatrix (colSubmatrix A S₂)
  set Ψ : Matrix S₁ S₁ ℝ := (colSubmatrix A S₁)ᵀ * C * colSubmatrix A S₁
  have hpd_raw : Ψ.PosDef := IsRestrictedIsometry.posDef_schurComplement_colSubmatrix hdisj hA hδ
  have hpd := posDef_iff_dotProduct_mulVec.mp hpd_raw
  have hΨ_sym : Ψᵀ = Ψ := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hpd.1.eq
  have hC_def : C = 1 - P := orthComplementProjMatrix_def _
  -- Step 1: upper bound the Schur quadratic form `z ⬝ᵥ Ψ z ≤ (1 + δ₁) ‖z‖₂²`
  have hΨ_quad_le : ∀ z : S₁ → ℝ, dotProduct z (Ψ *ᵥ z) ≤ (1 + δ₁) * vecL2NormSq z := by
    intro z
    set v : m → ℝ := (colSubmatrix A S₁) *ᵥ z
    have hquad : dotProduct z (Ψ *ᵥ z) = vecL2NormSq v - vecL2NormSq (P *ᵥ v) := by
      rw [colSubmatrix_conj_quadratic A S₁ C z, hC_def, sub_mulVec, one_mulVec, dotProduct_sub,
        vecL2NormSq_eq_dotProduct,
        vecL2NormSq_mulVec_of_isSymm_idem
          (isSymm_orthColProjMatrix _) (orthColProjMatrix_mul_self _) v]
    have hup := hS₁.upper_bound (isSparseVec_extendSubVec S₁ z)
    rw [mulVec_extendSubVec, vecL2NormSq_extendSubVec] at hup
    linarith [vecL2NormSq_nonneg (P *ᵥ v)]
  -- Step 2: expand `0 ≤ (c w - u) ⬝ᵥ Ψ (c w - u)` with `c = 1 + δ₁` and `w = Ψ⁻¹ u`
  set c : ℝ := 1 + δ₁
  have hc_pos : 0 < c := by change 0 < 1 + δ₁; linarith [hS₁.delta_nonneg]
  set w : S₁ → ℝ := Ψ⁻¹ *ᵥ u
  have hΨw : Ψ *ᵥ w = u := posDef_mulVec_nonsing_inv hpd_raw u
  have h_pos_diff : 0 ≤ dotProduct (c • w - u) (Ψ *ᵥ (c • w - u)) := by
    by_cases h0 : c • w - u = 0
    · simp [h0]
    · have hp := hpd.2 h0
      simpa only [star_trivial] using hp.le
  have h_wΨu : dotProduct w (Ψ *ᵥ u) = dotProduct u u := by
    calc dotProduct w (Ψ *ᵥ u)
      _ = dotProduct w (Ψᵀ *ᵥ u) := by rw [hΨ_sym]
      _ = dotProduct u (Ψ *ᵥ w) := dotProduct_transpose_mulVec Ψ w u
      _ = dotProduct u u := by rw [hΨw]
  have h_expand : dotProduct (c • w - u) (Ψ *ᵥ (c • w - u)) =
      c ^ 2 * dotProduct u w - 2 * c * vecL2NormSq u + dotProduct u (Ψ *ᵥ u) := by
    rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hΨw, h_wΨu,
      dotProduct_comm w u, vecL2NormSq_eq_dotProduct]
    ring
  -- Step 3: deduce `c⁻¹ ‖u‖₂² ≤ u ⬝ᵥ Ψ⁻¹ u`
  have h_uΨu : dotProduct u (Ψ *ᵥ u) ≤ c * vecL2NormSq u := hΨ_quad_le u
  have h_main : vecL2NormSq u ≤ c * dotProduct u w := by
    have hprod : 0 ≤ c * (c * dotProduct u w - vecL2NormSq u) := by linarith
    linarith [nonneg_of_mul_nonneg_right hprod hc_pos]
  calc c⁻¹ * vecL2NormSq u
    _ ≤ c⁻¹ * (c * dotProduct u w) := mul_le_mul_of_nonneg_left h_main (inv_nonneg.mpr hc_pos.le)
    _ = dotProduct u w := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]

end DisjointProjections

end PaperLib.Matrix
