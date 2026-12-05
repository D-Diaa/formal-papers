module

public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Ordered Schur Unitary Triangularization

This module extends Schur's unitary triangularization
(`PaperLib.Analysis.Matrix.SchurTriangular`) to prescribe an arbitrary ordering of the
eigenvalues along the diagonal of the upper-triangular factor and derives predicate-partitioned and
three-block ordered Schur forms over `RCLike` fields and `ℂ`.

## Main declarations

- `Matrix.length_eq_of_coe_eq_roots_charpoly`: a list whose multiset coercion equals the roots of
  a splitting characteristic polynomial of a `Fin d × Fin d` matrix has length `d`.
- `Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq`: ordered Schur unitary
  triangularization over any `RCLike` field prescribing an arbitrary root ordering `L`.
- `Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex`: complex specialization of
  ordered Schur triangularization (splitting is automatic over `ℂ`).
- `Matrix.exists_mem_unitaryGroup_isUpperTriangular_of_pred`: predicate-partitioned ordered Schur
  form placing all eigenvalues satisfying `P` ahead of those not satisfying `P`.
- `Matrix.card_filter_threeBlock_charpoly_roots`, `Matrix.exists_threeBlock_ordered_schur`:
  three-block complex ordered Schur form partitioning the diagonal into three contiguous blocks
  according to a classification `cls : ℂ → Fin 3`.
- `Matrix.exists_ordered_schur_swap_fin_two`: concrete non-vacuity witness on `Fin 2`.
-/

public section

noncomputable section

open Polynomial
open scoped InnerProductSpace

namespace Matrix

/-! ### Ordered Schur Unitary Triangularization -/

section OrderedSchur

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma charpoly_conj_unitary_ordered {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜) (A : Matrix m m 𝕜) :
    (star U * A * U).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.mul_star_self_of_mem hU, Matrix.one_mul]

private lemma exists_ker_of_eval_charpoly_ordered {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} {μ : 𝕜} (hμ : A.charpoly.eval μ = 0) :
    ∃ v : Fin d → 𝕜, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [eval_charpoly] at hμ
  have hneg : scalar (Fin d) μ - A = -(A - μ • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hμ
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hμ.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨v, hv_ne, sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)⟩

private def liftFirstOne {d : ℕ} (U : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) 𝕜 :=
  of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftFirstOne_zero_zero {d : ℕ} (U : Matrix (Fin d) (Fin d) 𝕜) :
    liftFirstOne U 0 0 = 1 := rfl

@[simp] private lemma liftFirstOne_zero_succ {d : ℕ} (U : Matrix (Fin d) (Fin d) 𝕜) (j : Fin d) :
    liftFirstOne U 0 j.succ = 0 := rfl

@[simp] private lemma liftFirstOne_succ_zero {d : ℕ} (U : Matrix (Fin d) (Fin d) 𝕜) (i : Fin d) :
    liftFirstOne U i.succ 0 = 0 := rfl

@[simp] private lemma liftFirstOne_succ_succ {d : ℕ} (U : Matrix (Fin d) (Fin d) 𝕜) (i j : Fin d) :
    liftFirstOne U i.succ j.succ = U i j := rfl

private lemma liftFirstOne_star {d : ℕ} (U : Matrix (Fin d) (Fin d) 𝕜) :
    star (liftFirstOne U) = liftFirstOne (star U) := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftFirstOne_mul {d : ℕ} (U V : Matrix (Fin d) (Fin d) 𝕜) :
    liftFirstOne U * liftFirstOne V = liftFirstOne (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftFirstOne_one {d : ℕ} :
    liftFirstOne (1 : Matrix (Fin d) (Fin d) 𝕜) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftFirstOne_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) 𝕜}
    (hU : U ∈ unitaryGroup (Fin d) 𝕜) : liftFirstOne U ∈ unitaryGroup (Fin (d + 1)) 𝕜 := by
  rw [mem_unitaryGroup_iff', liftFirstOne_star, liftFirstOne_mul, mem_unitaryGroup_iff'.mp hU,
    liftFirstOne_one]

/-- If `A : Matrix (Fin d) (Fin d) 𝕜` has a splitting characteristic polynomial and `L` is a list
whose multiset coercion equals `A.charpoly.roots`, then `L.length = d`. -/
theorem length_eq_of_coe_eq_roots_charpoly {d : ℕ} {A : Matrix (Fin d) (Fin d) 𝕜}
    (hA : A.charpoly.Splits) {L : List 𝕜} (hL : (L : Multiset 𝕜) = A.charpoly.roots) :
    L.length = d := by
  have hcard : (L : Multiset 𝕜).card = A.charpoly.roots.card := congrArg Multiset.card hL
  rw [Multiset.coe_card, hA.natDegree_eq_card_roots.symm, charpoly_natDegree_eq_dim,
    Fintype.card_fin] at hcard
  exact hcard

/-- **Ordered Schur unitary triangularization** over `ℝ` or `ℂ`: if `A : Matrix (Fin d) (Fin d) 𝕜`
has a splitting characteristic polynomial and `L : List 𝕜` enumerates the multiset
`A.charpoly.roots` in any desired order, then there exists `U ∈ unitaryGroup (Fin d) 𝕜` such that
`T = star U * A * U` is upper triangular with diagonal entries `T i i = L[i.val]`. -/
theorem exists_mem_unitaryGroup_isUpperTriangular_diag_eq {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.charpoly.Splits) {L : List 𝕜}
    (hL : (L : Multiset 𝕜) = A.charpoly.roots) :
    ∃ U ∈ unitaryGroup (Fin d) 𝕜,
      (star U * A * U).IsUpperTriangular ∧
      ∀ i : Fin d, (star U * A * U) i i =
        L[i.val]'(i.isLt.trans_eq (length_eq_of_coe_eq_roots_charpoly hA hL).symm) := by
  induction d generalizing L with
  | zero =>
    exact ⟨1, Submonoid.one_mem _, fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ d ih =>
    have hlen : L.length = d + 1 := length_eq_of_coe_eq_roots_charpoly hA hL
    cases L with
    | nil => simp at hlen
    | cons μ L' =>
      have hμ_mem : μ ∈ A.charpoly.roots := by rw [← hL]; simp
      have hμ_eval : A.charpoly.eval μ = 0 :=
        (Polynomial.mem_roots (charpoly_monic A).ne_zero).mp hμ_mem
      obtain ⟨v0, hv0_ne, hv0_eig⟩ := exists_ker_of_eval_charpoly_ordered hμ_eval
      let u0_raw : EuclideanSpace 𝕜 (Fin (d + 1)) := WithLp.toLp 2 v0
      let u0 : EuclideanSpace 𝕜 (Fin (d + 1)) := (‖u0_raw‖⁻¹ : 𝕜) • u0_raw
      have hu0_norm : ‖u0‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀
          (norm_ne_zero_iff.mpr fun h ↦ hv0_ne (congrArg WithLp.ofLp h))]
      have hAu0 : A *ᵥ u0.ofLp = μ • u0.ofLp := by
        change A *ᵥ ((‖u0_raw‖⁻¹ : 𝕜) • v0) = μ • ((‖u0_raw‖⁻¹ : 𝕜) • v0)
        rw [mulVec_smul, hv0_eig, smul_comm]
      have horth : Orthonormal 𝕜 (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ u0) := by
        rw [orthonormal_iff_ite]
        rintro ⟨i, hi⟩ ⟨j, hj⟩; subst hi hj; simp [inner_self_eq_norm_sq_to_K, hu0_norm]
      obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
        (by simp [finrank_euclideanSpace])
      have hb0 : b 0 = u0 := hb 0 (Set.mem_singleton 0)
      let Q := (EuclideanSpace.basisFun (Fin (d + 1)) 𝕜).toBasis.toMatrix b.toBasis
      have hQ : Q ∈ unitaryGroup (Fin (d + 1)) 𝕜 :=
        (EuclideanSpace.basisFun (Fin (d + 1)) 𝕜).toMatrix_orthonormalBasis_mem_unitary b
      have hQ_apply (j k) : Q j k = (b k).ofLp j := by simp [Q, Module.Basis.toMatrix_apply]
      have hAQ_col0 : ∀ j, (A * Q) j 0 = μ * u0.ofLp j := fun j ↦ by
        rw [Matrix.mul_apply, show (∑ k, A j k * Q k 0) = (A *ᵥ u0.ofLp) j by
          simp [mulVec, dotProduct, hQ_apply, hb0], hAu0]; rfl
      let B := star Q * A * Q
      have hB_00 : B 0 0 = μ := by
        rw [show B = star Q * (A * Q) from Matrix.mul_assoc _ _ _, Matrix.mul_apply]
        have h1 : ⟪u0, u0⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hu0_norm]
        rw [PiLp.inner_apply] at h1
        have hsum : (∑ k, (star Q) 0 k * (A * Q) k 0) =
            μ * ∑ k, ⟪u0.ofLp k, u0.ofLp k⟫_𝕜 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hAQ_col0 k, star_apply, hQ_apply, hb0, RCLike.inner_apply, RCLike.star_def]; ring
        rw [hsum, h1, mul_one]
      have hB_col0 : ∀ i : Fin d, B i.succ 0 = 0 := fun i ↦ by
        rw [show B = star Q * (A * Q) from Matrix.mul_assoc _ _ _, Matrix.mul_apply]
        have h0 : ⟪b i.succ, b 0⟫_𝕜 = 0 := b.orthonormal.2 (Fin.succ_ne_zero i)
        rw [hb0, PiLp.inner_apply] at h0
        have hsum : (∑ k, (star Q) i.succ k * (A * Q) k 0) =
            μ * ∑ k, ⟪(b i.succ).ofLp k, u0.ofLp k⟫_𝕜 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hAQ_col0 k, star_apply, hQ_apply, RCLike.inner_apply, RCLike.star_def]; ring
        rw [hsum, h0, mul_zero]
      let A1 : Matrix (Fin d) (Fin d) 𝕜 := B.submatrix Fin.succ Fin.succ
      have hcharB : B.charpoly = (X - C μ) * A1.charpoly := by
        rw [Matrix.charpoly, det_succ_column_zero, Fin.sum_univ_succ]
        have htail : ∑ i : Fin d, (-1 : 𝕜[X]) ^ (i.succ : ℕ) * B.charmatrix i.succ 0 *
            (B.charmatrix.submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [charmatrix_apply_ne B i.succ 0 (Fin.succ_ne_zero i), hB_col0 i, map_zero, neg_zero,
              mul_zero, zero_mul]
        rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq, hB_00,
          Fin.succAbove_zero]
        have hsub : B.charmatrix.submatrix Fin.succ Fin.succ = A1.charmatrix := by
          ext i j; by_cases hij : i = j <;> simp [A1, hij, Fin.succ_inj]
        rw [hsub, ← Matrix.charpoly]
      have hA1_splits : A1.charpoly.Splits := by
        have hB_splits : B.charpoly.Splits := by rwa [charpoly_conj_unitary_ordered hQ]
        exact hB_splits.of_dvd
          (by rw [hcharB]; exact mul_ne_zero (X_sub_C_ne_zero _) (charpoly_monic A1).ne_zero)
          ⟨X - C μ, by rw [hcharB, mul_comm]⟩
      have hL'_roots : (L' : Multiset 𝕜) = A1.charpoly.roots := by
        have hroots : ((μ :: L' : List 𝕜) : Multiset 𝕜) = μ ::ₘ A1.charpoly.roots := by
          rw [hL, ← charpoly_conj_unitary_ordered hQ A, hcharB,
            roots_mul (mul_ne_zero (X_sub_C_ne_zero μ) (charpoly_monic A1).ne_zero),
            roots_X_sub_C]
          rfl
        exact (Multiset.cons_inj_right μ).mp (by simpa using hroots)
      obtain ⟨U1, hU1, hU1_tri, hU1_diag⟩ := ih hA1_splits hL'_roots
      let U_ext := liftFirstOne U1
      let U := Q * U_ext
      have hU : U ∈ unitaryGroup (Fin (d + 1)) 𝕜 :=
        Submonoid.mul_mem _ hQ (liftFirstOne_mem_unitaryGroup hU1)
      have hT_eq : star U * A * U = star U_ext * B * U_ext := by
        simp only [U, B, star_mul, Matrix.mul_assoc]
      have hT_00 : (star U * A * U) 0 0 = μ := by
        rw [hT_eq, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [U_ext, liftFirstOne_zero_zero, liftFirstOne_succ_zero, mul_zero,
          Finset.sum_const_zero, add_zero, mul_one]
        rw [Matrix.mul_apply, Fin.sum_univ_succ, liftFirstOne_star]
        simp [hB_00]
      have hT_succ_0 : ∀ i : Fin d, (star U * A * U) i.succ 0 = 0 := fun i ↦ by
        rw [hT_eq, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [U_ext, liftFirstOne_zero_zero, liftFirstOne_succ_zero, mul_zero,
          Finset.sum_const_zero, add_zero, mul_one]
        rw [Matrix.mul_apply, Fin.sum_univ_succ, liftFirstOne_star]
        simp only [liftFirstOne_succ_zero, zero_mul, zero_add, liftFirstOne_succ_succ]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hB_col0 k, mul_zero]
      have hT_succ_succ : ∀ i j : Fin d,
          (star U * A * U) i.succ j.succ = (star U1 * A1 * U1) i j := fun i j ↦ by
        rw [hT_eq, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [U_ext, liftFirstOne_zero_succ, mul_zero, zero_add, liftFirstOne_succ_succ]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [Matrix.mul_apply, Fin.sum_univ_succ, liftFirstOne_star]
        simp [A1, Matrix.mul_apply]
      refine ⟨U, hU, ?_, ?_⟩
      · intro i j hji; change j < i at hji
        cases i using Fin.cases with
        | zero => exact absurd hji (Fin.not_lt_zero j)
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact hT_succ_0 i'
          | succ j' =>
            rw [hT_succ_succ]
            exact hU1_tri (Fin.succ_lt_succ_iff.mp hji)
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hT_00
        | succ i' => simpa [hT_succ_succ] using hU1_diag i'

/-- **Predicate-partitioned ordered Schur triangularization**: for any matrix
`A : Matrix (Fin d) (Fin d) 𝕜` with splitting characteristic polynomial and any predicate
`P : 𝕜 → Prop`, there exists `U ∈ unitaryGroup (Fin d) 𝕜` putting `T = star U * A * U` into
upper-triangular form with all diagonal entries satisfying `P` preceding all diagonal entries not
satisfying `P`. -/
theorem exists_mem_unitaryGroup_isUpperTriangular_of_pred {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.charpoly.Splits) (P : 𝕜 → Prop) :
    ∃ U ∈ unitaryGroup (Fin d) 𝕜,
      (star U * A * U).IsUpperTriangular ∧
      ∀ i j : Fin d, P ((star U * A * U) j j) → ¬ P ((star U * A * U) i i) → j < i := by
  classical
  let m₁ : Multiset 𝕜 := A.charpoly.roots.filter P
  let m₂ : Multiset 𝕜 := A.charpoly.roots.filter (fun z ↦ ¬ P z)
  let L : List 𝕜 := m₁.toList ++ m₂.toList
  have hL : (L : Multiset 𝕜) = A.charpoly.roots := by
    simp only [L, ← Multiset.coe_add, Multiset.coe_toList]
    exact Multiset.filter_add_not P A.charpoly.roots
  obtain ⟨U, hU, htri, hdiag⟩ := exists_mem_unitaryGroup_isUpperTriangular_diag_eq hA hL
  refine ⟨U, hU, htri, fun i j hPj hni ↦ ?_⟩
  have hlen : L.length = d := length_eq_of_coe_eq_roots_charpoly hA hL
  have hj_lt : j.val < m₁.toList.length := by
    by_contra hge
    have hmem : L[j.val]'(j.isLt.trans_eq hlen.symm) ∈ m₂ := by
      have hget : L[j.val]'(j.isLt.trans_eq hlen.symm) =
          m₂.toList[j.val - m₁.toList.length]'(by
            have : L.length = m₁.toList.length + m₂.toList.length := List.length_append
            omega) := by
        simp only [L]
        exact List.getElem_append_right (Nat.le_of_not_lt hge)
      rw [hget, ← Multiset.mem_toList]
      exact List.getElem_mem _
    have hnot : ¬ P (L[j.val]'(j.isLt.trans_eq hlen.symm)) := (Multiset.mem_filter.mp hmem).2
    exact hnot (hdiag j ▸ hPj)
  have hi_ge : m₁.toList.length ≤ i.val := by
    by_contra hlt
    have hlt' : i.val < m₁.toList.length := Nat.lt_of_not_le hlt
    have hmem : L[i.val]'(i.isLt.trans_eq hlen.symm) ∈ m₁ := by
      have hget : L[i.val]'(i.isLt.trans_eq hlen.symm) = m₁.toList[i.val]'hlt' := by
        simp only [L]
        exact List.getElem_append_left hlt'
      rw [hget, ← Multiset.mem_toList]
      exact List.getElem_mem _
    have hPi : P (L[i.val]'(i.isLt.trans_eq hlen.symm)) := (Multiset.mem_filter.mp hmem).2
    exact hni (hdiag i ▸ hPi)
  exact Fin.lt_def.mpr (Nat.lt_of_lt_of_le hj_lt hi_ge)

end OrderedSchur

/-! ### Complex Ordered Schur and Three-Block Partitioning -/

section ComplexOrderedSchur

/-- **Complex ordered Schur unitary triangularization**: every `A : Matrix (Fin d) (Fin d) ℂ` and
list `L : List ℂ` with `(L : Multiset ℂ) = A.charpoly.roots` admits `U ∈ unitaryGroup (Fin d) ℂ`
with `star U * A * U` upper triangular and diagonal entries `(star U * A * U) i i = L[i.val]`. -/
theorem exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) {L : List ℂ} (hL : (L : Multiset ℂ) = A.charpoly.roots) :
    ∃ U ∈ unitaryGroup (Fin d) ℂ,
      (star U * A * U).IsUpperTriangular ∧
      ∀ i : Fin d, (star U * A * U) i i =
        L[i.val]'(i.isLt.trans_eq
          (length_eq_of_coe_eq_roots_charpoly (IsAlgClosed.splits A.charpoly) hL).symm) :=
  exists_mem_unitaryGroup_isUpperTriangular_diag_eq (IsAlgClosed.splits A.charpoly) hL

private lemma filter_threeBlock_sum {α : Type*} (s : Multiset α) (cls : α → Fin 3) :
    s.filter (fun z ↦ cls z = 0) + s.filter (fun z ↦ cls z = 1) +
      s.filter (fun z ↦ cls z = 2) = s := by
  have h12 : s.filter (fun z ↦ cls z = 1) + s.filter (fun z ↦ cls z = 2) =
      s.filter (fun z ↦ cls z ≠ 0) := by
    rw [← Multiset.filter_add_not (fun z ↦ cls z = 1) (s.filter (fun z ↦ cls z ≠ 0))]
    congr 1
    · rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ ↦ ⟨fun h ↦ ⟨h, by rw [h]; decide⟩, fun h ↦ h.1⟩
    · rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun z _ ↦ ?_
      constructor
      · intro h; exact ⟨by rw [h]; decide, by rw [h]; decide⟩
      · rintro ⟨h1, h0⟩
        have hlt := (cls z).isLt
        have hv0 : (cls z).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
        have hv1 : (cls z).val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
        exact Fin.ext (by omega)
  rw [add_assoc, h12]
  exact Multiset.filter_add_not (fun z ↦ cls z = 0) s

/-- For any complex `k × k` matrix `H` and 3-way eigenvalue classification `cls : ℂ → Fin 3`, the
root counts of the three classes sum to `k`. -/
theorem card_filter_threeBlock_charpoly_roots {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ)
    (cls : ℂ → Fin 3) :
    (H.charpoly.roots.filter (fun z ↦ cls z = 0)).card +
      (H.charpoly.roots.filter (fun z ↦ cls z = 1)).card +
      (H.charpoly.roots.filter (fun z ↦ cls z = 2)).card = k := by
  have hsum := congrArg Multiset.card (filter_threeBlock_sum H.charpoly.roots cls)
  simp only [Multiset.card_add] at hsum
  rw [hsum, (IsAlgClosed.splits H.charpoly).natDegree_eq_card_roots.symm, charpoly_natDegree_eq_dim,
    Fintype.card_fin]

/-- **Three-block ordered Schur decomposition**: for any `H : Matrix (Fin k) (Fin k) ℂ` and any
3-way classification `cls : ℂ → Fin 3` with class counts `p₁`, `p₂`, `p₃` (`p₁ + p₂ + p₃ = k`),
there exists `Q ∈ unitaryGroup (Fin k) ℂ` such that `R = star Q * H * Q` is upper triangular with
class `0` on `[0, p₁)`, class `1` on `[p₁, p₁ + p₂)`, and class `2` on `[p₁ + p₂, k)`. -/
theorem exists_threeBlock_ordered_schur {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ)
    (cls : ℂ → Fin 3) :
    let p₁ := (H.charpoly.roots.filter (fun z ↦ cls z = 0)).card
    let p₂ := (H.charpoly.roots.filter (fun z ↦ cls z = 1)).card
    ∃ Q ∈ unitaryGroup (Fin k) ℂ,
      (star Q * H * Q).IsUpperTriangular ∧
      (∀ i : Fin k, i.val < p₁ → cls ((star Q * H * Q) i i) = 0) ∧
      (∀ i : Fin k, p₁ ≤ i.val → i.val < p₁ + p₂ → cls ((star Q * H * Q) i i) = 1) ∧
      (∀ i : Fin k, p₁ + p₂ ≤ i.val → cls ((star Q * H * Q) i i) = 2) := by
  dsimp only
  set m₀ := H.charpoly.roots.filter (fun z ↦ cls z = 0)
  set m₁ := H.charpoly.roots.filter (fun z ↦ cls z = 1)
  set m₂ := H.charpoly.roots.filter (fun z ↦ cls z = 2)
  let L : List ℂ := (m₀.toList ++ m₁.toList) ++ m₂.toList
  have hL : (L : Multiset ℂ) = H.charpoly.roots := by
    simp only [L, ← Multiset.coe_add, Multiset.coe_toList]
    exact filter_threeBlock_sum H.charpoly.roots cls
  have hm₀ : m₀.toList.length = m₀.card := Multiset.length_toList m₀
  have hm₁ : m₁.toList.length = m₁.card := Multiset.length_toList m₁
  have hlen : L.length = k :=
    length_eq_of_coe_eq_roots_charpoly (IsAlgClosed.splits H.charpoly) hL
  obtain ⟨Q, hQ, htri, hdiag⟩ := exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex H hL
  refine ⟨Q, hQ, htri, fun i hi ↦ ?_, fun i hi₁ hi₂ ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hdiag i]
    have hlt1 : i.val < (m₀.toList ++ m₁.toList).length := by
      rw [List.length_append, hm₀]; omega
    have hlt0 : i.val < m₀.toList.length := by rwa [hm₀]
    have hget : L[i.val]'(i.isLt.trans_eq hlen.symm) = m₀.toList[i.val]'hlt0 := by
      simp only [L]
      rw [List.getElem_append_left hlt1, List.getElem_append_left hlt0]
    rw [hget]
    exact (Multiset.mem_filter.mp (Multiset.mem_toList.mp (List.getElem_mem hlt0))).2
  · rw [hdiag i]
    have hlt1 : i.val < (m₀.toList ++ m₁.toList).length := by
      rw [List.length_append, hm₀, hm₁]; exact hi₂
    have hge0 : m₀.toList.length ≤ i.val := by rwa [hm₀]
    have hlt_sub : i.val - m₀.toList.length < m₁.toList.length := by rw [hm₀, hm₁]; omega
    have hget : L[i.val]'(i.isLt.trans_eq hlen.symm) =
        m₁.toList[i.val - m₀.toList.length]'hlt_sub := by
      simp only [L]
      rw [List.getElem_append_left hlt1, List.getElem_append_right hge0]
    rw [hget]
    exact (Multiset.mem_filter.mp (Multiset.mem_toList.mp (List.getElem_mem hlt_sub))).2
  · rw [hdiag i]
    have hge1 : (m₀.toList ++ m₁.toList).length ≤ i.val := by
      rw [List.length_append, hm₀, hm₁]; exact hi
    have hlt_sub : i.val - (m₀.toList ++ m₁.toList).length < m₂.toList.length := by
      have : L.length = (m₀.toList ++ m₁.toList).length + m₂.toList.length := List.length_append
      omega
    have hget : L[i.val]'(i.isLt.trans_eq hlen.symm) =
        m₂.toList[i.val - (m₀.toList ++ m₁.toList).length]'hlt_sub := by
      simp only [L]
      exact List.getElem_append_right hge1
    rw [hget]
    exact (Multiset.mem_filter.mp (Multiset.mem_toList.mp (List.getElem_mem hlt_sub))).2

end ComplexOrderedSchur

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness for ordered Schur reordering: the swap unitary matrix conjugates
`diag(1, 2)` into upper-triangular `diag(2, 1)`. -/
theorem exists_ordered_schur_swap_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]
    ∃ U ∈ unitaryGroup (Fin 2) ℂ,
      (star U * A * U).IsUpperTriangular ∧
      (star U * A * U) 0 0 = 2 ∧ (star U * A * U) 1 1 = 1 := by
  dsimp only
  let U : Matrix (Fin 2) (Fin 2) ℂ := of fun i j ↦ if i = j then 0 else 1
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hT : star U * diagonal (![(1 : ℂ), 2]) * U = diagonal ![(2 : ℂ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · rw [hT]; intro i j hji; exact isDiag_diagonal _ (ne_of_gt hji)
  · rw [hT]; simp
  · rw [hT]; simp

end Witnesses

end Matrix
