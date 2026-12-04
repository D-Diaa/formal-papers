module

public import PaperLib.NumberTheory.LSeries.SubringZeta.BackSubstitution

/-!
# Irreducible Subrings, Irreducible Subring Matrices, and Off-Diagonal Coordinates

This module develops irreducible finite-index unital subrings of $\mathbb{Z}^n =
(\mathrm{Fin}\ n \to \mathbb{Z})$ at a modulus or prime $p$, their characterization via column
Hermite normal forms, and their explicit upper-triangular off-diagonal coordinate equivalence:

1. **Irreducible subrings (`Subring.IsIrreducible`)**: unital subrings $S \le \mathbb{Z}^n$ in
   which all coordinates of every element are pairwise congruent modulo $p$.
2. **Irreducible subring matrices (`Matrix.IsIrreducibleSubringMatrix`)**: subring matrices whose
   non-final diagonal entries exceed $1$ and are divisible by $p$, whose strictly superdiagonal
   entries before the last column are divisible by $p$, and whose last column is all $1$s, together
   with the Hermite normal form equivalence `NumberTheory.irredSubringEquivIrredSubringMatrix`.
3. **Explicit off-diagonal matrices (`Matrix.ofIrredOffDiag`, `NumberTheory.IrredOffDiag`)**:
   explicit $(m + 1) \times (m + 1)$ upper-triangular matrices with diagonal $(p^{\alpha_0}, \dots,
   p^{\alpha_{m-1}}, 1)$, last column $1$, and superdiagonal entries $p \cdot a_{i, j}$, together
   with the bijection `NumberTheory.irredCompEquivOffDiag`.

## Main declarations

* `Subring.IsIrreducible`, `Subring.isIrreducible_def`, `Subring.isIrreducible_iff`,
  `Subring.isIrreducible_iff_hermiteNormalForm`.
* `Matrix.IsIrreducibleSubringMatrix`, `Matrix.isIrreducibleSubringMatrix_def`,
  `Matrix.isIrreducibleSubringMatrix_iff`,
  `Matrix.isIrreducibleSubringMatrix_iff_subringOfSubringMatrix`,
  `NumberTheory.irredSubringEquivIrredSubringMatrix`,
  `NumberTheory.finite_irredSubring_index_eq`, `NumberTheory.finite_irredSubringMatrix_det_eq`.
* `Matrix.ofIrredOffDiag`, `Matrix.ofIrredOffDiag_def`, `NumberTheory.IrredOffDiag`,
  `NumberTheory.irredCompEquivOffDiag`.
-/

@[expose] public section

open scoped Matrix

/-! ### Irreducible subrings and irreducible subring matrices -/

namespace Subring

/-- A unital subring `S : Subring (Fin n → ℤ)` is *irreducible* at `p` if every element of `S`
has all coordinates congruent modulo `p`. -/
def IsIrreducible {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) : Prop :=
  ∀ x ∈ S, ∀ i j : Fin n, (x i : ZMod p) = (x j : ZMod p)

/-- Definitional equation for `Subring.IsIrreducible`. -/
theorem isIrreducible_def {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) :
    S.IsIrreducible p = (∀ x ∈ S, ∀ i j : Fin n, (x i : ZMod p) = (x j : ZMod p)) := rfl

@[simp, grind =] theorem isIrreducible_iff {n p : ℕ} {S : Subring (Fin n → ℤ)} :
    S.IsIrreducible p ↔ ∀ x ∈ S, ∀ i j : Fin n, (x i : ZMod p) = (x j : ZMod p) := Iff.rfl

end Subring

namespace Matrix

section IrreducibleSubringMatrix

/-- A square integer matrix `A` is an *irreducible subring matrix* at `p` if it is a subring
matrix with non-final diagonal entries `> 1` divisible by `p`, strictly superdiagonal entries
before the last column divisible by `p`, and last column `1`. -/
def IsIrreducibleSubringMatrix {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  A.IsSubringMatrix ∧ (∀ i : Fin n, i.val + 1 < n → (p : ℤ) ∣ A i i ∧ 1 < A i i) ∧
    (∀ i j : Fin n, i < j → j.val + 1 < n → (p : ℤ) ∣ A i j) ∧
    (∀ i j : Fin n, j.val + 1 = n → A i j = 1)

/-- Definitional equation for `Matrix.IsIrreducibleSubringMatrix`. -/
theorem isIrreducibleSubringMatrix_def {n : ℕ} (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    A.IsIrreducibleSubringMatrix p = (A.IsSubringMatrix ∧
      (∀ i : Fin n, i.val + 1 < n → (p : ℤ) ∣ A i i ∧ 1 < A i i) ∧
      (∀ i j : Fin n, i < j → j.val + 1 < n → (p : ℤ) ∣ A i j) ∧
      (∀ i j : Fin n, j.val + 1 = n → A i j = 1)) := rfl

@[simp, grind =] theorem isIrreducibleSubringMatrix_iff {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} :
    A.IsIrreducibleSubringMatrix p ↔ A.IsSubringMatrix ∧
      (∀ i : Fin n, i.val + 1 < n → (p : ℤ) ∣ A i i ∧ 1 < A i i) ∧
      (∀ i j : Fin n, i < j → j.val + 1 < n → (p : ℤ) ∣ A i j) ∧
      (∀ i j : Fin n, j.val + 1 = n → A i j = 1) := Iff.rfl

/-- Every irreducible subring matrix is a subring matrix. -/
theorem IsIrreducibleSubringMatrix.isSubringMatrix {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsIrreducibleSubringMatrix p) : A.IsSubringMatrix := hA.1

/-- Every irreducible subring matrix is in column Hermite normal form. -/
theorem IsIrreducibleSubringMatrix.isColHermiteNormalForm {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsIrreducibleSubringMatrix p) : A.IsColHermiteNormalForm :=
  hA.1.isColHermiteNormalForm

/-- Non-final diagonal entries of an irreducible subring matrix at `p` are divisible by `p`. -/
theorem IsIrreducibleSubringMatrix.diag_dvd {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsIrreducibleSubringMatrix p) {i : Fin n} (hi : i.val + 1 < n) : (p : ℤ) ∣ A i i :=
  (hA.2.1 i hi).1

/-- Non-final diagonal entries of an irreducible subring matrix at `p` exceed `1`. -/
theorem IsIrreducibleSubringMatrix.one_lt_diag {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsIrreducibleSubringMatrix p) {i : Fin n} (hi : i.val + 1 < n) : 1 < A i i :=
  (hA.2.1 i hi).2

/-- Strictly superdiagonal entries before the last column of an irreducible subring matrix at `p`
are divisible by `p`. -/
theorem IsIrreducibleSubringMatrix.entry_dvd {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsIrreducibleSubringMatrix p) {i j : Fin n} (hij : i < j) (hj : j.val + 1 < n) :
    (p : ℤ) ∣ A i j := hA.2.2.1 i j hij hj

/-- Every entry in the last column of an irreducible subring matrix equals `1`. -/
theorem IsIrreducibleSubringMatrix.last_col_eq_one {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsIrreducibleSubringMatrix p) (i : Fin n) {j : Fin n} (hj : j.val + 1 = n) :
    A i j = 1 := hA.2.2.2 i j hj

/-- The last column of an `(m + 1) × (m + 1)` irreducible subring matrix equals `1`. -/
theorem IsIrreducibleSubringMatrix.col_last_eq_one {m p : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hA : A.IsIrreducibleSubringMatrix p) :
    A.col (Fin.last m) = 1 := funext fun i ↦ hA.last_col_eq_one i (by simp)

/-- Every entry before the last column of an irreducible subring matrix at `p` is divisible by
`p`. -/
theorem IsIrreducibleSubringMatrix.dvd_entry_of_lt_last {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsIrreducibleSubringMatrix p) (i : Fin n) {j : Fin n} (hj : j.val + 1 < n) :
    (p : ℤ) ∣ A i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hA.entry_dvd hij hj
  · exact hA.diag_dvd hj
  · rw [hA.isColHermiteNormalForm.eq_zero_of_lt hji]; exact dvd_zero _

/-- For prime `p` and subring matrix `A`, `A` is irreducible at `p` iff
`A.subringOfSubringMatrix hA` is irreducible at `p`. -/
theorem isIrreducibleSubringMatrix_iff_subringOfSubringMatrix {n p : ℕ} (hp : p.Prime)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSubringMatrix) :
    A.IsIrreducibleSubringMatrix p ↔ (A.subringOfSubringMatrix hA).IsIrreducible p := by
  constructor
  · rintro hIrr x hx i j; rw [mem_subringOfSubringMatrix_iff, mem_intLatticeSubgroup_iff] at hx
    rcases hx with ⟨c, rfl⟩; cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hc : ∀ r : Fin (m + 1), ((A *ᵥ c) r : ZMod p) = (c (Fin.last m) : ZMod p) := fun r ↦ by
        rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
        have hz : ∀ k : Fin m, (A r k.castSucc * c k.castSucc : ZMod p) = 0 := fun k ↦ by
          obtain ⟨q, hq⟩ := hIrr.dvd_entry_of_lt_last r (j := k.castSucc) (by simp); rw [hq]; simp
        rw [hIrr.last_col_eq_one r (by simp)]; push_cast; simp [hz]
      rw [hc i, hc j]
  · intro hS; rw [Subring.isIrreducible_iff] at hS
    have hcm : ∀ j i₁ i₂ : Fin n, (A i₁ j : ZMod p) = (A i₂ j : ZMod p) := fun j i₁ i₂ ↦
      hS (A.col j) ((mem_subringOfSubringMatrix_iff hA).mpr (col_mem_intLatticeSubgroup A j))
        i₁ i₂
    cases n with
    | zero => exact ⟨hA, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m =>
      have hHNF := hA.isColHermiteNormalForm
      have hdvd : ∀ (i j : Fin (m + 1)), j.val + 1 < m + 1 → (p : ℤ) ∣ A i j := fun i j hj ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd (A i j) p).mp (by
          rw [hcm j i (Fin.last m), hHNF.eq_zero_of_lt (Fin.lt_def.mpr (by simpa using hj)),
            Int.cast_zero])
      have hdiag : ∀ i : Fin (m + 1), i.val + 1 < m + 1 → (p : ℤ) ∣ A i i ∧ 1 < A i i :=
        fun i hi ↦ ⟨hdvd i i hi, lt_of_lt_of_le (by exact_mod_cast hp.one_lt)
          (Int.le_of_dvd (hHNF.diag_pos i) (hdvd i i hi))⟩
      refine ⟨hA, hdiag, fun i j _ hj ↦ hdvd i j hj, fun i j hj ↦ ?_⟩
      have hj_eq : j = Fin.last m := Fin.ext (by simpa using hj); subst hj_eq
      exact hA.last_col_eq_one_of_diag_gt_one
        (fun k hk ↦ (hdiag k (by simpa [Fin.lt_def] using hk)).2) i

end IrreducibleSubringMatrix

end Matrix

namespace Subring

/-- A finite-index subring `S` is irreducible at prime `p` iff its column Hermite normal form is
an irreducible subring matrix at `p`. -/
theorem isIrreducible_iff_hermiteNormalForm {n p : ℕ} (hp : p.Prime)
    (S : Subring (Fin n → ℤ)) (hS : S.toAddSubgroup.FiniteIndex) :
    S.IsIrreducible p ↔ (S.toAddSubgroup.hermiteNormalForm hS).IsIrreducibleSubringMatrix p := by
  have heq := Matrix.isIrreducibleSubringMatrix_iff_subringOfSubringMatrix hp
    (S.hermiteNormalForm_isSubringMatrix hS)
  rw [S.subringOfSubringMatrix_hermiteNormalForm hS] at heq; exact heq.symm

end Subring

namespace NumberTheory

section IrreducibleEquiv

/-- Bijection between irreducible index-`p^e` subrings of `Fin n → ℤ` and irreducible subring
matrices at `p` of determinant `p^e`. -/
noncomputable def irredSubringEquivIrredSubringMatrix {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = p ^ e ∧ S.IsIrreducible p} ≃
      {A : Matrix (Fin n) (Fin n) ℤ // A.IsIrreducibleSubringMatrix p ∧ A.det = (p : ℤ) ^ e} where
  toFun S :=
    let hS := AddSubgroup.finiteIndex_iff.mpr (S.2.1.symm ▸ (pow_pos hp.pos e).ne')
    ⟨S.1.toAddSubgroup.hermiteNormalForm hS,
      (S.1.isIrreducible_iff_hermiteNormalForm hp hS).mp S.2.2,
      by rw [AddSubgroup.det_hermiteNormalForm_eq_index, S.2.1, Nat.cast_pow]⟩
  invFun A := ⟨A.1.subringOfSubringMatrix A.2.1.isSubringMatrix,
    by rw [A.1.subringOfSubringMatrix_index A.2.1.isSubringMatrix, A.2.2, ← Nat.cast_pow,
      Int.natAbs_natCast],
    (Matrix.isIrreducibleSubringMatrix_iff_subringOfSubringMatrix hp
      A.2.1.isSubringMatrix).mp A.2.1⟩
  left_inv S := Subtype.ext (S.1.subringOfSubringMatrix_hermiteNormalForm
    (AddSubgroup.finiteIndex_iff.mpr (S.2.1.symm ▸ (pow_pos hp.pos e).ne')))
  right_inv A := Subtype.ext (Matrix.hermiteNormalForm_subringOfSubringMatrix A.2.1.isSubringMatrix)

@[simp] theorem irredSubringEquivIrredSubringMatrix_apply {p : ℕ} (hp : p.Prime) (n e : ℕ)
    (S : {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = p ^ e ∧ S.IsIrreducible p}) :
    (irredSubringEquivIrredSubringMatrix hp n e S).1 = S.1.toAddSubgroup.hermiteNormalForm
      (AddSubgroup.finiteIndex_iff.mpr (S.2.1.symm ▸ (pow_pos hp.pos e).ne')) := rfl

@[simp] theorem irredSubringEquivIrredSubringMatrix_symm_apply {p : ℕ} (hp : p.Prime) (n e : ℕ)
    (A : {A : Matrix (Fin n) (Fin n) ℤ //
      A.IsIrreducibleSubringMatrix p ∧ A.det = (p : ℤ) ^ e}) :
    ((irredSubringEquivIrredSubringMatrix hp n e).symm A).1 =
      A.1.subringOfSubringMatrix A.2.1.isSubringMatrix := rfl

/-- Finiteness of irreducible index-`p^e` subrings of `Fin n → ℤ`. -/
theorem finite_irredSubring_index_eq {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    Finite {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = p ^ e ∧ S.IsIrreducible p} :=
  have := finite_subring_index_eq n (pow_pos hp.pos e)
  Finite.of_injective (fun S ↦ (⟨S.1, S.2.1⟩ :
    {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = p ^ e}))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (by simp only [Subtype.mk.injEq] at h; exact h)

/-- Finiteness of `n × n` irreducible subring matrices at `p` of determinant `p^e`. -/
theorem finite_irredSubringMatrix_det_eq {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    Finite {A : Matrix (Fin n) (Fin n) ℤ //
      A.IsIrreducibleSubringMatrix p ∧ A.det = (p : ℤ) ^ e} :=
  have := finite_irredSubring_index_eq hp n e
  Finite.of_equiv _ (irredSubringEquivIrredSubringMatrix hp n e)

end IrreducibleEquiv

end NumberTheory

/-! ### Explicit superdiagonal coordinate representation -/

namespace Matrix

section IrredOffDiag

/-- Explicit `(α.length + 1) × (α.length + 1)` matrix with subdiagonal `0`, non-final diagonal
`p ^ α[i]`, last column `1`, and strictly superdiagonal entries `p * a i j hij`. -/
def ofIrredOffDiag (p : ℕ) (α : List ℕ) (a : ∀ i j : Fin α.length, i < j → ℕ) :
    Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ :=
  Matrix.of fun r c ↦ if hc : c.val < α.length then if hr : r.val < α.length then
    let i : Fin α.length := ⟨r.val, hr⟩; let j : Fin α.length := ⟨c.val, hc⟩
    if hij : i < j then (p : ℤ) * (a i j hij : ℤ) else if i = j then (p : ℤ) ^ α[i] else 0
    else 0 else 1

/-- Definitional equation for `Matrix.ofIrredOffDiag`. -/
theorem ofIrredOffDiag_def (p : ℕ) (α : List ℕ) (a : ∀ i j : Fin α.length, i < j → ℕ) :
    ofIrredOffDiag p α a = Matrix.of fun r c ↦ if hc : c.val < α.length then
      if hr : r.val < α.length then let i : Fin α.length := ⟨r.val, hr⟩
        let j : Fin α.length := ⟨c.val, hc⟩; if hij : i < j then (p : ℤ) * (a i j hij : ℤ)
        else if i = j then (p : ℤ) ^ α[i] else 0 else 0 else 1 := rfl

@[simp] theorem ofIrredOffDiag_last_col (p : ℕ) (α : List ℕ)
    (a : ∀ i j : Fin α.length, i < j → ℕ) (r : Fin (α.length + 1)) :
    ofIrredOffDiag p α a r (Fin.last α.length) = 1 := by simp [ofIrredOffDiag]

@[simp] theorem ofIrredOffDiag_last_row (p : ℕ) (α : List ℕ)
    (a : ∀ i j : Fin α.length, i < j → ℕ) (j : Fin α.length) :
    ofIrredOffDiag p α a (Fin.last α.length) j.castSucc = 0 := by simp [ofIrredOffDiag, j.isLt]

@[simp] theorem ofIrredOffDiag_diag (p : ℕ) (α : List ℕ)
    (a : ∀ i j : Fin α.length, i < j → ℕ) (i : Fin α.length) :
    ofIrredOffDiag p α a i.castSucc i.castSucc = (p : ℤ) ^ α[i] := by simp [ofIrredOffDiag, i.isLt]

@[simp] theorem ofIrredOffDiag_of_lt (p : ℕ) (α : List ℕ) (a : ∀ i j : Fin α.length, i < j → ℕ)
    {i j : Fin α.length} (hij : i < j) :
    ofIrredOffDiag p α a i.castSucc j.castSucc = (p : ℤ) * (a i j hij : ℤ) := by
  simp [ofIrredOffDiag, i.isLt, j.isLt, hij]

@[simp] theorem ofIrredOffDiag_of_gt (p : ℕ) (α : List ℕ) (a : ∀ i j : Fin α.length, i < j → ℕ)
    {i j : Fin α.length} (hji : j < i) : ofIrredOffDiag p α a i.castSucc j.castSucc = 0 := by
  simp only [ofIrredOffDiag, of_apply, Fin.val_castSucc, i.isLt, j.isLt, ↓reduceDIte]
  rw [dite_eq_right (fun h ↦ absurd h hji.not_gt), ite_eq_right (fun h ↦ absurd h hji.ne')]

@[simp] theorem ofIrredOffDiag_col_last (p : ℕ) (α : List ℕ)
    (a : ∀ i j : Fin α.length, i < j → ℕ) :
    (ofIrredOffDiag p α a).col (Fin.last α.length) = 1 := funext (ofIrredOffDiag_last_col p α a)

/-- `Matrix.ofIrredOffDiag p α a` is upper triangular. -/
theorem ofIrredOffDiag_isUpperTriangular (p : ℕ) (α : List ℕ)
    (a : ∀ i j : Fin α.length, i < j → ℕ) : (ofIrredOffDiag p α a).IsUpperTriangular := by
  intro r c hcr; induction c using Fin.lastCases with
  | last => exact absurd hcr (Fin.le_last r).not_gt
  | cast j => induction r using Fin.lastCases with
    | last => exact ofIrredOffDiag_last_row p α a j
    | cast i => exact ofIrredOffDiag_of_gt p α a (Fin.castSucc_lt_castSucc_iff.mp hcr)

/-- `Matrix.ofIrredOffDiag p α a` is in column Hermite normal form whenever `1 < p`, `1 ≤ α[i]`,
and `a i j hij < p ^ (α[i] - 1)`. -/
theorem ofIrredOffDiag_isColHermiteNormalForm {p : ℕ} (hp : 1 < p) {α : List ℕ}
    (hα : ∀ k ∈ α, 1 ≤ k) (a : ∀ i j : Fin α.length, i < j → ℕ)
    (ha : ∀ (i j : Fin α.length) (hij : i < j), a i j hij < p ^ (α[i] - 1)) :
    (ofIrredOffDiag p α a).IsColHermiteNormalForm := by
  refine ⟨ofIrredOffDiag_isUpperTriangular p α a, fun r ↦ ?_, fun r c hrc ↦ ?_⟩
  · induction r using Fin.lastCases with
    | last => simp | cast i => rw [ofIrredOffDiag_diag]; exact pow_pos (by omega) _
  · induction r using Fin.lastCases with
    | last => exact absurd hrc (Fin.le_last c).not_gt
    | cast i => induction c using Fin.lastCases with
      | last =>
        rw [ofIrredOffDiag_last_col, ofIrredOffDiag_diag]
        have hi : 1 ≤ α[i] := hα _ (List.getElem_mem _)
        exact ⟨zero_le_one, by exact_mod_cast one_lt_pow₀ hp (by omega)⟩
      | cast j =>
        have hij : i < j := Fin.castSucc_lt_castSucc_iff.mp hrc
        rw [ofIrredOffDiag_of_lt p α a hij, ofIrredOffDiag_diag]
        refine ⟨mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg _), ?_⟩
        have hi : 1 ≤ α[i] := hα _ (List.getElem_mem _)
        exact_mod_cast (Nat.mul_lt_mul_of_pos_left (ha i j hij) (by omega)).trans_eq
          (by conv_rhs => rw [show α[i] = (α[i] - 1) + 1 by omega, pow_succ'])

/-- Every irreducible subring matrix with non-final diagonal `p ^ α[i]` equals
`Matrix.ofIrredOffDiag` applied to its divided superdiagonal entries. -/
theorem ofIrredOffDiag_eq_of_irredComp {p : ℕ} {α : List ℕ}
    {A : Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ}
    (hIrr : A.IsIrreducibleSubringMatrix p)
    (hdiag : ∀ i : Fin α.length, A i.castSucc i.castSucc = (p : ℤ) ^ α[i]) :
    ofIrredOffDiag p α (fun i j _ ↦ (A i.castSucc j.castSucc / (p : ℤ)).natAbs) = A := by
  ext r c; have hHNF := hIrr.isColHermiteNormalForm
  induction c using Fin.lastCases with
  | last => exact (ofIrredOffDiag_last_col p α _ r).trans (hIrr.last_col_eq_one r (by simp)).symm
  | cast j => induction r using Fin.lastCases with
    | last => rw [ofIrredOffDiag_last_row]; exact (hHNF.eq_zero_of_lt (Fin.castSucc_lt_last j)).symm
    | cast i =>
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [ofIrredOffDiag_of_lt p α _ hij, Int.natAbs_of_nonneg (Int.ediv_nonneg
          (hHNF.entry_nonneg (Fin.castSucc_lt_castSucc_iff.mpr hij)) (Int.natCast_nonneg p)),
          Int.mul_ediv_cancel' (hIrr.entry_dvd (Fin.castSucc_lt_castSucc_iff.mpr hij) (by simp))]
      · rw [ofIrredOffDiag_diag]; exact (hdiag i).symm
      · rw [ofIrredOffDiag_of_gt p α _ hji]
        exact (hHNF.eq_zero_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hji)).symm

end IrredOffDiag

end Matrix

namespace NumberTheory

open Matrix (ofIrredOffDiag intLatticeSubgroup ofIrredOffDiag_diag ofIrredOffDiag_of_lt
  ofIrredOffDiag_of_gt ofIrredOffDiag_last_col ofIrredOffDiag_last_row ofIrredOffDiag_col_last
  ofIrredOffDiag_isUpperTriangular ofIrredOffDiag_isColHermiteNormalForm
  ofIrredOffDiag_eq_of_irredComp mem_intLatticeSubgroup_iff col_mem_intLatticeSubgroup
  col_mul_mem_iff_sub_smul)

section IrredOffDiagEquiv

/-- Subtype of valid reduced off-diagonal quotients `a i j hij` for `Matrix.ofIrredOffDiag p α`. -/
abbrev IrredOffDiag (p : ℕ) (α : List ℕ) :=
  {a : ∀ i j : Fin α.length, i < j → ℕ //
    (∀ (i j : Fin α.length) (hij : i < j), a i j hij < p ^ (α[i.val] - 1)) ∧
    (∀ i j : Fin α.length, 0 < i.val → i ≤ j →
      (ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc ∈
        intLatticeSubgroup (ofIrredOffDiag p α a))}

/-- Bijection between irreducible subring matrices of composition `α` at prime `p` and valid
superdiagonal quotient families in `NumberTheory.IrredOffDiag p α`. -/
noncomputable def irredCompEquivOffDiag {p : ℕ} (hp : p.Prime) {α : List ℕ}
    (hα : ∀ k ∈ α, 1 ≤ k) :
    {A : Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ //
      A.IsIrreducibleSubringMatrix p ∧
        ∀ i : Fin α.length, A i.castSucc i.castSucc = (p : ℤ) ^ α[i]} ≃
      IrredOffDiag p α where
  toFun A :=
    let a : ∀ i j : Fin α.length, i < j → ℕ := fun i j _ ↦
      (A.1 i.castSucc j.castSucc / (p : ℤ)).natAbs
    have hA_eq := ofIrredOffDiag_eq_of_irredComp A.2.1 A.2.2
    ⟨a, fun i j hij ↦ by
      have ha_eq : (p : ℤ) * (a i j hij : ℤ) = A.1 i.castSucc j.castSucc := by
        have := congrFun (congrFun hA_eq i.castSucc) j.castSucc
        rwa [ofIrredOffDiag_of_lt p α a hij] at this
      have hltZ : A.1 i.castSucc j.castSucc < (p : ℤ) ^ α[i] :=
        A.2.2 i ▸ A.2.1.isColHermiteNormalForm.entry_lt_diag (Fin.castSucc_lt_castSucc_iff.mpr hij)
      rw [← ha_eq] at hltZ; have hltN : p * a i j hij < p ^ α[i] := by exact_mod_cast hltZ
      have hi : 1 ≤ α[i] := hα _ (List.getElem_mem _)
      rw [show p ^ α[i] = p * p ^ (α[i] - 1) by
        conv_lhs => rw [show α[i] = (α[i] - 1) + 1 by omega, pow_succ']] at hltN
      exact Nat.lt_of_mul_lt_mul_left hltN,
      fun i j _ _ ↦ by rw [hA_eq]; exact A.2.1.isSubringMatrix.col_mul_mem i.castSucc j.castSucc⟩
  invFun a :=
    let A := ofIrredOffDiag p α a.1
    have hHNF := ofIrredOffDiag_isColHermiteNormalForm hp.one_lt hα a.1 a.2.1
    have hlast := ofIrredOffDiag_col_last p α a.1
    have hsub : A.IsSubringMatrix := ⟨hHNF, hlast ▸ col_mem_intLatticeSubgroup A _, fun r c ↦ by
      induction r using Fin.lastCases with
      | last => exact Matrix.one_col_mul_mem A hlast c
      | cast i => induction c using Fin.lastCases with
        | last => exact Matrix.col_mul_one_mem A hlast i.castSucc
        | cast j =>
          rcases eq_or_ne i.val 0 with hi0 | hi0
          · rw [show i.castSucc = 0 from Fin.ext hi0]; exact hHNF.zero_col_mul_mem j.castSucc
          rcases eq_or_ne j.val 0 with hj0 | hj0
          · rw [mul_comm, show j.castSucc = 0 from Fin.ext hj0]
            exact hHNF.zero_col_mul_mem i.castSucc
          rcases le_total i j with hij | hji
          · exact a.2.2 i j (Nat.pos_of_ne_zero hi0) hij
          · rw [mul_comm]; exact a.2.2 j i (Nat.pos_of_ne_zero hj0) hji⟩
    ⟨A, ⟨hsub, fun r hr ↦ by
      have hr_lt : r.val < α.length := by omega
      rw [show r = (⟨r.val, hr_lt⟩ : Fin α.length).castSucc from rfl]; dsimp only [A]
      rw [ofIrredOffDiag_diag]; have hi : 1 ≤ α[r.val] := hα _ (List.getElem_mem hr_lt)
      change (p : ℤ) ∣ (p : ℤ) ^ α[r.val] ∧ 1 < (p : ℤ) ^ α[r.val]
      exact ⟨dvd_pow_self _ (by omega), by exact_mod_cast one_lt_pow₀ hp.one_lt (by omega)⟩,
      fun r c hrc hc ↦ by
        let r' : Fin α.length := ⟨r.val, by omega⟩; let c' : Fin α.length := ⟨c.val, by omega⟩
        have hrc' : r' < c' :=
          Fin.castSucc_lt_castSucc_iff.mp (show r'.castSucc < c'.castSucc from hrc)
        rw [show r = r'.castSucc from rfl, show c = c'.castSucc from rfl]; dsimp only [A]
        rw [ofIrredOffDiag_of_lt p α a.1 hrc']; exact dvd_mul_right _ _,
      fun r c hc ↦ by
        have hc_eq : c = Fin.last α.length := Fin.ext (by simpa using hc); subst hc_eq
        exact ofIrredOffDiag_last_col p α a.1 r⟩, fun i ↦ ofIrredOffDiag_diag p α a.1 i⟩
  left_inv := fun ⟨_, hIrr, hdiag⟩ ↦ Subtype.ext (ofIrredOffDiag_eq_of_irredComp hIrr hdiag)
  right_inv := fun ⟨a, _⟩ ↦ by
    ext i j hij; dsimp only; rw [ofIrredOffDiag_of_lt p α a hij,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne_zero)]; exact Int.natAbs_natCast _

@[simp] theorem irredCompEquivOffDiag_apply {p : ℕ} (hp : p.Prime) {α : List ℕ}
    (hα : ∀ k ∈ α, 1 ≤ k)
    (A : {A : Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ //
      A.IsIrreducibleSubringMatrix p ∧
        ∀ i : Fin α.length, A i.castSucc i.castSucc = (p : ℤ) ^ α[i]})
    (i j : Fin α.length) (hij : i < j) :
    (irredCompEquivOffDiag hp hα A).1 i j hij =
      (A.1 i.castSucc j.castSucc / (p : ℤ)).natAbs := rfl

@[simp] theorem irredCompEquivOffDiag_symm_apply {p : ℕ} (hp : p.Prime)
    {α : List ℕ} (hα : ∀ k ∈ α, 1 ≤ k) (a : IrredOffDiag p α) :
    ((irredCompEquivOffDiag hp hα).symm a).1 = ofIrredOffDiag p α a.1 := rfl

end IrredOffDiagEquiv

end NumberTheory
