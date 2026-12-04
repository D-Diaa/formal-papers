module

public import PaperLib.LinearAlgebra.Determinant.LexicographicCompound
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Basic

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import PaperLib.LinearAlgebra.ExteriorPower.SylvesterFranke

/-!
# Paired Laplace Expansions, Compound Adjugates, and Matrix Group Homomorphisms

This file establishes off-diagonal row and column paired Laplace vanishing over arbitrary
commutative rings, constructs the complementary compound matrix `Matrix.lexComplCompound` and
compound adjugate `Matrix.lexCompoundAdjugate` (`lexCompound p A * lexCompoundAdjugate p hp A =
A.det • 1`), derives the codimension-one classical adjugate bridge `Matrix.lexCodimOneCompound`
and its double-iteration identity `lexCodimOneCompound hn (lexCodimOneCompound hn A) =
A.det ^ (n - 2) • A`, and constructs the induced group homomorphisms on `GL`, `SL`, and `SO`
together with the exact kernel of `GeneralLinearGroup.lexCompoundHom`.

## Main declarations

* `Matrix.laplaceRowPairSum`, `Matrix.laplaceRowPairSum_def`,
  `Matrix.sum_sign_smul_det_submatrix_compl_eq_zero_of_ne`,
  `Matrix.laplaceRowPairSum_eq_zero_of_ne`,
  `Matrix.laplaceRowPairSum_self`, `Matrix.laplaceRowPairSum_eq_ite`, `Matrix.laplaceColPairSum`,
  `Matrix.laplaceColPairSum_def`, `Matrix.laplaceColPairSum_transpose`,
  `Matrix.laplaceColPairSum_eq_ite`, `Matrix.laplaceColPairSum_eq_zero_of_ne`
* `Matrix.lexComplCompound`, `Matrix.lexComplCompound_def`, `Matrix.lexComplCompound_apply`,
  `Matrix.lexComplCompound_apply_eq_lexCompound`, `Matrix.lexComplCompound_transpose`,
  `Matrix.transpose_lexComplCompound_eq_antitranspose`,
  `Matrix.transpose_lexComplCompound_eq_revMatrix`, `Matrix.laplaceSignDiag`,
  `Matrix.laplaceSignDiag_def`, `Matrix.laplaceSignDiag_apply`, `Matrix.laplaceSignDiag_mul_self`,
  `Matrix.transpose_laplaceSignDiag`, `Matrix.lexCompoundAdjugate`,
  `Matrix.lexCompoundAdjugate_def`, `Matrix.lexCompoundAdjugate_apply`,
  `Matrix.lexCompoundAdjugate_eq_revMatrix`, `Matrix.lexCompoundAdjugate_transpose`,
  `Matrix.lexCompound_mul_lexCompoundAdjugate`, `Matrix.lexCompoundAdjugate_mul_lexCompound`,
  `Matrix.inv_lexCompound_of_isUnit_det`, `Matrix.inv_lexCompound`
* `Matrix.lexCodimOneCompound`, `Matrix.lexCodimOneCompound_def`,
  `Matrix.lexCodimOneCompound_apply`,
  `Matrix.lexCodimOneCompound_one`, `Matrix.lexCodimOneCompound_mul`,
  `Matrix.lexCodimOneCompound_transpose`, `Matrix.det_lexCodimOneCompound`,
  `Matrix.adjugate_eq_lexCodimOneCompound`, `Matrix.lexCodimOneCompound_lexCodimOneCompound`
* `Matrix.lexCompound_eq_one_iff`, `Matrix.GeneralLinearGroup.lexCompoundHom`,
  `Matrix.GeneralLinearGroup.coe_lexCompoundHom`,
  `Matrix.GeneralLinearGroup.mem_ker_lexCompoundHom_iff`,
  `Matrix.SpecialLinearGroup.lexCompoundHom`, `Matrix.SpecialLinearGroup.coe_lexCompoundHom`,
  `Matrix.SpecialOrthogonalGroup.lexCompoundHom`, `Matrix.SpecialOrthogonalGroup.coe_lexCompoundHom`
* `Matrix.lexCompoundAdjugate_four_two_int_witness`,
  `Matrix.GeneralLinearGroup.neg_one_mem_ker_lexCompoundHom_four_two_int`,
  `Matrix.GeneralLinearGroup.exists_mem_ker_lexCompoundHom_two_not_scalar_int`
-/

@[expose] public section

namespace Matrix

section LaplacePair

variable {R : Type*} [CommRing R]

/-- Normalized paired row Laplace sum of `A : Matrix (Fin n) (Fin n) R` for `I, J`. -/
noncomputable def laplaceRowPairSum {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Set.powersetCard (Fin n) p) : R :=
  Set.powersetCard.sign J • ∑ S : Set.powersetCard (Fin n) p, Set.powersetCard.sign S •
    ((A.submatrix (I.val.orderEmbOfFin (Set.powersetCard.card_eq I))
        (S.val.orderEmbOfFin (Set.powersetCard.card_eq S))).det *
      (A.submatrix
        (J.valᶜ.orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))
        (S.valᶜ.orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det)

/-- Definitional formula for `Matrix.laplaceRowPairSum`. -/
theorem laplaceRowPairSum_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Set.powersetCard (Fin n) p) :
    A.laplaceRowPairSum I J =
      Set.powersetCard.sign J • ∑ S : Set.powersetCard (Fin n) p, Set.powersetCard.sign S •
        ((A.submatrix (I.val.orderEmbOfFin (Set.powersetCard.card_eq I))
            (S.val.orderEmbOfFin (Set.powersetCard.card_eq S))).det *
          (A.submatrix
            (J.valᶜ.orderEmbOfFin (k := n - p)
              (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))
            (S.valᶜ.orderEmbOfFin (k := n - p)
              (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det) := rfl

/-- **Off-diagonal row Laplace vanishing (unnormalized form).** For `I ≠ J`, pairing `p × p` minors
on `I` with complementary `(n - p) × (n - p)` minors on `Jᶜ` sums to `0`. -/
theorem sum_sign_smul_det_submatrix_compl_eq_zero_of_ne {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {I J : Set.powersetCard (Fin n) p} (hIJ : I ≠ J) :
    (∑ S : Set.powersetCard (Fin n) p, Set.powersetCard.sign S •
      ((A.submatrix (I.val.orderEmbOfFin (Set.powersetCard.card_eq I))
          (S.val.orderEmbOfFin (Set.powersetCard.card_eq S))).det *
        (A.submatrix
          (J.valᶜ.orderEmbOfFin (k := n - p)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))
          (S.valᶜ.orderEmbOfFin (k := n - p)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det)) =
      0 := by
  have hIcard : I.val.card = p := Set.powersetCard.card_eq I
  have hIc : I.valᶜ.card = n - p := by rw [Finset.card_compl, Fintype.card_fin, hIcard]
  have hJc : J.valᶜ.card = n - p := by
    rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦
    if hi : i ∈ I.val then A i j
    else A (J.valᶜ.orderEmbOfFin hJc
      ((I.valᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩)) j
  have hBI (a : Fin p) : B (I.val.orderEmbOfFin hIcard a) = A (I.val.orderEmbOfFin hIcard a) := by
    ext j; simp [B, Finset.orderEmbOfFin_mem I.val hIcard a]
  have hBIc (b : Fin (n - p)) :
      B (I.valᶜ.orderEmbOfFin hIc b) = A (J.valᶜ.orderEmbOfFin hJc b) := by
    ext j
    have hb_not : I.valᶜ.orderEmbOfFin hIc b ∉ I.val :=
      Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I.valᶜ hIc b)
    have hsub : (⟨I.valᶜ.orderEmbOfFin hIc b, Finset.mem_compl.mpr hb_not⟩ : ↥(I.valᶜ)) =
        I.valᶜ.orderIsoOfFin hIc b := rfl
    change (if hi : I.valᶜ.orderEmbOfFin hIc b ∈ I.val then A _ j
      else A (J.valᶜ.orderEmbOfFin hJc
        ((I.valᶜ.orderIsoOfFin hIc).symm ⟨_, Finset.mem_compl.mpr hi⟩)) j) =
      A (J.valᶜ.orderEmbOfFin hJc b) j
    split_ifs; rw [hsub, OrderIso.symm_apply_apply]
  have hsum : (∑ S : Set.powersetCard (Fin n) p, Set.powersetCard.sign S •
      ((A.submatrix (I.val.orderEmbOfFin hIcard)
          (S.val.orderEmbOfFin (Set.powersetCard.card_eq S))).det *
        (A.submatrix (J.valᶜ.orderEmbOfFin hJc)
          (S.valᶜ.orderEmbOfFin (k := n - p)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det)) =
      B.rowMinorSum I.val hIcard := by
    rw [rowMinorSum_def]; refine Finset.sum_congr rfl fun S _ ↦ congrArg (_ • ·) ?_
    congr 2 <;> [ext a c; ext b c] <;> [exact (congrFun (hBI a) _).symm;
      exact (congrFun (hBIc b) _).symm]
  rw [hsum, rowMinorSum_eq_sign_smul_det]
  obtain ⟨x, hxI, hxJ⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp hIJ
  obtain ⟨b, hb⟩ : x ∈ Set.range (J.valᶜ.orderEmbOfFin hJc) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hxJ
  let y : Fin n := I.valᶜ.orderEmbOfFin hIc b
  have hxy : x ≠ y := fun heq ↦ by
    have hy : y ∉ I.val := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I.valᶜ hIc b)
    exact hy (by rwa [← heq])
  have hrow_eq : B x = B y := by
    have hBx : B x = A x := funext fun _ ↦ dite_eq_left_iff.mpr fun h ↦ False.elim (h hxI)
    rw [hBx, hBIc b, hb]
  rw [det_zero_of_row_eq hxy hrow_eq, smul_zero]

/-- **Off-diagonal row Laplace vanishing.** For `I ≠ J`, `A.laplaceRowPairSum I J = 0`. -/
theorem laplaceRowPairSum_eq_zero_of_ne {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    {I J : Set.powersetCard (Fin n) p} (hIJ : I ≠ J) : A.laplaceRowPairSum I J = 0 := by
  rw [laplaceRowPairSum_def, sum_sign_smul_det_submatrix_compl_eq_zero_of_ne A hIJ, smul_zero]

@[simp] theorem laplaceRowPairSum_self {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I : Set.powersetCard (Fin n) p) : A.laplaceRowPairSum I I = A.det := by
  have h := det_eq_sign_mul_rowMinorSum A I.val (Set.powersetCard.card_eq I)
  rw [rowMinorSum_def] at h; exact h.symm

/-- **Kronecker–Laplace row expansion identity.** -/
theorem laplaceRowPairSum_eq_ite {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Set.powersetCard (Fin n) p) :
    A.laplaceRowPairSum I J = if I = J then A.det else 0 := by
  split_ifs with hIJ
  · subst hIJ; exact laplaceRowPairSum_self A I
  · exact laplaceRowPairSum_eq_zero_of_ne A hIJ

/-- Normalized paired column Laplace sum of `A : Matrix (Fin n) (Fin n) R` for `I, J`. -/
noncomputable def laplaceColPairSum {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Set.powersetCard (Fin n) p) : R :=
  Set.powersetCard.sign I • ∑ S : Set.powersetCard (Fin n) p, Set.powersetCard.sign S •
    ((A.submatrix (S.val.orderEmbOfFin (Set.powersetCard.card_eq S))
        (J.val.orderEmbOfFin (Set.powersetCard.card_eq J))).det *
      (A.submatrix
        (S.valᶜ.orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))
        (I.valᶜ.orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det)

/-- Definitional formula for `Matrix.laplaceColPairSum`. -/
theorem laplaceColPairSum_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Set.powersetCard (Fin n) p) :
    A.laplaceColPairSum I J =
      Set.powersetCard.sign I • ∑ S : Set.powersetCard (Fin n) p, Set.powersetCard.sign S •
        ((A.submatrix (S.val.orderEmbOfFin (Set.powersetCard.card_eq S))
            (J.val.orderEmbOfFin (Set.powersetCard.card_eq J))).det *
          (A.submatrix
            (S.valᶜ.orderEmbOfFin (k := n - p)
              (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))
            (I.valᶜ.orderEmbOfFin (k := n - p)
              (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det) := rfl

@[simp] theorem laplaceColPairSum_transpose {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Set.powersetCard (Fin n) p) :
    Aᵀ.laplaceColPairSum I J = A.laplaceRowPairSum J I := by
  simp only [laplaceColPairSum_def, laplaceRowPairSum_def]; congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]

/-- **Kronecker–Laplace column expansion identity.** -/
theorem laplaceColPairSum_eq_ite {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Set.powersetCard (Fin n) p) :
    A.laplaceColPairSum I J = if I = J then A.det else 0 := by
  have h := laplaceColPairSum_transpose Aᵀ I J
  rw [transpose_transpose, laplaceRowPairSum_eq_ite, det_transpose] at h
  simpa only [eq_comm] using h

/-- **Off-diagonal column Laplace vanishing.** For `I ≠ J`, `A.laplaceColPairSum I J = 0`. -/
theorem laplaceColPairSum_eq_zero_of_ne {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    {I J : Set.powersetCard (Fin n) p} (hIJ : I ≠ J) : A.laplaceColPairSum I J = 0 := by
  rw [laplaceColPairSum_eq_ite]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hIJ h)

end LaplacePair

section LexComplCompound

variable {R : Type*} [CommRing R]

/-- Complementary compound matrix of `A` (`p ≤ n`), whose `(r, c)` entry is the `(n - p) × (n - p)`
minor on the complements of the `r`-th and `c`-th `p`-subsets in lexicographic order. -/
noncomputable def lexComplCompound (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  have hnp : (n - p) + p = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact Nat.sub_add_cancel hp
  Matrix.of fun r c ↦ (A.submatrix
    (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.compl hnp ((Set.powersetCard.lexFinChooseEquiv n p).symm r)))
    (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.compl hnp ((Set.powersetCard.lexFinChooseEquiv n p).symm c)))).det

/-- Definitional equation for `Matrix.lexComplCompound`. -/
theorem lexComplCompound_def (p : ℕ) {n : ℕ} (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    lexComplCompound p hp A = Matrix.of fun r c ↦ (A.submatrix
      (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.compl (m := n - p)
        (by rw [Fintype.card_fin]; exact Nat.sub_add_cancel hp)
        ((Set.powersetCard.lexFinChooseEquiv n p).symm r)))
      (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.compl (m := n - p)
        (by rw [Fintype.card_fin]; exact Nat.sub_add_cancel hp)
        ((Set.powersetCard.lexFinChooseEquiv n p).symm c)))).det := rfl

@[simp, grind =] theorem lexComplCompound_apply (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (r c : Fin (n.choose p)) :
    lexComplCompound p hp A r c =
      (A.submatrix
        ((((Set.powersetCard.lexFinChooseEquiv n p).symm r).valᶜ).orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))
        ((((Set.powersetCard.lexFinChooseEquiv n p).symm c).valᶜ).orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det := rfl

/-- Entrywise identification of `lexComplCompound p hp A` with `lexCompound (n - p) A` at
`(r.rev, c.rev)`. -/
theorem lexComplCompound_apply_eq_lexCompound (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (r c : Fin (n.choose p)) :
    lexComplCompound p hp A r c =
      lexCompound (n - p) A (Fin.cast (Nat.choose_symm hp).symm r.rev)
        (Fin.cast (Nat.choose_symm hp).symm c.rev) := by
  rw [lexComplCompound_def, of_apply, Set.powersetCard.compl_lexFinChooseEquiv_symm hp,
    Set.powersetCard.compl_lexFinChooseEquiv_symm hp,
    Set.powersetCard.ofFinEmbEquiv_symm_lexFinChooseEquiv_symm,
    Set.powersetCard.ofFinEmbEquiv_symm_lexFinChooseEquiv_symm, lexCompound_apply]

@[simp] theorem lexComplCompound_transpose (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : lexComplCompound p hp Aᵀ = (lexComplCompound p hp A)ᵀ := by
  ext r c; rw [lexComplCompound_apply, transpose_apply, lexComplCompound_apply,
    ← transpose_submatrix, det_transpose]

/-- **Antitranspose factorization of the complementary compound matrix.** -/
theorem transpose_lexComplCompound_eq_antitranspose (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (lexComplCompound p hp A)ᵀ =
      (lexCompound (n - p) A).antitranspose.submatrix
        (finCongr (Nat.choose_symm hp).symm) (finCongr (Nat.choose_symm hp).symm) := by
  ext r c; rw [transpose_apply, lexComplCompound_apply_eq_lexCompound, submatrix_apply,
    antitranspose_apply, finCongr_apply, finCongr_apply, Fin.cast_rev, Fin.cast_rev]

/-- **Reversal-matrix factorization of the complementary compound matrix.** -/
theorem transpose_lexComplCompound_eq_revMatrix (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (lexComplCompound p hp A)ᵀ = revMatrix (n.choose p) R *
      ((lexCompound (n - p) A).submatrix
        (finCongr (Nat.choose_symm hp).symm) (finCongr (Nat.choose_symm hp).symm))ᵀ *
      revMatrix (n.choose p) R := by
  rw [revMatrix_mul_transpose_mul_revMatrix, transpose_lexComplCompound_eq_antitranspose]
  ext r c; simp [Fin.cast_rev]

end LexComplCompound

section LaplaceSignDiag

/-- Diagonal matrix of unshuffle signs `Set.powersetCard.sign` indexed in lexicographic order. -/
noncomputable def laplaceSignDiag (n p : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  Matrix.diagonal fun r ↦
    ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm r) : ℤ) : R)

/-- Definitional equation for `Matrix.laplaceSignDiag`. -/
theorem laplaceSignDiag_def (n p : ℕ) (R : Type*) [CommRing R] :
    laplaceSignDiag n p R = Matrix.diagonal fun r ↦
      ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm r) : ℤ) : R) := rfl

@[simp, grind =] theorem laplaceSignDiag_apply (n p : ℕ) (R : Type*) [CommRing R]
    (r c : Fin (n.choose p)) :
    laplaceSignDiag n p R r c =
      if r = c then
        ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm r) : ℤ) : R)
      else 0 := by rw [laplaceSignDiag_def, diagonal_apply]

/-- `laplaceSignDiag n p R` is a diagonal sign involution (`laplaceSignDiag^2 = 1`). -/
@[simp] theorem laplaceSignDiag_mul_self (n p : ℕ) (R : Type*) [CommRing R] :
    laplaceSignDiag n p R * laplaceSignDiag n p R = 1 := by
  rw [laplaceSignDiag_def, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin (n.choose p)) (α := R) with r
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

@[simp] theorem transpose_laplaceSignDiag (n p : ℕ) (R : Type*) [CommRing R] :
    (laplaceSignDiag n p R)ᵀ = laplaceSignDiag n p R := by
  rw [laplaceSignDiag_def, diagonal_transpose]

end LaplaceSignDiag

section CompoundAdjugate

variable {R : Type*} [CommRing R]

/-- The order-`p` compound adjugate of `A : Matrix (Fin n) (Fin n) R` (`p ≤ n`). -/
noncomputable def lexCompoundAdjugate (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  laplaceSignDiag n p R * (lexComplCompound p hp A)ᵀ * laplaceSignDiag n p R

/-- Definitional equation for `Matrix.lexCompoundAdjugate`. -/
theorem lexCompoundAdjugate_def (p : ℕ) {n : ℕ} (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    lexCompoundAdjugate p hp A =
      laplaceSignDiag n p R * (lexComplCompound p hp A)ᵀ * laplaceSignDiag n p R := rfl

@[simp, grind =] theorem lexCompoundAdjugate_apply (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (r c : Fin (n.choose p)) :
    lexCompoundAdjugate p hp A r c =
      ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm r) : ℤ) : R) *
        lexComplCompound p hp A c r *
        ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm c) : ℤ) : R) := by
  rw [lexCompoundAdjugate_def, laplaceSignDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    transpose_apply]

/-- Explicit factorization of `lexCompoundAdjugate p hp A` via `revMatrix` and
`lexCompound (n - p) A`. -/
theorem lexCompoundAdjugate_eq_revMatrix (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCompoundAdjugate p hp A = laplaceSignDiag n p R *
      (revMatrix (n.choose p) R *
        ((lexCompound (n - p) A).submatrix
          (finCongr (Nat.choose_symm hp).symm) (finCongr (Nat.choose_symm hp).symm))ᵀ *
        revMatrix (n.choose p) R) * laplaceSignDiag n p R := by
  rw [lexCompoundAdjugate_def, transpose_lexComplCompound_eq_revMatrix]

@[simp] theorem lexCompoundAdjugate_transpose (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (lexCompoundAdjugate p hp A)ᵀ = lexCompoundAdjugate p hp Aᵀ := by
  rw [lexCompoundAdjugate_def, lexCompoundAdjugate_def, transpose_mul, transpose_mul,
    transpose_laplaceSignDiag, transpose_transpose, lexComplCompound_transpose,
    transpose_transpose, Matrix.mul_assoc]

private lemma orderEmbOfFin_congr_eq {n k : ℕ} {U V : Finset (Fin n)} (hUV : U = V)
    (hU : U.card = k) (hV : V.card = k) :
    (U.orderEmbOfFin hU : Fin k → Fin n) = V.orderEmbOfFin hV := by
  subst hUV; funext b; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl

/-- **Right compound adjugate theorem.** `lexCompound p A * lexCompoundAdjugate p hp A = A.det • 1`.
-/
theorem lexCompound_mul_lexCompoundAdjugate {p n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCompound p A * lexCompoundAdjugate p hp A = A.det • 1 := by
  ext r c; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  let e := Set.powersetCard.lexFinChooseEquiv n p; rw [← e.sum_comp]
  have hsum : (∑ S : Set.powersetCard (Fin n) p,
      lexCompound p A r (e S) * lexCompoundAdjugate p hp A (e S) c) =
      A.laplaceRowPairSum (e.symm r) (e.symm c) := by
    rw [laplaceRowPairSum_def, Finset.smul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    have heS : (Set.powersetCard.lexFinChooseEquiv n p).symm (e S) = S := e.symm_apply_apply S
    have hSc : S.valᶜ.card = n - p := by
      rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]
    have hcc : (e.symm c).valᶜ.card = n - p := by
      rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]
    have hleft : lexCompound p A r (e S) =
        (A.submatrix ((e.symm r).val.orderEmbOfFin (Set.powersetCard.card_eq _))
          (S.val.orderEmbOfFin (Set.powersetCard.card_eq S))).det := by
      rw [lexCompound_apply, ← Set.powersetCard.orderEmbOfFin_lexFinChooseEquiv_symm n p r,
        Set.powersetCard.lexOrderEmb_lexFinChooseEquiv]; rfl
    have hcompl : lexComplCompound p hp A c (e S) =
        (A.submatrix ((e.symm c).valᶜ.orderEmbOfFin hcc) (S.valᶜ.orderEmbOfFin hSc)).det := by
      rw [lexComplCompound_apply]; congr 2
      exact orderEmbOfFin_congr_eq (congrArg (fun T : Set.powersetCard (Fin n) p ↦ T.valᶜ) heS)
        _ hSc
    rw [hleft, lexCompoundAdjugate_apply, hcompl, heS, Units.smul_def, Units.smul_def,
      zsmul_eq_mul, zsmul_eq_mul]; ring
  rw [hsum, laplaceRowPairSum_eq_ite]; simp [e.symm.injective.eq_iff]

/-- **Left compound adjugate theorem.** `lexCompoundAdjugate p hp A * lexCompound p A = A.det • 1`.
-/
theorem lexCompoundAdjugate_mul_lexCompound {p n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCompoundAdjugate p hp A * lexCompound p A = A.det • 1 := by
  apply transpose_injective
  rw [transpose_mul, lexCompoundAdjugate_transpose, ← lexCompound_transpose,
    lexCompound_mul_lexCompoundAdjugate hp Aᵀ, det_transpose, transpose_smul, transpose_one]

/-- **Compound matrix inverse over a commutative ring.** When `IsUnit A.det` and `p ≤ n`,
`(lexCompound p A)⁻¹ = Ring.inverse A.det • lexCompoundAdjugate p hp A`. -/
theorem inv_lexCompound_of_isUnit_det {p n : ℕ} (hp : p ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) :
    (lexCompound p A)⁻¹ = Ring.inverse A.det • lexCompoundAdjugate p hp A := by
  set B := Ring.inverse A.det • lexCompoundAdjugate p hp A
  have hmul : lexCompound p A * B = 1 := by
    rw [mul_smul_comm, lexCompound_mul_lexCompoundAdjugate hp A, smul_smul,
      Ring.inverse_mul_cancel A.det hA, one_smul]
  calc (lexCompound p A)⁻¹ = (lexCompound p A)⁻¹ * (lexCompound p A * B) := by
        rw [hmul, Matrix.mul_one]
    _ = ((lexCompound p A)⁻¹ * lexCompound p A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [nonsing_inv_mul _ (isUnit_det_of_right_inverse hmul), Matrix.one_mul]

/-- **Compound matrix inverse over a field.** When `A.det ≠ 0` and `p ≤ n`,
`(lexCompound p A)⁻¹ = (A.det)⁻¹ • lexCompoundAdjugate p hp A`. -/
theorem inv_lexCompound {K : Type*} [Field K] {p n : ℕ} (hp : p ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) :
    (lexCompound p A)⁻¹ = (A.det)⁻¹ • lexCompoundAdjugate p hp A := by
  rw [inv_lexCompound_of_isUnit_det hp hA.isUnit, Ring.inverse_eq_inv']

/-- For `1 ≤ n`, the codimension-one (`p = n - 1`) lexicographic compound matrix of `A`, reindexed
as an `n × n` matrix on `Fin n`. -/
noncomputable def lexCodimOneCompound {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  have h : n = n.choose (n - 1) := by
    rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.choose_one_right]
  (lexCompound (n - 1) A).submatrix (finCongr h) (finCongr h)

/-- Definitional equation for `Matrix.lexCodimOneCompound`. -/
theorem lexCodimOneCompound_def {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    lexCodimOneCompound hn A = (lexCompound (n - 1) A).submatrix
      (finCongr (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn,
        Nat.choose_one_right]))
      (finCongr (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn,
        Nat.choose_one_right])) := rfl

@[simp, grind =] theorem lexCodimOneCompound_apply {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    lexCodimOneCompound hn A i j = lexCompound (n - 1) A
      (Fin.cast (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn,
        Nat.choose_one_right]) i)
      (Fin.cast (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn,
        Nat.choose_one_right]) j) := rfl

/-- `lexCodimOneCompound hn 1 = 1`. -/
@[simp] theorem lexCodimOneCompound_one {n : ℕ} (hn : 1 ≤ n) :
    lexCodimOneCompound hn (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [lexCodimOneCompound_def, lexCompound_one, submatrix_one_equiv]

/-- Multiplicativity of `Matrix.lexCodimOneCompound`. -/
theorem lexCodimOneCompound_mul {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) R) :
    lexCodimOneCompound hn (A * B) = lexCodimOneCompound hn A * lexCodimOneCompound hn B := by
  let e : Fin n ≃ Fin (n.choose (n - 1)) := finCongr
    (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.choose_one_right])
  change (lexCompound (n - 1) (A * B)).submatrix e e =
    (lexCompound (n - 1) A).submatrix e e * (lexCompound (n - 1) B).submatrix e e
  rw [lexCompound_mul, submatrix_mul_equiv _ _ _ e]

/-- Transpose equivariance of `Matrix.lexCodimOneCompound`. -/
@[simp] theorem lexCodimOneCompound_transpose {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    lexCodimOneCompound hn Aᵀ = (lexCodimOneCompound hn A)ᵀ := by
  ext i j; rw [lexCodimOneCompound_apply, transpose_apply, lexCodimOneCompound_apply,
    lexCompound_transpose, transpose_apply]

/-- For `1 ≤ n`, `(lexCodimOneCompound hn A).det = A.det ^ (n - 1)`. -/
theorem det_lexCodimOneCompound {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    (lexCodimOneCompound hn A).det = A.det ^ (n - 1) := by
  rw [lexCodimOneCompound_def, det_submatrix_equiv_self]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rw [det_lexCompound (by omega : 1 ≤ n - 1), show (n - 1).choose (n - 1 - 1) = n - 1 by
      rw [← Nat.choose_symm (by omega : n - 1 - 1 ≤ n - 1),
        show n - 1 - (n - 1 - 1) = 1 by omega, Nat.choose_one_right]]

/-- **Classical adjugate via the codimension-one compound matrix.** -/
theorem adjugate_eq_lexCodimOneCompound {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    A.adjugate = Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) *
      revMatrix n R * (lexCodimOneCompound hn A)ᵀ * revMatrix n R *
      Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hcast : (m + 1).choose m = m + 1 := Nat.choose_succ_self_right m
  ext i j; rw [adjugate_fin_succ_eq_det_submatrix]
  have hmid : Matrix.diagonal (fun k : Fin (m + 1) ↦ (-1 : R) ^ (k : ℕ)) *
      revMatrix (m + 1) R * (lexCodimOneCompound hn A)ᵀ * revMatrix (m + 1) R =
      Matrix.diagonal (fun k : Fin (m + 1) ↦ (-1 : R) ^ (k : ℕ)) *
        (lexCodimOneCompound hn A).antitranspose := by
    rw [← revMatrix_mul_transpose_mul_revMatrix]; simp only [Matrix.mul_assoc]
  rw [hmid, Matrix.mul_diagonal, Matrix.diagonal_mul, antitranspose_apply,
    lexCodimOneCompound_apply]
  have hterm : lexCompound (m + 1 - 1) A (Fin.cast hcast.symm j.rev) (Fin.cast hcast.symm i.rev) =
      (A.submatrix j.succAbove i.succAbove).det := by
    change lexCompound m A (Fin.cast hcast.symm j.rev) (Fin.cast hcast.symm i.rev) = _
    rw [lexCompound_apply]; congr 1; ext a b
    rw [submatrix_apply, submatrix_apply,
      congrFun (Set.powersetCard.coe_lexOrderEmb_succ hcast (Fin.cast hcast.symm j.rev)) a,
      congrFun (Set.powersetCard.coe_lexOrderEmb_succ hcast (Fin.cast hcast.symm i.rev)) b]; simp
  rw [hterm, pow_add]; ring

/-- **Double codimension-one compound theorem.** When `2 ≤ n`, iterating `lexCodimOneCompound hn`
twice recovers `A.det ^ (n - 2) • A`. -/
theorem lexCodimOneCompound_lexCodimOneCompound {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCodimOneCompound hn (lexCodimOneCompound hn A) = A.det ^ (n - 2) • A := by
  set D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)
  set J : Matrix (Fin n) (Fin n) R := revMatrix n R
  set P : Matrix (Fin n) (Fin n) R := J * D; set Q : Matrix (Fin n) (Fin n) R := D * J
  have hD2 : D * D = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin n) (α := R) with i
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hJ2 : J * J = 1 := revMatrix_mul_self n R
  have hPQ : P * Q = 1 := by
    calc J * D * (D * J) = J * (D * D) * J := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD2, Matrix.mul_one, hJ2]
  have hQP : Q * P = 1 := by
    calc D * J * (J * D) = D * (J * J) * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJ2, Matrix.mul_one, hD2]
  have hPT : Pᵀ = Q := by rw [transpose_mul, diagonal_transpose, transpose_revMatrix]
  have hQT : Qᵀ = P := by rw [transpose_mul, transpose_revMatrix, diagonal_transpose]
  have hP2 : P * P = (-1 : R) ^ (n - 1) • 1 := by
    ext i j
    have hP_entry (a b : Fin n) : P a b = (if a.rev = b then 1 else 0) * (-1 : R) ^ (b : ℕ) := by
      change (revMatrix n R * Matrix.diagonal fun k : Fin n ↦ (-1 : R) ^ (k : ℕ)) a b = _
      rw [Matrix.mul_diagonal, revMatrix_apply]
    have hPP_entry : (P * P) i j = P i i.rev * P i.rev j := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single i.rev]; intro k hk
      have hne : i.rev ≠ k := fun heq ↦ hk heq.symm
      rw [hP_entry i k, ite_eq_right_iff.mpr fun hc ↦ False.elim (hne hc), zero_mul, zero_mul]
    rw [hPP_entry, hP_entry, hP_entry, ite_eq_left_iff.mpr fun hc ↦ False.elim (hc rfl),
      one_mul, Fin.rev_rev, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
      rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc rfl), one_mul, mul_one, ← pow_add,
        Fin.rev_add_cast]; rfl
    · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hij hc), zero_mul, mul_zero, mul_zero]
  have hQ2 : Q * Q = (-1 : R) ^ (n - 1) • 1 := by
    apply transpose_injective; rw [transpose_mul, hQT, hP2, transpose_smul, transpose_one]
  have hC_eq (M : Matrix (Fin n) (Fin n) R) : lexCodimOneCompound hn M = P * M.adjugateᵀ * Q := by
    have hadj : M.adjugate = Q * (lexCodimOneCompound hn M)ᵀ * P := by
      simpa only [D, J, P, Q, Matrix.mul_assoc] using adjugate_eq_lexCodimOneCompound hn M
    have h1 : P * M.adjugate * Q = (lexCodimOneCompound hn M)ᵀ := by
      rw [hadj]; calc P * (Q * (lexCodimOneCompound hn M)ᵀ * P) * Q
          = (P * Q) * (lexCodimOneCompound hn M)ᵀ * (P * Q) := by simp only [Matrix.mul_assoc]
        _ = (lexCodimOneCompound hn M)ᵀ := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
    apply transpose_injective
    rw [transpose_mul (P * M.adjugateᵀ) Q, transpose_mul P M.adjugateᵀ, hQT, hPT,
      transpose_transpose, ← h1, Matrix.mul_assoc]
  have hadj_P : P.adjugate = P.det • Q := by
    calc P.adjugate = Q * (P * P.adjugate) := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = P.det • Q := by rw [mul_adjugate, mul_smul_comm, Matrix.mul_one]
  have hadj_Q : Q.adjugate = Q.det • P := by
    calc Q.adjugate = P * (Q * Q.adjugate) := by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      _ = Q.det • P := by rw [mul_adjugate, mul_smul_comm, Matrix.mul_one]
  have hdetQP : Q.det * P.det = 1 := by rw [← det_mul, hQP, det_one]
  have hadj_conj (X : Matrix (Fin n) (Fin n) R) : (P * X * Q).adjugate = P * X.adjugate * Q := by
    rw [adjugate_mul_distrib (P * X) Q, adjugate_mul_distrib P X, hadj_Q, hadj_P]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hdetQP, mul_comm P.det Q.det,
      one_smul, Matrix.mul_assoc]
  rw [hC_eq (lexCodimOneCompound hn A), hC_eq A, hadj_conj, ← adjugate_transpose,
    transpose_mul (P * A.adjugate.adjugateᵀ) Q, transpose_mul P A.adjugate.adjugateᵀ,
    hQT, hPT, transpose_transpose]
  calc P * (P * (A.adjugate.adjugate * Q)) * Q
      = (P * P) * A.adjugate.adjugate * (Q * Q) := by simp only [Matrix.mul_assoc]
    _ = ((-1 : R) ^ (n - 1) * (-1 : R) ^ (n - 1)) • A.adjugate.adjugate := by
      rw [hP2, hQ2, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul]
    _ = A.adjugate.adjugate := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    _ = A.det ^ (n - 2) • A := by
      rw [adjugate_adjugate A (by rw [Fintype.card_fin]; omega), Fintype.card_fin]

/-- **Exact kernel of `Matrix.lexCompound` on square matrices.** When `1 ≤ p` and `p + 1 ≤ n`,
`lexCompound p A = 1` holds if and only if `A = c • 1` for some `c : R` with `c ^ p = 1`. -/
theorem lexCompound_eq_one_iff {p n : ℕ} (hp : 1 ≤ p) (hpn : p + 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCompound p A = 1 ↔ ∃ c : R, c ^ p = 1 ∧ A = c • 1 := by
  have hcomp_iff : lexCompound p A = 1 ↔ compound p A = 1 := by
    rw [lexCompound_eq_compound_submatrix]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, submatrix_one_equiv]⟩
    have hsub := congrArg (fun M : Matrix _ _ R ↦
      M.submatrix (lexCompoundPerm n p).symm (lexCompoundPerm n p).symm) h
    simpa [submatrix_submatrix, submatrix_one_equiv] using hsub
  have hext_iff : compound p A = 1 ↔ exteriorPower.map p A.mulVecLin = LinearMap.id := by
    rw [compound_def, ← LinearMap.toMatrix'_id,
      (LinearMap.toMatrix' : _ ≃ₗ[R] _).injective.eq_iff]
    exact ⟨fun h ↦ LinearMap.ext fun x ↦ (exteriorPower.piEquiv R n p).injective <| by
        simpa using LinearMap.congr_fun h (exteriorPower.piEquiv R n p x),
      fun h ↦ LinearMap.ext fun v ↦ (exteriorPower.piEquiv R n p).symm.injective <| by
        rw [LinearMap.piEquiv_symm_exteriorPowerCoords, h, LinearMap.id_apply, LinearMap.id_apply]⟩
  have hcard : (p + 1 : ℕ) ≤ ENat.card (Fin n) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact_mod_cast hpn
  rw [hcomp_iff, hext_iff,
    (Pi.basisFun R (Fin n)).exteriorPower_map_linearMap_eq_id_iff_of_lt hp hcard A.mulVecLin]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.toLin'_apply', ← Matrix.toLin'_one, ← map_smul,
    (Matrix.toLin' : _ ≃ₗ[R] _).injective.eq_iff]

end CompoundAdjugate

namespace GeneralLinearGroup

variable {R : Type*} [CommRing R]

/-- The order-`p` lexicographic compound group homomorphism
`GL (Fin n) R →* GL (Fin (n.choose p)) R`. -/
noncomputable def lexCompoundHom (p : ℕ) {n : ℕ} :
    GL (Fin n) R →* GL (Fin (n.choose p)) R where
  toFun g :=
    { val := Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R)
      inv := Matrix.lexCompound p (↑g⁻¹ : Matrix (Fin n) (Fin n) R)
      val_inv := by rw [← Matrix.lexCompound_mul, Units.mul_inv, Matrix.lexCompound_one]
      inv_val := by rw [← Matrix.lexCompound_mul, Units.inv_mul, Matrix.lexCompound_one] }
  map_one' := by
    ext r c; change Matrix.lexCompound p (1 : Matrix (Fin n) (Fin n) R) r c = _
    rw [Matrix.lexCompound_one]; rfl
  map_mul' g h := by
    ext r c
    change Matrix.lexCompound p ((g : Matrix (Fin n) (Fin n) R) * (h : Matrix (Fin n) (Fin n) R))
      r c = _
    rw [Matrix.lexCompound_mul]; rfl

@[simp] theorem coe_lexCompoundHom (p : ℕ) {n : ℕ} (g : GL (Fin n) R) :
    (lexCompoundHom p g : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R) =
      Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R) := rfl

/-- **Exact kernel of `GeneralLinearGroup.lexCompoundHom`.** For `1 ≤ p` and `p + 1 ≤ n`,
`g ∈ (lexCompoundHom p).ker` iff `(g : Matrix (Fin n) (Fin n) R) = c • 1` with `c ^ p = 1`. -/
theorem mem_ker_lexCompoundHom_iff {p n : ℕ} (hp : 1 ≤ p) (hpn : p + 1 ≤ n)
    (g : GL (Fin n) R) :
    g ∈ (GeneralLinearGroup.lexCompoundHom (R := R) p).ker ↔
      ∃ c : R, c ^ p = 1 ∧ (g : Matrix (Fin n) (Fin n) R) = c • 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, coe_lexCompoundHom, Units.val_one,
    Matrix.lexCompound_eq_one_iff hp hpn]

end GeneralLinearGroup

namespace SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The order-`p` lexicographic compound group homomorphism on `SpecialLinearGroup`. -/
noncomputable def lexCompoundHom (p : ℕ) {n : ℕ} :
    SpecialLinearGroup (Fin n) R →* SpecialLinearGroup (Fin (n.choose p)) R where
  toFun g := ⟨Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R), by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Matrix.lexCompound_zero, det_one]
    · rw [Matrix.det_lexCompound hp, g.2, one_pow]⟩
  map_one' := Subtype.ext (Matrix.lexCompound_one p n)
  map_mul' g h := Subtype.ext
    (Matrix.lexCompound_mul p (g : Matrix (Fin n) (Fin n) R) (h : Matrix (Fin n) (Fin n) R))

@[simp] theorem coe_lexCompoundHom (p : ℕ) {n : ℕ} (g : SpecialLinearGroup (Fin n) R) :
    (lexCompoundHom p g : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R) =
      Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R) := rfl

end SpecialLinearGroup

namespace SpecialOrthogonalGroup

variable {R : Type*} [CommRing R]

attribute [local instance] starRingOfComm

/-- The order-`p` lexicographic compound group homomorphism on `specialOrthogonalGroup`. -/
noncomputable def lexCompoundHom (p : ℕ) {n : ℕ} :
    specialOrthogonalGroup (Fin n) R →* specialOrthogonalGroup (Fin (n.choose p)) R where
  toFun g := ⟨Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R), by
    have hA := g.2; rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hA ⊢
    refine ⟨?_, ?_⟩
    · rw [← Matrix.lexCompound_transpose, ← Matrix.lexCompound_mul, hA.1, Matrix.lexCompound_one]
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [Matrix.lexCompound_zero, det_one]
      · rw [Matrix.det_lexCompound hp, hA.2, one_pow]⟩
  map_one' := Subtype.ext (Matrix.lexCompound_one p n)
  map_mul' g h := Subtype.ext
    (Matrix.lexCompound_mul p (g : Matrix (Fin n) (Fin n) R) (h : Matrix (Fin n) (Fin n) R))

@[simp] theorem coe_lexCompoundHom (p : ℕ) {n : ℕ} (g : specialOrthogonalGroup (Fin n) R) :
    (lexCompoundHom p g : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R) =
      Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R) := rfl

end SpecialOrthogonalGroup

section Witnesses

/-- Concrete non-diagonal `4 × 4` integral witness `A` with `A.det = 6`, `(lexCompound 2 A).det =
216`, and `lexCompound 2 A * lexCompoundAdjugate 2 _ A = 6 • 1`. -/
theorem lexCompoundAdjugate_four_two_int_witness :
    let A : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of ![![2, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 3, 1], ![0, 0, 0, 1]]
    ¬ A.IsDiag ∧ A.det = 6 ∧ (lexCompound 2 A).det = 216 ∧
      lexCompound 2 A * lexCompoundAdjugate 2 (by decide) A = (6 : ℤ) • 1 ∧
      lexCompoundAdjugate 2 (by decide) A * lexCompound 2 A = (6 : ℤ) • 1 := by
  intro A
  have hnot_diag : ¬ A.IsDiag := fun hd ↦ by
    have h01 := hd (by decide : (0 : Fin 4) ≠ 1); simp [A] at h01
  have hup : A.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, Fin.lt_def] at hij ⊢
  have hdet : A.det = 6 := by rw [det_of_isUpperTriangular hup, Fin.prod_univ_four]; simp [A]
  have hdetC : (lexCompound 2 A).det = 216 := by
    rw [det_lexCompound (by decide : 1 ≤ 2) A, hdet]; norm_num
  exact ⟨hnot_diag, hdet, hdetC,
    by rw [lexCompound_mul_lexCompoundAdjugate, hdet],
    by rw [lexCompoundAdjugate_mul_lexCompound, hdet]⟩

/-- Nontrivial kernel witness on `GL (Fin 4) ℤ`: `-1 ≠ 1` lies in `(lexCompoundHom 2).ker`. -/
theorem GeneralLinearGroup.neg_one_mem_ker_lexCompoundHom_four_two_int :
    (-1 : GL (Fin 4) ℤ) ≠ 1 ∧
      (-1 : GL (Fin 4) ℤ) ∈ (GeneralLinearGroup.lexCompoundHom (R := ℤ) (n := 4) 2).ker := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h00 := congr($(congrArg Units.val h) 0 0); simp at h00
  · rw [GeneralLinearGroup.mem_ker_lexCompoundHom_iff (by decide) (by decide)]
    exact ⟨-1, by norm_num, by ext i j; simp⟩

/-- **Sharpness of `p + 1 ≤ n` in `GeneralLinearGroup.mem_ker_lexCompoundHom_iff`.** -/
theorem GeneralLinearGroup.exists_mem_ker_lexCompoundHom_two_not_scalar_int :
    ∃ g : GL (Fin 2) ℤ,
      g ∈ (GeneralLinearGroup.lexCompoundHom (R := ℤ) (n := 2) 2).ker ∧
        ¬ ∃ c : ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) = c • 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![0, 1]]
  let g : GL (Fin 2) ℤ :=
    { val := A, inv := B
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply] }
  refine ⟨g, ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [MonoidHom.mem_ker, Units.ext_iff, GeneralLinearGroup.coe_lexCompoundHom, Units.val_one]
    change lexCompound 2 A = 1
    have hdet : A.det = 1 := by rw [det_fin_two_of]; norm_num
    rw [lexCompound_self, hdet, one_smul]
  · have h01 := congr($hc 0 1); simp [g, A] at h01

end Witnesses

end Matrix
