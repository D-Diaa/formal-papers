module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Zero-Row-Sum Laplacian Cofactors, Pseudodeterminants, and Schur-Complement Reductions

This module develops reusable linear-algebraic infrastructure for principal cofactors of matrices
with zero row sums, their characteristic polynomial and pseudodeterminant formulas, diagonal
row-scaling laws, and Schur-complement adjugate-trace reductions:

1. **Principal cofactor vector and sum**: `PaperLib.Matrix.principalCofactorVec` collects the
   codimension-one principal minors $\det L_{\neq i, \neq i}$, and
   `PaperLib.Matrix.principalCofactorSum` sums them, identifying them with the diagonal and trace
   of `L.adjugate` and the codimension-one principal minor sum `Matrix.principalMinor`.
2. **Zero-row-sum adjugate factorization and symmetric uniformity**: when `L *ᵥ 1 = 0`, every
   row of `L.adjugate` equals `principalCofactorVec L`, placing `principalCofactorVec L` in the
   left kernel `principalCofactorVec L ᵥ* L = 0`; when `L` is also symmetric, all principal
   cofactors are equal.
3. **Characteristic polynomial, Jacobi derivative, pseudodeterminant, and diagonal scaling**:
   expression of `(1)`-coefficient of `L.charpoly` via `principalCofactorSum L`, dual-number
   and polynomial first-order determinant expansions, Fréchet derivative at `t = 0` of
   `t ↦ (L + t • 1).det`, identification of `principalCofactorSum L` with the product of
   nonzero eigenvalues when `L.charpoly` splits (and unconditionally over `ℝ` via `ℂ`), and
   diagonal row-scaling identities preserving symmetric cofactor vanishing.
4. **Schur complements, principal deletion, adjugate-trace reduction, and double-Schur swap**:
   Schur complement identity for principal cofactors of block matrices, exact scaling
   `principalCofactorSum M = S.det * principalCofactorSum Mhat` under `P *ᵥ 1 = 0` and
   `R' *ᵥ 1 = 0`, explicit kernel equivalence `PaperLib.Matrix.kerFromBlocksEquiv`, order-one
   characteristic coefficient and $X^2$-divisibility invariance, and commutativity of iterated
   block elimination.
5. **Concrete witnesses**: nonsymmetric `3 × 3` zero-row-sum matrix over `ℚ` with distinct
   principal cofactors and split characteristic polynomial, `Fin 2 ⊕ Fin 2` block Schur
   witnesses, and sharpness examples for `[Nonempty ι]` (`Empty`) and `IsSymm` (`Fin 2`).

## Main declarations

- `PaperLib.Matrix.principalCofactorVec`, `PaperLib.Matrix.principalCofactorVec_def`,
  `PaperLib.Matrix.principalCofactorVec_apply`,
  `PaperLib.Matrix.principalCofactorVec_eq_adjugate_diag`,
  `PaperLib.Matrix.principalCofactorVec_eq_principalMinor_erase`,
  `PaperLib.Matrix.principalCofactorVec_map`, `PaperLib.Matrix.principalCofactorVec_transpose`,
  `PaperLib.Matrix.principalCofactorVec_submatrix_equiv`.
- `PaperLib.Matrix.principalCofactorSum`, `PaperLib.Matrix.principalCofactorSum_def`,
  `PaperLib.Matrix.principalCofactorSum_eq_sum`,
  `PaperLib.Matrix.principalCofactorSum_eq_trace_adjugate`,
  `PaperLib.Matrix.principalCofactorSum_eq_sum_principalMinor_erase`,
  `PaperLib.Matrix.principalCofactorSum_map`, `PaperLib.Matrix.principalCofactorSum_transpose`,
  `PaperLib.Matrix.principalCofactorSum_submatrix_equiv`.
- `PaperLib.Matrix.det_eq_zero_of_mulVec_one_eq_zero`,
  `PaperLib.Matrix.adjugate_apply_eq_principalCofactorVec_of_mulVec_one_eq_zero`,
  `PaperLib.Matrix.adjugate_eq_of_mulVec_one_eq_zero`,
  `PaperLib.Matrix.vecMul_principalCofactorVec_eq_zero_of_mulVec_one_eq_zero`,
  `PaperLib.Matrix.principalCofactorVec_eq_of_isSymm`,
  `PaperLib.Matrix.card_mul_principalCofactorVec_eq_principalCofactorSum_of_isSymm`,
  `PaperLib.Matrix.principalCofactorVec_eq_inv_card_mul_principalCofactorSum`,
  `PaperLib.Matrix.principalCofactorVec_eq_zero_iff_principalCofactorSum_eq_zero_of_isSymm`.
- `PaperLib.Matrix.coeff_zero_charpoly_eq_zero_of_mulVec_one_eq_zero`,
  `PaperLib.Matrix.isRoot_charpoly_zero_of_mulVec_one_eq_zero`,
  `PaperLib.Matrix.X_dvd_charpoly_of_mulVec_one_eq_zero`,
  `PaperLib.Matrix.coeff_one_charpoly_eq`, `PaperLib.Matrix.det_dualNumber_add_eps`,
  `PaperLib.Matrix.coeff_one_det_map_add_X_smul`,
  `PaperLib.Matrix.coeff_one_det_map_add_X_smul_one`,
  `PaperLib.Matrix.hasDerivAt_det_add_smul_one`,
  `PaperLib.Matrix.prod_roots_erase_zero_charpoly_eq_principalCofactorSum`,
  `PaperLib.Matrix.complex_principalCofactorSum_eq_prod_roots_erase_zero`,
  `PaperLib.Matrix.principalCofactorVec_diagonal_mul`,
  `PaperLib.Matrix.principalCofactorVec_diagonal_inv_mul`,
  `PaperLib.Matrix.principalCofactorSum_diagonal_inv_mul`,
  `PaperLib.Matrix.mulVec_one_eq_zero_diagonal_inv_mul`,
  `PaperLib.Matrix.principalCofactorVec_eq_zero_iff_of_isSymm_diagonal_inv_mul`.
- `PaperLib.Matrix.principalCofactorVec_fromBlocks_inl`,
  `PaperLib.Matrix.principalCofactorVec_fromBlocks_inr_eq_zero`,
  `PaperLib.Matrix.mulVec_one_schurComplement_eq_zero`,
  `PaperLib.Matrix.kerFromBlocksEquiv`,
  `PaperLib.Matrix.principalCofactorSum_fromBlocks_eq_det_mul`,
  `PaperLib.Matrix.coeff_one_charpoly_fromBlocks_eq_zero_iff`,
  `PaperLib.Matrix.X_sq_dvd_charpoly_fromBlocks_iff`,
  `PaperLib.Matrix.isUnit_schurComplement₂₂_iff_schurComplement₁₁`,
  `PaperLib.Matrix.schurComplement_swap_eq`.
- `PaperLib.Matrix.det_empty_mulVec_one_eq_zero`,
  `PaperLib.Matrix.principalCofactorSum_fromBlocks_empty_ne`,
  `PaperLib.Matrix.nonsymm_fin2_principalCofactorVec_ne`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Polynomial

/-! ### 1. Principal cofactor vector and sum -/

section PrincipalCofactor

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The vector of codimension-one principal minors of `L : Matrix ι ι R`, whose `i`-th entry is
the determinant of the principal submatrix obtained by deleting row and column `i`. -/
@[expose]
def principalCofactorVec (L : Matrix ι ι R) : ι → R :=
  fun i ↦ (L.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val).det

/-- Definitional equation for `PaperLib.Matrix.principalCofactorVec`. -/
theorem principalCofactorVec_def (L : Matrix ι ι R) :
    principalCofactorVec L =
      fun i ↦ (L.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val).det :=
  rfl

/-- Entrywise determinant formula for `PaperLib.Matrix.principalCofactorVec`. -/
@[simp, grind =]
theorem principalCofactorVec_apply (L : Matrix ι ι R) (i : ι) :
    principalCofactorVec L i =
      (L.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val).det :=
  rfl

/-- Each entry of `principalCofactorVec L` agrees with the corresponding diagonal entry of
`L.adjugate`. -/
theorem principalCofactorVec_eq_adjugate_diag (L : Matrix ι ι R) (i : ι) :
    principalCofactorVec L i = L.adjugate i i :=
  (adjugate_apply_self_eq_det_submatrix_ne L i).symm

/-- Each entry `principalCofactorVec L i` equals `L.principalMinor (Finset.univ.erase i)`. -/
theorem principalCofactorVec_eq_principalMinor_erase (L : Matrix ι ι R) (i : ι) :
    principalCofactorVec L i = L.principalMinor (Finset.univ.erase i) := by
  let e : {x // x ≠ i} ≃ (Finset.univ.erase i) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [principalCofactorVec_apply, principalMinor_def, ← det_submatrix_equiv_self e
    (L.submatrix (Subtype.val : ↥(Finset.univ.erase i) → ι) Subtype.val)]
  rfl

/-- Entrywise application of a ring homomorphism commutes with
`PaperLib.Matrix.principalCofactorVec`. -/
@[simp]
theorem principalCofactorVec_map {S : Type*} [CommRing S] (f : R →+* S) (L : Matrix ι ι R) :
    principalCofactorVec (L.map f) = f ∘ principalCofactorVec L := by
  ext i
  rw [principalCofactorVec_apply, Function.comp_apply, principalCofactorVec_apply,
    submatrix_map, ← RingHom.mapMatrix_apply, RingHom.map_det]

/-- Pointwise formula for `PaperLib.Matrix.principalCofactorVec` under entrywise ring
homomorphisms. -/
theorem principalCofactorVec_map_apply {S : Type*} [CommRing S] (f : R →+* S)
    (L : Matrix ι ι R) (i : ι) :
    principalCofactorVec (L.map f) i = f (principalCofactorVec L i) :=
  congrFun (principalCofactorVec_map f L) i

/-- Transposition leaves `PaperLib.Matrix.principalCofactorVec` unchanged. -/
@[simp]
theorem principalCofactorVec_transpose (L : Matrix ι ι R) :
    principalCofactorVec Lᵀ = principalCofactorVec L := by
  ext i
  rw [principalCofactorVec_apply, principalCofactorVec_apply, ← transpose_submatrix, det_transpose]

/-- Pointwise invariance of `PaperLib.Matrix.principalCofactorVec` under transposition. -/
theorem principalCofactorVec_transpose_apply (L : Matrix ι ι R) (i : ι) :
    principalCofactorVec Lᵀ i = principalCofactorVec L i :=
  congrFun (principalCofactorVec_transpose L) i

/-- Simultaneous reindexing by an equivalence commutes with
`PaperLib.Matrix.principalCofactorVec`. -/
@[simp]
theorem principalCofactorVec_submatrix_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (L : Matrix ι ι R) :
    principalCofactorVec (L.submatrix e e) = principalCofactorVec L ∘ e := by
  ext i
  let eSub : {x // x ≠ i} ≃ {y // y ≠ e i} :=
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 ((e.eq_symm_apply.mp h.symm).symm)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [principalCofactorVec_apply, Function.comp_apply, principalCofactorVec_apply,
    ← det_submatrix_equiv_self eSub (L.submatrix Subtype.val Subtype.val)]
  rfl

/-- Pointwise reindexing identity for `PaperLib.Matrix.principalCofactorVec`. -/
theorem principalCofactorVec_submatrix_equiv_apply {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (L : Matrix ι ι R) (i : ι') :
    principalCofactorVec (L.submatrix e e) i = principalCofactorVec L (e i) :=
  congrFun (principalCofactorVec_submatrix_equiv e L) i

/-- On an empty index type, `PaperLib.Matrix.principalCofactorVec` is identically zero. -/
theorem principalCofactorVec_isEmpty [IsEmpty ι] (L : Matrix ι ι R) :
    principalCofactorVec L = 0 :=
  Subsingleton.elim _ _

/-- On a singleton index type, every entry of `PaperLib.Matrix.principalCofactorVec` equals
`1`. -/
theorem principalCofactorVec_unique [Unique ι] (L : Matrix ι ι R) (i : ι) :
    principalCofactorVec L i = 1 := by
  rw [principalCofactorVec_apply]
  have : IsEmpty {x // x ≠ i} := ⟨fun x ↦ x.2 (Subsingleton.elim x.1 i)⟩
  exact det_isEmpty

/-- The sum of all codimension-one principal minors of `L : Matrix ι ι R`. -/
@[expose]
def principalCofactorSum (L : Matrix ι ι R) : R :=
  ∑ i : ι, principalCofactorVec L i

/-- Definitional equation for `PaperLib.Matrix.principalCofactorSum`. -/
theorem principalCofactorSum_def (L : Matrix ι ι R) :
    principalCofactorSum L = ∑ i : ι, principalCofactorVec L i :=
  rfl

/-- Sum formula for `PaperLib.Matrix.principalCofactorSum`. -/
@[simp, grind =]
theorem principalCofactorSum_eq_sum (L : Matrix ι ι R) :
    principalCofactorSum L = ∑ i : ι, principalCofactorVec L i :=
  rfl

/-- `principalCofactorSum L` equals the trace of `L.adjugate`. -/
theorem principalCofactorSum_eq_trace_adjugate (L : Matrix ι ι R) :
    principalCofactorSum L = L.adjugate.trace := by
  rw [principalCofactorSum_eq_sum, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ principalCofactorVec_eq_adjugate_diag L i

/-- `principalCofactorSum L` equals `∑ i, L.principalMinor (Finset.univ.erase i)`. -/
theorem principalCofactorSum_eq_sum_principalMinor_erase (L : Matrix ι ι R) :
    principalCofactorSum L = ∑ i : ι, L.principalMinor (Finset.univ.erase i) := by
  rw [principalCofactorSum_eq_trace_adjugate, trace_adjugate_eq_sum_principalMinor_erase]

/-- Entrywise application of a ring homomorphism commutes with
`PaperLib.Matrix.principalCofactorSum`. -/
theorem principalCofactorSum_map {S : Type*} [CommRing S] (f : R →+* S) (L : Matrix ι ι R) :
    principalCofactorSum (L.map f) = f (principalCofactorSum L) := by
  rw [principalCofactorSum_eq_sum, principalCofactorSum_eq_sum, principalCofactorVec_map, map_sum]
  rfl

/-- Transposition preserves `PaperLib.Matrix.principalCofactorSum`. -/
theorem principalCofactorSum_transpose (L : Matrix ι ι R) :
    principalCofactorSum Lᵀ = principalCofactorSum L := by
  rw [principalCofactorSum_eq_sum, principalCofactorSum_eq_sum, principalCofactorVec_transpose]

/-- Simultaneous reindexing by an equivalence preserves
`PaperLib.Matrix.principalCofactorSum`. -/
theorem principalCofactorSum_submatrix_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (L : Matrix ι ι R) :
    principalCofactorSum (L.submatrix e e) = principalCofactorSum L := by
  rw [principalCofactorSum_eq_sum, principalCofactorSum_eq_sum,
    principalCofactorVec_submatrix_equiv]
  exact e.sum_comp (principalCofactorVec L)

/-- On an empty index type, `PaperLib.Matrix.principalCofactorSum` is `0`. -/
theorem principalCofactorSum_isEmpty [IsEmpty ι] (L : Matrix ι ι R) :
    principalCofactorSum L = 0 := by
  rw [principalCofactorSum_eq_sum, Fintype.sum_empty]

/-- On a singleton index type, `PaperLib.Matrix.principalCofactorSum` is `1`. -/
theorem principalCofactorSum_unique [Unique ι] (L : Matrix ι ι R) :
    principalCofactorSum L = 1 := by
  rw [principalCofactorSum_eq_sum, Fintype.sum_unique, principalCofactorVec_unique]

end PrincipalCofactor

/-! ### 2. Zero-row-sum adjugate factorization and symmetric uniformity -/

section ZeroRowSumAdjugate

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A square matrix over a nonempty index type with zero row sums has determinant zero. -/
theorem det_eq_zero_of_mulVec_one_eq_zero [Nonempty ι] {L : Matrix ι ι R} (h1 : L *ᵥ 1 = 0) :
    L.det = 0 := by
  have hmul : (L.adjugate * L) *ᵥ 1 = 0 := by
    rw [← mulVec_mulVec, h1, mulVec_zero]
  rw [adjugate_mul, smul_mulVec, one_mulVec] at hmul
  simpa using congrFun hmul (Classical.arbitrary ι)

private lemma det_updateCol_finset_sum {κ : Type*} (A : Matrix ι ι R) (j : ι)
    (s : Finset κ) (f : κ → ι → R) :
    (A.updateCol j (∑ k ∈ s, f k)).det = ∑ k ∈ s, (A.updateCol j (f k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_eq_zero_of_column_eq_zero j]
  | insert a s ha ih => simp [Finset.sum_insert ha, det_updateCol_add, ih]

private lemma det_updateCol_eq_of_mulVec_one_eq_zero {L : Matrix ι ι R} (h1 : L *ᵥ 1 = 0)
    {i j : ι} (hij : i ≠ j) :
    (L.updateCol i (Pi.single j 1)).det =
      ((L.updateCol i (Pi.single j 1)).updateCol j (-L.col i)).det := by
  let M := L.updateCol i (Pi.single j 1)
  have hcol_sum : (-L.col i : ι → R) =
      M.col j + ∑ c ∈ Finset.univ.erase j, (if c = i then (0 : R) else 1) • M.col c := by
    ext r
    have hr : ∑ c : ι, L r c = 0 := by
      simpa [mulVec, dotProduct] using congrFun h1 r
    have hsplit : ∑ c ∈ Finset.univ.erase j, (if c = i then (0 : R) else 1) * M r c =
        ∑ c ∈ Finset.univ.erase j, (if c = i then (0 : R) else L r c) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hci : c = i
      · simp [hci]
      · simp [hci, M]
    have hj_ne : j ≠ i := hij.symm
    have hsum_all : ∑ c : ι, (if c = i then (0 : R) else L r c) =
        L r j + ∑ c ∈ Finset.univ.erase j, (if c = i then (0 : R) else L r c) := by
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ if c = i then (0 : R) else L r c)
        (Finset.mem_univ j), ite_eq_right hj_ne]
    have hsum_erase : ∑ c : ι, (if c = i then (0 : R) else L r c) = -L r i := by
      have hite : ∀ c : ι, (if c = i then (0 : R) else L r c) =
          L r c - if c = i then L r c else 0 := fun c ↦ by
        split_ifs <;> simp
      simp [hite, hr]
    simp only [col_apply, Pi.neg_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hMj : M r j = L r j := by simp [M, hj_ne]
    rw [hMj, hsplit, ← hsum_all, hsum_erase]
  rw [hcol_sum, det_updateCol_add, det_updateCol_finset_sum]
  have hzero : ∑ c ∈ Finset.univ.erase j,
      (M.updateCol j ((if c = i then (0 : R) else 1) • M.col c)).det = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
    rw [det_updateCol_smul]
    have hdet0 : (M.updateCol j (M.col c)).det = 0 := by
      rw [← det_transpose]
      exact det_zero_of_row_eq hcj.symm (funext fun r ↦ by simp [hcj])
    rw [hdet0, mul_zero]
  rw [hzero, add_zero]
  congr 1
  ext r k
  by_cases hkj : k = j
  · subst k; simp [M, col_apply]
  · simp [updateCol_apply, hkj]

/-- If `L *ᵥ 1 = 0`, every `(i, j)` entry of `L.adjugate` equals `principalCofactorVec L j`.
Valid for all finite index types `ι`, including `Empty`. -/
theorem adjugate_apply_eq_principalCofactorVec_of_mulVec_one_eq_zero {L : Matrix ι ι R}
    (h1 : L *ᵥ 1 = 0) (i j : ι) :
    L.adjugate i j = principalCofactorVec L j := by
  by_cases hij : i = j
  · subst hij
    exact (principalCofactorVec_eq_adjugate_diag L i).symm
  · have hadj : L.adjugate i j = (L.updateCol i (Pi.single j 1)).det := by
      have hc := congrFun (cramer_eq_adjugate_mulVec L (Pi.single j (1 : R))) i
      rw [cramer_apply] at hc
      simpa [mulVec_single] using hc.symm
    have hswap_eq : ((L.updateCol i (Pi.single j 1)).updateCol j (-L.col i)).submatrix id
        (Equiv.swap i j) = (L.updateCol j (Pi.single j 1)).updateCol i (-L.col i) := by
      ext r k
      rcases eq_or_ne k i with hki | hki
      · simp [hki]
      · rcases eq_or_ne k j with hkj | hkj
        · simp [hkj, hij, Ne.symm hij]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
    have hdet_swap :
        (((L.updateCol i (Pi.single j 1)).updateCol j (-L.col i)).submatrix id
          (Equiv.swap i j)).det =
          -(((L.updateCol i (Pi.single j 1)).updateCol j (-L.col i)).det) := by
      rw [← det_transpose, transpose_submatrix, det_permute, det_transpose,
        Equiv.Perm.sign_swap hij]
      simp
    have hdet_neg :
        ((L.updateCol j (Pi.single j 1)).updateCol i (-L.col i)).det =
          -(L.updateCol j (Pi.single j 1)).det := by
      have hcol : (-L.col i : ι → R) = (-1 : R) • (L.updateCol j (Pi.single j 1)).col i := by
        ext r
        simp [col_apply, hij]
      have hsame : (L.updateCol j (Pi.single j 1)).updateCol i
          ((L.updateCol j (Pi.single j 1)).col i) = L.updateCol j (Pi.single j 1) := by
        ext r k
        by_cases hki : k = i <;> simp [updateCol_apply, hki]
      rw [hcol, det_updateCol_smul, hsame, neg_one_mul]
    have hjj : (L.updateCol j (Pi.single j 1)).det = L.adjugate j j := by
      have hc := congrFun (cramer_eq_adjugate_mulVec L (Pi.single j (1 : R))) j
      rw [cramer_apply] at hc
      simpa [mulVec_single] using hc
    rw [hadj, det_updateCol_eq_of_mulVec_one_eq_zero h1 hij]
    have hneg_eq :
        -((L.updateCol i (Pi.single j 1)).updateCol j (-L.col i)).det =
          -(L.updateCol j (Pi.single j 1)).det := by
      rw [← hdet_swap, hswap_eq, hdet_neg]
    rw [neg_inj.mp hneg_eq, hjj, principalCofactorVec_eq_adjugate_diag]

/-- Matrix form of the zero-row-sum adjugate factorization: every row of `L.adjugate` equals
`principalCofactorVec L`. -/
theorem adjugate_eq_of_mulVec_one_eq_zero {L : Matrix ι ι R} (h1 : L *ᵥ 1 = 0) :
    L.adjugate = Matrix.of fun _ j ↦ principalCofactorVec L j := by
  ext i j
  exact adjugate_apply_eq_principalCofactorVec_of_mulVec_one_eq_zero h1 i j

/-- If `L *ᵥ 1 = 0`, then `principalCofactorVec L` lies in the left kernel of `L`. -/
theorem vecMul_principalCofactorVec_eq_zero_of_mulVec_one_eq_zero {L : Matrix ι ι R}
    (h1 : L *ᵥ 1 = 0) :
    principalCofactorVec L ᵥ* L = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
      let i₀ : ι := Classical.arbitrary ι
      have hdet : L.det = 0 := det_eq_zero_of_mulVec_one_eq_zero h1
      ext j
      calc (principalCofactorVec L ᵥ* L) j
          = ∑ k : ι, L.adjugate i₀ k * L k j := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [adjugate_apply_eq_principalCofactorVec_of_mulVec_one_eq_zero h1 i₀ k]
        _ = (L.adjugate * L) i₀ j := rfl
        _ = (L.det • (1 : Matrix ι ι R)) i₀ j := by rw [adjugate_mul]
        _ = 0 := by simp [hdet]

/-- If `L` is symmetric with zero row sums, all entries of `principalCofactorVec L` coincide. -/
theorem principalCofactorVec_eq_of_isSymm {L : Matrix ι ι R} (hSymm : L.IsSymm)
    (h1 : L *ᵥ 1 = 0) (i j : ι) :
    principalCofactorVec L i = principalCofactorVec L j := by
  calc principalCofactorVec L i
      = L.adjugate j i :=
          (adjugate_apply_eq_principalCofactorVec_of_mulVec_one_eq_zero h1 j i).symm
    _ = L.adjugateᵀ i j := rfl
    _ = Lᵀ.adjugate i j := by rw [adjugate_transpose]
    _ = L.adjugate i j := by rw [hSymm.eq]
    _ = principalCofactorVec L j :=
          adjugate_apply_eq_principalCofactorVec_of_mulVec_one_eq_zero h1 i j

/-- For a symmetric zero-row-sum matrix over any commutative ring, `|ι|` times each principal
cofactor equals `principalCofactorSum L`. -/
theorem card_mul_principalCofactorVec_eq_principalCofactorSum_of_isSymm {L : Matrix ι ι R}
    (hSymm : L.IsSymm) (h1 : L *ᵥ 1 = 0) (i : ι) :
    (Fintype.card ι : R) * principalCofactorVec L i = principalCofactorSum L := by
  rw [principalCofactorSum_eq_sum]
  calc (Fintype.card ι : R) * principalCofactorVec L i
      = ∑ _ : ι, principalCofactorVec L i := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ j : ι, principalCofactorVec L j :=
          Finset.sum_congr rfl fun j _ ↦ principalCofactorVec_eq_of_isSymm hSymm h1 i j

/-- Over a characteristic-zero field and nonempty `ι`, each principal cofactor of a symmetric
zero-row-sum matrix equals `(|ι| : K)⁻¹ * principalCofactorSum L`. -/
theorem principalCofactorVec_eq_inv_card_mul_principalCofactorSum {K : Type*} [Field K]
    [CharZero K] [Nonempty ι] {L : Matrix ι ι K} (hSymm : L.IsSymm) (h1 : L *ᵥ 1 = 0) (i : ι) :
    principalCofactorVec L i = (Fintype.card ι : K)⁻¹ * principalCofactorSum L := by
  have hcard : (Fintype.card ι : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← card_mul_principalCofactorVec_eq_principalCofactorSum_of_isSymm hSymm h1 i,
    inv_mul_cancel_left₀ hcard]

/-- Over a characteristic-zero field and nonempty `ι`, vanishing of a single principal cofactor of
a symmetric zero-row-sum matrix is equivalent to vanishing of `principalCofactorSum L`. -/
theorem principalCofactorVec_eq_zero_iff_principalCofactorSum_eq_zero_of_isSymm {K : Type*}
    [Field K] [CharZero K] [Nonempty ι] {L : Matrix ι ι K} (hSymm : L.IsSymm) (h1 : L *ᵥ 1 = 0)
    (i : ι) :
    principalCofactorVec L i = 0 ↔ principalCofactorSum L = 0 := by
  have hcard : (Fintype.card ι : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← card_mul_principalCofactorVec_eq_principalCofactorSum_of_isSymm hSymm h1 i, mul_eq_zero,
    or_iff_right_of_imp (fun h ↦ False.elim (hcard h))]

end ZeroRowSumAdjugate

/-! ### 3. Characteristic polynomial, Jacobi derivative, pseudodeterminant & diagonal scaling -/

section CharpolyAndScaling

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- When `ι` is nonempty and `L *ᵥ 1 = 0`, the constant coefficient of `L.charpoly` is `0`. -/
theorem coeff_zero_charpoly_eq_zero_of_mulVec_one_eq_zero [Nonempty ι] {L : Matrix ι ι R}
    (h1 : L *ᵥ 1 = 0) :
    L.charpoly.coeff 0 = 0 := by
  have hdet := det_eq_zero_of_mulVec_one_eq_zero h1
  rw [det_eq_sign_charpoly_coeff] at hdet
  exact (isUnit_neg_one.pow _).mul_right_eq_zero.mp hdet

/-- When `ι` is nonempty and `L *ᵥ 1 = 0`, `0` is a root of `L.charpoly`. -/
theorem isRoot_charpoly_zero_of_mulVec_one_eq_zero [Nonempty ι] {L : Matrix ι ι R}
    (h1 : L *ᵥ 1 = 0) :
    L.charpoly.IsRoot 0 := by
  rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
  exact coeff_zero_charpoly_eq_zero_of_mulVec_one_eq_zero h1

/-- When `ι` is nonempty and `L *ᵥ 1 = 0`, `X` divides `L.charpoly`. -/
theorem X_dvd_charpoly_of_mulVec_one_eq_zero [Nonempty ι] {L : Matrix ι ι R} (h1 : L *ᵥ 1 = 0) :
    Polynomial.X ∣ L.charpoly :=
  Polynomial.X_dvd_iff.mpr (coeff_zero_charpoly_eq_zero_of_mulVec_one_eq_zero h1)

private lemma powersetCard_pred_eq_image_erase [Nonempty ι] :
    (Finset.univ : Finset ι).powersetCard (Fintype.card ι - 1) =
      Finset.univ.image (fun i : ι ↦ Finset.univ.erase i) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  ext s
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
    Finset.mem_univ]
  constructor
  · intro hs
    have hc : sᶜ.card = 1 := by rw [Finset.card_compl, hs]; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    exact ⟨i, by rw [← compl_compl s, hi, Finset.compl_singleton]⟩
  · rintro ⟨i, rfl⟩
    simp

/-- For any square matrix over a nonempty finite index type `ι`, the linear coefficient of
`L.charpoly` equals `(-1) ^ (Fintype.card ι - 1) * principalCofactorSum L`. -/
theorem coeff_one_charpoly_eq [Nonempty ι] (L : Matrix ι ι R) :
    L.charpoly.coeff 1 = (-1) ^ (Fintype.card ι - 1) * principalCofactorSum L := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hsub : Fintype.card ι - (Fintype.card ι - 1) = 1 := by omega
  have hchar := charpoly_coeff_eq_sum_minors L (Fintype.card ι - 1) (Nat.sub_le _ _)
  rw [hsub] at hchar
  rw [hchar, principalCofactorSum_eq_sum_principalMinor_erase, powersetCard_pred_eq_image_erase,
    Finset.sum_image]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [principalMinor_def]
  · intro i _ j _ hij
    dsimp only at hij
    by_contra hne
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    rw [← hij] at hi
    exact (Finset.mem_erase.mp hi).1 rfl

/-- First-order determinant expansion over `DualNumber R`:
`det (L + ε • H) = TrivSqZeroExt.inl L.det + TrivSqZeroExt.inr (L.adjugate * H).trace`. -/
theorem det_dualNumber_add_eps (L H : Matrix ι ι R) :
    (L.map (algebraMap R (DualNumber R)) +
        (DualNumber.eps : DualNumber R) • H.map (algebraMap R (DualNumber R))).det =
      TrivSqZeroExt.inl L.det + TrivSqZeroExt.inr (L.adjugate * H).trace := by
  classical
  let A : Matrix ι ι (DualNumber R) := L.map (algebraMap R (DualNumber R))
  let B : Matrix ι ι (DualNumber R) := H.map (algebraMap R (DualNumber R))
  let D := (detRowAlternating : (ι → DualNumber R) [⋀^ι]→ₗ[DualNumber R] DualNumber R)
  change D (fun i ↦ A i + (DualNumber.eps : DualNumber R) • B i) = _
  rw [show (fun i ↦ A i + (DualNumber.eps : DualNumber R) • B i) =
      (fun i ↦ A i) + fun i ↦ (DualNumber.eps : DualNumber R) • B i from rfl, D.map_add_univ]
  have hterm : ∀ s : Finset ι,
      D (s.piecewise A (fun i ↦ (DualNumber.eps : DualNumber R) • B i)) =
        (DualNumber.eps : DualNumber R) ^ (Finset.univ \ s).card * D (s.piecewise A B) := by
    intro s
    have hsmul : s.piecewise A (fun i ↦ (DualNumber.eps : DualNumber R) • B i) =
        fun i ↦ (if i ∈ s then (1 : DualNumber R) else DualNumber.eps) • s.piecewise A B i := by
      refine funext fun i ↦ funext fun j ↦ ?_
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [hsmul, D.map_smul_univ, smul_eq_mul]
    congr 1
    have hprod_split := (Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ s)
      (fun x ↦ if x ∈ s then (1 : DualNumber R) else (DualNumber.eps : DualNumber R))).symm
    rw [hprod_split]
    have h1 : ∏ x ∈ Finset.univ.filter (· ∈ s),
        (if x ∈ s then (1 : DualNumber R) else DualNumber.eps) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    have h2 : ∏ x ∈ Finset.univ.filter (fun x ↦ ¬x ∈ s),
        (if x ∈ s then (1 : DualNumber R) else DualNumber.eps) =
        (DualNumber.eps : DualNumber R) ^ (Finset.univ \ s).card := by
      rw [show Finset.univ.filter (fun x ↦ ¬x ∈ s) = Finset.univ \ s by ext x; simp,
        ← Finset.prod_const]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      simp [(Finset.mem_sdiff.mp hx).2]
    rw [h1, one_mul, h2]
  simp_rw [hterm]
  have hrest : ∀ s : Finset ι, s ≠ Finset.univ → (∀ i : ι, s ≠ Finset.univ.erase i) →
      (DualNumber.eps : DualNumber R) ^ (Finset.univ \ s).card * D (s.piecewise A B) = 0 := by
    intro s hs_univ hs_erase
    have hcard_ge : 2 ≤ (Finset.univ \ s).card := by
      by_contra hlt
      have hle : (Finset.univ \ s).card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · have hs_sub : Finset.univ ⊆ s := Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.card_eq_zero.mp h0)
        exact hs_univ (Finset.eq_univ_iff_forall.mpr fun x ↦ hs_sub (Finset.mem_univ x))
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
        apply hs_erase i
        ext x
        have hmem : x ∈ Finset.univ \ s ↔ x = i := by rw [hi, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
        simpa [Finset.mem_erase] using not_iff_not.mpr hmem
    rw [show (Finset.univ \ s).card = 2 + ((Finset.univ \ s).card - 2) by omega, pow_add,
      DualNumber.eps_pow_two, zero_mul, zero_mul]
  have hsplit : ∑ s : Finset ι, (DualNumber.eps : DualNumber R) ^ (Finset.univ \ s).card *
        D (s.piecewise A B) =
      (DualNumber.eps : DualNumber R) ^ ((Finset.univ : Finset ι) \ Finset.univ).card *
          D ((Finset.univ : Finset ι).piecewise A B) +
        ∑ i : ι, (DualNumber.eps : DualNumber R) ^ (Finset.univ \ (Finset.univ.erase i)).card *
          D ((Finset.univ.erase i).piecewise A B) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Finset.univ : Finset ι))]
    congr 1
    have hmap_erase : ∑ i : ι, (DualNumber.eps : DualNumber R) ^
          (Finset.univ \ (Finset.univ.erase i)).card *
          D ((Finset.univ.erase i).piecewise A B) =
        ∑ s ∈ Finset.univ.image (fun i : ι ↦ Finset.univ.erase i),
          (DualNumber.eps : DualNumber R) ^ (Finset.univ \ s).card * D (s.piecewise A B) := by
      rw [Finset.sum_image]
      intro i _ j _ hij
      dsimp only at hij
      by_contra hne
      have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
      rw [← hij] at hi
      exact (Finset.mem_erase.mp hi).1 rfl
    rw [hmap_erase]
    symm
    refine Finset.sum_subset (fun s hs ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      intro hu
      have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
      exact (Finset.mem_erase.mp (hu ▸ hi)).1 rfl
    · intro s hs hnot
      refine hrest s (Finset.mem_erase.mp hs).1 fun i hi ↦ hnot ?_
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
  rw [hsplit]
  have hmain : (DualNumber.eps : DualNumber R) ^ ((Finset.univ : Finset ι) \ Finset.univ).card *
      D ((Finset.univ : Finset ι).piecewise A B) = TrivSqZeroExt.inl L.det := by
    have hpw : (Finset.univ : Finset ι).piecewise A B = A := by
      refine funext fun i ↦ funext fun j ↦ ?_
      simp [Finset.piecewise]
    rw [Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul, hpw]
    change (L.map (algebraMap R (DualNumber R))).det = TrivSqZeroExt.inl L.det
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hlin : ∑ i : ι, (DualNumber.eps : DualNumber R) ^
        (Finset.univ \ (Finset.univ.erase i)).card *
        D ((Finset.univ.erase i).piecewise A B) =
      TrivSqZeroExt.inr (L.adjugate * H).trace := by
    have hsum_rows : ∀ i : ι, (DualNumber.eps : DualNumber R) ^
          (Finset.univ \ (Finset.univ.erase i)).card *
          D ((Finset.univ.erase i).piecewise A B) =
        TrivSqZeroExt.inr (L.updateRow i (H i)).det := by
      intro i
      have hcard1 : (Finset.univ \ (Finset.univ.erase i)).card = 1 := by
        have hs : Finset.univ \ (Finset.univ.erase i) = {i} := by
          ext x
          simp [Finset.mem_sdiff, Finset.mem_erase]
        rw [hs, Finset.card_singleton]
      have hpw : (Finset.univ.erase i).piecewise A B =
          (L.updateRow i (H i)).map (algebraMap R (DualNumber R)) := by
        refine funext fun r ↦ funext fun c ↦ ?_
        by_cases hr : r = i
        · subst hr; simp [Finset.piecewise, B, updateRow_apply]
        · simp [Finset.piecewise, hr, A, updateRow_apply]
      rw [hcard1, pow_one, hpw]
      change DualNumber.eps * ((L.updateRow i (H i)).map (algebraMap R (DualNumber R))).det = _
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    simp_rw [hsum_rows]
    rw [← sum_det_updateRow_eq_trace_adjugate_mul L H]
    ext
    · simp [TrivSqZeroExt.fst_sum]
    · simp [TrivSqZeroExt.snd_sum]
  rw [hmain, hlin]

private lemma snd_aeval_eps_eq_coeff_one (p : R[X]) :
    (Polynomial.aeval (DualNumber.eps : DualNumber R) p).snd = p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
      rcases n with _ | _ | k
      · simp [TrivSqZeroExt.algebraMap_eq_inl]
      · simp [Polynomial.aeval_monomial, TrivSqZeroExt.algebraMap_eq_inl]
      · have hpow : (DualNumber.eps : DualNumber R) ^ (k + 2) = 0 := by
          rw [add_comm k 2, pow_add, DualNumber.eps_pow_two, zero_mul]
        simp [Polynomial.aeval_monomial, hpow, Polynomial.coeff_monomial]

/-- Over any commutative ring `R`, the linear coefficient of `det (L + X • H)` equals
`(L.adjugate * H).trace`. -/
theorem coeff_one_det_map_add_X_smul (L H : Matrix ι ι R) :
    (L.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C).det.coeff 1 =
      (L.adjugate * H).trace := by
  let φ : R[X] →+* DualNumber R := (Polynomial.aeval (DualNumber.eps : DualNumber R)).toRingHom
  have hmap :
      (L.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C).map φ =
        L.map (algebraMap R (DualNumber R)) +
          (DualNumber.eps : DualNumber R) • H.map (algebraMap R (DualNumber R)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul]
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
      Polynomial.aeval_X]
  rw [← snd_aeval_eps_eq_coeff_one]
  change (φ (L.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C).det).snd = _
  rw [RingHom.map_det φ, RingHom.mapMatrix_apply, hmap, det_dualNumber_add_eps]
  simp

/-- Over any commutative ring `R`, the linear coefficient of `det (L + X • 1)` equals
`principalCofactorSum L`. -/
theorem coeff_one_det_map_add_X_smul_one (L : Matrix ι ι R) :
    (L.map Polynomial.C + (Polynomial.X : R[X]) • (1 : Matrix ι ι R[X])).det.coeff 1 =
      principalCofactorSum L := by
  have h1 : (1 : Matrix ι ι R[X]) = (1 : Matrix ι ι R).map Polynomial.C :=
    Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1, coeff_one_det_map_add_X_smul, Matrix.mul_one,
    principalCofactorSum_eq_trace_adjugate]

section NormedDeriv

open scoped Matrix.Norms.Operator

/-- Over any nontrivially normed field `𝕜`, the map `t ↦ (L + t • 1).det` has derivative
`principalCofactorSum L` at `t = 0`. -/
theorem hasDerivAt_det_add_smul_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] (L : Matrix ι ι 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ (L + t • (1 : Matrix ι ι 𝕜)).det) (principalCofactorSum L) 0 := by
  have hcomp := (differentiable_det L).hasFDerivAt.comp_hasDerivAt_of_eq (0 : 𝕜)
    (((hasDerivAt_id (0 : 𝕜)).smul_const (1 : Matrix ι ι 𝕜)).const_add L) (by simp)
  refine hcomp.congr_deriv ?_
  rw [one_smul]
  exact (fderiv_det_apply_adjugate L 1).trans
    (by rw [Matrix.mul_one, principalCofactorSum_eq_trace_adjugate])

end NormedDeriv

/-- Over a field `K` and nonempty `ι`, if `L *ᵥ 1 = 0` and `L.charpoly` splits, then
`principalCofactorSum L` equals the product of all eigenvalues of `L` with one zero eigenvalue
erased (the pseudodeterminant). -/
theorem prod_roots_erase_zero_charpoly_eq_principalCofactorSum {K : Type*} [Field K]
    [DecidableEq K] [Nonempty ι] {L : Matrix ι ι K} (h1 : L *ᵥ 1 = 0)
    (hSplits : L.charpoly.Splits) :
    (L.charpoly.roots.erase 0).prod = principalCofactorSum L := by
  let p := L.charpoly
  have hp_monic : p.Monic := L.charpoly_monic
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have h0 : (0 : K) ∈ p.roots :=
    (Polynomial.mem_roots hp_ne).mpr (isRoot_charpoly_zero_of_mulVec_one_eq_zero h1)
  have hsplit : p = (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    hSplits.eq_prod_roots_of_monic hp_monic
  have hroots : p.roots = 0 ::ₘ (p.roots.erase 0) := (Multiset.cons_erase h0).symm
  let q : K[X] := ((p.roots.erase 0).map fun a ↦ Polynomial.X - Polynomial.C a).prod
  have hp_eq : p = Polynomial.X * q := by
    conv_lhs => rw [hsplit, hroots, Multiset.map_cons, Multiset.prod_cons]
    simp [q]
  have hcoeff1 : p.coeff 1 = (-1) ^ (p.roots.erase 0).card * (p.roots.erase 0).prod := by
    conv_lhs => rw [hp_eq, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub]
    have hmap : (p.roots.erase 0).map (fun x : K ↦ -x) =
        (p.roots.erase 0).map (fun x : K ↦ (-1 : K) * x) := by
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      ring
    rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      Multiset.map_id']
  have hcard : (p.roots.erase 0).card = Fintype.card ι - 1 := by
    rw [Multiset.card_erase_of_mem h0, ← hSplits.natDegree_eq_card_roots]
    simp
  rw [hcard] at hcoeff1
  have hchar : p.coeff 1 = (-1) ^ (Fintype.card ι - 1) * principalCofactorSum L :=
    coeff_one_charpoly_eq L
  have hsign : ((-1 : K) ^ (Fintype.card ι - 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_left_cancel₀ hsign (hcoeff1.symm.trans hchar)

/-- Specialization over `ℝ`: for any real matrix `L` with `L *ᵥ 1 = 0` on nonempty `ι`,
`((principalCofactorSum L : ℝ) : ℂ)` equals the product of the nonzero complex eigenvalues
of `L`. -/
theorem complex_principalCofactorSum_eq_prod_roots_erase_zero [Nonempty ι]
    {L : Matrix ι ι ℝ} (h1 : L *ᵥ 1 = 0) :
    ((principalCofactorSum L : ℝ) : ℂ) =
      ((L.map (algebraMap ℝ ℂ)).charpoly.roots.erase 0).prod := by
  classical
  let LC := L.map (algebraMap ℝ ℂ)
  have h1C : LC *ᵥ 1 = 0 := by
    ext i
    have hi := congrArg (algebraMap ℝ ℂ) (congrFun h1 i)
    simpa [LC, mulVec, dotProduct, map_sum] using hi
  have hsplits : LC.charpoly.Splits := IsAlgClosed.splits LC.charpoly
  have hsum : principalCofactorSum LC = ((principalCofactorSum L : ℝ) : ℂ) := by
    simpa [LC] using principalCofactorSum_map (algebraMap ℝ ℂ) L
  rw [← hsum]
  exact (prod_roots_erase_zero_charpoly_eq_principalCofactorSum h1C hsplits).symm

/-- Scaling rows on the left by `diagonal c` multiplies `principalCofactorVec L i` by
`∏ x ≠ i, c x`. -/
theorem principalCofactorVec_diagonal_mul (c : ι → R) (L : Matrix ι ι R) (i : ι) :
    principalCofactorVec (diagonal c * L) i =
      (∏ x : {x // x ≠ i}, c x.1) * principalCofactorVec L i := by
  rw [principalCofactorVec_apply, principalCofactorVec_apply]
  have hsub : (diagonal c * L).submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val =
      Matrix.of fun x y : {x // x ≠ i} ↦
        c x.1 * (L.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val) x y := by
    ext x y
    simp [diagonal_mul]
  rw [hsub, det_mul_column]

/-- Over a field `K`, left-multiplying `L` by `(diagonal d)⁻¹` with `∀ i, d i ≠ 0` scales
`principalCofactorVec L i` to `(∏ j, d j)⁻¹ * (d i * principalCofactorVec L i)`. -/
theorem principalCofactorVec_diagonal_inv_mul {K : Type*} [Field K] {d : ι → K}
    (hd : ∀ i, d i ≠ 0) (L : Matrix ι ι K) (i : ι) :
    principalCofactorVec ((diagonal d)⁻¹ * L) i =
      (∏ j, d j)⁻¹ * (d i * principalCofactorVec L i) := by
  have hdiag_inv : (diagonal d)⁻¹ = diagonal (fun x ↦ (d x)⁻¹) :=
    Matrix.inv_eq_left_inv (by ext x y; by_cases h : x = y <;> simp [Matrix.one_apply, h, hd])
  rw [hdiag_inv, principalCofactorVec_diagonal_mul]
  have hprod_sub : (∏ x ∈ Finset.univ.erase i, d x) = ∏ x : {x // x ≠ i}, d x.1 :=
    Finset.prod_subtype (Finset.univ.erase i) (fun x ↦ by simp : ∀ x : ι,
      x ∈ Finset.univ.erase i ↔ x ≠ i) d
  have hprod_split : ∏ j : ι, d j = d i * ∏ x : {x // x ≠ i}, d x.1 := by
    rw [← hprod_sub]
    exact (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
  have hinv_prod : (∏ x : {x // x ≠ i}, (d x.1)⁻¹) = (∏ j : ι, d j)⁻¹ * d i := by
    rw [Finset.prod_inv_distrib, hprod_split, mul_inv, mul_comm (d i)⁻¹, mul_assoc,
      inv_mul_cancel₀ (hd i), mul_one]
  rw [hinv_prod, mul_assoc]

/-- Over a field `K`, left-multiplying `L` by `(diagonal d)⁻¹` with `∀ i, d i ≠ 0` transforms
`principalCofactorSum` to `(∏ j, d j)⁻¹ * ∑ i, d i * principalCofactorVec L i`. -/
theorem principalCofactorSum_diagonal_inv_mul {K : Type*} [Field K] {d : ι → K}
    (hd : ∀ i, d i ≠ 0) (L : Matrix ι ι K) :
    principalCofactorSum ((diagonal d)⁻¹ * L) =
      (∏ j, d j)⁻¹ * ∑ i, d i * principalCofactorVec L i := by
  simp_rw [principalCofactorSum_eq_sum, principalCofactorVec_diagonal_inv_mul hd,
    ← Finset.mul_sum]

/-- Left-multiplying a zero-row-sum matrix by `(diagonal d)⁻¹` preserves `L *ᵥ 1 = 0`. -/
theorem mulVec_one_eq_zero_diagonal_inv_mul {K : Type*} [Field K] (d : ι → K)
    {L : Matrix ι ι K} (h1 : L *ᵥ 1 = 0) :
    ((diagonal d)⁻¹ * L) *ᵥ 1 = 0 := by
  rw [← mulVec_mulVec, h1, mulVec_zero]

/-- Symmetric lossless invariance under positive diagonal scaling: for a symmetric zero-row-sum
matrix `L` over a strictly ordered field and positive `d`, vanishing of any entry of
`principalCofactorVec ((diagonal d)⁻¹ * L)` is equivalent to vanishing of its sum and to
vanishing of `principalCofactorSum L`. -/
theorem principalCofactorVec_eq_zero_iff_of_isSymm_diagonal_inv_mul {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [Nonempty ι] {L : Matrix ι ι K} (hSymm : L.IsSymm)
    (h1 : L *ᵥ 1 = 0) {d : ι → K} (hd : ∀ i, 0 < d i) (s : ι) :
    (principalCofactorVec ((diagonal d)⁻¹ * L) s = 0 ↔
        principalCofactorSum ((diagonal d)⁻¹ * L) = 0) ∧
      (principalCofactorSum ((diagonal d)⁻¹ * L) = 0 ↔ principalCofactorSum L = 0) := by
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  have hprod_pos : 0 < ∏ j : ι, d j := Finset.prod_pos fun j _ ↦ hd j
  have hprod_inv_ne : (∏ j : ι, d j)⁻¹ ≠ 0 := (inv_pos.mpr hprod_pos).ne'
  have hsum_d_pos : 0 < ∑ i : ι, d i :=
    Finset.sum_pos (fun i _ ↦ hd i) Finset.univ_nonempty
  have hunif : ∀ i, principalCofactorVec L i = principalCofactorVec L s :=
    fun i ↦ principalCofactorVec_eq_of_isSymm hSymm h1 i s
  have hLD_s : principalCofactorVec ((diagonal d)⁻¹ * L) s = 0 ↔
      principalCofactorVec L s = 0 := by
    rw [principalCofactorVec_diagonal_inv_mul hd_ne, mul_eq_zero,
      or_iff_right_of_imp (fun h ↦ False.elim (hprod_inv_ne h)), mul_eq_zero,
      or_iff_right_of_imp (fun h ↦ False.elim ((hd_ne s) h))]
  have hLD_sum : principalCofactorSum ((diagonal d)⁻¹ * L) = 0 ↔
      principalCofactorVec L s = 0 := by
    rw [principalCofactorSum_diagonal_inv_mul hd_ne]
    have hsum_fact : ∑ i, d i * principalCofactorVec L i =
        (∑ i, d i) * principalCofactorVec L s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hunif i]
    rw [hsum_fact, mul_eq_zero, or_iff_right_of_imp (fun h ↦ False.elim (hprod_inv_ne h)),
      mul_eq_zero, or_iff_right_of_imp (fun h ↦ False.elim (hsum_d_pos.ne' h))]
  have hL_sum : principalCofactorSum L = 0 ↔ principalCofactorVec L s = 0 :=
    (principalCofactorVec_eq_zero_iff_principalCofactorSum_eq_zero_of_isSymm hSymm h1 s).symm
  exact ⟨hLD_s.trans hLD_sum.symm, hLD_sum.trans hL_sum.symm⟩

end CharpolyAndScaling

/-! ### 4. Schur complements, principal deletion, adjugate-trace reduction & double-Schur swap -/

section SchurAdjugateTrace

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]

/-- For a block matrix `J = fromBlocks A B C D` with `Invertible D`, deleting `Sum.inl s` yields
the `D.det`-scaled principal cofactor of the Schur complement `A - B * ⅟D * C` at `s`. -/
theorem principalCofactorVec_fromBlocks_inl (A : Matrix α α R) (B : Matrix α β R)
    (C : Matrix β α R) (D : Matrix β β R) [Invertible D] (s : α) :
    principalCofactorVec (fromBlocks A B C D) (Sum.inl s) =
      D.det * principalCofactorVec (A - B * ⅟D * C) s := by
  let e : {x // x ≠ s} ⊕ β ≃ {x : α ⊕ β // x ≠ Sum.inl s} :=
    { toFun := Sum.elim (fun x ↦ ⟨Sum.inl x.1, fun h ↦ x.2 (Sum.inl.inj h)⟩)
        (fun b ↦ ⟨Sum.inr b, Sum.inr_ne_inl⟩)
      invFun := fun x ↦ match x with
        | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, fun h ↦ ha (congrArg Sum.inl h)⟩
        | ⟨Sum.inr b, _⟩ => Sum.inr b
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨a | b, hx⟩ <;> rfl }
  let A_s : Matrix {x // x ≠ s} {x // x ≠ s} R := A.submatrix Subtype.val Subtype.val
  let B_s : Matrix {x // x ≠ s} β R := B.submatrix Subtype.val id
  let C_s : Matrix β {x // x ≠ s} R := C.submatrix id Subtype.val
  have hsub :
      ((fromBlocks A B C D).submatrix Subtype.val Subtype.val).submatrix e e =
        fromBlocks A_s B_s C_s D := by
    ext (x | b₁) (y | b₂) <;> rfl
  have hschur : A_s - B_s * ⅟D * C_s =
      (A - B * ⅟D * C).submatrix (Subtype.val : {x // x ≠ s} → α) Subtype.val := by
    ext x y
    simp only [Matrix.sub_apply, submatrix_apply, Matrix.mul_apply, A_s, B_s, C_s, id_eq,
      Finset.sum_mul]
  rw [principalCofactorVec_apply, principalCofactorVec_apply,
    ← det_submatrix_equiv_self e ((fromBlocks A B C D).submatrix Subtype.val Subtype.val),
    hsub, det_fromBlocks₂₂, hschur]

private def equivSumSubNeInr (α : Type*) {β : Type*} (b : β) :
    α ⊕ {y // y ≠ b} ≃ {x : α ⊕ β // x ≠ Sum.inr b} where
  toFun := Sum.elim (fun a' ↦ ⟨Sum.inl a', Sum.inl_ne_inr⟩)
    (fun y ↦ ⟨Sum.inr y.1, fun h ↦ y.2 (Sum.inr.inj h)⟩)
  invFun := fun x ↦ match x with
    | ⟨Sum.inl a', _⟩ => Sum.inl a'
    | ⟨Sum.inr b'', hb⟩ => Sum.inr ⟨b'', fun h ↦ hb (congrArg Sum.inr h)⟩
  left_inv := fun x ↦ by cases x <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨a' | b'', hx⟩ <;> rfl

/-- Under `P *ᵥ 1 = 0`, `R' *ᵥ 1 = 0`, and `[Nonempty α]`, every principal cofactor of
`fromBlocks P Q R' S` at an eliminated index `Sum.inr b` vanishes. -/
theorem principalCofactorVec_fromBlocks_inr_eq_zero [Nonempty α] (P : Matrix α α R)
    (Q : Matrix α β R) (R' : Matrix β α R) (S : Matrix β β R) (hP : P *ᵥ 1 = 0)
    (hR : R' *ᵥ 1 = 0) (b : β) :
    principalCofactorVec (fromBlocks P Q R' S) (Sum.inr b) = 0 := by
  let v : {x : α ⊕ β // x ≠ Sum.inr b} → R := fun x ↦ match x.1 with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  let Msub : Matrix {x : α ⊕ β // x ≠ Sum.inr b} {x : α ⊕ β // x ≠ Sum.inr b} R :=
    (fromBlocks P Q R' S).submatrix Subtype.val Subtype.val
  let e := equivSumSubNeInr α b
  have hmul : Msub *ᵥ v = 0 := by
    ext ⟨a | b', hne⟩
    · have ha := congrFun hP a
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at ha ⊢
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simpa [Msub, v, e, equivSumSubNeInr] using ha
    · have hb' := congrFun hR b'
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hb' ⊢
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simpa [Msub, v, e, equivSumSubNeInr] using hb'
  have hdet_v : Msub.det • v = 0 := by
    rw [← one_mulVec v, ← smul_mulVec, ← adjugate_mul, ← mulVec_mulVec, hmul, mulVec_zero]
  have h0 := congrFun hdet_v ⟨Sum.inl (Classical.arbitrary α), Sum.inl_ne_inr⟩
  simpa [v, principalCofactorVec_apply] using h0

omit [DecidableEq α] in
/-- The Schur complement `P - Q * ⅟S * R'` preserves zero row sums whenever `P *ᵥ 1 = 0` and
`R' *ᵥ 1 = 0`. -/
theorem mulVec_one_schurComplement_eq_zero (P : Matrix α α R) (Q : Matrix α β R)
    (R' : Matrix β α R) (S : Matrix β β R) [Invertible S] (hP : P *ᵥ 1 = 0) (hR : R' *ᵥ 1 = 0) :
    (P - Q * ⅟S * R') *ᵥ 1 = 0 := by
  rw [sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hR, mulVec_zero,
    mulVec_zero, hP, sub_zero]

omit [DecidableEq α] [DecidableEq β] in
private lemma fromBlocks_mulVec_inl (M : Matrix (α ⊕ β) (α ⊕ β) R) (v : α ⊕ β → R) (a : α) :
    (M *ᵥ v) (Sum.inl a) =
      (M.toBlocks₁₁ *ᵥ (fun x ↦ v (Sum.inl x))) a +
        (M.toBlocks₁₂ *ᵥ (fun y ↦ v (Sum.inr y))) a := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, toBlocks₁₁, toBlocks₁₂]

omit [DecidableEq α] [DecidableEq β] in
private lemma fromBlocks_mulVec_inr (M : Matrix (α ⊕ β) (α ⊕ β) R) (v : α ⊕ β → R) (b : β) :
    (M *ᵥ v) (Sum.inr b) =
      (M.toBlocks₂₁ *ᵥ (fun x ↦ v (Sum.inl x))) b +
        (M.toBlocks₂₂ *ᵥ (fun y ↦ v (Sum.inr y))) b := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, toBlocks₂₁, toBlocks₂₂]

omit [DecidableEq α] in
private lemma kerFromBlocks_inr_eq (M : Matrix (α ⊕ β) (α ⊕ β) R) [Invertible M.toBlocks₂₂]
    {v : α ⊕ β → R} (hv : M *ᵥ v = 0) :
    (fun b ↦ v (Sum.inr b)) =
      -(⅟M.toBlocks₂₂ *ᵥ (M.toBlocks₂₁ *ᵥ fun a ↦ v (Sum.inl a))) := by
  have h2 : M.toBlocks₂₁ *ᵥ (fun a ↦ v (Sum.inl a)) +
      M.toBlocks₂₂ *ᵥ (fun b ↦ v (Sum.inr b)) = 0 := by
    ext b
    simpa [fromBlocks_mulVec_inr] using congrFun hv (Sum.inr b)
  have heq := eq_neg_of_add_eq_zero_right h2
  calc (fun b ↦ v (Sum.inr b))
      = (1 : Matrix β β R) *ᵥ (fun b ↦ v (Sum.inr b)) := (one_mulVec _).symm
    _ = (⅟M.toBlocks₂₂ * M.toBlocks₂₂) *ᵥ (fun b ↦ v (Sum.inr b)) := by rw [invOf_mul_self]
    _ = ⅟M.toBlocks₂₂ *ᵥ (M.toBlocks₂₂ *ᵥ fun b ↦ v (Sum.inr b)) := (mulVec_mulVec _ _ _).symm
    _ = -(⅟M.toBlocks₂₂ *ᵥ (M.toBlocks₂₁ *ᵥ fun a ↦ v (Sum.inl a))) := by rw [heq, mulVec_neg]

omit [DecidableEq α] [DecidableEq β] in
private lemma mul₃_mulVec (A : Matrix α β R) (B : Matrix β β R) (C : Matrix β α R)
    (v : α → R) :
    (A * B * C) *ᵥ v = A *ᵥ (B *ᵥ (C *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]

omit [DecidableEq α] in
/-- Explicit linear equivalence between `LinearMap.ker M.mulVecLin` and
`LinearMap.ker (M.toBlocks₁₁ - M.toBlocks₁₂ * ⅟M.toBlocks₂₂ * M.toBlocks₂₁).mulVecLin` when
`M.toBlocks₂₂` is invertible. -/
def kerFromBlocksEquiv (M : Matrix (α ⊕ β) (α ⊕ β) R) [Invertible M.toBlocks₂₂] :
    LinearMap.ker M.mulVecLin ≃ₗ[R]
      LinearMap.ker (M.toBlocks₁₁ - M.toBlocks₁₂ * ⅟M.toBlocks₂₂ * M.toBlocks₂₁).mulVecLin where
  toFun x := ⟨fun a ↦ x.1 (Sum.inl a), by
    have hx := x.2
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx
    have h1 : M.toBlocks₁₁ *ᵥ (fun a ↦ x.1 (Sum.inl a)) +
        M.toBlocks₁₂ *ᵥ (fun b ↦ x.1 (Sum.inr b)) = 0 := by
      ext a
      simpa [fromBlocks_mulVec_inl] using congrFun hx (Sum.inl a)
    have hx2 := kerFromBlocks_inr_eq M hx
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, mul₃_mulVec, sub_eq_add_neg,
      ← mulVec_neg, ← hx2]
    exact h1⟩
  invFun y := ⟨Sum.elim y.1 (-(⅟M.toBlocks₂₂ *ᵥ (M.toBlocks₂₁ *ᵥ y.1))), by
    have hy := y.2
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, mul₃_mulVec] at hy
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext (a | b)
    · rw [fromBlocks_mulVec_inl]
      change (M.toBlocks₁₁ *ᵥ y.1) a +
        (M.toBlocks₁₂ *ᵥ (-(⅟M.toBlocks₂₂ *ᵥ (M.toBlocks₂₁ *ᵥ y.1)))) a = 0
      rw [mulVec_neg, Pi.neg_apply, ← sub_eq_add_neg]
      exact congrFun hy a
    · rw [fromBlocks_mulVec_inr]
      change (M.toBlocks₂₁ *ᵥ y.1) b +
        (M.toBlocks₂₂ *ᵥ (-(⅟M.toBlocks₂₂ *ᵥ (M.toBlocks₂₁ *ᵥ y.1)))) b = 0
      rw [mulVec_neg, mulVec_mulVec, mul_invOf_self, one_mulVec, Pi.neg_apply, add_neg_cancel]⟩
  left_inv x := by
    apply Subtype.ext
    have hx := x.2
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx
    have hx2 := kerFromBlocks_inr_eq M hx
    funext t
    rcases t with a | b
    · rfl
    · exact congrFun hx2.symm b
  right_inv y := by apply Subtype.ext; ext a; rfl
  map_add' x₁ x₂ := by apply Subtype.ext; ext a; rfl
  map_smul' c x := by apply Subtype.ext; ext a; rfl

/-- **Adjugate-trace Schur reduction.** For `M = fromBlocks P Q R' S` with `Nonempty α`,
`Invertible S`, `P *ᵥ 1 = 0`, and `R' *ᵥ 1 = 0`,
`principalCofactorSum M = S.det * principalCofactorSum (P - Q * ⅟S * R')`. -/
theorem principalCofactorSum_fromBlocks_eq_det_mul [Nonempty α] (P : Matrix α α R)
    (Q : Matrix α β R) (R' : Matrix β α R) (S : Matrix β β R) [Invertible S]
    (hP : P *ᵥ 1 = 0) (hR : R' *ᵥ 1 = 0) :
    principalCofactorSum (fromBlocks P Q R' S) =
      S.det * principalCofactorSum (P - Q * ⅟S * R') := by
  rw [principalCofactorSum_eq_sum, Fintype.sum_sum_type, principalCofactorSum_eq_sum,
    Finset.mul_sum]
  have hL : ∑ a : α, principalCofactorVec (fromBlocks P Q R' S) (Sum.inl a) =
      ∑ a : α, S.det * principalCofactorVec (P - Q * ⅟S * R') a :=
    Finset.sum_congr rfl fun a _ ↦ principalCofactorVec_fromBlocks_inl P Q R' S a
  have hR0 : ∑ b : β, principalCofactorVec (fromBlocks P Q R' S) (Sum.inr b) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ principalCofactorVec_fromBlocks_inr_eq_zero P Q R' S hP hR b
  rw [hL, hR0, add_zero]

private lemma det_fromBlocks_eq_zero_of_rowSum_left [Nonempty α] (P : Matrix α α R)
    (Q : Matrix α β R) (R' : Matrix β α R) (S : Matrix β β R) (hP : P *ᵥ 1 = 0)
    (hR : R' *ᵥ 1 = 0) :
    (fromBlocks P Q R' S).det = 0 := by
  let u : α ⊕ β → R := Sum.elim 1 0
  have hu : fromBlocks P Q R' S *ᵥ u = 0 := by
    ext (a | b)
    · simpa [u, mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hP a
    · simpa [u, mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hR b
  have hdet_u : (fromBlocks P Q R' S).det • u = 0 := by
    rw [← one_mulVec u, ← smul_mulVec, ← adjugate_mul, ← mulVec_mulVec, hu, mulVec_zero]
  simpa [u] using congrFun hdet_u (Sum.inl (Classical.arbitrary α))

/-- Under the hypotheses of `principalCofactorSum_fromBlocks_eq_det_mul`, vanishing of the
linear coefficient of the characteristic polynomial is preserved by Schur reduction. -/
theorem coeff_one_charpoly_fromBlocks_eq_zero_iff [Nonempty α] (P : Matrix α α R)
    (Q : Matrix α β R) (R' : Matrix β α R) (S : Matrix β β R) [Invertible S]
    (hP : P *ᵥ 1 = 0) (hR : R' *ᵥ 1 = 0) :
    (fromBlocks P Q R' S).charpoly.coeff 1 = 0 ↔
      (P - Q * ⅟S * R').charpoly.coeff 1 = 0 := by
  rw [coeff_one_charpoly_eq, coeff_one_charpoly_eq,
    (isUnit_neg_one.pow _).mul_right_eq_zero, (isUnit_neg_one.pow _).mul_right_eq_zero,
    principalCofactorSum_fromBlocks_eq_det_mul P Q R' S hP hR,
    (isUnit_det_of_invertible S).mul_right_eq_zero]

/-- Under the hypotheses of `principalCofactorSum_fromBlocks_eq_det_mul`, divisibility of the
characteristic polynomial by `X ^ 2` is preserved by Schur reduction. -/
theorem X_sq_dvd_charpoly_fromBlocks_iff [Nonempty α] (P : Matrix α α R)
    (Q : Matrix α β R) (R' : Matrix β α R) (S : Matrix β β R) [Invertible S]
    (hP : P *ᵥ 1 = 0) (hR : R' *ᵥ 1 = 0) :
    Polynomial.X ^ 2 ∣ (fromBlocks P Q R' S).charpoly ↔
      Polynomial.X ^ 2 ∣ (P - Q * ⅟S * R').charpoly := by
  have hdetM : (fromBlocks P Q R' S).det = 0 :=
    det_fromBlocks_eq_zero_of_rowSum_left P Q R' S hP hR
  have hM0 : (fromBlocks P Q R' S).charpoly.coeff 0 = 0 := by
    rw [det_eq_sign_charpoly_coeff] at hdetM
    exact (isUnit_neg_one.pow _).mul_right_eq_zero.mp hdetM
  have hMhat0 : (P - Q * ⅟S * R').charpoly.coeff 0 = 0 :=
    coeff_zero_charpoly_eq_zero_of_mulVec_one_eq_zero
      (mulVec_one_schurComplement_eq_zero P Q R' S hP hR)
  rw [Polynomial.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  constructor <;> intro h d hd <;> interval_cases d
  · exact hMhat0
  · exact (coeff_one_charpoly_fromBlocks_eq_zero_iff P Q R' S hP hR).mp (h 1 (by omega))
  · exact hM0
  · exact (coeff_one_charpoly_fromBlocks_eq_zero_iff P Q R' S hP hR).mpr (h 1 (by omega))

end SchurAdjugateTrace

section DoubleSchur

variable {α β γ R : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ] [CommRing R]

/-- **Double-Schur invertibility equivalence.** When `F_zz` and `H_vg` are both invertible,
the `(2,2)` Schur complement `F_zz - F_zv * ⅟H_vg * H_z` is a unit if and only if the `(1,1)`
Schur complement `H_vg - H_z * ⅟F_zz * F_zv` is a unit. -/
theorem isUnit_schurComplement₂₂_iff_schurComplement₁₁ (F_zz : Matrix β β R) (F_zv : Matrix β γ R)
    (H_z : Matrix γ β R) (H_vg : Matrix γ γ R) [Invertible F_zz] [Invertible H_vg] :
    IsUnit (F_zz - F_zv * ⅟H_vg * H_z) ↔ IsUnit (H_vg - H_z * ⅟F_zz * F_zv) := by
  rw [← isUnit_fromBlocks_iff_of_invertible₂₂ (A := F_zz) (B := F_zv) (C := H_z) (D := H_vg),
    isUnit_fromBlocks_iff_of_invertible₁₁]

private lemma invOf_eq_of_invertible {M : Type*} [Monoid M] (a : M) (h₁ h₂ : Invertible a) :
    (let : Invertible a := h₁; ⅟a) = (let : Invertible a := h₂; ⅟a) := by
  rw [Subsingleton.elim h₁ h₂]

/-- **Double-Schur swap identity.** Given invertible pivots `F_zz`, `H_vg`, and invertible
intermediate Schur complements `F_zz - F_zv * ⅟H_vg * H_z` and `H_vg - H_z * ⅟F_zz * F_zv`,
eliminating `γ` then `β` agrees identically with eliminating `β` then `γ`. -/
theorem schurComplement_swap_eq (F_δδ : Matrix α α R) (F_δz : Matrix α β R)
    (F_δv : Matrix α γ R) (F_zδ : Matrix β α R) (F_zz : Matrix β β R) (F_zv : Matrix β γ R)
    (H_δ : Matrix γ α R) (H_z : Matrix γ β R) (H_vg : Matrix γ γ R)
    [Invertible F_zz] [Invertible H_vg]
    [Invertible (F_zz - F_zv * ⅟H_vg * H_z)]
    [Invertible (H_vg - H_z * ⅟F_zz * F_zv)] :
    (F_δδ - F_δv * ⅟H_vg * H_δ) -
        (F_δz - F_δv * ⅟H_vg * H_z) * ⅟(F_zz - F_zv * ⅟H_vg * H_z) *
          (F_zδ - F_zv * ⅟H_vg * H_δ) =
      (F_δδ - F_δz * ⅟F_zz * F_zδ) -
        (F_δv - F_δz * ⅟F_zz * F_zv) * ⅟(H_vg - H_z * ⅟F_zz * F_zv) *
          (H_δ - H_z * ⅟F_zz * F_zδ) := by
  let B₂₂ : Matrix (β ⊕ γ) (β ⊕ γ) R := fromBlocks F_zz F_zv H_z H_vg
  let i₂₂ : Invertible B₂₂ := fromBlocks₂₂Invertible F_zz F_zv H_z H_vg
  let i₁₁ : Invertible B₂₂ := fromBlocks₁₁Invertible F_zz F_zv H_z H_vg
  have hinv₂₂ : (let : Invertible B₂₂ := i₂₂; ⅟B₂₂) = fromBlocks
      (⅟(F_zz - F_zv * ⅟H_vg * H_z))
      (-(⅟(F_zz - F_zv * ⅟H_vg * H_z) * F_zv * ⅟H_vg))
      (-(⅟H_vg * H_z * ⅟(F_zz - F_zv * ⅟H_vg * H_z)))
      (⅟H_vg + ⅟H_vg * H_z * ⅟(F_zz - F_zv * ⅟H_vg * H_z) * F_zv * ⅟H_vg) := by
    let : Invertible B₂₂ := i₂₂
    exact invOf_fromBlocks₂₂_eq F_zz F_zv H_z H_vg
  have hinv₁₁ : (let : Invertible B₂₂ := i₂₂; ⅟B₂₂) = fromBlocks
      (⅟F_zz + ⅟F_zz * F_zv * ⅟(H_vg - H_z * ⅟F_zz * F_zv) * H_z * ⅟F_zz)
      (-(⅟F_zz * F_zv * ⅟(H_vg - H_z * ⅟F_zz * F_zv)))
      (-(⅟(H_vg - H_z * ⅟F_zz * F_zv) * H_z * ⅟F_zz))
      (⅟(H_vg - H_z * ⅟F_zz * F_zv)) := by
    rw [invOf_eq_of_invertible B₂₂ i₂₂ i₁₁]
    let : Invertible B₂₂ := i₁₁
    exact invOf_fromBlocks₁₁_eq F_zz F_zv H_z H_vg
  let B₁₂ : Matrix α (β ⊕ γ) R := fromCols F_δz F_δv
  let B₂₁ : Matrix (β ⊕ γ) α R := fromRows F_zδ H_δ
  have hL : F_δδ - B₁₂ * (let : Invertible B₂₂ := i₂₂; ⅟B₂₂) * B₂₁ =
      (F_δδ - F_δv * ⅟H_vg * H_δ) -
        (F_δz - F_δv * ⅟H_vg * H_z) * ⅟(F_zz - F_zv * ⅟H_vg * H_z) *
          (F_zδ - F_zv * ⅟H_vg * H_δ) := by
    rw [hinv₂₂]
    simp only [B₁₂, B₂₁, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
      Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg,
      Matrix.mul_assoc]
    abel
  have hR : F_δδ - B₁₂ * (let : Invertible B₂₂ := i₂₂; ⅟B₂₂) * B₂₁ =
      (F_δδ - F_δz * ⅟F_zz * F_zδ) -
        (F_δv - F_δz * ⅟F_zz * F_zv) * ⅟(H_vg - H_z * ⅟F_zz * F_zv) *
          (H_δ - H_z * ⅟F_zz * F_zδ) := by
    rw [hinv₁₁]
    simp only [B₁₂, B₂₁, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
      Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg,
      Matrix.mul_assoc]
    abel
  exact hL.symm.trans hR

end DoubleSchur

/-! ### 5. Concrete witnesses and sharpness counterexamples -/

section Witnesses

private lemma principalCofactorVec_fin_two_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    principalCofactorVec M 0 = M 1 1 := by
  let e : Fin 1 ≃ {x : Fin 2 // x ≠ 0} :=
    { toFun := fun _ ↦ ⟨1, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun k ↦ (Fin.eq_zero k).symm
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        fin_cases x
        · exact absurd rfl hx
        · rfl) }
  rw [principalCofactorVec_apply, ← det_submatrix_equiv_self e]
  simp [e]

private lemma principalCofactorVec_fin_two_one {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    principalCofactorVec M 1 = M 0 0 := by
  let e : Fin 1 ≃ {x : Fin 2 // x ≠ 1} :=
    { toFun := fun _ ↦ ⟨0, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun k ↦ (Fin.eq_zero k).symm
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        fin_cases x
        · rfl
        · exact absurd rfl hx) }
  rw [principalCofactorVec_apply, ← det_submatrix_equiv_self e]
  simp [e]

/-- Concrete `3 × 3` nonsymmetric zero-row-sum witness over `ℚ` with distinct principal cofactors
`![0, 2, 4]`, left kernel relation, `principalCofactorSum = 6`, and split characteristic
polynomial `X * (X - 2) * (X - 3)`. -/
private theorem nonsymm_fin3_zeroRowSum_witness :
    let L : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => -1
      | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => -2
      | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 1
    L *ᵥ 1 = 0 ∧
      ¬ L.IsSymm ∧
      principalCofactorVec L = ![0, 2, 4] ∧
      principalCofactorVec L 0 ≠ principalCofactorVec L 1 ∧
      principalCofactorVec L 1 ≠ principalCofactorVec L 2 ∧
      principalCofactorVec L ᵥ* L = 0 ∧
      principalCofactorSum L = 6 ∧
      L.charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3) ∧
      (L.charpoly.roots.erase 0).prod = 6 ∧
      L.charpoly.coeff 1 = 6 := by
  intro L
  have h1 : L *ᵥ 1 = 0 := by
    ext i
    fin_cases i <;> simp [L, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hns : ¬ L.IsSymm := by
    intro hs
    have h01 := congrFun (congrFun hs 0) 1
    simp [L] at h01
  have hvec : principalCofactorVec L = ![0, 2, 4] := by
    have hfin : ∀ i : Fin 3, principalCofactorVec L i =
        (L.submatrix i.succAbove i.succAbove).det := by
      intro i
      let e : Fin 2 ≃ {x : Fin 3 // x ≠ i} :=
        { toFun := fun k ↦ ⟨i.succAbove k, Fin.succAbove_ne i k⟩
          invFun := fun x ↦ (Fin.exists_succAbove_eq x.2).choose
          left_inv := fun k ↦ Fin.succAbove_right_injective
            ((Fin.exists_succAbove_eq (Fin.succAbove_ne i k)).choose_spec)
          right_inv := fun x ↦ Subtype.ext (Fin.exists_succAbove_eq x.2).choose_spec }
      rw [principalCofactorVec_apply,
        ← det_submatrix_equiv_self e (L.submatrix Subtype.val Subtype.val)]
      rfl
    ext i
    fin_cases i
    · change principalCofactorVec L 0 = ![0, 2, 4] 0
      rw [hfin 0, det_fin_two]; simp [L]
    · change principalCofactorVec L 1 = ![0, 2, 4] 1
      rw [hfin 1, det_fin_two]; simp [L]
    · change principalCofactorVec L 2 = ![0, 2, 4] 2
      rw [hfin 2, det_fin_two]; simp [L, Fin.succAbove]; norm_num
  have hker : principalCofactorVec L ᵥ* L = 0 :=
    vecMul_principalCofactorVec_eq_zero_of_mulVec_one_eq_zero h1
  have hsum : principalCofactorSum L = 6 := by
    rw [principalCofactorSum_eq_sum, hvec, Fin.sum_univ_three]
    norm_num
  have hchar : L.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3) := by
    rw [charpoly, det_fin_three]
    simp [L, charmatrix, map_ofNat]
    ring
  have hsplits : L.charpoly.Splits := by
    rw [hchar]
    exact (Polynomial.Splits.X.mul (Polynomial.Splits.X_sub_C 2)).mul
      (Polynomial.Splits.X_sub_C 3)
  have hprod : (L.charpoly.roots.erase 0).prod = 6 := by
    rw [prod_roots_erase_zero_charpoly_eq_principalCofactorSum h1 hsplits, hsum]
  have hcoeff1 : L.charpoly.coeff 1 = 6 := by
    rw [coeff_one_charpoly_eq, Fintype.card_fin, hsum]
    norm_num
  refine ⟨h1, hns, hvec, ?_, ?_, hker, hsum, hchar, hprod, hcoeff1⟩ <;>
    (rw [hvec]; norm_num)

private lemma invOf_fromBlocks_fin2_S_eq {S Sinv : Matrix (Fin 2) (Fin 2) ℚ} [Invertible S]
    (hL : Sinv * S = 1) : ⅟S = Sinv := by
  rw [← one_mul (⅟S), ← hL, Matrix.mul_assoc, mul_invOf_self, Matrix.mul_one]

private lemma fromBlocks_fin2_S_left_inv :
    (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (2⁻¹ : ℚ) | 0, 1 => -6⁻¹ | 1, 0 => 0 | 1, 1 => 3⁻¹) *
      (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (2 : ℚ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 3) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num

/-- Concrete `Fin 2 ⊕ Fin 2` block Schur adjugate-trace witness over `ℚ` with nontrivial
invertible `S` (`S.det = 6`), nonzero `principalCofactorSum Mhat = 5`,
`principalCofactorSum M = 30`, and nonvanishing linear characteristic coefficient. -/
private theorem fromBlocks_fin2_schur_witness :
    let P : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 0, 1 => -3 | 1, 0 => -1 | 1, 1 => 1
    let Q : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 6 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 3
    let R' : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 2 | 1, 1 => -2
    let S : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 3
    let Sinv : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2⁻¹ | 0, 1 => -6⁻¹ | 1, 0 => 0 | 1, 1 => 3⁻¹
    let : Invertible S := invertibleOfLeftInverse S Sinv fromBlocks_fin2_S_left_inv
    let M := fromBlocks P Q R' S
    let Mhat := P - Q * ⅟S * R'
    S.det = 6 ∧
      P *ᵥ 1 = 0 ∧
      R' *ᵥ 1 = 0 ∧
      Mhat *ᵥ 1 = 0 ∧
      principalCofactorSum Mhat = 5 ∧
      principalCofactorSum M = 30 ∧
      principalCofactorSum M = S.det * principalCofactorSum Mhat ∧
      Nonempty (LinearMap.ker M.mulVecLin ≃ₗ[ℚ] LinearMap.ker Mhat.mulVecLin) ∧
      M.charpoly.coeff 1 = -30 ∧
      Mhat.charpoly.coeff 1 = -5 ∧
      ¬ (Polynomial.X ^ 2 ∣ M.charpoly) ∧
      ¬ (Polynomial.X ^ 2 ∣ Mhat.charpoly) := by
  intro P Q R' S Sinv instS M Mhat
  have hSdet : S.det = 6 := by rw [det_fin_two]; simp [S]; norm_num
  have hP : P *ᵥ 1 = 0 := by ext i; fin_cases i <;> simp [P, mulVec, dotProduct]
  have hR : R' *ᵥ 1 = 0 := by ext i; fin_cases i <;> simp [R', mulVec, dotProduct]
  have hMhat1 : Mhat *ᵥ 1 = 0 := mulVec_one_schurComplement_eq_zero P Q R' S hP hR
  have hinv_eq : ⅟S = Sinv := invOf_fromBlocks_fin2_S_eq fromBlocks_fin2_S_left_inv
  have hMhat_eq : Mhat =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => -2 | 1, 0 => -3 | 1, 1 => 3 := by
    ext i j; dsimp [Mhat]; rw [hinv_eq]
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, R', Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMhat_sum : principalCofactorSum Mhat = 5 := by
    rw [hMhat_eq, principalCofactorSum_eq_sum, Fin.sum_univ_two,
      principalCofactorVec_fin_two_zero, principalCofactorVec_fin_two_one]
    norm_num
  have hM_eq : principalCofactorSum M = S.det * principalCofactorSum Mhat :=
    principalCofactorSum_fromBlocks_eq_det_mul P Q R' S hP hR
  have hM_sum : principalCofactorSum M = 30 := by rw [hM_eq, hSdet, hMhat_sum]; norm_num
  have hM_coeff : M.charpoly.coeff 1 = -30 := by
    rw [coeff_one_charpoly_eq, hM_sum]
    have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
    rw [hcard]; norm_num
  have hMhat_coeff : Mhat.charpoly.coeff 1 = -5 := by
    rw [coeff_one_charpoly_eq, Fintype.card_fin, hMhat_sum]; norm_num
  have hndvdM : ¬ (Polynomial.X ^ 2 ∣ M.charpoly) := fun h ↦ by
    have h10 := Polynomial.X_pow_dvd_iff.mp h 1 (by omega)
    rw [hM_coeff] at h10; norm_num at h10
  have hndvdMhat : ¬ (Polynomial.X ^ 2 ∣ Mhat.charpoly) := fun h ↦ by
    have h10 := Polynomial.X_pow_dvd_iff.mp h 1 (by omega)
    rw [hMhat_coeff] at h10; norm_num at h10
  let instM22 : Invertible M.toBlocks₂₂ := instS
  exact ⟨hSdet, hP, hR, hMhat1, hMhat_sum, hM_sum, hM_eq, ⟨kerFromBlocksEquiv M⟩,
    hM_coeff, hMhat_coeff, hndvdM, hndvdMhat⟩

/-- Concrete singular-reduced `Fin 2 ⊕ Fin 2` block Schur witness over `ℚ` where
`principalCofactorSum Mhat = 0` and `Polynomial.X ^ 2` divides both `M.charpoly` and
`Mhat.charpoly`. -/
private theorem fromBlocks_fin2_schur_singular_witness :
    let P : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => -2 | 1, 0 => 3 | 1, 1 => -3
    let Q : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 6 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 3
    let R' : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 2 | 1, 1 => -2
    let S : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 3
    let Sinv : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2⁻¹ | 0, 1 => -6⁻¹ | 1, 0 => 0 | 1, 1 => 3⁻¹
    let : Invertible S := invertibleOfLeftInverse S Sinv fromBlocks_fin2_S_left_inv
    let M := fromBlocks P Q R' S
    let Mhat := P - Q * ⅟S * R'
    P *ᵥ 1 = 0 ∧
      R' *ᵥ 1 = 0 ∧
      principalCofactorSum Mhat = 0 ∧
      principalCofactorSum M = 0 ∧
      Polynomial.X ^ 2 ∣ M.charpoly ∧
      Polynomial.X ^ 2 ∣ Mhat.charpoly := by
  intro P Q R' S Sinv instS M Mhat
  have hP : P *ᵥ 1 = 0 := by ext i; fin_cases i <;> simp [P, mulVec, dotProduct]
  have hR : R' *ᵥ 1 = 0 := by ext i; fin_cases i <;> simp [R', mulVec, dotProduct]
  have hinv_eq : ⅟S = Sinv := invOf_fromBlocks_fin2_S_eq fromBlocks_fin2_S_left_inv
  have hMhat_eq : Mhat =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => -1 := by
    ext i j; dsimp [Mhat]; rw [hinv_eq]
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, R', Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMhat_sum : principalCofactorSum Mhat = 0 := by
    rw [hMhat_eq, principalCofactorSum_eq_sum, Fin.sum_univ_two,
      principalCofactorVec_fin_two_zero, principalCofactorVec_fin_two_one]
    norm_num
  have hM_sum : principalCofactorSum M = 0 := by
    rw [principalCofactorSum_fromBlocks_eq_det_mul P Q R' S hP hR, hMhat_sum, mul_zero]
  have hdvdMhat : Polynomial.X ^ 2 ∣ Mhat.charpoly := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · exact coeff_zero_charpoly_eq_zero_of_mulVec_one_eq_zero
        (mulVec_one_schurComplement_eq_zero P Q R' S hP hR)
    · rw [coeff_one_charpoly_eq, hMhat_sum, mul_zero]
  have hdvdM : Polynomial.X ^ 2 ∣ M.charpoly :=
    (X_sq_dvd_charpoly_fromBlocks_iff P Q R' S hP hR).mpr hdvdMhat
  exact ⟨hP, hR, hMhat_sum, hM_sum, hdvdM, hdvdMhat⟩

/-- Sharpness counterexample on `Empty` showing `[Nonempty ι]` is necessary in
`det_eq_zero_of_mulVec_one_eq_zero`: the empty matrix satisfies `L *ᵥ 1 = 0` vacuously, yet
`L.det = 1 ≠ 0` over any nontrivial commutative ring. -/
theorem det_empty_mulVec_one_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    (L : Matrix Empty Empty R) :
    L *ᵥ 1 = 0 ∧ L.det = 1 ∧ L.det ≠ 0 := by
  refine ⟨Subsingleton.elim _ _, det_isEmpty, ?_⟩
  rw [det_isEmpty]
  exact one_ne_zero

/-- Sharpness counterexample on `Empty ⊕ Unit` showing `[Nonempty α]` is necessary in
`principalCofactorSum_fromBlocks_eq_det_mul`: `principalCofactorSum (fromBlocks P Q R' S) = 1`,
while `S.det * principalCofactorSum (P - Q * ⅟S * R') = 0`. -/
theorem principalCofactorSum_fromBlocks_empty_ne {R : Type*} [CommRing R] [Nontrivial R]
    (P : Matrix Empty Empty R) (Q : Matrix Empty Unit R) (R' : Matrix Unit Empty R)
    (S : Matrix Unit Unit R) [Invertible S] :
    P *ᵥ 1 = 0 ∧ R' *ᵥ 1 = 0 ∧
      principalCofactorSum (fromBlocks P Q R' S) ≠
        S.det * principalCofactorSum (P - Q * ⅟S * R') := by
  have hP : P *ᵥ 1 = 0 := Subsingleton.elim _ _
  have hR : R' *ᵥ 1 = 0 := by ext ⟨⟩; simp [mulVec, dotProduct]
  have hM : principalCofactorSum (fromBlocks P Q R' S) = 1 := by
    rw [principalCofactorSum_eq_sum, Fintype.sum_sum_type, Fintype.sum_empty, zero_add,
      Fintype.sum_unique, principalCofactorVec_apply]
    have hempty : IsEmpty {x : Empty ⊕ Unit // x ≠ Sum.inr ()} :=
      ⟨fun ⟨x, hx⟩ ↦ match x with
        | Sum.inl e => e.elim
        | Sum.inr () => hx rfl⟩
    exact det_isEmpty
  have hMhat : principalCofactorSum (P - Q * ⅟S * R') = 0 :=
    principalCofactorSum_isEmpty _
  refine ⟨hP, hR, ?_⟩
  rw [hM, hMhat, mul_zero]
  exact one_ne_zero

/-- Sharpness counterexample on `Fin 2` showing `L.IsSymm` is necessary for uniform principal
cofactors: the asymmetric `2 × 2` zero-row-sum matrix `[[1, -1], [-2, 2]]` over `ℚ` satisfies
`L *ᵥ 1 = 0`, yet `¬ L.IsSymm` and `principalCofactorVec L 0 ≠ principalCofactorVec L 1`. -/
theorem nonsymm_fin2_principalCofactorVec_ne :
    let L : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => -2 | 1, 1 => 2
    L *ᵥ 1 = 0 ∧
      ¬ L.IsSymm ∧
      principalCofactorVec L 0 ≠ principalCofactorVec L 1 ∧
      (Fintype.card (Fin 2) : ℚ) * principalCofactorVec L 0 ≠ principalCofactorSum L := by
  intro L
  have h1 : L *ᵥ 1 = 0 := by ext i; fin_cases i <;> simp [L, mulVec, dotProduct]
  have hns : ¬ L.IsSymm := by
    intro hs
    have h01 := congrFun (congrFun hs 0) 1
    simp [L] at h01
  have h0 : principalCofactorVec L 0 = 2 := by
    rw [principalCofactorVec_fin_two_zero]; simp [L]
  have h1' : principalCofactorVec L 1 = 1 := by
    rw [principalCofactorVec_fin_two_one]; simp [L]
  have hsum : principalCofactorSum L = 3 := by
    rw [principalCofactorSum_eq_sum, Fin.sum_univ_two, h0, h1']
    norm_num
  refine ⟨h1, hns, ?_, ?_⟩
  · rw [h0, h1']; norm_num
  · rw [h0, hsum, Fintype.card_fin]; norm_num

end Witnesses

end PaperLib.Matrix
