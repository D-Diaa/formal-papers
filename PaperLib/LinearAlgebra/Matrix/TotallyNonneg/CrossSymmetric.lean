module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Cross-Symmetric (Centrosymmetric) Matrices and Antidiagonal Reversal

This module develops cross-symmetric (centrosymmetric) square matrices indexed by `Fin n` via the
longest-permutation reversal operator `PaperLib.Matrix.crossSymm A := A.submatrix Fin.rev Fin.rev`
(`τ(A)`), the antidiagonal involution matrix `PaperLib.Matrix.antiDiagMatrix n R` (`J`), and the
minor-reversal identity showing `[I | J]_{τ(A)} = [w₀(I) | w₀(J)]_A` and preserving total
nonnegativity.

## Main definitions

* `PaperLib.Matrix.crossSymm`: antidiagonal conjugation `τ(A) i j = A i.rev j.rev`.
* `PaperLib.Matrix.antiDiagMatrix`: the antidiagonal permutation matrix `J`.
* `PaperLib.Matrix.IsCrossSymmetric`: the cross-symmetry predicate `crossSymm A = A`.

## Main results

* Algebraic `simp` rules for `crossSymm` (`crossSymm_zero`, `crossSymm_one`, `crossSymm_add`,
  `crossSymm_neg`, `crossSymm_sub`, `crossSymm_smul`, `crossSymm_mul`, `crossSymm_transpose`,
  `crossSymm_diagonal`, `crossSymm_single`, `crossSymm_transvection`,
  `crossSymm_eq_antitranspose_transpose`).
* `PaperLib.Matrix.antiDiagMatrix_mul_antiDiagMatrix`,
  `PaperLib.Matrix.crossSymm_eq_antiDiag_mul`: `J ^ 2 = 1` and `τ(A) = J * A * J`.
* `PaperLib.Matrix.isCrossSymmetric_iff`, `PaperLib.Matrix.isCrossSymmetric_iff_antiDiag_mul`,
  closure under ring operations, inversion, transpose, diagonal matrices, and paired elementary
  transvections `1 + c E(i, j) + c E(rev i, rev j)`.
* `PaperLib.Matrix.det_submatrix_crossSymm`, `PaperLib.Matrix.det_submatrix_finset_crossSymm`,
  `PaperLib.Matrix.isTotallyNonneg_crossSymm_iff`: reversal of minors and equivalence of total
  nonnegativity for `A` and `crossSymm A`.
* `PaperLib.Matrix.exists_isCrossSymmetric_isTotallyNonneg_and_not`: `2 × 2` separation witnesses
  over `ℤ`.

## References

* S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press, 2011.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
* J. R. Weaver, *Centrosymmetric (Cross-Symmetric) Matrices, Their Basic Properties, Eigenvalues,
  and Eigenvectors*, Amer. Math. Monthly 92 (1985), 711–717.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section CrossSymmOp

variable {n : ℕ} {α : Type*}

/-- The antidiagonal reversal operator `τ(A)` on square matrices indexed by `Fin n`, defined by
`(crossSymm A) i j = A i.rev j.rev`. -/
def crossSymm (A : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  A.submatrix Fin.rev Fin.rev

/-- Definitional equation for `PaperLib.Matrix.crossSymm`. -/
theorem crossSymm_def (A : Matrix (Fin n) (Fin n) α) :
    crossSymm A = A.submatrix Fin.rev Fin.rev := by rfl

@[simp, grind =]
theorem crossSymm_apply (A : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    crossSymm A i j = A i.rev j.rev := by rfl

@[simp]
theorem crossSymm_crossSymm (A : Matrix (Fin n) (Fin n) α) :
    crossSymm (crossSymm A) = A := by
  ext i j
  simp

/-- `PaperLib.Matrix.crossSymm` equals the transpose of `TauCeti`'s `Matrix.antitranspose`. -/
theorem crossSymm_eq_antitranspose_transpose (A : Matrix (Fin n) (Fin n) α) :
    crossSymm A = A.antitransposeᵀ := by
  ext i j
  simp

@[simp]
theorem crossSymm_zero [Zero α] : crossSymm (0 : Matrix (Fin n) (Fin n) α) = 0 := by
  ext i j
  simp

@[simp]
theorem crossSymm_one [Zero α] [One α] :
    crossSymm (1 : Matrix (Fin n) (Fin n) α) = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp]
theorem crossSymm_add [Add α] (A B : Matrix (Fin n) (Fin n) α) :
    crossSymm (A + B) = crossSymm A + crossSymm B := by
  ext i j
  simp

@[simp]
theorem crossSymm_neg [Neg α] (A : Matrix (Fin n) (Fin n) α) :
    crossSymm (-A) = -crossSymm A := by
  ext i j
  simp

@[simp]
theorem crossSymm_sub [Sub α] (A B : Matrix (Fin n) (Fin n) α) :
    crossSymm (A - B) = crossSymm A - crossSymm B := by
  ext i j
  simp

@[simp]
theorem crossSymm_smul {β : Type*} [SMul β α] (c : β) (A : Matrix (Fin n) (Fin n) α) :
    crossSymm (c • A) = c • crossSymm A := by
  ext i j
  simp

@[simp]
theorem crossSymm_transpose (A : Matrix (Fin n) (Fin n) α) :
    crossSymm Aᵀ = (crossSymm A)ᵀ := by
  ext i j
  simp

@[simp]
theorem crossSymm_mul [NonUnitalNonAssocSemiring α] (A B : Matrix (Fin n) (Fin n) α) :
    crossSymm (A * B) = crossSymm A * crossSymm B := by
  ext i j
  simp only [crossSymm_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp Fin.revPerm fun k ↦ A i.rev k * B k j.rev).symm

@[simp]
theorem crossSymm_diagonal [Zero α] (d : Fin n → α) :
    crossSymm (diagonal d) = diagonal (d ∘ Fin.rev) := by
  ext i j
  simp [diagonal_apply]

@[simp]
theorem crossSymm_single [Zero α] (i j : Fin n) (c : α) :
    crossSymm (single i j c) = single i.rev j.rev c := by
  ext a b
  simp [single, Fin.rev_eq_iff]

@[simp]
theorem crossSymm_transvection [CommRing α] (i j : Fin n) (c : α) :
    crossSymm (transvection i j c) = transvection i.rev j.rev c := by
  simp [transvection]

end CrossSymmOp

section AntiDiag

/-- The `n × n` antidiagonal permutation matrix `J` with `1` in positions `(i, i.rev)` and `0`
elsewhere. -/
def antiDiagMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

/-- Definitional equation for `PaperLib.Matrix.antiDiagMatrix`. -/
theorem antiDiagMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    antiDiagMatrix n R = Matrix.of fun i j ↦ if i.rev = j then 1 else 0 := by rfl

@[simp, grind =]
theorem antiDiagMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    antiDiagMatrix n R i j = if i.rev = j then 1 else 0 := by rfl

@[simp]
theorem antiDiagMatrix_mul_antiDiagMatrix {n : ℕ} {R : Type*} [Semiring R] :
    antiDiagMatrix n R * antiDiagMatrix n R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [Matrix.one_apply]
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- Reversal conjugation equals sandwiching by the antidiagonal matrix `J`:
`crossSymm A = J * A * J`. -/
theorem crossSymm_eq_antiDiag_mul {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    crossSymm A = antiDiagMatrix n R * A * antiDiagMatrix n R := by
  ext i j
  rw [crossSymm_apply, Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · simp
  · intro k _ hk
    have hne : k.rev ≠ j := Fin.rev_ne_iff.mpr hk
    simp [hne]
  · simp

end AntiDiag

section IsCrossSymmetric

variable {n : ℕ} {α : Type*}

/-- A square matrix `A : Matrix (Fin n) (Fin n) α` is *cross-symmetric* (or *centrosymmetric*)
if `crossSymm A = A`, equivalently `A i.rev j.rev = A i j` for all `i, j`. -/
def IsCrossSymmetric (A : Matrix (Fin n) (Fin n) α) : Prop :=
  crossSymm A = A

/-- Definitional equation for `PaperLib.Matrix.IsCrossSymmetric`. -/
theorem isCrossSymmetric_def (A : Matrix (Fin n) (Fin n) α) :
    IsCrossSymmetric A = (crossSymm A = A) := by rfl

/-- Entrywise characterization of `PaperLib.Matrix.IsCrossSymmetric`. -/
@[grind =]
theorem isCrossSymmetric_iff {A : Matrix (Fin n) (Fin n) α} :
    IsCrossSymmetric A ↔ ∀ i j : Fin n, A i.rev j.rev = A i j := by
  constructor
  · intro h i j
    exact congrFun (congrFun h i) j
  · intro h
    ext i j
    exact h i j

/-- Cross-symmetry in terms of the antidiagonal permutation matrix `J`: `J * A * J = A`. -/
theorem isCrossSymmetric_iff_antiDiag_mul [Semiring α] {A : Matrix (Fin n) (Fin n) α} :
    IsCrossSymmetric A ↔ antiDiagMatrix n α * A * antiDiagMatrix n α = A := by
  rw [isCrossSymmetric_def, crossSymm_eq_antiDiag_mul]

/-- Entrywise invariance of a cross-symmetric matrix under `Fin.rev`. -/
theorem IsCrossSymmetric.apply {A : Matrix (Fin n) (Fin n) α} (hA : IsCrossSymmetric A)
    (i j : Fin n) : A i.rev j.rev = A i j :=
  isCrossSymmetric_iff.mp hA i j

@[simp]
theorem isCrossSymmetric_zero [Zero α] : IsCrossSymmetric (0 : Matrix (Fin n) (Fin n) α) :=
  crossSymm_zero

@[simp]
theorem isCrossSymmetric_one [Zero α] [One α] :
    IsCrossSymmetric (1 : Matrix (Fin n) (Fin n) α) :=
  crossSymm_one

/-- Sum of cross-symmetric matrices is cross-symmetric. -/
theorem IsCrossSymmetric.add [Add α] {A B : Matrix (Fin n) (Fin n) α}
    (hA : IsCrossSymmetric A) (hB : IsCrossSymmetric B) : IsCrossSymmetric (A + B) := by
  rw [isCrossSymmetric_def, crossSymm_add, hA, hB]

/-- Negation of a cross-symmetric matrix is cross-symmetric. -/
theorem IsCrossSymmetric.neg [Neg α] {A : Matrix (Fin n) (Fin n) α} (hA : IsCrossSymmetric A) :
    IsCrossSymmetric (-A) := by
  rw [isCrossSymmetric_def, crossSymm_neg, hA]

/-- Difference of cross-symmetric matrices is cross-symmetric. -/
theorem IsCrossSymmetric.sub [Sub α] {A B : Matrix (Fin n) (Fin n) α}
    (hA : IsCrossSymmetric A) (hB : IsCrossSymmetric B) : IsCrossSymmetric (A - B) := by
  rw [isCrossSymmetric_def, crossSymm_sub, hA, hB]

/-- Scalar multiple of a cross-symmetric matrix is cross-symmetric. -/
theorem IsCrossSymmetric.smul {β : Type*} [SMul β α] (c : β) {A : Matrix (Fin n) (Fin n) α}
    (hA : IsCrossSymmetric A) : IsCrossSymmetric (c • A) := by
  rw [isCrossSymmetric_def, crossSymm_smul, hA]

/-- Product of cross-symmetric matrices is cross-symmetric. -/
theorem IsCrossSymmetric.mul [NonUnitalNonAssocSemiring α] {A B : Matrix (Fin n) (Fin n) α}
    (hA : IsCrossSymmetric A) (hB : IsCrossSymmetric B) : IsCrossSymmetric (A * B) := by
  rw [isCrossSymmetric_def, crossSymm_mul, hA, hB]

/-- Powers of a cross-symmetric matrix are cross-symmetric. -/
theorem IsCrossSymmetric.pow [Semiring α] {A : Matrix (Fin n) (Fin n) α}
    (hA : IsCrossSymmetric A) (k : ℕ) : IsCrossSymmetric (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hA

/-- Transpose of a cross-symmetric matrix is cross-symmetric. -/
theorem IsCrossSymmetric.transpose {A : Matrix (Fin n) (Fin n) α} (hA : IsCrossSymmetric A) :
    IsCrossSymmetric Aᵀ := by
  rw [isCrossSymmetric_def, crossSymm_transpose, hA]

/-- Any two-sided inverse of a cross-symmetric matrix is cross-symmetric. -/
theorem IsCrossSymmetric.eq_of_mul_eq_one [Semiring α] {A B : Matrix (Fin n) (Fin n) α}
    (hA : IsCrossSymmetric A) (hAB : A * B = 1) (hBA : B * A = 1) : IsCrossSymmetric B := by
  have h1 : A * crossSymm B = 1 := by
    calc
      A * crossSymm B = crossSymm A * crossSymm B := by rw [hA]
      _ = crossSymm (A * B) := (crossSymm_mul A B).symm
      _ = crossSymm (1 : Matrix (Fin n) (Fin n) α) := by rw [hAB]
      _ = 1 := crossSymm_one
  calc
    crossSymm B = 1 * crossSymm B := by rw [Matrix.one_mul]
    _ = (B * A) * crossSymm B := by rw [hBA]
    _ = B * (A * crossSymm B) := Matrix.mul_assoc _ _ _
    _ = B * 1 := by rw [h1]
    _ = B := Matrix.mul_one _

/-- The nonsingular inverse of a cross-symmetric matrix over a commutative ring is
cross-symmetric. -/
theorem IsCrossSymmetric.nonsing_inv [CommRing α] {A : Matrix (Fin n) (Fin n) α}
    (hA : IsCrossSymmetric A) (hunit : IsUnit A.det) : IsCrossSymmetric A⁻¹ :=
  hA.eq_of_mul_eq_one (Matrix.mul_nonsing_inv A hunit) (Matrix.nonsing_inv_mul A hunit)

/-- A diagonal matrix `diagonal d` is cross-symmetric if and only if `d i.rev = d i` for all
`i : Fin n`. -/
theorem isCrossSymmetric_diagonal_iff [Zero α] (d : Fin n → α) :
    IsCrossSymmetric (diagonal d) ↔ ∀ i : Fin n, d i.rev = d i := by
  rw [isCrossSymmetric_def, crossSymm_diagonal]
  constructor
  · intro h i
    have hi := congrFun (congrFun h i) i
    simpa [diagonal_apply] using hi
  · intro h
    congr 1
    exact funext h

/-- Adding paired opposite off-diagonal entries `single i j c + single i.rev j.rev c` to any
cross-symmetric matrix (in particular `1`) produces a cross-symmetric matrix. -/
theorem isCrossSymmetric_add_single_pair [AddCommMonoid α] {A : Matrix (Fin n) (Fin n) α}
    (hA : IsCrossSymmetric A) (i j : Fin n) (c : α) :
    IsCrossSymmetric (A + single i j c + single i.rev j.rev c) := by
  rw [isCrossSymmetric_def, crossSymm_add, crossSymm_add, crossSymm_single, crossSymm_single,
    Fin.rev_rev, Fin.rev_rev, hA]
  abel

end IsCrossSymmetric

section Minors

/-- **Minor reversal for `crossSymm`** (for arbitrary index lists):
reversing row and column orders simultaneously preserves the determinant of any `k × k` minor of
`crossSymm A`, matching `[I | J]_{τ(A)} = [w₀(I) | w₀(J)]_A` in increasing order. -/
theorem det_submatrix_crossSymm {n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (rows cols : Fin k → Fin n) :
    ((crossSymm A).submatrix rows cols).det =
      (A.submatrix (Fin.rev ∘ rows ∘ Fin.rev) (Fin.rev ∘ cols ∘ Fin.rev)).det := by
  have hsub : A.submatrix (Fin.rev ∘ rows ∘ Fin.rev) (Fin.rev ∘ cols ∘ Fin.rev) =
      ((crossSymm A).submatrix rows cols).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- Reversing the domain and codomain of a strictly monotone map `Fin k → Fin n` yields a
strictly monotone map. -/
theorem strictMono_rev_comp_rev {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    StrictMono (Fin.rev ∘ f ∘ Fin.rev) := fun i j hij ↦ by
  simp only [Function.comp_apply]
  exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hij))

private lemma orderEmbOfFin_image_rev {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (hS' : (S.image Fin.rev).card = k) :
    ((S.image Fin.rev).orderEmbOfFin hS' : Fin k → Fin n) =
      Fin.rev ∘ (S.orderEmbOfFin hS : Fin k → Fin n) ∘ Fin.rev := by
  apply ((S.image Fin.rev).orderEmbOfFin hS').strictMono.eq_of_range_eq
    (strictMono_rev_comp_rev (S.orderEmbOfFin hS).strictMono)
  rw [Finset.range_orderEmbOfFin]
  ext x
  simp only [Finset.mem_coe, Finset.mem_image, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ Set.range (S.orderEmbOfFin hS) := by
      rw [Finset.range_orderEmbOfFin]
      exact hy
    obtain ⟨i, rfl⟩ := hy'
    exact ⟨i.rev, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨S.orderEmbOfFin hS i.rev, Finset.orderEmbOfFin_mem S hS _, rfl⟩

/-- **Minor reversal on `Finset` subsets**: `[I | J]_{τ(A)} = [w₀(I) | w₀(J)]_A`, with indices in
each set listed in strictly increasing order. -/
theorem det_submatrix_finset_crossSymm {n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k)
    (hI' : (I.image Fin.rev).card = k := by
      rw [Finset.card_image_of_injective _ Fin.rev_injective, hI])
    (hJ' : (J.image Fin.rev).card = k := by
      rw [Finset.card_image_of_injective _ Fin.rev_injective, hJ]) :
    ((crossSymm A).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det =
      (A.submatrix ((I.image Fin.rev).orderEmbOfFin hI')
        ((J.image Fin.rev).orderEmbOfFin hJ')).det := by
  rw [orderEmbOfFin_image_rev I hI hI', orderEmbOfFin_image_rev J hJ hJ', det_submatrix_crossSymm]

/-- `crossSymm A` is totally nonnegative if and only if `A` is totally nonnegative. -/
@[simp]
theorem isTotallyNonneg_crossSymm_iff {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (A : Matrix (Fin n) (Fin n) R) :
    (crossSymm A).IsTotallyNonneg ↔ A.IsTotallyNonneg := by
  have hfwd : ∀ M : Matrix (Fin n) (Fin n) R, M.IsTotallyNonneg → (crossSymm M).IsTotallyNonneg :=
    by
    intro M hM k rows cols hrows hcols
    rw [det_submatrix_crossSymm]
    exact hM (strictMono_rev_comp_rev hrows) (strictMono_rev_comp_rev hcols)
  refine ⟨fun h ↦ ?_, hfwd A⟩
  simpa only [crossSymm_crossSymm] using hfwd (crossSymm A) h

end Minors

section Witnesses

/-- Separation witnesses over `ℤ`: `Matrix.of ![![2, 1], ![1, 2]]` is both cross-symmetric and
totally nonnegative, `Matrix.of ![![1, 2], ![2, 1]]` is cross-symmetric but not totally
nonnegative, and `Matrix.of ![![1, 0], ![0, 2]]` is totally nonnegative but not cross-symmetric. -/
theorem exists_isCrossSymmetric_isTotallyNonneg_and_not :
    (∃ A : Matrix (Fin 2) (Fin 2) ℤ, IsCrossSymmetric A ∧ A.IsTotallyNonneg) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℤ, IsCrossSymmetric B ∧ ¬ B.IsTotallyNonneg) ∧
      (∃ C : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsCrossSymmetric C ∧ C.IsTotallyNonneg) := by
  refine ⟨⟨Matrix.of ![![2, 1], ![1, 2]], ?_, ?_⟩,
    ⟨Matrix.of ![![1, 2], ![2, 1]], ?_, ?_⟩,
    ⟨Matrix.of ![![1, 0], ![0, 2]], ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro k rows cols hrows hcols
    have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective rows hrows.injective
    interval_cases k
    · simp
    · rw [det_unique]
      rcases Fin.exists_fin_two.mp ⟨rows 0, rfl⟩ with hr | hr <;>
        rcases Fin.exists_fin_two.mp ⟨cols 0, rfl⟩ with hc | hc <;>
        simp [Fin.default_eq_zero, hr, hc]
    · have hri : rows = id :=
        hrows.eq_of_range_eq strictMono_id
          ((Finite.surjective_of_injective hrows.injective).range_eq.trans Set.range_id.symm)
      have hci : cols = id :=
        hcols.eq_of_range_eq strictMono_id
          ((Finite.surjective_of_injective hcols.injective).range_eq.trans Set.range_id.symm)
      simp [hri, hci, det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro hB
    have hd0 : ((Matrix.of ![![(1 : ℤ), 2], ![2, 1]]).submatrix id id).det ≥ 0 :=
      hB strictMono_id strictMono_id
    rw [submatrix_id_id, det_fin_two] at hd0
    simp at hd0
  · intro hC
    have h00 := hC.apply 0 0
    simp at h00
  · have hdiag : Matrix.of ![![(1 : ℤ), 0], ![0, 2]] = diagonal ![1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag]
    exact _root_.Matrix.IsTotallyNonneg.diagonal (fun i ↦ by fin_cases i <;> decide)

end Witnesses

end PaperLib.Matrix
