module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Sym2
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Sym.Card

/-!
# Generic Symmetric Matrices and Multivariate Polynomial Evaluation

This module develops the coordinate ring and evaluation theory of unscaled generic symmetric
matrices over arbitrary commutative semirings and index types, reusing `Mathlib.Order.Sym2`'s
canonical upper-triangular equivalence `Sym2.sortEquiv : Sym2 ι ≃ {p : ι × ι // p.1 ≤ p.2}`
without duplicating it:

1. **`Sym2` upper-triangular order API (`\label{prop:mvpoly-sym2-sort-equiv}`)**: simplification,
   diagonal characterization, and cardinality formulas for `Sym2.sortEquiv`.
2. **Upper-triangular entry extraction and symmetric matrix reconstruction
   (`\label{def:mvpoly-sym2-matrix}`, `\label{prop:mvpoly-sym2-matrix}`)**: `Matrix.sym2Entry`
   extracts $Z_{\min(i,j), \max(i,j)}$ via `Sym2.lift` for any `[LinearOrder ι]`;
   `Matrix.symmMatrixOfSym2` builds the symmetric matrix $(z_{\{i,j\}})_{i,j}$ for any index type
   `ι`; `Matrix.symmEquivSym2` establishes the order-free bijection
   $\{Z \in M_\iota(R) \mid Z^\top = Z\} \simeq (\mathrm{Sym}^2 \iota \to R)$; and
   `Matrix.sym2EntryLinearMap`, `Matrix.symmMatrixOfSym2LinearMap` bundle the linear retraction.
3. **Unscaled generic symmetric matrices (`\label{def:mvpoly-generic-sym-matrix}`,
   `\label{prop:mvpoly-generic-sym-det}`)**: `Matrix.genericSymMatrix ι R` is the unscaled matrix
   $(X_{\{i,j\}})_{i,j}$ over any `[CommSemiring R]` (unlike the $1/2$-scaled quadratic-form matrix
   in `PaperLib.AlgebraicGeometry.ModuliCurveK3.RankFourIdeal`), with base-change/renaming
   functoriality, determinant homogeneity of degree $|\iota|$, diagonal-monomial coefficient $1$,
   nonvanishing, and exact total degree $|\iota|$ over any nontrivial commutative ring.
4. **Evaluation, upper-triangular isomorphism, and universal quotient presentation
   (`\label{def:mvpoly-eval-sym-matrix}`, `\label{thm:mvpoly-eval-sym-matrix}`,
   `\label{thm:mvpoly-symmetrize-quotient}`)**: `MvPolynomial.evalSymMatrix`,
   `MvPolynomial.symMatrixPolyEquivUpperTriangular`, `MvPolynomial.symmetrizeMatrixPoly`,
   `MvPolynomial.symMatrixRelIdeal`, `MvPolynomial.ker_symmetrizeMatrixPoly`, and
   `MvPolynomial.symMatrixQuotEquiv`.
5. **Low-dimensional determinant formulas and sharpness counterexamples
   (`\label{prop:mvpoly-generic-sym-det-small}`, `\label{rem:mvpoly-generic-sym-witnesses}`)**:
   explicit determinant formulas for `Fin 1`, `Fin 2`, `Fin 3`, exact `Fin 2` monomial support,
   and non-symmetric `[Nontrivial]` counterexamples showing `Z.IsSymm` cannot be dropped.

## Main declarations

* `Sym2.sortEquiv_mk`, `Sym2.sortEquiv_mk_diag`, `Sym2.sortEquiv_mk_of_le`,
  `Sym2.inf_eq_sup_iff_isDiag`, `Sym2.card_upperTriangular`.
* `Matrix.sym2Entry`, `Matrix.sym2EntryLinearMap`, `Matrix.symmMatrixOfSym2`,
  `Matrix.symmMatrixOfSym2LinearMap`, `Matrix.symmEquivSym2`,
  `Matrix.isSymm_iff_exists_symmMatrixOfSym2`, `Matrix.symmMatrixOfSym2_injective`.
* `Matrix.genericSymMatrix`, `Matrix.isHomogeneous_det_genericSymMatrix`,
  `Matrix.coeff_diag_det_genericSymMatrix`, `Matrix.det_genericSymMatrix_ne_zero`,
  `Matrix.totalDegree_det_genericSymMatrix`.
* `MvPolynomial.evalSymMatrix`, `MvPolynomial.mapMatrix_evalSymMatrix_genericSymMatrix`,
  `MvPolynomial.evalSymMatrix_trace_genericSymMatrix`,
  `MvPolynomial.evalSymMatrix_det_genericSymMatrix`,
  `MvPolynomial.evalSymMatrix_det_submatrix_genericSymMatrix`.
* `MvPolynomial.symMatrixPolyEquivUpperTriangular`,
  `MvPolynomial.eval_symMatrixPolyEquivUpperTriangular`,
  `MvPolynomial.evalSymMatrix_eq_eval_upperTriangular`.
* `MvPolynomial.symmetrizeMatrixPoly`, `MvPolynomial.symmetrizeMatrixPoly_surjective`,
  `MvPolynomial.evalSymMatrix_symmetrizeMatrixPoly`, `MvPolynomial.symMatrixRelIdeal`,
  `MvPolynomial.ker_symmetrizeMatrixPoly`, `MvPolynomial.symMatrixQuotEquiv`.
* `Matrix.det_genericSymMatrix_fin_one`, `Matrix.det_genericSymMatrix_fin_two`,
  `Matrix.det_genericSymMatrix_fin_three`, `Matrix.support_det_genericSymMatrix_fin_two`,
  `Matrix.exists_not_isSymm_evalSymMatrix_ne_entry`,
  `Matrix.exists_not_isSymm_evalSymMatrix_det_ne`.
-/

@[expose] public section

/-! ### `Sym2` upper-triangular order lemmas -/

namespace Sym2

variable {ι : Type*} [LinearOrder ι]

@[grind =] lemma sortEquiv_mk (i j : ι) :
    Sym2.sortEquiv s(i, j) = ⟨(min i j, max i j), min_le_max⟩ := rfl

@[simp, grind =] lemma sortEquiv_mk_diag (i : ι) :
    Sym2.sortEquiv s(i, i) = ⟨(i, i), le_rfl⟩ := by ext <;> simp

@[grind =] lemma sortEquiv_mk_of_le {i j : ι} (hij : i ≤ j) :
    Sym2.sortEquiv s(i, j) = ⟨(i, j), hij⟩ := by ext <;> simp [hij]

@[grind =] lemma sortEquiv_mk_of_ge {i j : ι} (hji : j ≤ i) :
    Sym2.sortEquiv s(i, j) = ⟨(j, i), hji⟩ := by ext <;> simp [hji]

@[simp, grind =]
lemma inf_eq_sup_iff_isDiag (s : Sym2 ι) : s.inf = s.sup ↔ s.IsDiag := by
  induction s using Sym2.ind with
  | _ i j =>
    rw [Sym2.inf_mk, Sym2.sup_mk, Sym2.mk_isDiag_iff]
    rcases le_total i j with hij | hji
    · simp [inf_eq_left.mpr hij, sup_eq_right.mpr hij]
    · simp [inf_eq_right.mpr hji, sup_eq_left.mpr hji, eq_comm]

/-- For any finite linearly ordered index type `ι`, the number of on-or-above-diagonal pairs
`(i, j)` with `i ≤ j` is `|ι| * (|ι| + 1) / 2`. -/
theorem card_upperTriangular [Fintype ι] :
    Fintype.card {p : ι × ι // p.1 ≤ p.2} = Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  classical
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := ι)), Sym2.card, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

end Sym2

/-! ### `Sym2`–Matrix correspondence -/

namespace Matrix

section Sym2Entry

variable {ι : Type*} [LinearOrder ι] {R : Type*}

/-- Canonical extraction of upper-triangular entries of `Z : Matrix ι ι R`, sending `s(i, j)` to
`Z (min i j) (max i j)` via `Sym2.lift`. -/
def sym2Entry (Z : Matrix ι ι R) (s : Sym2 ι) : R :=
  Sym2.lift ⟨fun i j ↦ Z (min i j) (max i j), fun i j ↦ by
    dsimp only; rw [min_comm, max_comm]⟩ s

lemma sym2Entry_def (Z : Matrix ι ι R) (s : Sym2 ι) :
    Z.sym2Entry s = Sym2.lift ⟨fun i j ↦ Z (min i j) (max i j), fun i j ↦ by
      dsimp only; rw [min_comm, max_comm]⟩ s := rfl

lemma sym2Entry_eq_sortEquiv (Z : Matrix ι ι R) (s : Sym2 ι) :
    Z.sym2Entry s = Z (Sym2.sortEquiv s).1.1 (Sym2.sortEquiv s).1.2 := by
  induction s using Sym2.ind with | _ i j => rfl

@[grind =] lemma sym2Entry_mk (Z : Matrix ι ι R) (i j : ι) :
    Z.sym2Entry s(i, j) = Z (min i j) (max i j) := rfl

@[simp, grind =] lemma sym2Entry_diag (Z : Matrix ι ι R) (i : ι) :
    Z.sym2Entry s(i, i) = Z i i := by simp [sym2Entry_mk]

@[grind =] lemma sym2Entry_mk_of_le (Z : Matrix ι ι R) {i j : ι} (hij : i ≤ j) :
    Z.sym2Entry s(i, j) = Z i j := by rw [sym2Entry_mk, min_eq_left hij, max_eq_right hij]

@[grind =] lemma sym2Entry_mk_of_ge (Z : Matrix ι ι R) {i j : ι} (hji : j ≤ i) :
    Z.sym2Entry s(i, j) = Z j i := by rw [sym2Entry_mk, min_eq_right hji, max_eq_left hji]

@[simp, grind =]
lemma sym2Entry_mk_of_isSymm {Z : Matrix ι ι R} (hZ : Z.IsSymm) (i j : ι) :
    Z.sym2Entry s(i, j) = Z i j := by
  rcases le_total i j with hij | hji
  · exact sym2Entry_mk_of_le Z hij
  · rw [sym2Entry_mk_of_ge Z hji, hZ.apply i j]

@[simp, grind =] lemma sym2Entry_zero [Zero R] : (0 : Matrix ι ι R).sym2Entry = 0 := by
  ext s; induction s using Sym2.ind with | _ i j => rfl

@[simp, grind =] lemma sym2Entry_add [Add R] (Z₁ Z₂ : Matrix ι ι R) :
    (Z₁ + Z₂).sym2Entry = Z₁.sym2Entry + Z₂.sym2Entry := by
  ext s; induction s using Sym2.ind with | _ i j => rfl

@[simp, grind =] lemma sym2Entry_neg [Neg R] (Z : Matrix ι ι R) :
    (-Z).sym2Entry = -Z.sym2Entry := by
  ext s; induction s using Sym2.ind with | _ i j => rfl

@[simp, grind =] lemma sym2Entry_sub [Sub R] (Z₁ Z₂ : Matrix ι ι R) :
    (Z₁ - Z₂).sym2Entry = Z₁.sym2Entry - Z₂.sym2Entry := by
  ext s; induction s using Sym2.ind with | _ i j => rfl

@[simp, grind =] lemma sym2Entry_smul {α : Type*} [SMul α R] (c : α) (Z : Matrix ι ι R) :
    (c • Z).sym2Entry = c • Z.sym2Entry := by
  ext s; induction s using Sym2.ind with | _ i j => rfl

@[simp, grind =] lemma sym2Entry_map {S : Type*} (Z : Matrix ι ι R) (f : R → S) :
    (Z.map f).sym2Entry = f ∘ Z.sym2Entry := by
  ext s; induction s using Sym2.ind with | _ i j => rfl

lemma sym2Entry_submatrix_mono {κ : Type*} [LinearOrder κ] (Z : Matrix ι ι R) {f : κ → ι}
    (hf : Monotone f) (s : Sym2 κ) :
    (Z.submatrix f f).sym2Entry s = Z.sym2Entry (Sym2.map f s) := by
  induction s using Sym2.ind with
  | _ i j =>
    rw [Sym2.map_mk, sym2Entry_mk, sym2Entry_mk, Matrix.submatrix_apply, hf.map_min, hf.map_max]

/-- Two symmetric matrices are equal iff they have the same `Sym2` upper-triangular entries. -/
theorem sym2Entry_eq_iff_of_isSymm {Z₁ Z₂ : Matrix ι ι R} (hZ₁ : Z₁.IsSymm) (hZ₂ : Z₂.IsSymm) :
    Z₁.sym2Entry = Z₂.sym2Entry ↔ Z₁ = Z₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext i j
  rw [← sym2Entry_mk_of_isSymm hZ₁ i j, ← sym2Entry_mk_of_isSymm hZ₂ i j, h]

end Sym2Entry

/-- `Matrix.sym2Entry` bundled as an `R`-linear map `Matrix ι ι M →ₗ[R] (Sym2 ι → M)`. -/
def sym2EntryLinearMap (ι R M : Type*) [LinearOrder ι] [Semiring R] [AddCommMonoid M]
    [Module R M] : Matrix ι ι M →ₗ[R] (Sym2 ι → M) where
  toFun := Matrix.sym2Entry
  map_add' := sym2Entry_add
  map_smul' := sym2Entry_smul

@[simp, grind =]
lemma sym2EntryLinearMap_apply {ι R M : Type*} [LinearOrder ι] [Semiring R] [AddCommMonoid M]
    [Module R M] (Z : Matrix ι ι M) (s : Sym2 ι) :
    sym2EntryLinearMap ι R M Z s = Z.sym2Entry s := rfl

section SymmMatrixOfSym2

variable {ι R : Type*}

/-- Reconstruction of a symmetric `ι × ι` matrix over `R` from a function `Sym2 ι → R`. Does not
require any order on `ι`. -/
def symmMatrixOfSym2 (z : Sym2 ι → R) : Matrix ι ι R := Matrix.of fun i j ↦ z s(i, j)

lemma symmMatrixOfSym2_def (z : Sym2 ι → R) :
    symmMatrixOfSym2 z = Matrix.of fun i j ↦ z s(i, j) := rfl

@[simp, grind =] lemma symmMatrixOfSym2_apply (z : Sym2 ι → R) (i j : ι) :
    symmMatrixOfSym2 z i j = z s(i, j) := rfl

/-- Every matrix constructed by `Matrix.symmMatrixOfSym2` is symmetric. -/
@[simp] theorem isSymm_symmMatrixOfSym2 (z : Sym2 ι → R) : (symmMatrixOfSym2 z).IsSymm := by
  ext i j; simp [Sym2.eq_swap]

@[simp, grind =] lemma transpose_symmMatrixOfSym2 (z : Sym2 ι → R) :
    (symmMatrixOfSym2 z)ᵀ = symmMatrixOfSym2 z := (isSymm_symmMatrixOfSym2 z).eq

@[simp, grind =]
lemma sym2Entry_symmMatrixOfSym2 [LinearOrder ι] (z : Sym2 ι → R) :
    (symmMatrixOfSym2 z).sym2Entry = z := by
  ext s; induction s using Sym2.ind with
  | _ i j => exact sym2Entry_mk_of_isSymm (isSymm_symmMatrixOfSym2 z) i j

@[simp, grind =]
lemma symmMatrixOfSym2_sym2Entry_of_isSymm [LinearOrder ι] {Z : Matrix ι ι R} (hZ : Z.IsSymm) :
    symmMatrixOfSym2 Z.sym2Entry = Z := by
  ext i j; rw [symmMatrixOfSym2_apply, sym2Entry_mk_of_isSymm hZ]

@[simp, grind =] lemma symmMatrixOfSym2_zero [Zero R] :
    symmMatrixOfSym2 (0 : Sym2 ι → R) = 0 := rfl

@[simp, grind =] lemma symmMatrixOfSym2_add [Add R] (z₁ z₂ : Sym2 ι → R) :
    symmMatrixOfSym2 (z₁ + z₂) = symmMatrixOfSym2 z₁ + symmMatrixOfSym2 z₂ := rfl

@[simp, grind =] lemma symmMatrixOfSym2_neg [Neg R] (z : Sym2 ι → R) :
    symmMatrixOfSym2 (-z) = -symmMatrixOfSym2 z := rfl

@[simp, grind =] lemma symmMatrixOfSym2_sub [Sub R] (z₁ z₂ : Sym2 ι → R) :
    symmMatrixOfSym2 (z₁ - z₂) = symmMatrixOfSym2 z₁ - symmMatrixOfSym2 z₂ := rfl

@[simp, grind =] lemma symmMatrixOfSym2_smul {α : Type*} [SMul α R] (c : α) (z : Sym2 ι → R) :
    symmMatrixOfSym2 (c • z) = c • symmMatrixOfSym2 z := rfl

@[simp, grind =] lemma symmMatrixOfSym2_map {S : Type*} (z : Sym2 ι → R) (f : R → S) :
    (symmMatrixOfSym2 z).map f = symmMatrixOfSym2 (f ∘ z) := rfl

@[simp, grind =] lemma symmMatrixOfSym2_submatrix {κ : Type*} (z : Sym2 ι → R) (f : κ → ι) :
    (symmMatrixOfSym2 z).submatrix f f = symmMatrixOfSym2 (z ∘ Sym2.map f) := by ext i j; simp

/-- `Matrix.symmMatrixOfSym2` is injective (without requiring any order on `ι`). -/
theorem symmMatrixOfSym2_injective :
    Function.Injective (symmMatrixOfSym2 (ι := ι) (R := R)) := by
  intro z₁ z₂ h; ext s; induction s using Sym2.ind with
  | _ i j => exact congr_fun (congr_fun h i) j

@[simp, grind =] lemma symmMatrixOfSym2_eq_iff {z₁ z₂ : Sym2 ι → R} :
    symmMatrixOfSym2 z₁ = symmMatrixOfSym2 z₂ ↔ z₁ = z₂ :=
  symmMatrixOfSym2_injective.eq_iff

/-- A matrix is symmetric iff it lies in the range of `Matrix.symmMatrixOfSym2`. -/
theorem isSymm_iff_exists_symmMatrixOfSym2 {Z : Matrix ι ι R} :
    Z.IsSymm ↔ ∃ z : Sym2 ι → R, symmMatrixOfSym2 z = Z := by
  refine ⟨fun hZ ↦ ⟨Sym2.lift ⟨fun i j ↦ Z i j, fun i j ↦ hZ.apply j i⟩, ?_⟩, ?_⟩
  · ext i j; rfl
  · rintro ⟨z, rfl⟩; exact isSymm_symmMatrixOfSym2 z

/-- Canonical order-free bijection between symmetric `ι × ι` matrices over `R` and functions
`Sym2 ι → R`. -/
def symmEquivSym2 (ι R : Type*) : {Z : Matrix ι ι R // Z.IsSymm} ≃ (Sym2 ι → R) where
  toFun Z := Sym2.lift ⟨fun i j ↦ Z.1 i j, fun i j ↦ Z.2.apply j i⟩
  invFun z := ⟨symmMatrixOfSym2 z, isSymm_symmMatrixOfSym2 z⟩
  left_inv Z := Subtype.ext <| by ext i j; rfl
  right_inv z := by ext s; induction s using Sym2.ind with | _ i j => rfl

@[simp, grind =] lemma symmEquivSym2_apply_mk (Z : {Z : Matrix ι ι R // Z.IsSymm}) (i j : ι) :
    symmEquivSym2 ι R Z s(i, j) = Z.1 i j := rfl

@[simp, grind =] lemma symmEquivSym2_symm_apply (z : Sym2 ι → R) :
    ((symmEquivSym2 ι R).symm z : Matrix ι ι R) = symmMatrixOfSym2 z := rfl

lemma symmEquivSym2_eq_sym2Entry [LinearOrder ι] (Z : {Z : Matrix ι ι R // Z.IsSymm}) :
    symmEquivSym2 ι R Z = Z.1.sym2Entry := by
  ext s; induction s using Sym2.ind with | _ i j => exact (sym2Entry_mk_of_isSymm Z.2 i j).symm

end SymmMatrixOfSym2

/-- `Matrix.symmMatrixOfSym2` bundled as an `R`-linear map `(Sym2 ι → M) →ₗ[R] Matrix ι ι M`. -/
def symmMatrixOfSym2LinearMap (ι R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    (Sym2 ι → M) →ₗ[R] Matrix ι ι M where
  toFun := symmMatrixOfSym2
  map_add' := symmMatrixOfSym2_add
  map_smul' := symmMatrixOfSym2_smul

@[simp, grind =] lemma symmMatrixOfSym2LinearMap_apply {ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (z : Sym2 ι → M) (i j : ι) :
    symmMatrixOfSym2LinearMap ι R M z i j = z s(i, j) := rfl

@[simp] lemma sym2EntryLinearMap_comp_symmMatrixOfSym2LinearMap {ι R M : Type*} [LinearOrder ι]
    [Semiring R] [AddCommMonoid M] [Module R M] :
    (sym2EntryLinearMap ι R M).comp (symmMatrixOfSym2LinearMap ι R M) = LinearMap.id := by
  ext z s; exact congr_fun (sym2Entry_symmMatrixOfSym2 z) s

/-! ### Generic unscaled symmetric matrix -/

section GenericSymMatrix

variable {ι κ R S : Type*}

/-- The unscaled generic symmetric matrix over a commutative semiring `R` indexed by `ι`,
with `(i, j)`-entry equal to `MvPolynomial.X s(i, j)`.

Unlike the `1/2`-scaled quadratic-form matrix over fields in
`PaperLib.AlgebraicGeometry.ModuliCurveK3.RankFourIdeal`, this construction works over any
`[CommSemiring R]` and any index type `ι` with unscaled off-diagonal entries `X s(i, j)`. -/
noncomputable def genericSymMatrix (ι R : Type*) [CommSemiring R] :
    Matrix ι ι (MvPolynomial (Sym2 ι) R) :=
  symmMatrixOfSym2 (MvPolynomial.X (R := R))

lemma genericSymMatrix_def (ι R : Type*) [CommSemiring R] :
    genericSymMatrix ι R = Matrix.of fun i j ↦ MvPolynomial.X s(i, j) := rfl

@[simp, grind =] lemma genericSymMatrix_apply [CommSemiring R] (i j : ι) :
    genericSymMatrix ι R i j = MvPolynomial.X s(i, j) := rfl

/-- The generic symmetric matrix is symmetric. -/
@[simp] theorem isSymm_genericSymMatrix (ι R : Type*) [CommSemiring R] :
    (genericSymMatrix ι R).IsSymm := isSymm_symmMatrixOfSym2 _

@[simp, grind =] lemma transpose_genericSymMatrix (ι R : Type*) [CommSemiring R] :
    (genericSymMatrix ι R)ᵀ = genericSymMatrix ι R := (isSymm_genericSymMatrix ι R).eq

@[simp, grind =] lemma sym2Entry_genericSymMatrix [LinearOrder ι] [CommSemiring R] :
    (genericSymMatrix ι R).sym2Entry = MvPolynomial.X := sym2Entry_symmMatrixOfSym2 _

@[simp, grind =] lemma genericSymMatrix_map [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    (genericSymMatrix ι R).map (MvPolynomial.map f) = genericSymMatrix ι S := by ext i j; simp

lemma genericSymMatrix_map_rename [CommSemiring R] (e : ι → κ) :
    (genericSymMatrix ι R).map (MvPolynomial.rename (Sym2.map e)) =
      (genericSymMatrix κ R).submatrix e e := by ext i j; simp

@[simp, grind =] lemma genericSymMatrix_map_eval [CommSemiring R] (z : Sym2 ι → R) :
    (genericSymMatrix ι R).map (MvPolynomial.eval z) = symmMatrixOfSym2 z := by ext i j; simp

/-- Every entry of `Matrix.genericSymMatrix` is homogeneous of degree `1`. -/
theorem isHomogeneous_genericSymMatrix_apply [CommSemiring R] (i j : ι) :
    (genericSymMatrix ι R i j).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X R s(i, j)

/- Not tagged `@[simp]` so `MvPolynomial.evalSymMatrix_trace_genericSymMatrix` stays in `simpNF`. -/
@[grind =] lemma trace_genericSymMatrix [Fintype ι] [CommSemiring R] :
    (genericSymMatrix ι R).trace = ∑ i : ι, MvPolynomial.X s(i, i) := rfl

/-- The determinant of the generic symmetric `ι × ι` matrix is homogeneous of degree `|ι|`. -/
theorem isHomogeneous_det_genericSymMatrix [Fintype ι] [DecidableEq ι] [CommRing R] :
    (genericSymMatrix ι R).det.IsHomogeneous (Fintype.card ι) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hprod : (∏ i : ι, genericSymMatrix ι R (σ i) i).IsHomogeneous (Fintype.card ι) := by
    simpa [Finset.sum_const, Finset.card_univ] using
      MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ genericSymMatrix ι R (σ i) i)
        (fun _ ↦ 1) (fun i _ ↦ isHomogeneous_genericSymMatrix_apply (σ i) i)
  have hsign : (Equiv.Perm.sign σ : ℤ) • (∏ i : ι, genericSymMatrix ι R (σ i) i) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ i : ι, genericSymMatrix ι R (σ i) i := by rw [zsmul_eq_mul, map_intCast]
  rw [Units.smul_def, hsign]
  simpa using (MvPolynomial.isHomogeneous_C (σ := Sym2 ι) ((Equiv.Perm.sign σ : ℤ) : R)).mul hprod

/-- In the determinant of `Matrix.genericSymMatrix ι R`, the diagonal product monomial
`∏ i, X s(i, i)` occurs with coefficient `1`. -/
theorem coeff_diag_det_genericSymMatrix [Fintype ι] [DecidableEq ι] [CommRing R] :
    (genericSymMatrix ι R).det.coeff (∑ i : ι, Finsupp.single s(i, i) 1) = 1 := by
  classical
  have hprod : ∀ (s : Finset ι) (σ : Equiv.Perm ι),
      (∏ i ∈ s, (MvPolynomial.X s(σ i, i) : MvPolynomial (Sym2 ι) R)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single s(σ i, i) 1) (1 : R) := by
    intro s σ
    induction s using Finset.induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      change MvPolynomial.monomial (Finsupp.single s(σ a, a) 1) (1 : R) * _ = _
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
  rw [Matrix.det_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · rw [Equiv.Perm.sign_one, one_smul]
    simp only [genericSymMatrix_apply, Equiv.Perm.coe_one, id_eq]
    have h1 := hprod Finset.univ (1 : Equiv.Perm ι)
    simp only [Equiv.Perm.coe_one, id_eq] at h1
    rw [h1, MvPolynomial.coeff_monomial]; simp
  · intro σ _ hσ
    have hterm : (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, genericSymMatrix ι R (σ i) i =
        MvPolynomial.monomial (∑ i : ι, Finsupp.single s(σ i, i) 1)
          ((Equiv.Perm.sign σ : ℤ) : R) := by
      simp only [genericSymMatrix_apply, hprod Finset.univ σ, zsmul_eq_mul]
      rw [← map_intCast (MvPolynomial.C (σ := Sym2 ι) (R := R)),
        MvPolynomial.C_mul_monomial, mul_one]
    rw [Units.smul_def, hterm, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq; exfalso; apply hσ; ext i
    have hpos : 0 < (∑ j : ι, Finsupp.single s(σ j, j) 1) s(σ i, i) := by
      change 0 < Finsupp.applyAddHom s(σ i, i) (∑ j : ι, Finsupp.single s(σ j, j) 1)
      rw [map_sum]
      exact Finset.sum_pos' (fun j _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp⟩
    rw [heq] at hpos
    change 0 < Finsupp.applyAddHom s(σ i, i) (∑ j : ι, Finsupp.single s(j, j) 1) at hpos
    rw [map_sum] at hpos
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
    have hdiag : s(σ i, i) = s(j, j) := by
      by_contra hne
      rw [Finsupp.applyAddHom_apply, Finsupp.single_eq_of_ne hne] at hj; exact hj rfl
    rcases Sym2.eq_iff.mp hdiag with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- Over any nontrivial commutative ring, the determinant of `genericSymMatrix` is nonzero. -/
theorem det_genericSymMatrix_ne_zero [Fintype ι] [DecidableEq ι] [CommRing R] [Nontrivial R] :
    (genericSymMatrix ι R).det ≠ 0 := by
  intro h0
  have h1 := coeff_diag_det_genericSymMatrix (ι := ι) (R := R)
  rw [h0] at h1; simp at h1

/-- Over any nontrivial commutative ring, the generic symmetric determinant has total degree
`|ι|`. -/
theorem totalDegree_det_genericSymMatrix [Fintype ι] [DecidableEq ι] [CommRing R] [Nontrivial R] :
    (genericSymMatrix ι R).det.totalDegree = Fintype.card ι :=
  isHomogeneous_det_genericSymMatrix.totalDegree det_genericSymMatrix_ne_zero

end GenericSymMatrix

end Matrix

/-! ### Evaluation, upper-triangular isomorphism, and symmetrization -/

namespace MvPolynomial

section EvalSymMatrix

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommSemiring R]

/-- Evaluation `R`-algebra homomorphism `MvPolynomial (Sym2 ι) R →ₐ[R] R` sending `X s(i, j)` to
the upper-triangular entry `Z (min i j) (max i j)` of `Z : Matrix ι ι R`. -/
noncomputable def evalSymMatrix (Z : Matrix ι ι R) : MvPolynomial (Sym2 ι) R →ₐ[R] R :=
  MvPolynomial.aeval Z.sym2Entry

lemma evalSymMatrix_def (Z : Matrix ι ι R) :
    evalSymMatrix Z = MvPolynomial.aeval Z.sym2Entry := rfl

lemma evalSymMatrix_eq_eval (Z : Matrix ι ι R) (f : MvPolynomial (Sym2 ι) R) :
    evalSymMatrix Z f = MvPolynomial.eval Z.sym2Entry f := rfl

/- `MvPolynomial.algHom_C` already provides the `@[simp]` reduction on any `AlgHom`, so
`evalSymMatrix_C` carries `@[grind =]` without `@[simp]` to preserve `simpNF`. -/
@[grind =] lemma evalSymMatrix_C (Z : Matrix ι ι R) (c : R) :
    evalSymMatrix Z (C c) = c := by simp [evalSymMatrix]

@[simp, grind =] lemma evalSymMatrix_X (Z : Matrix ι ι R) (s : Sym2 ι) :
    evalSymMatrix Z (X s) = Z.sym2Entry s := aeval_X Z.sym2Entry s

@[grind =] lemma evalSymMatrix_X_diag (Z : Matrix ι ι R) (i : ι) :
    evalSymMatrix Z (X s(i, i)) = Z i i := by simp

@[grind =] lemma evalSymMatrix_X_of_le (Z : Matrix ι ι R) {i j : ι} (hij : i ≤ j) :
    evalSymMatrix Z (X s(i, j)) = Z i j := by
  rw [evalSymMatrix_X, Matrix.sym2Entry_mk_of_le Z hij]

@[grind =] lemma evalSymMatrix_X_of_isSymm {Z : Matrix ι ι R} (hZ : Z.IsSymm) (i j : ι) :
    evalSymMatrix Z (X s(i, j)) = Z i j := by simp [hZ]

@[simp, grind =] lemma evalSymMatrix_symmMatrixOfSym2 (z : Sym2 ι → R)
    (f : MvPolynomial (Sym2 ι) R) :
    evalSymMatrix (Matrix.symmMatrixOfSym2 z) f = MvPolynomial.eval z f := by
  rw [evalSymMatrix_eq_eval, Matrix.sym2Entry_symmMatrixOfSym2]

@[simp, grind =] lemma evalSymMatrix_monomial (Z : Matrix ι ι R) (d : Sym2 ι →₀ ℕ) (c : R) :
    evalSymMatrix Z (monomial d c) = c * d.prod fun s k ↦ Z.sym2Entry s ^ k := by
  rw [evalSymMatrix_eq_eval, eval_monomial]

/-- Compatibility of `MvPolynomial.evalSymMatrix` with coefficient base change. -/
theorem evalSymMatrix_map {S : Type*} [CommSemiring S] (φ : R →+* S) (Z : Matrix ι ι R)
    (f : MvPolynomial (Sym2 ι) R) :
    evalSymMatrix (Z.map φ) (map φ f) = φ (evalSymMatrix Z f) := by
  rw [evalSymMatrix_eq_eval, evalSymMatrix_eq_eval, eval_map, Matrix.sym2Entry_map]
  simpa using (eval₂_comp_left φ (RingHom.id R) Z.sym2Entry f).symm

lemma map_evalSymMatrix_genericSymMatrix (Z : Matrix ι ι R) :
    (Matrix.genericSymMatrix ι R).map (evalSymMatrix Z) =
      Matrix.symmMatrixOfSym2 Z.sym2Entry := by ext i j; simp

/-- For any symmetric matrix `Z`, applying `MvPolynomial.evalSymMatrix Z` entrywise to
`Matrix.genericSymMatrix ι R` recovers `Z`. -/
@[simp, grind =]
theorem mapMatrix_evalSymMatrix_genericSymMatrix {Z : Matrix ι ι R} (hZ : Z.IsSymm) :
    (Matrix.genericSymMatrix ι R).map (evalSymMatrix Z) = Z := by
  rw [map_evalSymMatrix_genericSymMatrix, Matrix.symmMatrixOfSym2_sym2Entry_of_isSymm hZ]

/-- Evaluating the trace of `Matrix.genericSymMatrix ι R` at any matrix `Z` yields `Z.trace`. -/
@[simp, grind =]
theorem evalSymMatrix_trace_genericSymMatrix [Fintype ι] (Z : Matrix ι ι R) :
    evalSymMatrix Z (Matrix.genericSymMatrix ι R).trace = Z.trace := by simp [Matrix.trace]

/-- Two symmetric matrices determine the same evaluation algebra homomorphism iff they are equal. -/
theorem evalSymMatrix_eq_iff_of_isSymm {Z₁ Z₂ : Matrix ι ι R} (hZ₁ : Z₁.IsSymm) (hZ₂ : Z₂.IsSymm) :
    evalSymMatrix Z₁ = evalSymMatrix Z₂ ↔ Z₁ = Z₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext i j; simpa [hZ₁, hZ₂] using AlgHom.congr_fun h (X s(i, j))

end EvalSymMatrix

section EvalSymMatrixDet

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- At any symmetric matrix `Z`, `MvPolynomial.evalSymMatrix Z` sends the generic symmetric
determinant `(Matrix.genericSymMatrix ι R).det` to `Z.det`. -/
@[simp, grind =]
theorem evalSymMatrix_det_genericSymMatrix [Fintype ι] [DecidableEq ι] {Z : Matrix ι ι R}
    (hZ : Z.IsSymm) : evalSymMatrix Z (Matrix.genericSymMatrix ι R).det = Z.det := by
  change (evalSymMatrix Z).toRingHom (Matrix.genericSymMatrix ι R).det = Z.det
  rw [RingHom.map_det]
  exact congr_arg Matrix.det (mapMatrix_evalSymMatrix_genericSymMatrix hZ)

/-- At any symmetric matrix `Z`, `MvPolynomial.evalSymMatrix Z` sends any minor
`((Matrix.genericSymMatrix ι R).submatrix r c).det` to `(Z.submatrix r c).det`. -/
theorem evalSymMatrix_det_submatrix_genericSymMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Z : Matrix ι ι R} (hZ : Z.IsSymm) (r c : κ → ι) :
    evalSymMatrix Z ((Matrix.genericSymMatrix ι R).submatrix r c).det = (Z.submatrix r c).det := by
  change (evalSymMatrix Z).toRingHom ((Matrix.genericSymMatrix ι R).submatrix r c).det = _
  rw [RingHom.map_det]; congr 1; ext i j; simp [hZ]

end EvalSymMatrixDet

section UpperTriangularEquiv

variable (ι : Type*) [LinearOrder ι] (R : Type*) [CommSemiring R]

/-- Canonical `R`-algebra isomorphism identifying symmetric matrix polynomials
`MvPolynomial (Sym2 ι) R` with polynomials in the upper-triangular variables
`{p : ι × ι // p.1 ≤ p.2}`, induced by `Sym2.sortEquiv`. -/
noncomputable def symMatrixPolyEquivUpperTriangular :
    MvPolynomial (Sym2 ι) R ≃ₐ[R] MvPolynomial {p : ι × ι // p.1 ≤ p.2} R :=
  MvPolynomial.renameEquiv R Sym2.sortEquiv

lemma symMatrixPolyEquivUpperTriangular_def :
    symMatrixPolyEquivUpperTriangular ι R = MvPolynomial.renameEquiv R Sym2.sortEquiv := rfl

variable {ι R}

@[simp, grind =] lemma symMatrixPolyEquivUpperTriangular_X (s : Sym2 ι) :
    symMatrixPolyEquivUpperTriangular ι R (X s) = X (Sym2.sortEquiv s) := by
  simp [symMatrixPolyEquivUpperTriangular]

@[simp, grind =] lemma symMatrixPolyEquivUpperTriangular_symm_X (p : {p : ι × ι // p.1 ≤ p.2}) :
    (symMatrixPolyEquivUpperTriangular ι R).symm (X p) = X s(p.1.1, p.1.2) := by
  simp [symMatrixPolyEquivUpperTriangular]

/-- Evaluating `symMatrixPolyEquivUpperTriangular ι R f` at an upper-triangular tuple `w` agrees
with evaluating `f` at `s ↦ w (Sym2.sortEquiv s)`. -/
theorem eval_symMatrixPolyEquivUpperTriangular (w : {p : ι × ι // p.1 ≤ p.2} → R)
    (f : MvPolynomial (Sym2 ι) R) :
    eval w (symMatrixPolyEquivUpperTriangular ι R f) =
      eval (fun s ↦ w (Sym2.sortEquiv s)) f :=
  eval_rename (k := Sym2.sortEquiv) w f

/-- Compatibility of `MvPolynomial.evalSymMatrix` with `symMatrixPolyEquivUpperTriangular`. -/
theorem evalSymMatrix_eq_eval_upperTriangular (Z : Matrix ι ι R)
    (f : MvPolynomial (Sym2 ι) R) :
    evalSymMatrix Z f =
      eval (fun p : {p : ι × ι // p.1 ≤ p.2} ↦ Z p.1.1 p.1.2)
        (symMatrixPolyEquivUpperTriangular ι R f) := by
  rw [evalSymMatrix_eq_eval, eval_symMatrixPolyEquivUpperTriangular]
  have hfun : Z.sym2Entry = fun s ↦ Z (Sym2.sortEquiv s).1.1 (Sym2.sortEquiv s).1.2 :=
    funext fun s ↦ Matrix.sym2Entry_eq_sortEquiv Z s
  rw [hfun]

/-- `symMatrixPolyEquivUpperTriangular` preserves and reflects homogeneity of degree `d`. -/
theorem isHomogeneous_symMatrixPolyEquivUpperTriangular_iff {f : MvPolynomial (Sym2 ι) R} {d : ℕ} :
    (symMatrixPolyEquivUpperTriangular ι R f).IsHomogeneous d ↔ f.IsHomogeneous d :=
  IsHomogeneous.rename_isHomogeneous_iff (Sym2.sortEquiv (α := ι)).injective

/-- `symMatrixPolyEquivUpperTriangular` preserves total degree. -/
theorem totalDegree_symMatrixPolyEquivUpperTriangular (f : MvPolynomial (Sym2 ι) R) :
    (symMatrixPolyEquivUpperTriangular ι R f).totalDegree = f.totalDegree := by
  apply le_antisymm (totalDegree_rename_le _ f)
  simpa [symMatrixPolyEquivUpperTriangular] using
    totalDegree_rename_le (Sym2.sortEquiv (α := ι)).symm (symMatrixPolyEquivUpperTriangular ι R f)

end UpperTriangularEquiv

section SymmetrizeMatrixPoly

variable (ι R : Type*) [CommSemiring R]

/-- Restriction `R`-algebra homomorphism `X (i, j) ↦ X s(i, j)` sending polynomials in all matrix
entries `ι × ι` to symmetric matrix polynomials in `Sym2 ι`. -/
noncomputable def symmetrizeMatrixPoly :
    MvPolynomial (ι × ι) R →ₐ[R] MvPolynomial (Sym2 ι) R :=
  MvPolynomial.rename fun p : ι × ι ↦ s(p.1, p.2)

lemma symmetrizeMatrixPoly_def :
    symmetrizeMatrixPoly ι R = MvPolynomial.rename fun p : ι × ι ↦ s(p.1, p.2) := rfl

lemma symmetrizeMatrixPoly_eq_aeval :
    symmetrizeMatrixPoly ι R =
      MvPolynomial.aeval (R := R) fun p : ι × ι ↦ (X s(p.1, p.2) : MvPolynomial (Sym2 ι) R) :=
  rename_eq_aeval _

/- `MvPolynomial.algHom_C` already provides the `@[simp]` reduction on any `AlgHom`, so
`symmetrizeMatrixPoly_C` carries `@[grind =]` without `@[simp]` to preserve `simpNF`. -/
@[grind =] lemma symmetrizeMatrixPoly_C (c : R) : symmetrizeMatrixPoly ι R (C c) = C c := by simp

@[simp, grind =] lemma symmetrizeMatrixPoly_X (p : ι × ι) :
    symmetrizeMatrixPoly ι R (X p) = X s(p.1, p.2) := rename_X _ p

lemma symmetrizeMatrixPoly_swap (i j : ι) :
    symmetrizeMatrixPoly ι R (X (i, j)) = symmetrizeMatrixPoly ι R (X (j, i)) := by
  simp [Sym2.eq_swap]

/-- `MvPolynomial.symmetrizeMatrixPoly` is surjective. -/
theorem symmetrizeMatrixPoly_surjective : Function.Surjective (symmetrizeMatrixPoly ι R) :=
  rename_surjective _ Sym2.mk_surjective

/-- Entrywise `symmetrizeMatrixPoly` maps `(X (i, j))` to `Matrix.genericSymMatrix ι R`. -/
theorem map_symmetrizeMatrixPoly_genericMatrix :
    (Matrix.of fun i j : ι ↦ (X (i, j) : MvPolynomial (ι × ι) R)).map
        (symmetrizeMatrixPoly ι R) = Matrix.genericSymMatrix ι R := by ext i j; simp

/-- Evaluating `symmetrizeMatrixPoly ι R f` at a symmetric matrix `Z` equals evaluating `f` at
`Function.uncurry Z`. -/
theorem evalSymMatrix_symmetrizeMatrixPoly [LinearOrder ι] {Z : Matrix ι ι R} (hZ : Z.IsSymm)
    (f : MvPolynomial (ι × ι) R) :
    evalSymMatrix Z (symmetrizeMatrixPoly ι R f) = eval (Function.uncurry Z) f := by
  rw [evalSymMatrix_eq_eval, symmetrizeMatrixPoly, eval_rename]
  have hfun : (Z.sym2Entry ∘ fun p : ι × ι ↦ s(p.1, p.2)) = Function.uncurry Z :=
    funext fun ⟨i, j⟩ ↦ Matrix.sym2Entry_mk_of_isSymm hZ i j
  rw [hfun]

end SymmetrizeMatrixPoly

section UniversalQuotient

variable (ι R : Type*) [CommRing R]

/-- Applying `symmetrizeMatrixPoly` to the determinant of the generic `ι × ι` matrix produces the
determinant of `Matrix.genericSymMatrix ι R`. -/
theorem symmetrizeMatrixPoly_det_genericMatrix [Fintype ι] [DecidableEq ι] :
    symmetrizeMatrixPoly ι R
        (Matrix.of fun i j : ι ↦ (X (i, j) : MvPolynomial (ι × ι) R)).det =
      (Matrix.genericSymMatrix ι R).det := by
  change (symmetrizeMatrixPoly ι R).toRingHom _ = _
  rw [RingHom.map_det]
  exact congr_arg Matrix.det (map_symmetrizeMatrixPoly_genericMatrix ι R)

/-- The ideal of `MvPolynomial (ι × ι) R` generated by the symmetry relations
`X (i, j) - X (j, i)` for all `i, j : ι`. -/
noncomputable def symMatrixRelIdeal : Ideal (MvPolynomial (ι × ι) R) :=
  Ideal.span {f | ∃ i j : ι, f = X (i, j) - X (j, i)}

lemma symMatrixRelIdeal_def :
    symMatrixRelIdeal ι R = Ideal.span {f | ∃ i j : ι, f = X (i, j) - X (j, i)} := rfl

lemma sub_X_swap_mem_symMatrixRelIdeal (i j : ι) :
    (X (i, j) - X (j, i) : MvPolynomial (ι × ι) R) ∈ symMatrixRelIdeal ι R :=
  Ideal.subset_span ⟨i, j, rfl⟩

/-- The kernel of `MvPolynomial.symmetrizeMatrixPoly ι R` is precisely `symMatrixRelIdeal ι R`
(without requiring any order on `ι`). -/
theorem ker_symmetrizeMatrixPoly :
    RingHom.ker (symmetrizeMatrixPoly ι R).toRingHom = symMatrixRelIdeal ι R := by
  apply le_antisymm
  · intro f hf
    classical
    let sec : Sym2 ι → ι × ι := Function.surjInv Sym2.mk_surjective
    let liftHom : MvPolynomial (Sym2 ι) R →ₐ[R] MvPolynomial (ι × ι) R := rename sec
    let qMk : MvPolynomial (ι × ι) R →ₐ[R] MvPolynomial (ι × ι) R ⧸ symMatrixRelIdeal ι R :=
      Ideal.Quotient.mkₐ R (symMatrixRelIdeal ι R)
    have hcomp : qMk.comp (liftHom.comp (symmetrizeMatrixPoly ι R)) = qMk := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      have hsec : s((sec s(i, j)).1, (sec s(i, j)).2) = s((i, j).1, (i, j).2) :=
        Function.surjInv_eq Sym2.mk_surjective s(i, j)
      simp only [AlgHom.comp_apply, symmetrizeMatrixPoly_X, liftHom, rename_X, qMk,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      rcases Sym2.mk_eq_mk_iff.mp hsec with heq | hswap
      · rw [heq, sub_self]; exact Ideal.zero_mem _
      · rw [hswap]; exact sub_X_swap_mem_symMatrixRelIdeal ι R j i
    have hq : qMk f = 0 := by
      have h1 := AlgHom.congr_fun hcomp f
      have hf0 : symmetrizeMatrixPoly ι R f = 0 := hf
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hf0, map_zero, map_zero] at h1; exact h1.symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  · rw [symMatrixRelIdeal_def, Ideal.span_le]
    rintro f ⟨i, j, rfl⟩
    change symmetrizeMatrixPoly ι R (X (i, j) - X (j, i)) = 0
    rw [map_sub, symmetrizeMatrixPoly_swap, sub_self]

/-- Universal quotient presentation of the symmetric matrix polynomial ring:
`R[X_{i,j}] / ⟨X_{i,j} - X_{j,i}⟩ ≃ₐ[R] R[X_{s(i,j)}]`. -/
noncomputable def symMatrixQuotEquiv :
    (MvPolynomial (ι × ι) R ⧸ symMatrixRelIdeal ι R) ≃ₐ[R] MvPolynomial (Sym2 ι) R :=
  (Ideal.quotientEquivAlgOfEq R (ker_symmetrizeMatrixPoly ι R).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (symmetrizeMatrixPoly_surjective ι R))

@[simp] lemma symMatrixQuotEquiv_mk (f : MvPolynomial (ι × ι) R) :
    symMatrixQuotEquiv ι R (Ideal.Quotient.mk (symMatrixRelIdeal ι R) f) =
      symmetrizeMatrixPoly ι R f := rfl

end UniversalQuotient

end MvPolynomial

/-! ### Explicit low-dimensional determinant formulas and sharpness counterexamples -/

namespace Matrix

section SmallDeterminants

variable {R : Type*} [CommRing R]

/-- Explicit formula for the `1 × 1` generic symmetric determinant. -/
theorem det_genericSymMatrix_fin_one :
    (genericSymMatrix (Fin 1) R).det = MvPolynomial.X s(0, 0) := by
  rw [Matrix.det_fin_one]; rfl

/-- Explicit formula for the `2 × 2` generic symmetric determinant:
`det([[z_{00}, z_{01}], [z_{01}, z_{11}]]) = z_{00} z_{11} - z_{01}^2`. -/
theorem det_genericSymMatrix_fin_two :
    (genericSymMatrix (Fin 2) R).det =
      MvPolynomial.X s(0, 0) * MvPolynomial.X s(1, 1) - MvPolynomial.X s(0, 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [genericSymMatrix_apply, Sym2.eq_swap (a := (1 : Fin 2)) (b := 0), sq]

/-- Explicit `5`-monomial expansion of the `3 × 3` generic symmetric determinant over any
commutative ring. -/
theorem det_genericSymMatrix_fin_three :
    (genericSymMatrix (Fin 3) R).det =
      MvPolynomial.X s(0, 0) * MvPolynomial.X s(1, 1) * MvPolynomial.X s(2, 2) +
        2 * MvPolynomial.X s(0, 1) * MvPolynomial.X s(0, 2) * MvPolynomial.X s(1, 2) -
        MvPolynomial.X s(0, 0) * MvPolynomial.X s(1, 2) ^ 2 -
        MvPolynomial.X s(1, 1) * MvPolynomial.X s(0, 2) ^ 2 -
        MvPolynomial.X s(2, 2) * MvPolynomial.X s(0, 1) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [genericSymMatrix_apply, Sym2.eq_swap (a := (1 : Fin 3)) (b := 0),
    Sym2.eq_swap (a := (2 : Fin 3)) (b := 0), Sym2.eq_swap (a := (2 : Fin 3)) (b := 1)]
  ring

/-- Over any nontrivial commutative ring, the `2 × 2` generic symmetric determinant has exact
monomial support `{e_{s(0,0)} + e_{s(1,1)}, 2 e_{s(0,1)}}`. -/
theorem support_det_genericSymMatrix_fin_two [Nontrivial R] :
    (genericSymMatrix (Fin 2) R).det.support =
      {Finsupp.single (s(0, 0) : Sym2 (Fin 2)) 1 + Finsupp.single s(1, 1) 1,
        Finsupp.single s(0, 1) 2} := by
  classical
  let d₁ : Sym2 (Fin 2) →₀ ℕ := Finsupp.single s(0, 0) 1 + Finsupp.single s(1, 1) 1
  let d₂ : Sym2 (Fin 2) →₀ ℕ := Finsupp.single s(0, 1) 2
  have hne : d₁ ≠ d₂ := by
    intro h; have h00 := Finsupp.ext_iff.mp h s(0, 0)
    have hs : s((0 : Fin 2), 0) ≠ s(0, 1) := by decide
    have hs' : s((0 : Fin 2), 0) ≠ s(1, 1) := by decide
    simp [d₁, d₂, hs, hs'] at h00
  have hdet : (genericSymMatrix (Fin 2) R).det =
      MvPolynomial.monomial d₁ (1 : R) + MvPolynomial.monomial d₂ (-1 : R) := by
    rw [det_genericSymMatrix_fin_two, sub_eq_add_neg, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      ← map_neg (MvPolynomial.monomial d₂)]
  ext m
  rw [hdet, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, Finset.mem_insert,
    Finset.mem_singleton]
  change (if d₁ = m then (1 : R) else 0) + (if d₂ = m then -1 else 0) ≠ 0 ↔ m = d₁ ∨ m = d₂
  by_cases hm1 : m = d₁
  · subst hm1; simp [hne.symm]
  · by_cases hm2 : m = d₂
    · subst hm2; simp [hne]
    · simp [Ne.symm hm1, Ne.symm hm2, hm1, hm2]

end SmallDeterminants

/-! ### Sharpness counterexamples -/

section Sharpness

/-- Sharpness witness over any nontrivial commutative semiring: the non-symmetric `2 × 2` matrix
`[[0, 1], [0, 0]]` fails `Z.IsSymm`, entry recovery at `(1, 0)`, matrix reconstruction, and
`symmetrizeMatrixPoly` evaluation compatibility. -/
theorem exists_not_isSymm_evalSymMatrix_ne_entry (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ Z : Matrix (Fin 2) (Fin 2) R,
      ¬ Z.IsSymm ∧ MvPolynomial.evalSymMatrix Z (MvPolynomial.X s(0, 1)) = 1 ∧ Z 1 0 = 0 ∧
      MvPolynomial.evalSymMatrix Z (MvPolynomial.X s(0, 1)) ≠ Z 1 0 ∧
      symmMatrixOfSym2 Z.sym2Entry ≠ Z ∧
      (genericSymMatrix (Fin 2) R).map (MvPolynomial.evalSymMatrix Z) ≠ Z ∧
      MvPolynomial.evalSymMatrix Z
        (MvPolynomial.symmetrizeMatrixPoly (Fin 2) R (MvPolynomial.X (1, 0))) ≠
        MvPolynomial.eval (Function.uncurry Z) (MvPolynomial.X (1, 0)) := by
  let Z : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have h01 : Z 0 1 = 1 := by simp [Z]
  have h10 : Z 1 0 = 0 := by simp [Z]
  have hnotSymm : ¬ Z.IsSymm := fun h ↦ by
    have h0 : Z 0 1 = Z 1 0 := h.apply 1 0; rw [h01, h10] at h0; exact one_ne_zero h0
  have heval : MvPolynomial.evalSymMatrix Z (MvPolynomial.X s(0, 1)) = 1 := by
    rw [MvPolynomial.evalSymMatrix_X_of_le Z (by decide : (0 : Fin 2) ≤ 1), h01]
  refine ⟨Z, hnotSymm, heval, h10, ?_, ?_, ?_, ?_⟩
  · rw [heval, h10]; exact one_ne_zero
  · intro h; have h10' := congr_fun (congr_fun h 1) 0
    simp only [symmMatrixOfSym2_apply, Sym2.eq_swap (a := (1 : Fin 2)) (b := 0),
      sym2Entry_mk_of_le Z (by decide : (0 : Fin 2) ≤ 1), h01, h10] at h10'
    exact one_ne_zero h10'
  · intro h; have h10' := congr_fun (congr_fun h 1) 0
    simp only [Matrix.map_apply, genericSymMatrix_apply,
      Sym2.eq_swap (a := (1 : Fin 2)) (b := 0), heval, h10] at h10'
    exact one_ne_zero h10'
  · rw [MvPolynomial.symmetrizeMatrixPoly_X, Sym2.eq_swap (a := (1 : Fin 2)) (b := 0),
      heval, MvPolynomial.eval_X]
    change (1 : R) ≠ Z 1 0; rw [h10]; exact one_ne_zero

/-- Sharpness witness over any nontrivial commutative ring: for `[[0, 1], [2, 0]]`,
`evalSymMatrix Z (X s(0, 1)) = 1 ≠ 2 = Z 1 0` and
`evalSymMatrix Z (genericSymMatrix (Fin 2) R).det = -1 ≠ -2 = Z.det`, demonstrating that `Z.IsSymm`
cannot be dropped from `MvPolynomial.evalSymMatrix_det_genericSymMatrix`. -/
theorem exists_not_isSymm_evalSymMatrix_det_ne (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ Z : Matrix (Fin 2) (Fin 2) R,
      ¬ Z.IsSymm ∧ MvPolynomial.evalSymMatrix Z (MvPolynomial.X s(0, 1)) = 1 ∧ Z 1 0 = 2 ∧
      MvPolynomial.evalSymMatrix Z (MvPolynomial.X s(0, 1)) ≠ Z 1 0 ∧
      MvPolynomial.evalSymMatrix Z (genericSymMatrix (Fin 2) R).det = -1 ∧ Z.det = -2 ∧
      MvPolynomial.evalSymMatrix Z (genericSymMatrix (Fin 2) R).det ≠ Z.det := by
  let Z : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 2 else 0
  have h00 : Z 0 0 = 0 := by simp [Z]
  have h11 : Z 1 1 = 0 := by simp [Z]
  have h01 : Z 0 1 = 1 := by simp [Z]
  have h10 : Z 1 0 = 2 := by simp [Z]
  have h1ne2 : (1 : R) ≠ 2 := fun h ↦
    one_ne_zero <| calc (1 : R) = 2 - 1 := by ring
      _ = 1 - 1 := by rw [← h]
      _ = 0 := sub_self 1
  have hnotSymm : ¬ Z.IsSymm := fun h ↦ by
    have h0 : Z 0 1 = Z 1 0 := h.apply 1 0; rw [h01, h10] at h0; exact h1ne2 h0
  have heval01 : MvPolynomial.evalSymMatrix Z (MvPolynomial.X s(0, 1)) = 1 := by
    rw [MvPolynomial.evalSymMatrix_X_of_le Z (by decide : (0 : Fin 2) ≤ 1), h01]
  have hevalDet : MvPolynomial.evalSymMatrix Z (genericSymMatrix (Fin 2) R).det = -1 := by
    rw [det_genericSymMatrix_fin_two, map_sub, map_mul, map_pow,
      MvPolynomial.evalSymMatrix_X_diag, MvPolynomial.evalSymMatrix_X_diag, heval01, h00, h11]
    ring
  have hZdet : Z.det = -2 := by rw [Matrix.det_fin_two, h00, h11, h01, h10]; ring
  refine ⟨Z, hnotSymm, heval01, h10, ?_, hevalDet, hZdet, ?_⟩
  · rw [heval01, h10]; exact h1ne2
  · rw [hevalDet, hZdet]; exact fun h ↦ h1ne2 (neg_inj.mp h)

end Sharpness

end Matrix
