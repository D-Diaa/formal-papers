module

public import PaperLib.RingTheory.Jacobson.Quasinilpotent.Basic
public import PaperLib.RingTheory.Noetherian.FormalTriangularIdeals
public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.GroupTheory.LocallyFinite
public import Mathlib.GroupTheory.PGroup

import PaperLib.LinearAlgebra.Projective.Nakayama
import PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix
import PaperLib.RingTheory.Jacobson.Quotient
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Quasi-Nilpotent Elements in Ring Constructions

This module establishes unit criteria, rational closure of diagonal and constant subrings, and
quasi-nilpotence criteria for standard ring constructions over arbitrary (possibly noncommutative)
associative unital rings, proved under standard Lean axioms:

1. **Trivial square-zero extensions (`TrivSqZeroExt R M`)**: rational closure of
   `(TrivSqZeroExt.inlHom R M).range`, lifting of quasi-nilpotence from the diagonal projection
   `a.fst`, and the two-way equivalence
   `PaperLib.Ring.IsQuasinilpotent (TrivSqZeroExt.inl r) ↔ PaperLib.Ring.IsQuasinilpotent r`
   (noting that the converse fails for general elements `inl a.fst + inr m` with `m ≠ 0` when
   `R` is noncommutative).
2. **Formal triangular matrix rings (`FormalTriangular A B M`)**: rational closure of the diagonal
   section `(FormalTriangular.diagInl A B M).range`, lifting from diagonal entries `x.fst` and
   `x.snd`, and the exact diagonal equivalence
   `PaperLib.Ring.IsQuasinilpotent (FormalTriangular.diagInl A B M p)`.
3. **Upper-triangular matrix subrings (`Matrix.upperTriangularSubring n R`)**: diagonal projection
   `PaperLib.Matrix.upperTriangularDiagRingHom` and section
   `PaperLib.Matrix.piToUpperTriangularRingHom`, rational closure of the diagonal image, and
   quasi-nilpotence from diagonal entries (reusing the unit characterization
   `PaperLib.Matrix.isUnit_upperTriangularSubring_iff_forall_diag` from
   `PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix`).
4. **Formal power series and truncated polynomial rings**: rational closure of
   `PowerSeries.C.range`, lifting of quasi-nilpotence from `PowerSeries.constantCoeff`,
   two-sidedness of `Ideal.span {(X ^ n : R[X])}`
   (`PaperLib.Polynomial.isTwoSided_span_singleton_X_pow` and scoped instance
   `PaperLib.Polynomial.instIsTwoSidedSpanSingletonXPow`), constant-coefficient homomorphism, and
   unit / quasi-nilpotence criteria on `R[X] ⧸ Ideal.span {X ^ n}` (for `1 ≤ n`) and
   `R[X] ⧸ TwoSidedIdeal.span {X ^ n}`.
5. **Centralizers, group rings, and the Connell--Zhou theorem**: rational closure of centralizers,
   rational closure of `MonoidAlgebra.singleOneRingHom.range` and subgroup embeddings
   `R[H] ↪ R[G]`, the finite-group right-regular representation
   `PaperLib.MonoidAlgebra.rightRegMatrixHom` with rational closure and coefficientwise radical
   lift (via `PaperLib.Ring.mem_jacobson_matrix_iff` from
   `PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix`), persistence of `single 1 r` over locally
   finite groups (with an explicit counterexample over `Multiplicative ℤ` showing local finiteness
   cannot be dropped), modular augmentation ideal nilpotency for finite `p`-groups, and the
   Connell--Zhou radical/unit/quasi-nilpotence theorem for locally finite `p`-groups.

## Main definitions

* `PaperLib.Matrix.upperTriangularDiagRingHom`, `PaperLib.Matrix.piToUpperTriangularRingHom`:
  diagonal projection and diagonal embedding for upper-triangular matrix subrings.
* `PaperLib.Polynomial.truncPolyConstantCoeffHom`,
  `PaperLib.Polynomial.twoSidedQuotientXPowRingEquiv`: constant-coefficient homomorphism and
  two-sided quotient isomorphism for truncated polynomial rings `R[X] ⧸ (X ^ n)`.
* `PaperLib.MonoidAlgebra.rightRegMatrixHom`: right-regular matrix representation of a finite group
  ring.

## Main results

* `PaperLib.TrivSqZeroExt.isRationallyClosed_range_inlHom`,
  `PaperLib.TrivSqZeroExt.isQuasinilpotent_inl_iff`,
  `PaperLib.FormalTriangular.isRationallyClosed_range_diagInl`,
  `PaperLib.FormalTriangular.isQuasinilpotent_diagInl_iff`.
* `PaperLib.Matrix.isRationallyClosed_range_piToUpperTriangularRingHom`,
  `PaperLib.Matrix.isQuasinilpotent_of_forall_diag_upperTriangularSubring`,
  `PaperLib.Matrix.isQuasinilpotent_piToUpperTriangularRingHom_iff`.
* `PaperLib.PowerSeries.isRationallyClosed_range_C`, `PaperLib.PowerSeries.isQuasinilpotent_C_iff`,
  `PaperLib.Polynomial.isTwoSided_span_singleton_X_pow`,
  `PaperLib.Polynomial.instIsTwoSidedSpanSingletonXPow`,
  `PaperLib.Polynomial.isUnit_quotient_X_pow_mk_iff`,
  `PaperLib.Polynomial.isQuasinilpotent_quotient_X_pow_C_iff`,
  `PaperLib.Polynomial.isUnit_twoSidedQuotient_X_pow_mk_iff`,
  `PaperLib.Polynomial.isQuasinilpotent_twoSidedQuotient_X_pow_C_iff`.
* `PaperLib.Subring.isRationallyClosed_centralizer`,
  `PaperLib.MonoidAlgebra.isRationallyClosed_range_singleOneRingHom`,
  `PaperLib.MonoidAlgebra.isRationallyClosed_range_mapDomainRingHom_subtype`,
  `PaperLib.MonoidAlgebra.isUnit_iff_isUnit_rightRegMatrixHom`,
  `PaperLib.MonoidAlgebra.mem_jacobson_of_forall_coeff_mem_jacobson`,
  `PaperLib.MonoidAlgebra.isQuasinilpotent_singleOne_iff_of_isLocallyFinite`,
  `PaperLib.MonoidAlgebra.not_isQuasinilpotent_singleOne_X_multiplicativeInt`,
  `PaperLib.MonoidAlgebra.isNilpotent_ker_augmentation_of_finite_isPGroup`,
  `PaperLib.MonoidAlgebra.augmentation_ker_le_jacobson_of_isLocallyFinite_isPGroup`,
  `PaperLib.MonoidAlgebra.isUnit_iff_augmentation_of_isLocallyFinite_isPGroup`,
  `PaperLib.MonoidAlgebra.isQuasinilpotent_of_augmentation_of_isLocallyFinite_isPGroup`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics, Springer,
  2001, DOI `10.1007/978-1-4419-8616-0`.
* R. Harte, *Invertibility and Singularity for Bounded Linear Operators*, Marcel Dekker, 1988,
  ISBN `978-0-8247-7754-8`.
* J. Cui and J. Chen, *Quasinilpotents in rings and their applications*, Turkish Journal of
  Mathematics, 2018, DOI `10.3906/mat-1706-79`.
* I. G. Connell, *On the Group Ring*, Canadian Journal of Mathematics, 1963,
  DOI `10.4153/cjm-1963-067-0`.
-/

public section

namespace PaperLib

/-! ### 1. Trivial square-zero extensions (`TrivSqZeroExt R M`) -/

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

private def fstRingHom (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] : TrivSqZeroExt R M →+* R where
  toFun := fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add

section Quasinilpotent

variable {R M : Type*} [Ring R] [AddCommGroup M]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- The diagonal subring `(TrivSqZeroExt.inlHom R M).range` is rationally closed in
`TrivSqZeroExt R M`. -/
theorem isRationallyClosed_range_inlHom :
    Subring.IsRationallyClosed (inlHom (R := R) (M := M)).range :=
  Subring.isRationallyClosed_range_of_leftInverse (ψ := fstRingHom R M) (fst_inl M)

/-- An element `a : TrivSqZeroExt R M` is quasi-nilpotent whenever its diagonal component `a.fst`
is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_of_isQuasinilpotent_fst {a : TrivSqZeroExt R M}
    (ha : PaperLib.Ring.IsQuasinilpotent a.fst) : PaperLib.Ring.IsQuasinilpotent a := by
  rw [Ring.isQuasinilpotent_iff_commute] at ha ⊢; intro x hx
  have hcomm : Commute a.fst x.fst := by
    simpa only [Commute, SemiconjBy, fst_mul] using congrArg fst hx.eq
  have hu : IsUnit (1 - a.fst * x.fst) := ha x.fst hcomm
  rw [isUnit_iff_isUnit_fst, fst_sub, fst_one, fst_mul]
  exact hu

/-- Constructor form of `TrivSqZeroExt.isQuasinilpotent_of_isQuasinilpotent_fst`: `inl r + inr m`
is quasi-nilpotent in `TrivSqZeroExt R M` whenever `r` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_mk_of_isQuasinilpotent {r : R} (hr : PaperLib.Ring.IsQuasinilpotent r)
    (m : M) : PaperLib.Ring.IsQuasinilpotent (inl r + inr m : TrivSqZeroExt R M) :=
  isQuasinilpotent_of_isQuasinilpotent_fst (by simpa using hr)

/-- Every off-diagonal element `TrivSqZeroExt.inr m` is quasi-nilpotent in `TrivSqZeroExt R M`. -/
theorem isQuasinilpotent_inr (m : M) :
    PaperLib.Ring.IsQuasinilpotent (inr m : TrivSqZeroExt R M) :=
  isQuasinilpotent_of_isQuasinilpotent_fst
    (by simpa only [fst_inr] using Ring.isQuasinilpotent_zero)

/-- `TrivSqZeroExt.inl r` is quasi-nilpotent in `TrivSqZeroExt R M` if and only if `r` is
quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_inl_iff {r : R} :
    PaperLib.Ring.IsQuasinilpotent (inl r : TrivSqZeroExt R M) ↔
      PaperLib.Ring.IsQuasinilpotent r := by
  refine ⟨fun hr ↦ Ring.isQuasinilpotent_iff_commute.mpr fun x hx ↦ ?_,
    fun hr ↦ isQuasinilpotent_of_isQuasinilpotent_fst hr⟩
  have hcomm : Commute (inl r : TrivSqZeroExt R M) (inl x) := hx.map (inlHom R M)
  have hu := Ring.isQuasinilpotent_iff_commute.mp hr (inl x) hcomm
  have heq : (inl (1 - r * x) : TrivSqZeroExt R M) = 1 - inl r * inl x := by ext <;> simp
  exact isUnit_inl_iff.mp (heq ▸ hu)

end Quasinilpotent

end TrivSqZeroExt

/-! ### 2. Formal triangular matrix rings (`FormalTriangular A B M`) -/

namespace FormalTriangular

open _root_.FormalTriangular

section Quasinilpotent

variable {A B M : Type*} [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- The diagonal subring `(FormalTriangular.diagInl A B M).range` is rationally closed in
`FormalTriangular A B M`. -/
theorem isRationallyClosed_range_diagInl :
    Subring.IsRationallyClosed (diagInl A B M).range :=
  Subring.isRationallyClosed_range_of_leftInverse (diagHom_diagInl (A := A) (B := B) (M := M))

/-- An element `x : FormalTriangular A B M` is quasi-nilpotent whenever both diagonal entries
`x.fst` and `x.snd` are quasi-nilpotent. -/
theorem isQuasinilpotent_of_isQuasinilpotent_fst_of_snd {x : FormalTriangular A B M}
    (hx₁ : PaperLib.Ring.IsQuasinilpotent x.fst) (hx₂ : PaperLib.Ring.IsQuasinilpotent x.snd) :
    PaperLib.Ring.IsQuasinilpotent x := by
  rw [Ring.isQuasinilpotent_iff_commute] at hx₁ hx₂ ⊢; intro y hy
  have h1 : Commute x.fst y.fst := congrArg fst hy.eq
  have h2 : Commute x.snd y.snd := congrArg snd hy.eq
  rw [isUnit_iff, sub_fst, one_fst, mul_fst, sub_snd, one_snd, mul_snd]
  exact ⟨hx₁ y.fst h1, hx₂ y.snd h2⟩

/-- Constructor form of `FormalTriangular.isQuasinilpotent_of_isQuasinilpotent_fst_of_snd`. -/
theorem isQuasinilpotent_mk_of_isQuasinilpotent {a : A} {b : B}
    (ha : PaperLib.Ring.IsQuasinilpotent a) (hb : PaperLib.Ring.IsQuasinilpotent b) (m : M) :
    PaperLib.Ring.IsQuasinilpotent (⟨a, m, b⟩ : FormalTriangular A B M) :=
  isQuasinilpotent_of_isQuasinilpotent_fst_of_snd ha hb

/-- A diagonal element `diagInl A B M p` is quasi-nilpotent in `FormalTriangular A B M` if and
only if both `p.1` and `p.2` are quasi-nilpotent. -/
theorem isQuasinilpotent_diagInl_iff {p : A × B} :
    PaperLib.Ring.IsQuasinilpotent (diagInl A B M p) ↔
      PaperLib.Ring.IsQuasinilpotent p.1 ∧ PaperLib.Ring.IsQuasinilpotent p.2 := by
  refine ⟨fun hp ↦ ?_, fun ⟨h1, h2⟩ ↦ isQuasinilpotent_of_isQuasinilpotent_fst_of_snd h1 h2⟩
  rw [← Prod.isQuasinilpotent_iff, Ring.isQuasinilpotent_iff_commute]; intro q hq
  have hu := Ring.isQuasinilpotent_iff_commute.mp hp _ (hq.map (diagInl A B M))
  simpa only [map_sub, map_one, map_mul, diagHom_diagInl] using hu.map (diagHom A B M)

end Quasinilpotent

end FormalTriangular

/-! ### 3. Upper-triangular matrix subrings (`Matrix.upperTriangularSubring n R`) -/

namespace Matrix

open _root_.Matrix

section UpperTriangularQuasinilpotent

variable (n R : Type*) [Fintype n] [LinearOrder n] [Ring R]

/-- The diagonal ring projection `Matrix.upperTriangularSubring n R →+* (n → R)` extracting the
main diagonal `M ↦ fun i ↦ M.1 i i`. -/
def upperTriangularDiagRingHom : upperTriangularSubring n R →+* (n → R) where
  toFun M i := M.1 i i
  map_one' := by ext i; simp
  map_mul' A B := by
    ext i
    exact mul_apply_diag_of_isUpperTriangular
      (mem_upperTriangularSubring.mp A.2) (mem_upperTriangularSubring.mp B.2) i
  map_zero' := by ext _; simp
  map_add' A B := by ext i; simp

/-- Definitional unfolding of `Matrix.upperTriangularDiagRingHom`. -/
theorem upperTriangularDiagRingHom_def :
    ⇑(upperTriangularDiagRingHom n R) = fun M i ↦ M.1 i i := by rfl

/-- Evaluation of `Matrix.upperTriangularDiagRingHom`. -/
@[simp, grind =]
theorem upperTriangularDiagRingHom_apply (M : upperTriangularSubring n R) (i : n) :
    upperTriangularDiagRingHom n R M i = M.1 i i := by rfl

/-- The diagonal embedding `(n → R) →+* Matrix.upperTriangularSubring n R` sending a diagonal
tuple `d` to `Matrix.diagonal d`. -/
def piToUpperTriangularRingHom : (n → R) →+* upperTriangularSubring n R where
  toFun d := ⟨diagonal d, mem_upperTriangularSubring.mpr (blockTriangular_diagonal d)⟩
  map_one' := by ext i j; simp
  map_mul' d₁ d₂ := Subtype.ext (diagonal_mul_diagonal d₁ d₂).symm
  map_zero' := by ext i j; simp
  map_add' d₁ d₂ := Subtype.ext (diagonal_add d₁ d₂).symm

/-- Definitional unfolding of `Matrix.piToUpperTriangularRingHom`. -/
theorem piToUpperTriangularRingHom_def :
    ⇑(piToUpperTriangularRingHom n R) =
      fun d ↦ ⟨diagonal d, mem_upperTriangularSubring.mpr (blockTriangular_diagonal d)⟩ := by rfl

/-- Coercion of `Matrix.piToUpperTriangularRingHom n R d` to `Matrix n n R`. -/
@[simp, grind =]
theorem coe_piToUpperTriangularRingHom (d : n → R) :
    (piToUpperTriangularRingHom n R d : Matrix n n R) = diagonal d := by rfl

/-- `Matrix.upperTriangularDiagRingHom n R` is a left inverse to
`Matrix.piToUpperTriangularRingHom n R`. -/
@[simp]
theorem upperTriangularDiagRingHom_comp_piToUpperTriangularRingHom :
    (upperTriangularDiagRingHom n R).comp (piToUpperTriangularRingHom n R) =
      RingHom.id (n → R) := by
  ext d i
  simp

/-- Pointwise left-inverse identity for `Matrix.upperTriangularDiagRingHom` and
`Matrix.piToUpperTriangularRingHom`. -/
@[simp]
theorem upperTriangularDiagRingHom_piToUpperTriangularRingHom (d : n → R) :
    upperTriangularDiagRingHom n R (piToUpperTriangularRingHom n R d) = d := by
  ext i
  simp

/-- The diagonal subring `(Matrix.piToUpperTriangularRingHom n R).range` is rationally closed in
`Matrix.upperTriangularSubring n R`. -/
theorem isRationallyClosed_range_piToUpperTriangularRingHom :
    Subring.IsRationallyClosed (piToUpperTriangularRingHom n R).range :=
  Subring.isRationallyClosed_range_of_leftInverse
    (upperTriangularDiagRingHom_piToUpperTriangularRingHom n R)

variable {n R}

/-- An upper-triangular matrix `M : Matrix.upperTriangularSubring n R` is quasi-nilpotent whenever
every diagonal entry `M.1 i i` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_of_forall_diag_upperTriangularSubring {M : upperTriangularSubring n R}
    (hM : ∀ i : n, PaperLib.Ring.IsQuasinilpotent (M.1 i i)) :
    PaperLib.Ring.IsQuasinilpotent M := by
  rw [Ring.isQuasinilpotent_iff_commute]; intro N hN
  have hdiag : Commute (upperTriangularDiagRingHom n R M) (upperTriangularDiagRingHom n R N) :=
    hN.map (upperTriangularDiagRingHom n R)
  rw [PaperLib.Matrix.isUnit_upperTriangularSubring_iff_forall_diag]
  intro i
  have hci : Commute (M.1 i i) (N.1 i i) := congrFun hdiag.eq i
  have heq : (1 - M * N).1 i i = 1 - M.1 i i * N.1 i i := by
    rw [← upperTriangularDiagRingHom_apply n R (1 - M * N) i, map_sub, map_one, map_mul]
    rfl
  rw [heq]
  exact Ring.isQuasinilpotent_iff_commute.mp (hM i) (N.1 i i) hci

/-- A diagonal upper-triangular matrix `Matrix.piToUpperTriangularRingHom n R d` is quasi-nilpotent
in `Matrix.upperTriangularSubring n R` if and only if every entry `d i` is quasi-nilpotent in `R`.
-/
theorem isQuasinilpotent_piToUpperTriangularRingHom_iff {d : n → R} :
    PaperLib.Ring.IsQuasinilpotent (piToUpperTriangularRingHom n R d) ↔
      ∀ i : n, PaperLib.Ring.IsQuasinilpotent (d i) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ isQuasinilpotent_of_forall_diag_upperTriangularSubring
    fun i ↦ by simpa only [coe_piToUpperTriangularRingHom, diagonal_apply_eq] using hd i⟩
  rw [← Pi.isQuasinilpotent_iff, Ring.isQuasinilpotent_iff_commute]; intro e he
  have hcomm := he.map (piToUpperTriangularRingHom n R)
  have hu := (Ring.isQuasinilpotent_iff_commute.mp hd (piToUpperTriangularRingHom n R e) hcomm).map
    (upperTriangularDiagRingHom n R)
  simpa only [map_sub, map_one, map_mul, upperTriangularDiagRingHom_piToUpperTriangularRingHom]
    using hu

end UpperTriangularQuasinilpotent

end Matrix

/-! ### 4. Formal power series and truncated polynomial rings -/

namespace PowerSeries

open _root_.PowerSeries

section Quasinilpotent

variable {R : Type*} [Ring R]

/-- The constant power-series subring `PowerSeries.C.range` is rationally closed in `PowerSeries R`.
-/
theorem isRationallyClosed_range_C : Subring.IsRationallyClosed (C (R := R)).range :=
  Subring.isRationallyClosed_range_of_leftInverse (constantCoeff_C (R := R))

/-- A formal power series `f : PowerSeries R` is quasi-nilpotent whenever its constant coefficient
`PowerSeries.constantCoeff f` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_of_isQuasinilpotent_constantCoeff {f : PowerSeries R}
    (hf : PaperLib.Ring.IsQuasinilpotent (constantCoeff f)) :
    PaperLib.Ring.IsQuasinilpotent f := by
  rw [Ring.isQuasinilpotent_iff_commute] at hf ⊢; intro g hg
  have hcomm : Commute (constantCoeff f) (constantCoeff g) := hg.map constantCoeff
  rw [isUnit_iff_constantCoeff, map_sub, map_one, map_mul]
  exact hf (constantCoeff g) hcomm

/-- The constant power series `PowerSeries.C r` is quasi-nilpotent in `PowerSeries R` if and only
if `r` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_C_iff {r : R} :
    PaperLib.Ring.IsQuasinilpotent (C r : PowerSeries R) ↔ PaperLib.Ring.IsQuasinilpotent r := by
  refine ⟨fun hr ↦ Ring.isQuasinilpotent_iff_commute.mpr fun x hx ↦ ?_,
    fun hr ↦ isQuasinilpotent_of_isQuasinilpotent_constantCoeff (by simpa only [constantCoeff_C])⟩
  have hu := (Ring.isQuasinilpotent_iff_commute.mp hr (C x) (hx.map C)).map constantCoeff
  simpa only [map_sub, map_one, map_mul, constantCoeff_C] using hu

end Quasinilpotent

end PowerSeries

namespace Polynomial

open _root_.Polynomial
open scoped Polynomial

/-- The left ideal `Ideal.span {(X ^ n : R[X])}` generated by a power of the central indeterminate
`X` is two-sided over any associative unital semiring `R`. -/
theorem isTwoSided_span_singleton_X_pow (R : Type*) [Semiring R] (n : ℕ) :
    (Ideal.span {(X ^ n : R[X])}).IsTwoSided :=
  Ideal.isTwoSided_span_of_subset_center <|
    Set.singleton_subset_iff.mpr <| Semigroup.mem_center_iff.mpr fun p ↦ (commute_X_pow p n).eq.symm

/-- Scoped two-sidedness instance for `Ideal.span {(X ^ n : R[X])}`. -/
scoped instance instIsTwoSidedSpanSingletonXPow (R : Type*) [Semiring R] (n : ℕ) :
    (Ideal.span {(X ^ n : R[X])}).IsTwoSided :=
  isTwoSided_span_singleton_X_pow R n

section TruncatedPolynomial

private lemma coeff_zero_eq_zero_of_mem_span_X_pow {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n)
    {f : R[X]} (hf : f ∈ Ideal.span {(X ^ n : R[X])}) : constantCoeff f = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  rw [constantCoeff_apply, mul_coeff_zero, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]

/-- Constant evaluation `R[X] ⧸ Ideal.span {(X ^ n : R[X])} →+* R` for `1 ≤ n`. -/
noncomputable def truncPolyConstantCoeffHom (n : ℕ) (hn : 1 ≤ n) (R : Type*) [Ring R] :
    R[X] ⧸ Ideal.span {(X ^ n : R[X])} →+* R :=
  Ideal.Quotient.lift (Ideal.span {(X ^ n : R[X])}) constantCoeff fun _ hf ↦
    coeff_zero_eq_zero_of_mem_span_X_pow hn hf

/-- Definitional characterization of `Polynomial.truncPolyConstantCoeffHom`. -/
theorem truncPolyConstantCoeffHom_def (n : ℕ) (hn : 1 ≤ n) (R : Type*) [Ring R] :
    (truncPolyConstantCoeffHom n hn R).comp
      (Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])})) = constantCoeff :=
  RingHom.ext fun _ ↦ rfl

/-- Evaluation of `Polynomial.truncPolyConstantCoeffHom` on a quotient class. -/
@[simp, grind =]
theorem truncPolyConstantCoeffHom_mk (n : ℕ) (hn : 1 ≤ n) (R : Type*) [Ring R] (p : R[X]) :
    truncPolyConstantCoeffHom n hn R (Ideal.Quotient.mk _ p) = p.coeff 0 := by
  rfl

/-- `Polynomial.truncPolyConstantCoeffHom` is left inverse to the constant embedding
`(Ideal.Quotient.mk _).comp C`. -/
@[simp]
theorem truncPolyConstantCoeffHom_comp_mk_C (n : ℕ) (hn : 1 ≤ n) (R : Type*) [Ring R] :
    (truncPolyConstantCoeffHom n hn R).comp
      ((Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])})).comp (C : R →+* R[X])) =
      RingHom.id R := by
  ext r
  simp

/-- The constant subring `((Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])})).comp C).range` is
rationally closed in `R[X] ⧸ Ideal.span {(X ^ n : R[X])}` whenever `1 ≤ n`. -/
theorem quotient_X_pow_isRationallyClosed_range (n : ℕ) (hn : 1 ≤ n) (R : Type*) [Ring R] :
    Subring.IsRationallyClosed
      ((Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])})).comp (C : R →+* R[X])).range :=
  Subring.isRationallyClosed_range_of_leftInverse (ψ := truncPolyConstantCoeffHom n hn R)
    fun r ↦ by simp

private lemma exists_X_mul_of_coeff_zero {R : Type*} [Ring R] {p : R[X]} (hp : p.coeff 0 = 0) :
    ∃ q : R[X], p = X * q := by
  refine ⟨∑ k ∈ p.support, C (p.coeff k) * X ^ (k - 1), ?_⟩
  rw [Finset.mul_sum]
  calc
    p = ∑ k ∈ p.support, monomial k (p.coeff k) := as_sum_support p
    _ = ∑ k ∈ p.support, X * (C (p.coeff k) * X ^ (k - 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkpos : 1 ≤ k := by
        by_contra hlt
        have hk0 : k = 0 := by omega
        subst hk0
        exact mem_support_iff.mp hk hp
      rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, (commute_X (C (p.coeff k))).eq, mul_assoc,
        ← pow_succ', Nat.sub_add_cancel hkpos]

/-- Every element of `RingHom.ker (Polynomial.truncPolyConstantCoeffHom n hn R)` is nilpotent
(with `n`-th power zero). -/
theorem isNilpotent_of_mem_ker_truncPolyConstantCoeffHom {n : ℕ} (hn : 1 ≤ n) {R : Type*} [Ring R]
    {q : R[X] ⧸ Ideal.span {(X ^ n : R[X])}}
    (hq : q ∈ RingHom.ker (truncPolyConstantCoeffHom n hn R)) : IsNilpotent q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [RingHom.mem_ker, truncPolyConstantCoeffHom_mk] at hq
  obtain ⟨r, hr⟩ := exists_X_mul_of_coeff_zero hq
  refine ⟨n, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hr, (commute_X r).mul_pow,
    (commute_X_pow (r ^ n) n).eq, Ideal.mem_span_singleton']
  exact ⟨r ^ n, rfl⟩

/-- The kernel of `Polynomial.truncPolyConstantCoeffHom n hn R` is contained in the Jacobson radical
`Ring.jacobson (R[X] ⧸ Ideal.span {(X ^ n : R[X])})`. -/
theorem ker_truncPolyConstantCoeffHom_le_jacobson {n : ℕ} (hn : 1 ≤ n) (R : Type*) [Ring R] :
    RingHom.ker (truncPolyConstantCoeffHom n hn R) ≤
      Ring.jacobson (R[X] ⧸ Ideal.span {(X ^ n : R[X])}) := by
  intro q hq
  exact TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
    isNilpotent_of_mem_ker_truncPolyConstantCoeffHom hn ((RingHom.ker _).mul_mem_left y hq)

/-- For `1 ≤ n`, a coset `Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])}) p` is a unit in
`R[X] ⧸ Ideal.span {(X ^ n : R[X])}` if and only if `p.coeff 0` is a unit in `R`. -/
theorem isUnit_quotient_X_pow_mk_iff {n : ℕ} (hn : 1 ≤ n) {R : Type*} [Ring R] {p : R[X]} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])}) p) ↔ IsUnit (p.coeff 0) := by
  have hsurj : Function.Surjective (truncPolyConstantCoeffHom n hn R) :=
    fun r ↦ ⟨Ideal.Quotient.mk _ (C r), by simp⟩
  have : IsLocalHom (truncPolyConstantCoeffHom n hn R) :=
    _root_.Ring.isLocalHom_of_surjective_of_ker_le_jacobson hsurj
      (ker_truncPolyConstantCoeffHom_le_jacobson hn R)
  simpa only [truncPolyConstantCoeffHom_mk] using
    (isUnit_map_iff (truncPolyConstantCoeffHom n hn R) (Ideal.Quotient.mk _ p)).symm

/-- For `1 ≤ n`, `Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])}) p` is quasi-nilpotent whenever
`p.coeff 0` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_quotient_X_pow_of_constantCoeff {n : ℕ} (hn : 1 ≤ n) {R : Type*} [Ring R]
    {p : R[X]} (hp : PaperLib.Ring.IsQuasinilpotent (p.coeff 0)) :
    PaperLib.Ring.IsQuasinilpotent (Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])}) p) := by
  rw [Ring.isQuasinilpotent_iff_commute] at hp ⊢; intro q hq
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hcomm : Commute (p.coeff 0) (g.coeff 0) := by
    simpa only [truncPolyConstantCoeffHom_mk] using hq.map (truncPolyConstantCoeffHom n hn R)
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), ← map_sub, isUnit_quotient_X_pow_mk_iff hn,
    coeff_sub, AddMonoidAlgebra.coeff_one_zero, mul_coeff_zero]
  exact hp (g.coeff 0) hcomm

/-- For `1 ≤ n`, the constant residue class `Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])}) (C r)`
is quasi-nilpotent if and only if `r` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_quotient_X_pow_C_iff {n : ℕ} (hn : 1 ≤ n) {R : Type*} [Ring R] {r : R} :
    PaperLib.Ring.IsQuasinilpotent (Ideal.Quotient.mk (Ideal.span {(X ^ n : R[X])}) (C r)) ↔
      PaperLib.Ring.IsQuasinilpotent r := by
  refine ⟨fun hr ↦ Ring.isQuasinilpotent_iff_commute.mpr fun x hx ↦ ?_,
    fun hr ↦ isQuasinilpotent_quotient_X_pow_of_constantCoeff hn (by simpa only [coeff_C_zero])⟩
  have hu := (Ring.isQuasinilpotent_iff_commute.mp hr (Ideal.Quotient.mk _ (C x))
    (hx.map ((Ideal.Quotient.mk _).comp C))).map (truncPolyConstantCoeffHom n hn R)
  simpa only [map_sub, map_one, map_mul, RingHom.comp_apply, truncPolyConstantCoeffHom_mk,
    coeff_C_zero] using hu

/-- The two-sided ideal `TwoSidedIdeal.span {(X ^ n : R[X])}` has underlying left ideal
`Ideal.span {(X ^ n : R[X])}`. -/
theorem asIdeal_twoSidedIdeal_span_X_pow (R : Type*) [Ring R] (n : ℕ) :
    (TwoSidedIdeal.span ({X ^ n} : Set R[X])).asIdeal = Ideal.span {(X ^ n : R[X])} := by
  apply le_antisymm
  · rw [← Ideal.asIdeal_toTwoSided (Ideal.span {(X ^ n : R[X])})]
    exact TwoSidedIdeal.asIdeal.monotone
      (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_toTwoSided.mpr (Ideal.subset_span rfl))))
  · rw [Ideal.span_le]
    exact Set.singleton_subset_iff.mpr
      (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_singleton _)))

/-- Explicit ring isomorphism identifying the `TwoSidedIdeal` quotient
`R[X] ⧸ TwoSidedIdeal.span {(X ^ n : R[X])}` with `R[X] ⧸ Ideal.span {(X ^ n : R[X])}`. -/
noncomputable def twoSidedQuotientXPowRingEquiv (n : ℕ) (R : Type*) [Ring R] :
    (R[X] ⧸ TwoSidedIdeal.span ({X ^ n} : Set R[X])) ≃+*
      (R[X] ⧸ Ideal.span {(X ^ n : R[X])}) :=
  Ideal.quotEquivOfEq (asIdeal_twoSidedIdeal_span_X_pow R n)

/-- Definitional unfolding of `Polynomial.twoSidedQuotientXPowRingEquiv`. -/
theorem twoSidedQuotientXPowRingEquiv_def (n : ℕ) (R : Type*) [Ring R] :
    twoSidedQuotientXPowRingEquiv n R =
      Ideal.quotEquivOfEq (asIdeal_twoSidedIdeal_span_X_pow R n) := by
  rfl

/-- Evaluation of `Polynomial.twoSidedQuotientXPowRingEquiv` on a quotient class. -/
@[simp]
theorem twoSidedQuotientXPowRingEquiv_mk (n : ℕ) (R : Type*) [Ring R] (p : R[X]) :
    twoSidedQuotientXPowRingEquiv n R (TwoSidedIdeal.Quotient.mk _ p) = Ideal.Quotient.mk _ p := by
  rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
  exact Ideal.quotEquivOfEq_mk (asIdeal_twoSidedIdeal_span_X_pow R n) p

/-- Evaluation of `(Polynomial.twoSidedQuotientXPowRingEquiv n R).symm` on a quotient class. -/
@[simp]
theorem twoSidedQuotientXPowRingEquiv_symm_mk (n : ℕ) (R : Type*) [Ring R] (p : R[X]) :
    (twoSidedQuotientXPowRingEquiv n R).symm (Ideal.Quotient.mk _ p) =
      TwoSidedIdeal.Quotient.mk _ p := by
  rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
  change (Ideal.quotEquivOfEq (asIdeal_twoSidedIdeal_span_X_pow R n)).symm
    (Ideal.Quotient.mk _ p) = _
  rw [Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk]

/-- For `1 ≤ n`, a coset `TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {(X ^ n : R[X])}) p` is a
unit if and only if `p.coeff 0` is a unit in `R`. -/
theorem isUnit_twoSidedQuotient_X_pow_mk_iff {n : ℕ} (hn : 1 ≤ n) {R : Type*} [Ring R]
    {p : R[X]} :
    IsUnit (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({X ^ n} : Set R[X])) p) ↔
      IsUnit (p.coeff 0) := by
  rw [← MulEquiv.isUnit_map (twoSidedQuotientXPowRingEquiv n R), twoSidedQuotientXPowRingEquiv_mk]
  exact isUnit_quotient_X_pow_mk_iff hn

/-- For `1 ≤ n`, `TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {(X ^ n : R[X])}) p` is
quasi-nilpotent whenever `p.coeff 0` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_twoSidedQuotient_X_pow_of_constantCoeff {n : ℕ} (hn : 1 ≤ n) {R : Type*}
    [Ring R] {p : R[X]} (hp : PaperLib.Ring.IsQuasinilpotent (p.coeff 0)) :
    PaperLib.Ring.IsQuasinilpotent
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({X ^ n} : Set R[X])) p) := by
  rw [← PaperLib.RingEquiv.isQuasinilpotent_iff (twoSidedQuotientXPowRingEquiv n R),
    twoSidedQuotientXPowRingEquiv_mk]
  exact isQuasinilpotent_quotient_X_pow_of_constantCoeff hn hp

/-- For `1 ≤ n`, `TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {(X ^ n : R[X])}) (C r)` is
quasi-nilpotent if and only if `r` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_twoSidedQuotient_X_pow_C_iff {n : ℕ} (hn : 1 ≤ n) {R : Type*} [Ring R]
    {r : R} :
    PaperLib.Ring.IsQuasinilpotent
      (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span ({X ^ n} : Set R[X])) (C r)) ↔
      PaperLib.Ring.IsQuasinilpotent r := by
  rw [← PaperLib.RingEquiv.isQuasinilpotent_iff (twoSidedQuotientXPowRingEquiv n R),
    twoSidedQuotientXPowRingEquiv_mk]
  exact isQuasinilpotent_quotient_X_pow_C_iff hn

end TruncatedPolynomial

end Polynomial

/-! ### 5. Centralizers, group rings, and the Connell--Zhou theorem -/

namespace Subring

open _root_.Subring

/-- The centralizer `Subring.centralizer s` of any subset `s : Set R` is rationally closed in `R`.
-/
theorem isRationallyClosed_centralizer {R : Type*} [Ring R] (s : Set R) :
    IsRationallyClosed (centralizer s) := by
  intro x hx
  obtain ⟨u, hu⟩ := hx
  have hinv : (↑u⁻¹ : R) ∈ centralizer s := by
    rw [mem_centralizer_iff]
    intro g hg
    have hcomm : g * (u : R) = (u : R) * g := hu ▸ (mem_centralizer_iff.mp x.2 g hg)
    calc
      g * ↑u⁻¹ = (↑u⁻¹ * (u : R)) * g * ↑u⁻¹ := by rw [Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((u : R) * g) * ↑u⁻¹ := by rw [mul_assoc ↑u⁻¹ (u : R) g]
      _ = ↑u⁻¹ * (g * (u : R)) * ↑u⁻¹ := by rw [hcomm]
      _ = ↑u⁻¹ * g * ((u : R) * ↑u⁻¹) := by simp only [mul_assoc]
      _ = ↑u⁻¹ * g := by rw [Units.mul_inv, mul_one]
  exact ⟨⟨x, ⟨↑u⁻¹, hinv⟩,
    Subtype.ext (by rw [Submonoid.coe_mul, ← hu, Units.mul_inv]; rfl),
    Subtype.ext (by rw [Submonoid.coe_mul, ← hu, Units.inv_mul]; rfl)⟩, rfl⟩

end Subring

namespace MonoidAlgebra

open _root_.MonoidAlgebra

section RationalClosure

/-- The scalar subring `(MonoidAlgebra.singleOneRingHom (R := R) (M := G)).range` is rationally
closed in `MonoidAlgebra R G` for any monoid `G`. -/
theorem isRationallyClosed_range_singleOneRingHom (R G : Type*) [Ring R] [Monoid G] :
    Subring.IsRationallyClosed (singleOneRingHom (R := R) (M := G)).range :=
  Subring.isRationallyClosed_range_of_leftInverse (ψ := _root_.MonoidAlgebra.augmentation R G)
    fun r ↦ by simp

private lemma comapDomain_mapDomain_mul_eq {R G : Type*} [Ring R] [Group G] (H : Subgroup G)
    (a : MonoidAlgebra R H) (b : MonoidAlgebra R G) :
    comapDomain H.subtype H.subtype_injective (mapDomainRingHom R H.subtype a * b) =
      a * comapDomain H.subtype H.subtype_injective b := by
  classical
  ext k
  rw [coeff_comapDomain, Finsupp.comapDomain_apply, coeff_mul_apply_left, coeff_mul_apply_left]
  change (Finsupp.mapDomain H.subtype a.coeff).sum (fun g r ↦ r * b.coeff (g⁻¹ * (k : G))) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  dsimp only
  rw [coeff_comapDomain, Finsupp.comapDomain_apply, Subgroup.coe_subtype, Subgroup.coe_mul,
    Subgroup.coe_inv]

private lemma comapDomain_mul_mapDomain_eq {R G : Type*} [Ring R] [Group G] (H : Subgroup G)
    (b : MonoidAlgebra R G) (a : MonoidAlgebra R H) :
    comapDomain H.subtype H.subtype_injective (b * mapDomainRingHom R H.subtype a) =
      comapDomain H.subtype H.subtype_injective b * a := by
  classical
  ext k
  rw [coeff_comapDomain, Finsupp.comapDomain_apply, coeff_mul_apply_right, coeff_mul_apply_right]
  change (Finsupp.mapDomain H.subtype a.coeff).sum (fun g r ↦ b.coeff ((k : G) * g⁻¹) * r) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  dsimp only
  rw [coeff_comapDomain, Finsupp.comapDomain_apply, Subgroup.coe_subtype, Subgroup.coe_mul,
    Subgroup.coe_inv]

/-- For any subgroup `H` of a group `G`, the subgroup algebra
`(mapDomainRingHom R H.subtype).range` is rationally closed in `MonoidAlgebra R G`. -/
theorem isRationallyClosed_range_mapDomainRingHom_subtype {R G : Type*} [Ring R] [Group G]
    (H : Subgroup G) : Subring.IsRationallyClosed (mapDomainRingHom R H.subtype).range := by
  intro x hx
  obtain ⟨a, ha⟩ := x.2
  obtain ⟨u, hu⟩ := hx
  let b : MonoidAlgebra R G := ↑u⁻¹
  let bH : MonoidAlgebra R H := comapDomain H.subtype H.subtype_injective b
  have h1 : comapDomain H.subtype H.subtype_injective (1 : MonoidAlgebra R G) = 1 := by
    rw [one_def, one_def, ← H.subtype.map_one, comapDomain_single_map]
  have hab : a * bH = 1 := by
    rw [← comapDomain_mapDomain_mul_eq H a b, ha, ← hu, u.mul_inv, h1]
  have hba : bH * a = 1 := by
    rw [← comapDomain_mul_mapDomain_eq H b a, ha, ← hu, u.inv_mul, h1]
  have ha_unit : IsUnit a := ⟨⟨a, bH, hab, hba⟩, rfl⟩
  have hrange : (mapDomainRingHom R H.subtype).rangeRestrict a = x := Subtype.ext ha
  exact hrange ▸ ha_unit.map (mapDomainRingHom R H.subtype).rangeRestrict

end RationalClosure

section RegularRepresentation

variable (R H : Type*) [Ring R] [Fintype H] [DecidableEq H] [Group H]

/-- The right regular matrix representation `MonoidAlgebra R H →+* Matrix H H R` of a finite group
`H`, sending `x` to the matrix `(h₁, h₂) ↦ x.coeff (h₁ * h₂⁻¹)`. -/
def rightRegMatrixHom : MonoidAlgebra R H →+* Matrix H H R where
  toFun x := Matrix.of fun h₁ h₂ ↦ x.coeff (h₁ * h₂⁻¹)
  map_one' := by
    ext h₁ h₂
    simp only [Matrix.of_apply, Matrix.one_apply, one_def, coeff_single, Finsupp.single_apply,
      eq_comm (a := (1 : H)), mul_inv_eq_one]
  map_mul' x y := by
    ext i k
    change (x * y).coeff (i * k⁻¹) =
      ∑ j : H, x.coeff (i * j⁻¹) * y.coeff (j * k⁻¹)
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
    calc
      ∑ h : H, x.coeff h * y.coeff (h⁻¹ * (i * k⁻¹))
        = ∑ j : H, x.coeff (i * j⁻¹) * y.coeff ((i * j⁻¹)⁻¹ * (i * k⁻¹)) := by
          refine Finset.sum_bij (fun h _ ↦ h⁻¹ * i) (fun _ _ ↦ Finset.mem_univ _)
            (fun h₁ _ h₂ _ heq ↦ by
              have hinv : h₁⁻¹ = h₂⁻¹ := mul_right_cancel heq
              exact inv_injective hinv)
            (fun j _ ↦ ⟨i * j⁻¹, Finset.mem_univ _, by simp⟩)
            (fun h _ ↦ by simp)
      _ = ∑ j : H, x.coeff (i * j⁻¹) * y.coeff (j * k⁻¹) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [mul_assoc]
  map_zero' := by ext _ _; simp
  map_add' x y := by ext h₁ h₂; simp

/-- Definitional unfolding of `MonoidAlgebra.rightRegMatrixHom`. -/
theorem rightRegMatrixHom_def :
    ⇑(rightRegMatrixHom R H) = fun x ↦ Matrix.of fun h₁ h₂ ↦ x.coeff (h₁ * h₂⁻¹) := by rfl

/-- Evaluation of `MonoidAlgebra.rightRegMatrixHom`. -/
@[simp, grind =]
theorem rightRegMatrixHom_apply (x : MonoidAlgebra R H) (h₁ h₂ : H) :
    rightRegMatrixHom R H x h₁ h₂ = x.coeff (h₁ * h₂⁻¹) := by rfl

variable {R H}

/-- `MonoidAlgebra.rightRegMatrixHom` is injective. -/
theorem rightRegMatrixHom_injective : Function.Injective (rightRegMatrixHom R H) := by
  intro x y hxy
  ext h
  have h1 := congrFun (congrFun hxy h) 1
  simpa only [rightRegMatrixHom_apply, inv_one, mul_one] using h1

/-- An element `x : MonoidAlgebra R H` of a finite group ring is a unit in `MonoidAlgebra R H` if
and only if `MonoidAlgebra.rightRegMatrixHom R H x` is a unit in `Matrix H H R`. -/
theorem isUnit_iff_isUnit_rightRegMatrixHom {x : MonoidAlgebra R H} :
    IsUnit x ↔ IsUnit (rightRegMatrixHom R H x) := by
  refine ⟨fun hx ↦ hx.map (rightRegMatrixHom R H), fun hx ↦ ?_⟩
  obtain ⟨U, hU⟩ := hx
  let B : Matrix H H R := ↑U⁻¹
  have hMB : rightRegMatrixHom R H x * B = 1 := hU ▸ U.mul_inv
  have hBM : B * rightRegMatrixHom R H x = 1 := hU ▸ U.inv_mul
  have hshift : ∀ (g : H) (i j : H), B (i * g⁻¹) (j * g⁻¹) = B i j := by
    intro g
    let σ := Matrix.reindexRingEquiv R (Equiv.mulRight g)
    have hσM : σ (rightRegMatrixHom R H x) = rightRegMatrixHom R H x := by
      ext i j
      simp [σ, Equiv.mulRight_symm, mul_assoc]
    have hleft : rightRegMatrixHom R H x * σ B = 1 := by
      have := congrArg σ hMB
      simpa only [map_mul, map_one, hσM] using this
    have heq : σ B = B := by
      calc
        σ B = 1 * σ B := (Matrix.one_mul _).symm
        _ = (B * rightRegMatrixHom R H x) * σ B := by rw [hBM]
        _ = B * (rightRegMatrixHom R H x * σ B) := Matrix.mul_assoc _ _ _
        _ = B := by rw [hleft, Matrix.mul_one]
    intro i j
    have hij := congrFun (congrFun heq i) j
    simpa [σ, Equiv.mulRight_symm] using hij
  let y : MonoidAlgebra R H := ∑ u : H, single u (B u 1)
  have hy_coeff (u : H) : y.coeff u = B u 1 := by
    simp [y, coeff_sum, coeff_single, Finsupp.single_apply]
  have hy_mat : rightRegMatrixHom R H y = B := by
    ext i j
    rw [rightRegMatrixHom_apply, hy_coeff]
    have := hshift j i j
    simpa only [mul_inv_cancel] using this
  have hxy : x * y = 1 := rightRegMatrixHom_injective <| by
    rw [map_mul, hy_mat, hMB, map_one]
  have hyx : y * x = 1 := rightRegMatrixHom_injective <| by
    rw [map_mul, hy_mat, hBM, map_one]
  exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩

end RegularRepresentation

section FiniteGroupJacobson

variable {R H : Type*} [Ring R] [Group H] [Finite H]

/-- Over any ring `R` and finite group `H`, if every coefficient of `x : MonoidAlgebra R H` lies in
`Ring.jacobson R`, then `1 - x` is a unit in `MonoidAlgebra R H`. -/
theorem isUnit_one_sub_of_coeff_mem_jacobson {x : MonoidAlgebra R H}
    (hx : ∀ h : H, x.coeff h ∈ Ring.jacobson R) : IsUnit (1 - x) := by
  classical
  have : Fintype H := Fintype.ofFinite H
  rw [isUnit_iff_isUnit_rightRegMatrixHom, map_sub, map_one]
  exact Matrix.isUnit_one_sub_of_mem_jacobson fun i j ↦ by
    simpa only [rightRegMatrixHom_apply] using hx (i * j⁻¹)

/-- Over any ring `R` and finite group `H`, if every coefficient of `x : MonoidAlgebra R H` lies in
`Ring.jacobson R`, then `1 + x` is a unit in `MonoidAlgebra R H`. -/
theorem isUnit_one_add_of_coeff_mem_jacobson {x : MonoidAlgebra R H}
    (hx : ∀ h : H, x.coeff h ∈ Ring.jacobson R) : IsUnit (1 + x) := by
  rw [← sub_neg_eq_add]
  exact isUnit_one_sub_of_coeff_mem_jacobson fun h ↦ (Ring.jacobson R).neg_mem (hx h)

/-- Over any ring `R` and finite group `H`, every element of `MonoidAlgebra R H` all of whose
coefficients lie in `Ring.jacobson R` belongs to `Ring.jacobson (MonoidAlgebra R H)`. -/
theorem mem_jacobson_of_forall_coeff_mem_jacobson {x : MonoidAlgebra R H}
    (hx : ∀ h : H, x.coeff h ∈ Ring.jacobson R) : x ∈ Ring.jacobson (MonoidAlgebra R H) := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  refine isUnit_one_add_of_coeff_mem_jacobson fun h ↦ ?_
  classical
  rw [coeff_mul_apply_left, Finsupp.sum]
  exact Ideal.sum_mem _ fun g _ ↦ (Ring.jacobson R).mul_mem_left (y.coeff g) (hx (g⁻¹ * h))

end FiniteGroupJacobson

section SingleOneLocallyFinite

/-- For any ring `R` and monoid `G`, if `MonoidAlgebra.single (1 : G) r` is quasi-nilpotent in
`MonoidAlgebra R G`, then `r` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_of_isQuasinilpotent_singleOne {R G : Type*} [Ring R] [Monoid G] {r : R}
    (hr : PaperLib.Ring.IsQuasinilpotent (single (1 : G) r)) :
    PaperLib.Ring.IsQuasinilpotent r := by
  rw [Ring.isQuasinilpotent_iff_commute] at hr ⊢; intro x hx
  have hu := hr (single 1 x) (hx.map (singleOneRingHom (R := R) (M := G)))
  have haug := hu.map (MonoidAlgebra.augmentation R G)
  simpa only [map_sub, map_one, map_mul, MonoidAlgebra.augmentation_single] using haug

private lemma commute_coeff_of_commute_single_one {R G : Type*} [Ring R] [Monoid G] {r : R}
    {y : MonoidAlgebra R G} (hy : Commute (single (1 : G) r) y) (g : G) :
    Commute r (y.coeff g) := by
  have hleft : ∀ z : MonoidAlgebra R G, (single (1 : G) r * z).coeff g = r * z.coeff g := by
    intro z
    induction z using induction_linear with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simp only [mul_add, coeff_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂]
    | single m s =>
      classical
      simp only [single_mul_single, one_mul, coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
  have hright : ∀ z : MonoidAlgebra R G, (z * single (1 : G) r).coeff g = z.coeff g * r := by
    intro z
    induction z using induction_linear with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simp only [add_mul, coeff_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂]
    | single m s =>
      classical
      simp only [single_mul_single, mul_one, coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
  have hcoeff := congrArg (fun z : MonoidAlgebra R G ↦ z.coeff g) hy.eq
  rwa [hleft y, hright y] at hcoeff

/-- Over any ring `R` and locally finite group `G`, `MonoidAlgebra.single (1 : G) r` is
quasi-nilpotent in `MonoidAlgebra R G` if and only if `r` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_singleOne_iff_of_isLocallyFinite {R G : Type*} [Ring R] [Group G]
    [TauCeti.Group.IsLocallyFinite G] {r : R} :
    PaperLib.Ring.IsQuasinilpotent (single (1 : G) r) ↔ PaperLib.Ring.IsQuasinilpotent r := by
  refine ⟨isQuasinilpotent_of_isQuasinilpotent_singleOne, fun hr ↦ ?_⟩
  rw [Ring.isQuasinilpotent_iff_commute]; intro y hy
  classical
  let C : Subring R := Subring.centralizer {r}
  have hC : Subring.IsRationallyClosed C := Subring.isRationallyClosed_centralizer {r}
  have hrC_mem : r ∈ C := Subring.mem_centralizer_iff.mpr fun _ h ↦ h ▸ rfl
  let rC : C := ⟨r, hrC_mem⟩
  have hrC_jac : rC ∈ Ring.jacobson C := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro c
    have hc : Commute r c.1 := Subring.mem_centralizer_iff.mp c.2 r rfl
    have hu : IsUnit (1 + r * c.1) := Ring.isQuasinilpotent_iff_one_add.mp hr c.1 hc
    have heq : ((1 + c * rC : C) : R) = 1 + r * c.1 := by
      simp [rC, hc.eq]
    exact hC (heq ▸ hu)
  let H : Subgroup G := Subgroup.closure (y.coeff.support : Set G)
  have : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset y.coeff.support
  have : Fintype H := Fintype.ofFinite H
  have hcoeffC : ∀ g : G, y.coeff g ∈ C := fun g ↦
    Subring.mem_centralizer_iff.mpr fun _ h ↦
      h ▸ (commute_coeff_of_commute_single_one hy g).eq
  let yCH : MonoidAlgebra C H := ∑ h : H, single h ⟨y.coeff h.1, hcoeffC h.1⟩
  let φ : MonoidAlgebra C H →+* MonoidAlgebra R G :=
    (mapDomainRingHom R H.subtype).comp (mapRingHom H C.subtype)
  have hφr : φ (single (1 : H) rC) = single (1 : G) r := by
    simp [φ, rC]
  have hφy : φ yCH = y := by
    ext g
    have hmap : φ yCH = ∑ h : H, single (h : G) (y.coeff (h : G)) := by
      simp only [φ, yCH, RingHom.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp
    rw [hmap, coeff_sum, Finsupp.finsetSum_apply]
    by_cases hg : g ∈ H
    · rw [Finset.sum_eq_single ⟨g, hg⟩]
      · simp
      · intro b _ hbu
        rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff]
        exact fun heq ↦ absurd (Subtype.ext heq) hbu
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · have h0 : y.coeff g = 0 :=
        Finsupp.notMem_support_iff.mp fun hsup ↦ hg (Subgroup.subset_closure hsup)
      rw [h0]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff]
      exact fun heq ↦ absurd (heq ▸ b.2) hg
  have hz_coeff : ∀ h : H, (single (1 : H) rC * yCH).coeff h ∈ Ring.jacobson C := by
    intro h
    have hmul : (single (1 : H) rC * yCH).coeff h = rC * ⟨y.coeff h.1, hcoeffC h.1⟩ := by
      simp only [yCH, Finset.mul_sum, single_mul_single, one_mul, coeff_sum,
        Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single h]
      · simp
      · intro b _ hbh
        rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff]
        exact fun heq ↦ absurd heq hbh
      · exact fun hm ↦ absurd (Finset.mem_univ h) hm
    rw [hmul]
    exact (Ring.jacobson C).mul_mem_right _ hrC_jac
  have huCH : IsUnit (1 - single (1 : H) rC * yCH) :=
    isUnit_one_sub_of_coeff_mem_jacobson hz_coeff
  have hu := huCH.map φ
  simpa only [map_sub, map_one, map_mul, hφr, hφy] using hu

/-- Sharpness witness for `MonoidAlgebra.isQuasinilpotent_singleOne_iff_of_isLocallyFinite`:
`PowerSeries.X` is quasi-nilpotent in `PowerSeries ℚ`, yet `MonoidAlgebra.single 1 PowerSeries.X`
is not quasi-nilpotent in `MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℤ)`. -/
theorem not_isQuasinilpotent_singleOne_X_multiplicativeInt :
    PaperLib.Ring.IsQuasinilpotent (PowerSeries.X : PowerSeries ℚ) ∧
      ¬ PaperLib.Ring.IsQuasinilpotent
        (single (1 : Multiplicative ℤ) (PowerSeries.X : PowerSeries ℚ)) := by
  refine ⟨PowerSeries.isQuasinilpotent_X_rat, fun hq ↦ ?_⟩
  let t : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  have hcomm : Commute (single (1 : Multiplicative ℤ) (PowerSeries.X : PowerSeries ℚ))
      (single t (1 : PowerSeries ℚ)) := by
    simp [Commute, SemiconjBy, single_mul_single]
  obtain ⟨u, hu⟩ := Ring.isQuasinilpotent_iff_commute.mp hq (single t (1 : PowerSeries ℚ)) hcomm
  let w : MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℤ) := ↑u⁻¹
  have hmul : (1 - single (1 : Multiplicative ℤ) (PowerSeries.X : PowerSeries ℚ) *
      single t (1 : PowerSeries ℚ)) * w = 1 := hu.symm ▸ u.mul_inv
  have hrec (k : ℤ) :
      w.coeff (Multiplicative.ofAdd k) -
        PowerSeries.X * w.coeff (Multiplicative.ofAdd (k - 1)) =
        if k = 0 then (1 : PowerSeries ℚ) else 0 := by
    have hcoeff := congrArg (fun z : MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℤ) ↦
      z.coeff (Multiplicative.ofAdd k)) hmul
    have hstep : ((1 - single (1 : Multiplicative ℤ) (PowerSeries.X : PowerSeries ℚ) *
        single t (1 : PowerSeries ℚ)) * w).coeff (Multiplicative.ofAdd k) =
        w.coeff (Multiplicative.ofAdd k) -
          PowerSeries.X * w.coeff (Multiplicative.ofAdd (k - 1)) := by
      have hmul_single :
          single (1 : Multiplicative ℤ) (PowerSeries.X : PowerSeries ℚ) *
            single t (1 : PowerSeries ℚ) = single t (PowerSeries.X : PowerSeries ℚ) := by
        simp [single_mul_single]
      rw [hmul_single, sub_mul, one_mul, coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        coeff_single_mul_apply]
      have hinv : t⁻¹ * Multiplicative.ofAdd k = Multiplicative.ofAdd (k - 1) :=
        Multiplicative.toAdd.injective (by simp [t, sub_eq_add_neg, add_comm])
      rw [hinv]
    have h1 : (1 : MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℤ)).coeff
        (Multiplicative.ofAdd k) = if k = 0 then (1 : PowerSeries ℚ) else 0 := by
      rw [one_def, coeff_single, Finsupp.single_apply]
      by_cases hk : k = 0
      · subst hk; rw [ite_eq_left rfl]; rfl
      · rw [ite_eq_right hk, ite_eq_right]
        exact fun h ↦ hk (Multiplicative.ofAdd.injective h.symm)
    rw [hstep, h1] at hcoeff
    exact hcoeff
  have hneg : ∀ k : ℤ, k < 0 → w.coeff (Multiplicative.ofAdd k) = 0 := by
    by_cases hne : w.coeff.support.Nonempty
    · obtain ⟨m0, _, hm0⟩ := (w.coeff.support.image Multiplicative.toAdd).exists_min_image
        (fun x : ℤ ↦ x) (hne.image _)
      have hmin : ∀ j : ℤ, j < m0 → w.coeff (Multiplicative.ofAdd j) = 0 := fun j hj ↦ by
        by_contra hnz
        have hj_mem : j ∈ w.coeff.support.image Multiplicative.toAdd :=
          Finset.mem_image.mpr ⟨Multiplicative.ofAdd j, Finsupp.mem_support_iff.mpr hnz, rfl⟩
        exact absurd (hm0 j hj_mem) (not_le_of_gt hj)
      have hstep_neg : ∀ n : ℕ, ∀ j : ℤ, j < 0 → j - m0 < (n : ℤ) →
          w.coeff (Multiplicative.ofAdd j) = 0 := by
        intro n
        induction n with
        | zero => exact fun j _ hj ↦ hmin j (by omega)
        | succ n ih =>
          intro j hj hbd
          have hk := hrec j
          rw [ite_eq_right hj.ne, sub_eq_zero] at hk
          rw [hk, ih (j - 1) (by omega) (by omega), mul_zero]
      exact fun k hk ↦ hstep_neg ((k - m0).toNat + 1) k hk (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      exact fun k _ ↦ by rw [hne]; rfl
  have hpow : ∀ n : ℕ,
      w.coeff (Multiplicative.ofAdd (n : ℤ)) = (PowerSeries.X : PowerSeries ℚ) ^ n := by
    intro n
    induction n with
    | zero =>
      have hk := hrec 0
      rw [ite_eq_left rfl, show (0 : ℤ) - 1 = -1 from rfl, hneg (-1) (by omega),
        mul_zero, sub_zero] at hk
      simpa using hk
    | succ n ih =>
      have hk := hrec (n + 1 : ℤ)
      rw [ite_eq_right (by omega), sub_eq_zero] at hk
      rw [Nat.cast_succ, hk, show (n : ℤ) + 1 - 1 = (n : ℤ) by omega, ih, pow_succ']
  obtain ⟨N, hN⟩ : ∃ N : ℕ, w.coeff (Multiplicative.ofAdd (N : ℤ)) = 0 := by
    by_cases hne : w.coeff.support.Nonempty
    · obtain ⟨M0, _, hM0⟩ := (w.coeff.support.image Multiplicative.toAdd).exists_max_image
        (fun x : ℤ ↦ x) (hne.image _)
      refine ⟨M0.toNat + 1, ?_⟩
      by_contra hnz
      have hmem : ((M0.toNat + 1 : ℕ) : ℤ) ∈ w.coeff.support.image Multiplicative.toAdd :=
        Finset.mem_image.mpr
          ⟨Multiplicative.ofAdd ((M0.toNat + 1 : ℕ) : ℤ), Finsupp.mem_support_iff.mpr hnz, rfl⟩
      have hle := hM0 _ hmem
      omega
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      exact ⟨0, by rw [hne]; rfl⟩
  rw [hpow N] at hN
  exact PowerSeries.not_isNilpotent_X_rat ⟨N, hN⟩

end SingleOneLocallyFinite

section ConnellZhou

private lemma map_pow_mem_pow {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (I : Ideal A)
    {J : Ideal B} (hIJ : ∀ a ∈ I, f a ∈ J) : ∀ (m : ℕ) {x : A}, x ∈ I ^ m → f x ∈ J ^ m
  | 0, x, _ => by
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | m + 1, x, hx => by
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [map_mul]
      exact Ideal.mul_mem_mul (map_pow_mem_pow f I hIJ m ha) (hIJ b hb)
    · rw [map_add]
      exact (J ^ m * J).add_mem hu hv

private lemma ideal_pow_mul {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] (m k : ℕ) :
    I ^ (m * k) = (I ^ m) ^ k := by
  induction k with
  | zero => simp [Submodule.pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, Ideal.IsTwoSided.pow_add, Submodule.pow_succ, ih]

private lemma isNilpotent_ker_augmentation_of_card {S : Type*} [Ring S] (p : ℕ) [Fact p.Prime]
    (hpS : (p : S) = 0) :
    ∀ (n : ℕ) (H : Type*) [Group H] [Finite H], IsPGroup p H → Nat.card H = n →
      IsNilpotent (RingHom.ker (MonoidAlgebra.augmentation S H)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hpH hcard
    rcases subsingleton_or_nontrivial H with hsub | hnt
    · refine ⟨1, ?_⟩
      rw [Submodule.pow_one, Ideal.zero_eq_bot, eq_bot_iff]
      intro x hx
      rw [RingHom.mem_ker] at hx
      have hx1 : x = single 1 (x.coeff 1) := by ext h; simp [Subsingleton.elim h 1]
      have hcoeff : x.coeff 1 = 0 := by
        rw [← MonoidAlgebra.augmentation_single (R := S) (1 : H) (x.coeff 1), ← hx1]
        exact hx
      rw [Submodule.mem_bot, hx1, hcoeff, single_zero]
    · have : Nontrivial (Subgroup.center H) := hpH.center_nontrivial
      have hpCenter : IsPGroup p (Subgroup.center H) := hpH.to_subgroup (Subgroup.center H)
      obtain ⟨k, hkpos, hkcard⟩ := hpCenter.nontrivial_iff_card.mp inferInstance
      have hdvd : p ∣ Nat.card (Subgroup.center H) := hkcard ▸ dvd_pow_self p hkpos.ne'
      obtain ⟨z₀, hz₀⟩ := exists_prime_orderOf_dvd_card' p hdvd
      let z : H := z₀.1
      have hz_center : z ∈ Subgroup.center H := z₀.2
      have hz_ord : orderOf z = p := by simpa only [z, Subgroup.orderOf_coe] using hz₀
      let N : Subgroup H := Subgroup.zpowers z
      have : N.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz_center)
      have hcardN : Nat.card N = p := by rw [Nat.card_zpowers, hz_ord]
      have hcard_lt : Nat.card (H ⧸ N) < n := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        rw [hcard, hcardN] at hmul
        have hpos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
        nlinarith
      obtain ⟨m, hm⟩ := ih (Nat.card (H ⧸ N)) hcard_lt (H ⧸ N) (hpH.to_quotient N) rfl
      let π : MonoidAlgebra S H →+* MonoidAlgebra S (H ⧸ N) :=
        mapDomainRingHom S (QuotientGroup.mk' N)
      have hle_ker :
          (RingHom.ker (MonoidAlgebra.augmentation S H)) ^ m ≤ RingHom.ker π := by
        intro y hy
        rw [RingHom.mem_ker]
        have hmem : π y ∈ (RingHom.ker (MonoidAlgebra.augmentation S (H ⧸ N))) ^ m := by
          refine map_pow_mem_pow π _ (fun a ha ↦ ?_) m hy
          rw [RingHom.mem_ker] at ha ⊢
          have hcomp := RingHom.congr_fun
            (MonoidAlgebra.augmentation_comp_mapDomainRingHom S (QuotientGroup.mk' N)) a
          simpa only [RingHom.comp_apply, π, ha] using hcomp
        rwa [hm, Ideal.zero_eq_bot, Submodule.mem_bot] at hmem
      let u : MonoidAlgebra S H := single z (1 : S) - 1
      have hker_le_span : RingHom.ker π ≤ Ideal.span {u} := by
        rw [TauCeti.MonoidAlgebra.ker_mapDomainRingHom_eq_span, Ideal.span_le]
        rintro _ ⟨q, rfl⟩
        have hq_mem : (q : H) ∈ Subgroup.closure {z} := by
          rw [← Subgroup.zpowers_eq_closure]
          exact (QuotientGroup.ker_mk' N).le q.2
        change single (q : H) (1 : S) - 1 ∈ Ideal.span {u}
        simpa only [u, Set.image_singleton] using
          TauCeti.MonoidAlgebra.single_sub_one_mem_span_of_mem_closure S hq_mem
      have hu_center : u ∈ Set.center (MonoidAlgebra S H) := by
        rw [Semigroup.mem_center_iff]
        intro a
        induction a using induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
        | single g s =>
          have hgz : g * z = z * g := Subgroup.mem_center_iff.mp hz_center g
          simp only [u, mul_sub, sub_mul, mul_one, one_mul, single_mul_single, hgz]
      have : (Ideal.span {u}).IsTwoSided :=
        Ideal.isTwoSided_span_of_subset_center (Set.singleton_subset_iff.mpr hu_center)
      have hp_zero : (p : MonoidAlgebra S H) = 0 := by
        have hp1 : ∀ t : ℕ, (t : MonoidAlgebra S H) = single (1 : H) (t : S) := fun t ↦ by
          induction t with
          | zero => simp
          | succ k ihp => rw [Nat.cast_succ, Nat.cast_succ, ihp, one_def, single_add]
        rw [hp1 p, hpS, single_zero]
      have hzp : (single z (1 : S)) ^ p = 1 := by
        have hpow_single : ∀ t : ℕ, (single z (1 : S)) ^ t = single (z ^ t) (1 : S) := fun t ↦ by
          induction t with
          | zero => simp [one_def]
          | succ t iht => rw [pow_succ, iht, single_mul_single, mul_one, pow_succ]
        rw [hpow_single p, ← hz_ord, pow_orderOf_eq_one, one_def]
      have hu_pow : u ^ p = 0 := by
        have hcomm_one : Commute (single z (1 : S)) (-1) := Commute.neg_right (Commute.one_right _)
        have hbin := hcomm_one.add_pow_prime_eq' (Fact.out : p.Prime)
        rw [show single z (1 : S) + (-1) = u from (sub_eq_add_neg _ _).symm] at hbin
        rw [hbin, hp_zero, zero_mul, add_zero, hzp]
        rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
        · calc
            (1 : MonoidAlgebra S H) + (-1) ^ 2 = 1 + 1 := by simp
            _ = (2 : MonoidAlgebra S H) := one_add_one_eq_two
            _ = 0 := hp_zero
        · rw [hodd.neg_one_pow, add_neg_cancel]
      have hspan_pow : (Ideal.span {u}) ^ p = ⊥ := by
        rw [Ideal.span_singleton_pow, hu_pow, Ideal.span_singleton_zero]
      refine ⟨m * p, ?_⟩
      rw [ideal_pow_mul, Ideal.zero_eq_bot, ← le_bot_iff, ← hspan_pow]
      exact Ideal.pow_right_mono (hle_ker.trans hker_le_span) p

/-- Over any ring `S` satisfying `(p : S) = 0` for a prime `p` and any finite `p`-group `H`, the
augmentation ideal `RingHom.ker (TauCeti.MonoidAlgebra.augmentation S H)` is nilpotent. -/
theorem isNilpotent_ker_augmentation_of_finite_isPGroup {S H : Type*} [Ring S] [Group H] [Finite H]
    (p : ℕ) [Fact p.Prime] (hpS : (p : S) = 0) (hpH : IsPGroup p H) :
    IsNilpotent (RingHom.ker (MonoidAlgebra.augmentation S H)) :=
  isNilpotent_ker_augmentation_of_card p hpS (Nat.card H) H hpH rfl

/-- Over any ring `S` satisfying `(p : S) = 0` for a prime `p` and any finite `p`-group `H`, every
element of the augmentation kernel `RingHom.ker (TauCeti.MonoidAlgebra.augmentation S H)` is
nilpotent. -/
theorem isNilpotent_of_mem_ker_augmentation_of_finite_isPGroup {S H : Type*} [Ring S] [Group H]
    [Finite H] (p : ℕ) [Fact p.Prime] (hpS : (p : S) = 0) (hpH : IsPGroup p H)
    {x : MonoidAlgebra S H} (hx : x ∈ RingHom.ker (MonoidAlgebra.augmentation S H)) :
    IsNilpotent x := by
  obtain ⟨k, hk⟩ := isNilpotent_ker_augmentation_of_finite_isPGroup p hpS hpH
  refine ⟨k, ?_⟩
  have hxpow : x ^ k ∈ (RingHom.ker (MonoidAlgebra.augmentation S H)) ^ k :=
    Ideal.pow_mem_pow hx k
  rwa [hk, Ideal.zero_eq_bot, Submodule.mem_bot] at hxpow

/-- **Connell--Zhou theorem**: if `p` is prime, `(p : R) ∈ Ring.jacobson R`, and `G` is a locally
finite `p`-group, then the augmentation ideal `RingHom.ker (TauCeti.MonoidAlgebra.augmentation R G)`
is contained in `Ring.jacobson (MonoidAlgebra R G)`. -/
theorem augmentation_ker_le_jacobson_of_isLocallyFinite_isPGroup {R G : Type*} [Ring R] [Group G]
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ Ring.jacobson R)
    (hloc : TauCeti.Group.IsLocallyFinite G) (hpG : IsPGroup p G) :
    RingHom.ker (MonoidAlgebra.augmentation R G) ≤ Ring.jacobson (MonoidAlgebra R G) := by
  intro x hx
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  let z : MonoidAlgebra R G := y * x
  have hz_ker : z ∈ RingHom.ker (MonoidAlgebra.augmentation R G) :=
    (RingHom.ker (MonoidAlgebra.augmentation R G)).mul_mem_left y hx
  let H : Subgroup G := Subgroup.closure (z.coeff.support : Set G)
  have : Finite H := hloc.finite_closure_finset z.coeff.support
  have hpH : IsPGroup p H := hpG.to_subgroup H
  let zH : MonoidAlgebra R H := comapDomain H.subtype H.subtype_injective z
  have hzH_map : mapDomainRingHom R H.subtype zH = z := by
    rw [mapDomainRingHom_apply]
    exact mapDomain_comapDomain
      (fun g hg ↦ ⟨⟨g, Subgroup.subset_closure hg⟩, rfl⟩) H.subtype_injective
  have hzH_ker : zH ∈ RingHom.ker (MonoidAlgebra.augmentation R H) := by
    rw [RingHom.mem_ker] at hz_ker ⊢
    have hcomp := RingHom.congr_fun
      (MonoidAlgebra.augmentation_comp_mapDomainRingHom R H.subtype) zH
    rw [RingHom.comp_apply, hzH_map] at hcomp
    exact hcomp.symm.trans hz_ker
  let S := R ⧸ Ring.jacobson R
  let π : R →+* S := Ideal.Quotient.mk (Ring.jacobson R)
  have hpS : (p : S) = 0 := by
    rw [← map_natCast π p, Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  let πH : MonoidAlgebra R H →+* MonoidAlgebra S H := mapRingHom H π
  have hπH_surj : Function.Surjective πH :=
    map_surjective π.toAddMonoidHom Ideal.Quotient.mk_surjective
  have hπH_zH : πH zH ∈ RingHom.ker (MonoidAlgebra.augmentation S H) := by
    rw [RingHom.mem_ker]
    have haug_π :
        (MonoidAlgebra.augmentation S H).comp πH =
          π.comp (MonoidAlgebra.augmentation R H) := by
      apply ringHom_ext
      · intro r; simp [πH]
      · intro h; simp [πH]
    have h1 := RingHom.congr_fun haug_π zH
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mem_ker.mp hzH_ker, map_zero] at h1
    exact h1
  have hnil : IsNilpotent (πH zH) :=
    isNilpotent_of_mem_ker_augmentation_of_finite_isPGroup p hpS hpH hπH_zH
  have huS : IsUnit (πH (1 + zH)) := by
    rw [map_add, map_one, add_comm]
    exact hnil.isUnit_add_one
  obtain ⟨u, hu⟩ := huS
  obtain ⟨w, hw⟩ := hπH_surj (↑u⁻¹ : MonoidAlgebra S H)
  have hleft_jac : ∀ h : H, ((1 + zH) * w - 1).coeff h ∈ Ring.jacobson R := by
    intro h
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (((1 + zH) * w - 1).coeff h) = 0
    rw [← coeff_mapRingHom π]
    change (πH ((1 + zH) * w - 1)).coeff h = 0
    rw [map_sub, map_mul, map_one, ← hu, hw, u.mul_inv, sub_self, coeff_zero]
    rfl
  have hright_jac : ∀ h : H, (w * (1 + zH) - 1).coeff h ∈ Ring.jacobson R := by
    intro h
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π ((w * (1 + zH) - 1).coeff h) = 0
    rw [← coeff_mapRingHom π]
    change (πH (w * (1 + zH) - 1)).coeff h = 0
    rw [map_sub, map_mul, map_one, ← hu, hw, u.inv_mul, sub_self, coeff_zero]
    rfl
  have hu_left : IsUnit ((1 + zH) * w) := by
    have heq : (1 + zH) * w = 1 + ((1 + zH) * w - 1) := (add_sub_cancel 1 _).symm
    rw [heq]
    exact isUnit_one_add_of_coeff_mem_jacobson hleft_jac
  have hu_right : IsUnit (w * (1 + zH)) := by
    have heq : w * (1 + zH) = 1 + (w * (1 + zH) - 1) := (add_sub_cancel 1 _).symm
    rw [heq]
    exact isUnit_one_add_of_coeff_mem_jacobson hright_jac
  obtain ⟨vr, hvr⟩ := hu_left
  obtain ⟨vl, hvl⟩ := hu_right
  have hzH_unit : IsUnit (1 + zH) := isUnit_iff_exists_and_exists.mpr
    ⟨⟨w * ↑vr⁻¹, by rw [← mul_assoc, ← hvr, vr.mul_inv]⟩,
     ⟨↑vl⁻¹ * w, by rw [mul_assoc, ← hvl, vl.inv_mul]⟩⟩
  have hz_unit := hzH_unit.map (mapDomainRingHom R H.subtype)
  simpa only [map_add, map_one, hzH_map] using hz_unit

/-- Over a ring `R` with `(p : R) ∈ Ring.jacobson R` and a locally finite `p`-group `G`, an
element `x : MonoidAlgebra R G` is a unit if and only if its augmentation
`TauCeti.MonoidAlgebra.augmentation R G x` is a unit in `R`. -/
theorem isUnit_iff_augmentation_of_isLocallyFinite_isPGroup {R G : Type*} [Ring R] [Group G]
    (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ Ring.jacobson R)
    (hloc : TauCeti.Group.IsLocallyFinite G) (hpG : IsPGroup p G) {x : MonoidAlgebra R G} :
    IsUnit x ↔ IsUnit (MonoidAlgebra.augmentation R G x) := by
  have hsurj : Function.Surjective (MonoidAlgebra.augmentation R G) :=
    fun r ↦ ⟨single 1 r, by simp⟩
  have : IsLocalHom (MonoidAlgebra.augmentation R G) :=
    _root_.Ring.isLocalHom_of_surjective_of_ker_le_jacobson hsurj
      (augmentation_ker_le_jacobson_of_isLocallyFinite_isPGroup p hp hloc hpG)
  exact (isUnit_map_iff (MonoidAlgebra.augmentation R G) x).symm

/-- Over a ring `R` with `(p : R) ∈ Ring.jacobson R` and a locally finite `p`-group `G`, an
element `x : MonoidAlgebra R G` is quasi-nilpotent whenever its augmentation
`TauCeti.MonoidAlgebra.augmentation R G x` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_of_augmentation_of_isLocallyFinite_isPGroup {R G : Type*} [Ring R]
    [Group G] (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ Ring.jacobson R)
    (hloc : TauCeti.Group.IsLocallyFinite G) (hpG : IsPGroup p G) {x : MonoidAlgebra R G}
    (hx : PaperLib.Ring.IsQuasinilpotent (MonoidAlgebra.augmentation R G x)) :
    PaperLib.Ring.IsQuasinilpotent x := by
  rw [Ring.isQuasinilpotent_iff_commute] at hx ⊢; intro y hy
  have hcomm := hy.map (MonoidAlgebra.augmentation R G)
  rw [isUnit_iff_augmentation_of_isLocallyFinite_isPGroup p hp hloc hpG, map_sub, map_one, map_mul]
  exact hx _ hcomm

end ConnellZhou

end MonoidAlgebra

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

namespace FormalTriangular

open _root_.FormalTriangular

private theorem zmod_four_quasinilpotent_witness :
    (⟨1, 0, 0⟩ : FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) * ⟨0, 1, 0⟩ ≠
      ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ ∧
    PaperLib.Ring.IsQuasinilpotent (⟨2, 1, 2⟩ : FormalTriangular (ZMod 4) (ZMod 4) (ZMod 4)) ∧
    ¬ PaperLib.Ring.IsQuasinilpotent (diagInl (ZMod 4) (ZMod 4) (ZMod 4) (3, 2)) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h01 := congrArg offDiag h
    simp at h01
  · exact isQuasinilpotent_mk_of_isQuasinilpotent ZMod.isQuasinilpotent_two_four
      ZMod.isQuasinilpotent_two_four 1
  · rw [isQuasinilpotent_diagInl_iff]
    exact fun h ↦ ZMod.not_isQuasinilpotent_three_four h.1

end FormalTriangular

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

private theorem matrix_zmod_four_quasinilpotent_witness :
    _root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 4) * _root_.Matrix.single 1 1 1 ≠
      _root_.Matrix.single 1 1 1 * _root_.Matrix.single 0 1 1 ∧
    PaperLib.Ring.IsQuasinilpotent
      ((inl (_root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 4)) +
        inr (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4))) :
        TrivSqZeroExt (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4))
          (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4))) ∧
    ¬ PaperLib.Ring.IsQuasinilpotent
      (inl (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) :
        TrivSqZeroExt (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4))
          (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4))) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  let e01 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4) := _root_.Matrix.single 0 1 1
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
  · have he01 : PaperLib.Ring.IsQuasinilpotent e01 :=
      PaperLib.Ring.isQuasinilpotent_of_isNilpotent ⟨2, by simp [e01, sq]⟩
    exact isQuasinilpotent_mk_of_isQuasinilpotent he01 (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4))
  · rw [isQuasinilpotent_inl_iff]
    exact Ring.not_isQuasinilpotent_one

end TrivSqZeroExt

namespace Matrix

open _root_.Matrix

private theorem upperTriangular_zmod_four_quasinilpotent_witness :
    (⟨single 0 0 1, single_mem_upperTriangularSubring le_rfl 1⟩ :
        upperTriangularSubring (Fin 2) (ZMod 4)) *
      ⟨single 0 1 1, single_mem_upperTriangularSubring (by decide) 1⟩ ≠
      ⟨single 0 1 1, single_mem_upperTriangularSubring (by decide) 1⟩ *
        ⟨single 0 0 1, single_mem_upperTriangularSubring le_rfl 1⟩ ∧
    PaperLib.Ring.IsQuasinilpotent
      (⟨!![(2 : ZMod 4), 1; 0, 2], mem_upperTriangularSubring.mpr
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩ :
        upperTriangularSubring (Fin 2) (ZMod 4)) ∧
    ¬ PaperLib.Ring.IsQuasinilpotent (piToUpperTriangularRingHom (Fin 2) (ZMod 4) ![3, 2]) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp at h01
  · refine isQuasinilpotent_of_forall_diag_upperTriangularSubring fun i ↦ ?_
    fin_cases i <;> exact ZMod.isQuasinilpotent_two_four
  · rw [isQuasinilpotent_piToUpperTriangularRingHom_iff]
    intro h
    exact ZMod.not_isQuasinilpotent_three_four (h 0)

end Matrix

namespace PowerSeries

open _root_.PowerSeries

private theorem matrix_zmod_four_quasinilpotent_witness :
    PaperLib.Ring.IsQuasinilpotent
      (C (_root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 4)) + X) ∧
    ¬ PaperLib.Ring.IsQuasinilpotent (C (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4))) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨isQuasinilpotent_of_isQuasinilpotent_constantCoeff ?_, ?_⟩
  · simp only [map_add, constantCoeff_C, constantCoeff_X, add_zero]
    exact PaperLib.Ring.isQuasinilpotent_of_isNilpotent ⟨2, by simp [sq]⟩
  · rw [isQuasinilpotent_C_iff]
    exact Ring.not_isQuasinilpotent_one

end PowerSeries

namespace Polynomial

open _root_.Polynomial
open scoped Polynomial

private theorem quotient_X_pow_matrix_zmod_four_quasinilpotent_witness :
    PaperLib.Ring.IsQuasinilpotent
      (Ideal.Quotient.mk (Ideal.span {(X ^ 2 : (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4))[X])})
        (C (2 • (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4))) + X)) ∧
    ¬ PaperLib.Ring.IsQuasinilpotent
      (Ideal.Quotient.mk (Ideal.span {(X ^ 2 : (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4))[X])})
        (C (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)))) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨isQuasinilpotent_quotient_X_pow_of_constantCoeff (by decide : 1 ≤ 2) ?_, ?_⟩
  · simp only [coeff_add, coeff_C_zero, coeff_X_zero, add_zero]
    refine PaperLib.Ring.isQuasinilpotent_of_mem_jacobson ?_
    rw [PaperLib.Ring.mem_jacobson_matrix_iff]
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa using _root_.Ring.two_mem_jacobson_zmod_four
    · simp [hij]
  · rw [isQuasinilpotent_quotient_X_pow_C_iff (by decide : 1 ≤ 2)]
    exact Ring.not_isQuasinilpotent_one

end Polynomial

namespace MonoidAlgebra

open _root_.MonoidAlgebra

private theorem matrix_zmod_four_zmod_two_witness :
    let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    (2 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈
      _root_.Ring.jacobson (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) ∧
    IsPGroup 2 (Multiplicative (ZMod 2)) ∧
    (single (1 : Multiplicative (ZMod 2)) (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) -
      single g 1) ∈
      _root_.Ring.jacobson
        (MonoidAlgebra (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) (Multiplicative (ZMod 2))) ∧
    PaperLib.Ring.IsQuasinilpotent
      (single (1 : Multiplicative (ZMod 2))
        (1 + _root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 4)) - single g 1) ∧
    ¬ PaperLib.Ring.IsQuasinilpotent
      (single (1 : Multiplicative (ZMod 2)) (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4))) := by
  intro g
  have : Fact (1 < 4) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2R : (2 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈
      _root_.Ring.jacobson (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
    rw [PaperLib.Ring.mem_jacobson_matrix_iff]
    intro i j
    rw [_root_.Matrix.ofNat_apply]
    by_cases hij : i = j
    · subst hij
      simpa using _root_.Ring.two_mem_jacobson_zmod_four
    · simp [hij]
  have hpH : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card, ZMod.card 2])
  have hloc : TauCeti.Group.IsLocallyFinite (Multiplicative (ZMod 2)) :=
    TauCeti.Group.IsLocallyFinite.of_finite
  have hker : (single (1 : Multiplicative (ZMod 2)) (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) -
      single g 1) ∈
      RingHom.ker (_root_.MonoidAlgebra.augmentation (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4))
        (Multiplicative (ZMod 2))) := by
    rw [RingHom.mem_ker, map_sub, _root_.MonoidAlgebra.augmentation_single,
      _root_.MonoidAlgebra.augmentation_single, sub_self]
  have hqn_aug : PaperLib.Ring.IsQuasinilpotent
      (_root_.MonoidAlgebra.augmentation (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4))
        (Multiplicative (ZMod 2))
        (single 1 (1 + _root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 4)) -
          single g 1)) := by
    rw [map_sub, _root_.MonoidAlgebra.augmentation_single,
      _root_.MonoidAlgebra.augmentation_single, add_sub_cancel_left]
    exact PaperLib.Ring.isQuasinilpotent_of_isNilpotent ⟨2, by simp [sq]⟩
  refine ⟨h2R, hpH,
    augmentation_ker_le_jacobson_of_isLocallyFinite_isPGroup 2 h2R hloc hpH hker,
    isQuasinilpotent_of_augmentation_of_isLocallyFinite_isPGroup 2 h2R hloc hpH hqn_aug, ?_⟩
  rw [isQuasinilpotent_singleOne_iff_of_isLocallyFinite]
  exact Ring.not_isQuasinilpotent_one

end MonoidAlgebra

end PaperLib
