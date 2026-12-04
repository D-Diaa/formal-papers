module

public import TauCeti.Algebra.BrauerGroup.Splitting
public import TauCeti.Algebra.CentralSimple.Index
public import TauCeti.Algebra.CentralSimple.Quaternion
public import TauCeti.RingTheory.Semisimple.PrimitiveIdempotent
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Reduced Dimension of Modules, Severi--Brauer Ideals, and Châtelet's Splitting Criterion

For a field `K` and a finite-dimensional central simple `K`-algebra `A` of degree `d = deg K A ≥ 1`
and Schur index `i = index K A ≥ 1`, every finitely generated left `A`-module `M` has `K`-dimension
divisible by `d * i`. Thus `reducedDim K A M = finrank K M / deg K A` is an exact, additive,
base-change-invariant complete isomorphism invariant of finitely generated left `A`-modules. This
module establishes the reduced dimension calculus, Severi--Brauer left and right ideals, Châtelet's
splitting theorem (over `K`, in `BrauerGroup K`, and over extensions `F / K`), primitive-idempotent
generation, and concrete matrix and quaternion witnesses.

## Main declarations

* `PaperLib.Algebra.reducedDim`: reduced dimension `Module.finrank K M / deg K A`, with exact
  divisibility (`deg_mul_index_dvd_finrank`, `deg_dvd_finrank`, `deg_mul_reducedDim`,
  `index_dvd_reducedDim`), regular value (`reducedDim_self`), vanishing (`reducedDim_eq_zero_iff`),
  additivity (`reducedDim_prod`, `reducedDim_eq_add_of_exact`), base-change invariance
  (`reducedDim_baseChange`), and module classification (`nonempty_linearEquiv_iff_reducedDim_eq`).
* `PaperLib.Algebra.IsSeveriBrauerIdeal`, `PaperLib.Algebra.IsSeveriBrauerRightIdeal`,
  `PaperLib.Algebra.rightIdealOrderIso`: Severi--Brauer left and right ideals and the canonical
  order isomorphism `Submodule Aᵐᵒᵖ A ≃o Ideal Aᵐᵒᵖ`.
* `PaperLib.Algebra.isSimpleModule_iff_reducedDim_eq_index`,
  `PaperLib.Algebra.isSimpleModule_ideal_iff_finrank_eq_deg_mul_index`: simple-module and minimal
  left-ideal characterization via the Schur index.
* `PaperLib.Algebra.tfae_isSplittingField_self`, `PaperLib.Algebra.tfae_mk_brauerGroup_eq_one`,
  `PaperLib.Algebra.isSplittingField_self_iff_exists_isSeveriBrauerIdeal`,
  `PaperLib.Algebra.isSplittingField_iff_exists_isSeveriBrauerIdeal`: Châtelet's splitting theorem
  over `K`, in `BrauerGroup K`, and over extensions `F / K`, plus primitive-idempotent generation
  (`IsSeveriBrauerIdeal.isSimpleModule`, `IsSeveriBrauerIdeal.exists_isPrimitiveIdempotent`).
* `PaperLib.Algebra.matrixColIdeal`, `PaperLib.Algebra.isSeveriBrauerIdeal_matrixColIdeal`,
  `PaperLib.Algebra.not_exists_isSeveriBrauerIdeal_real_quaternion`,
  `PaperLib.Algebra.exists_isSeveriBrauerIdeal_complex_quaternion`: active witnesses.
-/

public section

open scoped TensorProduct _root_.Quaternion

namespace PaperLib.Algebra

open TauCeti TauCeti.Algebra

universe u v w

/-! ### Opposite-algebra invariants for degree and splitting -/

section OppositeInvariants

variable (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]

/-- Passing to the opposite algebra `Aᵐᵒᵖ` preserves the degree over `K`. -/
@[simp]
theorem deg_mulOpposite : deg K Aᵐᵒᵖ = deg K A :=
  deg_eq_of_finrank_eq (MulOpposite.opLinearEquiv K (M := A)).symm.finrank_eq

/-- If a field extension `L / K` splits a `K`-algebra `A`, then `L` also splits `Aᵐᵒᵖ`. -/
theorem IsSplittingField.mulOpposite {L : Type*} [Field L] [Algebra K L]
    (h : IsSplittingField K A L) : IsSplittingField K Aᵐᵒᵖ L := by
  obtain ⟨n, ⟨e⟩⟩ := (isSplittingField_iff K A L).1 h
  refine (isSplittingField_iff K Aᵐᵒᵖ L).2 ⟨n, ⟨?_⟩⟩
  exact (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv K L A).trans <|
    e.op.trans <| AlgEquiv.mopMatrix.symm.trans <|
      AlgEquiv.mapMatrix (AlgEquiv.toOpposite L L).symm

/-- A field extension `L / K` splits `Aᵐᵒᵖ` if and only if it splits `A`. -/
@[simp]
theorem isSplittingField_mulOpposite_iff (L : Type*) [Field L] [Algebra K L] :
    IsSplittingField K Aᵐᵒᵖ L ↔ IsSplittingField K A L :=
  ⟨fun h ↦ IsSplittingField.of_algEquiv K Aᵐᵒᵖᵐᵒᵖ L (AlgEquiv.opOp K A).symm
      (IsSplittingField.mulOpposite K Aᵐᵒᵖ h),
    IsSplittingField.mulOpposite K A⟩

end OppositeInvariants

/-! ### Reduced dimension of modules and Severi--Brauer left and right ideals -/

section Defs

/-- The **reduced dimension** `rdim_{K, A}(M) = dim_K(M) / deg_K(A)` of a left `A`-module `M`
with compatible `K`-action (`[IsScalarTower K A M]`). For a central simple `K`-algebra `A` and
finitely generated `M`, `M` is finite-dimensional over `K` (`finiteDimensional_of_moduleFinite`)
and `deg K A ∣ finrank K M` (`deg_mul_reducedDim`); when `¬ FiniteDimensional K M`, both vanish. -/
noncomputable def reducedDim (K A M : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] : ℕ :=
  Module.finrank K M / deg K A

/-- Definitional formula for `PaperLib.Algebra.reducedDim`. -/
theorem reducedDim_def (K A M : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] :
    reducedDim K A M = Module.finrank K M / deg K A := (rfl)

/-- `reducedDim K A` vanishes on any subsingleton module. -/
@[simp, grind =]
theorem reducedDim_of_subsingleton (K A M : Type*) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Subsingleton M] :
    reducedDim K A M = 0 := by
  rw [reducedDim_def, Module.finrank_zero_of_subsingleton, Nat.zero_div]

/-- `A`-linearly isomorphic left `A`-modules have equal reduced dimension over `K`. -/
theorem reducedDim_congr (K A : Type*) {M N : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N]
    (e : M ≃ₗ[A] N) : reducedDim K A M = reducedDim K A N := by
  rw [reducedDim_def, reducedDim_def, (e.restrictScalars K).finrank_eq]

/-- A **Severi--Brauer left ideal** of a `K`-algebra `A` is a left ideal `I : Ideal A` whose
`K`-dimension equals the degree `deg K A`. -/
def IsSeveriBrauerIdeal (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A]
    (I : Ideal A) : Prop :=
  Module.finrank K I = deg K A

/-- Definitional formula for `PaperLib.Algebra.IsSeveriBrauerIdeal`. -/
theorem isSeveriBrauerIdeal_def (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A]
    (I : Ideal A) : IsSeveriBrauerIdeal K I = (Module.finrank K I = deg K A) := (rfl)

/-- Characterization of `PaperLib.Algebra.IsSeveriBrauerIdeal` by `Module.finrank K I = deg K A`. -/
@[simp, grind =]
theorem isSeveriBrauerIdeal_iff {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {I : Ideal A} : IsSeveriBrauerIdeal K I ↔ Module.finrank K I = deg K A := Iff.rfl

/-- Canonical order isomorphism identifying right ideals of `A` (`Submodule Aᵐᵒᵖ A`) with left
ideals of the opposite ring `Aᵐᵒᵖ` (`Ideal Aᵐᵒᵖ`) via `MulOpposite.op`. -/
def rightIdealOrderIso (A : Type*) [Semiring A] : Submodule Aᵐᵒᵖ A ≃o Ideal Aᵐᵒᵖ :=
  Submodule.orderIsoMapComap (MulOpposite.opLinearEquiv Aᵐᵒᵖ (M := A))

/-- Definitional formula for `PaperLib.Algebra.rightIdealOrderIso`. -/
theorem rightIdealOrderIso_def (A : Type*) [Semiring A] (J : Submodule Aᵐᵒᵖ A) :
    rightIdealOrderIso A J =
      Submodule.orderIsoMapComap (MulOpposite.opLinearEquiv Aᵐᵒᵖ (M := A)) J := (rfl)

/-- Membership in `rightIdealOrderIso A J` corresponds to membership of `x.unop` in `J`. -/
@[simp, grind =]
theorem mem_rightIdealOrderIso_iff {A : Type*} [Semiring A] {J : Submodule Aᵐᵒᵖ A} {x : Aᵐᵒᵖ} :
    x ∈ rightIdealOrderIso A J ↔ x.unop ∈ J := by
  change x ∈ Submodule.map (MulOpposite.opLinearEquiv Aᵐᵒᵖ (M := A)).toLinearMap J ↔ _
  refine ⟨?_, fun hx ↦ ⟨x.unop, hx, MulOpposite.op_unop x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hy

/-- Membership in `(rightIdealOrderIso A).symm I` corresponds to membership of `op a` in `I`. -/
@[simp, grind =]
theorem mem_rightIdealOrderIso_symm_iff {A : Type*} [Semiring A] {I : Ideal Aᵐᵒᵖ} {a : A} :
    a ∈ (rightIdealOrderIso A).symm I ↔ MulOpposite.op a ∈ I := Iff.rfl

/-- Canonical `K`-linear equivalence between a right ideal `J : Submodule Aᵐᵒᵖ A` and the
corresponding left ideal `rightIdealOrderIso A J : Ideal Aᵐᵒᵖ`. -/
def rightIdealLinearEquiv (K A : Type*) [CommSemiring K] [Semiring A] [Algebra K A]
    (J : Submodule Aᵐᵒᵖ A) : J ≃ₗ[K] rightIdealOrderIso A J where
  toFun x := ⟨MulOpposite.op x.1, (mem_rightIdealOrderIso_iff).2 x.2⟩
  invFun y := ⟨y.1.unop, (mem_rightIdealOrderIso_iff).1 y.2⟩
  left_inv x := Subtype.ext (MulOpposite.unop_op x.1)
  right_inv y := Subtype.ext (MulOpposite.op_unop y.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying element of `rightIdealLinearEquiv K A J x` is `MulOpposite.op (x : A)`. -/
@[simp, grind =]
theorem coe_rightIdealLinearEquiv_apply (K A : Type*) [CommSemiring K] [Semiring A] [Algebra K A]
    (J : Submodule Aᵐᵒᵖ A) (x : J) :
    ((rightIdealLinearEquiv K A J x : rightIdealOrderIso A J) : Aᵐᵒᵖ) =
      MulOpposite.op (x : A) := (rfl)

/-- Underlying element of `(rightIdealLinearEquiv K A J).symm y` is `(y : Aᵐᵒᵖ).unop`. -/
@[simp, grind =]
theorem coe_rightIdealLinearEquiv_symm_apply (K A : Type*) [CommSemiring K] [Semiring A]
    [Algebra K A] (J : Submodule Aᵐᵒᵖ A) (y : rightIdealOrderIso A J) :
    (((rightIdealLinearEquiv K A J).symm y : J) : A) = (y : Aᵐᵒᵖ).unop := (rfl)

/-- `rightIdealOrderIso A` preserves `K`-vector space dimension. -/
@[simp]
theorem finrank_rightIdealOrderIso (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (J : Submodule Aᵐᵒᵖ A) :
    Module.finrank K (rightIdealOrderIso A J) = Module.finrank K J :=
  (rightIdealLinearEquiv K A J).symm.finrank_eq

/-- `(rightIdealOrderIso A).symm` preserves `K`-vector space dimension. -/
@[simp]
theorem finrank_rightIdealOrderIso_symm (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (I : Ideal Aᵐᵒᵖ) :
    Module.finrank K ((rightIdealOrderIso A).symm I) = Module.finrank K I := by
  have h := finrank_rightIdealOrderIso K A ((rightIdealOrderIso A).symm I)
  rw [OrderIso.apply_symm_apply] at h
  exact h.symm

/-- A **Severi--Brauer right ideal** of a `K`-algebra `A` is a right ideal `J : Submodule Aᵐᵒᵖ A`
whose `K`-dimension equals the degree `deg K A`. -/
def IsSeveriBrauerRightIdeal (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A]
    (J : Submodule Aᵐᵒᵖ A) : Prop :=
  Module.finrank K J = deg K A

/-- Definitional formula for `PaperLib.Algebra.IsSeveriBrauerRightIdeal`. -/
theorem isSeveriBrauerRightIdeal_def (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A]
    (J : Submodule Aᵐᵒᵖ A) :
    IsSeveriBrauerRightIdeal K J = (Module.finrank K J = deg K A) := (rfl)

/-- Characterization of `PaperLib.Algebra.IsSeveriBrauerRightIdeal` by
`Module.finrank K J = deg K A`. -/
@[simp, grind =]
theorem isSeveriBrauerRightIdeal_iff {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {J : Submodule Aᵐᵒᵖ A} : IsSeveriBrauerRightIdeal K J ↔ Module.finrank K J = deg K A := Iff.rfl

/-- Under `rightIdealOrderIso`, Severi--Brauer right ideals of `A` correspond bijectively to
Severi--Brauer left ideals of `Aᵐᵒᵖ`. -/
@[grind =]
theorem isSeveriBrauerIdeal_rightIdealOrderIso_iff {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {J : Submodule Aᵐᵒᵖ A} :
    IsSeveriBrauerIdeal K (rightIdealOrderIso A J) ↔ IsSeveriBrauerRightIdeal K J := by
  rw [isSeveriBrauerIdeal_iff, isSeveriBrauerRightIdeal_iff, finrank_rightIdealOrderIso,
    deg_mulOpposite]

/-- Under `(rightIdealOrderIso A).symm`, Severi--Brauer left ideals of `Aᵐᵒᵖ` correspond to
Severi--Brauer right ideals of `A`. -/
@[grind =]
theorem isSeveriBrauerRightIdeal_rightIdealOrderIso_symm_iff {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {I : Ideal Aᵐᵒᵖ} :
    IsSeveriBrauerRightIdeal K ((rightIdealOrderIso A).symm I) ↔ IsSeveriBrauerIdeal K I := by
  rw [← isSeveriBrauerIdeal_rightIdealOrderIso_iff, OrderIso.apply_symm_apply]

/-- Existence of a Severi--Brauer right ideal of `A` is equivalent to existence of a
Severi--Brauer left ideal of `Aᵐᵒᵖ`. -/
theorem exists_isSeveriBrauerRightIdeal_iff_mulOpposite (K A : Type*) [Field K] [Ring A]
    [Algebra K A] :
    (∃ J : Submodule Aᵐᵒᵖ A, IsSeveriBrauerRightIdeal K J) ↔
      ∃ I : Ideal Aᵐᵒᵖ, IsSeveriBrauerIdeal K I :=
  (rightIdealOrderIso A).toEquiv.exists_congr fun _ ↦
    isSeveriBrauerIdeal_rightIdealOrderIso_iff.symm

/-- Transport of Severi--Brauer left ideals along a `K`-algebra isomorphism `e : A ≃ₐ[K] B`. -/
theorem IsSeveriBrauerIdeal.map {K A B : Type*} [Field K] [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] (e : A ≃ₐ[K] B) {I : Ideal A} (hI : IsSeveriBrauerIdeal K I) :
    IsSeveriBrauerIdeal K (I.map (e : A →+* B)) := by
  rw [isSeveriBrauerIdeal_iff] at hI ⊢
  have heq : Module.finrank K (I.map (e : A →+* B)) = Module.finrank K I := by
    let φ : I ≃ₗ[K] I.map (e : A →+* B) :=
      { toFun x := ⟨e x.1, Ideal.mem_map_of_mem (e : A →+* B) x.2⟩
        invFun y := ⟨e.symm y.1, by
          have hmem : e.symm y.1 ∈ (I.map (e : A →+* B)).comap (e : A →+* B) := by
            change e (e.symm y.1) ∈ I.map (e : A →+* B)
            rw [e.apply_symm_apply]
            exact y.2
          rwa [I.comap_map_of_bijective (e : A →+* B) e.bijective] at hmem⟩
        left_inv x := Subtype.ext (e.symm_apply_apply x.1)
        right_inv y := Subtype.ext (e.apply_symm_apply y.1)
        map_add' x y := Subtype.ext (map_add e x.1 y.1)
        map_smul' c x := Subtype.ext (e.toLinearEquiv.map_smul c x.1) }
    exact φ.symm.finrank_eq
  rw [heq, hI, deg_eq_of_algEquiv e]

/-- Every Severi--Brauer left ideal of a nontrivial finite-dimensional `K`-algebra is nonzero. -/
theorem IsSeveriBrauerIdeal.ne_bot {K A : Type*} [Field K] [Ring A] [Algebra K A] [Nontrivial A]
    [FiniteDimensional K A] {I : Ideal A} (hI : IsSeveriBrauerIdeal K I) : I ≠ ⊥ := by
  rintro rfl
  exact deg_ne_zero K A (hI.symm.trans (finrank_bot K A))

end Defs

/-! ### Scalar-extension invariance of reduced dimension -/

section BaseChange

/-- Scalar extension along any field extension `F / K` preserves reduced dimension:
`reducedDim F (F ⊗[K] A) (F ⊗[K] M) = reducedDim K A M`. Neither central simplicity nor
finite-dimensionality is needed, because `Module.finrank` and `deg` both commute unconditionally
with base change over fields. -/
@[simp]
theorem reducedDim_baseChange (K F A M : Type*) [Field K] [Field F] [Algebra K F]
    [Ring A] [Algebra K A] [AddCommGroup M] [Module K M] :
    reducedDim F (F ⊗[K] A) (F ⊗[K] M) = reducedDim K A M := by
  rw [reducedDim_def, reducedDim_def, Module.finrank_baseChange (R := F) (S := K) (M' := M),
    deg_baseChange]

end BaseChange

/-! ### Finiteness guard over finite-dimensional algebras -/

section FinitenessGuard

/-- Explicit guard on `Module.finrank` totalization: every finitely generated left module `M` over
a finite-dimensional `K`-algebra `A` is automatically finite-dimensional over `K`. -/
theorem finiteDimensional_of_moduleFinite (K A M : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [Module.Finite A M] : FiniteDimensional K M := Module.Finite.trans A M

/-- Every left ideal `I : Ideal A` of a finite-dimensional `K`-algebra `A` is finitely generated
as a left `A`-module. -/
private theorem moduleFinite_ideal (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (I : Ideal A) : Module.Finite A I :=
  Module.Finite.of_restrictScalars_finite K A I

end FinitenessGuard

/-! ### Simple modules, exact divisibility, and reduced dimension calculus -/

section ReducedDimCalculus

variable (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- Every simple left module `M` over a finite-dimensional central simple `K`-algebra `A` is
finite-dimensional over `K` of exact dimension `deg K A * index K A`. -/
theorem finrank_eq_deg_mul_index_of_isSimpleModule (M : Type*) [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower K A M] [IsSimpleModule A M] :
    Module.finrank K M = deg K A * index K A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨S, ⟨eM⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule A M
  have : IsSimpleModule A ↥S := IsSimpleModule.congr eM.symm
  obtain ⟨r, ⟨eA⟩⟩ := (IsIsotypicOfType.of_isSimpleRing A ↥S A).linearEquiv_fun
  obtain ⟨n, hn, D, hD, hDalg, hDc, hDfin, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  have h1 : Module.length A A = r := by rw [eA.length_eq, Module.length_pi_of_fintype]; simp
  have h2 : Module.length A A = n := by
    simpa using TauCeti.length_eq_card_of_ringEquiv_matrix e.toRingEquiv
  obtain rfl : r = n := by exact_mod_cast h1.symm.trans h2
  have hdimA : Module.finrank K A = r * Module.finrank K ↥S := by
    simpa [Module.finrank_pi_fintype] using (eA.restrictScalars K).finrank_eq
  have hdeg : deg K A = r * index K A := deg_eq_mul_index_of_algEquiv_matrix e
  have hdimS : Module.finrank K ↥S = deg K A * index K A := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne r)) ?_
    rw [← hdimA, ← deg_sq K A, hdeg]
    ring
  rw [(eM.restrictScalars K).finrank_eq, hdimS]

/-- Every simple left `A`-module has reduced dimension equal to the Schur index `index K A`. -/
@[simp, grind =]
theorem reducedDim_eq_index_of_isSimpleModule (M : Type*) [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower K A M] [IsSimpleModule A M] :
    reducedDim K A M = index K A := by
  rw [reducedDim_def, finrank_eq_deg_mul_index_of_isSimpleModule K A M,
    Nat.mul_div_right _ (deg_pos K A)]

/-- **Exact divisibility of `K`-dimension**: for any finitely generated left `A`-module `M` (in fact
even without `[Module.Finite A M]`, since `Module.finrank K M = 0` when infinite-dimensional over
`K`), `deg K A * index K A` divides `Module.finrank K M`. -/
theorem deg_mul_index_dvd_finrank (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] :
    deg K A * index K A ∣ Module.finrank K M := by
  by_cases hfin : FiniteDimensional K M
  · have : IsArtinianRing A := IsArtinianRing.of_finite K A
    have : Module.Finite A M := Module.Finite.of_restrictScalars_finite K A M
    obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule A A
    obtain ⟨m, ⟨eM⟩⟩ := (IsIsotypicOfType.of_isSimpleRing A ↥S M).linearEquiv_fun
    refine ⟨m, ?_⟩
    rw [(eM.restrictScalars K).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      finrank_eq_deg_mul_index_of_isSimpleModule K A ↥S, mul_comm]
  · rw [Module.finrank_of_not_finite hfin]
    exact dvd_zero _

/-- The degree `deg K A` divides `Module.finrank K M` for every left `A`-module `M`. -/
theorem deg_dvd_finrank (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] :
    deg K A ∣ Module.finrank K M :=
  dvd_trans (dvd_mul_right (deg K A) (index K A)) (deg_mul_index_dvd_finrank K A M)

/-- Exactness of the floor division defining `reducedDim`:
`deg K A * reducedDim K A M = Module.finrank K M`. -/
@[simp, grind =]
theorem deg_mul_reducedDim (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] :
    deg K A * reducedDim K A M = Module.finrank K M := Nat.mul_div_cancel' (deg_dvd_finrank K A M)

/-- Commuted form of `deg_mul_reducedDim`: `reducedDim K A M * deg K A = Module.finrank K M`. -/
theorem reducedDim_mul_deg (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] :
    reducedDim K A M * deg K A = Module.finrank K M := by
  rw [mul_comm, deg_mul_reducedDim]

/-- The Schur index `index K A` divides `reducedDim K A M` for every left `A`-module `M`. -/
theorem index_dvd_reducedDim (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] :
    index K A ∣ reducedDim K A M := by
  obtain ⟨m, hm⟩ := deg_mul_index_dvd_finrank K A M
  refine ⟨m, Nat.eq_of_mul_eq_mul_left (deg_pos K A) ?_⟩
  rw [deg_mul_reducedDim, hm, mul_assoc]

/-- The regular left `A`-module `A` has reduced dimension equal to `deg K A`. -/
@[simp, grind =]
theorem reducedDim_self : reducedDim K A A = deg K A := by
  refine Nat.eq_of_mul_eq_mul_left (deg_pos K A) ?_
  rw [deg_mul_reducedDim, ← sq, deg_sq]

/-- For a finitely generated left `A`-module `M`, `reducedDim K A M = 0` if and only if `M` is
trivial (`Subsingleton M`). -/
@[simp, grind =]
theorem reducedDim_eq_zero_iff (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [Module.Finite A M] :
    reducedDim K A M = 0 ↔ Subsingleton M := by
  have : FiniteDimensional K M := finiteDimensional_of_moduleFinite K A M
  rw [← mul_eq_zero_iff_left (deg_ne_zero K A), deg_mul_reducedDim,
    Module.finrank_eq_zero_iff_of_free]

/-- For a finitely generated left `A`-module `M`, `0 < reducedDim K A M` if and only if
`Nontrivial M`. -/
theorem reducedDim_pos_iff (M : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [Module.Finite A M] :
    0 < reducedDim K A M ↔ Nontrivial M := by
  rw [Nat.pos_iff_ne_zero, Ne, reducedDim_eq_zero_iff, not_subsingleton_iff_nontrivial]

/-- Direct-sum additivity of `reducedDim`: for finitely generated left `A`-modules `M` and `N`,
`reducedDim K A (M × N) = reducedDim K A M + reducedDim K A N`. -/
@[simp, grind =]
theorem reducedDim_prod (M N : Type*) [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [Module.Finite A M] [AddCommGroup N] [Module K N] [Module A N]
    [IsScalarTower K A N] [Module.Finite A N] :
    reducedDim K A (M × N) = reducedDim K A M + reducedDim K A N := by
  have : FiniteDimensional K M := finiteDimensional_of_moduleFinite K A M
  have : FiniteDimensional K N := finiteDimensional_of_moduleFinite K A N
  refine Nat.eq_of_mul_eq_mul_left (deg_pos K A) ?_
  rw [deg_mul_reducedDim, mul_add, deg_mul_reducedDim, deg_mul_reducedDim, Module.finrank_prod]

/-- **Short exact sequence additivity of `reducedDim`**: in any short exact sequence
`0 → M →[f] E →[g] N → 0` of left `A`-modules with `M` and `N` finitely generated over `A`,
`reducedDim K A E = reducedDim K A M + reducedDim K A N`. -/
theorem reducedDim_eq_add_of_exact {M E N : Type*} [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [AddCommGroup E] [Module K E] [Module A E] [IsScalarTower K A E]
    [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N]
    [Module.Finite A M] [Module.Finite A N]
    {f : M →ₗ[A] E} {g : E →ₗ[A] N} (hex : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    reducedDim K A E = reducedDim K A M + reducedDim K A N := by
  have : FiniteDimensional K M := finiteDimensional_of_moduleFinite K A M
  have : FiniteDimensional K N := finiteDimensional_of_moduleFinite K A N
  have hexK : Function.Exact (f.restrictScalars K) (g.restrictScalars K) := hex
  have : FiniteDimensional K E := TauCeti.finiteDimensional_of_exact hexK
  refine Nat.eq_of_mul_eq_mul_left (deg_pos K A) ?_
  rw [deg_mul_reducedDim, mul_add, deg_mul_reducedDim, deg_mul_reducedDim,
    hexK.finrank_eq_add hf hg]

/-- **Classification of finitely generated left `A`-modules by reduced dimension**: two finitely
generated left `A`-modules `M` and `N` are `A`-linearly isomorphic if and only if
`reducedDim K A M = reducedDim K A N`. -/
theorem nonempty_linearEquiv_iff_reducedDim_eq (M N : Type*) [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower K A M] [Module.Finite A M] [AddCommGroup N] [Module K N]
    [Module A N] [IsScalarTower K A N] [Module.Finite A N] :
    Nonempty (M ≃ₗ[A] N) ↔ reducedDim K A M = reducedDim K A N := by
  have : FiniteDimensional K M := finiteDimensional_of_moduleFinite K A M
  have : FiniteDimensional K N := finiteDimensional_of_moduleFinite K A N
  rw [IsSimpleRing.nonempty_linearEquiv_iff_finrank_eq K, ← deg_mul_reducedDim K A M,
    ← deg_mul_reducedDim K A N, mul_right_inj' (deg_ne_zero K A)]

/-- **Characterization of simple modules by `K`-dimension**: a finitely generated left `A`-module
`M` is simple if and only if `Module.finrank K M = deg K A * index K A`. -/
theorem isSimpleModule_iff_finrank_eq_deg_mul_index (M : Type*) [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower K A M] [Module.Finite A M] :
    IsSimpleModule A M ↔ Module.finrank K M = deg K A * index K A := by
  have : FiniteDimensional K M := finiteDimensional_of_moduleFinite K A M
  refine ⟨fun _ ↦ finrank_eq_deg_mul_index_of_isSimpleModule K A M, fun hdim ↦ ?_⟩
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule A A
  have hdimS := finrank_eq_deg_mul_index_of_isSimpleModule K A ↥S
  obtain ⟨e⟩ := (IsSimpleRing.nonempty_linearEquiv_iff_finrank_eq K (R := A)
    (M := M) (N := ↥S)).2 (hdim.trans hdimS.symm)
  exact IsSimpleModule.congr e

/-- **Characterization of simple modules by reduced dimension**: a finitely generated left
`A`-module `M` is simple if and only if `reducedDim K A M = index K A`. -/
theorem isSimpleModule_iff_reducedDim_eq_index (M : Type*) [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower K A M] [Module.Finite A M] :
    IsSimpleModule A M ↔ reducedDim K A M = index K A := by
  rw [isSimpleModule_iff_finrank_eq_deg_mul_index K A M, ← deg_mul_reducedDim K A M,
    mul_right_inj' (deg_ne_zero K A)]

/-- **Minimal left ideals have reduced dimension equal to the Schur index**: a left ideal
`I : Ideal A` is a simple left `A`-module if and only if `reducedDim K A I = index K A`. -/
theorem isSimpleModule_ideal_iff_reducedDim_eq_index (I : Ideal A) :
    IsSimpleModule A I ↔ reducedDim K A I = index K A := by
  have : Module.Finite A I := moduleFinite_ideal K A I
  exact isSimpleModule_iff_reducedDim_eq_index K A I

/-- **Minimal left ideals have `K`-dimension `deg K A * index K A`**: a left ideal `I : Ideal A` is
a simple left `A`-module if and only if `Module.finrank K I = deg K A * index K A`. -/
theorem isSimpleModule_ideal_iff_finrank_eq_deg_mul_index (I : Ideal A) :
    IsSimpleModule A I ↔ Module.finrank K I = deg K A * index K A := by
  have : Module.Finite A I := moduleFinite_ideal K A I
  exact isSimpleModule_iff_finrank_eq_deg_mul_index K A I

/-- A left ideal `I : Ideal A` of a finite-dimensional central simple `K`-algebra `A` is a
Severi--Brauer left ideal if and only if `reducedDim K A I = 1`. -/
theorem isSeveriBrauerIdeal_iff_reducedDim_eq_one {I : Ideal A} :
    IsSeveriBrauerIdeal K I ↔ reducedDim K A I = 1 := by
  rw [isSeveriBrauerIdeal_iff, ← deg_mul_reducedDim K A I]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left (deg_pos K A) (by rw [h, mul_one]),
    fun h ↦ by rw [h, mul_one]⟩

end ReducedDimCalculus

/-! ### Structure of Severi--Brauer ideals and Châtelet's splitting theorem -/

section Chatelet

variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- Every Severi--Brauer left ideal of a central simple `K`-algebra of degree `1 < deg K A` is a
proper left ideal (`I ≠ ⊤`). -/
theorem IsSeveriBrauerIdeal.ne_top_of_one_lt_deg {I : Ideal A} (hI : IsSeveriBrauerIdeal K I)
    (hdeg : 1 < deg K A) : I ≠ ⊤ := by
  rintro rfl
  have htop : Module.finrank K (⊤ : Ideal A) = Module.finrank K A :=
    (Submodule.topEquiv (R := A) (M := A) |>.restrictScalars K).finrank_eq
  have hsq : deg K A ^ 2 = deg K A := by rw [deg_sq, ← htop, hI]
  have hd1 : deg K A = 1 := Nat.eq_of_mul_eq_mul_left (deg_pos K A) (by simpa [sq] using hsq)
  omega

/-- If `A` admits a Severi--Brauer left ideal `I`, then `index K A = 1`. -/
theorem IsSeveriBrauerIdeal.index_eq_one {I : Ideal A} (hI : IsSeveriBrauerIdeal K I) :
    index K A = 1 := by
  have hrdim : reducedDim K A I = 1 := (isSeveriBrauerIdeal_iff_reducedDim_eq_one K A).1 hI
  exact Nat.eq_one_of_dvd_one (hrdim ▸ index_dvd_reducedDim K A I)

/-- Every Severi--Brauer left ideal of a finite-dimensional central simple `K`-algebra is
automatically a simple left `A`-module (a minimal nonzero left ideal of `A`). -/
theorem IsSeveriBrauerIdeal.isSimpleModule {I : Ideal A} (hI : IsSeveriBrauerIdeal K I) :
    IsSimpleModule A I := by
  rw [isSimpleModule_ideal_iff_reducedDim_eq_index K A I, hI.index_eq_one]
  exact (isSeveriBrauerIdeal_iff_reducedDim_eq_one K A).1 hI

/-- Every Severi--Brauer left ideal `I` of a finite-dimensional central simple `K`-algebra `A` is
generated (`I = Ideal.span {e}`) by a primitive idempotent `e : A`. -/
theorem IsSeveriBrauerIdeal.exists_isPrimitiveIdempotent {I : Ideal A}
    (hI : IsSeveriBrauerIdeal K I) :
    ∃ e : A, IsPrimitiveIdempotent e ∧ I = Ideal.span {e} := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : IsSimpleModule A I := hI.isSimpleModule
  obtain ⟨e, he, rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  exact ⟨e, isPrimitiveIdempotent_of_isSimpleModule he, rfl⟩

variable (K A)

/-- `index K A = 1` if and only if `A` admits a Severi--Brauer left ideal. -/
theorem index_eq_one_iff_exists_isSeveriBrauerIdeal :
    index K A = 1 ↔ ∃ I : Ideal A, IsSeveriBrauerIdeal K I := by
  refine ⟨fun hind ↦ ?_, fun ⟨I, hI⟩ ↦ hI.index_eq_one⟩
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨I, _⟩ := IsSemisimpleModule.exists_simple_submodule A A
  refine ⟨I, (isSeveriBrauerIdeal_iff_reducedDim_eq_one K A).2 ?_⟩
  rw [reducedDim_eq_index_of_isSimpleModule K A I, hind]

/-- Pairwise equivalence from Châtelet's theorem: `A` is split over `K` if and only if `A` admits a
Severi--Brauer left ideal. -/
theorem isSplittingField_self_iff_exists_isSeveriBrauerIdeal :
    IsSplittingField K A K ↔ ∃ I : Ideal A, IsSeveriBrauerIdeal K I :=
  (isSplittingField_self_iff_index_eq_one K A).trans
    (index_eq_one_iff_exists_isSeveriBrauerIdeal K A)

/-- Pairwise equivalence from Châtelet's theorem: `A` is split over `K` if and only if `Aᵐᵒᵖ`
admits a Severi--Brauer left ideal. -/
theorem isSplittingField_self_iff_exists_isSeveriBrauerIdeal_mulOpposite :
    IsSplittingField K A K ↔ ∃ J : Ideal Aᵐᵒᵖ, IsSeveriBrauerIdeal K J := by
  rw [← isSplittingField_mulOpposite_iff K A K,
    isSplittingField_self_iff_exists_isSeveriBrauerIdeal K Aᵐᵒᵖ]

/-- Pairwise equivalence from Châtelet's theorem: `A` is split over `K` if and only if `A` admits a
Severi--Brauer right ideal (`J : Submodule Aᵐᵒᵖ A`). -/
theorem isSplittingField_self_iff_exists_isSeveriBrauerRightIdeal :
    IsSplittingField K A K ↔ ∃ J : Submodule Aᵐᵒᵖ A, IsSeveriBrauerRightIdeal K J :=
  (isSplittingField_self_iff_exists_isSeveriBrauerIdeal_mulOpposite K A).trans
    (exists_isSeveriBrauerRightIdeal_iff_mulOpposite K A).symm

/-- Universe-polymorphic reduced-dimension splitting criterion: if *any* left `A`-module `M` in any
universe `w` has `reducedDim K A M = 1`, then `A` is split over `K`. -/
theorem isSplittingField_self_of_reducedDim_eq_one {M : Type w} [AddCommGroup M] [Module K M]
    [Module A M] [IsScalarTower K A M] (hM : reducedDim K A M = 1) :
    IsSplittingField K A K :=
  (isSplittingField_self_iff_index_eq_one K A).2 <|
    Nat.eq_one_of_dvd_one (hM ▸ index_dvd_reducedDim K A M)

/-- Pairwise equivalence from Châtelet's theorem: `A` is split over `K` if and only if there exists
a finitely generated left `A`-module `M : Type v` of reduced dimension `1`. -/
theorem isSplittingField_self_iff_exists_reducedDim_eq_one :
    IsSplittingField K A K ↔
      ∃ (M : Type v) (_ : AddCommGroup M) (_ : Module K M) (_ : Module A M)
        (_ : IsScalarTower K A M) (_ : Module.Finite A M), reducedDim K A M = 1 := by
  refine ⟨fun hsplit ↦ ?_, fun ⟨M, _, _, _, _, _, hM⟩ ↦
    isSplittingField_self_of_reducedDim_eq_one K A hM⟩
  obtain ⟨I, hI⟩ := (isSplittingField_self_iff_exists_isSeveriBrauerIdeal K A).1 hsplit
  exact ⟨I, inferInstance, inferInstance, inferInstance, inferInstance,
    moduleFinite_ideal K A I, (isSeveriBrauerIdeal_iff_reducedDim_eq_one K A).1 hI⟩

/-- **Châtelet's Severi--Brauer splitting theorem**: for a finite-dimensional central simple
`K`-algebra `A` (in universe `v`), the following five conditions are equivalent:
1. `A` is split over `K` (`IsSplittingField K A K`);
2. `index K A = 1`;
3. `A` contains a Severi--Brauer left ideal `I : Ideal A` (`finrank K I = deg K A`);
4. `A` contains a Severi--Brauer right ideal, i.e. a Severi--Brauer left ideal `J : Ideal Aᵐᵒᵖ`;
5. `A` admits a finitely generated left `A`-module `M : Type v` with `reducedDim K A M = 1`. -/
theorem tfae_isSplittingField_self :
    List.TFAE
      [IsSplittingField K A K,
       index K A = 1,
       ∃ I : Ideal A, IsSeveriBrauerIdeal K I,
       ∃ J : Ideal Aᵐᵒᵖ, IsSeveriBrauerIdeal K J,
       ∃ (M : Type v) (_ : AddCommGroup M) (_ : Module K M) (_ : Module A M)
         (_ : IsScalarTower K A M) (_ : Module.Finite A M), reducedDim K A M = 1] := by
  tfae_have 1 ↔ 2 := isSplittingField_self_iff_index_eq_one K A
  tfae_have 1 ↔ 3 := isSplittingField_self_iff_exists_isSeveriBrauerIdeal K A
  tfae_have 1 ↔ 4 := isSplittingField_self_iff_exists_isSeveriBrauerIdeal_mulOpposite K A
  tfae_have 1 ↔ 5 := isSplittingField_self_iff_exists_reducedDim_eq_one K A
  tfae_finish

/-- **Base-change Severi--Brauer splitting criterion**: a field extension `F / K` splits `A` if and
only if the scalar extension `F ⊗[K] A` contains a Severi--Brauer left ideal over `F`. -/
theorem isSplittingField_iff_exists_isSeveriBrauerIdeal (F : Type w) [Field F] [Algebra K F] :
    IsSplittingField K A F ↔ ∃ I : Ideal (F ⊗[K] A), IsSeveriBrauerIdeal F I := by
  have : FiniteDimensional F (F ⊗[K] A) := inferInstance
  rw [← isSplittingField_baseChange_self_iff K A F,
    isSplittingField_self_iff_exists_isSeveriBrauerIdeal F (F ⊗[K] A)]

/-- **Opposite base-change Severi--Brauer splitting criterion**: a field extension `F / K` splits
`A` if and only if `(F ⊗[K] A)ᵐᵒᵖ` contains a Severi--Brauer left ideal over `F`. -/
theorem isSplittingField_iff_exists_isSeveriBrauerIdeal_mulOpposite (F : Type w) [Field F]
    [Algebra K F] :
    IsSplittingField K A F ↔ ∃ J : Ideal (F ⊗[K] A)ᵐᵒᵖ, IsSeveriBrauerIdeal F J := by
  have : FiniteDimensional F (F ⊗[K] A) := inferInstance
  rw [← isSplittingField_baseChange_self_iff K A F,
    isSplittingField_self_iff_exists_isSeveriBrauerIdeal_mulOpposite F (F ⊗[K] A)]

/-- **Right-ideal base-change Severi--Brauer splitting criterion**: a field extension `F / K`
splits `A` if and only if `F ⊗[K] A` contains a Severi--Brauer right ideal over `F`. -/
theorem isSplittingField_iff_exists_isSeveriBrauerRightIdeal (F : Type w) [Field F]
    [Algebra K F] :
    IsSplittingField K A F ↔
      ∃ J : Submodule (F ⊗[K] A)ᵐᵒᵖ (F ⊗[K] A), IsSeveriBrauerRightIdeal F J := by
  have : FiniteDimensional F (F ⊗[K] A) := inferInstance
  rw [← isSplittingField_baseChange_self_iff K A F,
    isSplittingField_self_iff_exists_isSeveriBrauerRightIdeal F (F ⊗[K] A)]

end Chatelet

/-! ### Brauer-group identity characterization via Severi--Brauer ideals -/

section BrauerGroup

variable (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- `[A] = 1` in `BrauerGroup K` if and only if `A` contains a Severi--Brauer left ideal. -/
theorem mk_brauerGroup_eq_one_iff_exists_isSeveriBrauerIdeal :
    TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) = 1 ↔
      ∃ I : Ideal A, IsSeveriBrauerIdeal K I :=
  (TauCeti.BrauerGroup.mk_eq_one_iff_isSplittingField K A).trans
    (isSplittingField_self_iff_exists_isSeveriBrauerIdeal K A)

/-- **Brauer-group form of Châtelet's Severi--Brauer splitting theorem**: for a finite-dimensional
central simple `K`-algebra `A : Type u` in the same universe as `K`, `[A] = 1` in `BrauerGroup K`
is equivalent to splitting over `K`, `index K A = 1`, existence of a Severi--Brauer left or right
ideal, and existence of a finitely generated left `A`-module of reduced dimension `1`. -/
theorem tfae_mk_brauerGroup_eq_one :
    List.TFAE
      [TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) = 1,
       IsSplittingField K A K,
       index K A = 1,
       ∃ I : Ideal A, IsSeveriBrauerIdeal K I,
       ∃ J : Ideal Aᵐᵒᵖ, IsSeveriBrauerIdeal K J,
       ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : Module A M)
         (_ : IsScalarTower K A M) (_ : Module.Finite A M), reducedDim K A M = 1] := by
  tfae_have 1 ↔ 2 := TauCeti.BrauerGroup.mk_eq_one_iff_isSplittingField K A
  tfae_have 2 ↔ 3 := isSplittingField_self_iff_index_eq_one K A
  tfae_have 2 ↔ 4 := isSplittingField_self_iff_exists_isSeveriBrauerIdeal K A
  tfae_have 2 ↔ 5 := isSplittingField_self_iff_exists_isSeveriBrauerIdeal_mulOpposite K A
  tfae_have 2 ↔ 6 := isSplittingField_self_iff_exists_reducedDim_eq_one K A
  tfae_finish

end BrauerGroup

/-! ### Explicit positive and negative witnesses -/

section Witnesses

/-- Explicit `j`-th column left ideal `{M | ∀ i k, k ≠ j → M i k = 0}` of
`Matrix (Fin d) (Fin d) K`, consisting of all `d × d` matrices supported in column `j`. -/
def matrixColIdeal (K : Type*) [Semiring K] {d : ℕ} (j : Fin d) :
    Ideal (Matrix (Fin d) (Fin d) K) where
  carrier := {M | ∀ i k, k ≠ j → M i k = 0}
  add_mem' {M N} hM hN i k hk := by simp [hM i k hk, hN i k hk]
  zero_mem' _ _ _ := rfl
  smul_mem' M {N} hN i k hk := by
    change (M * N) i k = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [hN m k hk, mul_zero]

/-- Definitional carrier membership for `PaperLib.Algebra.matrixColIdeal`. -/
theorem matrixColIdeal_def (K : Type*) [Semiring K] {d : ℕ} (j : Fin d) :
    (matrixColIdeal K j : Set (Matrix (Fin d) (Fin d) K)) =
      {M | ∀ i k, k ≠ j → M i k = 0} := (rfl)

/-- Membership characterization of `matrixColIdeal K j`: all entries outside column `j` vanish. -/
@[grind =]
theorem mem_matrixColIdeal_iff {K : Type*} [Semiring K] {d : ℕ} {j : Fin d}
    {M : Matrix (Fin d) (Fin d) K} :
    M ∈ matrixColIdeal K j ↔ ∀ i k, k ≠ j → M i k = 0 := Iff.rfl

/-- Canonical `K`-linear equivalence between the `j`-th column ideal `matrixColIdeal K j` and the
column space `Fin d → K`. -/
def matrixColIdealLinearEquiv (K : Type*) [Semiring K] {d : ℕ} (j : Fin d) :
    matrixColIdeal K j ≃ₗ[K] (Fin d → K) where
  toFun M i := M.1 i j
  invFun v := ⟨Matrix.of fun i k ↦ if k = j then v i else 0, fun i k hk ↦ by simp [hk]⟩
  left_inv M := by
    ext i k; by_cases hk : k = j
    · subst hk; simp
    · simp [hk, M.2 i k hk]
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `matrixColIdealLinearEquiv K j` extracts column `j`. -/
@[simp, grind =]
theorem matrixColIdealLinearEquiv_apply (K : Type*) [Semiring K] {d : ℕ} (j : Fin d)
    (M : matrixColIdeal K j) (i : Fin d) :
    matrixColIdealLinearEquiv K j M i = (M : Matrix (Fin d) (Fin d) K) i j := (rfl)

/-- Entrywise formula for `(matrixColIdealLinearEquiv K j).symm v`. -/
@[simp, grind =]
theorem coe_matrixColIdealLinearEquiv_symm_apply (K : Type*) [Semiring K] {d : ℕ} (j : Fin d)
    (v : Fin d → K) (i k : Fin d) :
    ((matrixColIdealLinearEquiv K j).symm v : Matrix (Fin d) (Fin d) K) i k =
      if k = j then v i else 0 := (rfl)

/-- The `j`-th column ideal of `Matrix (Fin d) (Fin d) K` has `K`-dimension `d`. -/
@[simp]
theorem finrank_matrixColIdeal (K : Type*) [Field K] {d : ℕ} (j : Fin d) :
    Module.finrank K (matrixColIdeal K j) = d := by
  rw [(matrixColIdealLinearEquiv K j).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- **Positive Severi--Brauer witness**: for every field `K`, matrix size `d`, and column index
`j : Fin d` (which ensures `0 < d`, i.e. `[NeZero d]`), `matrixColIdeal K j` is a Severi--Brauer
left ideal of `Matrix (Fin d) (Fin d) K`. -/
theorem isSeveriBrauerIdeal_matrixColIdeal (K : Type*) [Field K] {d : ℕ} (j : Fin d) :
    IsSeveriBrauerIdeal K (matrixColIdeal K j) := by
  rw [isSeveriBrauerIdeal_iff, finrank_matrixColIdeal, deg_matrix, deg_self, mul_one]

/-- `matrixColIdeal K j` is generated as a left ideal by the diagonal matrix unit
`Matrix.single j j 1`. -/
theorem matrixColIdeal_eq_span_single (K : Type*) [Semiring K] {d : ℕ} (j : Fin d) :
    matrixColIdeal K j = Ideal.span {Matrix.single j j (1 : K)} := by
  ext M
  rw [mem_matrixColIdeal_iff, Ideal.mem_span_singleton']
  constructor
  · intro hM
    refine ⟨M, Matrix.ext fun i k ↦ ?_⟩
    rw [Matrix.mul_apply]
    by_cases hk : k = j
    · subst hk
      rw [Finset.sum_eq_single k]
      · simp
      · exact fun m _ hm ↦ by rw [Matrix.single_apply_of_row_ne (Ne.symm hm), mul_zero]
      · simp
    · rw [hM i k hk]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hk), mul_zero]
  · rintro ⟨A, rfl⟩ i k hk
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hk), mul_zero]

/-- When `2 ≤ d`, each column ideal `matrixColIdeal K j` is a nontrivial proper Severi--Brauer left
ideal of `Matrix (Fin d) (Fin d) K` (`I ≠ ⊥` and `I ≠ ⊤`). -/
theorem matrixColIdeal_ne_bot_and_ne_top (K : Type*) [Field K] {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    matrixColIdeal K j ≠ ⊥ ∧ matrixColIdeal K j ≠ ⊤ := by
  have hpos : 0 < d := by omega
  let _ : NeZero d := ⟨hpos.ne'⟩
  have hsb := isSeveriBrauerIdeal_matrixColIdeal K j
  refine ⟨hsb.ne_bot, hsb.ne_top_of_one_lt_deg ?_⟩
  rw [deg_matrix, deg_self, mul_one]
  omega

/-- Concrete rational `2 × 2` Severi--Brauer witness: `matrixColIdeal ℚ (0 : Fin 2)` is a proper
nonzero Severi--Brauer left ideal of `Matrix (Fin 2) (Fin 2) ℚ`, whereas the whole ideal `⊤` is not
a Severi--Brauer left ideal (`finrank ℚ ⊤ = 4 ≠ 2`). -/
theorem isSeveriBrauerIdeal_matrix_fin_two_rat :
    IsSeveriBrauerIdeal ℚ (matrixColIdeal ℚ (0 : Fin 2)) ∧
      matrixColIdeal ℚ (0 : Fin 2) ≠ ⊥ ∧
      matrixColIdeal ℚ (0 : Fin 2) ≠ ⊤ ∧
      ¬ IsSeveriBrauerIdeal ℚ (⊤ : Ideal (Matrix (Fin 2) (Fin 2) ℚ)) := by
  obtain ⟨hne_bot, hne_top⟩ := matrixColIdeal_ne_bot_and_ne_top ℚ (le_refl 2) (0 : Fin 2)
  refine ⟨isSeveriBrauerIdeal_matrixColIdeal ℚ (0 : Fin 2), hne_bot, hne_top, fun htop ↦ ?_⟩
  exact htop.ne_top_of_one_lt_deg (by rw [deg_matrix, deg_self, mul_one]; omega) rfl

/-- **Negative Severi--Brauer witness**: Hamilton's real quaternion division algebra `ℍ[ℝ]` admits
no Severi--Brauer left ideal over `ℝ` (every nonzero left ideal of the division ring `ℍ[ℝ]` has
`ℝ`-dimension `4 ≠ 2 = deg ℝ ℍ[ℝ]`). -/
theorem not_exists_isSeveriBrauerIdeal_real_quaternion :
    ¬ ∃ I : Ideal ℍ[ℝ], IsSeveriBrauerIdeal ℝ I := by
  rw [← isSplittingField_self_iff_exists_isSeveriBrauerIdeal ℝ ℍ[ℝ]]
  have hdeg : deg ℝ ℍ[ℝ] = 2 :=
    deg_eq_of_finrank_eq_sq (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)
  rw [isSplittingField_iff_deg, hdeg]
  rintro ⟨e⟩
  exact (TauCeti.Quaternion.isEmpty_algEquiv_matrix ℝ (Fin 2)).elim
    ((Algebra.TensorProduct.lid ℝ ℍ[ℝ]).symm.trans e)

/-- **Complexified quaternion positive witness**: after scalar extension from `ℝ` to `ℂ`,
`ℂ ⊗[ℝ] ℍ[ℝ]` is split over `ℂ` and therefore admits a Severi--Brauer left ideal over `ℂ` (of
`ℂ`-dimension `deg ℂ (ℂ ⊗[ℝ] ℍ[ℝ]) = 2`). -/
theorem exists_isSeveriBrauerIdeal_complex_quaternion :
    ∃ I : Ideal (ℂ ⊗[ℝ] ℍ[ℝ]), IsSeveriBrauerIdeal ℂ I :=
  (isSplittingField_iff_exists_isSeveriBrauerIdeal ℝ ℍ[ℝ] ℂ).1
    (isSplittingField_of_isSepClosed ℝ ℍ[ℝ] ℂ)

end Witnesses

end PaperLib.Algebra
