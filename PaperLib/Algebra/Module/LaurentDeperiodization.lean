/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.Algebra.Homology.Single

/-!
# Laurent Deperiodization and Homological Shearing Equivalences

This module develops Laurent deperiodization for periodic `ℤ`-graded modules over a `ℤ`-graded
ring and the homological shearing autoequivalence on `ℤ`-graded cochain complexes, together with
positive and negative separation witnesses. All results are proved under standard Lean axioms.

## Main definitions

* `GradedModule.PeriodicGradedModule`, `GradedModule.PeriodicGradedModule.Hom`,
  `GradedModule.PeriodicGradedModule.toZero`, `GradedModule.PeriodicGradedModule.shiftIso`:
  periodic `ℤ`-graded modules over a `ℤ`-graded ring `𝒜 : ℤ → σ` with invertible degree-`1`
  periodicity isomorphism commuting with homogeneous scalar multiplication, their category, and
  canonical transition isomorphisms.
* `GradedModule.PeriodicGradedModule.degZeroRingHom`,
  `GradedModule.PeriodicGradedModule.degZeroModule`: reconstructed ungraded `A`-module structure
  on the degree-`0` component `N.piece 0`.
* `GradedModule.deperiodizeFunctor`, `GradedModule.degZeroFunctor`,
  `GradedModule.deperiodizationEquivalence`: the Laurent deperiodization equivalence
  `ModuleCat A ≌ GradedModule.PeriodicGradedModule 𝒜`.
* `GradedModule.PeriodicGradedModule.laurentRingHom`,
  `GradedModule.PeriodicGradedModule.laurentModule`: canonical `LaurentPolynomial ℤ`-module
  structure on `⨁ n : ℤ, N.piece n` sending `T 1` to `shift` and `T (-1)` to `shift.symm`.
* `CochainComplex.shearFunctor`, `CochainComplex.unshearFunctor`,
  `CochainComplex.shearingEquivalence`, `CochainComplex.shearFunctorZero`,
  `CochainComplex.shearFunctorShiftComm`, `CochainComplex.shearFunctorObjX`: the homological
  shearing autoequivalence `(X^⇒)_i = (X_i)⟦-2i⟧` on `Discrete ℤ ⥤ CochainComplex C ℤ`.
* `GradedModule.SemiPeriodicGradedModule`, `GradedModule.semiPeriodicDegZeroFunctor`:
  semi-periodic `ℤ`-graded modules with a possibly non-invertible degree-`1` shift map.

## Main results

* `GradedModule.PeriodicGradedModule.toZero_hsmul`,
  `GradedModule.PeriodicGradedModule.shiftIso_hsmul`: equivariance of the degree-shift
  identifications with respect to the homogeneous `𝒜`-action.
* `GradedModule.PeriodicGradedModule.laurentAction_T_one`,
  `GradedModule.PeriodicGradedModule.laurentAction_T_neg_one`,
  `GradedModule.PeriodicGradedModule.laurentAction_comm_hsmul`: action of `T 1` and `T (-1)`
  and commutativity of the `LaurentPolynomial ℤ`-action with `hsmulSum`.
* `CochainComplex.shearFunctor_sign_even`: differentials are untwisted under homological
  shearing because `-2 * i` is even.
* `GradedModule.laurentIntDeperiodizationWitness`,
  `GradedModule.not_faithful_semiPeriodicDegZeroFunctor`,
  `GradedModule.not_isEquivalence_semiPeriodicDegZeroFunctor`,
  `CochainComplex.shearedWeightOneWitness`: positive instantiation witnesses and a
  non-invertible semi-periodic counterexample showing `semiPeriodicDegZeroFunctor` is not faithful.

## References

* Constantin Năstăsescu and Freddy Van Oystaeyen, *Methods of Graded Rings*, Springer, 2004,
  `doi:10.1007/b94904`.
* Everett C. Dade, *Group-graded rings and modules*, Mathematische Zeitschrift (1980),
  `doi:10.1007/bf01161413`.
* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  `doi:10.1017/cbo9781139644136`.
* Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956.

## Tags

graded module, Laurent polynomial, deperiodization, cochain complex, homological shearing
-/

public section

open CategoryTheory DirectSum

/-! ## Part 1: Laurent Deperiodization Equivalence -/

namespace GradedModule

section Periodic

universe v u w

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubmonoidClass σ A]
  (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- A `ℤ`-graded `𝒜`-module equipped with an invertible degree-`1` periodicity isomorphism
commuting with the homogeneous `𝒜`-action (modelling graded `A[t, t⁻¹]`-modules). -/
structure PeriodicGradedModule where
  /-- The degree-`n` abelian group component. -/
  piece : ℤ → Type v
  /-- Each graded component is an additive commutative group. -/
  [addCommGroup : ∀ n : ℤ, AddCommGroup (piece n)]
  /-- Homogeneous action of `𝒜 i` on `piece n`. -/
  hsmul : ∀ {i n : ℤ}, 𝒜 i → piece n → piece (i + n)
  /-- Additivity in the module variable. -/
  hsmul_add : ∀ {i n : ℤ} (a : 𝒜 i) (x y : piece n), hsmul a (x + y) = hsmul a x + hsmul a y
  /-- Additivity in the ring variable. -/
  add_hsmul : ∀ {i n : ℤ} (a b : 𝒜 i) (x : piece n), hsmul (a + b) x = hsmul a x + hsmul b x
  /-- Unitality for `1 ∈ 𝒜 0`. -/
  one_hsmul : ∀ {n : ℤ} (x : piece n),
    hsmul (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0) x = (zero_add n).symm ▸ x
  /-- Associativity with graded multiplication in `𝒜`. -/
  mul_hsmul : ∀ {i j n : ℤ} (a : 𝒜 i) (b : 𝒜 j) (x : piece n),
    hsmul (⟨(a : A) * b, SetLike.GradedMul.mul_mem a.2 b.2⟩ : 𝒜 (i + j)) x =
      (add_assoc i j n) ▸ hsmul a (hsmul b x)
  /-- Invertible degree-`1` periodicity isomorphism `piece n ≃+ piece (n + 1)`. -/
  shift : ∀ n : ℤ, piece n ≃+ piece (n + 1)
  /-- Periodicity commutes with `hsmul`. -/
  shift_hsmul : ∀ {i n : ℤ} (a : 𝒜 i) (x : piece n),
    shift (i + n) (hsmul a x) = (add_assoc i n 1).symm ▸ hsmul a (shift n x)

attribute [instance] PeriodicGradedModule.addCommGroup

variable {𝒜}

namespace PeriodicGradedModule

section API

variable (N : PeriodicGradedModule.{v} 𝒜)

/-- Transport isomorphism between graded pieces along an equality of degrees. -/
@[expose]
def castPiece {m n : ℤ} (h : m = n) : N.piece m ≃+ N.piece n :=
  h ▸ AddEquiv.refl (N.piece m)

@[simp] theorem hsmul_zero {i n : ℤ} (a : 𝒜 i) : N.hsmul a (0 : N.piece n) = 0 := by
  have h := N.hsmul_add a (0 : N.piece n) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

@[simp] theorem zero_hsmul {i n : ℤ} (x : N.piece n) : N.hsmul (0 : 𝒜 i) x = 0 := by
  have h := N.add_hsmul (0 : 𝒜 i) 0 x
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- Nonnegative-degree helper for `toZero`. -/
@[expose]
def toZeroNat : ∀ k : ℕ, N.piece k ≃+ N.piece 0
  | 0 => AddEquiv.refl (N.piece 0)
  | k + 1 => (N.shift k).symm.trans (toZeroNat k)

/-- Negative-degree helper for `toZero`. -/
@[expose]
def toZeroNegSucc : ∀ k : ℕ, N.piece (Int.negSucc k) ≃+ N.piece 0
  | 0 => (N.shift (-1)).trans (N.castPiece (by norm_num))
  | k + 1 => (N.shift (Int.negSucc (k + 1))).trans
      ((N.castPiece (show Int.negSucc (k + 1) + 1 = Int.negSucc k by lia)).trans (toZeroNegSucc k))

/-- Canonical additive isomorphism identifying `piece n` with `piece 0`. -/
@[expose]
def toZero : ∀ n : ℤ, N.piece n ≃+ N.piece 0
  | .ofNat k => toZeroNat N k
  | .negSucc k => toZeroNegSucc N k

@[simp] theorem toZero_zero (x : N.piece 0) : N.toZero 0 x = x := rfl

@[simp] theorem toZero_symm_zero (x : N.piece 0) : (N.toZero 0).symm x = x := rfl

@[simp] theorem toZero_castPiece {m n : ℤ} (h : m = n) (x : N.piece m) :
    N.toZero n (N.castPiece h x) = N.toZero m x := by
  subst h
  rfl

@[simp] theorem toZero_eq_rec {m n : ℤ} (h : m = n) (x : N.piece m) :
    N.toZero n (h ▸ x) = N.toZero m x := by
  subst h
  rfl

@[simp] theorem toZero_shift (n : ℤ) (x : N.piece n) :
    N.toZero (n + 1) (N.shift n x) = N.toZero n x := by
  cases n with
  | ofNat k =>
    change N.toZeroNat k ((N.shift k).symm (N.shift k x)) = N.toZeroNat k x
    simp
  | negSucc k =>
    cases k with
    | zero => exact (N.toZero_castPiece (show Int.negSucc 0 + 1 = 0 by norm_num) _).symm
    | succ k =>
      exact (N.toZero_castPiece (show Int.negSucc (k + 1) + 1 = Int.negSucc k by lia) _).symm

@[simp] theorem toZero_shift_symm (n : ℤ) (x : N.piece (n + 1)) :
    N.toZero n ((N.shift n).symm x) = N.toZero (n + 1) x := by
  rw [← N.toZero_shift n ((N.shift n).symm x), AddEquiv.apply_symm_apply]

/-- Canonical periodicity isomorphism `piece m ≃+ piece n` between any two degrees. -/
@[expose]
def shiftIso (m n : ℤ) : N.piece m ≃+ N.piece n :=
  (N.toZero m).trans (N.toZero n).symm

/-- Definitional formula for `shiftIso`. -/
theorem shiftIso_def (m n : ℤ) : N.shiftIso m n = (N.toZero m).trans (N.toZero n).symm := rfl

@[simp] theorem shiftIso_refl (n : ℤ) (x : N.piece n) : N.shiftIso n n x = x := by
  simp [shiftIso]

@[simp] theorem shiftIso_symm (m n : ℤ) : (N.shiftIso m n).symm = N.shiftIso n m := rfl

@[simp] theorem shiftIso_trans (l m n : ℤ) (x : N.piece l) :
    N.shiftIso m n (N.shiftIso l m x) = N.shiftIso l n x := by
  simp [shiftIso]

@[simp] theorem shiftIso_succ (n : ℤ) (x : N.piece n) :
    N.shiftIso n (n + 1) x = N.shift n x := by
  apply (N.toZero (n + 1)).injective
  simp [shiftIso]

@[simp] theorem shiftIso_pred (n : ℤ) (x : N.piece (n + 1)) :
    N.shiftIso (n + 1) n x = (N.shift n).symm x := by
  apply (N.toZero n).injective
  simp [shiftIso]

/-- Shifting a homogeneous action `N.hsmul a x` to degree `0` equals acting after shifting `x` to
degree `0`. -/
theorem toZero_hsmul {i : ℤ} (a : 𝒜 i) (n : ℤ) (x : N.piece n) :
    N.toZero (i + n) (N.hsmul a x) = N.toZero (i + 0) (N.hsmul a (N.toZero n x)) := by
  refine Int.induction_on n (fun x ↦ by simp) ?_ ?_ x
  · intro k ih x
    have h1 := N.shift_hsmul a ((N.shift k).symm x)
    rw [AddEquiv.apply_symm_apply] at h1
    rw [← N.toZero_shift_symm k x, ← ih, ← N.toZero_shift (i + k), h1, N.toZero_eq_rec]
  · intro k ih x
    have harg : ∀ (m : ℤ) (hm : (-k - 1) + 1 = m) (y : N.piece ((-k - 1) + 1)),
        N.toZero (i + ((-k - 1) + 1)) (N.hsmul a y) =
          N.toZero (i + m) (N.hsmul a (N.castPiece hm y)) := fun m hm y ↦ by
      subst hm
      rfl
    rw [← N.toZero_shift (i + (-k - 1)), N.shift_hsmul a x, N.toZero_eq_rec,
      harg (-k) (by lia) (N.shift (-k - 1) x), ih, N.toZero_castPiece, N.toZero_shift]

/-- `shiftIso` intertwines the homogeneous action `N.hsmul a` across degrees. -/
theorem shiftIso_hsmul {i m n : ℤ} (a : 𝒜 i) (x : N.piece m) :
    N.shiftIso (i + m) (i + n) (N.hsmul a x) = N.hsmul a (N.shiftIso m n x) := by
  apply (N.toZero (i + n)).injective
  simp only [shiftIso, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rw [N.toZero_hsmul a m x, N.toZero_hsmul a n _, AddEquiv.apply_symm_apply]

/-- Homogeneous action of `𝒜 i` on `N.piece 0` obtained by shifting back to degree `0`. -/
@[expose]
def homogAction (i : ℤ) : 𝒜 i →+ AddMonoid.End (N.piece 0) where
  toFun a :=
    { toFun := fun x ↦ N.toZero (i + 0) (N.hsmul a x)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [N.hsmul_add] }
  map_zero' := by
    ext x
    change N.toZero (i + 0) (N.hsmul (0 : 𝒜 i) x) = 0
    simp
  map_add' a b := by
    ext x
    change N.toZero (i + 0) (N.hsmul (a + b) x) = _ + _
    rw [N.add_hsmul, map_add]
    rfl

@[simp] theorem homogAction_apply {i : ℤ} (a : 𝒜 i) (x : N.piece 0) :
    N.homogAction i a x = N.toZero (i + 0) (N.hsmul a x) := rfl

/-- Ring homomorphism `A →+* AddMonoid.End (N.piece 0)` encoding the ungraded `A`-action. -/
@[expose]
noncomputable def degZeroRingHom : A →+* AddMonoid.End (N.piece 0) where
  toAddMonoidHom :=
    (DirectSum.toAddMonoid N.homogAction).comp (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom
  map_one' := by
    ext x
    change DirectSum.toAddMonoid N.homogAction (DirectSum.decompose 𝒜 (1 : A)) x = x
    rw [DirectSum.decompose_of_mem 𝒜 SetLike.GradedOne.one_mem, DirectSum.toAddMonoid_of,
      homogAction_apply, N.one_hsmul]
    exact (N.toZero_eq_rec (zero_add 0).symm x).trans rfl
  map_mul' a b := by
    let F : A →+ AddMonoid.End (N.piece 0) :=
      (DirectSum.toAddMonoid N.homogAction).comp (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom
    change F (a * b) = F a * F b
    refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ a
    · simp
    · intro i a
      refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ b
      · simp
      · intro j b
        ext x
        change DirectSum.toAddMonoid N.homogAction (DirectSum.decompose 𝒜 ((a : A) * b)) x =
          DirectSum.toAddMonoid N.homogAction (DirectSum.decompose 𝒜 (a : A))
            (DirectSum.toAddMonoid N.homogAction (DirectSum.decompose 𝒜 (b : A)) x)
        rw [DirectSum.decompose_of_mem 𝒜 (SetLike.GradedMul.mul_mem a.2 b.2),
          DirectSum.decompose_of_mem 𝒜 a.2, DirectSum.decompose_of_mem 𝒜 b.2,
          DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of,
          homogAction_apply, homogAction_apply, homogAction_apply, N.mul_hsmul]
        exact (N.toZero_eq_rec (add_assoc i j 0).symm _).trans (N.toZero_hsmul a _ _)
      · intro b₁ b₂ hb₁ hb₂
        rw [mul_add, map_add F, hb₁, hb₂, map_add F, mul_add]
    · intro a₁ a₂ ha₁ ha₂
      rw [add_mul, map_add F, ha₁, ha₂, map_add F, add_mul]

/-- Definitional formula for `degZeroRingHom`. -/
theorem degZeroRingHom_def (a : A) :
    N.degZeroRingHom a = DirectSum.toAddMonoid N.homogAction (DirectSum.decompose 𝒜 a) := rfl

@[simp] theorem degZeroRingHom_coe {i : ℤ} (a : 𝒜 i) (x : N.piece 0) :
    N.degZeroRingHom (a : A) x = N.toZero (i + 0) (N.hsmul a x) := by
  rw [degZeroRingHom_def, DirectSum.decompose_of_mem 𝒜 a.2, DirectSum.toAddMonoid_of,
    homogAction_apply]

/-- Carrier wrapper for `N.piece 0` carrying the canonical reconstructed `A`-module instance. -/
@[expose]
def DegZeroCarrier : Type v := N.piece 0

/-- Additive commutative group structure on `DegZeroCarrier N` inherited from `N.piece 0`. -/
instance instAddCommGroupDegZeroCarrier : AddCommGroup (DegZeroCarrier N) := N.addCommGroup 0

/-- The reconstructed ungraded left `A`-module structure on `DegZeroCarrier N` (`N.piece 0`). -/
@[expose, instance_reducible]
noncomputable def degZeroModule : Module A (DegZeroCarrier N) where
  smul a x := N.degZeroRingHom a x
  one_smul x := by
    change (N.degZeroRingHom 1) x = x
    rw [map_one]
    rfl
  mul_smul a b x := by
    change (N.degZeroRingHom (a * b)) x = (N.degZeroRingHom a) ((N.degZeroRingHom b) x)
    rw [map_mul]
    rfl
  smul_zero _ := map_zero _
  smul_add _ x y := map_add _ x y
  add_smul a b x := by
    change (N.degZeroRingHom (a + b)) x = _
    rw [map_add]
    rfl
  zero_smul x := by
    change (N.degZeroRingHom 0) x = 0
    rw [map_zero]
    rfl

attribute [instance] degZeroModule

end API

/-- Morphisms of `PeriodicGradedModule 𝒜`, intertwining `hsmul` and `shift`. -/
@[ext] structure Hom (M N : PeriodicGradedModule.{v} 𝒜) where
  /-- Component additive homomorphism in each degree `n : ℤ`. -/
  toFun : ∀ n : ℤ, M.piece n →+ N.piece n
  /-- Compatibility with `hsmul`. -/
  map_hsmul : ∀ {i n : ℤ} (a : 𝒜 i) (x : M.piece n),
    toFun (i + n) (M.hsmul a x) = N.hsmul a (toFun n x)
  /-- Compatibility with `shift`. -/
  map_shift : ∀ (n : ℤ) (x : M.piece n), toFun (n + 1) (M.shift n x) = N.shift n (toFun n x)

/-- Category structure on `PeriodicGradedModule 𝒜`. -/
instance instCategory : Category.{v, max u (v + 1)} (PeriodicGradedModule.{v} 𝒜) where
  Hom M N := Hom M N
  id M :=
    { toFun := fun _ ↦ AddMonoidHom.id _
      map_hsmul := fun _ _ ↦ rfl
      map_shift := fun _ _ ↦ rfl }
  comp f g :=
    { toFun := fun n ↦ (g.toFun n).comp (f.toFun n)
      map_hsmul := fun a x ↦ by simp [f.map_hsmul, g.map_hsmul]
      map_shift := fun n x ↦ by simp [f.map_shift, g.map_shift] }

@[simp] theorem id_toFun (M : PeriodicGradedModule.{v} 𝒜) (n : ℤ) (x : M.piece n) :
    (𝟙 M : Hom M M).toFun n x = x := rfl

@[simp] theorem comp_toFun {L M N : PeriodicGradedModule.{v} 𝒜} (f : L ⟶ M) (g : M ⟶ N)
    (n : ℤ) (x : L.piece n) : (f ≫ g).toFun n x = g.toFun n (f.toFun n x) := rfl

/-- Morphisms of periodic graded modules commute with `castPiece`. -/
theorem Hom.map_castPiece {M N : PeriodicGradedModule.{v} 𝒜} (f : M ⟶ N)
    {m n : ℤ} (h : m = n) (x : M.piece m) :
    f.toFun n (M.castPiece h x) = N.castPiece h (f.toFun m x) := by
  subst h
  rfl

/-- Morphisms of periodic graded modules commute with `(shift n).symm`. -/
theorem Hom.map_shift_symm {M N : PeriodicGradedModule.{v} 𝒜} (f : M ⟶ N) (n : ℤ)
    (x : M.piece (n + 1)) :
    f.toFun n ((M.shift n).symm x) = (N.shift n).symm (f.toFun (n + 1) x) := by
  apply (N.shift n).injective
  rw [← f.map_shift, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

@[simp] theorem Hom.map_toZero {M N : PeriodicGradedModule.{v} 𝒜} (f : M ⟶ N) (n : ℤ)
    (x : M.piece n) : N.toZero n (f.toFun n x) = f.toFun 0 (M.toZero n x) := by
  refine Int.induction_on n (fun x ↦ by simp) ?_ ?_ x
  · intro k ih x
    rw [← M.toZero_shift_symm k x, ← ih, f.map_shift_symm, N.toZero_shift_symm]
  · intro k ih x
    have h : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by lia
    have hN : N.toZero (-(k : ℤ)) (N.castPiece h (f.toFun _ (M.shift _ x))) =
        N.toZero (-(k : ℤ) - 1) (f.toFun (-(k : ℤ) - 1) x) := by
      rw [f.map_shift, N.toZero_castPiece, N.toZero_shift]
    rw [← hN, ← f.map_castPiece h, ih, M.toZero_castPiece, M.toZero_shift]

/-- Morphisms of periodic graded modules intertwine the degree-`0` `A`-actions. -/
theorem Hom.map_degZeroRingHom {M N : PeriodicGradedModule.{v} 𝒜} (f : M ⟶ N) (a : A)
    (x : M.piece 0) : f.toFun 0 (M.degZeroRingHom a x) = N.degZeroRingHom a (f.toFun 0 x) := by
  refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ a
  · simp
  · intro i a
    rw [M.degZeroRingHom_coe, N.degZeroRingHom_coe, ← f.map_toZero, f.map_hsmul]
  · intro a₁ a₂ h₁ h₂
    have hadd : ∀ (P : PeriodicGradedModule.{v} 𝒜) (y : P.piece 0),
        P.degZeroRingHom (a₁ + a₂) y = P.degZeroRingHom a₁ y + P.degZeroRingHom a₂ y :=
      fun P y ↦ by rw [map_add]; rfl
    rw [hadd M, hadd N, map_add, h₁, h₂]

/-! ### Canonical `LaurentPolynomial ℤ`-action on `⨁ n, N.piece n` -/

section LaurentAction

variable (N : PeriodicGradedModule.{v} 𝒜)

/-- The degree-`k` shift automorphism on the total direct sum `⨁ n : ℤ, N.piece n`. -/
@[expose]
def shiftSum (k : ℤ) : (⨁ n : ℤ, N.piece n) →+ (⨁ n : ℤ, N.piece n) :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of N.piece (n + k)).comp (N.shiftIso n (n + k)).toAddMonoidHom

@[simp] theorem shiftSum_of (k n : ℤ) (x : N.piece n) :
    N.shiftSum k (DirectSum.of N.piece n x) =
      DirectSum.of N.piece (n + k) (N.shiftIso n (n + k) x) := by
  simp [shiftSum]

private theorem directSum_of_shiftIso_cast {l m n : ℤ} (h : m = n) (x : N.piece l) :
    DirectSum.of N.piece m (N.shiftIso l m x) = DirectSum.of N.piece n (N.shiftIso l n x) := by
  subst h
  rfl

/-- Shifting by `0` on `⨁ n : ℤ, N.piece n` is the identity. -/
theorem shiftSum_zero : N.shiftSum 0 = AddMonoidHom.id _ := by
  apply DirectSum.addHom_ext
  intro n x
  rw [shiftSum_of, AddMonoidHom.id_apply, N.directSum_of_shiftIso_cast (add_zero n),
    N.shiftIso_refl]

/-- Shifting on `⨁ n : ℤ, N.piece n` is additive in the shift degree. -/
theorem shiftSum_add (k₁ k₂ : ℤ) :
    N.shiftSum (k₁ + k₂) = (N.shiftSum k₂).comp (N.shiftSum k₁) := by
  apply DirectSum.addHom_ext
  intro n x
  simp only [AddMonoidHom.comp_apply, shiftSum_of]
  rw [N.directSum_of_shiftIso_cast (add_assoc n k₁ k₂).symm,
    ← N.shiftIso_trans n (n + k₁) ((n + k₁) + k₂)]

/-- Ring hom `LaurentPolynomial ℤ →+* AddMonoid.End (⨁ n, N.piece n)`. -/
@[expose]
noncomputable def laurentRingHom :
    LaurentPolynomial ℤ →+* AddMonoid.End (⨁ n : ℤ, N.piece n) :=
  (AddMonoidAlgebra.lift ℤ (AddMonoid.End (⨁ n : ℤ, N.piece n)) ℤ
    { toFun := fun k ↦ N.shiftSum k.toAdd
      map_one' := N.shiftSum_zero
      map_mul' := fun k₁ k₂ ↦ by
        change N.shiftSum (k₁.toAdd + k₂.toAdd) =
          (N.shiftSum k₁.toAdd).comp (N.shiftSum k₂.toAdd)
        rw [add_comm, N.shiftSum_add] }).toRingHom

/-- `LaurentPolynomial.T k` acts on `⨁ n : ℤ, N.piece n` as `N.shiftSum k`. -/
theorem laurentRingHom_def (k : ℤ) : N.laurentRingHom (LaurentPolynomial.T k) = N.shiftSum k := by
  change AddMonoidAlgebra.lift ℤ (AddMonoid.End (⨁ n : ℤ, N.piece n)) ℤ _
      (AddMonoidAlgebra.single k (1 : ℤ)) = N.shiftSum k
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- Canonical `LaurentPolynomial ℤ`-module structure on `⨁ n : ℤ, N.piece n`
(`T 1` as `shift`, `T (-1)` as `shift.symm`). -/
@[expose, instance_reducible]
noncomputable def laurentModule : Module (LaurentPolynomial ℤ) (⨁ n : ℤ, N.piece n) where
  smul p v := N.laurentRingHom p v
  one_smul v := by
    change (N.laurentRingHom 1) v = v
    rw [map_one]
    rfl
  mul_smul p q v := by
    change (N.laurentRingHom (p * q)) v = (N.laurentRingHom p) ((N.laurentRingHom q) v)
    rw [map_mul]
    rfl
  smul_zero _ := map_zero _
  smul_add _ v w := map_add _ v w
  add_smul p q v := by
    change (N.laurentRingHom (p + q)) v = _
    rw [map_add]
    rfl
  zero_smul v := by
    change (N.laurentRingHom 0) v = 0
    rw [map_zero]
    rfl

/-- Action of `LaurentPolynomial.T k` on a summand `DirectSum.of N.piece n x`. -/
theorem laurentAction_T (k n : ℤ) (x : N.piece n) :
    (N.laurentRingHom (LaurentPolynomial.T k)) (DirectSum.of N.piece n x) =
      DirectSum.of N.piece (n + k) (N.shiftIso n (n + k) x) := by
  rw [N.laurentRingHom_def]
  exact N.shiftSum_of k n x

@[simp] theorem laurentAction_T_one (n : ℤ) (x : N.piece n) :
    (N.laurentRingHom (LaurentPolynomial.T 1)) (DirectSum.of N.piece n x) =
      DirectSum.of N.piece (n + 1) (N.shift n x) := by
  rw [N.laurentAction_T, N.shiftIso_succ]

@[simp] theorem laurentAction_T_neg_one (n : ℤ) (x : N.piece (n + 1)) :
    (N.laurentRingHom (LaurentPolynomial.T (-1))) (DirectSum.of N.piece (n + 1) x) =
      DirectSum.of N.piece n ((N.shift n).symm x) := by
  rw [N.laurentAction_T, N.directSum_of_shiftIso_cast (show (n + 1) + (-1 : ℤ) = n by lia),
    N.shiftIso_pred]

/-- Homogeneous action of `a ∈ 𝒜 i` lifted to `⨁ n : ℤ, N.piece n`. -/
@[expose]
def hsmulSum {i : ℤ} (a : 𝒜 i) : (⨁ n : ℤ, N.piece n) →+ (⨁ n : ℤ, N.piece n) :=
  DirectSum.toAddMonoid fun n ↦ (DirectSum.of N.piece (i + n)).comp
    { toFun := N.hsmul a
      map_zero' := N.hsmul_zero a
      map_add' := N.hsmul_add a }

@[simp] theorem hsmulSum_of {i : ℤ} (a : 𝒜 i) (n : ℤ) (x : N.piece n) :
    N.hsmulSum a (DirectSum.of N.piece n x) = DirectSum.of N.piece (i + n) (N.hsmul a x) := by
  simp [hsmulSum]

/-- The `LaurentPolynomial ℤ`-action on `⨁ n, N.piece n` commutes with `hsmulSum`. -/
theorem laurentAction_comm_hsmul (p : LaurentPolynomial ℤ) {i : ℤ} (a : 𝒜 i)
    (v : ⨁ n : ℤ, N.piece n) :
    (N.laurentRingHom p) (N.hsmulSum a v) = N.hsmulSum a ((N.laurentRingHom p) v) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hadd : ∀ w, (N.laurentRingHom (p + q)) w =
        (N.laurentRingHom p) w + (N.laurentRingHom q) w := fun w ↦ by rw [map_add]; rfl
    rw [hadd, hadd, map_add, hp, hq]
  | C_mul_T k c =>
    have hC : ∀ w, (N.laurentRingHom (LaurentPolynomial.C c)) w = c • w := fun w ↦ by
      change (AddMonoidAlgebra.lift ℤ (AddMonoid.End (⨁ n : ℤ, N.piece n)) ℤ _
          (AddMonoidAlgebra.single 0 c)) w = c • w
      rw [AddMonoidAlgebra.lift_single]
      change (c • N.shiftSum 0) w = c • w
      rw [N.shiftSum_zero]
      rfl
    have hmul : ∀ w, (N.laurentRingHom (LaurentPolynomial.C c * LaurentPolynomial.T k)) w =
        (N.laurentRingHom (LaurentPolynomial.C c)) ((N.laurentRingHom (LaurentPolynomial.T k)) w) :=
      fun w ↦ by rw [map_mul]; rfl
    rw [hmul, hmul, hC, hC, map_zsmul]
    congr 1
    induction v using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      rw [N.hsmulSum_of, N.laurentAction_T, N.laurentAction_T, N.hsmulSum_of,
        N.directSum_of_shiftIso_cast (add_assoc i n k), N.shiftIso_hsmul]
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add]
      rw [hv₁, hv₂]

end LaurentAction

end PeriodicGradedModule

/-! ### Functors and the Deperiodization Equivalence -/

variable (𝒜)

/-- Sends an ungraded `A`-module `M` to the constant graded family `n ↦ M` (`M[t, t⁻¹]`). -/
@[expose]
def deperiodizeFunctor : ModuleCat.{v} A ⥤ PeriodicGradedModule.{v} 𝒜 where
  obj M :=
    { piece := fun _ ↦ M
      addCommGroup := fun _ ↦ M.isAddCommGroup
      hsmul := fun a m ↦ (a : A) • m
      hsmul_add := fun a x y ↦ smul_add (a : A) x y
      add_hsmul := fun a b x ↦ add_smul (a : A) (b : A) x
      one_hsmul := fun x ↦ by simp
      mul_hsmul := fun a b x ↦ by simp [mul_smul]
      shift := fun _ ↦ AddEquiv.refl M
      shift_hsmul := fun _ _ ↦ by simp }
  map f :=
    { toFun := fun _ ↦ f.hom.toAddMonoidHom
      map_hsmul := fun a x ↦ f.hom.map_smul (a : A) x
      map_shift := fun _ _ ↦ rfl }

@[simp] theorem deperiodizeFunctor_obj_piece (M : ModuleCat.{v} A) (n : ℤ) :
    ((deperiodizeFunctor.{v} 𝒜).obj M).piece n = M := rfl

@[simp] theorem deperiodizeFunctor_obj_hsmul (M : ModuleCat.{v} A) {i n : ℤ} (a : 𝒜 i)
    (x : M) : ((deperiodizeFunctor.{v} 𝒜).obj M).hsmul (n := n) a x = (a : A) • x := rfl

/-- Shift map in `(deperiodizeFunctor 𝒜).obj M` is the identity on `M`. -/
theorem deperiodizeFunctor_obj_shift (M : ModuleCat.{v} A) (n : ℤ) (x : M) :
    ((deperiodizeFunctor.{v} 𝒜).obj M).shift n x = x := rfl

/-- Action of `deperiodizeFunctor` on morphisms in every degree. -/
theorem deperiodizeFunctor_map_toFun {M N : ModuleCat.{v} A} (f : M ⟶ N)
    (n : ℤ) (x : M) : ((deperiodizeFunctor.{v} 𝒜).map f).toFun n x = f x := rfl

/-- Identifying degree `n` with degree `0` in `(deperiodizeFunctor 𝒜).obj M` is the identity. -/
theorem deperiodizeFunctor_obj_toZero (M : ModuleCat.{v} A) (n : ℤ) (x : M) :
    ((deperiodizeFunctor.{v} 𝒜).obj M).toZero n x = x := by
  refine Int.induction_on n (fun _ ↦ rfl) (fun k ih y ↦ ?_) (fun k ih y ↦ ?_) x
  · exact (((deperiodizeFunctor.{v} 𝒜).obj M).toZero_shift k y).symm.trans (ih y)
  · have h := ((deperiodizeFunctor.{v} 𝒜).obj M).toZero_shift (-k - 1) y
    have h2 : ((deperiodizeFunctor.{v} 𝒜).obj M).toZero ((-k - 1 : ℤ) + 1) y =
        ((deperiodizeFunctor.{v} 𝒜).obj M).toZero (-k) y :=
      congrArg (fun m ↦ ((deperiodizeFunctor.{v} 𝒜).obj M).toZero m y) (by lia)
    exact h.symm.trans (h2.trans (ih y))

/-- The reconstructed degree-`0` `A`-action on `(deperiodizeFunctor 𝒜).obj M` agrees with scalar
multiplication on `M`. -/
theorem deperiodizeFunctor_obj_degZeroRingHom (M : ModuleCat.{v} A) (a : A) (x : M) :
    ((deperiodizeFunctor.{v} 𝒜).obj M).degZeroRingHom a x = a • x := by
  refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ a
  · rw [map_zero, zero_smul]
    rfl
  · intro i a
    have h := ((deperiodizeFunctor.{v} 𝒜).obj M).degZeroRingHom_coe a x
    rwa [deperiodizeFunctor_obj_hsmul, deperiodizeFunctor_obj_toZero] at h
  · intro a₁ a₂ h₁ h₂
    have hadd : ((deperiodizeFunctor.{v} 𝒜).obj M).degZeroRingHom (a₁ + a₂) x =
        ((deperiodizeFunctor.{v} 𝒜).obj M).degZeroRingHom a₁ x +
          ((deperiodizeFunctor.{v} 𝒜).obj M).degZeroRingHom a₂ x := by rw [map_add]; rfl
    rw [hadd, h₁, h₂]
    exact (add_smul a₁ a₂ x).symm

/-- Sends `N : PeriodicGradedModule 𝒜` to `N.piece 0` with its reconstructed `A`-module. -/
@[expose]
noncomputable def degZeroFunctor : PeriodicGradedModule.{v} 𝒜 ⥤ ModuleCat.{v} A where
  obj N := ModuleCat.of A (PeriodicGradedModule.DegZeroCarrier N)
  map f := ModuleCat.ofHom
    { toFun := f.toFun 0
      map_add' := fun x y ↦ (f.toFun 0).map_add x y
      map_smul' := fun a x ↦ f.map_degZeroRingHom a x }

@[simp] theorem degZeroFunctor_obj_carrier (N : PeriodicGradedModule.{v} 𝒜) :
    (((degZeroFunctor.{v} 𝒜).obj N) : Type v) = PeriodicGradedModule.DegZeroCarrier N := rfl

/-- Action of `degZeroFunctor` on morphisms. -/
theorem degZeroFunctor_map_apply {M N : PeriodicGradedModule.{v} 𝒜} (f : M ⟶ N)
    (x : M.piece 0) : ((degZeroFunctor.{v} 𝒜).map f) x = f.toFun 0 x := rfl

/-- Unit natural isomorphism `𝟭 (ModuleCat A) ≅ deperiodizeFunctor ⋙ degZeroFunctor`. -/
@[expose]
noncomputable def deperiodizationUnitIso :
    𝟭 (ModuleCat.{v} A) ≅ deperiodizeFunctor.{v} 𝒜 ⋙ degZeroFunctor.{v} 𝒜 :=
  NatIso.ofComponents
    (fun M ↦
      { hom := ModuleCat.ofHom
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun a x ↦ (deperiodizeFunctor_obj_degZeroRingHom 𝒜 M a x).symm }
        inv := ModuleCat.ofHom
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun a x ↦ deperiodizeFunctor_obj_degZeroRingHom 𝒜 M a x }
        hom_inv_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro _
          rfl
        inv_hom_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro _
          rfl })
    (fun _ ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro _
      rfl)

/-- Counit natural isomorphism `degZeroFunctor 𝒜 ⋙ deperiodizeFunctor 𝒜 ≅ 𝟭`. -/
@[expose]
noncomputable def deperiodizationCounitIso :
    degZeroFunctor.{v} 𝒜 ⋙ deperiodizeFunctor.{v} 𝒜 ≅
      𝟭 (PeriodicGradedModule.{v} 𝒜) :=
  NatIso.ofComponents
    (fun N ↦
      { hom :=
          { toFun := fun n ↦ (N.toZero n).symm.toAddMonoidHom
            map_hsmul := fun {i n} a (x : N.piece 0) ↦ by
              apply (N.toZero (i + n)).injective
              have h1 : (N.toZero (i + n)) ((N.toZero (i + n)).symm (N.degZeroRingHom (a : A) x)) =
                  (N.toZero (i + n)) (N.hsmul a ((N.toZero n).symm x)) := by
                rw [AddEquiv.apply_symm_apply, N.degZeroRingHom_coe,
                  N.toZero_hsmul a n ((N.toZero n).symm x), AddEquiv.apply_symm_apply]
              exact h1
            map_shift := fun n (x : N.piece 0) ↦ by
              apply (N.toZero (n + 1)).injective
              have h1 : (N.toZero (n + 1)) ((N.toZero (n + 1)).symm x) =
                  (N.toZero (n + 1)) (N.shift n ((N.toZero n).symm x)) := by
                rw [AddEquiv.apply_symm_apply, N.toZero_shift, AddEquiv.apply_symm_apply]
              exact h1 }
        inv :=
          { toFun := fun n ↦ (N.toZero n).toAddMonoidHom
            map_hsmul := fun {i n} a x ↦ by
              change N.toZero (i + n) (N.hsmul a x) = N.degZeroRingHom (a : A) (N.toZero n x)
              rw [N.degZeroRingHom_coe, N.toZero_hsmul]
            map_shift := fun n x ↦ N.toZero_shift n x }
        hom_inv_id := by
          apply PeriodicGradedModule.Hom.ext
          funext n
          ext x
          exact AddEquiv.apply_symm_apply (N.toZero n) x
        inv_hom_id := by
          apply PeriodicGradedModule.Hom.ext
          funext n
          ext x
          exact AddEquiv.symm_apply_apply (N.toZero n) x })
    (fun {M N} f ↦ by
      apply PeriodicGradedModule.Hom.ext
      funext n
      ext (x : M.piece 0)
      apply (N.toZero n).injective
      have h1 : (N.toZero n) ((N.toZero n).symm (f.toFun 0 x)) =
          (N.toZero n) (f.toFun n ((M.toZero n).symm x)) := by
        rw [AddEquiv.apply_symm_apply, f.map_toZero, AddEquiv.apply_symm_apply]
      exact h1)

/-- **Laurent Deperiodization Equivalence**: `ModuleCat A ≌ PeriodicGradedModule 𝒜`. -/
@[expose]
noncomputable def deperiodizationEquivalence :
    ModuleCat.{v} A ≌ PeriodicGradedModule.{v} 𝒜 where
  functor := deperiodizeFunctor.{v} 𝒜
  inverse := degZeroFunctor.{v} 𝒜
  unitIso := deperiodizationUnitIso.{v} 𝒜
  counitIso := deperiodizationCounitIso.{v} 𝒜
  functor_unitIso_comp M := by
    apply PeriodicGradedModule.Hom.ext
    funext n
    ext (x : M)
    change (((deperiodizeFunctor.{v} 𝒜).obj M).toZero n).symm x = x
    apply (((deperiodizeFunctor.{v} 𝒜).obj M).toZero n).injective
    have h1 : (((deperiodizeFunctor.{v} 𝒜).obj M).toZero n)
        ((((deperiodizeFunctor.{v} 𝒜).obj M).toZero n).symm x) = x :=
      AddEquiv.apply_symm_apply (((deperiodizeFunctor.{v} 𝒜).obj M).toZero n) x
    exact h1.trans (deperiodizeFunctor_obj_toZero 𝒜 M n x).symm

@[simp] theorem deperiodizationEquivalence_functor :
    (deperiodizationEquivalence.{v} 𝒜).functor = deperiodizeFunctor.{v} 𝒜 := rfl

@[simp] theorem deperiodizationEquivalence_inverse :
    (deperiodizationEquivalence.{v} 𝒜).inverse = degZeroFunctor.{v} 𝒜 := rfl

/-- Forward unit component of `deperiodizationEquivalence` is the identity on elements. -/
theorem deperiodizationEquivalence_unitIso_hom_apply (M : ModuleCat.{v} A) (x : M) :
    ((deperiodizationEquivalence.{v} 𝒜).unitIso.hom.app M) x = x := rfl

/-- Inverse unit component of `deperiodizationEquivalence` is the identity on elements. -/
theorem deperiodizationEquivalence_unitIso_inv_apply (M : ModuleCat.{v} A) (x : M) :
    ((deperiodizationEquivalence.{v} 𝒜).unitIso.inv.app M) x = x := rfl

/-- Forward counit component of `deperiodizationEquivalence` is `(N.toZero n).symm`. -/
theorem deperiodizationEquivalence_counitIso_hom_toFun (N : PeriodicGradedModule.{v} 𝒜)
    (n : ℤ) (x : N.piece 0) :
    (((deperiodizationEquivalence.{v} 𝒜).counitIso.hom.app N).toFun n) x = (N.toZero n).symm x :=
  rfl

/-- Inverse counit component of `deperiodizationEquivalence` is `N.toZero n`. -/
theorem deperiodizationEquivalence_counitIso_inv_toFun (N : PeriodicGradedModule.{v} 𝒜)
    (n : ℤ) (x : N.piece n) :
    (((deperiodizationEquivalence.{v} 𝒜).counitIso.inv.app N).toFun n) x = N.toZero n x := rfl

end Periodic

end GradedModule

/-! ## Part 2: Homological Shearing Equivalence -/

namespace CochainComplex

section Shearing

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Homological shearing functor `(-)^\Rightarrow` shifting weight `i` by `-2 * i`. -/
@[expose]
noncomputable def shearFunctor :
    (Discrete ℤ ⥤ CochainComplex C ℤ) ⥤ (Discrete ℤ ⥤ CochainComplex C ℤ) where
  obj X := Discrete.functor fun i ↦ (X.obj ⟨i⟩)⟦-2 * i⟧
  map f := Discrete.natTrans fun i ↦ (f.app i)⟦-2 * i.as⟧'
  map_id X := by
    apply NatTrans.ext
    funext ⟨i⟩
    exact (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-2 * i)).map_id (X.obj ⟨i⟩)
  map_comp f g := by
    apply NatTrans.ext
    funext ⟨i⟩
    exact (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-2 * i)).map_comp
      (f.app ⟨i⟩) (g.app ⟨i⟩)

/-- Inverse homological shearing functor `(-)^\Leftarrow` shifting weight `i` by `2 * i`. -/
@[expose]
noncomputable def unshearFunctor :
    (Discrete ℤ ⥤ CochainComplex C ℤ) ⥤ (Discrete ℤ ⥤ CochainComplex C ℤ) where
  obj X := Discrete.functor fun i ↦ (X.obj ⟨i⟩)⟦2 * i⟧
  map f := Discrete.natTrans fun i ↦ (f.app i)⟦2 * i.as⟧'
  map_id X := by
    apply NatTrans.ext
    funext ⟨i⟩
    exact (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (2 * i)).map_id (X.obj ⟨i⟩)
  map_comp f g := by
    apply NatTrans.ext
    funext ⟨i⟩
    exact (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (2 * i)).map_comp
      (f.app ⟨i⟩) (g.app ⟨i⟩)

@[simp] theorem shearFunctor_obj_obj (X : Discrete ℤ ⥤ CochainComplex C ℤ) (i : ℤ) :
    ((shearFunctor C).obj X).obj ⟨i⟩ = (X.obj ⟨i⟩)⟦-2 * i⟧ := rfl

@[simp] theorem shearFunctor_map_app {X Y : Discrete ℤ ⥤ CochainComplex C ℤ} (f : X ⟶ Y)
    (i : ℤ) : ((shearFunctor C).map f).app ⟨i⟩ = (f.app ⟨i⟩)⟦-2 * i⟧' := rfl

@[simp] theorem unshearFunctor_obj_obj (X : Discrete ℤ ⥤ CochainComplex C ℤ) (i : ℤ) :
    ((unshearFunctor C).obj X).obj ⟨i⟩ = (X.obj ⟨i⟩)⟦2 * i⟧ := rfl

@[simp] theorem unshearFunctor_map_app {X Y : Discrete ℤ ⥤ CochainComplex C ℤ} (f : X ⟶ Y)
    (i : ℤ) : ((unshearFunctor C).map f).app ⟨i⟩ = (f.app ⟨i⟩)⟦2 * i⟧' := rfl

/-- **Homological Shearing Equivalence** on `Discrete ℤ ⥤ CochainComplex C ℤ`. -/
@[expose]
noncomputable def shearingEquivalence :
    (Discrete ℤ ⥤ CochainComplex C ℤ) ≌ (Discrete ℤ ⥤ CochainComplex C ℤ) where
  functor := shearFunctor C
  inverse := unshearFunctor C
  unitIso := NatIso.ofComponents
    (fun X ↦ Discrete.natIso fun i ↦
      ((shiftEquiv' (CochainComplex C ℤ) (-2 * i.as) (2 * i.as) (by lia)).unitIso).app (X.obj i))
    (fun f ↦ by
      apply NatTrans.ext
      funext ⟨i⟩
      exact ((shiftEquiv' (CochainComplex C ℤ) (-2 * i) (2 * i) (by lia)).unitIso.hom).naturality
        (f.app ⟨i⟩))
  counitIso := NatIso.ofComponents
    (fun X ↦ Discrete.natIso fun i ↦
      ((shiftEquiv' (CochainComplex C ℤ) (-2 * i.as) (2 * i.as) (by lia)).counitIso).app
        (X.obj i))
    (fun f ↦ by
      apply NatTrans.ext
      funext ⟨i⟩
      exact
        ((shiftEquiv' (CochainComplex C ℤ) (-2 * i) (2 * i) (by lia)).counitIso.hom).naturality
          (f.app ⟨i⟩))
  functor_unitIso_comp X := by
    apply NatTrans.ext
    funext ⟨i⟩
    exact (shiftEquiv' (CochainComplex C ℤ) (-2 * i) (2 * i) (by lia)).functor_unitIso_comp
      (X.obj ⟨i⟩)

@[simp] theorem shearingEquivalence_functor :
    (shearingEquivalence C).functor = shearFunctor C := rfl

@[simp] theorem shearingEquivalence_inverse :
    (shearingEquivalence C).inverse = unshearFunctor C := rfl

/-- On weight `0` (`𝔾_m`-invariants), homological shearing is isomorphic to the identity. -/
@[expose]
noncomputable def shearFunctorZero (X : Discrete ℤ ⥤ CochainComplex C ℤ) :
    ((shearFunctor C).obj X).obj ⟨0⟩ ≅ X.obj ⟨0⟩ :=
  (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) (-2 * (0 : ℤ)) (by norm_num)).app
    (X.obj ⟨0⟩)

/-- Definition of `shearFunctorZero C X` via `shiftFunctorZero'`. -/
theorem shearFunctorZero_def (X : Discrete ℤ ⥤ CochainComplex C ℤ) :
    shearFunctorZero C X =
      (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) (-2 * (0 : ℤ)) (by norm_num)).app
        (X.obj ⟨0⟩) := rfl

/-- Homological shearing commutes naturally with overall cohomological shift `⟦n⟧`. -/
@[expose]
noncomputable def shearFunctorShiftComm (n : ℤ) :
    shearFunctor C ⋙ (Functor.whiskeringRight (Discrete ℤ) _ _).obj
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ≅
      (Functor.whiskeringRight (Discrete ℤ) _ _).obj
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ⋙ shearFunctor C :=
  NatIso.ofComponents
    (fun X ↦ Discrete.natIso fun i ↦
      (CategoryTheory.shiftFunctorComm (CochainComplex C ℤ) (-2 * i.as) n).app (X.obj i))
    (fun f ↦ by
      apply NatTrans.ext
      funext ⟨i⟩
      exact ((CategoryTheory.shiftFunctorComm (CochainComplex C ℤ) (-2 * i) n).hom).naturality
        (f.app ⟨i⟩))

@[simp] theorem shearFunctorShiftComm_hom_app (n : ℤ)
    (X : Discrete ℤ ⥤ CochainComplex C ℤ) (i : ℤ) :
    ((shearFunctorShiftComm C n).hom.app X).app ⟨i⟩ =
      (CategoryTheory.shiftFunctorComm (CochainComplex C ℤ) (-2 * i) n).hom.app
        (X.obj ⟨i⟩) := rfl

/-- Because `-2 * i` is even, `(-1)^(-2i) = 1`, leaving differentials untwisted. -/
theorem shearFunctor_sign_even (X : Discrete ℤ ⥤ CochainComplex C ℤ) (i p q : ℤ) :
    (((shearFunctor C).obj X).obj ⟨i⟩).d p q =
      (X.obj ⟨i⟩).d (p + (-2 * i)) (q + (-2 * i)) := by
  change (-2 * i).negOnePow • (X.obj ⟨i⟩).d (p + (-2 * i)) (q + (-2 * i)) = _
  rw [Int.negOnePow_even (-2 * i) ⟨-i, by lia⟩, one_smul]

/-- Explicit degree-`p` isomorphism identifying `((X^⇒)_i)^p` with `(X_i)^(p - 2i)`. -/
@[expose]
noncomputable def shearFunctorObjX (X : Discrete ℤ ⥤ CochainComplex C ℤ) (i p : ℤ) :
    (((shearFunctor C).obj X).obj ⟨i⟩).X p ≅ (X.obj ⟨i⟩).X (p + (-2 * i)) := Iso.refl _

@[simp] theorem shearFunctorObjX_hom (X : Discrete ℤ ⥤ CochainComplex C ℤ) (i p : ℤ) :
    (shearFunctorObjX C X i p).hom = 𝟙 _ := rfl

@[simp] theorem shearFunctorObjX_inv (X : Discrete ℤ ⥤ CochainComplex C ℤ) (i p : ℤ) :
    (shearFunctorObjX C X i p).inv = 𝟙 _ := rfl

end Shearing

end CochainComplex

/-! ## Part 3: Positive and Negative Separation Witnesses -/

namespace GradedModule

section Witnesses

/-- Augmentation `LaurentPolynomial ℤ`-module structure on `ℤ` via evaluation at `T = 1`. -/
@[expose, instance_reducible]
noncomputable def laurentAugmentModule : Module (LaurentPolynomial ℤ) ℤ :=
  Module.compHom ℤ (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))

/-- Positive witness 1: Over `LaurentPolynomial ℤ`, `deperiodizationEquivalence` acts on both
`LaurentPolynomial ℤ` and `ℤ`, producing nontrivial periodic pieces in every degree. -/
theorem laurentIntDeperiodizationWitness :
    let 𝒜 : ℤ → Submodule ℤ (LaurentPolynomial ℤ) := AddMonoidAlgebra.grade ℤ
    let M₁ : ModuleCat.{0} (LaurentPolynomial ℤ) :=
      ModuleCat.of (LaurentPolynomial ℤ) (LaurentPolynomial ℤ)
    let M₂ : ModuleCat.{0} (LaurentPolynomial ℤ) :=
      @ModuleCat.of (LaurentPolynomial ℤ) _ ℤ inferInstance laurentAugmentModule
    Nontrivial M₁ ∧ Nontrivial M₂ ∧
      (∀ n : ℤ, Nontrivial (((deperiodizeFunctor.{0} 𝒜).obj M₁).piece n)) ∧
      (∀ n : ℤ, Nontrivial (((deperiodizeFunctor.{0} 𝒜).obj M₂).piece n)) ∧
      Nonempty (M₁ ≅ (degZeroFunctor.{0} 𝒜).obj ((deperiodizeFunctor.{0} 𝒜).obj M₁)) ∧
      Nonempty (M₂ ≅ (degZeroFunctor.{0} 𝒜).obj ((deperiodizeFunctor.{0} 𝒜).obj M₂)) :=
  ⟨inferInstance, inferInstance, fun _ ↦ (inferInstance : Nontrivial (LaurentPolynomial ℤ)),
    fun _ ↦ (inferInstance : Nontrivial ℤ), ⟨(deperiodizationUnitIso.{0} _).app _⟩,
    ⟨(deperiodizationUnitIso.{0} _).app _⟩⟩

/-- Trivial `ℤ`-grading on `ℤ` concentrated in degree `0`. -/
@[expose]
def trivialIntGrading (n : ℤ) : AddSubgroup ℤ := if n = 0 then ⊤ else ⊥

@[simp] theorem trivialIntGrading_zero : trivialIntGrading 0 = ⊤ := rfl

/-- Every nonzero degree of `trivialIntGrading` is `⊥`. -/
theorem trivialIntGrading_of_ne {n : ℤ} (hn : n ≠ 0) :
    trivialIntGrading n = ⊥ := ite_eq_right hn

private theorem trivialIntGrading_eq_zero {n : ℤ} (hn : n ≠ 0) {a : ℤ}
    (ha : a ∈ trivialIntGrading n) : a = 0 := by
  simpa [trivialIntGrading_of_ne hn] using ha

/-- Canonical decomposition homomorphism `ℤ →+ ⨁ i : ℤ, trivialIntGrading i`. -/
@[expose]
def trivialIntDecomposeHom : ℤ →+ ⨁ i : ℤ, trivialIntGrading i :=
  (DirectSum.of (fun i ↦ trivialIntGrading i) 0).comp
    { toFun := fun x ↦ ⟨x, trivial⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- Graded-ring instance on `ℤ` concentrated in degree `0` via `trivialIntGrading`. -/
instance instGradedRingTrivialIntGrading : GradedRing trivialIntGrading where
  one_mem := by simp [trivialIntGrading]
  mul_mem {i j} a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi
        subst hj
        simp [trivialIntGrading]
      · rw [trivialIntGrading_eq_zero hj hb, mul_zero]
        exact zero_mem _
    · rw [trivialIntGrading_eq_zero hi ha, zero_mul]
      exact zero_mem _
  decompose' := trivialIntDecomposeHom
  left_inv x := DirectSum.coeAddMonoidHom_of trivialIntGrading 0 ⟨x, trivial⟩
  right_inv v := by
    ext i
    by_cases hi : i = 0
    · subst hi
      have hcoef : (DirectSum.coeAddMonoidHom trivialIntGrading v : ℤ) = (v 0 : ℤ) := by
        induction v using DirectSum.induction_on with
        | zero => simp
        | of j y =>
          by_cases hj : j = 0
          · subst hj
            rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_eq_same]
          · rw [DirectSum.coeAddMonoidHom_of, trivialIntGrading_eq_zero hj y.2,
              DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)]
            rfl
        | add v₁ v₂ h₁ h₂ =>
          rw [map_add, h₁, h₂, DFinsupp.add_apply, AddSubgroup.coe_add]
      change ((DirectSum.of (fun i ↦ trivialIntGrading i) 0
          ⟨DirectSum.coeAddMonoidHom trivialIntGrading v, trivial⟩) 0 : ℤ) = (v 0 : ℤ)
      rw [DirectSum.of_eq_same, hcoef]
    · exact (trivialIntGrading_eq_zero hi
          (trivialIntDecomposeHom (DirectSum.coeAddMonoidHom trivialIntGrading v) i).2).trans
        (trivialIntGrading_eq_zero hi (v i).2).symm

section SemiPeriodic

universe v u w

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubmonoidClass σ A]
  (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- A `ℤ`-graded `𝒜`-module with a (possibly non-invertible) degree-`1` shift map. -/
structure SemiPeriodicGradedModule where
  /-- Graded abelian group component in degree `n`. -/
  piece : ℤ → Type v
  /-- Each graded component is an additive commutative group. -/
  [addCommGroup : ∀ n : ℤ, AddCommGroup (piece n)]
  /-- Homogeneous action of `𝒜 i` on `piece n`. -/
  hsmul : ∀ {i n : ℤ}, 𝒜 i → piece n → piece (i + n)
  /-- Additivity in the module variable. -/
  hsmul_add : ∀ {i n : ℤ} (a : 𝒜 i) (x y : piece n), hsmul a (x + y) = hsmul a x + hsmul a y
  /-- Additivity in the ring variable. -/
  add_hsmul : ∀ {i n : ℤ} (a b : 𝒜 i) (x : piece n), hsmul (a + b) x = hsmul a x + hsmul b x
  /-- Unitality for `1 ∈ 𝒜 0`. -/
  one_hsmul : ∀ {n : ℤ} (x : piece n),
    hsmul (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0) x = (zero_add n).symm ▸ x
  /-- Associativity with graded multiplication in `𝒜`. -/
  mul_hsmul : ∀ {i j n : ℤ} (a : 𝒜 i) (b : 𝒜 j) (x : piece n),
    hsmul (⟨(a : A) * b, SetLike.GradedMul.mul_mem a.2 b.2⟩ : 𝒜 (i + j)) x =
      (add_assoc i j n) ▸ hsmul a (hsmul b x)
  /-- Degree-`1` endomorphism `piece n →+ piece (n + 1)`. -/
  shift : ∀ n : ℤ, piece n →+ piece (n + 1)
  /-- Endomorphism `shift` commutes with `hsmul`. -/
  shift_hsmul : ∀ {i n : ℤ} (a : 𝒜 i) (x : piece n),
    shift (i + n) (hsmul a x) = (add_assoc i n 1).symm ▸ hsmul a (shift n x)

attribute [instance] SemiPeriodicGradedModule.addCommGroup

variable {𝒜}

/-- Morphisms of `SemiPeriodicGradedModule 𝒜`. -/
@[ext] structure SemiPeriodicGradedModule.Hom (M N : SemiPeriodicGradedModule.{v} 𝒜) where
  /-- Component additive homomorphism in each degree `n : ℤ`. -/
  toFun : ∀ n : ℤ, M.piece n →+ N.piece n
  /-- Compatibility with `hsmul`. -/
  map_hsmul : ∀ {i n : ℤ} (a : 𝒜 i) (x : M.piece n),
    toFun (i + n) (M.hsmul a x) = N.hsmul a (toFun n x)
  /-- Compatibility with `shift`. -/
  map_shift : ∀ (n : ℤ) (x : M.piece n), toFun (n + 1) (M.shift n x) = N.shift n (toFun n x)

/-- Category structure on `SemiPeriodicGradedModule 𝒜`. -/
instance SemiPeriodicGradedModule.instCategory :
    Category.{v, max u (v + 1)} (SemiPeriodicGradedModule.{v} 𝒜) where
  Hom M N := SemiPeriodicGradedModule.Hom M N
  id M :=
    { toFun := fun _ ↦ AddMonoidHom.id _
      map_hsmul := fun _ _ ↦ rfl
      map_shift := fun _ _ ↦ rfl }
  comp f g :=
    { toFun := fun n ↦ (g.toFun n).comp (f.toFun n)
      map_hsmul := fun a x ↦ by simp [f.map_hsmul, g.map_hsmul]
      map_shift := fun n x ↦ by simp [f.map_shift, g.map_shift] }

end SemiPeriodic

section SemiPeriodicCounterexample

universe v

/-- Degree-`0` functor from `SemiPeriodicGradedModule trivialIntGrading` to `ModuleCat ℤ`. -/
@[expose]
def semiPeriodicDegZeroFunctor :
    SemiPeriodicGradedModule.{v} trivialIntGrading ⥤ ModuleCat.{v} ℤ where
  obj N := ModuleCat.of ℤ (N.piece 0)
  map f := ModuleCat.ofHom (f.toFun 0).toIntLinearMap

@[simp] theorem semiPeriodicDegZeroFunctor_map_apply
    {M N : SemiPeriodicGradedModule.{v} trivialIntGrading} (f : M ⟶ N) (x : M.piece 0) :
    (semiPeriodicDegZeroFunctor.map f) x = f.toFun 0 x := rfl

/-- Skyscraper graded pieces: `ℤ` in degree `1` and `PUnit` elsewhere. -/
abbrev skyscraperPiece (n : ℤ) : Type := if n = 1 then ℤ else PUnit

/-- Additive commutative group structure on each `skyscraperPiece n`. -/
instance instAddCommGroupSkyscraperPiece (n : ℤ) : AddCommGroup (skyscraperPiece n) := by
  unfold skyscraperPiece
  split_ifs <;> infer_instance

private theorem skyscraperPiece_eq_rec_add {m n : ℤ} (h : m = n) (x y : skyscraperPiece m) :
    (h ▸ (x + y) : skyscraperPiece n) = (h ▸ x) + (h ▸ y) := by
  subst h
  rfl

private theorem skyscraperPiece_eq_rec_zero {m n : ℤ} (h : m = n) :
    (h ▸ (0 : skyscraperPiece m) : skyscraperPiece n) = 0 := by
  subst h
  rfl

private theorem skyscraperPiece_eq_rec_mul {n : ℤ} (a b : ℤ) (x : skyscraperPiece n)
    (hL : n = 0 + 0 + n) (h₁ : n = 0 + n) (h₂ : 0 + n = 0 + (0 + n))
    (h₃ : 0 + 0 + n = 0 + (0 + n)) :
    (hL ▸ ((a * b) • x) : skyscraperPiece (0 + 0 + n)) =
      h₃ ▸ (h₂ ▸ (a • (h₁ ▸ (b • x)))) := by
  have hsm : ∀ {m p : ℤ} (hm : m = p) (y : skyscraperPiece m),
      (a • (hm ▸ y : skyscraperPiece p) : skyscraperPiece p) = hm ▸ (a • y) :=
    fun hm _ ↦ by subst hm; rfl
  have htr : ∀ {l m p : ℤ} (e₁ : l = m) (e₂ : m = p) (y : skyscraperPiece l),
      (e₂ ▸ (e₁ ▸ y) : skyscraperPiece p) = (e₁.trans e₂) ▸ y :=
    fun e₁ e₂ _ ↦ by subst e₁; subst e₂; rfl
  have hsymm : ∀ {m p : ℤ} (e : m = p) (y : skyscraperPiece m) (z : skyscraperPiece p),
      (e ▸ y = z) → (y = e.symm ▸ z) := fun e _ _ h ↦ by subst e; exact h
  rw [hsm h₁ (b • x), htr h₁ h₂]
  refine hsymm h₃ _ _ ?_
  rw [htr hL h₃, mul_smul]

/-- Nontrivial `ℤ`-graded `ℤ[t]`-module with `piece 0 = 0`, `piece 1 = ℤ`, and `shift = 0`. -/
@[expose]
def skyscraperSemiPeriodicModule : SemiPeriodicGradedModule.{0} trivialIntGrading where
  piece := skyscraperPiece
  addCommGroup := instAddCommGroupSkyscraperPiece
  hsmul {i n} a x :=
    if hi : i = 0 then (by rw [hi, zero_add] : n = i + n) ▸ ((a : ℤ) • x) else 0
  hsmul_add {i n} a x y := by
    by_cases hi : i = 0
    · simp only [dite_eq_left hi, smul_add, skyscraperPiece_eq_rec_add]
    · simp [hi]
  add_hsmul {i n} a b x := by
    by_cases hi : i = 0
    · simp only [dite_eq_left hi, AddSubgroup.coe_add, add_smul, skyscraperPiece_eq_rec_add]
    · simp [hi]
  one_hsmul {n} x := by simp only [↓reduceDIte, one_zsmul]
  mul_hsmul {i j n} a b x := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi
        subst hj
        simp only [↓reduceDIte]
        exact skyscraperPiece_eq_rec_mul (a : ℤ) (b : ℤ) x _ _ _ (add_assoc 0 0 n)
      · have hb : (b : ℤ) = 0 := trivialIntGrading_eq_zero hj b.2
        simp only [dite_eq_right (show i + j ≠ 0 by lia), dite_eq_right hj, dite_eq_left hi, hb,
          zero_zsmul, smul_zero, skyscraperPiece_eq_rec_zero]
    · have ha : (a : ℤ) = 0 := trivialIntGrading_eq_zero hi a.2
      by_cases hij : i + j = 0
      · simp only [dite_eq_left hij, dite_eq_right (show j ≠ 0 by lia), dite_eq_right hi, ha,
          zero_mul, zero_zsmul, skyscraperPiece_eq_rec_zero]
      · simp only [dite_eq_right hij, dite_eq_right hi, skyscraperPiece_eq_rec_zero]
  shift _ := 0
  shift_hsmul {i n} a x := by
    by_cases hi : i = 0 <;> simp [hi, skyscraperPiece_eq_rec_zero]

/-- Negative witness: `semiPeriodicDegZeroFunctor` fails to be faithful. -/
theorem not_faithful_semiPeriodicDegZeroFunctor : ¬ semiPeriodicDegZeroFunctor.{0}.Faithful := by
  intro hF
  let M := skyscraperSemiPeriodicModule
  let zeroHom : M ⟶ M :=
    { toFun := fun _ ↦ 0
      map_hsmul := fun {i n} a x ↦ by
        change (0 : M.piece (i + n)) = M.hsmul a (0 : M.piece n)
        have h := M.hsmul_add a (0 : M.piece n) 0
        rw [add_zero] at h
        exact (left_eq_add.mp h).symm
      map_shift := fun _ _ ↦ rfl }
  have hmap : semiPeriodicDegZeroFunctor.map zeroHom = semiPeriodicDegZeroFunctor.map (𝟙 M) := by
    ext x
    exact Subsingleton.elim (0 : PUnit) x
  have hdeg1 : (0 : ℤ →+ ℤ) = AddMonoidHom.id ℤ :=
    congrArg (fun f : M ⟶ M ↦ f.toFun 1) (hF.map_injective hmap)
  exact zero_ne_one (DFunLike.congr_fun hdeg1 1)

/-- Negative witness: `semiPeriodicDegZeroFunctor` is not an equivalence of categories. -/
theorem not_isEquivalence_semiPeriodicDegZeroFunctor :
    ¬ semiPeriodicDegZeroFunctor.{0}.IsEquivalence := fun hEq ↦
  not_faithful_semiPeriodicDegZeroFunctor hEq.faithful

end SemiPeriodicCounterexample

end Witnesses

end GradedModule

namespace CochainComplex

section Witness

open CategoryTheory.Limits ZeroObject

/-- `ℤ`-graded cochain complex in `ModuleCat.{0} ℤ` concentrated in weight `1`, degree `0`. -/
noncomputable def weightOneDegZero : Discrete ℤ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  Discrete.functor fun i ↦
    if i = 1 then
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)
    else (0 : CochainComplex (ModuleCat.{0} ℤ) ℤ)

/-- Explicit isomorphism identifying degree `2` of weight `1` in `(weightOneDegZero)^⇒`
with `ℤ`. -/
noncomputable def shearedWeightOneDegTwoIso :
    (((shearFunctor (ModuleCat.{0} ℤ)).obj weightOneDegZero).obj ⟨1⟩).X 2 ≅
      ModuleCat.of ℤ ℤ :=
  (shearFunctorObjX (ModuleCat.{0} ℤ) weightOneDegZero 1 2) ≪≫
    eqToIso (by rw [show (2 : ℤ) + (-2 * 1) = 0 by norm_num]; simp [weightOneDegZero])

/-- Positive witness 2: Shearing `weightOneDegZero` produces `ℤ` (nontrivial) in cohomological
degree `2` and zero (subsingleton) in cohomological degree `0`. -/
theorem shearedWeightOneWitness :
    Nonempty ((((shearFunctor (ModuleCat.{0} ℤ)).obj weightOneDegZero).obj ⟨1⟩).X 2 ≅
      ModuleCat.of ℤ ℤ) ∧
    Nontrivial ((((shearFunctor (ModuleCat.{0} ℤ)).obj weightOneDegZero).obj ⟨1⟩).X 2) ∧
    Limits.IsZero ((((shearFunctor (ModuleCat.{0} ℤ)).obj weightOneDegZero).obj ⟨1⟩).X 0) ∧
    Subsingleton ((((shearFunctor (ModuleCat.{0} ℤ)).obj weightOneDegZero).obj ⟨1⟩).X 0) := by
  have hIso := shearedWeightOneDegTwoIso
  have hZero : Limits.IsZero
      ((((shearFunctor (ModuleCat.{0} ℤ)).obj weightOneDegZero).obj ⟨1⟩).X 0) := by
    change Limits.IsZero ((weightOneDegZero.obj ⟨1⟩).X (0 + (-2 * 1)))
    rw [show (0 : ℤ) + (-2 * 1) = -2 by norm_num]
    simp only [weightOneDegZero, Discrete.functor_obj_eq_as, ↓reduceIte]
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ) (-2)
      (by norm_num)
  refine ⟨⟨hIso⟩, hIso.toLinearEquiv.toEquiv.nontrivial, hZero, ⟨fun x y ↦ ?_⟩⟩
  have h0 : 𝟙
      ((((shearFunctor (ModuleCat.{0} ℤ)).obj weightOneDegZero).obj ⟨1⟩).X 0) = 0 :=
    hZero.eq_of_src _ _
  exact (congrArg (fun f ↦ f.hom x) h0).trans (congrArg (fun f ↦ f.hom y) h0).symm

end Witness

end CochainComplex
