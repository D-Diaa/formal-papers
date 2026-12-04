module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Function
import Mathlib.FieldTheory.AxGrothendieck
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Ax–Grothendieck Theorem for Polynomial Endomorphisms

This module develops a self-contained API for polynomial endomorphisms `polyMapOfTuple f` of
affine `n`-space `(Fin n → R) → (Fin n → R)` associated with a tuple
`f : Fin n → MvPolynomial (Fin n) R`, and proves the Ax–Grothendieck theorem across finite rings,
locally finite algebraic extensions of finite fields, algebraic closures of finite fields, and
arbitrary algebraically closed fields (both in characteristic zero and in arbitrary characteristic,
on affine space and on Zariski-closed affine varieties `MvPolynomial.zeroLocus K I`), together with
non-vacuity and sharpness witnesses.

All results in this module are proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Polynomial endomorphism API**:
  - `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_def`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_apply`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_id`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_comp`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_const`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_baseChange`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_subring_mapsTo`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_subalgebra_mapsTo`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_leftInverse_injective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_bijective_of_left_right_inverse`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyTupleIterate`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.polyMapOfTuple_iterate`.
- **Finite and locally finite Ax–Grothendieck**:
  - `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_finite`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_finite_bijective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_finite_on`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_locallyFinite`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_locallyFinite_bijective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_locallyFinite_on`.
- **Algebraic closures of finite fields**:
  - `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_finiteField_algClosure`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_finiteField_algClosure_bijective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_zmod_algClosure`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_zmod_algClosure_bijective`.
- **Algebraically closed fields, varieties, iteration, and `ℂ`**:
  - `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_zeroLocus_algClosed`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_zeroLocus_algClosed_bijOn`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_algClosed`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_algClosed_bijective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieckAlgClosedEquiv`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_algClosed_charZero`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_algClosed_iterate`,
  `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_algClosed_rightInverse_of_leftInverse`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_complex`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.axGrothendieck_complex_zeroLocus`.
- **Non-vacuity and sharpness witnesses**:
  - `PaperLib.FieldTheory.AxTranscendenceNormal.triangularShearTuple`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.triangularShearInvTuple`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.triangularShear_bijective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.ratCubeTuple`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.ratCubeTuple_injective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.ratCubeTuple_not_surjective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.exists_injective_not_surjective_rat`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.squareTuple`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.squareTuple_surjective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.squareTuple_not_injective`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.exists_surjective_not_injective_algClosed_charZero`,
    `PaperLib.FieldTheory.AxTranscendenceNormal.exists_surjective_not_injective_complex`.

## References

- J. Ax, *The elementary theory of finite fields*, Ann. of Math. (2) 88 (1968), 239–271.
- A. Grothendieck, *Éléments de géométrie algébrique IV*, Publ. Math. IHÉS 28 (1966), §10.4.11.
-/

public section

namespace PaperLib.FieldTheory.AxTranscendenceNormal

/-! ### Part 1: Polynomial Endomorphisms `polyMapOfTuple` and Algebraic API -/

section PolynomialEndomorphismAPI

/-- The polynomial endomorphism `(Fin n → R) → (Fin n → R)` induced by an `n`-tuple of
`n`-variable polynomials `f : Fin n → MvPolynomial (Fin n) R`. -/
noncomputable def polyMapOfTuple {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) : (Fin n → R) → (Fin n → R) :=
  fun x i ↦ MvPolynomial.eval x (f i)

/-- Unapplied definitional expansion of `polyMapOfTuple`. -/
theorem polyMapOfTuple_def {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) :
    polyMapOfTuple f = fun x i ↦ MvPolynomial.eval x (f i) := by rfl

/-- Coordinatewise evaluation formula for `polyMapOfTuple`. -/
@[simp]
theorem polyMapOfTuple_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (x : Fin n → R) (i : Fin n) :
    polyMapOfTuple f x i = MvPolynomial.eval x (f i) := by rfl

/-- The tuple of coordinate indeterminates `MvPolynomial.X` induces the identity endomorphism. -/
@[simp]
theorem polyMapOfTuple_id {R : Type*} [CommSemiring R] (n : ℕ) :
    polyMapOfTuple (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) = id := by
  funext x i
  simp [polyMapOfTuple_apply, MvPolynomial.eval_X]

/-- Pointwise evaluation of the identity polynomial tuple `MvPolynomial.X`. -/
theorem polyMapOfTuple_id_apply {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) :
    polyMapOfTuple (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) x = x := by
  rw [polyMapOfTuple_id]
  rfl

/-- Substitution via `MvPolynomial.bind₁` corresponds to composition of polynomial endomorphisms. -/
theorem polyMapOfTuple_comp {R : Type*} [CommSemiring R] {n : ℕ}
    (g f : Fin n → MvPolynomial (Fin n) R) :
    polyMapOfTuple (fun i ↦ MvPolynomial.bind₁ f (g i)) =
      polyMapOfTuple g ∘ polyMapOfTuple f := by
  funext x i
  simp only [polyMapOfTuple_apply, Function.comp_apply]
  simpa [MvPolynomial.aeval_def, polyMapOfTuple_def] using MvPolynomial.aeval_bind₁ x f (g i)

/-- Pointwise form of `polyMapOfTuple_comp`. -/
theorem polyMapOfTuple_comp_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (g f : Fin n → MvPolynomial (Fin n) R) (x : Fin n → R) :
    polyMapOfTuple (fun i ↦ MvPolynomial.bind₁ f (g i)) x =
      polyMapOfTuple g (polyMapOfTuple f x) := by
  rw [polyMapOfTuple_comp]
  rfl

/-- A tuple of constant polynomials induces the constant map on affine `n`-space. -/
theorem polyMapOfTuple_const {R : Type*} [CommSemiring R] {n : ℕ} (c : Fin n → R) :
    polyMapOfTuple (fun i ↦ MvPolynomial.C (c i)) = Function.const (Fin n → R) c := by
  funext x i
  simp [polyMapOfTuple_apply, MvPolynomial.eval_C]

/-- Pointwise evaluation of a constant polynomial tuple. -/
theorem polyMapOfTuple_const_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (c x : Fin n → R) :
    polyMapOfTuple (fun i ↦ MvPolynomial.C (c i)) x = c := by
  rw [polyMapOfTuple_const]
  rfl

/-- Base change of polynomial endomorphisms commutes with any ring homomorphism `φ : R →+* S`. -/
theorem polyMapOfTuple_baseChange {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (f : Fin n → MvPolynomial (Fin n) R) (x : Fin n → R) :
    polyMapOfTuple (fun i ↦ MvPolynomial.map φ (f i)) (φ ∘ x) = φ ∘ polyMapOfTuple f x := by
  funext i
  simp only [polyMapOfTuple_apply, Function.comp_apply, MvPolynomial.eval_map]
  change MvPolynomial.eval₂ (φ.comp (RingHom.id R)) (fun j ↦ φ (x j)) (f i) =
    φ (MvPolynomial.eval₂ (RingHom.id R) x (f i))
  exact (MvPolynomial.hom_eval₂ (f i) (RingHom.id R) φ x).symm

/-- Function-composition form of `polyMapOfTuple_baseChange`. -/
theorem polyMapOfTuple_baseChange_comp {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (f : Fin n → MvPolynomial (Fin n) R) :
    polyMapOfTuple (fun i ↦ MvPolynomial.map φ (f i)) ∘ (φ ∘ ·) =
      (φ ∘ ·) ∘ polyMapOfTuple f := by
  funext x
  exact polyMapOfTuple_baseChange φ f x

private theorem eval_mem_subring {R : Type*} [CommRing R] {n : ℕ} (A : Subring R)
    {p : MvPolynomial (Fin n) R} (hp : ∀ s ∈ p.support, p.coeff s ∈ A)
    {x : Fin n → R} (hx : ∀ i, x i ∈ A) :
    MvPolynomial.eval x p ∈ A := by
  rw [MvPolynomial.eval_eq']
  refine A.sum_mem fun s hs ↦ A.mul_mem (hp s hs) ?_
  exact A.prod_mem fun i _ ↦ pow_mem (hx i) (s i)

/-- Subring stability: if all nonzero coefficients of every component `f i` lie in a subring `A`,
then `polyMapOfTuple f` maps `Aⁿ` into `Aⁿ`. -/
theorem polyMapOfTuple_subring_mapsTo {R : Type*} [CommRing R] {n : ℕ} (A : Subring R)
    (f : Fin n → MvPolynomial (Fin n) R)
    (hf : ∀ i s, s ∈ (f i).support → (f i).coeff s ∈ A) :
    Set.MapsTo (polyMapOfTuple f) {x : Fin n → R | ∀ i, x i ∈ A}
      {x : Fin n → R | ∀ i, x i ∈ A} := by
  intro x hx i
  exact eval_mem_subring A (hf i) hx

private theorem eval_mem_subalgebra {K R : Type*} [CommSemiring K] [CommSemiring R] [Algebra K R]
    {n : ℕ} (A : Subalgebra K R) {p : MvPolynomial (Fin n) R}
    (hp : ∀ s ∈ p.support, p.coeff s ∈ A) {x : Fin n → R} (hx : ∀ i, x i ∈ A) :
    MvPolynomial.eval x p ∈ A := by
  rw [MvPolynomial.eval_eq']
  refine A.sum_mem fun s hs ↦ A.mul_mem (hp s hs) ?_
  exact A.prod_mem fun i _ ↦ pow_mem (hx i) (s i)

/-- Subalgebra stability: if all nonzero coefficients of every component `f i` lie in a
`K`-subalgebra `A` of `R`, then `polyMapOfTuple f` maps `Aⁿ` into `Aⁿ`. -/
theorem polyMapOfTuple_subalgebra_mapsTo {K R : Type*} [CommSemiring K] [CommSemiring R]
    [Algebra K R] {n : ℕ} (A : Subalgebra K R) (f : Fin n → MvPolynomial (Fin n) R)
    (hf : ∀ i s, s ∈ (f i).support → (f i).coeff s ∈ A) :
    Set.MapsTo (polyMapOfTuple f) {x : Fin n → R | ∀ i, x i ∈ A}
      {x : Fin n → R | ∀ i, x i ∈ A} := by
  intro x hx i
  exact eval_mem_subalgebra A (hf i) hx

/-- A formal polynomial left inverse `g` (satisfying `bind₁ f (g i) = X i`) induces a left inverse
of `polyMapOfTuple f`. -/
theorem polyMapOfTuple_leftInverse {R : Type*} [CommSemiring R] {n : ℕ}
    (f g : Fin n → MvPolynomial (Fin n) R)
    (hfg : ∀ i, MvPolynomial.bind₁ f (g i) = MvPolynomial.X i) :
    Function.LeftInverse (polyMapOfTuple g) (polyMapOfTuple f) := by
  intro x
  have hcomp := polyMapOfTuple_comp_apply g f x
  have hfun : (fun i ↦ MvPolynomial.bind₁ f (g i)) = MvPolynomial.X := funext hfg
  rw [hfun, polyMapOfTuple_id_apply] at hcomp
  exact hcomp.symm

/-- A polynomial tuple admitting a formal polynomial left inverse induces an injective
endomorphism. -/
theorem polyMapOfTuple_leftInverse_injective {R : Type*} [CommSemiring R] {n : ℕ}
    (f g : Fin n → MvPolynomial (Fin n) R)
    (hfg : ∀ i, MvPolynomial.bind₁ f (g i) = MvPolynomial.X i) :
    Function.Injective (polyMapOfTuple f) :=
  (polyMapOfTuple_leftInverse f g hfg).injective

/-- A formal polynomial right inverse `g` (satisfying `bind₁ g (f i) = X i`) induces a right
inverse of `polyMapOfTuple f`. -/
theorem polyMapOfTuple_rightInverse {R : Type*} [CommSemiring R] {n : ℕ}
    (f g : Fin n → MvPolynomial (Fin n) R)
    (hgf : ∀ i, MvPolynomial.bind₁ g (f i) = MvPolynomial.X i) :
    Function.RightInverse (polyMapOfTuple g) (polyMapOfTuple f) :=
  polyMapOfTuple_leftInverse g f hgf

/-- A polynomial tuple admitting a formal polynomial right inverse induces a surjective
endomorphism. -/
theorem polyMapOfTuple_rightInverse_surjective {R : Type*} [CommSemiring R] {n : ℕ}
    (f g : Fin n → MvPolynomial (Fin n) R)
    (hgf : ∀ i, MvPolynomial.bind₁ g (f i) = MvPolynomial.X i) :
    Function.Surjective (polyMapOfTuple f) :=
  (polyMapOfTuple_rightInverse f g hgf).surjective

/-- A polynomial tuple admitting formal polynomial left and right inverses induces a bijective
endomorphism. -/
theorem polyMapOfTuple_bijective_of_left_right_inverse {R : Type*} [CommSemiring R] {n : ℕ}
    (f gL gR : Fin n → MvPolynomial (Fin n) R)
    (hL : ∀ i, MvPolynomial.bind₁ f (gL i) = MvPolynomial.X i)
    (hR : ∀ i, MvPolynomial.bind₁ gR (f i) = MvPolynomial.X i) :
    Function.Bijective (polyMapOfTuple f) :=
  ⟨polyMapOfTuple_leftInverse_injective f gL hL, polyMapOfTuple_rightInverse_surjective f gR hR⟩

/-- The `k`-fold formal polynomial iterate of a polynomial tuple `f`, defined recursively by
substitution via `MvPolynomial.bind₁`. -/
noncomputable def polyTupleIterate {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) : ℕ → (Fin n → MvPolynomial (Fin n) R)
  | 0 => MvPolynomial.X
  | k + 1 => fun i ↦ MvPolynomial.bind₁ f (polyTupleIterate f k i)

/-- The `0`-th formal polynomial iterate is the identity tuple `MvPolynomial.X`. -/
@[simp]
theorem polyTupleIterate_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) :
    polyTupleIterate f 0 = MvPolynomial.X := by rfl

/-- Successor recurrence for formal polynomial iteration. -/
@[simp]
theorem polyTupleIterate_succ {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (k : ℕ) :
    polyTupleIterate f (k + 1) = fun i ↦ MvPolynomial.bind₁ f (polyTupleIterate f k i) := by rfl

/-- The `1`-st formal polynomial iterate recovers `f`. -/
theorem polyTupleIterate_one {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) :
    polyTupleIterate f 1 = f := by
  funext i
  simp [polyTupleIterate_succ, polyTupleIterate_zero, MvPolynomial.bind₁_X_right]

/-- Formal polynomial iteration corresponds to functional iteration of `polyMapOfTuple f`. -/
theorem polyMapOfTuple_iterate {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (k : ℕ) :
    polyMapOfTuple (polyTupleIterate f k) = (polyMapOfTuple f)^[k] := by
  induction k with
  | zero =>
    simp [polyTupleIterate_zero, polyMapOfTuple_id]
  | succ k ih =>
    rw [polyTupleIterate_succ, polyMapOfTuple_comp, ih, Function.iterate_succ]

/-- Pointwise evaluation of the `k`-th formal polynomial iterate. -/
theorem polyMapOfTuple_iterate_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (k : ℕ) (x : Fin n → R) :
    polyMapOfTuple (polyTupleIterate f k) x = (polyMapOfTuple f)^[k] x := by
  rw [polyMapOfTuple_iterate]

end PolynomialEndomorphismAPI

/-! ### Part 2: Finite-Ring and Locally-Finite Ax–Grothendieck Theorems -/

section FiniteAndLocallyFinite

/-- Finite-ring Ax–Grothendieck on an invariant subset `S`: over any finite commutative ring `R`,
an injective polynomial self-map of `S ⊆ Fin n → R` is surjective onto `S` by pigeonhole. -/
theorem axGrothendieck_finite_on {R : Type*} [CommRing R] [Finite R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (S : Set (Fin n → R))
    (hmaps : Set.MapsTo (polyMapOfTuple f) S S)
    (hinj : Set.InjOn (polyMapOfTuple f) S) :
    Set.SurjOn (polyMapOfTuple f) S S := by
  have hfinS : Finite S := inferInstance
  let res : S → S := hmaps.restrict (polyMapOfTuple f) S S
  have hres_inj : Function.Injective res := by
    intro x y hxy
    exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
  have hres_surj : Function.Surjective res := Finite.surjective_of_injective hres_inj
  intro y hy
  obtain ⟨⟨x, hx⟩, hfx⟩ := hres_surj ⟨y, hy⟩
  exact ⟨x, hx, congrArg Subtype.val hfx⟩

/-- Finite-ring Ax–Grothendieck bijection on an invariant subset `S`. -/
theorem axGrothendieck_finite_bijOn {R : Type*} [CommRing R] [Finite R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (S : Set (Fin n → R))
    (hmaps : Set.MapsTo (polyMapOfTuple f) S S)
    (hinj : Set.InjOn (polyMapOfTuple f) S) :
    Set.BijOn (polyMapOfTuple f) S S :=
  ⟨hmaps, hinj, axGrothendieck_finite_on f S hmaps hinj⟩

/-- Finite-ring Ax–Grothendieck theorem: over a finite commutative ring `R`, every injective
polynomial endomorphism of `Fin n → R` is surjective. -/
theorem axGrothendieck_finite {R : Type*} [CommRing R] [Finite R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Surjective (polyMapOfTuple f) :=
  Finite.surjective_of_injective hinj

/-- Finite-ring Ax–Grothendieck bijection: over a finite commutative ring `R`, every injective
polynomial endomorphism of `Fin n → R` is bijective. -/
theorem axGrothendieck_finite_bijective {R : Type*} [CommRing R] [Finite R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Bijective (polyMapOfTuple f) :=
  ⟨hinj, axGrothendieck_finite f hinj⟩

/-- Locally finite Ax–Grothendieck theorem on an invariant subset `S`: if `R` is an algebraic
commutative `K`-algebra over a finite field `K`, then any injective polynomial self-map of
`S ⊆ Fin n → R` is surjective onto `S`.

The proof descends to the finite `K`-subalgebra generated by all coefficients of `f` and all
coordinates of a given target point `y ∈ S`, and applies finite pigeonhole there. -/
theorem axGrothendieck_locallyFinite_on {K R : Type*} [Field K] [Finite K] [CommRing R]
    [Algebra K R] [alg : Algebra.IsAlgebraic K R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (S : Set (Fin n → R))
    (hmaps : Set.MapsTo (polyMapOfTuple f) S S)
    (hinj : Set.InjOn (polyMapOfTuple f) S) :
    Set.SurjOn (polyMapOfTuple f) S S := by
  classical
  have hInt : ∀ r : R, IsIntegral K r := fun r ↦
    isAlgebraic_iff_isIntegral.mp (alg.isAlgebraic r)
  intro y hy
  let coeffSet : Finset R :=
    (Finset.univ.biUnion fun i : Fin n ↦ (f i).support.image fun s ↦ (f i).coeff s) ∪
      Finset.univ.image y
  let A : Subalgebra K R := Algebra.adjoin K (coeffSet : Set R)
  have hmem_coeff : ∀ (i : Fin n) (s : Fin n →₀ ℕ),
      s ∈ (f i).support → (f i).coeff s ∈ A := fun i s hs ↦
    Algebra.subset_adjoin <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hs⟩
  have hy_mem : ∀ i : Fin n, y i ∈ A := fun i ↦
    Algebra.subset_adjoin <| Finset.mem_coe.mpr <| Finset.mem_union_right _ <|
      Finset.mem_image_of_mem y (Finset.mem_univ i)
  have _ : IsNoetherian K A := isNoetherian_adjoin_finset coeffSet fun r _ ↦ hInt r
  have hFinA : Finite A := Module.finite_of_finite K
  have hmapsA := polyMapOfTuple_subalgebra_mapsTo A f hmem_coeff
  let SA : Set (Fin n → A) := (fun x : Fin n → A ↦ fun i ↦ (x i : R)) ⁻¹' S
  let res : SA → SA := fun x ↦
    ⟨fun i ↦ ⟨polyMapOfTuple f (fun j ↦ (x.1 j : R)) i,
        hmapsA (fun j ↦ (x.1 j).2) i⟩,
      hmaps x.2⟩
  have hres_inj : Function.Injective res := by
    intro x₁ x₂ hEq
    have hR : polyMapOfTuple f (fun j ↦ (x₁.1 j : R)) =
        polyMapOfTuple f (fun j ↦ (x₂.1 j : R)) :=
      funext fun i ↦ congrArg Subtype.val (congrFun (congrArg Subtype.val hEq) i)
    have hxR := hinj x₁.2 x₂.2 hR
    apply Subtype.ext
    funext i
    exact Subtype.ext (congrFun hxR i)
  have hres_surj : Function.Surjective res := Finite.surjective_of_injective hres_inj
  obtain ⟨⟨xA, hxA⟩, hfxA⟩ := hres_surj ⟨fun i ↦ ⟨y i, hy_mem i⟩, hy⟩
  refine ⟨fun i ↦ (xA i : R), hxA, ?_⟩
  funext i
  exact congrArg Subtype.val (congrFun (congrArg Subtype.val hfxA) i)

/-- Locally finite Ax–Grothendieck bijection on an invariant subset `S`. -/
theorem axGrothendieck_locallyFinite_bijOn {K R : Type*} [Field K] [Finite K] [CommRing R]
    [Algebra K R] [Algebra.IsAlgebraic K R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) (S : Set (Fin n → R))
    (hmaps : Set.MapsTo (polyMapOfTuple f) S S)
    (hinj : Set.InjOn (polyMapOfTuple f) S) :
    Set.BijOn (polyMapOfTuple f) S S :=
  ⟨hmaps, hinj, axGrothendieck_locallyFinite_on (K := K) f S hmaps hinj⟩

/-- Locally finite Ax–Grothendieck theorem on affine `n`-space: over an algebraic commutative
algebra `R` over a finite field `K`, every injective polynomial endomorphism of `Fin n → R` is
surjective. -/
theorem axGrothendieck_locallyFinite {K R : Type*} [Field K] [Finite K] [CommRing R]
    [Algebra K R] [Algebra.IsAlgebraic K R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Surjective (polyMapOfTuple f) := by
  intro y
  have hsurj := axGrothendieck_locallyFinite_on (K := K) f Set.univ
    (Set.mapsTo_univ _ _) hinj.injOn (Set.mem_univ y)
  rcases hsurj with ⟨x, -, hfx⟩
  exact ⟨x, hfx⟩

/-- Locally finite Ax–Grothendieck bijection on affine `n`-space. -/
theorem axGrothendieck_locallyFinite_bijective {K R : Type*} [Field K] [Finite K] [CommRing R]
    [Algebra K R] [Algebra.IsAlgebraic K R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Bijective (polyMapOfTuple f) :=
  ⟨hinj, axGrothendieck_locallyFinite (K := K) f hinj⟩

end FiniteAndLocallyFinite

/-! ### Part 3: Algebraic Closures of Finite Fields -/

section FiniteFieldAlgClosure

/-- Ax–Grothendieck on any invariant subset of `Fin n → AlgebraicClosure K` for a finite field
`K`. -/
theorem axGrothendieck_finiteField_algClosure_on {K : Type*} [Field K] [Finite K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (AlgebraicClosure K))
    (S : Set (Fin n → AlgebraicClosure K))
    (hmaps : Set.MapsTo (polyMapOfTuple f) S S)
    (hinj : Set.InjOn (polyMapOfTuple f) S) :
    Set.SurjOn (polyMapOfTuple f) S S :=
  axGrothendieck_locallyFinite_on (K := K) f S hmaps hinj

/-- Ax–Grothendieck theorem over the algebraic closure of any finite field `K`: every injective
polynomial endomorphism of `Fin n → AlgebraicClosure K` is surjective. -/
theorem axGrothendieck_finiteField_algClosure {K : Type*} [Field K] [Finite K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (AlgebraicClosure K))
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Surjective (polyMapOfTuple f) :=
  axGrothendieck_locallyFinite (K := K) f hinj

/-- Bijection form of `axGrothendieck_finiteField_algClosure`. -/
theorem axGrothendieck_finiteField_algClosure_bijective {K : Type*} [Field K] [Finite K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (AlgebraicClosure K))
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Bijective (polyMapOfTuple f) :=
  ⟨hinj, axGrothendieck_finiteField_algClosure f hinj⟩

/-- Ax–Grothendieck on any invariant subset of `Fin n → AlgebraicClosure (ZMod p)` for a prime
`p`. -/
theorem axGrothendieck_zmod_algClosure_on (p : ℕ) [Fact p.Prime] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (AlgebraicClosure (ZMod p)))
    (S : Set (Fin n → AlgebraicClosure (ZMod p)))
    (hmaps : Set.MapsTo (polyMapOfTuple f) S S)
    (hinj : Set.InjOn (polyMapOfTuple f) S) :
    Set.SurjOn (polyMapOfTuple f) S S :=
  axGrothendieck_finiteField_algClosure_on (K := ZMod p) f S hmaps hinj

/-- Ax–Grothendieck theorem over `AlgebraicClosure (ZMod p)` for any prime `p`: every injective
polynomial endomorphism of `Fin n → AlgebraicClosure (ZMod p)` is surjective. -/
theorem axGrothendieck_zmod_algClosure (p : ℕ) [Fact p.Prime] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (AlgebraicClosure (ZMod p)))
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Surjective (polyMapOfTuple f) :=
  axGrothendieck_finiteField_algClosure (K := ZMod p) f hinj

/-- Bijection form of `axGrothendieck_zmod_algClosure`. -/
theorem axGrothendieck_zmod_algClosure_bijective (p : ℕ) [Fact p.Prime] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (AlgebraicClosure (ZMod p)))
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Bijective (polyMapOfTuple f) :=
  ⟨hinj, axGrothendieck_zmod_algClosure p f hinj⟩

end FiniteFieldAlgClosure

/-! ### Part 4: Algebraically Closed Fields, Zariski-Closed Varieties, Iteration, and `ℂ` -/

section AlgClosedFields

/-- **Ax–Grothendieck theorem for Zariski-closed affine varieties**: over any algebraically closed
field `K` (of arbitrary characteristic), an injective polynomial self-map of
`MvPolynomial.zeroLocus K I` is surjective onto `MvPolynomial.zeroLocus K I`. -/
theorem axGrothendieck_zeroLocus_algClosed {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (f : Fin n → MvPolynomial (Fin n) K)
    (hmaps : Set.MapsTo (polyMapOfTuple f)
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I))
    (hinj : Set.InjOn (polyMapOfTuple f) (MvPolynomial.zeroLocus K I)) :
    Set.SurjOn (polyMapOfTuple f)
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I) := by
  rw [polyMapOfTuple_def] at hmaps hinj ⊢
  exact ax_grothendieck_zeroLocus I f hmaps hinj

/-- Bijection form of the Ax–Grothendieck theorem on a Zariski-closed affine variety
`MvPolynomial.zeroLocus K I`. -/
theorem axGrothendieck_zeroLocus_algClosed_bijOn {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (f : Fin n → MvPolynomial (Fin n) K)
    (hmaps : Set.MapsTo (polyMapOfTuple f)
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I))
    (hinj : Set.InjOn (polyMapOfTuple f) (MvPolynomial.zeroLocus K I)) :
    Set.BijOn (polyMapOfTuple f)
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I) :=
  ⟨hmaps, hinj, axGrothendieck_zeroLocus_algClosed I f hmaps hinj⟩

/-- **Ax–Grothendieck theorem for affine space**: over any algebraically closed field `K` (of
arbitrary characteristic), every injective polynomial endomorphism of `Fin n → K` is
surjective. -/
theorem axGrothendieck_algClosed {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Surjective (polyMapOfTuple f) := by
  rw [polyMapOfTuple_def] at hinj ⊢
  exact ax_grothendieck_univ f hinj

/-- Bijection form of the Ax–Grothendieck theorem over any algebraically closed field `K`. -/
theorem axGrothendieck_algClosed_bijective {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Bijective (polyMapOfTuple f) :=
  ⟨hinj, axGrothendieck_algClosed f hinj⟩

/-- Packages an injective polynomial endomorphism over an algebraically closed field `K` as an
equivalence `(Fin n → K) ≃ (Fin n → K)`. -/
noncomputable def axGrothendieckAlgClosedEquiv {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    (Fin n → K) ≃ (Fin n → K) :=
  Equiv.ofBijective (polyMapOfTuple f) (axGrothendieck_algClosed_bijective f hinj)

/-- Forward evaluation of `axGrothendieckAlgClosedEquiv` agrees with `polyMapOfTuple f`. -/
@[simp]
theorem axGrothendieckAlgClosedEquiv_apply {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (polyMapOfTuple f)) (x : Fin n → K) :
    axGrothendieckAlgClosedEquiv f hinj x = polyMapOfTuple f x :=
  Equiv.ofBijective_apply (polyMapOfTuple f) (axGrothendieck_algClosed_bijective f hinj) x

/-- Right-inverse identity for the inverse of `axGrothendieckAlgClosedEquiv`. -/
@[simp]
theorem polyMapOfTuple_axGrothendieckAlgClosedEquiv_symm {K : Type*} [Field K]
    [IsAlgClosed K] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (polyMapOfTuple f)) (y : Fin n → K) :
    polyMapOfTuple f ((axGrothendieckAlgClosedEquiv f hinj).symm y) = y := by
  rw [← axGrothendieckAlgClosedEquiv_apply f hinj]
  exact (axGrothendieckAlgClosedEquiv f hinj).apply_symm_apply y

/-- Characteristic-zero Ax–Grothendieck theorem: over any algebraically closed field `K` of
characteristic zero, every injective polynomial endomorphism of `Fin n → K` is surjective, proved
directly via the Lefschetz transfer principle for `ACF₀` from prime characteristics. -/
theorem axGrothendieck_algClosed_charZero {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Surjective (polyMapOfTuple f) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  have _ : CharP K 0 := CharP.ofCharZero K
  have hACF := FirstOrder.ACF_models_genericPolyMapSurjOnOfInjOn_of_prime_or_zero
    (ι := Fin n) (α := Empty) (p := 0) (Or.inr rfl) ⊤ (fun i ↦ (f i).support)
  rw [← (FirstOrder.Field.ACF_isComplete (Or.inr rfl)).realize_sentence_iff _ K,
    FirstOrder.realize_genericPolyMapSurjOnOfInjOn] at hACF
  have hsurj := hACF Empty.elim ⟨f, fun _ _ h ↦ h⟩
  rw [polyMapOfTuple_def] at hinj ⊢
  intro y
  have hy : y ∈ {x : Fin n → K | (⊤ : FirstOrder.Language.ring.Formula (Empty ⊕ Fin n)).Realize
      (Sum.elim Empty.elim x)} := by
    simp
  obtain ⟨x, -, hx⟩ := hsurj (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ hinj h) hy
  exact ⟨x, hx⟩

/-- Bijection form of the characteristic-zero Ax–Grothendieck theorem. -/
theorem axGrothendieck_algClosed_charZero_bijective {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Bijective (polyMapOfTuple f) :=
  ⟨hinj, axGrothendieck_algClosed_charZero f hinj⟩

/-- Iteration corollary of Ax–Grothendieck: if `polyMapOfTuple f` is injective over an
algebraically closed field `K`, then every iterate `(polyMapOfTuple f)^[k]` is bijective. -/
theorem axGrothendieck_algClosed_iterate {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (polyMapOfTuple f)) (k : ℕ) :
    Function.Bijective ((polyMapOfTuple f)^[k]) :=
  (axGrothendieck_algClosed_bijective f hinj).iterate k

/-- Formal-iterate form of `axGrothendieck_algClosed_iterate`. -/
theorem axGrothendieck_algClosed_polyTupleIterate {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (polyMapOfTuple f)) (k : ℕ) :
    Function.Bijective (polyMapOfTuple (polyTupleIterate f k)) := by
  rw [polyMapOfTuple_iterate]
  exact axGrothendieck_algClosed_iterate f hinj k

/-- Converse iteration criterion: if some positive iterate `(polyMapOfTuple f)^[k]` (`k ≠ 0`) is
injective over an algebraically closed field `K`, then `polyMapOfTuple f` itself is bijective. -/
theorem axGrothendieck_algClosed_of_iterate_injective {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (f : Fin n → MvPolynomial (Fin n) K) {k : ℕ} (hk : k ≠ 0)
    (hinj : Function.Injective ((polyMapOfTuple f)^[k])) :
    Function.Bijective (polyMapOfTuple f) := by
  cases k with
  | zero => exact (hk rfl).elim
  | succ m =>
    have hf_inj : Function.Injective (polyMapOfTuple f) := by
      rw [Function.iterate_succ] at hinj
      exact Function.Injective.of_comp hinj
    exact axGrothendieck_algClosed_bijective f hf_inj

/-- Left-invertibility implies two-sided invertibility over an algebraically closed field `K`: if
`g` is a formal polynomial left inverse of `f`, then `polyMapOfTuple f` is bijective and
`polyMapOfTuple g` is also its right inverse. -/
theorem axGrothendieck_algClosed_rightInverse_of_leftInverse {K : Type*} [Field K]
    [IsAlgClosed K] {n : ℕ} (f g : Fin n → MvPolynomial (Fin n) K)
    (hfg : ∀ i, MvPolynomial.bind₁ f (g i) = MvPolynomial.X i) :
    Function.Bijective (polyMapOfTuple f) ∧
      Function.RightInverse (polyMapOfTuple g) (polyMapOfTuple f) := by
  have hL : Function.LeftInverse (polyMapOfTuple g) (polyMapOfTuple f) :=
    polyMapOfTuple_leftInverse f g hfg
  have hbij : Function.Bijective (polyMapOfTuple f) :=
    axGrothendieck_algClosed_bijective f hL.injective
  refine ⟨hbij, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hbij.2 y
  rw [hL x]

/-- Complex Ax–Grothendieck theorem: every injective polynomial endomorphism of `Fin n → ℂ` is
surjective. -/
theorem axGrothendieck_complex {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Surjective (polyMapOfTuple f) :=
  axGrothendieck_algClosed_charZero f hinj

/-- Bijection form of the complex Ax–Grothendieck theorem. -/
theorem axGrothendieck_complex_bijective {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ)
    (hinj : Function.Injective (polyMapOfTuple f)) :
    Function.Bijective (polyMapOfTuple f) :=
  ⟨hinj, axGrothendieck_complex f hinj⟩

/-- Complex Ax–Grothendieck theorem on a Zariski-closed affine variety
`MvPolynomial.zeroLocus ℂ I`. -/
theorem axGrothendieck_complex_zeroLocus {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (f : Fin n → MvPolynomial (Fin n) ℂ)
    (hmaps : Set.MapsTo (polyMapOfTuple f)
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I))
    (hinj : Set.InjOn (polyMapOfTuple f) (MvPolynomial.zeroLocus ℂ I)) :
    Set.SurjOn (polyMapOfTuple f)
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I) :=
  axGrothendieck_zeroLocus_algClosed I f hmaps hinj

/-- Bijection form of `axGrothendieck_complex_zeroLocus`. -/
theorem axGrothendieck_complex_zeroLocus_bijOn {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (f : Fin n → MvPolynomial (Fin n) ℂ)
    (hmaps : Set.MapsTo (polyMapOfTuple f)
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I))
    (hinj : Set.InjOn (polyMapOfTuple f) (MvPolynomial.zeroLocus ℂ I)) :
    Set.BijOn (polyMapOfTuple f)
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I) :=
  axGrothendieck_zeroLocus_algClosed_bijOn I f hmaps hinj

end AlgClosedFields

/-! ### Part 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The quadratic triangular shear `(x, y) ↦ (x, y + x^2)` in dimension `2` over a commutative
ring `R`. -/
noncomputable def triangularShearTuple (R : Type*) [CommRing R] :
    Fin 2 → MvPolynomial (Fin 2) R :=
  ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2]

/-- The inverse quadratic triangular shear `(u, v) ↦ (u, v - u^2)` in dimension `2` over a
commutative ring `R`. -/
noncomputable def triangularShearInvTuple (R : Type*) [CommRing R] :
    Fin 2 → MvPolynomial (Fin 2) R :=
  ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2]

/-- First coordinate of `triangularShearTuple R`. -/
@[simp]
theorem triangularShearTuple_zero (R : Type*) [CommRing R] :
    triangularShearTuple R 0 = MvPolynomial.X 0 := by rfl

/-- Second coordinate of `triangularShearTuple R`. -/
@[simp]
theorem triangularShearTuple_one (R : Type*) [CommRing R] :
    triangularShearTuple R 1 = MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 := by rfl

/-- First coordinate of `triangularShearInvTuple R`. -/
@[simp]
theorem triangularShearInvTuple_zero (R : Type*) [CommRing R] :
    triangularShearInvTuple R 0 = MvPolynomial.X 0 := by rfl

/-- Second coordinate of `triangularShearInvTuple R`. -/
@[simp]
theorem triangularShearInvTuple_one (R : Type*) [CommRing R] :
    triangularShearInvTuple R 1 = MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 := by rfl

/-- Coordinatewise evaluation of `triangularShearTuple R` on the first coordinate. -/
theorem polyMapOfTuple_triangularShearTuple_zero {R : Type*} [CommRing R] (x : Fin 2 → R) :
    polyMapOfTuple (triangularShearTuple R) x 0 = x 0 := by
  simp [polyMapOfTuple_apply, triangularShearTuple_zero, MvPolynomial.eval_X]

/-- Coordinatewise evaluation of `triangularShearTuple R` on the second coordinate. -/
theorem polyMapOfTuple_triangularShearTuple_one {R : Type*} [CommRing R] (x : Fin 2 → R) :
    polyMapOfTuple (triangularShearTuple R) x 1 = x 1 + x 0 ^ 2 := by
  simp [polyMapOfTuple_apply, triangularShearTuple_one, MvPolynomial.eval_X]

/-- Coordinatewise evaluation of `triangularShearInvTuple R` on the first coordinate. -/
theorem polyMapOfTuple_triangularShearInvTuple_zero {R : Type*} [CommRing R] (x : Fin 2 → R) :
    polyMapOfTuple (triangularShearInvTuple R) x 0 = x 0 := by
  simp [polyMapOfTuple_apply, triangularShearInvTuple_zero, MvPolynomial.eval_X]

/-- Coordinatewise evaluation of `triangularShearInvTuple R` on the second coordinate. -/
theorem polyMapOfTuple_triangularShearInvTuple_one {R : Type*} [CommRing R] (x : Fin 2 → R) :
    polyMapOfTuple (triangularShearInvTuple R) x 1 = x 1 - x 0 ^ 2 := by
  simp [polyMapOfTuple_apply, triangularShearInvTuple_one, MvPolynomial.eval_X]

/-- Formal polynomial left-inverse identity for the triangular shear over any commutative ring. -/
theorem triangularShear_bind₁_left (R : Type*) [CommRing R] (i : Fin 2) :
    MvPolynomial.bind₁ (triangularShearTuple R) (triangularShearInvTuple R i) =
      MvPolynomial.X i := by
  fin_cases i
  · simp [triangularShearInvTuple_zero, triangularShearTuple_zero]
  · simp [triangularShearInvTuple_one, triangularShearTuple_zero, triangularShearTuple_one]

/-- Formal polynomial right-inverse identity for the triangular shear over any commutative ring. -/
theorem triangularShear_bind₁_right (R : Type*) [CommRing R] (i : Fin 2) :
    MvPolynomial.bind₁ (triangularShearInvTuple R) (triangularShearTuple R i) =
      MvPolynomial.X i := by
  fin_cases i
  · simp [triangularShearTuple_zero, triangularShearInvTuple_zero]
  · simp [triangularShearTuple_one, triangularShearInvTuple_zero, triangularShearInvTuple_one]

/-- The inverse triangular shear is a left inverse of the triangular shear. -/
theorem triangularShear_leftInverse (R : Type*) [CommRing R] :
    Function.LeftInverse (polyMapOfTuple (triangularShearInvTuple R))
      (polyMapOfTuple (triangularShearTuple R)) :=
  polyMapOfTuple_leftInverse (triangularShearTuple R) (triangularShearInvTuple R)
    (triangularShear_bind₁_left R)

/-- The inverse triangular shear is a right inverse of the triangular shear. -/
theorem triangularShear_rightInverse (R : Type*) [CommRing R] :
    Function.RightInverse (polyMapOfTuple (triangularShearInvTuple R))
      (polyMapOfTuple (triangularShearTuple R)) :=
  polyMapOfTuple_rightInverse (triangularShearTuple R) (triangularShearInvTuple R)
    (triangularShear_bind₁_right R)

/-- Non-vacuity witness: the nonlinear triangular shear `(x, y) ↦ (x, y + x^2)` is bijective over
every commutative ring `R`, with explicit polynomial inverse `(u, v) ↦ (u, v - u^2)`. -/
theorem triangularShear_bijective (R : Type*) [CommRing R] :
    Function.Bijective (polyMapOfTuple (triangularShearTuple R)) :=
  polyMapOfTuple_bijective_of_left_right_inverse (triangularShearTuple R)
    (triangularShearInvTuple R) (triangularShearInvTuple R)
    (triangularShear_bind₁_left R) (triangularShear_bind₁_right R)

/-- Over any nontrivial commutative ring `R`, the triangular shear is a nontrivial polynomial
automorphism (distinct from the identity). -/
theorem triangularShear_ne_id (R : Type*) [CommRing R] [Nontrivial R] :
    polyMapOfTuple (triangularShearTuple R) ≠ id := by
  intro hEq
  have h1 := congrFun (congrFun hEq ![1, 0]) 1
  simp only [polyMapOfTuple_triangularShearTuple_one, id_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, zero_add] at h1
  exact one_ne_zero h1

/-- The univariate cubing polynomial tuple `x ↦ x^3` over `ℚ`. -/
noncomputable def ratCubeTuple : Fin 1 → MvPolynomial (Fin 1) ℚ :=
  ![MvPolynomial.X 0 ^ 3]

/-- Unique coordinate of `ratCubeTuple`. -/
@[simp]
theorem ratCubeTuple_zero : ratCubeTuple 0 = MvPolynomial.X 0 ^ 3 := by rfl

/-- Evaluation formula for `ratCubeTuple`. -/
theorem polyMapOfTuple_ratCubeTuple_apply (x : Fin 1 → ℚ) :
    polyMapOfTuple ratCubeTuple x 0 = x 0 ^ 3 := by
  simp [polyMapOfTuple_apply, ratCubeTuple_zero, MvPolynomial.eval_X]

private theorem rat_cube_ne_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hq' : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden0).mp (Rat.num_div_den q)
    rw [hq', mul_pow, hq]
  have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hmul
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hint
  rcases Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 3, hnat⟩ with ⟨k, hk⟩
  have h2b_eq : q.den ^ 3 = 2 * (2 * k ^ 3) := by
    have h8 : 2 * (4 * k ^ 3) = 2 * q.den ^ 3 := by
      calc 2 * (4 * k ^ 3) = (2 * k) ^ 3 := by ring
        _ = q.num.natAbs ^ 3 := by rw [← hk]
        _ = 2 * q.den ^ 3 := hnat
    have h4 : 4 * k ^ 3 = q.den ^ 3 := Nat.eq_of_mul_eq_mul_left (by norm_num) h8
    calc q.den ^ 3 = 4 * k ^ 3 := h4.symm
      _ = 2 * (2 * k ^ 3) := by ring
  have hdvd_den : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * k ^ 3, h2b_eq⟩
  have hdvd_num : 2 ∣ q.num.natAbs := ⟨k, hk⟩
  have hdvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdvd_num hdvd_den
  rw [q.reduced] at hdvd_gcd
  exact absurd (Nat.le_of_dvd (by norm_num) hdvd_gcd) (by norm_num)

private theorem rat_cube_injective : Function.Injective (fun q : ℚ ↦ q ^ 3) := by
  intro a b hab
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hfact : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by
    calc (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 := by ring
      _ = 0 := sub_eq_zero.mpr hab
  have hquad : a ^ 2 + a * b + b ^ 2 = 0 := (mul_eq_zero.mp hfact).resolve_left hsub
  have hsq : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by
    calc (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 + a * b + b ^ 2) := by ring
      _ = 0 := by rw [hquad, mul_zero]
  have hb0 : b = 0 := by
    by_contra hb
    have hpos1 : 0 ≤ (2 * a + b) ^ 2 := sq_nonneg _
    have hpos2 : 0 < 3 * b ^ 2 := by positivity
    linarith
  have ha0 : a = 0 := by
    rw [hb0] at hquad
    simpa using hquad
  exact hne (ha0.trans hb0.symm)

/-- The cubing map `x ↦ x^3` over `ℚ` is injective. -/
theorem ratCubeTuple_injective : Function.Injective (polyMapOfTuple ratCubeTuple) := by
  intro x y hxy
  funext i
  fin_cases i
  have h0 := congrFun hxy 0
  simp only [polyMapOfTuple_ratCubeTuple_apply] at h0
  exact rat_cube_injective h0

/-- The cubing map `x ↦ x^3` over `ℚ` is not surjective (`2` has no rational cube root). -/
theorem ratCubeTuple_not_surjective : ¬ Function.Surjective (polyMapOfTuple ratCubeTuple) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj ![2]
  have h0 := congrFun hx 0
  simp only [polyMapOfTuple_ratCubeTuple_apply, Matrix.cons_val_zero] at h0
  exact rat_cube_ne_two (x 0) h0

/-- Sharpness witness (necessity of algebraic closure): over `ℚ`, there exists an injective
polynomial endomorphism of `Fin 1 → ℚ` that fails to be surjective. -/
theorem exists_injective_not_surjective_rat :
    ∃ f : Fin 1 → MvPolynomial (Fin 1) ℚ,
      Function.Injective (polyMapOfTuple f) ∧ ¬ Function.Surjective (polyMapOfTuple f) :=
  ⟨ratCubeTuple, ratCubeTuple_injective, ratCubeTuple_not_surjective⟩

/-- The univariate squaring polynomial tuple `x ↦ x^2` over a commutative semiring `K`. -/
noncomputable def squareTuple (K : Type*) [CommSemiring K] :
    Fin 1 → MvPolynomial (Fin 1) K :=
  ![MvPolynomial.X 0 ^ 2]

/-- Unique coordinate of `squareTuple K`. -/
@[simp]
theorem squareTuple_zero (K : Type*) [CommSemiring K] :
    squareTuple K 0 = MvPolynomial.X 0 ^ 2 := by rfl

/-- Evaluation formula for `squareTuple K`. -/
theorem polyMapOfTuple_squareTuple_apply {K : Type*} [CommSemiring K] (x : Fin 1 → K) :
    polyMapOfTuple (squareTuple K) x 0 = x 0 ^ 2 := by
  simp [polyMapOfTuple_apply, squareTuple_zero, MvPolynomial.eval_X]

/-- Over any algebraically closed field `K`, the squaring map `x ↦ x^2` is surjective. -/
theorem squareTuple_surjective {K : Type*} [Field K] [IsAlgClosed K] :
    Function.Surjective (polyMapOfTuple (squareTuple K)) := by
  intro y
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y 0) (by norm_num : 0 < 2)
  refine ⟨![r], ?_⟩
  funext i
  fin_cases i
  simp [hr]

/-- Over any field `K` of characteristic zero, the squaring map `x ↦ x^2` is not injective
(`1 ≠ -1` both map to `1`). -/
theorem squareTuple_not_injective {K : Type*} [Field K] [CharZero K] :
    ¬ Function.Injective (polyMapOfTuple (squareTuple K)) := by
  intro hinj
  have hmap : polyMapOfTuple (squareTuple K) ![1] = polyMapOfTuple (squareTuple K) ![-1] := by
    funext i
    fin_cases i
    simp
  have hEq := congrFun (hinj hmap) 0
  simp only [Matrix.cons_val_zero] at hEq
  have h2 : (2 : K) = 0 := by
    calc (2 : K) = (1 : K) + 1 := by norm_num
      _ = 1 + (-1) := by nth_rw 2 [hEq]
      _ = 0 := by ring
  exact two_ne_zero h2

/-- Sharpness witness (failure of the converse): over every algebraically closed field `K` of
characteristic zero, there exists a surjective polynomial endomorphism that is not injective. -/
theorem exists_surjective_not_injective_algClosed_charZero {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] :
    ∃ f : Fin 1 → MvPolynomial (Fin 1) K,
      Function.Surjective (polyMapOfTuple f) ∧ ¬ Function.Injective (polyMapOfTuple f) :=
  ⟨squareTuple K, squareTuple_surjective, squareTuple_not_injective⟩

/-- Complex specialization of the failure of the converse to Ax–Grothendieck. -/
theorem exists_surjective_not_injective_complex :
    ∃ f : Fin 1 → MvPolynomial (Fin 1) ℂ,
      Function.Surjective (polyMapOfTuple f) ∧ ¬ Function.Injective (polyMapOfTuple f) :=
  exists_surjective_not_injective_algClosed_charZero

end Witnesses

end PaperLib.FieldTheory.AxTranscendenceNormal
