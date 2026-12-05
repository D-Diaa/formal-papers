/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.RingQuot
public import TauCeti.LinearAlgebra.FreeAlgebra
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorAlgebra.Basis
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Three-Generator Sklyanin Algebras, Cyclic Symmetries, Superpotential, and Point-Module Locus

Defines the three-generator Sklyanin algebra `Sklyanin.ThreeGenAlgebra R a b c` over an arbitrary
commutative ring `R`, presented as the quotient of `FreeAlgebra R (Fin 3)` by the three homogeneous
quadratic relations `a • (y * z) + b • (z * y) + c • x ^ 2 = 0` and its two cyclic permutations.
Develops its universal property, natural `ℕ`-grading via `GradedAlgebra`, cyclic shift and diagonal
`ℤ/3ℤ`-automorphisms (graded of degree `0`), cubic superpotential with left-truncation derivation
operators recovering the defining relations, the multilinearized point-module relation matrix with
its cubic Sklyanin elliptic-curve determinant, the unconditional width-`3` point-module weight pair
`((1, -1, 0), (b, a, c))`, and concrete nontriviality, commutative-polynomial, and noncommutativity
witnesses.

## Main declarations

* `Sklyanin.ThreeGenRel`, `Sklyanin.ThreeGenAlgebra`, `Sklyanin.threeGenMkAlgHom`,
  `Sklyanin.threeGenGen`, `Sklyanin.threeGenX`, `Sklyanin.threeGenY`, `Sklyanin.threeGenZ`:
  quotient of `FreeAlgebra R (Fin 3)` by the three quadratic relations `threeGen_rel_x`,
  `threeGen_rel_y`, `threeGen_rel_z`.
* `Sklyanin.ThreeGenSatisfiesRelations`, `Sklyanin.threeGenLiftAlgHom`,
  `Sklyanin.threeGenAlgHom_ext`, `Sklyanin.threeGenLiftEquiv`, `Sklyanin.threeGen_adjoin_range`,
  `Sklyanin.threeGen_induction`, `Sklyanin.threeGenAug`, `Sklyanin.threeGenAlgebraMap_injective`,
  `Sklyanin.instNontrivialThreeGenAlgebra`.
* `Sklyanin.threeGenGrade`, `Sklyanin.instGradedAlgebraThreeGen`: canonical internal `ℕ`-grading
  descended from the word-length grading of `FreeAlgebra R (Fin 3)`, with `threeGenGen_mem_grade`,
  `threeGenGrade_zero`, `threeGenGrade_one`, and `threeGenAug_eq_zero_of_mem_threeGenGrade`.
* `Sklyanin.threeGenCyclicEquiv`, `Sklyanin.threeGenDiagAut`: cyclic permutation automorphism
  `(x, y, z) ↦ (y, z, x)` and diagonal order-`3` automorphism `(x, y, z) ↦ (x, ζ • y, ζ ^ 2 • z)`
  for `ζ ^ 3 = 1`, both preserving the `ℕ`-grading and satisfying cubic periodicity.
* `Sklyanin.freeLeftDeriv`, `Sklyanin.threeGenSuperpotential`,
  `Sklyanin.threeGenSuperpotentialScaled`: left-truncation derivation on `FreeAlgebra R (Fin 3)`
  and the cubic Sklyanin superpotential whose left derivatives recover the three defining relations.
* `Sklyanin.threeGenPointMatrix`, `Sklyanin.threeGenPointMatrix_mulVec_eq_zero_iff`,
  `Sklyanin.det_threeGenPointMatrix`, `Sklyanin.threeGenCubicForm`,
  `Sklyanin.threeGenPointWitness₀`, `Sklyanin.threeGenPointWitness₁`,
  `Sklyanin.threeGenPointMatrix_mulVec_witness`: the `3 × 3` multilinearized point-module relation
  matrix, its cubic determinant
  `(a ^ 3 + b ^ 3 + c ^ 3) * x * y * z - a * b * c * (x ^ 3 + y ^ 3 + z ^ 3)`,
  and the unconditional width-`3` point-module weight pair `((1, -1, 0), (b, a, c))`.
* `Sklyanin.threeGenCommPolyEquiv`, `Sklyanin.threeGenAnticommQuaternionRep`,
  `Sklyanin.not_commute_threeGenX_threeGenY_anticomm`, `Sklyanin.threeGen_rat_witness`:
  commutative polynomial specialization `S_{1, -1, 0}(R) ≃ₐ[R] MvPolynomial (Fin 3) R`,
  anticommuting noncommutativity witness at `(1, 1, 0)`, and rational nontriviality/cubic witnesses.
-/

@[expose] public section

namespace Sklyanin

/-! ### 1. Presentation of the three-generator Sklyanin algebra -/

section ThreeGenDefinition

variable (R : Type*) [CommRing R] (a b c : R)

/-- The three quadratic defining relations of the three-generator Sklyanin algebra on
`FreeAlgebra R (Fin 3)`: `a • (y * z) + b • (z * y) + c • x ^ 2 = 0` and its cyclic shifts. -/
inductive ThreeGenRel : FreeAlgebra R (Fin 3) → FreeAlgebra R (Fin 3) → Prop
  | rel_x : ThreeGenRel
      (a • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) +
        b • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) + c • FreeAlgebra.ι R 0 ^ 2) 0
  | rel_y : ThreeGenRel
      (a • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) +
        b • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) + c • FreeAlgebra.ι R 1 ^ 2) 0
  | rel_z : ThreeGenRel
      (a • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) +
        b • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) + c • FreeAlgebra.ι R 2 ^ 2) 0

/-- The three-generator Sklyanin algebra `S_{a, b, c}(R)` over a commutative ring `R`. -/
def ThreeGenAlgebra : Type _ := RingQuot (ThreeGenRel R a b c)

/-- Ring structure on `Sklyanin.ThreeGenAlgebra R a b c` inherited from `RingQuot`. -/
instance instRingThreeGenAlgebra : Ring (ThreeGenAlgebra R a b c) :=
  inferInstanceAs (Ring (RingQuot (ThreeGenRel R a b c)))

/-- `R`-algebra structure on `Sklyanin.ThreeGenAlgebra R a b c` inherited from `RingQuot`. -/
instance instAlgebraThreeGenAlgebra : _root_.Algebra R (ThreeGenAlgebra R a b c) :=
  inferInstanceAs (_root_.Algebra R (RingQuot (ThreeGenRel R a b c)))

/-- `Inhabited` instance on `Sklyanin.ThreeGenAlgebra R a b c` inherited from `RingQuot`. -/
instance instInhabitedThreeGenAlgebra : Inhabited (ThreeGenAlgebra R a b c) :=
  inferInstanceAs (Inhabited (RingQuot (ThreeGenRel R a b c)))

/-- Canonical quotient map `FreeAlgebra R (Fin 3) →ₐ[R] Sklyanin.ThreeGenAlgebra R a b c`. -/
def threeGenMkAlgHom : FreeAlgebra R (Fin 3) →ₐ[R] ThreeGenAlgebra R a b c :=
  RingQuot.mkAlgHom R (ThreeGenRel R a b c)

/-- Surjectivity of `Sklyanin.threeGenMkAlgHom`. -/
theorem threeGenMkAlgHom_surjective : Function.Surjective (threeGenMkAlgHom R a b c) :=
  RingQuot.mkAlgHom_surjective R (ThreeGenRel R a b c)

/-- Related elements of `FreeAlgebra R (Fin 3)` map to equal elements of `ThreeGenAlgebra`. -/
theorem threeGenMkAlgHom_rel {u v : FreeAlgebra R (Fin 3)} (h : ThreeGenRel R a b c u v) :
    threeGenMkAlgHom R a b c u = threeGenMkAlgHom R a b c v := RingQuot.mkAlgHom_rel R h

variable {R a b c}

/-- Canonical generators `threeGenGen 0, 1, 2` of `Sklyanin.ThreeGenAlgebra R a b c`. -/
def threeGenGen (i : Fin 3) : ThreeGenAlgebra R a b c :=
  threeGenMkAlgHom R a b c (FreeAlgebra.ι R i)

/-- First generator `x = threeGenGen 0` of `Sklyanin.ThreeGenAlgebra R a b c`. -/
def threeGenX : ThreeGenAlgebra R a b c := threeGenGen 0

/-- Second generator `y = threeGenGen 1` of `Sklyanin.ThreeGenAlgebra R a b c`. -/
def threeGenY : ThreeGenAlgebra R a b c := threeGenGen 1

/-- Third generator `z = threeGenGen 2` of `Sklyanin.ThreeGenAlgebra R a b c`. -/
def threeGenZ : ThreeGenAlgebra R a b c := threeGenGen 2

theorem threeGenX_def : (threeGenX : ThreeGenAlgebra R a b c) = threeGenGen 0 := rfl

theorem threeGenY_def : (threeGenY : ThreeGenAlgebra R a b c) = threeGenGen 1 := rfl

theorem threeGenZ_def : (threeGenZ : ThreeGenAlgebra R a b c) = threeGenGen 2 := rfl

@[simp, grind =] theorem threeGenMkAlgHom_ι (i : Fin 3) :
    threeGenMkAlgHom R a b c (FreeAlgebra.ι R i) =
      threeGenGen (R := R) (a := a) (b := b) (c := c) i := rfl

/-- First defining relation: `a • (y * z) + b • (z * y) + c • x ^ 2 = 0`. -/
theorem threeGen_rel_x :
    a • ((threeGenY : ThreeGenAlgebra R a b c) * threeGenZ) +
      b • (threeGenZ * threeGenY) + c • threeGenX ^ 2 = 0 := by
  simpa only [threeGenX_def, threeGenY_def, threeGenZ_def, map_add, map_smul, map_mul, map_pow,
    map_zero, threeGenMkAlgHom_ι] using threeGenMkAlgHom_rel R a b c ThreeGenRel.rel_x

/-- Second defining relation: `a • (z * x) + b • (x * z) + c • y ^ 2 = 0`. -/
theorem threeGen_rel_y :
    a • ((threeGenZ : ThreeGenAlgebra R a b c) * threeGenX) +
      b • (threeGenX * threeGenZ) + c • threeGenY ^ 2 = 0 := by
  simpa only [threeGenX_def, threeGenY_def, threeGenZ_def, map_add, map_smul, map_mul, map_pow,
    map_zero, threeGenMkAlgHom_ι] using threeGenMkAlgHom_rel R a b c ThreeGenRel.rel_y

/-- Third defining relation: `a • (x * y) + b • (y * x) + c • z ^ 2 = 0`. -/
theorem threeGen_rel_z :
    a • ((threeGenX : ThreeGenAlgebra R a b c) * threeGenY) +
      b • (threeGenY * threeGenX) + c • threeGenZ ^ 2 = 0 := by
  simpa only [threeGenX_def, threeGenY_def, threeGenZ_def, map_add, map_smul, map_mul, map_pow,
    map_zero, threeGenMkAlgHom_ι] using threeGenMkAlgHom_rel R a b c ThreeGenRel.rel_z

end ThreeGenDefinition

/-! ### 2. Universal property, generation, augmentation, and nontriviality -/

section ThreeGenUniversal

variable {R : Type*} [CommRing R] {a b c : R}

/-- Predicate stating that `v : Fin 3 → A` satisfies the three quadratic Sklyanin relations for
parameters `(a, b, c)` in an `R`-algebra `A`. -/
def ThreeGenSatisfiesRelations {A : Type*} [Ring A] [_root_.Algebra R A]
    (a b c : R) (v : Fin 3 → A) : Prop :=
  (a • (v 1 * v 2) + b • (v 2 * v 1) + c • v 0 ^ 2 = 0) ∧
  (a • (v 2 * v 0) + b • (v 0 * v 2) + c • v 1 ^ 2 = 0) ∧
  (a • (v 0 * v 1) + b • (v 1 * v 0) + c • v 2 ^ 2 = 0)

theorem threeGenSatisfiesRelations_def {A : Type*} [Ring A] [_root_.Algebra R A]
    (a b c : R) (v : Fin 3 → A) :
    ThreeGenSatisfiesRelations a b c v =
      ((a • (v 1 * v 2) + b • (v 2 * v 1) + c • v 0 ^ 2 = 0) ∧
       (a • (v 2 * v 0) + b • (v 0 * v 2) + c • v 1 ^ 2 = 0) ∧
       (a • (v 0 * v 1) + b • (v 1 * v 0) + c • v 2 ^ 2 = 0)) := rfl

@[simp, grind =] theorem threeGenSatisfiesRelations_iff {A : Type*} [Ring A] [_root_.Algebra R A]
    (a b c : R) (v : Fin 3 → A) :
    ThreeGenSatisfiesRelations a b c v ↔
      (a • (v 1 * v 2) + b • (v 2 * v 1) + c • v 0 ^ 2 = 0) ∧
      (a • (v 2 * v 0) + b • (v 0 * v 2) + c • v 1 ^ 2 = 0) ∧
      (a • (v 0 * v 1) + b • (v 1 * v 0) + c • v 2 ^ 2 = 0) := Iff.rfl

/-- The canonical generators `threeGenGen` satisfy `ThreeGenSatisfiesRelations`. -/
theorem threeGenSatisfiesRelations_gen :
    ThreeGenSatisfiesRelations a b c (threeGenGen (R := R) (a := a) (b := b) (c := c)) :=
  ⟨threeGen_rel_x, threeGen_rel_y, threeGen_rel_z⟩

/-- Images of `threeGenGen` under any `R`-algebra homomorphism satisfy the three relations. -/
theorem threeGenSatisfiesRelations_comp_gen {A : Type*} [Ring A] [_root_.Algebra R A]
    (f : ThreeGenAlgebra R a b c →ₐ[R] A) :
    ThreeGenSatisfiesRelations a b c (fun i ↦ f (threeGenGen i)) := by
  have h := threeGenSatisfiesRelations_gen (R := R) (a := a) (b := b) (c := c)
  exact ⟨by simpa only [map_add, map_smul, map_mul, map_pow, map_zero] using congrArg f h.1,
    by simpa only [map_add, map_smul, map_mul, map_pow, map_zero] using congrArg f h.2.1,
    by simpa only [map_add, map_smul, map_mul, map_pow, map_zero] using congrArg f h.2.2⟩

variable {A : Type*} [Ring A] [_root_.Algebra R A]

/-- Universal property of `Sklyanin.ThreeGenAlgebra`: lift any `v : Fin 3 → A` satisfying
`ThreeGenSatisfiesRelations a b c v` to an `R`-algebra homomorphism. -/
def threeGenLiftAlgHom (v : Fin 3 → A) (h : ThreeGenSatisfiesRelations a b c v) :
    ThreeGenAlgebra R a b c →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R v, by
    rintro u w r; rcases h with ⟨h₁, h₂, h₃⟩
    cases r <;> simp only [map_add, map_smul, map_mul, map_pow, map_zero, FreeAlgebra.lift_ι_apply]
    exacts [h₁, h₂, h₃]⟩

@[simp, grind =] theorem threeGenLiftAlgHom_gen (v : Fin 3 → A)
    (h : ThreeGenSatisfiesRelations a b c v) (i : Fin 3) :
    threeGenLiftAlgHom v h (threeGenGen i) = v i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp, grind =] theorem threeGenLiftAlgHom_x (v : Fin 3 → A)
    (h : ThreeGenSatisfiesRelations a b c v) : threeGenLiftAlgHom v h threeGenX = v 0 :=
  threeGenLiftAlgHom_gen v h 0

@[simp, grind =] theorem threeGenLiftAlgHom_y (v : Fin 3 → A)
    (h : ThreeGenSatisfiesRelations a b c v) : threeGenLiftAlgHom v h threeGenY = v 1 :=
  threeGenLiftAlgHom_gen v h 1

@[simp, grind =] theorem threeGenLiftAlgHom_z (v : Fin 3 → A)
    (h : ThreeGenSatisfiesRelations a b c v) : threeGenLiftAlgHom v h threeGenZ = v 2 :=
  threeGenLiftAlgHom_gen v h 2

/-- Two `R`-algebra homomorphisms out of `ThreeGenAlgebra` agreeing on all generators are equal. -/
@[ext] theorem threeGenAlgHom_ext {f g : ThreeGenAlgebra R a b c →ₐ[R] A}
    (h : ∀ i : Fin 3, f (threeGenGen i) = g (threeGenGen i)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext h))

/-- Universal equivalence between triples satisfying the three Sklyanin relations and
`R`-algebra homomorphisms `Sklyanin.ThreeGenAlgebra R a b c →ₐ[R] A`. -/
def threeGenLiftEquiv :
    { v : Fin 3 → A // ThreeGenSatisfiesRelations a b c v } ≃
      (ThreeGenAlgebra R a b c →ₐ[R] A) where
  toFun v := threeGenLiftAlgHom v.1 v.2
  invFun f := ⟨fun i ↦ f (threeGenGen i), threeGenSatisfiesRelations_comp_gen f⟩
  left_inv v := by ext i; exact threeGenLiftAlgHom_gen v.1 v.2 i
  right_inv f :=
    threeGenAlgHom_ext fun i ↦ threeGenLiftAlgHom_gen (fun j ↦ f (threeGenGen j)) _ i

@[simp, grind =] theorem threeGenLiftEquiv_apply
    (v : { v : Fin 3 → A // ThreeGenSatisfiesRelations a b c v }) :
    threeGenLiftEquiv v = threeGenLiftAlgHom v.1 v.2 := rfl

@[simp, grind =] theorem threeGenLiftEquiv_symm_apply
    (f : ThreeGenAlgebra R a b c →ₐ[R] A) (i : Fin 3) :
    (threeGenLiftEquiv.symm f).1 i = f (threeGenGen i) := rfl

/-- The three canonical generators generate `ThreeGenAlgebra R a b c` as an `R`-algebra. -/
theorem threeGen_adjoin_range :
    _root_.Algebra.adjoin R
      (Set.range (threeGenGen (R := R) (a := a) (b := b) (c := c))) = ⊤ := by
  rw [eq_top_iff]; rintro y -
  rcases threeGenMkAlgHom_surjective R a b c y with ⟨w, rfl⟩
  induction w using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using Subalgebra.algebraMap_mem _ r
  | grade1 i => exact _root_.Algebra.subset_adjoin ⟨i, rfl⟩
  | mul u v hu hv => simpa only [map_mul] using Subalgebra.mul_mem _ hu hv
  | add u v hu hv => simpa only [map_add] using Subalgebra.add_mem _ hu hv

/-- Induction principle on `Sklyanin.ThreeGenAlgebra R a b c`. -/
theorem threeGen_induction {P : ThreeGenAlgebra R a b c → Prop}
    (h_scalar : ∀ r : R, P (algebraMap R (ThreeGenAlgebra R a b c) r))
    (h_gen : ∀ i : Fin 3, P (threeGenGen i))
    (h_add : ∀ u v, P u → P v → P (u + v)) (h_mul : ∀ u v, P u → P v → P (u * v))
    (y : ThreeGenAlgebra R a b c) : P y := by
  rcases threeGenMkAlgHom_surjective R a b c y with ⟨w, rfl⟩
  induction w using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using h_scalar r
  | grade1 i => exact h_gen i
  | mul u v hu hv => simpa only [map_mul] using h_mul _ _ hu hv
  | add u v hu hv => simpa only [map_add] using h_add _ _ hu hv

/-- Canonical augmentation `ThreeGenAlgebra R a b c →ₐ[R] R` sending every generator to `0`. -/
def threeGenAug : ThreeGenAlgebra R a b c →ₐ[R] R :=
  threeGenLiftAlgHom (fun _ ↦ (0 : R)) (by simp)

@[simp, grind =] theorem threeGenAug_gen (i : Fin 3) :
    threeGenAug (R := R) (a := a) (b := b) (c := c) (threeGenGen i) = 0 :=
  threeGenLiftAlgHom_gen _ _ i

@[simp, grind =] theorem threeGenAug_x :
    threeGenAug (R := R) (a := a) (b := b) (c := c) threeGenX = 0 := threeGenAug_gen 0

@[simp, grind =] theorem threeGenAug_y :
    threeGenAug (R := R) (a := a) (b := b) (c := c) threeGenY = 0 := threeGenAug_gen 1

@[simp, grind =] theorem threeGenAug_z :
    threeGenAug (R := R) (a := a) (b := b) (c := c) threeGenZ = 0 := threeGenAug_gen 2

/-- The augmentation is a left inverse to `algebraMap R (ThreeGenAlgebra R a b c)`. -/
theorem threeGenAug_comp_algebraMap :
    Function.LeftInverse (threeGenAug (R := R) (a := a) (b := b) (c := c))
      (algebraMap R (ThreeGenAlgebra R a b c)) := fun r ↦ by simp

/-- The base ring `R` embeds injectively into `Sklyanin.ThreeGenAlgebra R a b c`. -/
theorem threeGenAlgebraMap_injective :
    Function.Injective (algebraMap R (ThreeGenAlgebra R a b c)) :=
  threeGenAug_comp_algebraMap.injective

/-- `Sklyanin.ThreeGenAlgebra R a b c` is nontrivial whenever the base ring `R` is nontrivial. -/
instance instNontrivialThreeGenAlgebra [Nontrivial R] : Nontrivial (ThreeGenAlgebra R a b c) :=
  threeGenAlgebraMap_injective.nontrivial

end ThreeGenUniversal

/-! ### 3. Natural `ℕ`-grading on the three-generator Sklyanin algebra -/

section ThreeGenGrading

variable (R : Type*) [CommRing R] (a b c : R)

/-- The degree-`n` homogeneous component of `ThreeGenAlgebra R a b c`, defined as the `n`-th power
of the `R`-submodule spanned by the three canonical generators. -/
def threeGenGrade (n : ℕ) : Submodule R (ThreeGenAlgebra R a b c) :=
  Submodule.span R (Set.range (threeGenGen (R := R) (a := a) (b := b) (c := c))) ^ n

theorem threeGenGrade_def (n : ℕ) :
    threeGenGrade R a b c n =
      Submodule.span R (Set.range (threeGenGen (R := R) (a := a) (b := b) (c := c))) ^ n := rfl

/-- Multiplicative grading structure on `threeGenGrade R a b c`. -/
instance instGradedMonoidThreeGenGrade : SetLike.GradedMonoid (threeGenGrade R a b c) :=
  inferInstanceAs
    (SetLike.GradedMonoid
      (fun n : ℕ ↦
        Submodule.span R (Set.range (threeGenGen (R := R) (a := a) (b := b) (c := c))) ^ n))

@[simp, grind =] theorem threeGenGrade_zero : threeGenGrade R a b c 0 = 1 := pow_zero _

@[simp, grind =] theorem threeGenGrade_one :
    threeGenGrade R a b c 1 =
      Submodule.span R (Set.range (threeGenGen (R := R) (a := a) (b := b) (c := c))) := pow_one _

/-- Every canonical generator `threeGenGen i` lies in degree `1`. -/
theorem threeGenGen_mem_grade (i : Fin 3) :
    threeGenGen (R := R) (a := a) (b := b) (c := c) i ∈ threeGenGrade R a b c 1 := by
  rw [threeGenGrade_one]; exact Submodule.subset_span ⟨i, rfl⟩

private noncomputable def tensorToThreeGen :
    TensorAlgebra R (Fin 3 → R) →ₐ[R] ThreeGenAlgebra R a b c :=
  (threeGenMkAlgHom R a b c).comp (TensorAlgebra.equivFreeAlgebra (Pi.basisFun R (Fin 3))).toAlgHom

private theorem tensorToThreeGen_surjective : Function.Surjective (tensorToThreeGen R a b c) :=
  (threeGenMkAlgHom_surjective R a b c).comp
    (TensorAlgebra.equivFreeAlgebra (Pi.basisFun R (Fin 3))).surjective

private theorem threeGenGrade_eq_map_tensor (n : ℕ) :
    threeGenGrade R a b c n =
      ((TensorAlgebra.ι R (M := Fin 3 → R)).range ^ n).map
        (tensorToThreeGen R a b c).toLinearMap := by
  rw [threeGenGrade_def, Submodule.map_pow]; congr 1
  have h1 : (TensorAlgebra.ι R (M := Fin 3 → R)).range =
      Submodule.span R
        (Set.range fun i : Fin 3 ↦ TensorAlgebra.ι R (Pi.basisFun R (Fin 3) i)) := by
    rw [← Submodule.map_top, ← (Pi.basisFun R (Fin 3)).span_eq, Submodule.map_span,
      ← Set.range_comp]; rfl
  rw [h1, Submodule.map_span, ← Set.range_comp]; congr 1; ext y
  simp only [Set.mem_range, Function.comp_apply, AlgHom.toLinearMap_apply, tensorToThreeGen,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, TensorAlgebra.equivFreeAlgebra_ι_apply,
    threeGenMkAlgHom_ι]

private theorem isHomogeneous_ker_tensorToThreeGen :
    (RingHom.ker (tensorToThreeGen R a b c)).IsHomogeneous
      (fun n : ℕ ↦ (TensorAlgebra.ι R (M := Fin 3 → R)).range ^ n) := by
  let e := TensorAlgebra.equivFreeAlgebra (Pi.basisFun R (Fin 3))
  let 𝒯 : ℕ → Submodule R (TensorAlgebra R (Fin 3 → R)) :=
    fun n ↦ (TensorAlgebra.ι R (M := Fin 3 → R)).range ^ n
  let r' : TensorAlgebra R (Fin 3 → R) → TensorAlgebra R (Fin 3 → R) → Prop :=
    fun u v ↦ ThreeGenRel R a b c (e u) (e v)
  have hker : RingHom.ker (tensorToThreeGen R a b c) =
      (TwoSidedIdeal.span {z | ∃ u v, r' u v ∧ z = u - v}).asIdeal := by
    have hker_free := RingQuot.ker_mkRingHom_eq_span (ThreeGenRel R a b c)
    let I := TwoSidedIdeal.span {z | ∃ u v, r' u v ∧ z = u - v}
    let J := TwoSidedIdeal.span {z | ∃ x y, ThreeGenRel R a b c x y ∧ z = x - y}
    ext u
    have hmk : u ∈ RingHom.ker (tensorToThreeGen R a b c) ↔ e u ∈ J.asIdeal := by
      rw [← hker_free, RingHom.mem_ker, RingHom.mem_ker]
      exact Eq.to_iff (congrArg (· = 0)
        (RingHom.congr_fun (RingQuot.mkAlgHom_coe R (ThreeGenRel R a b c)) (e u)))
    rw [hmk]; change e u ∈ J.asIdeal ↔ u ∈ I.asIdeal
    constructor
    · intro hu
      have hJ : J ≤ TwoSidedIdeal.comap e.symm.toRingHom I := TwoSidedIdeal.span_le.mpr <| by
        rintro _ ⟨x, y, hxy, rfl⟩
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, map_sub]
        exact TwoSidedIdeal.subset_span ⟨e.symm x, e.symm y, by simpa [r'] using hxy, rfl⟩
      have hmem : e u ∈ TwoSidedIdeal.comap e.symm.toRingHom I := hJ hu
      rw [TwoSidedIdeal.mem_comap, show e.symm.toRingHom (e u) = u from e.symm_apply_apply u]
        at hmem
      exact hmem
    · intro hu
      have hI : I ≤ TwoSidedIdeal.comap e.toRingHom J := TwoSidedIdeal.span_le.mpr <| by
        rintro _ ⟨x, y, hxy, rfl⟩
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, map_sub]
        exact TwoSidedIdeal.subset_span ⟨e x, e y, hxy, rfl⟩
      exact (TwoSidedIdeal.mem_comap (f := e.toRingHom)).mp (hI hu)
  rw [hker]
  refine TwoSidedIdeal.homogeneous_span _ ?_
  rintro _ ⟨u, v, huv, rfl⟩
  have hmul : ∀ i j : Fin 3,
      TensorAlgebra.ι R (Pi.basisFun R (Fin 3) i) * TensorAlgebra.ι R (Pi.basisFun R (Fin 3) j) ∈
        𝒯 2 := fun i j ↦ by
    simpa only [𝒯, pow_two] using Submodule.mul_mem_mul
      (LinearMap.mem_range_self (TensorAlgebra.ι R) (Pi.basisFun R (Fin 3) i))
      (LinearMap.mem_range_self (TensorAlgebra.ι R) (Pi.basisFun R (Fin 3) j))
  have hrel_deg2 : ∀ i j k : Fin 3,
      e.symm (a • (FreeAlgebra.ι R i * FreeAlgebra.ι R j) +
        b • (FreeAlgebra.ι R j * FreeAlgebra.ι R i) + c • FreeAlgebra.ι R k ^ 2) ∈ 𝒯 2 := by
    intro i j k
    simp only [map_add, map_smul, map_mul, sq, TensorAlgebra.equivFreeAlgebra_symm_ι, e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a (hmul i j))
      (Submodule.smul_mem _ b (hmul j i))) (Submodule.smul_mem _ c (hmul k k))
  rcases (⟨e u, e v, rfl, rfl, huv⟩ : ∃ x y, e u = x ∧ e v = y ∧ ThreeGenRel R a b c x y) with
    ⟨x, y, hxu, hyv, hxy⟩
  cases hxy <;>
    rw [e.injective (by simpa using hyv : e v = e 0), sub_zero, ← e.symm_apply_apply u, hxu]
  · exact ⟨2, hrel_deg2 1 2 0⟩
  · exact ⟨2, hrel_deg2 2 0 1⟩
  · exact ⟨2, hrel_deg2 0 1 2⟩

/-- The submodules `threeGenGrade R a b c n` form an internal direct sum decomposition of
`Sklyanin.ThreeGenAlgebra R a b c`. -/
theorem isInternal_threeGenGrade : DirectSum.IsInternal (threeGenGrade R a b c) := by
  rw [funext (threeGenGrade_eq_map_tensor R a b c)]
  exact TauCeti.GradedAlgebra.isInternal_map
    (fun n : ℕ ↦ (TensorAlgebra.ι R (M := Fin 3 → R)).range ^ n)
    (tensorToThreeGen R a b c) (tensorToThreeGen_surjective R a b c)
    (isHomogeneous_ker_tensorToThreeGen R a b c)

/-- The canonical internal `ℕ`-grading on `Sklyanin.ThreeGenAlgebra R a b c`. -/
noncomputable instance instGradedAlgebraThreeGen : GradedAlgebra (threeGenGrade R a b c) :=
  (isInternal_threeGenGrade R a b c).gradedAlgebra

/-- The augmentation `threeGenAug` vanishes on every homogeneous component of positive degree. -/
theorem threeGenAug_eq_zero_of_mem_threeGenGrade {n : ℕ} (hn : n ≠ 0)
    {u : ThreeGenAlgebra R a b c} (hu : u ∈ threeGenGrade R a b c n) : threeGenAug u = 0 := by
  rw [threeGenGrade_def] at hu
  induction hu using Submodule.pow_induction_on_left' with
  | algebraMap r => exact absurd rfl hn
  | add x y k _ _ hx hy => rw [map_add, hx hn, hy hn, add_zero]
  | mem_mul x hx k y _ _ =>
      rw [map_mul]
      have hx0 : threeGenAug x = 0 := Submodule.span_induction
        (by rintro _ ⟨i, rfl⟩; exact threeGenAug_gen i) (map_zero _)
        (fun p q _ _ hp hq ↦ by rw [map_add, hp, hq, add_zero])
        (fun r p _ hp ↦ by rw [map_smul, hp, smul_zero]) hx
      rw [hx0, zero_mul]

/-- Any `R`-algebra endomorphism mapping each generator into degree `1` preserves the `ℕ`-grading
of `ThreeGenAlgebra R a b c`. -/
theorem isHomogeneous_of_maps_gen_to_grade_one
    {f : ThreeGenAlgebra R a b c →ₐ[R] ThreeGenAlgebra R a b c}
    (hf : ∀ i : Fin 3, f (threeGenGen i) ∈ threeGenGrade R a b c 1) :
    TauCeti.LinearMap.IsHomogeneous f.toLinearMap
      (threeGenGrade R a b c) (threeGenGrade R a b c) 0 := by
  refine TauCeti.LinearMap.isHomogeneous_def.mpr fun n u hu ↦ ?_
  rw [add_zero]
  have h1 : (threeGenGrade R a b c 1).map f.toLinearMap ≤ threeGenGrade R a b c 1 := by
    rw [threeGenGrade_one, Submodule.map_span]
    exact Submodule.span_le.mpr <| by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact (threeGenGrade_one R a b c).symm ▸ hf i
  have hpow : (threeGenGrade R a b c n).map f.toLinearMap ≤ threeGenGrade R a b c n := by
    rw [threeGenGrade_def, Submodule.map_pow]
    simpa only [threeGenGrade_one] using pow_le_pow_left' h1 n
  exact hpow (Submodule.mem_map_of_mem hu)

end ThreeGenGrading

/-! ### 4. Cyclic permutation and diagonal `ℤ/3ℤ`-automorphisms -/

section ThreeGenSymmetries

variable {R : Type*} [CommRing R] {a b c : R}

/-- Cyclic shift automorphism of `Sklyanin.ThreeGenAlgebra R a b c` mapping
`(x, y, z) ↦ (y, z, x)`. -/
def threeGenCyclicEquiv : ThreeGenAlgebra R a b c ≃ₐ[R] ThreeGenAlgebra R a b c :=
  AlgEquiv.ofAlgHom
    (threeGenLiftAlgHom ![threeGenY, threeGenZ, threeGenX]
      ⟨threeGen_rel_y, threeGen_rel_z, threeGen_rel_x⟩)
    (threeGenLiftAlgHom ![threeGenZ, threeGenX, threeGenY]
      ⟨threeGen_rel_z, threeGen_rel_x, threeGen_rel_y⟩)
    (threeGenAlgHom_ext fun i ↦ by
      fin_cases i <;> simp [threeGenX_def, threeGenY_def, threeGenZ_def])
    (threeGenAlgHom_ext fun i ↦ by
      fin_cases i <;> simp [threeGenX_def, threeGenY_def, threeGenZ_def])

@[simp, grind =] theorem threeGenCyclicEquiv_x :
    threeGenCyclicEquiv (R := R) (a := a) (b := b) (c := c) threeGenX = threeGenY :=
  threeGenLiftAlgHom_x _ _

@[simp, grind =] theorem threeGenCyclicEquiv_y :
    threeGenCyclicEquiv (R := R) (a := a) (b := b) (c := c) threeGenY = threeGenZ :=
  threeGenLiftAlgHom_y _ _

@[simp, grind =] theorem threeGenCyclicEquiv_z :
    threeGenCyclicEquiv (R := R) (a := a) (b := b) (c := c) threeGenZ = threeGenX :=
  threeGenLiftAlgHom_z _ _

/-- The cyclic shift automorphism has order dividing `3`: applying it three times is the
identity. -/
theorem threeGenCyclicEquiv_pow_three :
    (threeGenCyclicEquiv (R := R) (a := a) (b := b) (c := c)) ^ 3 = 1 := by
  ext u
  refine AlgHom.congr_fun (threeGenAlgHom_ext (f := ((threeGenCyclicEquiv (R := R) (a := a)
    (b := b) (c := c)) ^ 3).toAlgHom) (g := AlgHom.id R _) fun i ↦ ?_) u
  fin_cases i
  · change threeGenCyclicEquiv (threeGenCyclicEquiv (threeGenCyclicEquiv threeGenX)) = threeGenX
    simp
  · change threeGenCyclicEquiv (threeGenCyclicEquiv (threeGenCyclicEquiv threeGenY)) = threeGenY
    simp
  · change threeGenCyclicEquiv (threeGenCyclicEquiv (threeGenCyclicEquiv threeGenZ)) = threeGenZ
    simp

/-- The cyclic shift automorphism is homogeneous of degree `0` for `threeGenGrade`. -/
theorem isHomogeneous_threeGenCyclicEquiv :
    TauCeti.LinearMap.IsHomogeneous
      (threeGenCyclicEquiv (R := R) (a := a) (b := b) (c := c)).toAlgHom.toLinearMap
      (threeGenGrade R a b c) (threeGenGrade R a b c) 0 := by
  refine isHomogeneous_of_maps_gen_to_grade_one R a b c fun i ↦ ?_
  fin_cases i
  · exact (threeGenCyclicEquiv_x (R := R) (a := a) (b := b) (c := c)).symm ▸
      threeGenGen_mem_grade R a b c 1
  · exact (threeGenCyclicEquiv_y (R := R) (a := a) (b := b) (c := c)).symm ▸
      threeGenGen_mem_grade R a b c 2
  · exact (threeGenCyclicEquiv_z (R := R) (a := a) (b := b) (c := c)).symm ▸
      threeGenGen_mem_grade R a b c 0

/-- The diagonal triple `(x, ζ • y, ζ ^ 2 • z)` satisfies the three defining Sklyanin relations
whenever `ζ ^ 3 = 1`. -/
theorem threeGenSatisfiesRelations_diag (ζ : R) (hζ : ζ ^ 3 = 1) :
    ThreeGenSatisfiesRelations a b c
      (![(threeGenX : ThreeGenAlgebra R a b c), ζ • threeGenY, ζ ^ 2 • threeGenZ]) := by
  refine ⟨?_, ?_, ?_⟩
  · change a • ((ζ • (threeGenY : ThreeGenAlgebra R a b c)) * (ζ ^ 2 • threeGenZ)) +
        b • ((ζ ^ 2 • threeGenZ) * (ζ • threeGenY)) + c • threeGenX ^ 2 = 0
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      show a * (ζ ^ 2 * ζ) = a by linear_combination a * hζ,
      show b * (ζ * ζ ^ 2) = b by linear_combination b * hζ]
    exact threeGen_rel_x
  · change a • ((ζ ^ 2 • (threeGenZ : ThreeGenAlgebra R a b c)) * threeGenX) +
        b • (threeGenX * (ζ ^ 2 • threeGenZ)) + c • (ζ • threeGenY) ^ 2 = 0
    have h : a • ((ζ ^ 2 • (threeGenZ : ThreeGenAlgebra R a b c)) * threeGenX) +
        b • (threeGenX * (ζ ^ 2 • threeGenZ)) + c • (ζ • threeGenY) ^ 2 =
        ζ ^ 2 • (a • (threeGenZ * threeGenX) + b • (threeGenX * threeGenZ) +
          c • threeGenY ^ 2) := by
      simp only [sq, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      rw [show a * (ζ * ζ) = ζ * ζ * a by ring, show b * (ζ * ζ) = ζ * ζ * b by ring,
        show c * (ζ * ζ) = ζ * ζ * c by ring]
    rw [h, threeGen_rel_y, smul_zero]
  · change a • ((threeGenX : ThreeGenAlgebra R a b c) * (ζ • threeGenY)) +
        b • ((ζ • threeGenY) * threeGenX) + c • (ζ ^ 2 • threeGenZ) ^ 2 = 0
    have h : a • ((threeGenX : ThreeGenAlgebra R a b c) * (ζ • threeGenY)) +
        b • ((ζ • threeGenY) * threeGenX) + c • (ζ ^ 2 • threeGenZ) ^ 2 =
        ζ • (a • (threeGenX * threeGenY) + b • (threeGenY * threeGenX) + c • threeGenZ ^ 2) := by
      simp only [sq, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      rw [mul_comm a ζ, mul_comm b ζ,
        show c * (ζ * ζ * (ζ * ζ)) = ζ * c by linear_combination c * ζ * hζ]
    rw [h, threeGen_rel_z, smul_zero]

end ThreeGenSymmetries

section ThreeGenDiagAut

variable (R : Type*) [CommRing R] (a b c : R)

/-- Diagonal `ℤ/3ℤ`-automorphism of `Sklyanin.ThreeGenAlgebra R a b c` associated to a cube root
of unity `ζ : R` (`hζ : ζ ^ 3 = 1`), acting on generators by
`(x, y, z) ↦ (x, ζ • y, ζ ^ 2 • z)`. -/
def threeGenDiagAut (ζ : R) (hζ : ζ ^ 3 = 1) :
    ThreeGenAlgebra R a b c ≃ₐ[R] ThreeGenAlgebra R a b c :=
  have hζ2 : (ζ ^ 2) ^ 3 = 1 := by linear_combination (ζ ^ 3 + 1) * hζ
  have hcomp : ∀ (η₁ η₂ : R) (h₁ : η₁ ^ 3 = 1) (h₂ : η₂ ^ 3 = 1), η₁ * η₂ = 1 →
      (threeGenLiftAlgHom ![threeGenX, η₁ • threeGenY, η₁ ^ 2 • threeGenZ]
          (threeGenSatisfiesRelations_diag (a := a) (b := b) (c := c) η₁ h₁)).comp
        (threeGenLiftAlgHom ![threeGenX, η₂ • threeGenY, η₂ ^ 2 • threeGenZ]
          (threeGenSatisfiesRelations_diag (a := a) (b := b) (c := c) η₂ h₂)) =
        AlgHom.id R _ := by
    intro η₁ η₂ h₁ h₂ h12; apply threeGenAlgHom_ext; intro i; fin_cases i
    · change threeGenLiftAlgHom _ _ (threeGenLiftAlgHom _ _ threeGenX) = threeGenX; simp
    · change threeGenLiftAlgHom _ _ (threeGenLiftAlgHom _ _ threeGenY) = threeGenY
      simp only [threeGenLiftAlgHom_y, Matrix.cons_val_one, Matrix.cons_val_zero, map_smul,
        smul_smul, mul_comm η₂ η₁, h12, one_smul]
    · change threeGenLiftAlgHom _ _ (threeGenLiftAlgHom _ _ threeGenZ) = threeGenZ
      simp only [threeGenLiftAlgHom_z, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        map_smul, smul_smul,
        show η₂ ^ 2 * η₁ ^ 2 = 1 by linear_combination (η₁ * η₂ + 1) * h12, one_smul]
  AlgEquiv.ofAlgHom
    (threeGenLiftAlgHom ![threeGenX, ζ • threeGenY, ζ ^ 2 • threeGenZ]
      (threeGenSatisfiesRelations_diag ζ hζ))
    (threeGenLiftAlgHom ![threeGenX, ζ ^ 2 • threeGenY, (ζ ^ 2) ^ 2 • threeGenZ]
      (threeGenSatisfiesRelations_diag (ζ ^ 2) hζ2))
    (hcomp ζ (ζ ^ 2) hζ hζ2 (by linear_combination hζ))
    (hcomp (ζ ^ 2) ζ hζ2 hζ (by linear_combination hζ))

variable {R a b c}

@[simp, grind =] theorem threeGenDiagAut_x (ζ : R) (hζ : ζ ^ 3 = 1) :
    threeGenDiagAut R a b c ζ hζ threeGenX = threeGenX := threeGenLiftAlgHom_x _ _

@[simp, grind =] theorem threeGenDiagAut_y (ζ : R) (hζ : ζ ^ 3 = 1) :
    threeGenDiagAut R a b c ζ hζ threeGenY = ζ • threeGenY := threeGenLiftAlgHom_y _ _

@[simp, grind =] theorem threeGenDiagAut_z (ζ : R) (hζ : ζ ^ 3 = 1) :
    threeGenDiagAut R a b c ζ hζ threeGenZ = ζ ^ 2 • threeGenZ := threeGenLiftAlgHom_z _ _

/-- The diagonal automorphism `threeGenDiagAut` has order dividing `3`. -/
theorem threeGenDiagAut_pow_three (ζ : R) (hζ : ζ ^ 3 = 1) :
    (threeGenDiagAut R a b c ζ hζ) ^ 3 = 1 := by
  ext u
  refine AlgHom.congr_fun (threeGenAlgHom_ext (f := ((threeGenDiagAut R a b c ζ hζ) ^ 3).toAlgHom)
    (g := AlgHom.id R _) fun i ↦ ?_) u
  fin_cases i
  · change threeGenDiagAut R a b c ζ hζ
      (threeGenDiagAut R a b c ζ hζ (threeGenDiagAut R a b c ζ hζ threeGenX)) = threeGenX; simp
  · change threeGenDiagAut R a b c ζ hζ
      (threeGenDiagAut R a b c ζ hζ (threeGenDiagAut R a b c ζ hζ threeGenY)) = threeGenY
    simp only [threeGenDiagAut_y, map_smul, smul_smul,
      show ζ * ζ * ζ = 1 by linear_combination hζ, one_smul]
  · change threeGenDiagAut R a b c ζ hζ
      (threeGenDiagAut R a b c ζ hζ (threeGenDiagAut R a b c ζ hζ threeGenZ)) = threeGenZ
    simp only [threeGenDiagAut_z, map_smul, smul_smul,
      show ζ ^ 2 * ζ ^ 2 * ζ ^ 2 = 1 by linear_combination (ζ ^ 3 + 1) * hζ, one_smul]

/-- The diagonal `ℤ/3ℤ`-automorphism preserves the `ℕ`-grading of `ThreeGenAlgebra R a b c`. -/
theorem isHomogeneous_threeGenDiagAut (ζ : R) (hζ : ζ ^ 3 = 1) :
    TauCeti.LinearMap.IsHomogeneous (threeGenDiagAut R a b c ζ hζ).toAlgHom.toLinearMap
      (threeGenGrade R a b c) (threeGenGrade R a b c) 0 := by
  refine isHomogeneous_of_maps_gen_to_grade_one R a b c fun i ↦ ?_
  fin_cases i
  · exact (threeGenDiagAut_x (R := R) (a := a) (b := b) (c := c) ζ hζ).symm ▸
      threeGenGen_mem_grade R a b c 0
  · exact (threeGenDiagAut_y (R := R) (a := a) (b := b) (c := c) ζ hζ).symm ▸
      Submodule.smul_mem _ ζ (threeGenGen_mem_grade R a b c 1)
  · exact (threeGenDiagAut_z (R := R) (a := a) (b := b) (c := c) ζ hζ).symm ▸
      Submodule.smul_mem _ (ζ ^ 2) (threeGenGen_mem_grade R a b c 2)

end ThreeGenDiagAut

/-! ### 5. Cubic superpotential and left-truncation derivations -/

section ThreeGenSuperpotential

variable (R : Type*) [CommRing R]

/-- Left-truncation derivation `∂ᵢ : FreeAlgebra R ι →ₗ[R] FreeAlgebra R ι`, stripping a leading
letter `i` from each nonempty word `i · w ↦ w` and annihilating constants and other words. -/
noncomputable def freeLeftDeriv {ι : Type*} [DecidableEq ι] (i : ι) :
    FreeAlgebra R ι →ₗ[R] FreeAlgebra R ι :=
  (FreeAlgebra.basisFreeMonoid R ι).constr R fun w ↦ match w.toList with
    | [] => 0
    | j :: rest => if j = i then FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.ofList rest) else 0

theorem freeLeftDeriv_def {ι : Type*} [DecidableEq ι] (i : ι) :
    freeLeftDeriv R i = (FreeAlgebra.basisFreeMonoid R ι).constr R fun w ↦ match w.toList with
      | [] => 0
      | j :: rest =>
          if j = i then FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.ofList rest) else 0 := rfl

/-- Integral (denominator-free) cubic superpotential of the three-generator Sklyanin algebra in
`FreeAlgebra R (Fin 3)`, valid over every commutative ring `R`. -/
def threeGenSuperpotentialScaled (a b c : R) : FreeAlgebra R (Fin 3) :=
  let x := FreeAlgebra.ι R (0 : Fin 3); let y := FreeAlgebra.ι R (1 : Fin 3)
  let z := FreeAlgebra.ι R (2 : Fin 3)
  (3 * a) • (x * y * z + y * z * x + z * x * y) +
    (3 * b) • (x * z * y + z * y * x + y * x * z) + c • (x ^ 3 + y ^ 3 + z ^ 3)

/-- Normalized cubic superpotential of the three-generator Sklyanin algebra when `3` is
invertible. -/
def threeGenSuperpotential [Invertible (3 : R)] (a b c : R) : FreeAlgebra R (Fin 3) :=
  let x := FreeAlgebra.ι R (0 : Fin 3); let y := FreeAlgebra.ι R (1 : Fin 3)
  let z := FreeAlgebra.ι R (2 : Fin 3)
  a • (x * y * z + y * z * x + z * x * y) + b • (x * z * y + z * y * x + y * x * z) +
    (⅟(3 : R) * c) • (x ^ 3 + y ^ 3 + z ^ 3)

variable {R}

@[simp, grind =] theorem freeLeftDeriv_one {ι : Type*} [DecidableEq ι] (i : ι) :
    freeLeftDeriv R i 1 = 0 := by
  have h1 : (1 : FreeAlgebra R ι) = FreeAlgebra.basisFreeMonoid R ι 1 := by
    simp [TauCeti.basisFreeMonoid_apply]
  rw [h1, freeLeftDeriv_def, Module.Basis.constr_basis]

@[simp, grind =] theorem freeLeftDeriv_ι_mul_ι_mul_ι {ι : Type*} [DecidableEq ι] (i j k l : ι) :
    freeLeftDeriv R i (FreeAlgebra.ι R j * FreeAlgebra.ι R k * FreeAlgebra.ι R l) =
      if j = i then FreeAlgebra.ι R k * FreeAlgebra.ι R l else 0 := by
  have hw : FreeAlgebra.ι R j * FreeAlgebra.ι R k * FreeAlgebra.ι R l =
      FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.ofList [j, k, l]) := by
    simp [TauCeti.basisFreeMonoid_apply, mul_assoc]
  rw [hw, freeLeftDeriv_def, Module.Basis.constr_basis]
  change (if j = i then FreeAlgebra.basisFreeMonoid R ι (FreeMonoid.ofList [k, l]) else 0) = _
  split_ifs <;> simp [TauCeti.basisFreeMonoid_apply]

@[simp, grind =] theorem freeLeftDeriv_ι_cube {ι : Type*} [DecidableEq ι] (i j : ι) :
    freeLeftDeriv R i (FreeAlgebra.ι R j ^ 3) = if j = i then FreeAlgebra.ι R j ^ 2 else 0 := by
  rw [show FreeAlgebra.ι R j ^ 3 = FreeAlgebra.ι R j * FreeAlgebra.ι R j * FreeAlgebra.ι R j by
    rw [pow_succ, pow_two], freeLeftDeriv_ι_mul_ι_mul_ι]; simp [sq]

theorem threeGenSuperpotentialScaled_def (a b c : R) :
    threeGenSuperpotentialScaled R a b c =
      (3 * a) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 +
          FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0 +
          FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) +
        (3 * b) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1 +
          FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 +
          FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) +
        c • (FreeAlgebra.ι R 0 ^ 3 + FreeAlgebra.ι R 1 ^ 3 + FreeAlgebra.ι R 2 ^ 3) := rfl

theorem threeGenSuperpotential_def [Invertible (3 : R)] (a b c : R) :
    threeGenSuperpotential R a b c =
      a • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 +
          FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0 +
          FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) +
        b • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1 +
          FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 +
          FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) +
        (⅟(3 : R) * c) •
          (FreeAlgebra.ι R 0 ^ 3 + FreeAlgebra.ι R 1 ^ 3 + FreeAlgebra.ι R 2 ^ 3) := rfl

/-- Relation between the integral and normalized cubic Sklyanin superpotentials when `3` is
invertible: `3 • W_{a, b, c} = W_{a, b, c}^{scaled}`. -/
theorem three_smul_threeGenSuperpotential [Invertible (3 : R)] (a b c : R) :
    (3 : R) • threeGenSuperpotential R a b c = threeGenSuperpotentialScaled R a b c := by
  rw [threeGenSuperpotential_def, threeGenSuperpotentialScaled_def, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, ← mul_assoc, mul_invOf_self, one_mul]

/-- The `x`-truncation derivative of `threeGenSuperpotentialScaled` equals
`(3 * a) • (y * z) + (3 * b) • (z * y) + c • x ^ 2`. -/
theorem freeLeftDeriv_threeGenSuperpotentialScaled_zero (a b c : R) :
    freeLeftDeriv R (0 : Fin 3) (threeGenSuperpotentialScaled R a b c) =
      (3 * a) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) +
        (3 * b) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) + c • FreeAlgebra.ι R 0 ^ 2 := by
  rw [threeGenSuperpotentialScaled_def]; simp [map_add, map_smul]

/-- The `y`-truncation derivative of `threeGenSuperpotentialScaled` recovers the second Sklyanin
relation at `(3 * a, 3 * b, c)`. -/
theorem freeLeftDeriv_threeGenSuperpotentialScaled_one (a b c : R) :
    freeLeftDeriv R (1 : Fin 3) (threeGenSuperpotentialScaled R a b c) =
      (3 * a) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) +
        (3 * b) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) + c • FreeAlgebra.ι R 1 ^ 2 := by
  rw [threeGenSuperpotentialScaled_def]; simp [map_add, map_smul]

/-- The `z`-truncation derivative of `threeGenSuperpotentialScaled` recovers the third Sklyanin
relation at `(3 * a, 3 * b, c)`. -/
theorem freeLeftDeriv_threeGenSuperpotentialScaled_two (a b c : R) :
    freeLeftDeriv R (2 : Fin 3) (threeGenSuperpotentialScaled R a b c) =
      (3 * a) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) +
        (3 * b) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) + c • FreeAlgebra.ι R 2 ^ 2 := by
  rw [threeGenSuperpotentialScaled_def]; simp [map_add, map_smul]

/-- When `3` is invertible in `R`, the left-truncation derivatives of
`threeGenSuperpotential R a b (3 * c)` recover the exact defining relations of
`ThreeGenAlgebra R a b c`. -/
theorem freeLeftDeriv_threeGenSuperpotential [Invertible (3 : R)] (a b c : R) :
    freeLeftDeriv R (0 : Fin 3) (threeGenSuperpotential R a b (3 * c)) =
        a • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) +
          b • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) + c • FreeAlgebra.ι R 0 ^ 2 ∧
      freeLeftDeriv R (1 : Fin 3) (threeGenSuperpotential R a b (3 * c)) =
        a • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) +
          b • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) + c • FreeAlgebra.ι R 1 ^ 2 ∧
      freeLeftDeriv R (2 : Fin 3) (threeGenSuperpotential R a b (3 * c)) =
        a • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) +
          b • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) + c • FreeAlgebra.ι R 2 ^ 2 := by
  have h3 : ⅟(3 : R) * (3 * c) = c := by rw [← mul_assoc, invOf_mul_self, one_mul]
  refine ⟨?_, ?_, ?_⟩ <;> rw [threeGenSuperpotential_def, h3] <;> simp [map_add, map_smul]

end ThreeGenSuperpotential

/-! ### 6. Multilinear point-module relation matrix and Sklyanin cubic locus -/

section ThreeGenPointLocus

/-- Universal second weight vector `p₁ = (b, a, c)` of a width-`3` Sklyanin point module. -/
def threeGenPointWitness₁ {R : Type*} (a b c : R) : Fin 3 → R := ![b, a, c]

@[simp, grind =] theorem threeGenPointWitness₁_apply {R : Type*} (a b c : R) (i : Fin 3) :
    threeGenPointWitness₁ a b c i = ![b, a, c] i := rfl

variable {R : Type*} [CommRing R]

/-- The `3 × 3` multilinearized Sklyanin relation matrix `M_{a, b, c}(p)` for `p = (x, y, z)`. -/
def threeGenPointMatrix (a b c : R) (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => c * p 0 | 0, 1 => a * p 2 | 0, 2 => b * p 1
    | 1, 0 => b * p 2 | 1, 1 => c * p 1 | 1, 2 => a * p 0
    | 2, 0 => a * p 1 | 2, 1 => b * p 0 | 2, 2 => c * p 2

theorem threeGenPointMatrix_def (a b c : R) (p : Fin 3 → R) (i j : Fin 3) :
    threeGenPointMatrix a b c p i j = match i, j with
      | 0, 0 => c * p 0 | 0, 1 => a * p 2 | 0, 2 => b * p 1
      | 1, 0 => b * p 2 | 1, 1 => c * p 1 | 1, 2 => a * p 0
      | 2, 0 => a * p 1 | 2, 1 => b * p 0 | 2, 2 => c * p 2 := rfl

@[simp, grind =] theorem threeGenPointMatrix_mulVec_zero (a b c : R) (p q : Fin 3 → R) :
    (threeGenPointMatrix a b c p).mulVec q 0 =
      a * q 1 * p 2 + b * q 2 * p 1 + c * q 0 * p 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, threeGenPointMatrix_def]; ring

@[simp, grind =] theorem threeGenPointMatrix_mulVec_one (a b c : R) (p q : Fin 3 → R) :
    (threeGenPointMatrix a b c p).mulVec q 1 =
      a * q 2 * p 0 + b * q 0 * p 2 + c * q 1 * p 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, threeGenPointMatrix_def]; ring

@[simp, grind =] theorem threeGenPointMatrix_mulVec_two (a b c : R) (p q : Fin 3 → R) :
    (threeGenPointMatrix a b c p).mulVec q 2 =
      a * q 0 * p 1 + b * q 1 * p 0 + c * q 2 * p 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, threeGenPointMatrix_def]; ring

/-- `M_{a, b, c}(p) * q = 0` holds if and only if the pair `(p, q)` satisfies the three
multilinearized quadratic Sklyanin relations. -/
@[simp, grind =] theorem threeGenPointMatrix_mulVec_eq_zero_iff (a b c : R) (p q : Fin 3 → R) :
    (threeGenPointMatrix a b c p).mulVec q = 0 ↔
      (a * q 1 * p 2 + b * q 2 * p 1 + c * q 0 * p 0 = 0) ∧
      (a * q 2 * p 0 + b * q 0 * p 2 + c * q 1 * p 1 = 0) ∧
      (a * q 0 * p 1 + b * q 1 * p 0 + c * q 2 * p 2 = 0) := by
  constructor
  · intro h
    exact ⟨by simpa only [threeGenPointMatrix_mulVec_zero, Pi.zero_apply] using congrFun h 0,
      by simpa only [threeGenPointMatrix_mulVec_one, Pi.zero_apply] using congrFun h 1,
      by simpa only [threeGenPointMatrix_mulVec_two, Pi.zero_apply] using congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i
    · exact (threeGenPointMatrix_mulVec_zero a b c p q).trans h0
    · exact (threeGenPointMatrix_mulVec_one a b c p q).trans h1
    · exact (threeGenPointMatrix_mulVec_two a b c p q).trans h2

/-- The cubic homogeneous form defining the Sklyanin elliptic-curve locus in `ℙ²`:
`(a ^ 3 + b ^ 3 + c ^ 3) * (p 0 * p 1 * p 2) - a * b * c * (p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3)`. -/
def threeGenCubicForm (a b c : R) (p : Fin 3 → R) : R :=
  (a ^ 3 + b ^ 3 + c ^ 3) * (p 0 * p 1 * p 2) - a * b * c * (p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3)

theorem threeGenCubicForm_def (a b c : R) (p : Fin 3 → R) :
    threeGenCubicForm a b c p =
      (a ^ 3 + b ^ 3 + c ^ 3) * (p 0 * p 1 * p 2) - a * b * c * (p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3) :=
  rfl

@[simp, grind =] theorem threeGenCubicForm_smul (a b c s : R) (p : Fin 3 → R) :
    threeGenCubicForm a b c (s • p) = s ^ 3 * threeGenCubicForm a b c p := by
  simp only [threeGenCubicForm_def, Pi.smul_apply, smul_eq_mul]; ring

/-- The determinant of `threeGenPointMatrix a b c p` equals `threeGenCubicForm a b c p`. -/
theorem det_threeGenPointMatrix (a b c : R) (p : Fin 3 → R) :
    (threeGenPointMatrix a b c p).det = threeGenCubicForm a b c p := by
  rw [Matrix.det_fin_three, threeGenCubicForm_def]; simp only [threeGenPointMatrix_def]; ring

/-- Universal first weight vector `p₀ = (1, -1, 0)` of a width-`3` Sklyanin point module. -/
def threeGenPointWitness₀ : Fin 3 → R := ![1, -1, 0]

@[simp, grind =] theorem threeGenPointWitness₀_apply (i : Fin 3) :
    (threeGenPointWitness₀ : Fin 3 → R) i = ![1, -1, 0] i := rfl

/-- The weight pair `(p₀, p₁) = ((1, -1, 0), (b, a, c))` annihilates all three multilinearized
Sklyanin relations unconditionally for all parameters `(a, b, c)` over every commutative
ring `R`. -/
theorem threeGenPointMatrix_mulVec_witness (a b c : R) :
    (threeGenPointMatrix a b c threeGenPointWitness₀).mulVec (threeGenPointWitness₁ a b c) = 0 := by
  rw [threeGenPointMatrix_mulVec_eq_zero_iff]
  simp only [threeGenPointWitness₀_apply, threeGenPointWitness₁_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact ⟨by ring, by ring, by ring⟩

/-- The first weight vector `p₀ = (1, -1, 0)` always lies on the Sklyanin cubic locus
`threeGenCubicForm a b c p₀ = 0`, unconditionally for all `(a, b, c)`. -/
theorem threeGenCubicForm_witness₀ (a b c : R) :
    threeGenCubicForm a b c threeGenPointWitness₀ = 0 := by
  simp only [threeGenCubicForm_def, threeGenPointWitness₀_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

end ThreeGenPointLocus

/-! ### 7. Specializations, noncommutativity, and `[Nontrivial]` witnesses -/

section ThreeGenWitnesses

variable {R : Type*} [CommRing R]

/-- At `(a, b, c) = (1, -1, 0)`, every pair of canonical generators commutes, so
`ThreeGenAlgebra R 1 (-1) 0` is commutative. -/
theorem threeGenCommPoly_mul_comm (u v : ThreeGenAlgebra R 1 (-1) 0) : u * v = v * u := by
  have hrel : ∀ {p q r : ThreeGenAlgebra R 1 (-1) 0},
      (1 : R) • (p * q) + (-1 : R) • (q * p) + (0 : R) • r ^ 2 = 0 → Commute p q := by
    intro p q r h; simp only [one_smul, neg_smul, zero_smul, add_zero] at h
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
  have hxy : Commute (threeGenX : ThreeGenAlgebra R 1 (-1) 0) threeGenY := hrel threeGen_rel_z
  have hyz : Commute (threeGenY : ThreeGenAlgebra R 1 (-1) 0) threeGenZ := hrel threeGen_rel_x
  have hzx : Commute (threeGenZ : ThreeGenAlgebra R 1 (-1) 0) threeGenX := hrel threeGen_rel_y
  have hgen : ∀ i j : Fin 3,
      Commute (threeGenGen (R := R) (a := 1) (b := -1) (c := 0) i) (threeGenGen j) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      first | exact Commute.refl _ | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm |
        exact hzx | exact hzx.symm
  have hcomm_gen : ∀ (w : ThreeGenAlgebra R 1 (-1) 0) (j : Fin 3), Commute w (threeGenGen j) :=
    fun w j ↦ threeGen_induction (P := fun x ↦ Commute x (threeGenGen j))
      (fun r ↦ _root_.Algebra.commutes r _) (fun i ↦ hgen i j)
      (fun _ _ hx hy ↦ hx.add_left hy) (fun _ _ hx hy ↦ hx.mul_left hy) w
  exact (threeGen_induction (P := fun x ↦ Commute x u) (fun r ↦ _root_.Algebra.commutes r u)
    (fun j ↦ (hcomm_gen u j).symm) (fun _ _ hx hy ↦ hx.add_left hy)
    (fun _ _ hx hy ↦ hx.mul_left hy) v).symm.eq

variable (R)

/-- At `(a, b, c) = (1, -1, 0)`, the three-generator Sklyanin algebra is canonically isomorphic
to the commutative polynomial ring `MvPolynomial (Fin 3) R`. -/
noncomputable def threeGenCommPolyEquiv :
    ThreeGenAlgebra R 1 (-1) 0 ≃ₐ[R] MvPolynomial (Fin 3) R :=
  let hcomm : CommRing (ThreeGenAlgebra R 1 (-1) 0) :=
    { (inferInstance : Ring (ThreeGenAlgebra R 1 (-1) 0)) with
      mul_comm := threeGenCommPoly_mul_comm }
  let bwd : MvPolynomial (Fin 3) R →ₐ[R] ThreeGenAlgebra R 1 (-1) 0 :=
    @MvPolynomial.aeval R (ThreeGenAlgebra R 1 (-1) 0) (Fin 3) _ hcomm.toCommSemiring _
      (threeGenGen (R := R) (a := 1) (b := -1) (c := 0))
  have hbwd : ∀ i : Fin 3, bwd (MvPolynomial.X i) = threeGenGen i :=
    @MvPolynomial.aeval_X R (ThreeGenAlgebra R 1 (-1) 0) (Fin 3) _ hcomm.toCommSemiring _ _
  AlgEquiv.ofAlgHom
    (threeGenLiftAlgHom MvPolynomial.X (by
      rw [threeGenSatisfiesRelations_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [mul_comm]))
    bwd
    (MvPolynomial.algHom_ext fun i ↦ by
      change threeGenLiftAlgHom MvPolynomial.X _ (bwd (MvPolynomial.X i)) = MvPolynomial.X i
      rw [hbwd i, threeGenLiftAlgHom_gen])
    (threeGenAlgHom_ext fun i ↦ by
      change bwd (threeGenLiftAlgHom MvPolynomial.X _ (threeGenGen i)) = threeGenGen i
      rw [threeGenLiftAlgHom_gen, hbwd i])

/-- At `(a, b, c) = (1, 1, 0)`, the three-generator Sklyanin algebra admits a canonical
representation into the Hamilton quaternion algebra `Quaternion R` sending
`(x, y, z) ↦ (i, j, k)`. -/
def threeGenAnticommQuaternionRep : ThreeGenAlgebra R 1 1 0 →ₐ[R] Quaternion R :=
  threeGenLiftAlgHom ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] (by
    rw [threeGenSatisfiesRelations_iff]; refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp)

variable {R}

@[simp, grind =] theorem threeGenCommPolyEquiv_gen (i : Fin 3) :
    threeGenCommPolyEquiv R (threeGenGen i) = MvPolynomial.X i := threeGenLiftAlgHom_gen _ _ i

@[simp, grind =] theorem threeGenCommPolyEquiv_symm_X (i : Fin 3) :
    (threeGenCommPolyEquiv R).symm (MvPolynomial.X i) = threeGenGen i :=
  (threeGenCommPolyEquiv R).injective (by simp)

@[simp, grind =] theorem threeGenAnticommQuaternionRep_x :
    threeGenAnticommQuaternionRep R threeGenX = ⟨0, 1, 0, 0⟩ := threeGenLiftAlgHom_x _ _

@[simp, grind =] theorem threeGenAnticommQuaternionRep_y :
    threeGenAnticommQuaternionRep R threeGenY = ⟨0, 0, 1, 0⟩ := threeGenLiftAlgHom_y _ _

@[simp, grind =] theorem threeGenAnticommQuaternionRep_z :
    threeGenAnticommQuaternionRep R threeGenZ = ⟨0, 0, 0, 1⟩ := threeGenLiftAlgHom_z _ _

/-- At `(a, b, c) = (1, 1, 0)`, `ThreeGenAlgebra R 1 1 0` is noncommutative whenever `(2 : R) ≠ 0`:
the generators `x` and `y` do not commute. -/
theorem not_commute_threeGenX_threeGenY_anticomm (h2 : (2 : R) ≠ 0) :
    ¬ Commute (threeGenX : ThreeGenAlgebra R 1 1 0) threeGenY := by
  intro hc
  have hq := congrArg (fun u ↦ (threeGenAnticommQuaternionRep R u).imK) hc.eq
  simp only [map_mul, threeGenAnticommQuaternionRep_x, threeGenAnticommQuaternionRep_y] at hq
  have h1 : (1 : R) = -1 := by simpa using hq
  apply h2; rw [← one_add_one_eq_two]; linear_combination h1

/-- Concrete rational witness on `ThreeGenAlgebra ℚ 1 2 3`: nontriviality, the exact Sklyanin
cubic determinant at `(1, 1, 1)` (showing non-vanishing off the cubic locus), and vanishing on the
width-`3` point-module weight pair `((1, -1, 0), (2, 1, 3))`. -/
theorem threeGen_rat_witness :
    Nontrivial (ThreeGenAlgebra ℚ 1 2 3) ∧
      (threeGenPointMatrix (1 : ℚ) 2 3 ![1, 1, 1]).det = 18 ∧
      threeGenCubicForm (1 : ℚ) 2 3 ![1, 1, 1] ≠ 0 ∧
      (threeGenPointMatrix (1 : ℚ) 2 3 threeGenPointWitness₀).mulVec
        (threeGenPointWitness₁ 1 2 3) = 0 :=
  ⟨inferInstance, by rw [det_threeGenPointMatrix, threeGenCubicForm_def]; norm_num,
    by rw [threeGenCubicForm_def]; norm_num, threeGenPointMatrix_mulVec_witness 1 2 3⟩

end ThreeGenWitnesses

end Sklyanin
