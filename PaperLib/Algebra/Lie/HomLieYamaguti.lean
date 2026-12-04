module

public import PaperLib.Algebra.HomLie.Basic
public import PaperLib.Algebra.Lie.LieYamaguti.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Hom-Lie-Yamaguti Algebras, Representations, and (2,3)-Cocycles

This module formalizes Hom-Lie-Yamaguti algebras, their representations, semidirect
products, and `(2,3)`-cocycles over a commutative ring `R`, together with canonical
constructions from ordinary Lie-Yamaguti algebras and multiplicative Hom-Lie algebras.

## Main Definitions

* `PaperLib.Algebra.Lie.HomLieRepresentation`: Representations `(V, ρ, β)` of a
  `HomLieAlgebra R A`.
* `PaperLib.Algebra.Lie.IsHomLieTwoCocycle`: Hom-Lie `2`-cocycles with values in a
  representation.
* `PaperLib.Algebra.Lie.HomLieYamaguti`: Hom-Lie-Yamaguti algebras `(A, [·,·], {·,·,·}, α)`.
* `PaperLib.Algebra.Lie.HomLieYamaguti.ofLieYamaguti`: Embedding of a `LieYamagutiAlgebra R A`
  with identity twist.
* `PaperLib.Algebra.Lie.HomLieYamaguti.ofMultiplicativeHomLie`: Multiplicative Hom-Lie-Yamaguti
  algebra induced by a multiplicative `HomLieAlgebra R A` via `{x, y, z} = [[x, y], α(z)]`.
* `PaperLib.Algebra.Lie.HomLieYamaguti.twistByMorphism`: Yau-type twist of an untwisted
  Hom-Lie-Yamaguti algebra by an endomorphism.
* `PaperLib.Algebra.Lie.HomLieYamagutiRepresentation`: Representations `(V, ρ, θ, β)` of a
  Hom-Lie-Yamaguti algebra, their derived operators `dOp`, and the constructor
  `PaperLib.Algebra.Lie.HomLieYamagutiRepresentation.ofMultiplicative`.
* `PaperLib.Algebra.Lie.HomLieYamaguti.adjointRep`: Adjoint representation of a multiplicative
  Hom-Lie-Yamaguti algebra.
* `PaperLib.Algebra.Lie.HomLieYamaguti.semidirectProduct`: Semidirect product on `A × V`.
* `PaperLib.Algebra.Lie.HomLieYamaguti.IsTwoThreeCocycle`: `(2,3)`-cocycles `(F, G)`.

## Main Results

* `PaperLib.Algebra.Lie.HomLieYamagutiRepresentation.D_leibniz_of_multiplicative`: Automatic
  derivation of `D_leibniz` for representations of multiplicative Hom-Lie-Yamaguti algebras.
* `PaperLib.Algebra.Lie.HomLieYamaguti.semidirectProduct_iff`: Characterization of
  representations via multiplicative semidirect products on `A × V`.
* `PaperLib.Algebra.Lie.HomLieYamaguti.repOfMultiplicativeHomLie`: Induced representation of
  `ofMultiplicativeHomLie H` from any `HomLieRepresentation H V`.
* `PaperLib.Algebra.Lie.HomLieYamaguti.isTwoThreeCocycle_of_homLie`: Construction of a
  `(2,3)`-cocycle `(F, G_{ρ,F})` from an equivariant Hom-Lie `2`-cocycle `F`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Algebra.Lie

universe u v w z

/-! ### Hom-Lie Representations and 2-Cocycles -/

/-- A representation `(V, ρ, β)` of a Hom-Lie algebra `H`. -/
structure HomLieRepresentation {R : Type u} {A : Type v}
    [CommRing R] [AddCommGroup A] [Module R A]
    (H : HomLieAlgebra R A) (V : Type w) [AddCommGroup V] [Module R V] where
  /-- The action map `ρ : A →ₗ[R] End_R(V)`. -/
  rho : A →ₗ[R] Module.End R V
  /-- The twisting endomorphism `β : End_R(V)`. -/
  twist : Module.End R V
  /-- Equivariance of `ρ` with respect to the twists: `ρ(α(x)) ∘ β = β ∘ ρ(x)`. -/
  rho_twist : ∀ x, rho (H.twist x) ∘ₗ twist = twist ∘ₗ rho x
  /-- Bracket compatibility: `ρ([x, y]) ∘ β = ρ(α(x)) ∘ ρ(y) - ρ(α(y)) ∘ ρ(x)`. -/
  rho_bracket : ∀ x y,
    rho (H.bracket x y) ∘ₗ twist = rho (H.twist x) ∘ₗ rho y - rho (H.twist y) ∘ₗ rho x

section HomLieCocycle

variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- A Hom-Lie `2`-cocycle `F : A →ₗ[R] A →ₗ[R] V` with values in a representation `M`. -/
def IsHomLieTwoCocycle (H : HomLieAlgebra R A) (M : HomLieRepresentation H V)
    (F : A →ₗ[R] A →ₗ[R] V) : Prop :=
  (∀ x, F x x = 0) ∧
  ∀ x y z,
    M.rho (H.twist x) (F y z) + F (H.twist x) (H.bracket y z) +
    M.rho (H.twist y) (F z x) + F (H.twist y) (H.bracket z x) +
    M.rho (H.twist z) (F x y) + F (H.twist z) (H.bracket x y) = 0

/-- Characterization of `IsHomLieTwoCocycle`. -/
theorem isHomLieTwoCocycle_iff (H : HomLieAlgebra R A) (M : HomLieRepresentation H V)
    (F : A →ₗ[R] A →ₗ[R] V) :
    IsHomLieTwoCocycle H M F ↔
      (∀ x, F x x = 0) ∧
      ∀ x y z,
        M.rho (H.twist x) (F y z) + F (H.twist x) (H.bracket y z) +
        M.rho (H.twist y) (F z x) + F (H.twist y) (H.bracket z x) +
        M.rho (H.twist z) (F x y) + F (H.twist z) (H.bracket x y) = 0 := by rfl

private theorem bilinear_antisymm {F : A →ₗ[R] A →ₗ[R] V} (hF : ∀ x, F x x = 0) (x y : A) :
    F x y = -F y x := by
  have h := hF (x + y)
  simp only [map_add, LinearMap.add_apply, hF, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem homLie_jacobi_left (H : HomLieAlgebra R A) (x y z : A) :
    H.bracket (H.bracket x y) (H.twist z) +
    H.bracket (H.bracket y z) (H.twist x) +
    H.bracket (H.bracket z x) (H.twist y) = 0 := by
  have h0 := H.hom_jacobi z x y
  rw [H.bracket_skew (H.twist z) (H.bracket x y), H.bracket_skew (H.twist x) (H.bracket y z),
    H.bracket_skew (H.twist y) (H.bracket z x)] at h0
  simpa only [neg_add, neg_neg, neg_zero] using congrArg Neg.neg h0

end HomLieCocycle

/-! ### Hom-Lie-Yamaguti Algebras and Morphisms -/

/-- A Hom-Lie-Yamaguti algebra `(A, [·,·], {·,·,·}, α)` over a commutative ring `R`. -/
structure HomLieYamaguti (R : Type u) (A : Type v)
    [CommRing R] [AddCommGroup A] [Module R A] where
  /-- The binary bracket `[·,·]`. -/
  bracket : A →ₗ[R] A →ₗ[R] A
  /-- The ternary bracket `{·,·,·}`. -/
  ternary : A →ₗ[R] A →ₗ[R] A →ₗ[R] A
  /-- The twisting endomorphism `α`. -/
  twist : A →ₗ[R] A
  /-- Alternativity of the binary bracket: `[x, x] = 0`. -/
  bracket_self : ∀ x, bracket x x = 0
  /-- Alternativity in the first two arguments of the ternary bracket: `{x, x, z} = 0`. -/
  ternary_self : ∀ x z, ternary x x z = 0
  /-- Mixed Hom-Jacobi identity linking binary and ternary brackets. -/
  jacobi_ternary : ∀ x y z,
    bracket (bracket x y) (twist z) + bracket (bracket y z) (twist x) +
    bracket (bracket z x) (twist y) + ternary x y z + ternary y z x + ternary z x y = 0
  /-- Cyclic compatibility between binary and ternary brackets. -/
  ternary_bracket_cyclic : ∀ x y z w,
    ternary (bracket x y) (twist z) (twist w) + ternary (bracket y z) (twist x) (twist w) +
    ternary (bracket z x) (twist y) (twist w) = 0
  /-- Derivation-like identity of `{α(x), α(y), ·}` over `[z, w]`. -/
  ternary_twist_bracket : ∀ x y z w,
    ternary (twist x) (twist y) (bracket z w) =
      bracket (ternary x y z) ((twist ∘ₗ twist) w) +
      bracket ((twist ∘ₗ twist) z) (ternary x y w)
  /-- Fundamental Leibniz identity for `{α²(x), α²(y), {z, w, t}}`. -/
  ternary_leibniz : ∀ x y z w t,
    ternary ((twist ∘ₗ twist) x) ((twist ∘ₗ twist) y) (ternary z w t) =
      ternary (ternary x y z) ((twist ∘ₗ twist) w) ((twist ∘ₗ twist) t) +
      ternary ((twist ∘ₗ twist) z) (ternary x y w) ((twist ∘ₗ twist) t) +
      ternary ((twist ∘ₗ twist) z) ((twist ∘ₗ twist) w) (ternary x y t)

/-- A Hom-Lie-Yamaguti algebra is multiplicative if `α` preserves both brackets. -/
class HomLieYamaguti.IsMultiplicative {R : Type u} {A : Type v}
    [CommRing R] [AddCommGroup A] [Module R A] (L : HomLieYamaguti R A) : Prop where
  /-- Compatibility of `α` with the binary bracket. -/
  map_bracket' : ∀ x y, L.twist (L.bracket x y) = L.bracket (L.twist x) (L.twist y)
  /-- Compatibility of `α` with the ternary bracket. -/
  map_ternary' : ∀ x y z,
    L.twist (L.ternary x y z) = L.ternary (L.twist x) (L.twist y) (L.twist z)

/-- A morphism of Hom-Lie-Yamaguti algebras. -/
structure HomLieYamagutiMorphism {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (L₁ : HomLieYamaguti R A) (L₂ : HomLieYamaguti R B) where
  /-- The underlying `R`-linear map. -/
  toLinearMap : A →ₗ[R] B
  /-- Compatibility with the twisting maps. -/
  map_twist : ∀ x, toLinearMap (L₁.twist x) = L₂.twist (toLinearMap x)
  /-- Compatibility with the binary brackets. -/
  map_bracket : ∀ x y,
    toLinearMap (L₁.bracket x y) = L₂.bracket (toLinearMap x) (toLinearMap y)
  /-- Compatibility with the ternary brackets. -/
  map_ternary : ∀ x y z,
    toLinearMap (L₁.ternary x y z) =
      L₂.ternary (toLinearMap x) (toLinearMap y) (toLinearMap z)

section HomLieYamagutiBasic

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Alternativity of the binary bracket in a Hom-Lie-Yamaguti algebra. -/
@[simp] theorem HomLieYamaguti.bracket_self_apply (L : HomLieYamaguti R A) (x : A) :
    L.bracket x x = 0 := L.bracket_self x

/-- Skew-symmetry of the binary bracket in a Hom-Lie-Yamaguti algebra. -/
theorem HomLieYamaguti.bracket_antisymm (L : HomLieYamaguti R A) (x y : A) :
    L.bracket x y = -L.bracket y x := bilinear_antisymm L.bracket_self x y

/-- Alternativity in the first two arguments of the ternary bracket. -/
@[simp] theorem HomLieYamaguti.ternary_self_apply (L : HomLieYamaguti R A) (x z : A) :
    L.ternary x x z = 0 := L.ternary_self x z

/-- Skew-symmetry in the first two arguments of the ternary bracket. -/
theorem HomLieYamaguti.ternary_antisymm (L : HomLieYamaguti R A) (x y z : A) :
    L.ternary x y z = -L.ternary y x z := by
  have h := L.ternary_self (x + y) z
  simp only [map_add, LinearMap.add_apply, L.ternary_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Characterization of `HomLieYamaguti.IsMultiplicative`. -/
theorem HomLieYamaguti.isMultiplicative_iff (L : HomLieYamaguti R A) :
    L.IsMultiplicative ↔
      (∀ x y, L.twist (L.bracket x y) = L.bracket (L.twist x) (L.twist y)) ∧
      (∀ x y z, L.twist (L.ternary x y z) = L.ternary (L.twist x) (L.twist y) (L.twist z)) :=
  ⟨fun h => ⟨h.map_bracket', h.map_ternary'⟩, fun ⟨hb, ht⟩ => ⟨hb, ht⟩⟩

/-- Multiplicativity of the twist with respect to the binary bracket. -/
@[simp] theorem HomLieYamaguti.IsMultiplicative.map_bracket {L : HomLieYamaguti R A}
    [L.IsMultiplicative] (x y : A) :
    L.twist (L.bracket x y) = L.bracket (L.twist x) (L.twist y) :=
  IsMultiplicative.map_bracket' x y

/-- Multiplicativity of the twist with respect to the ternary bracket. -/
@[simp] theorem HomLieYamaguti.IsMultiplicative.map_ternary {L : HomLieYamaguti R A}
    [L.IsMultiplicative] (x y z : A) :
    L.twist (L.ternary x y z) = L.ternary (L.twist x) (L.twist y) (L.twist z) :=
  IsMultiplicative.map_ternary' x y z

end HomLieYamagutiBasic

/-! ### Canonical Constructions of Hom-Lie-Yamaguti Algebras -/

/-- Every ordinary `LieYamagutiAlgebra R A` embeds into `HomLieYamaguti R A` with identity
twisting endomorphism. -/
def HomLieYamaguti.ofLieYamaguti (R : Type u) (A : Type v)
    [CommRing R] [AddCommGroup A] [Module R A] [LieYamagutiAlgebra R A] :
    HomLieYamaguti R A where
  bracket := LieYamagutiAlgebra.bracket (R := R)
  ternary := LieYamagutiAlgebra.triple (R := R)
  twist := LinearMap.id
  bracket_self := LieYamagutiAlgebra.bracket_self (R := R)
  ternary_self := LieYamagutiAlgebra.triple_self (R := R)
  jacobi_ternary := LieYamagutiAlgebra.cyclic_bracket_triple (R := R)
  ternary_bracket_cyclic := LieYamagutiAlgebra.cyclic_triple_bracket (R := R)
  ternary_twist_bracket := LieYamagutiAlgebra.triple_bracket (R := R)
  ternary_leibniz := LieYamagutiAlgebra.triple_triple (R := R)

section HomLieYamagutiConstructions

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Binary bracket of `HomLieYamaguti.ofLieYamaguti`. -/
@[simp] theorem HomLieYamaguti.ofLieYamaguti_bracket [LieYamagutiAlgebra R A] :
    (HomLieYamaguti.ofLieYamaguti R A).bracket = LieYamagutiAlgebra.bracket (R := R) := by rfl

/-- Ternary bracket of `HomLieYamaguti.ofLieYamaguti`. -/
@[simp] theorem HomLieYamaguti.ofLieYamaguti_ternary [LieYamagutiAlgebra R A] :
    (HomLieYamaguti.ofLieYamaguti R A).ternary = LieYamagutiAlgebra.triple (R := R) := by rfl

/-- Twisting map of `HomLieYamaguti.ofLieYamaguti`. -/
@[simp] theorem HomLieYamaguti.ofLieYamaguti_twist [LieYamagutiAlgebra R A] :
    (HomLieYamaguti.ofLieYamaguti R A).twist = LinearMap.id := by rfl

/-- Every embedded ordinary Lie-Yamaguti algebra is multiplicative. -/
instance HomLieYamaguti.instIsMultiplicativeOfLieYamaguti [LieYamagutiAlgebra R A] :
    (HomLieYamaguti.ofLieYamaguti R A).IsMultiplicative where
  map_bracket' _ _ := by rfl
  map_ternary' _ _ _ := by rfl

private def inducedHomLieTernary (H : HomLieAlgebra R A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y =>
        { toFun := fun z => H.bracket (H.bracket x y) (H.twist z)
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      map_add' := fun _ _ => by ext z; simp
      map_smul' := fun _ _ => by ext z; simp }
  map_add' _ _ := by ext y z; simp
  map_smul' _ _ := by ext y z; simp

private theorem homLie_derivation_step (H : HomLieAlgebra R A) (a b c : A) :
    H.bracket (H.twist a) (H.bracket b c) =
      H.bracket (H.bracket a b) (H.twist c) + H.bracket (H.twist b) (H.bracket a c) := by
  have h0 := H.hom_jacobi a b c
  rw [H.bracket_skew c a, map_neg, H.bracket_skew (H.twist c) (H.bracket a b)] at h0
  exact eq_of_sub_eq_zero (by rw [← h0]; abel)

/-- Every multiplicative Hom-Lie algebra `(A, [·,·], α)` over a ring in which `2` is
invertible induces a multiplicative Hom-Lie-Yamaguti algebra with ternary bracket
`{x, y, z} = [[x, y], α(z)]`. -/
def HomLieYamaguti.ofMultiplicativeHomLie (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] : HomLieYamaguti R A where
  bracket := H.bracket
  ternary := inducedHomLieTernary H
  twist := H.twist
  bracket_self := H.bracket_self
  ternary_self x z := by
    dsimp only [inducedHomLieTernary, LinearMap.coe_mk, AddHom.coe_mk]
    rw [H.bracket_self x, map_zero, LinearMap.zero_apply]
  jacobi_ternary x y z := by
    dsimp only [inducedHomLieTernary, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum := congrArg (fun a => a + a) (homLie_jacobi_left H x y z)
    simp only [add_zero] at hsum; rw [← hsum]; abel
  ternary_bracket_cyclic x y z w := by
    dsimp only [inducedHomLieTernary, LinearMap.coe_mk, AddHom.coe_mk]
    have hlin := congrArg (fun a => H.bracket a (H.twist (H.twist w))) (homLie_jacobi_left H x y z)
    simpa only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using hlin
  ternary_twist_bracket x y z w := by
    dsimp only [inducedHomLieTernary, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [← HomLieAlgebra.IsMultiplicative.map_bracket,
      HomLieAlgebra.IsMultiplicative.map_bracket z w]
    exact homLie_derivation_step H (H.bracket x y) (H.twist z) (H.twist w)
  ternary_leibniz x y z w t := by
    dsimp only [inducedHomLieTernary, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    have h1 : H.bracket (H.twist (H.twist x)) (H.twist (H.twist y)) =
        H.twist (H.twist (H.bracket x y)) := by
      simp only [← HomLieAlgebra.IsMultiplicative.map_bracket]
    rw [h1, HomLieAlgebra.IsMultiplicative.map_bracket (H.bracket z w) (H.twist t)]
    have hj1 := homLie_derivation_step H (H.twist (H.bracket x y))
      (H.twist (H.bracket z w)) (H.twist (H.twist t))
    have hj2 := homLie_derivation_step H (H.bracket x y) (H.twist z) (H.twist w)
    rw [← HomLieAlgebra.IsMultiplicative.map_bracket z w] at hj2
    have htw := congrArg (fun a => H.bracket a (H.twist (H.twist (H.twist t)))) hj2
    simp only [map_add, LinearMap.add_apply] at htw
    have htw3 : H.bracket (H.twist (H.twist (H.bracket z w)))
        (H.bracket (H.twist (H.bracket x y)) (H.twist (H.twist t))) =
        H.bracket (H.bracket (H.twist (H.twist z)) (H.twist (H.twist w)))
          (H.twist (H.bracket (H.bracket x y) (H.twist t))) := by
      simp only [HomLieAlgebra.IsMultiplicative.map_bracket]
    rw [hj1, htw, htw3]

/-- Binary bracket of `HomLieYamaguti.ofMultiplicativeHomLie`. -/
@[simp] theorem HomLieYamaguti.ofMultiplicativeHomLie_bracket (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] :
    (HomLieYamaguti.ofMultiplicativeHomLie H).bracket = H.bracket := by rfl

/-- Ternary bracket of `HomLieYamaguti.ofMultiplicativeHomLie`. -/
@[simp] theorem HomLieYamaguti.ofMultiplicativeHomLie_ternary_apply (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] (x y z : A) :
    (HomLieYamaguti.ofMultiplicativeHomLie H).ternary x y z =
      H.bracket (H.bracket x y) (H.twist z) := by rfl

/-- Twisting map of `HomLieYamaguti.ofMultiplicativeHomLie`. -/
@[simp] theorem HomLieYamaguti.ofMultiplicativeHomLie_twist (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] :
    (HomLieYamaguti.ofMultiplicativeHomLie H).twist = H.twist := by rfl

/-- `HomLieYamaguti.ofMultiplicativeHomLie H` is multiplicative. -/
instance HomLieYamaguti.instIsMultiplicativeOfMultiplicativeHomLie (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] :
    (HomLieYamaguti.ofMultiplicativeHomLie H).IsMultiplicative where
  map_bracket' := HomLieAlgebra.IsMultiplicative.map_bracket
  map_ternary' x y z := by
    simp only [ofMultiplicativeHomLie_twist, ofMultiplicativeHomLie_ternary_apply,
      HomLieAlgebra.IsMultiplicative.map_bracket]

private def twistedBracket (L : HomLieYamaguti R A) (φ : HomLieYamagutiMorphism L L) :
    A →ₗ[R] A →ₗ[R] A where
  toFun x := φ.toLinearMap ∘ₗ L.bracket x
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp

private def twistedTernary (L : HomLieYamaguti R A) (φ : HomLieYamagutiMorphism L L) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y => (φ.toLinearMap ∘ₗ φ.toLinearMap) ∘ₗ L.ternary x y
      map_add' := fun _ _ => by ext z; simp
      map_smul' := fun _ _ => by ext z; simp }
  map_add' _ _ := by ext y z; simp
  map_smul' _ _ := by ext y z; simp

/-- Twisting an untwisted Hom-Lie-Yamaguti algebra (`L.twist = id`) by an endomorphism `φ`
yields a multiplicative Hom-Lie-Yamaguti algebra (Yau-type twist). -/
def HomLieYamaguti.twistByMorphism (L : HomLieYamaguti R A) (hα : L.twist = LinearMap.id)
    (φ : HomLieYamagutiMorphism L L) : HomLieYamaguti R A where
  bracket := twistedBracket L φ
  ternary := twistedTernary L φ
  twist := φ.toLinearMap
  bracket_self x := by simp [twistedBracket]
  ternary_self x z := by simp [twistedTernary]
  jacobi_ternary x y z := by
    have hj := congrArg (fun a => φ.toLinearMap (φ.toLinearMap a)) (L.jacobi_ternary x y z)
    simp only [hα, LinearMap.id_apply, map_add, map_zero] at hj
    dsimp only [twistedBracket, twistedTernary, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply]
    simp only [← φ.map_bracket]; exact hj
  ternary_bracket_cyclic x y z w := by
    have hj := congrArg (fun a => φ.toLinearMap (φ.toLinearMap (φ.toLinearMap a)))
      (L.ternary_bracket_cyclic x y z w)
    simp only [hα, LinearMap.id_apply, map_add, map_zero] at hj
    dsimp only [twistedBracket, twistedTernary, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply]
    simp only [← φ.map_ternary]; exact hj
  ternary_twist_bracket x y z w := by
    have hj := congrArg (fun a => φ.toLinearMap (φ.toLinearMap (φ.toLinearMap a)))
      (L.ternary_twist_bracket x y z w)
    simp only [hα, LinearMap.comp_id, LinearMap.id_apply, map_add] at hj
    dsimp only [twistedBracket, twistedTernary, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply]
    simp only [← φ.map_bracket, ← φ.map_ternary]; exact hj
  ternary_leibniz x y z w t := by
    have hj := congrArg
      (fun a => φ.toLinearMap (φ.toLinearMap (φ.toLinearMap (φ.toLinearMap a))))
      (L.ternary_leibniz x y z w t)
    simp only [hα, LinearMap.comp_id, LinearMap.id_apply, map_add] at hj
    dsimp only [twistedTernary, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    simp only [← φ.map_ternary]; exact hj

/-- Binary bracket of `HomLieYamaguti.twistByMorphism`. -/
@[simp] theorem HomLieYamaguti.twistByMorphism_bracket_apply (L : HomLieYamaguti R A)
    (hα : L.twist = LinearMap.id) (φ : HomLieYamagutiMorphism L L) (x y : A) :
    (L.twistByMorphism hα φ).bracket x y = φ.toLinearMap (L.bracket x y) := by rfl

/-- Ternary bracket of `HomLieYamaguti.twistByMorphism`. -/
@[simp] theorem HomLieYamaguti.twistByMorphism_ternary_apply (L : HomLieYamaguti R A)
    (hα : L.twist = LinearMap.id) (φ : HomLieYamagutiMorphism L L) (x y z : A) :
    (L.twistByMorphism hα φ).ternary x y z = φ.toLinearMap (φ.toLinearMap (L.ternary x y z)) := by
  rfl

/-- Twisting map of `HomLieYamaguti.twistByMorphism`. -/
@[simp] theorem HomLieYamaguti.twistByMorphism_twist (L : HomLieYamaguti R A)
    (hα : L.twist = LinearMap.id) (φ : HomLieYamagutiMorphism L L) :
    (L.twistByMorphism hα φ).twist = φ.toLinearMap := by rfl

/-- Every Yau-twisted Hom-Lie-Yamaguti algebra is multiplicative. -/
instance HomLieYamaguti.instIsMultiplicativeTwistByMorphism (L : HomLieYamaguti R A)
    (hα : L.twist = LinearMap.id) (φ : HomLieYamagutiMorphism L L) :
    (L.twistByMorphism hα φ).IsMultiplicative where
  map_bracket' x y := by
    simp only [twistByMorphism_twist, twistByMorphism_bracket_apply, φ.map_bracket]
  map_ternary' x y z := by
    simp only [twistByMorphism_twist, twistByMorphism_ternary_apply, φ.map_ternary]

end HomLieYamagutiConstructions

/-! ### Representations of Hom-Lie-Yamaguti Algebras -/

/-- The derived operator `D(x, y)` associated to representation maps `(ρ, θ, β)`. -/
def yamagutiRepDOp {R : Type u} {A : Type v} {V : Type z}
    [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    (L : HomLieYamaguti R A) (rho : A →ₗ[R] Module.End R V)
    (theta : A →ₗ[R] A →ₗ[R] Module.End R V) (twist : Module.End R V) (x y : A) :
    Module.End R V :=
  theta y x - theta x y + rho (L.twist x) ∘ₗ rho y -
    rho (L.twist y) ∘ₗ rho x - rho (L.bracket x y) ∘ₗ twist

/-- Pointwise evaluation of `yamagutiRepDOp`. -/
@[simp] theorem yamagutiRepDOp_apply {R : Type u} {A : Type v} {V : Type z}
    [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    (L : HomLieYamaguti R A) (rho : A →ₗ[R] Module.End R V)
    (theta : A →ₗ[R] A →ₗ[R] Module.End R V) (twist : Module.End R V) (x y : A) (v : V) :
    yamagutiRepDOp L rho theta twist x y v =
      theta y x v - theta x y v + rho (L.twist x) (rho y v) -
      rho (L.twist y) (rho x v) - rho (L.bracket x y) (twist v) := by rfl

/-- A representation `(V, ρ, θ, β)` of a Hom-Lie-Yamaguti algebra `L`. -/
structure HomLieYamagutiRepresentation {R : Type u} {A : Type v}
    [CommRing R] [AddCommGroup A] [Module R A]
    (L : HomLieYamaguti R A) (V : Type z) [AddCommGroup V] [Module R V] where
  /-- The binary representation map `ρ : A →ₗ[R] End_R(V)`. -/
  rho : A →ₗ[R] Module.End R V
  /-- The ternary representation map `θ : A →ₗ[R] A →ₗ[R] End_R(V)`. -/
  theta : A →ₗ[R] A →ₗ[R] Module.End R V
  /-- The twisting endomorphism `β : End_R(V)`. -/
  twist : Module.End R V
  /-- Equivariance of `ρ`: `ρ(α(x)) ∘ β = β ∘ ρ(x)`. -/
  rho_twist : ∀ x, rho (L.twist x) ∘ₗ twist = twist ∘ₗ rho x
  /-- Equivariance of `θ`: `θ(α(x), α(y)) ∘ β = β ∘ θ(x, y)`. -/
  theta_twist : ∀ x y, theta (L.twist x) (L.twist y) ∘ₗ twist = twist ∘ₗ theta x y
  /-- Cyclic `D`-bracket identity. -/
  D_bracket_cyclic : ∀ x y z,
    yamagutiRepDOp L rho theta twist (L.bracket x y) (L.twist z) ∘ₗ twist +
    yamagutiRepDOp L rho theta twist (L.bracket y z) (L.twist x) ∘ₗ twist +
    yamagutiRepDOp L rho theta twist (L.bracket z x) (L.twist y) ∘ₗ twist = 0
  /-- Left binary-bracket compatibility for `θ`. -/
  theta_bracket_left : ∀ x y z,
    theta (L.bracket x y) (L.twist z) ∘ₗ twist =
      theta (L.twist x) (L.twist z) ∘ₗ rho y - theta (L.twist y) (L.twist z) ∘ₗ rho x
  /-- Action of `D` on `ρ`. -/
  D_rho : ∀ x y z,
    yamagutiRepDOp L rho theta twist (L.twist x) (L.twist y) ∘ₗ rho z =
      rho (L.ternary x y z) ∘ₗ (twist ∘ₗ twist) +
      rho ((L.twist ∘ₗ L.twist) z) ∘ₗ yamagutiRepDOp L rho theta twist x y
  /-- Right binary-bracket compatibility for `θ`. -/
  theta_bracket_right : ∀ x y z,
    theta (L.twist x) (L.bracket y z) ∘ₗ twist =
      rho ((L.twist ∘ₗ L.twist) y) ∘ₗ theta x z - rho ((L.twist ∘ₗ L.twist) z) ∘ₗ theta x y
  /-- Leibniz rule for `D(α²(x), α²(y)) ∘ θ(z, w)`. -/
  D_theta : ∀ x y z w,
    yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) ∘ₗ
        theta z w =
      theta (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) ∘ₗ (twist ∘ₗ twist) +
      theta ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) ∘ₗ (twist ∘ₗ twist) +
      theta ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) ∘ₗ
        yamagutiRepDOp L rho theta twist x y
  /-- Ternary action identity for `θ(α²(x), {y, z, w}) ∘ β²`. -/
  theta_ternary : ∀ x y z w,
    theta ((L.twist ∘ₗ L.twist) x) (L.ternary y z w) ∘ₗ (twist ∘ₗ twist) =
      theta ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) ∘ₗ theta x y -
      theta ((L.twist ∘ₗ L.twist) y) ((L.twist ∘ₗ L.twist) w) ∘ₗ theta x z +
      yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) y) ((L.twist ∘ₗ L.twist) z) ∘ₗ
        theta x w
  /-- Leibniz rule for `D(α²(x), α²(y)) ∘ D(z, w)`. -/
  D_leibniz : ∀ x y z w,
    yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) ∘ₗ
        yamagutiRepDOp L rho theta twist z w =
      yamagutiRepDOp L rho theta twist (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) ∘ₗ
          (twist ∘ₗ twist) +
      yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) ∘ₗ
          (twist ∘ₗ twist) +
      yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) ∘ₗ
        yamagutiRepDOp L rho theta twist x y

/-- A morphism between representations of Hom-Lie-Yamaguti algebras. -/
structure HomLieYamagutiRepMorphism {R : Type u} {A : Type v} {B : Type w}
    {V : Type z} {W : Type*}
    [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {L₁ : HomLieYamaguti R A} {L₂ : HomLieYamaguti R B}
    (M₁ : HomLieYamagutiRepresentation L₁ V) (M₂ : HomLieYamagutiRepresentation L₂ W) where
  /-- The underlying algebra morphism. -/
  phi : HomLieYamagutiMorphism L₁ L₂
  /-- The underlying module homomorphism. -/
  psi : V →ₗ[R] W
  /-- Compatibility with the representation twists. -/
  map_twist : psi ∘ₗ M₁.twist = M₂.twist ∘ₗ psi
  /-- Compatibility with the binary actions. -/
  map_rho : ∀ x, psi ∘ₗ M₁.rho x = M₂.rho (phi.toLinearMap x) ∘ₗ psi
  /-- Compatibility with the ternary actions. -/
  map_theta : ∀ x y,
    psi ∘ₗ M₁.theta x y = M₂.theta (phi.toLinearMap x) (phi.toLinearMap y) ∘ₗ psi

section HomLieYamagutiRepAPI

variable {R : Type u} {A : Type v} {V : Type z}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- The derived operator `D(x, y)` of a Hom-Lie-Yamaguti representation `M`. -/
def HomLieYamagutiRepresentation.dOp {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (x y : A) : Module.End R V :=
  yamagutiRepDOp L M.rho M.theta M.twist x y

/-- Definitional formula for `HomLieYamagutiRepresentation.dOp`. -/
theorem HomLieYamagutiRepresentation.dOp_def {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (x y : A) :
    M.dOp x y = yamagutiRepDOp L M.rho M.theta M.twist x y := by rfl

/-- Pointwise evaluation of `HomLieYamagutiRepresentation.dOp`. -/
@[simp] theorem HomLieYamagutiRepresentation.dOp_apply {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (x y : A) (v : V) :
    M.dOp x y v =
      M.theta y x v - M.theta x y v + M.rho (L.twist x) (M.rho y v) -
      M.rho (L.twist y) (M.rho x v) - M.rho (L.bracket x y) (M.twist v) := by rfl

private theorem yamagutiRepDOp_twist (L : HomLieYamaguti R A) [L.IsMultiplicative]
    (rho : A →ₗ[R] Module.End R V) (theta : A →ₗ[R] A →ₗ[R] Module.End R V)
    (twist : Module.End R V)
    (rho_twist : ∀ x, rho (L.twist x) ∘ₗ twist = twist ∘ₗ rho x)
    (theta_twist : ∀ x y, theta (L.twist x) (L.twist y) ∘ₗ twist = twist ∘ₗ theta x y)
    (x y : A) :
    yamagutiRepDOp L rho theta twist (L.twist x) (L.twist y) ∘ₗ twist =
      twist ∘ₗ yamagutiRepDOp L rho theta twist x y := by
  ext v
  have h1 := DFunLike.congr_fun (theta_twist y x) v
  have h2 := DFunLike.congr_fun (theta_twist x y) v
  have h3a := DFunLike.congr_fun (rho_twist y) v
  have h3b := DFunLike.congr_fun (rho_twist (L.twist x)) (rho y v)
  have h4a := DFunLike.congr_fun (rho_twist x) v
  have h4b := DFunLike.congr_fun (rho_twist (L.twist y)) (rho x v)
  have h5 := DFunLike.congr_fun (rho_twist (L.bracket x y)) (twist v)
  simp only [LinearMap.comp_apply] at h1 h2 h3a h3b h4a h4b h5
  simp only [LinearMap.comp_apply, yamagutiRepDOp_apply, map_sub, map_add]
  rw [← HomLieYamaguti.IsMultiplicative.map_bracket, h1, h2, h3a, h3b, h4a, h4b, h5]

/-- Equivariance of `D(x, y)` for a multiplicative Hom-Lie-Yamaguti algebra. -/
theorem HomLieYamagutiRepresentation.dOp_twist {L : HomLieYamaguti R A} [L.IsMultiplicative]
    (M : HomLieYamagutiRepresentation L V) (x y : A) :
    M.dOp (L.twist x) (L.twist y) ∘ₗ M.twist = M.twist ∘ₗ M.dOp x y :=
  yamagutiRepDOp_twist L M.rho M.theta M.twist M.rho_twist M.theta_twist x y

/-- For a multiplicative Hom-Lie-Yamaguti algebra `L`, the Leibniz identity `D_leibniz` for
the derived operator `D(x, y)` follows automatically from `rho_twist`, `theta_twist`, `D_rho`,
and `D_theta`. -/
theorem HomLieYamagutiRepresentation.D_leibniz_of_multiplicative
    (L : HomLieYamaguti R A) [L.IsMultiplicative]
    (rho : A →ₗ[R] Module.End R V) (theta : A →ₗ[R] A →ₗ[R] Module.End R V)
    (twist : Module.End R V)
    (rho_twist : ∀ x, rho (L.twist x) ∘ₗ twist = twist ∘ₗ rho x)
    (theta_twist : ∀ x y, theta (L.twist x) (L.twist y) ∘ₗ twist = twist ∘ₗ theta x y)
    (D_rho : ∀ x y z,
      yamagutiRepDOp L rho theta twist (L.twist x) (L.twist y) ∘ₗ rho z =
        rho (L.ternary x y z) ∘ₗ (twist ∘ₗ twist) +
        rho ((L.twist ∘ₗ L.twist) z) ∘ₗ yamagutiRepDOp L rho theta twist x y)
    (D_theta : ∀ x y z w,
      yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) ∘ₗ
          theta z w =
        theta (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) ∘ₗ (twist ∘ₗ twist) +
        theta ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) ∘ₗ (twist ∘ₗ twist) +
        theta ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) ∘ₗ
          yamagutiRepDOp L rho theta twist x y)
    (x y z w : A) :
    yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) ∘ₗ
        yamagutiRepDOp L rho theta twist z w =
      yamagutiRepDOp L rho theta twist (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) ∘ₗ
          (twist ∘ₗ twist) +
      yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) ∘ₗ
          (twist ∘ₗ twist) +
      yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) ∘ₗ
        yamagutiRepDOp L rho theta twist x y := by
  ext v
  have hrr : ∀ a b : A,
      yamagutiRepDOp L rho theta twist (L.twist (L.twist x)) (L.twist (L.twist y))
        (rho (L.twist a) (rho b v)) =
      rho (L.twist (L.ternary x y a)) (rho (L.twist (L.twist b)) (twist (twist v))) +
      rho (L.twist (L.twist (L.twist a))) (rho (L.ternary x y b) (twist (twist v))) +
      rho (L.twist (L.twist (L.twist a)))
        (rho (L.twist (L.twist b)) (yamagutiRepDOp L rho theta twist x y v)) := by
    intro a b
    have h1 := DFunLike.congr_fun (D_rho (L.twist x) (L.twist y) (L.twist a)) (rho b v)
    have h2 := DFunLike.congr_fun (D_rho x y b) v
    have hw1 := DFunLike.congr_fun (rho_twist b) v
    have hw2 := DFunLike.congr_fun (rho_twist (L.twist b)) (twist v)
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at h1 h2 hw1 hw2
    rw [← HomLieYamaguti.IsMultiplicative.map_ternary, ← hw1, ← hw2, h2, map_add,
      ← add_assoc] at h1
    exact h1
  have hb : yamagutiRepDOp L rho theta twist (L.twist (L.twist x)) (L.twist (L.twist y))
        (rho (L.bracket z w) (twist v)) =
      rho (L.bracket (L.ternary x y z) (L.twist (L.twist w))) (twist (twist (twist v))) +
      rho (L.bracket (L.twist (L.twist z)) (L.ternary x y w)) (twist (twist (twist v))) +
      rho (L.bracket (L.twist (L.twist z)) (L.twist (L.twist w)))
        (twist (yamagutiRepDOp L rho theta twist x y v)) := by
    have h1 := DFunLike.congr_fun (D_rho (L.twist x) (L.twist y) (L.bracket z w)) (twist v)
    have hDtw := DFunLike.congr_fun
      (yamagutiRepDOp_twist L rho theta twist rho_twist theta_twist x y) v
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at h1 hDtw
    rw [L.ternary_twist_bracket x y z w, map_add, LinearMap.add_apply, hDtw] at h1
    have hbr : L.twist (L.twist (L.bracket z w)) =
        L.bracket (L.twist (L.twist z)) (L.twist (L.twist w)) := by
      simp only [HomLieYamaguti.IsMultiplicative.map_bracket]
    simpa only [LinearMap.comp_apply, hbr] using h1
  have ht1 := DFunLike.congr_fun (D_theta x y w z) v
  have ht2 := DFunLike.congr_fun (D_theta x y z w) v
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at ht1 ht2
  calc
    (yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) ∘ₗ
        yamagutiRepDOp L rho theta twist z w) v
      = yamagutiRepDOp L rho theta twist (L.twist (L.twist x)) (L.twist (L.twist y))
          (theta w z v - theta z w v + rho (L.twist z) (rho w v) -
            rho (L.twist w) (rho z v) - rho (L.bracket z w) (twist v)) := by
        simp only [LinearMap.comp_apply, yamagutiRepDOp_apply]
    _ = _ := by
        simp only [map_sub, map_add, ht1, ht2, hrr z w, hrr w z, hb]
        simp only [LinearMap.add_apply, LinearMap.comp_apply, yamagutiRepDOp_apply]
        abel

/-- Constructor for representations of a multiplicative Hom-Lie-Yamaguti algebra `L` that
derives the Leibniz axiom `D_leibniz` automatically from the remaining axioms. -/
def HomLieYamagutiRepresentation.ofMultiplicative {L : HomLieYamaguti R A} [L.IsMultiplicative]
    (rho : A →ₗ[R] Module.End R V) (theta : A →ₗ[R] A →ₗ[R] Module.End R V)
    (twist : Module.End R V)
    (rho_twist : ∀ x, rho (L.twist x) ∘ₗ twist = twist ∘ₗ rho x)
    (theta_twist : ∀ x y, theta (L.twist x) (L.twist y) ∘ₗ twist = twist ∘ₗ theta x y)
    (D_bracket_cyclic : ∀ x y z,
      yamagutiRepDOp L rho theta twist (L.bracket x y) (L.twist z) ∘ₗ twist +
      yamagutiRepDOp L rho theta twist (L.bracket y z) (L.twist x) ∘ₗ twist +
      yamagutiRepDOp L rho theta twist (L.bracket z x) (L.twist y) ∘ₗ twist = 0)
    (theta_bracket_left : ∀ x y z,
      theta (L.bracket x y) (L.twist z) ∘ₗ twist =
        theta (L.twist x) (L.twist z) ∘ₗ rho y - theta (L.twist y) (L.twist z) ∘ₗ rho x)
    (D_rho : ∀ x y z,
      yamagutiRepDOp L rho theta twist (L.twist x) (L.twist y) ∘ₗ rho z =
        rho (L.ternary x y z) ∘ₗ (twist ∘ₗ twist) +
        rho ((L.twist ∘ₗ L.twist) z) ∘ₗ yamagutiRepDOp L rho theta twist x y)
    (theta_bracket_right : ∀ x y z,
      theta (L.twist x) (L.bracket y z) ∘ₗ twist =
        rho ((L.twist ∘ₗ L.twist) y) ∘ₗ theta x z - rho ((L.twist ∘ₗ L.twist) z) ∘ₗ theta x y)
    (D_theta : ∀ x y z w,
      yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) ∘ₗ
          theta z w =
        theta (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) ∘ₗ (twist ∘ₗ twist) +
        theta ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) ∘ₗ (twist ∘ₗ twist) +
        theta ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) ∘ₗ
          yamagutiRepDOp L rho theta twist x y)
    (theta_ternary : ∀ x y z w,
      theta ((L.twist ∘ₗ L.twist) x) (L.ternary y z w) ∘ₗ (twist ∘ₗ twist) =
        theta ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) ∘ₗ theta x y -
        theta ((L.twist ∘ₗ L.twist) y) ((L.twist ∘ₗ L.twist) w) ∘ₗ theta x z +
        yamagutiRepDOp L rho theta twist ((L.twist ∘ₗ L.twist) y) ((L.twist ∘ₗ L.twist) z) ∘ₗ
          theta x w) :
    HomLieYamagutiRepresentation L V where
  rho := rho
  theta := theta
  twist := twist
  rho_twist := rho_twist
  theta_twist := theta_twist
  D_bracket_cyclic := D_bracket_cyclic
  theta_bracket_left := theta_bracket_left
  D_rho := D_rho
  theta_bracket_right := theta_bracket_right
  D_theta := D_theta
  theta_ternary := theta_ternary
  D_leibniz := HomLieYamagutiRepresentation.D_leibniz_of_multiplicative L rho theta twist
    rho_twist theta_twist D_rho D_theta

/-- Binary action of `HomLieYamagutiRepresentation.ofMultiplicative`. -/
@[simp] theorem HomLieYamagutiRepresentation.ofMultiplicative_rho {L : HomLieYamaguti R A}
    [L.IsMultiplicative] (rho theta twist h1 h2 h3 h4 h5 h6 h7 h8) :
    (ofMultiplicative (L := L) (V := V) rho theta twist h1 h2 h3 h4 h5 h6 h7 h8).rho = rho := by
  rfl

/-- Ternary action of `HomLieYamagutiRepresentation.ofMultiplicative`. -/
@[simp] theorem HomLieYamagutiRepresentation.ofMultiplicative_theta {L : HomLieYamaguti R A}
    [L.IsMultiplicative] (rho theta twist h1 h2 h3 h4 h5 h6 h7 h8) :
    (ofMultiplicative (L := L) (V := V) rho theta twist h1 h2 h3 h4 h5 h6 h7 h8).theta =
      theta := by rfl

/-- Twisting map of `HomLieYamagutiRepresentation.ofMultiplicative`. -/
@[simp] theorem HomLieYamagutiRepresentation.ofMultiplicative_twist {L : HomLieYamaguti R A}
    [L.IsMultiplicative] (rho theta twist h1 h2 h3 h4 h5 h6 h7 h8) :
    (ofMultiplicative (L := L) (V := V) rho theta twist h1 h2 h3 h4 h5 h6 h7 h8).twist =
      twist := by rfl

/-- Derived operator of `HomLieYamagutiRepresentation.ofMultiplicative`. -/
@[simp] theorem HomLieYamagutiRepresentation.ofMultiplicative_dOp {L : HomLieYamaguti R A}
    [L.IsMultiplicative] (rho theta twist h1 h2 h3 h4 h5 h6 h7 h8) (x y : A) :
    (ofMultiplicative (L := L) (V := V) rho theta twist h1 h2 h3 h4 h5 h6 h7 h8).dOp x y =
      yamagutiRepDOp L rho theta twist x y := by rfl

end HomLieYamagutiRepAPI

/-! ### Adjoint Representation -/

section AdjointRep

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

private def adjointTheta (L : HomLieYamaguti R A) : A →ₗ[R] A →ₗ[R] Module.End R A where
  toFun x :=
    { toFun := fun y =>
        { toFun := fun z => L.ternary z x y
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      map_add' := fun _ _ => by ext z; simp
      map_smul' := fun _ _ => by ext z; simp }
  map_add' _ _ := by ext y z; simp
  map_smul' _ _ := by ext y z; simp

private theorem adjoint_dOp_eq (L : HomLieYamaguti R A) (x y z : A) :
    yamagutiRepDOp L L.bracket (adjointTheta L) L.twist x y z = L.ternary x y z := by
  simp only [yamagutiRepDOp_apply, adjointTheta, LinearMap.coe_mk, AddHom.coe_mk]
  have hj := L.jacobi_ternary x y z
  rw [L.ternary_antisymm y z x, L.bracket_antisymm (L.bracket y z) (L.twist x),
    L.bracket_antisymm (L.bracket z x) (L.twist y), L.bracket_antisymm z x] at hj
  simp only [map_neg, neg_neg] at hj
  exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hj]; abel)

/-- The adjoint representation of a multiplicative Hom-Lie-Yamaguti algebra `L` on itself. -/
def HomLieYamaguti.adjointRep (L : HomLieYamaguti R A) [L.IsMultiplicative] :
    HomLieYamagutiRepresentation L A where
  rho := L.bracket
  theta := adjointTheta L
  twist := L.twist
  rho_twist x := by
    ext y; simp only [LinearMap.comp_apply, HomLieYamaguti.IsMultiplicative.map_bracket]
  theta_twist x y := by
    ext z
    dsimp only [adjointTheta, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    exact (HomLieYamaguti.IsMultiplicative.map_ternary z x y).symm
  D_bracket_cyclic x y z := by
    ext w
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, adjoint_dOp_eq]
    exact L.ternary_bracket_cyclic x y z w
  theta_bracket_left x y z := by
    ext w
    dsimp only [adjointTheta, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.sub_apply]
    have h := L.ternary_bracket_cyclic x y w z
    rw [L.ternary_antisymm (L.bracket x y) (L.twist w) (L.twist z),
      L.bracket_antisymm w x, map_neg, LinearMap.neg_apply, LinearMap.neg_apply] at h
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h]; abel)
  D_rho x y z := by
    ext w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, adjoint_dOp_eq]
    exact L.ternary_twist_bracket x y z w
  theta_bracket_right x y z := by
    ext w
    dsimp only [adjointTheta, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.sub_apply]
    have h := L.ternary_twist_bracket w x y z
    rw [L.bracket_antisymm (L.ternary w x y) ((L.twist ∘ₗ L.twist) z)] at h
    simpa only [LinearMap.comp_apply, sub_eq_add_neg, add_comm] using h
  D_theta x y z w := by
    ext t
    simp only [LinearMap.comp_apply, LinearMap.add_apply, adjoint_dOp_eq]
    dsimp only [adjointTheta, LinearMap.coe_mk, AddHom.coe_mk]
    have h := L.ternary_leibniz x y t z w
    simp only [LinearMap.comp_apply] at h
    rw [h]; abel
  theta_ternary x y z w := by
    ext t
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, adjoint_dOp_eq]
    dsimp only [adjointTheta, LinearMap.coe_mk, AddHom.coe_mk]
    have h := L.ternary_leibniz t x y z w
    simp only [LinearMap.comp_apply] at h
    rw [L.ternary_antisymm (L.twist (L.twist y)) (L.ternary t x z) (L.twist (L.twist w))] at h
    rw [h]; abel
  D_leibniz x y z w := by
    ext t
    simp only [LinearMap.comp_apply, LinearMap.add_apply, adjoint_dOp_eq]
    exact L.ternary_leibniz x y z w t

/-- Binary action of the adjoint representation. -/
@[simp] theorem HomLieYamaguti.adjointRep_rho (L : HomLieYamaguti R A) [L.IsMultiplicative] :
    L.adjointRep.rho = L.bracket := by rfl

/-- Ternary action of the adjoint representation. -/
@[simp] theorem HomLieYamaguti.adjointRep_theta (L : HomLieYamaguti R A) [L.IsMultiplicative]
    (x y z : A) :
    L.adjointRep.theta x y z = L.ternary z x y := by rfl

/-- Twisting map of the adjoint representation. -/
@[simp] theorem HomLieYamaguti.adjointRep_twist (L : HomLieYamaguti R A) [L.IsMultiplicative] :
    L.adjointRep.twist = L.twist := by rfl

/-- Derived operator of the adjoint representation equals `L.ternary x y`. -/
@[simp] theorem HomLieYamaguti.adjointRep_dOp (L : HomLieYamaguti R A) [L.IsMultiplicative]
    (x y : A) :
    L.adjointRep.dOp x y = L.ternary x y := by
  ext z; exact adjoint_dOp_eq L x y z

end AdjointRep

/-! ### Semidirect Product Characterization of Representations -/

section SemidirectProduct

variable {R : Type u} {A : Type v} {V : Type z}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- The twisting map `(x, u) ↦ (α(x), β(u))` on `A × V`. -/
def hlySemidirectTwist (L : HomLieYamaguti R A) (twist : Module.End R V) :
    (A × V) →ₗ[R] (A × V) where
  toFun p := (L.twist p.1, twist p.2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Pointwise evaluation of `hlySemidirectTwist`. -/
@[simp] theorem hlySemidirectTwist_apply (L : HomLieYamaguti R A) (twist : Module.End R V)
    (p : A × V) : hlySemidirectTwist L twist p = (L.twist p.1, twist p.2) := by rfl

/-- The binary bracket `[(x, u), (y, v)] = ([x, y], ρ(x)v - ρ(y)u)` on `A × V`. -/
def hlySemidirectBracket (L : HomLieYamaguti R A) (rho : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) where
  toFun p :=
    { toFun := fun q => (L.bracket p.1 q.1, rho p.1 q.2 - rho q.1 p.2)
      map_add' := fun _ _ => by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun _ _ => by ext <;> simp [smul_sub] }
  map_add' _ _ := by apply LinearMap.ext; intro q; ext <;> simp [sub_add_sub_comm]
  map_smul' _ _ := by apply LinearMap.ext; intro q; ext <;> simp [smul_sub]

/-- Pointwise evaluation of `hlySemidirectBracket`. -/
@[simp] theorem hlySemidirectBracket_apply (L : HomLieYamaguti R A) (rho : A →ₗ[R] Module.End R V)
    (p q : A × V) :
    hlySemidirectBracket L rho p q = (L.bracket p.1 q.1, rho p.1 q.2 - rho q.1 p.2) := by rfl

/-- The ternary bracket `{(x, u), (y, v), (z, w)} = ({x, y, z}, D(x, y)w - θ(x, z)v + θ(y, z)u)`
on `A × V`. -/
def hlySemidirectTernary (L : HomLieYamaguti R A) (rho : A →ₗ[R] Module.End R V)
    (theta : A →ₗ[R] A →ₗ[R] Module.End R V) (twist : Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) where
  toFun p :=
    { toFun := fun q =>
        { toFun := fun r =>
            (L.ternary p.1 q.1 r.1,
              yamagutiRepDOp L rho theta twist p.1 q.1 r.2 -
                theta p.1 r.1 q.2 + theta q.1 r.1 p.2)
          map_add' := fun _ _ => by
            ext
            · simp
            · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel
          map_smul' := fun _ _ => by
            ext
            · simp
            · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
                smul_sub, smul_add, RingHom.id_apply] }
      map_add' := fun _ _ => by
        apply LinearMap.ext; intro r; ext
        · simp
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
            Prod.snd_add, yamagutiRepDOp_apply, map_add]; abel
      map_smul' := fun _ _ => by
        apply LinearMap.ext; intro r; ext
        · simp
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
            Prod.smul_snd, yamagutiRepDOp_apply, map_smul, RingHom.id_apply, smul_sub, smul_add] }
  map_add' _ _ := by
    apply LinearMap.ext; intro q; apply LinearMap.ext; intro r; ext
    · simp
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
        Prod.snd_add, yamagutiRepDOp_apply, map_add]; abel
  map_smul' _ _ := by
    apply LinearMap.ext; intro q; apply LinearMap.ext; intro r; ext
    · simp
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
        Prod.smul_snd, yamagutiRepDOp_apply, map_smul, RingHom.id_apply, smul_sub, smul_add]

/-- Pointwise evaluation of `hlySemidirectTernary`. -/
@[simp] theorem hlySemidirectTernary_apply (L : HomLieYamaguti R A) (rho : A →ₗ[R] Module.End R V)
    (theta : A →ₗ[R] A →ₗ[R] Module.End R V) (twist : Module.End R V) (p q r : A × V) :
    hlySemidirectTernary L rho theta twist p q r =
      (L.ternary p.1 q.1 r.1,
        yamagutiRepDOp L rho theta twist p.1 q.1 r.2 -
          theta p.1 r.1 q.2 + theta q.1 r.1 p.2) := by rfl

/-- The semidirect product Hom-Lie-Yamaguti algebra `L ⋉ M` on `A × V`. -/
def HomLieYamaguti.semidirectProduct (L : HomLieYamaguti R A)
    (M : HomLieYamagutiRepresentation L V) : HomLieYamaguti R (A × V) where
  bracket := hlySemidirectBracket L M.rho
  ternary := hlySemidirectTernary L M.rho M.theta M.twist
  twist := hlySemidirectTwist L M.twist
  bracket_self p := by ext <;> simp
  ternary_self p r := by ext <;> simp
  jacobi_ternary p q r := by
    ext
    · exact L.jacobi_ternary p.1 q.1 r.1
    · simp only [hlySemidirectBracket_apply, hlySemidirectTernary_apply, hlySemidirectTwist_apply,
        yamagutiRepDOp_apply, Prod.snd_add, Prod.snd_zero, map_sub]; abel
  ternary_bracket_cyclic p q r s := by
    ext
    · exact L.ternary_bracket_cyclic p.1 q.1 r.1 s.1
    · have hD := DFunLike.congr_fun (M.D_bracket_cyclic p.1 q.1 r.1) s.2
      have h1 := DFunLike.congr_fun (M.theta_bracket_left p.1 q.1 s.1) r.2
      have h2 := DFunLike.congr_fun (M.theta_bracket_left q.1 r.1 s.1) p.2
      have h3 := DFunLike.congr_fun (M.theta_bracket_left r.1 p.1 s.1) q.2
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hD h1 h2 h3
      simp only [hlySemidirectBracket_apply, hlySemidirectTernary_apply, hlySemidirectTwist_apply,
        Prod.snd_add, Prod.snd_zero, map_sub, h1, h2, h3]
      rw [← hD]; abel
  ternary_twist_bracket p q r s := by
    ext
    · exact L.ternary_twist_bracket p.1 q.1 r.1 s.1
    · have hDr := DFunLike.congr_fun (M.D_rho p.1 q.1 r.1) s.2
      have hDs := DFunLike.congr_fun (M.D_rho p.1 q.1 s.1) r.2
      have h1 := DFunLike.congr_fun (M.theta_bracket_right p.1 r.1 s.1) q.2
      have h2 := DFunLike.congr_fun (M.theta_bracket_right q.1 r.1 s.1) p.2
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply] at hDr hDs h1 h2
      simp only [hlySemidirectBracket_apply, hlySemidirectTernary_apply, hlySemidirectTwist_apply,
        Prod.snd_add, map_sub, map_add, LinearMap.comp_apply, hDr, hDs, h1, h2]; abel
  ternary_leibniz p q r s t := by
    ext
    · exact L.ternary_leibniz p.1 q.1 r.1 s.1 t.1
    · have hDD := DFunLike.congr_fun (M.D_leibniz p.1 q.1 r.1 s.1) t.2
      have hDt1 := DFunLike.congr_fun (M.D_theta p.1 q.1 r.1 t.1) s.2
      have hDt2 := DFunLike.congr_fun (M.D_theta p.1 q.1 s.1 t.1) r.2
      have hTt1 := DFunLike.congr_fun (M.theta_ternary p.1 r.1 s.1 t.1) q.2
      have hTt2 := DFunLike.congr_fun (M.theta_ternary q.1 r.1 s.1 t.1) p.2
      simp only [LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.comp_apply] at hDD hDt1 hDt2 hTt1 hTt2
      simp only [hlySemidirectTernary_apply, hlySemidirectTwist_apply, Prod.snd_add, map_sub,
        map_add, LinearMap.comp_apply, hDD, hDt1, hDt2, hTt1, hTt2]; abel

/-- Twisting map of `HomLieYamaguti.semidirectProduct`. -/
@[simp] theorem HomLieYamaguti.semidirectProduct_twist_apply (L : HomLieYamaguti R A)
    (M : HomLieYamagutiRepresentation L V) (p : A × V) :
    (L.semidirectProduct M).twist p = (L.twist p.1, M.twist p.2) := by rfl

/-- Binary bracket of `HomLieYamaguti.semidirectProduct`. -/
@[simp] theorem HomLieYamaguti.semidirectProduct_bracket_apply (L : HomLieYamaguti R A)
    (M : HomLieYamagutiRepresentation L V) (p q : A × V) :
    (L.semidirectProduct M).bracket p q =
      (L.bracket p.1 q.1, M.rho p.1 q.2 - M.rho q.1 p.2) := by rfl

/-- Ternary bracket of `HomLieYamaguti.semidirectProduct`. -/
@[simp] theorem HomLieYamaguti.semidirectProduct_ternary_apply (L : HomLieYamaguti R A)
    (M : HomLieYamagutiRepresentation L V) (p q r : A × V) :
    (L.semidirectProduct M).ternary p q r =
      (L.ternary p.1 q.1 r.1,
        M.dOp p.1 q.1 r.2 - M.theta p.1 r.1 q.2 + M.theta q.1 r.1 p.2) := by rfl

/-- Semidirect product of a multiplicative Hom-Lie-Yamaguti algebra with a representation is
multiplicative. -/
instance HomLieYamaguti.instIsMultiplicativeSemidirectProduct (L : HomLieYamaguti R A)
    [L.IsMultiplicative] (M : HomLieYamagutiRepresentation L V) :
    (L.semidirectProduct M).IsMultiplicative where
  map_bracket' p q := by
    ext
    · exact HomLieYamaguti.IsMultiplicative.map_bracket p.1 q.1
    · have h1 := DFunLike.congr_fun (M.rho_twist p.1) q.2
      have h2 := DFunLike.congr_fun (M.rho_twist q.1) p.2
      simp only [LinearMap.comp_apply] at h1 h2
      simp only [semidirectProduct_twist_apply, semidirectProduct_bracket_apply, map_sub, h1, h2]
  map_ternary' p q r := by
    ext
    · exact HomLieYamaguti.IsMultiplicative.map_ternary p.1 q.1 r.1
    · have hD := DFunLike.congr_fun (M.dOp_twist p.1 q.1) r.2
      have h1 := DFunLike.congr_fun (M.theta_twist p.1 r.1) q.2
      have h2 := DFunLike.congr_fun (M.theta_twist q.1 r.1) p.2
      simp only [LinearMap.comp_apply] at hD h1 h2
      simp only [semidirectProduct_twist_apply, semidirectProduct_ternary_apply, map_sub,
        map_add, hD, h1, h2]

private def repOfSemidirect (L : HomLieYamaguti R A) [L.IsMultiplicative]
    (rho : A →ₗ[R] Module.End R V) (theta : A →ₗ[R] A →ₗ[R] Module.End R V)
    (twist : Module.End R V) (L' : HomLieYamaguti R (A × V)) (hMult : L'.IsMultiplicative)
    (hbr : L'.bracket = hlySemidirectBracket L rho)
    (hter : L'.ternary = hlySemidirectTernary L rho theta twist)
    (htw : L'.twist = hlySemidirectTwist L twist) :
    HomLieYamagutiRepresentation L V :=
  HomLieYamagutiRepresentation.ofMultiplicative rho theta twist
    (fun x => by
      ext v
      have h := congrArg Prod.snd (hMult.map_bracket' (x, 0) (0, v))
      simp only [hbr, htw, hlySemidirectBracket_apply, hlySemidirectTwist_apply, map_zero,
        sub_zero] at h
      exact h.symm)
    (fun x y => by
      ext v
      have h := congrArg Prod.snd (hMult.map_ternary' (0, v) (x, 0) (y, 0))
      simp only [hter, htw, hlySemidirectTernary_apply, hlySemidirectTwist_apply, map_zero,
        LinearMap.zero_apply, sub_zero, zero_add] at h
      exact h.symm)
    (fun x y z => by
      ext v
      have h := congrArg Prod.snd (L'.ternary_bracket_cyclic (x, 0) (y, 0) (z, 0) (0, v))
      simp only [hbr, hter, htw, hlySemidirectBracket_apply, hlySemidirectTernary_apply,
        hlySemidirectTwist_apply, Prod.snd_add, Prod.snd_zero, map_zero, sub_zero, add_zero] at h
      exact h)
    (fun x y z => by
      ext v
      have h := congrArg Prod.snd (L'.ternary_bracket_cyclic (x, 0) (y, 0) (0, v) (z, 0))
      simp only [hbr, hter, htw, hlySemidirectBracket_apply, hlySemidirectTernary_apply,
        hlySemidirectTwist_apply, Prod.snd_add, Prod.snd_zero, map_zero, LinearMap.zero_apply,
        sub_zero, zero_sub, zero_add, add_zero, map_neg] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply]
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h]; abel))
    (fun x y z => by
      ext v
      have h := congrArg Prod.snd (L'.ternary_twist_bracket (x, 0) (y, 0) (z, 0) (0, v))
      simp only [hbr, hter, htw, hlySemidirectBracket_apply, hlySemidirectTernary_apply,
        hlySemidirectTwist_apply, Prod.snd_add, map_zero, sub_zero, add_zero,
        LinearMap.comp_apply] at h
      exact h)
    (fun x y z => by
      ext v
      have h := congrArg Prod.snd (L'.ternary_twist_bracket (x, 0) (0, v) (y, 0) (z, 0))
      simp only [hbr, hter, htw, hlySemidirectBracket_apply, hlySemidirectTernary_apply,
        hlySemidirectTwist_apply, Prod.snd_add, map_zero, LinearMap.zero_apply, sub_zero, zero_sub,
        add_zero, LinearMap.comp_apply, map_neg, neg_neg] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply]
      have hneg := congrArg Neg.neg h; simp only [neg_neg] at hneg; rw [hneg]; abel)
    (fun x y z w => by
      ext v
      have h := congrArg Prod.snd (L'.ternary_leibniz (x, 0) (y, 0) (z, 0) (0, v) (w, 0))
      simp only [hter, htw, hlySemidirectTernary_apply, hlySemidirectTwist_apply, Prod.snd_add,
        map_zero, LinearMap.zero_apply, sub_zero, zero_sub, add_zero, LinearMap.comp_apply,
        map_neg] at h
      simp only [LinearMap.comp_apply, LinearMap.add_apply]
      have hneg := congrArg Neg.neg h; simp only [neg_neg] at hneg; rw [hneg]; abel)
    (fun x y z w => by
      ext v
      have h := congrArg Prod.snd (L'.ternary_leibniz (x, 0) (0, v) (y, 0) (z, 0) (w, 0))
      simp only [hter, htw, hlySemidirectTernary_apply, hlySemidirectTwist_apply, Prod.snd_add,
        map_zero, LinearMap.zero_apply, sub_zero, zero_sub, add_zero, LinearMap.comp_apply,
        map_neg] at h
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply]
      have hneg := congrArg Neg.neg h; simp only [neg_neg] at hneg; rw [hneg]; abel)

/-- A triple `(ρ, θ, β)` defines a representation of a multiplicative Hom-Lie-Yamaguti algebra `L`
if and only if the induced semidirect product operations on `A × V` form a multiplicative
Hom-Lie-Yamaguti algebra. -/
theorem HomLieYamaguti.semidirectProduct_iff (L : HomLieYamaguti R A) [L.IsMultiplicative]
    (rho : A →ₗ[R] Module.End R V) (theta : A →ₗ[R] A →ₗ[R] Module.End R V)
    (twist : Module.End R V) :
    (∃ M : HomLieYamagutiRepresentation L V,
      M.rho = rho ∧ M.theta = theta ∧ M.twist = twist) ↔
    ∃ L' : HomLieYamaguti R (A × V),
      L'.IsMultiplicative ∧
      L'.bracket = hlySemidirectBracket L rho ∧
      L'.ternary = hlySemidirectTernary L rho theta twist ∧
      L'.twist = hlySemidirectTwist L twist := by
  constructor
  · rintro ⟨M, rfl, rfl, rfl⟩
    exact ⟨L.semidirectProduct M, inferInstance, rfl, rfl, rfl⟩
  · rintro ⟨L', hMult, hbr, hter, htw⟩
    exact ⟨repOfSemidirect L rho theta twist L' hMult hbr hter htw, rfl, rfl, rfl⟩

end SemidirectProduct

/-! ### (2,3)-Cocycles and Functorial Constructions from Hom-Lie Algebras -/

section CocyclesAndHomLieFunctor

variable {R : Type u} {A : Type v} {V : Type z}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- A `(2,3)`-cocycle `(F, G)` of a Hom-Lie-Yamaguti algebra `L` with values in a
representation `M`. -/
def HomLieYamaguti.IsTwoThreeCocycle (L : HomLieYamaguti R A)
    (M : HomLieYamagutiRepresentation L V) (F : A →ₗ[R] A →ₗ[R] V)
    (G : A →ₗ[R] A →ₗ[R] A →ₗ[R] V) : Prop :=
  (∀ x, F x x = 0) ∧ (∀ x z, G x x z = 0) ∧
  (∀ x y, F (L.twist x) (L.twist y) = M.twist (F x y)) ∧
  (∀ x y z, G (L.twist x) (L.twist y) (L.twist z) = M.twist (G x y z)) ∧
  (∀ x y z,
    (F (L.bracket x y) (L.twist z) - M.rho (L.twist z) (F x y)) +
    (F (L.bracket y z) (L.twist x) - M.rho (L.twist x) (F y z)) +
    (F (L.bracket z x) (L.twist y) - M.rho (L.twist y) (F z x)) +
    G x y z + G y z x + G z x y = 0) ∧
  (∀ x y z w,
    (G (L.bracket x y) (L.twist z) (L.twist w) + M.theta (L.twist z) (L.twist w) (F x y)) +
    (G (L.bracket y z) (L.twist x) (L.twist w) + M.theta (L.twist x) (L.twist w) (F y z)) +
    (G (L.bracket z x) (L.twist y) (L.twist w) + M.theta (L.twist y) (L.twist w) (F z x)) = 0) ∧
  (∀ x y z w,
    M.dOp (L.twist x) (L.twist y) (F z w) + G (L.twist x) (L.twist y) (L.bracket z w) =
      F (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) - M.rho ((L.twist ∘ₗ L.twist) w) (G x y z) +
      F ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) + M.rho ((L.twist ∘ₗ L.twist) z) (G x y w)) ∧
  (∀ x y z w t,
    M.dOp ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) (G z w t) +
      G ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) (L.ternary z w t) =
      M.theta ((L.twist ∘ₗ L.twist) w) ((L.twist ∘ₗ L.twist) t) (G x y z) +
      G (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) ((L.twist ∘ₗ L.twist) t) -
      M.theta ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) t) (G x y w) +
      G ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) ((L.twist ∘ₗ L.twist) t) +
      M.dOp ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) (G x y t) +
      G ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) (L.ternary x y t))

/-- Characterization of `HomLieYamaguti.IsTwoThreeCocycle`. -/
theorem HomLieYamaguti.isTwoThreeCocycle_iff (L : HomLieYamaguti R A)
    (M : HomLieYamagutiRepresentation L V) (F : A →ₗ[R] A →ₗ[R] V)
    (G : A →ₗ[R] A →ₗ[R] A →ₗ[R] V) :
    L.IsTwoThreeCocycle M F G ↔
      (∀ x, F x x = 0) ∧ (∀ x z, G x x z = 0) ∧
      (∀ x y, F (L.twist x) (L.twist y) = M.twist (F x y)) ∧
      (∀ x y z, G (L.twist x) (L.twist y) (L.twist z) = M.twist (G x y z)) ∧
      (∀ x y z,
        (F (L.bracket x y) (L.twist z) - M.rho (L.twist z) (F x y)) +
        (F (L.bracket y z) (L.twist x) - M.rho (L.twist x) (F y z)) +
        (F (L.bracket z x) (L.twist y) - M.rho (L.twist y) (F z x)) +
        G x y z + G y z x + G z x y = 0) ∧
      (∀ x y z w,
        (G (L.bracket x y) (L.twist z) (L.twist w) + M.theta (L.twist z) (L.twist w) (F x y)) +
        (G (L.bracket y z) (L.twist x) (L.twist w) + M.theta (L.twist x) (L.twist w) (F y z)) +
        (G (L.bracket z x) (L.twist y) (L.twist w) + M.theta (L.twist y) (L.twist w) (F z x)) =
          0) ∧
      (∀ x y z w,
        M.dOp (L.twist x) (L.twist y) (F z w) + G (L.twist x) (L.twist y) (L.bracket z w) =
          F (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) -
            M.rho ((L.twist ∘ₗ L.twist) w) (G x y z) +
          F ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) +
            M.rho ((L.twist ∘ₗ L.twist) z) (G x y w)) ∧
      (∀ x y z w t,
        M.dOp ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) (G z w t) +
          G ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) (L.ternary z w t) =
          M.theta ((L.twist ∘ₗ L.twist) w) ((L.twist ∘ₗ L.twist) t) (G x y z) +
          G (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) ((L.twist ∘ₗ L.twist) t) -
          M.theta ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) t) (G x y w) +
          G ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) ((L.twist ∘ₗ L.twist) t) +
          M.dOp ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) (G x y t) +
          G ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) (L.ternary x y t)) := by rfl

private def inducedHomLieRepTheta (H : HomLieAlgebra R A) (M : HomLieRepresentation H V) :
    A →ₗ[R] A →ₗ[R] Module.End R V where
  toFun x :=
    { toFun := fun y => M.rho (H.twist y) ∘ₗ M.rho x
      map_add' := fun _ _ => by ext v; simp
      map_smul' := fun _ _ => by ext v; simp }
  map_add' _ _ := by ext y v; simp
  map_smul' _ _ := by ext y v; simp

private theorem inducedHomLieRep_dOp (H : HomLieAlgebra R A) [H.IsMultiplicative]
    [Invertible (2 : R)] (M : HomLieRepresentation H V) (x y : A) :
    yamagutiRepDOp (HomLieYamaguti.ofMultiplicativeHomLie H) M.rho
      (inducedHomLieRepTheta H M) M.twist x y = M.rho (H.bracket x y) ∘ₗ M.twist := by
  ext v
  simp only [yamagutiRepDOp_apply, HomLieYamaguti.ofMultiplicativeHomLie_twist,
    HomLieYamaguti.ofMultiplicativeHomLie_bracket, inducedHomLieRepTheta, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.comp_apply]
  have hbr := DFunLike.congr_fun (M.rho_bracket x y) v
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hbr
  rw [hbr]; abel

/-- Every representation `(V, ρ, β)` of a multiplicative Hom-Lie algebra `H` (over a ring
where `2` is invertible) induces a representation `(V, ρ, θ, β)` of `ofMultiplicativeHomLie H`
via `θ(x, y) = ρ(α(y)) ∘ ρ(x)`. -/
def HomLieYamaguti.repOfMultiplicativeHomLie (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] (M : HomLieRepresentation H V) :
    HomLieYamagutiRepresentation (HomLieYamaguti.ofMultiplicativeHomLie H) V :=
  HomLieYamagutiRepresentation.ofMultiplicative M.rho (inducedHomLieRepTheta H M) M.twist
    M.rho_twist
    (fun x y => by
      ext v
      have h1 := DFunLike.congr_fun (M.rho_twist x) v
      have h2 := DFunLike.congr_fun (M.rho_twist (H.twist y)) (M.rho x v)
      simp only [LinearMap.comp_apply] at h1 h2
      simp only [ofMultiplicativeHomLie_twist, inducedHomLieRepTheta, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.comp_apply, h1, h2])
    (fun x y z => by
      simp only [ofMultiplicativeHomLie_bracket, ofMultiplicativeHomLie_twist]
      rw [inducedHomLieRep_dOp, inducedHomLieRep_dOp, inducedHomLieRep_dOp]
      have hlin := congrArg (fun a => (M.rho a ∘ₗ M.twist) ∘ₗ M.twist) (homLie_jacobi_left H x y z)
      simpa only [map_add, map_zero, LinearMap.add_comp, LinearMap.zero_comp] using hlin)
    (fun x y z => by
      ext v
      have h1 := DFunLike.congr_fun (M.rho_bracket x y) v
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1
      simp only [ofMultiplicativeHomLie_bracket, ofMultiplicativeHomLie_twist,
        inducedHomLieRepTheta, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.sub_apply, h1, map_sub])
    (fun x y z => by
      ext v
      simp only [ofMultiplicativeHomLie_twist, ofMultiplicativeHomLie_ternary_apply]
      rw [inducedHomLieRep_dOp, inducedHomLieRep_dOp]
      simp only [LinearMap.comp_apply, LinearMap.add_apply]
      have h1 := DFunLike.congr_fun (M.rho_twist z) v
      have h2 := DFunLike.congr_fun (M.rho_bracket (H.bracket x y) (H.twist z)) (M.twist v)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2
      rw [← HomLieAlgebra.IsMultiplicative.map_bracket, ← h1, h2]; abel)
    (fun x y z => by
      ext v
      have h1 := DFunLike.congr_fun (M.rho_twist x) v
      have h2 := DFunLike.congr_fun (M.rho_bracket (H.twist y) (H.twist z)) (M.rho x v)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2
      simp only [ofMultiplicativeHomLie_twist, ofMultiplicativeHomLie_bracket,
        inducedHomLieRepTheta, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.sub_apply, HomLieAlgebra.IsMultiplicative.map_bracket, h1, h2])
    (fun x y z w => by
      ext v
      simp only [ofMultiplicativeHomLie_twist, ofMultiplicativeHomLie_ternary_apply]
      rw [inducedHomLieRep_dOp, inducedHomLieRep_dOp]
      simp only [inducedHomLieRepTheta, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.add_apply]
      have h1 := DFunLike.congr_fun (M.rho_twist z) v
      have h2 := DFunLike.congr_fun (M.rho_twist (H.twist w)) (M.rho z v)
      have h3 := DFunLike.congr_fun (M.rho_twist (H.twist z)) (M.twist v)
      have hbr1 := DFunLike.congr_fun (M.rho_bracket (H.bracket x y) (H.twist z)) (M.twist v)
      have hbr2 := DFunLike.congr_fun
        (M.rho_bracket (H.twist (H.bracket x y)) (H.twist (H.twist w)))
        (M.rho (H.twist z) (M.twist v))
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2 h3 hbr1 hbr2
      have hb1 : H.bracket (H.twist (H.twist x)) (H.twist (H.twist y)) =
          H.twist (H.twist (H.bracket x y)) := by
        simp only [← HomLieAlgebra.IsMultiplicative.map_bracket]
      have hb2 : H.twist (H.bracket (H.bracket x y) (H.twist w)) =
          H.bracket (H.twist (H.bracket x y)) (H.twist (H.twist w)) :=
        HomLieAlgebra.IsMultiplicative.map_bracket _ _
      rw [hb1, hb2, ← h2, ← h1, h3, hbr1, hbr2, map_sub]; abel)
    (fun x y z w => by
      ext v
      simp only [ofMultiplicativeHomLie_twist, ofMultiplicativeHomLie_ternary_apply]
      rw [inducedHomLieRep_dOp]
      simp only [inducedHomLieRepTheta, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply]
      have h1 := DFunLike.congr_fun (M.rho_twist x) v
      have h2 := DFunLike.congr_fun (M.rho_twist (H.twist w)) (M.rho x v)
      have h3 := DFunLike.congr_fun (M.rho_twist (H.twist x)) (M.twist v)
      have hbr1 := DFunLike.congr_fun (M.rho_bracket (H.twist y) (H.twist z)) (M.rho x v)
      have hbr2 := DFunLike.congr_fun
        (M.rho_bracket (H.twist (H.bracket y z)) (H.twist (H.twist w)))
        (M.rho (H.twist x) (M.twist v))
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2 h3 hbr1 hbr2
      have hb1 : H.bracket (H.twist (H.twist y)) (H.twist (H.twist z)) =
          H.twist (H.twist (H.bracket y z)) := by
        simp only [← HomLieAlgebra.IsMultiplicative.map_bracket]
      have hb2 : H.twist (H.bracket (H.bracket y z) (H.twist w)) =
          H.bracket (H.twist (H.bracket y z)) (H.twist (H.twist w)) :=
        HomLieAlgebra.IsMultiplicative.map_bracket _ _
      rw [← HomLieAlgebra.IsMultiplicative.map_bracket y z, ← h1] at hbr1
      have hbr1' := congrArg (M.rho (H.twist (H.twist (H.twist w)))) hbr1
      simp only [map_sub] at hbr1'
      rw [hb1, hb2, ← h2, ← h1, h3, hbr2]
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← sub_eq_zero.mpr hbr1']; abel))

/-- Binary action of `HomLieYamaguti.repOfMultiplicativeHomLie`. -/
@[simp] theorem HomLieYamaguti.repOfMultiplicativeHomLie_rho (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] (M : HomLieRepresentation H V) :
    (HomLieYamaguti.repOfMultiplicativeHomLie H M).rho = M.rho := by rfl

/-- Ternary action of `HomLieYamaguti.repOfMultiplicativeHomLie`. -/
@[simp] theorem HomLieYamaguti.repOfMultiplicativeHomLie_theta (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] (M : HomLieRepresentation H V) (x y : A) :
    (HomLieYamaguti.repOfMultiplicativeHomLie H M).theta x y =
      M.rho (H.twist y) ∘ₗ M.rho x := by rfl

/-- Twisting map of `HomLieYamaguti.repOfMultiplicativeHomLie`. -/
@[simp] theorem HomLieYamaguti.repOfMultiplicativeHomLie_twist (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] (M : HomLieRepresentation H V) :
    (HomLieYamaguti.repOfMultiplicativeHomLie H M).twist = M.twist := by rfl

/-- Derived operator of `HomLieYamaguti.repOfMultiplicativeHomLie`. -/
@[simp] theorem HomLieYamaguti.repOfMultiplicativeHomLie_dOp (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] (M : HomLieRepresentation H V) (x y : A) :
    (HomLieYamaguti.repOfMultiplicativeHomLie H M).dOp x y =
      M.rho (H.bracket x y) ∘ₗ M.twist := inducedHomLieRep_dOp H M x y

/-- The induced `3`-cochain `G_{ρ, F}(x, y, z) = F([x, y], α(z)) - ρ(α(z))(F(x, y))` associated
to a Hom-Lie `2`-cochain `F`. -/
def HomLieYamaguti.homLieInducedTernaryCocycle (H : HomLieAlgebra R A)
    (M : HomLieRepresentation H V) (F : A →ₗ[R] A →ₗ[R] V) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] V where
  toFun x :=
    { toFun := fun y =>
        { toFun := fun z => F (H.bracket x y) (H.twist z) - M.rho (H.twist z) (F x y)
          map_add' := fun _ _ => by simp [sub_add_sub_comm]
          map_smul' := fun _ _ => by simp [smul_sub] }
      map_add' := fun _ _ => by ext z; simp [sub_add_sub_comm]
      map_smul' := fun _ _ => by ext z; simp [smul_sub] }
  map_add' _ _ := by ext y z; simp [sub_add_sub_comm]
  map_smul' _ _ := by ext y z; simp [smul_sub]

/-- Pointwise evaluation of `HomLieYamaguti.homLieInducedTernaryCocycle`. -/
@[simp] theorem HomLieYamaguti.homLieInducedTernaryCocycle_apply (H : HomLieAlgebra R A)
    (M : HomLieRepresentation H V) (F : A →ₗ[R] A →ₗ[R] V) (x y z : A) :
    HomLieYamaguti.homLieInducedTernaryCocycle H M F x y z =
      F (H.bracket x y) (H.twist z) - M.rho (H.twist z) (F x y) := by rfl

private theorem homLie_cocycle_alt (H : HomLieAlgebra R A) (M : HomLieRepresentation H V)
    (F : A →ₗ[R] A →ₗ[R] V) (hF : IsHomLieTwoCocycle H M F) (a b c : A) :
    (F (H.bracket a b) (H.twist c) - M.rho (H.twist c) (F a b)) +
    (F (H.bracket b c) (H.twist a) - M.rho (H.twist a) (F b c)) +
    (F (H.bracket c a) (H.twist b) - M.rho (H.twist b) (F c a)) = 0 := by
  have hF_anti : ∀ u v, F u v = -F v u := bilinear_antisymm hF.1
  have h0 := hF.2 a b c
  rw [hF_anti (H.twist a) (H.bracket b c), hF_anti (H.twist b) (H.bracket c a),
    hF_anti (H.twist c) (H.bracket a b)] at h0
  rw [← neg_zero, ← h0]; abel

private theorem homLie_cocycle3 (H : HomLieAlgebra R A) [H.IsMultiplicative]
    [Invertible (2 : R)] (M : HomLieRepresentation H V) (F : A →ₗ[R] A →ₗ[R] V)
    (hF : IsHomLieTwoCocycle H M F)
    (hF_twist : ∀ x y, F (H.twist x) (H.twist y) = M.twist (F x y)) (x y z w : A) :
    (HomLieYamaguti.repOfMultiplicativeHomLie H M).dOp (H.twist x) (H.twist y) (F z w) +
      HomLieYamaguti.homLieInducedTernaryCocycle H M F (H.twist x) (H.twist y) (H.bracket z w) =
      F (H.bracket (H.bracket x y) (H.twist z)) (H.twist (H.twist w)) -
      M.rho (H.twist (H.twist w)) (HomLieYamaguti.homLieInducedTernaryCocycle H M F x y z) +
      F (H.twist (H.twist z)) (H.bracket (H.bracket x y) (H.twist w)) +
      M.rho (H.twist (H.twist z)) (HomLieYamaguti.homLieInducedTernaryCocycle H M F x y w) := by
  have hF_anti : ∀ u v, F u v = -F v u := bilinear_antisymm hF.1
  simp only [HomLieYamaguti.repOfMultiplicativeHomLie_dOp,
    HomLieYamaguti.homLieInducedTernaryCocycle_apply, LinearMap.comp_apply, map_sub]
  have hbr := DFunLike.congr_fun (M.rho_bracket (H.twist z) (H.twist w)) (F x y)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hbr
  rw [← HomLieAlgebra.IsMultiplicative.map_bracket x y,
    HomLieAlgebra.IsMultiplicative.map_bracket z w, ← hF_twist z w, hF_twist x y, hbr]
  have hc := homLie_cocycle_alt H M F hF (H.bracket x y) (H.twist z) (H.twist w)
  rw [H.bracket_skew (H.twist w) (H.bracket x y), map_neg, LinearMap.neg_apply,
    hF_anti (H.twist w) (H.bracket x y), map_neg,
    hF_anti (H.bracket (H.twist z) (H.twist w)) (H.twist (H.bracket x y)),
    hF_anti (H.bracket (H.bracket x y) (H.twist w)) (H.twist (H.twist z))] at hc
  exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hc]; abel)

private theorem homLie_cocycle4 (H : HomLieAlgebra R A) [H.IsMultiplicative]
    [Invertible (2 : R)] (M : HomLieRepresentation H V) (F : A →ₗ[R] A →ₗ[R] V)
    (hF : IsHomLieTwoCocycle H M F)
    (hF_twist : ∀ x y, F (H.twist x) (H.twist y) = M.twist (F x y)) (x y z w t : A) :
    let L := HomLieYamaguti.ofMultiplicativeHomLie H
    let M' := HomLieYamaguti.repOfMultiplicativeHomLie H M
    let G := HomLieYamaguti.homLieInducedTernaryCocycle H M F
    M'.dOp ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) (G z w t) +
      G ((L.twist ∘ₗ L.twist) x) ((L.twist ∘ₗ L.twist) y) (L.ternary z w t) =
      M'.theta ((L.twist ∘ₗ L.twist) w) ((L.twist ∘ₗ L.twist) t) (G x y z) +
      G (L.ternary x y z) ((L.twist ∘ₗ L.twist) w) ((L.twist ∘ₗ L.twist) t) -
      M'.theta ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) t) (G x y w) +
      G ((L.twist ∘ₗ L.twist) z) (L.ternary x y w) ((L.twist ∘ₗ L.twist) t) +
      M'.dOp ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) (G x y t) +
      G ((L.twist ∘ₗ L.twist) z) ((L.twist ∘ₗ L.twist) w) (L.ternary x y t) := by
  intro L M' G
  have hF_anti : ∀ u v, F u v = -F v u := bilinear_antisymm hF.1
  have hG_tw : ∀ a b c, G (H.twist a) (H.twist b) (H.twist c) = M.twist (G a b c) := by
    intro a b c
    have hr := DFunLike.congr_fun (M.rho_twist (H.twist c)) (F a b)
    simp only [LinearMap.comp_apply] at hr
    simp only [G, HomLieYamaguti.homLieInducedTernaryCocycle_apply,
      ← HomLieAlgebra.IsMultiplicative.map_bracket, hF_twist, hr, map_sub]
  set p := H.twist (H.bracket x y); set q := H.twist (H.bracket z w); set r := H.twist (H.twist t)
  have hc3 := congrArg (M.rho (H.twist r)) (homLie_cocycle3 H M F hF hF_twist x y z w)
  simp only [map_add, map_sub, HomLieYamaguti.repOfMultiplicativeHomLie_dOp,
    HomLieYamaguti.homLieInducedTernaryCocycle_apply, LinearMap.comp_apply] at hc3
  rw [← HomLieAlgebra.IsMultiplicative.map_bracket x y, ← hF_twist z w] at hc3
  have hder := congrArg (fun a => F a (H.twist r))
    (homLie_derivation_step H (H.bracket x y) (H.twist z) (H.twist w))
  simp only [map_add, LinearMap.add_apply,
    ← HomLieAlgebra.IsMultiplicative.map_bracket z w] at hder
  have hbr1 := DFunLike.congr_fun (M.rho_bracket q r) (F (H.twist x) (H.twist y))
  have hbr2 := DFunLike.congr_fun (M.rho_bracket p r) (F (H.twist z) (H.twist w))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hbr1 hbr2
  have hc := homLie_cocycle_alt H M F hF p q r
  rw [H.bracket_skew r p, map_neg, LinearMap.neg_apply, hF_anti r p, map_neg,
    hF_anti (H.bracket q r) (H.twist p), hF_anti (H.bracket p r) (H.twist q)] at hc
  simp only [L, M', G, HomLieYamaguti.ofMultiplicativeHomLie_twist,
    HomLieYamaguti.ofMultiplicativeHomLie_ternary_apply,
    HomLieYamaguti.repOfMultiplicativeHomLie_dOp,
    HomLieYamaguti.repOfMultiplicativeHomLie_theta, LinearMap.comp_apply]
  rw [← hG_tw z w t, ← hG_tw x y t]
  simp only [G, HomLieYamaguti.homLieInducedTernaryCocycle_apply, map_sub]
  have hxy2 : H.bracket (H.twist (H.twist x)) (H.twist (H.twist y)) = H.twist p := by
    simp only [p, HomLieAlgebra.IsMultiplicative.map_bracket]
  have hzw2 : H.bracket (H.twist (H.twist z)) (H.twist (H.twist w)) = H.twist q := by
    simp only [q, HomLieAlgebra.IsMultiplicative.map_bracket]
  rw [hxy2, hzw2,
    HomLieAlgebra.IsMultiplicative.map_bracket (H.bracket z w) (H.twist t),
    HomLieAlgebra.IsMultiplicative.map_bracket (H.bracket x y) (H.twist t),
    ← HomLieAlgebra.IsMultiplicative.map_bracket z w,
    ← HomLieAlgebra.IsMultiplicative.map_bracket x y,
    hF_twist (H.twist x) (H.twist y), hF_twist (H.twist z) (H.twist w), hbr1, hbr2]
  have hzero := congrArg₂ HSub.hSub
    (congrArg₂ HAdd.hAdd (sub_eq_zero.mpr hder) (sub_eq_zero.mpr hc3.symm)) hc
  simp only [add_zero, sub_zero] at hzero
  exact eq_of_sub_eq_zero (by rw [← hzero]; abel)

/-- An equivariant Hom-Lie `2`-cocycle `F` of a multiplicative Hom-Lie algebra `H` induces a
`(2,3)`-cocycle `(F, G_{ρ,F})` of `ofMultiplicativeHomLie H` with values in
`repOfMultiplicativeHomLie H M`. -/
theorem HomLieYamaguti.isTwoThreeCocycle_of_homLie (H : HomLieAlgebra R A)
    [H.IsMultiplicative] [Invertible (2 : R)] (M : HomLieRepresentation H V)
    (F : A →ₗ[R] A →ₗ[R] V) (hF : IsHomLieTwoCocycle H M F)
    (hF_twist : ∀ x y, F (H.twist x) (H.twist y) = M.twist (F x y)) :
    HomLieYamaguti.IsTwoThreeCocycle (HomLieYamaguti.ofMultiplicativeHomLie H)
      (HomLieYamaguti.repOfMultiplicativeHomLie H M) F
      (HomLieYamaguti.homLieInducedTernaryCocycle H M F) := by
  refine ⟨hF.1, ?_, hF_twist, ?_, ?_, ?_, ?_, ?_⟩
  · intro x z
    simp [HomLieYamaguti.homLieInducedTernaryCocycle_apply, H.bracket_self x, hF.1]
  · intro x y z
    have h1 := DFunLike.congr_fun (M.rho_twist (H.twist z)) (F x y)
    simp only [LinearMap.comp_apply] at h1
    simp only [ofMultiplicativeHomLie_twist, repOfMultiplicativeHomLie_twist,
      homLieInducedTernaryCocycle_apply, ← HomLieAlgebra.IsMultiplicative.map_bracket,
      hF_twist, h1, map_sub]
  · intro x y z
    simp only [ofMultiplicativeHomLie_bracket, ofMultiplicativeHomLie_twist,
      repOfMultiplicativeHomLie_rho, homLieInducedTernaryCocycle_apply]
    have hsum := congrArg (fun a => a + a) (homLie_cocycle_alt H M F hF x y z)
    simp only [add_zero] at hsum
    rw [← hsum]; abel
  · intro x y z w
    simp only [ofMultiplicativeHomLie_bracket, ofMultiplicativeHomLie_twist,
      repOfMultiplicativeHomLie_theta, homLieInducedTernaryCocycle_apply, LinearMap.comp_apply]
    have hlin : F (H.bracket (H.bracket x y) (H.twist z) +
        H.bracket (H.bracket y z) (H.twist x) +
        H.bracket (H.bracket z x) (H.twist y)) (H.twist (H.twist w)) = 0 := by
      rw [homLie_jacobi_left H x y z, map_zero, LinearMap.zero_apply]
    simp only [map_add, LinearMap.add_apply] at hlin
    have hrc := congrArg (M.rho (H.twist (H.twist w))) (homLie_cocycle_alt H M F hF x y z)
    simp only [map_add, map_sub, map_zero] at hrc
    have hdiff := congrArg₂ HSub.hSub hlin hrc
    simp only [sub_zero] at hdiff
    rw [← hdiff]; abel
  · intro x y z w
    simpa only [ofMultiplicativeHomLie_twist, ofMultiplicativeHomLie_bracket,
      ofMultiplicativeHomLie_ternary_apply, repOfMultiplicativeHomLie_rho,
      LinearMap.comp_apply] using homLie_cocycle3 H M F hF hF_twist x y z w
  · exact homLie_cocycle4 H M F hF hF_twist

end CocyclesAndHomLieFunctor

end PaperLib.Algebra.Lie
