module

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Lie–Yamaguti Algebras, Morphisms, and Representations

This module develops the foundational theory of Lie–Yamaguti algebras (formerly general Lie triple
systems or Lie triple algebras) over an arbitrary commutative ring `R`, together with their
canonical constructions from Lie algebras and left Leibniz algebras, bundled homomorphisms and
equivalences (including morphisms of morphisms), representations, morphism representations, and
concrete non-degenerate witnesses.

## Main declarations

- `LieYamagutiAlgebra`: typeclass equipping an `R`-module `L` with an alternating `R`-bilinear
  binary bracket `[x, y]` (`bracket`) and an `R`-trilinear ternary bracket `{x, y, z}` (`triple`)
  alternating in its first two arguments and satisfying Yamaguti's four defining identities.
- `LieYamagutiAlgebra.ofAntisymm`, `LieYamagutiAlgebra.ofAntisymmInvertible`,
  `LieYamagutiAlgebra.abelian`: skew-symmetry constructors under `NoZeroSMulDivisors ℤ L` or
  `Invertible (2 : R)` and the abelian Lie–Yamaguti algebra on any `R`-module.
- `LieAlgebra.toLieYamagutiAlgebra`, `LeftLeibnizAlgebra.toLieYamagutiAlgebra`: canonical
  Lie–Yamaguti algebra structures induced by any Lie algebra (`[a, b] = ⁅a, b⁆`,
  `{a, b, c} = ⁅⁅a, b⁆, c⁆`) and any left Leibniz algebra (`[a, b] = ⁅a, b⁆ - ⁅b, a⁆`,
  `{a, b, c} = -⁅⁅a, b⁆, c⁆`) over an arbitrary commutative ring `R`.
- `LieYamagutiHom`, `LieYamagutiEquiv`: bundled `R`-linear homomorphisms and equivalences of
  Lie–Yamaguti algebras preserving both brackets.
- `LieYamagutiMorphHom`, `LieYamagutiMorphEquiv`: bundled homomorphisms and equivalences between
  morphisms of Lie–Yamaguti algebras (commutative squares).
- `LieYamagutiRep`, `LieYamagutiRep.D_self`, `LieYamagutiRep.D_antisymm`,
  `LieYamagutiRep.D_comm_D`: representations `(ρ, D, θ)` of a Lie–Yamaguti algebra on an
  `R`-module `V`, together with the derived skew-symmetry and derivation-commutator identities for
  `D`.
- `LieYamagutiRep.adjoint`, `LieYamagutiRep.trivial`, `LieYamagutiRep.comap`: the adjoint
  representation, the trivial representation, and pullback along a `LieYamagutiHom`.
- `LieYamagutiMorphRep`, `LieYamagutiMorphRep.ofMorphHom`, `LieYamagutiMorphRep.adjoint`:
  representations of a morphism of Lie–Yamaguti algebras, the representation induced by a morphism
  of morphisms, and the adjoint representation of a morphism.
- `LieYamagutiAlgebra.lieTripleSystem`, `LieYamagutiAlgebra.matrix2LieYamaguti`,
  `LieYamagutiAlgebra.nonLieTripleWitness`: concrete non-degenerate witnesses over `ℚ`, exhibiting
  both a non-abelian Lie-type Lie–Yamaguti algebra on `2 × 2` matrices and a non-Lie
  Lie–Yamaguti algebra whose ternary bracket differs from the iterated binary bracket.
-/

public section

namespace PaperLib

universe u v w w₁ w₂

/-! ### Lie–Yamaguti algebras -/

/-- A Lie–Yamaguti algebra over a commutative ring `R` is an `R`-module `L` equipped with an
alternating `R`-bilinear binary bracket `bracket` (`[x, y]`) and an `R`-trilinear ternary bracket
`triple` (`{x, y, z}`), alternating in its first two arguments and satisfying Yamaguti's four
identities. -/
class LieYamagutiAlgebra (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L]
    [Module R L] where
  /-- The `R`-bilinear binary bracket `[x, y]`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- The `R`-trilinear ternary bracket `{x, y, z}`. -/
  triple : L →ₗ[R] L →ₗ[R] L →ₗ[R] L
  /-- Alternating law `[x, x] = 0` for the binary bracket. -/
  bracket_self : ∀ x : L, bracket x x = 0
  /-- Alternating law `{x, x, z} = 0` in the first two arguments of the ternary bracket. -/
  triple_self : ∀ x z : L, triple x x z = 0
  /-- Cyclic compatibility between the Jacobiator of the binary bracket and the ternary bracket:
  `[[x, y], z] + [[y, z], x] + [[z, x], y] + {x, y, z} + {y, z, x} + {z, x, y} = 0`. -/
  cyclic_bracket_triple : ∀ x y z : L,
    bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y +
      triple x y z + triple y z x + triple z x y = 0
  /-- Cyclic identity `{[x, y], z, u} + {[y, z], x, u} + {[z, x], y, u} = 0`. -/
  cyclic_triple_bracket : ∀ x y z u : L,
    triple (bracket x y) z u + triple (bracket y z) x u + triple (bracket z x) y u = 0
  /-- Derivation identity of `triple x y` on the binary bracket:
  `{x, y, [u, v]} = [{x, y, u}, v] + [u, {x, y, v}]`. -/
  triple_bracket : ∀ x y u v : L,
    triple x y (bracket u v) = bracket (triple x y u) v + bracket u (triple x y v)
  /-- Derivation identity of `triple x y` on the ternary bracket:
  `{x, y, {u, v, w}} = {{x, y, u}, v, w} + {u, {x, y, v}, w} + {u, v, {x, y, w}}`. -/
  triple_triple : ∀ x y u v w : L,
    triple x y (triple u v w) =
      triple (triple x y u) v w + triple u (triple x y v) w + triple u v (triple x y w)

attribute [simp] LieYamagutiAlgebra.bracket_self LieYamagutiAlgebra.triple_self

namespace LieYamagutiAlgebra

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
variable [LieYamagutiAlgebra R L]

/-- The binary bracket plus its swap vanishes: `[x, y] + [y, x] = 0`. -/
@[simp] theorem bracket_add_swap (x y : L) :
    bracket (R := R) x y + bracket (R := R) y x = 0 := by
  have h := bracket_self (R := R) (x + y)
  simp only [map_add, LinearMap.add_apply, bracket_self, zero_add, add_zero] at h
  rw [add_comm]; exact h

/-- Skew-symmetry of the binary bracket: `[x, y] = -[y, x]`. -/
theorem bracket_antisymm (x y : L) :
    bracket (R := R) x y = -bracket (R := R) y x :=
  eq_neg_of_add_eq_zero_left (bracket_add_swap (R := R) x y)

/-- The ternary bracket plus its swap in the first two entries vanishes:
`{x, y, z} + {y, x, z} = 0`. -/
@[simp] theorem triple_add_swap (x y z : L) :
    triple (R := R) x y z + triple (R := R) y x z = 0 := by
  have h := triple_self (R := R) (x + y) z
  simp only [map_add, LinearMap.add_apply, triple_self, zero_add, add_zero] at h
  rw [add_comm]; exact h

/-- Skew-symmetry of the ternary bracket in its first two entries: `{x, y, z} = -{y, x, z}`. -/
theorem triple_antisymm (x y z : L) :
    triple (R := R) x y z = -triple (R := R) y x z :=
  eq_neg_of_add_eq_zero_left (triple_add_swap (R := R) x y z)

end Basic

section Constructors

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- Constructs a `LieYamagutiAlgebra` from skew-symmetric binary and ternary brackets when `L` has
no `2`-torsion (`NoZeroSMulDivisors ℤ L`). -/
@[instance_reducible]
def ofAntisymm [NoZeroSMulDivisors ℤ L]
    (bracket : L →ₗ[R] L →ₗ[R] L) (triple : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (bracket_antisymm : ∀ x y : L, bracket x y = -bracket y x)
    (triple_antisymm : ∀ x y z : L, triple x y z = -triple y x z)
    (cyclic_bracket_triple : ∀ x y z : L,
      bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y +
        triple x y z + triple y z x + triple z x y = 0)
    (cyclic_triple_bracket : ∀ x y z u : L,
      triple (bracket x y) z u + triple (bracket y z) x u + triple (bracket z x) y u = 0)
    (triple_bracket : ∀ x y u v : L,
      triple x y (bracket u v) = bracket (triple x y u) v + bracket u (triple x y v))
    (triple_triple : ∀ x y u v w : L,
      triple x y (triple u v w) =
        triple (triple x y u) v w + triple u (triple x y v) w + triple u v (triple x y w)) :
    LieYamagutiAlgebra R L where
  bracket := bracket
  triple := triple
  bracket_self x := by
    have h : (2 : ℤ) • bracket x x = 0 := by
      rw [two_zsmul]; exact add_eq_zero_iff_eq_neg.mpr (bracket_antisymm x x)
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  triple_self x z := by
    have h : (2 : ℤ) • triple x x z = 0 := by
      rw [two_zsmul]; exact add_eq_zero_iff_eq_neg.mpr (triple_antisymm x x z)
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  cyclic_bracket_triple := cyclic_bracket_triple
  cyclic_triple_bracket := cyclic_triple_bracket
  triple_bracket := triple_bracket
  triple_triple := triple_triple

/-- Constructs a `LieYamagutiAlgebra` from skew-symmetric binary and ternary brackets when `2` is
invertible in the base ring `R`. -/
@[instance_reducible]
def ofAntisymmInvertible [Invertible (2 : R)]
    (bracket : L →ₗ[R] L →ₗ[R] L) (triple : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (bracket_antisymm : ∀ x y : L, bracket x y = -bracket y x)
    (triple_antisymm : ∀ x y z : L, triple x y z = -triple y x z)
    (cyclic_bracket_triple : ∀ x y z : L,
      bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y +
        triple x y z + triple y z x + triple z x y = 0)
    (cyclic_triple_bracket : ∀ x y z u : L,
      triple (bracket x y) z u + triple (bracket y z) x u + triple (bracket z x) y u = 0)
    (triple_bracket : ∀ x y u v : L,
      triple x y (bracket u v) = bracket (triple x y u) v + bracket u (triple x y v))
    (triple_triple : ∀ x y u v w : L,
      triple x y (triple u v w) =
        triple (triple x y u) v w + triple u (triple x y v) w + triple u v (triple x y w)) :
    LieYamagutiAlgebra R L where
  bracket := bracket
  triple := triple
  bracket_self x := by
    have h : (2 : R) • bracket x x = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (bracket_antisymm x x)
    calc bracket x x = ⅟(2 : R) • ((2 : R) • bracket x x) := by
            rw [smul_smul, invOf_mul_self, one_smul]
      _ = 0 := by rw [h, smul_zero]
  triple_self x z := by
    have h : (2 : R) • triple x x z = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (triple_antisymm x x z)
    calc triple x x z = ⅟(2 : R) • ((2 : R) • triple x x z) := by
            rw [smul_smul, invOf_mul_self, one_smul]
      _ = 0 := by rw [h, smul_zero]
  cyclic_bracket_triple := cyclic_bracket_triple
  cyclic_triple_bracket := cyclic_triple_bracket
  triple_bracket := triple_bracket
  triple_triple := triple_triple

end Constructors

section Abelian

/-- The abelian Lie–Yamaguti algebra structure on an `R`-module `V`, with both brackets zero. -/
@[expose, instance_reducible]
def abelian (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] :
    LieYamagutiAlgebra R V where
  bracket := 0
  triple := 0
  bracket_self _ := rfl
  triple_self _ _ := rfl
  cyclic_bracket_triple _ _ _ := by simp
  cyclic_triple_bracket _ _ _ _ := by simp
  triple_bracket _ _ _ _ := by simp
  triple_triple _ _ _ _ _ := by simp

@[simp] theorem abelian_bracket (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V]
    [Module R V] (x y : V) : (abelian R V).bracket x y = 0 := rfl

@[simp] theorem abelian_triple (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V]
    [Module R V] (x y z : V) : (abelian R V).triple x y z = 0 := rfl

end Abelian

end LieYamagutiAlgebra

/-! ### Canonical constructions from Lie algebras and left Leibniz algebras -/

namespace LieAlgebra

section ToLieYamaguti

variable (R : Type u) (g : Type v) [CommRing R] [LieRing g] [LieAlgebra R g]

private lemma lie_jacobi_left (x y z : g) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  have h1 := lie_jacobi x y z
  rw [← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆, ← lie_skew z ⁅x, y⁆] at h1
  have h2 := congrArg Neg.neg h1
  simp only [neg_add, neg_neg, neg_zero] at h2
  abel_nf at h2 ⊢
  exact h2

/-- The Lie–Yamaguti algebra induced by a Lie algebra `g` over `R`, with binary bracket
`[a, b] = ⁅a, b⁆` and ternary bracket `{a, b, c} = ⁅⁅a, b⁆, c⁆`. -/
@[expose, instance_reducible]
def toLieYamagutiAlgebra : LieYamagutiAlgebra R g where
  bracket :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⁅a, b⁆
          map_add' := fun b c ↦ lie_add a b c
          map_smul' := fun r b ↦ lie_smul r a b }
      map_add' := fun a b ↦ by ext c; exact add_lie a b c
      map_smul' := fun r a ↦ by ext c; exact smul_lie r a c }
  triple :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun c ↦ ⁅⁅a, b⁆, c⁆
              map_add' := fun c d ↦ lie_add ⁅a, b⁆ c d
              map_smul' := fun r c ↦ lie_smul r ⁅a, b⁆ c }
          map_add' := fun b c ↦ by ext d; simp [lie_add, add_lie]
          map_smul' := fun r b ↦ by ext d; simp [lie_smul, smul_lie] }
      map_add' := fun a b ↦ by ext c d; simp [add_lie]
      map_smul' := fun r a ↦ by ext c d; simp [smul_lie] }
  bracket_self x := lie_self x
  triple_self x z := by simp
  cyclic_bracket_triple x y z := by
    change ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ +
        ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0
    have hj := lie_jacobi_left g x y z
    calc ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ +
          ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆
        = (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) +
            (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) := by abel
      _ = 0 := by rw [hj, add_zero]
  cyclic_triple_bracket x y z u := by
    change ⁅⁅⁅x, y⁆, z⁆, u⁆ + ⁅⁅⁅y, z⁆, x⁆, u⁆ + ⁅⁅⁅z, x⁆, y⁆, u⁆ = 0
    rw [← add_lie, ← add_lie, lie_jacobi_left g x y z, zero_lie]
  triple_bracket x y u v := by
    change ⁅⁅x, y⁆, ⁅u, v⁆⁆ = ⁅⁅⁅x, y⁆, u⁆, v⁆ + ⁅u, ⁅⁅x, y⁆, v⁆⁆
    exact leibniz_lie ⁅x, y⁆ u v
  triple_triple x y u v w := by
    change ⁅⁅x, y⁆, ⁅⁅u, v⁆, w⁆⁆ =
      ⁅⁅⁅⁅x, y⁆, u⁆, v⁆, w⁆ + ⁅⁅u, ⁅⁅x, y⁆, v⁆⁆, w⁆ + ⁅⁅u, v⁆, ⁅⁅x, y⁆, w⁆⁆
    rw [leibniz_lie ⁅x, y⁆ ⁅u, v⁆ w, leibniz_lie ⁅x, y⁆ u v, add_lie]

@[simp] theorem toLieYamagutiAlgebra_bracket (a b : g) :
    (toLieYamagutiAlgebra R g).bracket a b = ⁅a, b⁆ := rfl

@[simp] theorem toLieYamagutiAlgebra_triple (a b c : g) :
    (toLieYamagutiAlgebra R g).triple a b c = ⁅⁅a, b⁆, c⁆ := rfl

end ToLieYamaguti

end LieAlgebra

namespace LeftLeibnizAlgebra

section ToLieYamaguti

variable (R : Type u) (g : Type v) [CommRing R] [LeftLeibnizRing g] [LeftLeibnizAlgebra R g]

private lemma lie_add_swap_lie (a b c : g) : ⁅⁅a, b⁆ + ⁅b, a⁆, c⁆ = 0 := by
  have h := LeftLeibnizRing.lie_self_lie (a + b) c
  simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
    LeftLeibnizRing.lie_self_lie, zero_add, add_zero] at h
  rw [LeftLeibnizRing.add_lie, add_comm]; exact h

private lemma lie_swap_lie (a b c : g) : ⁅⁅b, a⁆, c⁆ = -⁅⁅a, b⁆, c⁆ :=
  eq_neg_of_add_eq_zero_right (by rw [← LeftLeibnizRing.add_lie]; exact lie_add_swap_lie g a b c)

private lemma lie_lie_left_eq_sub (a b c : g) : ⁅⁅a, b⁆, c⁆ = ⁅a, ⁅b, c⁆⁆ - ⁅b, ⁅a, c⁆⁆ :=
  eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie a b c).symm

/-- The Lie–Yamaguti algebra induced by any left Leibniz algebra `g` over an arbitrary commutative
ring `R`, with binary bracket `[a, b] = ⁅a, b⁆ - ⁅b, a⁆` and ternary bracket
`{a, b, c} = -⁅⁅a, b⁆, c⁆`. -/
@[expose, instance_reducible]
def toLieYamagutiAlgebra : LieYamagutiAlgebra R g where
  bracket :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⁅a, b⁆ - ⁅b, a⁆
          map_add' := fun b c ↦ by
            simp only [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie]; abel
          map_smul' := fun r b ↦ by
            simp only [LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie,
              RingHom.id_apply, smul_sub] }
      map_add' := fun a b ↦ by
        ext c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add]
        abel
      map_smul' := fun r a ↦ by
        ext c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, smul_sub] }
  triple :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun c ↦ -⁅⁅a, b⁆, c⁆
              map_add' := fun c d ↦ by simp only [LeftLeibnizRing.lie_add, neg_add]
              map_smul' := fun r c ↦ by
                simp only [LeftLeibnizAlgebra.lie_smul, RingHom.id_apply, smul_neg] }
          map_add' := fun b c ↦ by
            ext d
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
              LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie, neg_add]
          map_smul' := fun r b ↦ by
            ext d
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie, smul_neg] }
      map_add' := fun a b ↦ by
        ext c d
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          LeftLeibnizRing.add_lie, neg_add]
      map_smul' := fun r a ↦ by
        ext c d
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          LeftLeibnizAlgebra.smul_lie, smul_neg] }
  bracket_self x := sub_self ⁅x, x⁆
  triple_self x z := by
    change -⁅⁅x, x⁆, z⁆ = 0
    rw [LeftLeibnizRing.lie_self_lie, neg_zero]
  cyclic_bracket_triple x y z := by
    change (⁅⁅x, y⁆ - ⁅y, x⁆, z⁆ - ⁅z, ⁅x, y⁆ - ⁅y, x⁆⁆) +
        (⁅⁅y, z⁆ - ⁅z, y⁆, x⁆ - ⁅x, ⁅y, z⁆ - ⁅z, y⁆⁆) +
        (⁅⁅z, x⁆ - ⁅x, z⁆, y⁆ - ⁅y, ⁅z, x⁆ - ⁅x, z⁆⁆) +
        (-⁅⁅x, y⁆, z⁆) + (-⁅⁅y, z⁆, x⁆) + (-⁅⁅z, x⁆, y⁆) = 0
    simp only [LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub,
      lie_swap_lie g x y z, lie_swap_lie g y z x, lie_swap_lie g z x y, sub_neg_eq_add]
    rw [lie_lie_left_eq_sub g x y z, lie_lie_left_eq_sub g y z x, lie_lie_left_eq_sub g z x y]
    abel
  cyclic_triple_bracket x y z u := by
    change (-⁅⁅⁅x, y⁆ - ⁅y, x⁆, z⁆, u⁆) +
        (-⁅⁅⁅y, z⁆ - ⁅z, y⁆, x⁆, u⁆) +
        (-⁅⁅⁅z, x⁆ - ⁅x, z⁆, y⁆, u⁆) = 0
    have hstep : ∀ a b c : g,
        ⁅⁅⁅a, b⁆ - ⁅b, a⁆, c⁆, u⁆ =
          (⁅a, ⁅b, ⁅c, u⁆⁆⁆ - ⁅b, ⁅a, ⁅c, u⁆⁆⁆ - ⁅c, ⁅a, ⁅b, u⁆⁆⁆ + ⁅c, ⁅b, ⁅a, u⁆⁆⁆) +
          (⁅a, ⁅b, ⁅c, u⁆⁆⁆ - ⁅b, ⁅a, ⁅c, u⁆⁆⁆ - ⁅c, ⁅a, ⁅b, u⁆⁆⁆ + ⁅c, ⁅b, ⁅a, u⁆⁆⁆) := by
      intro a b c
      rw [LeftLeibnizRing.sub_lie, lie_swap_lie g a b c, sub_neg_eq_add,
        LeftLeibnizRing.add_lie]
      have hcore : ⁅⁅⁅a, b⁆, c⁆, u⁆ =
          ⁅a, ⁅b, ⁅c, u⁆⁆⁆ - ⁅b, ⁅a, ⁅c, u⁆⁆⁆ - ⁅c, ⁅a, ⁅b, u⁆⁆⁆ + ⁅c, ⁅b, ⁅a, u⁆⁆⁆ := by
        rw [lie_lie_left_eq_sub g ⁅a, b⁆ c u, lie_lie_left_eq_sub g a b ⁅c, u⁆,
          lie_lie_left_eq_sub g a b u, LeftLeibnizRing.lie_sub]
        abel
      rw [hcore]
    rw [hstep x y z, hstep y z x, hstep z x y]
    abel
  triple_bracket x y u v := by
    change -⁅⁅x, y⁆, ⁅u, v⁆ - ⁅v, u⁆⁆ =
      (⁅-⁅⁅x, y⁆, u⁆, v⁆ - ⁅v, -⁅⁅x, y⁆, u⁆⁆) + (⁅u, -⁅⁅x, y⁆, v⁆⁆ - ⁅-⁅⁅x, y⁆, v⁆, u⁆)
    rw [LeftLeibnizRing.lie_sub, LeftLeibnizRing.leibniz_lie ⁅x, y⁆ u v,
      LeftLeibnizRing.leibniz_lie ⁅x, y⁆ v u]
    simp only [LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg]
    abel
  triple_triple x y u v w := by
    change -⁅⁅x, y⁆, -⁅⁅u, v⁆, w⁆⁆ =
      (-⁅⁅-⁅⁅x, y⁆, u⁆, v⁆, w⁆) + (-⁅⁅u, -⁅⁅x, y⁆, v⁆⁆, w⁆) + (-⁅⁅u, v⁆, -⁅⁅x, y⁆, w⁆⁆)
    simp only [LeftLeibnizRing.lie_neg, LeftLeibnizRing.neg_lie, neg_neg]
    rw [LeftLeibnizRing.leibniz_lie ⁅x, y⁆ ⁅u, v⁆ w, LeftLeibnizRing.leibniz_lie ⁅x, y⁆ u v,
      LeftLeibnizRing.add_lie]

@[simp] theorem toLieYamagutiAlgebra_bracket (a b : g) :
    (toLieYamagutiAlgebra R g).bracket a b = ⁅a, b⁆ - ⁅b, a⁆ := rfl

@[simp] theorem toLieYamagutiAlgebra_triple (a b c : g) :
    (toLieYamagutiAlgebra R g).triple a b c = -⁅⁅a, b⁆, c⁆ := rfl

end ToLieYamaguti

end LeftLeibnizAlgebra

/-! ### Morphisms and equivalences of Lie–Yamaguti algebras -/

/-- An `R`-linear homomorphism between Lie–Yamaguti algebras preserving both the binary bracket
and the ternary bracket. -/
structure LieYamagutiHom (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
    [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂] extends L₁ →ₗ[R] L₂ where
  /-- Preservation of the binary bracket. -/
  map_bracket' : ∀ x y : L₁,
    toFun (LieYamagutiAlgebra.bracket (R := R) x y) =
      LieYamagutiAlgebra.bracket (R := R) (toFun x) (toFun y)
  /-- Preservation of the ternary bracket. -/
  map_triple' : ∀ x y z : L₁,
    toFun (LieYamagutiAlgebra.triple (R := R) x y z) =
      LieYamagutiAlgebra.triple (R := R) (toFun x) (toFun y) (toFun z)

namespace LieYamagutiHom

section Basic

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
variable [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
variable [AddCommGroup L₃] [Module R L₃] [LieYamagutiAlgebra R L₃]

attribute [coe] LieYamagutiHom.toLinearMap

/-- Coercion from a `LieYamagutiHom` to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (LieYamagutiHom R L₁ L₂) (L₁ →ₗ[R] L₂) :=
  ⟨LieYamagutiHom.toLinearMap⟩

/-- `FunLike` instance on `LieYamagutiHom`. -/
instance instFunLike : FunLike (LieYamagutiHom R L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `LieYamagutiHom`. -/
@[expose] instance instLinearMapClass : LinearMapClass (LieYamagutiHom R L₁ L₂) R L₁ L₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

theorem toFun_eq_coe (f : LieYamagutiHom R L₁ L₂) : f.toFun = ⇑f := rfl

@[simp] theorem toLinearMap_apply (f : LieYamagutiHom R L₁ L₂) (x : L₁) :
    f.toLinearMap x = f x := rfl

@[simp] theorem mk_apply (f : L₁ →ₗ[R] L₂) (hb ht) (x : L₁) :
    (⟨f, hb, ht⟩ : LieYamagutiHom R L₁ L₂) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : L₁ →ₗ[R] L₂) (hb ht) :
    (⟨f, hb, ht⟩ : LieYamagutiHom R L₁ L₂).toLinearMap = f := rfl

@[simp] theorem map_bracket (f : LieYamagutiHom R L₁ L₂) (x y : L₁) :
    f (LieYamagutiAlgebra.bracket (R := R) x y) =
      LieYamagutiAlgebra.bracket (R := R) (f x) (f y) :=
  f.map_bracket' x y

@[simp] theorem map_triple (f : LieYamagutiHom R L₁ L₂) (x y z : L₁) :
    f (LieYamagutiAlgebra.triple (R := R) x y z) =
      LieYamagutiAlgebra.triple (R := R) (f x) (f y) (f z) :=
  f.map_triple' x y z

/-- Two Lie–Yamaguti algebra homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : LieYamagutiHom R L₁ L₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The identity Lie–Yamaguti algebra homomorphism on `L₁`. -/
@[expose] def id : LieYamagutiHom R L₁ L₁ where
  toLinearMap := LinearMap.id
  map_bracket' _ _ := rfl
  map_triple' _ _ _ := rfl

@[simp] theorem id_apply (x : L₁) : (id : LieYamagutiHom R L₁ L₁) x = x := rfl

@[simp] theorem toLinearMap_id :
    (id : LieYamagutiHom R L₁ L₁).toLinearMap = LinearMap.id := rfl

/-- The zero homomorphism between Lie–Yamaguti algebras. -/
instance instZero : Zero (LieYamagutiHom R L₁ L₂) :=
  ⟨{ toLinearMap := 0
     map_bracket' := fun _ _ ↦ by simp
     map_triple' := fun _ _ _ ↦ by simp }⟩

@[simp] theorem zero_apply (x : L₁) : (0 : LieYamagutiHom R L₁ L₂) x = 0 := rfl

/-- `LieYamagutiHom R L₁ L₂` is inhabited by the zero homomorphism. -/
instance instInhabited : Inhabited (LieYamagutiHom R L₁ L₂) := ⟨0⟩

/-- Composition of Lie–Yamaguti algebra homomorphisms. -/
@[expose] def comp (f : LieYamagutiHom R L₂ L₃) (g : LieYamagutiHom R L₁ L₂) :
    LieYamagutiHom R L₁ L₃ where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_bracket' _ _ := by simp
  map_triple' _ _ _ := by simp

@[simp] theorem comp_apply (f : LieYamagutiHom R L₂ L₃) (g : LieYamagutiHom R L₁ L₂) (x : L₁) :
    f.comp g x = f (g x) := rfl

@[simp] theorem toLinearMap_comp (f : LieYamagutiHom R L₂ L₃) (g : LieYamagutiHom R L₁ L₂) :
    (f.comp g).toLinearMap = f.toLinearMap.comp g.toLinearMap := rfl

@[simp] theorem comp_id (f : LieYamagutiHom R L₁ L₂) : f.comp id = f := rfl

@[simp] theorem id_comp (f : LieYamagutiHom R L₁ L₂) : id.comp f = f := rfl

@[simp] theorem comp_assoc {L₄ : Type*} [AddCommGroup L₄] [Module R L₄] [LieYamagutiAlgebra R L₄]
    (f : LieYamagutiHom R L₃ L₄) (g : LieYamagutiHom R L₂ L₃) (h : LieYamagutiHom R L₁ L₂) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

end Basic

end LieYamagutiHom

/-- An `R`-linear equivalence between Lie–Yamaguti algebras preserving both brackets. -/
structure LieYamagutiEquiv (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
    [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂] extends L₁ ≃ₗ[R] L₂ where
  /-- Preservation of the binary bracket. -/
  map_bracket' : ∀ x y : L₁,
    toFun (LieYamagutiAlgebra.bracket (R := R) x y) =
      LieYamagutiAlgebra.bracket (R := R) (toFun x) (toFun y)
  /-- Preservation of the ternary bracket. -/
  map_triple' : ∀ x y z : L₁,
    toFun (LieYamagutiAlgebra.triple (R := R) x y z) =
      LieYamagutiAlgebra.triple (R := R) (toFun x) (toFun y) (toFun z)

namespace LieYamagutiEquiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
variable [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
variable [AddCommGroup L₃] [Module R L₃] [LieYamagutiAlgebra R L₃]

/-- Reinterprets a `LieYamagutiEquiv` as a `LieYamagutiHom`. -/
@[expose] def toLieYamagutiHom (e : LieYamagutiEquiv R L₁ L₂) : LieYamagutiHom R L₁ L₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_bracket' := e.map_bracket'
  map_triple' := e.map_triple'

attribute [coe] LieYamagutiEquiv.toLinearEquiv

/-- Coercion from a `LieYamagutiEquiv` to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (LieYamagutiEquiv R L₁ L₂) (L₁ ≃ₗ[R] L₂) :=
  ⟨LieYamagutiEquiv.toLinearEquiv⟩

/-- `EquivLike` instance on `LieYamagutiEquiv`. -/
instance instEquivLike : EquivLike (LieYamagutiEquiv R L₁ L₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `LieYamagutiEquiv`. -/
@[expose] instance instLinearEquivClass : LinearEquivClass (LieYamagutiEquiv R L₁ L₂) R L₁ L₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

theorem toFun_eq_coe (e : LieYamagutiEquiv R L₁ L₂) : e.toFun = ⇑e := rfl

@[simp] theorem toLinearEquiv_apply (e : LieYamagutiEquiv R L₁ L₂) (x : L₁) :
    e.toLinearEquiv x = e x := rfl

@[simp] theorem toLieYamagutiHom_apply (e : LieYamagutiEquiv R L₁ L₂) (x : L₁) :
    e.toLieYamagutiHom x = e x := rfl

@[simp] theorem mk_apply (e : L₁ ≃ₗ[R] L₂) (hb ht) (x : L₁) :
    (⟨e, hb, ht⟩ : LieYamagutiEquiv R L₁ L₂) x = e x := rfl

@[simp] theorem map_bracket (e : LieYamagutiEquiv R L₁ L₂) (x y : L₁) :
    e (LieYamagutiAlgebra.bracket (R := R) x y) =
      LieYamagutiAlgebra.bracket (R := R) (e x) (e y) :=
  e.map_bracket' x y

@[simp] theorem map_triple (e : LieYamagutiEquiv R L₁ L₂) (x y z : L₁) :
    e (LieYamagutiAlgebra.triple (R := R) x y z) =
      LieYamagutiAlgebra.triple (R := R) (e x) (e y) (e z) :=
  e.map_triple' x y z

/-- Two Lie–Yamaguti algebra equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : LieYamagutiEquiv R L₁ L₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity Lie–Yamaguti algebra equivalence on `L₁`. -/
@[expose] def refl : LieYamagutiEquiv R L₁ L₁ where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_bracket' _ _ := rfl
  map_triple' _ _ _ := rfl

@[simp] theorem refl_apply (x : L₁) : (refl : LieYamagutiEquiv R L₁ L₁) x = x := rfl

@[simp] theorem toLieYamagutiHom_refl :
    (refl : LieYamagutiEquiv R L₁ L₁).toLieYamagutiHom = LieYamagutiHom.id := rfl

/-- `LieYamagutiEquiv R L₁ L₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (LieYamagutiEquiv R L₁ L₁) := ⟨refl⟩

/-- The inverse of a Lie–Yamaguti algebra equivalence. -/
@[expose, symm]
def symm (e : LieYamagutiEquiv R L₁ L₂) : LieYamagutiEquiv R L₂ L₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_bracket' x y := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hxy : e (e.toLinearEquiv.symm (LieYamagutiAlgebra.bracket (R := R) x y)) =
        LieYamagutiAlgebra.bracket (R := R) x y := e.toLinearEquiv.apply_symm_apply _
    change e (e.toLinearEquiv.symm (LieYamagutiAlgebra.bracket (R := R) x y)) =
      e (LieYamagutiAlgebra.bracket (R := R) (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [hxy, map_bracket, hx, hy]
  map_triple' x y z := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hz : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    have hxyz : e (e.toLinearEquiv.symm (LieYamagutiAlgebra.triple (R := R) x y z)) =
        LieYamagutiAlgebra.triple (R := R) x y z := e.toLinearEquiv.apply_symm_apply _
    change e (e.toLinearEquiv.symm (LieYamagutiAlgebra.triple (R := R) x y z)) =
      e (LieYamagutiAlgebra.triple (R := R)
        (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) (e.toLinearEquiv.symm z))
    rw [hxyz, map_triple, hx, hy, hz]

@[simp] theorem symm_apply_apply (e : LieYamagutiEquiv R L₁ L₂) (x : L₁) :
    LieYamagutiEquiv.symm e (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : LieYamagutiEquiv R L₁ L₂) (x : L₂) :
    e (LieYamagutiEquiv.symm e x) = x := e.toLinearEquiv.apply_symm_apply x

@[simp] theorem symm_symm (e : LieYamagutiEquiv R L₁ L₂) :
    LieYamagutiEquiv.symm (LieYamagutiEquiv.symm e) = e := rfl

@[simp] theorem symm_refl :
    LieYamagutiEquiv.symm (refl : LieYamagutiEquiv R L₁ L₁) = refl := rfl

/-- Composition of Lie–Yamaguti algebra equivalences. -/
@[expose, trans]
def trans (e₁ : LieYamagutiEquiv R L₁ L₂) (e₂ : LieYamagutiEquiv R L₂ L₃) :
    LieYamagutiEquiv R L₁ L₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_bracket' _ _ := by simp
  map_triple' _ _ _ := by simp

@[simp] theorem trans_apply (e₁ : LieYamagutiEquiv R L₁ L₂) (e₂ : LieYamagutiEquiv R L₂ L₃)
    (x : L₁) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem toLieYamagutiHom_trans (e₁ : LieYamagutiEquiv R L₁ L₂)
    (e₂ : LieYamagutiEquiv R L₂ L₃) :
    (e₁.trans e₂).toLieYamagutiHom = e₂.toLieYamagutiHom.comp e₁.toLieYamagutiHom := rfl

@[simp] theorem refl_trans (e : LieYamagutiEquiv R L₁ L₂) : refl.trans e = e := rfl

@[simp] theorem trans_refl (e : LieYamagutiEquiv R L₁ L₂) : e.trans refl = e := rfl

@[simp] theorem self_trans_symm (e : LieYamagutiEquiv R L₁ L₂) :
    e.trans (LieYamagutiEquiv.symm e) = refl := ext e.symm_apply_apply

@[simp] theorem symm_trans_self (e : LieYamagutiEquiv R L₁ L₂) :
    (LieYamagutiEquiv.symm e).trans e = refl := ext e.apply_symm_apply

end LieYamagutiEquiv

/-! ### Morphisms and equivalences between Lie–Yamaguti algebra morphisms -/

/-- A homomorphism from a Lie–Yamaguti algebra morphism `φ : L₁ → L₂` to `φ' : L₁' → L₂'` is a pair
`(fst, snd)` of Lie–Yamaguti algebra homomorphisms making the square `φ' ∘ fst = snd ∘ φ`
commute. -/
@[ext]
structure LieYamagutiMorphHom {R : Type u} {L₁ : Type v} {L₂ : Type w}
    {L₁' : Type w₁} {L₂' : Type w₂} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
    [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
    [AddCommGroup L₁'] [Module R L₁'] [LieYamagutiAlgebra R L₁']
    [AddCommGroup L₂'] [Module R L₂'] [LieYamagutiAlgebra R L₂']
    (φ : LieYamagutiHom R L₁ L₂) (φ' : LieYamagutiHom R L₁' L₂') where
  /-- Homomorphism on the domain algebras `L₁ → L₁'`. -/
  fst : LieYamagutiHom R L₁ L₁'
  /-- Homomorphism on the codomain algebras `L₂ → L₂'`. -/
  snd : LieYamagutiHom R L₂ L₂'
  /-- Commutativity of the morphism square `φ' ∘ fst = snd ∘ φ`. -/
  comm : φ'.comp fst = snd.comp φ

namespace LieYamagutiMorphHom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₁' : Type w₁} {L₂' : Type w₂}
variable {L₁'' L₂'' : Type*} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
variable [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
variable [AddCommGroup L₁'] [Module R L₁'] [LieYamagutiAlgebra R L₁']
variable [AddCommGroup L₂'] [Module R L₂'] [LieYamagutiAlgebra R L₂']
variable [AddCommGroup L₁''] [Module R L₁''] [LieYamagutiAlgebra R L₁'']
variable [AddCommGroup L₂''] [Module R L₂''] [LieYamagutiAlgebra R L₂'']

/-- Pointwise form of the commutative square `φ' (h.fst x) = h.snd (φ x)`. -/
theorem comm_apply {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (h : LieYamagutiMorphHom φ φ') (x : L₁) : φ' (h.fst x) = h.snd (φ x) :=
  DFunLike.congr_fun h.comm x

/-- The identity morphism on a Lie–Yamaguti algebra morphism `φ`. -/
@[expose] def id (φ : LieYamagutiHom R L₁ L₂) : LieYamagutiMorphHom φ φ where
  fst := LieYamagutiHom.id
  snd := LieYamagutiHom.id
  comm := rfl

@[simp] theorem id_fst (φ : LieYamagutiHom R L₁ L₂) : (id φ).fst = LieYamagutiHom.id := rfl

@[simp] theorem id_snd (φ : LieYamagutiHom R L₁ L₂) : (id φ).snd = LieYamagutiHom.id := rfl

/-- `LieYamagutiMorphHom φ φ` is inhabited by `id φ`. -/
instance instInhabited (φ : LieYamagutiHom R L₁ L₂) :
    Inhabited (LieYamagutiMorphHom φ φ) := ⟨id φ⟩

/-- Composition of homomorphisms between Lie–Yamaguti algebra morphisms. -/
@[expose] def comp {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    {φ'' : LieYamagutiHom R L₁'' L₂''}
    (g : LieYamagutiMorphHom φ' φ'') (f : LieYamagutiMorphHom φ φ') :
    LieYamagutiMorphHom φ φ'' where
  fst := g.fst.comp f.fst
  snd := g.snd.comp f.snd
  comm := by
    rw [← LieYamagutiHom.comp_assoc, g.comm, LieYamagutiHom.comp_assoc, f.comm,
      ← LieYamagutiHom.comp_assoc]

@[simp] theorem comp_fst {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    {φ'' : LieYamagutiHom R L₁'' L₂''}
    (g : LieYamagutiMorphHom φ' φ'') (f : LieYamagutiMorphHom φ φ') :
    (g.comp f).fst = g.fst.comp f.fst := rfl

@[simp] theorem comp_snd {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    {φ'' : LieYamagutiHom R L₁'' L₂''}
    (g : LieYamagutiMorphHom φ' φ'') (f : LieYamagutiMorphHom φ φ') :
    (g.comp f).snd = g.snd.comp f.snd := rfl

@[simp] theorem comp_id {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (f : LieYamagutiMorphHom φ φ') : f.comp (id φ) = f := rfl

@[simp] theorem id_comp {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (f : LieYamagutiMorphHom φ φ') : (id φ').comp f = f := rfl

end LieYamagutiMorphHom

/-- An equivalence between two Lie–Yamaguti algebra morphisms `φ : L₁ → L₂` and `φ' : L₁' → L₂'`
is a pair `(fst, snd)` of Lie–Yamaguti algebra equivalences making the square commute. -/
@[ext]
structure LieYamagutiMorphEquiv {R : Type u} {L₁ : Type v} {L₂ : Type w}
    {L₁' : Type w₁} {L₂' : Type w₂} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
    [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
    [AddCommGroup L₁'] [Module R L₁'] [LieYamagutiAlgebra R L₁']
    [AddCommGroup L₂'] [Module R L₂'] [LieYamagutiAlgebra R L₂']
    (φ : LieYamagutiHom R L₁ L₂) (φ' : LieYamagutiHom R L₁' L₂') where
  /-- Equivalence on the domain algebras `L₁ ≃ L₁'`. -/
  fst : LieYamagutiEquiv R L₁ L₁'
  /-- Equivalence on the codomain algebras `L₂ ≃ L₂'`. -/
  snd : LieYamagutiEquiv R L₂ L₂'
  /-- Commutativity of the equivalence square `φ' ∘ fst = snd ∘ φ`. -/
  comm : φ'.comp fst.toLieYamagutiHom = snd.toLieYamagutiHom.comp φ

namespace LieYamagutiMorphEquiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₁' : Type w₁} {L₂' : Type w₂}
variable {L₁'' L₂'' : Type*} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
variable [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
variable [AddCommGroup L₁'] [Module R L₁'] [LieYamagutiAlgebra R L₁']
variable [AddCommGroup L₂'] [Module R L₂'] [LieYamagutiAlgebra R L₂']
variable [AddCommGroup L₁''] [Module R L₁''] [LieYamagutiAlgebra R L₁'']
variable [AddCommGroup L₂''] [Module R L₂''] [LieYamagutiAlgebra R L₂'']

/-- Pointwise form of the commutative square `φ' (e.fst x) = e.snd (φ x)`. -/
theorem comm_apply {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') (x : L₁) : φ' (e.fst x) = e.snd (φ x) :=
  DFunLike.congr_fun e.comm x

/-- Reinterprets a `LieYamagutiMorphEquiv` as a `LieYamagutiMorphHom`. -/
@[expose] def toMorphHom {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : LieYamagutiMorphHom φ φ' where
  fst := e.fst.toLieYamagutiHom
  snd := e.snd.toLieYamagutiHom
  comm := e.comm

@[simp] theorem toMorphHom_fst {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : e.toMorphHom.fst = e.fst.toLieYamagutiHom := rfl

@[simp] theorem toMorphHom_snd {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : e.toMorphHom.snd = e.snd.toLieYamagutiHom := rfl

/-- The identity equivalence on a Lie–Yamaguti algebra morphism `φ`. -/
@[expose] def refl (φ : LieYamagutiHom R L₁ L₂) : LieYamagutiMorphEquiv φ φ where
  fst := LieYamagutiEquiv.refl
  snd := LieYamagutiEquiv.refl
  comm := rfl

@[simp] theorem refl_fst (φ : LieYamagutiHom R L₁ L₂) :
    (refl φ).fst = LieYamagutiEquiv.refl := rfl

@[simp] theorem refl_snd (φ : LieYamagutiHom R L₁ L₂) :
    (refl φ).snd = LieYamagutiEquiv.refl := rfl

/-- `LieYamagutiMorphEquiv φ φ` is inhabited by `refl φ`. -/
instance instInhabited (φ : LieYamagutiHom R L₁ L₂) :
    Inhabited (LieYamagutiMorphEquiv φ φ) := ⟨refl φ⟩

/-- The inverse of a `LieYamagutiMorphEquiv`. -/
@[expose, symm]
def symm {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : LieYamagutiMorphEquiv φ' φ where
  fst := e.fst.symm
  snd := e.snd.symm
  comm := by
    ext x
    simp only [LieYamagutiHom.comp_apply, LieYamagutiEquiv.toLieYamagutiHom_apply]
    have h := e.comm_apply (e.fst.symm x)
    rw [LieYamagutiEquiv.apply_symm_apply] at h
    calc φ (e.fst.symm x) = e.snd.symm (e.snd (φ (e.fst.symm x))) :=
            (e.snd.symm_apply_apply _).symm
      _ = e.snd.symm (φ' x) := by rw [← h]

@[simp] theorem symm_fst {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : e.symm.fst = e.fst.symm := rfl

@[simp] theorem symm_snd {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : e.symm.snd = e.snd.symm := rfl

@[simp] theorem symm_symm {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : e.symm.symm = e := rfl

/-- Composition of equivalences between Lie–Yamaguti algebra morphisms. -/
@[expose, trans]
def trans {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    {φ'' : LieYamagutiHom R L₁'' L₂''}
    (e₁ : LieYamagutiMorphEquiv φ φ') (e₂ : LieYamagutiMorphEquiv φ' φ'') :
    LieYamagutiMorphEquiv φ φ'' where
  fst := e₁.fst.trans e₂.fst
  snd := e₁.snd.trans e₂.snd
  comm := by
    rw [LieYamagutiEquiv.toLieYamagutiHom_trans, LieYamagutiEquiv.toLieYamagutiHom_trans,
      ← LieYamagutiHom.comp_assoc, e₂.comm, LieYamagutiHom.comp_assoc, e₁.comm,
      ← LieYamagutiHom.comp_assoc]

@[simp] theorem trans_fst {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    {φ'' : LieYamagutiHom R L₁'' L₂''}
    (e₁ : LieYamagutiMorphEquiv φ φ') (e₂ : LieYamagutiMorphEquiv φ' φ'') :
    (e₁.trans e₂).fst = e₁.fst.trans e₂.fst := rfl

@[simp] theorem trans_snd {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    {φ'' : LieYamagutiHom R L₁'' L₂''}
    (e₁ : LieYamagutiMorphEquiv φ φ') (e₂ : LieYamagutiMorphEquiv φ' φ'') :
    (e₁.trans e₂).snd = e₁.snd.trans e₂.snd := rfl

@[simp] theorem refl_trans {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : (refl φ).trans e = e := rfl

@[simp] theorem trans_refl {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : e.trans (refl φ') = e := rfl

@[simp] theorem self_trans_symm {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : e.trans e.symm = refl φ := by
  ext x <;> simp

@[simp] theorem symm_trans_self {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (e : LieYamagutiMorphEquiv φ φ') : e.symm.trans e = refl φ' := by
  ext x <;> simp

end LieYamagutiMorphEquiv

/-! ### Representations of Lie–Yamaguti algebras and morphisms -/

/-- A representation of a Lie–Yamaguti algebra `L` over `R` on an `R`-module `V` consists of an
`R`-linear map `ρ : L →ₗ[R] Module.End R V` and two `R`-bilinear maps
`D, θ : L →ₗ[R] L →ₗ[R] Module.End R V` satisfying Yamaguti's seven representation axioms. -/
@[ext]
structure LieYamagutiRep (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [AddCommGroup L] [Module R L] [LieYamagutiAlgebra R L]
    [AddCommGroup V] [Module R V] where
  /-- The binary representation map `ρ : L → End_R(V)`. -/
  rho : L →ₗ[R] Module.End R V
  /-- The bilinear derivation-action map `D : L × L → End_R(V)`. -/
  D : L →ₗ[R] L →ₗ[R] Module.End R V
  /-- The bilinear action map `θ : L × L → End_R(V)`. -/
  theta : L →ₗ[R] L →ₗ[R] Module.End R V
  /-- Axiom (1): `D x y - θ y x + θ x y + ρ [x, y] - ρ x ∘ₗ ρ y + ρ y ∘ₗ ρ x = 0`. -/
  ax_one : ∀ x y : L,
    D x y - theta y x + theta x y + rho (LieYamagutiAlgebra.bracket (R := R) x y) -
      rho x ∘ₗ rho y + rho y ∘ₗ rho x = 0
  /-- Axiom (2): `D [x, y] z + D [y, z] x + D [z, x] y = 0`. -/
  ax_two : ∀ x y z : L,
    D (LieYamagutiAlgebra.bracket (R := R) x y) z +
      D (LieYamagutiAlgebra.bracket (R := R) y z) x +
      D (LieYamagutiAlgebra.bracket (R := R) z x) y = 0
  /-- Axiom (3): `θ [x, y] z = θ x z ∘ₗ ρ y - θ y z ∘ₗ ρ x`. -/
  ax_three : ∀ x y z : L,
    theta (LieYamagutiAlgebra.bracket (R := R) x y) z =
      theta x z ∘ₗ rho y - theta y z ∘ₗ rho x
  /-- Axiom (4): `D x y ∘ₗ ρ z = ρ z ∘ₗ D x y + ρ {x, y, z}`. -/
  ax_four : ∀ x y z : L,
    D x y ∘ₗ rho z = rho z ∘ₗ D x y + rho (LieYamagutiAlgebra.triple (R := R) x y z)
  /-- Axiom (5): `θ x [y, z] = ρ y ∘ₗ θ x z - ρ z ∘ₗ θ x y`. -/
  ax_five : ∀ x y z : L,
    theta x (LieYamagutiAlgebra.bracket (R := R) y z) =
      rho y ∘ₗ theta x z - rho z ∘ₗ theta x y
  /-- Axiom (6): `D x y ∘ₗ θ u v = θ u v ∘ₗ D x y + θ {x, y, u} v + θ u {x, y, v}`. -/
  ax_six : ∀ x y u v : L,
    D x y ∘ₗ theta u v =
      theta u v ∘ₗ D x y +
        theta (LieYamagutiAlgebra.triple (R := R) x y u) v +
        theta u (LieYamagutiAlgebra.triple (R := R) x y v)
  /-- Axiom (7): `θ x {y, z, u} = θ z u ∘ₗ θ x y - θ y u ∘ₗ θ x z + D y z ∘ₗ θ x u`. -/
  ax_seven : ∀ x y z u : L,
    theta x (LieYamagutiAlgebra.triple (R := R) y z u) =
      theta z u ∘ₗ theta x y - theta y u ∘ₗ theta x z + D y z ∘ₗ theta x u

namespace LieYamagutiRep

section Derived

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [LieYamagutiAlgebra R L]
variable [AddCommGroup V] [Module R V]

theorem ax_one_apply (rep : LieYamagutiRep R L V) (x y : L) (v : V) :
    rep.D x y v - rep.theta y x v + rep.theta x y v +
      rep.rho (LieYamagutiAlgebra.bracket (R := R) x y) v -
      rep.rho x (rep.rho y v) + rep.rho y (rep.rho x v) = 0 := by
  simpa using LinearMap.congr_fun (rep.ax_one x y) v

theorem ax_two_apply (rep : LieYamagutiRep R L V) (x y z : L) (v : V) :
    rep.D (LieYamagutiAlgebra.bracket (R := R) x y) z v +
      rep.D (LieYamagutiAlgebra.bracket (R := R) y z) x v +
      rep.D (LieYamagutiAlgebra.bracket (R := R) z x) y v = 0 := by
  simpa using LinearMap.congr_fun (rep.ax_two x y z) v

theorem ax_three_apply (rep : LieYamagutiRep R L V) (x y z : L) (v : V) :
    rep.theta (LieYamagutiAlgebra.bracket (R := R) x y) z v =
      rep.theta x z (rep.rho y v) - rep.theta y z (rep.rho x v) := by
  simpa using LinearMap.congr_fun (rep.ax_three x y z) v

theorem ax_four_apply (rep : LieYamagutiRep R L V) (x y z : L) (v : V) :
    rep.D x y (rep.rho z v) =
      rep.rho z (rep.D x y v) + rep.rho (LieYamagutiAlgebra.triple (R := R) x y z) v := by
  simpa using LinearMap.congr_fun (rep.ax_four x y z) v

theorem ax_five_apply (rep : LieYamagutiRep R L V) (x y z : L) (v : V) :
    rep.theta x (LieYamagutiAlgebra.bracket (R := R) y z) v =
      rep.rho y (rep.theta x z v) - rep.rho z (rep.theta x y v) := by
  simpa using LinearMap.congr_fun (rep.ax_five x y z) v

theorem ax_six_apply (rep : LieYamagutiRep R L V) (x y u v : L) (w : V) :
    rep.D x y (rep.theta u v w) =
      rep.theta u v (rep.D x y w) +
        rep.theta (LieYamagutiAlgebra.triple (R := R) x y u) v w +
        rep.theta u (LieYamagutiAlgebra.triple (R := R) x y v) w := by
  simpa using LinearMap.congr_fun (rep.ax_six x y u v) w

theorem ax_seven_apply (rep : LieYamagutiRep R L V) (x y z u : L) (v : V) :
    rep.theta x (LieYamagutiAlgebra.triple (R := R) y z u) v =
      rep.theta z u (rep.theta x y v) - rep.theta y u (rep.theta x z v) +
        rep.D y z (rep.theta x u v) := by
  simpa using LinearMap.congr_fun (rep.ax_seven x y z u) v

/-- In any Lie–Yamaguti representation, `D x x = 0`. -/
@[simp] theorem D_self (rep : LieYamagutiRep R L V) (x : L) : rep.D x x = 0 := by
  have h := rep.ax_one x x
  rw [LieYamagutiAlgebra.bracket_self, map_zero] at h
  simpa only [sub_add_cancel, add_zero] using h

/-- In any Lie–Yamaguti representation, `D x y + D y x = 0`. -/
@[simp] theorem D_add_swap (rep : LieYamagutiRep R L V) (x y : L) :
    rep.D x y + rep.D y x = 0 := by
  have h := rep.D_self (x + y)
  simp only [map_add, LinearMap.add_apply, D_self, zero_add, add_zero] at h
  rw [add_comm]; exact h

/-- In any Lie–Yamaguti representation, `D` is skew-symmetric: `D x y = -D y x`. -/
theorem D_antisymm (rep : LieYamagutiRep R L V) (x y : L) : rep.D x y = -rep.D y x :=
  eq_neg_of_add_eq_zero_left (rep.D_add_swap x y)

/-- Expresses `D u v` in terms of `θ` and `ρ` from axiom (1):
`D u v = θ v u - θ u v - ρ [u, v] + ρ u ∘ₗ ρ v - ρ v ∘ₗ ρ u`. -/
theorem D_eq (rep : LieYamagutiRep R L V) (u v : L) :
    rep.D u v =
      rep.theta v u - rep.theta u v - rep.rho (LieYamagutiAlgebra.bracket (R := R) u v) +
        rep.rho u ∘ₗ rep.rho v - rep.rho v ∘ₗ rep.rho u := by
  apply eq_of_sub_eq_zero
  rw [← rep.ax_one u v]
  abel

/-- Commutator derivation law for `D` in any Lie–Yamaguti representation:
`[D x y, D u v] = D {x, y, u} v + D u {x, y, v}`. -/
theorem D_comm_D (rep : LieYamagutiRep R L V) (x y u v : L) :
    rep.D x y ∘ₗ rep.D u v - rep.D u v ∘ₗ rep.D x y =
      rep.D (LieYamagutiAlgebra.triple (R := R) x y u) v +
        rep.D u (LieYamagutiAlgebra.triple (R := R) x y v) := by
  let T : L → L := fun z ↦ LieYamagutiAlgebra.triple (R := R) x y z
  have hcomm_theta : ∀ a b : L,
      rep.D x y ∘ₗ rep.theta a b - rep.theta a b ∘ₗ rep.D x y =
        rep.theta (T a) b + rep.theta a (T b) := fun a b ↦ by
    apply eq_of_sub_eq_zero; rw [rep.ax_six x y a b]; abel
  have hcomm_rho : ∀ a : L,
      rep.D x y ∘ₗ rep.rho a - rep.rho a ∘ₗ rep.D x y = rep.rho (T a) := fun a ↦ by
    apply eq_of_sub_eq_zero; rw [rep.ax_four x y a]; abel
  have hcomm_comp : ∀ a b : L,
      rep.D x y ∘ₗ (rep.rho a ∘ₗ rep.rho b) - (rep.rho a ∘ₗ rep.rho b) ∘ₗ rep.D x y =
        rep.rho (T a) ∘ₗ rep.rho b + rep.rho a ∘ₗ rep.rho (T b) := fun a b ↦ by
    have ha := rep.ax_four x y a
    have hb := rep.ax_four x y b
    calc rep.D x y ∘ₗ (rep.rho a ∘ₗ rep.rho b) - (rep.rho a ∘ₗ rep.rho b) ∘ₗ rep.D x y
        = (rep.D x y ∘ₗ rep.rho a) ∘ₗ rep.rho b - (rep.rho a ∘ₗ rep.rho b) ∘ₗ rep.D x y := by
            rw [← LinearMap.comp_assoc]
      _ = (rep.rho a ∘ₗ rep.D x y + rep.rho (T a)) ∘ₗ rep.rho b -
            (rep.rho a ∘ₗ rep.rho b) ∘ₗ rep.D x y := by rw [ha]
      _ = rep.rho a ∘ₗ (rep.D x y ∘ₗ rep.rho b) + rep.rho (T a) ∘ₗ rep.rho b -
            rep.rho a ∘ₗ (rep.rho b ∘ₗ rep.D x y) := by
            rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
      _ = rep.rho a ∘ₗ (rep.rho b ∘ₗ rep.D x y + rep.rho (T b)) + rep.rho (T a) ∘ₗ rep.rho b -
            rep.rho a ∘ₗ (rep.rho b ∘ₗ rep.D x y) := by rw [hb]
      _ = rep.rho (T a) ∘ₗ rep.rho b + rep.rho a ∘ₗ rep.rho (T b) := by
            rw [LinearMap.comp_add]; abel
  have hbr : rep.rho (T (LieYamagutiAlgebra.bracket (R := R) u v)) =
      rep.rho (LieYamagutiAlgebra.bracket (R := R) (T u) v) +
        rep.rho (LieYamagutiAlgebra.bracket (R := R) u (T v)) := by
    rw [← map_add]; congr 1; exact LieYamagutiAlgebra.triple_bracket x y u v
  change rep.D x y ∘ₗ rep.D u v - rep.D u v ∘ₗ rep.D x y = rep.D (T u) v + rep.D u (T v)
  rw [rep.D_eq u v, rep.D_eq (T u) v, rep.D_eq u (T v)]
  simp only [LinearMap.comp_sub, LinearMap.comp_add, LinearMap.sub_comp, LinearMap.add_comp]
  have hsum :
      (rep.D x y ∘ₗ rep.theta v u - rep.theta v u ∘ₗ rep.D x y) -
      (rep.D x y ∘ₗ rep.theta u v - rep.theta u v ∘ₗ rep.D x y) -
      (rep.D x y ∘ₗ rep.rho (LieYamagutiAlgebra.bracket (R := R) u v) -
        rep.rho (LieYamagutiAlgebra.bracket (R := R) u v) ∘ₗ rep.D x y) +
      (rep.D x y ∘ₗ (rep.rho u ∘ₗ rep.rho v) - (rep.rho u ∘ₗ rep.rho v) ∘ₗ rep.D x y) -
      (rep.D x y ∘ₗ (rep.rho v ∘ₗ rep.rho u) - (rep.rho v ∘ₗ rep.rho u) ∘ₗ rep.D x y) =
      (rep.theta (T v) u + rep.theta v (T u)) -
      (rep.theta (T u) v + rep.theta u (T v)) -
      (rep.rho (LieYamagutiAlgebra.bracket (R := R) (T u) v) +
        rep.rho (LieYamagutiAlgebra.bracket (R := R) u (T v))) +
      (rep.rho (T u) ∘ₗ rep.rho v + rep.rho u ∘ₗ rep.rho (T v)) -
      (rep.rho (T v) ∘ₗ rep.rho u + rep.rho v ∘ₗ rep.rho (T u)) := by
    rw [hcomm_theta v u, hcomm_theta u v, hcomm_rho (LieYamagutiAlgebra.bracket (R := R) u v),
      hbr, hcomm_comp u v, hcomm_comp v u]
  abel_nf at hsum ⊢
  exact hsum

theorem D_comm_D_apply (rep : LieYamagutiRep R L V) (x y u v : L) (w : V) :
    rep.D x y (rep.D u v w) - rep.D u v (rep.D x y w) =
      rep.D (LieYamagutiAlgebra.triple (R := R) x y u) v w +
        rep.D u (LieYamagutiAlgebra.triple (R := R) x y v) w := by
  simpa using LinearMap.congr_fun (rep.D_comm_D x y u v) w

end Derived

section Standard

variable (R : Type u) (L : Type v) (V : Type w) [CommRing R]
variable [AddCommGroup L] [Module R L] [LieYamagutiAlgebra R L]
variable [AddCommGroup V] [Module R V]

/-- The trivial representation of a Lie–Yamaguti algebra `L` on an `R`-module `V`, with
`ρ = 0`, `D = 0`, and `θ = 0`. -/
@[expose] def trivial : LieYamagutiRep R L V where
  rho := 0
  D := 0
  theta := 0
  ax_one _ _ := by simp
  ax_two _ _ _ := by simp
  ax_three _ _ _ := by simp
  ax_four _ _ _ := by simp
  ax_five _ _ _ := by simp
  ax_six _ _ _ _ := by simp
  ax_seven _ _ _ _ := by simp

@[simp] theorem trivial_rho (x : L) (v : V) : (trivial R L V).rho x v = 0 := rfl

@[simp] theorem trivial_D (x y : L) (v : V) : (trivial R L V).D x y v = 0 := rfl

@[simp] theorem trivial_theta (x y : L) (v : V) : (trivial R L V).theta x y v = 0 := rfl

/-- `LieYamagutiRep R L V` is inhabited by `trivial R L V`. -/
instance instInhabited : Inhabited (LieYamagutiRep R L V) := ⟨trivial R L V⟩

/-- The adjoint representation of a Lie–Yamaguti algebra `L` on itself, with
`ρ(x)(z) = [x, z]`, `D(x, y)(z) = {x, y, z}`, and `θ(x, y)(z) = {z, x, y}`. -/
@[expose] def adjoint : LieYamagutiRep R L L where
  rho := LieYamagutiAlgebra.bracket (R := R)
  D := LieYamagutiAlgebra.triple (R := R)
  theta :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ LieYamagutiAlgebra.triple (R := R) z x y
              map_add' := fun z₁ z₂ ↦ by simp
              map_smul' := fun r z ↦ by simp }
          map_add' := fun y₁ y₂ ↦ by ext z; simp
          map_smul' := fun r y ↦ by ext z; simp }
      map_add' := fun x₁ x₂ ↦ by ext y z; simp
      map_smul' := fun r x ↦ by ext y z; simp }
  ax_one x y := by
    ext z
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.zero_apply]
    have hcyc := LieYamagutiAlgebra.cyclic_bracket_triple (R := R) x y z
    have h1 : LieYamagutiAlgebra.bracket (R := R) (LieYamagutiAlgebra.bracket (R := R) y z) x =
        -LieYamagutiAlgebra.bracket (R := R) x (LieYamagutiAlgebra.bracket (R := R) y z) :=
      LieYamagutiAlgebra.bracket_antisymm (R := R) _ _
    have h2 : LieYamagutiAlgebra.bracket (R := R) (LieYamagutiAlgebra.bracket (R := R) z x) y =
        LieYamagutiAlgebra.bracket (R := R) y (LieYamagutiAlgebra.bracket (R := R) x z) := by
      rw [LieYamagutiAlgebra.bracket_antisymm (R := R) z x, map_neg, LinearMap.neg_apply,
        LieYamagutiAlgebra.bracket_antisymm (R := R) (LieYamagutiAlgebra.bracket (R := R) x z) y,
        neg_neg]
    have h3 : LieYamagutiAlgebra.triple (R := R) y z x =
        -LieYamagutiAlgebra.triple (R := R) z y x :=
      LieYamagutiAlgebra.triple_antisymm (R := R) y z x
    rw [h1, h2, h3] at hcyc
    abel_nf at hcyc ⊢; exact hcyc
  ax_two x y z := by
    ext u
    simpa only [LinearMap.add_apply, LinearMap.zero_apply] using
      LieYamagutiAlgebra.cyclic_triple_bracket (R := R) x y z u
  ax_three x y z := by
    ext u
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hcyc := LieYamagutiAlgebra.cyclic_triple_bracket (R := R) x y u z
    have h1 : LieYamagutiAlgebra.triple (R := R) (LieYamagutiAlgebra.bracket (R := R) x y) u z =
        -LieYamagutiAlgebra.triple (R := R) u (LieYamagutiAlgebra.bracket (R := R) x y) z :=
      LieYamagutiAlgebra.triple_antisymm (R := R) _ _ _
    have h2 : LieYamagutiAlgebra.triple (R := R) (LieYamagutiAlgebra.bracket (R := R) u x) y z =
        -LieYamagutiAlgebra.triple (R := R) (LieYamagutiAlgebra.bracket (R := R) x u) y z := by
      rw [LieYamagutiAlgebra.bracket_antisymm (R := R) u x, map_neg, LinearMap.neg_apply,
        LinearMap.neg_apply]
    rw [h1, h2] at hcyc
    apply eq_of_sub_eq_zero
    have hneg := congrArg Neg.neg hcyc
    simp only [neg_add, neg_neg, neg_zero] at hneg
    abel_nf at hneg ⊢; exact hneg
  ax_four x y z := by
    ext u
    simp only [LinearMap.add_apply, LinearMap.comp_apply]
    rw [LieYamagutiAlgebra.triple_bracket (R := R) x y z u, add_comm]
  ax_five x y z := by
    ext u
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LieYamagutiAlgebra.triple_bracket (R := R) u x y z,
      LieYamagutiAlgebra.bracket_antisymm (R := R)
        (LieYamagutiAlgebra.triple (R := R) u x y) z]
    abel
  ax_six x y u v := by
    ext w
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact LieYamagutiAlgebra.triple_triple (R := R) x y w u v
  ax_seven x y z u := by
    ext w
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [LieYamagutiAlgebra.triple_triple (R := R) w x y z u,
      LieYamagutiAlgebra.triple_antisymm (R := R) y
        (LieYamagutiAlgebra.triple (R := R) w x z) u]
    abel

@[simp] theorem adjoint_rho (x z : L) :
    (adjoint R L).rho x z = LieYamagutiAlgebra.bracket (R := R) x z := rfl

@[simp] theorem adjoint_D (x y z : L) :
    (adjoint R L).D x y z = LieYamagutiAlgebra.triple (R := R) x y z := rfl

@[simp] theorem adjoint_theta (x y z : L) :
    (adjoint R L).theta x y z = LieYamagutiAlgebra.triple (R := R) z x y := rfl

end Standard

section Comap

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {V : Type w₁} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
variable [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
variable [AddCommGroup V] [Module R V]

/-- Pullback (restriction) of a representation `W` of `L₂` along a Lie–Yamaguti algebra
homomorphism `φ : L₁ → L₂`. -/
@[expose] def comap (φ : LieYamagutiHom R L₁ L₂) (W : LieYamagutiRep R L₂ V) :
    LieYamagutiRep R L₁ V where
  rho := W.rho.comp φ.toLinearMap
  D :=
    { toFun := fun x ↦ (W.D (φ x)).comp φ.toLinearMap
      map_add' := fun x₁ x₂ ↦ by ext y v; simp
      map_smul' := fun r x ↦ by ext y v; simp }
  theta :=
    { toFun := fun x ↦ (W.theta (φ x)).comp φ.toLinearMap
      map_add' := fun x₁ x₂ ↦ by ext y v; simp
      map_smul' := fun r x ↦ by ext y v; simp }
  ax_one x y := by
    simpa only [LinearMap.comp_apply, LieYamagutiHom.toLinearMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LieYamagutiHom.map_bracket] using W.ax_one (φ x) (φ y)
  ax_two x y z := by
    simpa only [LinearMap.comp_apply, LieYamagutiHom.toLinearMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LieYamagutiHom.map_bracket] using W.ax_two (φ x) (φ y) (φ z)
  ax_three x y z := by
    simpa only [LinearMap.comp_apply, LieYamagutiHom.toLinearMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LieYamagutiHom.map_bracket] using W.ax_three (φ x) (φ y) (φ z)
  ax_four x y z := by
    simpa only [LinearMap.comp_apply, LieYamagutiHom.toLinearMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LieYamagutiHom.map_triple] using W.ax_four (φ x) (φ y) (φ z)
  ax_five x y z := by
    simpa only [LinearMap.comp_apply, LieYamagutiHom.toLinearMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LieYamagutiHom.map_bracket] using W.ax_five (φ x) (φ y) (φ z)
  ax_six x y u v := by
    simpa only [LinearMap.comp_apply, LieYamagutiHom.toLinearMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LieYamagutiHom.map_triple] using W.ax_six (φ x) (φ y) (φ u) (φ v)
  ax_seven x y z u := by
    simpa only [LinearMap.comp_apply, LieYamagutiHom.toLinearMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LieYamagutiHom.map_triple] using W.ax_seven (φ x) (φ y) (φ z) (φ u)

@[simp] theorem comap_rho (φ : LieYamagutiHom R L₁ L₂) (W : LieYamagutiRep R L₂ V)
    (x : L₁) (v : V) : (W.comap φ).rho x v = W.rho (φ x) v := rfl

@[simp] theorem comap_D (φ : LieYamagutiHom R L₁ L₂) (W : LieYamagutiRep R L₂ V)
    (x y : L₁) (v : V) : (W.comap φ).D x y v = W.D (φ x) (φ y) v := rfl

@[simp] theorem comap_theta (φ : LieYamagutiHom R L₁ L₂) (W : LieYamagutiRep R L₂ V)
    (x y : L₁) (v : V) : (W.comap φ).theta x y v = W.theta (φ x) (φ y) v := rfl

@[simp] theorem comap_id (W : LieYamagutiRep R L₂ V) :
    W.comap LieYamagutiHom.id = W := by ext <;> rfl

@[simp] theorem comap_comp {L₃ : Type*} [AddCommGroup L₃] [Module R L₃] [LieYamagutiAlgebra R L₃]
    (ψ : LieYamagutiHom R L₂ L₃) (φ : LieYamagutiHom R L₁ L₂) (W : LieYamagutiRep R L₃ V) :
    W.comap (ψ.comp φ) = (W.comap ψ).comap φ := by ext <;> rfl

end Comap

end LieYamagutiRep

/-- A representation of a Lie–Yamaguti algebra morphism `φ : L₁ → L₂` with underlying
representations `V` of `L₁` on `M` and `W` of `L₂` on `N` is an `R`-linear map `map : M →ₗ[R] N`
intertwining the `ρ`, `D`, and `θ` actions via `φ`. -/
@[ext]
structure LieYamagutiMorphRep {R : Type u} {L₁ : Type v} {L₂ : Type w}
    {M : Type w₁} {N : Type w₂} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
    [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : LieYamagutiHom R L₁ L₂)
    (V : LieYamagutiRep R L₁ M) (W : LieYamagutiRep R L₂ N) where
  /-- The underlying `R`-linear intertwining map `M →ₗ[R] N`. -/
  map : M →ₗ[R] N
  /-- Intertwining compatibility for `ρ`. -/
  map_rho : ∀ (x : L₁) (m : M), map (V.rho x m) = W.rho (φ x) (map m)
  /-- Intertwining compatibility for `D`. -/
  map_D : ∀ (x y : L₁) (m : M), map (V.D x y m) = W.D (φ x) (φ y) (map m)
  /-- Intertwining compatibility for `θ`. -/
  map_theta : ∀ (x y : L₁) (m : M), map (V.theta x y m) = W.theta (φ x) (φ y) (map m)

namespace LieYamagutiMorphRep

section Constructions

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₁' : Type w₁} {L₂' : Type w₂} [CommRing R]
variable [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
variable [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
variable [AddCommGroup L₁'] [Module R L₁'] [LieYamagutiAlgebra R L₁']
variable [AddCommGroup L₂'] [Module R L₂'] [LieYamagutiAlgebra R L₂']

/-- Given a homomorphism `(α, β) : φ → φ'` of Lie–Yamaguti algebra morphisms, the triple
`((adjoint R L₁').comap α, (adjoint R L₂').comap β, φ')` is a representation of `φ`. -/
@[expose] def ofMorphHom {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (h : LieYamagutiMorphHom φ φ') :
    LieYamagutiMorphRep φ
      ((LieYamagutiRep.adjoint R L₁').comap h.fst)
      ((LieYamagutiRep.adjoint R L₂').comap h.snd) where
  map := φ'.toLinearMap
  map_rho x m := by
    simp only [LieYamagutiHom.toLinearMap_apply, LieYamagutiRep.comap_rho,
      LieYamagutiRep.adjoint_rho, LieYamagutiHom.map_bracket, h.comm_apply]
  map_D x y m := by
    simp only [LieYamagutiHom.toLinearMap_apply, LieYamagutiRep.comap_D,
      LieYamagutiRep.adjoint_D, LieYamagutiHom.map_triple, h.comm_apply]
  map_theta x y m := by
    simp only [LieYamagutiHom.toLinearMap_apply, LieYamagutiRep.comap_theta,
      LieYamagutiRep.adjoint_theta, LieYamagutiHom.map_triple, h.comm_apply]

@[simp] theorem ofMorphHom_map {φ : LieYamagutiHom R L₁ L₂} {φ' : LieYamagutiHom R L₁' L₂'}
    (h : LieYamagutiMorphHom φ φ') (x : L₁') : (ofMorphHom h).map x = φ' x := rfl

/-- The adjoint representation of a Lie–Yamaguti algebra morphism `φ : L₁ → L₂`, with underlying
representations `adjoint R L₁` and `adjoint R L₂` and intertwining map `φ.toLinearMap`. -/
@[expose] def adjoint (φ : LieYamagutiHom R L₁ L₂) :
    LieYamagutiMorphRep φ (LieYamagutiRep.adjoint R L₁) (LieYamagutiRep.adjoint R L₂) where
  map := φ.toLinearMap
  map_rho x m := by
    simp only [LieYamagutiHom.toLinearMap_apply, LieYamagutiRep.adjoint_rho,
      LieYamagutiHom.map_bracket]
  map_D x y m := by
    simp only [LieYamagutiHom.toLinearMap_apply, LieYamagutiRep.adjoint_D,
      LieYamagutiHom.map_triple]
  map_theta x y m := by
    simp only [LieYamagutiHom.toLinearMap_apply, LieYamagutiRep.adjoint_theta,
      LieYamagutiHom.map_triple]

@[simp] theorem adjoint_map (φ : LieYamagutiHom R L₁ L₂) (x : L₁) :
    (adjoint φ).map x = φ x := rfl

/-- The zero morphism representation between any two representations `V` and `W`. -/
@[expose] def zero {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : LieYamagutiHom R L₁ L₂) (V : LieYamagutiRep R L₁ M) (W : LieYamagutiRep R L₂ N) :
    LieYamagutiMorphRep φ V W where
  map := 0
  map_rho _ _ := by simp
  map_D _ _ _ := by simp
  map_theta _ _ _ := by simp

@[simp] theorem zero_map {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : LieYamagutiHom R L₁ L₂)
    (V : LieYamagutiRep R L₁ M) (W : LieYamagutiRep R L₂ N) (m : M) :
    (zero φ V W).map m = 0 := rfl

/-- `LieYamagutiMorphRep φ V W` is inhabited by `zero φ V W`. -/
instance instInhabited {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : LieYamagutiHom R L₁ L₂)
    (V : LieYamagutiRep R L₁ M) (W : LieYamagutiRep R L₂ N) :
    Inhabited (LieYamagutiMorphRep φ V W) := ⟨zero φ V W⟩

end Constructions

end LieYamagutiMorphRep

/-! ### Concrete non-degenerate witnesses -/

namespace LieYamagutiAlgebra

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Any Lie algebra `g` carries a Lie triple system (zero binary bracket, Lie double-commutator
ternary bracket `{a, b, c} = ⁅⁅a, b⁆, c⁆`), yielding a Lie–Yamaguti algebra with vanishing binary
bracket. -/
@[expose, instance_reducible]
def lieTripleSystem (R : Type u) (g : Type v) [CommRing R] [LieRing g] [LieAlgebra R g] :
    LieYamagutiAlgebra R g where
  bracket := 0
  triple := (LieAlgebra.toLieYamagutiAlgebra R g).triple
  bracket_self _ := rfl
  triple_self x z := (LieAlgebra.toLieYamagutiAlgebra R g).triple_self x z
  cyclic_bracket_triple x y z := by
    change (0 : g) + 0 + 0 + ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0
    have h1 := lie_jacobi x y z
    rw [← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅z, x⁆, ← lie_skew z ⁅x, y⁆] at h1
    have h2 := congrArg Neg.neg h1
    simp only [neg_add, neg_neg, neg_zero] at h2
    abel_nf at h2 ⊢
    exact h2
  cyclic_triple_bracket _ _ _ _ := by simp
  triple_bracket _ _ _ _ := by simp
  triple_triple x y u v w := (LieAlgebra.toLieYamagutiAlgebra R g).triple_triple x y u v w

@[simp] theorem lieTripleSystem_bracket (R : Type u) (g : Type v) [CommRing R]
    [LieRing g] [LieAlgebra R g] (a b : g) : (lieTripleSystem R g).bracket a b = 0 := rfl

@[simp] theorem lieTripleSystem_triple (R : Type u) (g : Type v) [CommRing R]
    [LieRing g] [LieAlgebra R g] (a b c : g) :
    (lieTripleSystem R g).triple a b c = ⁅⁅a, b⁆, c⁆ := rfl

/-- Explicit `2 × 2` matrix Lie–Yamaguti algebra over `ℚ` induced from `gl_2(ℚ)`. -/
@[instance_reducible]
def matrix2LieYamaguti : LieYamagutiAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  LieAlgebra.toLieYamagutiAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- Explicit `2 × 2` matrix Lie triple system over `ℚ`, a non-Lie Lie–Yamaguti algebra with
vanishing binary bracket and nonzero ternary bracket. -/
@[instance_reducible]
def nonLieTripleWitness : LieYamagutiAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  lieTripleSystem ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- Upper-right `2 × 2` rational matrix unit `E_{0,1}`. -/
def matE01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Lower-left `2 × 2` rational matrix unit `E_{1,0}`. -/
def matE10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- `matrix2LieYamaguti` is non-abelian: both its binary and ternary brackets are nonzero on
standard `2 × 2` matrix units. -/
theorem matrix2LieYamaguti_nontrivial :
    matrix2LieYamaguti.bracket matE01 matE10 ≠ 0 ∧
      matrix2LieYamaguti.triple matE01 matE10 matE01 ≠ 0 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [matE01, matE10, Ring.lie_def, Matrix.mul_apply] at h00
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [matE01, matE10, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- `nonLieTripleWitness` is a genuine non-Lie Lie–Yamaguti algebra: its ternary bracket does not
equal the iterated binary bracket `[[x, y], z]`. -/
theorem nonLieTripleWitness_not_lie :
    nonLieTripleWitness.triple matE01 matE10 matE01 ≠
      nonLieTripleWitness.bracket (nonLieTripleWitness.bracket matE01 matE10) matE01 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [matE01, matE10, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] at h01

end Witnesses

end LieYamagutiAlgebra

end PaperLib
