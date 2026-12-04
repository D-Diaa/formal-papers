module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Module.Pi
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Simple
public import Mathlib.Data.ZMod.Defs
public import TauCeti.CategoryTheory.GradedObject

import Mathlib.Data.ZMod.Basic

/-!
# Pointed Fusion Categories `Vec_G^ω`: Cocycles and Linear Monoidal Structure

Core definitions for pointed fusion categories `Vec_G^ω`
(`CategoryTheory.MonoidalCategory.PointedGradedVec`), the `k`-linear abelian monoidal category of
`G`-graded finite-dimensional `k`-vector spaces whose associator is twisted by a normalized
3-cocycle `ω : NormalizedThreeCocycle G k`, together with abelian 3-cocycles
`AbelianThreeCocycle G k` and all four canonical examples on `Multiplicative (ZMod 2)`
(`b⁰`, `b¹`, `b^i`, `b^{-i}`).

## Main declarations

* `CategoryTheory.MonoidalCategory.NormalizedThreeCocycle`: normalized 3-cocycle
  `ω : G → G → G → kˣ` with pentagon and middle-unit normalization, derived left/right unit
  identities, and `trivial`.
* `CategoryTheory.MonoidalCategory.AbelianThreeCocycle`: abelian 3-cocycle `(ω, c)` on a commutative
  group `G` satisfying both hexagon identities, `IsSymmetric`, and the four canonical cocycles on
  `Multiplicative (ZMod 2)`: `zmodTwoTrivial`, `zmodTwoSuper`, `zmodTwoTwistedOmega`,
  `zmodTwoSemion`, and `zmodTwoAntiSemion`.
* `CategoryTheory.MonoidalCategory.PointedGradedVec`: `G`-graded finite-dimensional `k`-vector
  spaces with `Category`, `Preadditive`, `Linear k`, `Abelian`, `HasFiniteBiproducts`,
  `MonoidalCategory`, `MonoidalPreadditive`, and `MonoidalLinear k`, plus `simpleObj g` (`Simple`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

universe u v

namespace CategoryTheory.MonoidalCategory

/-! ### Normalized 3-Cocycles and Abelian 3-Cocycles -/

/-- A normalized 3-cocycle on a monoid `G` with values in `kˣ`, governing the twisted associator
of `G`-graded vector spaces. -/
@[ext]
structure NormalizedThreeCocycle (G : Type v) [Monoid G] (k : Type u) [CommMonoid k] where
  /-- The underlying 3-cochain `G × G × G → kˣ`. -/
  ω : G → G → G → kˣ
  /-- The 3-cocycle (pentagon) identity. -/
  pentagon : ∀ g₁ g₂ g₃ g₄ : G,
    ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄ = ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄)
  /-- Unit normalization in the middle argument (triangle identity). -/
  one_mid : ∀ g h : G, ω g 1 h = 1

namespace NormalizedThreeCocycle

section Basic

variable {G : Type v} {k : Type u} [CommMonoid k]

attribute [simp] one_mid

/-- Left unit normalization derived from the pentagon and middle unit normalization. -/
@[simp]
theorem one_left [Monoid G] (ω : NormalizedThreeCocycle G k) (g h : G) : ω.ω 1 g h = 1 := by
  have hp := ω.pentagon 1 1 g h
  simp only [one_mul, ω.one_mid, mul_one] at hp
  exact mul_left_cancel (a := ω.ω 1 g h) (by simpa using hp)

/-- Right unit normalization derived from the pentagon and middle unit normalization. -/
@[simp]
theorem one_right [Monoid G] (ω : NormalizedThreeCocycle G k) (g h : G) : ω.ω g h 1 = 1 := by
  have hp := ω.pentagon g h 1 1
  simp only [mul_one, ω.one_mid, one_mul] at hp
  exact mul_left_cancel (a := ω.ω g h 1) (by simpa using hp)

/-- For any group element `g`, `ω(g, g⁻¹, g) * ω(g⁻¹, g, g⁻¹) = 1`. -/
@[simp]
theorem mul_inv_self [Group G] (ω : NormalizedThreeCocycle G k) (g : G) :
    ω.ω g g⁻¹ g * ω.ω g⁻¹ g g⁻¹ = 1 := by
  have hp := ω.pentagon g g⁻¹ g g⁻¹
  simp only [inv_mul_cancel, mul_inv_cancel, ω.one_mid, ω.one_left, ω.one_right, mul_one] at hp
  exact hp

/-- Inverse form of `mul_inv_self`: `ω(g⁻¹, g, g⁻¹) = ω(g, g⁻¹, g)⁻¹`. -/
theorem inv_self_eq_inv [Group G] (ω : NormalizedThreeCocycle G k) (g : G) :
    ω.ω g⁻¹ g g⁻¹ = (ω.ω g g⁻¹ g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (ω.mul_inv_self g)

end Basic

/-- The trivial normalized 3-cocycle `ω ≡ 1`. -/
@[expose]
def trivial (G : Type v) [Monoid G] (k : Type u) [CommMonoid k] : NormalizedThreeCocycle G k where
  ω _ _ _ := 1
  pentagon _ _ _ _ := by simp
  one_mid _ _ := rfl

@[simp] theorem trivial_ω {G : Type v} [Monoid G] {k : Type u} [CommMonoid k] (g₁ g₂ g₃ : G) :
    (trivial G k).ω g₁ g₂ g₃ = 1 := rfl

end NormalizedThreeCocycle

/-- An abelian 3-cocycle `(ω, c)` on an abelian group `G` with values in `kˣ`, consisting of a
normalized 3-cocycle `ω` and a braiding cochain `c : G → G → kˣ` satisfying both hexagon
identities. -/
@[ext]
structure AbelianThreeCocycle (G : Type v) [CommGroup G] (k : Type u) [CommMonoid k]
    extends NormalizedThreeCocycle G k where
  /-- The braiding scalar `c(g, h) ∈ kˣ`. -/
  c : G → G → kˣ
  /-- First (forward) hexagon identity matching `BraidedCategory.hexagon_forward`. -/
  hexagon_forward : ∀ g h l : G, ω g h l * c g (h * l) * ω h l g = c g h * ω h g l * c g l
  /-- Second (reverse) hexagon identity matching `BraidedCategory.hexagon_reverse`. -/
  hexagon_reverse : ∀ g h l : G,
    (ω g h l)⁻¹ * c (g * h) l * (ω l g h)⁻¹ = c h l * (ω g l h)⁻¹ * c g l

namespace AbelianThreeCocycle

section Basic

variable {G : Type v} [CommGroup G] {k : Type u} [CommMonoid k]

/-- Unit normalization `c(g, 1) = 1` derived from `hexagon_forward`. -/
@[simp]
theorem c_one_right (ac : AbelianThreeCocycle G k) (g : G) : ac.c g 1 = 1 := by
  have hh := ac.hexagon_forward g 1 1
  simp only [mul_one, ac.one_mid, ac.one_right, one_mul] at hh
  exact mul_left_cancel (a := ac.c g 1) (by simpa using hh.symm)

/-- Unit normalization `c(1, g) = 1` derived from `hexagon_reverse`. -/
@[simp]
theorem c_one_left (ac : AbelianThreeCocycle G k) (g : G) : ac.c 1 g = 1 := by
  have hh := ac.hexagon_reverse 1 1 g
  simp only [one_mul, ac.one_left, ac.one_mid, inv_one, mul_one] at hh
  exact mul_left_cancel (a := ac.c 1 g) (by simpa using hh.symm)

/-- Fundamental identity `ω(g, g⁻¹, g) = c(g, g) * c(g, g⁻¹)` from `hexagon_forward`. -/
theorem omega_self_inv_self (ac : AbelianThreeCocycle G k) (g : G) :
    ac.ω g g⁻¹ g = ac.c g g * ac.c g g⁻¹ := by
  have hh := ac.hexagon_forward g g g⁻¹
  simp only [mul_inv_cancel, ac.c_one_right, mul_one] at hh
  exact mul_left_cancel (a := ac.ω g g g⁻¹) (by rw [hh]; ac_rfl)

/-- Predicate stating that an abelian 3-cocycle defines a symmetric braiding. -/
def IsSymmetric (ac : AbelianThreeCocycle G k) : Prop :=
  ∀ a b : G, ac.c a b * ac.c b a = 1

@[simp, grind =]
theorem isSymmetric_iff (ac : AbelianThreeCocycle G k) :
    ac.IsSymmetric ↔ ∀ a b : G, ac.c a b * ac.c b a = 1 := Iff.rfl

end Basic

/-- The trivial abelian 3-cocycle `(1, 1)`. -/
@[expose]
def trivial (G : Type v) [CommGroup G] (k : Type u) [CommMonoid k] : AbelianThreeCocycle G k where
  toNormalizedThreeCocycle := NormalizedThreeCocycle.trivial G k
  c _ _ := 1
  hexagon_forward _ _ _ := by simp
  hexagon_reverse _ _ _ := by simp

@[simp] theorem trivial_c {G : Type v} [CommGroup G] {k : Type u} [CommMonoid k] (g h : G) :
    (trivial G k).c g h = 1 := rfl

theorem isSymmetric_trivial {G : Type v} [CommGroup G] {k : Type u} [CommMonoid k] :
    (trivial G k).IsSymmetric := fun _ _ ↦ by simp

private lemma zmodTwo_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (Multiplicative.toAdd g) with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h0))
  · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h1))

private lemma zmodTwo_one_ne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) :=
  fun h ↦ by have := congrArg Multiplicative.toAdd h; simp at this

private lemma zmodTwo_mul_self :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
  Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide)

/-- The trivial (bosonic) symmetric abelian 3-cocycle `b⁰` on `Multiplicative (ZMod 2)`. -/
def zmodTwoTrivial (k : Type u) [CommMonoid k] :
    AbelianThreeCocycle (Multiplicative (ZMod 2)) k :=
  trivial (Multiplicative (ZMod 2)) k

@[simp]
theorem zmodTwoTrivial_c (k : Type u) [CommMonoid k] (a b : Multiplicative (ZMod 2)) :
    (zmodTwoTrivial k).c a b = 1 := by rfl

@[simp]
theorem zmodTwoTrivial_ω (k : Type u) [CommMonoid k] (a b c : Multiplicative (ZMod 2)) :
    (zmodTwoTrivial k).ω a b c = 1 := by rfl

theorem isSymmetric_zmodTwoTrivial (k : Type u) [CommMonoid k] :
    (zmodTwoTrivial k).IsSymmetric := isSymmetric_trivial

/-- The super-vector-space symmetric abelian 3-cocycle `b¹` on `Multiplicative (ZMod 2)` with
`ω = 1` and `c(1, 1) = -1`. -/
def zmodTwoSuper (k : Type u) [CommRing k] : AbelianThreeCocycle (Multiplicative (ZMod 2)) k where
  toNormalizedThreeCocycle := NormalizedThreeCocycle.trivial _ k
  c a b := if a = Multiplicative.ofAdd (1 : ZMod 2) ∧ b = Multiplicative.ofAdd (1 : ZMod 2)
    then -1 else 1
  hexagon_forward g h l := by
    rcases zmodTwo_cases g with rfl | rfl <;> rcases zmodTwo_cases h with rfl | rfl <;>
      rcases zmodTwo_cases l with rfl | rfl <;>
      simp [NormalizedThreeCocycle.trivial, zmodTwo_one_ne, zmodTwo_mul_self]
  hexagon_reverse g h l := by
    rcases zmodTwo_cases g with rfl | rfl <;> rcases zmodTwo_cases h with rfl | rfl <;>
      rcases zmodTwo_cases l with rfl | rfl <;>
      simp [NormalizedThreeCocycle.trivial, zmodTwo_one_ne, zmodTwo_mul_self]

@[simp]
theorem zmodTwoSuper_c_one (k : Type u) [CommRing k] :
    (zmodTwoSuper k).c (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2)) =
      -1 := by simp [zmodTwoSuper]

@[simp]
theorem zmodTwoSuper_ω (k : Type u) [CommRing k] (a b c : Multiplicative (ZMod 2)) :
    (zmodTwoSuper k).ω a b c = 1 := by rfl

theorem isSymmetric_zmodTwoSuper (k : Type u) [CommRing k] : (zmodTwoSuper k).IsSymmetric := by
  intro a b
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
    simp [zmodTwoSuper]

/-- The nontrivial normalized 3-cocycle `ω(1, 1, 1) = -1` on `Multiplicative (ZMod 2)`. -/
def zmodTwoTwistedOmega (k : Type u) [CommRing k] :
    NormalizedThreeCocycle (Multiplicative (ZMod 2)) k where
  ω a b c := if a = Multiplicative.ofAdd (1 : ZMod 2) ∧ b = Multiplicative.ofAdd (1 : ZMod 2) ∧
      c = Multiplicative.ofAdd (1 : ZMod 2) then -1 else 1
  pentagon g₁ g₂ g₃ g₄ := by
    rcases zmodTwo_cases g₁ with rfl | rfl <;> rcases zmodTwo_cases g₂ with rfl | rfl <;>
      rcases zmodTwo_cases g₃ with rfl | rfl <;> rcases zmodTwo_cases g₄ with rfl | rfl <;>
      simp [zmodTwo_one_ne, zmodTwo_mul_self]
  one_mid _ _ := by simp [zmodTwo_one_ne]

@[simp]
theorem zmodTwoTwistedOmega_ω_one (k : Type u) [CommRing k] :
    (zmodTwoTwistedOmega k).ω (Multiplicative.ofAdd (1 : ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  simp [zmodTwoTwistedOmega]

/-- The semion abelian 3-cocycle `b^i` on `Multiplicative (ZMod 2)` with `ω(1, 1, 1) = -1` and
`c(1, 1) = i` for a square root `i : k` of `-1`. -/
def zmodTwoSemion {k : Type u} [CommRing k] (i : k) (hi : i * i = -1) :
    AbelianThreeCocycle (Multiplicative (ZMod 2)) k where
  toNormalizedThreeCocycle := zmodTwoTwistedOmega k
  c a b :=
    if a = Multiplicative.ofAdd (1 : ZMod 2) ∧ b = Multiplicative.ofAdd (1 : ZMod 2) then
      ⟨i, -i, by rw [mul_neg, hi, neg_neg], by rw [neg_mul, hi, neg_neg]⟩
    else 1
  hexagon_forward g h l := by
    rcases zmodTwo_cases g with rfl | rfl <;> rcases zmodTwo_cases h with rfl | rfl <;>
      rcases zmodTwo_cases l with rfl | rfl <;>
      (ext; simp [zmodTwoTwistedOmega, zmodTwo_one_ne, zmodTwo_mul_self, hi])
  hexagon_reverse g h l := by
    rcases zmodTwo_cases g with rfl | rfl <;> rcases zmodTwo_cases h with rfl | rfl <;>
      rcases zmodTwo_cases l with rfl | rfl <;>
      (ext; simp [zmodTwoTwistedOmega, zmodTwo_one_ne, zmodTwo_mul_self, hi])

/-- The conjugate semion abelian 3-cocycle `b^{-i}` on `Multiplicative (ZMod 2)`. -/
def zmodTwoAntiSemion {k : Type u} [CommRing k] (i : k) (hi : i * i = -1) :
    AbelianThreeCocycle (Multiplicative (ZMod 2)) k :=
  zmodTwoSemion (-i) (by simp [hi])

@[simp]
theorem zmodTwoSemion_c_one_val {k : Type u} [CommRing k] (i : k) (hi : i * i = -1) :
    ((zmodTwoSemion i hi).c (Multiplicative.ofAdd (1 : ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 2)) : k) = i := by simp [zmodTwoSemion]

@[simp]
theorem zmodTwoAntiSemion_c_one_val {k : Type u} [CommRing k] (i : k) (hi : i * i = -1) :
    ((zmodTwoAntiSemion i hi).c (Multiplicative.ofAdd (1 : ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 2)) : k) = -i := by simp [zmodTwoAntiSemion, zmodTwoSemion]

/-- Neither semion braiding on `Multiplicative (ZMod 2)` is symmetric when `(-1 : k) ≠ 1`. -/
theorem not_isSymmetric_zmodTwoSemion {k : Type u} [CommRing k] (h2 : (-1 : k) ≠ 1)
    (i : k) (hi : i * i = -1) : ¬ (zmodTwoSemion i hi).IsSymmetric := fun hsym ↦
  h2 <| by
    have h0 := congrArg Units.val (hsym (Multiplicative.ofAdd (1 : ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 2)))
    simpa [zmodTwoSemion, hi] using h0

end AbelianThreeCocycle

/-! ### `PointedGradedVec k G ω`: Category, Additive, Linear, and Abelian Structure -/

/-- The category `Vec_G^ω` of `G`-graded finite-dimensional `k`-vector spaces, whose monoidal
associator is twisted by the normalized 3-cocycle `ω`. -/
@[ext]
structure PointedGradedVec (k : Type u) [Field k] (G : Type v) [Group G]
    (ω : NormalizedThreeCocycle G k) where
  /-- The homogeneous component in degree `g : G`. -/
  deg : G → FGModuleCat.{max u v} k

namespace PointedGradedVec

section Category

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : NormalizedThreeCocycle G k}

/-- Morphisms in `PointedGradedVec k G ω` are degree-preserving families of linear maps. -/
@[ext]
structure Hom (V W : PointedGradedVec k G ω) where
  /-- The linear map in degree `g : G`. -/
  app : ∀ g : G, V.deg g ⟶ W.deg g

instance instCategory : Category.{max u v} (PointedGradedVec k G ω) where
  Hom V W := Hom V W
  id V := ⟨fun g ↦ 𝟙 (V.deg g)⟩
  comp f g := ⟨fun h ↦ f.app h ≫ g.app h⟩

@[ext] theorem hom_ext {V W : PointedGradedVec k G ω} {f g : V ⟶ W}
    (h : ∀ x : G, f.app x = g.app x) : f = g := Hom.ext (funext h)

@[simp] theorem id_app (V : PointedGradedVec k G ω) (g : G) :
    (𝟙 V : V ⟶ V).app g = 𝟙 (V.deg g) := rfl

@[simp] theorem comp_app {U V W : PointedGradedVec k G ω} (f : U ⟶ V) (g : V ⟶ W) (h : G) :
    (f ≫ g).app h = f.app h ≫ g.app h := rfl

/-- Equivalence between `V ⟶ W` and the product of homogeneous morphism spaces. -/
@[expose]
def homEquivPi (V W : PointedGradedVec k G ω) : (V ⟶ W) ≃ ∀ g : G, V.deg g ⟶ W.deg g where
  toFun f := f.app
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroupHom (V W : PointedGradedVec k G ω) : AddCommGroup (V ⟶ W) :=
  (homEquivPi V W).addCommGroup

@[simp] theorem add_app {V W : PointedGradedVec k G ω} (f g : V ⟶ W) (h : G) :
    (f + g).app h = f.app h + g.app h := rfl

@[simp] theorem zero_app {V W : PointedGradedVec k G ω} (h : G) :
    (0 : V ⟶ W).app h = 0 := rfl

@[simp] theorem neg_app {V W : PointedGradedVec k G ω} (f : V ⟶ W) (h : G) :
    (-f).app h = -f.app h := rfl

@[simp] theorem sub_app {V W : PointedGradedVec k G ω} (f g : V ⟶ W) (h : G) :
    (f - g).app h = f.app h - g.app h := rfl

instance instPreadditive : Preadditive (PointedGradedVec k G ω) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.comp_add _ _ _ _ _ _

instance instModuleHom (V W : PointedGradedVec k G ω) : Module k (V ⟶ W) where
  smul r f := ⟨fun h ↦ r • f.app h⟩
  one_smul _ := hom_ext fun _ ↦ one_smul k _
  mul_smul _ _ _ := hom_ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := hom_ext fun _ ↦ smul_zero _
  smul_add _ _ _ := hom_ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := hom_ext fun _ ↦ add_smul _ _ _
  zero_smul _ := hom_ext fun _ ↦ zero_smul k _

@[simp] theorem smul_app {V W : PointedGradedVec k G ω} (r : k) (f : V ⟶ W) (h : G) :
    (r • f).app h = r • f.app h := rfl

instance instLinear : Linear k (PointedGradedVec k G ω) where
  homModule := instModuleHom
  smul_comp _ _ _ _ _ _ := hom_ext fun _ ↦ Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := hom_ext fun _ ↦ Linear.comp_smul _ _ _ _ _ _

/-- Equivalence between `PointedGradedVec k G ω` and `GradedObject G (FGModuleCat k)`. -/
@[expose]
def toGradedObjectEquiv :
    PointedGradedVec k G ω ≌ GradedObject G (FGModuleCat.{max u v} k) where
  functor := { obj := fun V ↦ V.deg, map := fun f ↦ f.app }
  inverse := { obj := fun V ↦ ⟨V⟩, map := fun f ↦ ⟨f⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

@[simp] theorem toGradedObjectEquiv_functor_obj (V : PointedGradedVec k G ω) :
    (toGradedObjectEquiv (k := k) (G := G) (ω := ω)).functor.obj V = V.deg := rfl

@[simp] theorem toGradedObjectEquiv_functor_map {V W : PointedGradedVec k G ω} (f : V ⟶ W) :
    (toGradedObjectEquiv (k := k) (G := G) (ω := ω)).functor.map f = f.app := rfl

instance instAdditiveToGradedObjectEquivFunctor :
    (toGradedObjectEquiv (k := k) (G := G) (ω := ω)).functor.Additive where
  map_add := rfl

instance instHasFiniteLimits : HasFiniteLimits (PointedGradedVec k G ω) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence
    (toGradedObjectEquiv (k := k) (G := G) (ω := ω)).functor⟩

instance instAbelian : Abelian (PointedGradedVec k G ω) :=
  abelianOfEquivalence (toGradedObjectEquiv (k := k) (G := G) (ω := ω)).functor

instance instHasFiniteBiproducts : HasFiniteBiproducts (PointedGradedVec k G ω) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Lift a `k`-linear map between homogeneous components into a morphism in `FGModuleCat k`. -/
@[expose]
def fgHom {A B : FGModuleCat.{max u v} k}
    (f : (A : Type (max u v)) →ₗ[k] (B : Type (max u v))) : A ⟶ B :=
  InducedCategory.homMk (ModuleCat.ofHom f)

@[simp] theorem fgHom_hom_hom {A B : FGModuleCat.{max u v} k}
    (f : (A : Type (max u v)) →ₗ[k] (B : Type (max u v))) : (fgHom f).hom.hom = f := rfl

/-- Degree-transport linear equivalence along an equality `g = h` in `G`. -/
@[expose]
def degEquiv {V : PointedGradedVec k G ω} {g h : G} (e : g = h) :
    (V.deg g : Type (max u v)) ≃ₗ[k] (V.deg h : Type (max u v)) :=
  e ▸ LinearEquiv.refl k (V.deg g)

@[simp] theorem degEquiv_rfl {V : PointedGradedVec k G ω} (g : G) :
    degEquiv (V := V) (rfl : g = g) = LinearEquiv.refl k (V.deg g) := rfl

@[simp] theorem degEquiv_apply_degEquiv {V : PointedGradedVec k G ω} {g₁ g₂ g₃ : G}
    (e₁ : g₁ = g₂) (e₂ : g₂ = g₃) (v : V.deg g₁) :
    degEquiv e₂ (degEquiv e₁ v) = degEquiv (e₁.trans e₂) v := by subst e₁; subst e₂; rfl

@[simp] theorem degEquiv_symm {V : PointedGradedVec k G ω} {g h : G} (e : g = h) :
    (degEquiv (V := V) e).symm = degEquiv e.symm := by subst e; rfl

theorem degEquiv_naturality {V W : PointedGradedVec k G ω} (f : V ⟶ W) {g h : G}
    (e : g = h) (v : V.deg g) :
    (f.app h).hom.hom (degEquiv e v) = degEquiv e ((f.app g).hom.hom v) := by subst e; rfl

theorem inv_mul_cancel_step (a b g : G) : (b⁻¹ * a)⁻¹ * (b⁻¹ * g) = a⁻¹ * g := by
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

theorem mul_inv_step (b c g : G) : (b * c)⁻¹ * g = c⁻¹ * (b⁻¹ * g) := by
  rw [mul_inv_rev, mul_assoc]

theorem pi_single_cast {I : Type v} [DecidableEq I] {M : I → Type (max u v)}
    [∀ i, Zero (M i)] {a a' : I} (h : a' = a) (x : M a') :
    Pi.single a' x = Pi.single a (h ▸ x) := by subst h; rfl

/-- Extensionality for `k`-linear maps out of a finite product of tensor products. -/
theorem pi_tensor_hom_ext {I : Type v} [Finite I] [DecidableEq I]
    {M N : I → Type (max u v)} {T : Type (max u v)}
    [∀ h, AddCommGroup (M h)] [∀ h, Module k (M h)]
    [∀ h, AddCommGroup (N h)] [∀ h, Module k (N h)]
    [AddCommGroup T] [Module k T] {φ ψ : (∀ h : I, M h ⊗[k] N h) →ₗ[k] T}
    (H : ∀ (h : I) (v : M h) (w : N h),
      φ (Pi.single h (v ⊗ₜ[k] w)) = ψ (Pi.single h (v ⊗ₜ[k] w))) : φ = ψ := by
  have := Fintype.ofFinite I
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = ∑ h : I, Pi.single h (x h) := by funext h'; simp [Finset.sum_apply]
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun h _ ↦ LinearMap.congr_fun
    (TensorProduct.ext' fun v w ↦ H h v w :
      φ.comp (LinearMap.single k (fun h ↦ M h ⊗[k] N h) h) =
        ψ.comp (LinearMap.single k (fun h ↦ M h ⊗[k] N h) h)) (x h)

end Category

/-! ### Simple Objects -/

section SimpleObj

variable {k : Type u} [Field k] {G : Type v} [Group G] [DecidableEq G]
  {ω : NormalizedThreeCocycle G k}

/-- The homogeneous one-dimensional vector space `k` concentrated in degree `g : G`. -/
abbrev simpleObj (g : G) : PointedGradedVec k G ω :=
  ⟨fun h ↦ if h = g then FGModuleCat.of k (ULift.{v} k) else FGModuleCat.of k PUnit.{max u v + 1}⟩

/-- Linear equivalence identifying `(simpleObj g).deg g` with `k`. -/
def simpleObjDegSelfEquiv (g : G) :
    ((simpleObj (k := k) (ω := ω) g).deg g : Type (max u v)) ≃ₗ[k] k :=
  (FGModuleCat.isoToLinearEquiv
    (eqToIso (by simp : (simpleObj (k := k) (ω := ω) g).deg g =
      FGModuleCat.of k (ULift.{v} k)))).trans ULift.moduleEquiv

/-- The canonical basis vector `1` in `(simpleObj g).deg g`. -/
def simpleObjUnit (g : G) : (simpleObj (k := k) (ω := ω) g).deg g :=
  (simpleObjDegSelfEquiv g).symm 1

theorem simpleObjUnit_def (g : G) :
    simpleObjUnit (k := k) (ω := ω) g = (simpleObjDegSelfEquiv g).symm 1 := by rfl

@[simp] theorem simpleObjDegSelfEquiv_unit (g : G) :
    simpleObjDegSelfEquiv (k := k) (ω := ω) g (simpleObjUnit g) = 1 :=
  (simpleObjDegSelfEquiv g).apply_symm_apply 1

@[simp] theorem simpleObjDegSelfEquiv_symm_apply (g : G) (c : k) :
    (simpleObjDegSelfEquiv (k := k) (ω := ω) g).symm c = c • simpleObjUnit g := by
  rw [simpleObjUnit_def, ← map_smul, smul_eq_mul, mul_one]

@[simp] theorem simpleObjUnit_ne_zero (g : G) :
    simpleObjUnit (k := k) (ω := ω) g ≠ 0 := fun h ↦
  one_ne_zero <| by
    have h1 := congrArg (simpleObjDegSelfEquiv (k := k) (ω := ω) g) h
    rw [simpleObjDegSelfEquiv_unit, map_zero] at h1
    exact h1

/-- Off-diagonal homogeneous components of `simpleObj g` are subsingletons. -/
theorem subsingleton_simpleObj_deg_ne {g h : G} (hh : h ≠ g) :
    Subsingleton ((simpleObj (k := k) (ω := ω) g).deg h) :=
  (FGModuleCat.isoToLinearEquiv
    (eqToIso (by simp [hh] : (simpleObj (k := k) (ω := ω) g).deg h =
      FGModuleCat.of k PUnit.{max u v + 1}))).toEquiv.subsingleton

/-- Every homogeneous one-dimensional object `simpleObj g` is simple in
`PointedGradedVec k G ω`. -/
instance instSimpleSimpleObj (g : G) : Simple (simpleObj (k := k) (ω := ω) g) := by
  refine ⟨fun {Y} f hf ↦ ⟨fun _ h0 ↦ ?_, fun hne ↦ ?_⟩⟩
  · have hid : (𝟙 (simpleObj (k := k) (ω := ω) g) : simpleObj g ⟶ simpleObj g) = 0 :=
      (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans comp_zero)
    have h1 := congrArg (fun m : simpleObj (k := k) (ω := ω) g ⟶ simpleObj g ↦
      simpleObjDegSelfEquiv g ((m.app g).hom.hom (simpleObjUnit g))) hid
    simp only [id_app, FGModuleCat.hom_hom_id, LinearMap.id_apply, zero_app] at h1
    rw [simpleObjDegSelfEquiv_unit] at h1
    exact one_ne_zero (h1.trans (by change simpleObjDegSelfEquiv g 0 = 0; exact map_zero _))
  · have hinj : ∀ h : G, Function.Injective (f.app h).hom.hom := fun h ↦ by
      have : Mono (f.app h) :=
        ((toGradedObjectEquiv (k := k) (G := G) (ω := ω)).functor ⋙ GradedObject.eval h).map_mono f
      exact (ModuleCat.mono_iff_injective (f.app h).hom).mp
        ((forget₂ (FGModuleCat.{max u v} k) (ModuleCat.{max u v} k)).map_mono (f.app h))
    obtain ⟨y₀, hy₀⟩ : ∃ y : Y.deg g, (f.app g).hom.hom y ≠ 0 := by
      by_contra h; push Not at h
      refine hne (hom_ext fun h' ↦ FGModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_)
      by_cases hh : h' = g
      · subst hh; exact h y
      · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hh; exact Subsingleton.elim _ _
    set c : k := simpleObjDegSelfEquiv g ((f.app g).hom.hom y₀)
    have hc : c ≠ 0 := fun h0 ↦ hy₀ ((simpleObjDegSelfEquiv g).map_eq_zero_iff.mp h0)
    have hsurj : Function.Surjective (f.app g).hom.hom := fun x ↦
      ⟨(simpleObjDegSelfEquiv g x * c⁻¹) • y₀, (simpleObjDegSelfEquiv g).injective <| by
        simp only [map_smul, smul_eq_mul, c]; exact inv_mul_cancel_right₀ hc _⟩
    let eg : Y.deg g ≃ₗ[k] (simpleObj g).deg g :=
      LinearEquiv.ofBijective (f.app g).hom.hom ⟨hinj g, hsurj⟩
    refine ⟨⟨⟨fun h ↦ if hh : h = g then
        (eqToIso (congrArg (simpleObj g).deg hh)).hom ≫ fgHom eg.symm.toLinearMap ≫
          (eqToIso (congrArg Y.deg hh.symm)).hom else 0⟩, ?_, ?_⟩⟩
    · refine hom_ext fun h ↦ FGModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
      by_cases hh : h = g
      · subst hh
        simp only [comp_app, FGModuleCat.hom_hom_comp, id_app, FGModuleCat.hom_hom_id,
          LinearMap.comp_apply, LinearMap.id_apply, ↓reduceDIte, eqToIso_refl, Iso.refl_hom,
          Category.id_comp, Category.comp_id, fgHom_hom_hom]
        exact eg.symm_apply_apply y
      · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hh
        exact hinj h (Subsingleton.elim _ _)
    · refine hom_ext fun h ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
      by_cases hh : h = g
      · subst hh
        simp only [comp_app, FGModuleCat.hom_hom_comp, id_app, FGModuleCat.hom_hom_id,
          LinearMap.comp_apply, LinearMap.id_apply, ↓reduceDIte, eqToIso_refl, Iso.refl_hom,
          Category.id_comp, Category.comp_id, fgHom_hom_hom]
        exact eg.apply_symm_apply x
      · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hh; exact Subsingleton.elim _ _

end SimpleObj

/-! ### Monoidal, Preadditive-Monoidal, and Linear-Monoidal Structure -/

section Monoidal

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : NormalizedThreeCocycle G k}

/-- Convolution tensor product `(V ⊗ W)_g = ∏_{h ∈ G} V_h ⊗_k W_{h⁻¹ g}`. -/
abbrev tensorObj (V W : PointedGradedVec k G ω) : PointedGradedVec k G ω :=
  ⟨fun g ↦ FGModuleCat.of k (∀ h : G, (V.deg h : Type (max u v)) ⊗[k] (W.deg (h⁻¹ * g)))⟩

/-- The tensor unit `𝟙_` is `simpleObj 1`. -/
abbrev tensorUnit : PointedGradedVec k G ω := simpleObj 1

/-- Left whiskering `V ◁ f` on `PointedGradedVec k G ω`. -/
def whiskerLeft (V : PointedGradedVec k G ω) {W₁ W₂ : PointedGradedVec k G ω} (f : W₁ ⟶ W₂) :
    tensorObj V W₁ ⟶ tensorObj V W₂ where
  app g := fgHom <| LinearMap.pi fun h ↦
    ((f.app (h⁻¹ * g)).hom.hom.lTensor (V.deg h)).comp
      (LinearMap.proj (R := k)
        (φ := fun h ↦ (V.deg h : Type (max u v)) ⊗[k] (W₁.deg (h⁻¹ * g))) h)

/-- Right whiskering `f ▷ W` on `PointedGradedVec k G ω`. -/
def whiskerRight {V₁ V₂ : PointedGradedVec k G ω} (f : V₁ ⟶ V₂) (W : PointedGradedVec k G ω) :
    tensorObj V₁ W ⟶ tensorObj V₂ W where
  app g := fgHom <| LinearMap.pi fun h ↦
    ((f.app h).hom.hom.rTensor (W.deg (h⁻¹ * g))).comp
      (LinearMap.proj (R := k)
        (φ := fun h ↦ (V₁.deg h : Type (max u v)) ⊗[k] (W.deg (h⁻¹ * g))) h)

theorem whiskerLeft_single (V : PointedGradedVec k G ω) {W₁ W₂ : PointedGradedVec k G ω}
    (f : W₁ ⟶ W₂) (g h : G) (v : V.deg h) (w : W₁.deg (h⁻¹ * g)) :
    ((whiskerLeft V f).app g).hom.hom (Pi.single h (v ⊗ₜ[k] w)) =
      Pi.single h (v ⊗ₜ[k] (f.app (h⁻¹ * g)).hom.hom w) := by
  funext h'
  simp only [whiskerLeft, fgHom_hom_hom, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  by_cases hh : h' = h
  · subst hh; simp
  · simp [hh]

theorem whiskerRight_single {V₁ V₂ : PointedGradedVec k G ω} (f : V₁ ⟶ V₂)
    (W : PointedGradedVec k G ω) (g h : G) (v : V₁.deg h) (w : W.deg (h⁻¹ * g)) :
    ((whiskerRight f W).app g).hom.hom (Pi.single h (v ⊗ₜ[k] w)) =
      Pi.single h ((f.app h).hom.hom v ⊗ₜ[k] w) := by
  funext h'
  simp only [whiskerRight, fgHom_hom_hom, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  by_cases hh : h' = h
  · subst hh; simp
  · simp [hh]

/-- The `k`-linear forward associator map in degree `g` twisted by `ω`. -/
def assocHomLinear (U V W : PointedGradedVec k G ω) (g : G) :
    ((tensorObj (tensorObj U V) W).deg g : Type (max u v)) →ₗ[k]
      ((tensorObj U (tensorObj V W)).deg g : Type (max u v)) :=
  LinearMap.pi fun b ↦ ∑ c : G, (ω.ω b c (c⁻¹ * (b⁻¹ * g)) : k) •
    ((LinearMap.single k
        (fun c' ↦ (V.deg c' : Type (max u v)) ⊗[k] (W.deg (c'⁻¹ * (b⁻¹ * g)))) c).lTensor
        (U.deg b)).comp
      ((TensorProduct.assoc k (U.deg b) (V.deg c) (W.deg (c⁻¹ * (b⁻¹ * g)))).toLinearMap.comp
        ((TensorProduct.congr
            (TensorProduct.congr (LinearEquiv.refl k (U.deg b))
              (degEquiv (V := V) (inv_mul_cancel_left b c)))
            (degEquiv (V := W) (mul_inv_step b c g))).toLinearMap.comp
          (((LinearMap.proj (R := k)
              (φ := fun b' ↦ (U.deg b' : Type (max u v)) ⊗[k] (V.deg (b'⁻¹ * (b * c))))
              b).rTensor (W.deg ((b * c)⁻¹ * g))).comp
            (LinearMap.proj (R := k)
              (φ := fun a ↦ ((tensorObj U V).deg a : Type (max u v)) ⊗[k] (W.deg (a⁻¹ * g)))
              (b * c)))))

/-- The `k`-linear inverse associator map in degree `g` twisted by `ω⁻¹`. -/
def assocInvLinear (U V W : PointedGradedVec k G ω) (g : G) :
    ((tensorObj U (tensorObj V W)).deg g : Type (max u v)) →ₗ[k]
      ((tensorObj (tensorObj U V) W).deg g : Type (max u v)) :=
  LinearMap.pi fun a ↦ ∑ b : G, ((ω.ω b (b⁻¹ * a) (a⁻¹ * g))⁻¹ : k) •
    ((LinearMap.single k
        (fun b' ↦ (U.deg b' : Type (max u v)) ⊗[k] (V.deg (b'⁻¹ * a))) b).rTensor
        (W.deg (a⁻¹ * g))).comp
      ((TensorProduct.assoc k (U.deg b) (V.deg (b⁻¹ * a)) (W.deg (a⁻¹ * g))).symm.toLinearMap.comp
        ((TensorProduct.congr (LinearEquiv.refl k (U.deg b))
            (TensorProduct.congr (LinearEquiv.refl k (V.deg (b⁻¹ * a)))
              (degEquiv (V := W) (inv_mul_cancel_step a b g)))).toLinearMap.comp
          (((LinearMap.proj (R := k)
              (φ := fun c ↦ (V.deg c : Type (max u v)) ⊗[k] (W.deg (c⁻¹ * (b⁻¹ * g))))
              (b⁻¹ * a)).lTensor (U.deg b)).comp
            (LinearMap.proj (R := k)
              (φ := fun b' ↦ (U.deg b' : Type (max u v)) ⊗[k] ((tensorObj V W).deg (b'⁻¹ * g)))
              b))))

omit [Fintype G] in
theorem degEquiv_cast_right {V W : PointedGradedVec k G ω} {g b c c' : G} (h : c' = c)
    (v : V.deg c) (w : W.deg (c⁻¹ * (b⁻¹ * g)))
    (ev : c = c') (ew : c⁻¹ * (b⁻¹ * g) = c'⁻¹ * (b⁻¹ * g)) :
    Pi.single (M := fun x ↦ (V.deg x : Type (max u v)) ⊗[k] W.deg (x⁻¹ * (b⁻¹ * g)))
      c' (degEquiv (V := V) ev v ⊗ₜ[k] degEquiv (V := W) ew w) =
      Pi.single c (v ⊗ₜ[k] w) := by subst h; simp [degEquiv_rfl]

theorem assocHomLinear_single (U V W : PointedGradedVec k G ω) (g a b : G)
    (u : U.deg b) (v : V.deg (b⁻¹ * a)) (w : W.deg (a⁻¹ * g)) :
    assocHomLinear U V W g (Pi.single a (Pi.single b (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
      (ω.ω b (b⁻¹ * a) (a⁻¹ * g) : k) • Pi.single b (u ⊗ₜ[k] Pi.single (b⁻¹ * a)
        (v ⊗ₜ[k] degEquiv (V := W) (inv_mul_cancel_step a b g).symm w)) := by
  funext b'
  rw [Pi.smul_apply]
  unfold assocHomLinear
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  by_cases hb : b' = b
  · subst hb
    revert v w
    obtain ⟨c, rfl⟩ : ∃ c, a = b' * c := ⟨b'⁻¹ * a, (mul_inv_cancel_left b' a).symm⟩
    intro w v
    rw [Finset.sum_eq_single c]
    · rw [LinearMap.proj_apply, Pi.single_eq_same, LinearMap.rTensor_tmul, LinearMap.proj_apply,
        Pi.single_eq_same]
      simp only [LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.single_apply, Pi.single_eq_same]
      have h1 : b'⁻¹ * (b' * c) = c := inv_mul_cancel_left b' c
      have h2 : (b' * c)⁻¹ * g = c⁻¹ * (b'⁻¹ * g) := mul_inv_step b' c g
      congr 1
      · rw [h1, h2]
      · congr 1
        have h3 := degEquiv_cast_right (k := k) (V := V) (W := W) (g := g) (b := b')
          h1.symm v (degEquiv (V := W) (inv_mul_cancel_step (b' * c) b' g).symm w)
          h1 (by rw [h1])
        simpa only [degEquiv_apply_degEquiv] using h3
    · intro c' _ hc'
      rw [LinearMap.proj_apply,
        Pi.single_eq_of_ne (fun h ↦ hc' (mul_left_cancel h)),
        map_zero, map_zero, map_zero, map_zero, smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Pi.single_eq_of_ne hb, smul_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hbc : b' * c = a
    · subst hbc
      rw [LinearMap.proj_apply, Pi.single_eq_same, LinearMap.rTensor_tmul, LinearMap.proj_apply,
        Pi.single_eq_of_ne hb, TensorProduct.zero_tmul, map_zero, map_zero, map_zero, smul_zero]
    · rw [LinearMap.proj_apply, Pi.single_eq_of_ne hbc,
        map_zero, map_zero, map_zero, map_zero, smul_zero]

theorem assocInvLinear_single (U V W : PointedGradedVec k G ω) (g b c : G)
    (u : U.deg b) (v : V.deg c) (w : W.deg (c⁻¹ * (b⁻¹ * g))) :
    assocInvLinear U V W g (Pi.single b (u ⊗ₜ[k] Pi.single c (v ⊗ₜ[k] w))) =
      ((ω.ω b c (c⁻¹ * (b⁻¹ * g)))⁻¹ : k) •
        Pi.single (b * c) (Pi.single b (u ⊗ₜ[k] degEquiv (V := V) (inv_mul_cancel_left b c).symm v)
          ⊗ₜ[k] degEquiv (V := W) (mul_inv_step b c g).symm w) := by
  funext a
  rw [Pi.smul_apply]
  unfold assocInvLinear
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  by_cases ha : a = b * c
  · have hc : c = b⁻¹ * a := by rw [ha, inv_mul_cancel_left]
    revert v w; subst hc; intro v w
    rw [Finset.sum_eq_single b]
    · rw [LinearMap.proj_apply, Pi.single_eq_same, LinearMap.lTensor_tmul, LinearMap.proj_apply,
        Pi.single_eq_same]
      simp only [LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.single_apply]
      have ha' : b * (b⁻¹ * a) = a := mul_inv_cancel_left b a
      have hdeg : (b⁻¹ * a)⁻¹ * (b⁻¹ * g) = a⁻¹ * g := inv_mul_cancel_step a b g
      congr 1
      · rw [hdeg]
      · rw [pi_single_cast ha', Pi.single_eq_same]
        let M : G → Type (max u v) := fun a' ↦
          ((tensorObj U V).deg a' : Type (max u v)) ⊗[k] W.deg (a'⁻¹ * g)
        have hcast : ∀ (a' : G) (e : a' = a) (v' : V.deg (b⁻¹ * a))
            (w' : W.deg ((b⁻¹ * a)⁻¹ * (b⁻¹ * g))),
            (e ▸ (Pi.single b (u ⊗ₜ[k] degEquiv (V := V) (show b⁻¹ * a = b⁻¹ * a' by rw [e]) v')
                ⊗ₜ[k] degEquiv (V := W)
                  (show (b⁻¹ * a)⁻¹ * (b⁻¹ * g) = a'⁻¹ * g by rw [e, hdeg]) w' : M a') : M a) =
            Pi.single b (u ⊗ₜ[k] v') ⊗ₜ[k] degEquiv (V := W) hdeg w' := by
          rintro _ rfl v' w'; simp [degEquiv_rfl]
        exact (hcast (b * (b⁻¹ * a)) ha' v w).symm
    · intro b' _ hb'
      rw [LinearMap.proj_apply, Pi.single_eq_of_ne hb',
        map_zero, map_zero, map_zero, map_zero, smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Pi.single_eq_of_ne ha, smul_zero]
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    by_cases hb' : b' = b
    · subst hb'
      rw [LinearMap.proj_apply, Pi.single_eq_same, LinearMap.lTensor_tmul, LinearMap.proj_apply,
        Pi.single_eq_of_ne (fun h ↦ ha (by rw [← h, mul_inv_cancel_left])),
        TensorProduct.tmul_zero, map_zero, map_zero, map_zero, smul_zero]
    · rw [LinearMap.proj_apply, Pi.single_eq_of_ne hb',
        map_zero, map_zero, map_zero, map_zero, smul_zero]

/-- Extensionality for linear maps out of `((U ⊗ V) ⊗ W).deg g`. -/
theorem triple_left_hom_ext {U V W : PointedGradedVec k G ω} {g : G} {T : Type (max u v)}
    [AddCommGroup T] [Module k T]
    {φ ψ : ((tensorObj (tensorObj U V) W).deg g : Type (max u v)) →ₗ[k] T}
    (H : ∀ (a b : G) (u : U.deg b) (v : V.deg (b⁻¹ * a)) (w : W.deg (a⁻¹ * g)),
      φ (Pi.single a (Pi.single b (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
        ψ (Pi.single a (Pi.single b (u ⊗ₜ[k] v) ⊗ₜ[k] w))) : φ = ψ := by
  refine pi_tensor_hom_ext fun a uv w ↦ ?_
  have huv : uv = ∑ b : G, Pi.single b (uv b) := by funext b'; simp [Finset.sum_apply]
  rw [huv, TensorProduct.sum_tmul]
  change φ (LinearMap.single k _ a (∑ b : G, Pi.single b (uv b) ⊗ₜ[k] w)) =
    ψ (LinearMap.single k _ a (∑ b : G, Pi.single b (uv b) ⊗ₜ[k] w))
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ LinearMap.congr_fun
    (TensorProduct.ext' fun u v ↦ H a b u v w :
      φ.comp ((LinearMap.single k _ a).comp
        (((LinearMap.single k _ b).rTensor (W.deg (a⁻¹ * g))).comp
          ((TensorProduct.mk k _ _).flip w))) =
      ψ.comp ((LinearMap.single k _ a).comp
        (((LinearMap.single k _ b).rTensor (W.deg (a⁻¹ * g))).comp
          ((TensorProduct.mk k _ _).flip w))))
    (uv b)

/-- Extensionality for linear maps out of `(U ⊗ (V ⊗ W)).deg g`. -/
theorem triple_right_hom_ext {U V W : PointedGradedVec k G ω} {g : G} {T : Type (max u v)}
    [AddCommGroup T] [Module k T]
    {φ ψ : ((tensorObj U (tensorObj V W)).deg g : Type (max u v)) →ₗ[k] T}
    (H : ∀ (b c : G) (u : U.deg b) (v : V.deg c) (w : W.deg (c⁻¹ * (b⁻¹ * g))),
      φ (Pi.single b (u ⊗ₜ[k] Pi.single c (v ⊗ₜ[k] w))) =
        ψ (Pi.single b (u ⊗ₜ[k] Pi.single c (v ⊗ₜ[k] w)))) : φ = ψ := by
  refine pi_tensor_hom_ext fun b u vw ↦ ?_
  have hvw : vw = ∑ c : G, Pi.single c (vw c) := by funext c'; simp [Finset.sum_apply]
  rw [hvw, TensorProduct.tmul_sum]
  change φ (LinearMap.single k _ b (∑ c : G, u ⊗ₜ[k] Pi.single c (vw c))) =
    ψ (LinearMap.single k _ b (∑ c : G, u ⊗ₜ[k] Pi.single c (vw c)))
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ LinearMap.congr_fun
    (TensorProduct.ext' fun v w ↦ H b c u v w :
      φ.comp ((LinearMap.single k _ b).comp
        (((LinearMap.single k _ c).lTensor (U.deg b)).comp (TensorProduct.mk k _ _ u))) =
      ψ.comp ((LinearMap.single k _ b).comp
        (((LinearMap.single k _ c).lTensor (U.deg b)).comp (TensorProduct.mk k _ _ u))))
    (vw c)

private lemma quad_left_hom_ext {W X Y Z : PointedGradedVec k G ω} {g : G} {T : Type (max u v)}
    [AddCommGroup T] [Module k T]
    {φ ψ : ((tensorObj (tensorObj (tensorObj W X) Y) Z).deg g : Type (max u v)) →ₗ[k] T}
    (H : ∀ (a b c : G) (w : W.deg c) (x : X.deg (c⁻¹ * b)) (y : Y.deg (b⁻¹ * a))
        (z : Z.deg (a⁻¹ * g)),
      φ (Pi.single a (Pi.single b (Pi.single c (w ⊗ₜ[k] x) ⊗ₜ[k] y) ⊗ₜ[k] z)) =
        ψ (Pi.single a (Pi.single b (Pi.single c (w ⊗ₜ[k] x) ⊗ₜ[k] y) ⊗ₜ[k] z))) : φ = ψ := by
  refine triple_left_hom_ext fun a b wx y z ↦ ?_
  have hwx : wx = ∑ c : G, Pi.single c (wx c) := by funext c'; simp [Finset.sum_apply]
  rw [hwx, TensorProduct.sum_tmul]
  let L : ((tensorObj W X).deg b ⊗[k] Y.deg (b⁻¹ * a)) →ₗ[k]
      ((tensorObj (tensorObj (tensorObj W X) Y) Z).deg g : Type (max u v)) :=
    (LinearMap.single k
        (fun a' ↦ ((tensorObj (tensorObj W X) Y).deg a' : Type (max u v)) ⊗[k] Z.deg (a'⁻¹ * g))
        a).comp (((TensorProduct.mk k _ _).flip z).comp (LinearMap.single k
          (fun b' ↦ ((tensorObj W X).deg b' : Type (max u v)) ⊗[k] Y.deg (b'⁻¹ * a)) b))
  change φ (L (∑ c : G, Pi.single c (wx c) ⊗ₜ[k] y)) = ψ (L (∑ c : G, Pi.single c (wx c) ⊗ₜ[k] y))
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ LinearMap.congr_fun
    (TensorProduct.ext' fun w x ↦ H a b c w x y z :
      (φ.comp L).comp (((TensorProduct.mk k _ _).flip y).comp (LinearMap.single k _ c)) =
      (ψ.comp L).comp (((TensorProduct.mk k _ _).flip y).comp (LinearMap.single k _ c))) (wx c)

private lemma degEquiv_cast_left {U V W : PointedGradedVec k G ω} {g a a' b : G} (h : a' = a)
    (u : U.deg b) (v : V.deg (b⁻¹ * a)) (w : W.deg (a⁻¹ * g))
    (ev : b⁻¹ * a = b⁻¹ * a') (ew : a⁻¹ * g = a'⁻¹ * g) :
    Pi.single (M := fun x ↦ ((tensorObj U V).deg x : Type (max u v)) ⊗[k] W.deg (x⁻¹ * g))
      a' (Pi.single b (u ⊗ₜ[k] degEquiv (V := V) ev v) ⊗ₜ[k] degEquiv (V := W) ew w) =
      Pi.single a (Pi.single b (u ⊗ₜ[k] v) ⊗ₜ[k] w) := by subst h; simp [degEquiv_rfl]

/-- The `ω`-twisted associator isomorphism `(U ⊗ V) ⊗ W ≅ U ⊗ (V ⊗ W)`. -/
def associator (U V W : PointedGradedVec k G ω) :
    tensorObj (tensorObj U V) W ≅ tensorObj U (tensorObj V W) where
  hom := ⟨fun g ↦ fgHom (assocHomLinear U V W g)⟩
  inv := ⟨fun g ↦ fgHom (assocInvLinear U V W g)⟩
  hom_inv_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| triple_left_hom_ext fun a b u v w ↦ by
    change assocInvLinear U V W g
      (assocHomLinear U V W g (Pi.single a (Pi.single b (u ⊗ₜ[k] v) ⊗ₜ[k] w))) =
      Pi.single a (Pi.single b (u ⊗ₜ[k] v) ⊗ₜ[k] w)
    rw [assocHomLinear_single, map_smul, assocInvLinear_single, smul_smul]
    have hinv : (ω.ω b (b⁻¹ * a) (a⁻¹ * g) : k) *
        ((ω.ω b (b⁻¹ * a) ((b⁻¹ * a)⁻¹ * (b⁻¹ * g)))⁻¹ : k) = 1 := by
      rw [inv_mul_cancel_step, mul_inv_cancel₀ (ω.ω b (b⁻¹ * a) (a⁻¹ * g)).ne_zero]
    rw [hinv, one_smul, degEquiv_apply_degEquiv]
    exact degEquiv_cast_left (mul_inv_cancel_left b a) u v w _ _
  inv_hom_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| triple_right_hom_ext fun b c u v w ↦ by
    change assocHomLinear U V W g
      (assocInvLinear U V W g (Pi.single b (u ⊗ₜ[k] Pi.single c (v ⊗ₜ[k] w)))) =
      Pi.single b (u ⊗ₜ[k] Pi.single c (v ⊗ₜ[k] w))
    rw [assocInvLinear_single, map_smul, assocHomLinear_single, smul_smul]
    have hinv : ((ω.ω b c (c⁻¹ * (b⁻¹ * g)))⁻¹ : k) *
        (ω.ω b (b⁻¹ * (b * c)) ((b * c)⁻¹ * g) : k) = 1 := by
      rw [inv_mul_cancel_left, mul_inv_step, inv_mul_cancel₀ (ω.ω b c (c⁻¹ * (b⁻¹ * g))).ne_zero]
    rw [hinv, one_smul, degEquiv_apply_degEquiv]
    congr 1; congr 1
    exact degEquiv_cast_right (inv_mul_cancel_left b c) v w _ _

/-- Left unitor `𝟙_ ⊗ V ≅ V` on `PointedGradedVec k G ω`. -/
def leftUnitor (V : PointedGradedVec k G ω) : tensorObj tensorUnit V ≅ V where
  hom := ⟨fun g ↦ fgHom <| ((TensorProduct.lid k (V.deg g)).toLinearMap.comp
      (TensorProduct.congr (simpleObjDegSelfEquiv 1)
        (degEquiv (V := V) (by rw [inv_one, one_mul]))).toLinearMap).comp
      (LinearMap.proj (R := k)
        (φ := fun h ↦ (tensorUnit.deg h : Type (max u v)) ⊗[k] (V.deg (h⁻¹ * g))) 1)⟩
  inv := ⟨fun g ↦ fgHom <| (LinearMap.single k
      (fun h ↦ (tensorUnit.deg h : Type (max u v)) ⊗[k] (V.deg (h⁻¹ * g))) 1).comp
      ((TensorProduct.congr (simpleObjDegSelfEquiv 1).symm
          (degEquiv (V := V) (by rw [inv_one, one_mul])).symm).toLinearMap.comp
        (TensorProduct.lid k (V.deg g)).symm.toLinearMap)⟩
  hom_inv_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h u v ↦ by
    simp only [comp_app, FGModuleCat.hom_hom_comp, fgHom_hom_hom, id_app, FGModuleCat.hom_hom_id,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.proj_apply]
    by_cases hh : h = 1
    · subst hh
      simp only [Pi.single_eq_same, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
        TensorProduct.lid_tmul, TensorProduct.lid_symm_apply, LinearMap.single_apply, map_smul,
        LinearEquiv.symm_apply_apply]
      rw [← Pi.single_smul, TensorProduct.smul_tmul', ← map_smul, smul_eq_mul, mul_one,
        LinearEquiv.symm_apply_apply]
    · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hh
      have hu : u = 0 := Subsingleton.elim u 0; subst hu
      simp [Pi.single_eq_of_ne (Ne.symm hh)]
  inv_hom_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by simp [fgHom_hom_hom]

/-- Right unitor `V ⊗ 𝟙_ ≅ V` on `PointedGradedVec k G ω`. -/
def rightUnitor (V : PointedGradedVec k G ω) : tensorObj V tensorUnit ≅ V where
  hom := ⟨fun g ↦ fgHom <| ((TensorProduct.rid k (V.deg g)).toLinearMap.comp
      (TensorProduct.congr (LinearEquiv.refl k (V.deg g))
        ((degEquiv (V := tensorUnit) (inv_mul_cancel g)).trans
          (simpleObjDegSelfEquiv 1))).toLinearMap).comp
      (LinearMap.proj (R := k)
        (φ := fun h ↦ (V.deg h : Type (max u v)) ⊗[k] (tensorUnit.deg (h⁻¹ * g))) g)⟩
  inv := ⟨fun g ↦ fgHom <| (LinearMap.single k
      (fun h ↦ (V.deg h : Type (max u v)) ⊗[k] (tensorUnit.deg (h⁻¹ * g))) g).comp
      ((TensorProduct.congr (LinearEquiv.refl k (V.deg g))
          ((degEquiv (V := tensorUnit) (inv_mul_cancel g)).trans
            (simpleObjDegSelfEquiv 1)).symm).toLinearMap.comp
        (TensorProduct.rid k (V.deg g)).symm.toLinearMap)⟩
  hom_inv_id := by
    refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h v u ↦ ?_
    simp only [comp_app, FGModuleCat.hom_hom_comp, fgHom_hom_hom, id_app, FGModuleCat.hom_hom_id,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.proj_apply]
    by_cases hh : h = g
    · subst hh
      simp only [Pi.single_eq_same, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, TensorProduct.rid_tmul, TensorProduct.rid_symm_apply,
        LinearMap.single_apply, TensorProduct.smul_tmul, smul_eq_mul, mul_one,
        LinearEquiv.symm_apply_apply]
    · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω)
        (show h⁻¹ * g ≠ 1 from fun heq ↦ hh (by rw [← inv_mul_eq_one.mp heq]))
      have hu : u = 0 := Subsingleton.elim u 0; subst hu
      simp [Pi.single_eq_of_ne (Ne.symm hh)]
  inv_hom_id := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun v ↦ by simp [fgHom_hom_hom]

@[simp] theorem associator_hom_app (U V W : PointedGradedVec k G ω) (g : G) :
    ((associator U V W).hom.app g).hom.hom = assocHomLinear U V W g := by rfl

@[simp] theorem associator_inv_app (U V W : PointedGradedVec k G ω) (g : G) :
    ((associator U V W).inv.app g).hom.hom = assocInvLinear U V W g := by rfl

theorem leftUnitor_hom_single (V : PointedGradedVec k G ω) (g : G)
    (u : tensorUnit.deg 1) (v : V.deg (1⁻¹ * g)) :
    ((leftUnitor V).hom.app g).hom.hom (Pi.single 1 (u ⊗ₜ[k] v)) =
      simpleObjDegSelfEquiv 1 u • degEquiv (V := V) (by rw [inv_one, one_mul]) v := by
  simp [leftUnitor, fgHom_hom_hom]

theorem leftUnitor_inv_apply (V : PointedGradedVec k G ω) (g : G) (v : V.deg g) :
    ((leftUnitor V).inv.app g).hom.hom v =
      Pi.single (1 : G) (simpleObjUnit 1 ⊗ₜ[k]
        degEquiv (V := V) (show g = (1 : G)⁻¹ * g by rw [inv_one, one_mul]) v) := by
  simp [leftUnitor, fgHom_hom_hom, simpleObjUnit]

theorem rightUnitor_hom_single (V : PointedGradedVec k G ω) (g : G)
    (v : V.deg g) (u : tensorUnit.deg (g⁻¹ * g)) :
    ((rightUnitor V).hom.app g).hom.hom (Pi.single g (v ⊗ₜ[k] u)) =
      simpleObjDegSelfEquiv 1 (degEquiv (V := tensorUnit) (inv_mul_cancel g) u) • v := by
  simp [rightUnitor, fgHom_hom_hom]

theorem rightUnitor_inv_apply (V : PointedGradedVec k G ω) (g : G) (v : V.deg g) :
    ((rightUnitor V).inv.app g).hom.hom v =
      Pi.single g
        (v ⊗ₜ[k] degEquiv (V := tensorUnit) (inv_mul_cancel g).symm (simpleObjUnit 1)) := by
  simp only [rightUnitor, fgHom_hom_hom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_symm_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.symm_trans_apply, LinearMap.single_apply, simpleObjUnit]
  rw [degEquiv_symm]

theorem degEquiv_tensorObj_single {Y Z : PointedGradedVec k G ω} {d d' c : G} (e : d = d')
    (y : Y.deg c) (z : Z.deg (c⁻¹ * d)) :
    degEquiv (V := tensorObj Y Z) e (Pi.single c (y ⊗ₜ[k] z)) =
      Pi.single c (y ⊗ₜ[k] degEquiv (V := Z) (by rw [e]) z) := by subst e; rfl

private lemma pentagon_aux (W X Y Z : PointedGradedVec k G ω) :
    whiskerRight (associator W X Y).hom Z ≫ (associator W (tensorObj X Y) Z).hom ≫
        whiskerLeft W (associator X Y Z).hom =
      (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| quad_left_hom_ext fun a b c w x y z ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerRight_single]
  change ((whiskerLeft W (associator X Y Z).hom).app g).hom.hom
      (assocHomLinear W (tensorObj X Y) Z g (Pi.single a
        (assocHomLinear W X Y a (Pi.single b (Pi.single c (w ⊗ₜ[k] x) ⊗ₜ[k] y)) ⊗ₜ[k] z))) =
    assocHomLinear W X (tensorObj Y Z) g (assocHomLinear (tensorObj W X) Y Z g
      (Pi.single a (Pi.single b (Pi.single c (w ⊗ₜ[k] x) ⊗ₜ[k] y) ⊗ₜ[k] z)))
  rw [assocHomLinear_single, ← TensorProduct.smul_tmul', Pi.single_smul, map_smul, map_smul,
    assocHomLinear_single, map_smul, whiskerLeft_single, associator_hom_app]
  rw [assocHomLinear_single, TensorProduct.tmul_smul, Pi.single_smul, smul_smul, smul_smul,
    assocHomLinear_single, map_smul, assocHomLinear_single, smul_smul]
  have h1 : (c⁻¹ * b)⁻¹ * (c⁻¹ * a) = b⁻¹ * a := inv_mul_cancel_step b c a
  have h2 : (c⁻¹ * a)⁻¹ * (c⁻¹ * g) = a⁻¹ * g := inv_mul_cancel_step a c g
  have hpent : (ω.ω c (c⁻¹ * b) (b⁻¹ * a) : k) * (ω.ω c (c⁻¹ * a) (a⁻¹ * g) : k) *
        (ω.ω (c⁻¹ * b) ((c⁻¹ * b)⁻¹ * (c⁻¹ * a)) ((c⁻¹ * a)⁻¹ * (c⁻¹ * g)) : k) =
      (ω.ω b (b⁻¹ * a) (a⁻¹ * g) : k) * (ω.ω c (c⁻¹ * b) (b⁻¹ * g) : k) := by
    rw [h1, h2]
    have hp := congrArg Units.val (ω.pentagon c (c⁻¹ * b) (b⁻¹ * a) (a⁻¹ * g))
    simp only [Units.val_mul, mul_inv_cancel_left] at hp
    have hbc : c⁻¹ * b * (b⁻¹ * a) = c⁻¹ * a := by rw [mul_assoc, mul_inv_cancel_left]
    have hbg : b⁻¹ * a * (a⁻¹ * g) = b⁻¹ * g := by rw [mul_assoc, mul_inv_cancel_left]
    rw [hbc, hbg] at hp; exact hp
  rw [hpent, degEquiv_tensorObj_single (k := k) (Y := Y) (Z := Z)]
  have hinner : ∀ (d : G) (_ : d = b⁻¹ * a) (e₁ : b⁻¹ * a = d)
      (e₂ : a⁻¹ * g = d⁻¹ * ((c⁻¹ * b)⁻¹ * (c⁻¹ * g)))
      (e₃ : a⁻¹ * g = (b⁻¹ * a)⁻¹ * ((c⁻¹ * b)⁻¹ * (c⁻¹ * g))),
      Pi.single (M := fun x ↦ (Y.deg x : Type (max u v)) ⊗[k]
          Z.deg (x⁻¹ * ((c⁻¹ * b)⁻¹ * (c⁻¹ * g))))
        d (degEquiv (V := Y) e₁ y ⊗ₜ[k] degEquiv (V := Z) e₂ z) =
      Pi.single (b⁻¹ * a) (y ⊗ₜ[k] degEquiv (V := Z) e₃ z) := by
    rintro _ rfl e₁ e₂ e₃; simp [degEquiv_rfl]
  simp only [degEquiv_apply_degEquiv]
  rw [hinner _ h1]

private lemma triangle_aux (V W : PointedGradedVec k G ω) :
    (associator V tensorUnit W).hom ≫ whiskerLeft V (leftUnitor W).hom =
      whiskerRight (rightUnitor V).hom W := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| triple_left_hom_ext fun a b v u w ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  change ((whiskerLeft V (leftUnitor W).hom).app g).hom.hom
      (assocHomLinear V tensorUnit W g (Pi.single a (Pi.single b (v ⊗ₜ[k] u) ⊗ₜ[k] w))) =
    ((whiskerRight (rightUnitor V).hom W).app g).hom.hom
      (Pi.single a (Pi.single b (v ⊗ₜ[k] u) ⊗ₜ[k] w))
  rw [assocHomLinear_single, map_smul, whiskerLeft_single, whiskerRight_single]
  by_cases hab : b⁻¹ * a = 1
  · have ha : a = b := (inv_mul_eq_one.mp hab).symm
    subst ha
    simp only [inv_mul_cancel, ω.one_mid, Units.val_one, one_smul, leftUnitor, rightUnitor,
      fgHom_hom_hom, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
      LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.rid_tmul, LinearEquiv.trans_apply]
    rw [pi_single_cast (inv_mul_cancel a), Pi.single_eq_same]
    let M : G → Type (max u v) := fun x ↦
      ((tensorUnit (k := k) (ω := ω)).deg x : Type (max u v)) ⊗[k] W.deg (x⁻¹ * (a⁻¹ * g))
    have hcast : ∀ (e : G) (h : e = 1) (u₀ : (tensorUnit (k := k) (ω := ω)).deg e)
        (w₀ : W.deg (e⁻¹ * (a⁻¹ * g))),
        (TensorProduct.lid k (W.deg (a⁻¹ * g)))
          ((TensorProduct.congr (simpleObjDegSelfEquiv (k := k) (ω := ω) (1 : G))
              (degEquiv (V := W) (show (1 : G)⁻¹ * (a⁻¹ * g) = a⁻¹ * g by rw [inv_one, one_mul])))
            (h ▸ (u₀ ⊗ₜ[k] w₀ : M e) : M 1)) =
          simpleObjDegSelfEquiv (k := k) (ω := ω) (1 : G)
              (degEquiv (V := tensorUnit) h u₀) •
            degEquiv (V := W) (show e⁻¹ * (a⁻¹ * g) = a⁻¹ * g by rw [h, inv_one, one_mul]) w₀ := by
      intro e h; subst h; intro u₀ w₀; simp [degEquiv_rfl]
    rw [hcast _ (inv_mul_cancel a), degEquiv_apply_degEquiv, degEquiv_rfl, LinearEquiv.refl_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hab
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

private lemma associator_naturality_aux {X₁ X₂ X₃ Y₁ Y₂ Y₃ : PointedGradedVec k G ω}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    whiskerRight (whiskerRight f₁ X₂ ≫ whiskerLeft Y₁ f₂) X₃ ≫
        whiskerLeft (tensorObj Y₁ Y₂) f₃ ≫ (associator Y₁ Y₂ Y₃).hom =
      (associator X₁ X₂ X₃).hom ≫ whiskerRight f₁ (tensorObj X₂ X₃) ≫
        whiskerLeft Y₁ (whiskerRight f₂ X₃ ≫ whiskerLeft Y₂ f₃) := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| triple_left_hom_ext fun a b u v w ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerRight_single]
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerRight_single, whiskerLeft_single, whiskerLeft_single]
  change assocHomLinear _ _ _ g (Pi.single a (Pi.single b
      ((f₁.app b).hom.hom u ⊗ₜ[k] (f₂.app (b⁻¹ * a)).hom.hom v) ⊗ₜ[k]
      (f₃.app (a⁻¹ * g)).hom.hom w)) =
    ((whiskerLeft _ (whiskerRight f₂ _ ≫ whiskerLeft _ f₃)).app g).hom.hom
      (((whiskerRight f₁ _).app g).hom.hom
        (assocHomLinear _ _ _ g (Pi.single a (Pi.single b (u ⊗ₜ[k] v) ⊗ₜ[k] w))))
  rw [assocHomLinear_single, assocHomLinear_single, map_smul, map_smul,
    whiskerRight_single, whiskerLeft_single]
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerRight_single, whiskerLeft_single, degEquiv_naturality]

private lemma leftUnitor_naturality_aux {X Y : PointedGradedVec k G ω} (f : X ⟶ Y) :
    whiskerLeft tensorUnit f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h u v ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerLeft_single]
  by_cases hh : h = 1
  · subst hh
    simp only [leftUnitor, fgHom_hom_hom, LinearMap.comp_apply, LinearMap.proj_apply,
      Pi.single_eq_same, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
      TensorProduct.lid_tmul, map_smul, degEquiv_naturality]
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω) hh
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

private lemma rightUnitor_naturality_aux {X Y : PointedGradedVec k G ω} (f : X ⟶ Y) :
    whiskerRight f tensorUnit ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f := by
  refine hom_ext fun g ↦ FGModuleCat.hom_ext <| pi_tensor_hom_ext fun h v u ↦ ?_
  simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  rw [whiskerRight_single]
  by_cases hh : h = g
  · subst hh
    simp only [rightUnitor, fgHom_hom_hom, LinearMap.comp_apply, LinearMap.proj_apply,
      Pi.single_eq_same, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.rid_tmul, map_smul]
  · have := subsingleton_simpleObj_deg_ne (k := k) (ω := ω)
      (show h⁻¹ * g ≠ 1 from fun heq ↦ hh (by rw [← inv_mul_eq_one.mp heq]))
    have hu : u = 0 := Subsingleton.elim u 0; subst hu; simp

instance instMonoidalCategory : MonoidalCategory (PointedGradedVec k G ω) where
  tensorObj := tensorObj
  whiskerLeft V _ _ f := whiskerLeft V f
  whiskerRight f W := whiskerRight f W
  tensorHom f g := whiskerRight f _ ≫ whiskerLeft _ g
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  id_tensorHom_id X₁ X₂ := private hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
    funext fun h ↦ by simp [whiskerRight, whiskerLeft, fgHom_hom_hom]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := private hom_ext fun g ↦ FGModuleCat.hom_ext <|
    pi_tensor_hom_ext fun h v w ↦ by
      simp only [comp_app, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      rw [whiskerRight_single, whiskerLeft_single, whiskerRight_single, whiskerLeft_single,
        whiskerRight_single, whiskerLeft_single]; simp
  whiskerLeft_id V W := private hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
    funext fun h ↦ by simp [whiskerLeft, fgHom_hom_hom]
  id_whiskerRight V W := private hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
    funext fun h ↦ by simp [whiskerRight, fgHom_hom_hom]
  associator_naturality := private fun f₁ f₂ f₃ ↦ by
    simpa [Category.assoc] using associator_naturality_aux f₁ f₂ f₃
  leftUnitor_naturality := private leftUnitor_naturality_aux
  rightUnitor_naturality := private rightUnitor_naturality_aux
  pentagon := private pentagon_aux
  triangle := private triangle_aux

instance instMonoidalPreadditive : MonoidalPreadditive (PointedGradedVec k G ω) where
  whiskerLeft_zero := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun h ↦
    by change ((0 : _ →ₗ[k] _).lTensor _) (x h) = 0; simp
  zero_whiskerRight := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun h ↦
    by change ((0 : _ →ₗ[k] _).rTensor _) (x h) = 0; simp
  whiskerLeft_add f₁ f₂ := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
    funext fun h ↦ by
      change (((f₁.app _).hom.hom + (f₂.app _).hom.hom).lTensor _) (x h) =
        ((f₁.app _).hom.hom.lTensor _) (x h) + ((f₂.app _).hom.hom.lTensor _) (x h)
      simp
  add_whiskerRight f₁ f₂ := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
    funext fun h ↦ by
      change (((f₁.app _).hom.hom + (f₂.app _).hom.hom).rTensor _) (x h) =
        ((f₁.app _).hom.hom.rTensor _) (x h) + ((f₂.app _).hom.hom.rTensor _) (x h)
      simp

instance instMonoidalLinear : MonoidalLinear k (PointedGradedVec k G ω) where
  whiskerLeft_smul _ _ _ r f := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
    funext fun h ↦ by
      change ((r • (f.app _).hom.hom).lTensor _) (x h) = r • ((f.app _).hom.hom.lTensor _) (x h)
      simp
  smul_whiskerRight r _ _ f _ := hom_ext fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
    funext fun h ↦ by
      change ((r • (f.app _).hom.hom).rTensor _) (x h) = r • ((f.app _).hom.hom.rTensor _) (x h)
      simp

end Monoidal

end PointedGradedVec

end CategoryTheory.MonoidalCategory
