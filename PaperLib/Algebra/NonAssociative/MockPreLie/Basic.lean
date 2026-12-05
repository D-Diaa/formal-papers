module

public import PaperLib.Algebra.NonAssociative.MockPoisson.PowerSeries
public import PaperLib.Algebra.NonAssoc.LeftSymmetric

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Mock-Pre-Lie Rings and Algebras

Coordinate-free and bundled theory of mock-pre-Lie (pre-Jacobi–Jordan) rings and algebras over an
arbitrary commutative ring `R`, featuring the bilinear anti-associator `LinearMap.antiAssociator`,
the symmetric sub-adjacent bracket `LinearMap.subAdjacentBracket`, direct-sum multiplications
`LinearMap.directSumMul`, multiplication homomorphisms and equivalences, restriction to bilinear
subalgebras `PaperLib.LinearMap.IsBilSubalg`, bundled `MockPreLie.Ring` and `MockPreLie.Algebra`
typeclasses with `LinearMap.BilinAlg` bridges, and characteristic-free separation witnesses
proved under standard Lean axioms.

## Main declarations

- `MockPreLie.Ring`, `MockPreLie.Algebra`, `MockPreLie.Ring.antiAssoc_skew`,
  `MockPreLie.Ring.antiAssoc_add_swap`, `MockPreLie.Ring.two_nsmul_antiAssoc_self`: bundled
  mock-pre-Lie ring and algebra typeclasses and their anti-associator identities.
- `LinearMap.antiAssociator`, `LinearMap.IsMockPreLie`, `LinearMap.antiAssociator_self_two_nsmul`,
  `LinearMap.isMockPreLie_of_mockPreLieAlgebra`, `LinearMap.BilinAlg.mockPreLieRing`,
  `LinearMap.BilinAlg.mockPreLieAlgebra`: bilinear anti-associator `(x · y) · z + x · (y · z)`,
  first-two-argument skew-symmetry predicate `Aass(x, y, z) = -Aass(y, x, z)`, and bridges between
  `LinearMap.IsMockPreLie` and `MockPreLie.Algebra`.
- `LinearMap.subAdjacentBracket`: symmetric sub-adjacent product `{x, y}_c = x · y + y · x` and its
  operator decomposition `leftMul + rightMul`.
- `LinearMap.directSumMul`, `LinearMap.isMockPreLie_directSumMul_iff`, `LinearMap.IsMulHom`,
  `LinearMap.isMockPreLie_iff_of_equiv`, `LinearMap.IsMockPreLie.restrict`,
  `LinearMap.IsMulHom.subtype_restrictBil`, `LinearMap.IsMulHom.isBilSubalg_range`,
  `LinearMap.IsMulHom.rangeRestrict_restrictBil`: direct sums, homomorphisms, linear equivalences,
  and bilinear subalgebras.
- `LinearMap.quadNilpMul`, `LinearMap.cubicAntiAssocMul`, `LinearMap.fiveDimMul`,
  `LinearMap.nonMockPreLieMul`, `MockPreLie.QuadNilpAlg`, `MockPreLie.FiveDimAlg`: 2D nontrivial
  associative, 3D anti-associative with nonzero triple product, 5D non-anti-associative
  mock-pre-Lie, and 3D non-mock-pre-Lie witnesses over every nontrivial commutative ring `R`,
  together with concrete bundled `MockPreLie.Algebra` models.
-/

public section

/-! ### 1. Bundled `MockPreLie.Ring` and `MockPreLie.Algebra` Typeclasses -/

namespace MockPreLie

/-- A *mock-pre-Lie ring* (pre-Jacobi–Jordan ring) is a non-unital non-associative ring whose
anti-associator `(x * y) * z + x * (y * z)` is skew-symmetric in its first two arguments. -/
class Ring (A : Type*) extends NonUnitalNonAssocRing A where
  /-- Anti-associator skew-symmetry `(x * y) * z + x * (y * z) = -((y * x) * z + y * (x * z))`. -/
  antiAssoc_skew' (x y z : A) : (x * y) * z + x * (y * z) = -((y * x) * z + y * (x * z))

/-- A *mock-pre-Lie algebra* over a commutative ring `R` is a `MockPreLie.Ring` equipped with an
`R`-module structure making multiplication `R`-bilinear. -/
class Algebra (R A : Type*) [CommRing R] [MockPreLie.Ring A]
    extends Module R A, IsScalarTower R A A, SMulCommClass R A A

/-- Anti-associator skew-symmetry in a `MockPreLie.Ring`. -/
theorem Ring.antiAssoc_skew {A : Type*} [MockPreLie.Ring A] (x y z : A) :
    (x * y) * z + x * (y * z) = -((y * x) * z + y * (x * z)) :=
  MockPreLie.Ring.antiAssoc_skew' x y z

/-- Sum-to-zero form of anti-associator skew-symmetry in a `MockPreLie.Ring`. -/
theorem Ring.antiAssoc_add_swap {A : Type*} [MockPreLie.Ring A] (x y z : A) :
    (x * y) * z + x * (y * z) + (y * x) * z + y * (x * z) = 0 := by
  have h := Ring.antiAssoc_skew x y z
  rw [eq_neg_iff_add_eq_zero] at h
  simpa [add_assoc] using h

/-- Twice every diagonal anti-associator vanishes in a `MockPreLie.Ring`. -/
theorem Ring.two_nsmul_antiAssoc_self {A : Type*} [MockPreLie.Ring A] (x z : A) :
    2 • ((x * x) * z + x * (x * z)) = 0 := by
  rw [two_nsmul, ← add_assoc]
  exact Ring.antiAssoc_add_swap x x z

end MockPreLie

namespace LinearMap

/-! ### 2. Coordinate-Free Anti-Associator, `IsMockPreLie`, and Sub-Adjacent Bracket -/

section CoreOps
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- The anti-associator `Aass(x, y, z) = (x · y) · z + x · (y · z)` of an `R`-bilinear
multiplication `mul : U →ₗ[R] U →ₗ[R] U`. -/
def antiAssociator (mul : U →ₗ[R] U →ₗ[R] U) (x y z : U) : U :=
  mul (mul x y) z + mul x (mul y z)

/-- Definitional unfolding of `LinearMap.antiAssociator`. -/
theorem antiAssociator_def (mul : U →ₗ[R] U →ₗ[R] U) (x y z : U) :
    antiAssociator mul x y z = mul (mul x y) z + mul x (mul y z) := by rfl

@[simp, grind =] theorem antiAssociator_apply (mul : U →ₗ[R] U →ₗ[R] U) (x y z : U) :
    antiAssociator mul x y z = mul (mul x y) z + mul x (mul y z) := by rfl

/-- The anti-associator of the zero multiplication vanishes. -/
@[grind =] theorem antiAssociator_zero (x y z : U) :
    antiAssociator (0 : U →ₗ[R] U →ₗ[R] U) x y z = 0 := by simp

/-- The anti-associator vanishes when its first argument is `0`. -/
@[grind =] theorem antiAssociator_zero_left (mul : U →ₗ[R] U →ₗ[R] U) (y z : U) :
    antiAssociator mul 0 y z = 0 := by simp

/-- The anti-associator vanishes when its second argument is `0`. -/
@[grind =] theorem antiAssociator_zero_mid (mul : U →ₗ[R] U →ₗ[R] U) (x z : U) :
    antiAssociator mul x 0 z = 0 := by simp

/-- The anti-associator vanishes when its third argument is `0`. -/
@[grind =] theorem antiAssociator_zero_right (mul : U →ₗ[R] U →ₗ[R] U) (x y : U) :
    antiAssociator mul x y 0 = 0 := by simp

/-- An `R`-bilinear multiplication `mul` is a *mock-pre-Lie* multiplication if its anti-associator
is skew-symmetric in its first two arguments: `Aass(x, y, z) = -Aass(y, x, z)`. -/
def IsMockPreLie (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x y z : U, antiAssociator mul x y z = -antiAssociator mul y x z

/-- Definitional unfolding of `LinearMap.IsMockPreLie`. -/
theorem isMockPreLie_def (mul : U →ₗ[R] U →ₗ[R] U) :
    IsMockPreLie mul = (∀ x y z : U, antiAssociator mul x y z = -antiAssociator mul y x z) := by
  rfl

/-- Equational characterization of `LinearMap.IsMockPreLie`. -/
@[simp, grind =] theorem isMockPreLie_iff {mul : U →ₗ[R] U →ₗ[R] U} :
    IsMockPreLie mul ↔
      ∀ x y z : U, mul (mul x y) z + mul x (mul y z) = -(mul (mul y x) z + mul y (mul x z)) := by
  rfl

/-- Equivalent sum-to-zero characterization of `LinearMap.IsMockPreLie`. -/
theorem isMockPreLie_iff_add_eq_zero {mul : U →ₗ[R] U →ₗ[R] U} :
    IsMockPreLie mul ↔
      ∀ x y z : U, mul (mul x y) z + mul x (mul y z) + mul (mul y x) z + mul y (mul x z) = 0 := by
  rw [isMockPreLie_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ eq_neg_of_add_eq_zero_left ?_⟩
  · have hxy := h x y z
    rw [eq_neg_iff_add_eq_zero] at hxy
    simpa [add_assoc] using hxy
  · simpa [add_assoc] using h x y z

/-- Sum-to-zero form `Aass(x, y, z) + Aass(y, x, z) = 0` for a mock-pre-Lie multiplication. -/
theorem IsMockPreLie.antiAssociator_add_swap {mul : U →ₗ[R] U →ₗ[R] U} (h : IsMockPreLie mul)
    (x y z : U) : antiAssociator mul x y z + antiAssociator mul y x z = 0 := by
  rw [isMockPreLie_def] at h
  exact eq_neg_iff_add_eq_zero.mp (h x y z)

/-- Twice every diagonal anti-associator `Aass(x, x, z)` vanishes for a mock-pre-Lie product. -/
theorem antiAssociator_self_two_nsmul {mul : U →ₗ[R] U →ₗ[R] U} (h : IsMockPreLie mul)
    (x z : U) : 2 • antiAssociator mul x x z = 0 := by
  rw [two_nsmul]
  exact h.antiAssociator_add_swap x x z

/-- The identically zero bilinear multiplication is mock-pre-Lie. -/
theorem isMockPreLie_zero : IsMockPreLie (0 : U →ₗ[R] U →ₗ[R] U) := by
  simp [isMockPreLie_iff]

/-- Every `MockPreLie.Algebra R A` has a mock-pre-Lie multiplication map `LinearMap.mul R A`. -/
theorem isMockPreLie_of_mockPreLieAlgebra {A : Type*} [MockPreLie.Ring A]
    [MockPreLie.Algebra R A] : IsMockPreLie (LinearMap.mul R A) := by
  rw [isMockPreLie_iff]
  exact fun x y z ↦ MockPreLie.Ring.antiAssoc_skew x y z

/-- Equipping `BilinAlg mul` with `MockPreLie.Ring` from `IsMockPreLie mul`. -/
@[expose, instance_reducible]
def BilinAlg.mockPreLieRing {mul : U →ₗ[R] U →ₗ[R] U} (h : IsMockPreLie mul) :
    MockPreLie.Ring (BilinAlg mul) where
  antiAssoc_skew' x y z := by
    rw [isMockPreLie_iff] at h
    ext
    simp only [BilinAlg.add_val, BilinAlg.mul_val, BilinAlg.neg_val]
    exact h x.val y.val z.val

/-- Equipping `BilinAlg mul` with `MockPreLie.Algebra R` from `IsMockPreLie mul`. -/
@[expose, instance_reducible]
def BilinAlg.mockPreLieAlgebra {mul : U →ₗ[R] U →ₗ[R] U} (h : IsMockPreLie mul) :
    @MockPreLie.Algebra R (BilinAlg mul) _ (BilinAlg.mockPreLieRing h) :=
  @MockPreLie.Algebra.mk R (BilinAlg mul) _ (BilinAlg.mockPreLieRing h) _ _ _

/-- Any bilinear subalgebra of a mock-pre-Lie algebra inherits a mock-pre-Lie multiplication. -/
theorem IsMockPreLie.restrict {mul : U →ₗ[R] U →ₗ[R] U} (h : IsMockPreLie mul)
    {S : Submodule R U} (hS : PaperLib.LinearMap.IsBilSubalg mul S) :
    IsMockPreLie (PaperLib.LinearMap.restrictBil mul hS) := by
  rw [isMockPreLie_iff] at h ⊢
  intro x y z
  exact Subtype.ext (by simpa using h x.1 y.1 z.1)

/-- Sub-adjacent symmetric bracket `{x, y}_c = x · y + y · x` of an `R`-bilinear multiplication. -/
def subAdjacentBracket (mul : U →ₗ[R] U →ₗ[R] U) : U →ₗ[R] U →ₗ[R] U :=
  mul + mul.flip

/-- Definitional unfolding of `LinearMap.subAdjacentBracket`. -/
theorem subAdjacentBracket_def (mul : U →ₗ[R] U →ₗ[R] U) :
    subAdjacentBracket mul = mul + mul.flip := by rfl

@[simp, grind =] theorem subAdjacentBracket_apply (mul : U →ₗ[R] U →ₗ[R] U) (x y : U) :
    subAdjacentBracket mul x y = mul x y + mul y x := by rfl

/-- Symmetry `{x, y}_c = {y, x}_c` of the sub-adjacent bracket. -/
theorem subAdjacentBracket_symm (mul : U →ₗ[R] U →ₗ[R] U) (x y : U) :
    subAdjacentBracket mul x y = subAdjacentBracket mul y x := by
  simp [subAdjacentBracket_apply, add_comm]

/-- Operator relation `subAdjacentBracket mul x = leftMul mul x + rightMul mul x`. -/
theorem subAdjacentBracket_eq_leftMul_add_rightMul (mul : U →ₗ[R] U →ₗ[R] U) (x : U) :
    subAdjacentBracket mul x = leftMul mul x + rightMul mul x := by
  ext y
  simp [subAdjacentBracket_apply, leftMul_apply, rightMul_apply]

@[simp, grind =] theorem subAdjacentBracket_zero :
    subAdjacentBracket (0 : U →ₗ[R] U →ₗ[R] U) = 0 := by
  ext x y; simp

end CoreOps

/-! ### 3. Direct Sums, Homomorphisms, Equivalences, and Subalgebras -/

section DirectSumAndMaps
variable {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Direct-sum bilinear multiplication `(x₁, y₁) ·_⊕ (x₂, y₂) = (mul₁ x₁ x₂, mul₂ y₁ y₂)` on
`U × V`. -/
def directSumMul (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V) :
    (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V) :=
  LinearMap.mk₂ R
    (fun a b ↦ (mul₁ a.1 b.1, mul₂ a.2 b.2))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp))

/-- Definitional unfolding of `LinearMap.directSumMul`. -/
theorem directSumMul_def (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V)
    (a b : U × V) :
    directSumMul mul₁ mul₂ a b = (mul₁ a.1 b.1, mul₂ a.2 b.2) := by rfl

@[simp, grind =] theorem directSumMul_apply (mul₁ : U →ₗ[R] U →ₗ[R] U)
    (mul₂ : V →ₗ[R] V →ₗ[R] V) (x₁ x₂ : U) (y₁ y₂ : V) :
    directSumMul mul₁ mul₂ (x₁, y₁) (x₂, y₂) = (mul₁ x₁ x₂, mul₂ y₁ y₂) := by rfl

/-- The direct sum `(U × V, directSumMul mul₁ mul₂)` is a mock-pre-Lie algebra if and only if
both `mul₁` and `mul₂` are mock-pre-Lie. -/
theorem isMockPreLie_directSumMul_iff (mul₁ : U →ₗ[R] U →ₗ[R] U)
    (mul₂ : V →ₗ[R] V →ₗ[R] V) :
    IsMockPreLie (directSumMul mul₁ mul₂) ↔ IsMockPreLie mul₁ ∧ IsMockPreLie mul₂ := by
  rw [isMockPreLie_iff, isMockPreLie_iff, isMockPreLie_iff]
  refine ⟨fun h ↦ ⟨fun x₁ x₂ x₃ ↦ ?_, fun y₁ y₂ y₃ ↦ ?_⟩, fun ⟨h₁, h₂⟩ a b c ↦ ?_⟩
  · simpa using congrArg Prod.fst (h (x₁, 0) (x₂, 0) (x₃, 0))
  · simpa using congrArg Prod.snd (h (0, y₁) (0, y₂) (0, y₃))
  · simp only [directSumMul_def]
    exact Prod.ext (h₁ a.1 b.1 c.1) (h₂ a.2 b.2 c.2)

/-- Direct sum of two mock-pre-Lie algebras is a mock-pre-Lie algebra. -/
theorem IsMockPreLie.directSumMul {mul₁ : U →ₗ[R] U →ₗ[R] U} {mul₂ : V →ₗ[R] V →ₗ[R] V}
    (h₁ : IsMockPreLie mul₁) (h₂ : IsMockPreLie mul₂) :
    IsMockPreLie (directSumMul mul₁ mul₂) :=
  (isMockPreLie_directSumMul_iff mul₁ mul₂).mpr ⟨h₁, h₂⟩

/-- Sub-adjacent bracket of a direct-sum multiplication splits componentwise. -/
theorem subAdjacentBracket_directSumMul (mul₁ : U →ₗ[R] U →ₗ[R] U)
    (mul₂ : V →ₗ[R] V →ₗ[R] V) (a b : U × V) :
    subAdjacentBracket (directSumMul mul₁ mul₂) a b =
      (subAdjacentBracket mul₁ a.1 b.1, subAdjacentBracket mul₂ a.2 b.2) := by rfl

/-- Homomorphism predicate for bilinear multiplications: `f (mul₁ x y) = mul₂ (f x) (f y)`. -/
def IsMulHom (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V)
    (f : U →ₗ[R] V) : Prop :=
  ∀ x y : U, f (mul₁ x y) = mul₂ (f x) (f y)

/-- Definitional unfolding of `LinearMap.IsMulHom`. -/
theorem isMulHom_def (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V)
    (f : U →ₗ[R] V) :
    IsMulHom mul₁ mul₂ f = (∀ x y : U, f (mul₁ x y) = mul₂ (f x) (f y)) := by rfl

@[simp, grind =] theorem isMulHom_iff {mul₁ : U →ₗ[R] U →ₗ[R] U}
    {mul₂ : V →ₗ[R] V →ₗ[R] V} {f : U →ₗ[R] V} :
    IsMulHom mul₁ mul₂ f ↔ ∀ x y : U, f (mul₁ x y) = mul₂ (f x) (f y) := by rfl

/-- The identity linear map is a multiplication homomorphism. -/
theorem isMulHom_id (mul : U →ₗ[R] U →ₗ[R] U) : IsMulHom mul mul LinearMap.id := by
  rw [isMulHom_iff]
  exact fun _ _ ↦ rfl

/-- Composition of multiplication homomorphisms is a multiplication homomorphism. -/
theorem IsMulHom.comp {mul₁ : U →ₗ[R] U →ₗ[R] U} {mul₂ : V →ₗ[R] V →ₗ[R] V}
    {mul₃ : W →ₗ[R] W →ₗ[R] W} {g : V →ₗ[R] W} {f : U →ₗ[R] V}
    (hg : IsMulHom mul₂ mul₃ g) (hf : IsMulHom mul₁ mul₂ f) :
    IsMulHom mul₁ mul₃ (g ∘ₗ f) := by
  rw [isMulHom_iff] at hg hf ⊢
  intro x y
  simp [hg, hf]

/-- Every multiplication homomorphism preserves the anti-associator. -/
theorem IsMulHom.map_antiAssociator {mul₁ : U →ₗ[R] U →ₗ[R] U}
    {mul₂ : V →ₗ[R] V →ₗ[R] V} {f : U →ₗ[R] V}
    (hf : IsMulHom mul₁ mul₂ f) (x y z : U) :
    f (antiAssociator mul₁ x y z) = antiAssociator mul₂ (f x) (f y) (f z) := by
  rw [isMulHom_iff] at hf
  simp only [antiAssociator_apply, map_add, hf]

/-- Every multiplication homomorphism preserves the sub-adjacent bracket. -/
theorem IsMulHom.map_subAdjacentBracket {mul₁ : U →ₗ[R] U →ₗ[R] U}
    {mul₂ : V →ₗ[R] V →ₗ[R] V} {f : U →ₗ[R] V}
    (hf : IsMulHom mul₁ mul₂ f) (x y : U) :
    f (subAdjacentBracket mul₁ x y) = subAdjacentBracket mul₂ (f x) (f y) := by
  rw [isMulHom_iff] at hf
  simp only [subAdjacentBracket_apply, map_add, hf]

/-- Any surjective multiplication homomorphism transfers `IsMockPreLie` from domain to codomain.
-/
theorem IsMulHom.isMockPreLie_of_surjective {mul₁ : U →ₗ[R] U →ₗ[R] U}
    {mul₂ : V →ₗ[R] V →ₗ[R] V} {f : U →ₗ[R] V}
    (hf : IsMulHom mul₁ mul₂ f) (hsurj : Function.Surjective f) (h₁ : IsMockPreLie mul₁) :
    IsMockPreLie mul₂ := by
  rw [isMockPreLie_def] at h₁ ⊢
  intro y₁ y₂ y₃
  obtain ⟨x₁, rfl⟩ := hsurj y₁
  obtain ⟨x₂, rfl⟩ := hsurj y₂
  obtain ⟨x₃, rfl⟩ := hsurj y₃
  rw [← hf.map_antiAssociator, h₁ x₁ x₂ x₃, map_neg, hf.map_antiAssociator]

/-- `IsMockPreLie` is invariant under linear equivalences respecting multiplication. -/
theorem isMockPreLie_iff_of_equiv {mul₁ : U →ₗ[R] U →ₗ[R] U} {mul₂ : V →ₗ[R] V →ₗ[R] V}
    (e : U ≃ₗ[R] V) (he : IsMulHom mul₁ mul₂ e.toLinearMap) :
    IsMockPreLie mul₁ ↔ IsMockPreLie mul₂ := by
  refine ⟨he.isMockPreLie_of_surjective e.surjective, fun h₂ ↦ ?_⟩
  have he_symm : IsMulHom mul₂ mul₁ e.symm.toLinearMap := by
    rw [isMulHom_iff] at he ⊢
    intro y₁ y₂
    exact e.injective <| by
      simpa [LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe] using
        (he (e.symm y₁) (e.symm y₂)).symm
  exact he_symm.isMockPreLie_of_surjective e.symm.surjective h₂

/-- Subtype inclusion `S.subtype` is a multiplication homomorphism from
`PaperLib.LinearMap.restrictBil mul hS` into `mul`. -/
theorem IsMulHom.subtype_restrictBil {mul : U →ₗ[R] U →ₗ[R] U} {S : Submodule R U}
    (hS : PaperLib.LinearMap.IsBilSubalg mul S) :
    IsMulHom (PaperLib.LinearMap.restrictBil mul hS) mul S.subtype := by
  rw [isMulHom_iff]
  intro x y
  exact PaperLib.LinearMap.restrictBil_apply mul hS x y

/-- The range of any multiplication homomorphism `f : U →ₗ[R] V` is a bilinear subalgebra for
`mul₂`. -/
theorem IsMulHom.isBilSubalg_range {mul₁ : U →ₗ[R] U →ₗ[R] U} {mul₂ : V →ₗ[R] V →ₗ[R] V}
    {f : U →ₗ[R] V} (hf : IsMulHom mul₁ mul₂ f) :
    PaperLib.LinearMap.IsBilSubalg mul₂ (LinearMap.range f) := by
  rw [PaperLib.LinearMap.isBilSubalg_iff]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨mul₁ x y, isMulHom_iff.mp hf x y⟩

/-- Canonical multiplication homomorphism from `U` onto `LinearMap.range f`. -/
theorem IsMulHom.rangeRestrict_restrictBil {mul₁ : U →ₗ[R] U →ₗ[R] U}
    {mul₂ : V →ₗ[R] V →ₗ[R] V} {f : U →ₗ[R] V} (hf : IsMulHom mul₁ mul₂ f) :
    IsMulHom mul₁ (PaperLib.LinearMap.restrictBil mul₂ hf.isBilSubalg_range)
      f.rangeRestrict := by
  rw [isMulHom_iff] at hf ⊢
  intro x y
  apply Subtype.ext
  rw [PaperLib.LinearMap.restrictBil_apply]
  exact hf x y

end DirectSumAndMaps

/-! ### 4. Characteristic-Free Separation Witnesses -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- Two-dimensional quadratic-nilpotent bilinear product `(x₀, x₁) · (y₀, y₁) = (0, x₀ * y₀)` on
`Fin 2 → R`, forming a commutative associative mock-pre-Lie algebra with nonzero multiplication
over every nontrivial commutative ring `R`. -/
def quadNilpMul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x :=
    { toFun := fun y i ↦ if i = 1 then x 0 * y 0 else 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_add' _ _ := by ext y i; fin_cases i <;> simp [add_mul]
  map_smul' _ _ := by ext y i; fin_cases i <;> simp [mul_assoc]

/-- Definitional unfolding of `LinearMap.quadNilpMul`. -/
theorem quadNilpMul_def (x y : Fin 2 → R) :
    quadNilpMul R x y = fun i ↦ if i = 1 then x 0 * y 0 else 0 := by rfl

@[simp, grind =] theorem quadNilpMul_apply (x y : Fin 2 → R) (i : Fin 2) :
    quadNilpMul R x y i = if i = 1 then x 0 * y 0 else 0 := by rfl

/-- `quadNilpMul R` is a mock-pre-Lie algebra over every commutative ring `R`. -/
theorem isMockPreLie_quadNilpMul : IsMockPreLie (quadNilpMul R) := by
  rw [isMockPreLie_iff]
  intro x y z
  ext i; fin_cases i <;> simp

/-- `quadNilpMul R` has nonzero multiplication over every nontrivial commutative ring `R`. -/
theorem exists_ne_zero_quadNilpMul [Nontrivial R] :
    ∃ x y : Fin 2 → R, quadNilpMul R x y ≠ 0 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  simp at h1

/-- Three-dimensional bilinear product on `Fin 3 → R` with `e₀ · e₀ = e₁`, `e₀ · e₁ = e₂`,
`e₁ · e₀ = -e₂`, forming an anti-associative mock-pre-Lie algebra over every commutative ring `R`
whose triple products do not vanish identically when `R` is nontrivial. -/
def cubicAntiAssocMul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 0 => 0
        | 1 => x 0 * y 0
        | 2 => x 0 * y 1 - x 1 * y 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `LinearMap.cubicAntiAssocMul`. -/
theorem cubicAntiAssocMul_def (x y : Fin 3 → R) :
    cubicAntiAssocMul R x y = fun i ↦ match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => x 0 * y 1 - x 1 * y 0 := by rfl

@[simp, grind =] theorem cubicAntiAssocMul_apply (x y : Fin 3 → R) (i : Fin 3) :
    cubicAntiAssocMul R x y i = match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => x 0 * y 1 - x 1 * y 0 := by rfl

/-- The anti-associator of `cubicAntiAssocMul R` vanishes identically over every commutative ring
`R`. -/
theorem antiAssociator_cubicAntiAssocMul (x y z : Fin 3 → R) :
    antiAssociator (cubicAntiAssocMul R) x y z = 0 := by
  ext i; fin_cases i <;> simp; ring

/-- `cubicAntiAssocMul R` is mock-pre-Lie over every commutative ring `R`. -/
theorem isMockPreLie_cubicAntiAssocMul : IsMockPreLie (cubicAntiAssocMul R) := by
  rw [isMockPreLie_def]
  intro x y z
  rw [antiAssociator_cubicAntiAssocMul, antiAssociator_cubicAntiAssocMul, neg_zero]

/-- Over every nontrivial commutative ring `R`, `cubicAntiAssocMul R` has a nonzero triple product
`(x · y) · z`. -/
theorem exists_triple_ne_zero_cubicAntiAssocMul [Nontrivial R] :
    ∃ x y z : Fin 3 → R, cubicAntiAssocMul R (cubicAntiAssocMul R x y) z ≠ 0 := by
  let e₀ : Fin 3 → R := fun i ↦ if i = 0 then 1 else 0
  refine ⟨e₀, e₀, e₀, fun h ↦ ?_⟩
  have h2 := congrFun h 2
  simp [e₀] at h2

/-- Five-dimensional bilinear product on `Fin 5 → R` with `e₀ · e₁ = e₂`, `e₁ · e₀ = -e₂`, and
`e₂ · e₃ = e₄`, forming a mock-pre-Lie algebra whose anti-associator does not vanish identically
(`Aass(e₀, e₁, e₃) = e₄`). -/
def fiveDimMul : (Fin 5 → R) →ₗ[R] (Fin 5 → R) →ₗ[R] (Fin 5 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 0 => 0
        | 1 => 0
        | 2 => x 0 * y 1 - x 1 * y 0
        | 3 => 0
        | 4 => x 2 * y 3
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `LinearMap.fiveDimMul`. -/
theorem fiveDimMul_def (x y : Fin 5 → R) :
    fiveDimMul R x y = fun i ↦ match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0 | 3 => 0 | 4 => x 2 * y 3 := by rfl

@[simp, grind =] theorem fiveDimMul_apply (x y : Fin 5 → R) (i : Fin 5) :
    fiveDimMul R x y i = match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0 | 3 => 0 | 4 => x 2 * y 3 := by rfl

/-- `fiveDimMul R` satisfies `IsMockPreLie` over every commutative ring `R`. -/
theorem isMockPreLie_fiveDimMul : IsMockPreLie (fiveDimMul R) := by
  rw [isMockPreLie_iff]
  intro x y z
  ext i; fin_cases i <;> simp; ring

/-- Over any nontrivial commutative ring `R`, `fiveDimMul R` has a nonzero anti-associator. -/
theorem exists_antiAssociator_ne_zero_fiveDimMul [Nontrivial R] :
    ∃ x y z : Fin 5 → R, antiAssociator (fiveDimMul R) x y z ≠ 0 := by
  refine ⟨fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 1 then 1 else 0,
    fun i ↦ if i = 3 then 1 else 0, fun h ↦ ?_⟩
  have h4 := congrFun h 4
  simp at h4

/-- Three-dimensional bilinear product `(x, y) ↦ (0, x₀ y₀, x₁ y₁)` on `Fin 3 → R`, failing the
mock-pre-Lie identity over every nontrivial commutative ring `R` (regardless of characteristic). -/
def nonMockPreLieMul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 0 => 0
        | 1 => x 0 * y 0
        | 2 => x 1 * y 1
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_add' _ _ := by ext y i; fin_cases i <;> simp [add_mul]
  map_smul' _ _ := by ext y i; fin_cases i <;> simp [mul_assoc]

/-- Definitional unfolding of `LinearMap.nonMockPreLieMul`. -/
theorem nonMockPreLieMul_def (x y : Fin 3 → R) :
    nonMockPreLieMul R x y = fun i ↦ match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => x 1 * y 1 := by rfl

@[simp, grind =] theorem nonMockPreLieMul_apply (x y : Fin 3 → R) (i : Fin 3) :
    nonMockPreLieMul R x y i = match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => x 1 * y 1 := by rfl

/-- Over every nontrivial commutative ring `R`, `nonMockPreLieMul R` is not mock-pre-Lie. -/
theorem not_isMockPreLie_nonMockPreLieMul [Nontrivial R] :
    ¬ IsMockPreLie (nonMockPreLieMul R) := by
  intro h
  let e₀ : Fin 3 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → R := fun i ↦ if i = 1 then 1 else 0
  have h2 := congrFun ((isMockPreLie_iff_add_eq_zero.mp h) e₀ e₁ e₀) 2
  simp [e₀, e₁] at h2

end Witnesses
end LinearMap

/-! ### 5. Concrete Bundled `MockPreLie.Algebra` Models -/

namespace MockPreLie

/-- Two-dimensional bundled mock-pre-Lie algebra on `Fin 2 → R` realizing
`LinearMap.quadNilpMul R` with `e₀ * e₀ = e₁`. -/
@[expose] def QuadNilpAlg (R : Type*) : Type _ :=
  Fin 2 → R

namespace QuadNilpAlg

section Basic
variable {R : Type*} [CommRing R]

/-- Canonical equivalence between `Fin 2 → R` and `QuadNilpAlg R`. -/
@[expose] def ofVec (R : Type*) : (Fin 2 → R) ≃ QuadNilpAlg R :=
  Equiv.refl (Fin 2 → R)

instance instAddCommGroup : AddCommGroup (QuadNilpAlg R) :=
  inferInstanceAs (AddCommGroup (Fin 2 → R))

instance instModule : Module R (QuadNilpAlg R) :=
  inferInstanceAs (Module R (Fin 2 → R))

instance instMul : Mul (QuadNilpAlg R) where
  mul x y := ofVec R (LinearMap.quadNilpMul R ((ofVec R).symm x) ((ofVec R).symm y))

@[simp, grind =] theorem symm_zero : (ofVec R).symm 0 = 0 := by rfl

@[simp, grind =] theorem symm_neg (x : QuadNilpAlg R) :
    (ofVec R).symm (-x) = -(ofVec R).symm x := by rfl

@[simp, grind =] theorem symm_add (x y : QuadNilpAlg R) :
    (ofVec R).symm (x + y) = (ofVec R).symm x + (ofVec R).symm y := by rfl

@[simp, grind =] theorem symm_smul (r : R) (x : QuadNilpAlg R) :
    (ofVec R).symm (r • x) = r • (ofVec R).symm x := by rfl

@[simp, grind =] theorem symm_mul (x y : QuadNilpAlg R) :
    (ofVec R).symm (x * y) =
      LinearMap.quadNilpMul R ((ofVec R).symm x) ((ofVec R).symm y) := by rfl

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (QuadNilpAlg R) where
  left_distrib x y z := (ofVec R).symm.injective <| by simp [map_add]
  right_distrib x y z := (ofVec R).symm.injective <| by simp [map_add]
  zero_mul x := (ofVec R).symm.injective <| by simp
  mul_zero x := (ofVec R).symm.injective <| by simp

instance instIsScalarTower : IsScalarTower R (QuadNilpAlg R) (QuadNilpAlg R) where
  smul_assoc r x y := (ofVec R).symm.injective <| by simp [map_smul]

instance instSMulCommClass : SMulCommClass R (QuadNilpAlg R) (QuadNilpAlg R) where
  smul_comm r x y := (ofVec R).symm.injective <| by simp [map_smul]

instance instMockPreLieRing : MockPreLie.Ring (QuadNilpAlg R) where
  antiAssoc_skew' x y z := (ofVec R).symm.injective <| by
    simp only [symm_neg, symm_add, symm_mul]
    ext i; fin_cases i <;> simp

instance instMockPreLieAlgebra : MockPreLie.Algebra R (QuadNilpAlg R) :=
  ⟨⟩

/-- Over any nontrivial commutative ring `R`, `QuadNilpAlg R` has a nonzero product. -/
theorem mul_ne_zero_witness [Nontrivial R] :
    (ofVec R (fun _ ↦ 1)) * (ofVec R (fun _ ↦ 1)) ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg (ofVec R).symm h) 1
  simp at h1

end Basic
end QuadNilpAlg

/-- Five-dimensional bundled mock-pre-Lie algebra on `Fin 5 → R` realizing
`LinearMap.fiveDimMul R`, having nonzero anti-associator `Aass(e₀, e₁, e₃) = e₄`. -/
@[expose] def FiveDimAlg (R : Type*) : Type _ :=
  Fin 5 → R

namespace FiveDimAlg

section Basic
variable {R : Type*} [CommRing R]

/-- Canonical equivalence between `Fin 5 → R` and `FiveDimAlg R`. -/
@[expose] def ofVec (R : Type*) : (Fin 5 → R) ≃ FiveDimAlg R :=
  Equiv.refl (Fin 5 → R)

instance instAddCommGroup : AddCommGroup (FiveDimAlg R) :=
  inferInstanceAs (AddCommGroup (Fin 5 → R))

instance instModule : Module R (FiveDimAlg R) :=
  inferInstanceAs (Module R (Fin 5 → R))

instance instMul : Mul (FiveDimAlg R) where
  mul x y := ofVec R (LinearMap.fiveDimMul R ((ofVec R).symm x) ((ofVec R).symm y))

@[simp, grind =] theorem symm_zero : (ofVec R).symm 0 = 0 := by rfl

@[simp, grind =] theorem symm_neg (x : FiveDimAlg R) :
    (ofVec R).symm (-x) = -(ofVec R).symm x := by rfl

@[simp, grind =] theorem symm_add (x y : FiveDimAlg R) :
    (ofVec R).symm (x + y) = (ofVec R).symm x + (ofVec R).symm y := by rfl

@[simp, grind =] theorem symm_smul (r : R) (x : FiveDimAlg R) :
    (ofVec R).symm (r • x) = r • (ofVec R).symm x := by rfl

@[simp, grind =] theorem symm_mul (x y : FiveDimAlg R) :
    (ofVec R).symm (x * y) =
      LinearMap.fiveDimMul R ((ofVec R).symm x) ((ofVec R).symm y) := by rfl

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (FiveDimAlg R) where
  left_distrib x y z := (ofVec R).symm.injective <| by simp [map_add]
  right_distrib x y z := (ofVec R).symm.injective <| by simp [map_add]
  zero_mul x := (ofVec R).symm.injective <| by simp
  mul_zero x := (ofVec R).symm.injective <| by simp

instance instIsScalarTower : IsScalarTower R (FiveDimAlg R) (FiveDimAlg R) where
  smul_assoc r x y := (ofVec R).symm.injective <| by simp [map_smul]

instance instSMulCommClass : SMulCommClass R (FiveDimAlg R) (FiveDimAlg R) where
  smul_comm r x y := (ofVec R).symm.injective <| by simp [map_smul]

instance instMockPreLieRing : MockPreLie.Ring (FiveDimAlg R) where
  antiAssoc_skew' x y z := (ofVec R).symm.injective <| by
    have h := LinearMap.isMockPreLie_fiveDimMul R ((ofVec R).symm x)
      ((ofVec R).symm y) ((ofVec R).symm z)
    simpa only [symm_neg, symm_add, symm_mul, LinearMap.antiAssociator_apply] using h

instance instMockPreLieAlgebra : MockPreLie.Algebra R (FiveDimAlg R) :=
  ⟨⟩

/-- Over any nontrivial commutative ring `R`, `FiveDimAlg R` has a nonzero anti-associator. -/
theorem antiAssoc_ne_zero_witness [Nontrivial R] :
    ∃ x y z : FiveDimAlg R, (x * y) * z + x * (y * z) ≠ 0 := by
  refine ⟨ofVec R (fun i ↦ if i = 0 then 1 else 0),
    ofVec R (fun i ↦ if i = 1 then 1 else 0),
    ofVec R (fun i ↦ if i = 3 then 1 else 0), fun h ↦ ?_⟩
  have h4 := congrFun (congrArg (ofVec R).symm h) 4
  simp at h4

end Basic
end FiveDimAlg

end MockPreLie
