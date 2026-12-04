module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.Alternative
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Anti-Flexible Rings and Algebras

This module develops the foundational theory of anti-flexible (center-symmetric) rings and
algebras over an arbitrary commutative ring `R`, introduced by Rodabaugh (1965): non-unital
non-associative rings whose associator `associator x y z = (x * y) * z - x * (y * z)` is symmetric
in its outer arguments (`associator x y z = associator z y x`).

## Main declarations

- `PaperLib.AntiFlexibleRing`, `PaperLib.AntiFlexibleAlgebra`: typeclasses for anti-flexible rings
  and `R`-algebras, with `PaperLib.AntiFlexibleRing.assoc_outer_symm`,
  `PaperLib.AntiFlexibleRing.mul_assoc_sub_eq`, and `PaperLib.AntiFlexibleRing.mul_assoc_add_swap`.
- `PaperLib.AntiFlexibleRing.instMulOpposite`, `PaperLib.AntiFlexibleRing.instLieAdmissibleRing`,
  `PaperLib.AntiFlexibleRing.instProd`, `PaperLib.AntiFlexibleRing.instNonUnitalSubring`,
  `PaperLib.AntiFlexibleRing.instNonUnitalSubalgebra`,
  `PaperLib.AntiFlexibleAlgebra.instMulOpposite`,
  `PaperLib.AntiFlexibleAlgebra.instLieAdmissibleAlgebra`,
  `PaperLib.AntiFlexibleAlgebra.instProd`, `PaperLib.AntiFlexibleAlgebra.instNonUnitalSubalgebra`,
  `PaperLib.NonUnitalRing.instAntiFlexibleRing`, `PaperLib.NonUnitalRing.instAntiFlexibleAlgebra`:
  closure under opposite rings, direct products, non-unital subrings/subalgebras,
  Lie-admissibility, and reducible bridges from associative non-unital rings and algebras.
- `PaperLib.AntiFlexibleRing.mul_assoc_of_isFlexible_of_isSMulRegular_two`,
  `PaperLib.AntiFlexibleRing.mul_assoc_of_comm_of_isSMulRegular_two`: associativity of flexible
  (and in particular commutative) `2`-torsion-free anti-flexible rings.
- `PaperLib.LinearMap.IsAntiFlexible`, `PaperLib.LinearMap.mulCrossAssociator`,
  `PaperLib.LinearMap.IsCompatibleAntiFlexible`, `PaperLib.LinearMap.BilinAlg.antiFlexibleRing`,
  `PaperLib.LinearMap.BilinAlg.antiFlexibleAlgebra`,
  `PaperLib.AntiFlexibleAlgebra.isAntiFlexible_mul`: coordinate-free predicate on bilinear maps
  `U →ₗ[R] U →ₗ[R] U`, compatible pencils, and equivalence with `PaperLib.AntiFlexibleAlgebra`.
- `PaperLib.LinearMap.antiFlexibleFormMul`, `PaperLib.LinearMap.mulAssociator_antiFlexibleFormMul`,
  `PaperLib.LinearMap.isAntiFlexible_antiFlexibleFormMul`,
  `PaperLib.LinearMap.isAntiFlexible_antiFlexibleFormMul_of_isSymm`,
  `PaperLib.LinearMap.nonAssocAntiFlexibleProdMul`: anti-flexible algebras attached to a bilinear
  form `B`, vector `c`, and functional `L` with `L c = 0`, together with a two-dimensional witness
  on `R × R` separating anti-flexibility from associativity, commutativity, left-symmetry, and
  flexibility over every nontrivial commutative ring.
-/

public section

namespace PaperLib

/-! ### 1. Anti-Flexible Rings and Algebras -/

/-- An *anti-flexible ring* (also called a *center-symmetric ring*) is a non-unital
non-associative ring whose associator `associator x y z = (x * y) * z - x * (y * z)` is symmetric
in its outer arguments: `associator x y z = associator z y x`. -/
@[ext]
class AntiFlexibleRing (A : Type*) extends NonUnitalNonAssocRing A where
  /-- Outer symmetry of the associator: `associator x y z = associator z y x`. -/
  assoc_outer_symm' (x y z : A) : associator x y z = associator z y x

/-- An *anti-flexible algebra* over a commutative ring `R` is a `PaperLib.AntiFlexibleRing`
equipped with an `R`-module structure whose scalar multiplication associates and commutes with
multiplication. -/
@[ext]
class AntiFlexibleAlgebra (R A : Type*) [CommRing R] [AntiFlexibleRing A] : Type _ extends
  Module R A, IsScalarTower R A A, SMulCommClass R A A

namespace AntiFlexibleRing

section Basic
variable {A : Type*} [AntiFlexibleRing A]

/-- Outer symmetry `associator x y z = associator z y x` in an anti-flexible ring. -/
theorem assoc_outer_symm (x y z : A) : associator x y z = associator z y x :=
  AntiFlexibleRing.assoc_outer_symm' x y z

/-- Expanded subtraction form `(x * y) * z - x * (y * z) = (z * y) * x - z * (y * x)` of the
anti-flexible identity. -/
theorem mul_assoc_sub_eq (x y z : A) :
    (x * y) * z - x * (y * z) = (z * y) * x - z * (y * x) :=
  assoc_outer_symm x y z

/-- Rearranged additive form `(x * y) * z + z * (y * x) = (z * y) * x + x * (y * z)` of the
anti-flexible identity, avoiding subtraction. -/
theorem mul_assoc_add_swap (x y z : A) :
    (x * y) * z + z * (y * x) = (z * y) * x + x * (y * z) := by
  have h : (x * y) * z - x * (y * z) - ((z * y) * x - z * (y * x)) = 0 :=
    sub_eq_zero.mpr (mul_assoc_sub_eq x y z)
  exact sub_eq_zero.mp (by rw [← h]; abel)

/-- The opposite ring `Aᵐᵒᵖ` of an anti-flexible ring is anti-flexible. -/
instance instMulOpposite : AntiFlexibleRing Aᵐᵒᵖ where
  assoc_outer_symm' x y z := by simp [assoc_outer_symm]

/-- Every anti-flexible ring is Lie-admissible, equipping `A` automatically with a `LieRing`
structure under the commutator bracket `⁅x, y⁆ = x * y - y * x`. -/
instance instLieAdmissibleRing : LieAdmissibleRing A where
  assoc_def x y z := by
    rw [assoc_outer_symm x y z, assoc_outer_symm z x y, assoc_outer_symm y z x]
    abel

/-- Every non-unital subring of an anti-flexible ring is anti-flexible. -/
instance instNonUnitalSubring (S : NonUnitalSubring A) : AntiFlexibleRing S where
  assoc_outer_symm' x y z := Subtype.ext (mul_assoc_sub_eq x.1 y.1 z.1)

/-- Every flexible anti-flexible ring in which multiplication by `(2 : ℕ)` is injective is
associative. -/
theorem mul_assoc_of_isFlexible_of_isSMulRegular_two [IsFlexible A]
    (h2 : IsSMulRegular A (2 : ℕ)) (x y z : A) : (x * y) * z = x * (y * z) := by
  have hflex := associator_add_swap_outer x y z
  rw [← assoc_outer_symm x y z, ← two_nsmul] at hflex
  have hzero : (2 : ℕ) • associator x y z = (2 : ℕ) • (0 : A) := by rw [hflex, smul_zero]
  exact sub_eq_zero.mp (h2 hzero)

/-- Every commutative anti-flexible ring in which multiplication by `(2 : ℕ)` is injective is
associative. -/
theorem mul_assoc_of_comm_of_isSMulRegular_two (hcomm : ∀ x y : A, x * y = y * x)
    (h2 : IsSMulRegular A (2 : ℕ)) (x y z : A) : (x * y) * z = x * (y * z) := by
  have h := mul_assoc_add_swap x y z
  rw [hcomm y x, hcomm z (x * y), hcomm z y, hcomm (y * z) x, ← two_nsmul, ← two_nsmul] at h
  exact h2 h

end Basic

/-- The direct product `A × B` of two anti-flexible rings is anti-flexible. -/
instance instProd {A B : Type*} [AntiFlexibleRing A] [AntiFlexibleRing B] :
    AntiFlexibleRing (A × B) where
  assoc_outer_symm' x y z := by
    ext
    · exact mul_assoc_sub_eq x.1 y.1 z.1
    · exact mul_assoc_sub_eq x.2 y.2 z.2

/-- Every non-unital `R`-subalgebra of an anti-flexible ring is an anti-flexible ring. -/
instance instNonUnitalSubalgebra {R A : Type*} [CommRing R] [AntiFlexibleRing A] [Module R A]
    (S : NonUnitalSubalgebra R A) : AntiFlexibleRing S where
  assoc_outer_symm' x y z := Subtype.ext (mul_assoc_sub_eq x.1 y.1 z.1)

end AntiFlexibleRing

namespace AntiFlexibleAlgebra

section Single
variable {R A : Type*} [CommRing R] [AntiFlexibleRing A] [AntiFlexibleAlgebra R A]

/-- The opposite algebra `Aᵐᵒᵖ` of an anti-flexible `R`-algebra is an anti-flexible `R`-algebra. -/
instance instMulOpposite : AntiFlexibleAlgebra R Aᵐᵒᵖ where

/-- Every anti-flexible `R`-algebra is a `LieAdmissibleAlgebra R A` (and hence a `LieAlgebra R A`
under the commutator bracket). -/
instance instLieAdmissibleAlgebra : LieAdmissibleAlgebra R A where

/-- Every `NonUnitalSubalgebra R A` of an anti-flexible `R`-algebra is an anti-flexible
`R`-algebra. -/
instance instNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) : AntiFlexibleAlgebra R S where

end Single

/-- The direct product `A × B` of two anti-flexible `R`-algebras is an anti-flexible
`R`-algebra. -/
instance instProd {R A B : Type*} [CommRing R] [AntiFlexibleRing A] [AntiFlexibleAlgebra R A]
    [AntiFlexibleRing B] [AntiFlexibleAlgebra R B] : AntiFlexibleAlgebra R (A × B) where
  smul_assoc r x y := Prod.ext (smul_mul_assoc r x.1 y.1) (smul_mul_assoc r x.2 y.2)
  smul_comm r x y := Prod.ext (mul_smul_comm r x.1 y.1).symm (mul_smul_comm r x.2 y.2).symm

end AntiFlexibleAlgebra

namespace NonUnitalRing

/-- Every associative non-unital ring is anti-flexible, since its associator vanishes identically.
Declared as a reducible `abbrev` rather than a global instance (following
`Ring.instLieAdmissibleRing`) to avoid a `LieRing` instance diamond with
`LieRing.ofAssociativeRing`. -/
abbrev instAntiFlexibleRing {A : Type*} [NonUnitalRing A] : AntiFlexibleRing A where
  assoc_outer_symm' x y z := by
    have h0 : ∀ a b c : A, associator a b c = 0 :=
      fun a b c ↦ congr_fun₃ associator_eq_zero a b c
    rw [h0, h0]

section Algebra
attribute [local instance] instAntiFlexibleRing

/-- Every associative non-unital `R`-algebra is a `PaperLib.AntiFlexibleAlgebra R A`.
Declared as a reducible `abbrev` (see `PaperLib.NonUnitalRing.instAntiFlexibleRing`). -/
abbrev instAntiFlexibleAlgebra {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : AntiFlexibleAlgebra R A where

end Algebra

end NonUnitalRing

/-! ### 2. Coordinate-Free Anti-Flexible Bilinear Maps and `BilinAlg` Bridge -/

namespace LinearMap

open _root_.LinearMap (BilinAlg flip_apply mulAssociator mulAssociator_apply
  isLieAdmissible_iff_cyclicSum_algCurvature_eq_zero cyclicSum_apply
  algCurvature_eq_sub_mulAssociator IsAssociative IsLieAdmissible)

section IsAntiFlexible
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- An `R`-bilinear multiplication `mul : U →ₗ[R] U →ₗ[R] U` is *anti-flexible* if its associator
is symmetric in its outer arguments: `mulAssociator mul x y z = mulAssociator mul z y x`. -/
@[expose]
def IsAntiFlexible (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x y z : U, mulAssociator mul x y z = mulAssociator mul z y x

/-- Definitional unfolding of `PaperLib.LinearMap.IsAntiFlexible` in terms of `mulAssociator`. -/
theorem isAntiFlexible_def (mul : U →ₗ[R] U →ₗ[R] U) :
    IsAntiFlexible mul ↔ ∀ x y z : U, mulAssociator mul x y z = mulAssociator mul z y x :=
  Iff.rfl

@[grind =]
theorem isAntiFlexible_iff (mul : U →ₗ[R] U →ₗ[R] U) :
    IsAntiFlexible mul ↔
      ∀ x y z : U, mul (mul x y) z - mul x (mul y z) = mul (mul z y) x - mul z (mul y x) :=
  Iff.rfl

/-- Rearranged additive form `mul (mul x y) z + mul z (mul y x) = mul (mul z y) x + mul x (mul y z)`
for an anti-flexible bilinear product. -/
theorem IsAntiFlexible.mul_assoc_add_swap {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAntiFlexible mul)
    (x y z : U) :
    mul (mul x y) z + mul z (mul y x) = mul (mul z y) x + mul x (mul y z) := by
  have hsub : mul (mul x y) z - mul x (mul y z) - (mul (mul z y) x - mul z (mul y x)) = 0 :=
    sub_eq_zero.mpr (isAntiFlexible_iff mul |>.mp h x y z)
  exact sub_eq_zero.mp (by rw [← hsub]; abel)

/-- The opposite bilinear product `mul.flip` of an anti-flexible product is anti-flexible. -/
theorem IsAntiFlexible.flip {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAntiFlexible mul) :
    IsAntiFlexible mul.flip := by
  intro x y z
  have hswap := (isAntiFlexible_iff mul).mp h z y x
  simp only [mulAssociator_apply, flip_apply]
  rw [← neg_sub (mul (mul z y) x), ← neg_sub (mul (mul x y) z), hswap]

/-- Every anti-flexible `R`-bilinear product is Lie-admissible. -/
theorem IsAntiFlexible.isLieAdmissible {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAntiFlexible mul) :
    IsLieAdmissible mul := by
  rw [isLieAdmissible_iff_cyclicSum_algCurvature_eq_zero]
  intro u v w
  simp only [cyclicSum_apply, algCurvature_eq_sub_mulAssociator]
  rw [(isAntiFlexible_def mul).mp h w v u, (isAntiFlexible_def mul).mp h u w v,
    (isAntiFlexible_def mul).mp h v u w]
  abel

/-- Every associative `R`-bilinear product is anti-flexible. -/
theorem IsAssociative.isAntiFlexible {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAssociative mul) :
    IsAntiFlexible mul := by
  intro x y z
  simp only [mulAssociator_apply, h x y z, h z y x, sub_self]

/-- The zero `R`-bilinear product is anti-flexible. -/
theorem isAntiFlexible_zero : IsAntiFlexible (0 : U →ₗ[R] U →ₗ[R] U) := by
  intro x y z
  simp

/-- Scaling an `R`-bilinear product by `r : R` scales its associator by `r * r`. -/
theorem mulAssociator_smul (r : R) (mul : U →ₗ[R] U →ₗ[R] U) (x y z : U) :
    mulAssociator (r • mul) x y z = (r * r) • mulAssociator mul x y z := by
  simp only [mulAssociator_apply, _root_.LinearMap.smul_apply, map_smul, smul_smul, smul_sub]

/-- Scalar multiples `r • mul` of an anti-flexible `R`-bilinear product are anti-flexible. -/
theorem IsAntiFlexible.smul {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAntiFlexible mul) (r : R) :
    IsAntiFlexible (r • mul) := by
  intro x y z
  rw [mulAssociator_smul, mulAssociator_smul, (isAntiFlexible_def mul).mp h x y z]

/-- The negation `-mul` of an anti-flexible `R`-bilinear product is anti-flexible. -/
theorem IsAntiFlexible.neg {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAntiFlexible mul) :
    IsAntiFlexible (-mul) := by
  simpa using h.smul (-1 : R)

/-- Mixed (polarized) associator
`mul₁ (mul₂ x y) z - mul₁ x (mul₂ y z) + (mul₂ (mul₁ x y) z - mul₂ x (mul₁ y z))` measuring the
quadratic cross-term in `mulAssociator (mul₁ + mul₂)`. -/
@[expose]
def mulCrossAssociator (mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U) (x y z : U) : U :=
  mul₁ (mul₂ x y) z - mul₁ x (mul₂ y z) + (mul₂ (mul₁ x y) z - mul₂ x (mul₁ y z))

/-- Definitional unfolding of `PaperLib.LinearMap.mulCrossAssociator`. -/
theorem mulCrossAssociator_def (mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U) (x y z : U) :
    mulCrossAssociator mul₁ mul₂ x y z =
      mul₁ (mul₂ x y) z - mul₁ x (mul₂ y z) + (mul₂ (mul₁ x y) z - mul₂ x (mul₁ y z)) :=
  rfl

@[simp, grind =]
theorem mulCrossAssociator_apply (mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U) (x y z : U) :
    mulCrossAssociator mul₁ mul₂ x y z =
      mul₁ (mul₂ x y) z - mul₁ x (mul₂ y z) + (mul₂ (mul₁ x y) z - mul₂ x (mul₁ y z)) :=
  rfl

/-- Quadratic expansion of `mulAssociator (mul₁ + mul₂)`. -/
theorem mulAssociator_add (mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U) (x y z : U) :
    mulAssociator (mul₁ + mul₂) x y z =
      mulAssociator mul₁ x y z + mulAssociator mul₂ x y z +
        mulCrossAssociator mul₁ mul₂ x y z := by
  simp only [mulAssociator_apply, mulCrossAssociator_apply, _root_.LinearMap.add_apply, map_add]
  abel

/-- Quadratic expansion of `mulAssociator (mul₁ - mul₂)`. -/
theorem mulAssociator_sub (mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U) (x y z : U) :
    mulAssociator (mul₁ - mul₂) x y z =
      mulAssociator mul₁ x y z + mulAssociator mul₂ x y z -
        mulCrossAssociator mul₁ mul₂ x y z := by
  simp only [mulAssociator_apply, mulCrossAssociator_apply, _root_.LinearMap.sub_apply, map_sub]
  abel

/-- Two `R`-bilinear multiplications `mul₁` and `mul₂` are *anti-flexibly compatible* if their
mixed associator `mulCrossAssociator mul₁ mul₂` is symmetric in its outer arguments. For
anti-flexible `mul₁` and `mul₂`, this is the exact condition under which `mul₁ + mul₂` (and every
`R`-linear combination `r₁ • mul₁ + r₂ • mul₂`) is anti-flexible. -/
@[expose]
def IsCompatibleAntiFlexible (mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x y z : U, mulCrossAssociator mul₁ mul₂ x y z = mulCrossAssociator mul₁ mul₂ z y x

/-- Definitional unfolding of `PaperLib.LinearMap.IsCompatibleAntiFlexible`. -/
theorem isCompatibleAntiFlexible_def (mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U) :
    IsCompatibleAntiFlexible mul₁ mul₂ ↔
      ∀ x y z : U, mulCrossAssociator mul₁ mul₂ x y z = mulCrossAssociator mul₁ mul₂ z y x :=
  Iff.rfl

@[grind =]
theorem isCompatibleAntiFlexible_iff (mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U) :
    IsCompatibleAntiFlexible mul₁ mul₂ ↔
      ∀ x y z : U,
        mul₁ (mul₂ x y) z - mul₁ x (mul₂ y z) + (mul₂ (mul₁ x y) z - mul₂ x (mul₁ y z)) =
          mul₁ (mul₂ z y) x - mul₁ z (mul₂ y x) + (mul₂ (mul₁ z y) x - mul₂ z (mul₁ y x)) :=
  Iff.rfl

/-- Symmetry of anti-flexible compatibility. -/
theorem IsCompatibleAntiFlexible.symm {mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U}
    (h : IsCompatibleAntiFlexible mul₁ mul₂) : IsCompatibleAntiFlexible mul₂ mul₁ := by
  intro x y z
  have hxyz : mulCrossAssociator mul₁ mul₂ x y z - mulCrossAssociator mul₁ mul₂ z y x = 0 :=
    sub_eq_zero.mpr ((isCompatibleAntiFlexible_def mul₁ mul₂).mp h x y z)
  simp only [mulCrossAssociator_apply] at hxyz ⊢
  exact sub_eq_zero.mp (by rw [← hxyz]; abel)

/-- Anti-flexible compatibility is preserved under left scalar multiplication. -/
theorem IsCompatibleAntiFlexible.smul_left {mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U}
    (h : IsCompatibleAntiFlexible mul₁ mul₂) (r : R) :
    IsCompatibleAntiFlexible (r • mul₁) mul₂ := by
  intro x y z
  have hxyz := congrArg (r • ·) ((isCompatibleAntiFlexible_def mul₁ mul₂).mp h x y z)
  simpa only [mulCrossAssociator_apply, _root_.LinearMap.smul_apply, map_smul, smul_add, smul_sub]
    using hxyz

/-- Anti-flexible compatibility is preserved under right scalar multiplication. -/
theorem IsCompatibleAntiFlexible.smul_right {mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U}
    (h : IsCompatibleAntiFlexible mul₁ mul₂) (r : R) :
    IsCompatibleAntiFlexible mul₁ (r • mul₂) :=
  (h.symm.smul_left r).symm

/-- The sum `mul₁ + mul₂` of two compatible anti-flexible `R`-bilinear products is
anti-flexible. -/
theorem IsAntiFlexible.add {mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U}
    (h₁ : IsAntiFlexible mul₁) (h₂ : IsAntiFlexible mul₂)
    (hcomp : IsCompatibleAntiFlexible mul₁ mul₂) : IsAntiFlexible (mul₁ + mul₂) := by
  intro x y z
  rw [mulAssociator_add, mulAssociator_add, (isAntiFlexible_def mul₁).mp h₁ x y z,
    (isAntiFlexible_def mul₂).mp h₂ x y z,
    (isCompatibleAntiFlexible_def mul₁ mul₂).mp hcomp x y z]

/-- The difference `mul₁ - mul₂` of two compatible anti-flexible `R`-bilinear products is
anti-flexible. -/
theorem IsAntiFlexible.sub {mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U}
    (h₁ : IsAntiFlexible mul₁) (h₂ : IsAntiFlexible mul₂)
    (hcomp : IsCompatibleAntiFlexible mul₁ mul₂) : IsAntiFlexible (mul₁ - mul₂) := by
  intro x y z
  rw [mulAssociator_sub, mulAssociator_sub, (isAntiFlexible_def mul₁).mp h₁ x y z,
    (isAntiFlexible_def mul₂).mp h₂ x y z,
    (isCompatibleAntiFlexible_def mul₁ mul₂).mp hcomp x y z]

/-- For anti-flexible `mul₁` and `mul₂`, `mul₁ + mul₂` is anti-flexible if and only if `mul₁` and
`mul₂` are anti-flexibly compatible (without any characteristic assumption). -/
theorem isAntiFlexible_add_iff_isCompatibleAntiFlexible {mul₁ mul₂ : U →ₗ[R] U →ₗ[R] U}
    (h₁ : IsAntiFlexible mul₁) (h₂ : IsAntiFlexible mul₂) :
    IsAntiFlexible (mul₁ + mul₂) ↔ IsCompatibleAntiFlexible mul₁ mul₂ := by
  refine ⟨fun hsum x y z ↦ ?_, h₁.add h₂⟩
  have hs := (isAntiFlexible_def (mul₁ + mul₂)).mp hsum x y z
  rw [mulAssociator_add, mulAssociator_add, (isAntiFlexible_def mul₁).mp h₁ x y z,
    (isAntiFlexible_def mul₂).mp h₂ x y z] at hs
  exact add_left_cancel hs

/-- An anti-flexible bilinear product `mul` equips `LinearMap.BilinAlg mul` with a
`PaperLib.AntiFlexibleRing` structure. -/
@[expose, instance_reducible]
def BilinAlg.antiFlexibleRing {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAntiFlexible mul) :
    AntiFlexibleRing (BilinAlg mul) where
  assoc_outer_symm' x y z := by
    ext
    simpa only [associator_apply, _root_.LinearMap.BilinAlg.sub_val,
      _root_.LinearMap.BilinAlg.mul_val] using isAntiFlexible_iff mul |>.mp h x.val y.val z.val

/-- An anti-flexible bilinear product `mul` equips `LinearMap.BilinAlg mul` with a
`PaperLib.AntiFlexibleAlgebra R` structure. -/
@[expose, instance_reducible]
def BilinAlg.antiFlexibleAlgebra {mul : U →ₗ[R] U →ₗ[R] U} (h : IsAntiFlexible mul) :
    @AntiFlexibleAlgebra R (BilinAlg mul) _ (BilinAlg.antiFlexibleRing h) :=
  @AntiFlexibleAlgebra.mk R (BilinAlg mul) _ (BilinAlg.antiFlexibleRing h) _ _ _

end IsAntiFlexible

end LinearMap

namespace AntiFlexibleAlgebra

/-- Every `PaperLib.AntiFlexibleAlgebra R A` has an anti-flexible multiplication map
`LinearMap.mul R A`. -/
theorem isAntiFlexible_mul {R A : Type*} [CommRing R] [AntiFlexibleRing A]
    [AntiFlexibleAlgebra R A] : LinearMap.IsAntiFlexible (_root_.LinearMap.mul R A) :=
  fun x y z ↦ AntiFlexibleRing.assoc_outer_symm x y z

end AntiFlexibleAlgebra

/-! ### 3. Bilinear-Form + Linear-Functional Anti-Flexible Family and Separation Witnesses -/

namespace LinearMap

open _root_.LinearMap (BilinForm BilinAlg mk₂ snd fst fst_apply add_apply smul_apply flip_apply
  mulAssociator mulAssociator_apply IsAssociative IsLeftSymmetric isLeftSymmetric_iff commBracket
  commBracket_apply toBilinAlg ofBilinAlg toBilinAlg_mul ofBilinAlg_toBilinAlg)

section FormFamily
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- `R`-bilinear multiplication `x, y ↦ (B x c * B y c) • c + L x • y` attached to a bilinear form
`B : BilinForm R V`, a distinguished vector `c : V`, and a linear functional
`L : Module.Dual R V`. -/
@[expose]
def antiFlexibleFormMul (B : _root_.LinearMap.BilinForm R V) (c : V) (L : Module.Dual R V) :
    V →ₗ[R] V →ₗ[R] V :=
  _root_.LinearMap.mk₂ R (fun x y ↦ (B x c * B y c) • c + L x • y)
    (fun x₁ x₂ y ↦ by
      simp only [map_add, _root_.LinearMap.add_apply, add_mul, add_smul]
      abel)
    (fun r x y ↦ by
      simp only [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul, mul_assoc, smul_smul,
        smul_add])
    (fun x y₁ y₂ ↦ by
      simp only [map_add, _root_.LinearMap.add_apply, mul_add, add_smul, smul_add]
      abel)
    (fun r x y ↦ by
      simp only [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul, mul_left_comm (B x c) r,
        mul_comm (L x) r, smul_smul, smul_add])

/-- Definitional unfolding of `PaperLib.LinearMap.antiFlexibleFormMul`. -/
theorem antiFlexibleFormMul_def (B : _root_.LinearMap.BilinForm R V) (c : V)
    (L : Module.Dual R V) :
    antiFlexibleFormMul B c L =
      _root_.LinearMap.mk₂ R (fun x y ↦ (B x c * B y c) • c + L x • y)
        (fun x₁ x₂ y ↦ by
          simp only [map_add, _root_.LinearMap.add_apply, add_mul, add_smul]
          abel)
        (fun r x y ↦ by
          simp only [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul, mul_assoc, smul_smul,
            smul_add])
        (fun x y₁ y₂ ↦ by
          simp only [map_add, _root_.LinearMap.add_apply, mul_add, add_smul, smul_add]
          abel)
        (fun r x y ↦ by
          simp only [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul, mul_left_comm (B x c) r,
            mul_comm (L x) r, smul_smul, smul_add]) :=
  rfl

@[simp, grind =]
theorem antiFlexibleFormMul_apply (B : _root_.LinearMap.BilinForm R V) (c : V)
    (L : Module.Dual R V) (x y : V) :
    antiFlexibleFormMul B c L x y = (B x c * B y c) • c + L x • y :=
  rfl

/-- Explicit associator formula for `antiFlexibleFormMul B c L` when `L c = 0`:
`mulAssociator (antiFlexibleFormMul B c L) x y z = -(B x c * L y * B z c) • c`. -/
theorem mulAssociator_antiFlexibleFormMul (B : _root_.LinearMap.BilinForm R V) (c : V)
    (L : Module.Dual R V) (hL : L c = 0) (x y z : V) :
    mulAssociator (antiFlexibleFormMul B c L) x y z = -(B x c * L y * B z c) • c := by
  simp only [mulAssociator_apply, antiFlexibleFormMul_apply]
  simp only [map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply, hL,
    smul_eq_mul, mul_zero, zero_add, smul_add, smul_smul]
  have hcoeff :
      ((B x c * B y c * B c c + L x * B y c) * B z c -
          (B x c * (B y c * B z c * B c c + L y * B z c) + L x * (B y c * B z c))) =
        -(B x c * L y * B z c) := by
    ring
  rw [← hcoeff, sub_smul, add_smul]
  abel

/-- Whenever `L c = 0`, the bilinear multiplication `antiFlexibleFormMul B c L` is
anti-flexible. -/
theorem isAntiFlexible_antiFlexibleFormMul (B : _root_.LinearMap.BilinForm R V) (c : V)
    (L : Module.Dual R V) (hL : L c = 0) :
    IsAntiFlexible (antiFlexibleFormMul B c L) := by
  rw [isAntiFlexible_def]
  intro x y z
  rw [mulAssociator_antiFlexibleFormMul B c L hL x y z,
    mulAssociator_antiFlexibleFormMul B c L hL z y x]
  congr 2
  ring

/-- Whenever `L c = 0`, the opposite multiplication `(antiFlexibleFormMul B c L).flip` sending
`x, y ↦ (B x c * B y c) • c + L y • x` is also anti-flexible. -/
theorem isAntiFlexible_antiFlexibleFormMul_flip (B : _root_.LinearMap.BilinForm R V) (c : V)
    (L : Module.Dual R V) (hL : L c = 0) :
    IsAntiFlexible (antiFlexibleFormMul B c L).flip :=
  (isAntiFlexible_antiFlexibleFormMul B c L hL).flip

/-- For a symmetric bilinear form `B` and `c₁` orthogonal to `c` (`B c₁ c = 0`), the product
`x, y ↦ (B x c * B y c) • c + B x c₁ • y` (`L := B.flip c₁`) is anti-flexible. -/
theorem isAntiFlexible_antiFlexibleFormMul_of_isSymm {B : _root_.LinearMap.BilinForm R V}
    (hB : B.IsSymm) {c c₁ : V} (hc₁ : B c₁ c = 0) :
    IsAntiFlexible (antiFlexibleFormMul B c (B.flip c₁)) :=
  isAntiFlexible_antiFlexibleFormMul B c (B.flip c₁)
    (by rw [_root_.LinearMap.BilinForm.flip_apply, hB.eq c c₁, hc₁])

/-- For a symmetric bilinear form `B` and `c₁` orthogonal to `c` (`B c₁ c = 0`), the opposite
product `x, y ↦ (B x c * B y c) • c + B y c₁ • x` is anti-flexible. -/
theorem isAntiFlexible_antiFlexibleFormMul_flip_of_isSymm {B : _root_.LinearMap.BilinForm R V}
    (hB : B.IsSymm) {c c₁ : V} (hc₁ : B c₁ c = 0) :
    IsAntiFlexible (antiFlexibleFormMul B c (B.flip c₁)).flip :=
  (isAntiFlexible_antiFlexibleFormMul_of_isSymm hB hc₁).flip

end FormFamily

section ProdWitness
variable (R : Type*) [CommRing R]

/-- Standard dot-product symmetric `R`-bilinear form `(x₁, x₂), (y₁, y₂) ↦ x₁ * y₁ + x₂ * y₂` on
`R × R`. -/
@[expose]
def prodDotBilinForm : _root_.LinearMap.BilinForm R (R × R) :=
  _root_.LinearMap.mk₂ R (fun x y ↦ x.1 * y.1 + x.2 * y.2)
    (fun x₁ x₂ y ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Definitional unfolding of `PaperLib.LinearMap.prodDotBilinForm`. -/
theorem prodDotBilinForm_def :
    prodDotBilinForm R =
      _root_.LinearMap.mk₂ R (fun x y ↦ x.1 * y.1 + x.2 * y.2)
        (fun x₁ x₂ y ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) :=
  rfl

@[simp, grind =]
theorem prodDotBilinForm_apply (x y : R × R) :
    prodDotBilinForm R x y = x.1 * y.1 + x.2 * y.2 :=
  rfl

/-- Symmetry of `PaperLib.LinearMap.prodDotBilinForm`. -/
theorem isSymm_prodDotBilinForm : (prodDotBilinForm R).IsSymm :=
  ⟨fun x y ↦ by simp only [prodDotBilinForm_apply]; ring⟩

/-- Concrete two-dimensional anti-flexible multiplication
`(x₁, x₂), (y₁, y₂) ↦ (x₁ * y₁ + x₂ * y₁, x₂ * y₂)` on `R × R`, realized via
`antiFlexibleFormMul` with `B = prodDotBilinForm R`, `c = (1, 0)`, and `L = LinearMap.snd R R R`. -/
@[expose]
def nonAssocAntiFlexibleProdMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  antiFlexibleFormMul (prodDotBilinForm R) (1, 0) (_root_.LinearMap.snd R R R)

/-- Definitional unfolding of `PaperLib.LinearMap.nonAssocAntiFlexibleProdMul` as an
`antiFlexibleFormMul` instance. -/
theorem nonAssocAntiFlexibleProdMul_def :
    nonAssocAntiFlexibleProdMul R =
      antiFlexibleFormMul (prodDotBilinForm R) (1, 0) (_root_.LinearMap.snd R R R) :=
  rfl

@[simp, grind =]
theorem nonAssocAntiFlexibleProdMul_apply (x y : R × R) :
    nonAssocAntiFlexibleProdMul R x y = (x.1 * y.1 + x.2 * y.1, x.2 * y.2) := by
  ext <;> simp [nonAssocAntiFlexibleProdMul_def]

/-- `nonAssocAntiFlexibleProdMul R` is anti-flexible over every commutative ring `R`. -/
theorem isAntiFlexible_nonAssocAntiFlexibleProdMul :
    IsAntiFlexible (nonAssocAntiFlexibleProdMul R) :=
  isAntiFlexible_antiFlexibleFormMul (prodDotBilinForm R) (1, 0) (_root_.LinearMap.snd R R R) rfl

/-- Over every nontrivial commutative ring `R`, `nonAssocAntiFlexibleProdMul R` is not
associative. -/
theorem not_isAssociative_nonAssocAntiFlexibleProdMul [Nontrivial R] :
    ¬ IsAssociative (nonAssocAntiFlexibleProdMul R) := by
  intro h
  have heq := congrArg Prod.fst (h (1, 0) (0, 1) (1, 0))
  simp only [nonAssocAntiFlexibleProdMul_apply, mul_zero, add_zero, zero_mul, one_mul,
    zero_add] at heq
  exact zero_ne_one heq

/-- Over every nontrivial commutative ring `R`, `nonAssocAntiFlexibleProdMul R` is not
left-symmetric. -/
theorem not_isLeftSymmetric_nonAssocAntiFlexibleProdMul [Nontrivial R] :
    ¬ IsLeftSymmetric (nonAssocAntiFlexibleProdMul R) := by
  intro h
  have heq := congrArg Prod.fst (isLeftSymmetric_iff _ |>.mp h (1, 0) (0, 1) (1, 0))
  simp only [nonAssocAntiFlexibleProdMul_apply, Prod.fst_sub, Prod.fst_zero, mul_zero, add_zero,
    zero_mul, one_mul, zero_add, sub_self, zero_sub] at heq
  exact one_ne_zero (neg_eq_zero.mp heq)

/-- Over every nontrivial commutative ring `R`, `nonAssocAntiFlexibleProdMul R` has a non-vanishing
commutator bracket. -/
theorem exists_commBracket_ne_zero_nonAssocAntiFlexibleProdMul [Nontrivial R] :
    ∃ x y : R × R, commBracket (nonAssocAntiFlexibleProdMul R) x y ≠ 0 := by
  refine ⟨(0, 1), (1, 0), fun h ↦ ?_⟩
  have heq := congrArg Prod.fst h
  simp only [commBracket_apply, nonAssocAntiFlexibleProdMul_apply, Prod.fst_sub, Prod.fst_zero,
    zero_mul, one_mul, zero_add, mul_zero, add_zero, sub_zero] at heq
  exact one_ne_zero heq

/-- Over every nontrivial commutative ring `R`, `BilinAlg (nonAssocAntiFlexibleProdMul R)` is not
flexible. -/
theorem not_isFlexible_nonAssocAntiFlexibleProdMul [Nontrivial R] :
    ¬ IsFlexible (BilinAlg (nonAssocAntiFlexibleProdMul R)) := by
  intro h
  have heq := congrArg (fun a ↦ (ofBilinAlg (nonAssocAntiFlexibleProdMul R) a).1)
    (h.flexible (toBilinAlg _ (1, 0)) (toBilinAlg _ (0, 1)))
  simp only [← toBilinAlg_mul, ofBilinAlg_toBilinAlg, nonAssocAntiFlexibleProdMul_apply,
    mul_zero, add_zero, zero_mul, one_mul, zero_add] at heq
  exact zero_ne_one heq

/-- Whenever `(2 : R) ≠ 0`, `BilinAlg (nonAssocAntiFlexibleProdMul R)` is not flexible. -/
theorem not_isFlexible_nonAssocAntiFlexibleProdMul_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    ¬ IsFlexible (BilinAlg (nonAssocAntiFlexibleProdMul R)) :=
  let _ : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
  not_isFlexible_nonAssocAntiFlexibleProdMul R

/-- Sharpness of `L c = 0` in `isAntiFlexible_antiFlexibleFormMul`: replacing `snd` by `fst`
(so `L (1, 0) = 1 ≠ 0`) fails anti-flexibility over every nontrivial commutative ring `R`. -/
theorem not_isAntiFlexible_antiFlexibleFormMul_fst [Nontrivial R] :
    ¬ IsAntiFlexible
      (antiFlexibleFormMul (prodDotBilinForm R) (1, 0) (_root_.LinearMap.fst R R R)) := by
  intro h
  have heq := congrArg Prod.snd (isAntiFlexible_iff _ |>.mp h (1, 0) (1, 0) (0, 1))
  simp only [antiFlexibleFormMul_apply, prodDotBilinForm_apply, fst_apply, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.snd_sub, smul_eq_mul, mul_zero, mul_one,
    add_zero, zero_mul, zero_add] at heq
  have h1 : (1 : R) = 0 := by
    calc
      (1 : R) = (1 + 1) - 1 := by ring
      _ = 0 := by rw [heq, sub_self]
  exact one_ne_zero h1

/-- Sharpness of `IsCompatibleAntiFlexible` in `IsAntiFlexible.add`: whenever `(2 : R) ≠ 0`,
`nonAssocAntiFlexibleProdMul R` and its opposite `.flip` are both anti-flexible yet their sum is
not anti-flexible. -/
theorem not_isAntiFlexible_add_flip_nonAssocAntiFlexibleProdMul (h2 : (2 : R) ≠ 0) :
    ¬ IsAntiFlexible
      (nonAssocAntiFlexibleProdMul R + (nonAssocAntiFlexibleProdMul R).flip) := by
  intro h
  have heq := congrArg Prod.fst ((isAntiFlexible_iff _).mp h (1, 0) (0, 1) (0, 1))
  simp only [_root_.LinearMap.add_apply, flip_apply, nonAssocAntiFlexibleProdMul_apply,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, mul_zero, mul_one, zero_mul, add_zero,
    zero_add] at heq
  have htwo : (2 : R) = 0 := by
    calc
      (2 : R) = ((1 + 1) - 1) - (1 - (1 + 1)) := by ring
      _ = 0 := sub_eq_zero.mpr heq.symm
  exact h2 htwo

end ProdWitness

end LinearMap

end PaperLib
