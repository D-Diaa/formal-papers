module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs

/-!
# Left-Symmetric and Lie-Admissible Bilinear Algebras

Coordinate-free theory of arbitrary `R`-bilinear multiplications `mul : U →ₗ[R] U →ₗ[R] U` over
a commutative ring `R`, centered on left-symmetric (left pre-Lie) algebras, Lie-admissible
algebras, the algebraic curvature tensor, the Bianchi identity, canonical bridges with Mathlib's
`LeftPreLieAlgebra` and `LieAdmissibleAlgebra`, dual Lie representations, and separation
witnesses.

## Main declarations

- `LinearMap.cyclicSum`, `LinearMap.leftMul`, `LinearMap.rightMul`, `LinearMap.commBracket`,
  `LinearMap.mulAssociator`, `LinearMap.algCurvature`, `LinearMap.IsLieAdmissible`,
  `LinearMap.IsAssociative`, `LinearMap.IsLeftSymmetric`: core operators and classes of bilinear
  multiplication.
- `LinearMap.mulAssociator_sub_swap_eq_neg_algCurvature`,
  `LinearMap.cyclicSum_commBracket_eq_cyclicSum_algCurvature`,
  `LinearMap.isLieAdmissible_iff_cyclicSum_algCurvature_eq_zero`,
  `LinearMap.isLeftSymmetric_iff_algCurvature_eq_zero`,
  `LinearMap.IsLeftSymmetric.isLieAdmissible`,
  `LinearMap.IsLeftSymmetric.leftMul_commBracket`, `LinearMap.IsLeftSymmetric.rightMul_mul`,
  `LinearMap.isLeftSymmetric_of_isAssociative`,
  `LinearMap.IsLeftSymmetric.isAssociative_of_commBracket_eq_zero`: the Bianchi identity and
  left-symmetric representation identities.
- `LeftPreLieAlgebra.isLeftSymmetric_mul`, `LieAdmissibleAlgebra.isLieAdmissible_mul`,
  `Associative.isAssociative_mul`, `LieAlgebra.lieBracket`, `LinearMap.BilinAlg`,
  `LinearMap.BilinLie`, `LinearMap.lieRingOfBracket`, `LinearMap.lieAlgebraOfBracket`: canonical
  bridges between bilinear maps and Mathlib algebra typeclasses.
- `LinearMap.leftMulTranspose`, `LinearMap.rightMulTranspose`, `LinearMap.adTranspose`,
  `LinearMap.dualLieRepr`, `LinearMap.IsLeftSymmetric.dualLieRepr_commBracket`,
  `LeftPreLieAlgebra.dualLieHom`, `LieAdmissibleAlgebra.toEnd_dual_eq_neg_adTranspose`:
  transpose operators and the dual Lie representation.
- `LinearMap.nonAssocLeftSymmMul`, `LinearMap.commNonLeftSymmMul`,
  `LinearMap.nonLieAdmissibleMul`: characteristic-free separation witnesses over any nontrivial
  commutative ring.
-/

@[expose] public section

namespace LinearMap

/-! ### 1. Cyclic Sums, Multiplication Operators, Curvature, and Predicates -/

section CyclicSum
variable {U M : Type*}

/-- Cyclic three-term sum `f u v w + f v w u + f w u v` on `U × U × U → M`. -/
def cyclicSum [AddCommMonoid M] (f : U → U → U → M) (u v w : U) : M :=
  f u v w + f v w u + f w u v

/-- Definitional unfolding of `LinearMap.cyclicSum`. -/
theorem cyclicSum_def [AddCommMonoid M] (f : U → U → U → M) (u v w : U) :
    cyclicSum f u v w = f u v w + f v w u + f w u v := rfl

@[simp, grind =] theorem cyclicSum_apply [AddCommMonoid M] (f : U → U → U → M) (u v w : U) :
    cyclicSum f u v w = f u v w + f v w u + f w u v := rfl

/-- Cyclic invariance `cyclicSum f u v w = cyclicSum f v w u`. -/
theorem cyclicSum_cycle [AddCommMonoid M] (f : U → U → U → M) (u v w : U) :
    cyclicSum f u v w = cyclicSum f v w u := by simp only [cyclicSum_apply]; ac_rfl

/-- The cyclic sum of the identically zero ternary function is `0`. -/
@[grind =] theorem cyclicSum_zero [AddCommMonoid M] (u v w : U) :
    cyclicSum (fun (_ _ _ : U) ↦ (0 : M)) u v w = 0 := by simp

/-- `cyclicSum` preserves pointwise addition of ternary functions. -/
theorem cyclicSum_add [AddCommMonoid M] (f g : U → U → U → M) (u v w : U) :
    cyclicSum (fun x y z ↦ f x y z + g x y z) u v w =
      cyclicSum f u v w + cyclicSum g u v w := by simp only [cyclicSum_apply]; ac_rfl

/-- `cyclicSum` preserves negation of ternary functions. -/
theorem cyclicSum_neg [AddCommGroup M] (f : U → U → U → M) (u v w : U) :
    cyclicSum (fun x y z ↦ -f x y z) u v w = -cyclicSum f u v w := by
  simp only [cyclicSum_apply]; abel

/-- `cyclicSum` preserves subtraction of ternary functions. -/
theorem cyclicSum_sub [AddCommGroup M] (f g : U → U → U → M) (u v w : U) :
    cyclicSum (fun x y z ↦ f x y z - g x y z) u v w =
      cyclicSum f u v w - cyclicSum g u v w := by simp only [cyclicSum_apply]; abel

/-- `cyclicSum` commutes with scalar multiplication. -/
theorem cyclicSum_smul {R : Type*} [Monoid R] [AddCommMonoid M] [DistribMulAction R M]
    (r : R) (f : U → U → U → M) (u v w : U) :
    cyclicSum (fun x y z ↦ r • f x y z) u v w = r • cyclicSum f u v w := by
  simp only [cyclicSum_apply, smul_add]
end CyclicSum

section SemiringMul
variable {R U : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]
variable (mul : U →ₗ[R] U →ₗ[R] U)

/-- Left multiplication endomorphism `L_u : v ↦ mul u v` associated to an `R`-bilinear
multiplication `mul`. -/
def leftMul (u : U) : Module.End R U := mul u

/-- Definitional unfolding of `LinearMap.leftMul`. -/
theorem leftMul_def (u : U) : leftMul mul u = mul u := rfl

@[simp, grind =] theorem leftMul_apply (u v : U) : leftMul mul u v = mul u v := rfl

@[simp, grind =] theorem leftMul_zero : leftMul mul 0 = 0 := by ext v; simp

@[simp, grind =] theorem leftMul_add (u₁ u₂ : U) :
    leftMul mul (u₁ + u₂) = leftMul mul u₁ + leftMul mul u₂ := by ext v; simp

@[simp, grind =] theorem leftMul_smul (r : R) (u : U) :
    leftMul mul (r • u) = r • leftMul mul u := by ext v; simp

/-- Right multiplication endomorphism `R_u : v ↦ mul v u` associated to an `R`-bilinear
multiplication `mul`. -/
def rightMul (u : U) : Module.End R U := mul.flip u

/-- Definitional unfolding of `LinearMap.rightMul`. -/
theorem rightMul_def (u : U) : rightMul mul u = mul.flip u := rfl

@[simp, grind =] theorem rightMul_apply (u v : U) : rightMul mul u v = mul v u := rfl

@[simp, grind =] theorem rightMul_zero : rightMul mul 0 = 0 := by ext v; simp

@[simp, grind =] theorem rightMul_add (u₁ u₂ : U) :
    rightMul mul (u₁ + u₂) = rightMul mul u₁ + rightMul mul u₂ := by ext v; simp

@[simp, grind =] theorem rightMul_smul (r : R) (u : U) :
    rightMul mul (r • u) = r • rightMul mul u := by ext v; simp
end SemiringMul

section RingOps
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable (mul : U →ₗ[R] U →ₗ[R] U)

/-- Commutator bracket `[u, v] = mul u v - mul v u` as an `R`-bilinear map on `U`. -/
def commBracket : U →ₗ[R] U →ₗ[R] U := mul - mul.flip

/-- Definitional unfolding of `LinearMap.commBracket`. -/
theorem commBracket_def : commBracket mul = mul - mul.flip := rfl

/-- Evaluation formula `commBracket mul u v = mul u v - mul v u`. -/
theorem commBracket_apply (u v : U) : commBracket mul u v = mul u v - mul v u := rfl

@[simp, grind =] theorem commBracket_self (u : U) : commBracket mul u u = 0 := sub_self _

/-- Skew-symmetry `commBracket mul u v = -commBracket mul v u`. -/
theorem commBracket_swap (u v : U) : commBracket mul u v = -commBracket mul v u := by
  simp only [commBracket_apply, neg_sub]

@[simp, grind =]
theorem commBracket_add_swap (u v : U) : commBracket mul u v + commBracket mul v u = 0 := by
  simp only [commBracket_apply]; abel

/-- Relation `commBracket mul u = leftMul mul u - rightMul mul u` as endomorphisms. -/
theorem commBracket_eq_leftMul_sub_rightMul (u : U) :
    commBracket mul u = leftMul mul u - rightMul mul u := by ext v; rfl

/-- Associator `(u · v) · w - u · (v · w)` of an `R`-bilinear multiplication `mul`. -/
def mulAssociator (u v w : U) : U := mul (mul u v) w - mul u (mul v w)

/-- Definitional unfolding of `LinearMap.mulAssociator`. -/
theorem mulAssociator_def (u v w : U) :
    mulAssociator mul u v w = mul (mul u v) w - mul u (mul v w) := rfl

@[simp, grind =] theorem mulAssociator_apply (u v w : U) :
    mulAssociator mul u v w = mul (mul u v) w - mul u (mul v w) := rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Curvature operator `K(u, v) = [L_u, L_v] - L_{[u, v]}` of an `R`-bilinear product `mul`. -/
def algCurvature (u v : U) : Module.End R U :=
  ⁅leftMul mul u, leftMul mul v⁆ - leftMul mul (commBracket mul u v)

/-- Definitional unfolding of `LinearMap.algCurvature`. -/
theorem algCurvature_def (u v : U) :
    algCurvature mul u v = ⁅leftMul mul u, leftMul mul v⁆ - leftMul mul (commBracket mul u v) :=
  rfl

@[simp, grind =] theorem algCurvature_apply (u v w : U) :
    algCurvature mul u v w = mul u (mul v w) - mul v (mul u w) - mul (mul u v - mul v u) w := by
  simp only [algCurvature_def, LinearMap.sub_apply, LieRing.of_associative_ring_bracket,
    mul_apply_eq_comp, leftMul_apply, commBracket_apply]

/-- Skew-symmetry in the associator relates directly to curvature:
`ass(u, v, w) - ass(v, u, w) = -K(u, v) w`. -/
theorem mulAssociator_sub_swap_eq_neg_algCurvature (u v w : U) :
    mulAssociator mul u v w - mulAssociator mul v u w = -algCurvature mul u v w := by
  simp only [mulAssociator_apply, algCurvature_apply, map_sub, LinearMap.sub_apply]; abel

/-- Equivalent expression `K(u, v) w = ass(v, u, w) - ass(u, v, w)`. -/
theorem algCurvature_eq_sub_mulAssociator (u v w : U) :
    algCurvature mul u v w = mulAssociator mul v u w - mulAssociator mul u v w := by
  simp only [algCurvature_apply, mulAssociator_apply, map_sub, LinearMap.sub_apply]; abel

@[simp, grind =] theorem algCurvature_self (u : U) : algCurvature mul u u = 0 := by ext w; simp

/-- Skew-symmetry `K(u, v) = -K(v, u)` of algebraic curvature. -/
theorem algCurvature_swap (u v : U) : algCurvature mul u v = -algCurvature mul v u := by
  ext w; simp only [LinearMap.neg_apply, algCurvature_apply, map_sub, LinearMap.sub_apply]; abel

/-- Equivalence between vanishing curvature and `L` preserving commutator brackets. -/
theorem algCurvature_eq_zero_iff_leftMul_commBracket :
    (∀ u v : U, algCurvature mul u v = 0) ↔
      ∀ u v : U, leftMul mul (commBracket mul u v) = ⁅leftMul mul u, leftMul mul v⁆ := by
  refine ⟨fun h u v ↦ (sub_eq_zero.mp (h u v)).symm, fun h u v ↦ ?_⟩
  rw [algCurvature_def, h u v, sub_self]

/-- An `R`-bilinear product `mul` is *Lie-admissible* if its commutator bracket satisfies the
Jacobi identity identically. -/
def IsLieAdmissible : Prop :=
  ∀ u v w : U, cyclicSum (fun x y z ↦ commBracket mul x (commBracket mul y z)) u v w = 0

/-- Definitional unfolding of `LinearMap.IsLieAdmissible`. -/
theorem isLieAdmissible_def :
    IsLieAdmissible mul ↔
      ∀ u v w : U, cyclicSum (fun x y z ↦ commBracket mul x (commBracket mul y z)) u v w = 0 :=
  Iff.rfl

@[simp, grind =] theorem isLieAdmissible_iff :
    IsLieAdmissible mul ↔
      ∀ u v w : U,
        commBracket mul u (commBracket mul v w) + commBracket mul v (commBracket mul w u) +
          commBracket mul w (commBracket mul u v) = 0 := Iff.rfl

/-- An `R`-bilinear product `mul` is *associative* if `(u · v) · w = u · (v · w)` for all
`u, v, w`. -/
def IsAssociative : Prop :=
  ∀ u v w : U, mul (mul u v) w = mul u (mul v w)

/-- Definitional unfolding of `LinearMap.IsAssociative`. -/
theorem isAssociative_def :
    IsAssociative mul ↔ ∀ u v w : U, mul (mul u v) w = mul u (mul v w) := Iff.rfl

@[simp, grind =] theorem isAssociative_iff :
    IsAssociative mul ↔ ∀ u v w : U, mul (mul u v) w = mul u (mul v w) := Iff.rfl

/-- Associativity is equivalent to identical vanishing of `mulAssociator`. -/
theorem isAssociative_iff_mulAssociator_eq_zero :
    IsAssociative mul ↔ ∀ u v w : U, mulAssociator mul u v w = 0 := by
  simp only [isAssociative_iff, mulAssociator_apply, sub_eq_zero]

/-- An `R`-bilinear product `mul` is *left-symmetric* (left pre-Lie) if its associator is
symmetric in its first two arguments: `ass(u, v, w) = ass(v, u, w)`. -/
def IsLeftSymmetric : Prop :=
  ∀ u v w : U, mulAssociator mul u v w = mulAssociator mul v u w

/-- Definitional unfolding of `LinearMap.IsLeftSymmetric`. -/
theorem isLeftSymmetric_def :
    IsLeftSymmetric mul ↔ ∀ u v w : U, mulAssociator mul u v w = mulAssociator mul v u w :=
  Iff.rfl

@[simp, grind =] theorem isLeftSymmetric_iff :
    IsLeftSymmetric mul ↔
      ∀ u v w : U, mul (mul u v) w - mul u (mul v w) = mul (mul v u) w - mul v (mul u w) :=
  Iff.rfl
end RingOps

/-! ### 2. The Bianchi Identity and Left-Symmetric Identities -/

section BianchiAndLSA
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable {mul : U →ₗ[R] U →ₗ[R] U}

/-- **Bianchi identity**: for any `R`-bilinear multiplication `mul`, the cyclic Jacobi sum of
commutator brackets equals the cyclic sum of the curvature tensor evaluated on the third argument,
`∮ [u, [v, w]] = ∮ K(u, v) w`. -/
theorem cyclicSum_commBracket_eq_cyclicSum_algCurvature (mul : U →ₗ[R] U →ₗ[R] U) (u v w : U) :
    cyclicSum (fun x y z ↦ commBracket mul x (commBracket mul y z)) u v w =
      cyclicSum (fun x y z ↦ algCurvature mul x y z) u v w := by
  simp only [cyclicSum_apply, commBracket_apply, algCurvature_apply, map_sub,
    LinearMap.sub_apply]; abel

/-- An `R`-bilinear product is Lie-admissible if and only if the cyclic sum of its algebraic
curvature vanishes identically. -/
theorem isLieAdmissible_iff_cyclicSum_algCurvature_eq_zero (mul : U →ₗ[R] U →ₗ[R] U) :
    IsLieAdmissible mul ↔
      ∀ u v w : U, cyclicSum (fun x y z ↦ algCurvature mul x y z) u v w = 0 := by
  simp only [isLieAdmissible_def, cyclicSum_commBracket_eq_cyclicSum_algCurvature]

/-- An `R`-bilinear product is left-symmetric if and only if its algebraic curvature vanishes
identically. -/
theorem isLeftSymmetric_iff_algCurvature_eq_zero (mul : U →ₗ[R] U →ₗ[R] U) :
    IsLeftSymmetric mul ↔ ∀ u v : U, algCurvature mul u v = 0 := by
  refine ⟨fun h u v ↦ ?_, fun h u v w ↦ ?_⟩
  · ext w; rw [algCurvature_eq_sub_mulAssociator, h u v w, sub_self, LinearMap.zero_apply]
  · have hw : algCurvature mul u v w = 0 := by rw [h u v]; rfl
    exact sub_eq_zero.mp (by rw [mulAssociator_sub_swap_eq_neg_algCurvature, hw, neg_zero])

/-- Vanishing of algebraic curvature for a left-symmetric product. -/
theorem IsLeftSymmetric.algCurvature_eq_zero (h : IsLeftSymmetric mul) (u v : U) :
    algCurvature mul u v = 0 :=
  (isLeftSymmetric_iff_algCurvature_eq_zero mul).mp h u v

/-- Every left-symmetric `R`-bilinear product is Lie-admissible. -/
theorem IsLeftSymmetric.isLieAdmissible (h : IsLeftSymmetric mul) : IsLieAdmissible mul := by
  rw [isLieAdmissible_iff_cyclicSum_algCurvature_eq_zero]
  intro u v w
  simp only [cyclicSum_apply, h.algCurvature_eq_zero, LinearMap.zero_apply, add_zero]

/-- In a left-symmetric algebra, left multiplication sends the commutator bracket to the
commutator of endomorphisms: `L_{[u, v]} = [L_u, L_v]`. -/
theorem IsLeftSymmetric.leftMul_commBracket (h : IsLeftSymmetric mul) (u v : U) :
    leftMul mul (commBracket mul u v) = ⁅leftMul mul u, leftMul mul v⁆ :=
  (algCurvature_eq_zero_iff_leftMul_commBracket mul).mp h.algCurvature_eq_zero u v

/-- Right-multiplication identity at elements for a left-symmetric product:
`R_{u · v} w - R_v (R_u w) = L_u (R_v w) - R_v (L_u w)`. -/
theorem IsLeftSymmetric.rightMul_mul_apply (h : IsLeftSymmetric mul) (u v w : U) :
    rightMul mul (mul u v) w - rightMul mul v (rightMul mul u w) =
      leftMul mul u (rightMul mul v w) - rightMul mul v (leftMul mul u w) := by
  have hass := h w u v
  simp only [mulAssociator_apply] at hass
  simp only [rightMul_apply, leftMul_apply]
  rw [← neg_sub (mul (mul w u) v), ← neg_sub (mul (mul u w) v), hass]

/-- Right-multiplication operator identity for a left-symmetric product:
`R_{u · v} - R_v ∘ R_u = L_u ∘ R_v - R_v ∘ L_u`. -/
theorem IsLeftSymmetric.rightMul_mul (h : IsLeftSymmetric mul) (u v : U) :
    rightMul mul (mul u v) - rightMul mul v ∘ₗ rightMul mul u =
      leftMul mul u ∘ₗ rightMul mul v - rightMul mul v ∘ₗ leftMul mul u := by
  ext w; exact h.rightMul_mul_apply u v w

/-- Commutator form of the right-multiplication identity for a left-symmetric product:
`[L_u, R_v] = R_{u · v} - R_v ∘ R_u`. -/
theorem IsLeftSymmetric.lie_leftMul_rightMul (h : IsLeftSymmetric mul) (u v : U) :
    ⁅leftMul mul u, rightMul mul v⁆ = rightMul mul (mul u v) - rightMul mul v ∘ₗ rightMul mul u :=
  (h.rightMul_mul u v).symm

/-- Every associative `R`-bilinear product is left-symmetric. -/
theorem isLeftSymmetric_of_isAssociative (h : IsAssociative mul) : IsLeftSymmetric mul := by
  intro u v w; simp only [mulAssociator_apply, h u v w, h v u w, sub_self]

/-- Every commutative (abelian-bracket) left-symmetric product is associative, in arbitrary
characteristic. -/
theorem IsLeftSymmetric.isAssociative_of_commBracket_eq_zero (h : IsLeftSymmetric mul)
    (hcomm : ∀ u v : U, commBracket mul u v = 0) : IsAssociative mul := by
  have hcm : ∀ x y : U, mul x y = mul y x := fun x y ↦ sub_eq_zero.mp (hcomm x y)
  intro u v w
  have hass := h u w v
  simp only [mulAssociator_apply, hcm u w] at hass
  have h1 : mul u (mul w v) = mul w (mul u v) := sub_right_injective hass
  calc
    mul (mul u v) w = mul w (mul u v) := hcm (mul u v) w
    _ = mul u (mul w v) := h1.symm
    _ = mul u (mul v w) := by rw [hcm w v]
end BianchiAndLSA
end LinearMap

/-! ### 3. Canonical Bridges with Mathlib Algebras and Bilinear Wrappers -/

section Bridges
namespace LinearMap
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [SMulCommClass R A A] [IsScalarTower R A A]
@[simp] theorem leftMul_mul (a : A) : leftMul (LinearMap.mul R A) a = LinearMap.mulLeft R a := rfl

@[simp] theorem rightMul_mul_eq_mulRight (a : A) :
    rightMul (LinearMap.mul R A) a = LinearMap.mulRight R a := rfl

@[simp]
theorem commBracket_mul_apply (a b : A) : commBracket (LinearMap.mul R A) a b = ⁅a, b⁆ := rfl

/-- `mulAssociator` of `LinearMap.mul R A` coincides with Mathlib's `associator`. -/
theorem mulAssociator_mul_apply (a b c : A) :
    mulAssociator (LinearMap.mul R A) a b c = associator a b c := rfl
end LinearMap

namespace LeftPreLieAlgebra
/-- Every Mathlib `LeftPreLieAlgebra R A` has a left-symmetric multiplication map
`LinearMap.mul R A`. -/
theorem isLeftSymmetric_mul {R A : Type*} [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] : LinearMap.IsLeftSymmetric (LinearMap.mul R A) :=
  fun x y z ↦ LeftPreLieRing.assoc_symm x y z
end LeftPreLieAlgebra

namespace LieAdmissibleAlgebra
/-- Every Mathlib `LieAdmissibleAlgebra R A` has a Lie-admissible multiplication map
`LinearMap.mul R A`. -/
theorem isLieAdmissible_mul {R A : Type*} [CommRing R] [LieAdmissibleRing A]
    [LieAdmissibleAlgebra R A] : LinearMap.IsLieAdmissible (LinearMap.mul R A) := by
  intro x y z
  simp only [LinearMap.cyclicSum_apply, LinearMap.commBracket_mul_apply]
  rw [leibniz_lie x y z, ← lie_skew x z, ← lie_skew ⁅x, y⁆ z]
  simp only [lie_neg]; abel
end LieAdmissibleAlgebra

namespace Associative
/-- Every associative non-unital `R`-algebra has an associative multiplication map
`LinearMap.mul R A`. -/
theorem isAssociative_mul {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : LinearMap.IsAssociative (LinearMap.mul R A) :=
  fun x y z ↦ mul_assoc x y z
end Associative

namespace LieAlgebra
section LieBracket
attribute [local instance 100] LieRing.ofAssociativeRing

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Lie bracket of a Mathlib `LieAlgebra R L` as an `R`-bilinear map `L →ₗ[R] L →ₗ[R] L`. -/
def lieBracket : L →ₗ[R] L →ₗ[R] L := (LieAlgebra.ad R L).toLinearMap

@[simp, grind =] theorem lieBracket_apply (x y : L) : lieBracket R L x y = ⁅x, y⁆ := rfl

/-- Alternating vanishing of `LieAlgebra.lieBracket` on equal arguments. -/
theorem lieBracket_self (x : L) : lieBracket R L x x = 0 := lie_self x

/-- Skew-symmetry of `LieAlgebra.lieBracket`. -/
theorem lieBracket_swap (x y : L) : lieBracket R L x y = -lieBracket R L y x :=
  (lie_skew x y).symm

/-- Cyclic Jacobi identity for `LieAlgebra.lieBracket`. -/
theorem lieBracket_jacobi (x y z : L) :
    lieBracket R L x (lieBracket R L y z) + lieBracket R L y (lieBracket R L z x) +
      lieBracket R L z (lieBracket R L x y) = 0 := by
  simp only [lieBracket_apply]
  rw [leibniz_lie x y z, ← lie_skew x z, ← lie_skew ⁅x, y⁆ z]
  simp only [lie_neg]; abel
end LieBracket
end LieAlgebra

namespace LieAdmissibleAlgebra
/-- On a `LieAdmissibleAlgebra R A`, `commBracket (LinearMap.mul R A)` coincides with
`LieAlgebra.lieBracket R A`. -/
theorem commBracket_mul_eq_lieBracket (R A : Type*) [CommRing R] [LieAdmissibleRing A]
    [LieAdmissibleAlgebra R A] :
    LinearMap.commBracket (LinearMap.mul R A) = LieAlgebra.lieBracket R A := by ext x y; rfl
end LieAdmissibleAlgebra

namespace LinearMap
section BilinAlg
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable {mul : U →ₗ[R] U →ₗ[R] U}

/-- Type wrapper equipping an `R`-module `U` with an `R`-bilinear multiplication `mul` as a
`NonUnitalNonAssocRing` (and optionally `LeftPreLieAlgebra`, `LieAdmissibleAlgebra`, or
`NonUnitalRing`). -/
@[ext] structure BilinAlg (mul : U →ₗ[R] U →ₗ[R] U) where
  /-- Underlying vector in `U`. -/
  val : U

instance : Zero (BilinAlg mul) := ⟨⟨0⟩⟩

instance : Inhabited (BilinAlg mul) := ⟨0⟩

instance : Add (BilinAlg mul) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (BilinAlg mul) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (BilinAlg mul) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : SMul ℕ (BilinAlg mul) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (BilinAlg mul) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance : SMul R (BilinAlg mul) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance : Mul (BilinAlg mul) := ⟨fun x y ↦ ⟨mul x.val y.val⟩⟩

@[simp, grind =] theorem BilinAlg.zero_val : (0 : BilinAlg mul).val = 0 := rfl

@[simp, grind =] theorem BilinAlg.add_val (x y : BilinAlg mul) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem BilinAlg.neg_val (x : BilinAlg mul) : (-x).val = -x.val := rfl

@[simp, grind =] theorem BilinAlg.sub_val (x y : BilinAlg mul) : (x - y).val = x.val - y.val := rfl

@[simp] theorem BilinAlg.nsmul_val (n : ℕ) (x : BilinAlg mul) : (n • x).val = n • x.val := rfl

@[simp] theorem BilinAlg.zsmul_val (z : ℤ) (x : BilinAlg mul) : (z • x).val = z • x.val := rfl

@[simp, grind =] theorem BilinAlg.smul_val (r : R) (x : BilinAlg mul) :
    (r • x).val = r • x.val := rfl

@[simp, grind =] theorem BilinAlg.mul_val (x y : BilinAlg mul) :
    (x * y).val = mul x.val y.val := rfl

instance BilinAlg.instAddCommGroup : AddCommGroup (BilinAlg mul) where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  nsmul n x := n • x
  nsmul_zero x := by ext; simp
  nsmul_succ n x := by ext; simp [add_smul]
  zsmul z x := z • x
  zsmul_zero' x := by ext; simp
  zsmul_succ' n x := by ext; simp [add_smul]
  zsmul_neg' n x := by ext; simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]

instance BilinAlg.instModule : Module R (BilinAlg mul) where
  one_smul x := by ext; simp
  mul_smul r s x := by ext; simp [mul_smul]
  smul_zero r := by ext; simp
  smul_add r x y := by ext; simp
  add_smul r s x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

instance BilinAlg.instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BilinAlg mul) where
  left_distrib x y z := by ext; simp
  right_distrib x y z := by ext; simp
  zero_mul x := by ext; simp
  mul_zero x := by ext; simp

instance BilinAlg.instIsScalarTower : IsScalarTower R (BilinAlg mul) (BilinAlg mul) :=
  ⟨fun r x y ↦ by ext; simp⟩

instance BilinAlg.instSMulCommClass : SMulCommClass R (BilinAlg mul) (BilinAlg mul) :=
  ⟨fun r x y ↦ by ext; simp⟩

variable (mul) in
/-- Canonical `R`-linear equivalence `U ≃ₗ[R] BilinAlg mul`. -/
def toBilinAlg : U ≃ₗ[R] BilinAlg mul where
  toFun u := ⟨u⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (mul) in
/-- Canonical `R`-linear equivalence `BilinAlg mul ≃ₗ[R] U`. -/
def ofBilinAlg : BilinAlg mul ≃ₗ[R] U := (toBilinAlg mul).symm

@[simp, grind =] theorem toBilinAlg_val (u : U) : (toBilinAlg mul u).val = u := rfl

@[simp, grind =] theorem ofBilinAlg_apply (x : BilinAlg mul) : ofBilinAlg mul x = x.val := rfl

/-- Right-inverse roundtrip `toBilinAlg mul (ofBilinAlg mul x) = x`. -/
theorem toBilinAlg_ofBilinAlg (x : BilinAlg mul) :
    toBilinAlg mul (ofBilinAlg mul x) = x := rfl

/-- Left-inverse roundtrip `ofBilinAlg mul (toBilinAlg mul u) = u`. -/
theorem ofBilinAlg_toBilinAlg (u : U) : ofBilinAlg mul (toBilinAlg mul u) = u := rfl

/-- Unwrapping a product via `ofBilinAlg` yields `mul`. -/
theorem ofBilinAlg_mul (x y : BilinAlg mul) :
    ofBilinAlg mul (x * y) = mul (ofBilinAlg mul x) (ofBilinAlg mul y) := rfl

@[simp] theorem toBilinAlg_mul (u v : U) :
    toBilinAlg mul (mul u v) = toBilinAlg mul u * toBilinAlg mul v := rfl

/-- Unwrapping a commutator bracket via `ofBilinAlg` yields `commBracket mul`. -/
theorem ofBilinAlg_lie (x y : BilinAlg mul) :
    ofBilinAlg mul ⁅x, y⁆ = commBracket mul (ofBilinAlg mul x) (ofBilinAlg mul y) := rfl

@[simp] theorem toBilinAlg_commBracket (u v : U) :
    toBilinAlg mul (commBracket mul u v) = ⁅toBilinAlg mul u, toBilinAlg mul v⁆ := rfl

/-- A left-symmetric `mul` makes `BilinAlg mul` a Mathlib `LeftPreLieRing`. -/
@[instance_reducible]
def BilinAlg.leftPreLieRing (h : IsLeftSymmetric mul) : LeftPreLieRing (BilinAlg mul) where
  assoc_symm' x y z := by
    ext; simp only [associator_apply, sub_val, mul_val]; exact h x.val y.val z.val

/-- A left-symmetric `mul` makes `BilinAlg mul` a Mathlib `LeftPreLieAlgebra R`. -/
@[instance_reducible] def BilinAlg.leftPreLieAlgebra (h : IsLeftSymmetric mul) :
    @LeftPreLieAlgebra R _ (BilinAlg mul) (BilinAlg.leftPreLieRing h) :=
  @LeftPreLieAlgebra.mk R _ (BilinAlg mul) (BilinAlg.leftPreLieRing h) _ _ _

/-- A Lie-admissible `mul` makes `BilinAlg mul` a Mathlib `LieAdmissibleRing`. -/
@[instance_reducible]
def BilinAlg.lieAdmissibleRing (h : IsLieAdmissible mul) : LieAdmissibleRing (BilinAlg mul) where
  assoc_def x y z := by
    ext
    have hcyc := h x.val y.val z.val
    rw [cyclicSum_commBracket_eq_cyclicSum_algCurvature mul] at hcyc
    simp only [cyclicSum_apply, algCurvature_eq_sub_mulAssociator, mulAssociator_apply] at hcyc
    simp only [add_val, associator_apply, sub_val, mul_val]
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hcyc]; abel)

/-- A Lie-admissible `mul` makes `BilinAlg mul` a Mathlib `LieAdmissibleAlgebra R`. -/
@[instance_reducible] def BilinAlg.lieAdmissibleAlgebra (h : IsLieAdmissible mul) :
    @LieAdmissibleAlgebra R (BilinAlg mul) _ (BilinAlg.lieAdmissibleRing h) :=
  @LieAdmissibleAlgebra.mk R (BilinAlg mul) _ (BilinAlg.lieAdmissibleRing h) _ _ _

/-- An associative `mul` makes `BilinAlg mul` a Mathlib `NonUnitalRing`. -/
@[instance_reducible]
def BilinAlg.nonUnitalRing (h : IsAssociative mul) : NonUnitalRing (BilinAlg mul) where
  mul_assoc x y z := by ext; simp only [mul_val]; exact h x.val y.val z.val
end BilinAlg

section BilinLie
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Type wrapper equipping an `R`-module `L` with an `R`-bilinear bracket
`bracket : L →ₗ[R] L →ₗ[R] L` without introducing a competing multiplication or `Ring.instBracket`
diamond. -/
@[ext] structure BilinLie (bracket : L →ₗ[R] L →ₗ[R] L) where
  /-- Underlying vector in `L`. -/
  val : L

variable {bracket : L →ₗ[R] L →ₗ[R] L}
instance : Zero (BilinLie bracket) := ⟨⟨0⟩⟩

instance : Inhabited (BilinLie bracket) := ⟨0⟩

instance : Add (BilinLie bracket) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (BilinLie bracket) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (BilinLie bracket) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : SMul ℕ (BilinLie bracket) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (BilinLie bracket) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance : SMul R (BilinLie bracket) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance : Bracket (BilinLie bracket) (BilinLie bracket) := ⟨fun x y ↦ ⟨bracket x.val y.val⟩⟩

@[simp, grind =] theorem BilinLie.zero_val : (0 : BilinLie bracket).val = 0 := rfl

@[simp, grind =] theorem BilinLie.add_val (x y : BilinLie bracket) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem BilinLie.neg_val (x : BilinLie bracket) : (-x).val = -x.val := rfl

@[simp, grind =] theorem BilinLie.sub_val (x y : BilinLie bracket) :
    (x - y).val = x.val - y.val := rfl

@[simp] theorem BilinLie.nsmul_val (n : ℕ) (x : BilinLie bracket) : (n • x).val = n • x.val := rfl

@[simp] theorem BilinLie.zsmul_val (z : ℤ) (x : BilinLie bracket) : (z • x).val = z • x.val := rfl

@[simp, grind =] theorem BilinLie.smul_val (r : R) (x : BilinLie bracket) :
    (r • x).val = r • x.val := rfl

@[simp, grind =] theorem BilinLie.lie_val (x y : BilinLie bracket) :
    ⁅x, y⁆.val = bracket x.val y.val := rfl

instance BilinLie.instAddCommGroup : AddCommGroup (BilinLie bracket) where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  nsmul n x := n • x
  nsmul_zero x := by ext; simp
  nsmul_succ n x := by ext; simp [add_smul]
  zsmul z x := z • x
  zsmul_zero' x := by ext; simp
  zsmul_succ' n x := by ext; simp [add_smul]
  zsmul_neg' n x := by ext; simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]

instance BilinLie.instModule : Module R (BilinLie bracket) where
  one_smul x := by ext; simp
  mul_smul r s x := by ext; simp [mul_smul]
  smul_zero r := by ext; simp
  smul_add r x y := by ext; simp
  add_smul r s x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

variable (bracket) in
/-- Canonical `R`-linear equivalence `L ≃ₗ[R] BilinLie bracket`. -/
def toBilinLie : L ≃ₗ[R] BilinLie bracket where
  toFun u := ⟨u⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (bracket) in
/-- Canonical `R`-linear equivalence `BilinLie bracket ≃ₗ[R] L`. -/
def ofBilinLie : BilinLie bracket ≃ₗ[R] L := (toBilinLie bracket).symm

@[simp, grind =] theorem toBilinLie_val (u : L) : (toBilinLie bracket u).val = u := rfl

@[simp, grind =] theorem ofBilinLie_apply (x : BilinLie bracket) : ofBilinLie bracket x = x.val :=
  rfl

/-- Right-inverse roundtrip `toBilinLie bracket (ofBilinLie bracket x) = x`. -/
theorem toBilinLie_ofBilinLie (x : BilinLie bracket) :
    toBilinLie bracket (ofBilinLie bracket x) = x := rfl

/-- Left-inverse roundtrip `ofBilinLie bracket (toBilinLie bracket u) = u`. -/
theorem ofBilinLie_toBilinLie (u : L) : ofBilinLie bracket (toBilinLie bracket u) = u := rfl

/-- Unwrapping a bracket via `ofBilinLie` yields `bracket`. -/
theorem ofBilinLie_lie (x y : BilinLie bracket) :
    ofBilinLie bracket ⁅x, y⁆ = bracket (ofBilinLie bracket x) (ofBilinLie bracket y) := rfl

@[simp] theorem toBilinLie_bracket (u v : L) :
    toBilinLie bracket (bracket u v) = ⁅toBilinLie bracket u, toBilinLie bracket v⁆ := rfl

/-- An alternating `R`-bilinear bracket (`bracket x x = 0`) is skew-symmetric in any
characteristic. -/
theorem bracket_skew_of_self (hself : ∀ x : L, bracket x x = 0) (x y : L) :
    bracket y x = -bracket x y := by
  have h := hself (x + y)
  simp only [map_add, LinearMap.add_apply, hself x, hself y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- For an alternating `R`-bilinear bracket, the cyclic Jacobi identity implies the left Leibniz
identity. -/
theorem bracket_leibniz_of_jacobi (hself : ∀ x : L, bracket x x = 0)
    (hjac : ∀ x y z : L,
      bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0)
    (x y z : L) :
    bracket x (bracket y z) = bracket (bracket x y) z + bracket y (bracket x z) := by
  have hj := hjac x y z
  rw [bracket_skew_of_self hself x z, bracket_skew_of_self hself (bracket x y) z, map_neg] at hj
  exact eq_of_sub_eq_zero (by rw [← hj]; abel)

/-- An `R`-bilinear bracket satisfying `bracket x x = 0` and the Jacobi identity gives a
`LieRing` on `L`. -/
@[instance_reducible]
def lieRingOfBracket (bracket : L →ₗ[R] L →ₗ[R] L) (hself : ∀ x : L, bracket x x = 0)
    (hjac : ∀ x y z : L,
      bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0) :
    LieRing L where
  bracket x y := bracket x y
  add_lie x y z := by simp
  lie_add x y z := by simp
  lie_self x := hself x
  leibniz_lie x y z := bracket_leibniz_of_jacobi hself hjac x y z

/-- Extending `lieRingOfBracket` to a Mathlib `LieAlgebra R L`. -/
@[instance_reducible]
def lieAlgebraOfBracket (bracket : L →ₗ[R] L →ₗ[R] L) (hself : ∀ x : L, bracket x x = 0)
    (hjac : ∀ x y z : L,
      bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0) :
    @LieAlgebra R L _ (lieRingOfBracket bracket hself hjac) :=
  @LieAlgebra.mk R L _ (lieRingOfBracket bracket hself hjac) inferInstance fun r x y ↦ by
    change bracket x (r • y) = r • bracket x y; simp

/-- A `BilinLie bracket` satisfying `bracket x x = 0` and the Jacobi identity is a `LieRing`. -/
@[instance_reducible] def BilinLie.lieRing (hself : ∀ x : L, bracket x x = 0)
    (hjac : ∀ x y z : L,
      bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0) :
    LieRing (BilinLie bracket) where
  add_lie x y z := by ext; simp
  lie_add x y z := by ext; simp
  lie_self x := by ext; simp [hself]
  leibniz_lie x y z := by
    ext; simp only [lie_val, add_val]; exact bracket_leibniz_of_jacobi hself hjac x.val y.val z.val

/-- Extending `BilinLie.lieRing` to a Mathlib `LieAlgebra R (BilinLie bracket)`. -/
@[instance_reducible] def BilinLie.lieAlgebra (hself : ∀ x : L, bracket x x = 0)
    (hjac : ∀ x y z : L,
      bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0) :
    @LieAlgebra R (BilinLie bracket) _ (BilinLie.lieRing hself hjac) :=
  @LieAlgebra.mk R (BilinLie bracket) _ (BilinLie.lieRing hself hjac) BilinLie.instModule
    fun r x y ↦ by ext; simp
end BilinLie
end LinearMap
end Bridges

/-! ### 4. Dual Multiplication Operators and Dual Lie Representation -/

section DualOperators
namespace LinearMap
section SemiringDual
variable {R U : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]
variable (mul : U →ₗ[R] U →ₗ[R] U)

/-- Transpose `L_u^t` of the left multiplication endomorphism `leftMul mul u`. -/
def leftMulTranspose (u : U) : Module.End R (Module.Dual R U) := (leftMul mul u).dualMap

/-- Definitional unfolding of `LinearMap.leftMulTranspose`. -/
theorem leftMulTranspose_def (u : U) : leftMulTranspose mul u = (leftMul mul u).dualMap := rfl

@[simp, grind =] theorem leftMulTranspose_apply_apply (u : U) (α : Module.Dual R U) (v : U) :
    leftMulTranspose mul u α v = α (mul u v) := rfl

@[simp, grind =] theorem leftMulTranspose_zero : leftMulTranspose mul 0 = 0 := by ext α v; simp

@[simp, grind =] theorem leftMulTranspose_add (u₁ u₂ : U) :
    leftMulTranspose mul (u₁ + u₂) = leftMulTranspose mul u₁ + leftMulTranspose mul u₂ := by
  ext α v; simp

@[simp, grind =] theorem leftMulTranspose_smul (r : R) (u : U) :
    leftMulTranspose mul (r • u) = r • leftMulTranspose mul u := by ext α v; simp

/-- Transpose `R_u^t` of the right multiplication endomorphism `rightMul mul u`. -/
def rightMulTranspose (u : U) : Module.End R (Module.Dual R U) := (rightMul mul u).dualMap

/-- Definitional unfolding of `LinearMap.rightMulTranspose`. -/
theorem rightMulTranspose_def (u : U) : rightMulTranspose mul u = (rightMul mul u).dualMap := rfl

@[simp, grind =] theorem rightMulTranspose_apply_apply (u : U) (α : Module.Dual R U) (v : U) :
    rightMulTranspose mul u α v = α (mul v u) := rfl

@[simp, grind =] theorem rightMulTranspose_zero : rightMulTranspose mul 0 = 0 := by ext α v; simp

@[simp, grind =] theorem rightMulTranspose_add (u₁ u₂ : U) :
    rightMulTranspose mul (u₁ + u₂) = rightMulTranspose mul u₁ + rightMulTranspose mul u₂ := by
  ext α v; simp

@[simp, grind =] theorem rightMulTranspose_smul (r : R) (u : U) :
    rightMulTranspose mul (r • u) = r • rightMulTranspose mul u := by ext α v; simp
end SemiringDual

section RingDual
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable (mul : U →ₗ[R] U →ₗ[R] U)

/-- Transpose `ad_u^t` of the commutator adjoint endomorphism `commBracket mul u`. -/
def adTranspose (u : U) : Module.End R (Module.Dual R U) := (commBracket mul u).dualMap

/-- Definitional unfolding of `LinearMap.adTranspose`. -/
theorem adTranspose_def (u : U) : adTranspose mul u = (commBracket mul u).dualMap := rfl

@[simp, grind =] theorem adTranspose_apply_apply (u : U) (α : Module.Dual R U) (v : U) :
    adTranspose mul u α v = α (commBracket mul u v) := rfl

@[simp, grind =] theorem adTranspose_zero : adTranspose mul 0 = 0 := by ext α v; simp

@[simp, grind =] theorem adTranspose_add (u₁ u₂ : U) :
    adTranspose mul (u₁ + u₂) = adTranspose mul u₁ + adTranspose mul u₂ := by ext α v; simp

@[simp, grind =] theorem adTranspose_smul (r : R) (u : U) :
    adTranspose mul (r • u) = r • adTranspose mul u := by ext α v; simp

/-- Identity `ad_u^t = L_u^t - R_u^t`. -/
theorem adTranspose_eq_leftMulTranspose_sub_rightMulTranspose (u : U) :
    adTranspose mul u = leftMulTranspose mul u - rightMulTranspose mul u := by
  ext α v
  simp only [adTranspose_apply_apply, commBracket_apply, map_sub, LinearMap.sub_apply,
    leftMulTranspose_apply_apply, rightMulTranspose_apply_apply]

/-- Dual representation `L_u^* = -(L_u)^t` associated to the left multiplication of an
`R`-bilinear algebra `mul`. -/
def dualLieRepr (u : U) : Module.End R (Module.Dual R U) := -(leftMul mul u).dualMap

/-- Definitional unfolding of `LinearMap.dualLieRepr`. -/
theorem dualLieRepr_def (u : U) : dualLieRepr mul u = -(leftMul mul u).dualMap := rfl

@[simp, grind =] theorem dualLieRepr_apply_apply (u : U) (α : Module.Dual R U) (v : U) :
    dualLieRepr mul u α v = -α (mul u v) := rfl

@[simp, grind =] theorem dualLieRepr_zero : dualLieRepr mul 0 = 0 := by ext α v; simp

@[simp, grind =] theorem dualLieRepr_add (u₁ u₂ : U) :
    dualLieRepr mul (u₁ + u₂) = dualLieRepr mul u₁ + dualLieRepr mul u₂ := by
  ext α v; simp only [dualLieRepr_apply_apply, map_add, LinearMap.add_apply]; abel

@[simp, grind =] theorem dualLieRepr_smul (r : R) (u : U) :
    dualLieRepr mul (r • u) = r • dualLieRepr mul u := by ext α v; simp

/-- Expression `dualLieRepr mul u = -leftMulTranspose mul u`. -/
theorem dualLieRepr_eq_neg_leftMulTranspose (u : U) :
    dualLieRepr mul u = -leftMulTranspose mul u := rfl

variable {mul}

/-- For a left-symmetric product, `dualLieRepr` is a Lie algebra representation:
`L_{[u, v]}^* = [L_u^*, L_v^*]`. -/
theorem IsLeftSymmetric.dualLieRepr_commBracket (h : IsLeftSymmetric mul) (u v : U) :
    dualLieRepr mul (commBracket mul u v) = ⁅dualLieRepr mul u, dualLieRepr mul v⁆ := by
  ext α w
  have hl := congrArg (fun f : Module.End R U ↦ α (f w)) (h.leftMul_commBracket u v)
  simp only [leftMul_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    mul_apply_eq_comp, map_sub] at hl
  simp only [dualLieRepr_apply_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    mul_apply_eq_comp, hl, neg_sub, neg_neg]

/-- Anti-homomorphism law `L_{[u, v]}^t = [L_v^t, L_u^t]` for the untwisted left-multiplication
transpose of a left-symmetric product. -/
theorem IsLeftSymmetric.leftMulTranspose_commBracket (h : IsLeftSymmetric mul) (u v : U) :
    leftMulTranspose mul (commBracket mul u v) =
      ⁅leftMulTranspose mul v, leftMulTranspose mul u⁆ := by
  have hd := h.dualLieRepr_commBracket u v
  simp only [dualLieRepr_eq_neg_leftMulTranspose, neg_lie, lie_neg, neg_neg] at hd
  calc
    leftMulTranspose mul (commBracket mul u v) =
        - -leftMulTranspose mul (commBracket mul u v) := (neg_neg _).symm
    _ = -⁅leftMulTranspose mul u, leftMulTranspose mul v⁆ := by rw [hd]
    _ = ⁅leftMulTranspose mul v, leftMulTranspose mul u⁆ := lie_skew _ _
end RingDual
end LinearMap

section MathlibDualBridges
attribute [local instance 100] LieRing.ofAssociativeRing

variable (R A : Type*) [CommRing R]

/-- Bundled dual Lie representation `A →ₗ⁅R⁆ Module.End R (Module.Dual R A)` sending `a` to
`-(LinearMap.mulLeft R a).dualMap` on a Mathlib `LeftPreLieAlgebra R A`. -/
def LeftPreLieAlgebra.dualLieHom [LeftPreLieRing A] [LeftPreLieAlgebra R A] :
    A →ₗ⁅R⁆ Module.End R (Module.Dual R A) where
  toFun := LinearMap.dualLieRepr (LinearMap.mul R A)
  map_add' _ _ := LinearMap.dualLieRepr_add _ _ _
  map_smul' _ _ := LinearMap.dualLieRepr_smul _ _ _
  map_lie' {x y} := (LeftPreLieAlgebra.isLeftSymmetric_mul).dualLieRepr_commBracket x y

@[simp, grind =]
theorem LeftPreLieAlgebra.dualLieHom_apply_apply [LeftPreLieRing A] [LeftPreLieAlgebra R A]
    (a : A) (α : Module.Dual R A) (b : A) :
    LeftPreLieAlgebra.dualLieHom R A a α b = -α (a * b) := rfl

/-- On any `LieAdmissibleAlgebra R A`, Mathlib's coadjoint endomorphism `LieModule.toEnd R A
(Module.Dual R A) a` equals `-LinearMap.adTranspose (LinearMap.mul R A) a`. -/
theorem LieAdmissibleAlgebra.toEnd_dual_eq_neg_adTranspose [LieAdmissibleRing A]
    [LieAdmissibleAlgebra R A] (a : A) :
    LieModule.toEnd R A (Module.Dual R A) a = -LinearMap.adTranspose (LinearMap.mul R A) a := by
  ext α b
  simp only [LieModule.toEnd_apply_apply, Module.Dual.lie_apply, LinearMap.neg_apply,
    LinearMap.adTranspose_apply_apply, LinearMap.commBracket_mul_apply]
end MathlibDualBridges
end DualOperators

/-! ### 5. Characteristic-Free Separation Witnesses over `[Nontrivial R]` -/

namespace LinearMap
section SeparationWitnesses
variable (R : Type*) [CommRing R]

/-- Two-dimensional bilinear product `(x₁, x₂) · (y₁, y₂) = (0, x₁ * y₂)` on `R × R`, which is
non-abelian, left-symmetric, Lie-admissible, and non-associative over every nontrivial commutative
ring `R`. -/
def nonAssocLeftSymmMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x :=
    { toFun := fun y ↦ (0, x.1 * y.2)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp [mul_add]
      map_smul' := fun r y ↦ by ext <;> simp [mul_left_comm] }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; ext <;> simp [add_mul]
  map_smul' r x := by apply LinearMap.ext; intro y; ext <;> simp [mul_assoc]

@[simp, grind =] theorem nonAssocLeftSymmMul_apply (x y : R × R) :
    nonAssocLeftSymmMul R x y = (0, x.1 * y.2) := rfl

/-- `nonAssocLeftSymmMul R` is left-symmetric over every commutative ring `R`. -/
theorem isLeftSymmetric_nonAssocLeftSymmMul : IsLeftSymmetric (nonAssocLeftSymmMul R) := by
  intro x y z
  ext <;> simp [mulAssociator_apply, mul_left_comm]

/-- `nonAssocLeftSymmMul R` is Lie-admissible over every commutative ring `R`. -/
theorem isLieAdmissible_nonAssocLeftSymmMul : IsLieAdmissible (nonAssocLeftSymmMul R) :=
  (isLeftSymmetric_nonAssocLeftSymmMul R).isLieAdmissible

/-- Over any nontrivial commutative ring `R`, `nonAssocLeftSymmMul R` is non-associative. -/
theorem not_isAssociative_nonAssocLeftSymmMul [Nontrivial R] :
    ¬ IsAssociative (nonAssocLeftSymmMul R) := by
  intro h
  have heq := congrArg Prod.snd (h (1, 0) (1, 0) (0, 1))
  simp only [nonAssocLeftSymmMul_apply, mul_one, mul_zero] at heq
  exact zero_ne_one heq

/-- Over any nontrivial commutative ring `R`, `nonAssocLeftSymmMul R` has nonzero commutator. -/
theorem exists_commBracket_ne_zero_nonAssocLeftSymmMul [Nontrivial R] :
    ∃ u v : R × R, commBracket (nonAssocLeftSymmMul R) u v ≠ 0 := by
  refine ⟨(1, 0), (0, 1), fun h ↦ ?_⟩
  have heq := congrArg Prod.snd h
  simp only [commBracket_apply, nonAssocLeftSymmMul_apply, Prod.snd_sub, one_mul, mul_zero,
    sub_zero, Prod.snd_zero] at heq
  exact one_ne_zero heq

/-- Two-dimensional commutative bilinear product `(x₁, x₂) · (y₁, y₂) = (x₁ * y₂ + x₂ * y₁,
x₁ * y₁)` on `R × R`, which is Lie-admissible (abelian) yet fails left-symmetry over every
nontrivial commutative ring `R`. -/
def commNonLeftSymmMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x :=
    { toFun := fun y ↦ (x.1 * y.2 + x.2 * y.1, x.1 * y.1)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp <;> ring
      map_smul' := fun r y ↦ by ext <;> simp <;> ring }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; ext <;> simp <;> ring
  map_smul' r x := by apply LinearMap.ext; intro y; ext <;> simp <;> ring

@[simp, grind =] theorem commNonLeftSymmMul_apply (x y : R × R) :
    commNonLeftSymmMul R x y = (x.1 * y.2 + x.2 * y.1, x.1 * y.1) := rfl

/-- `commNonLeftSymmMul R` has identically zero commutator bracket and is Lie-admissible. -/
theorem isLieAdmissible_commNonLeftSymmMul : IsLieAdmissible (commNonLeftSymmMul R) := by
  have hcomm : ∀ x y : R × R, commBracket (commNonLeftSymmMul R) x y = 0 := by
    intro x y; ext <;> simp [commBracket_apply] <;> ring
  intro u v w; simp [cyclicSum_apply, hcomm]

/-- Over any nontrivial commutative ring `R`, `commNonLeftSymmMul R` is not left-symmetric. -/
theorem not_isLeftSymmetric_commNonLeftSymmMul [Nontrivial R] :
    ¬ IsLeftSymmetric (commNonLeftSymmMul R) := by
  intro h
  have hass := congrArg Prod.snd (h (0, 1) (1, 0) (1, 0))
  simp only [mulAssociator_apply, commNonLeftSymmMul_apply, Prod.snd_sub, zero_mul, one_mul,
    mul_zero, add_zero, zero_add, sub_zero, sub_self] at hass
  exact one_ne_zero hass

/-- Three-dimensional bilinear product on `Fin 3 → R` with nonzero entries `e₁ · e₂ = e₀` and
`e₀ · e₁ = e₁`, failing Lie-admissibility (and left-symmetry) over every nontrivial commutative
ring `R`. -/
def nonLieAdmissibleMul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => x 1 * y 2 | 1 => x 0 * y 1 | 2 => 0
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_add' x₁ x₂ := by ext y i; fin_cases i <;> simp [add_mul]
  map_smul' r x := by ext y i; fin_cases i <;> simp [mul_assoc]

@[simp, grind =] theorem nonLieAdmissibleMul_apply (x y : Fin 3 → R) (i : Fin 3) :
    nonLieAdmissibleMul R x y i = match i with | 0 => x 1 * y 2 | 1 => x 0 * y 1 | 2 => 0 := rfl

/-- Over any nontrivial commutative ring `R`, `nonLieAdmissibleMul R` fails Lie-admissibility. -/
theorem not_isLieAdmissible_nonLieAdmissibleMul [Nontrivial R] :
    ¬ IsLieAdmissible (nonLieAdmissibleMul R) := by
  intro h
  let e₀ : Fin 3 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → R := fun i ↦ if i = 1 then 1 else 0
  let e₂ : Fin 3 → R := fun i ↦ if i = 2 then 1 else 0
  have hj := congrFun (h e₀ e₁ e₂) 0
  simp only [cyclicSum_apply, commBracket_apply, nonLieAdmissibleMul_apply,
    Pi.add_apply, Pi.sub_apply, Pi.zero_apply, e₀, e₁, e₂] at hj
  norm_num at hj

/-- Over any nontrivial commutative ring `R`, `nonLieAdmissibleMul R` is not left-symmetric. -/
theorem not_isLeftSymmetric_nonLieAdmissibleMul [Nontrivial R] :
    ¬ IsLeftSymmetric (nonLieAdmissibleMul R) :=
  fun h ↦ not_isLieAdmissible_nonLieAdmissibleMul R h.isLieAdmissible
end SeparationWitnesses
end LinearMap
