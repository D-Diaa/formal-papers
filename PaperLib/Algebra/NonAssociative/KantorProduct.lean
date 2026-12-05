module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.Tortkara
public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.NonAssoc.PreLie.Basic
public import Mathlib.Algebra.Star.Basic

/-!
# Kantor Product of Bilinear Multiplications and Kantor Square Algebras

For an `R`-module `A` and an element `u : A`, the (left) *Kantor product* of two `R`-bilinear
multiplications `μ, ν : A →ₗ[R] A →ₗ[R] A` is the `R`-bilinear multiplication
`⟦μ, ν⟧_u(x, y) = μ(u, ν(x, y)) - ν(μ(u, x), y) - ν(x, μ(u, y))` (I. L. Kantor, 1972, 1990).
Specializing `μ = ν` to the multiplication of a non-unital non-associative ring or algebra `A`
produces the *Kantor square* `x *_{u} y = u * (x * y) - (u * x) * y - x * (u * y)` and the
derived algebra `NonAssocRing.KantorSquare u`.

## Main declarations

- `LinearMap.kantorProduct`, `LinearMap.kantorSquare`: `R`-bilinear Kantor product and Kantor
  square of bilinear multiplications on an `R`-module, with symmetry, anticommutativity,
  skew-symmetry, and equivariance lemmas (`LinearMap.kantorProduct_symm_of_symm`,
  `LinearMap.kantorProduct_anticomm_of_anticomm`, `LinearMap.kantorProduct_skew_of_skew`).
- `NonAssocRing.kantorSquareMul`, `NonAssocRing.KantorSquare`, `NonAssocRing.toKantorSquare`,
  `NonAssocRing.ofKantorSquare`: the ring-level Kantor square multiplication and the derived
  non-unital non-associative algebra `KantorSquare u` with `NonUnitalNonAssocRing`, `Module R`,
  `IsScalarTower`, and `SMulCommClass` instances.
- `NonUnitalAlgHom.map_kantorSquareMul`, `NonUnitalAlgEquiv.kantorSquare`: functoriality of the
  Kantor square under non-unital algebra homomorphisms and equivalences.
- `NonAssocRing.KantorSquare.derivedSeries_one_map_le`,
  `NonAssocRing.KantorSquare.derivedSeries_two_eq_bot`,
  `NonAssocRing.KantorSquare.isSolvable_of_derivedSeries_two`:
  preservation of `NonAssocAlgebra.derivedSeries` index at most `2` (metabelianity) under the
  Kantor square.
- `NonAssocRing.KantorSquare.mem_nucleus`, `NonAssocRing.KantorSquare.star_kantorSquareMul`:
  preservation of nucleus membership when `u` lies in the nucleus and preservation of central
  self-adjoint involutions.
-/

public section

universe u v w

/-! ### 1. Bilinear Kantor product on modules -/

namespace LinearMap

section BilinearKantor

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- The (left) *Kantor product* `⟦μ, ν⟧_u` of two `R`-bilinear multiplications `μ, ν` on `A`
with respect to a fixed element `u : A`, given by
`⟦μ, ν⟧_u(x, y) = μ(u, ν(x, y)) - ν(μ(u, x), y) - ν(x, μ(u, y))`. -/
def kantorProduct (u : A) (μ ν : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ μ u (ν x y) - ν (μ u x) y - ν x (μ u y))
    (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply]; module)
    (fun x y₁ y₂ ↦ by simp only [map_add]; abel)
    (fun r x y ↦ by simp only [map_smul]; module)

/-- The *Kantor square* `⟦μ, μ⟧_u` of an `R`-bilinear multiplication `μ` with respect to `u`. -/
def kantorSquare (u : A) (μ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  kantorProduct u μ μ

theorem kantorProduct_def (u : A) (μ ν : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct u μ ν =
      LinearMap.mk₂ R (fun x y ↦ μ u (ν x y) - ν (μ u x) y - ν x (μ u y))
        (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply]; module)
        (fun x y₁ y₂ ↦ by simp only [map_add]; abel)
        (fun r x y ↦ by simp only [map_smul]; module) := by
  rfl

@[simp, grind =]
theorem kantorProduct_apply (u : A) (μ ν : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    kantorProduct u μ ν x y = μ u (ν x y) - ν (μ u x) y - ν x (μ u y) := by
  rfl

theorem kantorSquare_def (u : A) (μ : A →ₗ[R] A →ₗ[R] A) :
    kantorSquare u μ = kantorProduct u μ μ := by
  rfl

@[simp, grind =]
theorem kantorSquare_apply (u : A) (μ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    kantorSquare u μ x y = μ u (μ x y) - μ (μ u x) y - μ x (μ u y) :=
  kantorProduct_apply u μ μ x y

@[simp]
theorem kantorProduct_zero_left (μ ν : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct (0 : A) μ ν = 0 := by
  ext x y; simp

@[simp]
theorem kantorProduct_zero_op_left (u : A) (ν : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct u 0 ν = 0 := by
  ext x y; simp

@[simp]
theorem kantorProduct_zero_op_right (u : A) (μ : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct u μ 0 = 0 := by
  ext x y; simp

theorem kantorProduct_add_left (u₁ u₂ : A) (μ ν : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct (u₁ + u₂) μ ν = kantorProduct u₁ μ ν + kantorProduct u₂ μ ν := by
  ext x y
  simp only [kantorProduct_apply, LinearMap.add_apply, map_add]
  abel

theorem kantorProduct_smul_left (r : R) (u : A) (μ ν : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct (r • u) μ ν = r • kantorProduct u μ ν := by
  ext x y
  simp only [kantorProduct_apply, LinearMap.smul_apply, map_smul]
  module

theorem kantorProduct_add_op_left (u : A) (μ₁ μ₂ ν : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct u (μ₁ + μ₂) ν = kantorProduct u μ₁ ν + kantorProduct u μ₂ ν := by
  ext x y
  simp only [kantorProduct_apply, LinearMap.add_apply, map_add]
  abel

theorem kantorProduct_add_op_right (u : A) (μ ν₁ ν₂ : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct u μ (ν₁ + ν₂) = kantorProduct u μ ν₁ + kantorProduct u μ ν₂ := by
  ext x y
  simp only [kantorProduct_apply, LinearMap.add_apply, map_add]
  abel

theorem kantorProduct_smul_op_left (r : R) (u : A) (μ ν : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct u (r • μ) ν = r • kantorProduct u μ ν := by
  ext x y
  simp only [kantorProduct_apply, LinearMap.smul_apply, map_smul]
  module

theorem kantorProduct_smul_op_right (r : R) (u : A) (μ ν : A →ₗ[R] A →ₗ[R] A) :
    kantorProduct u μ (r • ν) = r • kantorProduct u μ ν := by
  ext x y
  simp only [kantorProduct_apply, LinearMap.smul_apply, map_smul]
  module

/-- If `ν` is symmetric, then `kantorProduct u μ ν` is symmetric for any `μ` and `u`. -/
theorem kantorProduct_symm_of_symm {u : A} {μ ν : A →ₗ[R] A →ₗ[R] A}
    (hν : ∀ x y : A, ν x y = ν y x) (x y : A) :
    kantorProduct u μ ν x y = kantorProduct u μ ν y x := by
  simp only [kantorProduct_apply]
  rw [hν x y, hν (μ u x) y, hν x (μ u y)]
  abel

/-- If `ν` is anticommutative (`ν x x = 0`), then `kantorProduct u μ ν` is anticommutative. -/
theorem kantorProduct_anticomm_of_anticomm {u : A} {μ ν : A →ₗ[R] A →ₗ[R] A}
    (hν : ∀ x : A, ν x x = 0) (x : A) :
    kantorProduct u μ ν x x = 0 := by
  simp only [kantorProduct_apply, hν x, map_zero, zero_sub]
  have hdiag := hν (x + μ u x)
  simp only [map_add, LinearMap.add_apply, hν x, hν (μ u x), zero_add, add_zero] at hdiag
  calc
    -(ν (μ u x) x) - ν x (μ u x) = -(ν (μ u x) x + ν x (μ u x)) := by abel
    _ = -0 := by rw [hdiag]
    _ = 0 := neg_zero

/-- If `ν` is skew-symmetric (`ν x y = -ν y x`), then `kantorProduct u μ ν` is skew-symmetric. -/
theorem kantorProduct_skew_of_skew {u : A} {μ ν : A →ₗ[R] A →ₗ[R] A}
    (hν : ∀ x y : A, ν x y = -ν y x) (x y : A) :
    kantorProduct u μ ν x y = -kantorProduct u μ ν y x := by
  simp only [kantorProduct_apply]
  rw [hν x y, hν (μ u x) y, hν x (μ u y), map_neg]
  abel

end BilinearKantor

end LinearMap

/-! ### 2. Ring-level Kantor square and derived algebra `KantorSquare u` -/

namespace NonAssocRing

section KantorSquareDef

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- The ring-level Kantor square multiplication
`x *_{u} y = u * (x * y) - (u * x) * y - x * (u * y)` on a non-unital non-associative ring. -/
def kantorSquareMul (u x y : A) : A :=
  u * (x * y) - (u * x) * y - x * (u * y)

theorem kantorSquareMul_def (u : A) :
    kantorSquareMul u = fun x y ↦ u * (x * y) - (u * x) * y - x * (u * y) := by
  rfl

@[simp, grind =]
theorem kantorSquareMul_apply (u x y : A) :
    kantorSquareMul u x y = u * (x * y) - (u * x) * y - x * (u * y) := by
  rfl

theorem kantorSquareMul_zero_param (x y : A) : kantorSquareMul (0 : A) x y = 0 := by
  simp [kantorSquareMul]

theorem kantorSquareMul_zero_left (u y : A) : kantorSquareMul u 0 y = 0 := by
  simp [kantorSquareMul]

theorem kantorSquareMul_zero_right (u x : A) : kantorSquareMul u x 0 = 0 := by
  simp [kantorSquareMul]

theorem kantorSquareMul_add_left (u x₁ x₂ y : A) :
    kantorSquareMul u (x₁ + x₂) y = kantorSquareMul u x₁ y + kantorSquareMul u x₂ y := by
  simp only [kantorSquareMul, add_mul, mul_add]; abel

theorem kantorSquareMul_add_right (u x y₁ y₂ : A) :
    kantorSquareMul u x (y₁ + y₂) = kantorSquareMul u x y₁ + kantorSquareMul u x y₂ := by
  simp only [kantorSquareMul, mul_add]; abel

theorem kantorSquareMul_neg_left (u x y : A) :
    kantorSquareMul u (-x) y = -kantorSquareMul u x y := by
  simp only [kantorSquareMul, neg_mul, mul_neg]; abel

theorem kantorSquareMul_neg_right (u x y : A) :
    kantorSquareMul u x (-y) = -kantorSquareMul u x y := by
  simp only [kantorSquareMul, mul_neg]; abel

theorem kantorSquareMul_sub_left (u x₁ x₂ y : A) :
    kantorSquareMul u (x₁ - x₂) y = kantorSquareMul u x₁ y - kantorSquareMul u x₂ y := by
  rw [sub_eq_add_neg, kantorSquareMul_add_left, kantorSquareMul_neg_left, ← sub_eq_add_neg]

theorem kantorSquareMul_sub_right (u x y₁ y₂ : A) :
    kantorSquareMul u x (y₁ - y₂) = kantorSquareMul u x y₁ - kantorSquareMul u x y₂ := by
  rw [sub_eq_add_neg, kantorSquareMul_add_right, kantorSquareMul_neg_right, ← sub_eq_add_neg]

theorem kantorSquareMul_smul_left {R : Type*} [Semiring R] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (u : A) (r : R) (x y : A) :
    kantorSquareMul u (r • x) y = r • kantorSquareMul u x y := by
  simp only [kantorSquareMul, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem kantorSquareMul_smul_right {R : Type*} [Semiring R] [Module R A]
    [SMulCommClass R A A] (u : A) (r : R) (x y : A) :
    kantorSquareMul u x (r • y) = r • kantorSquareMul u x y := by
  simp only [kantorSquareMul, mul_smul_comm, smul_sub]

/-- In an associative ring, `kantorSquareMul u x y = -(x * u) * y`. -/
theorem kantorSquareMul_of_associative {A : Type*} [NonUnitalRing A] (u x y : A) :
    kantorSquareMul u x y = -(x * u) * y := by
  simp only [kantorSquareMul_apply, mul_assoc, neg_mul]
  abel

/-- In a Lie-identity algebra (`IsLieAlg A`), the Kantor square vanishes identically. -/
theorem kantorSquareMul_of_isLieAlg (h : NonAssocAlg.IsLieAlg A) (u x y : A) :
    kantorSquareMul u x y = 0 := by
  rcases (NonAssocAlg.isLieAlg_iff A).mp h with ⟨hanti, hjac⟩
  have hskew : ∀ a b : A, a * b = -(b * a) := fun a b ↦ by
    have h0 := hanti (a + b)
    rw [add_mul, mul_add, mul_add, hanti a, hanti b, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hj := hjac u x y
  simp only [NonAssocAlg.algJacobian_apply] at hj
  have h1 : (x * y) * u = -(u * (x * y)) := hskew (x * y) u
  have h2 : (y * u) * x = x * (u * y) := by
    rw [hskew y u, neg_mul, hskew (u * y) x, neg_neg]
  rw [h1, h2] at hj
  calc
    kantorSquareMul u x y
      = u * (x * y) - (u * x) * y - x * (u * y) := rfl
    _ = -((u * x) * y + -(u * (x * y)) + x * (u * y)) := by abel
    _ = -0 := by rw [hj]
    _ = 0 := neg_zero

/-- In a left pre-Lie (left-symmetric) ring, `kantorSquareMul u x y = -((x * u) * y)`. -/
theorem kantorSquareMul_of_leftPreLieRing {A : Type*} [LeftPreLieRing A] (u x y : A) :
    kantorSquareMul u x y = -((x * u) * y) := by
  have hassoc := LeftPreLieRing.assoc_symm u x y
  simp only [associator_apply] at hassoc
  calc
    kantorSquareMul u x y
      = -((u * x) * y - u * (x * y)) - x * (u * y) := by simp only [kantorSquareMul]; abel
    _ = -((x * u) * y - x * (u * y)) - x * (u * y) := by rw [hassoc]
    _ = -((x * u) * y) := by abel

end KantorSquareDef

/-- Type synonym carrying the Kantor square multiplication `x *_{u} y` on `A` for a fixed
`u : A`. -/
structure KantorSquare {A : Type*} (u : A) where
  /-- Construct an element of `KantorSquare u` from `A`. -/
  ofVal ::
  /-- Extract the underlying element of `A`. -/
  val : A

namespace KantorSquare

section Instances

variable {A : Type*} {u : A}

@[ext]
theorem ext {x y : KantorSquare u} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

@[simp]
theorem val_ofVal (x : A) : (ofVal x : KantorSquare u).val = x := rfl

@[simp]
theorem ofVal_val (x : KantorSquare u) : ofVal x.val = x := rfl

instance [Zero A] : Zero (KantorSquare u) := ⟨ofVal 0⟩

instance [Inhabited A] : Inhabited (KantorSquare u) := ⟨ofVal default⟩

instance [Add A] : Add (KantorSquare u) := ⟨fun x y ↦ ofVal (x.val + y.val)⟩

instance [Neg A] : Neg (KantorSquare u) := ⟨fun x ↦ ofVal (-x.val)⟩

instance [Sub A] : Sub (KantorSquare u) := ⟨fun x y ↦ ofVal (x.val - y.val)⟩

instance {S : Type*} [SMul S A] : SMul S (KantorSquare u) := ⟨fun r x ↦ ofVal (r • x.val)⟩

instance [NonUnitalNonAssocRing A] : Mul (KantorSquare u) :=
  ⟨fun x y ↦ ofVal (kantorSquareMul u x.val y.val)⟩

@[simp] theorem zero_val [Zero A] : (0 : KantorSquare u).val = 0 := rfl

@[simp] theorem add_val [Add A] (x y : KantorSquare u) : (x + y).val = x.val + y.val := rfl

@[simp] theorem neg_val [Neg A] (x : KantorSquare u) : (-x).val = -x.val := rfl

@[simp] theorem sub_val [Sub A] (x y : KantorSquare u) : (x - y).val = x.val - y.val := rfl

@[simp] theorem smul_val {S : Type*} [SMul S A] (r : S) (x : KantorSquare u) :
    (r • x).val = r • x.val := rfl

@[simp] theorem mul_val [NonUnitalNonAssocRing A] (x y : KantorSquare u) :
    (x * y).val = kantorSquareMul u x.val y.val := rfl

instance [Nontrivial A] : Nontrivial (KantorSquare u) :=
  ⟨by
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    exact ⟨ofVal a, ofVal b, fun h ↦ hab (congrArg val h)⟩⟩

instance instAddCommGroup [AddCommGroup A] : AddCommGroup (KantorSquare u) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul n a := ofVal (n • a.val)
  nsmul_zero a := ext (zero_nsmul a.val)
  nsmul_succ n a := ext (succ_nsmul a.val n)
  neg_add_cancel a := ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  zsmul z a := ofVal (z • a.val)
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.val)
  add_comm a b := ext (add_comm a.val b.val)

instance instModule {R : Type*} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (KantorSquare u) where
  one_smul a := ext (one_smul R a.val)
  mul_smul r s a := ext (mul_smul r s a.val)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.val b.val)
  add_smul r s a := ext (add_smul r s a.val)
  zero_smul a := ext (zero_smul R a.val)

instance instNonUnitalNonAssocRing [NonUnitalNonAssocRing A] :
    NonUnitalNonAssocRing (KantorSquare u) where
  left_distrib a b c := ext (kantorSquareMul_add_right u a.val b.val c.val)
  right_distrib a b c := ext (kantorSquareMul_add_left u a.val b.val c.val)
  zero_mul a := ext (kantorSquareMul_zero_left u a.val)
  mul_zero a := ext (kantorSquareMul_zero_right u a.val)

instance instIsScalarTower {R : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    IsScalarTower R (KantorSquare u) (KantorSquare u) where
  smul_assoc r a b := ext (kantorSquareMul_smul_left u r a.val b.val)

instance instSMulCommClass {R : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] :
    SMulCommClass R (KantorSquare u) (KantorSquare u) where
  smul_comm r a b := ext (kantorSquareMul_smul_right u r a.val b.val).symm

/-- If `A` is commutative, then `KantorSquare u` is commutative. -/
instance instCommMagma [NonUnitalNonAssocCommRing A] : CommMagma (KantorSquare u) where
  mul_comm a b := by
    ext
    simp only [mul_val, kantorSquareMul_apply]
    rw [mul_comm a.val b.val, mul_comm (u * a.val) b.val, mul_comm a.val (u * b.val)]
    abel

/-- If `A` is anticommutative (`∀ x : A, x * x = 0`), then `KantorSquare u` is anticommutative. -/
theorem isAnticommutativeMul [NonUnitalNonAssocRing A] (h : NonAssocAlg.IsAnticommutativeMul A) :
    NonAssocAlg.IsAnticommutativeMul (KantorSquare u) := by
  intro x
  ext
  simp only [mul_val, zero_val, kantorSquareMul_apply, h x.val, mul_zero, zero_sub]
  have hdiag := h (x.val + u * x.val)
  rw [add_mul, mul_add, mul_add, h x.val, h (u * x.val), zero_add, add_zero] at hdiag
  calc
    -(u * x.val * x.val) - x.val * (u * x.val)
      = -(x.val * (u * x.val) + u * x.val * x.val) := by abel
    _ = -0 := by rw [hdiag]
    _ = 0 := neg_zero

end Instances

end KantorSquare

/-- Linear equivalence from `A` to `KantorSquare u`. -/
def toKantorSquare {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A] (u : A) :
    A ≃ₗ[R] KantorSquare u where
  toFun := KantorSquare.ofVal
  invFun := KantorSquare.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence from `KantorSquare u` to `A`. -/
def ofKantorSquare {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A] (u : A) :
    KantorSquare u ≃ₗ[R] A :=
  (toKantorSquare u).symm

@[simp] theorem toKantorSquare_apply {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]
    (u x : A) : toKantorSquare (R := R) u x = KantorSquare.ofVal x := by rfl

@[simp] theorem ofKantorSquare_apply {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]
    (u : A) (x : KantorSquare u) : ofKantorSquare (R := R) u x = x.val := by rfl

end NonAssocRing

/-! ### 3. Functoriality under algebra homomorphisms and equivalences -/

section Functoriality

/-- Any non-unital algebra homomorphism preserves the Kantor square multiplication. -/
theorem NonUnitalAlgHom.map_kantorSquareMul {R A B : Type*} [Monoid R]
    [NonUnitalNonAssocRing A] [DistribMulAction R A]
    [NonUnitalNonAssocRing B] [DistribMulAction R B]
    (f : A →ₙₐ[R] B) (u x y : A) :
    f (NonAssocRing.kantorSquareMul u x y) = NonAssocRing.kantorSquareMul (f u) (f x) (f y) := by
  simp only [NonAssocRing.kantorSquareMul_apply, map_sub, map_mul]

/-- Any non-unital algebra equivalence `e : A ≃ₙₐ[R] B` induces an equivalence between
`KantorSquare u` and `KantorSquare (e u)`. -/
def NonUnitalAlgEquiv.kantorSquare {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocRing A] [Module R A] [NonUnitalNonAssocRing B] [Module R B]
    (e : A ≃ₙₐ[R] B) (u : A) :
    (NonAssocRing.KantorSquare u) ≃ₙₐ[R] (NonAssocRing.KantorSquare (e u)) where
  toFun x := .ofVal (e x.val)
  invFun y := .ofVal (e.symm y.val)
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by
    ext
    simp only [NonAssocRing.KantorSquare.mul_val, NonAssocRing.kantorSquareMul_apply,
      map_sub, map_mul]
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

@[simp]
theorem NonUnitalAlgEquiv.kantorSquare_apply {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocRing A] [Module R A] [NonUnitalNonAssocRing B] [Module R B]
    (e : A ≃ₙₐ[R] B) (u : A) (x : NonAssocRing.KantorSquare u) :
    NonUnitalAlgEquiv.kantorSquare e u x = NonAssocRing.KantorSquare.ofVal (e x.val) := by rfl

end Functoriality

/-! ### 4. Derived series, nucleus, and involution -/

namespace NonAssocRing.KantorSquare

section SolvableNucleusStar

/-- The first derived submodule `D^1(KantorSquare u)` maps into `D^1(A)`. -/
theorem derivedSeries_one_map_le {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (u : A) :
    (NonAssocAlgebra.derivedSeries R (KantorSquare u) 1).map
      (ofKantorSquare (R := R) u : KantorSquare u →ₗ[R] A) ≤
      NonAssocAlgebra.derivedSeries R A 1 := by
  rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_zero,
    NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_zero,
    Submodule.map_le_iff_le_comap, NonAssocAlgebra.mulSubmodule_le_iff]
  intro x _ y _
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, ofKantorSquare_apply, mul_val,
    kantorSquareMul_apply]
  have h1 : u * (x.val * y.val) ∈ NonAssocAlgebra.mulSubmodule R (⊤ : Submodule R A) ⊤ :=
    NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  have h2 : (u * x.val) * y.val ∈ NonAssocAlgebra.mulSubmodule R (⊤ : Submodule R A) ⊤ :=
    NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  have h3 : x.val * (u * y.val) ∈ NonAssocAlgebra.mulSubmodule R (⊤ : Submodule R A) ⊤ :=
    NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3

/-- If `A` is metabelian (`NonAssocAlgebra.derivedSeries R A 2 = ⊥`), then `KantorSquare u` is
also metabelian. -/
theorem derivedSeries_two_eq_bot {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (u : A) (hs : NonAssocAlgebra.derivedSeries R A 2 = ⊥) :
    NonAssocAlgebra.derivedSeries R (KantorSquare u) 2 = ⊥ := by
  rw [NonAssocAlgebra.derivedSeries_succ, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro x hx y hy
  rw [Submodule.mem_bot]
  ext
  rw [zero_val, mul_val, kantorSquareMul_apply]
  have hx1 : x.val ∈ NonAssocAlgebra.derivedSeries R A 1 :=
    derivedSeries_one_map_le u (Submodule.mem_map_of_mem hx)
  have hy1 : y.val ∈ NonAssocAlgebra.derivedSeries R A 1 :=
    derivedSeries_one_map_le u (Submodule.mem_map_of_mem hy)
  have hxy2 : x.val * y.val ∈ NonAssocAlgebra.derivedSeries R A 2 :=
    NonAssocAlgebra.mul_mem_mulSubmodule hx1 hy1
  have hux1 : u * x.val ∈ NonAssocAlgebra.derivedSeries R A 1 :=
    NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  have huy1 : u * y.val ∈ NonAssocAlgebra.derivedSeries R A 1 :=
    NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  have huxy2 : (u * x.val) * y.val ∈ NonAssocAlgebra.derivedSeries R A 2 :=
    NonAssocAlgebra.mul_mem_mulSubmodule hux1 hy1
  have hxuy2 : x.val * (u * y.val) ∈ NonAssocAlgebra.derivedSeries R A 2 :=
    NonAssocAlgebra.mul_mem_mulSubmodule hx1 huy1
  rw [hs, Submodule.mem_bot] at hxy2 huxy2 hxuy2
  rw [hxy2, huxy2, hxuy2, mul_zero, sub_zero, sub_zero]

/-- If `A` is metabelian (`NonAssocAlgebra.derivedSeries R A 2 = ⊥`), then `KantorSquare u` is
solvable. -/
theorem isSolvable_of_derivedSeries_two {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (u : A) (hs : NonAssocAlgebra.derivedSeries R A 2 = ⊥) :
    NonAssocAlgebra.IsSolvable R (KantorSquare u) :=
  ⟨2, derivedSeries_two_eq_bot u hs⟩

/-- If `n` and `u` lie in the nucleus of `A`, then `ofVal n` lies in the nucleus of
`KantorSquare u`. -/
theorem mem_nucleus {A : Type*} [NonUnitalNonAssocRing A] {n u : A}
    (hn : n ∈ NonAssocRing.nucleus A) (hu : u ∈ NonAssocRing.nucleus A) :
    (ofVal n : KantorSquare u) ∈ NonAssocRing.nucleus (KantorSquare u) := by
  rw [NonAssocRing.mem_nucleus_iff, NonAssocRing.mem_leftNucleus_iff_mul_assoc,
    NonAssocRing.mem_middleNucleus_iff_mul_assoc,
    NonAssocRing.mem_rightNucleus_iff_mul_assoc] at hn hu ⊢
  rcases hn with ⟨hnL, hnM, hnR⟩
  rcases hu with ⟨huL, huM, huR⟩
  have hmul : ∀ x y : A, kantorSquareMul u x y = -((x * u) * y) := by
    intro x y
    calc
      kantorSquareMul u x y
        = u * (x * y) - (u * x) * y - x * (u * y) := rfl
      _ = (u * x) * y - (u * x) * y - (x * u) * y := by rw [huL x y, huM x y]
      _ = -((x * u) * y) := by abel
  refine ⟨fun y z ↦ ?_, fun x z ↦ ?_, fun x y ↦ ?_⟩
  · ext
    simp only [mul_val, hmul, neg_mul, mul_neg, neg_neg]
    calc
      ((n * u) * y.val) * u * z.val
        = (n * (u * y.val)) * u * z.val := by rw [hnL u y.val]
      _ = (n * ((u * y.val) * u)) * z.val := by rw [hnL (u * y.val) u]
      _ = n * (((u * y.val) * u) * z.val) := hnL _ z.val
      _ = n * ((u * (y.val * u)) * z.val) := by rw [huL y.val u]
      _ = n * (u * ((y.val * u) * z.val)) := by rw [huL (y.val * u) z.val]
      _ = (n * u) * ((y.val * u) * z.val) := (hnL u _).symm
  · ext
    simp only [mul_val, hmul, neg_mul, mul_neg, neg_neg]
    calc
      ((x.val * u) * n) * u * z.val
        = ((x.val * u) * n) * (u * z.val) := huM ((x.val * u) * n) z.val
      _ = (x.val * u) * (n * (u * z.val)) := hnM (x.val * u) (u * z.val)
      _ = (x.val * u) * ((n * u) * z.val) := by rw [← hnL u z.val]
  · ext
    simp only [mul_val, hmul, neg_mul, mul_neg, neg_neg]
    calc
      ((x.val * u) * y.val) * u * n
        = ((x.val * u) * (y.val * u)) * n := by rw [huR (x.val * u) y.val]
      _ = (x.val * u) * ((y.val * u) * n) := hnR (x.val * u) (y.val * u)

/-- If `u` is self-adjoint and central in `A`, then `star` induces an anti-multiplicative
involution on `KantorSquare u`. -/
theorem star_kantorSquareMul {A : Type*} [NonUnitalNonAssocRing A] [StarRing A] {u : A}
    (hstar : star u = u) (hcomm : ∀ x : A, u * x = x * u) (x y : A) :
    star (kantorSquareMul u x y) = kantorSquareMul u (star y) (star x) := by
  simp only [kantorSquareMul_apply, star_sub, star_mul, hstar]
  rw [hcomm (star y * star x), hcomm (star x), hcomm (star y)]
  abel

/-! ### 5. Base-case witnesses -/

/-- On the commutator ring of any Lie ring `L`, `KantorSquare u` has zero multiplication. -/
theorem mul_eq_zero_commutatorRing {L : Type*} [LieRing L] (u : CommutatorRing L)
    (x y : KantorSquare u) : x * y = 0 := by
  ext
  exact kantorSquareMul_of_isLieAlg (NonAssocAlg.isLieAlg_commutatorRing L) u x.val y.val

/-- Over any nontrivial ring `R`, the Kantor square on `R` with respect to `1` is nonzero
(`1 *_{1} 1 = -1`). -/
theorem exists_mul_ne_zero_ring {R : Type*} [Ring R] [Nontrivial R] :
    ∃ (u : R) (x y : KantorSquare u), x * y ≠ 0 := by
  refine ⟨1, ofVal 1, ofVal 1, fun h ↦ ?_⟩
  have hval := congrArg KantorSquare.val h
  simp only [mul_val, zero_val, kantorSquareMul_apply, mul_one, sub_self, zero_sub,
    neg_eq_zero, one_ne_zero] at hval

end SolvableNucleusStar

end NonAssocRing.KantorSquare
