module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.RingTheory.Derivation.Bimodule

/-!
# Lie Algebra, Star-Involution, and Inner Derivations for Bimodule Derivations

This module equips `TauCeti.BimoduleDerivation k A M`
(from `TauCeti.RingTheory.Derivation.Bimodule`) with its additive, module, Lie algebra, and
star-involution structures, defines inner bimodule derivations, and proves that every derivation
of `Matrix N N R` is inner (and uniquely represented by a trace-zero, and when Hermitian,
skew-Hermitian matrix).

## Main declarations

- Additive & module structure (`TauCeti.BimoduleDerivation`): `instZeroBimoduleDerivation`,
  `instAddBimoduleDerivation`, `instSMulBimoduleDerivation`, `instAddCommMonoidBimoduleDerivation`,
  `instDistribMulActionBimoduleDerivation`, `instModuleBimoduleDerivation`,
  `instNegBimoduleDerivation`, `instSubBimoduleDerivation`, `instAddCommGroupBimoduleDerivation`,
  `mkOfLeibniz`, `toLinearMapLinearMap`.
- Lie algebra structure (`TauCeti.BimoduleDerivation`): `instBracket`, `instLieRing`,
  `instLieAlgebra` (synthesizing cleanly for both `ℂ` and `ℝ` on `BimoduleDerivation ℂ A A` with
  zero scalar-action diamonds), `equivDerivationLieAlgebra`.
- Star-involution & self-adjoint derivations (`TauCeti.BimoduleDerivation`): `instStar`,
  `instInvolutiveStar`, `instStarAddMonoid`, `instStarModule`, `star_lie`,
  `isSelfAdjoint_iff_apply`, `selfAdjointLieSubalgebra`, `selfAdjointSubalgebra`.
- Inner derivations (`TauCeti.BimoduleDerivation`): `innerDerivation`, `innerDerivationLieHom`,
  `star_innerDerivation`, `isSelfAdjoint_innerDerivation_iff`,
  `isSelfAdjoint_innerDerivation_of_star_eq_neg`, `innerDerivation_eq_zero_iff`,
  `innerDerivation_eq_iff`.
- Matrix algebra derivations (`TauCeti.Matrix`): `innerGenerator`,
  `exists_inner_bimoduleDerivation`, `innerDerivation_eq_zero_iff_exists_scalar`,
  `existsUnique_trace_zero_innerDerivation`, `conjTranspose_eq_neg_of_trace_zero_of_isSelfAdjoint`,
  `existsUnique_trace_zero_skewAdjoint_innerDerivation`.
- Concrete `[Nontrivial]` positive and negative witnesses on `Matrix (Fin 2) (Fin 2) ℂ`.
-/

@[expose] public section

open scoped Matrix

namespace TauCeti
open MulOpposite
universe u v w

namespace BimoduleDerivation

/-! ### Helper lemmas -/

section Helpers
variable {k : Type u} {A : Type v} {M : Type w} [CommSemiring k] [Semiring A] [AddCommMonoid M]
  [Algebra k A] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

/-- A bimodule derivation commutes with scalar multiplication from any tower `R → k → A, M`. -/
theorem map_smul_of_tower {R : Type*} [SMul R k] [SMul R A] [SMul R M]
    [IsScalarTower R k A] [IsScalarTower R k M]
    (D : BimoduleDerivation k A M) (r : R) (a : A) : D (r • a) = r • D a :=
  D.toLinearMap.map_smul_of_tower r a

/-- The Leibniz rule for a self-valued derivation written in terms of ring multiplication. -/
theorem leibniz_mul {k' : Type u} {A' : Type v} [CommSemiring k'] [Semiring A'] [Algebra k' A']
    (D : BimoduleDerivation k' A' A') (a b : A') : D (a * b) = a * D b + D a * b := by
  simpa only [smul_eq_mul, op_smul_eq_mul] using D.leibniz a b
end Helpers

/-! ### Additive monoid and module structures -/

section AddCommMonoid
variable {k : Type u} {A : Type v} {M : Type w} [CommSemiring k] [Semiring A] [AddCommMonoid M]
  [Algebra k A] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

/-- The zero bimodule derivation sending every element to `0`. -/
instance instZeroBimoduleDerivation : Zero (BimoduleDerivation k A M) :=
  ⟨{ toLinearMap := 0, map_one_eq_zero' := rfl, leibniz' := fun _ _ ↦ by simp }⟩

/-- Evaluation of the zero derivation is `0`. -/
instance instIsZeroApplyBimoduleDerivation : IsZeroApply (BimoduleDerivation k A M) where

/-- `BimoduleDerivation` is inhabited by the zero derivation. -/
instance instInhabitedBimoduleDerivation : Inhabited (BimoduleDerivation k A M) := ⟨0⟩

/-- The underlying linear map of the zero derivation is `0`. -/
@[simp, grind =]
theorem coe_zero_toLinearMap : (0 : BimoduleDerivation k A M).toLinearMap = 0 := rfl

/-- Pointwise sum of two bimodule derivations. -/
instance instAddBimoduleDerivation : Add (BimoduleDerivation k A M) :=
  ⟨fun D₁ D₂ ↦
    { toLinearMap := D₁.toLinearMap + D₂.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.add_apply, coe_toLinearMap, leibniz, smul_add, add_add_add_comm] }⟩

/-- Evaluation of a sum of derivations is pointwise addition. -/
instance instIsAddApplyBimoduleDerivation : IsAddApply (BimoduleDerivation k A M) where

/-- The underlying linear map of a sum of derivations is the sum of linear maps. -/
@[simp, grind =]
theorem coe_add_toLinearMap (D₁ D₂ : BimoduleDerivation k A M) :
    (D₁ + D₂).toLinearMap = D₁.toLinearMap + D₂.toLinearMap := rfl

section Scalar
variable {R : Type*} [Monoid R] [DistribMulAction R M] [SMulCommClass k R M]
  [SMulCommClass R A M] [SMulCommClass R Aᵐᵒᵖ M]

/-- Pointwise scalar multiplication on `BimoduleDerivation k A M` by a monoid action commuting
with the ground semiring and both algebra actions on `M`. -/
instance instSMulBimoduleDerivation : SMul R (BimoduleDerivation k A M) :=
  ⟨fun r D ↦
    { toLinearMap := r • D.toLinearMap
      map_one_eq_zero' := by
        simp only [LinearMap.smul_apply, coe_toLinearMap, map_one_eq_zero, smul_zero]
      leibniz' := fun a b ↦ by
        simp only [LinearMap.smul_apply, coe_toLinearMap, leibniz, smul_add,
          smul_comm r (_ : A) (_ : M), smul_comm r (op b) (_ : M)] }⟩

/-- Evaluation of a scaled derivation is pointwise scalar multiplication. -/
instance instIsSMulApplyBimoduleDerivation : IsSMulApply R (BimoduleDerivation k A M) where

/-- The underlying linear map of a scaled derivation is the scaled linear map. -/
@[simp, grind =]
theorem coe_smul_toLinearMap (r : R) (D : BimoduleDerivation k A M) :
    (r • D).toLinearMap = r • D.toLinearMap := rfl
end Scalar

/-- `BimoduleDerivation k A M` forms a commutative additive monoid under pointwise addition,
whose `ℕ`-scalar action coincides definitionally with `instSMulBimoduleDerivation`. -/
instance instAddCommMonoidBimoduleDerivation : AddCommMonoid (BimoduleDerivation k A M) :=
  fast_instance% FunLike.addCommMonoid

section ActionInstances
variable {R S : Type*} [Monoid R] [DistribMulAction R M] [SMulCommClass k R M]
  [SMulCommClass R A M] [SMulCommClass R Aᵐᵒᵖ M]

/-- Distributive monoid action on `BimoduleDerivation k A M`. -/
instance instDistribMulActionBimoduleDerivation : DistribMulAction R (BimoduleDerivation k A M) :=
  fast_instance% FunLike.distribMulAction

/-- Central scalar action lifted from `M` to `BimoduleDerivation k A M`. -/
instance instIsCentralScalar [DistribMulAction Rᵐᵒᵖ M] [SMulCommClass k Rᵐᵒᵖ M]
    [SMulCommClass Rᵐᵒᵖ A M] [SMulCommClass Rᵐᵒᵖ Aᵐᵒᵖ M] [IsCentralScalar R M] :
    IsCentralScalar R (BimoduleDerivation k A M) := FunLike.isCentralScalar

/-- Scalar tower lifted from `M` to `BimoduleDerivation k A M`. -/
instance instIsScalarTower [Monoid S] [DistribMulAction S M] [SMulCommClass k S M]
    [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M] [SMul R S] [IsScalarTower R S M] :
    IsScalarTower R S (BimoduleDerivation k A M) := FunLike.isScalarTower

/-- Commuting scalar actions lifted from `M` to `BimoduleDerivation k A M`. -/
instance instSMulCommClass [Monoid S] [DistribMulAction S M] [SMulCommClass k S M]
    [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M] [SMulCommClass R S M] :
    SMulCommClass R S (BimoduleDerivation k A M) := FunLike.smulCommClass
end ActionInstances

section ModuleInstances
variable {R : Type*} [Semiring R] [Module R M] [SMulCommClass k R M]
  [SMulCommClass R A M] [SMulCommClass R Aᵐᵒᵖ M]

/-- Module structure on `BimoduleDerivation k A M` over any semiring `R` whose action on `M`
commutes with `k`, `A`, and `Aᵐᵒᵖ`. -/
instance instModuleBimoduleDerivation : Module R (BimoduleDerivation k A M) :=
  fast_instance% FunLike.module

variable (R) in
/-- The underlying `k`-linear map as an `R`-linear embedding. -/
def toLinearMapLinearMap : BimoduleDerivation k A M →ₗ[R] (A →ₗ[k] M) where
  toFun D := D.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `toLinearMapLinearMap`. -/
theorem toLinearMapLinearMap_def (D : BimoduleDerivation k A M) :
    toLinearMapLinearMap R D = D.toLinearMap := rfl

/-- Evaluation of `toLinearMapLinearMap`. -/
@[simp, grind =]
theorem toLinearMapLinearMap_apply (D : BimoduleDerivation k A M) :
    toLinearMapLinearMap R D = D.toLinearMap := rfl

/-- `toLinearMapLinearMap` is injective. -/
theorem toLinearMapLinearMap_injective :
    Function.Injective (toLinearMapLinearMap (k := k) (A := A) (M := M) R) :=
  fun _ _ h ↦ ext fun a ↦ congrFun (congrArg DFunLike.coe h) a
end ModuleInstances

/-- Finite sums of derivations coerce to finite sums of their underlying linear maps. -/
@[simp]
theorem coe_sum_toLinearMap {ι : Type*} (s : Finset ι) (f : ι → BimoduleDerivation k A M) :
    (∑ i ∈ s, f i).toLinearMap = ∑ i ∈ s, (f i).toLinearMap :=
  map_sum (toLinearMapLinearMap ℕ) f s
end AddCommMonoid

/-! ### Additive group structure and constructor from Leibniz rule -/

section AddCommGroup
variable {k : Type u} {A : Type v} {M : Type w} [CommSemiring k] [Semiring A] [AddCommGroup M]
  [Algebra k A] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

/-- Construct a `BimoduleDerivation` into an additive group `M` directly from a `k`-linear map
satisfying the associative Leibniz rule; `D 1 = 0` is deduced automatically. -/
def mkOfLeibniz (D : A →ₗ[k] M) (hD : ∀ a b : A, D (a * b) = a • D b + op b • D a) :
    BimoduleDerivation k A M where
  toLinearMap := D
  map_one_eq_zero' := by
    have h := hD 1 1; simp only [mul_one, one_smul, op_one, left_eq_add] at h; exact h
  leibniz' := hD

/-- Definitional formula for `mkOfLeibniz`. -/
theorem mkOfLeibniz_def (D : A →ₗ[k] M) (hD : ∀ a b : A, D (a * b) = a • D b + op b • D a) :
    (mkOfLeibniz D hD).toLinearMap = D := rfl

/-- Evaluation of `mkOfLeibniz`. -/
@[simp, grind =]
theorem mkOfLeibniz_apply (D : A →ₗ[k] M)
    (hD : ∀ a b : A, D (a * b) = a • D b + op b • D a) (a : A) :
    mkOfLeibniz D hD a = D a := rfl

/-- Pointwise negation of a bimodule derivation. -/
instance instNegBimoduleDerivation : Neg (BimoduleDerivation k A M) :=
  ⟨fun D ↦ mkOfLeibniz (-D.toLinearMap) fun a b ↦ by
    simp only [LinearMap.neg_apply, coe_toLinearMap, leibniz, smul_neg, neg_add_rev, add_comm]⟩

/-- Evaluation of a negated derivation is pointwise negation. -/
instance instIsNegApplyBimoduleDerivation : IsNegApply (BimoduleDerivation k A M) where

/-- The underlying linear map of a negated derivation is the negated linear map. -/
@[simp, grind =]
theorem coe_neg_toLinearMap (D : BimoduleDerivation k A M) : (-D).toLinearMap = -D.toLinearMap :=
  rfl

/-- Pointwise difference of two bimodule derivations. -/
instance instSubBimoduleDerivation : Sub (BimoduleDerivation k A M) :=
  ⟨fun D₁ D₂ ↦ mkOfLeibniz (D₁.toLinearMap - D₂.toLinearMap) fun a b ↦ by
    simp only [LinearMap.sub_apply, coe_toLinearMap, leibniz, smul_sub, add_sub_add_comm]⟩

/-- Evaluation of a difference of derivations is pointwise subtraction. -/
instance instIsSubApplyBimoduleDerivation : IsSubApply (BimoduleDerivation k A M) where

/-- The underlying linear map of a difference of derivations is the difference of linear maps. -/
@[simp, grind =]
theorem coe_sub_toLinearMap (D₁ D₂ : BimoduleDerivation k A M) :
    (D₁ - D₂).toLinearMap = D₁.toLinearMap - D₂.toLinearMap := rfl

/-- `BimoduleDerivation k A M` forms an additive abelian group whose `ℤ`-scalar action coincides
definitionally with `instSMulBimoduleDerivation`. -/
instance instAddCommGroupBimoduleDerivation : AddCommGroup (BimoduleDerivation k A M) :=
  fast_instance% FunLike.addCommGroup
end AddCommGroup

/-! ### Lie ring and Lie algebra structure on `BimoduleDerivation k A A` -/

section Lie
variable {k : Type u} {A : Type v} [CommSemiring k] [Ring A] [Algebra k A]

/-- The commutator bracket `⁅D₁, D₂⁆ a = D₁ (D₂ a) - D₂ (D₁ a)` of two self-valued bimodule
derivations. -/
instance instBracket : Bracket (BimoduleDerivation k A A) (BimoduleDerivation k A A) :=
  ⟨fun D₁ D₂ ↦
    mkOfLeibniz (D₁.toLinearMap ∘ₗ D₂.toLinearMap - D₂.toLinearMap ∘ₗ D₁.toLinearMap)
      fun a b ↦ by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, coe_toLinearMap,
          leibniz_mul, map_add, smul_eq_mul, op_smul_eq_mul, mul_sub, sub_mul]
        abel⟩

/-- Definitional formula for the commutator bracket on `BimoduleDerivation k A A`. -/
theorem lie_def (D₁ D₂ : BimoduleDerivation k A A) :
    ⁅D₁, D₂⁆.toLinearMap =
      D₁.toLinearMap ∘ₗ D₂.toLinearMap - D₂.toLinearMap ∘ₗ D₁.toLinearMap := rfl

/-- Evaluation of the commutator bracket on `BimoduleDerivation k A A`. -/
@[simp, grind =]
theorem lie_apply (D₁ D₂ : BimoduleDerivation k A A) (a : A) :
    ⁅D₁, D₂⁆ a = D₁ (D₂ a) - D₂ (D₁ a) := rfl

/-- Self-valued bimodule derivations of an associative ring form a Lie ring under the commutator
bracket. -/
instance instLieRing : LieRing (BimoduleDerivation k A A) where
  add_lie _ _ _ := by ext a; simp only [lie_apply, add_apply, map_add]; abel
  lie_add _ _ _ := by ext a; simp only [lie_apply, add_apply, map_add]; abel
  lie_self _ := by ext a; simp only [lie_apply, sub_self, zero_apply]
  leibniz_lie _ _ _ := by ext a; simp only [lie_apply, add_apply, map_sub]; abel

/-- `BimoduleDerivation k A A` is a Lie algebra over any commutative ring `R` acting compatibly
on `A` via a scalar tower `R → k → A`. Both `LieAlgebra ℂ` and `LieAlgebra ℝ` synthesize
automatically on `BimoduleDerivation ℂ A A` with zero scalar-action diamonds. -/
instance instLieAlgebra {R : Type*} [CommRing R] [Module R A] [SMul R k]
    [IsScalarTower R k A] [SMulCommClass k R A] [SMulCommClass R A A]
    [SMulCommClass R Aᵐᵒᵖ A] :
    LieAlgebra R (BimoduleDerivation k A A) where
  lie_smul r D₁ D₂ := by
    ext a; simp only [lie_apply, smul_apply, D₁.map_smul_of_tower, smul_sub]

section Bridge
variable {R : Type u} {B : Type v} [CommRing R] [Ring B] [Algebra R B]

/-- Canonical Lie algebra isomorphism identifying `BimoduleDerivation R B B` with
`TauCeti.derivationLieAlgebra R B` for an associative unital `R`-algebra `B`. -/
def equivDerivationLieAlgebra : BimoduleDerivation R B B ≃ₗ⁅R⁆ derivationLieAlgebra R B where
  toFun D := ⟨D.toLinearMap, mem_derivationLieAlgebra.mpr fun x y ↦ by
    rw [coe_toLinearMap, leibniz_mul, add_comm]⟩
  invFun D := mkOfLeibniz (D : Module.End R B) fun x y ↦ by
    simp only [smul_eq_mul, op_smul_eq_mul, derivationLieAlgebra.leibniz, add_comm]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {D₁ D₂} := by ext x; rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `equivDerivationLieAlgebra`. -/
theorem equivDerivationLieAlgebra_def (D : BimoduleDerivation R B B) :
    (equivDerivationLieAlgebra D : Module.End R B) = D.toLinearMap := rfl

/-- Evaluation of `equivDerivationLieAlgebra`. -/
@[simp, grind =]
theorem equivDerivationLieAlgebra_apply (D : BimoduleDerivation R B B) (a : B) :
    (equivDerivationLieAlgebra D : Module.End R B) a = D a := rfl

/-- Evaluation of the inverse of `equivDerivationLieAlgebra`. -/
@[simp, grind =]
theorem equivDerivationLieAlgebra_symm_apply (D : derivationLieAlgebra R B) (a : B) :
    equivDerivationLieAlgebra.symm D a = (D : Module.End R B) a := rfl
end Bridge
end Lie

/-! ### Star-involution and self-adjoint derivations -/

section StarSemiring
variable {k : Type u} {A : Type v} [CommSemiring k] [StarRing k]
  [Semiring A] [StarRing A] [Algebra k A] [StarModule k A]

/-- The conjugate-linear involution `(star D) a = star (D (star a))` on derivations of a
star-algebra. -/
instance instStar : Star (BimoduleDerivation k A A) where
  star D :=
    { toLinearMap :=
      { toFun := fun a ↦ star (D (star a))
        map_add' := fun a b ↦ by simp only [star_add, map_add]
        map_smul' := fun c a ↦ by
          simp only [RingHom.id_apply, star_smul, map_smul, star_star] }
      map_one_eq_zero' := by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, star_one, map_one_eq_zero, star_zero]
      leibniz' := fun a b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, star_mul, leibniz_mul, star_add, star_star,
          smul_eq_mul, op_smul_eq_mul, add_comm] }

/-- Definitional formula for the star-involution on `BimoduleDerivation k A A`. -/
theorem star_def (D : BimoduleDerivation k A A) (a : A) : (star D) a = star (D (star a)) := rfl

/-- Evaluation of `star D` on an element `a : A`. -/
@[simp, grind =]
theorem star_apply (D : BimoduleDerivation k A A) (a : A) : (star D) a = star (D (star a)) := rfl

/-- The star operation on `BimoduleDerivation k A A` is an involution. -/
instance instInvolutiveStar : InvolutiveStar (BimoduleDerivation k A A) where
  star_involutive D := by ext a; simp only [star_apply, star_star]

/-- The star operation on `BimoduleDerivation k A A` is additive. -/
instance instStarAddMonoid : StarAddMonoid (BimoduleDerivation k A A) where
  star_add D₁ D₂ := by ext a; simp only [star_apply, add_apply, star_add]

/-- The star operation on `BimoduleDerivation k A A` is semilinear over any `StarModule R A`. -/
instance instStarModule {R : Type*} [Monoid R] [Star R] [DistribMulAction R A]
    [SMulCommClass k R A] [SMulCommClass R A A] [SMulCommClass R Aᵐᵒᵖ A] [StarModule R A] :
    StarModule R (BimoduleDerivation k A A) where
  star_smul r D := by ext a; simp only [star_apply, smul_apply, star_smul]

/-- Pointwise characterization of self-adjoint (Hermitian) derivations: `star D = D` if and only
if `D (star a) = star (D a)` for all `a`. -/
theorem isSelfAdjoint_iff_apply (D : BimoduleDerivation k A A) :
    IsSelfAdjoint D ↔ ∀ a : A, D (star a) = star (D a) := by
  constructor
  · intro hD a
    have ha : star (D (star a)) = D a := DFunLike.congr_fun hD a
    simpa only [star_star] using congrArg star ha
  · intro h; ext a; simp only [star_apply, h, star_star]

/-- Equivalent pointwise form of self-adjointness matching `star (D (star a)) = D a`. -/
theorem isSelfAdjoint_iff_star_apply (D : BimoduleDerivation k A A) :
    IsSelfAdjoint D ↔ ∀ a : A, star (D (star a)) = D a := by
  simp only [IsSelfAdjoint, DFunLike.ext_iff, star_apply]

/-- Scaling a derivation by a trivial-star scalar commutes with `star`. -/
theorem star_smul_of_trivialStar {R : Type*} [Monoid R] [Star R] [TrivialStar R]
    [DistribMulAction R A] [SMulCommClass k R A] [SMulCommClass R A A]
    [SMulCommClass R Aᵐᵒᵖ A] [StarModule R A] (r : R) (D : BimoduleDerivation k A A) :
    star (r • D) = r • star D := by
  rw [star_smul, star_trivial]

/-- Scaling a self-adjoint derivation by a trivial-star scalar remains self-adjoint. -/
theorem isSelfAdjoint_smul {R : Type*} [Monoid R] [Star R] [TrivialStar R]
    [DistribMulAction R A] [SMulCommClass k R A] [SMulCommClass R A A]
    [SMulCommClass R Aᵐᵒᵖ A] [StarModule R A] {r : R} {D : BimoduleDerivation k A A}
    (hD : IsSelfAdjoint D) : IsSelfAdjoint (r • D) := by
  rw [IsSelfAdjoint, star_smul_of_trivialStar, hD.star_eq]
end StarSemiring

section StarRing
variable {k : Type u} {A : Type v} [CommSemiring k] [StarRing k]
  [Ring A] [StarRing A] [Algebra k A] [StarModule k A]

/-- The star-involution on `BimoduleDerivation k A A` is a Lie ring automorphism. -/
@[simp, grind =]
theorem star_lie (D₁ D₂ : BimoduleDerivation k A A) : star ⁅D₁, D₂⁆ = ⁅star D₁, star D₂⁆ := by
  ext a; simp only [star_apply, lie_apply, star_sub, star_star]

/-- The commutator of two self-adjoint derivations is self-adjoint. -/
theorem isSelfAdjoint_lie {D₁ D₂ : BimoduleDerivation k A A}
    (h₁ : IsSelfAdjoint D₁) (h₂ : IsSelfAdjoint D₂) : IsSelfAdjoint ⁅D₁, D₂⁆ := by
  rw [IsSelfAdjoint, star_lie, h₁.star_eq, h₂.star_eq]
end StarRing

section GeneralSelfAdjointSubalgebra
variable (R : Type*) (k : Type u) (A : Type v) [CommRing R] [Star R] [TrivialStar R]
  [CommSemiring k] [StarRing k] [Ring A] [StarRing A] [Algebra k A] [StarModule k A]
  [Module R A] [SMul R k] [IsScalarTower R k A] [SMulCommClass k R A]
  [SMulCommClass R A A] [SMulCommClass R Aᵐᵒᵖ A] [StarModule R A]

/-- For any trivial-star base ring `R` acting compatibly via `R → k → A`, the self-adjoint
derivations of `A` form an `R`-Lie subalgebra of `BimoduleDerivation k A A`. -/
def selfAdjointLieSubalgebra : LieSubalgebra R (BimoduleDerivation k A A) where
  carrier := {D | IsSelfAdjoint D}
  zero_mem' := IsSelfAdjoint.zero _
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' _ _ hD := isSelfAdjoint_smul hD
  lie_mem' h₁ h₂ := isSelfAdjoint_lie h₁ h₂

/-- Carrier characterization of `selfAdjointLieSubalgebra`. -/
theorem selfAdjointLieSubalgebra_def :
    (selfAdjointLieSubalgebra R k A : Set (BimoduleDerivation k A A)) = {D | IsSelfAdjoint D} :=
  rfl

/-- Membership in `selfAdjointLieSubalgebra` is self-adjointness. -/
@[simp, grind =]
theorem mem_selfAdjointLieSubalgebra (D : BimoduleDerivation k A A) :
    D ∈ selfAdjointLieSubalgebra R k A ↔ IsSelfAdjoint D := Iff.rfl
end GeneralSelfAdjointSubalgebra

section ComplexSelfAdjointSubalgebra
variable (A : Type v) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The real Lie subalgebra of self-adjoint (Hermitian) `ℂ`-derivations of a complex star-algebra
`A`. -/
def selfAdjointSubalgebra : LieSubalgebra ℝ (BimoduleDerivation ℂ A A) :=
  selfAdjointLieSubalgebra ℝ ℂ A

/-- Carrier characterization of `selfAdjointSubalgebra`. -/
theorem selfAdjointSubalgebra_def :
    (selfAdjointSubalgebra A : Set (BimoduleDerivation ℂ A A)) = {D | IsSelfAdjoint D} := rfl

/-- Membership in `selfAdjointSubalgebra` is self-adjointness. -/
@[simp, grind =]
theorem mem_selfAdjointSubalgebra (D : BimoduleDerivation ℂ A A) :
    D ∈ selfAdjointSubalgebra A ↔ IsSelfAdjoint D := Iff.rfl
end ComplexSelfAdjointSubalgebra

/-! ### Inner derivations -/

section Inner
variable (k : Type u) {A : Type v} [CommSemiring k] [Ring A] [Algebra k A]

/-- The inner bimodule derivation `a ↦ X * a - a * X` determined by an element `X : A`. -/
def innerDerivation (X : A) : BimoduleDerivation k A A :=
  mkOfLeibniz
    { toFun := fun a ↦ X * a - a * X
      map_add' := fun a b ↦ by simp only [mul_add, add_mul]; abel
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub] }
    fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, op_smul_eq_mul,
        mul_sub, sub_mul, mul_assoc]
      abel

/-- Definitional evaluation formula for `innerDerivation`. -/
theorem innerDerivation_def (X a : A) : innerDerivation k X a = X * a - a * X := rfl

/-- Evaluation of `innerDerivation k X` at `a`. -/
@[simp, grind =]
theorem innerDerivation_apply (X a : A) : innerDerivation k X a = X * a - a * X := rfl

/-- The inner derivation of `0` is `0`. -/
@[simp]
theorem innerDerivation_zero : innerDerivation k (0 : A) = 0 := by
  ext a; simp only [innerDerivation_apply, zero_mul, mul_zero, sub_self, zero_apply]

/-- The inner derivation of `1` is `0`. -/
@[simp]
theorem innerDerivation_one : innerDerivation k (1 : A) = 0 := by
  ext a; simp only [innerDerivation_apply, one_mul, mul_one, sub_self, zero_apply]

/-- The inner derivation of a ground scalar is `0`. -/
@[simp]
theorem innerDerivation_algebraMap (c : k) : innerDerivation k (algebraMap k A c) = 0 := by
  ext a; simp only [innerDerivation_apply, Algebra.commutes, sub_self, zero_apply]

/-- `innerDerivation` preserves addition. -/
@[simp]
theorem innerDerivation_add (X Y : A) :
    innerDerivation k (X + Y) = innerDerivation k X + innerDerivation k Y := by
  ext a; simp only [innerDerivation_apply, add_apply, add_mul, mul_add]; abel

/-- `innerDerivation` preserves negation. -/
@[simp]
theorem innerDerivation_neg (X : A) : innerDerivation k (-X) = -innerDerivation k X := by
  ext a; simp only [innerDerivation_apply, neg_apply, neg_mul, mul_neg]; abel

/-- `innerDerivation` preserves subtraction. -/
@[simp]
theorem innerDerivation_sub (X Y : A) :
    innerDerivation k (X - Y) = innerDerivation k X - innerDerivation k Y := by
  ext a; simp only [innerDerivation_apply, sub_apply, sub_mul, mul_sub]; abel

/-- `innerDerivation` preserves scalar multiplication. -/
@[simp]
theorem innerDerivation_smul {R : Type*} [Monoid R] [DistribMulAction R A]
    [SMulCommClass k R A] [SMulCommClass R A A] [SMulCommClass R Aᵐᵒᵖ A]
    [IsScalarTower R A A] (r : R) (X : A) :
    innerDerivation k (r • X) = r • innerDerivation k X := by
  ext a; simp only [innerDerivation_apply, smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The commutator of two inner derivations is the inner derivation of the ring commutator. -/
theorem innerDerivation_lie (X Y : A) :
    ⁅innerDerivation k X, innerDerivation k Y⁆ = innerDerivation k (X * Y - Y * X) := by
  ext a; simp only [lie_apply, innerDerivation_apply, mul_sub, sub_mul, mul_assoc]; abel

/-- The commutator of any derivation `D` with `innerDerivation k X` is `innerDerivation k (D X)`.
In particular, inner derivations form a Lie ideal of `BimoduleDerivation k A A`. -/
theorem lie_innerDerivation (D : BimoduleDerivation k A A) (X : A) :
    ⁅D, innerDerivation k X⁆ = innerDerivation k (D X) := by
  ext a; simp only [lie_apply, innerDerivation_apply, map_sub, leibniz_mul]; abel

/-- An inner derivation vanishes if and only if its generator commutes with every element of `A`. -/
theorem innerDerivation_eq_zero_iff (X : A) :
    innerDerivation k X = 0 ↔ ∀ a : A, X * a = a * X := by
  simp only [DFunLike.ext_iff, innerDerivation_apply, zero_apply, sub_eq_zero]

/-- An inner derivation vanishes if and only if its generator lies in `Set.center A`. -/
theorem innerDerivation_eq_zero_iff_mem_center (X : A) :
    innerDerivation k X = 0 ↔ X ∈ Set.center A := by
  rw [innerDerivation_eq_zero_iff, Semigroup.mem_center_iff]
  exact forall_congr' fun _ ↦ eq_comm

/-- Two inner derivations coincide if and only if the difference of their generators is central. -/
theorem innerDerivation_eq_iff (X Y : A) :
    innerDerivation k X = innerDerivation k Y ↔ ∀ a : A, (X - Y) * a = a * (X - Y) := by
  rw [← sub_eq_zero, ← innerDerivation_sub, innerDerivation_eq_zero_iff]

section InnerStar
variable [StarRing k] [StarRing A] [StarModule k A]

/-- The star-involution maps `innerDerivation k X` to `innerDerivation k (-star X)`. -/
@[simp, grind =]
theorem star_innerDerivation (X : A) :
    star (innerDerivation k X) = innerDerivation k (-star X) := by
  ext a
  simp only [star_apply, innerDerivation_apply, star_sub, star_mul, star_star, neg_mul, mul_neg]
  abel

/-- An inner derivation generated by `X` is self-adjoint if and only if `X + star X` is central. -/
theorem isSelfAdjoint_innerDerivation_iff (X : A) :
    IsSelfAdjoint (innerDerivation k X) ↔ ∀ a : A, (X + star X) * a = a * (X + star X) := by
  rw [IsSelfAdjoint, star_innerDerivation, innerDerivation_eq_iff]
  refine forall_congr' fun a ↦ ?_
  have hneg : -star X - X = -(X + star X) := by abel
  simp only [hneg, neg_mul, mul_neg, neg_inj]

/-- A skew-adjoint element `X` (`star X = -X`) generates a self-adjoint inner derivation. -/
theorem isSelfAdjoint_innerDerivation_of_star_eq_neg {X : A} (hX : star X = -X) :
    IsSelfAdjoint (innerDerivation k X) := by
  rw [IsSelfAdjoint, star_innerDerivation, hX, neg_neg]
end InnerStar
end Inner

section InnerLieHom
attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) (k : Type u) (A : Type v) [CommRing R] [CommSemiring k] [Ring A]
  [Algebra k A] [Algebra R A] [SMul R k] [IsScalarTower R k A] [SMulCommClass k R A]

/-- The inner derivation map as a Lie algebra homomorphism `A →ₗ⁅R⁆ BimoduleDerivation k A A`
(with respect to the commutator bracket on `A`). -/
def innerDerivationLieHom : A →ₗ⁅R⁆ BimoduleDerivation k A A where
  toFun := innerDerivation k
  map_add' := innerDerivation_add k
  map_smul' r X := innerDerivation_smul k r X
  map_lie' {X Y} := (innerDerivation_lie k X Y).symm

/-- Definitional formula for `innerDerivationLieHom`. -/
theorem innerDerivationLieHom_def (X : A) :
    innerDerivationLieHom R k A X = innerDerivation k X := rfl

/-- Evaluation of `innerDerivationLieHom`. -/
@[simp, grind =]
theorem innerDerivationLieHom_apply (X : A) :
    innerDerivationLieHom R k A X = innerDerivation k X := rfl

/-- Compatibility between `BimoduleDerivation.innerDerivation` and `TauCeti.innerDerivation`
under `equivDerivationLieAlgebra`. -/
theorem equivDerivationLieAlgebra_innerDerivation {R' : Type u} {B : Type v}
    [CommRing R'] [Ring B] [Algebra R' B] (X : B) :
    equivDerivationLieAlgebra (innerDerivation R' X) = TauCeti.innerDerivation R' X := by
  ext a
  simp only [equivDerivationLieAlgebra_apply, innerDerivation_apply,
    TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
end InnerLieHom

end BimoduleDerivation

/-! ### Every derivation of `Matrix N N R` is inner -/

namespace Matrix

section InnerMatrix
variable {R : Type u} {N : Type v} [CommRing R] [Fintype N] [DecidableEq N]

/-- Explicit matrix generator `X = ∑ k, D (E_{k, i₀}) * E_{i₀, k}` realizing a derivation
`D : BimoduleDerivation R (Matrix N N R) (Matrix N N R)` as an inner derivation
`a ↦ X * a - a * X`, given a chosen index `i₀ : N`. -/
def innerGenerator (i₀ : N) (D : BimoduleDerivation R (Matrix N N R) (Matrix N N R)) :
    Matrix N N R :=
  ∑ k : N, D (_root_.Matrix.single k i₀ 1) * _root_.Matrix.single i₀ k 1

/-- Definitional formula for `innerGenerator`. -/
theorem innerGenerator_def (i₀ : N) (D : BimoduleDerivation R (Matrix N N R) (Matrix N N R)) :
    innerGenerator i₀ D =
      ∑ k : N, D (_root_.Matrix.single k i₀ 1) * _root_.Matrix.single i₀ k 1 := rfl

private theorem sum_single_diag_eq_one : (∑ k : N, _root_.Matrix.single k k (1 : R)) = 1 := by
  ext i j
  simp only [_root_.Matrix.sum_apply, _root_.Matrix.single, _root_.Matrix.of_apply,
    _root_.Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [Finset.sum_ite_eq']
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp [show ¬(k = i ∧ k = j) by rintro ⟨rfl, rfl⟩; exact hij rfl]

private theorem single_mul_deriv_single_same_mul_single (i₀ : N)
    (D : BimoduleDerivation R (Matrix N N R) (Matrix N N R)) :
    _root_.Matrix.single i₀ i₀ (1 : R) * D (_root_.Matrix.single i₀ i₀ 1) *
      _root_.Matrix.single i₀ i₀ 1 = 0 := by
  let e : Matrix N N R := _root_.Matrix.single i₀ i₀ 1
  have hsq : e * e = e := by simp [e]
  have hleib : D e = e * D e + D e * e := by simpa only [hsq] using D.leibniz_mul e e
  have hmul : e * D e * e = e * D e * e + e * D e * e := by
    calc e * D e * e = e * (e * D e + D e * e) * e := by rw [← hleib]
      _ = (e * e) * D e * e + e * D e * (e * e) := by simp only [mul_add, add_mul, mul_assoc]
      _ = e * D e * e + e * D e * e := by rw [hsq]
  simpa only [left_eq_add] using hmul

private theorem innerDerivation_innerGenerator_single (i₀ a b : N)
    (D : BimoduleDerivation R (Matrix N N R) (Matrix N N R)) :
    BimoduleDerivation.innerDerivation R (innerGenerator i₀ D) (_root_.Matrix.single a b 1) =
      D (_root_.Matrix.single a b 1) := by
  let E : N → N → Matrix N N R := fun i j ↦ _root_.Matrix.single i j 1
  have hX_right : innerGenerator i₀ D * E a b = D (E a i₀) * E i₀ b := by
    rw [innerGenerator_def, Finset.sum_mul, Finset.sum_eq_single a]
    · simp only [E, mul_assoc, _root_.Matrix.single_mul_single_same, mul_one]
    · intro k _ hka
      simp only [E, mul_assoc, _root_.Matrix.single_mul_single_of_ne (1 : R) i₀ k a hka 1, mul_zero]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hX_left : E a b * innerGenerator i₀ D = -(E a i₀ * D (E i₀ b)) := by
    rw [innerGenerator_def, Finset.mul_sum]
    have hterm : ∀ k : N, E a b * (D (E k i₀) * E i₀ k) =
        E a i₀ * D (E i₀ b * E k i₀) * E i₀ k - E a i₀ * D (E i₀ b) * E k k := fun k ↦ by
      have hfactor : E a b = E a i₀ * E i₀ b := by simp [E]
      have hdiff : E i₀ b * D (E k i₀) = D (E i₀ b * E k i₀) - D (E i₀ b) * E k i₀ :=
        eq_sub_of_add_eq (D.leibniz_mul (E i₀ b) (E k i₀)).symm
      calc E a b * (D (E k i₀) * E i₀ k)
          = E a i₀ * (E i₀ b * D (E k i₀)) * E i₀ k := by rw [hfactor]; simp only [mul_assoc]
        _ = E a i₀ * (D (E i₀ b * E k i₀) - D (E i₀ b) * E k i₀) * E i₀ k := by rw [hdiff]
        _ = E a i₀ * D (E i₀ b * E k i₀) * E i₀ k -
              E a i₀ * D (E i₀ b) * (E k i₀ * E i₀ k) := by simp only [mul_sub, sub_mul, mul_assoc]
        _ = E a i₀ * D (E i₀ b * E k i₀) * E i₀ k - E a i₀ * D (E i₀ b) * E k k := by
            simp only [E, _root_.Matrix.single_mul_single_same, mul_one]
    rw [show (∑ k : N, E a b * (D (_root_.Matrix.single k i₀ 1) * _root_.Matrix.single i₀ k 1)) =
        ∑ k : N, (E a i₀ * D (E i₀ b * E k i₀) * E i₀ k - E a i₀ * D (E i₀ b) * E k k) from
      Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib]
    have hsum1 : ∑ k : N, E a i₀ * D (E i₀ b * E k i₀) * E i₀ k = 0 := by
      rw [Finset.sum_eq_single b]
      · have hzero := single_mul_deriv_single_same_mul_single i₀ D
        have hbb : E i₀ b * E b i₀ = E i₀ i₀ := by simp [E]
        have ha_id : E a i₀ * E i₀ i₀ = E a i₀ := by simp [E]
        have hb_id : E i₀ i₀ * E i₀ b = E i₀ b := by simp [E]
        calc E a i₀ * D (E i₀ b * E b i₀) * E i₀ b
            = E a i₀ * (E i₀ i₀ * D (E i₀ i₀) * E i₀ i₀) * E i₀ b := by
              rw [hbb]; conv_lhs => rw [← ha_id, ← hb_id]
              simp only [mul_assoc]
          _ = 0 := by rw [show E i₀ i₀ * D (E i₀ i₀) * E i₀ i₀ = 0 from hzero]; simp
      · intro k _ hkb
        simp only [E, _root_.Matrix.single_mul_single_of_ne (1 : R) i₀ b k hkb.symm 1,
          map_zero, mul_zero, zero_mul]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have hsum2 : ∑ k : N, E a i₀ * D (E i₀ b) * E k k = E a i₀ * D (E i₀ b) := by
      rw [← Finset.mul_sum, show (∑ k : N, E k k) = 1 from sum_single_diag_eq_one, mul_one]
    rw [hsum1, hsum2, zero_sub]
  have hdecomp : D (E a b) = E a i₀ * D (E i₀ b) + D (E a i₀) * E i₀ b := by
    simpa only [E, _root_.Matrix.single_mul_single_same, mul_one] using
      D.leibniz_mul (E a i₀) (E i₀ b)
  change innerGenerator i₀ D * E a b - E a b * innerGenerator i₀ D = D (E a b)
  rw [hX_right, hX_left, sub_neg_eq_add, hdecomp, add_comm]

private theorem matrix_eq_sum_single (A : Matrix N N R) :
    A = ∑ i : N, ∑ j : N, A i j • _root_.Matrix.single i j (1 : R) := by
  ext a b
  simp only [_root_.Matrix.sum_apply, _root_.Matrix.smul_apply, smul_eq_mul,
    _root_.Matrix.single, _root_.Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- `innerGenerator i₀ D` realizes `D` as an inner derivation. -/
@[simp]
theorem innerDerivation_innerGenerator (i₀ : N)
    (D : BimoduleDerivation R (Matrix N N R) (Matrix N N R)) :
    BimoduleDerivation.innerDerivation R (innerGenerator i₀ D) = D := by
  ext A : 1; rw [matrix_eq_sum_single A]
  simp only [map_sum, BimoduleDerivation.map_smul, innerDerivation_innerGenerator_single]

/-- Every `R`-derivation of `Matrix N N R` is inner: `D = innerDerivation R X` for some
`X : Matrix N N R`. Holds over any commutative ring `R` and any finite index type `N`. -/
theorem exists_inner_bimoduleDerivation
    (D : BimoduleDerivation R (Matrix N N R) (Matrix N N R)) :
    ∃ X : Matrix N N R, D = BimoduleDerivation.innerDerivation R X := by
  cases isEmpty_or_nonempty N with
  | inl _ => exact ⟨0, BimoduleDerivation.ext fun _ ↦ Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨i₀⟩ := h
    exact ⟨innerGenerator i₀ D, (innerDerivation_innerGenerator i₀ D).symm⟩

/-- An inner derivation of `Matrix N N R` vanishes if and only if its generating matrix is a
scalar matrix `Matrix.scalar N c`. -/
theorem innerDerivation_eq_zero_iff_exists_scalar (X : Matrix N N R) :
    BimoduleDerivation.innerDerivation R X = 0 ↔ ∃ c : R, X = _root_.Matrix.scalar N c := by
  rw [BimoduleDerivation.innerDerivation_eq_zero_iff_mem_center, _root_.Matrix.center_eq_range]
  simp only [Set.mem_range, eq_comm]

/-- Scalar multiple form: an inner derivation of `Matrix N N R` vanishes if and only if its
generating matrix is `c • 1`. -/
theorem innerDerivation_eq_zero_iff_exists_smul_one (X : Matrix N N R) :
    BimoduleDerivation.innerDerivation R X = 0 ↔ ∃ c : R, X = c • (1 : Matrix N N R) := by
  rw [innerDerivation_eq_zero_iff_exists_scalar]
  refine exists_congr fun c ↦ ?_
  have hsc : _root_.Matrix.scalar N c = c • (1 : Matrix N N R) := by
    ext i j
    simp [_root_.Matrix.scalar_apply, _root_.Matrix.diagonal_apply, _root_.Matrix.one_apply]
  rw [hsc]

/-- Two inner derivations of `Matrix N N R` agree if and only if their generators differ by a
scalar matrix. -/
theorem innerDerivation_eq_iff_exists_scalar (X Y : Matrix N N R) :
    BimoduleDerivation.innerDerivation R X = BimoduleDerivation.innerDerivation R Y ↔
      ∃ c : R, X - Y = _root_.Matrix.scalar N c := by
  rw [← sub_eq_zero, ← BimoduleDerivation.innerDerivation_sub,
    innerDerivation_eq_zero_iff_exists_scalar]
end InnerMatrix

/-! ### Trace-zero uniqueness and skew-Hermitian characterization -/

section TraceZero
variable {K : Type u} {N : Type v} [Field K] [Fintype N] [DecidableEq N]

private theorem trace_scalar_eq_card_mul (c : K) :
    _root_.Matrix.trace (_root_.Matrix.scalar N c) = (Fintype.card N : K) * c := by
  simp [_root_.Matrix.scalar_apply, _root_.Matrix.trace_diagonal, Finset.sum_const, nsmul_eq_mul]

/-- If `(Fintype.card N : K) ≠ 0`, two trace-zero matrices generating the same inner derivation
are equal. -/
theorem trace_zero_innerDerivation_unique (hcard : (Fintype.card N : K) ≠ 0)
    {X Y : Matrix N N K} (hX : _root_.Matrix.trace X = 0) (hY : _root_.Matrix.trace Y = 0)
    (hXY : BimoduleDerivation.innerDerivation K X = BimoduleDerivation.innerDerivation K Y) :
    X = Y := by
  obtain ⟨c, hc⟩ := (innerDerivation_eq_iff_exists_scalar X Y).mp hXY
  have htr : (Fintype.card N : K) * c = 0 := by
    calc (Fintype.card N : K) * c
        = _root_.Matrix.trace (_root_.Matrix.scalar N c) := (trace_scalar_eq_card_mul c).symm
      _ = _root_.Matrix.trace (X - Y) := by rw [hc]
      _ = _root_.Matrix.trace X - _root_.Matrix.trace Y := _root_.Matrix.trace_sub X Y
      _ = 0 := by rw [hX, hY, sub_self]
  have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_left hcard
  rw [hc0, map_zero] at hc; exact sub_eq_zero.mp hc

/-- Over a field `K` where `(Fintype.card N : K) ≠ 0`, every `K`-derivation of `Matrix N N K`
equals `BimoduleDerivation.innerDerivation K X` for a unique trace-zero matrix `X`. -/
theorem existsUnique_trace_zero_innerDerivation (hcard : (Fintype.card N : K) ≠ 0)
    (D : BimoduleDerivation K (Matrix N N K) (Matrix N N K)) :
    ∃! X : Matrix N N K, _root_.Matrix.trace X = 0 ∧
      D = BimoduleDerivation.innerDerivation K X := by
  obtain ⟨X₀, hX₀⟩ := exists_inner_bimoduleDerivation D
  let c : K := _root_.Matrix.trace X₀ / (Fintype.card N : K)
  have htr : _root_.Matrix.trace (X₀ - _root_.Matrix.scalar N c) = 0 := by
    rw [_root_.Matrix.trace_sub, trace_scalar_eq_card_mul]
    simp only [c, mul_div_cancel₀ _ hcard, sub_self]
  have hder : D = BimoduleDerivation.innerDerivation K (X₀ - _root_.Matrix.scalar N c) := by
    rw [hX₀, BimoduleDerivation.innerDerivation_sub]
    rw [(innerDerivation_eq_zero_iff_exists_scalar _).mpr ⟨c, rfl⟩, sub_zero]
  refine ⟨X₀ - _root_.Matrix.scalar N c, ⟨htr, hder⟩, ?_⟩
  rintro Y ⟨hYtr, hYD⟩
  exact trace_zero_innerDerivation_unique hcard hYtr htr (hYD.symm.trans hder)

/-- Characteristic-zero specialization of `existsUnique_trace_zero_innerDerivation`. -/
theorem existsUnique_trace_zero_innerDerivation_of_charZero [CharZero K] [Nonempty N]
    (D : BimoduleDerivation K (Matrix N N K) (Matrix N N K)) :
    ∃! X : Matrix N N K, _root_.Matrix.trace X = 0 ∧
      D = BimoduleDerivation.innerDerivation K X :=
  existsUnique_trace_zero_innerDerivation (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) D

/-- Over any star-field `K` with `(Fintype.card N : K) ≠ 0`, a trace-zero matrix `X` whose inner
derivation is self-adjoint must be skew-Hermitian (`Xᴴ = -X`). -/
theorem conjTranspose_eq_neg_of_trace_zero_of_isSelfAdjoint_of_card_ne_zero
    [StarRing K] (hcard : (Fintype.card N : K) ≠ 0) {X : Matrix N N K}
    (htr : _root_.Matrix.trace X = 0)
    (hsa : IsSelfAdjoint (BimoduleDerivation.innerDerivation K X)) : Xᴴ = -X := by
  have hcomm : BimoduleDerivation.innerDerivation K (X + Xᴴ) = 0 := by
    rw [BimoduleDerivation.innerDerivation_add]
    have h1 : BimoduleDerivation.innerDerivation K (-Xᴴ) =
        BimoduleDerivation.innerDerivation K X := by
      simpa only [IsSelfAdjoint, BimoduleDerivation.star_innerDerivation,
        _root_.Matrix.star_eq_conjTranspose] using hsa
    rw [BimoduleDerivation.innerDerivation_neg] at h1
    rw [neg_eq_iff_eq_neg.mp h1, add_neg_cancel]
  obtain ⟨c, hc⟩ := (innerDerivation_eq_zero_iff_exists_scalar (X + Xᴴ)).mp hcomm
  have htr_sum : (Fintype.card N : K) * c = 0 := by
    calc (Fintype.card N : K) * c
        = _root_.Matrix.trace (_root_.Matrix.scalar N c) := (trace_scalar_eq_card_mul c).symm
      _ = _root_.Matrix.trace (X + Xᴴ) := by rw [hc]
      _ = _root_.Matrix.trace X + star (_root_.Matrix.trace X) := by
          rw [_root_.Matrix.trace_add, _root_.Matrix.trace_conjTranspose]
      _ = 0 := by rw [htr, star_zero, add_zero]
  have hc0 : c = 0 := (mul_eq_zero.mp htr_sum).resolve_left hcard
  rw [hc0, map_zero] at hc; exact eq_neg_of_add_eq_zero_right hc
end TraceZero

section ComplexMatrix
variable {N : Type v} [Fintype N] [DecidableEq N] [Nonempty N]

/-- For a nonempty finite index type `N` and a trace-zero complex matrix `X : Matrix N N ℂ`,
if `BimoduleDerivation.innerDerivation ℂ X` is self-adjoint (Hermitian), then `X` is
skew-Hermitian (`Xᴴ = -X`). -/
theorem conjTranspose_eq_neg_of_trace_zero_of_isSelfAdjoint {X : Matrix N N ℂ}
    (htr : _root_.Matrix.trace X = 0)
    (hsa : IsSelfAdjoint (BimoduleDerivation.innerDerivation ℂ X)) : Xᴴ = -X :=
  conjTranspose_eq_neg_of_trace_zero_of_isSelfAdjoint_of_card_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) htr hsa

/-- Full equivalence for trace-zero complex matrices: `innerDerivation ℂ X` is self-adjoint if
and only if `Xᴴ = -X`. -/
theorem isSelfAdjoint_innerDerivation_iff_conjTranspose_eq_neg_of_trace_zero
    {X : Matrix N N ℂ} (htr : _root_.Matrix.trace X = 0) :
    IsSelfAdjoint (BimoduleDerivation.innerDerivation ℂ X) ↔ Xᴴ = -X :=
  ⟨conjTranspose_eq_neg_of_trace_zero_of_isSelfAdjoint htr,
    fun h ↦ BimoduleDerivation.isSelfAdjoint_innerDerivation_of_star_eq_neg ℂ h⟩

/-- Every self-adjoint (Hermitian) `ℂ`-derivation of `Matrix N N ℂ` is uniquely realized as
`BimoduleDerivation.innerDerivation ℂ X` for a trace-zero skew-Hermitian matrix `X`. -/
theorem existsUnique_trace_zero_skewAdjoint_innerDerivation
    {D : BimoduleDerivation ℂ (Matrix N N ℂ) (Matrix N N ℂ)} (hD : IsSelfAdjoint D) :
    ∃! X : Matrix N N ℂ, _root_.Matrix.trace X = 0 ∧ Xᴴ = -X ∧
      D = BimoduleDerivation.innerDerivation ℂ X := by
  obtain ⟨X, ⟨hXtr, hXD⟩, huniq⟩ := existsUnique_trace_zero_innerDerivation_of_charZero D
  have hXsa : IsSelfAdjoint (BimoduleDerivation.innerDerivation ℂ X) := hXD ▸ hD
  refine ⟨X, ⟨hXtr, conjTranspose_eq_neg_of_trace_zero_of_isSelfAdjoint hXtr hXsa, hXD⟩, ?_⟩
  rintro Y ⟨hYtr, _, hYD⟩; exact huniq Y ⟨hYtr, hYD⟩
end ComplexMatrix

end Matrix

/-! ### Non-vacuity and non-tautology `[Nontrivial]` witnesses on `Matrix (Fin 2) (Fin 2) ℂ` -/

section Witnesses

/-- Concrete trace-zero skew-Hermitian matrix `diag(i, -i)` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def witnessSkewDiag : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
  _root_.Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then Complex.I else -Complex.I

/-- Definitional formula for `witnessSkewDiag`. -/
theorem witnessSkewDiag_def :
    witnessSkewDiag =
      _root_.Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then Complex.I else -Complex.I := rfl

/-- Entrywise evaluation of `witnessSkewDiag`. -/
@[simp]
theorem witnessSkewDiag_apply (i j : Fin 2) :
    witnessSkewDiag i j =
      if i = j then (if i = 0 then Complex.I else -Complex.I) else 0 := rfl

/-- `witnessSkewDiag` has zero trace. -/
theorem witnessSkewDiag_trace : _root_.Matrix.trace witnessSkewDiag = 0 := by
  simp [witnessSkewDiag, _root_.Matrix.trace_diagonal, Fin.sum_univ_two]

/-- `witnessSkewDiag` is skew-Hermitian (`Xᴴ = -X`). -/
theorem witnessSkewDiag_conjTranspose : witnessSkewDiagᴴ = -witnessSkewDiag := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessSkewDiag, _root_.Matrix.conjTranspose_apply, Complex.star_def]

/-- Positive witness: `BimoduleDerivation.innerDerivation ℂ witnessSkewDiag` lies in
`selfAdjointSubalgebra`. -/
theorem innerDerivation_witnessSkewDiag_mem_selfAdjointSubalgebra :
    BimoduleDerivation.innerDerivation ℂ witnessSkewDiag ∈
      BimoduleDerivation.selfAdjointSubalgebra (_root_.Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [BimoduleDerivation.mem_selfAdjointSubalgebra]
  exact BimoduleDerivation.isSelfAdjoint_innerDerivation_of_star_eq_neg ℂ
    witnessSkewDiag_conjTranspose

/-- Non-triviality witness: `BimoduleDerivation.innerDerivation ℂ witnessSkewDiag` is nonzero
(acting by `2i` on `E_{0, 1}`). -/
theorem innerDerivation_witnessSkewDiag_ne_zero :
    BimoduleDerivation.innerDerivation ℂ witnessSkewDiag ≠ 0 := by
  intro h
  have h01 := DFunLike.congr_fun h (_root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))
  have hentry := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h01
  simp only [BimoduleDerivation.innerDerivation_apply, zero_apply, _root_.Matrix.sub_apply,
    _root_.Matrix.mul_apply, Fin.sum_univ_two, witnessSkewDiag_apply, _root_.Matrix.single,
    _root_.Matrix.of_apply, _root_.Matrix.zero_apply] at hentry
  norm_num [Fin.isValue] at hentry

/-- `BimoduleDerivation ℂ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)` is nontrivial,
witnessed by a nonzero element of `selfAdjointSubalgebra`. -/
theorem exists_ne_zero_mem_selfAdjointSubalgebra :
    ∃ D : BimoduleDerivation ℂ (_root_.Matrix (Fin 2) (Fin 2) ℂ)
        (_root_.Matrix (Fin 2) (Fin 2) ℂ),
      D ≠ 0 ∧ D ∈ BimoduleDerivation.selfAdjointSubalgebra (_root_.Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨BimoduleDerivation.innerDerivation ℂ witnessSkewDiag,
    innerDerivation_witnessSkewDiag_ne_zero,
    innerDerivation_witnessSkewDiag_mem_selfAdjointSubalgebra⟩

/-- Negative witness: `BimoduleDerivation.innerDerivation ℂ (Matrix.single 0 1 1)` is NOT
self-adjoint. -/
theorem not_isSelfAdjoint_innerDerivation_single :
    ¬ IsSelfAdjoint
      (BimoduleDerivation.innerDerivation ℂ
        (_root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))) := by
  intro h
  have htr : _root_.Matrix.trace (_root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) = 0 := by
    simp [_root_.Matrix.trace]
  have hskew := Matrix.conjTranspose_eq_neg_of_trace_zero_of_isSelfAdjoint htr h
  have hentry := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hskew
  simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.single] at hentry

/-- `innerDerivation ℂ (Matrix.single 0 1 1)` is nonzero. -/
theorem innerDerivation_single_ne_zero :
    BimoduleDerivation.innerDerivation ℂ
        (_root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) ≠ 0 := by
  intro h
  have h00 := DFunLike.congr_fun h (_root_.Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
  have hentry := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h00
  simp only [BimoduleDerivation.innerDerivation_apply, zero_apply, _root_.Matrix.sub_apply,
    _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.single, _root_.Matrix.of_apply,
    _root_.Matrix.zero_apply] at hentry
  norm_num [Fin.isValue] at hentry

/-- Non-tautology witness: there exists a complex derivation of `Matrix (Fin 2) (Fin 2) ℂ` that
is not self-adjoint (hence not in `selfAdjointSubalgebra`). -/
theorem exists_not_isSelfAdjoint_bimoduleDerivation :
    ∃ D : BimoduleDerivation ℂ (_root_.Matrix (Fin 2) (Fin 2) ℂ)
        (_root_.Matrix (Fin 2) (Fin 2) ℂ),
      ¬ IsSelfAdjoint D ∧
        D ∉ BimoduleDerivation.selfAdjointSubalgebra (_root_.Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨BimoduleDerivation.innerDerivation ℂ (_root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)),
    not_isSelfAdjoint_innerDerivation_single, not_isSelfAdjoint_innerDerivation_single⟩

/-! ### Diamond-freedom verification examples -/

example (A : Type*) [Ring A] [Algebra ℂ A] : Module ℂ (BimoduleDerivation ℂ A A) := inferInstance

example (A : Type*) [Ring A] [Algebra ℂ A] : Module ℝ (BimoduleDerivation ℂ A A) := inferInstance

example (A : Type*) [Ring A] [Algebra ℂ A] : LieAlgebra ℂ (BimoduleDerivation ℂ A A) :=
  inferInstance

example (A : Type*) [Ring A] [Algebra ℂ A] : LieAlgebra ℝ (BimoduleDerivation ℂ A A) :=
  inferInstance

example (A : Type*) [Ring A] [Algebra ℂ A] :
    (BimoduleDerivation.instModuleBimoduleDerivation (R := ℝ) (k := ℂ) (A := A) (M := A)) =
      Module.complexToReal (BimoduleDerivation ℂ A A) := rfl

example (N : Type*) [Fintype N] [DecidableEq N] :
    LieAlgebra ℝ (BimoduleDerivation ℂ (_root_.Matrix N N ℂ) (_root_.Matrix N N ℂ)) :=
  inferInstance

example (N : Type*) [Fintype N] [DecidableEq N] :
    LieAlgebra ℂ (BimoduleDerivation ℂ (_root_.Matrix N N ℂ) (_root_.Matrix N N ℂ)) :=
  inferInstance

example (N : Type*) [Fintype N] [DecidableEq N] :
    (BimoduleDerivation.instModuleBimoduleDerivation (R := ℝ) (k := ℂ)
      (A := _root_.Matrix N N ℂ) (M := _root_.Matrix N N ℂ)).toSMul =
    (Module.complexToReal
      (BimoduleDerivation ℂ (_root_.Matrix N N ℂ) (_root_.Matrix N N ℂ))).toSMul := rfl

end Witnesses

end TauCeti
