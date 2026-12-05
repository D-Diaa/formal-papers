/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.ReesAlgebra.FiberCone
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Node.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.Node.BranchSequence
import TauCeti.RingTheory.Node.TangentCone
import TauCeti.RingTheory.RegularLocalRing.Parabola

/-!
# Northcott–Rees Reductions, Hilbert–Samuel Multiplicity, and the Nodal Tangent Cone

For a local ring `(A, 𝔪)` with residue field `κ = A ⧸ 𝔪` and quadratic nodal presentation
`PaperLib.IsLocalRing.IsQuadraticNode x y a b`, we establish `(x) * 𝔪 = 𝔪²`, reduction number and
analytic spread `1`, periodicity `𝔪 / 𝔪² ≃ₗ 𝔪 ^ (n + 1) / 𝔪 ^ (n + 2)` of `κ`-rank `2`, colengths
`2 * n + 1`, `e₀(𝔪, A) = 2` and `e₁(𝔪, A) = 1`, `TangentConeModel a b ≃ₐ[κ] 𝔪.AssociatedGraded`,
`TauCeti.NodeAlgebra κ 0 ≃ₐ[κ] 𝔪.AssociatedGraded`, reducedness and domain dichotomy under
`IsUnit (discrim a b 1)`, and `[Nontrivial]` witnesses over `ℚ`.

## Main declarations
* `PaperLib.Ideal.instModuleResidueFieldGradedPieceMaximalIdeal`,
  `PaperLib.Ideal.AssociatedGraded.instAlgebraResidueField`,
  `PaperLib.IsLocalRing.IsQuadraticNode`,
  `PaperLib.IsLocalRing.exists_isQuadraticNode_of_isUnit_det_hessian`,
  `PaperLib.IsLocalRing.tangentQuadPoly`,
  `PaperLib.IsLocalRing.TangentConeModel` (`mk`, `coord`, `lift`, `hom_ext`).
* `PaperLib.IsLocalRing.IsQuadraticNode`: `sq_mem_span_singleton_mul_maximalIdeal`,
  `span_singleton_mul_maximalIdeal_eq_sq`, `maximalIdeal_pow_succ_eq`,
  `maximalIdeal_pow_succ_eq_span_pair`, `isReductionOn_span_singleton_maximalIdeal`,
  `reductionNumberOn_span_singleton_maximalIdeal`, `analyticSpread_maximalIdeal`,
  `gradedPieceMulPowEquiv`, `gradedPieceOneLinearEquiv`, `gradedPieceOneBasis`,
  `finrank_gradedPiece_succ`, `length_quotient_maximalIdeal_pow_succ`, `nodalHilbertSeq`,
  `hasHilbertCoeffs_adicFiltration_maximalIdeal`, `hilbertCoeff_zero_maximalIdeal`,
  `hilbertCoeff_one_maximalIdeal`, `tangentConeModelEquiv`, `nodeAlgebraZeroEquivAssociatedGraded`,
  `nodeAlgebraZeroEquivAssociatedGradedOfDiscrim`, `isReduced_associatedGraded`,
  `isDomain_associatedGraded_iff`, `isDomain_associatedGraded_iff_not_exists_root`; plus
  `PaperLib.IsLocalRing.finrank_gradedPiece_zero`,
  `PaperLib.IsLocalRing.length_quotient_maximalIdeal_pow_zero`,
  `PaperLib.IsLocalRing.analyticSpread_maximalIdeal_of_isUnit_det_hessian`,
  `PaperLib.IsLocalRing.hilbertCoeff_maximalIdeal_of_isUnit_det_hessian`.
* `PaperLib.IsLocalRing.ratPlaneOrigin`, `PaperLib.IsLocalRing.RatPlaneLocal`,
  `PaperLib.IsLocalRing.ratPlaneCurveElem`, `PaperLib.IsLocalRing.ratPlaneCurveIdeal`,
  `PaperLib.IsLocalRing.RatPlaneCurveQuot`, `PaperLib.IsLocalRing.ratPlaneCurvePolyMk`,
  `PaperLib.IsLocalRing.isQuadraticNode_ratPlaneCurveQuot`,
  `PaperLib.IsLocalRing.isQuadraticNode_ratSplitNode`,
  `PaperLib.IsLocalRing.isReduced_associatedGraded_ratSplitNode`,
  `PaperLib.IsLocalRing.not_isDomain_associatedGraded_ratSplitNode`,
  `PaperLib.IsLocalRing.isDomain_associatedGraded_ratCircleNode`,
  `PaperLib.IsLocalRing.not_isQuadraticNode_localization_span_X_rat`,
  `PaperLib.IsLocalRing.isQuadraticNode_ratCusp`,
  `PaperLib.IsLocalRing.not_isReduced_associatedGraded_ratCusp`.
-/

public section
noncomputable section
open IsLocalRing Polynomial TensorProduct DirectSum
open scoped DirectSum

namespace PaperLib

namespace Ideal
/-- Canonical `ResidueField A`-vector space structure on `(maximalIdeal A).GradedPiece n`. -/
scoped instance instModuleResidueFieldGradedPieceMaximalIdeal {A : Type*} [CommRing A]
    [IsLocalRing A] (n : ℕ) :
    Module (IsLocalRing.ResidueField A) ((maximalIdeal A).GradedPiece n) :=
  Module.compHom _ <| Ideal.Quotient.lift (maximalIdeal A)
    (algebraMap A (Module.End A ((maximalIdeal A).GradedPiece n))) fun r hr ↦ LinearMap.ext fun z ↦
      Submodule.Quotient.induction_on _ z fun x ↦ by
        change r • (Submodule.Quotient.mk x : (maximalIdeal A).GradedPiece n) = 0
        rw [← Submodule.Quotient.mk_smul (R := A), Ideal.gradedPiece_mk_eq_zero_iff,
          SetLike.val_smul, smul_eq_mul, pow_succ']; exact Ideal.mul_mem_mul hr x.2

/-- Scalar-tower `IsScalarTower A (ResidueField A) ((maximalIdeal A).GradedPiece n)`. -/
scoped instance instIsScalarTowerResidueFieldGradedPieceMaximalIdeal {A : Type*} [CommRing A]
    [IsLocalRing A] (n : ℕ) :
    IsScalarTower A (IsLocalRing.ResidueField A) ((maximalIdeal A).GradedPiece n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Scalar multiplication by `IsLocalRing.residue A r` on `GradedPiece n` agrees with `r • z`. -/
@[simp] lemma residue_smul_gradedPiece {A : Type*} [CommRing A] [IsLocalRing A] (n : ℕ) (r : A)
    (z : (maximalIdeal A).GradedPiece n) : IsLocalRing.residue A r • z = r • z := (rfl)

/-- Canonical `ResidueField A`-algebra structure on `(maximalIdeal A).AssociatedGraded`. -/
scoped instance AssociatedGraded.instAlgebraResidueField {A : Type*} [CommRing A] [IsLocalRing A] :
    Algebra (IsLocalRing.ResidueField A) (maximalIdeal A).AssociatedGraded :=
  inferInstanceAs (Algebra (A ⧸ maximalIdeal A) (maximalIdeal A).AssociatedGraded)

/-- Scalar-tower `IsScalarTower A (ResidueField A) (maximalIdeal A).AssociatedGraded`. -/
scoped instance AssociatedGraded.instIsScalarTowerResidueField {A : Type*} [CommRing A]
    [IsLocalRing A] :
    IsScalarTower A (IsLocalRing.ResidueField A) (maximalIdeal A).AssociatedGraded :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- `algebraMap (ResidueField A) (maximalIdeal A).AssociatedGraded` composed with `residue A` is
`algebraMap A _`. -/
@[simp] lemma AssociatedGraded.algebraMap_residue {A : Type*} [CommRing A] [IsLocalRing A] (r : A) :
    algebraMap (IsLocalRing.ResidueField A) (maximalIdeal A).AssociatedGraded
      (IsLocalRing.residue A r) = algebraMap A _ r := (rfl)
end Ideal

open scoped PaperLib.Ideal PaperLib.Ideal.AssociatedGraded

namespace IsLocalRing
section QuadraticNodeDefs
variable {A : Type*} [CommRing A] [IsLocalRing A]
/-- Predicate that `(x, y, a, b) ∈ A⁴` is a normalized quadratic nodal presentation of `(A, 𝔪)`. -/
def IsQuadraticNode (x y a b : A) : Prop := maximalIdeal A = Ideal.span {x, y} ∧
  x ∈ nonZeroDivisors A ∧ ¬ (maximalIdeal A).IsPrincipal ∧ a * x ^ 2 + b * x * y + y ^ 2 = 0

/-- Definitional characterization of `PaperLib.IsLocalRing.IsQuadraticNode`. -/
theorem isQuadraticNode_def (x y a b : A) : IsQuadraticNode x y a b = (maximalIdeal A =
  Ideal.span {x, y} ∧ x ∈ nonZeroDivisors A ∧ ¬ (maximalIdeal A).IsPrincipal ∧
    a * x ^ 2 + b * x * y + y ^ 2 = 0) := (rfl)

/-- Equivalence unfolding `PaperLib.IsLocalRing.IsQuadraticNode` into its four defining
conditions. -/
@[grind =] theorem isQuadraticNode_iff (x y a b : A) : IsQuadraticNode x y a b ↔
  maximalIdeal A = Ideal.span {x, y} ∧ x ∈ nonZeroDivisors A ∧ ¬ (maximalIdeal A).IsPrincipal ∧
    a * x ^ 2 + b * x * y + y ^ 2 = 0 := Iff.rfl
namespace IsQuadraticNode
variable {x y a b : A}
/-- In a quadratic nodal presentation, `maximalIdeal A = Ideal.span {x, y}`. -/
theorem maximalIdeal_eq (h : IsQuadraticNode x y a b) : maximalIdeal A = Ideal.span {x, y} := h.1

/-- In a quadratic nodal presentation, `x ∈ nonZeroDivisors A`. -/
theorem mem_nonZeroDivisors (h : IsQuadraticNode x y a b) : x ∈ nonZeroDivisors A := h.2.1

/-- In a quadratic nodal presentation, `maximalIdeal A` is not principal. -/
theorem not_isPrincipal_maximalIdeal (h : IsQuadraticNode x y a b) :
    ¬ (maximalIdeal A).IsPrincipal := h.2.2.1

/-- Defining quadratic relation `a * x ^ 2 + b * x * y + y ^ 2 = 0` of a quadratic node. -/
theorem relation (h : IsQuadraticNode x y a b) : a * x ^ 2 + b * x * y + y ^ 2 = 0 := h.2.2.2

/-- The first coordinate `x` belongs to `maximalIdeal A`. -/
theorem fst_mem_maximalIdeal (h : IsQuadraticNode x y a b) : x ∈ maximalIdeal A :=
  h.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_insert x {y})

/-- The second coordinate `y` belongs to `maximalIdeal A`. -/
theorem snd_mem_maximalIdeal (h : IsQuadraticNode x y a b) : y ∈ maximalIdeal A :=
  h.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_insert_of_mem x rfl)

/-- Multiplication on the left by `x` is injective on `A`. -/
theorem mul_left_injective (h : IsQuadraticNode x y a b) : Function.Injective (x * · : A → A) :=
  fun u v huv ↦ sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp h.mem_nonZeroDivisors (u - v)
    (by linear_combination huv))
end IsQuadraticNode
/-- Model tangent-cone quadratic polynomial `ā X₀² + b̄ X₀ X₁ + X₁² ∈ (ResidueField A)[X₀, X₁]`. -/
def tangentQuadPoly (a b : A) : MvPolynomial (Fin 2) (ResidueField A) :=
  MvPolynomial.C (residue A a) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (residue A b) * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2

/-- Definitional characterization of `PaperLib.IsLocalRing.tangentQuadPoly`. -/
theorem tangentQuadPoly_def (a b : A) : tangentQuadPoly a b = MvPolynomial.C (residue A a) *
  MvPolynomial.X 0 ^ 2 + MvPolynomial.C (residue A b) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 1 ^ 2 := (rfl)

/-- Algebra evaluation of `tangentQuadPoly a b` at `f : Fin 2 → B`. -/
@[simp, grind =] theorem aeval_tangentQuadPoly {B : Type*} [CommRing B] [Algebra (ResidueField A) B]
    (a b : A) (f : Fin 2 → B) : MvPolynomial.aeval f (tangentQuadPoly a b) = algebraMap _ B
      (residue A a) * f 0 ^ 2 + algebraMap _ B (residue A b) * f 0 * f 1 + f 1 ^ 2 := by
  simp [tangentQuadPoly]

/-- Evaluation of `tangentQuadPoly a b` at `f : Fin 2 → ResidueField A`. -/
@[simp, grind =] theorem eval_tangentQuadPoly (a b : A) (f : Fin 2 → ResidueField A) :
    MvPolynomial.eval f (tangentQuadPoly a b) =
      residue A a * f 0 ^ 2 + residue A b * f 0 * f 1 + f 1 ^ 2 := by simp [tangentQuadPoly]

/-- Model tangent-cone algebra `(ResidueField A)[X₀, X₁] ⧸ (tangentQuadPoly a b)`. -/
@[expose] def TangentConeModel (a b : A) : Type _ :=
  MvPolynomial (Fin 2) (ResidueField A) ⧸ Ideal.span {tangentQuadPoly a b}
namespace TangentConeModel
variable (a b : A)
/-- Commutative ring structure on `TangentConeModel a b`. -/
instance instCommRing : CommRing (TangentConeModel a b) :=
  inferInstanceAs (CommRing (_ ⧸ Ideal.span {tangentQuadPoly a b}))

/-- Canonical `ResidueField A`-algebra structure on `TangentConeModel a b`. -/
instance instAlgebraResidueField : Algebra (ResidueField A) (TangentConeModel a b) :=
  inferInstanceAs (Algebra (ResidueField A) (_ ⧸ Ideal.span {tangentQuadPoly a b}))

/-- Canonical surjective `ResidueField A`-algebra projection onto `TangentConeModel a b`. -/
def mk : MvPolynomial (Fin 2) (ResidueField A) →ₐ[ResidueField A] TangentConeModel a b :=
  Ideal.Quotient.mkₐ (ResidueField A) (Ideal.span {tangentQuadPoly a b})

/-- Definitional characterization of `TangentConeModel.mk a b`. -/
theorem mk_def : mk a b = Ideal.Quotient.mkₐ _ (Ideal.span {tangentQuadPoly a b}) := (rfl)

/-- `TangentConeModel.mk a b` is surjective. -/
theorem mk_surjective : Function.Surjective (mk a b) := Ideal.Quotient.mk_surjective

/-- The kernel of `TangentConeModel.mk a b` is `Ideal.span {tangentQuadPoly a b}`. -/
@[simp] theorem ker_mk : RingHom.ker (mk a b : _ →+* TangentConeModel a b) =
    Ideal.span {tangentQuadPoly a b} := Ideal.mk_ker

/-- The `i`-th coordinate generator `X̄_i` of `TangentConeModel a b`. -/
def coord (i : Fin 2) : TangentConeModel a b := mk a b (MvPolynomial.X i)

/-- Definitional characterization of `TangentConeModel.coord a b i`. -/
theorem coord_def (i : Fin 2) : coord a b i = mk a b (MvPolynomial.X i) := (rfl)

/-- `TangentConeModel.mk a b` maps `MvPolynomial.X i` to `coord a b i`. -/
@[simp, grind =] theorem mk_X (i : Fin 2) : mk a b (MvPolynomial.X i) = coord a b i := (rfl)

/-- The coordinate generators of `TangentConeModel a b` satisfy the model quadratic relation. -/
@[simp] theorem quadratic_relation :
    algebraMap (ResidueField A) (TangentConeModel a b) (residue A a) * coord a b 0 ^ 2 +
      algebraMap _ _ (residue A b) * coord a b 0 * coord a b 1 + coord a b 1 ^ 2 = 0 := by
  have h0 : mk a b (tangentQuadPoly a b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  simpa only [tangentQuadPoly, map_add, map_mul, map_pow, mk_X, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes] using h0
section Lift
variable {a b} {B : Type*} [CommRing B] [Algebra (ResidueField A) B] (u v : B)
private lemma aeval_eq_zero_of_mem
    (h : algebraMap _ B (residue A a) * u ^ 2 + algebraMap _ B (residue A b) * u * v + v ^ 2 = 0)
    (p : MvPolynomial (Fin 2) (ResidueField A)) (hp : p ∈ Ideal.span {tangentQuadPoly a b}) :
    MvPolynomial.aeval ![u, v] p = 0 :=
  RingHom.mem_ker.mp <| (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr <| by
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_tangentQuadPoly,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h) hp

variable (a b) in
/-- Universal `ResidueField A`-algebra lift out of `TangentConeModel a b`. -/
def lift
    (h : algebraMap _ B (residue A a) * u ^ 2 + algebraMap _ B (residue A b) * u * v + v ^ 2 = 0) :
    TangentConeModel a b →ₐ[ResidueField A] B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![u, v]) (aeval_eq_zero_of_mem u v h)

variable (a b) in
/-- Composing `TangentConeModel.lift` with `TangentConeModel.mk` yields
`MvPolynomial.aeval ![u, v]`. -/
@[simp, grind =] theorem lift_mk
    (h : algebraMap _ B (residue A a) * u ^ 2 + algebraMap _ B (residue A b) * u * v + v ^ 2 = 0)
    (p : MvPolynomial (Fin 2) (ResidueField A)) :
    lift a b u v h (mk a b p) = MvPolynomial.aeval ![u, v] p :=
  AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp _ _ (aeval_eq_zero_of_mem u v h)) p

variable (a b) in
/-- `TangentConeModel.lift` maps `coord a b i` to `![u, v] i`. -/
@[simp, grind =] theorem lift_coord
    (h : algebraMap _ B (residue A a) * u ^ 2 + algebraMap _ B (residue A b) * u * v + v ^ 2 = 0)
    (i : Fin 2) : lift a b u v h (coord a b i) = ![u, v] i := by
  rw [← mk_X, lift_mk, MvPolynomial.aeval_X]

variable (a b) in
/-- `TangentConeModel.lift` maps `coord a b 0` to `u`. -/
theorem lift_coord_zero
    (h : algebraMap _ B (residue A a) * u ^ 2 + algebraMap _ B (residue A b) * u * v + v ^ 2 = 0) :
    lift a b u v h (coord a b 0) = u := by simp

variable (a b) in
/-- `TangentConeModel.lift` maps `coord a b 1` to `v`. -/
theorem lift_coord_one
    (h : algebraMap _ B (residue A a) * u ^ 2 + algebraMap _ B (residue A b) * u * v + v ^ 2 = 0) :
    lift a b u v h (coord a b 1) = v := by simp
end Lift
/-- Algebra homomorphisms out of `TangentConeModel a b` are determined by `coord a b 0, 1`. -/
@[ext] theorem hom_ext {B : Type*} [CommRing B] [Algebra (ResidueField A) B]
    {f g : TangentConeModel a b →ₐ[ResidueField A] B}
    (h₀ : f (coord a b 0) = g (coord a b 0)) (h₁ : f (coord a b 1) = g (coord a b 1)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; exacts [h₀, h₁])
end TangentConeModel
end QuadraticNodeDefs
end IsLocalRing

namespace IsLocalRing
section ReductionAndHilbert
variable {A : Type*} [CommRing A] [IsLocalRing A]
private def gradedPieceZeroResidueEquiv :
    (maximalIdeal A).GradedPiece 0 ≃ₗ[ResidueField A] ResidueField A :=
  { (maximalIdeal A).gradedPieceZeroEquiv with
    map_smul' := fun q z ↦ by
      obtain ⟨r, rfl⟩ := residue_surjective q
      exact (maximalIdeal A).gradedPieceZeroEquiv.map_smul r z }

/-- `(maximalIdeal A).GradedPiece 0` has `ResidueField A`-dimension `1`. -/
theorem finrank_gradedPiece_zero :
    Module.finrank (ResidueField A) ((maximalIdeal A).GradedPiece 0) = 1 := by
  rw [(gradedPieceZeroResidueEquiv (A := A)).finrank_eq, Module.finrank_self]

/-- For any local ring `A`, `A ⧸ maximalIdeal A ^ 0` has `A`-module length `0`. -/
theorem length_quotient_maximalIdeal_pow_zero : Module.length A (A ⧸ maximalIdeal A ^ 0) = 0 := by
  have : Subsingleton (A ⧸ maximalIdeal A ^ 0) :=
    Ideal.Quotient.subsingleton_iff.mpr ((pow_zero (maximalIdeal A)).trans Ideal.one_eq_top)
  exact Module.length_eq_zero
namespace IsQuadraticNode
variable {x y a b : A}
/-- In a quadratic node, `y ^ 2 = -x * (a * x + b * y) ∈ Ideal.span {x} * maximalIdeal A`. -/
theorem sq_mem_span_singleton_mul_maximalIdeal (h : IsQuadraticNode x y a b) :
    y ^ 2 ∈ Ideal.span {x} * maximalIdeal A :=
  Ideal.mem_span_singleton_mul.mpr ⟨-(a * x + b * y), neg_mem (add_mem
    (Ideal.mul_mem_left _ _ h.fst_mem_maximalIdeal)
    (Ideal.mul_mem_left _ _ h.snd_mem_maximalIdeal)), by linear_combination -h.relation⟩

/-- **Northcott–Rees degree-`1` reduction identity**: `(x) * 𝔪 = 𝔪²`. -/
theorem span_singleton_mul_maximalIdeal_eq_sq (h : IsQuadraticNode x y a b) :
    Ideal.span {x} * maximalIdeal A = maximalIdeal A ^ 2 := by
  refine le_antisymm (sq (maximalIdeal A) ▸ Ideal.mul_mono_left
    ((Ideal.span_singleton_le_iff_mem _).mpr h.fst_mem_maximalIdeal)) ?_
  conv_lhs => rw [h.maximalIdeal_eq, sq, Ideal.span_mul_span]
  refine Ideal.span_le.mpr ?_; rintro z ⟨u, hu, v, hv, rfl⟩
  change u * v ∈ Ideal.span {x} * maximalIdeal A; rcases Set.mem_insert_iff.mp hu with rfl | hu'
  · exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self u)
      (h.maximalIdeal_eq ▸ Ideal.subset_span hv)
  · obtain rfl := Set.mem_singleton_iff.mp hu'; rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact mul_comm u v ▸
        Ideal.mul_mem_mul (Ideal.mem_span_singleton_self v) h.snd_mem_maximalIdeal
    · obtain rfl := Set.mem_singleton_iff.mp hv'
      simpa only [sq] using h.sq_mem_span_singleton_mul_maximalIdeal

/-- Exact power formula `𝔪 ^ (n + 1) = (x) ^ n * 𝔪` for every `n : ℕ`. -/
theorem maximalIdeal_pow_succ_eq (h : IsQuadraticNode x y a b) (n : ℕ) :
    maximalIdeal A ^ (n + 1) = Ideal.span {x} ^ n * maximalIdeal A := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ (maximalIdeal A) (n + 1), ih, mul_assoc, ← sq,
      ← h.span_singleton_mul_maximalIdeal_eq_sq, ← mul_assoc, ← pow_succ]

/-- Explicit two-generator presentation `𝔪 ^ (n + 1) = Ideal.span {x ^ (n + 1), x ^ n * y}`. -/
theorem maximalIdeal_pow_succ_eq_span_pair (h : IsQuadraticNode x y a b) (n : ℕ) :
    maximalIdeal A ^ (n + 1) = Ideal.span {x ^ (n + 1), x ^ n * y} := by
  rw [h.maximalIdeal_pow_succ_eq n, Ideal.span_singleton_pow, h.maximalIdeal_eq,
    Ideal.span_mul_span]; congr 1; ext z
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff, exists_eq_left]
  exact ⟨by rintro ⟨v, rfl | rfl, rfl⟩; exacts [.inl (pow_succ v n).symm, .inr rfl],
    by rintro (rfl | rfl); exacts [⟨x, .inl rfl, (pow_succ x n).symm⟩, ⟨y, .inr rfl, rfl⟩]⟩

/-- `Ideal.span {x}` is a Northcott–Rees reduction of `maximalIdeal A` on `A`. -/
theorem isReductionOn_span_singleton_maximalIdeal (h : IsQuadraticNode x y a b) :
    (Ideal.span {x}).IsReductionOn (maximalIdeal A) A :=
  (Ideal.isReductionOn_ring_iff _ _).mpr
    ⟨(Ideal.span_singleton_le_iff_mem _).mpr h.fst_mem_maximalIdeal, 1,
      by simpa only [pow_one] using h.span_singleton_mul_maximalIdeal_eq_sq⟩

/-- The reduction number of `maximalIdeal A` with respect to `Ideal.span {x}` on `A` equals `1`. -/
theorem reductionNumberOn_span_singleton_maximalIdeal (h : IsQuadraticNode x y a b) :
    (Ideal.span {x}).reductionNumberOn (maximalIdeal A) A = 1 := by
  have hred := h.isReductionOn_span_singleton_maximalIdeal
  refine le_antisymm ((hred.reductionNumberOn_le_iff 1).mpr <| by
    simpa only [pow_one, smul_eq_mul, Ideal.mul_top] using h.span_singleton_mul_maximalIdeal_eq_sq)
    ((hred.le_reductionNumberOn_iff 1).mpr fun k hk ↦ ?_)
  obtain rfl := Nat.lt_one_iff.mp hk; simp only [zero_add, pow_zero, Ideal.one_eq_top, smul_eq_mul,
    Ideal.mul_top, pow_one]; exact fun heq ↦ h.not_isPrincipal_maximalIdeal ⟨x, heq.symm⟩

private noncomputable def principalReesPolyEquiv {R : Type*} [CommRing R] {a : R}
    (ha : Function.Injective (a * · : R → R)) :
    R[X] ≃ₐ[R] reesAlgebra (Ideal.span {a}) := by
  let f : R[X] →ₐ[R] reesAlgebra (Ideal.span {a}) :=
    Polynomial.aeval (reesAlgebra.monomialDegreeOne (Ideal.mem_span_singleton_self a))
  have hcoeff : ∀ (p : R[X]) (n : ℕ), ((f p : reesAlgebra (Ideal.span {a})) : R[X]).coeff n =
      a ^ n * p.coeff n := by
    intro p n
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Subalgebra.coe_add, coeff_add, coeff_add, hp, hq, mul_add]
    | monomial k c =>
      rw [show f (monomial k c) =
          Polynomial.aeval (reesAlgebra.monomialDegreeOne (Ideal.mem_span_singleton_self a))
            (monomial k c) from rfl,
        aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq,
        Subalgebra.coe_pow, reesAlgebra.coe_monomialDegreeOne, monomial_pow, one_mul,
        C_mul_monomial, coeff_monomial, coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with hkn
      · subst hkn; exact mul_comm c (a ^ k)
      · rw [mul_zero]
  refine AlgEquiv.ofBijective f ⟨fun p q hpq ↦ ?_, fun y ↦ ?_⟩
  · ext n
    apply IsLeftRegular.pow n ha
    simpa only [hcoeff] using
      congr_arg (fun z : reesAlgebra (Ideal.span {a}) ↦ (z : R[X]).coeff n) hpq
  · have hmem : ∀ n : ℕ, ∃ c : R, (y : R[X]).coeff n = a ^ n * c := by
      intro n
      have hyn : (y : R[X]).coeff n ∈ Ideal.span {a ^ n} := by
        rw [← Ideal.span_singleton_pow]
        exact (mem_reesAlgebra_iff _ _).mp y.2 n
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hyn
      exact ⟨c, hc⟩
    choose c hc using hmem
    refine ⟨∑ n ∈ (y : R[X]).support, monomial n (c n), Subtype.ext ?_⟩
    ext n
    rw [hcoeff]
    have hsum : (∑ k ∈ (y : R[X]).support, monomial k (c k)).coeff n =
        ∑ k ∈ (y : R[X]).support, (monomial k (c k)).coeff n :=
      map_sum (Polynomial.lcoeff R n) _ _
    rw [hsum]
    simp_rw [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · exact (hc n).symm
    · rw [mul_zero, Polynomial.notMem_support_iff.mp hn]

/-- In a quadratic node `(A, 𝔪)`, `(maximalIdeal A).analyticSpread = 1`. -/
theorem analyticSpread_maximalIdeal (h : IsQuadraticNode x y a b) :
    (maximalIdeal A).analyticSpread = 1 := by
  rw [← h.isReductionOn_span_singleton_maximalIdeal.analyticSpread_eq
    (h.maximalIdeal_eq ▸ Submodule.fg_span (Set.toFinite _))]
  let e1 :=
    (reesAlgebra.tensorQuotientEquivFiberCone (Ideal.span {x}) (maximalIdeal A)).toRingEquiv.symm
  let e2 := (Algebra.TensorProduct.congr (AlgEquiv.refl : (A ⧸ maximalIdeal A) ≃ₐ[A] _)
    (principalReesPolyEquiv h.mul_left_injective).symm).toRingEquiv
  let e3 := (polyEquivTensor A (A ⧸ maximalIdeal A)).symm.toRingEquiv
  let eκ : (A ⧸ maximalIdeal A)[X] ≃+* (ResidueField A)[X] := RingEquiv.refl _
  rw [Ideal.analyticSpread_def, ringKrullDim_eq_of_ringEquiv (((e1.trans e2).trans e3).trans eκ),
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

private lemma pow_mul_left_injective (h : IsQuadraticNode x y a b) (n : ℕ) :
    Function.Injective (x ^ n * · : A → A) := by
  induction n with
  | zero => intro u v huv; simpa only [pow_zero, one_mul] using huv
  | succ n ih => exact fun u v huv ↦ ih (h.mul_left_injective
      (by simpa only [pow_succ', mul_assoc] using huv))

/-- For `z ∈ maximalIdeal A` and `n : ℕ`, `x ^ n * z ∈ maximalIdeal A ^ (n + 1)`. -/
theorem pow_mul_mem_maximalIdeal_pow_succ (h : IsQuadraticNode x y a b) (n : ℕ) {z : A}
    (hz : z ∈ maximalIdeal A) : x ^ n * z ∈ maximalIdeal A ^ (n + 1) :=
  h.maximalIdeal_pow_succ_eq n ▸ Ideal.span_singleton_pow x n ▸
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ n)) hz

private def powMulMap (h : IsQuadraticNode x y a b) (n : ℕ) :
    ↥(maximalIdeal A ^ 1) →ₗ[A] ↥(maximalIdeal A ^ (n + 1)) where
  toFun z := ⟨x ^ n * z.1, h.pow_mul_mem_maximalIdeal_pow_succ n (by simpa [pow_one] using z.2)⟩
  map_add' u v := Subtype.ext (mul_add (x ^ n) u.1 v.1)
  map_smul' r u := Subtype.ext <| by
    simp only [SetLike.val_smul, smul_eq_mul, RingHom.id_apply]; ring

private lemma powMulMap_bijective (h : IsQuadraticNode x y a b) (n : ℕ) :
    Function.Bijective (h.powMulMap n) := by
  refine ⟨fun u v huv ↦ Subtype.ext (h.pow_mul_left_injective n (congrArg Subtype.val huv)),
    fun w ↦ ?_⟩
  have hw : w.1 ∈ Ideal.span {x ^ n} * maximalIdeal A := by
    rw [← Ideal.span_singleton_pow, ← h.maximalIdeal_pow_succ_eq n]; exact w.2
  obtain ⟨z, hz, hwz⟩ := Ideal.mem_span_singleton_mul.mp hw
  exact ⟨⟨z, by simpa only [pow_one] using hz⟩, Subtype.ext hwz⟩

/-- **Normal-cone periodicity (`A`-linear)**: `𝔪 / 𝔪² ≃ₗ[A] 𝔪 ^ (n + 1) / 𝔪 ^ (n + 2)`. -/
def gradedPieceMulPowEquiv (h : IsQuadraticNode x y a b) (n : ℕ) :
    (maximalIdeal A).GradedPiece 1 ≃ₗ[A] (maximalIdeal A).GradedPiece (n + 1) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective (h.powMulMap n) (h.powMulMap_bijective n))
    <| by
      ext w; rw [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
      refine ⟨?_, fun hw ↦ ?_⟩
      · rintro ⟨z, hz, rfl⟩
        rw [Submodule.mem_comap, Submodule.subtype_apply,
          ← h.span_singleton_mul_maximalIdeal_eq_sq] at hz
        change x ^ n * z.1 ∈ maximalIdeal A ^ (n + 2)
        rw [h.maximalIdeal_pow_succ_eq (n + 1), pow_succ, mul_assoc, Ideal.span_singleton_pow]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ n)) hz
      · obtain ⟨z, rfl⟩ := (h.powMulMap_bijective n).2 w; refine ⟨z, ?_, rfl⟩
        rw [Submodule.mem_comap, Submodule.subtype_apply, ← h.span_singleton_mul_maximalIdeal_eq_sq]
        change x ^ n * z.1 ∈ maximalIdeal A ^ (n + 2) at hw
        rw [h.maximalIdeal_pow_succ_eq (n + 1), pow_succ, mul_assoc, Ideal.span_singleton_pow] at hw
        obtain ⟨u, hu, hxu⟩ := Ideal.mem_span_singleton_mul.mp hw
        exact h.pow_mul_left_injective n hxu.symm ▸ hu

/-- `gradedPieceMulPowEquiv` sends the class of `z ∈ 𝔪` to the class of
`x ^ n * z ∈ 𝔪 ^ (n + 1)`. -/
@[simp, grind =] theorem gradedPieceMulPowEquiv_mk (h : IsQuadraticNode x y a b) (n : ℕ)
    (z : ↥(maximalIdeal A ^ 1)) : h.gradedPieceMulPowEquiv n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨x ^ n * z.1,
        h.pow_mul_mem_maximalIdeal_pow_succ n (by simpa only [pow_one] using z.2)⟩ := (rfl)

/-- **Normal-cone periodicity (`ResidueField A`-linear)**:
`𝔪 / 𝔪² ≃ₗ[ResidueField A] 𝔪 ^ (n + 1) / 𝔪 ^ (n + 2)`. -/
def gradedPieceOneLinearEquiv (h : IsQuadraticNode x y a b) (n : ℕ) :
    (maximalIdeal A).GradedPiece 1 ≃ₗ[ResidueField A] (maximalIdeal A).GradedPiece (n + 1) :=
  { h.gradedPieceMulPowEquiv n with
    map_smul' := fun q z ↦ by
      obtain ⟨r, rfl⟩ := residue_surjective q; exact (h.gradedPieceMulPowEquiv n).map_smul r z }

/-- `gradedPieceOneLinearEquiv` sends `[z] ∈ 𝔪 / 𝔪²` to `[x ^ n * z] ∈ 𝔪^(n + 1) / 𝔪^(n + 2)`. -/
@[simp, grind =] theorem gradedPieceOneLinearEquiv_mk (h : IsQuadraticNode x y a b) (n : ℕ)
    (z : ↥(maximalIdeal A ^ 1)) : h.gradedPieceOneLinearEquiv n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨x ^ n * z.1,
        h.pow_mul_mem_maximalIdeal_pow_succ n (by simpa only [pow_one] using z.2)⟩ := (rfl)

private def cotangentPairVec (h : IsQuadraticNode x y a b) :
    Fin 2 → (maximalIdeal A).GradedPiece 1 :=
  ![Submodule.Quotient.mk ⟨x, by simpa only [pow_one] using h.fst_mem_maximalIdeal⟩,
    Submodule.Quotient.mk ⟨y, by simpa only [pow_one] using h.snd_mem_maximalIdeal⟩]

/-- Canonical `ResidueField A`-basis `![[x], [y]]` of `(maximalIdeal A).GradedPiece 1`. -/
def gradedPieceOneBasis (h : IsQuadraticNode x y a b) :
    Module.Basis (Fin 2) (ResidueField A) ((maximalIdeal A).GradedPiece 1) :=
  Module.Basis.mk (v := h.cotangentPairVec)
    (by
      have hmem {u v r s : A} (huv : maximalIdeal A = Ideal.span {u, v})
          (hrs : r * u + s * v ∈ maximalIdeal A ^ 2) : r ∈ maximalIdeal A := by
        by_contra hr; obtain ⟨w, hw⟩ := (notMem_maximalIdeal.mp hr).exists_left_inv
        have hu_mem : u ∈ Ideal.span {v} ⊔ maximalIdeal A ^ 2 :=
          (by linear_combination u * hw : -(w * s) * v + w * (r * u + s * v) = u) ▸
            Submodule.add_mem_sup (Ideal.mem_span_singleton'.mpr ⟨-(w * s), rfl⟩)
              (Ideal.mul_mem_left _ _ hrs)
        have hle : maximalIdeal A ≤ Ideal.span {v} := Submodule.le_of_le_smul_of_le_jacobson
          (huv ▸ Submodule.fg_span (Set.toFinite _)) (ringJacobson_eq_maximalIdeal A).ge <| by
            rw [smul_eq_mul, ← sq]; conv_lhs => rw [huv, Ideal.span_insert]
            exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hu_mem) le_sup_left
        exact TauCeti.IsLocalRing.notMem_span_singleton_of_span_pair_eq_maximalIdeal
          h.not_isPrincipal_maximalIdeal (Set.pair_comm u v ▸ huv.symm)
          (hle (huv ▸ Ideal.subset_span (Set.mem_insert u {v})))
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
      obtain ⟨r₀, hr₀⟩ := residue_surjective (c 0); obtain ⟨r₁, hr₁⟩ := residue_surjective (c 1)
      rw [← hr₀, ← hr₁, Ideal.residue_smul_gradedPiece, Ideal.residue_smul_gradedPiece,
        cotangentPairVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
        Ideal.gradedPiece_mk_eq_zero_iff] at hc
      change r₀ * x + r₁ * y ∈ maximalIdeal A ^ 2 at hc; intro i; fin_cases i
      · exact (hr₀ ▸ (residue_eq_zero_iff _).mpr (hmem h.maximalIdeal_eq hc) : c 0 = 0)
      · exact (hr₁ ▸ (residue_eq_zero_iff _).mpr (hmem (Set.pair_comm x y ▸ h.maximalIdeal_eq)
          (add_comm (r₀ * x) (r₁ * y) ▸ hc)) : c 1 = 0))
    (by
      intro z _; induction z using Submodule.Quotient.induction_on with | _ u =>
      obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp
        (h.maximalIdeal_eq ▸ (by simpa only [pow_one] using u.2) : u.1 ∈ Ideal.span {x, y})
      have hu_eq : u = r • ⟨x, by simpa only [pow_one] using h.fst_mem_maximalIdeal⟩ +
          s • ⟨y, by simpa only [pow_one] using h.snd_mem_maximalIdeal⟩ := Subtype.ext hrs.symm
      rw [hu_eq, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
        ← Ideal.residue_smul_gradedPiece, ← Ideal.residue_smul_gradedPiece,
        show Set.range h.cotangentPairVec = {h.cotangentPairVec 0, h.cotangentPairVec 1} by
          ext w; simp [Fin.exists_fin_two, eq_comm]]
      exact Submodule.mem_span_pair.mpr ⟨residue A r, residue A s, rfl⟩)

/-- The `0`-th basis vector of `gradedPieceOneBasis` is the class of `x` in `𝔪 / 𝔪²`. -/
@[simp, grind =] theorem gradedPieceOneBasis_zero (h : IsQuadraticNode x y a b) :
    h.gradedPieceOneBasis 0 =
      Submodule.Quotient.mk ⟨x, by simpa only [pow_one] using h.fst_mem_maximalIdeal⟩ := by
  simp [gradedPieceOneBasis, cotangentPairVec]

/-- The `1`-st basis vector of `gradedPieceOneBasis` is the class of `y` in `𝔪 / 𝔪²`. -/
@[simp, grind =] theorem gradedPieceOneBasis_one (h : IsQuadraticNode x y a b) :
    h.gradedPieceOneBasis 1 =
      Submodule.Quotient.mk ⟨y, by simpa only [pow_one] using h.snd_mem_maximalIdeal⟩ := by
  simp [gradedPieceOneBasis, cotangentPairVec]

/-- Every positive piece `(maximalIdeal A).GradedPiece (n + 1)` is finite over `ResidueField A`. -/
theorem finite_gradedPiece_succ (h : IsQuadraticNode x y a b) (n : ℕ) :
    Module.Finite (ResidueField A) ((maximalIdeal A).GradedPiece (n + 1)) := by
  have := Module.Finite.of_basis h.gradedPieceOneBasis
  exact Module.Finite.equiv (h.gradedPieceOneLinearEquiv n)

/-- Every positive piece `(maximalIdeal A).GradedPiece (n + 1)` has `ResidueField A`-rank `2`. -/
theorem finrank_gradedPiece_succ (h : IsQuadraticNode x y a b) (n : ℕ) :
    Module.finrank (ResidueField A) ((maximalIdeal A).GradedPiece (n + 1)) = 2 := by
  rw [← (h.gradedPieceOneLinearEquiv n).finrank_eq,
    Module.finrank_eq_card_basis h.gradedPieceOneBasis, Fintype.card_fin]

/-- **Exact Artinian colength formula**: `Module.length A (A ⧸ 𝔪 ^ (n + 1)) = 2 * n + 1`. -/
theorem length_quotient_maximalIdeal_pow_succ (h : IsQuadraticNode x y a b) (n : ℕ) :
    Module.length A (A ⧸ maximalIdeal A ^ (n + 1)) = (2 * n + 1 : ℕ) := by
  let F := (maximalIdeal A).adicFiltration A
  have hlen (k : ℕ) : Module.length A (A ⧸ F.N k) = Module.length A (A ⧸ maximalIdeal A ^ k) :=
    (Submodule.quotEquivOfEq _ _ ((maximalIdeal A).adicFiltration_ring_N k)).length_eq
  induction n with
  | zero =>
    have := Module.Finite.equiv (gradedPieceZeroResidueEquiv (A := A)).symm
    have h0 : Module.length A ((maximalIdeal A).GradedPiece 0) = 1 := by
      rw [Module.length_eq_of_surjective (S := A) (R := ResidueField A) residue_surjective,
        Module.length_eq_finrank, finrank_gradedPiece_zero, Nat.cast_one]
    have hstep := F.length_lComponent_eq_add 0
    rw [hlen 1, hlen 0, ((maximalIdeal A).adicFiltrationGradedPieceEquiv 0).length_eq, h0,
      length_quotient_maximalIdeal_pow_zero, add_zero] at hstep; simpa using hstep
  | succ n ih =>
    have := h.finite_gradedPiece_succ n
    have hn : Module.length A ((maximalIdeal A).GradedPiece (n + 1)) = 2 := by
      rw [Module.length_eq_of_surjective (S := A) (R := ResidueField A) residue_surjective,
        Module.length_eq_finrank, h.finrank_gradedPiece_succ n, Nat.cast_ofNat]
    have hstep := F.length_lComponent_eq_add (n + 1)
    rw [hlen (n + 2), hlen (n + 1),
      ((maximalIdeal A).adicFiltrationGradedPieceEquiv (n + 1)).length_eq, hn, ih] at hstep
    rw [hstep, ← Nat.cast_ofNat, ← Nat.cast_add]; congr 1; omega

/-- Binomial Hilbert–Samuel coefficient sequence `(2, 1, 0, 0, ...)` of a quadratic node. -/
def nodalHilbertSeq : ℕ → ℤ | 0 => 2 | 1 => 1 | _ + 2 => 0

/-- The `0`-th term of `nodalHilbertSeq` equals `2`. -/
@[simp, grind =] theorem nodalHilbertSeq_zero : nodalHilbertSeq 0 = 2 := (rfl)

/-- The `1`-st term of `nodalHilbertSeq` equals `1`. -/
@[simp, grind =] theorem nodalHilbertSeq_one : nodalHilbertSeq 1 = 1 := (rfl)

/-- For `k ≥ 2`, the `k`-th term of `nodalHilbertSeq` equals `0`. -/
@[simp, grind =] theorem nodalHilbertSeq_add_two (n : ℕ) : nodalHilbertSeq (n + 2) = 0 := (rfl)

/-- The `𝔪`-adic filtration on a quadratic nodal local ring `A` has degree-`1` binomial Hilbert
coefficients `(2, 1)` stabilizing from `n = 0`. -/
theorem hasHilbertCoeffs_adicFiltration_maximalIdeal (h : IsQuadraticNode x y a b) :
    ((maximalIdeal A).adicFiltration A).HasHilbertCoeffs 1 nodalHilbertSeq := by
  have hlen (k : ℕ) : Module.length A (A ⧸ ((maximalIdeal A).adicFiltration A).N k) =
      Module.length A (A ⧸ maximalIdeal A ^ k) :=
    (Submodule.quotEquivOfEq _ _ ((maximalIdeal A).adicFiltration_ring_N k)).length_eq
  rw [Ideal.Filtration.hasHilbertCoeffs_iff]; refine ⟨fun n ↦ ?_, 0, fun n _ ↦ ?_⟩
  · rw [hlen (n + 1), h.length_quotient_maximalIdeal_pow_succ n]; exact ENat.natCast_ne_top _
  · rw [hlen (n + 1), h.length_quotient_maximalIdeal_pow_succ n, ENat.toNat_natCast,
      Ideal.Filtration.hilbertBinomEval_succ_apply, Finset.sum_range_one,
      show (Nat.choose (n + (0 + 1) - 0) (0 + 1 - 0) : ℤ) = (n : ℤ) + 1 by
        simp [Nat.choose_one_right, Nat.cast_add]]
    simp only [pow_zero, one_mul, nodalHilbertSeq_zero, zero_add, pow_one, nodalHilbertSeq_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring

/-- **Hilbert–Samuel multiplicity `2`**: `e₀(𝔪, A) = 2` for any quadratic nodal local ring `A`. -/
theorem hilbertCoeff_zero_maximalIdeal (h : IsQuadraticNode x y a b) :
    ((maximalIdeal A).adicFiltration A).hilbertCoeff 1 0 = 2 :=
  h.hasHilbertCoeffs_adicFiltration_maximalIdeal.hilbertCoeff_eq (Nat.zero_le 1)

/-- **First Hilbert–Samuel coefficient `1`**: `e₁(𝔪, A) = 1` for a quadratic nodal ring `A`. -/
theorem hilbertCoeff_one_maximalIdeal (h : IsQuadraticNode x y a b) :
    ((maximalIdeal A).adicFiltration A).hilbertCoeff 1 1 = 1 :=
  h.hasHilbertCoeffs_adicFiltration_maximalIdeal.hilbertCoeff_eq le_rfl
end IsQuadraticNode
end ReductionAndHilbert

section PlaneCurveHilbert
variable {P A : Type*} [CommRing P] [CommRing A] [IsRegularLocalRing P] [IsLocalRing A]
  {R : Type*} [CommSemiring R] [Algebra R P] {s : Fin 2 → P} {D : Fin 2 → Derivation R P P} {f : P}
/-- A plane-curve quotient `A = P ⧸ (f)` of a regular local ring `P` with two coordinates and unit
Hessian determinant admits a quadratic nodal presentation with `IsUnit (discrim a b 1)`. -/
theorem exists_isQuadraticNode_of_isUnit_det_hessian
    (hs : maximalIdeal P = Ideal.span (Set.range s))
    (hD : ∀ i j, D i (s j) = if i = j then 1 else 0) (hf : f ∈ maximalIdeal P ^ 2)
    (hH : IsUnit (TauCeti.hessian D f).det) (π : P →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {f}) :
    ∃ x y a b : A, IsQuadraticNode x y a b ∧ IsUnit (discrim a b 1) :=
  let ⟨x, y, a, b, hm, hx, hp, hr, hd⟩ :=
    TauCeti.exists_quadratic_relation_of_isUnit_det_hessian hs hD hf hH π hπ hker
  ⟨x, y, a, b, ⟨hm, hx, hp, hr⟩, hd⟩

/-- For a plane-curve singularity `A = P ⧸ (f)` with unit Hessian determinant,
`(maximalIdeal A).analyticSpread = 1`. -/
theorem analyticSpread_maximalIdeal_of_isUnit_det_hessian
    (hs : maximalIdeal P = Ideal.span (Set.range s))
    (hD : ∀ i j, D i (s j) = if i = j then 1 else 0) (hf : f ∈ maximalIdeal P ^ 2)
    (hH : IsUnit (TauCeti.hessian D f).det) (π : P →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {f}) : (maximalIdeal A).analyticSpread = 1 :=
  let ⟨_, _, _, _, hnode, _⟩ := exists_isQuadraticNode_of_isUnit_det_hessian hs hD hf hH π hπ hker
  hnode.analyticSpread_maximalIdeal

/-- For a plane-curve singularity `A = P ⧸ (f)` with unit Hessian determinant, the `𝔪_A`-adic
filtration has Hilbert–Samuel multiplicity `2` and first Hilbert coefficient `1`. -/
theorem hilbertCoeff_maximalIdeal_of_isUnit_det_hessian
    (hs : maximalIdeal P = Ideal.span (Set.range s))
    (hD : ∀ i j, D i (s j) = if i = j then 1 else 0) (hf : f ∈ maximalIdeal P ^ 2)
    (hH : IsUnit (TauCeti.hessian D f).det) (π : P →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {f}) :
    ((maximalIdeal A).adicFiltration A).HasHilbertCoeffs 1 IsQuadraticNode.nodalHilbertSeq ∧
      ((maximalIdeal A).adicFiltration A).hilbertCoeff 1 0 = 2 ∧
      ((maximalIdeal A).adicFiltration A).hilbertCoeff 1 1 = 1 :=
  let ⟨_, _, _, _, hnode, _⟩ := exists_isQuadraticNode_of_isUnit_det_hessian hs hD hf hH π hπ hker
  ⟨hnode.hasHilbertCoeffs_adicFiltration_maximalIdeal,
    hnode.hilbertCoeff_zero_maximalIdeal, hnode.hilbertCoeff_one_maximalIdeal⟩
end PlaneCurveHilbert

section TangentConePresentation
private def quadPolyOverPoly {κ : Type*} [CommRing κ] (α β : κ) : Polynomial (Polynomial κ) :=
  X ^ 2 + C (C β * X) * X + C (C α * X ^ 2)

private lemma monic_quadPolyOverPoly {κ : Type*} [CommRing κ] (α β : κ) :
    (quadPolyOverPoly α β).Monic := by rw [quadPolyOverPoly]; monicity!

private lemma natDegree_quadPolyOverPoly {κ : Type*} [Field κ] (α β : κ) :
    (quadPolyOverPoly α β).natDegree = 2 := by rw [quadPolyOverPoly]; compute_degree!

private lemma nontrivial_adjoinRoot_quadPolyOverPoly {κ : Type*} [Field κ] (α β : κ) :
    Nontrivial (AdjoinRoot (quadPolyOverPoly α β)) :=
  (AdjoinRoot.nontrivial_iff_of_monic (monic_quadPolyOverPoly α β)).mpr <| by
    rw [← natDegree_pos_iff_degree_pos, natDegree_quadPolyOverPoly]; exact two_pos

private def quadBlowupHom {κ : Type*} [Field κ] (α β : κ) :
    AdjoinRoot (quadPolyOverPoly α β) →+* (AdjoinRoot (X ^ 2 + C β * X + C α))[X] :=
  AdjoinRoot.lift (Polynomial.mapRingHom (AdjoinRoot.of (X ^ 2 + C β * X + C α)))
    (C (AdjoinRoot.root (X ^ 2 + C β * X + C α)) * X) <| by
    have hw : AdjoinRoot.root (X ^ 2 + C β * X + C α) ^ 2 +
        AdjoinRoot.of _ β * AdjoinRoot.root (X ^ 2 + C β * X + C α) + AdjoinRoot.of _ α = 0 := by
      simpa only [map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using
        (AdjoinRoot.mk_self : AdjoinRoot.mk (X ^ 2 + C β * X + C α) _ = 0)
    have hC := congrArg (C : AdjoinRoot (X ^ 2 + C β * X + C α) → _) hw
    simp only [map_add, map_mul, map_pow, map_zero] at hC
    simp only [quadPolyOverPoly, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C,
      coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    linear_combination X ^ 2 * hC

private lemma quadBlowupHom_injective {κ : Type*} [Field κ] (α β : κ) :
    Function.Injective (quadBlowupHom α β) := by
  have := nontrivial_adjoinRoot_quadPolyOverPoly α β
  have hdegE : (X ^ 2 + C β * X + C α).natDegree = 2 := by compute_degree!
  let pbE := AdjoinRoot.powerBasis
    (ne_zero_of_natDegree_gt (n := 0) (by omega) : (X ^ 2 + C β * X + C α) ≠ 0)
  let pb := AdjoinRoot.powerBasis' (monic_quadPolyOverPoly α β)
  rw [injective_iff_map_eq_zero]; intro z hz; obtain ⟨f, hf, rfl⟩ := pb.exists_eq_aeval z
  rw [Polynomial.aeval_eq_sum_range' (by
    simpa only [pb, AdjoinRoot.powerBasis'_dim, natDegree_quadPolyOverPoly] using hf)] at hz ⊢
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Algebra.smul_def, mul_one, pb, AdjoinRoot.powerBasis'_gen, AdjoinRoot.algebraMap_eq] at hz ⊢
  change quadBlowupHom α β _ = 0 at hz
  simp only [quadBlowupHom, map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_root,
    coe_mapRingHom] at hz
  have hlin (c₀ c₁ : κ) (hc : AdjoinRoot.of (X ^ 2 + C β * X + C α) c₀ +
      AdjoinRoot.of (X ^ 2 + C β * X + C α) c₁ * AdjoinRoot.root (X ^ 2 + C β * X + C α) = 0) :
      c₀ = 0 ∧ c₁ = 0 := by
    have hcomb : ∑ i : Fin pbE.dim, (if (i : ℕ) = 0 then c₀ else c₁) • pbE.basis i = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (if k = 0 then c₀ else c₁) • pbE.gen ^ k) pbE.dim
          |>.symm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [pbE.basis_eq_pow]),
        show pbE.dim = 2 from hdegE, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, pow_zero, pow_one, AdjoinRoot.powerBasis_gen]
      simpa [Algebra.smul_def, AdjoinRoot.algebraMap_eq] using hc
    have hli := Fintype.linearIndependent_iff.mp pbE.basis.linearIndependent _ hcomb
    exact ⟨by simpa using hli ⟨0, by simp [pbE, hdegE]⟩,
      by simpa using hli ⟨1, by simp [pbE, hdegE]⟩⟩
  have hcoeff (n : ℕ) : AdjoinRoot.of (X ^ 2 + C β * X + C α) ((f.coeff 0).coeff n) +
      AdjoinRoot.of (X ^ 2 + C β * X + C α) (if n = 0 then 0 else (f.coeff 1).coeff (n - 1)) *
        AdjoinRoot.root (X ^ 2 + C β * X + C α) = 0 := by
    have hn := congrArg (fun g : (AdjoinRoot (X ^ 2 + C β * X + C α))[X] ↦ g.coeff n) hz
    simp only [coeff_add, coeff_map, coeff_zero] at hn; rcases n with _ | m
    · simpa [coeff_mul_X_zero] using hn
    · rw [← mul_assoc, coeff_mul_X, coeff_mul_C, coeff_map] at hn; simpa using hn
  have hp₀ : f.coeff 0 = 0 := by ext n; exact (hlin _ _ (hcoeff n)).1
  have hp₁ : f.coeff 1 = 0 := by ext m; simpa using (hlin _ _ (hcoeff (m + 1))).2
  simp [hp₀, hp₁]

private def adjoinRootToTangentConeModel {A : Type*} [CommRing A] [IsLocalRing A] (a b : A) :
    AdjoinRoot (quadPolyOverPoly (residue A a) (residue A b)) →ₐ[ResidueField A]
      TangentConeModel a b :=
  AdjoinRoot.liftAlgHom _ (Polynomial.aeval (TangentConeModel.coord a b 0))
    (TangentConeModel.coord a b 1) <| by
    simp only [quadPolyOverPoly, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    change TangentConeModel.coord a b 1 ^ 2 + Polynomial.aeval (TangentConeModel.coord a b 0)
      (C (residue A b) * X) * TangentConeModel.coord a b 1 +
        Polynomial.aeval (TangentConeModel.coord a b 0) (C (residue A a) * X ^ 2) = 0
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    linear_combination TangentConeModel.quadratic_relation a b

private lemma adjoinRootToTangentConeModel_surjective {A : Type*} [CommRing A] [IsLocalRing A]
    (a b : A) : Function.Surjective (adjoinRootToTangentConeModel a b) := fun w ↦ by
  obtain ⟨P, rfl⟩ := TangentConeModel.mk_surjective a b w
  have hcomp : (adjoinRootToTangentConeModel a b).comp
      (MvPolynomial.aeval ![AdjoinRoot.of _ X, AdjoinRoot.root _]) = TangentConeModel.mk a b :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [adjoinRootToTangentConeModel]
  exact ⟨MvPolynomial.aeval ![AdjoinRoot.of _ X, AdjoinRoot.root _] P, AlgHom.congr_fun hcomp P⟩

private lemma irreducible_monic_quad_iff_not_exists_root {κ : Type*} [Field κ] (α β : κ) :
    Irreducible (X ^ 2 + C β * X + C α) ↔ ¬ ∃ r : κ, r ^ 2 + β * r + α = 0 := by
  have hdeg : (X ^ 2 + C β * X + C α).natDegree = 2 := by compute_degree!
  have hp0 : (X ^ 2 + C β * X + C α) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  simp only [mem_roots hp0, IsRoot.def, eval_add, eval_mul, eval_pow, eval_C, eval_X, not_exists]
namespace IsQuadraticNode
variable {A : Type*} [CommRing A] [IsLocalRing A] {x y a b : A}
private lemma associatedGraded_coord_rel (h : IsQuadraticNode x y a b) :
    let u := Ideal.AssociatedGraded.mk (maximalIdeal A) 1
      ⟨x, by simpa only [pow_one] using h.fst_mem_maximalIdeal⟩
    let v := Ideal.AssociatedGraded.mk (maximalIdeal A) 1
      ⟨y, by simpa only [pow_one] using h.snd_mem_maximalIdeal⟩
    algebraMap (ResidueField A) (maximalIdeal A).AssociatedGraded (residue A a) * u ^ 2 +
      algebraMap _ _ (residue A b) * u * v + v ^ 2 = 0 := by
  intro u v
  have halg (r : A) : algebraMap (ResidueField A) (maximalIdeal A).AssociatedGraded (residue A r) =
      Ideal.AssociatedGraded.mk (maximalIdeal A) 0 ⟨r, (maximalIdeal A).mem_pow_zero r⟩ := by
    rw [Ideal.AssociatedGraded.algebraMap_residue, Ideal.AssociatedGraded.mk_zero]
  rw [halg a, halg b, sq u, sq v, Ideal.AssociatedGraded.mk_mul_mk,
    Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_mul_mk,
    Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_mul_mk,
    Ideal.AssociatedGraded.mk_congr (m := 0 + (1 + 1)) (n := 2) rfl,
    Ideal.AssociatedGraded.mk_congr (m := 0 + 1 + 1) (n := 2) rfl, ← map_add, ← map_add,
    Ideal.AssociatedGraded.mk_eq_zero_iff]
  change a * (x * x) + b * x * y + y * y ∈ maximalIdeal A ^ 3
  exact (by linear_combination h.relation : a * (x * x) + b * x * y + y * y = 0) ▸
    (maximalIdeal A ^ 3).zero_mem

private def tangentConeToAssociatedGraded (h : IsQuadraticNode x y a b) :
    TangentConeModel a b →ₐ[ResidueField A] (maximalIdeal A).AssociatedGraded :=
  TangentConeModel.lift a b
    (Ideal.AssociatedGraded.mk (maximalIdeal A) 1
      ⟨x, by simpa only [pow_one] using h.fst_mem_maximalIdeal⟩)
    (Ideal.AssociatedGraded.mk (maximalIdeal A) 1
      ⟨y, by simpa only [pow_one] using h.snd_mem_maximalIdeal⟩) (associatedGraded_coord_rel h)

private lemma mk_pow_coord_zero (h : IsQuadraticNode x y a b) (n : ℕ) :
    tangentConeToAssociatedGraded h (TangentConeModel.coord a b 0 ^ n) =
      Ideal.AssociatedGraded.mk (maximalIdeal A) n
        ⟨x ^ n, Ideal.pow_mem_pow h.fst_mem_maximalIdeal n⟩ := by
  induction n with
  | zero => rw [pow_zero, map_one, ← Ideal.AssociatedGraded.mk_zero_one]
            exact congrArg _ (Subtype.ext (pow_zero x).symm)
  | succ n ih =>
    rw [pow_succ, map_mul, ih, tangentConeToAssociatedGraded, TangentConeModel.lift_coord_zero,
      Ideal.AssociatedGraded.mk_mul_mk]; exact congrArg _ (Subtype.ext (pow_succ x n).symm)

private lemma adjoinRootCompAssociatedGraded_bijective (h : IsQuadraticNode x y a b) :
    Function.Bijective
      ((tangentConeToAssociatedGraded h).comp (adjoinRootToTangentConeModel a b)) := by
  let R := AdjoinRoot (quadPolyOverPoly (residue A a) (residue A b))
  let ψ : R →ₐ[ResidueField A] (maximalIdeal A).AssociatedGraded :=
    (tangentConeToAssociatedGraded h).comp (adjoinRootToTangentConeModel a b)
  have := nontrivial_adjoinRoot_quadPolyOverPoly (residue A a) (residue A b)
  let pb := AdjoinRoot.powerBasis' (monic_quadPolyOverPoly (residue A a) (residue A b))
  have hsmul_of (c : ResidueField A) (n : ℕ) (z : ↥(maximalIdeal A ^ n)) :
      algebraMap (ResidueField A) (maximalIdeal A).AssociatedGraded c *
          Ideal.AssociatedGraded.mk (maximalIdeal A) n z =
        DirectSum.of (maximalIdeal A).GradedPiece n (c • Submodule.Quotient.mk z) := by
    obtain ⟨r, rfl⟩ := residue_surjective c
    rw [Ideal.AssociatedGraded.algebraMap_residue,
      ← Ideal.AssociatedGraded.mk_zero ⟨r, (maximalIdeal A).mem_pow_zero r⟩,
      Ideal.AssociatedGraded.mk_mul_mk, Ideal.residue_smul_gradedPiece,
      ← Submodule.Quotient.mk_smul, Ideal.AssociatedGraded.mk_congr (Nat.zero_add n),
      Ideal.AssociatedGraded.mk_apply]; rfl
  have hψ_mon (n : ℕ) (c : ResidueField A) : ψ (AdjoinRoot.of _ (monomial n c)) = DirectSum.of _ n
      (c • Submodule.Quotient.mk ⟨x ^ n, Ideal.pow_mem_pow h.fst_mem_maximalIdeal n⟩) := by
    rw [AlgHom.comp_apply, adjoinRootToTangentConeModel, AdjoinRoot.liftAlgHom_of, aeval_monomial,
      map_mul, AlgHom.commutes, mk_pow_coord_zero h n, hsmul_of]
  have hψ_mon_root (n : ℕ) (c : ResidueField A) :
      ψ (AdjoinRoot.of _ (monomial n c) * AdjoinRoot.root _) = DirectSum.of _ (n + 1)
        (c • Submodule.Quotient.mk
          ⟨x ^ n * y, h.pow_mul_mem_maximalIdeal_pow_succ n h.snd_mem_maximalIdeal⟩) := by
    rw [AlgHom.comp_apply, map_mul, adjoinRootToTangentConeModel, AdjoinRoot.liftAlgHom_of,
      AdjoinRoot.liftAlgHom_root, aeval_monomial, mul_assoc, map_mul, AlgHom.commutes, map_mul,
      mk_pow_coord_zero h n, tangentConeToAssociatedGraded, TangentConeModel.lift_coord_one,
      Ideal.AssociatedGraded.mk_mul_mk, hsmul_of]
  let inv0 : (maximalIdeal A).GradedPiece 0 →ₗ[ResidueField A] R :=
    (Algebra.linearMap (ResidueField A) R).comp (gradedPieceZeroResidueEquiv (A := A)).toLinearMap
  let invS (k : ℕ) : (maximalIdeal A).GradedPiece (k + 1) →ₗ[ResidueField A] R :=
    (h.gradedPieceOneBasis.constr (ResidueField A) ![AdjoinRoot.of _ (monomial (k + 1) 1),
      AdjoinRoot.of _ (monomial k 1) * AdjoinRoot.root _]).comp
        (h.gradedPieceOneLinearEquiv k).symm.toLinearMap
  let inv : (maximalIdeal A).AssociatedGraded →ₗ[ResidueField A] R :=
    DirectSum.toModule (ResidueField A) ℕ R fun n ↦ Nat.casesOn n inv0 invS
  have hinv_of0 (z : (maximalIdeal A).GradedPiece 0) : inv (DirectSum.of _ 0 z) = inv0 z :=
    DirectSum.toModule_lof _ 0 z
  have hinv_ofS (k : ℕ) (z : (maximalIdeal A).GradedPiece (k + 1)) :
      inv (DirectSum.of _ (k + 1) z) = invS k z := DirectSum.toModule_lof _ (k + 1) z
  have hleft_mon (n : ℕ) (c : ResidueField A) :
      inv (ψ (AdjoinRoot.of _ (monomial n c))) = AdjoinRoot.of _ (monomial n c) := by
    rcases n with _ | k
    · rw [hψ_mon 0 c, hinv_of0, map_smul]
      simp only [inv0, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show Submodule.Quotient.mk ⟨x ^ 0, Ideal.pow_mem_pow h.fst_mem_maximalIdeal 0⟩ =
          (Submodule.Quotient.mk ⟨1, (maximalIdeal A).mem_pow_zero 1⟩ :
            (maximalIdeal A).GradedPiece 0) from
            congrArg Submodule.Quotient.mk (Subtype.ext (pow_zero x)),
        show gradedPieceZeroResidueEquiv (A := A) _ = 1 from
          (maximalIdeal A).gradedPieceZeroEquiv_mk ⟨1, _⟩,
        Algebra.linearMap_apply, map_one, Algebra.smul_def, mul_one]; rfl
    · have hxk : (Submodule.Quotient.mk
          ⟨x ^ (k + 1), Ideal.pow_mem_pow h.fst_mem_maximalIdeal (k + 1)⟩ :
          (maximalIdeal A).GradedPiece (k + 1)) =
          h.gradedPieceOneLinearEquiv k (h.gradedPieceOneBasis 0) := by
        rw [h.gradedPieceOneBasis_zero, h.gradedPieceOneLinearEquiv_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (pow_succ x k))
      rw [hψ_mon (k + 1) c, hxk, ← map_smul, hinv_ofS]
      simp only [invS, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        map_smul, Module.Basis.constr_basis, Matrix.cons_val_zero]
      rw [Algebra.smul_def]; change AdjoinRoot.of _ (C c) * AdjoinRoot.of _ _ = _
      rw [← map_mul, C_mul_monomial, mul_one]
  have hleft_root (k : ℕ) (c : ResidueField A) :
      inv (ψ (AdjoinRoot.of _ (monomial k c) * AdjoinRoot.root _)) =
        AdjoinRoot.of _ (monomial k c) * AdjoinRoot.root _ := by
    have hyk : (Submodule.Quotient.mk
        ⟨x ^ k * y, h.pow_mul_mem_maximalIdeal_pow_succ k h.snd_mem_maximalIdeal⟩ :
        (maximalIdeal A).GradedPiece (k + 1)) =
        h.gradedPieceOneLinearEquiv k (h.gradedPieceOneBasis 1) := by
      rw [h.gradedPieceOneBasis_one, h.gradedPieceOneLinearEquiv_mk]
    rw [hψ_mon_root k c, hyk, ← map_smul, hinv_ofS]
    simp only [invS, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      map_smul, Module.Basis.constr_basis, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Algebra.smul_def, ← mul_assoc]; congr 1
    change AdjoinRoot.of _ (C c) * AdjoinRoot.of _ _ = _; rw [← map_mul, C_mul_monomial, mul_one]
  have hleft : Function.LeftInverse inv ψ := fun z ↦ by
    obtain ⟨f, hf, rfl⟩ := pb.exists_eq_aeval z
    rw [Polynomial.aeval_eq_sum_range' (by
      simpa only [pb, AdjoinRoot.powerBasis'_dim, natDegree_quadPolyOverPoly] using hf)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Algebra.smul_def, mul_one, pb, AdjoinRoot.powerBasis'_gen, AdjoinRoot.algebraMap_eq, map_add]
    congr 1
    · induction f.coeff 0 using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n c => exact hleft_mon n c
    · induction f.coeff 1 using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, add_mul, map_add, map_add, hp, hq]
      | monomial k c => exact hleft_root k c
  have hright : Function.RightInverse inv ψ := fun w ↦ by
    refine DirectSum.induction_on w (by simp) (fun n z ↦ ?_)
      (fun u v hu hv ↦ by rw [map_add, map_add, hu, hv])
    rcases n with _ | k
    · induction z using Submodule.Quotient.induction_on with | _ u =>
      rw [hinv_of0]
      have hu0 : inv0 (Submodule.Quotient.mk u) = AdjoinRoot.of _ (monomial 0 (residue A u.1)) :=
        congrArg (algebraMap (ResidueField A) R) ((maximalIdeal A).gradedPieceZeroEquiv_mk u)
      rw [hu0, hψ_mon 0, Ideal.residue_smul_gradedPiece, ← Submodule.Quotient.mk_smul]
      exact congrArg (DirectSum.of _ 0) (congrArg Submodule.Quotient.mk
        (Subtype.ext (by simp [pow_zero])))
    · rw [hinv_ofS]; set z₁ := (h.gradedPieceOneLinearEquiv k).symm z
      have hz₁ : z₁ = h.gradedPieceOneBasis.repr z₁ 0 • h.gradedPieceOneBasis 0 +
          h.gradedPieceOneBasis.repr z₁ 1 • h.gradedPieceOneBasis 1 := by
        conv_lhs => rw [← h.gradedPieceOneBasis.sum_repr z₁, Fin.sum_univ_two]
      have hsmul_ds (c : ResidueField A) (u : (maximalIdeal A).GradedPiece (k + 1)) :
          ψ (algebraMap (ResidueField A) R c) * DirectSum.of _ (k + 1) u =
            DirectSum.of _ (k + 1) (c • u) := by
        induction u using Submodule.Quotient.induction_on with | _ v =>
        rw [AlgHom.commutes, ← Ideal.AssociatedGraded.mk_apply, hsmul_of]
      have hz_eq : z = h.gradedPieceOneLinearEquiv k z₁ := (LinearEquiv.apply_symm_apply _ z).symm
      change ψ (h.gradedPieceOneBasis.constr (ResidueField A) _ z₁) = _
      rw [hz_eq, hz₁, map_add, map_smul, map_smul, Module.Basis.constr_basis,
        Module.Basis.constr_basis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hψ_mon (k + 1) 1,
        hψ_mon_root k 1, one_smul, one_smul, hsmul_ds, hsmul_ds, ← map_add]
      conv_rhs => rw [map_add, map_smul, map_smul, h.gradedPieceOneBasis_zero,
        h.gradedPieceOneBasis_one, h.gradedPieceOneLinearEquiv_mk, h.gradedPieceOneLinearEquiv_mk]
      exact congrArg (DirectSum.of _ (k + 1)) (congrArg (· + _) (congrArg (_ • ·)
        (congrArg Submodule.Quotient.mk (Subtype.ext (pow_succ x k)))))
  exact ⟨hleft.injective, hright.surjective⟩

private lemma tangentConeToAssociatedGraded_bijective (h : IsQuadraticNode x y a b) :
    Function.Bijective (tangentConeToAssociatedGraded h) :=
  let hbij := adjoinRootCompAssociatedGraded_bijective h
  ⟨fun u v huv ↦ by
    obtain ⟨u', rfl⟩ := adjoinRootToTangentConeModel_surjective a b u
    obtain ⟨v', rfl⟩ := adjoinRootToTangentConeModel_surjective a b v
    exact congrArg _ (hbij.1 huv),
   fun w ↦ let ⟨z, hz⟩ := hbij.2 w; ⟨adjoinRootToTangentConeModel a b z, hz⟩⟩

/-- **Tangent-cone `ResidueField A`-algebra presentation**: canonical `ResidueField A`-algebra
isomorphism `TangentConeModel a b ≃ₐ[ResidueField A] (maximalIdeal A).AssociatedGraded`. -/
def tangentConeModelEquiv (h : IsQuadraticNode x y a b) :
    TangentConeModel a b ≃ₐ[ResidueField A] (maximalIdeal A).AssociatedGraded :=
  AlgEquiv.ofBijective (tangentConeToAssociatedGraded h) (tangentConeToAssociatedGraded_bijective h)

/-- `tangentConeModelEquiv` sends `coord a b 0` to the degree-`1` class of `x`. -/
@[simp, grind =] theorem tangentConeModelEquiv_coord_zero (h : IsQuadraticNode x y a b) :
    h.tangentConeModelEquiv (TangentConeModel.coord a b 0) = Ideal.AssociatedGraded.mk
      (maximalIdeal A) 1 ⟨x, by simpa only [pow_one] using h.fst_mem_maximalIdeal⟩ :=
  TangentConeModel.lift_coord_zero a b _ _ (associatedGraded_coord_rel h)

/-- `tangentConeModelEquiv` sends `coord a b 1` to the degree-`1` class of `y`. -/
@[simp, grind =] theorem tangentConeModelEquiv_coord_one (h : IsQuadraticNode x y a b) :
    h.tangentConeModelEquiv (TangentConeModel.coord a b 1) = Ideal.AssociatedGraded.mk
      (maximalIdeal A) 1 ⟨y, by simpa only [pow_one] using h.snd_mem_maximalIdeal⟩ :=
  TangentConeModel.lift_coord_one a b _ _ (associatedGraded_coord_rel h)

/-- `tangentConeModelEquiv.symm` sends the degree-`1` class of `x` to `coord a b 0`. -/
@[simp, grind =] theorem tangentConeModelEquiv_symm_mk_fst (h : IsQuadraticNode x y a b) :
    h.tangentConeModelEquiv.symm (Ideal.AssociatedGraded.mk (maximalIdeal A) 1
      ⟨x, by simpa only [pow_one] using h.fst_mem_maximalIdeal⟩) = TangentConeModel.coord a b 0 :=
  h.tangentConeModelEquiv.injective (by simp)

/-- `tangentConeModelEquiv.symm` sends the degree-`1` class of `y` to `coord a b 1`. -/
@[simp, grind =] theorem tangentConeModelEquiv_symm_mk_snd (h : IsQuadraticNode x y a b) :
    h.tangentConeModelEquiv.symm (Ideal.AssociatedGraded.mk (maximalIdeal A) 1
      ⟨y, by simpa only [pow_one] using h.snd_mem_maximalIdeal⟩) = TangentConeModel.coord a b 1 :=
  h.tangentConeModelEquiv.injective (by simp)

/-- **Split tangent-cone equivalence**: when `X² + b̄ X + ā = (X - C r₁) * (X - C r₂)` over
`ResidueField A` with `IsUnit (r₁ - r₂)`, linear change of coordinates induces
`TauCeti.NodeAlgebra (ResidueField A) 0 ≃ₐ[ResidueField A] (maximalIdeal A).AssociatedGraded`. -/
def nodeAlgebraZeroEquivAssociatedGraded (h : IsQuadraticNode x y a b) {r₁ r₂ : ResidueField A}
    (hfac : X ^ 2 + C (residue A b) * X + C (residue A a) = (X - C r₁) * (X - C r₂))
    (hdiff : IsUnit (r₁ - r₂)) :
    TauCeti.NodeAlgebra (ResidueField A) 0 ≃ₐ[ResidueField A] (maximalIdeal A).AssociatedGraded :=
  have ha_eq : residue A a = r₁ * r₂ := by
    have he0 := congrArg (eval 0) hfac
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at he0
    linear_combination he0
  have hb_eq : residue A b = -(r₁ + r₂) := by
    have he0 := congrArg (eval 0) hfac; have he1 := congrArg (eval 1) hfac
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at he0 he1
    linear_combination he1 - he0
  let u₀ := TangentConeModel.coord a b 1 - algebraMap _ _ r₁ * TangentConeModel.coord a b 0
  let u₁ := TangentConeModel.coord a b 1 - algebraMap _ _ r₂ * TangentConeModel.coord a b 0
  have hu_mul : u₀ * u₁ = algebraMap (ResidueField A) (TangentConeModel a b) 0 := by
    rw [map_zero]; have hrel := TangentConeModel.quadratic_relation a b
    rw [hb_eq, ha_eq, map_neg, map_add, map_mul] at hrel; linear_combination hrel
  let dInv : ResidueField A := (r₁ - r₂)⁻¹
  have hd_mul : (r₁ - r₂) * dInv = 1 := mul_inv_cancel₀ hdiff.ne_zero
  let w₀ : TauCeti.NodeAlgebra (ResidueField A) 0 :=
    algebraMap _ _ dInv * (TauCeti.NodeAlgebra.coord 0 1 - TauCeti.NodeAlgebra.coord 0 0)
  let w₁ : TauCeti.NodeAlgebra (ResidueField A) 0 := algebraMap _ _ dInv *
    (algebraMap _ _ r₁ * TauCeti.NodeAlgebra.coord 0 1 -
      algebraMap _ _ r₂ * TauCeti.NodeAlgebra.coord 0 0)
  have hw_rel : algebraMap _ _ (residue A a) * w₀ ^ 2 +
      algebraMap _ _ (residue A b) * w₀ * w₁ + w₁ ^ 2 = 0 := by
    have hxy : TauCeti.NodeAlgebra.coord (0 : ResidueField A) 0 *
        TauCeti.NodeAlgebra.coord 0 1 = 0 := by simp
    rw [hb_eq, ha_eq, map_neg, map_add, map_mul]; dsimp only [w₀, w₁]
    linear_combination (algebraMap _ _ dInv ^ 2 * (algebraMap _ _ r₁ - algebraMap _ _ r₂) ^ 2) * hxy
  (AlgEquiv.ofAlgHom (TauCeti.NodeAlgebra.lift 0 u₀ u₁ hu_mul)
    (TangentConeModel.lift a b w₀ w₁ hw_rel)
    (by
      have hd_alg := congrArg (algebraMap (ResidueField A) (TangentConeModel a b)) hd_mul
      simp only [map_mul, map_sub, map_one] at hd_alg; apply TangentConeModel.hom_ext <;>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, TangentConeModel.lift_coord_zero,
          TangentConeModel.lift_coord_one, w₀, w₁, map_mul, map_sub, AlgHom.commutes,
          TauCeti.NodeAlgebra.lift_coord_zero, TauCeti.NodeAlgebra.lift_coord_one, u₀, u₁]
      · linear_combination TangentConeModel.coord a b 0 * hd_alg
      · linear_combination TangentConeModel.coord a b 1 * hd_alg)
    (by
      have hd_alg := congrArg (algebraMap _ (TauCeti.NodeAlgebra (ResidueField A) 0)) hd_mul
      simp only [map_mul, map_sub, map_one] at hd_alg; apply TauCeti.NodeAlgebra.hom_ext <;>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, TauCeti.NodeAlgebra.lift_coord_zero,
          TauCeti.NodeAlgebra.lift_coord_one, u₀, u₁, map_sub, map_mul, AlgHom.commutes,
          TangentConeModel.lift_coord_zero, TangentConeModel.lift_coord_one, w₀, w₁]
      · linear_combination TauCeti.NodeAlgebra.coord (0 : ResidueField A) 0 * hd_alg
      · linear_combination TauCeti.NodeAlgebra.coord (0 : ResidueField A) 1 * hd_alg)).trans
    h.tangentConeModelEquiv

/-- `nodeAlgebraZeroEquivAssociatedGraded` sends `coord 0 0` to `[y]₁ - r₁ * [x]₁`. -/
@[simp] theorem nodeAlgebraZeroEquivAssociatedGraded_coord_zero (h : IsQuadraticNode x y a b)
    {r₁ r₂ : ResidueField A}
    (hfac : X ^ 2 + C (residue A b) * X + C (residue A a) = (X - C r₁) * (X - C r₂))
    (hdiff : IsUnit (r₁ - r₂)) :
    h.nodeAlgebraZeroEquivAssociatedGraded hfac hdiff (TauCeti.NodeAlgebra.coord 0 0) =
      Ideal.AssociatedGraded.mk (maximalIdeal A) 1
        ⟨y, by simpa only [pow_one] using h.snd_mem_maximalIdeal⟩ -
      algebraMap _ _ r₁ * Ideal.AssociatedGraded.mk (maximalIdeal A) 1
        ⟨x, by simpa only [pow_one] using h.fst_mem_maximalIdeal⟩ := by
  simp [nodeAlgebraZeroEquivAssociatedGraded]

/-- `nodeAlgebraZeroEquivAssociatedGraded` sends `coord 0 1` to `[y]₁ - r₂ * [x]₁`. -/
@[simp] theorem nodeAlgebraZeroEquivAssociatedGraded_coord_one (h : IsQuadraticNode x y a b)
    {r₁ r₂ : ResidueField A}
    (hfac : X ^ 2 + C (residue A b) * X + C (residue A a) = (X - C r₁) * (X - C r₂))
    (hdiff : IsUnit (r₁ - r₂)) :
    h.nodeAlgebraZeroEquivAssociatedGraded hfac hdiff (TauCeti.NodeAlgebra.coord 0 1) =
      Ideal.AssociatedGraded.mk (maximalIdeal A) 1
        ⟨y, by simpa only [pow_one] using h.snd_mem_maximalIdeal⟩ -
      algebraMap _ _ r₂ * Ideal.AssociatedGraded.mk (maximalIdeal A) 1
        ⟨x, by simpa only [pow_one] using h.fst_mem_maximalIdeal⟩ := by
  simp [nodeAlgebraZeroEquivAssociatedGraded]

/-- **Split tangent-cone equivalence from unit discriminant and a residue root**. -/
def nodeAlgebraZeroEquivAssociatedGradedOfDiscrim (h : IsQuadraticNode x y a b)
    (hd : IsUnit (discrim a b 1))
    (hroot : ∃ r : ResidueField A, r ^ 2 + residue A b * r + residue A a = 0) :
    TauCeti.NodeAlgebra (ResidueField A) 0 ≃ₐ[ResidueField A] (maximalIdeal A).AssociatedGraded :=
  let r₁ := hroot.choose; let r₂ := -residue A b - r₁; have hr₁ := hroot.choose_spec
  have hfac : X ^ 2 + C (residue A b) * X + C (residue A a) = (X - C r₁) * (X - C r₂) := by
    rw [show C (residue A a) = C (-r₁ ^ 2 - residue A b * r₁) from
      congrArg C (by linear_combination hr₁)]
    simp only [r₂, map_neg, map_sub, map_pow, map_mul]; ring
  have hdiff : IsUnit (r₁ - r₂) := isUnit_of_mul_isUnit_left (sq (r₁ - r₂) ▸
    (show (r₁ - r₂) ^ 2 = residue A (discrim a b 1) by
      simp only [r₂, discrim, map_sub, map_mul, map_pow, map_one, map_ofNat]
      linear_combination 4 * hr₁) ▸ hd.map (residue A))
  h.nodeAlgebraZeroEquivAssociatedGraded hfac hdiff

private def blowupRingHom (h : IsQuadraticNode x y a b) : (maximalIdeal A).AssociatedGraded →+*
    (AdjoinRoot (X ^ 2 + C (residue A b) * X + C (residue A a)))[X] :=
  (quadBlowupHom (residue A a) (residue A b)).comp
    (AlgEquiv.ofBijective _ (adjoinRootCompAssociatedGraded_bijective h)).symm.toRingHom

private lemma blowupRingHom_injective (h : IsQuadraticNode x y a b) :
    Function.Injective (blowupRingHom h) :=
  (quadBlowupHom_injective _ _).comp
    (AlgEquiv.ofBijective _ (adjoinRootCompAssociatedGraded_bijective h)).symm.injective

/-- **Reducedness of the nodal tangent cone under unit discriminant**: if `IsUnit (discrim a b 1)`,
then `(maximalIdeal A).AssociatedGraded` is a reduced ring. -/
theorem isReduced_associatedGraded (h : IsQuadraticNode x y a b) (hd : IsUnit (discrim a b 1)) :
    IsReduced (maximalIdeal A).AssociatedGraded := by
  let α := residue A a; let β := residue A b
  have hmonE : (X ^ 2 + C β * X + C α).Monic := by monicity!
  have hsepE : (X ^ 2 + C β * X + C α).Separable := by
    simpa using separable_quadratic_of_isUnit_discrim (a := (1 : ResidueField A)) (b := β) (c := α)
      (by convert hd.map (residue A) using 1
          simp only [α, β, discrim, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring)
  have := hmonE.isStandardEtale_adjoinRoot hsepE
  have : IsReduced (AdjoinRoot (X ^ 2 + C β * X + C α)) :=
    Algebra.FormallyUnramified.isReduced_of_field (ResidueField A) _
  have : IsReduced (AdjoinRoot (X ^ 2 + C β * X + C α))[X] :=
    ⟨fun p hp ↦ by ext i; exact (Polynomial.isNilpotent_iff.mp hp i).eq_zero⟩
  exact ⟨fun z ⟨n, hzn⟩ ↦ blowupRingHom_injective h ((map_zero (blowupRingHom h)).symm ▸
    IsReduced.eq_zero (blowupRingHom h z) ⟨n, by rw [← map_pow, hzn, map_zero]⟩)⟩

/-- **Integral-domain dichotomy of the nodal tangent cone** under `IsUnit (discrim a b 1)`. -/
theorem isDomain_associatedGraded_iff (h : IsQuadraticNode x y a b) (hd : IsUnit (discrim a b 1)) :
    IsDomain (maximalIdeal A).AssociatedGraded ↔
      Irreducible (X ^ 2 + C (residue A b) * X + C (residue A a)) := by
  refine ⟨fun hdom ↦ ?_, fun hirr ↦ ?_⟩
  · rw [irreducible_monic_quad_iff_not_exists_root]; intro hroot
    have : IsDomain (TauCeti.NodeAlgebra (ResidueField A) 0) :=
      (h.nodeAlgebraZeroEquivAssociatedGradedOfDiscrim hd hroot).toMulEquiv.isDomain
    have hc0 : TauCeti.NodeAlgebra.coord (0 : ResidueField A) 0 ≠ 0 := fun h0 ↦ by
      simpa using congrArg (fun p ↦ p.1.coeff 1) (congrArg (TauCeti.NodeAlgebra.branchMap _) h0)
    have hc1 : TauCeti.NodeAlgebra.coord (0 : ResidueField A) 1 ≠ 0 := fun h1 ↦ by
      simpa using congrArg (fun p ↦ p.2.coeff 1) (congrArg (TauCeti.NodeAlgebra.branchMap _) h1)
    exact mul_ne_zero hc0 hc1 (by simp)
  · have : Fact (Irreducible (X ^ 2 + C (residue A b) * X + C (residue A a))) := ⟨hirr⟩
    have := nontrivial_adjoinRoot_quadPolyOverPoly (residue A a) (residue A b)
    have : Nontrivial (maximalIdeal A).AssociatedGraded :=
      (adjoinRootCompAssociatedGraded_bijective h).1.nontrivial
    exact Function.Injective.isDomain (blowupRingHom h) (blowupRingHom_injective h)

/-- Root-free restatement of the domain dichotomy under `IsUnit (discrim a b 1)`. -/
theorem isDomain_associatedGraded_iff_not_exists_root (h : IsQuadraticNode x y a b)
    (hd : IsUnit (discrim a b 1)) : IsDomain (maximalIdeal A).AssociatedGraded ↔
      ¬ ∃ r : ResidueField A, r ^ 2 + residue A b * r + residue A a = 0 :=
  (h.isDomain_associatedGraded_iff hd).trans
    (irreducible_monic_quad_iff_not_exists_root (residue A a) (residue A b))
end IsQuadraticNode
end TangentConePresentation

section RationalWitnesses
/-- Origin maximal ideal `(X₀, X₁)` of `MvPolynomial (Fin 2) ℚ`. -/
def ratPlaneOrigin : Ideal (MvPolynomial (Fin 2) ℚ) :=
  (maximalIdeal ℚ).comap (MvPolynomial.constantCoeff (σ := Fin 2))

/-- Definitional characterization of `ratPlaneOrigin`. -/
theorem ratPlaneOrigin_def :
    ratPlaneOrigin = (maximalIdeal ℚ).comap (MvPolynomial.constantCoeff (σ := Fin 2)) := (rfl)

/-- A polynomial lies in `ratPlaneOrigin` iff its constant term is zero. -/
@[simp, grind =] theorem mem_ratPlaneOrigin_iff (p : MvPolynomial (Fin 2) ℚ) :
    p ∈ ratPlaneOrigin ↔ MvPolynomial.constantCoeff p = 0 := by
  simp [ratPlaneOrigin, maximalIdeal_eq_bot]

/-- `ratPlaneOrigin` is a prime ideal of `MvPolynomial (Fin 2) ℚ`. -/
instance instIsPrimeRatPlaneOrigin : ratPlaneOrigin.IsPrime :=
  Ideal.comap_isPrime _ (maximalIdeal ℚ)

/-- Localization `ℚ[X₀, X₁]_{(X₀, X₁)}` of the rational affine plane at the origin. -/
abbrev RatPlaneLocal : Type := Localization.AtPrime ratPlaneOrigin

private instance instIsRegularLocalRingRatPlaneLocal : IsRegularLocalRing RatPlaneLocal :=
  IsRegularLocalRing.of_isRegularRing_of_isLocalRing RatPlaneLocal

private lemma var_mem_maximalIdeal_ratPlaneLocal (j : Fin 2) :
    algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal (MvPolynomial.X j) ∈
      maximalIdeal RatPlaneLocal :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff RatPlaneLocal ratPlaneOrigin _).mpr
    (by simp [ratPlaneOrigin])

private lemma maximalIdeal_ratPlaneLocal : maximalIdeal RatPlaneLocal =
    Ideal.span {algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal (MvPolynomial.X 0),
      algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal (MvPolynomial.X 1)} := by
  have horig : ratPlaneOrigin = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
    ext p; rw [ratPlaneOrigin, Ideal.mem_comap, maximalIdeal_eq_bot, Ideal.mem_bot,
      show Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℚ)) =
          MvPolynomial.idealOfVars (Fin 2) ℚ by
        rw [MvPolynomial.idealOfVars]; congr 1; ext q; simp [Fin.exists_fin_two, eq_comm],
      ← pow_one (MvPolynomial.idealOfVars (Fin 2) ℚ), MvPolynomial.mem_pow_idealOfVars_iff']
    exact ⟨fun hp0 m hm ↦ by obtain rfl : m = 0 := (Finsupp.degree_eq_zero_iff m).mp (by omega)
                             simpa [MvPolynomial.constantCoeff_eq] using hp0,
      fun hm ↦ by simpa [MvPolynomial.constantCoeff_eq] using hm 0 (by simp)⟩
  exact (IsLocalization.AtPrime.map_eq_maximalIdeal ratPlaneOrigin RatPlaneLocal).symm.trans
    ((congrArg (Ideal.map (algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal)) horig).trans
      (by rw [Ideal.map_span, Set.image_pair]))

private lemma not_le_span_sup_sq_ratPlaneLocal (z : RatPlaneLocal)
    (hz : z ∈ maximalIdeal RatPlaneLocal) :
    ¬ maximalIdeal RatPlaneLocal ≤ Ideal.span {z} ⊔ maximalIdeal RatPlaneLocal ^ 2 := fun h ↦ by
  let D : Fin 2 → Derivation ℚ RatPlaneLocal RatPlaneLocal := fun i ↦
    ((Algebra.linearMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal).compDer
      (MvPolynomial.pderiv i)).extendOfIsLocalization ratPlaneOrigin.primeCompl
  let s : Fin 2 → RatPlaneLocal := fun j ↦ algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X j)
  have hD (i j : Fin 2) : D i (s j) = if i = j then 1 else 0 := by
    simp only [D, s, Derivation.extendOfIsLocalization_algebraMap, Derivation.coe_comp,
      LinearMap.comp_apply]; fin_cases i <;> fin_cases j <;> simp
  have := TauCeti.card_le_card_of_le_span_sup_sq var_mem_maximalIdeal_ratPlaneLocal hD
    (w := fun _ : Unit ↦ z) (fun _ ↦ hz) (by rwa [Set.range_const]); simp at this

/-- Defining quadratic curve element `a' X₀² + b' X₀ X₁ + X₁²` in `RatPlaneLocal`. -/
def ratPlaneCurveElem (a' b' : MvPolynomial (Fin 2) ℚ) : RatPlaneLocal :=
  algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal
    (a' * MvPolynomial.X 0 ^ 2 + b' * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2)

/-- Definitional characterization of `ratPlaneCurveElem a' b'`. -/
theorem ratPlaneCurveElem_def (a' b' : MvPolynomial (Fin 2) ℚ) :
    ratPlaneCurveElem a' b' = algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal
      (a' * MvPolynomial.X 0 ^ 2 + b' * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2) := (rfl)

/-- Principal curve ideal `(a' X₀² + b' X₀ X₁ + X₁²)` in `RatPlaneLocal`. -/
def ratPlaneCurveIdeal (a' b' : MvPolynomial (Fin 2) ℚ) : Ideal RatPlaneLocal :=
  Ideal.span {ratPlaneCurveElem a' b'}

/-- Definitional characterization of `ratPlaneCurveIdeal a' b'`. -/
theorem ratPlaneCurveIdeal_def (a' b' : MvPolynomial (Fin 2) ℚ) :
    ratPlaneCurveIdeal a' b' = Ideal.span {ratPlaneCurveElem a' b'} := (rfl)

/-- Local ring `ℚ[X₀, X₁]_{(X₀, X₁)} ⧸ (a' X₀² + b' X₀ X₁ + X₁²)` of a rational plane curve. -/
@[expose] def RatPlaneCurveQuot (a' b' : MvPolynomial (Fin 2) ℚ) : Type :=
  RatPlaneLocal ⧸ ratPlaneCurveIdeal a' b'

/-- Commutative ring structure on `RatPlaneCurveQuot a' b'`. -/
instance instCommRingRatPlaneCurveQuot (a' b' : MvPolynomial (Fin 2) ℚ) :
    CommRing (RatPlaneCurveQuot a' b') := inferInstanceAs (CommRing (_ ⧸ ratPlaneCurveIdeal a' b'))

/-- Canonical `ℚ`-algebra structure on `RatPlaneCurveQuot a' b'`. -/
instance instAlgebraRatPlaneCurveQuot (a' b' : MvPolynomial (Fin 2) ℚ) :
    Algebra ℚ (RatPlaneCurveQuot a' b') :=
  inferInstanceAs (Algebra ℚ (_ ⧸ ratPlaneCurveIdeal a' b'))

private lemma ratPlaneCurveElem_mem_sq (a' b' : MvPolynomial (Fin 2) ℚ) :
    ratPlaneCurveElem a' b' ∈ maximalIdeal RatPlaneLocal ^ 2 := by
  simp only [ratPlaneCurveElem, map_add, map_mul, sq]; exact add_mem (add_mem
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (var_mem_maximalIdeal_ratPlaneLocal 0)
      (var_mem_maximalIdeal_ratPlaneLocal 0)))
    (by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul
      (var_mem_maximalIdeal_ratPlaneLocal 0) (var_mem_maximalIdeal_ratPlaneLocal 1))))
    (Ideal.mul_mem_mul (var_mem_maximalIdeal_ratPlaneLocal 1)
      (var_mem_maximalIdeal_ratPlaneLocal 1))

/-- Nontriviality of `RatPlaneCurveQuot a' b'`. -/
instance instNontrivialRatPlaneCurveQuot (a' b' : MvPolynomial (Fin 2) ℚ) :
    Nontrivial (RatPlaneCurveQuot a' b') :=
  Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal RatPlaneLocal).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.pow_le_self (by decide) (ratPlaneCurveElem_mem_sq a' b'))))

/-- Local ring structure on `RatPlaneCurveQuot a' b'`. -/
instance instIsLocalRingRatPlaneCurveQuot (a' b' : MvPolynomial (Fin 2) ℚ) :
    IsLocalRing (RatPlaneCurveQuot a' b') :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk (ratPlaneCurveIdeal a' b'))
    (Ideal.Quotient.mk_surjective (I := ratPlaneCurveIdeal a' b'))

/-- Canonical homomorphism `MvPolynomial (Fin 2) ℚ →+* RatPlaneCurveQuot a' b'`. -/
def ratPlaneCurvePolyMk (a' b' : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial (Fin 2) ℚ →+* RatPlaneCurveQuot a' b' :=
  (Ideal.Quotient.mk (ratPlaneCurveIdeal a' b')).comp
    (algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal)

/-- Definitional characterization of `ratPlaneCurvePolyMk a' b'`. -/
theorem ratPlaneCurvePolyMk_def (a' b' : MvPolynomial (Fin 2) ℚ) :
    ratPlaneCurvePolyMk a' b' = (Ideal.Quotient.mk (ratPlaneCurveIdeal a' b')).comp
      (algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal) := (rfl)

/-- Evaluation of `ratPlaneCurvePolyMk a' b'` on a polynomial `p`. -/
theorem ratPlaneCurvePolyMk_apply (a' b' p : MvPolynomial (Fin 2) ℚ) :
    ratPlaneCurvePolyMk a' b' p =
      Ideal.Quotient.mk (ratPlaneCurveIdeal a' b') (algebraMap _ RatPlaneLocal p) := (rfl)

/-- Every rational plane curve quotient `RatPlaneCurveQuot a' b'` at the origin satisfies
`IsQuadraticNode` on the classes of `X₀, X₁, a', b'`. -/
theorem isQuadraticNode_ratPlaneCurveQuot (a' b' : MvPolynomial (Fin 2) ℚ) :
    IsQuadraticNode (ratPlaneCurvePolyMk a' b' (MvPolynomial.X 0))
      (ratPlaneCurvePolyMk a' b' (MvPolynomial.X 1))
      (ratPlaneCurvePolyMk a' b' a') (ratPlaneCurvePolyMk a' b' b') := by
  let π : RatPlaneLocal →+* RatPlaneCurveQuot a' b' := Ideal.Quotient.mk (ratPlaneCurveIdeal a' b')
  let s : Fin 2 → RatPlaneLocal := fun j ↦ algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X j)
  let f := ratPlaneCurveElem a' b'
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπ_ker : RingHom.ker π = Ideal.span {f} := Ideal.mk_ker
  have hmA : maximalIdeal (RatPlaneCurveQuot a' b') = Ideal.span {π (s 0), π (s 1)} := by
    rw [← map_maximalIdeal_of_surjective π hπ_surj, maximalIdeal_ratPlaneLocal, Ideal.map_span,
      Set.image_pair]
  have hx2 : s 0 ∉ maximalIdeal RatPlaneLocal ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal
      (fun hp ↦ let ⟨z, hz⟩ := hp.principal
        not_le_span_sup_sq_ratPlaneLocal z (hz ▸ Ideal.mem_span_singleton_self z)
          (hz ▸ le_sup_left)) maximalIdeal_ratPlaneLocal.symm
  have hnotMem : f ∉ Ideal.span {s 0} := by
    intro hmem; obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨⟨num, den⟩, hqd⟩ := IsLocalization.surj ratPlaneOrigin.primeCompl q
    have heq : algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal
        (den.1 * (a' * MvPolynomial.X 0 ^ 2 + b' * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.X 1 ^ 2)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) RatPlaneLocal (MvPolynomial.X 0 * num) := by
      simp only [map_mul]
      calc algebraMap _ RatPlaneLocal den.1 * f = algebraMap _ _ den.1 * (s 0 * q) := by rw [hq]
        _ = s 0 * (q * algebraMap _ RatPlaneLocal den.1) := by ring
        _ = s 0 * algebraMap _ RatPlaneLocal num := by rw [hqd]
    have hpoly := IsLocalization.injective RatPlaneLocal
      ratPlaneOrigin.primeCompl_le_nonZeroDivisors heq
    let ev : MvPolynomial (Fin 2) ℚ →+* ℚ[X] := MvPolynomial.eval₂Hom Polynomial.C ![0, X]
    have hev := congrArg ev hpoly
    simp only [ev, map_mul, map_add, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] at hev
    have hev_ne : ev den.1 ≠ 0 := fun h0 ↦
      (by simpa [ratPlaneOrigin, maximalIdeal_eq_bot] using den.2 :
        MvPolynomial.constantCoeff den.1 ≠ 0) <| by
        have hce : (Polynomial.evalRingHom 0).comp ev = MvPolynomial.constantCoeff :=
          MvPolynomial.ringHom_ext (fun c ↦ by simp [ev]) (fun i ↦ by fin_cases i <;> simp [ev])
        simpa [h0] using (RingHom.congr_fun hce den.1).symm
    exact mul_ne_zero hev_ne (pow_ne_zero 2 Polynomial.X_ne_zero) hev
  refine ⟨hmA, TauCeti.IsRegularLocalRing.apply_mem_nonZeroDivisors_of_ker_eq_span hx2 hnotMem
    π hπ_surj hπ_ker, TauCeti.IsLocalRing.not_isPrincipal_maximalIdeal_of_ker_le_sq hπ_surj
      (hπ_ker.trans_le ((Ideal.span_singleton_le_iff_mem _).mpr (ratPlaneCurveElem_mem_sq a' b')))
      not_le_span_sup_sq_ratPlaneLocal, ?_⟩
  rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_pow, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- Positive witness: the split rational plane node `RatPlaneCurveQuot (-1) 0` satisfies
`IsQuadraticNode`. -/
theorem isQuadraticNode_ratSplitNode :
    IsQuadraticNode (ratPlaneCurvePolyMk (-1) 0 (MvPolynomial.X 0))
      (ratPlaneCurvePolyMk (-1) 0 (MvPolynomial.X 1))
      (ratPlaneCurvePolyMk (-1) 0 (-1)) (ratPlaneCurvePolyMk (-1) 0 0) :=
  isQuadraticNode_ratPlaneCurveQuot (-1) 0

private lemma isUnit_discrim_ratSplitNode :
    IsUnit (discrim (ratPlaneCurvePolyMk (-1) 0 (-1)) (ratPlaneCurvePolyMk (-1) 0 0) 1) := by
  have h4 : discrim (ratPlaneCurvePolyMk (-1) 0 (-1)) (ratPlaneCurvePolyMk (-1) 0 0) 1 =
      algebraMap ℚ (RatPlaneCurveQuot (-1) 0) 4 := by
    simp only [discrim, map_zero, map_neg, map_one, map_ofNat]; norm_num
  exact h4 ▸ (IsUnit.mk0 (4 : ℚ) (by norm_num)).map (algebraMap ℚ (RatPlaneCurveQuot (-1) 0))

/-- For the split rational plane node `RatPlaneCurveQuot (-1) 0`, the associated graded ring
is reduced. -/
theorem isReduced_associatedGraded_ratSplitNode :
    IsReduced (maximalIdeal (RatPlaneCurveQuot (-1) 0)).AssociatedGraded :=
  isQuadraticNode_ratSplitNode.isReduced_associatedGraded isUnit_discrim_ratSplitNode

/-- For the split rational plane node `RatPlaneCurveQuot (-1) 0`, the associated graded ring
is NOT an integral domain. -/
theorem not_isDomain_associatedGraded_ratSplitNode :
    ¬ IsDomain (maximalIdeal (RatPlaneCurveQuot (-1) 0)).AssociatedGraded := by
  rw [isQuadraticNode_ratSplitNode.isDomain_associatedGraded_iff_not_exists_root
    isUnit_discrim_ratSplitNode, not_not]; exact ⟨1, by simp⟩

/-- Non-split node witness: for the rational circle node `RatPlaneCurveQuot 1 0`,
`(maximalIdeal _).AssociatedGraded` IS an integral domain. -/
theorem isDomain_associatedGraded_ratCircleNode :
    IsDomain (maximalIdeal (RatPlaneCurveQuot 1 0)).AssociatedGraded := by
  have hd : IsUnit (discrim (ratPlaneCurvePolyMk 1 0 1) (ratPlaneCurvePolyMk 1 0 0) 1) := by
    have hm4 : discrim (ratPlaneCurvePolyMk 1 0 1) (ratPlaneCurvePolyMk 1 0 0) 1 =
        algebraMap ℚ (RatPlaneCurveQuot 1 0) (-4) := by
      simp only [discrim, map_zero, map_neg, map_one, map_ofNat]; norm_num
    exact hm4 ▸ (IsUnit.mk0 (-4 : ℚ) (by norm_num)).map (algebraMap ℚ (RatPlaneCurveQuot 1 0))
  rw [(isQuadraticNode_ratPlaneCurveQuot 1 0).isDomain_associatedGraded_iff_not_exists_root hd]
  rintro ⟨r, hr⟩
  let liftLoc : RatPlaneLocal →+* ℚ := IsLocalization.lift (M := ratPlaneOrigin.primeCompl)
    (g := MvPolynomial.constantCoeff) fun s ↦
      IsUnit.mk0 _ (by simpa [ratPlaneOrigin, maximalIdeal_eq_bot] using s.2)
  have hker_le : ratPlaneCurveIdeal 1 0 ≤ RingHom.ker liftLoc := by
    rw [ratPlaneCurveIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, ratPlaneCurveElem,
      IsLocalization.lift_eq]; simp
  let liftQuot : RatPlaneCurveQuot 1 0 →+* ℚ := Ideal.Quotient.lift _ liftLoc hker_le
  have hmax_le : maximalIdeal (RatPlaneCurveQuot 1 0) ≤ RingHom.ker liftQuot :=
    (IsLocalRing.eq_maximalIdeal <| RingHom.ker_isMaximal_of_surjective liftQuot fun q ↦
      ⟨algebraMap ℚ (RatPlaneCurveQuot 1 0) q, by
        change liftLoc (algebraMap ℚ RatPlaneLocal q) = q
        rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) RatPlaneLocal,
          IsLocalization.lift_eq]; simp⟩).ge
  let toRat : ResidueField (RatPlaneCurveQuot 1 0) →+* ℚ := Ideal.Quotient.lift _ liftQuot hmax_le
  have hrat := congrArg toRat hr
  simp only [map_add, map_mul, map_pow, map_zero, map_one] at hrat; nlinarith [sq_nonneg (toRat r)]

/-- Negative witness: the DVR `Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal ℚ[X])`
admits NO `IsQuadraticNode`. -/
theorem not_isQuadraticNode_localization_span_X_rat
    (x y a b : Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal ℚ[X])) :
    ¬ IsQuadraticNode x y a b := fun h ↦
  h.not_isPrincipal_maximalIdeal ⟨algebraMap ℚ[X] _ Polynomial.X, by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]⟩

/-- Cuspidal witness: the rational plane cusp `RatPlaneCurveQuot (-X₀) 0` satisfies
`IsQuadraticNode` with `a = -X₀` and `b = 0`. -/
theorem isQuadraticNode_ratCusp :
    IsQuadraticNode (ratPlaneCurvePolyMk (-MvPolynomial.X 0) 0 (MvPolynomial.X 0))
      (ratPlaneCurvePolyMk (-MvPolynomial.X 0) 0 (MvPolynomial.X 1))
      (ratPlaneCurvePolyMk (-MvPolynomial.X 0) 0 (-MvPolynomial.X 0))
      (ratPlaneCurvePolyMk (-MvPolynomial.X 0) 0 0) :=
  isQuadraticNode_ratPlaneCurveQuot (-MvPolynomial.X 0) 0

/-- Failure of reducedness when `IsUnit (discrim a b 1)` is dropped: for the rational plane cusp
`RatPlaneCurveQuot (-X₀) 0`, `(maximalIdeal _).AssociatedGraded` is NOT reduced. -/
theorem not_isReduced_associatedGraded_ratCusp :
    ¬ IsReduced (maximalIdeal (RatPlaneCurveQuot (-MvPolynomial.X 0) 0)).AssociatedGraded := by
  intro hred; have hnode := isQuadraticNode_ratCusp
  let η := Ideal.AssociatedGraded.mk (maximalIdeal (RatPlaneCurveQuot (-MvPolynomial.X 0) 0)) 1
    ⟨ratPlaneCurvePolyMk (-MvPolynomial.X 0) 0 (MvPolynomial.X 1),
      by simpa only [pow_one] using hnode.snd_mem_maximalIdeal⟩
  have hη_ne : η ≠ 0 := fun h0 ↦ hnode.gradedPieceOneBasis.ne_zero 1 <| DirectSum.of_injective 1 <|
    (by rw [hnode.gradedPieceOneBasis_one, ← Ideal.AssociatedGraded.mk_apply] :
      DirectSum.of _ 1 (hnode.gradedPieceOneBasis 1) = η).trans (h0.trans (map_zero _).symm)
  have hη_sq : η ^ 2 = 0 := by
    have hrel := IsQuadraticNode.associatedGraded_coord_rel hnode
    have ha_res : residue _ (ratPlaneCurvePolyMk (-MvPolynomial.X 0) 0 (-MvPolynomial.X 0)) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr
        (map_neg (ratPlaneCurvePolyMk (-MvPolynomial.X 0) 0) (MvPolynomial.X 0) ▸
          neg_mem hnode.fst_mem_maximalIdeal)
    have hb_res : residue _ (ratPlaneCurvePolyMk (-MvPolynomial.X 0) 0 0) = 0 := by simp
    dsimp only at hrel; simpa only [ha_res, hb_res, map_zero, zero_mul, zero_add] using hrel
  exact hη_ne (hred.eq_zero η ⟨2, hη_sq⟩)
end RationalWitnesses
end IsLocalRing
end PaperLib
end
end
