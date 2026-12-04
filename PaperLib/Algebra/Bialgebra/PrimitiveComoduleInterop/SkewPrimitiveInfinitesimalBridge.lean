module

public import PaperLib.Algebra.Bialgebra.BraidedSkewPrimitive
public import PaperLib.Algebra.Bialgebra.Infinitesimal
public import PaperLib.Algebra.Coalgebra.Coderivation
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.Fin
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GroupWithZero.Action.Opposite
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Conv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Cat
import TauCeti.Algebra.Coalgebra.Comodule.Hom
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic

/-!
# Skew-Primitive Elements, Rank-One & Two-Step Comodules, and Infinitesimal Coderivation Bridges

Bridges between group-like elements, skew-primitive and braided skew-primitive elements, right
comodules, Lie and braided commutators, coderivations, and infinitesimal bialgebras:

1. **Group-Like Elements and Invertible Rank-One Comodules**:
   `grouplike_gives_oneDimComodule`, `oneDimComoduleEquivGroupLike`,
   `oneDimComoduleTensorIsoMul`, `oneDimComoduleTensorInvIsoTrivial`,
   `hopfAlgebraGrouplikeOneDimComoduleInvertible`,
   `posBraidedSkewPrimitiveOneDimComodule`, `negBraidedSkewPrimitiveOneDimComodule`.
2. **Skew-Primitive Elements and Two-Dimensional Triangular Comodule Extensions**:
   `twoStepComoduleCoact`, `skewPrimitive_gives_twoStepComoduleExtension`,
   `twoStepExtensionInlHom`, `twoStepExtensionSndHom`, `twoStepExtension_range_inl_eq_ker_snd`,
   `twoStepExtension_coefficientMatrix`, `twoStepTriangularCoact_isComodule_iff`,
   `twoStepComoduleExtension_splits_iff`, `posBraidedSkewPrimitiveTwoStepComoduleExtension`,
   `negBraidedSkewPrimitiveTwoStepComoduleExtension`.
3. **Closedness of Primitives under Lie and Braided Commutators**:
   `primitiveSubmodule`, `primitiveLieSubalgebra`, `braidedCommutator`,
   `braidedCommutator_isSkewPrimitiveElem`, `mixedSkewPrimitive_commutator_isSkewPrimitiveElem`,
   `posBraidedSkewPrimitive_braidedCommutator_isSkewPrimitiveElem`,
   `posNegBraidedSkewPrimitive_commutator_isSkewPrimitiveElem`.
4. **Unital/Counital Compatibility of Infinitesimal Coderivation Bialgebras**:
   `IsTensorBimoduleDerivation`, `infinitesimalComul_coderivation_bridge`,
   `not_exists_counit_of_isJoniRotaInfinitesimalBialgebra`, `coalgOfUnitalInfinitesimal`,
   `isGroupLikeElem_one_coalgOfUnitalInfinitesimal`,
   `coderivation_map_one_isPrimitive_coalgOfUnitalInfinitesimal`,
   `reducedInfinitesimalComul_mul_of_mem_ker`, `polyDeconcatComul`, `polyDeconcatCoalg`,
   and positive/negative separation witnesses over `ℚ`.
-/

public section

open scoped TensorProduct

namespace Algebra.ComoduleDualInterop

/-! ### 1. Group-Like Elements and Invertible Rank-One Comodules -/

section RankOneComodules

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Rank-one right `C`-comodule structure on `R` attached to a group-like element `g : C`, with
coaction `r ↦ r ⊗ₜ[R] g`. -/
@[implicit_reducible, nolint defsWithUnderscore]
def grouplike_gives_oneDimComodule {g : C} (hg : IsGroupLikeElem R g) : TauCeti.Comodule R C R :=
  TauCeti.Comodule.groupLike ⟨g, hg⟩

/-- Definitional unfolding of `Algebra.ComoduleDualInterop.grouplike_gives_oneDimComodule`. -/
theorem grouplike_gives_oneDimComodule_def {g : C} (hg : IsGroupLikeElem R g) :
    grouplike_gives_oneDimComodule hg = TauCeti.Comodule.groupLike ⟨g, hg⟩ := by
  rw [grouplike_gives_oneDimComodule]

/-- Coaction of `grouplike_gives_oneDimComodule hg` evaluated at `r : R`. -/
@[simp]
theorem grouplike_gives_oneDimComodule_coact_apply {g : C} (hg : IsGroupLikeElem R g) (r : R) :
    (grouplike_gives_oneDimComodule hg).coact r = r ⊗ₜ[R] g := by
  rw [grouplike_gives_oneDimComodule]; rfl

/-- Coaction of `grouplike_gives_oneDimComodule hg` evaluated at `1 : R`. -/
@[simp]
theorem grouplike_gives_oneDimComodule_coact_one {g : C} (hg : IsGroupLikeElem R g) :
    (grouplike_gives_oneDimComodule hg).coact (1 : R) = (1 : R) ⊗ₜ[R] g := by
  rw [grouplike_gives_oneDimComodule]; rfl

/-- The coaction map of `grouplike_gives_oneDimComodule hg` equals
`(_root_.TensorProduct.mk R R C).flip g`. -/
@[simp]
theorem grouplike_gives_oneDimComodule_coact {g : C} (hg : IsGroupLikeElem R g) :
    (grouplike_gives_oneDimComodule hg).coact = (_root_.TensorProduct.mk R R C).flip g := by
  rw [grouplike_gives_oneDimComodule]; rfl

/-- Over a bialgebra, the rank-one comodule of `1` agrees with `TauCeti.Comodule.trivial`. -/
@[simp]
theorem grouplike_gives_oneDimComodule_one {B : Type*} [Semiring B] [Bialgebra R B] :
    grouplike_gives_oneDimComodule (IsGroupLikeElem.one (R := R) (A := B)) =
      TauCeti.Comodule.trivial := by rw [grouplike_gives_oneDimComodule]; rfl

private lemma oneDimComodule_coact_one (ρ : TauCeti.Comodule R C R) :
    ρ.coact (1 : R) = (1 : R) ⊗ₜ[R] _root_.TensorProduct.lid R C (ρ.coact (1 : R)) :=
  ((_root_.TensorProduct.lid R C).symm_apply_apply (ρ.coact (1 : R))).symm

private lemma oneDimComodule_coact_apply (ρ : TauCeti.Comodule R C R) (r : R) :
    ρ.coact r = r ⊗ₜ[R] _root_.TensorProduct.lid R C (ρ.coact (1 : R)) := by
  calc ρ.coact r = ρ.coact (r • (1 : R)) := by rw [smul_eq_mul, mul_one]
    _ = r • ρ.coact (1 : R) := ρ.coact.map_smul r 1
    _ = r • ((1 : R) ⊗ₜ[R] _root_.TensorProduct.lid R C (ρ.coact (1 : R))) := by
        rw [← oneDimComodule_coact_one]
    _ = r ⊗ₜ[R] _root_.TensorProduct.lid R C (ρ.coact (1 : R)) := by
        rw [_root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma oneDimComodule_isGroupLikeElem (ρ : TauCeti.Comodule R C R) :
    IsGroupLikeElem R (_root_.TensorProduct.lid R C (ρ.coact (1 : R))) := by
  set g : C := _root_.TensorProduct.lid R C (ρ.coact (1 : R))
  have h1 : ρ.coact (1 : R) = (1 : R) ⊗ₜ[R] g := oneDimComodule_coact_one ρ
  constructor
  · have hcou := ρ.lTensor_counit_coact (1 : R)
    rw [h1, LinearMap.lTensor_tmul] at hcou
    simpa only [_root_.TensorProduct.lid_tmul, one_smul] using
      congrArg (_root_.TensorProduct.lid R R) hcou
  · have hco := ρ.coassoc_apply (1 : R)
    rw [h1, LinearMap.rTensor_tmul, h1, _root_.TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
      at hco
    simpa only [_root_.TensorProduct.lid_tmul, one_smul] using
      (congrArg (_root_.TensorProduct.lid R (C ⊗[R] C)) hco).symm

variable (R C) in
/-- Bidirectional equivalence between right `C`-comodule structures on `R` and group-like elements
of `C`, sending `ρ` to `_root_.TensorProduct.lid R C (ρ.coact 1)` and `g` to
`grouplike_gives_oneDimComodule g.2`. -/
noncomputable def oneDimComoduleEquivGroupLike : TauCeti.Comodule R C R ≃ GroupLike R C where
  toFun ρ := ⟨_root_.TensorProduct.lid R C (ρ.coact (1 : R)), oneDimComodule_isGroupLikeElem ρ⟩
  invFun g := grouplike_gives_oneDimComodule g.2
  left_inv ρ := TauCeti.Comodule.ext (LinearMap.ext fun r ↦ (oneDimComodule_coact_apply ρ r).symm)
  right_inv g := GroupLike.ext (by simp)

/-- Forward evaluation of `oneDimComoduleEquivGroupLike`. -/
@[simp]
theorem oneDimComoduleEquivGroupLike_apply (ρ : TauCeti.Comodule R C R) :
    ((oneDimComoduleEquivGroupLike R C ρ : GroupLike R C) : C) =
      _root_.TensorProduct.lid R C (ρ.coact (1 : R)) := by rw [oneDimComoduleEquivGroupLike]; rfl

/-- Inverse evaluation of `oneDimComoduleEquivGroupLike`. -/
@[simp]
theorem oneDimComoduleEquivGroupLike_symm_apply (g : GroupLike R C) :
    (oneDimComoduleEquivGroupLike R C).symm g = grouplike_gives_oneDimComodule g.2 := by
  rw [oneDimComoduleEquivGroupLike]; rfl

end RankOneComodules

section RankOneTensorAndInvertibility

variable {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]

/-- In a bialgebra `B`, the tensor product of two rank-one comodules
`grouplike_gives_oneDimComodule hg` and `grouplike_gives_oneDimComodule hh` on `R ⊗[R] R` is
isomorphic via `_root_.TensorProduct.lid R R` as a right `B`-comodule to
`grouplike_gives_oneDimComodule (hg.mul hh)`. -/
noncomputable def oneDimComoduleTensorIsoMul {g h : B} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) :
    let _inst₁ : TauCeti.Comodule R B (R ⊗[R] R) := @TauCeti.Comodule.tensor R B R R _ _ _ _ _
      (grouplike_gives_oneDimComodule hg) _ _ (grouplike_gives_oneDimComodule hh)
    let _inst₂ : TauCeti.Comodule R B R := grouplike_gives_oneDimComodule (hg.mul hh)
    TauCeti.ComoduleCat.of R B (R ⊗[R] R) ≅ TauCeti.ComoduleCat.of R B R :=
  let _ : TauCeti.Comodule R B (R ⊗[R] R) := @TauCeti.Comodule.tensor R B R R _ _ _ _ _
    (grouplike_gives_oneDimComodule hg) _ _ (grouplike_gives_oneDimComodule hh)
  let _ : TauCeti.Comodule R B R := grouplike_gives_oneDimComodule (hg.mul hh)
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := B) (_root_.TensorProduct.lid R R)
    (LinearMap.ext fun x ↦ _root_.TensorProduct.inductionOn x
      (fun r₁ r₂ ↦ by simp [TauCeti.Comodule.tensor_coact])
      (fun x y hx hy ↦ by simp only [map_add, hx, hy]))

/-- Forward action of `oneDimComoduleTensorIsoMul` on elements of `R ⊗[R] R`. -/
@[simp]
theorem oneDimComoduleTensorIsoMul_hom_apply {g h : B} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (x : R ⊗[R] R) :
    TauCeti.ComoduleCat.hom R B (oneDimComoduleTensorIsoMul hg hh).hom x =
      _root_.TensorProduct.lid R R x := by rw [oneDimComoduleTensorIsoMul]; rfl

/-- Inverse action of `oneDimComoduleTensorIsoMul` on elements of `R`. -/
@[simp]
theorem oneDimComoduleTensorIsoMul_inv_apply {g h : B} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (r : R) :
    TauCeti.ComoduleCat.hom R B (oneDimComoduleTensorIsoMul hg hh).inv r =
      (_root_.TensorProduct.lid R R).symm r := by rw [oneDimComoduleTensorIsoMul]; rfl

/-- For a unit `u : Bˣ` with `IsGroupLikeElem R u.val`, the tensor product of the rank-one
comodules for `u` and `u⁻¹` is isomorphic as a right `B`-comodule to the trivial rank-one
comodule `grouplike_gives_oneDimComodule IsGroupLikeElem.one`. -/
noncomputable def oneDimComoduleTensorInvIsoTrivial (u : Bˣ) (hu : IsGroupLikeElem R u.val) :
    let _inst₁ : TauCeti.Comodule R B (R ⊗[R] R) := @TauCeti.Comodule.tensor R B R R _ _ _ _ _
      (grouplike_gives_oneDimComodule hu) _ _
      (grouplike_gives_oneDimComodule (isGroupLikeElem_unitsInv.mpr hu))
    let _inst₂ : TauCeti.Comodule R B R :=
      grouplike_gives_oneDimComodule (IsGroupLikeElem.one (R := R) (A := B))
    TauCeti.ComoduleCat.of R B (R ⊗[R] R) ≅ TauCeti.ComoduleCat.of R B R :=
  let _ : TauCeti.Comodule R B (R ⊗[R] R) := @TauCeti.Comodule.tensor R B R R _ _ _ _ _
    (grouplike_gives_oneDimComodule hu) _ _
    (grouplike_gives_oneDimComodule (isGroupLikeElem_unitsInv.mpr hu))
  let _ : TauCeti.Comodule R B R :=
    grouplike_gives_oneDimComodule (IsGroupLikeElem.one (R := R) (A := B))
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := B) (_root_.TensorProduct.lid R R)
    (LinearMap.ext fun x ↦ _root_.TensorProduct.inductionOn x
      (fun r₁ r₂ ↦ by simp [TauCeti.Comodule.tensor_coact, u.mul_inv])
      (fun x y hx hy ↦ by simp only [map_add, hx, hy]))

/-- Forward action of `oneDimComoduleTensorInvIsoTrivial` on elements of `R ⊗[R] R`. -/
@[simp]
theorem oneDimComoduleTensorInvIsoTrivial_hom_apply (u : Bˣ) (hu : IsGroupLikeElem R u.val)
    (x : R ⊗[R] R) :
    TauCeti.ComoduleCat.hom R B (oneDimComoduleTensorInvIsoTrivial u hu).hom x =
      _root_.TensorProduct.lid R R x := by rw [oneDimComoduleTensorInvIsoTrivial]; rfl

/-- Inverse action of `oneDimComoduleTensorInvIsoTrivial` on elements of `R`. -/
@[simp]
theorem oneDimComoduleTensorInvIsoTrivial_inv_apply (u : Bˣ) (hu : IsGroupLikeElem R u.val)
    (r : R) :
    TauCeti.ComoduleCat.hom R B (oneDimComoduleTensorInvIsoTrivial u hu).inv r =
      (_root_.TensorProduct.lid R R).symm r := by rw [oneDimComoduleTensorInvIsoTrivial]; rfl

/-- Rank-one right `B`-comodule attached to the Cartan element `κ` of a positive $q$-braided
skew-primitive pair `(κ, bPos)`. -/
@[implicit_reducible]
def posBraidedSkewPrimitiveOneDimComodule {q : R} {κ bPos : B}
    (h : Bialgebra.IsPosBraidedSkewPrimitive q κ bPos) : TauCeti.Comodule R B R :=
  grouplike_gives_oneDimComodule h.isGroupLikeElem

/-- Coaction evaluation for `posBraidedSkewPrimitiveOneDimComodule`. -/
@[simp]
theorem posBraidedSkewPrimitiveOneDimComodule_coact_apply {q : R} {κ bPos : B}
    (h : Bialgebra.IsPosBraidedSkewPrimitive q κ bPos) (r : R) :
    (posBraidedSkewPrimitiveOneDimComodule h).coact r = r ⊗ₜ[R] κ := by
  rw [posBraidedSkewPrimitiveOneDimComodule, grouplike_gives_oneDimComodule_coact_apply]

/-- Rank-one right `B`-comodule attached to the Cartan power `κ ^ n` of a positive $q$-braided
skew-primitive pair `(κ, bPos)`. -/
@[implicit_reducible]
def posBraidedSkewPrimitivePowOneDimComodule {q : R} {κ bPos : B}
    (h : Bialgebra.IsPosBraidedSkewPrimitive q κ bPos) (n : ℕ) : TauCeti.Comodule R B R :=
  grouplike_gives_oneDimComodule (h.isGroupLikeElem.pow (n := n))

/-- Coaction evaluation for `posBraidedSkewPrimitivePowOneDimComodule`. -/
@[simp]
theorem posBraidedSkewPrimitivePowOneDimComodule_coact_apply {q : R} {κ bPos : B}
    (h : Bialgebra.IsPosBraidedSkewPrimitive q κ bPos) (n : ℕ) (r : R) :
    (posBraidedSkewPrimitivePowOneDimComodule h n).coact r = r ⊗ₜ[R] (κ ^ n) := by
  rw [posBraidedSkewPrimitivePowOneDimComodule, grouplike_gives_oneDimComodule_coact_apply]

/-- Rank-one right `B`-comodule attached to the Cartan element `lam` of a negative $q$-braided
skew-primitive pair `(lam, bNeg)`. -/
@[implicit_reducible]
def negBraidedSkewPrimitiveOneDimComodule {q : R} {lam bNeg : B}
    (h : Bialgebra.IsNegBraidedSkewPrimitive q lam bNeg) : TauCeti.Comodule R B R :=
  grouplike_gives_oneDimComodule h.isGroupLikeElem

/-- Coaction evaluation for `negBraidedSkewPrimitiveOneDimComodule`. -/
@[simp]
theorem negBraidedSkewPrimitiveOneDimComodule_coact_apply {q : R} {lam bNeg : B}
    (h : Bialgebra.IsNegBraidedSkewPrimitive q lam bNeg) (r : R) :
    (negBraidedSkewPrimitiveOneDimComodule h).coact r = r ⊗ₜ[R] lam := by
  rw [negBraidedSkewPrimitiveOneDimComodule, grouplike_gives_oneDimComodule_coact_apply]

end RankOneTensorAndInvertibility

section HopfRankOneInvertibility

variable {R H : Type*} [CommSemiring R] [Ring H] [HopfAlgebra R H]

/-- In a Hopf algebra `H`, every group-like element `g` has inverse `HopfAlgebra.antipode R g`, and
the tensor product of `grouplike_gives_oneDimComodule hg` with
`grouplike_gives_oneDimComodule hg.antipode` is isomorphic as a right `H`-comodule to the trivial
rank-one comodule `grouplike_gives_oneDimComodule IsGroupLikeElem.one`. -/
noncomputable def hopfAlgebraGrouplikeOneDimComoduleInvertible {g : H}
    (hg : IsGroupLikeElem R g) :
    let _inst₁ : TauCeti.Comodule R H (R ⊗[R] R) :=
      @TauCeti.Comodule.tensor R H R R _ _ _ _ _ (grouplike_gives_oneDimComodule hg)
        _ _ (grouplike_gives_oneDimComodule hg.antipode)
    let _inst₂ : TauCeti.Comodule R H R :=
      grouplike_gives_oneDimComodule (IsGroupLikeElem.one (R := R) (A := H))
    TauCeti.ComoduleCat.of R H (R ⊗[R] R) ≅ TauCeti.ComoduleCat.of R H R :=
  let _ : TauCeti.Comodule R H (R ⊗[R] R) := @TauCeti.Comodule.tensor R H R R _ _ _ _ _
    (grouplike_gives_oneDimComodule hg) _ _ (grouplike_gives_oneDimComodule hg.antipode)
  let _ : TauCeti.Comodule R H R :=
    grouplike_gives_oneDimComodule (IsGroupLikeElem.one (R := R) (A := H))
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := H) (_root_.TensorProduct.lid R R)
    (LinearMap.ext fun x ↦ _root_.TensorProduct.inductionOn x
      (fun r₁ r₂ ↦ by simp [TauCeti.Comodule.tensor_coact, hg.mul_antipode_cancel])
      (fun x y hx hy ↦ by simp only [map_add, hx, hy]))

/-- Forward action of `hopfAlgebraGrouplikeOneDimComoduleInvertible` on `R ⊗[R] R`. -/
@[simp]
theorem hopfAlgebraGrouplikeOneDimComoduleInvertible_hom_apply {g : H}
    (hg : IsGroupLikeElem R g) (x : R ⊗[R] R) :
    TauCeti.ComoduleCat.hom R H (hopfAlgebraGrouplikeOneDimComoduleInvertible hg).hom x =
      _root_.TensorProduct.lid R R x := by
  rw [hopfAlgebraGrouplikeOneDimComoduleInvertible]; rfl

/-- Inverse action of `hopfAlgebraGrouplikeOneDimComoduleInvertible` on `R`. -/
@[simp]
theorem hopfAlgebraGrouplikeOneDimComoduleInvertible_inv_apply {g : H}
    (hg : IsGroupLikeElem R g) (r : R) :
    TauCeti.ComoduleCat.hom R H (hopfAlgebraGrouplikeOneDimComoduleInvertible hg).inv r =
      (_root_.TensorProduct.lid R R).symm r := by
  rw [hopfAlgebraGrouplikeOneDimComoduleInvertible]; rfl

end HopfRankOneInvertibility

/-! ### 2. Skew-Primitive Elements and Two-Dimensional Triangular Comodule Extensions -/

section TwoStepComoduleExtensions

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]

/-- Upper-triangular two-step linear coaction candidate on `R × R` attached to `g, h, x : C`,
sending `(a, b) ↦ (1, 0) ⊗ₜ[R] (a • g + b • x) + (0, 1) ⊗ₜ[R] (b • h)`. -/
def twoStepComoduleCoact (g h x : C) : (R × R) →ₗ[R] (R × R) ⊗[R] C where
  toFun p := (((1 : R), (0 : R)) : R × R) ⊗ₜ[R] (p.1 • g + p.2 • x) +
    (((0 : R), (1 : R)) : R × R) ⊗ₜ[R] (p.2 • h)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, _root_.TensorProduct.tmul_add]; ac_rfl
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul,
      _root_.TensorProduct.tmul_add, _root_.TensorProduct.tmul_smul, smul_add, add_assoc,
      RingHom.id_apply]

/-- Evaluation of `twoStepComoduleCoact g h x` on `(a, b) : R × R`. -/
@[simp]
theorem twoStepComoduleCoact_apply (g h x : C) (a b : R) :
    twoStepComoduleCoact g h x (a, b) =
      (((1 : R), (0 : R)) : R × R) ⊗ₜ[R] (a • g + b • x) +
        (((0 : R), (1 : R)) : R × R) ⊗ₜ[R] (b • h) := by rw [twoStepComoduleCoact]; rfl

/-- Evaluation of `twoStepComoduleCoact g h x` on the first standard basis vector `(1, 0)`. -/
theorem twoStepComoduleCoact_one_zero (g h x : C) :
    twoStepComoduleCoact g h x ((1 : R), (0 : R)) =
      (((1 : R), (0 : R)) : R × R) ⊗ₜ[R] g := by simp

/-- Evaluation of `twoStepComoduleCoact g h x` on the second standard basis vector `(0, 1)`. -/
theorem twoStepComoduleCoact_zero_one (g h x : C) :
    twoStepComoduleCoact g h x ((0 : R), (1 : R)) =
      (((1 : R), (0 : R)) : R × R) ⊗ₜ[R] x + (((0 : R), (1 : R)) : R × R) ⊗ₜ[R] h := by simp

variable [Coalgebra R C]

private lemma twoStepComoduleCoact_coassoc_of {g h x : C} (hg : Coalgebra.comul g = g ⊗ₜ[R] g)
    (hh : Coalgebra.comul h = h ⊗ₜ[R] h) (hx : Coalgebra.comul x = g ⊗ₜ[R] x + x ⊗ₜ[R] h) :
    (_root_.TensorProduct.assoc R (R × R) C C).toLinearMap ∘ₗ
        (twoStepComoduleCoact (R := R) g h x).rTensor C ∘ₗ
        twoStepComoduleCoact (R := R) g h x =
      Coalgebra.comul.lTensor (R × R) ∘ₗ twoStepComoduleCoact (R := R) g h x := by
  refine LinearMap.ext fun ⟨a, b⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twoStepComoduleCoact_apply,
    map_add, LinearMap.rTensor_tmul, map_smul, _root_.TensorProduct.add_tmul,
    _root_.TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, hg, hh, hx,
    _root_.TensorProduct.tmul_add, _root_.TensorProduct.tmul_smul, smul_add, zero_smul,
    one_smul, _root_.TensorProduct.tmul_zero, add_zero, zero_add]
  simp only [add_assoc, add_left_comm, add_comm]

private lemma twoStepComoduleCoact_counit_of {g h x : C} (hg : Coalgebra.counit (R := R) g = 1)
    (hh : Coalgebra.counit (R := R) h = 1) (hx : Coalgebra.counit (R := R) x = 0) :
    Coalgebra.counit.lTensor (R × R) ∘ₗ twoStepComoduleCoact (R := R) g h x =
      (_root_.TensorProduct.mk R (R × R) R).flip 1 := by
  refine LinearMap.ext fun ⟨a, b⟩ ↦ ?_
  simp only [LinearMap.comp_apply, twoStepComoduleCoact_apply, map_add, LinearMap.lTensor_tmul,
    map_smul, hg, hh, hx, smul_eq_mul, mul_one, mul_zero, add_zero, LinearMap.flip_apply,
    _root_.TensorProduct.mk_apply]
  have hab : ((a, b) : R × R) = a • ((1 : R), (0 : R)) + b • ((0 : R), (1 : R)) := by
    ext <;> simp
  rw [hab, _root_.TensorProduct.add_tmul, _root_.TensorProduct.smul_tmul,
    _root_.TensorProduct.smul_tmul]
  simp

/-- Two-dimensional upper-triangular right `C`-comodule extension on `R × R` attached to
group-like elements `g, h` and a `(g, h)`-skew-primitive element `x`. -/
@[implicit_reducible, nolint defsWithUnderscore]
def skewPrimitive_gives_twoStepComoduleExtension {g h x : C} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (hx : Coalgebra.IsSkewPrimitiveElem R g h x) :
    TauCeti.Comodule R C (R × R) where
  coact := twoStepComoduleCoact g h x
  coassoc := twoStepComoduleCoact_coassoc_of hg.comul_eq_tmul_self hh.comul_eq_tmul_self
    hx.comul_eq_tmul_add_tmul
  lTensor_counit_comp_coact :=
    twoStepComoduleCoact_counit_of hg.counit_eq_one hh.counit_eq_one hx.counit_eq_zero

/-- The coaction of `skewPrimitive_gives_twoStepComoduleExtension hg hh hx` is
`twoStepComoduleCoact g h x`. -/
@[simp]
theorem skewPrimitive_gives_twoStepComoduleExtension_coact {g h x : C} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (hx : Coalgebra.IsSkewPrimitiveElem R g h x) :
    (skewPrimitive_gives_twoStepComoduleExtension hg hh hx).coact = twoStepComoduleCoact g h x := by
  rw [skewPrimitive_gives_twoStepComoduleExtension]; rfl

/-- Pointwise evaluation of `(skewPrimitive_gives_twoStepComoduleExtension hg hh hx).coact`. -/
theorem skewPrimitive_gives_twoStepComoduleExtension_coact_apply {g h x : C}
    (hg : IsGroupLikeElem R g) (hh : IsGroupLikeElem R h)
    (hx : Coalgebra.IsSkewPrimitiveElem R g h x) (p : R × R) :
    (skewPrimitive_gives_twoStepComoduleExtension hg hh hx).coact p =
      twoStepComoduleCoact g h x p := by rw [skewPrimitive_gives_twoStepComoduleExtension]; rfl

/-- Canonical injective right `C`-comodule inclusion `R_g → (R × R)_{g,h,x}`. -/
def twoStepExtensionInlHom {g h x : C} (hg : IsGroupLikeElem R g) (hh : IsGroupLikeElem R h)
    (hx : Coalgebra.IsSkewPrimitiveElem R g h x) :
    let _inst₁ : TauCeti.Comodule R C R := grouplike_gives_oneDimComodule hg
    let _inst₂ : TauCeti.Comodule R C (R × R) :=
      skewPrimitive_gives_twoStepComoduleExtension hg hh hx
    TauCeti.Comodule.Hom R C R (R × R) :=
  let _ : TauCeti.Comodule R C R := grouplike_gives_oneDimComodule hg
  let _ : TauCeti.Comodule R C (R × R) := skewPrimitive_gives_twoStepComoduleExtension hg hh hx
  { toLinearMap := LinearMap.inl R R R
    map_coact := LinearMap.ext fun r ↦ by
      simp only [LinearMap.comp_apply, grouplike_gives_oneDimComodule_coact_apply,
        _root_.TensorProduct.map_tmul, LinearMap.inl_apply, LinearMap.id_apply,
        skewPrimitive_gives_twoStepComoduleExtension_coact_apply, twoStepComoduleCoact_apply,
        zero_smul, add_zero, _root_.TensorProduct.tmul_zero]
      have hr : (r, (0 : R)) = r • ((1 : R), (0 : R)) :=
        Prod.ext (mul_one r).symm (mul_zero r).symm
      rw [hr, _root_.TensorProduct.smul_tmul] }

/-- Pointwise evaluation of `twoStepExtensionInlHom`. -/
@[simp]
theorem twoStepExtensionInlHom_apply {g h x : C} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (hx : Coalgebra.IsSkewPrimitiveElem R g h x) (r : R) :
    twoStepExtensionInlHom hg hh hx r = (r, 0) := by rw [twoStepExtensionInlHom]; rfl

/-- Injectivity of `twoStepExtensionInlHom`. -/
theorem twoStepExtensionInlHom_injective {g h x : C} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (hx : Coalgebra.IsSkewPrimitiveElem R g h x) :
    Function.Injective (twoStepExtensionInlHom hg hh hx) := fun _ _ h12 ↦ by simpa using h12

/-- Canonical surjective right `C`-comodule projection `(R × R)_{g,h,x} → R_h`. -/
def twoStepExtensionSndHom {g h x : C} (hg : IsGroupLikeElem R g) (hh : IsGroupLikeElem R h)
    (hx : Coalgebra.IsSkewPrimitiveElem R g h x) :
    let _inst₁ : TauCeti.Comodule R C (R × R) :=
      skewPrimitive_gives_twoStepComoduleExtension hg hh hx
    let _inst₂ : TauCeti.Comodule R C R := grouplike_gives_oneDimComodule hh
    TauCeti.Comodule.Hom R C (R × R) R :=
  let _ : TauCeti.Comodule R C (R × R) := skewPrimitive_gives_twoStepComoduleExtension hg hh hx
  let _ : TauCeti.Comodule R C R := grouplike_gives_oneDimComodule hh
  { toLinearMap := LinearMap.snd R R R
    map_coact := LinearMap.ext fun ⟨_, _⟩ ↦ by simp [_root_.TensorProduct.smul_tmul'] }

/-- Pointwise evaluation of `twoStepExtensionSndHom`. -/
@[simp]
theorem twoStepExtensionSndHom_apply {g h x : C} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (hx : Coalgebra.IsSkewPrimitiveElem R g h x) (p : R × R) :
    twoStepExtensionSndHom hg hh hx p = p.2 := by rw [twoStepExtensionSndHom]; rfl

/-- Surjectivity of `twoStepExtensionSndHom`. -/
theorem twoStepExtensionSndHom_surjective {g h x : C} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (hx : Coalgebra.IsSkewPrimitiveElem R g h x) :
    Function.Surjective (twoStepExtensionSndHom hg hh hx) := fun b ↦ ⟨(0, b), by simp⟩

/-- Exactness at the middle term of `0 → R_g → (R × R)_{g,h,x} → R_h → 0`: the range of
`twoStepExtensionInlHom` equals the kernel of `twoStepExtensionSndHom`. -/
theorem twoStepExtension_range_inl_eq_ker_snd {g h x : C} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (hx : Coalgebra.IsSkewPrimitiveElem R g h x) :
    let _inst₁ : TauCeti.Comodule R C R := grouplike_gives_oneDimComodule hg
    let _inst₂ : TauCeti.Comodule R C (R × R) :=
      skewPrimitive_gives_twoStepComoduleExtension hg hh hx
    LinearMap.range (twoStepExtensionInlHom hg hh hx).toLinearMap =
      LinearMap.ker
        (@TauCeti.Comodule.Hom.toLinearMap R C (R × R) R _ _ _ _ _ _
          (skewPrimitive_gives_twoStepComoduleExtension hg hh hx) _ _
          (grouplike_gives_oneDimComodule hh) (twoStepExtensionSndHom hg hh hx)) := by
  ext ⟨a, b⟩; simp [eq_comm]

/-- The `2 × 2` coefficient matrix of `skewPrimitive_gives_twoStepComoduleExtension hg hh hx` with
respect to the standard basis `Module.Basis.finTwoProd R` of `R × R` is upper-triangular
`Matrix.of ![![g, x], ![0, h]]`. -/
theorem twoStepExtension_coefficientMatrix {g h x : C} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (hx : Coalgebra.IsSkewPrimitiveElem R g h x) :
    let _inst : TauCeti.Comodule R C (R × R) :=
      skewPrimitive_gives_twoStepComoduleExtension hg hh hx
    TauCeti.Comodule.coefficientMatrix (C := C) (Module.Basis.finTwoProd R) =
      Matrix.of ![![g, x], ![0, h]] := by
  let _ : TauCeti.Comodule R C (R × R) := skewPrimitive_gives_twoStepComoduleExtension hg hh hx
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.Comodule.coefficientMatrix_apply, TauCeti.Comodule.matrixCoefficient_def]

/-- Bidirectional characterization: `twoStepComoduleCoact g h x` satisfies the comodule
coassociativity and counit laws if and only if `g` and `h` are group-like and `x` is
`(g, h)`-skew-primitive. -/
theorem twoStepTriangularCoact_isComodule_iff (g h x : C) :
    ((_root_.TensorProduct.assoc R (R × R) C C).toLinearMap ∘ₗ
        (twoStepComoduleCoact (R := R) g h x).rTensor C ∘ₗ
        twoStepComoduleCoact (R := R) g h x =
      Coalgebra.comul.lTensor (R × R) ∘ₗ twoStepComoduleCoact (R := R) g h x ∧
    Coalgebra.counit.lTensor (R × R) ∘ₗ twoStepComoduleCoact (R := R) g h x =
      (_root_.TensorProduct.mk R (R × R) R).flip 1) ↔
    IsGroupLikeElem R g ∧ IsGroupLikeElem R h ∧ Coalgebra.IsSkewPrimitiveElem R g h x := by
  refine ⟨fun ⟨hco, hcou⟩ ↦ ?_, fun ⟨hg, hh, hx⟩ ↦
    ⟨twoStepComoduleCoact_coassoc_of hg.comul_eq_tmul_self hh.comul_eq_tmul_self
      hx.comul_eq_tmul_add_tmul,
     twoStepComoduleCoact_counit_of hg.counit_eq_one hh.counit_eq_one hx.counit_eq_zero⟩⟩
  let pFstC : (R × R) ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] C :=
    (_root_.TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ (LinearMap.fst R R R).rTensor _
  let pSndC : (R × R) ⊗[R] (C ⊗[R] C) →ₗ[R] C ⊗[R] C :=
    (_root_.TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ (LinearMap.snd R R R).rTensor _
  let pFstR : (R × R) ⊗[R] R →ₗ[R] R :=
    (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ (LinearMap.fst R R R).rTensor R
  let pSndR : (R × R) ⊗[R] R →ₗ[R] R :=
    (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ (LinearMap.snd R R R).rTensor R
  have hco10 := congrArg pFstC (LinearMap.congr_fun hco (1, 0))
  have hco01_fst := congrArg pFstC (LinearMap.congr_fun hco (0, 1))
  have hco01_snd := congrArg pSndC (LinearMap.congr_fun hco (0, 1))
  have hcou10 := congrArg pFstR (LinearMap.congr_fun hcou (1, 0))
  have hcou01_fst := congrArg pFstR (LinearMap.congr_fun hcou (0, 1))
  have hcou01_snd := congrArg pSndR (LinearMap.congr_fun hcou (0, 1))
  simp only [pFstC, pSndC, pFstR, pSndR, LinearMap.comp_apply, LinearEquiv.coe_coe,
    twoStepComoduleCoact_one_zero, twoStepComoduleCoact_zero_one, _root_.TensorProduct.add_tmul,
    LinearMap.rTensor_tmul, _root_.TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    LinearMap.fst_apply, LinearMap.snd_apply, _root_.TensorProduct.lid_tmul, one_smul, map_zero,
    _root_.TensorProduct.zero_tmul, add_zero, zero_add, map_add, LinearMap.flip_apply,
    _root_.TensorProduct.mk_apply] at hco10 hco01_fst hco01_snd hcou10 hcou01_fst hcou01_snd
  exact ⟨⟨hcou10, hco10.symm⟩, ⟨hcou01_snd, hco01_snd.symm⟩, ⟨hcou01_fst, hco01_fst.symm⟩⟩

end TwoStepComoduleExtensions

section TwoStepSplittingAndBraided

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- Coboundary splitting criterion: over a commutative ring `R`, `twoStepExtensionSndHom` admits
a right `C`-comodule section `s : Hom R C R (R × R)` with
`∀ r, twoStepExtensionSndHom ... (s r) = r` if and only if `x` is a coboundary `x = r • (h - g)`
for some `r : R`. -/
theorem twoStepComoduleExtension_splits_iff {g h x : C} (hg : IsGroupLikeElem R g)
    (hh : IsGroupLikeElem R h) (hx : Coalgebra.IsSkewPrimitiveElem R g h x) :
    let _inst₁ : TauCeti.Comodule R C R := grouplike_gives_oneDimComodule hh
    let _inst₂ : TauCeti.Comodule R C (R × R) :=
      skewPrimitive_gives_twoStepComoduleExtension hg hh hx
    (∃ s : TauCeti.Comodule.Hom R C R (R × R),
      ∀ r : R, twoStepExtensionSndHom hg hh hx (s r) = r) ↔
      ∃ r : R, x = r • (h - g) := by
  let _ : TauCeti.Comodule R C R := grouplike_gives_oneDimComodule hh
  let _ : TauCeti.Comodule R C (R × R) := skewPrimitive_gives_twoStepComoduleExtension hg hh hx
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(s 1).1, ?_⟩
    let pFstC : (R × R) ⊗[R] C →ₗ[R] C :=
      (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ (LinearMap.fst R R R).rTensor C
    have hproj := congrArg pFstC (s.map_coact_apply (1 : R))
    have hs1_pair : s 1 = ((s 1).1, (1 : R)) := Prod.ext rfl (hs 1)
    simp only [pFstC, LinearMap.comp_apply, grouplike_gives_oneDimComodule_coact_one,
      _root_.TensorProduct.map_tmul, TauCeti.Comodule.Hom.coe_toLinearMap, LinearMap.id_apply,
      skewPrimitive_gives_twoStepComoduleExtension_coact_apply] at hproj
    rw [hs1_pair, twoStepComoduleCoact_apply] at hproj
    simp only [map_add, LinearMap.rTensor_tmul, LinearMap.fst_apply, LinearEquiv.coe_toLinearMap,
      _root_.TensorProduct.lid_tmul, one_smul, zero_smul, add_zero] at hproj
    rw [smul_sub]
    exact eq_sub_of_add_eq' hproj.symm
  · rintro ⟨r, rfl⟩
    let sLin : R →ₗ[R] R × R :=
      { toFun := fun a ↦ (a * r, a)
        map_add' := fun a b ↦ by simp [add_mul]
        map_smul' := fun c a ↦ by simp [mul_assoc] }
    refine ⟨⟨sLin, LinearMap.ext fun a ↦ ?_⟩, fun _ ↦ rfl⟩
    simp only [sLin, LinearMap.comp_apply, grouplike_gives_oneDimComodule_coact_apply,
      _root_.TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      skewPrimitive_gives_twoStepComoduleExtension_coact_apply, twoStepComoduleCoact_apply]
    have hs1 : (a * r, a) = (a * r) • ((1 : R), (0 : R)) + a • ((0 : R), (1 : R)) := by
      ext <;> simp
    rw [hs1, _root_.TensorProduct.add_tmul, _root_.TensorProduct.smul_tmul,
      _root_.TensorProduct.smul_tmul]
    congr 2
    rw [smul_sub, smul_sub, ← mul_smul, ← mul_smul]; abel

/-- Two-dimensional right `B`-comodule extension attached to a positive $q$-braided skew-primitive
pair `(κ, bPos)`, extending `R_1` by `R_κ`. -/
@[implicit_reducible]
def posBraidedSkewPrimitiveTwoStepComoduleExtension {B : Type*} [Semiring B] [Bialgebra R B]
    {q : R} {κ bPos : B} (h : Bialgebra.IsPosBraidedSkewPrimitive q κ bPos) :
    TauCeti.Comodule R B (R × R) :=
  skewPrimitive_gives_twoStepComoduleExtension h.isGroupLikeElem IsGroupLikeElem.one
    h.isSkewPrimitiveElem

/-- Coaction formula for `posBraidedSkewPrimitiveTwoStepComoduleExtension`. -/
theorem posBraidedSkewPrimitiveTwoStepComoduleExtension_coact_apply {B : Type*} [Semiring B]
    [Bialgebra R B] {q : R} {κ bPos : B} (h : Bialgebra.IsPosBraidedSkewPrimitive q κ bPos)
    (a b : R) :
    (posBraidedSkewPrimitiveTwoStepComoduleExtension h).coact (a, b) =
      (((1 : R), (0 : R)) : R × R) ⊗ₜ[R] (a • κ + b • bPos) +
        (((0 : R), (1 : R)) : R × R) ⊗ₜ[R] (b • (1 : B)) := by
  rw [posBraidedSkewPrimitiveTwoStepComoduleExtension]; rfl

/-- Two-dimensional right `B`-comodule extension attached to a negative $q$-braided skew-primitive
pair `(lam, bNeg)`, extending `R_lam` by `R_1`. -/
@[implicit_reducible]
def negBraidedSkewPrimitiveTwoStepComoduleExtension {B : Type*} [Semiring B] [Bialgebra R B]
    {q : R} {lam bNeg : B} (h : Bialgebra.IsNegBraidedSkewPrimitive q lam bNeg) :
    TauCeti.Comodule R B (R × R) :=
  skewPrimitive_gives_twoStepComoduleExtension IsGroupLikeElem.one h.isGroupLikeElem
    h.isSkewPrimitiveElem

/-- Coaction formula for `negBraidedSkewPrimitiveTwoStepComoduleExtension`. -/
theorem negBraidedSkewPrimitiveTwoStepComoduleExtension_coact_apply {B : Type*} [Semiring B]
    [Bialgebra R B] {q : R} {lam bNeg : B} (h : Bialgebra.IsNegBraidedSkewPrimitive q lam bNeg)
    (a b : R) :
    (negBraidedSkewPrimitiveTwoStepComoduleExtension h).coact (a, b) =
      (((1 : R), (0 : R)) : R × R) ⊗ₜ[R] (a • (1 : B) + b • bNeg) +
        (((0 : R), (1 : R)) : R × R) ⊗ₜ[R] (b • lam) := by
  rw [negBraidedSkewPrimitiveTwoStepComoduleExtension]; rfl

end TwoStepSplittingAndBraided

/-! ### 3. Closedness of Primitives under Lie and Braided Commutators -/

section PrimitiveLieAndBraidedCommutators

section PrimitiveSubmodule

variable (R A : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The `R`-submodule `Coalgebra.skewPrimitive R (1 : A) 1` of primitive elements in a bialgebra
`A`. -/
def primitiveSubmodule : Submodule R A := Coalgebra.skewPrimitive R (1 : A) 1

/-- Definitional unfolding of `Algebra.ComoduleDualInterop.primitiveSubmodule`. -/
theorem primitiveSubmodule_def :
    primitiveSubmodule R A = Coalgebra.skewPrimitive R (1 : A) 1 := by rw [primitiveSubmodule]

/-- Membership in `primitiveSubmodule R A` is equivalent to `Bialgebra.IsPrimitiveElem R x`. -/
@[simp]
theorem mem_primitiveSubmodule_iff {x : A} :
    x ∈ primitiveSubmodule R A ↔ Bialgebra.IsPrimitiveElem R x := by
  rw [primitiveSubmodule]; exact Coalgebra.mem_skewPrimitive

end PrimitiveSubmodule

section PrimitiveLie

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R A : Type*) [CommRing R] [Ring A] [Bialgebra R A]

/-- The Lie subalgebra of primitive elements in an associative `R`-bialgebra `A` under the ring
commutator `⁅x, y⁆ = x * y - y * x`. -/
def primitiveLieSubalgebra : LieSubalgebra R A :=
  { primitiveSubmodule R A with
    lie_mem' := fun hx hy ↦
      Bialgebra.IsPrimitiveElem.commutator
        ((mem_primitiveSubmodule_iff R A).1 hx) ((mem_primitiveSubmodule_iff R A).1 hy) }

/-- Definitional underlying submodule of `Algebra.ComoduleDualInterop.primitiveLieSubalgebra`. -/
theorem primitiveLieSubalgebra_def :
    (primitiveLieSubalgebra R A : Submodule R A) = primitiveSubmodule R A := by
  rw [primitiveLieSubalgebra]

/-- Membership in `primitiveLieSubalgebra R A` is equivalent to `Bialgebra.IsPrimitiveElem R x`. -/
@[simp]
theorem mem_primitiveLieSubalgebra_iff {x : A} :
    x ∈ primitiveLieSubalgebra R A ↔ Bialgebra.IsPrimitiveElem R x := by
  rw [primitiveLieSubalgebra]; exact mem_primitiveSubmodule_iff R A

end PrimitiveLie

section BraidedCommutatorAPI

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- The $q$-braided commutator `[x, y]_q = x * y - q • (y * x)` in an `R`-module ring `A`. -/
def braidedCommutator (q : R) (x y : A) : A := x * y - q • (y * x)

/-- Definitional unfolding of `Algebra.ComoduleDualInterop.braidedCommutator`. -/
theorem braidedCommutator_def (q : R) (x y : A) :
    braidedCommutator q x y = x * y - q • (y * x) := by rw [braidedCommutator]

/-- At `q = 1`, `braidedCommutator 1 x y` is the ring commutator `x * y - y * x`. -/
@[simp]
theorem braidedCommutator_one (x y : A) :
    braidedCommutator (1 : R) x y = x * y - y * x := by simp [braidedCommutator]

/-- At `q = 0`, `braidedCommutator 0 x y` reduces to the product `x * y`. -/
@[simp]
theorem braidedCommutator_zero_scalar (x y : A) :
    braidedCommutator (0 : R) x y = x * y := by simp [braidedCommutator]

/-- Left zero law for `braidedCommutator`. -/
@[simp]
theorem braidedCommutator_zero_left (q : R) (y : A) :
    braidedCommutator q (0 : A) y = 0 := by simp [braidedCommutator]

/-- Right zero law for `braidedCommutator`. -/
@[simp]
theorem braidedCommutator_zero_right (q : R) (x : A) :
    braidedCommutator q x (0 : A) = 0 := by simp [braidedCommutator]

/-- Left additivity for `braidedCommutator`. -/
@[simp]
theorem braidedCommutator_add_left (q : R) (x₁ x₂ y : A) :
    braidedCommutator q (x₁ + x₂) y = braidedCommutator q x₁ y + braidedCommutator q x₂ y := by
  simp only [braidedCommutator, add_mul, mul_add, smul_add]; abel

/-- Right additivity for `braidedCommutator`. -/
@[simp]
theorem braidedCommutator_add_right (q : R) (x y₁ y₂ : A) :
    braidedCommutator q x (y₁ + y₂) = braidedCommutator q x y₁ + braidedCommutator q x y₂ := by
  simp only [braidedCommutator, mul_add, add_mul, smul_add]; abel

variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- Left `R`-linearity for `braidedCommutator`. -/
@[simp]
theorem braidedCommutator_smul_left (q r : R) (x y : A) :
    braidedCommutator q (r • x) y = r • braidedCommutator q x y := by
  simp only [braidedCommutator, smul_mul_assoc, mul_smul_comm, smul_comm q r, smul_sub]

/-- Right `R`-linearity for `braidedCommutator`. -/
@[simp]
theorem braidedCommutator_smul_right (q r : R) (x y : A) :
    braidedCommutator q x (r • y) = r • braidedCommutator q x y := by
  simp only [braidedCommutator, mul_smul_comm, smul_mul_assoc, smul_comm q r, smul_sub]

end BraidedCommutatorAPI

section SkewPrimitiveCommutators

variable {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A]

/-- If `g, h` commute (`g * h = h * g`), `x` is `(g, 1)`-skew-primitive, `y` is
`(h, 1)`-skew-primitive, `g * y = q • (y * g)`, and `x * h = q • (h * x)`, then
`braidedCommutator q x y` is `(g * h, 1)`-skew-primitive. -/
theorem braidedCommutator_isSkewPrimitiveElem {q : R} {g h x y : A}
    (hgh : g * h = h * g)
    (hx : Coalgebra.IsSkewPrimitiveElem R g 1 x) (hy : Coalgebra.IsSkewPrimitiveElem R h 1 y)
    (hgy : g * y = q • (y * g)) (hxh : x * h = q • (h * x)) :
    Coalgebra.IsSkewPrimitiveElem R (g * h) 1 (braidedCommutator q x y) := by
  refine ⟨by simp [braidedCommutator, hx.counit_eq_zero, hy.counit_eq_zero], ?_⟩
  simp only [braidedCommutator, map_sub, map_smul, Bialgebra.comul_mul,
    hx.comul_eq_tmul_add_tmul, hy.comul_eq_tmul_add_tmul, add_mul, mul_add,
    _root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, smul_add]
  have h1 : q • ((h * g) ⊗ₜ[R] (y * x)) = (g * h) ⊗ₜ[R] (q • (y * x)) := by
    rw [hgh, _root_.TensorProduct.tmul_smul]
  have h2 : (g * y) ⊗ₜ[R] x = q • ((y * g) ⊗ₜ[R] x) := by rw [hgy, _root_.TensorProduct.smul_tmul']
  have h3 : (x * h) ⊗ₜ[R] y = q • ((h * x) ⊗ₜ[R] y) := by rw [hxh, _root_.TensorProduct.smul_tmul']
  have h4 : q • ((y * x) ⊗ₜ[R] (1 : A)) = (q • (y * x)) ⊗ₜ[R] (1 : A) := by
    rw [_root_.TensorProduct.smul_tmul']
  rw [h1, h2, h3, h4, _root_.TensorProduct.tmul_sub, _root_.TensorProduct.sub_tmul]
  abel

/-- If `x` is `(g, 1)`-skew-primitive, `y` is `(1, h)`-skew-primitive, and
`(g * y) ⊗ₜ[R] (x * h) = (y * g) ⊗ₜ[R] (h * x)`, then the commutator `x * y - y * x` is
`(g, h)`-skew-primitive. -/
theorem mixedSkewPrimitive_commutator_isSkewPrimitiveElem {g h x y : A}
    (hx : Coalgebra.IsSkewPrimitiveElem R g 1 x) (hy : Coalgebra.IsSkewPrimitiveElem R 1 h y)
    (htens : (g * y) ⊗ₜ[R] (x * h) = (y * g) ⊗ₜ[R] (h * x)) :
    Coalgebra.IsSkewPrimitiveElem R g h (x * y - y * x) := by
  refine ⟨by simp [hx.counit_eq_zero, hy.counit_eq_zero], ?_⟩
  simp only [map_sub, Bialgebra.comul_mul, hx.comul_eq_tmul_add_tmul, hy.comul_eq_tmul_add_tmul,
    add_mul, mul_add, _root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, htens,
    _root_.TensorProduct.tmul_sub, _root_.TensorProduct.sub_tmul]
  abel

/-- Scalar $q$-commutation corollary of `mixedSkewPrimitive_commutator_isSkewPrimitiveElem`: if
`g * y = c₁ • (y * g)` and `x * h = c₂ • (h * x)` with `c₁ * c₂ = 1`, then `x * y - y * x` is
`(g, h)`-skew-primitive. -/
theorem mixedSkewPrimitive_commutator_isSkewPrimitiveElem_of_qCommute {c₁ c₂ : R} {g h x y : A}
    (hx : Coalgebra.IsSkewPrimitiveElem R g 1 x) (hy : Coalgebra.IsSkewPrimitiveElem R 1 h y)
    (hgy : g * y = c₁ • (y * g)) (hxh : x * h = c₂ • (h * x)) (hc : c₁ * c₂ = 1) :
    Coalgebra.IsSkewPrimitiveElem R g h (x * y - y * x) := by
  refine mixedSkewPrimitive_commutator_isSkewPrimitiveElem hx hy ?_
  rw [hgy, hxh, ← _root_.TensorProduct.smul_tmul', ← _root_.TensorProduct.tmul_smul, smul_smul, hc,
    one_smul]

/-- Specialization of `braidedCommutator_isSkewPrimitiveElem` to two positive $q$-braided
skew-primitive generator pairs `(κ₁, b₁)` and `(κ₂, b₂)`. -/
theorem posBraidedSkewPrimitive_braidedCommutator_isSkewPrimitiveElem {q q' : R}
    {κ₁ b₁ κ₂ b₂ : A} (h₁ : Bialgebra.IsPosBraidedSkewPrimitive q κ₁ b₁)
    (h₂ : Bialgebra.IsPosBraidedSkewPrimitive q κ₂ b₂) (hκ : κ₁ * κ₂ = κ₂ * κ₁)
    (h₁₂ : κ₁ * b₂ = q' • (b₂ * κ₁)) (h₂₁ : b₁ * κ₂ = q' • (κ₂ * b₁)) :
    Coalgebra.IsSkewPrimitiveElem R (κ₁ * κ₂) 1 (braidedCommutator q' b₁ b₂) :=
  braidedCommutator_isSkewPrimitiveElem hκ
    h₁.isSkewPrimitiveElem h₂.isSkewPrimitiveElem h₁₂ h₂₁

/-- Specialization of `mixedSkewPrimitive_commutator_isSkewPrimitiveElem` to a positive $q$-braided
pair `(κ, bPos)` and a negative $q'$-braided pair `(lam, bNeg)`. -/
theorem posNegBraidedSkewPrimitive_commutator_isSkewPrimitiveElem {q q' : R}
    {κ bPos lam bNeg : A} (hpos : Bialgebra.IsPosBraidedSkewPrimitive q κ bPos)
    (hneg : Bialgebra.IsNegBraidedSkewPrimitive q' lam bNeg)
    (htens : (κ * bNeg) ⊗ₜ[R] (bPos * lam) = (bNeg * κ) ⊗ₜ[R] (lam * bPos)) :
    Coalgebra.IsSkewPrimitiveElem R κ lam (bPos * bNeg - bNeg * bPos) :=
  mixedSkewPrimitive_commutator_isSkewPrimitiveElem
    hpos.isSkewPrimitiveElem hneg.isSkewPrimitiveElem htens

/-- Scalar $q$-commutation specialization for positive and negative braided pairs. -/
theorem posNegBraidedSkewPrimitive_commutator_isSkewPrimitiveElem_of_qCommute {q q' c₁ c₂ : R}
    {κ bPos lam bNeg : A} (hpos : Bialgebra.IsPosBraidedSkewPrimitive q κ bPos)
    (hneg : Bialgebra.IsNegBraidedSkewPrimitive q' lam bNeg)
    (h₁ : κ * bNeg = c₁ • (bNeg * κ)) (h₂ : bPos * lam = c₂ • (lam * bPos)) (hc : c₁ * c₂ = 1) :
    Coalgebra.IsSkewPrimitiveElem R κ lam (bPos * bNeg - bNeg * bPos) :=
  mixedSkewPrimitive_commutator_isSkewPrimitiveElem_of_qCommute
    hpos.isSkewPrimitiveElem hneg.isSkewPrimitiveElem h₁ h₂ hc

end SkewPrimitiveCommutators

end PrimitiveLieAndBraidedCommutators

/-! ### 4. Unital/Counital Compatibility of Infinitesimal Coderivation Bialgebras -/

section InfinitesimalCoderivationBridge

section TensorBimoduleDerivation

variable {K A : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A `K`-linear map `Δ : A →ₗ[K] A ⊗[K] A` is a tensor bimodule derivation if
`Δ (a * b) = (L_a ⊗ id)(Δ b) + (id ⊗ R_b)(Δ a)` for all `a, b : A`. -/
def IsTensorBimoduleDerivation (Δ : A →ₗ[K] A ⊗[K] A) : Prop :=
  ∀ a b : A, Δ (a * b) =
    (LinearMap.mulLeft K a).rTensor A (Δ b) + (LinearMap.mulRight K b).lTensor A (Δ a)

/-- Definitional unfolding of `Algebra.ComoduleDualInterop.IsTensorBimoduleDerivation`. -/
theorem isTensorBimoduleDerivation_def (Δ : A →ₗ[K] A ⊗[K] A) :
    IsTensorBimoduleDerivation Δ =
      (∀ a b : A, Δ (a * b) =
        (LinearMap.mulLeft K a).rTensor A (Δ b) + (LinearMap.mulRight K b).lTensor A (Δ a)) := by
  rw [IsTensorBimoduleDerivation]

/-- Equational characterization of `Algebra.ComoduleDualInterop.IsTensorBimoduleDerivation`. -/
@[simp, grind =]
theorem isTensorBimoduleDerivation_iff (Δ : A →ₗ[K] A ⊗[K] A) :
    IsTensorBimoduleDerivation Δ ↔
      ∀ a b : A, Δ (a * b) =
        (LinearMap.mulLeft K a).rTensor A (Δ b) + (LinearMap.mulRight K b).lTensor A (Δ a) := by
  rw [IsTensorBimoduleDerivation]

/-- The zero map is a tensor bimodule derivation. -/
theorem isTensorBimoduleDerivation_zero :
    IsTensorBimoduleDerivation (0 : A →ₗ[K] A ⊗[K] A) := fun _ _ ↦ by simp

/-- Tensor bimodule derivations are closed under addition. -/
theorem isTensorBimoduleDerivation_add {Δ₁ Δ₂ : A →ₗ[K] A ⊗[K] A}
    (h₁ : IsTensorBimoduleDerivation Δ₁) (h₂ : IsTensorBimoduleDerivation Δ₂) :
    IsTensorBimoduleDerivation (Δ₁ + Δ₂) := fun a b ↦ by
  simp only [LinearMap.add_apply, h₁ a b, h₂ a b, map_add]; abel

/-- Tensor bimodule derivations are closed under scalar multiplication. -/
theorem isTensorBimoduleDerivation_smul {Δ : A →ₗ[K] A ⊗[K] A}
    (h : IsTensorBimoduleDerivation Δ) (r : K) :
    IsTensorBimoduleDerivation (r • Δ) := fun a b ↦ by
  simp only [LinearMap.smul_apply, h a b, map_smul, smul_add]

/-- Tensor bimodule derivations are closed under negation. -/
theorem isTensorBimoduleDerivation_neg {Δ : A →ₗ[K] A ⊗[K] A}
    (h : IsTensorBimoduleDerivation Δ) :
    IsTensorBimoduleDerivation (-Δ) := fun a b ↦ by
  simp only [LinearMap.neg_apply, h a b, map_neg]; abel

/-- Tensor bimodule derivations are closed under subtraction. -/
theorem isTensorBimoduleDerivation_sub {Δ₁ Δ₂ : A →ₗ[K] A ⊗[K] A}
    (h₁ : IsTensorBimoduleDerivation Δ₁) (h₂ : IsTensorBimoduleDerivation Δ₂) :
    IsTensorBimoduleDerivation (Δ₁ - Δ₂) :=
  sub_eq_add_neg Δ₁ Δ₂ ▸ isTensorBimoduleDerivation_add h₁ (isTensorBimoduleDerivation_neg h₂)

/-- **Infinitesimal Comultiplication–Coderivation Bridge**: a `K`-linear map
`Δ : A →ₗ[K] A ⊗[K] A` defines a Joni–Rota infinitesimal bialgebra if and only if `Δ` is
coassociative and a tensor bimodule derivation. -/
theorem infinitesimalComul_coderivation_bridge (Δ : A →ₗ[K] A ⊗[K] A) :
    InfinitesimalBialgebra.IsJoniRotaInfinitesimalBialgebra Δ ↔
      InfinitesimalBialgebra.IsCoassociativeComul Δ ∧ IsTensorBimoduleDerivation Δ := by
  rw [InfinitesimalBialgebra.isJoniRotaInfinitesimalBialgebra_iff, isTensorBimoduleDerivation_iff]

end TensorBimoduleDerivation

section UnitalAndCounitalObstruction

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Every tensor bimodule derivation on a unital associative `K`-algebra vanishes on `1`. -/
theorem isTensorBimoduleDerivation_map_one_eq_zero {Δ : A →ₗ[K] A ⊗[K] A}
    (h : IsTensorBimoduleDerivation Δ) : Δ 1 = 0 := by
  have h1 := h 1 1
  have hL : LinearMap.mulLeft K (1 : A) = LinearMap.id := LinearMap.ext one_mul
  have hR : LinearMap.mulRight K (1 : A) = LinearMap.id := LinearMap.ext mul_one
  simp only [mul_one, hL, hR, LinearMap.rTensor_id, LinearMap.lTensor_id, LinearMap.id_apply] at h1
  exact add_left_cancel (h1.symm.trans (add_zero (Δ 1)).symm)

/-- **Counital obstruction for Joni–Rota infinitesimal bialgebras**: over any nontrivial unital
associative `K`-algebra `A`, if `Δ` satisfies
`InfinitesimalBialgebra.IsJoniRotaInfinitesimalBialgebra Δ`, then no `K`-linear functional
`ε : A →ₗ[K] K` can satisfy the counit law
`ε.lTensor A ∘ₗ Δ = (_root_.TensorProduct.rid K A).symm.toLinearMap`. -/
theorem not_exists_counit_of_isJoniRotaInfinitesimalBialgebra [Nontrivial A]
    {Δ : A →ₗ[K] A ⊗[K] A} (h : InfinitesimalBialgebra.IsJoniRotaInfinitesimalBialgebra Δ) :
    ¬ ∃ ε : A →ₗ[K] K, ε.lTensor A ∘ₗ Δ = (_root_.TensorProduct.rid K A).symm.toLinearMap := by
  rintro ⟨ε, hε⟩
  have h1 := congrArg (_root_.TensorProduct.rid K A) (LinearMap.congr_fun hε (1 : A))
  simp only [LinearMap.comp_apply, h.map_one_eq_zero, map_zero, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at h1
  exact zero_ne_one h1

/-- Counital unital infinitesimal bialgebra -> `Coalgebra K A` construction. -/
@[implicit_reducible]
def coalgOfUnitalInfinitesimal (Δplus : A →ₗ[K] A ⊗[K] A) (ε : A →ₗ[K] K)
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus)
    (hL : ε.rTensor A ∘ₗ Δplus = _root_.TensorProduct.mk K K A 1)
    (hR : ε.lTensor A ∘ₗ Δplus = (_root_.TensorProduct.mk K A K).flip 1) : Coalgebra K A where
  comul := Δplus
  counit := ε
  coassoc := hΔ.isCoassociativeComul
  rTensor_counit_comp_comul := hL
  lTensor_counit_comp_comul := hR

/-- The comultiplication of `coalgOfUnitalInfinitesimal` is `Δplus`. -/
@[simp]
theorem coalgOfUnitalInfinitesimal_comul (Δplus : A →ₗ[K] A ⊗[K] A) (ε : A →ₗ[K] K)
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus)
    (hL : ε.rTensor A ∘ₗ Δplus = _root_.TensorProduct.mk K K A 1)
    (hR : ε.lTensor A ∘ₗ Δplus = (_root_.TensorProduct.mk K A K).flip 1) :
    @Coalgebra.comul K A _ _ _ (coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR).toCoalgebraStruct =
      Δplus := by rw [coalgOfUnitalInfinitesimal]; rfl

/-- The counit of `coalgOfUnitalInfinitesimal` is `ε`. -/
@[simp]
theorem coalgOfUnitalInfinitesimal_counit (Δplus : A →ₗ[K] A ⊗[K] A) (ε : A →ₗ[K] K)
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus)
    (hL : ε.rTensor A ∘ₗ Δplus = _root_.TensorProduct.mk K K A 1)
    (hR : ε.lTensor A ∘ₗ Δplus = (_root_.TensorProduct.mk K A K).flip 1) :
    @Coalgebra.counit K A _ _ _ (coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR).toCoalgebraStruct =
      ε := by rw [coalgOfUnitalInfinitesimal]; rfl

/-- Regular right comodule `TauCeti.Comodule K A A` induced by `coalgOfUnitalInfinitesimal`. -/
@[implicit_reducible]
def coalgOfUnitalInfinitesimalComodule (Δplus : A →ₗ[K] A ⊗[K] A) (ε : A →ₗ[K] K)
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus)
    (hL : ε.rTensor A ∘ₗ Δplus = _root_.TensorProduct.mk K K A 1)
    (hR : ε.lTensor A ∘ₗ Δplus = (_root_.TensorProduct.mk K A K).flip 1) :
    let _inst : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
    TauCeti.Comodule K A A :=
  let _ : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
  TauCeti.Comodule.instSelf K A

/-- When `ε 1 = 1`, `1 : A` is group-like in `coalgOfUnitalInfinitesimal`. -/
theorem isGroupLikeElem_one_coalgOfUnitalInfinitesimal_of_map_one
    (Δplus : A →ₗ[K] A ⊗[K] A) (ε : A →ₗ[K] K)
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus)
    (hL : ε.rTensor A ∘ₗ Δplus = _root_.TensorProduct.mk K K A 1)
    (hR : ε.lTensor A ∘ₗ Δplus = (_root_.TensorProduct.mk K A K).flip 1) (hε1 : ε 1 = 1) :
    let _inst : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
    IsGroupLikeElem K (1 : A) := by
  let _ : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR; exact ⟨hε1, hΔ.map_one⟩

/-- Over `[FaithfulSMul K A]` (in particular whenever `K` is a field and `A` is nontrivial),
`1 : A` is group-like in `coalgOfUnitalInfinitesimal`. -/
theorem isGroupLikeElem_one_coalgOfUnitalInfinitesimal [FaithfulSMul K A]
    (Δplus : A →ₗ[K] A ⊗[K] A) (ε : A →ₗ[K] K)
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus)
    (hL : ε.rTensor A ∘ₗ Δplus = _root_.TensorProduct.mk K K A 1)
    (hR : ε.lTensor A ∘ₗ Δplus = (_root_.TensorProduct.mk K A K).flip 1) :
    let _inst : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
    IsGroupLikeElem K (1 : A) := by
  let _ : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
  refine ⟨?_, hΔ.map_one⟩
  have h1 := congrArg (_root_.TensorProduct.rid K A) (LinearMap.congr_fun hR (1 : A))
  simp only [LinearMap.comp_apply, hΔ.map_one, LinearMap.lTensor_tmul,
    _root_.TensorProduct.rid_tmul, LinearMap.flip_apply, _root_.TensorProduct.mk_apply, one_smul]
    at h1
  refine FaithfulSMul.eq_of_smul_eq_smul fun a : A ↦ ?_
  calc ε 1 • a = (ε 1 • (1 : A)) * a := by rw [smul_mul_assoc, one_mul]
    _ = (1 : A) * a := by rw [h1]
    _ = (1 : K) • a := by rw [one_mul, one_smul]

/-- Every coalgebra coderivation `d : A →ₗ[K] A` of `coalgOfUnitalInfinitesimal` (when `ε 1 = 1`)
maps `1` to a primitive element (`Coalgebra.IsSkewPrimitiveElem K (1 : A) 1 (d 1)`). -/
theorem coderivation_map_one_isPrimitive_coalgOfUnitalInfinitesimal_of_map_one
    (Δplus : A →ₗ[K] A ⊗[K] A) (ε : A →ₗ[K] K)
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus)
    (hL : ε.rTensor A ∘ₗ Δplus = _root_.TensorProduct.mk K K A 1)
    (hR : ε.lTensor A ∘ₗ Δplus = (_root_.TensorProduct.mk K A K).flip 1)
    (hε1 : ε 1 = 1) (d : A →ₗ[K] A)
    (hd : let _inst : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
      Coalgebra.IsCoderivation K A d) :
    let _inst : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
    @Coalgebra.IsSkewPrimitiveElem K A _ _ _
      (coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR) (1 : A) 1 (d 1) :=
  let C := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
  @Coalgebra.IsCoderivationAlong.isSkewPrimitiveElem_of_isGroupLikeElem K A A _ _ _ C _ _ C _
    (@CoalgHom.id K A _ _ _ C.toCoalgebraStruct) (@CoalgHom.id K A _ _ _ C.toCoalgebraStruct) d
    ((@Coalgebra.isCoderivation_def K A _ _ _ C d).mp hd)
    (1 : A) (isGroupLikeElem_one_coalgOfUnitalInfinitesimal_of_map_one Δplus ε hΔ hL hR hε1)

/-- Over `[FaithfulSMul K A]`, every coalgebra coderivation `d : A →ₗ[K] A` of
`coalgOfUnitalInfinitesimal` maps `1` to a primitive element
(`Coalgebra.IsSkewPrimitiveElem K (1 : A) 1 (d 1)`). -/
theorem coderivation_map_one_isPrimitive_coalgOfUnitalInfinitesimal [FaithfulSMul K A]
    (Δplus : A →ₗ[K] A ⊗[K] A) (ε : A →ₗ[K] K)
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus)
    (hL : ε.rTensor A ∘ₗ Δplus = _root_.TensorProduct.mk K K A 1)
    (hR : ε.lTensor A ∘ₗ Δplus = (_root_.TensorProduct.mk K A K).flip 1) (d : A →ₗ[K] A)
    (hd : let _inst : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
      Coalgebra.IsCoderivation K A d) :
    let _inst : Coalgebra K A := coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR
    @Coalgebra.IsSkewPrimitiveElem K A _ _ _
      (coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR) (1 : A) 1 (d 1) :=
  coderivation_map_one_isPrimitive_coalgOfUnitalInfinitesimal_of_map_one Δplus ε hΔ hL hR
    (@IsGroupLikeElem.counit_eq_one K A _ _ _ (coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR)
      (1 : A) (isGroupLikeElem_one_coalgOfUnitalInfinitesimal Δplus ε hΔ hL hR)) d hd

/-- Reduced coproduct `Δ̄(a) = Δplus(a) - a ⊗ₜ[K] 1 - 1 ⊗ₜ[K] a` associated to a unital
infinitesimal coproduct `Δplus : A →ₗ[K] A ⊗[K] A`. -/
def reducedInfinitesimalComul (Δplus : A →ₗ[K] A ⊗[K] A) : A →ₗ[K] A ⊗[K] A :=
  Δplus - (_root_.TensorProduct.mk K A A).flip 1 - _root_.TensorProduct.mk K A A 1

/-- Definitional unfolding of `Algebra.ComoduleDualInterop.reducedInfinitesimalComul`. -/
theorem reducedInfinitesimalComul_def (Δplus : A →ₗ[K] A ⊗[K] A) :
    reducedInfinitesimalComul Δplus =
      Δplus - (_root_.TensorProduct.mk K A A).flip 1 - _root_.TensorProduct.mk K A A 1 := by
  rw [reducedInfinitesimalComul]

/-- Pointwise formula `reducedInfinitesimalComul Δplus a = Δplus a - a ⊗ₜ[K] 1 - 1 ⊗ₜ[K] a`. -/
@[simp]
theorem reducedInfinitesimalComul_apply (Δplus : A →ₗ[K] A ⊗[K] A) (a : A) :
    reducedInfinitesimalComul Δplus a = Δplus a - a ⊗ₜ[K] 1 - 1 ⊗ₜ[K] a := by
  rw [reducedInfinitesimalComul]; rfl

/-- Algebraic Loday–Ronco identity for `reducedInfinitesimalComul Δplus` on products `a * b`. -/
theorem reducedInfinitesimalComul_mul {Δplus : A →ₗ[K] A ⊗[K] A}
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus) (a b : A) :
    reducedInfinitesimalComul Δplus (a * b) =
      (LinearMap.mulLeft K a).rTensor A (reducedInfinitesimalComul Δplus b) +
        (LinearMap.mulRight K b).lTensor A (reducedInfinitesimalComul Δplus a) + a ⊗ₜ[K] b := by
  simp only [reducedInfinitesimalComul_apply, hΔ.comul_mul a b, map_sub, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_one, one_mul]
  abel

/-- On the augmentation ideal `RingHom.ker ε` of an algebra augmentation `ε : A →ₐ[K] K`,
both `a * b` and `b * a` belong to `RingHom.ker ε` and `reducedInfinitesimalComul Δplus` satisfies
the Loday–Ronco nonunital infinitesimal bialgebra identity. -/
theorem reducedInfinitesimalComul_mul_of_mem_ker {Δplus : A →ₗ[K] A ⊗[K] A}
    (hΔ : InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra Δplus) (ε : A →ₐ[K] K)
    {a b : A} (ha : a ∈ RingHom.ker ε) (hb : b ∈ RingHom.ker ε) :
    a * b ∈ RingHom.ker ε ∧ b * a ∈ RingHom.ker ε ∧
      reducedInfinitesimalComul Δplus (a * b) =
        (LinearMap.mulLeft K a).rTensor A (reducedInfinitesimalComul Δplus b) +
          (LinearMap.mulRight K b).lTensor A (reducedInfinitesimalComul Δplus a) + a ⊗ₜ[K] b :=
  ⟨Ideal.mul_mem_left (RingHom.ker ε) a hb, Ideal.mul_mem_left (RingHom.ker ε) b ha,
    reducedInfinitesimalComul_mul hΔ a b⟩

end UnitalAndCounitalObstruction

section PolynomialDeconcatenationWitness

variable (K : Type*) [CommRing K]

private lemma basisMonomials_eq_X_pow (n : ℕ) :
    Polynomial.basisMonomials K n = (Polynomial.X ^ n : Polynomial K) := by
  rw [Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial]

/-- Deconcatenation coproduct on `Polynomial K`, sending `X ^ n` to
`∑ i ∈ Finset.range (n + 1), X ^ i ⊗ₜ[K] X ^ (n - i)`. -/
noncomputable def polyDeconcatComul : Polynomial K →ₗ[K] Polynomial K ⊗[K] Polynomial K :=
  (Polynomial.basisMonomials K).constr K fun n ↦
    ∑ i ∈ Finset.range (n + 1),
      (Polynomial.X ^ i : Polynomial K) ⊗ₜ[K] (Polynomial.X ^ (n - i) : Polynomial K)

/-- Evaluation of `polyDeconcatComul K` on monomials `X ^ n`. -/
@[simp]
theorem polyDeconcatComul_X_pow (n : ℕ) :
    polyDeconcatComul K (Polynomial.X ^ n) =
      ∑ i ∈ Finset.range (n + 1),
        (Polynomial.X ^ i : Polynomial K) ⊗ₜ[K] (Polynomial.X ^ (n - i) : Polynomial K) := by
  rw [polyDeconcatComul, ← basisMonomials_eq_X_pow K n]
  exact (Polynomial.basisMonomials K).constr_basis K _ n

/-- Evaluation of `polyDeconcatComul K` at `1`. -/
@[simp]
theorem polyDeconcatComul_one :
    polyDeconcatComul K (1 : Polynomial K) = (1 : Polynomial K) ⊗ₜ[K] 1 := by
  simpa using polyDeconcatComul_X_pow K 0

/-- Evaluation of `polyDeconcatComul K` at `Polynomial.X`. -/
@[simp]
theorem polyDeconcatComul_X :
    polyDeconcatComul K Polynomial.X =
      (1 : Polynomial K) ⊗ₜ[K] Polynomial.X + Polynomial.X ⊗ₜ[K] 1 := by
  simpa [Finset.sum_range_succ] using polyDeconcatComul_X_pow K 1

/-- Coassociativity of the polynomial deconcatenation coproduct `polyDeconcatComul K`. -/
theorem polyDeconcatComul_isCoassociativeComul :
    InfinitesimalBialgebra.IsCoassociativeComul (polyDeconcatComul K) := by
  rw [InfinitesimalBialgebra.isCoassociativeComul_iff]
  refine (Polynomial.basisMonomials K).ext fun n ↦ ?_
  rw [basisMonomials_eq_X_pow]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, polyDeconcatComul_X_pow, map_sum,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, _root_.TensorProduct.sum_tmul,
    _root_.TensorProduct.tmul_sum]
  rw [Finset.sum_sigma' (Finset.range (n + 1)) (fun x ↦ Finset.range (x + 1)),
    Finset.sum_sigma' (Finset.range (n + 1)) (fun x ↦ Finset.range (n - x + 1))]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩)
    (fun ⟨i, j⟩ hij ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hij ⊢; omega)
    (fun ⟨i, j⟩ hij ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hij ⊢; omega)
    (fun ⟨i, j⟩ hij ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hij
      exact Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hij.2)) (by simp))
    (fun ⟨i, j⟩ hij ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hij
      exact congrArg (Sigma.mk i) (Nat.add_sub_cancel_left i j))
    (fun p hp ↦ ?_)
  simp only [Finset.mem_sigma, Finset.mem_range] at hp
  rw [_root_.TensorProduct.assoc_tmul, show n - p.2 - (p.1 - p.2) = n - p.1 by omega]

private lemma polyDeconcatComul_mul_X_pow (m n : ℕ) :
    polyDeconcatComul K ((Polynomial.X ^ m : Polynomial K) * Polynomial.X ^ n) =
      (LinearMap.mulLeft K (Polynomial.X ^ m : Polynomial K)).rTensor (Polynomial K)
          (polyDeconcatComul K (Polynomial.X ^ n)) +
        (LinearMap.mulRight K (Polynomial.X ^ n : Polynomial K)).lTensor (Polynomial K)
          (polyDeconcatComul K (Polynomial.X ^ m)) -
        (Polynomial.X ^ m : Polynomial K) ⊗ₜ[K] (Polynomial.X ^ n : Polynomial K) := by
  rw [← pow_add, polyDeconcatComul_X_pow, polyDeconcatComul_X_pow, polyDeconcatComul_X_pow,
    map_sum, map_sum, show m + n + 1 = m + (n + 1) by omega, Finset.sum_range_add]
  have hterm1 :
      (∑ x ∈ Finset.range (n + 1),
          (LinearMap.mulLeft K (Polynomial.X ^ m : Polynomial K)).rTensor (Polynomial K)
            ((Polynomial.X ^ x : Polynomial K) ⊗ₜ[K] (Polynomial.X ^ (n - x) : Polynomial K))) =
        ∑ x ∈ Finset.range (n + 1),
          (Polynomial.X ^ (m + x) : Polynomial K) ⊗ₜ[K]
            (Polynomial.X ^ (m + n - (m + x)) : Polynomial K) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← pow_add,
      show n - x = m + n - (m + x) by omega]
  have hterm2 :
      (∑ x ∈ Finset.range (m + 1),
          (LinearMap.mulRight K (Polynomial.X ^ n : Polynomial K)).lTensor (Polynomial K)
            ((Polynomial.X ^ x : Polynomial K) ⊗ₜ[K] (Polynomial.X ^ (m - x) : Polynomial K))) =
        (∑ x ∈ Finset.range m,
          (Polynomial.X ^ x : Polynomial K) ⊗ₜ[K] (Polynomial.X ^ (m + n - x) : Polynomial K)) +
        (Polynomial.X ^ m : Polynomial K) ⊗ₜ[K] (Polynomial.X ^ n : Polynomial K) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, ← pow_add,
        show m - x + n = m + n - x by omega]
    · simp only [Nat.sub_self, pow_zero, LinearMap.lTensor_tmul, LinearMap.mulRight_apply, one_mul]
  rw [hterm1, hterm2]; abel

/-- `polyDeconcatComul K` defines a Loday–Ronco unital infinitesimal bialgebra on
`Polynomial K`. -/
theorem polyDeconcatComul_isUnitalInfinitesimalBialgebra :
    InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra (polyDeconcatComul K) := by
  refine ⟨polyDeconcatComul_isCoassociativeComul K, polyDeconcatComul_one K, fun f g ↦ ?_⟩
  have hmon : ∀ (k : ℕ) (r : K),
      Polynomial.monomial k r = r • (Polynomial.X ^ k : Polynomial K) := fun k r ↦ by
    rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.smul_monomial, smul_eq_mul, mul_one]
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    have hL : LinearMap.mulLeft K (f₁ + f₂) = LinearMap.mulLeft K f₁ + LinearMap.mulLeft K f₂ :=
      LinearMap.ext fun z ↦ add_mul f₁ f₂ z
    rw [add_mul, map_add, map_add, map_add, hL, LinearMap.rTensor_add, LinearMap.add_apply,
      _root_.TensorProduct.add_tmul, hf₁, hf₂]; abel
  | monomial m r =>
    rw [hmon m r]
    have hmul : ∀ g₀ : Polynomial K,
        polyDeconcatComul K ((Polynomial.X ^ m : Polynomial K) * g₀) =
          (LinearMap.mulLeft K (Polynomial.X ^ m : Polynomial K)).rTensor (Polynomial K)
              (polyDeconcatComul K g₀) +
            (LinearMap.mulRight K g₀).lTensor (Polynomial K)
              (polyDeconcatComul K (Polynomial.X ^ m)) -
            (Polynomial.X ^ m : Polynomial K) ⊗ₜ[K] g₀ := by
      intro g₀
      induction g₀ using Polynomial.induction_on' with
      | add g₁ g₂ hg₁ hg₂ =>
        have hR : LinearMap.mulRight K (g₁ + g₂) =
            LinearMap.mulRight K g₁ + LinearMap.mulRight K g₂ :=
          LinearMap.ext fun z ↦ mul_add z g₁ g₂
        rw [mul_add, map_add, map_add, map_add, hR, LinearMap.lTensor_add, LinearMap.add_apply,
          _root_.TensorProduct.tmul_add, hg₁, hg₂]; abel
      | monomial n s =>
        have hRs : LinearMap.mulRight K (s • (Polynomial.X ^ n : Polynomial K)) =
            s • LinearMap.mulRight K (Polynomial.X ^ n : Polynomial K) :=
          LinearMap.ext fun z ↦ mul_smul_comm s z _
        rw [hmon n s, Algebra.mul_smul_comm, map_smul, map_smul, map_smul, hRs,
          LinearMap.lTensor_smul, LinearMap.smul_apply, _root_.TensorProduct.tmul_smul,
          polyDeconcatComul_mul_X_pow K m n, smul_sub, smul_add]
    have hLs : LinearMap.mulLeft K (r • (Polynomial.X ^ m : Polynomial K)) =
        r • LinearMap.mulLeft K (Polynomial.X ^ m : Polynomial K) :=
      LinearMap.ext fun z ↦ smul_mul_assoc r _ z
    rw [Algebra.smul_mul_assoc, map_smul, map_smul, hLs, LinearMap.rTensor_smul,
      LinearMap.smul_apply, map_smul, hmul g, smul_sub, smul_add]; congr 1

/-- Left counit identity for `polyDeconcatComul K` with `Polynomial.aeval (0 : K)`. -/
theorem polyDeconcatComul_rTensor_counit :
    (Polynomial.aeval (0 : K)).toLinearMap.rTensor (Polynomial K) ∘ₗ polyDeconcatComul K =
      _root_.TensorProduct.mk K K (Polynomial K) 1 := by
  refine (Polynomial.basisMonomials K).ext fun n ↦ ?_
  rw [basisMonomials_eq_X_pow]
  simp only [LinearMap.comp_apply, polyDeconcatComul_X_pow, map_sum, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X, _root_.TensorProduct.mk_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0; simp [zero_pow hi0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-- Right counit identity for `polyDeconcatComul K` with `Polynomial.aeval (0 : K)`. -/
theorem polyDeconcatComul_lTensor_counit :
    (Polynomial.aeval (0 : K)).toLinearMap.lTensor (Polynomial K) ∘ₗ polyDeconcatComul K =
      (_root_.TensorProduct.mk K (Polynomial K) K).flip 1 := by
  refine (Polynomial.basisMonomials K).ext fun n ↦ ?_
  rw [basisMonomials_eq_X_pow]
  simp only [LinearMap.comp_apply, polyDeconcatComul_X_pow, map_sum, LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X, LinearMap.flip_apply,
    _root_.TensorProduct.mk_apply]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi _; rw [Finset.mem_range] at hi; simp [zero_pow (by omega : n - i ≠ 0)]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Counital coalgebra `Coalgebra K (Polynomial K)` induced by `polyDeconcatComul K` and
`Polynomial.aeval (0 : K)`. -/
@[implicit_reducible]
noncomputable def polyDeconcatCoalg : Coalgebra K (Polynomial K) :=
  coalgOfUnitalInfinitesimal (polyDeconcatComul K) (Polynomial.aeval (0 : K)).toLinearMap
    (polyDeconcatComul_isUnitalInfinitesimalBialgebra K)
    (polyDeconcatComul_rTensor_counit K) (polyDeconcatComul_lTensor_counit K)

/-- `1` is group-like in `polyDeconcatCoalg K`. -/
theorem polyDeconcat_isGroupLikeElem_one :
    let _inst : Coalgebra K (Polynomial K) := polyDeconcatCoalg K
    IsGroupLikeElem K (1 : Polynomial K) :=
  isGroupLikeElem_one_coalgOfUnitalInfinitesimal_of_map_one (polyDeconcatComul K)
    (Polynomial.aeval (0 : K)).toLinearMap (polyDeconcatComul_isUnitalInfinitesimalBialgebra K)
    (polyDeconcatComul_rTensor_counit K) (polyDeconcatComul_lTensor_counit K) (by simp)

/-- `Polynomial.X` is `(1, 1)`-skew-primitive in `polyDeconcatCoalg K`. -/
theorem polyDeconcat_X_isPrimitive :
    let _inst : Coalgebra K (Polynomial K) := polyDeconcatCoalg K
    Coalgebra.IsSkewPrimitiveElem K (1 : Polynomial K) 1 Polynomial.X :=
  @Coalgebra.IsSkewPrimitiveElem.mk K (Polynomial K) _ _ _ (polyDeconcatCoalg K) 1 1 Polynomial.X
    (by rw [polyDeconcatCoalg, coalgOfUnitalInfinitesimal_counit, AlgHom.toLinearMap_apply,
      Polynomial.aeval_X])
    (by rw [polyDeconcatCoalg, coalgOfUnitalInfinitesimal_comul, polyDeconcatComul_X])

/-- Nontrivial two-step right `polyDeconcatCoalg K`-comodule extension on `K × K` attached to
`Polynomial.X`. -/
@[implicit_reducible]
noncomputable def polyDeconcatTwoStepComoduleExtension :
    let _inst : Coalgebra K (Polynomial K) := polyDeconcatCoalg K
    TauCeti.Comodule K (Polynomial K) (K × K) :=
  let _ : Coalgebra K (Polynomial K) := polyDeconcatCoalg K
  skewPrimitive_gives_twoStepComoduleExtension (polyDeconcat_isGroupLikeElem_one K)
    (polyDeconcat_isGroupLikeElem_one K) (polyDeconcat_X_isPrimitive K)

/-- Over any nontrivial commutative ring `K`, the two-step comodule extension
`polyDeconcatTwoStepComoduleExtension K` does not split. -/
theorem polyDeconcat_twoStepComoduleExtension_not_splits [Nontrivial K] :
    let _inst₁ : Coalgebra K (Polynomial K) := polyDeconcatCoalg K
    let _inst₂ : TauCeti.Comodule K (Polynomial K) K :=
      grouplike_gives_oneDimComodule (polyDeconcat_isGroupLikeElem_one K)
    let _inst₃ : TauCeti.Comodule K (Polynomial K) (K × K) :=
      polyDeconcatTwoStepComoduleExtension K
    ¬ ∃ s : TauCeti.Comodule.Hom K (Polynomial K) K (K × K),
      ∀ r : K, twoStepExtensionSndHom (polyDeconcat_isGroupLikeElem_one K)
        (polyDeconcat_isGroupLikeElem_one K) (polyDeconcat_X_isPrimitive K) (s r) = r := by
  intro _ _ _ ⟨s, hs⟩
  obtain ⟨r, hr⟩ := (@twoStepComoduleExtension_splits_iff K (Polynomial K) _ _ _
    (polyDeconcatCoalg K) (1 : Polynomial K) 1 Polynomial.X (polyDeconcat_isGroupLikeElem_one K)
    (polyDeconcat_isGroupLikeElem_one K) (polyDeconcat_X_isPrimitive K)).mp ⟨s, hs⟩
  simp only [sub_self, smul_zero] at hr
  exact Polynomial.X_ne_zero hr

/-- Euler degree endomorphism `X ^ n ↦ n • X ^ n` on `Polynomial K`. -/
noncomputable def polyDeconcatEulerCoderiv : Polynomial K →ₗ[K] Polynomial K :=
  (Polynomial.basisMonomials K).constr K fun n ↦ n • (Polynomial.X ^ n : Polynomial K)

/-- Evaluation of `polyDeconcatEulerCoderiv K` on `X ^ n`. -/
@[simp]
theorem polyDeconcatEulerCoderiv_X_pow (n : ℕ) :
    polyDeconcatEulerCoderiv K (Polynomial.X ^ n) = n • (Polynomial.X ^ n : Polynomial K) := by
  rw [polyDeconcatEulerCoderiv]
  conv_lhs => rw [← basisMonomials_eq_X_pow K n]
  exact (Polynomial.basisMonomials K).constr_basis K _ n

/-- `polyDeconcatEulerCoderiv K` is a coalgebra coderivation of `polyDeconcatCoalg K` mapping `1`
to `0`. -/
theorem polyDeconcatEulerCoderiv_isCoderivation :
    let _inst : Coalgebra K (Polynomial K) := polyDeconcatCoalg K
    Coalgebra.IsCoderivation K (Polynomial K) (polyDeconcatEulerCoderiv K) ∧
      polyDeconcatEulerCoderiv K 1 = 0 := by
  refine ⟨?_, by rw [← pow_zero (Polynomial.X : Polynomial K), polyDeconcatEulerCoderiv_X_pow,
    zero_smul]⟩
  rw [@Coalgebra.isCoderivation_iff_comul_apply K (Polynomial K) _ _ _ (polyDeconcatCoalg K)]
  intro c
  change polyDeconcatComul K (polyDeconcatEulerCoderiv K c) =
    (polyDeconcatEulerCoderiv K).lTensor (Polynomial K) (polyDeconcatComul K c) +
      (polyDeconcatEulerCoderiv K).rTensor (Polynomial K) (polyDeconcatComul K c)
  induction c using Polynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]; abel
  | monomial n r =>
    have hmon : Polynomial.monomial n r = r • (Polynomial.X ^ n : Polynomial K) := by
      rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.smul_monomial, smul_eq_mul, mul_one]
    simp only [hmon, map_smul, ← smul_add]; congr 1
    rw [polyDeconcatEulerCoderiv_X_pow, map_nsmul, polyDeconcatComul_X_pow, Finset.smul_sum,
      map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, polyDeconcatEulerCoderiv_X_pow,
      _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul, ← add_nsmul]
    congr 1; omega

end PolynomialDeconcatenationWitness

section RationalWitnesses

/-- Concrete positive and negative witnesses on `ℚ` for `IsTensorBimoduleDerivation`:
the principal Joni–Rota coproduct of the square-zero matrix unit `E_{0, 1} ∈ M₂(ℚ)` is a nonzero
tensor bimodule derivation, whereas `polyDeconcatComul ℚ` on `Polynomial ℚ` is not. -/
theorem isTensorBimoduleDerivation_rat_witness :
    (InfinitesimalBialgebra.principalJoniRotaComul ℚ
        (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ≠ 0 ∧
      IsTensorBimoduleDerivation
        (InfinitesimalBialgebra.principalJoniRotaComul ℚ
          (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)))) ∧
      ¬ IsTensorBimoduleDerivation (polyDeconcatComul ℚ) := by
  refine ⟨⟨InfinitesimalBialgebra.principalJoniRotaComul_matrixSingle_ne_zero ℚ,
    ((infinitesimalComul_coderivation_bridge _).mp
      (InfinitesimalBialgebra.isJoniRotaInfinitesimalBialgebra_matrixSingle ℚ)).2⟩, fun h ↦ ?_⟩
  have h1 := isTensorBimoduleDerivation_map_one_eq_zero h
  rw [polyDeconcatComul_one] at h1
  have h0 := congrArg ((_root_.TensorProduct.lid ℚ (Polynomial ℚ)).toLinearMap ∘ₗ
    (Polynomial.aeval (0 : ℚ)).toLinearMap.rTensor (Polynomial ℚ)) h1
  simp at h0

/-- Concrete splitting and non-splitting witnesses on `ℚ` for `twoStepComoduleExtension_splits_iff`:
1. For `g = 1, h = 1, x = 0` in `Polynomial ℚ` (with `polyDeconcatCoalg ℚ`), the two-step comodule
   extension splits.
2. For `g = 1, h = 1, x = Polynomial.X` in `Polynomial ℚ`, the two-step comodule extension does
   not split. -/
theorem twoStepComoduleExtension_splits_rat_witness :
    let _inst₁ : Coalgebra ℚ (Polynomial ℚ) := polyDeconcatCoalg ℚ
    let _inst₂ : TauCeti.Comodule ℚ (Polynomial ℚ) ℚ :=
      grouplike_gives_oneDimComodule (polyDeconcat_isGroupLikeElem_one ℚ)
    (let _inst₃ : TauCeti.Comodule ℚ (Polynomial ℚ) (ℚ × ℚ) :=
      skewPrimitive_gives_twoStepComoduleExtension (polyDeconcat_isGroupLikeElem_one ℚ)
        (polyDeconcat_isGroupLikeElem_one ℚ) (Coalgebra.IsSkewPrimitiveElem.zero (R := ℚ))
    ∃ s : TauCeti.Comodule.Hom ℚ (Polynomial ℚ) ℚ (ℚ × ℚ),
      ∀ r : ℚ, twoStepExtensionSndHom (polyDeconcat_isGroupLikeElem_one ℚ)
        (polyDeconcat_isGroupLikeElem_one ℚ) (Coalgebra.IsSkewPrimitiveElem.zero (R := ℚ))
        (s r) = r) ∧
    (let _inst₄ : TauCeti.Comodule ℚ (Polynomial ℚ) (ℚ × ℚ) :=
      polyDeconcatTwoStepComoduleExtension ℚ
    ¬ ∃ s : TauCeti.Comodule.Hom ℚ (Polynomial ℚ) ℚ (ℚ × ℚ),
      ∀ r : ℚ, twoStepExtensionSndHom (polyDeconcat_isGroupLikeElem_one ℚ)
        (polyDeconcat_isGroupLikeElem_one ℚ) (polyDeconcat_X_isPrimitive ℚ) (s r) = r) :=
  ⟨(@twoStepComoduleExtension_splits_iff ℚ (Polynomial ℚ) _ _ _ (polyDeconcatCoalg ℚ)
    (1 : Polynomial ℚ) 1 0 (polyDeconcat_isGroupLikeElem_one ℚ)
    (polyDeconcat_isGroupLikeElem_one ℚ)
    (@Coalgebra.IsSkewPrimitiveElem.zero ℚ (Polynomial ℚ) _ _ _ (polyDeconcatCoalg ℚ) 1 1)).mpr
      ⟨0, by simp⟩, polyDeconcat_twoStepComoduleExtension_not_splits ℚ⟩

/-- Concrete witness for `braidedCommutator`: over `ℚ`, `braidedCommutator (2 : ℚ) (3 : ℚ) 5 = -15`
and `(2 : ℚ) • Polynomial.X` is `(1, 1)`-skew-primitive in `polyDeconcatCoalg ℚ`. -/
theorem braidedCommutator_rat_witness :
    braidedCommutator (2 : ℚ) (3 : ℚ) (5 : ℚ) = -15 ∧
      (let _inst : Coalgebra ℚ (Polynomial ℚ) := polyDeconcatCoalg ℚ
      Coalgebra.IsSkewPrimitiveElem ℚ (1 : Polynomial ℚ) 1 ((2 : ℚ) • Polynomial.X)) :=
  ⟨by norm_num [braidedCommutator],
   @Coalgebra.IsSkewPrimitiveElem.smul ℚ (Polynomial ℚ) _ _ _ (polyDeconcatCoalg ℚ)
     1 1 Polynomial.X (polyDeconcat_X_isPrimitive ℚ) 2⟩

end RationalWitnesses

end InfinitesimalCoderivationBridge

end Algebra.ComoduleDualInterop
