module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Primitives of Exterior Hopf Algebras and Even-Degree Rational Vanishing

This module develops the graded Hopf-algebraic structure of the exterior algebra
`ExteriorAlgebra K V` via its Koszul-signed tensor square `ExteriorAlgebra K (V × V)`, proves that
over any field `K` of characteristic zero the primitive submodule coincides with the degree-`1`
generator image `LinearMap.range (ExteriorAlgebra.ι K)`, determines the homogeneous primitive
slices of an exterior algebra generated in odd topological degrees `2 * m - 1` (`2 ≤ m`), and
establishes the rationalization finiteness criterion `Subsingleton (ℚ ⊗[ℤ] A) ↔ Finite A` for
finitely generated abelian groups `A`.

These results formalize the Hopf-algebraic and module-theoretic bridge in Borel's determination of
the rationalized higher algebraic `K`-groups of number rings:

* A. Borel (1974), *Stable real cohomology of arithmetic groups*, Ann. Sci. Éc. Norm. Supér. (4) 7,
  235–272, Theorems 11.1 and 12.2.
* J. W. Milnor and J. C. Moore (1965), *On the structure of Hopf algebras*, Ann. of Math. (2) 81,
  211–264.
* C. A. Weibel (2013), *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, Chapter VI.7 (Theorem VI.7.1).

## Main declarations

- `NumberField.BorelRegulator.ExteriorHopfPrimitives.exteriorLeftIncl`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.exteriorRightIncl`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.exteriorDiagComul`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.exteriorCounit`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.exteriorAntipode`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.exteriorPrimitives`: Koszul factor
  inclusions, diagonal comultiplication, counit, antipode, and primitive submodule on
  `ExteriorAlgebra K V`.
- `NumberField.BorelRegulator.ExteriorHopfPrimitives.exteriorPrimitives_eq_range_ι`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.exteriorPrimitivesEquiv`: over `[Field K]`
  `[CharZero K]`, `exteriorPrimitives K V = LinearMap.range (ExteriorAlgebra.ι K)` and
  `V ≃ₗ[K] exteriorPrimitives K V`.
- `NumberField.BorelRegulator.ExteriorHopfPrimitives.oddGenPrimitiveSlice`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.oddGenPrimitiveSlice_even_eq_bot`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.oddGenPrimitiveSliceOddEquiv`: topological
  primitive slices of an odd-generated exterior algebra vanish in all even degrees `2 * k` and
  recover `W m` in odd degrees `2 * m - 1` (`2 ≤ m`).
- `NumberField.BorelRegulator.ExteriorHopfPrimitives.subsingleton_rat_tensor_iff_finite`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.finite_of_injective_rat_hurewicz_even`: for a
  finitely generated abelian group `A`, `Subsingleton (ℚ ⊗[ℤ] A) ↔ Finite A`, whence an injective
  rational Hurewicz map into an even-degree primitive slice forces `Finite A`.
- `NumberField.BorelRegulator.ExteriorHopfPrimitives.exteriorAdamsEigenspace_ne_range_ι_zmod2`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.subsingleton_rat_tensor_finsupp_zmod2`,
  `NumberField.BorelRegulator.ExteriorHopfPrimitives.not_finite_finsupp_zmod2`: sharpness of
  `[CharZero K]` and `[Module.Finite ℤ A]`.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.BorelRegulator.ExteriorHopfPrimitives

open scoped DirectSum TensorProduct
open nonZeroDivisors

/-! ### Part A: Graded-Commutative Tensor Square and Diagonal Comultiplication -/

section HopfMaps

variable (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V]

/-- Left factor inclusion `ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K (V × V)` induced by
`v ↦ (v, 0)` (`\label{def:borel-ehp-hopf-maps}`). -/
@[expose]
def exteriorLeftIncl : ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K (V × V) :=
  ExteriorAlgebra.map (LinearMap.inl K V V)

/-- Definitional unfolding of `exteriorLeftIncl` (`\label{def:borel-ehp-hopf-maps}`). -/
theorem exteriorLeftIncl_def :
    exteriorLeftIncl K V = ExteriorAlgebra.map (LinearMap.inl K V V) :=
  rfl

/-- Right factor inclusion `ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K (V × V)` induced by
`v ↦ (0, v)` (`\label{def:borel-ehp-hopf-maps}`). -/
@[expose]
def exteriorRightIncl : ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K (V × V) :=
  ExteriorAlgebra.map (LinearMap.inr K V V)

/-- Definitional unfolding of `exteriorRightIncl` (`\label{def:borel-ehp-hopf-maps}`). -/
theorem exteriorRightIncl_def :
    exteriorRightIncl K V = ExteriorAlgebra.map (LinearMap.inr K V V) :=
  rfl

/-- Diagonal comultiplication `ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K (V × V)` induced by
`v ↦ (v, v) = (v, 0) + (0, v)` (`\label{def:borel-ehp-hopf-maps}`). -/
@[expose]
def exteriorDiagComul : ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K (V × V) :=
  ExteriorAlgebra.map (LinearMap.inl K V V + LinearMap.inr K V V)

/-- Definitional unfolding of `exteriorDiagComul` (`\label{def:borel-ehp-hopf-maps}`). -/
theorem exteriorDiagComul_def :
    exteriorDiagComul K V = ExteriorAlgebra.map (LinearMap.inl K V V + LinearMap.inr K V V) :=
  rfl

/-- Augmentation counit `ExteriorAlgebra K V →ₐ[K] K` sending `ExteriorAlgebra.ι K v` to `0`
(`\label{def:borel-ehp-hopf-maps}`). -/
@[expose]
def exteriorCounit : ExteriorAlgebra K V →ₐ[K] K :=
  ExteriorAlgebra.algebraMapInv

/-- Definitional unfolding of `exteriorCounit` (`\label{def:borel-ehp-hopf-maps}`). -/
theorem exteriorCounit_def :
    exteriorCounit K V = ExteriorAlgebra.algebraMapInv :=
  rfl

/-- Graded Hopf antipode `ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K V` induced by `v ↦ -v`
(`\label{def:borel-ehp-hopf-maps}`). -/
@[expose]
def exteriorAntipode : ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K V :=
  ExteriorAlgebra.map (-LinearMap.id)

/-- Definitional unfolding of `exteriorAntipode` (`\label{def:borel-ehp-hopf-maps}`). -/
theorem exteriorAntipode_def :
    exteriorAntipode K V = ExteriorAlgebra.map (-LinearMap.id) :=
  rfl

/-- Folding multiplication homomorphism `ExteriorAlgebra K (V × V) →ₐ[K] ExteriorAlgebra K V`
induced by `(u, w) ↦ u + w` (`\label{def:borel-ehp-hopf-maps}`). -/
@[expose]
def exteriorFoldAdd : ExteriorAlgebra K (V × V) →ₐ[K] ExteriorAlgebra K V :=
  ExteriorAlgebra.map (LinearMap.fst K V V + LinearMap.snd K V V)

/-- Definitional unfolding of `exteriorFoldAdd` (`\label{def:borel-ehp-hopf-maps}`). -/
theorem exteriorFoldAdd_def :
    exteriorFoldAdd K V = ExteriorAlgebra.map (LinearMap.fst K V V + LinearMap.snd K V V) :=
  rfl

/-- The submodule of primitive elements `{ x | Δ x = i₁ x + i₂ x }` in `ExteriorAlgebra K V`
(`\label{def:borel-ehp-hopf-maps}`). -/
@[expose]
def exteriorPrimitives : Submodule K (ExteriorAlgebra K V) :=
  LinearMap.ker
    ((exteriorDiagComul K V).toLinearMap -
      ((exteriorLeftIncl K V).toLinearMap + (exteriorRightIncl K V).toLinearMap))

/-- Definitional unfolding of `exteriorPrimitives` (`\label{def:borel-ehp-hopf-maps}`). -/
theorem exteriorPrimitives_def :
    exteriorPrimitives K V =
      LinearMap.ker
        ((exteriorDiagComul K V).toLinearMap -
          ((exteriorLeftIncl K V).toLinearMap + (exteriorRightIncl K V).toLinearMap)) :=
  rfl

/-- Action of `exteriorLeftIncl` on a linear generator (`\label{prop:borel-ehp-koszul-bialgebra}`).
-/
@[simp]
theorem exteriorLeftIncl_ι (v : V) :
    exteriorLeftIncl K V (ExteriorAlgebra.ι K v) = ExteriorAlgebra.ι K (v, 0) :=
  ExteriorAlgebra.map_apply_ι _ v

/-- Action of `exteriorRightIncl` on a linear generator (`\label{prop:borel-ehp-koszul-bialgebra}`).
-/
@[simp]
theorem exteriorRightIncl_ι (v : V) :
    exteriorRightIncl K V (ExteriorAlgebra.ι K v) = ExteriorAlgebra.ι K (0, v) :=
  ExteriorAlgebra.map_apply_ι _ v

/-- Action of `exteriorDiagComul` on a linear generator: `Δ(ι v) = i₁(ι v) + i₂(ι v)`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
@[simp]
theorem exteriorDiagComul_ι (v : V) :
    exteriorDiagComul K V (ExteriorAlgebra.ι K v) =
      exteriorLeftIncl K V (ExteriorAlgebra.ι K v) +
        exteriorRightIncl K V (ExteriorAlgebra.ι K v) := by
  rw [exteriorDiagComul_def, exteriorLeftIncl_ι, exteriorRightIncl_ι]
  rw [ExteriorAlgebra.map_apply_ι, LinearMap.add_apply, map_add]
  rfl

/-- Koszul anticommutativity between left and right degree-`1` generators in
`ExteriorAlgebra K (V × V)` (`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem exteriorLeftIncl_mul_exteriorRightIncl_ι (v w : V) :
    exteriorLeftIncl K V (ExteriorAlgebra.ι K v) *
        exteriorRightIncl K V (ExteriorAlgebra.ι K w) =
      -(exteriorRightIncl K V (ExteriorAlgebra.ι K w) *
          exteriorLeftIncl K V (ExteriorAlgebra.ι K v)) := by
  rw [exteriorLeftIncl_ι, exteriorRightIncl_ι]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (v, (0 : V)) ((0 : V), w))

/-- General graded Koszul sign rule `i₁(x) * i₂(y) = (-1)^(q * p) • (i₂(y) * i₁(x))` on homogeneous
multivectors of degrees `p` and `q` (`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem exteriorLeftIncl_ιMulti_mul_exteriorRightIncl_ιMulti
    {p q : ℕ} (u : Fin p → V) (w : Fin q → V) :
    exteriorLeftIncl K V (ExteriorAlgebra.ιMulti K p u) *
        exteriorRightIncl K V (ExteriorAlgebra.ιMulti K q w) =
      ((-1 : ℤˣ) ^ (q * p)) •
        (exteriorRightIncl K V (ExteriorAlgebra.ιMulti K q w) *
          exteriorLeftIncl K V (ExteriorAlgebra.ιMulti K p u)) := by
  rw [exteriorLeftIncl_def, exteriorRightIncl_def]
  rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm K _ _

/-- The counit vanishes on linear generators (`\label{prop:borel-ehp-koszul-bialgebra}`). -/
@[simp]
theorem exteriorCounit_ι (v : V) :
    exteriorCounit K V (ExteriorAlgebra.ι K v) = 0 := by
  simp [exteriorCounit_def, ExteriorAlgebra.algebraMapInv]

/-- The counit retracts `algebraMap K (ExteriorAlgebra K V)`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem exteriorCounit_algebraMap (r : K) :
    exteriorCounit K V (algebraMap K (ExteriorAlgebra K V) r) = r :=
  ExteriorAlgebra.algebraMap_leftInverse V r

/-- Right counitality `(id ⊗ ε) ∘ Δ = id` via the first projection `fst : V × V →ₗ[K] V`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem map_fst_comp_exteriorDiagComul :
    (ExteriorAlgebra.map (LinearMap.fst K V V)).comp (exteriorDiagComul K V) =
      AlgHom.id K (ExteriorAlgebra K V) := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp [exteriorDiagComul_def]

/-- Left counitality `(ε ⊗ id) ∘ Δ = id` via the second projection `snd : V × V →ₗ[K] V`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem map_snd_comp_exteriorDiagComul :
    (ExteriorAlgebra.map (LinearMap.snd K V V)).comp (exteriorDiagComul K V) =
      AlgHom.id K (ExteriorAlgebra K V) := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp [exteriorDiagComul_def]

/-- Compatibility of `exteriorCounit` with `exteriorDiagComul`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem exteriorCounit_comp_exteriorDiagComul :
    (exteriorCounit K (V × V)).comp (exteriorDiagComul K V) = exteriorCounit K V := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp [exteriorDiagComul_def]

/-- Compatibility of `exteriorCounit` with `exteriorLeftIncl`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem exteriorCounit_comp_exteriorLeftIncl :
    (exteriorCounit K (V × V)).comp (exteriorLeftIncl K V) = exteriorCounit K V := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp

/-- Compatibility of `exteriorCounit` with `exteriorRightIncl`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem exteriorCounit_comp_exteriorRightIncl :
    (exteriorCounit K (V × V)).comp (exteriorRightIncl K V) = exteriorCounit K V := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp

/-- Coassociativity of `exteriorDiagComul` under `LinearEquiv.prodAssoc K V V V`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem exteriorDiagComul_coassoc :
    (ExteriorAlgebra.map (LinearEquiv.prodAssoc K V V V).toLinearMap).comp
        ((ExteriorAlgebra.map
            ((LinearMap.inl K V V + LinearMap.inr K V V).prodMap LinearMap.id)).comp
          (exteriorDiagComul K V)) =
      (ExteriorAlgebra.map
          (LinearMap.id.prodMap (LinearMap.inl K V V + LinearMap.inr K V V))).comp
        (exteriorDiagComul K V) := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp [exteriorDiagComul_def]

/-- Graded cocommutativity of `exteriorDiagComul` under `LinearEquiv.prodComm K V V`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem exteriorDiagComul_cocomm :
    (ExteriorAlgebra.map (LinearEquiv.prodComm K V V).toLinearMap).comp
        (exteriorDiagComul K V) =
      exteriorDiagComul K V := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp [exteriorDiagComul_def]

/-- Right Hopf antipode cancellation `μ_+ ∘ (id × S) ∘ Δ = η ∘ ε` on `ExteriorAlgebra K V`
(`\label{prop:borel-ehp-koszul-bialgebra}`). -/
theorem exteriorAntipode_right_inv :
    (exteriorFoldAdd K V).comp
        ((ExteriorAlgebra.map (LinearMap.id.prodMap (-LinearMap.id))).comp
          (exteriorDiagComul K V)) =
      (Algebra.ofId K (ExteriorAlgebra K V)).comp (exteriorCounit K V) := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp [exteriorFoldAdd_def, exteriorDiagComul_def]

/-- Membership characterization for `exteriorPrimitives K V`
(`\label{lem:borel-ehp-generators-primitive}`). -/
@[simp]
theorem mem_exteriorPrimitives {x : ExteriorAlgebra K V} :
    x ∈ exteriorPrimitives K V ↔
      exteriorDiagComul K V x = exteriorLeftIncl K V x + exteriorRightIncl K V x := by
  rw [exteriorPrimitives_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply]
  exact sub_eq_zero

/-- Every generator `ExteriorAlgebra.ι K v` is primitive
(`\label{lem:borel-ehp-generators-primitive}`). -/
theorem ι_mem_exteriorPrimitives (v : V) :
    ExteriorAlgebra.ι K v ∈ exteriorPrimitives K V := by
  rw [mem_exteriorPrimitives]
  exact exteriorDiagComul_ι K V v

/-- The image of `ExteriorAlgebra.ι K` is contained in `exteriorPrimitives K V`
(`\label{lem:borel-ehp-generators-primitive}`). -/
theorem range_ι_le_exteriorPrimitives :
    LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V) ≤
      exteriorPrimitives K V := by
  rintro _ ⟨v, rfl⟩
  exact ι_mem_exteriorPrimitives K V v

/-- Every primitive element lies in the augmentation ideal `ker(exteriorCounit K V)`
(`\label{lem:borel-ehp-generators-primitive}`). -/
theorem exteriorCounit_eq_zero_of_mem_exteriorPrimitives
    {x : ExteriorAlgebra K V} (hx : x ∈ exteriorPrimitives K V) :
    exteriorCounit K V x = 0 := by
  have hprim : exteriorDiagComul K V x = exteriorLeftIncl K V x + exteriorRightIncl K V x :=
    (mem_exteriorPrimitives K V).mp hx
  have hcounit :
      exteriorCounit K (V × V) (exteriorDiagComul K V x) =
        exteriorCounit K (V × V) (exteriorLeftIncl K V x + exteriorRightIncl K V x) :=
    congrArg (exteriorCounit K (V × V)) hprim
  rw [map_add] at hcounit
  have hdiag : exteriorCounit K (V × V) (exteriorDiagComul K V x) = exteriorCounit K V x :=
    AlgHom.congr_fun (exteriorCounit_comp_exteriorDiagComul K V) x
  have hleft : exteriorCounit K (V × V) (exteriorLeftIncl K V x) = exteriorCounit K V x :=
    AlgHom.congr_fun (exteriorCounit_comp_exteriorLeftIncl K V) x
  have hright : exteriorCounit K (V × V) (exteriorRightIncl K V x) = exteriorCounit K V x :=
    AlgHom.congr_fun (exteriorCounit_comp_exteriorRightIncl K V) x
  rw [hdiag, hleft, hright] at hcounit
  exact add_left_cancel (hcounit.symm.trans (add_zero (exteriorCounit K V x)).symm)

/-- Over any nontrivial commutative ring `K`, `1` is not a primitive element of
`ExteriorAlgebra K V` (`\label{lem:borel-ehp-generators-primitive}`). -/
theorem one_notMem_exteriorPrimitives [Nontrivial K] :
    (1 : ExteriorAlgebra K V) ∉ exteriorPrimitives K V := by
  intro h1
  have hzero : exteriorCounit K V 1 = 0 :=
    exteriorCounit_eq_zero_of_mem_exteriorPrimitives K V h1
  rw [map_one] at hzero
  exact one_ne_zero hzero

end HopfMaps

/-! ### Part B: Adams Doubling Operator and Primitives in Characteristic Zero -/

section AdamsAndCharZero

variable (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V]

/-- The second Adams (power-doubling) endomorphism `ExteriorAlgebra.map ((2 : K) • id)` on
`ExteriorAlgebra K V` (`\label{def:borel-ehp-adams-doubling}`). -/
@[expose]
def exteriorAdamsDoubling : ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K V :=
  ExteriorAlgebra.map ((2 : K) • LinearMap.id)

/-- Definitional unfolding of `exteriorAdamsDoubling` (`\label{def:borel-ehp-adams-doubling}`). -/
theorem exteriorAdamsDoubling_def :
    exteriorAdamsDoubling K V = ExteriorAlgebra.map ((2 : K) • LinearMap.id) :=
  rfl

/-- The weight-`1` Adams eigenspace `{ x | ψ² x = 2 • x }` inside `ExteriorAlgebra K V`
(`\label{def:borel-ehp-adams-doubling}`). -/
@[expose]
def exteriorAdamsEigenspace : Submodule K (ExteriorAlgebra K V) :=
  LinearMap.ker ((exteriorAdamsDoubling K V).toLinearMap - (2 : K) • LinearMap.id)

/-- Definitional unfolding of `exteriorAdamsEigenspace` (`\label{def:borel-ehp-adams-doubling}`).
-/
theorem exteriorAdamsEigenspace_def :
    exteriorAdamsEigenspace K V =
      LinearMap.ker ((exteriorAdamsDoubling K V).toLinearMap - (2 : K) • LinearMap.id) :=
  rfl

/-- Membership characterization for `exteriorAdamsEigenspace K V`
(`\label{def:borel-ehp-adams-doubling}`). -/
@[simp]
theorem mem_exteriorAdamsEigenspace {x : ExteriorAlgebra K V} :
    x ∈ exteriorAdamsEigenspace K V ↔ exteriorAdamsDoubling K V x = (2 : K) • x := by
  rw [exteriorAdamsEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply]
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  exact sub_eq_zero

/-- Folding addition retracts `exteriorLeftIncl` (`\label{lem:borel-ehp-adams-eigenvalues}`). -/
theorem exteriorFoldAdd_comp_exteriorLeftIncl :
    (exteriorFoldAdd K V).comp (exteriorLeftIncl K V) = AlgHom.id K (ExteriorAlgebra K V) := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp [exteriorFoldAdd_def, exteriorLeftIncl_def]

/-- Folding addition retracts `exteriorRightIncl` (`\label{lem:borel-ehp-adams-eigenvalues}`). -/
theorem exteriorFoldAdd_comp_exteriorRightIncl :
    (exteriorFoldAdd K V).comp (exteriorRightIncl K V) = AlgHom.id K (ExteriorAlgebra K V) := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp [exteriorFoldAdd_def, exteriorRightIncl_def]

/-- Composing `exteriorFoldAdd` with `exteriorDiagComul` yields `exteriorAdamsDoubling`
(`\label{lem:borel-ehp-adams-eigenvalues}`). -/
theorem exteriorFoldAdd_comp_exteriorDiagComul :
    (exteriorFoldAdd K V).comp (exteriorDiagComul K V) = exteriorAdamsDoubling K V := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp [exteriorFoldAdd_def, exteriorDiagComul_def, exteriorAdamsDoubling_def, two_smul]

/-- Every primitive element satisfies `exteriorAdamsDoubling K V x = (2 : K) • x`
(`\label{lem:borel-ehp-adams-eigenvalues}`). -/
theorem exteriorAdamsDoubling_eq_two_smul_of_mem_primitives
    {x : ExteriorAlgebra K V} (hx : x ∈ exteriorPrimitives K V) :
    exteriorAdamsDoubling K V x = (2 : K) • x := by
  have hprim : exteriorDiagComul K V x = exteriorLeftIncl K V x + exteriorRightIncl K V x :=
    (mem_exteriorPrimitives K V).mp hx
  have hfold :
      exteriorFoldAdd K V (exteriorDiagComul K V x) =
        exteriorFoldAdd K V (exteriorLeftIncl K V x + exteriorRightIncl K V x) :=
    congrArg (exteriorFoldAdd K V) hprim
  rw [map_add] at hfold
  have hdiag : exteriorFoldAdd K V (exteriorDiagComul K V x) = exteriorAdamsDoubling K V x :=
    AlgHom.congr_fun (exteriorFoldAdd_comp_exteriorDiagComul K V) x
  have hleft : exteriorFoldAdd K V (exteriorLeftIncl K V x) = x :=
    AlgHom.congr_fun (exteriorFoldAdd_comp_exteriorLeftIncl K V) x
  have hright : exteriorFoldAdd K V (exteriorRightIncl K V x) = x :=
    AlgHom.congr_fun (exteriorFoldAdd_comp_exteriorRightIncl K V) x
  rw [hdiag, hleft, hright, ← two_smul K x] at hfold
  exact hfold

/-- `exteriorPrimitives K V` is contained in `exteriorAdamsEigenspace K V`
(`\label{lem:borel-ehp-adams-eigenvalues}`). -/
theorem exteriorPrimitives_le_exteriorAdamsEigenspace :
    exteriorPrimitives K V ≤ exteriorAdamsEigenspace K V := by
  intro x hx
  rw [mem_exteriorAdamsEigenspace]
  exact exteriorAdamsDoubling_eq_two_smul_of_mem_primitives K V hx

private theorem map_smul_id_ιMulti (c : K) :
    ∀ {n : ℕ} (v : Fin n → V),
      ExteriorAlgebra.map (c • (LinearMap.id : V →ₗ[K] V)) (ExteriorAlgebra.ιMulti K n v) =
        (c ^ n) • ExteriorAlgebra.ιMulti K n v
  | 0, v => by
      simp
  | n + 1, v => by
      rw [ExteriorAlgebra.map_apply_ιMulti]
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply]
      have htail :
          Matrix.vecTail ((c • (LinearMap.id : V →ₗ[K] V)) ∘ v) =
            (c • (LinearMap.id : V →ₗ[K] V)) ∘ Matrix.vecTail v := by
        ext i
        rfl
      rw [htail, ← ExteriorAlgebra.map_apply_ιMulti, map_smul_id_ιMulti c (Matrix.vecTail v)]
      simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      rw [smul_mul_smul_comm, pow_succ']

/-- On the `n`-th exterior power `⋀[K]^n V`, `ExteriorAlgebra.map (c • id)` acts as scalar
multiplication by `c ^ n` (`\label{lem:borel-ehp-adams-eigenvalues}`). -/
theorem map_smul_id_eq_pow_smul_of_mem_exteriorPower
    (c : K) (n : ℕ) {y : ExteriorAlgebra K V} (hy : y ∈ ⋀[K]^n V) :
    ExteriorAlgebra.map (c • (LinearMap.id : V →ₗ[K] V)) y = (c ^ n) • y := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree K n] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨v, rfl⟩ := hz
      exact map_smul_id_ιMulti K V c v
  | zero =>
      simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, smul_add]
  | smul r x₁ _ ih₁ =>
      rw [AlgHom.map_smul_of_tower, ih₁, smul_comm]

/-- In the internal `ℕ`-grading `⨁ i, ⋀[K]^i V`, `exteriorAdamsDoubling K V` multiplies the
degree-`n` homogeneous component by `(2 : K) ^ n` (`\label{lem:borel-ehp-adams-eigenvalues}`). -/
theorem decompose_exteriorAdamsDoubling (x : ExteriorAlgebra K V) (n : ℕ) :
    DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) (exteriorAdamsDoubling K V x) n =
      (2 : K) ^ n • DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) x n := by
  induction x using DirectSum.Decomposition.inductionOn (fun i : ℕ ↦ ⋀[K]^i V) with
  | zero =>
      simp
  | add x₁ x₂ ih₁ ih₂ =>
      rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add]
      rw [DFinsupp.add_apply, DFinsupp.add_apply, smul_add, ih₁, ih₂]
  | @homogeneous m y =>
      have hact :
          exteriorAdamsDoubling K V (y : ExteriorAlgebra K V) =
            (((2 : K) ^ m • y : ⋀[K]^m V) : ExteriorAlgebra K V) := by
        rw [exteriorAdamsDoubling_def]
        exact map_smul_id_eq_pow_smul_of_mem_exteriorPower K V (2 : K) m y.2
      rw [hact, DirectSum.decompose_coe, DirectSum.decompose_coe]
      by_cases hmn : m = n
      · subst hmn
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn), smul_zero]

end AdamsAndCharZero

section CharZeroPrimitives

variable (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]

private theorem two_pow_sub_two_ne_zero {n : ℕ} (hn : n ≠ 1) :
    (2 : K) ^ n - (2 : K) ≠ 0 := by
  rcases n with _ | _ | m
  · norm_num
  · exact absurd rfl hn
  · apply sub_ne_zero.mpr
    have hlt : (2 : ℕ) < 2 ^ (m + 2) := by
      have hpow : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by positivity) (by omega)
      omega
    have hnat : (2 ^ (m + 2) : ℕ) ≠ 2 := ne_of_gt hlt
    have hcast : ((2 ^ (m + 2) : ℕ) : K) ≠ ((2 : ℕ) : K) :=
      Nat.cast_injective.ne hnat
    simpa [Nat.cast_pow] using hcast

/-- Over a field of characteristic zero, the weight-`1` Adams eigenspace coincides with
`LinearMap.range (ExteriorAlgebra.ι K)` (`\label{thm:borel-ehp-primitives-char-zero}`). -/
theorem exteriorAdamsEigenspace_eq_range_ι :
    exteriorAdamsEigenspace K V =
      LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V) := by
  apply le_antisymm
  · intro x hx
    have heig : exteriorAdamsDoubling K V x = (2 : K) • x :=
      (mem_exteriorAdamsEigenspace K V).mp hx
    have hvanish : ∀ n : ℕ, n ≠ 1 →
        DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) x n = 0 := by
      intro n hn
      have hdeg :
          DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) (exteriorAdamsDoubling K V x) n =
            DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) ((2 : K) • x) n :=
        congrArg (fun z ↦ DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) z n) heig
      rw [decompose_exteriorAdamsDoubling K V x n, DirectSum.decompose_smul] at hdeg
      rw [DFinsupp.smul_apply] at hdeg
      have hsub :
          ((2 : K) ^ n - (2 : K)) • DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) x n = 0 := by
        rw [sub_smul, hdeg, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (two_pow_sub_two_ne_zero K hn)
    have hdecomp :
        DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) x =
          DirectSum.of (fun i : ℕ ↦ ↥(⋀[K]^i V)) 1
            (DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) x 1) := by
      refine DFinsupp.ext fun n ↦ ?_
      by_cases hn : n = 1
      · subst hn
        rw [DirectSum.of_eq_same]
      · rw [hvanish n hn, DirectSum.of_eq_of_ne _ _ _ hn]
    have hx1 :
        x = ((DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) x 1 : ⋀[K]^1 V) :
              ExteriorAlgebra K V) := by
      have hsymm := congrArg (DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V)).symm hdecomp
      simpa [DirectSum.decompose_symm_of] using hsymm
    rw [hx1]
    simpa only [ExteriorAlgebra.exteriorPower, pow_one] using
      (DirectSum.decompose (fun i : ℕ ↦ ⋀[K]^i V) x 1).2
  · exact le_trans (range_ι_le_exteriorPrimitives K V)
      (exteriorPrimitives_le_exteriorAdamsEigenspace K V)

/-- **Fundamental Theorem of Exterior Primitives in Characteristic Zero**: over a field `K` of
characteristic zero, `exteriorPrimitives K V = LinearMap.range (ExteriorAlgebra.ι K)`
(`\label{thm:borel-ehp-primitives-char-zero}`). -/
theorem exteriorPrimitives_eq_range_ι :
    exteriorPrimitives K V =
      LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V) := by
  apply le_antisymm
  · exact le_trans (exteriorPrimitives_le_exteriorAdamsEigenspace K V)
      (le_of_eq (exteriorAdamsEigenspace_eq_range_ι K V))
  · exact range_ι_le_exteriorPrimitives K V

/-- Over a field of characteristic zero, `exteriorPrimitives K V` equals
`exteriorAdamsEigenspace K V` (`\label{thm:borel-ehp-primitives-char-zero}`). -/
theorem exteriorPrimitives_eq_exteriorAdamsEigenspace :
    exteriorPrimitives K V = exteriorAdamsEigenspace K V := by
  rw [exteriorPrimitives_eq_range_ι, exteriorAdamsEigenspace_eq_range_ι]

/-- Canonical `K`-linear isomorphism `V ≃ₗ[K] exteriorPrimitives K V` over a field `K` of
characteristic zero (`\label{thm:borel-ehp-primitives-char-zero}`). -/
@[expose]
def exteriorPrimitivesEquiv : V ≃ₗ[K] exteriorPrimitives K V where
  toFun v := ⟨ExteriorAlgebra.ι K v, ι_mem_exteriorPrimitives K V v⟩
  map_add' u w := by
    ext
    exact map_add (ExteriorAlgebra.ι K) u w
  map_smul' r v := by
    ext
    exact map_smul (ExteriorAlgebra.ι K) r v
  invFun x := ExteriorAlgebra.ιInv (x : ExteriorAlgebra K V)
  left_inv v := ExteriorAlgebra.ι_leftInverse v
  right_inv x := by
    ext
    dsimp only
    have hx : (x : ExteriorAlgebra K V) ∈
        LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V) := by
      rw [← exteriorPrimitives_eq_range_ι K V]
      exact x.2
    obtain ⟨v, hv⟩ := hx
    rw [← hv, ExteriorAlgebra.ι_leftInverse v]

/-- Coercion of `exteriorPrimitivesEquiv K V v` into `ExteriorAlgebra K V` is
`ExteriorAlgebra.ι K v` (`\label{thm:borel-ehp-primitives-char-zero}`). -/
@[simp]
theorem coe_exteriorPrimitivesEquiv (v : V) :
    ((exteriorPrimitivesEquiv K V v : exteriorPrimitives K V) : ExteriorAlgebra K V) =
      ExteriorAlgebra.ι K v :=
  rfl

/-- Inverse of `exteriorPrimitivesEquiv K V` applies `ExteriorAlgebra.ιInv`
(`\label{thm:borel-ehp-primitives-char-zero}`). -/
@[simp]
theorem exteriorPrimitivesEquiv_symm_apply (x : exteriorPrimitives K V) :
    (exteriorPrimitivesEquiv K V).symm x = ExteriorAlgebra.ιInv (x : ExteriorAlgebra K V) :=
  rfl

/-- Dimension of `exteriorPrimitives K V` for a finite-dimensional `K`-vector space `V` in
characteristic zero (`\label{thm:borel-ehp-primitives-char-zero}`). -/
theorem finrank_exteriorPrimitives [FiniteDimensional K V] :
    Module.finrank K (exteriorPrimitives K V) = Module.finrank K V := by
  have hle : Module.finrank K (exteriorPrimitives K V) ≤ Module.finrank K V :=
    LinearMap.finrank_le_finrank_of_injective (exteriorPrimitivesEquiv K V).symm.injective
  have hfd : FiniteDimensional K (exteriorPrimitives K V) :=
    Module.Finite.equiv (exteriorPrimitivesEquiv K V)
  have hge : Module.finrank K V ≤ Module.finrank K (exteriorPrimitives K V) :=
    LinearMap.finrank_le_finrank_of_injective (exteriorPrimitivesEquiv K V).injective
  exact le_antisymm hle hge

end CharZeroPrimitives

/-! ### Part C: Odd-Generated Graded Exterior Algebras and Even-Degree Torsion -/

section OddGeneratedExterior

/-- Direct sum `⨁ m : { m : ℕ // 2 ≤ m }, W m.1` of odd-degree generator spaces, where summand `m`
(`2 ≤ m`) carries odd topological degree `2 * m - 1` (`\label{def:borel-ehp-odd-graded}`). -/
abbrev OddGeneratorSpace (W : ℕ → Type*) [∀ m, AddCommGroup (W m)] : Type _ :=
  ⨁ m : { m : ℕ // 2 ≤ m }, W m.1

/-- Topological-degree-`n` homogeneous submodule of `ExteriorAlgebra K (OddGeneratorSpace W)`,
spanned by exterior products of generators in `W (ms i)` whose odd weights `2 * (ms i) - 1` sum to
`n` (`\label{def:borel-ehp-odd-graded}`). -/
@[expose]
def oddGenHomogeneousSubmodule (K : Type*) [CommRing K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] (n : ℕ) :
    Submodule K (ExteriorAlgebra K (OddGeneratorSpace W)) :=
  Submodule.span K
    { z | ∃ (r : ℕ) (ms : Fin r → { m : ℕ // 2 ≤ m }) (ws : ∀ i : Fin r, W (ms i).1),
        (∑ i : Fin r, (2 * (ms i).1 - 1)) = n ∧
          ExteriorAlgebra.ιMulti K r
            (fun i ↦ DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (ws i)) = z }

/-- Definitional unfolding of `oddGenHomogeneousSubmodule` (`\label{def:borel-ehp-odd-graded}`). -/
theorem oddGenHomogeneousSubmodule_def (K : Type*) [CommRing K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] (n : ℕ) :
    oddGenHomogeneousSubmodule K W n =
      Submodule.span K
        { z | ∃ (r : ℕ) (ms : Fin r → { m : ℕ // 2 ≤ m }) (ws : ∀ i : Fin r, W (ms i).1),
            (∑ i : Fin r, (2 * (ms i).1 - 1)) = n ∧
              ExteriorAlgebra.ιMulti K r
                (fun i ↦ DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (ws i)) = z } :=
  rfl

/-- Topological-degree-`n` primitive slice of `ExteriorAlgebra K (OddGeneratorSpace W)`, defined as
`exteriorPrimitives K (OddGeneratorSpace W) ⊓ oddGenHomogeneousSubmodule K W n`
(`\label{def:borel-ehp-odd-graded}`). -/
@[expose]
def oddGenPrimitiveSlice (K : Type*) [CommRing K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] (n : ℕ) :
    Submodule K (ExteriorAlgebra K (OddGeneratorSpace W)) :=
  exteriorPrimitives K (OddGeneratorSpace W) ⊓ oddGenHomogeneousSubmodule K W n

/-- Definitional unfolding of `oddGenPrimitiveSlice` (`\label{def:borel-ehp-odd-graded}`). -/
theorem oddGenPrimitiveSlice_def (K : Type*) [CommRing K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] (n : ℕ) :
    oddGenPrimitiveSlice K W n =
      exteriorPrimitives K (OddGeneratorSpace W) ⊓ oddGenHomogeneousSubmodule K W n :=
  rfl

/-- Membership characterization for `oddGenPrimitiveSlice K W n`
(`\label{def:borel-ehp-odd-graded}`). -/
@[simp]
theorem mem_oddGenPrimitiveSlice {K : Type*} [CommRing K] {W : ℕ → Type*}
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] {n : ℕ}
    {x : ExteriorAlgebra K (OddGeneratorSpace W)} :
    x ∈ oddGenPrimitiveSlice K W n ↔
      x ∈ exteriorPrimitives K (OddGeneratorSpace W) ∧
        x ∈ oddGenHomogeneousSubmodule K W n :=
  Iff.rfl

private def wedgeDegreeOneLinearProj (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :
    ExteriorAlgebra K V →ₗ[K] ExteriorAlgebra K V :=
  (⋀[K]^1 V).subtype.comp
    ((DirectSum.component K ℕ (fun d : ℕ ↦ ↥(⋀[K]^d V)) 1).comp
      (DirectSum.decomposeLinearEquiv (fun d : ℕ ↦ ⋀[K]^d V)).toLinearMap)

private theorem wedgeDegreeOneLinearProj_apply (K V : Type*) [CommRing K] [AddCommGroup V]
    [Module K V] (x : ExteriorAlgebra K V) :
    wedgeDegreeOneLinearProj K V x =
      ((DirectSum.decompose (fun d : ℕ ↦ ⋀[K]^d V) x 1 : ⋀[K]^1 V) : ExteriorAlgebra K V) :=
  rfl

private theorem wedgeDegreeOneLinearProj_eq_zero_of_even
    (K : Type*) [CommRing K] (W : ℕ → Type*) [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)]
    (k : ℕ) {y : ExteriorAlgebra K (OddGeneratorSpace W)}
    (hy : y ∈ oddGenHomogeneousSubmodule K W (2 * k)) :
    wedgeDegreeOneLinearProj K (OddGeneratorSpace W) y = 0 := by
  rw [oddGenHomogeneousSubmodule_def] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨r, ms, ws, hsum, rfl⟩ := hz
      have hr : r ≠ 1 := by
        rintro rfl
        have hm2 : 2 ≤ (ms 0).1 := (ms 0).2
        simp only [Fin.sum_univ_one] at hsum
        omega
      have hmem :
          ExteriorAlgebra.ιMulti K r
              (fun i ↦ DirectSum.lof K { m : ℕ // 2 ≤ m } (fun j ↦ W j.1) (ms i) (ws i)) ∈
            ⋀[K]^r (OddGeneratorSpace W) :=
        ExteriorAlgebra.ιMulti_range K r ⟨_, rfl⟩
      rw [wedgeDegreeOneLinearProj_apply]
      exact DirectSum.decompose_of_mem_ne _ hmem hr
  | zero =>
      exact map_zero _
  | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, add_zero]
  | smul c y₁ _ ih₁ =>
      rw [map_smul, ih₁, smul_zero]

/-- **Even-Degree Primitive Vanishing**: for every `k : ℕ` (including all positive even degrees
`2 * k` with `1 ≤ k`), the even-degree primitive slice `oddGenPrimitiveSlice K W (2 * k)` is `⊥`
(`\label{thm:borel-ehp-graded-primitives}`). -/
theorem oddGenPrimitiveSlice_even_eq_bot
    (K : Type*) [Field K] [CharZero K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] (k : ℕ) :
    oddGenPrimitiveSlice K W (2 * k) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hprim, hhom⟩ := mem_oddGenPrimitiveSlice.mp hx
  have hx1 : x ∈ ⋀[K]^1 (OddGeneratorSpace W) := by
    rw [ExteriorAlgebra.exteriorPower, pow_one, ← exteriorPrimitives_eq_range_ι K]
    exact hprim
  have hself : wedgeDegreeOneLinearProj K (OddGeneratorSpace W) x = x := by
    rw [wedgeDegreeOneLinearProj_apply]
    exact DirectSum.decompose_of_mem_same _ hx1
  rw [← hself]
  exact wedgeDegreeOneLinearProj_eq_zero_of_even K W k hhom

/-- `oddGenPrimitiveSlice K W (2 * k)` is a `Subsingleton` in characteristic zero
(`\label{thm:borel-ehp-graded-primitives}`). -/
scoped instance subsingleton_oddGenPrimitiveSlice_even
    (K : Type*) [Field K] [CharZero K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] (k : ℕ) :
    Subsingleton (oddGenPrimitiveSlice K W (2 * k)) := by
  rw [oddGenPrimitiveSlice_even_eq_bot K W k]
  infer_instance

/-- Every even-degree primitive slice `oddGenPrimitiveSlice K W (2 * k)` is finite-dimensional of
`Module.finrank` equal to `0` (`\label{thm:borel-ehp-graded-primitives}`). -/
theorem finrank_oddGenPrimitiveSlice_even
    (K : Type*) [Field K] [CharZero K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] (k : ℕ) :
    Module.finrank K (oddGenPrimitiveSlice K W (2 * k)) = 0 :=
  Module.finrank_zero_of_subsingleton

private theorem ιInv_proj_coord_eq_zero_of_ne
    (K : Type*) [CommRing K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)]
    {m : ℕ} (hm : 2 ≤ m) {j : { j : ℕ // 2 ≤ j }} (hj : j ≠ ⟨m, hm⟩)
    {y : ExteriorAlgebra K (OddGeneratorSpace W)}
    (hy : y ∈ oddGenHomogeneousSubmodule K W (2 * m - 1)) :
    ExteriorAlgebra.ιInv (wedgeDegreeOneLinearProj K (OddGeneratorSpace W) y) j = 0 := by
  let coordMap : ExteriorAlgebra K (OddGeneratorSpace W) →ₗ[K] W j.1 :=
    (DirectSum.component K { j : ℕ // 2 ≤ j } (fun idx ↦ W idx.1) j).comp
      (ExteriorAlgebra.ιInv.comp (wedgeDegreeOneLinearProj K (OddGeneratorSpace W)))
  change coordMap y = 0
  rw [oddGenHomogeneousSubmodule_def] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨r, ms, ws, hsum, rfl⟩ := hz
      change (ExteriorAlgebra.ιInv
        (wedgeDegreeOneLinearProj K (OddGeneratorSpace W)
          (ExteriorAlgebra.ιMulti K r
            (fun i ↦ DirectSum.lof K { idx : ℕ // 2 ≤ idx } (fun idx ↦ W idx.1)
              (ms i) (ws i))))) j = 0
      by_cases hr : r = 1
      · subst hr
        simp only [Fin.sum_univ_one] at hsum
        have hm0 : (ms 0).1 = m := by
          have h0 : 2 ≤ (ms 0).1 := (ms 0).2
          omega
        have hms0 : ms 0 = ⟨m, hm⟩ := Subtype.ext hm0
        have hz1 :
            ExteriorAlgebra.ιMulti K 1
                (fun i ↦ DirectSum.lof K { idx : ℕ // 2 ≤ idx } (fun idx ↦ W idx.1)
                  (ms i) (ws i)) =
              ExteriorAlgebra.ι K
                (DirectSum.lof K { idx : ℕ // 2 ≤ idx } (fun idx ↦ W idx.1)
                  (ms 0) (ws 0)) := by
          simp [ExteriorAlgebra.ιMulti_succ_apply]
        have hmem1 :
            ExteriorAlgebra.ι K
                (DirectSum.lof K { idx : ℕ // 2 ≤ idx } (fun idx ↦ W idx.1)
                  (ms 0) (ws 0)) ∈
              ⋀[K]^1 (OddGeneratorSpace W) := by
          rw [ExteriorAlgebra.exteriorPower, pow_one]
          exact LinearMap.mem_range_self _ _
        rw [hz1, wedgeDegreeOneLinearProj_apply]
        rw [DirectSum.decompose_of_mem_same (fun d : ℕ ↦ ⋀[K]^d (OddGeneratorSpace W)) hmem1]
        rw [ExteriorAlgebra.ι_leftInverse, DirectSum.lof_eq_of]
        exact DirectSum.of_eq_of_ne _ _ _ (hms0 ▸ hj)
      · have hmemr :
            ExteriorAlgebra.ιMulti K r
                (fun i ↦ DirectSum.lof K { idx : ℕ // 2 ≤ idx } (fun idx ↦ W idx.1)
                  (ms i) (ws i)) ∈
              ⋀[K]^r (OddGeneratorSpace W) :=
          ExteriorAlgebra.ιMulti_range K r ⟨_, rfl⟩
        rw [wedgeDegreeOneLinearProj_apply]
        rw [DirectSum.decompose_of_mem_ne (fun d : ℕ ↦ ⋀[K]^d (OddGeneratorSpace W)) hmemr hr]
        rw [map_zero, DirectSum.zero_apply]
  | zero =>
      exact map_zero coordMap
  | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, add_zero]
  | smul c y₁ _ ih₁ =>
      rw [map_smul, ih₁, smul_zero]

/-- **Odd-Degree Primitive Isomorphism**: for every `m ≥ 2`, the odd-degree primitive slice
`oddGenPrimitiveSlice K W (2 * m - 1)` is canonically `K`-linearly isomorphic to `W m`
(`\label{thm:borel-ehp-graded-primitives}`). -/
@[expose]
def oddGenPrimitiveSliceOddEquiv
    (K : Type*) [Field K] [CharZero K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] {m : ℕ} (hm : 2 ≤ m) :
    W m ≃ₗ[K] oddGenPrimitiveSlice K W (2 * m - 1) where
  toFun w :=
    ⟨ExteriorAlgebra.ι K
        (DirectSum.lof K { j : ℕ // 2 ≤ j } (fun j ↦ W j.1) ⟨m, hm⟩ w),
      ⟨ι_mem_exteriorPrimitives K (OddGeneratorSpace W) _,
        Submodule.subset_span
          ⟨1, fun _ ↦ ⟨m, hm⟩, fun _ ↦ w, Fin.sum_univ_one _,
            by simp [ExteriorAlgebra.ιMulti_succ_apply]⟩⟩⟩
  map_add' w₁ w₂ := by
    ext
    simp only [map_add]
    rfl
  map_smul' c w := by
    ext
    simp only [map_smul, RingHom.id_apply]
    rfl
  invFun x := (ExteriorAlgebra.ιInv (x : ExteriorAlgebra K (OddGeneratorSpace W))) ⟨m, hm⟩
  left_inv w := by
    dsimp only
    rw [ExteriorAlgebra.ι_leftInverse, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  right_inv x := by
    ext
    dsimp only
    obtain ⟨hprim, hhom⟩ := mem_oddGenPrimitiveSlice.mp x.2
    have hxrange :
        (x : ExteriorAlgebra K (OddGeneratorSpace W)) ∈
          LinearMap.range
            (ExteriorAlgebra.ι K :
              OddGeneratorSpace W →ₗ[K] ExteriorAlgebra K (OddGeneratorSpace W)) := by
      rw [← exteriorPrimitives_eq_range_ι K]
      exact hprim
    have hx1 : (x : ExteriorAlgebra K (OddGeneratorSpace W)) ∈ ⋀[K]^1 (OddGeneratorSpace W) := by
      rwa [ExteriorAlgebra.exteriorPower, pow_one]
    have hproj :
        wedgeDegreeOneLinearProj K (OddGeneratorSpace W)
            (x : ExteriorAlgebra K (OddGeneratorSpace W)) =
          (x : ExteriorAlgebra K (OddGeneratorSpace W)) := by
      rw [wedgeDegreeOneLinearProj_apply]
      exact DirectSum.decompose_of_mem_same _ hx1
    set v : OddGeneratorSpace W :=
      ExteriorAlgebra.ιInv (x : ExteriorAlgebra K (OddGeneratorSpace W))
    have hv_eq :
        DirectSum.lof K { j : ℕ // 2 ≤ j } (fun j ↦ W j.1) ⟨m, hm⟩ (v ⟨m, hm⟩) = v := by
      refine DFinsupp.ext fun j ↦ ?_
      rw [DirectSum.lof_eq_of]
      by_cases hj : j = ⟨m, hm⟩
      · subst hj
        rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hj]
        have hzero := ιInv_proj_coord_eq_zero_of_ne K W hm hj hhom
        rw [hproj] at hzero
        exact hzero.symm
    obtain ⟨u, hu⟩ := hxrange
    have hvu : v = u := by
      dsimp [v]
      rw [← hu, ExteriorAlgebra.ι_leftInverse]
    rw [hv_eq, hvu, hu]

/-- Coercion of `oddGenPrimitiveSliceOddEquiv K W hm w` into the exterior algebra
(`\label{thm:borel-ehp-graded-primitives}`). -/
@[simp]
theorem coe_oddGenPrimitiveSliceOddEquiv
    (K : Type*) [Field K] [CharZero K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] {m : ℕ} (hm : 2 ≤ m) (w : W m) :
    ((oddGenPrimitiveSliceOddEquiv K W hm w : oddGenPrimitiveSlice K W (2 * m - 1)) :
        ExteriorAlgebra K (OddGeneratorSpace W)) =
      ExteriorAlgebra.ι K
        (DirectSum.lof K { j : ℕ // 2 ≤ j } (fun j ↦ W j.1) ⟨m, hm⟩ w) :=
  rfl

/-- When `W m` is finite-dimensional, `oddGenPrimitiveSlice K W (2 * m - 1)` is finite-dimensional
with `Module.finrank` equal to `Module.finrank K (W m)`
(`\label{thm:borel-ehp-graded-primitives}`). -/
theorem finrank_oddGenPrimitiveSlice_odd
    (K : Type*) [Field K] [CharZero K] (W : ℕ → Type*)
    [∀ m, AddCommGroup (W m)] [∀ m, Module K (W m)] {m : ℕ} (hm : 2 ≤ m)
    [FiniteDimensional K (W m)] :
    Module.finrank K (oddGenPrimitiveSlice K W (2 * m - 1)) = Module.finrank K (W m) := by
  have hle : Module.finrank K (oddGenPrimitiveSlice K W (2 * m - 1)) ≤ Module.finrank K (W m) :=
    LinearMap.finrank_le_finrank_of_injective
      (oddGenPrimitiveSliceOddEquiv K W hm).symm.injective
  have hfd : FiniteDimensional K (oddGenPrimitiveSlice K W (2 * m - 1)) :=
    Module.Finite.equiv (oddGenPrimitiveSliceOddEquiv K W hm)
  have hge : Module.finrank K (W m) ≤ Module.finrank K (oddGenPrimitiveSlice K W (2 * m - 1)) :=
    LinearMap.finrank_le_finrank_of_injective (oddGenPrimitiveSliceOddEquiv K W hm).injective
  exact le_antisymm hle hge

private def pairToFin2Linear (R : Type*) [CommRing R] : (R × R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.pi ![LinearMap.fst R R R, LinearMap.snd R R R]

private def bivectorDetLinearForm (R : Type*) [CommRing R] :
    ExteriorAlgebra R (R × R) →ₗ[R] R :=
  ExteriorAlgebra.liftAlternating (R := R) (M := R × R) (N := R) fun i ↦
    if h : i = 2 then
      h ▸ Matrix.detRowAlternating.compLinearMap (pairToFin2Linear R)
    else
      0

private theorem bivectorDetLinearForm_std (R : Type*) [CommRing R] :
    bivectorDetLinearForm R
        (ExteriorAlgebra.ι R ((1 : R), (0 : R)) *
          ExteriorAlgebra.ι R ((0 : R), (1 : R))) = 1 := by
  have hmul :
      ExteriorAlgebra.ι R ((1 : R), (0 : R)) *
          ExteriorAlgebra.ι R ((0 : R), (1 : R)) =
        ExteriorAlgebra.ιMulti R 2 ![((1 : R), (0 : R)), ((0 : R), (1 : R))] := by
    simp [ExteriorAlgebra.ιMulti_succ_apply]
  rw [hmul, bivectorDetLinearForm, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp only [ ↓reduceDIte, AlternatingMap.compLinearMap_apply]
  have hmat :
      (fun i : Fin 2 ↦ pairToFin2Linear R (![((1 : R), (0 : R)), ((0 : R), (1 : R))] i)) =
        (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  change Matrix.detRowAlternating
      (fun i : Fin 2 ↦ pairToFin2Linear R (![((1 : R), (0 : R)), ((0 : R), (1 : R))] i)) = 1
  rw [hmat]
  exact Matrix.det_one

/-- Explicit non-vacuity of even-degree decomposable classes: for `K = ℚ` and `W m = ℚ × ℚ`,
`oddGenHomogeneousSubmodule ℚ (fun _ ↦ ℚ × ℚ) 6` is nonzero (`≠ ⊥`), even though its primitive
slice `oddGenPrimitiveSlice ℚ (fun _ ↦ ℚ × ℚ) 6` is `⊥`
(`\label{thm:borel-ehp-graded-primitives}`). -/
theorem oddGenHomogeneousSubmodule_six_ne_bot :
    oddGenHomogeneousSubmodule ℚ (fun _ : ℕ ↦ ℚ × ℚ) 6 ≠ ⊥ := by
  intro hbot
  let j2 : (ℚ × ℚ) →ₗ[ℚ] OddGeneratorSpace (fun _ : ℕ ↦ ℚ × ℚ) :=
    DirectSum.lof ℚ { m : ℕ // 2 ≤ m } (fun _ ↦ ℚ × ℚ) ⟨2, le_rfl⟩
  let p2 : OddGeneratorSpace (fun _ : ℕ ↦ ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    DirectSum.component ℚ { m : ℕ // 2 ≤ m } (fun _ ↦ ℚ × ℚ) ⟨2, le_rfl⟩
  let w : ExteriorAlgebra ℚ (OddGeneratorSpace (fun _ : ℕ ↦ ℚ × ℚ)) :=
    ExteriorAlgebra.ιMulti ℚ 2 ![j2 (1, 0), j2 (0, 1)]
  have hw_mem : w ∈ oddGenHomogeneousSubmodule ℚ (fun _ : ℕ ↦ ℚ × ℚ) 6 := by
    apply Submodule.subset_span
    refine ⟨2, fun _ ↦ ⟨2, le_rfl⟩, ![(1, 0), (0, 1)], by decide, ?_⟩
    have hfun :
        (fun i : Fin 2 ↦ j2 (![((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))] i)) =
          ![j2 (1, 0), j2 (0, 1)] := by
      funext i
      fin_cases i
      · rfl
      · rfl
    exact congrArg (ExteriorAlgebra.ιMulti ℚ 2) hfun
  rw [hbot, Submodule.mem_bot] at hw_mem
  have hproj :
      bivectorDetLinearForm ℚ (ExteriorAlgebra.map p2 w) = 1 := by
    have hmap :
        ExteriorAlgebra.map p2 w =
          ExteriorAlgebra.ι ℚ ((1 : ℚ), (0 : ℚ)) *
            ExteriorAlgebra.ι ℚ ((0 : ℚ), (1 : ℚ)) := by
      have hcomp :
          p2 ∘ ![j2 (1, 0), j2 (0, 1)] = ![((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))] := by
        funext i
        fin_cases i
        · simp [j2, p2]
        · simp [j2, p2]
      dsimp [w]
      rw [ExteriorAlgebra.map_apply_ιMulti, hcomp]
      simp [ExteriorAlgebra.ιMulti_succ_apply]
    rw [hmap]
    exact bivectorDetLinearForm_std ℚ
  rw [hw_mem, map_zero, map_zero] at hproj
  exact zero_ne_one hproj

end OddGeneratedExterior

/-! ### Part C (cont.): Abelian Group Rationalization & Even-K Finiteness Bridge -/

section RationalizationBridge

/-- For any abelian group `A`, `Subsingleton (ℚ ⊗[ℤ] A)` holds if and only if `A` is a `ℤ`-torsion
module (`\label{thm:borel-ehp-rationalization-finiteness}`). -/
theorem subsingleton_rat_tensor_iff_isTorsion (A : Type*) [AddCommGroup A] :
    Subsingleton (ℚ ⊗[ℤ] A) ↔ Module.IsTorsion ℤ A := by
  constructor
  · intro hsub x
    have hzero : TensorProduct.mk ℤ ℚ A 1 x = TensorProduct.mk ℤ ℚ A 1 0 :=
      Subsingleton.elim _ _
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := ℤ⁰) hzero
    refine ⟨s, ?_⟩
    simpa only [smul_zero] using hs
  · intro htors
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    have hkill : ∀ z : ℚ ⊗[ℤ] A, z = 0 := by
      intro z
      refine TensorProduct.inductionOn z (fun q a ↦ ?_) (fun u v ihu ihv ↦ ?_)
      · obtain ⟨s, hsa⟩ := htors (x := a)
        have hs_int : (s : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
        have hs_rat : ((s : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs_int
        have hq : q = (s : ℤ) • (q / ((s : ℤ) : ℚ)) := by
          rw [zsmul_eq_mul, mul_div_cancel₀ _ hs_rat]
        rw [hq, TensorProduct.smul_tmul, Submonoid.smul_def] at *
        rw [hsa, TensorProduct.tmul_zero]
      · rw [ihu, ihv, add_zero]
    rw [hkill z₁, hkill z₂]

/-- **Abelian Group Rationalization Finiteness Criterion**: for any finitely generated abelian
group `A` (`[Module.Finite ℤ A]`), `Subsingleton (ℚ ⊗[ℤ] A)` holds if and only if `Finite A`
(`\label{thm:borel-ehp-rationalization-finiteness}`). -/
theorem subsingleton_rat_tensor_iff_finite (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    Subsingleton (ℚ ⊗[ℤ] A) ↔ Finite A := by
  rw [subsingleton_rat_tensor_iff_isTorsion]
  constructor
  · intro htors
    exact Module.finite_of_fg_torsion A htors
  · intro hfin x
    obtain ⟨m, n, hmn, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (k : ℤ) • x)
    have hsub : ((m : ℤ) - (n : ℤ)) • x = 0 := by
      rw [sub_smul, heq, sub_self]
    have hne : (m : ℤ) - (n : ℤ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
    exact ⟨⟨(m : ℤ) - (n : ℤ), mem_nonZeroDivisors_of_ne_zero hne⟩, hsub⟩

/-- Any finitely generated abelian group `A` whose rationalization `ℚ ⊗[ℤ] A` embeds `ℚ`-linearly
into a subsingleton `ℚ`-vector space `P` is finite
(`\label{thm:borel-ehp-rationalization-finiteness}`). -/
theorem finite_of_injective_rat_tensor_linearMap
    {A P : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    [AddCommGroup P] [Module ℚ P] [Subsingleton P]
    (f : (ℚ ⊗[ℤ] A) →ₗ[ℚ] P) (hf : Function.Injective f) :
    Finite A := by
  have hsub : Subsingleton (ℚ ⊗[ℤ] A) := hf.subsingleton
  exact (subsingleton_rat_tensor_iff_finite A).mp hsub

/-- **Even Algebraic `K`-Group Torsion Bridge**: any finitely generated abelian group `A` admitting
an injective `ℚ`-linear Hurewicz map into `oddGenPrimitiveSlice ℚ W (2 * k)` is finite
(`\label{thm:borel-ehp-rationalization-finiteness}`). -/
theorem finite_of_injective_rat_hurewicz_even
    {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (W : ℕ → Type*) [∀ m, AddCommGroup (W m)] [∀ m, Module ℚ (W m)]
    (k : ℕ) (hurewicz : (ℚ ⊗[ℤ] A) →ₗ[ℚ] oddGenPrimitiveSlice ℚ W (2 * k))
    (hinj : Function.Injective hurewicz) :
    Finite A :=
  finite_of_injective_rat_tensor_linearMap hurewicz hinj

/-- **Odd Algebraic `K`-Group Rational Rank Bridge**: if `ℚ ⊗[ℤ] A` is `ℚ`-linearly isomorphic to
`oddGenPrimitiveSlice ℚ W (2 * m - 1)` for `2 ≤ m` with `FiniteDimensional ℚ (W m)`, then
`Module.finrank ℚ (ℚ ⊗[ℤ] A) = Module.finrank ℚ (W m)`
(`\label{thm:borel-ehp-rationalization-finiteness}`). -/
theorem finrank_rat_tensor_of_equiv_oddGenPrimitiveSlice
    {A : Type*} [AddCommGroup A]
    (W : ℕ → Type*) [∀ m, AddCommGroup (W m)] [∀ m, Module ℚ (W m)]
    {m : ℕ} (hm : 2 ≤ m) [FiniteDimensional ℚ (W m)]
    (hurewiczEquiv : (ℚ ⊗[ℤ] A) ≃ₗ[ℚ] oddGenPrimitiveSlice ℚ W (2 * m - 1)) :
    Module.finrank ℚ (ℚ ⊗[ℤ] A) = Module.finrank ℚ (W m) :=
  hurewiczEquiv.finrank_eq.trans (finrank_oddGenPrimitiveSlice_odd ℚ W hm)

end RationalizationBridge

/-! ### Part D: Sharpness of Characteristic Zero and Finite Generation -/

section SharpnessCounterexamples

/-- Over `ZMod 2`, `1` is not in `exteriorPrimitives (ZMod 2) (ZMod 2)`
(`\label{prop:borel-ehp-sharpness}`). -/
theorem one_notMem_exteriorPrimitives_zmod2 :
    (1 : ExteriorAlgebra (ZMod 2) (ZMod 2)) ∉ exteriorPrimitives (ZMod 2) (ZMod 2) :=
  one_notMem_exteriorPrimitives (ZMod 2) (ZMod 2)

/-- Over `ZMod 2`, `1` is not in `LinearMap.range (ExteriorAlgebra.ι (ZMod 2))`
(`\label{prop:borel-ehp-sharpness}`). -/
theorem one_notMem_range_ι_zmod2 :
    (1 : ExteriorAlgebra (ZMod 2) (ZMod 2)) ∉
      LinearMap.range
        (ExteriorAlgebra.ι (ZMod 2) : ZMod 2 →ₗ[ZMod 2] ExteriorAlgebra (ZMod 2) (ZMod 2)) := by
  rintro ⟨v, hv⟩
  exact ExteriorAlgebra.ι_ne_one v hv

/-- Over `ZMod 2`, the degree-`2` bivector `ι (1, 0) * ι (0, 1)` on `ZMod 2 × ZMod 2` belongs to
`exteriorAdamsEigenspace (ZMod 2) (ZMod 2 × ZMod 2)` because `(2 : ZMod 2) = 0`
(`\label{prop:borel-ehp-sharpness}`). -/
theorem bivector_mem_exteriorAdamsEigenspace_zmod2 :
    ExteriorAlgebra.ι (ZMod 2) ((1 : ZMod 2), (0 : ZMod 2)) *
        ExteriorAlgebra.ι (ZMod 2) ((0 : ZMod 2), (1 : ZMod 2)) ∈
      exteriorAdamsEigenspace (ZMod 2) (ZMod 2 × ZMod 2) := by
  rw [mem_exteriorAdamsEigenspace]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hmem2 :
      ExteriorAlgebra.ι (ZMod 2) ((1 : ZMod 2), (0 : ZMod 2)) *
          ExteriorAlgebra.ι (ZMod 2) ((0 : ZMod 2), (1 : ZMod 2)) ∈
        ⋀[ZMod 2]^2 (ZMod 2 × ZMod 2) := by
    have hmul :
        ExteriorAlgebra.ι (ZMod 2) ((1 : ZMod 2), (0 : ZMod 2)) *
            ExteriorAlgebra.ι (ZMod 2) ((0 : ZMod 2), (1 : ZMod 2)) =
          ExteriorAlgebra.ιMulti (ZMod 2) 2
            ![((1 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 2), (1 : ZMod 2))] := by
      simp [ExteriorAlgebra.ιMulti_succ_apply]
    rw [hmul]
    exact ExteriorAlgebra.ιMulti_range (ZMod 2) 2 ⟨_, rfl⟩
  rw [exteriorAdamsDoubling_def]
  rw [map_smul_id_eq_pow_smul_of_mem_exteriorPower (ZMod 2) (ZMod 2 × ZMod 2) (2 : ZMod 2) 2 hmem2]
  rw [h2]
  simp

/-- Over `ZMod 2`, the degree-`2` bivector `ι (1, 0) * ι (0, 1)` on `ZMod 2 × ZMod 2` does not
belong to `LinearMap.range (ExteriorAlgebra.ι (ZMod 2))` (`\label{prop:borel-ehp-sharpness}`). -/
theorem bivector_notMem_range_ι_zmod2 :
    ExteriorAlgebra.ι (ZMod 2) ((1 : ZMod 2), (0 : ZMod 2)) *
        ExteriorAlgebra.ι (ZMod 2) ((0 : ZMod 2), (1 : ZMod 2)) ∉
      LinearMap.range
        (ExteriorAlgebra.ι (ZMod 2) :
          (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ExteriorAlgebra (ZMod 2) (ZMod 2 × ZMod 2)) := by
  rintro ⟨v, hv⟩
  have hlhs : bivectorDetLinearForm (ZMod 2) (ExteriorAlgebra.ι (ZMod 2) v) = 0 := by
    simp [bivectorDetLinearForm]
  have hrhs :
      bivectorDetLinearForm (ZMod 2)
          (ExteriorAlgebra.ι (ZMod 2) ((1 : ZMod 2), (0 : ZMod 2)) *
            ExteriorAlgebra.ι (ZMod 2) ((0 : ZMod 2), (1 : ZMod 2))) = 1 :=
    bivectorDetLinearForm_std (ZMod 2)
  rw [hv] at hlhs
  exact one_ne_zero (hrhs.symm.trans hlhs)

/-- **Characteristic-Two Sharpness of Adams Doubling**: over `K = ZMod 2` and
`V = ZMod 2 × ZMod 2`, `exteriorAdamsEigenspace K V ≠ LinearMap.range (ExteriorAlgebra.ι K)`,
proving that `[CharZero K]` is strictly necessary in `exteriorAdamsEigenspace_eq_range_ι`
(`\label{prop:borel-ehp-sharpness}`). -/
theorem exteriorAdamsEigenspace_ne_range_ι_zmod2 :
    exteriorAdamsEigenspace (ZMod 2) (ZMod 2 × ZMod 2) ≠
      LinearMap.range
        (ExteriorAlgebra.ι (ZMod 2) :
          (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ExteriorAlgebra (ZMod 2) (ZMod 2 × ZMod 2)) := by
  intro heq
  have hmem := bivector_mem_exteriorAdamsEigenspace_zmod2
  rw [heq] at hmem
  exact bivector_notMem_range_ι_zmod2 hmem

/-- **Infinite Torsion Abelian Group Sharpness (Vanishing Rationalization)**: for the infinitely
generated `2`-torsion group `ℕ →₀ ZMod 2`, `Subsingleton (ℚ ⊗[ℤ] (ℕ →₀ ZMod 2))` holds
(`\label{prop:borel-ehp-sharpness}`). -/
theorem subsingleton_rat_tensor_finsupp_zmod2 :
    Subsingleton (ℚ ⊗[ℤ] (ℕ →₀ ZMod 2)) := by
  rw [subsingleton_rat_tensor_iff_isTorsion]
  intro f
  refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
  ext n
  change ((2 : ℤ) • f) n = 0
  rw [Finsupp.smul_apply, two_smul]
  exact CharTwo.add_self_eq_zero (f n)

/-- **Infinite Torsion Abelian Group Sharpness (Failure of Finiteness)**: `ℕ →₀ ZMod 2` is not
finite, proving that `[Module.Finite ℤ A]` is strictly necessary in
`subsingleton_rat_tensor_iff_finite` (`\label{prop:borel-ehp-rationalization-finiteness}`,
`\label{prop:borel-ehp-sharpness}`). -/
theorem not_finite_finsupp_zmod2 :
    ¬ Finite (ℕ →₀ ZMod 2) := by
  intro hfin
  have hinj : Function.Injective (fun n : ℕ ↦ Finsupp.single n (1 : ZMod 2)) := by
    intro a b hab
    by_contra hne
    have hval : (Finsupp.single a (1 : ZMod 2)) a = (Finsupp.single b (1 : ZMod 2)) a :=
      congrArg (fun f : ℕ →₀ ZMod 2 ↦ f a) hab
    simp [hne] at hval
  let _instFin : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite (ℕ)

end SharpnessCounterexamples

end PaperLib.NumberTheory.Iwasawa.BorelRegulator.ExteriorHopfPrimitives
