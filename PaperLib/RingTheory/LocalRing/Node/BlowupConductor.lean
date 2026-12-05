/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.EtaleOrder.Conductor
public import PaperLib.RingTheory.Henselization.Normal.Basic
public import PaperLib.RingTheory.Henselization.Normal.Unibranch
public import PaperLib.RingTheory.Henselization.Normal.Witness
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.RingTheory.LocalRing.Hessian
public import TauCeti.RingTheory.LocalRing.QuadraticDoubleRoot
public import TauCeti.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.Node.ExceptionalFiber
public import TauCeti.RingTheory.RegularLocalRing.StrictHenselization
public import TauCeti.RingTheory.StrictHenselization.Quotient

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.LocalRing.Coordinates
import TauCeti.RingTheory.LocalRing.Etale
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-!
# Blowup Conductors, Henselian Morse Splitting, and the Unibranch Dichotomy of Nodes

For a local ring $(A, \mathfrak{m})$ with normalized quadratic nodal presentation $(x, y, a, b)$,
this module proves: (1) injectivity of $A \to B = A[\mathfrak{m}/x]$, $\kappa \simeq_A B / A$ of
length $1$, exact conductors $\mathfrak{c}_{B/A} = \mathfrak{m}$ and $\mathfrak{C}_{B/A} =
\mathfrak{m} B = x B = \iota(\mathfrak{m})$, quotient isomorphisms to $\kappa \otimes_A B$ and
$\kappa[W]/(W^2 + \bar{b} W + \bar{a})$, and Gorenstein colengths $2$ and $1$; (2)
characteristic-free Henselian Morse splitting of binary quadratic forms, its regular-local converse,
and strict Henselization splitting; (3) discrete valuation ring normalization and the unibranch
dichotomy at unsplit nodes, witnessed on `PaperLib.IsLocalRing.CircleNodeLocalRing`.

## Main declarations

* `PaperLib.Ideal.algebraMap_affineBlowup_injective`,
  `PaperLib.IsLocalRing.smul_divBy_mem_range_iff`,
  `PaperLib.IsLocalRing.residueFieldEquivBlowupQuotient`,
  `PaperLib.IsLocalRing.length_blowupQuotient`,
  `PaperLib.IsLocalRing.conductor_affineBlowup`,
  `PaperLib.IsLocalRing.conductorIdeal_bot_affineBlowup`,
  `PaperLib.IsLocalRing.quotientConductorIdealEquivTensorAffineBlowup`,
  `PaperLib.IsLocalRing.adjoinRootEquivQuotientConductorIdealAffineBlowup`,
  `PaperLib.IsLocalRing.length_quotient_conductorIdeal_affineBlowup`,
  `PaperLib.IsLocalRing.length_range_quotient_conductorIdeal`
* `PaperLib.HenselianLocalRing.exists_span_pair_eq_and_mul_eq_quadratic`,
  `PaperLib.IsRegularLocalRing.exists_quadratic_root_of_maximalIdeal_eq_span_pair_of_eq_mul`,
  `PaperLib.HenselianLocalRing.exists_maximalIdeal_eq_span_pair_and_eq_mul_iff`,
  `PaperLib.StrictHenselization.exists_maximalIdeal_eq_span_pair_and_algebraMap_eq_mul`,
  `PaperLib.StrictHenselization.quotientQuadraticAlgEquiv`
* `PaperLib.IsLocalRing.isDiscreteValuationRing_affineBlowup_of_irreducible`,
  `PaperLib.IsLocalRing.isIntegralClosure_affineBlowup_fractionRing_of_irreducible`,
  `PaperLib.IsLocalRing.isUnibranch_of_nodal_of_irreducible`,
  `PaperLib.IsLocalRing.not_isGeometricallyUnibranch_of_nodal_of_irreducible`,
  `PaperLib.IsLocalRing.CircleNodeLocalRing`,
  `PaperLib.IsLocalRing.isUnibranch_circleNodeLocalRing`,
  `PaperLib.IsLocalRing.isDomain_henselization_circleNodeLocalRing`,
  `PaperLib.IsLocalRing.not_isGeometricallyUnibranch_circleNodeLocalRing`,
  `PaperLib.IsLocalRing.not_isIntegrallyClosed_circleNodeLocalRing`
-/

public section
noncomputable section
open IsLocalRing Polynomial TensorProduct TauCeti TauCeti.Localization

namespace PaperLib

/-! ### 1. Local blowup $\delta$-quotient, conductors, and Gorenstein colength -/
namespace Ideal
section BlowupGeneral
variable {A : Type*} [CommRing A] {x : A} (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away x S]
/-- If $x \in A$ is a nonzerodivisor, $A \to I.\mathrm{affineBlowup}\;x\;S$ is injective. -/
theorem algebraMap_affineBlowup_injective (I : Ideal A) (hx : x ∈ nonZeroDivisors A) :
    Function.Injective (algebraMap A (I.affineBlowup x S)) := fun _ _ hr ↦
  IsLocalization.injective S (Submonoid.powers_le.mpr hx) (congrArg Subtype.val hr)

/-- In $I.\mathrm{affineBlowup}\;x\;S$, the canonical image of $x$ is a nonzerodivisor. -/
theorem algebraMap_mem_nonZeroDivisors_affineBlowup (I : Ideal A) :
    algebraMap A (I.affineBlowup x S) x ∈ nonZeroDivisors (I.affineBlowup x S) :=
  mem_nonZeroDivisors_iff_left.mpr fun _ hz ↦
    (Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := x) (S := S)).left
      (hz.trans (mul_zero _).symm)
end BlowupGeneral
end Ideal

namespace IsLocalRing
section BlowupSlope
variable {A : Type*} [CommRing A] [IsLocalRing A] {x y : A}
  (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S]
private abbrev BlowupAlg := (maximalIdeal A).affineBlowup x S

private def blowupSlope (hm : maximalIdeal A = Ideal.span {x, y}) : BlowupAlg (x := x) S :=
  ⟨divBy y x, Ideal.divBy_mem_affineBlowup (hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x rfl))⟩

private theorem smul_blowupSlope_x (hm : maximalIdeal A = Ideal.span {x, y}) :
    x • blowupSlope S hm = algebraMap A (BlowupAlg (x := x) S) y :=
  Subtype.ext (by simp [blowupSlope, Algebra.smul_def])

private def blowupQuotientLinearMap (hm : maximalIdeal A = Ideal.span {x, y}) :
    A →ₗ[A] (BlowupAlg (x := x) S ⧸ (1 : Submodule A (BlowupAlg (x := x) S))) where
  toFun r := Submodule.Quotient.mk (r • blowupSlope S hm)
  map_add' _ _ := by rw [add_smul, Submodule.Quotient.mk_add]
  map_smul' _ _ := by rw [smul_eq_mul, mul_smul, Submodule.Quotient.mk_smul, RingHom.id_apply]

/-- The extended maximal ideal $\mathfrak{m} B$ in $B = A[\mathfrak{m} / x]$ is generated by $x$. -/
theorem map_maximalIdeal_affineBlowup_eq_span_singleton (hm : maximalIdeal A = Ideal.span {x, y}) :
    (maximalIdeal A).map (algebraMap A ((maximalIdeal A).affineBlowup x S)) =
      Ideal.span {algebraMap A ((maximalIdeal A).affineBlowup x S) x} :=
  Ideal.map_algebraMap_affineBlowup (S := S) (hm ▸ Ideal.subset_span (Set.mem_insert x {y}))

private theorem length_residueField_self : Module.length A (ResidueField A) = 1 := by
  rw [Module.length_eq_of_surjective (M := ResidueField A) (residue_surjective (R := A)),
    Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]
end BlowupSlope

section BlowupConductor
variable {A : Type*} [CommRing A] [IsLocalRing A] {x y a b : A}
  (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S]
  (hm : maximalIdeal A = Ideal.span {x, y}) (hrel : a * x ^ 2 + b * x * y + y ^ 2 = 0)
include hm hrel
private theorem smul_blowupSlope_y :
    y • blowupSlope S hm = algebraMap A (BlowupAlg (x := x) S) (-(a * x + b * y)) := by
  ext; apply (IsLocalization.Away.algebraMap_isUnit (S := S) x).mul_left_cancel
  have hmap := congrArg (algebraMap A S) hrel
  simp only [map_add, map_mul, map_pow, map_zero] at hmap
  have hL : ((y • blowupSlope S hm : BlowupAlg (x := x) S) : S) = algebraMap A S y * divBy y x := by
    simp [blowupSlope, Algebra.smul_def]
  have hR : ((algebraMap A (BlowupAlg (x := x) S) (-(a * x + b * y)) : BlowupAlg (x := x) S) : S) =
      -(algebraMap A S a * algebraMap A S x + algebraMap A S b * algebraMap A S y) := by simp
  rw [hL, hR]; linear_combination algebraMap A S y * algebraMap_mul_divBy (S := S) y x + hmap

private theorem blowup_decomp (z : BlowupAlg (x := x) S) :
    ∃ p q : A, z = algebraMap A _ p + q • blowupSlope S hm := by
  have hz : (z : S) ∈ Subalgebra.toSubmodule ((maximalIdeal A).affineBlowup x S) := z.2
  rw [toSubmodule_affineBlowup_eq_span (S := S) hm hrel, Submodule.mem_span_pair] at hz
  obtain ⟨p, q, hpq⟩ := hz
  exact ⟨p, q, Subtype.ext (by simpa [blowupSlope, Algebra.smul_def] using hpq.symm)⟩

/-- In $B = A[\mathfrak{m} / x]$, $r \cdot (y / x) \in (1 : \mathrm{Submodule}\;A\;B)$ iff
$r \in \mathfrak{m}$. -/
theorem smul_divBy_mem_range_iff (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) (r : A) :
    r • (⟨divBy y x, Ideal.divBy_mem_affineBlowup
      (hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x rfl))⟩ : (maximalIdeal A).affineBlowup x S) ∈
      (1 : Submodule A ((maximalIdeal A).affineBlowup x S)) ↔ r ∈ maximalIdeal A := by
  change r • blowupSlope S hm ∈ (1 : Submodule A _) ↔ r ∈ maximalIdeal A
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hr ↦ ?_⟩
  · have hval : algebraMap A S c = algebraMap A S r * divBy y x := by
      simpa [blowupSlope, Algebra.smul_def] using congrArg Subtype.val hc
    have hry : r * y = c * x := IsLocalization.injective S (Submonoid.powers_le.mpr hx) <| by
      rw [map_mul, ← algebraMap_mul_divBy (S := S) y x, mul_left_comm, ← hval, map_mul, mul_comm]
    by_contra hr_not; let ru : Aˣ := (notMem_maximalIdeal.mp hr_not).unit
    have hru : (ru⁻¹ : Aˣ) * r = 1 := ru.inv_val
    exact hprin ⟨x, hm.trans (Set.pair_comm x y ▸ Submodule.span_insert_eq_span
      (Ideal.mem_span_singleton'.mpr
        ⟨(ru⁻¹ : Aˣ) * c, by linear_combination y * hru - (ru⁻¹ : Aˣ) * hry⟩))⟩
  · obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp (hm ▸ hr)
    rw [add_smul, mul_smul, smul_blowupSlope_x S hm, mul_smul, smul_blowupSlope_y S hm hrel]
    exact add_mem (Submodule.mem_one.mpr ⟨u * y, by simp [Algebra.smul_def]⟩)
      (Submodule.mem_one.mpr ⟨v * -(a * x + b * y), by simp [Algebra.smul_def]⟩)

private theorem blowupQuotientLinearMap_surjective :
    Function.Surjective (blowupQuotientLinearMap (y := y) S hm) := fun q ↦ by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨p, r, rfl⟩ := blowup_decomp S hm hrel z
  exact ⟨r, by rw [Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_one.mpr ⟨p, rfl⟩), zero_add]; rfl⟩

/-- Canonical $A$-linear isomorphism $\kappa = A / \mathfrak{m} \xrightarrow{\sim} B / A$. -/
def residueFieldEquivBlowupQuotient (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    ResidueField A ≃ₗ[A] ((maximalIdeal A).affineBlowup x S ⧸
      (1 : Submodule A ((maximalIdeal A).affineBlowup x S))) :=
  (Submodule.quotEquivOfEq (maximalIdeal A) _
    (Ideal.ext fun r ↦ (Submodule.Quotient.mk_eq_zero _).trans
      (smul_divBy_mem_range_iff S hm hrel hx hprin r)).symm).trans
    ((blowupQuotientLinearMap S hm).quotKerEquivOfSurjective
      (blowupQuotientLinearMap_surjective S hm hrel))

/-- Forward action of `residueFieldEquivBlowupQuotient` on the residue class of `r`. -/
@[simp, grind =]
theorem residueFieldEquivBlowupQuotient_residue (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) (r : A) :
    residueFieldEquivBlowupQuotient S hm hrel hx hprin (residue A r) =
      Submodule.Quotient.mk (r • ⟨divBy y x, Ideal.divBy_mem_affineBlowup
        (hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x rfl))⟩) := by rfl

/-- Inverse action of `residueFieldEquivBlowupQuotient` on the class of `r • (y / x)`. -/
@[simp, grind =]
theorem residueFieldEquivBlowupQuotient_symm_mk (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) (r : A) :
    (residueFieldEquivBlowupQuotient S hm hrel hx hprin).symm
      (Submodule.Quotient.mk ⟨r • divBy y x, Subalgebra.smul_mem _ (Ideal.divBy_mem_affineBlowup
        (hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x rfl))) r⟩) = residue A r :=
  (residueFieldEquivBlowupQuotient S hm hrel hx hprin).symm_apply_eq.mpr
    (residueFieldEquivBlowupQuotient_residue S hm hrel hx hprin r).symm

/-- The $\delta$-quotient $B / A$ of $B = A[\mathfrak{m} / x]$ has length $1$ over $A$. -/
theorem length_blowupQuotient (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    Module.length A ((maximalIdeal A).affineBlowup x S ⧸
      (1 : Submodule A ((maximalIdeal A).affineBlowup x S))) = 1 :=
  (residueFieldEquivBlowupQuotient S hm hrel hx hprin).symm.length_eq.trans length_residueField_self

/-- The base conductor `TauCeti.Algebra.conductor A B` equals $\mathfrak{m}$. -/
theorem conductor_affineBlowup (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    TauCeti.Algebra.conductor A ((maximalIdeal A).affineBlowup x S) = maximalIdeal A := by
  rw [TauCeti.Algebra.conductor_eq_annihilator,
    ← (residueFieldEquivBlowupQuotient S hm hrel hx hprin).annihilator_eq]
  refine Ideal.ext fun r ↦ Module.mem_annihilator.trans ⟨fun hr ↦ ?_, fun hr κ ↦ ?_⟩
  · simpa [Algebra.smul_def] using hr 1
  · obtain ⟨s, rfl⟩ := residue_surjective κ
    rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff r).mpr hr, zero_mul]

private theorem coe_map_maximalIdeal_affineBlowup_eq_image :
    (((maximalIdeal A).map (algebraMap A (BlowupAlg (x := x) S)) :
        Ideal (BlowupAlg (x := x) S)) : Set (BlowupAlg (x := x) S)) =
      algebraMap A (BlowupAlg (x := x) S) '' (maximalIdeal A : Set A) := by
  ext z; simp only [SetLike.mem_coe, Set.mem_image]
  refine ⟨fun hz ↦ ?_, fun ⟨m, hmA, hm_eq⟩ ↦ hm_eq ▸ Ideal.mem_map_of_mem _ hmA⟩
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp
    (map_maximalIdeal_affineBlowup_eq_span_singleton S hm ▸ hz)
  obtain ⟨p, q, rfl⟩ := blowup_decomp S hm hrel w
  refine ⟨p * x + q * y, hm ▸ add_mem
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert x {y})))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem x rfl))), ?_⟩
  rw [add_mul, ← map_mul, mul_comm (q • blowupSlope S hm), ← Algebra.smul_def,
    smul_comm, smul_blowupSlope_x S hm, Algebra.smul_def, ← map_mul, ← map_add]

/-- The extension conductor `(⊥ : Subalgebra A B).conductorIdeal` equals $\mathfrak{m} B$. -/
theorem conductorIdeal_bot_affineBlowup (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    (⊥ : Subalgebra A ((maximalIdeal A).affineBlowup x S)).conductorIdeal =
      (maximalIdeal A).map (algebraMap A ((maximalIdeal A).affineBlowup x S)) := by
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp (by simpa using Subalgebra.mem_conductorIdeal_iff.mp hz 1)
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp
      (Subalgebra.mem_conductorIdeal_iff.mp hz (blowupSlope S hm))
    exact Ideal.mem_map_of_mem _ ((smul_divBy_mem_range_iff S hm hrel hx hprin r).mp
      (Submodule.mem_one.mpr ⟨c, by simpa [blowupSlope, Algebra.smul_def] using hc⟩))
  · rw [Subalgebra.le_conductorIdeal_iff, coe_map_maximalIdeal_affineBlowup_eq_image S hm hrel]
    rintro _ ⟨m, -, rfl⟩; exact Subalgebra.algebraMap_mem _ m

/-- As subsets of $B = A[\mathfrak{m} / x]$, `(⊥ : Subalgebra A B).conductorIdeal` equals
$\iota(\mathfrak{m})$. -/
theorem coe_conductorIdeal_bot_affineBlowup (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    (((⊥ : Subalgebra A ((maximalIdeal A).affineBlowup x S)).conductorIdeal :
        Ideal ((maximalIdeal A).affineBlowup x S)) : Set ((maximalIdeal A).affineBlowup x S)) =
      algebraMap A ((maximalIdeal A).affineBlowup x S) '' (maximalIdeal A : Set A) :=
  conductorIdeal_bot_affineBlowup S hm hrel hx hprin ▸
    coe_map_maximalIdeal_affineBlowup_eq_image S hm hrel

/-- Canonical $A$-algebra isomorphism $B / \mathfrak{C}_{B/A} \simeq_A \kappa \otimes_A B$. -/
@[expose]
def quotientConductorIdealEquivTensorAffineBlowup (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    ((maximalIdeal A).affineBlowup x S ⧸
      (⊥ : Subalgebra A ((maximalIdeal A).affineBlowup x S)).conductorIdeal) ≃ₐ[A]
      ResidueField A ⊗[A] (maximalIdeal A).affineBlowup x S :=
  (Ideal.quotientEquivAlgOfEq A (conductorIdeal_bot_affineBlowup S hm hrel hx hprin)).trans
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor _ (maximalIdeal A)).restrictScalars A)

/-- Definitional characterization of
`PaperLib.IsLocalRing.quotientConductorIdealEquivTensorAffineBlowup`. -/
theorem quotientConductorIdealEquivTensorAffineBlowup_def (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    quotientConductorIdealEquivTensorAffineBlowup S hm hrel hx hprin =
      (Ideal.quotientEquivAlgOfEq A (conductorIdeal_bot_affineBlowup S hm hrel hx hprin)).trans
        ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor _ (maximalIdeal A)).restrictScalars
          A) := rfl

/-- Forward action of `quotientConductorIdealEquivTensorAffineBlowup` on a quotient class. -/
@[simp, grind =]
theorem quotientConductorIdealEquivTensorAffineBlowup_mk (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) (z : (maximalIdeal A).affineBlowup x S) :
    quotientConductorIdealEquivTensorAffineBlowup S hm hrel hx hprin (Ideal.Quotient.mk _ z) =
      1 ⊗ₜ[A] z := by rfl

/-- Inverse action of `quotientConductorIdealEquivTensorAffineBlowup` on a pure tensor. -/
@[simp, grind =]
theorem quotientConductorIdealEquivTensorAffineBlowup_symm_tmul (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) (r : A) (z : (maximalIdeal A).affineBlowup x S) :
    (quotientConductorIdealEquivTensorAffineBlowup S hm hrel hx hprin).symm (residue A r ⊗ₜ[A] z) =
      Ideal.Quotient.mk _ (r • z) := by
  refine (quotientConductorIdealEquivTensorAffineBlowup S hm hrel hx hprin).symm_apply_eq.mpr ?_
  rw [Algebra.smul_def, map_mul (Ideal.Quotient.mk _), map_mul, Ideal.Quotient.mk_algebraMap,
    AlgEquiv.commutes, quotientConductorIdealEquivTensorAffineBlowup_mk,
    Algebra.TensorProduct.algebraMap_apply, ResidueField.algebraMap_eq,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Canonical $\kappa$-algebra isomorphism
$\kappa[W] / (W^2 + \bar{b} W + \bar{a}) \xrightarrow{\sim} B / \mathfrak{C}_{B/A}$. -/
def adjoinRootEquivQuotientConductorIdealAffineBlowup (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    let _ : Algebra (ResidueField A) ((maximalIdeal A).affineBlowup x S ⧸
        (⊥ : Subalgebra A ((maximalIdeal A).affineBlowup x S)).conductorIdeal) :=
      Ideal.Quotient.algebraQuotientOfLEComap
        (conductorIdeal_bot_affineBlowup S hm hrel hx hprin ▸ Ideal.le_comap_map)
    AdjoinRoot (X ^ 2 + C (residue A b) * X + C (residue A a)) ≃ₐ[ResidueField A]
      ((maximalIdeal A).affineBlowup x S ⧸
        (⊥ : Subalgebra A ((maximalIdeal A).affineBlowup x S)).conductorIdeal) :=
  let _ : Algebra (ResidueField A) (BlowupAlg (x := x) S ⧸
      (⊥ : Subalgebra A (BlowupAlg (x := x) S)).conductorIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap
      (conductorIdeal_bot_affineBlowup S hm hrel hx hprin ▸ Ideal.le_comap_map)
  let eqQ := quotientConductorIdealEquivTensorAffineBlowup S hm hrel hx hprin
  (adjoinRootEquivTensorAffineBlowup (S := S) hm hrel hx hprin).trans <|
    AlgEquiv.ofRingEquiv (f := eqQ.symm.toRingEquiv) fun r ↦ by
      obtain ⟨r, rfl⟩ := residue_surjective r
      change eqQ.symm (residue A r ⊗ₜ[A] 1) = Ideal.Quotient.mk _ (algebraMap A _ r)
      rw [quotientConductorIdealEquivTensorAffineBlowup_symm_tmul, Algebra.smul_def, mul_one]

/-- `adjoinRootEquivQuotientConductorIdealAffineBlowup` sends the adjoined root to `[y / x]`. -/
@[simp]
theorem adjoinRootEquivQuotientConductorIdealAffineBlowup_root (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    let _ : Algebra (ResidueField A) ((maximalIdeal A).affineBlowup x S ⧸
        (⊥ : Subalgebra A ((maximalIdeal A).affineBlowup x S)).conductorIdeal) :=
      Ideal.Quotient.algebraQuotientOfLEComap
        (conductorIdeal_bot_affineBlowup S hm hrel hx hprin ▸ Ideal.le_comap_map)
    adjoinRootEquivQuotientConductorIdealAffineBlowup S hm hrel hx hprin (AdjoinRoot.root _) =
      Ideal.Quotient.mk _ ⟨divBy y x, Ideal.divBy_mem_affineBlowup
        (hm ▸ Ideal.subset_span (Set.mem_insert_of_mem x rfl))⟩ := by
  intro _; apply (quotientConductorIdealEquivTensorAffineBlowup S hm hrel hx hprin).injective
  change (quotientConductorIdealEquivTensorAffineBlowup S hm hrel hx hprin)
    ((quotientConductorIdealEquivTensorAffineBlowup S hm hrel hx hprin).symm
      (adjoinRootEquivTensorAffineBlowup (S := S) hm hrel hx hprin (AdjoinRoot.root _))) = _
  rw [AlgEquiv.apply_symm_apply, adjoinRootEquivTensorAffineBlowup_root]; rfl

/-- The extension-conductor quotient $B / \mathfrak{C}_{B/A}$ has length $2$ over $A$. -/
theorem length_quotient_conductorIdeal_affineBlowup (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    Module.length A ((maximalIdeal A).affineBlowup x S ⧸
      (⊥ : Subalgebra A ((maximalIdeal A).affineBlowup x S)).conductorIdeal) = 2 := by
  have := finite_affineBlowup (S := S) hm hrel
  rw [(quotientConductorIdealEquivTensorAffineBlowup S hm hrel hx hprin).toLinearEquiv.length_eq,
    Module.length_eq_of_surjective (residue_surjective (R := A)),
    Module.length_eq_finrank, finrank_tensor_affineBlowup hm hrel hx hprin, Nat.cast_ofNat]

/-- Gorenstein colength symmetry: $\mathrm{length}_A(B / \mathfrak{C}_{B/A}) =
2\,\mathrm{length}_A(B / A)$. -/
theorem length_quotient_conductorIdeal_eq_two_mul_length_blowupQuotient
    (hx : x ∈ nonZeroDivisors A) (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    Module.length A ((maximalIdeal A).affineBlowup x S ⧸
        (⊥ : Subalgebra A ((maximalIdeal A).affineBlowup x S)).conductorIdeal) =
      2 * Module.length A ((maximalIdeal A).affineBlowup x S ⧸
        (1 : Submodule A ((maximalIdeal A).affineBlowup x S))) := by
  rw [length_quotient_conductorIdeal_affineBlowup S hm hrel hx hprin,
    length_blowupQuotient S hm hrel hx hprin, mul_one]

/-- The quotient $\mathrm{im}(\iota) / \mathfrak{C}_{B/A}$ of `(1 : Submodule A B)` by the
extension conductor ideal in $B = A[\mathfrak{m} / x]$ has length $1$ over $A$. -/
theorem length_range_quotient_conductorIdeal (hx : x ∈ nonZeroDivisors A)
    (hprin : ¬ (maximalIdeal A).IsPrincipal) :
    Module.length A ((1 : Submodule A ((maximalIdeal A).affineBlowup x S)) ⧸
      ((⊥ : Subalgebra A ((maximalIdeal A).affineBlowup x S)).conductorIdeal.restrictScalars
        A).comap (1 : Submodule A ((maximalIdeal A).affineBlowup x S)).subtype) = 1 := by
  let B := BlowupAlg (x := x) S
  have hinj := Ideal.algebraMap_affineBlowup_injective S (maximalIdeal A) hx
  let ef : A ≃ₗ[A] (1 : Submodule A B) := LinearEquiv.ofBijective
    ((Algebra.linearMap A B).codRestrict (1 : Submodule A B) fun r ↦ Submodule.mem_one.mpr ⟨r, rfl⟩)
    ⟨fun _ _ hr ↦ hinj (congrArg Subtype.val hr),
      fun ⟨_, hz⟩ ↦ let ⟨r, hr⟩ := Submodule.mem_one.mp hz; ⟨r, Subtype.ext hr⟩⟩
  let K := ((⊥ : Subalgebra A B).conductorIdeal.restrictScalars A).comap (1 : Submodule A B).subtype
  have hcomap : K.comap ef.toLinearMap = maximalIdeal A := Ideal.ext fun r ↦ by
    change algebraMap A B r ∈ (⊥ : Subalgebra A B).conductorIdeal ↔ r ∈ maximalIdeal A
    rw [← SetLike.mem_coe, coe_conductorIdeal_bot_affineBlowup S hm hrel hx hprin]
    exact ⟨fun ⟨m, hmA, hm_eq⟩ ↦ hinj hm_eq ▸ hmA, fun hr ↦ ⟨r, hr, rfl⟩⟩
  exact ((Submodule.quotEquivOfEq (maximalIdeal A) _ hcomap.symm).trans
    (Submodule.Quotient.equiv _ K ef (by rw [Submodule.map_comap_eq, LinearEquiv.range,
      top_inf_eq]))).symm.length_eq.trans length_residueField_self
end BlowupConductor
end IsLocalRing

/-! ### 2. Characteristic-free Henselian Morse splitting -/
namespace HenselianLocalRing
/-- **Characteristic-Free Henselian Morse Splitting**: over any Henselian local ring $P$, if
$\Delta(a, b, c) \in P^\times$ and $T^2 + \bar{b} T + \overline{a c}$ has a residue root, then for
all $s_0, s_1 \in P$ there exist $u, v \in P$ with $(u, v) = (s_0, s_1)$ and
$a s_0^2 + b s_0 s_1 + c s_1^2 = u v$. -/
theorem exists_span_pair_eq_and_mul_eq_quadratic {P : Type*} [CommRing P] [HenselianLocalRing P]
    (s₀ s₁ : P) {a b c : P} (hd : IsUnit (discrim a b c))
    (hroot : ∃ r : ResidueField P, r ^ 2 + residue P b * r + residue P (a * c) = 0) :
    ∃ u v : P, Ideal.span {u, v} = Ideal.span {s₀, s₁} ∧
      a * s₀ ^ 2 + b * s₀ * s₁ + c * s₁ ^ 2 = u * v := by
  obtain ⟨r₀, hr₀⟩ := hroot
  have hderiv_ne : 2 * r₀ + residue P b ≠ 0 := isUnit_iff_ne_zero.mp <|
    (isUnit_pow_iff two_ne_zero).mp <| by
      convert hd.map (residue P) using 1
      rw [discrim, map_sub, show 4 * a * c = 4 * (a * c) by ring, map_mul, map_pow, map_ofNat]
      linear_combination (4 : ResidueField P) * hr₀
  obtain ⟨r, hr, hrb⟩ : ∃ r : ResidueField P,
      r ^ 2 + residue P b * r + residue P (a * c) = 0 ∧ r + residue P b ≠ 0 := by
    by_cases hrb : r₀ + residue P b ≠ 0
    · exact ⟨r₀, hr₀, hrb⟩
    · push Not at hrb
      refine ⟨0, by simp [show residue P (a * c) = 0 by linear_combination hr₀ - r₀ * hrb],
        fun hb0 ↦ hderiv_ne ?_⟩
      rw [zero_add] at hb0; rw [show r₀ = 0 by linear_combination hrb - hb0, hb0]; ring
  obtain ⟨t, rfl⟩ := residue_surjective r
  obtain ⟨ρ, hρ, hρt, h2ρ⟩ :=
    TauCeti.HenselianRing.exists_quadratic_root_of_isUnit_discrim
      (I := IsLocalRing.maximalIdeal P)
      (by convert hd using 1; rw [discrim]; ring : IsUnit (b ^ 2 - 4 * (a * c)))
      ((residue_eq_zero_iff _).mp (by simpa using hr))
  have hρ_eq : ρ ^ 2 + b * ρ + a * c = 0 := by linear_combination hρ
  let w : P := ρ + b
  have hw : IsUnit w := (residue_ne_zero_iff_isUnit w).mp <| by
    have hres_ρ := sub_eq_zero.mp ((map_sub (residue P) ρ t).symm.trans
      ((residue_eq_zero_iff _).mpr hρt))
    simpa [w, map_add, hres_ρ] using hrb
  let wu : Pˣ := hw.unit; have hwu : w * (wu⁻¹ : Pˣ) = 1 := wu.val_inv
  let u : P := w * s₀ + c * s₁; let v : P := (wu⁻¹ : Pˣ) * (a * s₀ + w * s₁)
  have hw_quad : w ^ 2 + a * c = b * w := by
    change (ρ + b) ^ 2 + a * c = b * (ρ + b); linear_combination hρ_eq
  refine ⟨u, v, le_antisymm (Ideal.span_le.mpr (Set.pair_subset_iff.mpr ?_))
    (Ideal.span_le.mpr (Set.pair_subset_iff.mpr ?_)), by
      change a * s₀ ^ 2 + b * s₀ * s₁ + c * s₁ ^ 2 =
        (w * s₀ + c * s₁) * ((wu⁻¹ : Pˣ) * (a * s₀ + w * s₁))
      linear_combination -(a * s₀ ^ 2 + b * s₀ * s₁ + c * s₁ ^ 2) * hwu -
        (s₀ * s₁ * (wu⁻¹ : Pˣ)) * hw_quad⟩
  · have hm0 : s₀ ∈ Ideal.span {s₀, s₁} := Ideal.subset_span (Set.mem_insert _ _)
    have hm1 : s₁ ∈ Ideal.span {s₀, s₁} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    exact ⟨add_mem (Ideal.mul_mem_left _ _ hm0) (Ideal.mul_mem_left _ _ hm1),
      Ideal.mul_mem_left _ _ (add_mem (Ideal.mul_mem_left _ _ hm0) (Ideal.mul_mem_left _ _ hm1))⟩
  · let du : Pˣ := h2ρ.unit; have hdu : (2 * ρ + b) * (du⁻¹ : Pˣ) = 1 := du.val_inv
    have hs₀_rel : u - c * v = (2 * ρ + b) * s₀ := by
      change ((ρ + b) * s₀ + c * s₁) - c * ((wu⁻¹ : Pˣ) * (a * s₀ + (ρ + b) * s₁)) = _
      linear_combination (-(c * s₁) + ρ * s₀) * hwu - ((wu⁻¹ : Pˣ) * s₀) * hρ_eq
    have hs₀ : s₀ = (du⁻¹ : Pˣ) * (u - c * v) := by rw [hs₀_rel]; linear_combination -s₀ * hdu
    have hs₁ : s₁ = v - (wu⁻¹ : Pˣ) * a * s₀ := by
      change s₁ = (wu⁻¹ : Pˣ) * (a * s₀ + w * s₁) - (wu⁻¹ : Pˣ) * a * s₀
      linear_combination -s₁ * hwu
    have hu_mem : u ∈ Ideal.span {u, v} := Ideal.subset_span (Set.mem_insert u {v})
    have hv_mem : v ∈ Ideal.span {u, v} := Ideal.subset_span (Set.mem_insert_of_mem u rfl)
    have hs₀_mem : s₀ ∈ Ideal.span {u, v} :=
      hs₀ ▸ Ideal.mul_mem_left _ _ (sub_mem hu_mem (Ideal.mul_mem_left _ _ hv_mem))
    exact ⟨hs₀_mem, hs₁ ▸ sub_mem hv_mem (Ideal.mul_mem_left _ _ hs₀_mem)⟩
end HenselianLocalRing

section RegularMorseConverse
private theorem coeff_mem_maximalIdeal_of_cubic_quotient {P : Type*} [CommRing P]
    [IsRegularLocalRing P] {x y C₂ g : P} (hxy : maximalIdeal P = Ideal.span {x, y})
    (hprin : ¬ (maximalIdeal P).IsPrincipal) (hg_mem3 : g ∈ maximalIdeal P ^ 3)
    (hg_mod : ∀ π : P →+* (P ⧸ Ideal.span {x}), π x = 0 → π g = π C₂ * π y ^ 2) :
    C₂ ∈ maximalIdeal P := by
  let Q := P ⧸ Ideal.span {x}; let π : P →+* Q := Ideal.Quotient.mk (Ideal.span {x})
  have : IsRegularLocalRing Q := TauCeti.IsRegularLocalRing.quotient_span_singleton
    (hxy ▸ Ideal.subset_span (Set.mem_insert x {y}))
    (TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hxy.symm)
  have hπx : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
  have hmQ : maximalIdeal Q = Ideal.span {π y} := by
    rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective, hxy, Ideal.map_span,
      Set.image_pair, hπx, Ideal.span_insert_zero]
  have hπy_ne : π y ≠ 0 := fun h0 ↦
    TauCeti.IsLocalRing.notMem_span_singleton_of_span_pair_eq_maximalIdeal hprin hxy.symm
      (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hπg_mem : π g ∈ maximalIdeal Q ^ 3 :=
    (by rw [Ideal.map_pow, map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective] :
      (maximalIdeal P ^ 3).map π ≤ maximalIdeal Q ^ 3) (Ideal.mem_map_of_mem π hg_mem3)
  rw [hmQ, Ideal.span_singleton_pow, hg_mod π hπx, Ideal.mem_span_singleton] at hπg_mem
  obtain ⟨q, hq⟩ := hπg_mem
  exact not_not.mp fun hC₂_not ↦ (mem_maximalIdeal _).mp
    (hmQ ▸ Ideal.mem_span_singleton.mpr ⟨q, mul_right_cancel₀ (pow_ne_zero 2 hπy_ne)
      (by linear_combination hq)⟩) ((notMem_maximalIdeal.mp hC₂_not).map π)
namespace IsRegularLocalRing
/-- Over a regular local ring $P$ with $\mathfrak{m}_P = (s_0, s_1)$ and dual derivations $D_0,
D_1$, if $a s_0^2 + b s_0 s_1 + c s_1^2 = u v$ for generators $u, v$ of $\mathfrak{m}_P$, then
$T^2 + \bar{b} T + \overline{a c}$ has a residue root in every characteristic. -/
theorem exists_quadratic_root_of_maximalIdeal_eq_span_pair_of_eq_mul {R P : Type*}
    [CommSemiring R] [CommRing P] [Algebra R P] [IsRegularLocalRing P]
    {s : Fin 2 → P} {D : Fin 2 → Derivation R P P} (hs : maximalIdeal P = Ideal.span (Set.range s))
    (hD : ∀ i j, D i (s j) = if i = j then 1 else 0) {a b c u v : P}
    (huv_max : maximalIdeal P = Ideal.span {u, v})
    (hf : a * s 0 ^ 2 + b * s 0 * s 1 + c * s 1 ^ 2 = u * v) :
    ∃ r : ResidueField P, r ^ 2 + residue P b * r + residue P (a * c) = 0 := by
  have hu_mem : u ∈ maximalIdeal P := huv_max ▸ Ideal.subset_span (Set.mem_insert u {v})
  have hv_mem : v ∈ maximalIdeal P := huv_max ▸ Ideal.subset_span (Set.mem_insert_of_mem u rfl)
  have hsm (i : Fin 2) : s i ∈ maximalIdeal P := hs ▸ Ideal.subset_span ⟨i, rfl⟩
  have hu_tay := sub_sum_apply_mul_mem_maximalIdeal_sq hs hD hu_mem
  have hv_tay := sub_sum_apply_mul_mem_maximalIdeal_sq hs hD hv_mem
  simp only [Fin.sum_univ_two] at hu_tay hv_tay
  let lu := D 0 u * s 0 + D 1 u * s 1; let lv := D 0 v * s 0 + D 1 v * s 1
  have hlu_mem : lu ∈ maximalIdeal P :=
    add_mem (Ideal.mul_mem_left _ _ (hsm 0)) (Ideal.mul_mem_left _ _ (hsm 1))
  let A₂ : P := a - D 0 u * D 0 v; let B₂ : P := b - (D 0 u * D 1 v + D 1 u * D 0 v)
  let C₂ : P := c - D 1 u * D 1 v; let g : P := A₂ * s 0 ^ 2 + B₂ * s 0 * s 1 + C₂ * s 1 ^ 2
  have hg_mem3 : g ∈ maximalIdeal P ^ 3 := by
    rw [show g = (u - lu) * v + lu * (v - lv) by
      dsimp only [g, A₂, B₂, C₂, lu, lv]; linear_combination hf]
    exact add_mem (pow_succ (maximalIdeal P) 2 ▸ Ideal.mul_mem_mul hu_tay hv_mem)
      (by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
          exact Ideal.mul_mem_mul hlu_mem hv_tay)
  have hD0D1g : D 0 (D 1 g) ∈ maximalIdeal P := (D 0).apply_mem_of_mem_sq
    (by simpa [smul_eq_mul] using (D 1).apply_mem_pow_smul_top_of_mem_pow_succ (n := 2) hg_mem3)
  have hB₂_res : residue P B₂ = 0 := by
    let Q : Matrix (Fin 2) (Fin 2) P := Matrix.of ![![A₂, B₂], ![0, C₂]]
    have hgQ : g = ∑ k, ∑ l, Q k l * s k * s l := by
      simp only [g, Q, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]; ring
    have hres := residue_hessian_sum_mul_mul hsm hD Q 0 1
    rw [← hgQ, hessian_apply, (residue_eq_zero_iff _).mpr hD0D1g] at hres; simpa [Q] using hres.symm
  have hs_pair : maximalIdeal P = Ideal.span {s 0, s 1} := by
    rw [hs]; congr 1; ext z; simp [Fin.exists_fin_two, eq_comm]
  have hprin : ¬ (maximalIdeal P).IsPrincipal := fun ⟨z, hz⟩ ↦ by
    change maximalIdeal P = Ideal.span {z} at hz
    simpa using card_le_card_of_le_span_sup_sq hsm hD (w := fun _ : Unit ↦ z)
      (fun _ ↦ hz ▸ Ideal.mem_span_singleton_self z)
      (by rw [Set.range_const, ← hz]; exact le_sup_left)
  have hC₂_res : residue P C₂ = 0 := (residue_eq_zero_iff _).mpr <|
    coeff_mem_maximalIdeal_of_cubic_quotient hs_pair hprin hg_mem3 fun π h0 ↦ by
      simp [g, map_add, map_mul, map_pow, h0]
  have hA₂_res : residue P A₂ = 0 := (residue_eq_zero_iff _).mpr <|
    coeff_mem_maximalIdeal_of_cubic_quotient (Set.pair_comm (s 0) (s 1) ▸ hs_pair) hprin hg_mem3
      fun π h0 ↦ by simp [g, map_add, map_mul, map_pow, h0]
  have ha_eq : residue P a = residue P (D 0 u) * residue P (D 0 v) :=
    sub_eq_zero.mp ((by simp [A₂] : residue P a - _ = residue P A₂).trans hA₂_res)
  have hc_eq : residue P c = residue P (D 1 u) * residue P (D 1 v) :=
    sub_eq_zero.mp ((by simp [C₂] : residue P c - _ = residue P C₂).trans hC₂_res)
  have hb_eq : residue P b =
      residue P (D 0 u) * residue P (D 1 v) + residue P (D 1 u) * residue P (D 0 v) :=
    sub_eq_zero.mp ((by simp [B₂] : residue P b - _ = residue P B₂).trans hB₂_res)
  exact ⟨-(residue P (D 0 u) * residue P (D 1 v)), by rw [map_mul, ha_eq, hb_eq, hc_eq]; ring⟩
end IsRegularLocalRing

namespace HenselianLocalRing
/-- Over a regular Henselian local ring $P$ with $\mathfrak{m}_P = (s_0, s_1)$ and dual derivations
$D_0, D_1$, $a s_0^2 + b s_0 s_1 + c s_1^2$ with unit discriminant factors as $u v$ for generators
$u, v$ of $\mathfrak{m}_P$ iff $T^2 + \bar{b} T + \overline{a c}$ has a residue root. -/
theorem exists_maximalIdeal_eq_span_pair_and_eq_mul_iff {R P : Type*} [CommSemiring R] [CommRing P]
    [Algebra R P] [IsRegularLocalRing P] [HenselianLocalRing P]
    {s : Fin 2 → P} {D : Fin 2 → Derivation R P P} (hs : maximalIdeal P = Ideal.span (Set.range s))
    (hD : ∀ i j, D i (s j) = if i = j then 1 else 0) {a b c : P} (hd : IsUnit (discrim a b c)) :
    (∃ u v : P, maximalIdeal P = Ideal.span {u, v} ∧
        a * s 0 ^ 2 + b * s 0 * s 1 + c * s 1 ^ 2 = u * v) ↔
      ∃ r : ResidueField P, r ^ 2 + residue P b * r + residue P (a * c) = 0 := by
  refine ⟨fun ⟨u, v, huv_max, hf⟩ ↦
    IsRegularLocalRing.exists_quadratic_root_of_maximalIdeal_eq_span_pair_of_eq_mul
      hs hD huv_max hf, fun hroot ↦ ?_⟩
  obtain ⟨u, v, huv_span, hf⟩ :=
    HenselianLocalRing.exists_span_pair_eq_and_mul_eq_quadratic (s 0) (s 1) hd hroot
  have hs_pair : maximalIdeal P = Ideal.span {s 0, s 1} := by
    rw [hs]; congr 1; ext z; simp [Fin.exists_fin_two, eq_comm]
  exact ⟨u, v, hs_pair.trans huv_span.symm, hf⟩
end HenselianLocalRing
end RegularMorseConverse

namespace StrictHenselization
universe u
section MorseStrictHenselization
variable (P : Type u) [CommRing P] [IsRegularLocalRing P] {s₀ s₁ a b c : P}
  (Ω : Type u) [Field Ω] [Algebra P Ω] [Algebra (ResidueField P) Ω]
  [IsScalarTower P (ResidueField P) Ω] [Algebra.IsSeparable (ResidueField P) Ω]
/-- Over a regular local ring $P$ with $\mathfrak{m}_P = (s_0, s_1)$ and separably closed residue
extension $\Omega$, any quadratic form $a s_0^2 + b s_0 s_1 + c s_1^2$ with unit discriminant
factors in $P^{\mathrm{sh}}_\Omega$ as $u v$ for generators $u, v$ of
$\mathfrak{m}_{P^{\mathrm{sh}}_\Omega}$. -/
theorem exists_maximalIdeal_eq_span_pair_and_algebraMap_eq_mul [IsSepClosed Ω]
    (hs : maximalIdeal P = Ideal.span {s₀, s₁}) (hd : IsUnit (discrim a b c)) :
    ∃ u v : TauCeti.StrictHenselization.algebra P Ω,
      maximalIdeal (TauCeti.StrictHenselization.algebra P Ω) = Ideal.span {u, v} ∧
      algebraMap P (TauCeti.StrictHenselization.algebra P Ω)
        (a * s₀ ^ 2 + b * s₀ * s₁ + c * s₁ ^ 2) = u * v := by
  let Psh := TauCeti.StrictHenselization.algebra P Ω
  have : IsLocalHom (algebraMap P Ω) := by
    rw [IsScalarTower.algebraMap_eq P (ResidueField P) Ω, ResidueField.algebraMap_eq]
    exact @RingHom.isLocalHom_comp P (ResidueField P) Ω _ _ _
      (algebraMap (ResidueField P) Ω) (residue P) inferInstance inferInstance
  have hm_sh : maximalIdeal Psh = Ideal.span {algebraMap P Psh s₀, algebraMap P Psh s₁} := by
    rw [TauCeti.StrictHenselization.maximalIdeal_eq_map P Ω, hs, Ideal.map_span, Set.image_pair]
  have hd_sh : IsUnit (discrim (algebraMap P Psh a) (algebraMap P Psh b) (algebraMap P Psh c)) := by
    convert hd.map (algebraMap P Psh) using 1; simp [discrim, map_ofNat]
  have hsep_or : (2 : ResidueField Psh) ≠ 0 ∨ residue Psh (algebraMap P Psh b) ≠ 0 := by
    by_contra! h2b; refine (residue_ne_zero_iff_isUnit _).mpr hd_sh ?_
    rw [discrim, map_sub, map_pow, h2b.2, zero_pow two_ne_zero, zero_sub, neg_eq_zero,
      show (4 : Psh) * algebraMap P Psh a * algebraMap P Psh c =
        2 * (2 * (algebraMap P Psh a * algebraMap P Psh c)) by ring,
      map_mul, map_ofNat, h2b.1, zero_mul]
  obtain ⟨r, hr⟩ := exists_quadratic_eq_zero_of_isSepClosed (K := ResidueField Psh) (a := 1)
    one_ne_zero (residue Psh (algebraMap P Psh b))
    (residue Psh (algebraMap P Psh a * algebraMap P Psh c)) hsep_or
  obtain ⟨u, v, huv_span, huv_mul⟩ :=
    HenselianLocalRing.exists_span_pair_eq_and_mul_eq_quadratic
      (algebraMap P Psh s₀) (algebraMap P Psh s₁) hd_sh ⟨r, by linear_combination hr⟩
  exact ⟨u, v, hm_sh.trans huv_span.symm, by simpa only [map_add, map_mul, map_pow] using huv_mul⟩

/-- Given $f \in \mathfrak{m}_P$ whose image in $P^{\mathrm{sh}}_\Omega$ factors as $u v$, the
strict Henselization of $P / (f)$ along $\Omega$ is canonically isomorphic over $P / (f)$ to
$P^{\mathrm{sh}}_\Omega / (u v)$. -/
def quotientQuadraticAlgEquiv {f : P} (hf_mem : f ∈ maximalIdeal P)
    {u v : TauCeti.StrictHenselization.algebra P Ω}
    (huv : algebraMap P (TauCeti.StrictHenselization.algebra P Ω) f = u * v) :
    let _ : Algebra (P ⧸ Ideal.span {f}) Ω := RingHom.toAlgebra <|
      Ideal.Quotient.lift (Ideal.span {f}) (algebraMap P Ω) fun _ hz ↦ by
        rw [IsScalarTower.algebraMap_apply P (ResidueField P) Ω, ResidueField.algebraMap_eq,
          (residue_eq_zero_iff _).mpr (((Ideal.span_singleton_le_iff_mem _).mpr hf_mem) hz),
          map_zero]
    let _ : IsScalarTower P (P ⧸ Ideal.span {f}) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra (P ⧸ Ideal.span {f})
        (TauCeti.StrictHenselization.algebra P Ω ⧸ Ideal.span {u * v}) :=
      Ideal.Quotient.algebraQuotientOfLEComap <| by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, huv]
        exact Ideal.mem_span_singleton_self _
    TauCeti.StrictHenselization.algebra (P ⧸ Ideal.span {f}) Ω ≃ₐ[P ⧸ Ideal.span {f}]
      (TauCeti.StrictHenselization.algebra P Ω ⧸ Ideal.span {u * v}) :=
  let _ : Algebra (P ⧸ Ideal.span {f}) Ω := RingHom.toAlgebra <|
    Ideal.Quotient.lift (Ideal.span {f}) (algebraMap P Ω) fun _ hz ↦ by
      rw [IsScalarTower.algebraMap_apply P (ResidueField P) Ω, ResidueField.algebraMap_eq,
        (residue_eq_zero_iff _).mpr (((Ideal.span_singleton_le_iff_mem _).mpr hf_mem) hz), map_zero]
  let _ : IsScalarTower P (P ⧸ Ideal.span {f}) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra (P ⧸ Ideal.span {f})
      (TauCeti.StrictHenselization.algebra P Ω ⧸ Ideal.span {u * v}) :=
    Ideal.Quotient.algebraQuotientOfLEComap <| by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, huv]
      exact Ideal.mem_span_singleton_self _
  (TauCeti.StrictHenselization.quotientAlgEquiv P (Ideal.span {f}) Ω).symm.trans <|
    AlgEquiv.ofRingEquiv
      (f := Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton, huv]))
      fun r ↦ by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl

/-- Inverse action of `quotientQuadraticAlgEquiv` on a quotient class in
`TauCeti.StrictHenselization.algebra P Ω ⧸ (u * v)`. -/
@[simp]
theorem quotientQuadraticAlgEquiv_symm_mk {f : P} (hf_mem : f ∈ maximalIdeal P)
    {u v : TauCeti.StrictHenselization.algebra P Ω}
    (huv : algebraMap P (TauCeti.StrictHenselization.algebra P Ω) f = u * v)
    (z : TauCeti.StrictHenselization.algebra P Ω) :
    let _ : Algebra (P ⧸ Ideal.span {f}) Ω := RingHom.toAlgebra <|
      Ideal.Quotient.lift (Ideal.span {f}) (algebraMap P Ω) fun _ hz ↦ by
        rw [IsScalarTower.algebraMap_apply P (ResidueField P) Ω, ResidueField.algebraMap_eq,
          (residue_eq_zero_iff _).mpr (((Ideal.span_singleton_le_iff_mem _).mpr hf_mem) hz),
          map_zero]
    let _ : IsScalarTower P (P ⧸ Ideal.span {f}) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra (P ⧸ Ideal.span {f})
        (TauCeti.StrictHenselization.algebra P Ω ⧸ Ideal.span {u * v}) :=
      Ideal.Quotient.algebraQuotientOfLEComap <| by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, huv]
        exact Ideal.mem_span_singleton_self _
    (quotientQuadraticAlgEquiv P Ω hf_mem huv).symm (Ideal.Quotient.mk _ z) =
      TauCeti.StrictHenselization.map (Ideal.Quotient.mk (Ideal.span {f})) (RingHom.id Ω)
        (TauCeti.StrictHenselization.id_comp_algebraMap_eq_comp_mk P (Ideal.span {f}) Ω) z := by
  simp [quotientQuadraticAlgEquiv]
end MorseStrictHenselization
end StrictHenselization

/-! ### 3. Unibranch dichotomy and the rational circle node -/
namespace Ideal
section BlowupDomain
/-- Over an integral domain $A$ and nonzerodivisor $x \in A$, $I.\mathrm{affineBlowup}\;x\;S$ is an
integral domain. -/
theorem isDomain_affineBlowup {A : Type*} [CommRing A] [IsDomain A] {x : A} (I : Ideal A)
    (hx : x ∈ nonZeroDivisors A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away x S] : IsDomain (I.affineBlowup x S) := by
  have := IsLocalization.isDomain_of_le_nonZeroDivisors S (Submonoid.powers_le.mpr hx)
  infer_instance
end BlowupDomain
end Ideal

namespace IsLocalRing
section UnibranchDichotomy
variable {A : Type*} [CommRing A] [IsLocalRing A] {x y a b : A}
  (hm : maximalIdeal A = Ideal.span {x, y}) (hrel : a * x ^ 2 + b * x * y + y ^ 2 = 0)
  (hx : x ∈ nonZeroDivisors A) (hprin : ¬ (maximalIdeal A).IsPrincipal)
  (hirr : Irreducible (X ^ 2 + C (residue A b) * X + C (residue A a)))
include hm hrel hx hprin hirr
private theorem isMaximal_map_maximalIdeal_affineBlowup_of_irreducible
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S] :
    ((maximalIdeal A).map (algebraMap A ((maximalIdeal A).affineBlowup x S))).IsMaximal := by
  have : Fact (Irreducible (X ^ 2 + C (residue A b) * X + C (residue A a))) := ⟨hirr⟩
  let _ : Algebra (ResidueField A) (BlowupAlg (x := x) S ⧸
      (⊥ : Subalgebra A (BlowupAlg (x := x) S)).conductorIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap
      (conductorIdeal_bot_affineBlowup S hm hrel hx hprin ▸ Ideal.le_comap_map)
  let e := adjoinRootEquivQuotientConductorIdealAffineBlowup S hm hrel hx hprin
  rw [← conductorIdeal_bot_affineBlowup S hm hrel hx hprin]
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    (e.symm.toRingEquiv.toMulEquiv.isField (Field.toIsField (AdjoinRoot _)))

/-- If $W^2 + \bar{b} W + \bar{a}$ is irreducible over $\kappa = A / \mathfrak{m}$, then
$B = A[\mathfrak{m} / x]$ is a local ring. -/
theorem isLocalRing_affineBlowup_of_irreducible
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S] :
    IsLocalRing ((maximalIdeal A).affineBlowup x S) := by
  have := finite_affineBlowup (S := S) hm hrel
  have hmax := isMaximal_map_maximalIdeal_affineBlowup_of_irreducible hm hrel hx hprin hirr S
  exact .of_unique_max_ideal ⟨_, hmax, fun _ hM ↦
    (hmax.eq_of_le hM.ne_top (TauCeti.IsLocalRing.map_maximalIdeal_le_of_isMaximal hM)).symm⟩

/-- When $W^2 + \bar{b} W + \bar{a}$ is irreducible over $\kappa$, the maximal ideal of
$B = A[\mathfrak{m} / x]$ is generated by the image of $x$. -/
theorem maximalIdeal_affineBlowup_of_irreducible
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S] :
    let _ := isLocalRing_affineBlowup_of_irreducible hm hrel hx hprin hirr S
    maximalIdeal ((maximalIdeal A).affineBlowup x S) =
      Ideal.span {algebraMap A ((maximalIdeal A).affineBlowup x S) x} :=
  have := isLocalRing_affineBlowup_of_irreducible hm hrel hx hprin hirr S
  (eq_maximalIdeal
    (isMaximal_map_maximalIdeal_affineBlowup_of_irreducible hm hrel hx hprin hirr S)).symm.trans
    (map_maximalIdeal_affineBlowup_eq_span_singleton S hm)

/-- Over a $1$-dimensional Noetherian local domain $A$ with normalized quadratic nodal presentation
and irreducible tangent quadratic, $B = A[\mathfrak{m} / x]$ is a discrete valuation ring. -/
theorem isDiscreteValuationRing_affineBlowup_of_irreducible [IsNoetherianRing A] [IsDomain A]
    (hdim : ringKrullDim A = 1) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S] :
    let _ := Ideal.isDomain_affineBlowup (maximalIdeal A) hx S
    IsDiscreteValuationRing ((maximalIdeal A).affineBlowup x S) := by
  have := Ideal.isDomain_affineBlowup (maximalIdeal A) hx S
  have := isLocalRing_affineBlowup_of_irreducible hm hrel hx hprin hirr S
  have := finite_affineBlowup (S := S) hm hrel
  have : IsNoetherianRing (BlowupAlg (x := x) S) := Algebra.FiniteType.isNoetherianRing A _
  have hinj := Ideal.algebraMap_affineBlowup_injective S (maximalIdeal A) hx
  have := TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
    (mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hx)))
    (maximalIdeal_affineBlowup_of_irreducible hm hrel hx hprin hirr S)
  have := (faithfulSMul_iff_algebraMap_injective A (BlowupAlg (x := x) S)).mpr hinj
  exact TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
    ((ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := A)).trans hdim)

/-- Under the hypotheses of
`PaperLib.IsLocalRing.isDiscreteValuationRing_affineBlowup_of_irreducible`, for any localization
$S$ away from $x$ embedded compatibly into a fraction field $K$ of $A$, $B = A[\mathfrak{m} / x]$
is the integral closure of $A$ in $K$. -/
theorem isIntegralClosure_affineBlowup_of_irreducible [IsNoetherianRing A] [IsDomain A]
    (hdim : ringKrullDim A = 1) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S]
    (K : Type*) [Field K] [Algebra A K] [Algebra S K] [IsScalarTower A S K] [IsFractionRing A K] :
    IsIntegralClosure ((maximalIdeal A).affineBlowup x S) A K := by
  have := Ideal.isDomain_affineBlowup (maximalIdeal A) hx S
  have := isDiscreteValuationRing_affineBlowup_of_irreducible hm hrel hx hprin hirr hdim S
  have := finite_affineBlowup (S := S) hm hrel
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers x) S K
  have hinjBK : Function.Injective (algebraMap (BlowupAlg (x := x) S) K) :=
    fun _ _ huv ↦ Subtype.ext (IsFractionRing.injective S K
      (by simpa [IsScalarTower.algebraMap_apply _ S K] using huv))
  have := IsFractionRing.of_field (BlowupAlg (x := x) S) K fun z ↦
    let ⟨n, d, _, hnd⟩ := IsFractionRing.div_surjective A z
    ⟨algebraMap A _ n, algebraMap A _ d, by
      rw [← IsScalarTower.algebraMap_apply A _ K, ← IsScalarTower.algebraMap_apply A _ K, hnd]⟩
  refine ⟨hinjBK, fun {z} ↦ ⟨fun hz ↦ (IsIntegrallyClosed.isIntegral_iff
      (R := BlowupAlg (x := x) S) (K := K)).mp hz.tower_top, fun ⟨u, hu⟩ ↦ ?_⟩⟩
  subst hu; exact (Algebra.IsIntegral.isIntegral (R := A) u).map (IsScalarTower.toAlgHom A _ K)

/-- Under the hypotheses of
`PaperLib.IsLocalRing.isDiscreteValuationRing_affineBlowup_of_irreducible`, the affine blowup inside
$A_x \subseteq \mathrm{Frac}(A)$ is the integral closure of $A$. -/
theorem isIntegralClosure_affineBlowup_fractionRing_of_irreducible [IsNoetherianRing A] [IsDomain A]
    (hdim : ringKrullDim A = 1) :
    IsIntegralClosure ((maximalIdeal A).affineBlowup x
      (Localization.subalgebra (FractionRing A) (Submonoid.powers x)
        (Submonoid.powers_le.mpr hx))) A (FractionRing A) :=
  isIntegralClosure_affineBlowup_of_irreducible hm hrel hx hprin hirr hdim _ (FractionRing A)

private def blowupEquivIntegralClosure [IsNoetherianRing A] [IsDomain A]
    (hdim : ringKrullDim A = 1) (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] :
    BlowupAlg (x := x) (Localization.Away x) ≃ₐ[A] integralClosure A K :=
  let _ : Algebra (Localization.Away x) K := RingHom.toAlgebra <| IsLocalization.Away.lift x
    (isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hx))
  have : IsScalarTower A (Localization.Away x) K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.Away.lift_eq x _ r).symm
  have := isIntegralClosure_affineBlowup_of_irreducible hm hrel hx hprin hirr hdim
    (Localization.Away x) K
  IsIntegralClosure.equiv A (BlowupAlg (x := x) (Localization.Away x)) K (integralClosure A K)

/-- Over a $1$-dimensional Noetherian local domain $A$ with normalized quadratic nodal presentation
and irreducible tangent quadratic $W^2 + \bar{b} W + \bar{a}$, $A$ is unibranch. -/
theorem isUnibranch_of_nodal_of_irreducible [IsNoetherianRing A] [IsDomain A]
    (hdim : ringKrullDim A = 1) : IsLocalRing.IsUnibranch A := by
  have := isLocalRing_affineBlowup_of_irreducible hm hrel hx hprin hirr (Localization.Away x)
  exact (IsLocalRing.isUnibranch_iff_isLocalRing_integralClosure (A := A)).mpr
    (blowupEquivIntegralClosure hm hrel hx hprin hirr hdim (FractionRing A)).toRingEquiv.isLocalRing

/-- Over a $1$-dimensional Noetherian local domain $A$ with unit-discriminant quadratic nodal
presentation and irreducible tangent quadratic $W^2 + \bar{b} W + \bar{a}$, $A$ is *not*
geometrically unibranch. -/
theorem not_isGeometricallyUnibranch_of_nodal_of_irreducible [IsNoetherianRing A] [IsDomain A]
    (hdim : ringKrullDim A = 1) (hd : IsUnit (discrim a b 1)) :
    ¬ IsLocalRing.IsGeometricallyUnibranch A := by
  intro hGeo; let Ared := A ⧸ nilradical A; let Lred := FractionRing Ared
  have hN : nilradical A = ⊥ := nilradical_eq_zero A
  have : (nilradical A).IsPrime := hN ▸ Ideal.isPrime_bot
  let eRed : A ≃+* Ared := (RingEquiv.quotientBot A).symm.trans (Ideal.quotEquivOfEq hN.symm)
  have : IsFractionRing A Lred := by
    convert (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := Lred) eRed.symm).mp
      inferInstance
    exact Algebra.algebra_ext _ _ fun r ↦ IsScalarTower.algebraMap_apply A Ared Lred r
  let B₀ := ((maximalIdeal A).affineBlowup x (Localization.Away x) : Type _)
  have : IsLocalRing B₀ :=
    isLocalRing_affineBlowup_of_irreducible hm hrel hx hprin hirr (Localization.Away x)
  have hint_eq : (integralClosure Ared Lred).restrictScalars A = integralClosure A Lred :=
    Subalgebra.ext fun z ↦ ⟨fun hz ↦ isIntegral_trans z hz, fun hz ↦ IsIntegral.tower_top hz⟩
  let eNorm : B₀ ≃ₐ[A] integralClosure Ared Lred :=
    (blowupEquivIntegralClosure hm hrel hx hprin hirr hdim Lred).trans
      (Subalgebra.equivOfEq _ _ hint_eq.symm)
  have hcond := conductorIdeal_bot_affineBlowup (Localization.Away x) hm hrel hx hprin
  have hmB₀ : maximalIdeal B₀ = (⊥ : Subalgebra A B₀).conductorIdeal :=
    (maximalIdeal_affineBlowup_of_irreducible hm hrel hx hprin hirr (Localization.Away x)).trans <|
      (map_maximalIdeal_affineBlowup_eq_span_singleton (Localization.Away x) hm).symm.trans
        hcond.symm
  have : IsLocalHom (algebraMap A B₀) := ((local_hom_tfae (algebraMap A B₀)).out 1 3).mpr
    (hcond.symm.trans_le hmB₀.ge)
  have := hGeo.toIsUnibranch
  let _ : Algebra (ResidueField A) (B₀ ⧸ (⊥ : Subalgebra A B₀).conductorIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap (hcond ▸ Ideal.le_comap_map)
  let p : (ResidueField A)[X] := X ^ 2 + C (residue A b) * X + C (residue A a)
  let eB : (B₀ ⧸ (⊥ : Subalgebra A B₀).conductorIdeal) ≃ₐ[ResidueField A] ResidueField B₀ :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hmB₀.symm : _ ≃+* ResidueField B₀)) fun r ↦ by
      obtain ⟨r, rfl⟩ := residue_surjective r
      change Ideal.quotEquivOfEq hmB₀.symm (Ideal.Quotient.mk _ (algebraMap A B₀ r)) =
        residue B₀ (algebraMap A B₀ r); rfl
  let eTot : AdjoinRoot p ≃ₐ[ResidueField A] ResidueField (integralClosure Ared Lred) :=
    ((adjoinRootEquivQuotientConductorIdealAffineBlowup (Localization.Away x) hm hrel hx
      hprin).trans eB).trans (ResidueField.mapAlgEquiv' eNorm)
  have hsep_p : p.Separable := by
    simpa [p] using separable_quadratic_of_isUnit_discrim (a := (1 : ResidueField A))
      (b := residue A b) (c := residue A a) (by
        convert hd.map (residue A) using 1
        simp only [discrim, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring)
  let w := eTot (AdjoinRoot.root p)
  obtain ⟨r, hr⟩ := hGeo.isPurelyInseparable.inseparable (ResidueField A) w
    (hsep_p.of_dvd (minpoly.dvd (ResidueField A) w (by simp [w, aeval_algHom_apply])))
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hr_root : algebraMap (ResidueField A) (AdjoinRoot p) r = AdjoinRoot.root p :=
    eTot.injective (by simpa [w] using hr)
  have heval : p.eval r = 0 := (algebraMap (ResidueField A) (AdjoinRoot p)).injective <| by
    rw [← coe_aeval_eq_eval, ← aeval_algebraMap_apply, hr_root]; simp
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr heval
  have hdeg_p : p.natDegree = 2 := by dsimp [p]; compute_degree!
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact not_isUnit_X_sub_C r hu
  · have hdeg_mul : (X - C r : (ResidueField A)[X]).natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul (X_sub_C_ne_zero r) hu.ne_zero, ← hq, hdeg_p]
    rw [natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at hdeg_mul; omega
end UnibranchDichotomy

/-! ### 4. Concrete rational circle node witness -/
section CircleNodeWitness
private abbrev CircleVarIdeal : Ideal (MvPolynomial (Fin 2) ℚ) := MvPolynomial.idealOfVars (Fin 2) ℚ

private abbrev CirclePlaneLoc : Type := Localization.AtPrime CircleVarIdeal

private abbrev circlePoly : MvPolynomial (Fin 2) ℚ :=
  (MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 1) ^ 2

/-- The local coordinate ring $\mathbb{Q}[X_0, X_1]_{(X_0, X_1)} / (X_0^2 + X_1^2)$ of the
rational circle node. -/
@[expose] def CircleNodeLocalRing : Type :=
  Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) ℚ) ⧸
    Ideal.span
      {algebraMap (MvPolynomial (Fin 2) ℚ)
        (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) ℚ))
        ((MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 1) ^ 2)}
deriving CommRing, Inhabited

/-- Definitional characterization of `PaperLib.IsLocalRing.CircleNodeLocalRing`. -/
theorem circleNodeLocalRing_def : CircleNodeLocalRing =
    (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) ℚ) ⧸
      Ideal.span
        {algebraMap (MvPolynomial (Fin 2) ℚ)
          (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) ℚ))
          ((MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 1) ^ 2)}) := rfl

private theorem circlePoly_mem_idealOfVars : circlePoly ∈ CircleVarIdeal := by
  change circlePoly ∈ MvPolynomial.idealOfVars (Fin 2) ℚ
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]; simp [circlePoly]

private theorem isUnit_C_of_isUnit_map_eval_one {h : ℚ[X][X]} (hlead : IsUnit h.leadingCoeff)
    (hu : IsUnit (h.map (evalRingHom 1))) : IsUnit h := by
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hlead
  have hd : h.natDegree = 0 := (natDegree_map_of_leadingCoeff_ne_zero (evalRingHom 1)
    (by rw [← hc_eq]; simpa using hc_unit.ne_zero)).symm.trans (natDegree_eq_zero_of_isUnit hu)
  exact (Polynomial.eq_C_of_natDegree_eq_zero hd).symm ▸
    ((by rw [leadingCoeff, hd] : h.coeff 0 = h.leadingCoeff) ▸ hlead.map C)

private theorem irreducible_circle_mvPoly : Irreducible circlePoly := by
  let e : ℚ[X][X] ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ := Polynomial.Bivariate.equivMvPolynomial ℚ
  suffices hirr : Irreducible (X ^ 2 + C (X ^ 2) : ℚ[X][X]) by
    exact (show e (X ^ 2 + C (X ^ 2)) = circlePoly by
      simp [e, circlePoly, Polynomial.Bivariate.equivMvPolynomial]; ring) ▸
      (MulEquiv.irreducible_iff e.toMulEquiv).mpr hirr
  set p : ℚ[X][X] := X ^ 2 + C (X ^ 2) with hp_def
  have hmon : p.Monic := by rw [hp_def]; monicity!
  have hdeg : p.natDegree = 2 := by rw [hp_def]; compute_degree!
  refine ⟨not_isUnit_of_natDegree_pos p (by omega), fun f g hfg ↦ ?_⟩
  have hlead : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hfg, hmon.leadingCoeff]
  have hmap_mul : (X ^ 2 + 1 : ℚ[X]) = f.map (evalRingHom 1) * g.map (evalRingHom 1) := by
    rw [← (by simp [hp_def] : p.map (evalRingHom 1) = X ^ 2 + 1), hfg, Polynomial.map_mul]
  exact ((Polynomial.irreducible_X_sq_add_one ℚ).isUnit_or_isUnit hmap_mul).imp
    (isUnit_C_of_isUnit_map_eval_one (IsUnit.of_mul_eq_one _ hlead))
    (isUnit_C_of_isUnit_map_eval_one (IsUnit.of_mul_eq_one_right _ hlead))

/-- The rational circle node local ring `CircleNodeLocalRing` is an integral domain. -/
instance isDomain_circleNodeLocalRing : IsDomain CircleNodeLocalRing := by
  have hF_prime := (Ideal.span_singleton_prime irreducible_circle_mvPoly.ne_zero).mpr
    irreducible_circle_mvPoly.prime
  have hdisj : Disjoint (CircleVarIdeal.primeCompl : Set (MvPolynomial (Fin 2) ℚ))
      (Ideal.span {circlePoly}) := Set.disjoint_left.mpr fun _ hz hzf ↦
    hz (((Ideal.span_singleton_le_iff_mem CircleVarIdeal).mpr circlePoly_mem_idealOfVars) hzf)
  have hmap_eq : (Ideal.span {circlePoly}).map (algebraMap _ CirclePlaneLoc) =
      Ideal.span {algebraMap _ CirclePlaneLoc circlePoly} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact (Ideal.Quotient.isDomain_iff_prime
    (Ideal.span {algebraMap _ CirclePlaneLoc circlePoly})).mpr (hmap_eq ▸
      IsLocalization.isPrime_of_isPrime_disjoint CircleVarIdeal.primeCompl _ _ hF_prime hdisj)

/-- The rational circle node ring `CircleNodeLocalRing` is a local ring. -/
instance isLocalRing_circleNodeLocalRing : IsLocalRing CircleNodeLocalRing :=
  IsLocalRing.of_surjective'
    (Ideal.Quotient.mk _ : CirclePlaneLoc →+* CircleNodeLocalRing) Ideal.Quotient.mk_surjective

/-- The rational circle node local ring `CircleNodeLocalRing` is Noetherian. -/
instance isNoetherianRing_circleNodeLocalRing : IsNoetherianRing CircleNodeLocalRing :=
  Ideal.Quotient.isNoetherianRing _

/-- The rational circle node local ring `CircleNodeLocalRing` has Krull dimension $1$. -/
theorem ringKrullDim_circleNodeLocalRing : ringKrullDim CircleNodeLocalRing = 1 := by
  have : CircleVarIdeal.LiesOver (⊥ : Ideal ℚ) :=
    ⟨by ext r; simp [CircleVarIdeal, Ideal.under_def, ← MvPolynomial.ker_constantCoeff]⟩
  have h := MvPolynomial.height_eq_height_add_natCard (σ := Fin 2) (⊥ : Ideal ℚ) CircleVarIdeal
  rw [(by simp : (⊥ : Ideal ℚ).height = 0), zero_add] at h
  have hdimP : ringKrullDim CirclePlaneLoc = 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height CircleVarIdeal, show CircleVarIdeal.height = 2
      by simp [h]]; rfl
  have hf_ne : algebraMap _ CirclePlaneLoc circlePoly ≠ 0 := by
    rw [Ne, IsLocalization.to_map_eq_zero_iff _ CircleVarIdeal.primeCompl_le_nonZeroDivisors]
    exact irreducible_circle_mvPoly.ne_zero
  exact ringKrullDim_quotient_span_singleton_eq_one hdimP
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff CirclePlaneLoc CircleVarIdeal _).mpr
      circlePoly_mem_idealOfVars) (mem_nonZeroDivisors_of_ne_zero hf_ne)

private theorem exists_nodal_presentation_circleNodeLocalRing :
    ∃ x y a b : CircleNodeLocalRing, maximalIdeal CircleNodeLocalRing = Ideal.span {x, y} ∧
      a * x ^ 2 + b * x * y + y ^ 2 = 0 ∧ x ∈ nonZeroDivisors CircleNodeLocalRing ∧
      ¬ (maximalIdeal CircleNodeLocalRing).IsPrincipal ∧ IsUnit (discrim a b 1) ∧
      Irreducible (X ^ 2 + C (residue CircleNodeLocalRing b) * X +
        C (residue CircleNodeLocalRing a)) := by
  let f : CirclePlaneLoc := algebraMap _ CirclePlaneLoc circlePoly
  let π : CirclePlaneLoc →+* CircleNodeLocalRing := Ideal.Quotient.mk (Ideal.span {f})
  let s : Fin 2 → CirclePlaneLoc := fun i ↦
    algebraMap (MvPolynomial (Fin 2) ℚ) CirclePlaneLoc (MvPolynomial.X i)
  have hsP : maximalIdeal CirclePlaneLoc = Ideal.span (Set.range s) := by
    refine (Localization.AtPrime.map_eq_maximalIdeal (I := CircleVarIdeal)).symm.trans ?_
    change Ideal.map (algebraMap _ CirclePlaneLoc) (Ideal.span (Set.range MvPolynomial.X)) = _
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hsP_pair : maximalIdeal CirclePlaneLoc = Ideal.span {s 0, s 1} := by
    rw [hsP]; congr 1; ext z; simp [Fin.exists_fin_two, eq_comm]
  let DP : Fin 2 → Derivation ℚ CirclePlaneLoc CirclePlaneLoc := fun i ↦
    ((Algebra.linearMap (MvPolynomial (Fin 2) ℚ) CirclePlaneLoc).compDer
      (MvPolynomial.pderiv i)).extendOfIsLocalization CircleVarIdeal.primeCompl
  have hDP (i j : Fin 2) : DP i (s j) = if i = j then 1 else 0 := by
    simp [DP, s, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  have hsm (i : Fin 2) : s i ∈ maximalIdeal CirclePlaneLoc := hsP ▸ Ideal.subset_span ⟨i, rfl⟩
  have hf_eq : f = 1 * s 0 ^ 2 + 0 * s 0 * s 1 + 1 * s 1 ^ 2 := by simp [f, s]
  have hf_sq : f ∈ maximalIdeal CirclePlaneLoc ^ 2 :=
    hsP_pair ▸ Ideal.mem_span_pair_sq.mpr ⟨1, 0, 1, hf_eq.symm⟩
  have hne (z : CirclePlaneLoc) (hz : z ∈ maximalIdeal CirclePlaneLoc) :
      ¬ maximalIdeal CirclePlaneLoc ≤ Ideal.span {z} ⊔ maximalIdeal CirclePlaneLoc ^ 2 :=
    fun hle ↦ by
      simpa using card_le_card_of_le_span_sup_sq hsm hDP (w := fun _ : Unit ↦ z)
        (fun _ ↦ hz) (by rwa [Set.range_const])
  have hx_nzd : π (s 0) ∈ nonZeroDivisors CircleNodeLocalRing :=
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact hne (s 1) (hsm 1) (hsP_pair.trans_le (Ideal.span_le.mpr (Set.pair_subset_iff.mpr
        ⟨Ideal.mem_sup_right (hq ▸ Ideal.mul_mem_right q _ hf_sq),
         Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)⟩)))
  have hprinA := TauCeti.IsLocalRing.not_isPrincipal_maximalIdeal_of_ker_le_sq (π := π)
    Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le
      ((Ideal.span_singleton_le_iff_mem _).mpr hf_sq)) hne
  let φQ : ℚ →+* CircleNodeLocalRing := π.comp (algebraMap ℚ CirclePlaneLoc)
  let evalLoc : CirclePlaneLoc →+* ℚ := IsLocalization.lift (M := CircleVarIdeal.primeCompl)
    (g := MvPolynomial.constantCoeff) fun y ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ y.2
      ((by rw [← MvPolynomial.ker_constantCoeff]; exact h0 :
        (y : MvPolynomial (Fin 2) ℚ) ∈ MvPolynomial.idealOfVars (Fin 2) ℚ))
  let evalNode : CircleNodeLocalRing →+* ℚ := Ideal.Quotient.lift (Ideal.span {f}) evalLoc
    fun _ hz ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hz; simp [f, evalLoc, IsLocalization.lift_eq]
  have heval_φ (r : ℚ) : evalNode (φQ r) = r := by
    change evalLoc (algebraMap ℚ CirclePlaneLoc r) = r
    rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) CirclePlaneLoc,
      MvPolynomial.algebraMap_eq, IsLocalization.lift_eq, MvPolynomial.constantCoeff_C]
  have : IsLocalHom evalNode := .of_surjective _ fun r ↦ ⟨φQ r, heval_φ r⟩
  let retQ : ResidueField CircleNodeLocalRing →+* ℚ := ResidueField.lift evalNode
  let eQ : ℚ ≃+* ResidueField CircleNodeLocalRing := RingEquiv.ofBijective
    ((residue CircleNodeLocalRing).comp φQ) ⟨RingHom.injective _, fun κ ↦
      ⟨retQ κ, (RingHom.injective retQ) (by
        obtain ⟨u, rfl⟩ := residue_surjective κ; exact heval_φ (evalNode u))⟩⟩
  refine ⟨π (s 0), π (s 1), 1, 0, ?_, ?_, hx_nzd, hprinA, ?_, ?_⟩
  · rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective, hsP_pair, Ideal.map_span,
      Set.image_pair]
  · have h0 : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
    rw [hf_eq] at h0; simpa [map_add, map_mul, map_pow] using h0
  · exact (by simp [discrim, map_ofNat] : φQ (-4) = discrim (1 : CircleNodeLocalRing) 0 1) ▸
      (isUnit_iff_ne_zero.mpr (by norm_num : (-4 : ℚ) ≠ 0)).map φQ
  · exact (by simp : X ^ 2 + C (residue CircleNodeLocalRing 0) * X +
        C (residue CircleNodeLocalRing 1) = (X ^ 2 + 1 : ℚ[X]).map eQ.toRingHom) ▸
      (MulEquiv.irreducible_iff (Polynomial.mapEquiv eQ).toMulEquiv).mpr
        (Polynomial.irreducible_X_sq_add_one ℚ)

/-- The rational circle node local ring `CircleNodeLocalRing` is unibranch. -/
theorem isUnibranch_circleNodeLocalRing : IsLocalRing.IsUnibranch CircleNodeLocalRing := by
  obtain ⟨x, y, a, b, hm, hrel, hx, hprin, -, hirr⟩ := exists_nodal_presentation_circleNodeLocalRing
  exact isUnibranch_of_nodal_of_irreducible hm hrel hx hprin hirr ringKrullDim_circleNodeLocalRing

/-- The local Henselization of `CircleNodeLocalRing` is an integral domain. -/
theorem isDomain_henselization_circleNodeLocalRing :
    IsDomain (Henselization.algebra (maximalIdeal CircleNodeLocalRing)) :=
  (Henselization.isUnibranch_iff_isDomain_of_isReduced CircleNodeLocalRing).mp
    isUnibranch_circleNodeLocalRing

/-- The rational circle node local ring `CircleNodeLocalRing` is *not* geometrically unibranch. -/
theorem not_isGeometricallyUnibranch_circleNodeLocalRing :
    ¬ IsLocalRing.IsGeometricallyUnibranch CircleNodeLocalRing := by
  obtain ⟨x, y, a, b, hm, hrel, hx, hprin, hd, hirr⟩ :=
    exists_nodal_presentation_circleNodeLocalRing
  exact not_isGeometricallyUnibranch_of_nodal_of_irreducible hm hrel hx hprin hirr
    ringKrullDim_circleNodeLocalRing hd

/-- The rational circle node local ring `CircleNodeLocalRing` is *not* integrally closed. -/
theorem not_isIntegrallyClosed_circleNodeLocalRing :
    ¬ IsIntegrallyClosed CircleNodeLocalRing := fun hIC ↦
  not_isGeometricallyUnibranch_circleNodeLocalRing
    (have := hIC; IsLocalRing.IsGeometricallyUnibranch.of_isIntegrallyClosed)
end CircleNodeWitness
end IsLocalRing
end PaperLib
