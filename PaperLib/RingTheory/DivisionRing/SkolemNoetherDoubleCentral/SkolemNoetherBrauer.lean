/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldTheory.GlobalBrauerAdmissibility.SchurIndex
public import TauCeti.Algebra.Subalgebra.Centralizer

import PaperLib.Algebra.CentralSimple.ReducedTrace
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.IndexPeriod
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.SimpleRing.Field
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.Centralizer.Simple
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.CrossedProduct.Splitting.Class

/-!
# Skolem--Noether Automorphism Quotient, Double Centralizer, and Crossed-Product Realization

Building directly on `Mathlib`, `TauCeti`, `PaperLib.Algebra.CentralSimple.ReducedTrace`,
`PaperLib.NumberTheory.ClassFieldTheory.GlobalBrauerAdmissibility.SchurIndex`, and
`PaperLib.NumberTheory.GlobalBrauerAdmissibility.IndexPeriod`, this module develops
complementary theorems in the structure theory of finite-dimensional central simple
algebras, central division algebras, crossed-product realization, and Brauer period--index
divisibility under standard Lean axioms:

1. **Skolem--Noether subalgebra extension and inner-automorphism quotient**: extension of
   isomorphisms between simple subalgebras to inner automorphisms
   (`PaperLib.RingTheory.DivisionRing.skolemNoether_subalgebraEquiv_extends_inner`,
   `PaperLib.RingTheory.DivisionRing.skolemNoether_subalgebraEquiv_extends_algEquiv`), and the
   exact sequence `1 → Kˣ → Aˣ → Aut_K(A) → 1` realized via
   `PaperLib.RingTheory.DivisionRing.skolemNoetherInnerAutHom`,
   `PaperLib.RingTheory.DivisionRing.skolemNoetherBaseUnitsMulEquivKer`, and
   `PaperLib.RingTheory.DivisionRing.skolemNoetherQuotientUnitsMulEquivAut`.
2. **Double centralizer theorem with ambient centrality**: dimension products and simplicity of
   `C_A(B)` assuming only ambient centrality of `A` and simplicity of `B`
   (`PaperLib.RingTheory.DivisionRing.doubleCentralizer_simpleSubalgebra_dimProd`,
   `PaperLib.RingTheory.DivisionRing.doubleCentralizer_simpleSubalgebra_isSimple`), plus the
   specialized centrality, simplicity, and bicommutant identities for commutative subfield
   subalgebras `L ⊆ A`.
3. **Central division algebras and Wedderburn degree presentation**: subalgebra degree bound
   `[L : K] ≤ deg K D`, maximal-subfield characterization `[L : K] = deg K D ↔ C_D(L) = L`,
   and Wedderburn's degree presentation `deg K A = n * deg K D`.
4. **Crossed-product realization and Brauer period--index divisibility**: isomorphism of central
   simple algebras from equal Brauer class and equal degree, crossed-product realization of
   split central simple algebras of degree `[L : K]` or admitting a Galois maximal subfield,
   and CSA period-divides-index / period-divides-degree corollaries.

## Main definitions

* `PaperLib.RingTheory.DivisionRing.skolemNoetherInnerAutHom`: conjugation homomorphism
  `Aˣ →* (A ≃ₐ[K] A)` sending `u` to `x ↦ u * x * u⁻¹`.
* `PaperLib.RingTheory.DivisionRing.skolemNoetherBaseUnitsMulEquivKer`: group isomorphism
  `Kˣ ≃* (skolemNoetherInnerAutHom K A).ker` for a central simple `K`-algebra `A`.
* `PaperLib.RingTheory.DivisionRing.skolemNoetherQuotientUnitsMulEquivAut`: Skolem--Noether
  quotient isomorphism `(Aˣ ⧸ (skolemNoetherInnerAutHom K A).ker) ≃* (A ≃ₐ[K] A)`.

## Main results

* `PaperLib.RingTheory.DivisionRing.skolemNoether_subalgebraEquiv_extends_inner`,
  `PaperLib.RingTheory.DivisionRing.skolemNoether_innerAutHom_apply`,
  `PaperLib.RingTheory.DivisionRing.skolemNoether_innerAutHom_symm_apply`,
  `PaperLib.RingTheory.DivisionRing.skolemNoether_innerAutHom_algebraMap`,
  `PaperLib.RingTheory.DivisionRing.skolemNoether_subalgebraEquiv_extends_algEquiv`,
  `PaperLib.RingTheory.DivisionRing.skolemNoether_innerAutHom_surjective`: inner conjugation
  identities, extension of simple subalgebra isomorphisms, and surjectivity of inner
  conjugation.
* `PaperLib.RingTheory.DivisionRing.doubleCentralizer_simpleSubalgebra_dimProd`,
  `PaperLib.RingTheory.DivisionRing.doubleCentralizer_simpleSubalgebra_isSimple`,
  `PaperLib.RingTheory.DivisionRing.doubleCentralizer_subfield_isCentral`,
  `PaperLib.RingTheory.DivisionRing.doubleCentralizer_subfield_isSimple`,
  `PaperLib.RingTheory.DivisionRing.doubleCentralizer_subfield_bicommutant`: double centralizer
  theory with ambient centrality.
* `PaperLib.RingTheory.DivisionRing.centralDivisionAlg_subalgebra_finrank_le_deg`,
  `PaperLib.RingTheory.DivisionRing.centralDivisionAlg_maximalSubfield_centralizer_eq_self`,
  `PaperLib.RingTheory.DivisionRing.csa_wedderburn_matrix_deg`: subfield degree bound, maximal
  subfield characterization, and Wedderburn degree decomposition.
* `PaperLib.RingTheory.DivisionRing.csa_nonempty_algEquiv_of_mk_eq_mk_of_deg_eq`,
  `PaperLib.RingTheory.DivisionRing.crossedProduct_realization_of_deg_eq_finrank`,
  `PaperLib.RingTheory.DivisionRing.crossedProduct_realization_of_subfield`,
  `PaperLib.RingTheory.DivisionRing.brauer_orderOf_dvd_index`,
  `PaperLib.RingTheory.DivisionRing.brauer_orderOf_dvd_deg`,
  `PaperLib.RingTheory.DivisionRing.brauer_pow_deg_eq_one_divisionRing`: crossed-product
  realization and CSA Brauer period--index divisibility.

## References

* [B. Farb and R. K. Dennis, *Noncommutative Algebra*][bensonfarb1993] (1993), Graduate Texts in
  Mathematics 144, Springer, Ch. 3--4, doi:10.1007/978-1-4612-0889-1.
* [N. Jacobson, *Basic algebra. II*][jacobson1989] (1989), 2nd ed., W. H. Freeman and Company,
  New York, Ch. 4, ISBN 0-7167-1933-9, MR1009787.
* R. S. Pierce, *Associative Algebras* (1982), Graduate Texts in Mathematics 88, Springer-Verlag,
  Ch. 12--14.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), Cambridge
  Studies in Advanced Mathematics 101, Cambridge University Press, Ch. 2 & Ch. 4.

## Tags

Skolem-Noether, double centralizer, central simple algebra, division algebra, maximal subfield,
crossed product, Brauer group, Schur index
-/

public section

namespace PaperLib.RingTheory.DivisionRing

open scoped TensorProduct _root_.Quaternion IsMulCommutative

universe u v

/-! ### 1. Skolem--Noether Subalgebra Extension and Inner Automorphisms -/

section SkolemNoether

/-- **Extension of subalgebra isomorphisms to inner conjugation**: every `K`-algebra isomorphism
`φ : B₁ ≃ₐ[K] B₂` between simple subalgebras of a finite-dimensional central simple `K`-algebra `A`
is given by conjugation by a unit of `A`. -/
theorem skolemNoether_subalgebraEquiv_extends_inner {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (B₁ B₂ : Subalgebra K A) [IsSimpleRing B₁] (φ : B₁ ≃ₐ[K] B₂) :
    ∃ u : Aˣ, ∀ x : B₁, (φ x : A) = (u : A) * (x : A) * (↑u⁻¹ : A) :=
  PaperLib.Algebra.skolemNoether_of_isCentral_target K B₁.val (B₂.val.comp φ.toAlgHom)

/-- The group homomorphism `Aˣ →* (A ≃ₐ[K] A)` sending each unit `u : Aˣ` to conjugation
`x ↦ u * x * u⁻¹`. -/
def skolemNoetherInnerAutHom (K A : Type*) [CommSemiring K] [Ring A] [Algebra K A] :
    Aˣ →* (A ≃ₐ[K] A) where
  toFun u :=
    { toFun := fun x ↦ (u : A) * x * (↑u⁻¹ : A)
      invFun := fun x ↦ (↑u⁻¹ : A) * x * (u : A)
      left_inv := fun x ↦ by
        dsimp only
        rw [mul_assoc (↑u⁻¹ : A), mul_assoc ((u : A) * x), Units.inv_mul, mul_one,
          ← mul_assoc (↑u⁻¹ : A), Units.inv_mul, one_mul]
      right_inv := fun x ↦ by
        dsimp only
        rw [mul_assoc (u : A), mul_assoc ((↑u⁻¹ : A) * x), Units.mul_inv, mul_one,
          ← mul_assoc (u : A), Units.mul_inv, one_mul]
      map_mul' := fun x y ↦ by
        simp only [mul_assoc]
        congr 2
        rw [← mul_assoc (↑u⁻¹ : A), Units.inv_mul, one_mul]
      map_add' := fun x y ↦ by simp only [mul_add, add_mul]
      commutes' := fun r ↦ by
        rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one] }
  map_one' := AlgEquiv.ext fun x ↦ by simp only [Units.val_one, one_mul, inv_one, mul_one]; rfl
  map_mul' u v := AlgEquiv.ext fun x ↦ by
    simp only [AlgEquiv.coe_mk, Equiv.coe_fn_mk, AlgEquiv.mul_apply, Units.val_mul, mul_inv_rev,
      mul_assoc]

/-- Conjugating by `u : Aˣ` via `skolemNoetherInnerAutHom` acts by `x ↦ u * x * u⁻¹`. -/
@[simp]
theorem skolemNoether_innerAutHom_apply {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (u : Aˣ) (x : A) :
    skolemNoetherInnerAutHom K A u x = (u : A) * x * (↑u⁻¹ : A) := by
  simp [skolemNoetherInnerAutHom]

/-- The inverse of `skolemNoetherInnerAutHom K A u` acts by `x ↦ u⁻¹ * x * u`. -/
@[simp]
theorem skolemNoether_innerAutHom_symm_apply {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (u : Aˣ) (x : A) :
    (skolemNoetherInnerAutHom K A u).symm x = (↑u⁻¹ : A) * x * (u : A) := by
  simp [skolemNoetherInnerAutHom]

/-- Conjugation by the image of a scalar unit `r : Kˣ` under `algebraMap K A` is trivial. -/
@[simp]
theorem skolemNoether_innerAutHom_algebraMap {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (r : Kˣ) :
    skolemNoetherInnerAutHom K A (Units.map (algebraMap K A : K →* A) r) = 1 := by
  ext x
  have hcomm : algebraMap K A (r : K) * x = x * algebraMap K A (r : K) :=
    Algebra.commutes (r : K) x
  have hmap : ((Units.map (algebraMap K A : K →* A) r : Aˣ) : A) = algebraMap K A (r : K) :=
    rfl
  rw [skolemNoether_innerAutHom_apply, AlgEquiv.one_apply, hmap, hcomm, mul_assoc, ← hmap,
    Units.mul_inv, mul_one]

/-- **Extension of subalgebra isomorphisms to inner ambient automorphisms**: every `K`-algebra
isomorphism `φ : B₁ ≃ₐ[K] B₂` between simple subalgebras of a finite-dimensional central simple
`K`-algebra `A` extends to an inner `K`-algebra automorphism of `A`. -/
theorem skolemNoether_subalgebraEquiv_extends_algEquiv {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (B₁ B₂ : Subalgebra K A) [IsSimpleRing B₁] (φ : B₁ ≃ₐ[K] B₂) :
    ∃ e : A ≃ₐ[K] A, (∃ u : Aˣ, ∀ y : A, e y = (u : A) * y * (↑u⁻¹ : A)) ∧
      ∀ x : B₁, e (x : A) = (φ x : A) := by
  obtain ⟨u, hu⟩ := skolemNoether_subalgebraEquiv_extends_inner B₁ B₂ φ
  refine ⟨skolemNoetherInnerAutHom K A u, ⟨u, fun y ↦ skolemNoether_innerAutHom_apply u y⟩,
    fun x ↦ ?_⟩
  rw [skolemNoether_innerAutHom_apply, ← hu x]

/-- For a finite-dimensional central simple `K`-algebra `A`, `skolemNoetherInnerAutHom K A` is
surjective onto `A ≃ₐ[K] A`. -/
theorem skolemNoether_innerAutHom_surjective {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    Function.Surjective (skolemNoetherInnerAutHom K A) := by
  intro e
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv K e
  refine ⟨u, AlgEquiv.ext fun x ↦ ?_⟩
  rw [skolemNoether_innerAutHom_apply, ← hu x]

/-- A unit lies in the kernel of `skolemNoetherInnerAutHom K A` if and only if it belongs to the
center `Subalgebra.center K A`. -/
theorem skolemNoether_mem_ker_innerAutHom_iff {K A : Type*} [CommSemiring K] [Ring A]
    [Algebra K A] (u : Aˣ) :
    u ∈ (skolemNoetherInnerAutHom K A).ker ↔ (u : A) ∈ Subalgebra.center K A := by
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, Subalgebra.mem_center_iff]
  refine forall_congr' fun x ↦ ?_
  rw [skolemNoether_innerAutHom_apply, AlgEquiv.one_apply]
  constructor
  · intro h
    have hmul : (u : A) * x * (↑u⁻¹ : A) * (u : A) = x * (u : A) := congrArg (· * (u : A)) h
    rwa [mul_assoc ((u : A) * x), Units.inv_mul, mul_one, eq_comm] at hmul
  · intro h
    rw [← h, mul_assoc, Units.mul_inv, mul_one]

/-- For a central `K`-algebra `A` over a field `K`, the kernel of conjugation consists precisely
of units in the image of `algebraMap K A`. -/
theorem skolemNoether_mem_ker_innerAutHom_iff_range {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] (u : Aˣ) :
    u ∈ (skolemNoetherInnerAutHom K A).ker ↔
      ∃ r : Kˣ, u = Units.map (algebraMap K A).toMonoidHom r := by
  rw [skolemNoether_mem_ker_innerAutHom_iff]
  constructor
  · intro hu
    have hbot : (u : A) ∈ (⊥ : Subalgebra K A) := Algebra.IsCentral.center_eq_bot K A ▸ hu
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hbot
    by_cases ha0 : a = 0
    · have hu0 : (u : A) = 0 := by rw [← ha, ha0, map_zero]
      have h10 : (1 : A) = 0 := by simpa [hu0] using u.mul_inv.symm
      have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
      exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
    · refine ⟨Units.mk0 a ha0, Units.ext ?_⟩
      simp [Units.coe_map, ha]
  · rintro ⟨r, rfl⟩
    simp [Units.coe_map]

private noncomputable def kerUnitToCenterUnit {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (u : (skolemNoetherInnerAutHom K A).ker) : (Subalgebra.center K A)ˣ where
  val := ⟨(u.1 : A), (skolemNoether_mem_ker_innerAutHom_iff u.1).mp u.2⟩
  inv := ⟨(↑u.1⁻¹ : A), (skolemNoether_mem_ker_innerAutHom_iff u.1⁻¹).mp (inv_mem u.2)⟩
  val_inv := Subtype.ext (Units.mul_inv u.1)
  inv_val := Subtype.ext (Units.inv_mul u.1)

/-- Canonical isomorphism identifying `Kˣ` with the kernel of `skolemNoetherInnerAutHom K A`
when `A` is a simple central `K`-algebra over a field `K`. -/
noncomputable def skolemNoetherBaseUnitsMulEquivKer (K A : Type*) [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] :
    Kˣ ≃* (skolemNoetherInnerAutHom K A).ker where
  toFun r :=
    ⟨Units.map (algebraMap K A).toMonoidHom r,
      (skolemNoether_mem_ker_innerAutHom_iff_range _).mpr ⟨r, rfl⟩⟩
  invFun u := Units.map (TauCeti.centerAlgEquivOfIsCentral K A).toMonoidHom
    (kerUnitToCenterUnit u)
  left_inv r := Units.ext <| by
    change TauCeti.centerAlgEquivOfIsCentral K A
      ⟨algebraMap K A (r : K), Subalgebra.algebraMap_mem (Subalgebra.center K A) (r : K)⟩ =
      (r : K)
    have hsymm : (⟨algebraMap K A (r : K),
        Subalgebra.algebraMap_mem (Subalgebra.center K A) (r : K)⟩ : Subalgebra.center K A) =
        (TauCeti.centerAlgEquivOfIsCentral K A).symm (r : K) :=
      Subtype.ext (TauCeti.coe_centerAlgEquivOfIsCentral_symm K A (r : K)).symm
    rw [hsymm, AlgEquiv.apply_symm_apply]
  right_inv u := Subtype.ext <| Units.ext <| by
    change algebraMap K A (TauCeti.centerAlgEquivOfIsCentral K A
      ⟨(u.1 : A), (skolemNoether_mem_ker_innerAutHom_iff u.1).mp u.2⟩) = (u.1 : A)
    exact TauCeti.algebraMap_centerAlgEquivOfIsCentral K A _
  map_mul' r s := Subtype.ext (Units.ext (map_mul _ _ _))

/-- Evaluating `skolemNoetherBaseUnitsMulEquivKer` on `r : Kˣ` embeds `r` into `Aˣ` via
`algebraMap K A`. -/
@[simp]
theorem skolemNoether_baseUnitsMulEquivKer_apply {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] (r : Kˣ) :
    ((skolemNoetherBaseUnitsMulEquivKer K A r : Aˣ) : A) = algebraMap K A (r : K) := by
  simp [skolemNoetherBaseUnitsMulEquivKer]

/-- Applying `algebraMap K A` to the inverse of `skolemNoetherBaseUnitsMulEquivKer` recovers
the underlying element of `A`. -/
@[simp]
theorem skolemNoether_baseUnitsMulEquivKer_coe_symm_apply {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    (u : (skolemNoetherInnerAutHom K A).ker) :
    algebraMap K A (((skolemNoetherBaseUnitsMulEquivKer K A).symm u : Kˣ) : K) = (u.1 : A) :=
  TauCeti.algebraMap_centerAlgEquivOfIsCentral K A _

/-- **Skolem--Noether isomorphism**: for a finite-dimensional central simple `K`-algebra `A`,
conjugation induces an isomorphism `Aˣ ⧸ ker(innerAutHom) ≃* (A ≃ₐ[K] A)`. -/
noncomputable def skolemNoetherQuotientUnitsMulEquivAut (K A : Type*) [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    (Aˣ ⧸ (skolemNoetherInnerAutHom K A).ker) ≃* (A ≃ₐ[K] A) :=
  QuotientGroup.quotientKerEquivOfSurjective (skolemNoetherInnerAutHom K A)
    skolemNoether_innerAutHom_surjective

/-- Evaluating `skolemNoetherQuotientUnitsMulEquivAut` at the coset of `u : Aˣ` recovers
conjugation by `u`. -/
@[simp]
theorem skolemNoether_quotientUnitsMulEquivAut_mk {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (u : Aˣ) :
    skolemNoetherQuotientUnitsMulEquivAut K A (QuotientGroup.mk u) =
      skolemNoetherInnerAutHom K A u := by
  dsimp only [skolemNoetherQuotientUnitsMulEquivAut]
  rw [QuotientGroup.quotientKerEquivOfSurjective]
  rfl

end SkolemNoether

/-! ### 2. Double Centralizer Theorem -/

section DoubleCentralizer

/-- **Double centralizer dimension product**: for any simple `K`-subalgebra `B` of a
finite-dimensional central simple `K`-algebra `A`,
`Module.finrank K B * Module.finrank K (Subalgebra.centralizer K (B : Set A)) = Module.finrank K A`.
-/
theorem doubleCentralizer_simpleSubalgebra_dimProd {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (B : Subalgebra K A) [IsSimpleRing B] :
    Module.finrank K B * Module.finrank K (Subalgebra.centralizer K (B : Set A)) =
      Module.finrank K A := by
  have : IsSimpleRing (↥B ⊗[K] Aᵐᵒᵖ) :=
    IsSimpleRing.tensorProduct_of_isCentral_right K (↥B) Aᵐᵒᵖ
  exact TauCeti.finrank_mul_finrank_centralizer_of_isSimpleRing_tensorProduct_mulOpposite B

/-- **Simplicity of the centralizer**: the centralizer of any simple `K`-subalgebra `B` of a
finite-dimensional central simple `K`-algebra `A` is a simple ring. -/
theorem doubleCentralizer_simpleSubalgebra_isSimple {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (B : Subalgebra K A) [IsSimpleRing B] :
    IsSimpleRing (Subalgebra.centralizer K (B : Set A)) := by
  have : IsSimpleRing (↥B ⊗[K] Aᵐᵒᵖ) :=
    IsSimpleRing.tensorProduct_of_isCentral_right K (↥B) Aᵐᵒᵖ
  exact B.isSimpleRing_centralizer_of_isSimpleRing_tensorProduct

/-- **Centrality of the centralizer of a subfield subalgebra**: if `L` is a commutative subfield
subalgebra of a finite-dimensional central simple `K`-algebra `A`, then `C_A(L)` is central over
`L`. -/
theorem doubleCentralizer_subfield_isCentral {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (L : Subalgebra K A) [IsMulCommutative L] (hL : IsField ↥L) :
    Algebra.IsCentral L (Subalgebra.centralizer K (L : Set A)) := by
  have : IsSimpleRing L := (isSimpleRing_iff_isField L).2 hL
  exact Subalgebra.isCentral_centralizer L

/-- **Simplicity of the centralizer of a subfield subalgebra**: if `L` is a subfield subalgebra of
a finite-dimensional central simple `K`-algebra `A`, then `C_A(L)` is simple. -/
theorem doubleCentralizer_subfield_isSimple {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (L : Subalgebra K A) (hL : IsField ↥L) :
    IsSimpleRing (Subalgebra.centralizer K (L : Set A)) := by
  have : IsMulCommutative L := ⟨⟨hL.mul_comm⟩⟩
  have : IsSimpleRing L := (isSimpleRing_iff_isField L).2 hL
  exact doubleCentralizer_simpleSubalgebra_isSimple L

/-- **Bicommutant identity for a subfield subalgebra**: `C_A(C_A(L)) = L`. -/
theorem doubleCentralizer_subfield_bicommutant {K A : Type*} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (L : Subalgebra K A) (hL : IsField ↥L) :
    Subalgebra.centralizer K (Subalgebra.centralizer K (L : Set A) : Set A) = L := by
  have : IsMulCommutative L := ⟨⟨hL.mul_comm⟩⟩
  have : IsSimpleRing L := (isSimpleRing_iff_isField L).2 hL
  exact Subalgebra.centralizer_centralizer_of_isSimpleRing L

end DoubleCentralizer

/-! ### 3. Central Division Algebras, Maximal Subfield Splitting, and Wedderburn -/

section DivisionAlgebraAndMaximalSubfield

/-- Every subfield subalgebra `L` of a finite-dimensional central division `K`-algebra `D` has
degree at most `deg K D`. -/
theorem centralDivisionAlg_subalgebra_finrank_le_deg {K D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (L : Subalgebra K D) (hL : IsField ↥L) :
    Module.finrank K L ≤ TauCeti.Algebra.deg K D := by
  let _ : Field ↥L := hL.toField
  exact TauCeti.Algebra.finrank_le_deg L.val

/-- **Maximal subfield characterization**: for a subfield subalgebra `L` of a finite-dimensional
central division `K`-algebra `D`, `[L : K] = deg K D ↔ C_D(L) = L`. -/
theorem centralDivisionAlg_maximalSubfield_centralizer_eq_self {K D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (L : Subalgebra K D) (hL : IsField ↥L) :
    Module.finrank K L = TauCeti.Algebra.deg K D ↔
      Subalgebra.centralizer K (L : Set D) = L := by
  have hdim := TauCeti.finrank_mul_finrank_centralizer_of_isField L hL
  have hsq : TauCeti.Algebra.deg K D ^ 2 = Module.finrank K D := TauCeti.Algebra.deg_sq K D
  let _ : Field ↥L := hL.toField
  constructor
  · intro hdeg
    have hmul : Module.finrank K L * Module.finrank K (Subalgebra.centralizer K (L : Set D)) =
        Module.finrank K L * Module.finrank K L := by
      rw [hdim, ← hsq, hdeg, sq]
    have hfin : Module.finrank K (Subalgebra.centralizer K (L : Set D)) = Module.finrank K L :=
      Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
    have hle : L ≤ Subalgebra.centralizer K (L : Set D) := by
      intro x hx
      rw [Subalgebra.mem_centralizer_iff]
      intro y hy
      exact congrArg Subtype.val (hL.mul_comm ⟨y, hy⟩ ⟨x, hx⟩)
    exact (Subalgebra.eq_of_le_of_finrank_eq hle hfin.symm).symm
  · intro hcent
    rw [hcent] at hdim
    have hpow : Module.finrank K L ^ 2 = TauCeti.Algebra.deg K D ^ 2 := by
      rw [sq, hdim, hsq]
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hpow

/-- **Wedderburn degree presentation**: every finite-dimensional central simple `K`-algebra `A` is
isomorphic to `Matrix (Fin n) (Fin n) D` for a central division `K`-algebra `D` and `n ≠ 0`, with
`deg K A = n * deg K D`. -/
theorem csa_wedderburn_matrix_deg (K : Type*) [Field K] (A : Type u)
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D) (_ : Algebra K D)
      (_ : Algebra.IsCentral K D) (_ : FiniteDimensional K D),
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) ∧
        TauCeti.Algebra.deg K A = n * TauCeti.Algebra.deg K D := by
  obtain ⟨n, hn, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  let _ := hDdiv
  let _ := hDalg
  let _ := hDcent
  let _ := hDfin
  exact ⟨n, hn, D, inferInstance, inferInstance, inferInstance, inferInstance, ⟨e⟩,
    TauCeti.Algebra.deg_eq_mul_deg_of_algEquiv_matrix e⟩

end DivisionAlgebraAndMaximalSubfield

/-! ### 4. Crossed-Product Realization and CSA Period--Index Divisibility -/

section CrossedProductAndBrauerPeriod

/-- **Isomorphism from equal Brauer class and equal degree**: two finite-dimensional central simple
`K`-algebras with the same Brauer class and the same degree are isomorphic as `K`-algebras. -/
theorem csa_nonempty_algEquiv_of_mk_eq_mk_of_deg_eq {K : Type u} {A B : Type v} [Field K]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [Ring B] [Algebra K B] [Algebra.IsCentral K B] [IsSimpleRing B] [FiniteDimensional K B]
    (hmk : TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B))
    (hdeg : TauCeti.Algebra.deg K A = TauCeti.Algebra.deg K B) :
    Nonempty (A ≃ₐ[K] B) := by
  obtain ⟨m, hm, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨eA⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  obtain ⟨r, hr, E, hEdiv, hEalg, hEcent, hEfin, -, ⟨eB⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K B
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  let _ := hEdiv; let _ := hEalg; let _ := hEcent; let _ := hEfin
  have hmkD : TauCeti.BrauerGroup.mk (TauCeti.CSA.of K D) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of K E) := by
    have h1 : TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A) =
        TauCeti.BrauerGroup.mk (TauCeti.CSA.of K D) := by
      calc
        TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A)
            = TauCeti.BrauerGroup.mk (TauCeti.CSA.matrix (TauCeti.CSA.of K D) m) :=
              TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv eA
        _ = TauCeti.BrauerGroup.mk (TauCeti.CSA.of K D) :=
              TauCeti.BrauerGroup.mk_matrix (K := K) (TauCeti.CSA.of K D) m
    have h2 : TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B) =
        TauCeti.BrauerGroup.mk (TauCeti.CSA.of K E) := by
      calc
        TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)
            = TauCeti.BrauerGroup.mk (TauCeti.CSA.matrix (TauCeti.CSA.of K E) r) :=
              TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv eB
        _ = TauCeti.BrauerGroup.mk (TauCeti.CSA.of K E) :=
              TauCeti.BrauerGroup.mk_matrix (K := K) (TauCeti.CSA.of K E) r
    exact h1.symm.trans (hmk.trans h2)
  obtain ⟨eDE⟩ := TauCeti.BrauerGroup.nonempty_algEquiv_of_mk_eq_mk hmkD
  have hdegDE : TauCeti.Algebra.deg K D = TauCeti.Algebra.deg K E :=
    TauCeti.Algebra.deg_eq_of_algEquiv eDE
  have hm_eq_r : m = r := by
    have hA : TauCeti.Algebra.deg K A = m * TauCeti.Algebra.deg K D :=
      TauCeti.Algebra.deg_eq_mul_deg_of_algEquiv_matrix eA
    have hB : TauCeti.Algebra.deg K B = r * TauCeti.Algebra.deg K E :=
      TauCeti.Algebra.deg_eq_mul_deg_of_algEquiv_matrix eB
    have hmul : m * TauCeti.Algebra.deg K D = r * TauCeti.Algebra.deg K D := by
      rw [← hA, hdeg, hB, hdegDE]
    exact Nat.eq_of_mul_eq_mul_right (TauCeti.Algebra.deg_pos K D) hmul
  subst hm_eq_r
  exact ⟨eA.trans ((eDE.mapMatrix (m := Fin m)).trans eB.symm)⟩

/-- **Crossed product realization theorem**: every finite-dimensional central simple `K`-algebra
`A` split by a finite Galois extension `L/K` with `deg K A = [L : K]` is isomorphic as a
`K`-algebra to `CrossedProduct c` for some `2`-cocycle `c : TwoCocycle K L`. -/
theorem crossedProduct_realization_of_deg_eq_finrank {K L A : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hsplit : TauCeti.Algebra.IsSplittingField K A L)
    (hdeg : TauCeti.Algebra.deg K A = Module.finrank K L) :
    ∃ c : TauCeti.TwoCocycle K L, Nonempty (A ≃ₐ[K] TauCeti.CrossedProduct c) := by
  obtain ⟨c, hc⟩ := TauCeti.BrauerGroup.exists_crossedProductClass_eq_of_isSplittingField hsplit
  rw [TauCeti.BrauerGroup.crossedProductClass_def] at hc
  refine ⟨c, csa_nonempty_algEquiv_of_mk_eq_mk_of_deg_eq hc.symm ?_⟩
  rw [hdeg,
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq (TauCeti.CrossedProduct.finrank_eq_finrank_sq c)]

/-- **Crossed product realization from a Galois maximal subfield**: if a finite Galois extension
`L/K` embeds into a finite-dimensional central simple `K`-algebra `A` with `[L : K] = deg K A`,
then `A ≃ₐ[K] CrossedProduct c` for some `2`-cocycle `c : TwoCocycle K L`. -/
theorem crossedProduct_realization_of_subfield {K L A : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (f : L →ₐ[K] A) (hdeg : Module.finrank K L = TauCeti.Algebra.deg K A) :
    ∃ c : TauCeti.TwoCocycle K L, Nonempty (A ≃ₐ[K] TauCeti.CrossedProduct c) :=
  crossedProduct_realization_of_deg_eq_finrank
    (TauCeti.Algebra.isSplittingField_of_finrank_eq_deg f hdeg) hdeg.symm

/-- **Brauer period divides index**: for any finite-dimensional central simple `K`-algebra `A`,
the order of its Brauer class divides `TauCeti.Algebra.index K A`. -/
theorem brauer_orderOf_dvd_index (K : Type u) [Field K] (A : Type u)
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    _root_.orderOf (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A)) ∣
      TauCeti.Algebra.index K A := by
  rw [← PaperLib.BrauerGroup.index_mk (TauCeti.CSA.of K A)]
  exact TauCeti.BrauerGroup.orderOf_dvd_index (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A))

/-- **Brauer period divides degree**: for any finite-dimensional central simple `K`-algebra `A`,
the order of its Brauer class divides `TauCeti.Algebra.deg K A`. -/
theorem brauer_orderOf_dvd_deg (K : Type u) [Field K] (A : Type u)
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    _root_.orderOf (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K A)) ∣ TauCeti.Algebra.deg K A :=
  (brauer_orderOf_dvd_index K A).trans (TauCeti.Algebra.index_dvd_deg K A)

/-- For any finite-dimensional central division `K`-algebra `D` of degree `d`, `[D] ^ d = 1` in
`BrauerGroup K`. -/
theorem brauer_pow_deg_eq_one_divisionRing (K : Type u) [Field K] (D : Type u)
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K D)) ^ TauCeti.Algebra.deg K D = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (brauer_orderOf_dvd_deg K D)

end CrossedProductAndBrauerPeriod

/-! ### 5. Concrete Examples and Sharpness Controls -/

section Examples

-- Real Hamilton quaternions `ℍ[ℝ]`: invariants, maximal subfield splitting by `ℂ`,
-- Brauer order `2`, and conjugation by `j` acting as complex conjugation.
example :
    Module.finrank ℝ ℍ[ℝ] = 2 ^ 2 ∧
      TauCeti.Algebra.deg ℝ ℍ[ℝ] = 2 ∧
      TauCeti.Algebra.index ℝ ℍ[ℝ] = 2 := by
  have h4 : Module.finrank ℝ ℍ[ℝ] = 2 ^ 2 := by
    rw [_root_.Quaternion.finrank_eq_four]
    norm_num
  have hdeg : TauCeti.Algebra.deg ℝ ℍ[ℝ] = 2 :=
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq h4
  have hidx : TauCeti.Algebra.index ℝ ℍ[ℝ] = 2 := by
    rw [TauCeti.Algebra.index_eq_deg_of_divisionRing, hdeg]
  exact ⟨h4, hdeg, hidx⟩

example :
    Module.finrank ℝ ℂ = TauCeti.Algebra.deg ℝ ℍ[ℝ] ∧
      TauCeti.Algebra.IsSplittingField ℝ ℍ[ℝ] ℂ ∧
      Nonempty (ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdeg : Module.finrank ℝ ℂ = TauCeti.Algebra.deg ℝ ℍ[ℝ] := by
    rw [Complex.finrank_real_complex,
      TauCeti.Algebra.deg_eq_of_finrank_eq_sq (n := 2)
        (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)]
  refine ⟨hdeg, TauCeti.Algebra.isSplittingField_of_finrank_eq_deg
    _root_.Quaternion.ofComplex hdeg, ⟨TauCeti.Quaternion.complexTensorAlgEquivMatrix⟩⟩

example :
    _root_.orderOf (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ])) = 2 ∧
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℝ ℍ[ℝ]) ≠ 1 :=
  ⟨TauCeti.Quaternion.orderOf_mk_eq_two, TauCeti.Quaternion.mk_ne_one⟩

example :
    ∃ u : ℍ[ℝ]ˣ, ∀ z : ℂ,
      _root_.Quaternion.ofComplex (Complex.conjAe z) =
        (u : ℍ[ℝ]) * _root_.Quaternion.ofComplex z * (↑u⁻¹ : ℍ[ℝ]) := by
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hj : j * (-j) = 1 := by ext <;> simp [j]
  let u : ℍ[ℝ]ˣ := Units.mkOfMulEqOne j (-j) hj
  have huval : (u : ℍ[ℝ]) = j := Units.val_mkOfMulEqOne hj
  have huinv : (↑u⁻¹ : ℍ[ℝ]) = -j :=
    Units.inv_eq_of_mul_eq_one_right (by rw [huval]; exact hj)
  refine ⟨u, fun z ↦ ?_⟩
  rw [huval, huinv]
  ext <;> simp [j, _root_.Quaternion.coe_ofComplex]

-- Sharpness of `orderOf < deg` on `Matrix (Fin 2) (Fin 2) ℚ`.
example :
    TauCeti.Algebra.deg ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 2 ∧
      TauCeti.Algebra.index ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 1 ∧
      _root_.orderOf (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) = 1 ∧
      _root_.orderOf (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) <
        TauCeti.Algebra.deg ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  have hdeg : TauCeti.Algebra.deg ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 2 := by
    rw [TauCeti.Algebra.deg_matrix, TauCeti.Algebra.deg_self, mul_one]
  have hidx : TauCeti.Algebra.index ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
    rw [TauCeti.Algebra.index_matrix, TauCeti.Algebra.index_eq_deg_of_divisionRing,
      TauCeti.Algebra.deg_self]
  have hord : _root_.orderOf
      (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) = 1 := by
    have hsplit : TauCeti.Algebra.IsSplittingField ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ :=
      TauCeti.Algebra.isSplittingField_matrix ℚ ℚ 2
    have hmk : TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) = 1 :=
      (TauCeti.BrauerGroup.mk_eq_one_iff_isSplittingField ℚ (Matrix (Fin 2) (Fin 2) ℚ)).2 hsplit
    rw [hmk, orderOf_one]
  exact ⟨hdeg, hidx, hord, by rw [hord, hdeg]; norm_num⟩

-- Non-central failure of Skolem--Noether, dimension product, and bicommutant on `ℂ / ℝ`.
example :
    ¬ ∃ u : ℂˣ, ∀ z : ℂ, Complex.conjAe z = (u : ℂ) * z * (↑u⁻¹ : ℂ) := by
  rintro ⟨u, hu⟩
  have h := hu Complex.I
  rw [mul_comm (u : ℂ) Complex.I, mul_assoc, u.mul_inv, mul_one] at h
  have hI : Complex.conjAe Complex.I = -Complex.I := by simp
  rw [hI] at h
  have him : (-1 : ℝ) = 1 := by simpa using congrArg Complex.im h
  norm_num at him

example :
    Module.finrank ℝ (⊤ : Subalgebra ℝ ℂ) *
        Module.finrank ℝ (Subalgebra.centralizer ℝ ((⊤ : Subalgebra ℝ ℂ) : Set ℂ)) ≠
      Module.finrank ℝ ℂ := by
  have hcent : Subalgebra.centralizer ℝ ((⊤ : Subalgebra ℝ ℂ) : Set ℂ) = ⊤ :=
    eq_top_iff.2 fun z _ ↦ (Subalgebra.mem_centralizer_iff ℝ).2 fun w _ ↦ mul_comm w z
  have htop : Module.finrank ℝ (⊤ : Subalgebra ℝ ℂ) = 2 := by
    rw [(Subalgebra.topEquiv (R := ℝ) (A := ℂ)).toLinearEquiv.finrank_eq,
      Complex.finrank_real_complex]
  rw [hcent, htop, Complex.finrank_real_complex]
  norm_num

example :
    Subalgebra.centralizer ℝ
        (Subalgebra.centralizer ℝ ((⊥ : Subalgebra ℝ ℂ) : Set ℂ) : Set ℂ) ≠
      (⊥ : Subalgebra ℝ ℂ) := by
  have hbot : Subalgebra.centralizer ℝ ((⊥ : Subalgebra ℝ ℂ) : Set ℂ) = ⊤ :=
    (Subalgebra.centralizer_eq_top_iff_subset ℝ).2 (by simp)
  have hcent : Subalgebra.centralizer ℝ ((⊤ : Subalgebra ℝ ℂ) : Set ℂ) = ⊤ :=
    eq_top_iff.2 fun z _ ↦ (Subalgebra.mem_centralizer_iff ℝ).2 fun w _ ↦ mul_comm w z
  rw [hbot, hcent]
  intro h
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (h ▸ (Algebra.mem_top : Complex.I ∈ (⊤ : Subalgebra ℝ ℂ)))
  simpa using congrArg Complex.im hr

end Examples

end PaperLib.RingTheory.DivisionRing
