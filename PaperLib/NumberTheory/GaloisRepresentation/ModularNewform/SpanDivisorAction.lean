module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.GraphPlaceExtension

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import Mathlib.RingTheory.TensorProduct.Maps
import PaperLib.FieldTheory.FunctionField.ConstantExtensionNorm
import PaperLib.FieldTheory.FunctionField.WeilReciprocity
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental

/-!
# Divisorial Correspondence Actions, Base Change, and Span Specialization

Let `k` be an algebraically closed field of characteristic zero, `F / k` an algebraic function
field, and `K / k` an algebraically closed extension. This module defines the divisor-level
correspondence action `spanDivEnd` of any finite span `(E, ι₁, ι₂)` over `k`, lifts it along
constant base change `F_K = FractionRing (K ⊗[k] F)` via `fracBaseChange`, computes its exact
action on both constant divisors (`spanDivEnd_baseChange_constDiv`) and graph places
(`spanDivEnd_baseChange_graphPlace`), introduces pullback places `placePullback` and the
specialization homomorphism `specDiv`, proves cofinite intertwining of `specDiv` with `spanDivEnd`
(`exists_finset_cofinite_spec_spanDivEnd`), and proves the weak-approximation constant-value
vanishing theorem (`picZeroEnd_eq_zero_of_cofinite_const`).

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Chapters I and III.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces
open PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceExtension
open scoped BigOperators IntermediateField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.SpanDivisorAction

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-! ### 1. Span Divisor Endomorphisms and Base Change -/

section SpanDivEnd

/-- Equivalence of places induced by a `k`-algebra isomorphism `e : F₁ ≃ₐ[k] F₂`. -/
@[expose] noncomputable def placeEquivOfAlgEquiv {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) : Place k F₁ ≃ Place k F₂ :=
  Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun _ ↦ by simp)

theorem placeEquivOfAlgEquiv_valuation_symm {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) (Q : Place k F₂) (x : F₁) :
    ((placeEquivOfAlgEquiv e).symm Q).valuation x = Q.valuation (e x) :=
  Place.valuation_equivOfRingEquiv_symm (RingEquiv.refl k) e.toRingEquiv
    (fun _ ↦ by simp) Q x

theorem placeEquivOfAlgEquiv_ord {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) (P : Place k F₁) (x : F₂) :
    (placeEquivOfAlgEquiv e P).ord x = P.ord (e.symm x) :=
  Place.ord_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
    (fun _ ↦ by simp) P x

/-- Divisor-level correspondence action `e₂⁻¹ ∘ Norm_{E/ι₂(F)} ∘ Conorm_{E/ι₁(F)} ∘ e₁` attached
to a finite span `(E, ι₁, ι₂)` over `k`. -/
noncomputable def spanDivEnd {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (ι₁ ι₂ : F →ₐ[k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] :
    AddMonoid.End (Divisor k F) :=
  let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
  let e₂ : F ≃ₐ[k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
  let eq₁ := placeEquivOfAlgEquiv e₁
  let eq₂ := placeEquivOfAlgEquiv e₂
  (Finsupp.domCongr eq₂).symm.toAddMonoidHom.comp
    ((Divisor.norm ι₂.fieldRange).comp
      ((Divisor.conorm k E).comp
        (Finsupp.domCongr eq₁).toAddMonoidHom))

theorem degree_spanDivEnd {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (hE : IsFunctionField k E) (ι₁ ι₂ : F →ₐ[k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] (D : Divisor k F) :
    Divisor.degree (spanDivEnd ι₁ ι₂ D) = Module.finrank ι₁.fieldRange E * Divisor.degree D := by
  let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
  let e₂ : F ≃ₐ[k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
  let hF₁ : IsFunctionField k ι₁.fieldRange := hE.of_isAlgebraic_top
  change Divisor.degree ((Finsupp.domCongr (placeEquivOfAlgEquiv e₂)).symm
    (Divisor.norm ι₂.fieldRange (Divisor.conorm k E
      (Finsupp.domCongr (placeEquivOfAlgEquiv e₁) D)))) = _
  have hsymm : ∀ C : Divisor k ι₂.fieldRange, Divisor.degree
      ((Finsupp.domCongr (placeEquivOfAlgEquiv e₂)).symm C) = Divisor.degree C := fun C ↦ by
    have h1 := Divisor.degree_domCongr_equivOfRingEquiv (RingEquiv.refl k) e₂.toRingEquiv
      (fun _ ↦ by simp) ((Finsupp.domCongr (placeEquivOfAlgEquiv e₂)).symm C)
    change Divisor.degree ((Finsupp.domCongr (placeEquivOfAlgEquiv e₂))
      ((Finsupp.domCongr (placeEquivOfAlgEquiv e₂)).symm C)) = _ at h1
    rw [AddEquiv.apply_symm_apply] at h1
    exact h1.symm
  rw [hsymm, Divisor.degree_norm,
    Divisor.degree_conorm_of_finrank_eq_one k E hF₁ (Module.finrank_self k)]
  congr 1
  exact Divisor.degree_domCongr_equivOfRingEquiv (RingEquiv.refl k) e₁.toRingEquiv
    (fun _ ↦ by simp) D

theorem degree_spanDivEnd_eq_zero {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (hE : IsFunctionField k E) (ι₁ ι₂ : F →ₐ[k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    {D : Divisor k F} (hD : Divisor.degree D = 0) :
    Divisor.degree (spanDivEnd ι₁ ι₂ D) = 0 := by
  rw [degree_spanDivEnd hE ι₁ ι₂ D, hD, mul_zero]

private theorem degreeZeroClassGroupEquivOfAlgEquiv_divisorClass {k F F' : Type*} [Field k]
    [Field F] [Field F'] [Algebra k F] [Algebra k F'] (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (e : F ≃ₐ[k] F') (D : Divisor k F) (hD : Divisor.degree D = 0) :
    ((degreeZeroClassGroupEquivOfAlgEquiv hF hF' e ⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
        (Divisor.degreeClass hF').ker) : (Place.orderSystem hF').ClassGroup) =
      (Place.orderSystem hF').divisorClass (Finsupp.domCongr (placeEquivOfAlgEquiv e) D) :=
  (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply (RingEquiv.refl k) e.toRingEquiv
    (fun c ↦ e.commutes c) hF hF' _).trans
    (Divisor.classGroupEquivOfRingEquiv_divisorClass (RingEquiv.refl k) e.toRingEquiv
      (fun c ↦ e.commutes c) hF hF' D)

private theorem degreeZeroClassGroupEquivOfAlgEquiv_symm_divisorClass {k F F' : Type*} [Field k]
    [Field F] [Field F'] [Algebra k F] [Algebra k F'] (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (e : F ≃ₐ[k] F') (D : Divisor k F') (hD : Divisor.degree D = 0) :
    (((degreeZeroClassGroupEquivOfAlgEquiv hF hF' e).symm
        ⟨(Place.orderSystem hF').divisorClass D, by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
        (Divisor.degreeClass hF).ker) : (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass
        ((Finsupp.domCongr (placeEquivOfAlgEquiv e)).symm D) :=
  (Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_symm_apply (RingEquiv.refl k) e.toRingEquiv
    (fun c ↦ e.commutes c) hF hF' _).trans
    (Divisor.classGroupEquivOfRingEquiv_symm_divisorClass (RingEquiv.refl k) e.toRingEquiv
      (fun c ↦ e.commutes c) hF hF' D)

/-- `spanDivEnd` lifts `CastelnuovoCorrespondence.spanPicZeroEnd` to divisors. -/
theorem spanPicZeroEnd_divisorClass {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (hF : IsFunctionField k F) (hE : IsFunctionField k E)
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (D : Divisor k F) (hD : Divisor.degree D = 0) :
    (spanPicZeroEnd hF hE ι₁ ι₂
      ⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
        (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass (spanDivEnd ι₁ ι₂ D) := by
  let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
  let e₂ : F ≃ₐ[k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
  let hF₁ : IsFunctionField k ι₁.fieldRange := hE.of_isAlgebraic_top
  let hF₂ : IsFunctionField k ι₂.fieldRange := hE.of_isAlgebraic_top
  let D₁ : Divisor k ι₁.fieldRange := Finsupp.domCongr (placeEquivOfAlgEquiv e₁) D
  have hD₁ : Divisor.degree D₁ = 0 := by
    dsimp only [D₁, placeEquivOfAlgEquiv]
    rw [Divisor.degree_domCongr_equivOfRingEquiv, hD]
  have hstep1 : degreeZeroClassGroupEquivOfAlgEquiv hF hF₁ e₁
      ⟨(Place.orderSystem hF).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ =
      ⟨(Place.orderSystem hF₁).divisorClass D₁, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD₁⟩ :=
    Subtype.ext (degreeZeroClassGroupEquivOfAlgEquiv_divisorClass hF hF₁ e₁ D hD)
  have hD₂ : Divisor.degree (Divisor.conorm k E D₁) = 0 := by
    rw [Divisor.degree_conorm_of_finrank_eq_one k E hF₁ (Module.finrank_self k), hD₁, mul_zero]
  have hstep2 : PaperLib.FunctionField.conormDegreeZeroClassGroup hF₁ hE
      ⟨(Place.orderSystem hF₁).divisorClass D₁, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD₁⟩ =
      ⟨(Place.orderSystem hE).divisorClass (Divisor.conorm k E D₁), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD₂⟩ :=
    Subtype.ext (by rw [PaperLib.FunctionField.coe_conormDegreeZeroClassGroup_apply,
      Divisor.conormClassGroup_divisorClass])
  have hD₃ : Divisor.degree (Divisor.norm ι₂.fieldRange (Divisor.conorm k E D₁)) = 0 := by
    rw [Divisor.degree_norm, hD₂]
  have hstep3 : Divisor.normDegreeZeroClassGroup ι₂.fieldRange hF₂ hE
      ⟨(Place.orderSystem hE).divisorClass (Divisor.conorm k E D₁), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD₂⟩ =
      ⟨(Place.orderSystem hF₂).divisorClass
          (Divisor.norm ι₂.fieldRange (Divisor.conorm k E D₁)), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD₃⟩ :=
    Subtype.ext ((Divisor.coe_normDegreeZeroClassGroup_apply ι₂.fieldRange hF₂ hE _).trans
      (Divisor.normClassGroup_divisorClass ι₂.fieldRange hF₂ hE _))
  change ((degreeZeroClassGroupEquivOfAlgEquiv hF hF₂ e₂).symm
      (Divisor.normDegreeZeroClassGroup ι₂.fieldRange hF₂ hE
        (PaperLib.FunctionField.conormDegreeZeroClassGroup hF₁ hE
          (degreeZeroClassGroupEquivOfAlgEquiv hF hF₁ e₁
            ⟨(Place.orderSystem hF).divisorClass D, _⟩))) : (Place.orderSystem hF).ClassGroup) = _
  rw [hstep1, hstep2, hstep3]
  exact degreeZeroClassGroupEquivOfAlgEquiv_symm_divisorClass hF hF₂ e₂ _ hD₃

theorem spanDivEnd_principal {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (hF : IsFunctionField k F) (hE : IsFunctionField k E)
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (u : Fˣ) :
    ∃ u' : Fˣ, spanDivEnd ι₁ ι₂ (Divisor.principal hF u) = Divisor.principal hF u' := by
  have h0 := spanPicZeroEnd_divisorClass hF hE ι₁ ι₂ (Divisor.principal hF u)
    (Divisor.degree_principal hF u)
  have hcl : (Place.orderSystem hF).divisorClass (Divisor.principal hF u) = 0 :=
    (Place.orderSystem hF).divisorClass_eq_zero_iff.mpr
      ((Divisor.mem_principalSubgroup_iff hF).mpr ⟨u, rfl⟩)
  have hzero :
      (Place.orderSystem hF).divisorClass (spanDivEnd ι₁ ι₂ (Divisor.principal hF u)) = 0 := by
    rw [← h0]
    have hsub : (⟨(Place.orderSystem hF).divisorClass (Divisor.principal hF u),
        by rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass,
          Divisor.degree_principal]⟩ : (Divisor.degreeClass hF).ker) = 0 := Subtype.ext hcl
    rw [hsub, map_zero]; rfl
  obtain ⟨u', hu'⟩ := (Divisor.mem_principalSubgroup_iff hF).mp
    ((Place.orderSystem hF).divisorClass_eq_zero_iff.mp hzero)
  exact ⟨u', hu'.symm⟩

theorem spanDivEnd_ofPoint_of_isAlgClosed {k F E : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] (hE : IsFunctionField k E) (ι₁ ι₂ : F →ₐ[k] E)
    [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E] (P : Place k F) :
    let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
    let e₂ : F ≃ₐ[k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
    let eq₁ := placeEquivOfAlgEquiv e₁
    let eq₂ := placeEquivOfAlgEquiv e₂
    spanDivEnd ι₁ ι₂ (WeilDivisor.ofPoint P) =
      ∑ R ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := E) k ι₁.fieldRange (eq₁ P)).toFinset,
        (Place.ramificationIdx ι₁.fieldRange R : ℤ) •
          WeilDivisor.ofPoint (eq₂.symm (R.restrict k ι₂.fieldRange)) := by
  classical
  intro e₁ e₂ eq₁ eq₂
  change (Finsupp.domCongr eq₂).symm (Divisor.norm ι₂.fieldRange
    (Divisor.conorm k E (Finsupp.domCongr eq₁ (WeilDivisor.ofPoint P)))) = _
  rw [WeilDivisor.domCongr_ofPoint, Divisor.conorm_ofPoint,
    WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [map_zsmul, map_zsmul, Divisor.norm_ofPoint, relativeDegree_eq_one_of_isAlgClosed hE R,
    Nat.cast_one, one_zsmul]
  congr 1
  exact WeilDivisor.domCongr_ofPoint eq₂.symm (R.restrict k ι₂.fieldRange)

private theorem tensorMap_id_injective {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (K : Type*) [Field K] [Algebra k K] (ι : F →ₐ[k] E) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k K) ι) := by
  let b := Module.Basis.ofVectorSpace k K
  intro u₁ u₂ h
  have hsub : Algebra.TensorProduct.map (AlgHom.id k K) ι (u₁ - u₂) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨s, -, hs⟩ := exists_eq_sum_tensorBasisCoord b (u₁ - u₂)
  have h0 : ∑ i ∈ s, b i ⊗ₜ[k] ι (tensorBasisCoord b i (u₁ - u₂)) = 0 := by
    rw [hs, map_sum] at hsub
    simpa only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] using hsub
  have hcoords : ∀ i ∈ s, tensorBasisCoord b i (u₁ - u₂) = 0 := fun i hi ↦ by
    apply ι.injective; rw [map_zero]
    have h1 := congrArg (tensorBasisCoord b i) h0
    rw [map_zero, map_sum, Finset.sum_eq_single i] at h1
    · rw [tensorBasisCoord_tmul, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul] at h1
      exact h1
    · intro j _ hji
      rw [tensorBasisCoord_tmul, Module.Basis.repr_self, Finsupp.single_eq_of_ne hji.symm,
        zero_smul]
    · intro hnot; exact absurd hi hnot
  have hu0 : u₁ - u₂ = 0 := by
    rw [hs]; exact Finset.sum_eq_zero fun i hi ↦ by rw [hcoords i hi, TensorProduct.tmul_zero]
  exact sub_eq_zero.mp hu0

private noncomputable def tensorBaseChangeAlgHom {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (K : Type*) [Field K] [Algebra k K]
    (ι : F →ₐ[k] E) : K ⊗[k] F →ₐ[K] FractionRing (K ⊗[k] E) :=
  { __ := (IsScalarTower.toAlgHom k (K ⊗[k] E) (FractionRing (K ⊗[k] E))).comp
      (Algebra.TensorProduct.map (AlgHom.id k K) ι)
    commutes' := fun c ↦ by
      change algebraMap (K ⊗[k] E) (FractionRing (K ⊗[k] E))
        (Algebra.TensorProduct.map (AlgHom.id k K) ι (c ⊗ₜ[k] 1)) =
        algebraMap K (FractionRing (K ⊗[k] E)) c
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
      exact (IsScalarTower.algebraMap_apply K (K ⊗[k] E) _ c).symm }

private theorem tensorBaseChangeAlgHom_injective {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (K : Type*) [Field K] [Algebra k K]
    (ι : F →ₐ[k] E) :
    Function.Injective (tensorBaseChangeAlgHom K ι) :=
  (IsFractionRing.injective (K ⊗[k] E) _).comp (tensorMap_id_injective K ι)

/-- Base-changed `K`-algebra embedding `FractionRing (K ⊗[k] F) →ₐ[K] FractionRing (K ⊗[k] E)`
induced by `ι : F →ₐ[k] E`. -/
noncomputable def fracBaseChange {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)] (ι : F →ₐ[k] E) :
    FractionRing (K ⊗[k] F) →ₐ[K] FractionRing (K ⊗[k] E) :=
  IsFractionRing.liftAlgHom (R := K) (A := K ⊗[k] F) (K := FractionRing (K ⊗[k] F))
    (g := tensorBaseChangeAlgHom K ι) (tensorBaseChangeAlgHom_injective K ι)

@[simp]
theorem fracBaseChange_algebraMap {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)] (ι : F →ₐ[k] E) (c : K) (f : F) :
    fracBaseChange K ι (algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (c ⊗ₜ[k] f)) =
      algebraMap (K ⊗[k] E) (FractionRing (K ⊗[k] E)) (c ⊗ₜ[k] ι f) :=
  ((IsFractionRing.liftAlgHom_apply (tensorBaseChangeAlgHom_injective K ι) _).trans
    (IsFractionRing.lift_algebraMap (tensorBaseChangeAlgHom_injective K ι) (c ⊗ₜ[k] f))).trans
    (by simp [tensorBaseChangeAlgHom])

theorem fracBaseChange_tensorRightMap {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)] (ι : F →ₐ[k] E) (f : F) :
    fracBaseChange K ι (tensorRightMap k K F f) = tensorRightMap k K E (ι f) := by
  rw [tensorRightMap_apply, tensorRightMap_apply]
  exact fracBaseChange_algebraMap K ι 1 f

private theorem inv_mem_of_finiteDimensional_mul_closed {L E : Type*} [Field L] [Field E]
    [Algebra L E] (M : Submodule L E) [FiniteDimensional L M] (h1 : (1 : E) ∈ M)
    (hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) {a : E} (ha : a ∈ M) : a⁻¹ ∈ M := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [M.zero_mem]
  · let mulA : M →ₗ[L] M :=
      { toFun := fun x ↦ ⟨a * x.1, hmul a ha x.1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (mul_add a x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (mul_smul_comm c a x.1) }
    have hinj : Function.Injective mulA := fun x y h ↦
      Subtype.ext (mul_left_cancel₀ ha0 (congrArg Subtype.val h))
    obtain ⟨⟨w, hw⟩, hwa⟩ := LinearMap.surjective_of_injective hinj ⟨1, h1⟩
    exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hwa)) ▸ hw

private theorem finiteDimensional_and_finrank_le_of_span_top {L E : Type*} [Field L] [Field E]
    [Algebra L E] {n : ℕ} (v : Fin n → E) (hspan : Submodule.span L (Set.range v) = ⊤) :
    FiniteDimensional L E ∧ Module.finrank L E ≤ n := by
  have hfg : (⊤ : Submodule L E).FG := hspan ▸ Submodule.fg_span (Set.finite_range v)
  have hfd : FiniteDimensional L E := Module.finite_def.mpr hfg
  refine ⟨hfd, ?_⟩
  calc Module.finrank L E = Module.finrank L (⊤ : Submodule L E) := (finrank_top L E).symm
    _ = Module.finrank L (Submodule.span L (Set.range v)) := by rw [hspan]
    _ ≤ Fintype.card (Fin n) := finrank_range_le_card v
    _ = n := Fintype.card_fin n

/-- If `[E : ι(F)] < ∞`, then `FractionRing (K ⊗[k] E)` is finite-dimensional over
`(fracBaseChange K ι).fieldRange` of degree at most `[E : ι(F)]`. -/
theorem finiteDimensional_and_finrank_le_fracBaseChange {k F E : Type*} [Field k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)] (ι : F →ₐ[k] E)
    [FiniteDimensional ι.fieldRange E] :
    FiniteDimensional (fracBaseChange K ι).fieldRange (FractionRing (K ⊗[k] E)) ∧
      Module.finrank (fracBaseChange K ι).fieldRange (FractionRing (K ⊗[k] E)) ≤
        Module.finrank ι.fieldRange E := by
  let F_K := FractionRing (K ⊗[k] F)
  let E_K := FractionRing (K ⊗[k] E)
  let L := (fracBaseChange K ι).fieldRange
  let b := Module.finBasis ι.fieldRange E
  let v : Fin (Module.finrank ι.fieldRange E) → E_K := fun i ↦ tensorRightMap k K E (b i)
  set M : Submodule L E_K := Submodule.span L (Set.range v)
  have hmem_E (e : E) : tensorRightMap k K E e ∈ M := by
    rw [← b.sum_repr e, map_sum]
    refine Submodule.sum_mem M fun i _ ↦ ?_
    obtain ⟨f, hf⟩ := (b.repr e i).2
    have hterm : tensorRightMap k K E (b.repr e i • b i) =
        (⟨fracBaseChange K ι (tensorRightMap k K F f),
          ⟨tensorRightMap k K F f, rfl⟩⟩ : L) • v i := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      have h1 : tensorRightMap k K E ((b.repr e i : E)) =
          fracBaseChange K ι (tensorRightMap k K F f) := by
        rw [fracBaseChange_tensorRightMap, ← hf]; rfl
      exact congrArg (· * tensorRightMap k K E (b i)) h1
    rw [hterm]
    exact Submodule.smul_mem M _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmem_tensor (u : K ⊗[k] E) : algebraMap (K ⊗[k] E) E_K u ∈ M := by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => rw [map_add]; exact M.add_mem h₁ h₂
    | tmul c e =>
      have hterm : algebraMap (K ⊗[k] E) E_K (c ⊗ₜ[k] e) =
          (⟨algebraMap K E_K c, ⟨algebraMap K F_K c, (fracBaseChange K ι).commutes c⟩⟩ : L) •
            tensorRightMap k K E e := by
        rw [Algebra.smul_def]
        change algebraMap (K ⊗[k] E) E_K (c ⊗ₜ[k] e) =
          algebraMap K E_K c * tensorRightMap k K E e
        rw [IsScalarTower.algebraMap_apply K (K ⊗[k] E) E_K, tensorRightMap_apply, ← map_mul,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.algebraMap_self, RingHom.id_apply, mul_one, one_mul]
      rw [hterm]; exact M.smul_mem _ (hmem_E e)
  have hfdM : FiniteDimensional L M :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range v))
  have hM_mul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := fun a ha ↦
    Submodule.span_induction (p := fun x _ ↦ ∀ b ∈ M, x * b ∈ M)
      (fun x hx b hb ↦ by
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.span_induction (p := fun y _ ↦ v i * y ∈ M)
          (fun y hy ↦ by obtain ⟨j, rfl⟩ := hy; dsimp only [v]; rw [← map_mul]; exact hmem_E _)
          (by rw [mul_zero]; exact M.zero_mem)
          (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_add]; exact M.add_mem ih₁ ih₂)
          (fun c _ _ ih ↦ by rw [mul_smul_comm]; exact M.smul_mem c ih) hb)
      (fun _ _ ↦ by rw [zero_mul]; exact M.zero_mem)
      (fun _ _ _ _ ih₁ ih₂ b hb ↦ by rw [add_mul]; exact M.add_mem (ih₁ b hb) (ih₂ b hb))
      (fun c _ _ ih b hb ↦ by rw [smul_mul_assoc]; exact M.smul_mem c (ih b hb)) ha
  have h1M : (1 : E_K) ∈ M := by rw [← map_one (tensorRightMap k K E)]; exact hmem_E 1
  have hM_inv : ∀ a ∈ M, a⁻¹ ∈ M := fun a ha ↦
    inv_mem_of_finiteDimensional_mul_closed M h1M hM_mul ha
  have hM_top : M = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (K ⊗[k] E)) z
    have hs0 : algebraMap (K ⊗[k] E) E_K s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (K ⊗[k] E) E_K)).mpr
        (nonZeroDivisors.ne_zero s.2)
    have hz : z = algebraMap (K ⊗[k] E) E_K r * (algebraMap (K ⊗[k] E) E_K s)⁻¹ := by
      rw [← hs, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [hz]; exact hM_mul _ (hmem_tensor r) _ (hM_inv _ (hmem_tensor s))
  exact finiteDimensional_and_finrank_le_of_span_top v hM_top

instance finiteDimensional_fracBaseChange {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] {K : Type*} [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)] (ι : F →ₐ[k] E)
    [FiniteDimensional ι.fieldRange E] :
    FiniteDimensional (fracBaseChange K ι).fieldRange (FractionRing (K ⊗[k] E)) :=
  (finiteDimensional_and_finrank_le_fracBaseChange K ι).1

instance isIntegral_fracBaseChange {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] {K : Type*} [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)] (ι : F →ₐ[k] E)
    [FiniteDimensional ι.fieldRange E] :
    Algebra.IsIntegral (fracBaseChange K ι).fieldRange (FractionRing (K ⊗[k] E)) :=
  Algebra.IsIntegral.of_finite _ _

private theorem restrict_graphPlace_fracBaseChange {k F E : Type*} [Field k] [CharZero k]
    [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hE : IsFunctionField k E) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (hEK : IsFunctionField K (FractionRing (K ⊗[k] E)))
    (ι : F →ₐ[k] E) [FiniteDimensional ι.fieldRange E] (σ : E →ₐ[k] K) :
    let eK : FractionRing (K ⊗[k] F) ≃ₐ[K] (fracBaseChange K ι).fieldRange :=
      AlgEquiv.ofInjectiveField (fracBaseChange K ι)
    let eqK := placeEquivOfAlgEquiv eK
    (graphPlace hE K hEK σ).restrict K (fracBaseChange K ι).fieldRange =
      eqK (graphPlace hF K hFK (σ.comp ι)) := by
  intro eK eqK
  have hQ : eqK.symm ((graphPlace hE K hEK σ).restrict K (fracBaseChange K ι).fieldRange) =
      graphPlace hF K hFK (σ.comp ι) := by
    apply graphPlace_unique hF K hFK (σ.comp ι)
    intro f
    have hmem : tensorRightMap k K F f ∈ (eqK.symm
        ((graphPlace hE K hEK σ).restrict K (fracBaseChange K ι).fieldRange)).integers := by
      dsimp only [eqK]
      rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm, ← Place.mem_integers_iff,
        Place.mem_integers_restrict_iff]
      change fracBaseChange K ι (tensorRightMap k K F f) ∈ (graphPlace hE K hEK σ).integers
      rw [fracBaseChange_tensorRightMap]
      exact tensorRightMap_mem_integers_graphPlace hE K hEK σ (ι f)
    refine ⟨hmem, ?_⟩
    set Q' := eqK.symm ((graphPlace hE K hEK σ).restrict K (fracBaseChange K ι).fieldRange)
    have hsub_mem : tensorRightMap k K F f -
        algebraMap K (FractionRing (K ⊗[k] F)) (σ (ι f)) ∈ Q'.integers :=
      sub_mem hmem (Q'.algebraMap_mem_integers _)
    have h0 : placeVal hFK Q'
        (tensorRightMap k K F f - algebraMap K (FractionRing (K ⊗[k] F)) (σ (ι f))) = 0 := by
      by_cases hz : tensorRightMap k K F f - algebraMap K _ (σ (ι f)) = 0
      · rw [hz, placeVal_zero]
      · refine placeVal_eq_zero_of_ord_pos hFK Q' hsub_mem ?_
        have hmap : tensorRightMap k K E (ι f) - algebraMap K _ (σ (ι f)) =
            algebraMap (fracBaseChange K ι).fieldRange (FractionRing (K ⊗[k] E))
              (eK (tensorRightMap k K F f - algebraMap K _ (σ (ι f)))) := by
          change _ = fracBaseChange K ι (tensorRightMap k K F f - algebraMap K _ (σ (ι f)))
          rw [map_sub, fracBaseChange_tensorRightMap, (fracBaseChange K ι).commutes]
        have hne_E : tensorRightMap k K E (ι f) - algebraMap K _ (σ (ι f)) ≠ 0 := by
          rw [hmap]
          exact (map_ne_zero_iff _ (algebraMap (fracBaseChange K ι).fieldRange
            (FractionRing (K ⊗[k] E))).injective).mpr ((map_ne_zero_iff _ eK.injective).mpr hz)
        have hpos_E : 0 < (graphPlace hE K hEK σ).ord
            (tensorRightMap k K E (ι f) - algebraMap K _ (σ (ι f))) := by
          refine ord_pos_of_placeVal_eq_zero hEK (graphPlace hE K hEK σ)
            (sub_mem (tensorRightMap_mem_integers_graphPlace hE K hEK σ (ι f))
              ((graphPlace hE K hEK σ).algebraMap_mem_integers _)) hne_E ?_
          rw [placeVal_sub hEK _ (tensorRightMap_mem_integers_graphPlace hE K hEK σ (ι f))
            ((graphPlace hE K hEK σ).algebraMap_mem_integers _),
            placeVal_graphPlace_tensorRightMap, placeVal_algebraMap, sub_self]
        have hord_eq : (graphPlace hE K hEK σ).ord
            (tensorRightMap k K E (ι f) - algebraMap K _ (σ (ι f))) =
            (Place.ramificationIdx (fracBaseChange K ι).fieldRange (graphPlace hE K hEK σ) : ℤ) *
              Q'.ord (tensorRightMap k K F f - algebraMap K _ (σ (ι f))) := by
          rw [hmap, Place.ord_algebraMap_restrict K (fracBaseChange K ι).fieldRange]
          congr 1
          have hres_eq : (graphPlace hE K hEK σ).restrict K (fracBaseChange K ι).fieldRange =
              eqK Q' := (Equiv.apply_symm_apply eqK _).symm
          rw [hres_eq]
          dsimp only [eqK]
          rw [placeEquivOfAlgEquiv_ord, eK.symm_apply_apply]
        rw [hord_eq] at hpos_E
        have _he_pos : (0 : ℤ) <
            Place.ramificationIdx (fracBaseChange K ι).fieldRange (graphPlace hE K hEK σ) :=
          Nat.cast_pos.mpr (Place.ramificationIdx_pos _ _)
        nlinarith
    rw [placeVal_sub hFK Q' hmem (Q'.algebraMap_mem_integers _), placeVal_algebraMap] at h0
    exact sub_eq_zero.mp h0
  rw [← hQ, Equiv.apply_symm_apply]

/-- **Action of a base-changed correspondence span on a graph place**:
`spanDivEnd (ι₁_K) (ι₂_K) (graphPlace τ) = ∑_{σ ∘ ι₁ = τ} graphPlace (σ ∘ ι₂)`. -/
theorem spanDivEnd_baseChange_graphPlace {k F E : Type*} [Field k] [CharZero k]
    [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hE : IsFunctionField k E) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (hEK : IsFunctionField K (FractionRing (K ⊗[k] E)))
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (τ : F →ₐ[k] K) :
    let _ : Algebra ι₁.fieldRange K :=
      (τ.comp (AlgEquiv.ofInjectiveField ι₁ : F ≃ₐ[k] ι₁.fieldRange).symm.toAlgHom
        ).toRingHom.toAlgebra
    have _ : IsScalarTower k ι₁.fieldRange K := IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap k K c =
        τ ((AlgEquiv.ofInjectiveField ι₁ : F ≃ₐ[k] ι₁.fieldRange).symm (algebraMap k _ c))
      rw [AlgEquiv.commutes, AlgHom.commutes]
    have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
    have _ : CharZero ι₁.fieldRange := charZero_of_injective_algebraMap (algebraMap k _).injective
    have _ : Algebra.IsSeparable ι₁.fieldRange E := inferInstance
    spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂)
        (WeilDivisor.ofPoint (graphPlace hF K hFK τ)) =
      ∑ σ : E →ₐ[ι₁.fieldRange] K,
        WeilDivisor.ofPoint (graphPlace hF K hFK
          ((σ.restrictScalars k).comp ι₂)) := by
  classical
  intro _ _ _ _ _
  let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
  let e₁K : FractionRing (K ⊗[k] F) ≃ₐ[K] (fracBaseChange K ι₁).fieldRange :=
    AlgEquiv.ofInjectiveField (fracBaseChange K ι₁)
  let e₂K : FractionRing (K ⊗[k] F) ≃ₐ[K] (fracBaseChange K ι₂).fieldRange :=
    AlgEquiv.ofInjectiveField (fracBaseChange K ι₂)
  let eq₁K := placeEquivOfAlgEquiv e₁K
  let eq₂K := placeEquivOfAlgEquiv e₂K
  rw [spanDivEnd_ofPoint_of_isAlgClosed hEK (fracBaseChange K ι₁) (fracBaseChange K ι₂)]
  let fib := (Place.finite_setOf_restrict_eq (k' := K) (F' := FractionRing (K ⊗[k] E))
    K (fracBaseChange K ι₁).fieldRange (eq₁K (graphPlace hF K hFK τ))).toFinset
  have hfib_mem : ∀ R : Place K (FractionRing (K ⊗[k] E)),
      R ∈ fib ↔ R.restrict K (fracBaseChange K ι₁).fieldRange = eq₁K (graphPlace hF K hFK τ) :=
    fun R ↦ Set.Finite.mem_toFinset _
  let gMap : (E →ₐ[ι₁.fieldRange] K) → Place K (FractionRing (K ⊗[k] E)) :=
    fun σ ↦ graphPlace hE K hEK (σ.restrictScalars k)
  have hg_mem : ∀ σ : E →ₐ[ι₁.fieldRange] K, gMap σ ∈ fib := fun σ ↦ by
    rw [hfib_mem]
    have hcomp : (σ.restrictScalars k).comp ι₁ = τ := by
      ext f
      change σ (e₁ f) = τ f
      rw [show (e₁ f : E) = algebraMap ι₁.fieldRange E (e₁ f) from rfl, σ.commutes]
      change τ (e₁.symm (e₁ f)) = τ f
      rw [e₁.symm_apply_apply]
    simpa only [hcomp] using restrict_graphPlace_fracBaseChange hF hE K hFK hEK ι₁
      (σ.restrictScalars k)
  have hg_inj : Function.Injective gMap := fun σ₁ σ₂ h ↦ by
    have h' := graphPlace_injective hE K hEK h
    exact AlgHom.ext fun e ↦ congrArg (fun f : E →ₐ[k] K ↦ f e) h'
  have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    K (fracBaseChange K ι₁).fieldRange hEK.of_isAlgebraic_top
    (eq₁K (graphPlace hF K hFK τ)) hfib_mem
  have hsum_e : ∑ R ∈ fib, Place.ramificationIdx (fracBaseChange K ι₁).fieldRange R =
      Module.finrank (fracBaseChange K ι₁).fieldRange (FractionRing (K ⊗[k] E)) := by
    rw [← hfund]
    exact Finset.sum_congr rfl fun R _ ↦ by
      rw [relativeDegree_eq_one_of_isAlgClosed hEK R, mul_one]
  have hle_fin := (finiteDimensional_and_finrank_le_fracBaseChange K ι₁).2
  have hcard_hom : Fintype.card (E →ₐ[ι₁.fieldRange] K) = Module.finrank ι₁.fieldRange E :=
    AlgHom.card ι₁.fieldRange E K
  have hsub_img : Finset.univ.image gMap ⊆ fib := fun _ h ↦ by
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h; exact hg_mem σ
  have hcard_img : (Finset.univ.image gMap).card = Module.finrank ι₁.fieldRange E := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, hcard_hom]
  have hcard_ge :
      fib.card ≤ ∑ R ∈ fib, Place.ramificationIdx (fracBaseChange K ι₁).fieldRange R := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun R _ ↦ Place.ramificationIdx_pos _ R
  have hcard_img_le : (Finset.univ.image gMap).card ≤ fib.card := Finset.card_le_card hsub_img
  have hfib_eq : Finset.univ.image gMap = fib :=
    Finset.eq_of_subset_of_card_le hsub_img (by omega)
  have he_one : ∀ R ∈ fib, Place.ramificationIdx (fracBaseChange K ι₁).fieldRange R = 1 := by
    intro R hR; by_contra hne
    have hge2 : 2 ≤ Place.ramificationIdx (fracBaseChange K ι₁).fieldRange R := by
      have := Place.ramificationIdx_pos (fracBaseChange K ι₁).fieldRange R; omega
    have hlt :
        fib.card < ∑ R' ∈ fib, Place.ramificationIdx (fracBaseChange K ι₁).fieldRange R' := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_lt_sum (fun R' _ ↦ Place.ramificationIdx_pos _ R') ⟨R, hR, hge2⟩
    omega
  change ∑ R ∈ fib, _ = _
  rw [← hfib_eq, Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [he_one _ (hg_mem σ), Nat.cast_one, one_zsmul]
  have hr2 := restrict_graphPlace_fracBaseChange hF hE K hFK hEK ι₂ (σ.restrictScalars k)
  change WeilDivisor.ofPoint (eq₂K.symm ((gMap σ).restrict K (fracBaseChange K ι₂).fieldRange)) = _
  rw [show (gMap σ).restrict K (fracBaseChange K ι₂).fieldRange =
      eq₂K (graphPlace hF K hFK ((σ.restrictScalars k).comp ι₂)) from hr2,
    Equiv.symm_apply_apply]

private theorem restrict_constPlace_fracBaseChange {k F E : Type*} [Field k]
    [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hE : IsFunctionField k E) (K : Type*) [Field K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (hEK : IsFunctionField K (FractionRing (K ⊗[k] E)))
    (ι : F →ₐ[k] E) [FiniteDimensional ι.fieldRange E] (Q : Place k E) :
    let e : F ≃ₐ[k] ι.fieldRange := AlgEquiv.ofInjectiveField ι
    let eq := placeEquivOfAlgEquiv e
    let eK : FractionRing (K ⊗[k] F) ≃ₐ[K] (fracBaseChange K ι).fieldRange :=
      AlgEquiv.ofInjectiveField (fracBaseChange K ι)
    let eqK := placeEquivOfAlgEquiv eK
    (constPlace hE K hEK Q).restrict K (fracBaseChange K ι).fieldRange =
      eqK (constPlace hF K hFK (eq.symm (Q.restrict k ι.fieldRange))) ∧
      Place.ramificationIdx (fracBaseChange K ι).fieldRange (constPlace hE K hEK Q) =
        Place.ramificationIdx ι.fieldRange Q := by
  let e : F ≃ₐ[k] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  let eq := placeEquivOfAlgEquiv e
  let eK : FractionRing (K ⊗[k] F) ≃ₐ[K] (fracBaseChange K ι).fieldRange :=
    AlgEquiv.ofInjectiveField (fracBaseChange K ι)
  let eqK := placeEquivOfAlgEquiv eK
  set P := eq.symm (Q.restrict k ι.fieldRange)
  have hP_int : ∀ f : F, f ∈ P.integers ↔ ι f ∈ Q.integers := fun f ↦ by
    dsimp only [P, eq]
    rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm, ← Place.mem_integers_iff,
      Place.mem_integers_restrict_iff]; rfl
  obtain ⟨tP, htP, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have hQ_ord_ι : Q.ord (ι tP) = (Place.ramificationIdx ι.fieldRange Q : ℤ) := by
    have h3 : ι tP = algebraMap ι.fieldRange E (e tP) := rfl
    rw [h3, Place.ord_algebraMap_restrict k ι.fieldRange Q,
      show Q.restrict k ι.fieldRange = eq P from (Equiv.apply_symm_apply eq _).symm]
    dsimp only [eq]
    rw [placeEquivOfAlgEquiv_ord, e.symm_apply_apply, htP, mul_one]
  have hres : (constPlace hE K hEK Q).restrict K (fracBaseChange K ι).fieldRange =
      eqK (constPlace hF K hFK P) := by
    set R := eqK.symm ((constPlace hE K hEK Q).restrict K (fracBaseChange K ι).fieldRange)
    have hsymm : R = constPlace hF K hFK P := by
      apply constPlace_unique hF K hFK P R
      · intro f hf
        dsimp only [R, eqK]
        rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm, ← Place.mem_integers_iff,
          Place.mem_integers_restrict_iff]
        change fracBaseChange K ι (tensorRightMap k K F f) ∈ (constPlace hE K hEK Q).integers
        rw [fracBaseChange_tensorRightMap, Place.mem_integers_iff_ord_nonneg,
          constPlace_ord_tensorRightMap, ← Place.mem_integers_iff_ord_nonneg]
        exact (hP_int f).mp hf
      · refine ⟨tP, P.mem_integers_iff_ord_nonneg.mpr (by omega), by omega, ?_⟩
        have hpos_E : 0 < (constPlace hE K hEK Q).ord (tensorRightMap k K E (ι tP)) := by
          rw [constPlace_ord_tensorRightMap, hQ_ord_ι]
          exact Nat.cast_pos.mpr (Place.ramificationIdx_pos _ Q)
        have hmap : tensorRightMap k K E (ι tP) =
            algebraMap (fracBaseChange K ι).fieldRange (FractionRing (K ⊗[k] E))
              (eK (tensorRightMap k K F tP)) := (fracBaseChange_tensorRightMap K ι tP).symm
        rw [hmap, Place.ord_algebraMap_restrict K (fracBaseChange K ι).fieldRange,
          show (constPlace hE K hEK Q).restrict K (fracBaseChange K ι).fieldRange = eqK R from
            (Equiv.apply_symm_apply eqK _).symm] at hpos_E
        dsimp only [eqK] at hpos_E
        rw [placeEquivOfAlgEquiv_ord, eK.symm_apply_apply] at hpos_E
        have _he_pos : (0 : ℤ) <
            Place.ramificationIdx (fracBaseChange K ι).fieldRange (constPlace hE K hEK Q) :=
          Nat.cast_pos.mpr (Place.ramificationIdx_pos _ _)
        nlinarith
    rw [← hsymm, Equiv.apply_symm_apply]
  refine ⟨hres, ?_⟩
  have h1 : (constPlace hE K hEK Q).ord (tensorRightMap k K E (ι tP)) =
      (Place.ramificationIdx (fracBaseChange K ι).fieldRange (constPlace hE K hEK Q) : ℤ) := by
    rw [← fracBaseChange_tensorRightMap K ι tP]
    have h2 : fracBaseChange K ι (tensorRightMap k K F tP) =
        algebraMap (fracBaseChange K ι).fieldRange (FractionRing (K ⊗[k] E))
          (eK (tensorRightMap k K F tP)) := rfl
    rw [h2, Place.ord_algebraMap_restrict K (fracBaseChange K ι).fieldRange, hres]
    dsimp only [eqK]
    rw [placeEquivOfAlgEquiv_ord, eK.symm_apply_apply,
      constPlace_ord_tensorRightMap, htP, mul_one]
  have h2 : (constPlace hE K hEK Q).ord (tensorRightMap k K E (ι tP)) =
      (Place.ramificationIdx ι.fieldRange Q : ℤ) := by
    rw [constPlace_ord_tensorRightMap, hQ_ord_ι]
  exact Int.ofNat.inj (h1.symm.trans h2)

/-- **Compatibility of `spanDivEnd` with constant divisors**:
`spanDivEnd (ι₁_K) (ι₂_K) (constDiv D) = constDiv (spanDivEnd ι₁ ι₂ D)`. -/
theorem spanDivEnd_baseChange_constDiv {k F E : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hE : IsFunctionField k E) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (hEK : IsFunctionField K (FractionRing (K ⊗[k] E)))
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (D : Divisor k F) :
    spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂) (constDiv hF K hFK D) =
      constDiv hF K hFK (spanDivEnd ι₁ ι₂ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [constDiv_ofPoint,
      spanDivEnd_ofPoint_of_isAlgClosed hEK (fracBaseChange K ι₁) (fracBaseChange K ι₂),
      spanDivEnd_ofPoint_of_isAlgClosed hE ι₁ ι₂, map_sum]
    let e₁ : F ≃ₐ[k] ι₁.fieldRange := AlgEquiv.ofInjectiveField ι₁
    let e₂ : F ≃ₐ[k] ι₂.fieldRange := AlgEquiv.ofInjectiveField ι₂
    let eq₁ := placeEquivOfAlgEquiv e₁
    let _eq₂ := placeEquivOfAlgEquiv e₂
    let e₁K : FractionRing (K ⊗[k] F) ≃ₐ[K] (fracBaseChange K ι₁).fieldRange :=
      AlgEquiv.ofInjectiveField (fracBaseChange K ι₁)
    let e₂K : FractionRing (K ⊗[k] F) ≃ₐ[K] (fracBaseChange K ι₂).fieldRange :=
      AlgEquiv.ofInjectiveField (fracBaseChange K ι₂)
    let eq₁K := placeEquivOfAlgEquiv e₁K
    let _eq₂K := placeEquivOfAlgEquiv e₂K
    let fibk :=
      (Place.finite_setOf_restrict_eq (k' := k) (F' := E) k ι₁.fieldRange (eq₁ P)).toFinset
    let fibK := (Place.finite_setOf_restrict_eq (k' := K) (F' := FractionRing (K ⊗[k] E))
      K (fracBaseChange K ι₁).fieldRange (eq₁K (constPlace hF K hFK P))).toFinset
    have hfib_eq : fibK = fibk.image (constPlace hE K hEK) := by
      ext R
      simp only [fibK, fibk, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
      constructor
      · intro hR
        rcases place_eq_constPlace_or_graphPlace hE K hEK R with ⟨Q, rfl⟩ | ⟨σ, rfl⟩
        · have hres := (restrict_constPlace_fracBaseChange hF hE K hFK hEK ι₁ Q).1
          rw [hres] at hR
          have hP := constPlace_injective hF K hFK (eq₁K.injective hR)
          exact ⟨Q, (Equiv.symm_apply_eq eq₁).mp hP, rfl⟩
        · have hres := restrict_graphPlace_fracBaseChange hF hE K hFK hEK ι₁ σ
          rw [hres] at hR
          exact absurd (eq₁K.injective hR).symm (constPlace_ne_graphPlace hF K hFK P _)
      · rintro ⟨Q, hQ, rfl⟩
        rw [(restrict_constPlace_fracBaseChange hF hE K hFK hEK ι₁ Q).1, hQ,
          Equiv.symm_apply_apply]
    change ∑ R ∈ fibK, _ = ∑ Q ∈ fibk, _
    rw [hfib_eq, Finset.sum_image (fun _ _ _ _ h ↦ constPlace_injective hE K hEK h)]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [map_zsmul, constDiv_ofPoint,
      (restrict_constPlace_fracBaseChange hF hE K hFK hEK ι₁ Q).2,
      (restrict_constPlace_fracBaseChange hF hE K hFK hEK ι₂ Q).1, Equiv.symm_apply_apply]

end SpanDivEnd

/-! ### 2. Pullback Places, Specialization Maps, and Cofinite Span Intertwining -/

section PullbackAndSpecialization

/-- Field-range equivalence `F ≃ₐ[k] ι.fieldRange` induced by a `k`-algebra embedding `ι`. -/
noncomputable def algEquivFieldRange {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] (ι : F →ₐ[k] E) : F ≃ₐ[k] ι.fieldRange :=
  AlgEquiv.ofInjectiveField ι

/-- Restrict the codomain of a `k`-algebra map `τ : F₂ →ₐ[k] K` into an intermediate field `L`. -/
@[expose] def algHomToIntermediateField {k F₁ F₂ K : Type*} [Field k] [Field F₁] [Field F₂]
    [Field K] [Algebra k F₁] [Algebra k F₂] [Algebra k K] [Algebra F₁ K] [IsScalarTower k F₁ K]
    (L : IntermediateField F₁ K) (τ : F₂ →ₐ[k] K) (hτ : ∀ f : F₂, τ f ∈ L) : F₂ →ₐ[k] L where
  toFun f := ⟨τ f, hτ f⟩
  map_one' := Subtype.ext (map_one τ)
  map_mul' a b := Subtype.ext (map_mul τ a b)
  map_zero' := Subtype.ext (map_zero τ)
  map_add' a b := Subtype.ext (map_add τ a b)
  commutes' c := Subtype.ext (by
    change τ (algebraMap k F₂ c) = algebraMap k K c
    exact τ.commutes c)

@[simp]
theorem algHomToIntermediateField_apply {k F₁ F₂ K : Type*} [Field k] [Field F₁] [Field F₂]
    [Field K] [Algebra k F₁] [Algebra k F₂] [Algebra k K] [Algebra F₁ K] [IsScalarTower k F₁ K]
    (L : IntermediateField F₁ K) (τ : F₂ →ₐ[k] K) (hτ : ∀ f : F₂, τ f ∈ L) (f : F₂) :
    (algHomToIntermediateField L τ hτ f : K) = τ f := rfl

/-- If `L / k` is a function field and `τ : F →ₐ[k] L` sends a transcendental element `x ∈ F`
into `L`, then `[L : τ(F)] < ∞`. -/
theorem finiteDimensional_fieldRange_of_transcendental {k F L : Type*} [Field k] [Field F]
    [Field L] [Algebra k F] [Algebra k L] (hL : IsFunctionField k L) (τ : F →ₐ[k] L) {x : F}
    (hx : Transcendental k x) : FiniteDimensional τ.fieldRange L := by
  have htr : Transcendental k (τ x) := transcendental_map_algHom τ hx
  have : FiniteDimensional k⟮τ x⟯ L := hL.finiteDimensional_adjoin htr
  have hle : k⟮τ x⟯ ≤ τ.fieldRange :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨x, rfl⟩)
  let : Algebra k⟮τ x⟯ τ.fieldRange := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k⟮τ x⟯ τ.fieldRange L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Module.Finite.of_restrictScalars_finite k⟮τ x⟯ τ.fieldRange L

/-- Pullback of a place `P_L : Place k L` along a `k`-embedding `τ : F →ₐ[k] L` of algebraic
function fields. -/
noncomputable def placePullback {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] (τ : F →ₐ[k] L) [FiniteDimensional τ.fieldRange L]
    (P_L : Place k L) : Place k F :=
  (placeEquivOfAlgEquiv (algEquivFieldRange τ)).symm (P_L.restrict k τ.fieldRange)

theorem mem_integers_placePullback_iff {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] (τ : F →ₐ[k] L) [FiniteDimensional τ.fieldRange L]
    (P_L : Place k L) (f : F) :
    f ∈ (placePullback τ P_L).integers ↔ τ f ∈ P_L.integers := by
  dsimp only [placePullback]
  rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm,
    ← Place.mem_integers_iff, Place.mem_integers_restrict_iff]
  rfl

theorem placeVal_placePullback {k F L : Type*} [Field k] [IsAlgClosed k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] (hF : IsFunctionField k F) (hL : IsFunctionField k L)
    (τ : F →ₐ[k] L) [FiniteDimensional τ.fieldRange L] (P_L : Place k L) {f : F}
    (hf : τ f ∈ P_L.integers) :
    placeVal hF (placePullback τ P_L) f = placeVal hL P_L (τ f) := by
  let e := algEquivFieldRange τ
  let eq := placeEquivOfAlgEquiv e
  have hf' : f ∈ (placePullback τ P_L).integers := (mem_integers_placePullback_iff τ P_L f).mpr hf
  have hsub_mem : f - algebraMap k F (placeVal hL P_L (τ f)) ∈ (placePullback τ P_L).integers :=
    sub_mem hf' ((placePullback τ P_L).algebraMap_mem_integers _)
  have h0 : placeVal hF (placePullback τ P_L)
      (f - algebraMap k F (placeVal hL P_L (τ f))) = 0 := by
    by_cases hz : f - algebraMap k F (placeVal hL P_L (τ f)) = 0
    · rw [hz, placeVal_zero]
    · refine placeVal_eq_zero_of_ord_pos hF _ hsub_mem ?_
      have hmap : τ f - algebraMap k L (placeVal hL P_L (τ f)) =
          algebraMap τ.fieldRange L (e (f - algebraMap k F (placeVal hL P_L (τ f)))) := by
        change _ = τ (f - algebraMap k F (placeVal hL P_L (τ f)))
        rw [map_sub, τ.commutes]
      have hne_L : τ f - algebraMap k L (placeVal hL P_L (τ f)) ≠ 0 := by
        rw [hmap]
        exact (map_ne_zero_iff _ (algebraMap τ.fieldRange L).injective).mpr
          ((map_ne_zero_iff _ e.injective).mpr hz)
      have hpos_L : 0 < P_L.ord (τ f - algebraMap k L (placeVal hL P_L (τ f))) := by
        refine ord_pos_of_placeVal_eq_zero hL P_L (sub_mem hf (P_L.algebraMap_mem_integers _))
          hne_L ?_
        rw [placeVal_sub hL P_L hf (P_L.algebraMap_mem_integers _), placeVal_algebraMap, sub_self]
      have hord_eq : P_L.ord (τ f - algebraMap k L (placeVal hL P_L (τ f))) =
          (Place.ramificationIdx τ.fieldRange P_L : ℤ) *
            (placePullback τ P_L).ord (f - algebraMap k F (placeVal hL P_L (τ f))) := by
        rw [hmap, Place.ord_algebraMap_restrict k τ.fieldRange P_L]
        congr 1
        have hres : P_L.restrict k τ.fieldRange = eq (placePullback τ P_L) :=
          (Equiv.apply_symm_apply eq _).symm
        rw [hres]
        dsimp only [eq]
        rw [placeEquivOfAlgEquiv_ord, e.symm_apply_apply]
      rw [hord_eq] at hpos_L
      have _he_pos : (0 : ℤ) < Place.ramificationIdx τ.fieldRange P_L :=
        Nat.cast_pos.mpr (Place.ramificationIdx_pos _ _)
      nlinarith
  rw [placeVal_sub hF _ hf' ((placePullback τ P_L).algebraMap_mem_integers _),
    placeVal_algebraMap] at h0
  exact sub_eq_zero.mp h0

theorem finite_preimage_placePullback {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] (τ : F →ₐ[k] L) [FiniteDimensional τ.fieldRange L]
    (P : Place k F) :
    {P_L : Place k L | placePullback τ P_L = P}.Finite := by
  let e := algEquivFieldRange τ
  let eq := placeEquivOfAlgEquiv e
  have hset : {P_L : Place k L | placePullback τ P_L = P} =
      {P_L : Place k L | P_L.restrict k τ.fieldRange = eq P} := by
    ext P_L; exact Equiv.symm_apply_eq eq
  rw [hset]
  exact Place.finite_setOf_restrict_eq k τ.fieldRange (eq P)

theorem placePullback_comp {k F E L : Type*} [Field k] [Field F] [Field E] [Field L]
    [Algebra k F] [Algebra k E] [Algebra k L] (ι : F →ₐ[k] E) (σ : E →ₐ[k] L)
    [FiniteDimensional ι.fieldRange E] [FiniteDimensional σ.fieldRange L]
    [FiniteDimensional (σ.comp ι).fieldRange L] (P_L : Place k L) :
    let e := algEquivFieldRange ι
    let eq := placeEquivOfAlgEquiv e
    eq.symm ((placePullback σ P_L).restrict k ι.fieldRange) = placePullback (σ.comp ι) P_L := by
  apply Place.eq_of_integers_le
  intro f hf
  rw [mem_integers_placePullback_iff]
  rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm, ← Place.mem_integers_iff,
    Place.mem_integers_restrict_iff] at hf
  exact (mem_integers_placePullback_iff σ P_L (ι f)).mp hf

/-- Specialization map `specPlace` sending `constPlace P ↦ P` and
`graphPlace τ ↦ placePullback τ_L P_L` when `τ` factors through `L : IntermediateField F K`. -/
noncomputable def specPlace {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L) (P_base : Place k F)
    (Q : Place K (FractionRing (K ⊗[k] F))) : Place k F := by
  classical
  exact if hP : ∃ P : Place k F, Q = constPlace hF K hFK P then hP.choose
  else if hτ : ∃ τ : F →ₐ[k] K, Q = graphPlace hF K hFK τ ∧ ∀ f : F, τ f ∈ L then
    let τ_L : F →ₐ[k] L := algHomToIntermediateField L hτ.choose hτ.choose_spec.2
    have _ : FiniteDimensional τ_L.fieldRange L :=
      finiteDimensional_fieldRange_of_transcendental hF.finite_extension τ_L
        hF.exists_transcendental.choose_spec
    placePullback τ_L P_L
  else P_base

/-- Specialization homomorphism `specDiv : Divisor K F_K →+ Divisor k F` induced by `specPlace`. -/
noncomputable def specDiv {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L) (P_base : Place k F) :
    Divisor K (FractionRing (K ⊗[k] F)) →+ Divisor k F :=
  Finsupp.mapDomain.addMonoidHom (specPlace hF hFK L P_L P_base)

theorem specDiv_ofPoint {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L) (P_base : Place k F)
    (Q : Place K (FractionRing (K ⊗[k] F))) :
    specDiv hF hFK L P_L P_base (WeilDivisor.ofPoint Q) =
      WeilDivisor.ofPoint (specPlace hF hFK L P_L P_base Q) := by
  have h1 : WeilDivisor.ofPoint Q = Finsupp.single Q (1 : ℤ) := by
    rw [WeilDivisor.single_eq_zsmul_ofPoint, one_zsmul]
  have h2 : WeilDivisor.ofPoint (specPlace hF hFK L P_L P_base Q) =
      Finsupp.single (specPlace hF hFK L P_L P_base Q) (1 : ℤ) := by
    rw [WeilDivisor.single_eq_zsmul_ofPoint, one_zsmul]
  rw [h1, h2]
  exact Finsupp.mapDomain_single

theorem specPlace_constPlace {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L) (P_base : Place k F)
    (P : Place k F) :
    specPlace hF hFK L P_L P_base (constPlace hF K hFK P) = P := by
  classical
  dsimp only [specPlace]
  split_ifs with h1 h2
  · exact constPlace_injective hF K hFK h1.choose_spec.symm
  · exact absurd ⟨P, rfl⟩ h1
  · exact absurd ⟨P, rfl⟩ h1

theorem specPlace_graphPlace {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L) (P_base : Place k F)
    (τ : F →ₐ[k] K) (hτ : ∀ f : F, τ f ∈ L)
    [FiniteDimensional (algHomToIntermediateField L τ hτ).fieldRange L] :
    specPlace hF hFK L P_L P_base (graphPlace hF K hFK τ) =
      placePullback (algHomToIntermediateField L τ hτ) P_L := by
  classical
  dsimp only [specPlace]
  split_ifs with h1 h2
  · obtain ⟨P, hP⟩ := h1
    exact absurd hP.symm (constPlace_ne_graphPlace hF K hFK P τ)
  · have hτ_eq : h2.choose = τ := (graphPlace_injective hF K hFK h2.choose_spec.1).symm
    apply Place.eq_of_integers_le
    intro f hf
    rw [mem_integers_placePullback_iff] at hf ⊢
    have hval : algHomToIntermediateField L h2.choose h2.choose_spec.2 f =
        algHomToIntermediateField L τ hτ f := Subtype.ext (by simp [hτ_eq])
    exact hval ▸ hf
  · exact absurd ⟨τ, rfl, hτ⟩ h2

@[simp]
theorem specDiv_constDiv {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L) (P_base : Place k F)
    (D : Divisor k F) :
    specDiv hF hFK L P_L P_base (constDiv hF K hFK D) = D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, constDiv_ofPoint,
      specDiv_ofPoint, specPlace_constPlace]

theorem specDiv_nonneg {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L) (P_base : Place k F)
    {C : Divisor K (FractionRing (K ⊗[k] F))} (hC : 0 ≤ C) :
    0 ≤ specDiv hF hFK L P_L P_base C := by
  classical
  refine (WeilDivisor.nonneg_iff _).mpr fun P ↦ ?_
  change 0 ≤ Finsupp.mapDomain (specPlace hF hFK L P_L P_base) C P
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finset.sum_nonneg fun Q _ ↦ ?_
  dsimp only
  rw [Finsupp.single_apply]
  split_ifs
  · exact (WeilDivisor.nonneg_iff _).mp hC Q
  · exact le_rfl

theorem degree_specDiv {k F K : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (L : IntermediateField F K) [FiniteDimensional F L] (P_L : Place k L) (P_base : Place k F)
    (C : Divisor K (FractionRing (K ⊗[k] F))) :
    Divisor.degree (specDiv hF hFK L P_L P_base C) = Divisor.degree C := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add C₁ C₂ h₁ h₂ => rw [map_add, Divisor.degree_add, Divisor.degree_add, h₁, h₂]
  | single Q n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, Divisor.degree_zsmul, Divisor.degree_zsmul,
      specDiv_ofPoint, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hF,
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hFK]

/-- **Cofinite Specialization of Correspondence Spans**: for any finite span `(E, ι₁, ι₂)` over `k`
and any embedding `τ : F →ₐ[k] K`, there is a finite set `S : Finset K` such that for every finite
intermediate field `L : IntermediateField F K` containing `S`:
1. `τ` and every `σ : E →ₐ[k] K` with `σ ∘ ι₁ = τ` factor through `L`;
2. for cofinitely many places `P_L : Place k L`, `specDiv` intertwines `spanDivEnd_baseChange`
   on `graphPlace τ` with `spanDivEnd ι₁ ι₂` on `specPlace (graphPlace τ)`. -/
theorem exists_finset_cofinite_spec_spanDivEnd {k F E K : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hE : IsFunctionField k E)
    [Field K] [IsAlgClosed K] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [IsDomain (K ⊗[k] F)] [IsDomain (K ⊗[k] E)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (hEK : IsFunctionField K (FractionRing (K ⊗[k] E)))
    (ι₁ ι₂ : F →ₐ[k] E) [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E]
    (τ : F →ₐ[k] K) (P_base : Place k F) :
    ∃ S : Finset K,
      (∀ (L : IntermediateField F K), (S : Set K) ⊆ L →
        (∀ f : F, τ f ∈ L) ∧
        ∀ σ : E →ₐ[k] K, σ.comp ι₁ = τ → ∀ e : E, σ e ∈ L) ∧
      ∀ (L : IntermediateField F K) [FiniteDimensional F L], (S : Set K) ⊆ L →
        ∀ᶠ P_L : Place k L in Filter.cofinite,
          specDiv hF hFK L P_L P_base
              (spanDivEnd (fracBaseChange K ι₁) (fracBaseChange K ι₂)
                (WeilDivisor.ofPoint (graphPlace hF K hFK τ))) =
            spanDivEnd ι₁ ι₂
              (specDiv hF hFK L P_L P_base (WeilDivisor.ofPoint (graphPlace hF K hFK τ))) := by
  classical
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have _ : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮x⟯).injective
  have _ : CharZero ι₁.fieldRange := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element k⟮x⟯ F
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ι₁.fieldRange E
  let e₁ := algEquivFieldRange ι₁
  let _ : Algebra ι₁.fieldRange K := (τ.comp e₁.symm.toAlgHom).toRingHom.toAlgebra
  have _ : IsScalarTower k ι₁.fieldRange K := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k K c = τ (e₁.symm (algebraMap k ι₁.fieldRange c))
    rw [AlgEquiv.commutes, AlgHom.commutes]
  have hxy_gen (L : IntermediateField F K) (hxL : τ x ∈ L) (hyL : τ y ∈ L) :
      ∀ f : F, τ f ∈ L := by
    let Esub : IntermediateField k F :=
      { carrier := {a : F | τ a ∈ L}
        add_mem' := fun {a b} ha hb ↦ by
          change τ (a + b) ∈ L; rw [map_add]; exact L.add_mem ha hb
        zero_mem' := by change τ 0 ∈ L; rw [map_zero]; exact L.zero_mem
        mul_mem' := fun {a b} ha hb ↦ by
          change τ (a * b) ∈ L; rw [map_mul]; exact L.mul_mem ha hb
        one_mem' := by change τ 1 ∈ L; rw [map_one]; exact L.one_mem
        inv_mem' := fun {a} ha ↦ by change τ a⁻¹ ∈ L; rw [map_inv₀]; exact L.inv_mem ha
        algebraMap_mem' := fun c ↦ by
          change τ (algebraMap k F c) ∈ L
          rw [τ.commutes, IsScalarTower.algebraMap_apply k F K]; exact L.algebraMap_mem _ }
    have hle : IntermediateField.adjoin k ({x, y} : Set F) ≤ Esub :=
      IntermediateField.adjoin_le_iff.mpr (by rintro a (rfl | rfl) <;> assumption)
    have htop := adjoin_pair_eq_top_of_primitive hy
    exact fun f ↦ hle (htop ▸ trivial)
  have hα_gen (L : IntermediateField F K) (hτL : ∀ f : F, τ f ∈ L) (σ : E →ₐ[k] K)
      (hστ : σ.comp ι₁ = τ) (hαL : σ α ∈ L) : ∀ e : E, σ e ∈ L := by
    let Esub : IntermediateField ι₁.fieldRange E :=
      { carrier := {e : E | σ e ∈ L}
        add_mem' := fun {a b} ha hb ↦ by
          change σ (a + b) ∈ L; rw [map_add]; exact L.add_mem ha hb
        zero_mem' := by change σ 0 ∈ L; rw [map_zero]; exact L.zero_mem
        mul_mem' := fun {a b} ha hb ↦ by
          change σ (a * b) ∈ L; rw [map_mul]; exact L.mul_mem ha hb
        one_mem' := by change σ 1 ∈ L; rw [map_one]; exact L.one_mem
        inv_mem' := fun {a} ha ↦ by change σ a⁻¹ ∈ L; rw [map_inv₀]; exact L.inv_mem ha
        algebraMap_mem' := fun ⟨z, f, hf⟩ ↦ by
          change σ z ∈ L
          rw [← hf]
          simpa only [AlgHom.comp_apply] using
            (congrArg (fun g : F →ₐ[k] K ↦ g f) hστ).symm ▸ hτL f }
    have hle : (ι₁.fieldRange)⟮α⟯ ≤ Esub :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hαL)
    exact fun e ↦ hle (hα ▸ trivial)
  let S : Finset K := {τ x, τ y} ∪ Finset.univ.image (fun σ : E →ₐ[ι₁.fieldRange] K ↦ σ α)
  have hmem_all (L : IntermediateField F K) (hSL : (S : Set K) ⊆ L) :
      (∀ f : F, τ f ∈ L) ∧ ∀ σ : E →ₐ[k] K, σ.comp ι₁ = τ → ∀ e : E, σ e ∈ L := by
    have hτL : ∀ f : F, τ f ∈ L :=
      hxy_gen L (hSL (Finset.mem_coe.mpr (by simp [S]))) (hSL (Finset.mem_coe.mpr (by simp [S])))
    refine ⟨hτL, fun σ hστ ↦ ?_⟩
    let σ' : E →ₐ[ι₁.fieldRange] K :=
      { __ := σ
        commutes' := fun ⟨z, f, hf⟩ ↦ by
          change σ z = τ (e₁.symm ⟨z, f, hf⟩)
          have h1 : e₁.symm ⟨z, f, hf⟩ = f := by
            apply e₁.injective; rw [e₁.apply_symm_apply]; exact Subtype.ext hf.symm
          rw [h1, ← hf]
          exact congrArg (fun g : F →ₐ[k] K ↦ g f) hστ }
    exact hα_gen L hτL σ hστ (hSL (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ')))))
  refine ⟨S, hmem_all, fun L _ hSL ↦ ?_⟩
  have hL : IsFunctionField k L := hF.finite_extension
  obtain ⟨hτL, hσL_all⟩ := hmem_all L hSL
  let τ_L : F →ₐ[k] L := algHomToIntermediateField L τ hτL
  have hfin_τL : FiniteDimensional τ_L.fieldRange L :=
    finiteDimensional_fieldRange_of_transcendental hL τ_L hx
  have hσ_comp (σ : E →ₐ[ι₁.fieldRange] K) : (σ.restrictScalars k).comp ι₁ = τ := by
    ext f
    change σ (e₁ f) = τ f
    rw [show (e₁ f : E) = algebraMap ι₁.fieldRange E (e₁ f) from rfl, σ.commutes]
    change τ (e₁.symm (e₁ f)) = τ f
    rw [e₁.symm_apply_apply]
  have hσ_memL (σ : E →ₐ[ι₁.fieldRange] K) : ∀ e : E, σ e ∈ L :=
    hσL_all (σ.restrictScalars k) (hσ_comp σ)
  let σ_L (σ : E →ₐ[ι₁.fieldRange] K) : E →ₐ[k] L :=
    algHomToIntermediateField L (σ.restrictScalars k) (hσ_memL σ)
  have hfin_σL (σ : E →ₐ[ι₁.fieldRange] K) : FiniteDimensional (σ_L σ).fieldRange L :=
    finiteDimensional_fieldRange_of_transcendental hL (σ_L σ) (transcendental_map_algHom ι₁ hx)
  have hfin_σL2 (σ : E →ₐ[ι₁.fieldRange] K) :
      FiniteDimensional ((σ_L σ).comp ι₂).fieldRange L :=
    finiteDimensional_fieldRange_of_transcendental hL ((σ_L σ).comp ι₂) hx
  have hfin_pole (a : L) : ∀ᶠ P_L : Place k L in Filter.cofinite, a ∈ P_L.integers := by
    rw [Filter.eventually_cofinite]
    refine (Place.finite_setOf_ord_ne_zero hL a).subset fun P_L h ↦ ?_
    change P_L.ord a ≠ 0
    intro h0; exact h (P_L.mem_integers_iff_ord_nonneg.mpr (by omega))
  have hsep : ∀ᶠ P_L : Place k L in Filter.cofinite,
      (∀ σ : E →ₐ[ι₁.fieldRange] K, σ_L σ α ∈ P_L.integers) ∧
      ∀ σ₁ σ₂ : E →ₐ[ι₁.fieldRange] K, σ₁ ≠ σ₂ →
        placeVal hL P_L (σ_L σ₁ α) ≠ placeVal hL P_L (σ_L σ₂ α) := by
    have h1 : ∀ᶠ P_L : Place k L in Filter.cofinite,
        ∀ σ : E →ₐ[ι₁.fieldRange] K, σ_L σ α ∈ P_L.integers := by
      rw [Filter.eventually_all]; intro σ; exact hfin_pole _
    have h2 : ∀ᶠ P_L : Place k L in Filter.cofinite,
        ∀ σ₁ σ₂ : E →ₐ[ι₁.fieldRange] K, σ₁ ≠ σ₂ →
          placeVal hL P_L (σ_L σ₁ α) ≠ placeVal hL P_L (σ_L σ₂ α) := by
      rw [Filter.eventually_all]; intro σ₁
      rw [Filter.eventually_all]; intro σ₂
      by_cases hne : σ₁ ≠ σ₂
      · have hα_ne : σ_L σ₁ α - σ_L σ₂ α ≠ 0 := by
          intro h0; apply hne; ext e
          have he : e ∈ (ι₁.fieldRange)⟮α⟯ := hα ▸ trivial
          let Eeq : IntermediateField ι₁.fieldRange E :=
            { carrier := {w : E | σ₁ w = σ₂ w}
              add_mem' := fun {a b} ha hb ↦ by
                change σ₁ (a + b) = σ₂ (a + b); rw [map_add, map_add, ha, hb]
              zero_mem' := by change σ₁ 0 = σ₂ 0; simp
              mul_mem' := fun {a b} ha hb ↦ by
                change σ₁ (a * b) = σ₂ (a * b); rw [map_mul, map_mul, ha, hb]
              one_mem' := by change σ₁ 1 = σ₂ 1; simp
              inv_mem' := fun {a} ha ↦ by change σ₁ a⁻¹ = σ₂ a⁻¹; rw [map_inv₀, map_inv₀, ha]
              algebraMap_mem' := fun c ↦ by
                change σ₁ (algebraMap ι₁.fieldRange E c) = σ₂ (algebraMap ι₁.fieldRange E c)
                rw [σ₁.commutes, σ₂.commutes] }
          have hα_mem : α ∈ Eeq := sub_eq_zero.mp (congrArg Subtype.val h0)
          exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα_mem)) he
        have hunit : ∀ᶠ P_L : Place k L in Filter.cofinite,
            (σ_L σ₁ α - σ_L σ₂ α) ∈ P_L.integers ∧
              placeVal hL P_L (σ_L σ₁ α - σ_L σ₂ α) ≠ 0 := by
          rw [Filter.eventually_cofinite]
          refine (Place.finite_setOf_ord_ne_zero hL (σ_L σ₁ α - σ_L σ₂ α)).subset fun P_L h ↦ ?_
          change P_L.ord (σ_L σ₁ α - σ_L σ₂ α) ≠ 0; intro h0
          have hint : (σ_L σ₁ α - σ_L σ₂ α) ∈ P_L.integers :=
            P_L.mem_integers_iff_ord_nonneg.mpr (le_of_eq h0.symm)
          exact h ⟨hint, fun hev ↦ by
            have := ord_pos_of_placeVal_eq_zero hL P_L hint hα_ne hev; omega⟩
        filter_upwards [hfin_pole (σ_L σ₁ α), hfin_pole (σ_L σ₂ α), hunit] with P_L hp1 hp2 hu _
        intro heq; apply hu.2; rw [placeVal_sub hL P_L hp1 hp2, heq, sub_self]
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hne
    filter_upwards [h1, h2] with P_L h1' h2'; exact ⟨h1', h2'⟩
  filter_upwards [hsep] with P_L ⟨hα_int, hα_sep⟩
  rw [spanDivEnd_baseChange_graphPlace hF hE K hFK hEK ι₁ ι₂ τ, map_sum,
    specDiv_ofPoint, specPlace_graphPlace hF hFK L P_L P_base τ hτL,
    spanDivEnd_ofPoint_of_isAlgClosed hE ι₁ ι₂]
  let e₂ := algEquivFieldRange ι₂
  let eq₁ := placeEquivOfAlgEquiv e₁
  let _eq₂ := placeEquivOfAlgEquiv e₂
  let fib := (Place.finite_setOf_restrict_eq (k' := k) (F' := E) k ι₁.fieldRange
    (eq₁ (placePullback τ_L P_L))).toFinset
  have hfib_mem : ∀ R : Place k E,
      R ∈ fib ↔ R.restrict k ι₁.fieldRange = eq₁ (placePullback τ_L P_L) :=
    fun R ↦ Set.Finite.mem_toFinset _
  let rOf : (E →ₐ[ι₁.fieldRange] K) → Place k E := fun σ ↦
    let _ := hfin_σL σ; placePullback (σ_L σ) P_L
  have hrOf_mem : ∀ σ : E →ₐ[ι₁.fieldRange] K, rOf σ ∈ fib := fun σ ↦ by
    have := hfin_σL σ; rw [hfib_mem]
    have hcomp_L : (σ_L σ).comp ι₁ = τ_L := AlgHom.ext fun f ↦ Subtype.ext
      (congrArg (fun g : F →ₐ[k] K ↦ g f) (hσ_comp σ))
    have : FiniteDimensional ((σ_L σ).comp ι₁).fieldRange L := by rw [hcomp_L]; exact hfin_τL
    have h1' : eq₁.symm ((placePullback (σ_L σ) P_L).restrict k ι₁.fieldRange) =
        placePullback τ_L P_L := by
      rw [placePullback_comp ι₁ (σ_L σ) P_L]; apply Place.eq_of_integers_le; intro f hf
      rw [mem_integers_placePullback_iff] at hf ⊢; exact hcomp_L ▸ hf
    exact (Equiv.symm_apply_eq eq₁).mp h1'
  have hrOf_inj : Function.Injective rOf := fun σ₁ σ₂ h ↦ by
    by_contra hne; have := hfin_σL σ₁; have := hfin_σL σ₂
    exact hα_sep σ₁ σ₂ hne (by
      rw [← placeVal_placePullback hE hL (σ_L σ₁) P_L (hα_int σ₁),
        show placePullback (σ_L σ₁) P_L = placePullback (σ_L σ₂) P_L from h,
        placeVal_placePullback hE hL (σ_L σ₂) P_L (hα_int σ₂)])
  have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    k ι₁.fieldRange hE.of_isAlgebraic_top (eq₁ (placePullback τ_L P_L)) hfib_mem
  have hsum_e :
      ∑ R ∈ fib, Place.ramificationIdx ι₁.fieldRange R = Module.finrank ι₁.fieldRange E :=
    hfund ▸ Finset.sum_congr rfl fun R _ ↦ by
      rw [relativeDegree_eq_one_of_isAlgClosed hE R, mul_one]
  have hsub_img : Finset.univ.image rOf ⊆ fib := fun _ h ↦ by
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h; exact hrOf_mem σ
  have hcard_img : (Finset.univ.image rOf).card = Module.finrank ι₁.fieldRange E := by
    rw [Finset.card_image_of_injective _ hrOf_inj, Finset.card_univ, AlgHom.card ι₁.fieldRange E K]
  have hcard_ge : fib.card ≤ ∑ R ∈ fib, Place.ramificationIdx ι₁.fieldRange R := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun R _ ↦ Place.ramificationIdx_pos _ R
  have hcard_le := Finset.card_le_card hsub_img
  have hfib_eq : Finset.univ.image rOf = fib := Finset.eq_of_subset_of_card_le hsub_img (by omega)
  have he_one : ∀ R ∈ fib, Place.ramificationIdx ι₁.fieldRange R = 1 := fun R hR ↦ by
    by_contra hne
    have hge2 : 2 ≤ Place.ramificationIdx ι₁.fieldRange R := by
      have := Place.ramificationIdx_pos ι₁.fieldRange R; omega
    have hlt : fib.card < ∑ R' ∈ fib, Place.ramificationIdx ι₁.fieldRange R' := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_lt_sum (fun R' _ ↦ Place.ramificationIdx_pos _ R') ⟨R, hR, hge2⟩
    omega
  change ∑ σ : E →ₐ[ι₁.fieldRange] K, _ = ∑ R ∈ fib, _
  rw [← hfib_eq, Finset.sum_image (fun _ _ _ _ h ↦ hrOf_inj h)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have := hfin_σL σ; have := hfin_σL2 σ
  have hcomp_eq : algHomToIntermediateField L ((σ.restrictScalars k).comp ι₂)
      (fun f ↦ hσ_memL σ (ι₂ f)) = (σ_L σ).comp ι₂ := rfl
  have : FiniteDimensional (algHomToIntermediateField L ((σ.restrictScalars k).comp ι₂)
      (fun f ↦ hσ_memL σ (ι₂ f))).fieldRange L := hcomp_eq.symm ▸ hfin_σL2 σ
  rw [he_one _ (hrOf_mem σ), Nat.cast_one, one_zsmul, specDiv_ofPoint]
  exact congrArg WeilDivisor.ofPoint
    ((specPlace_graphPlace hF hFK L P_L P_base ((σ.restrictScalars k).comp ι₂)
      (fun f ↦ hσ_memL σ (ι₂ f))).trans (placePullback_comp ι₂ (σ_L σ) P_L).symm)

/-! ### 3. Weak-Approximation Constant-Divisor Vanishing -/

/-- **Weak-Approximation Constant-Divisor Vanishing**: over an algebraically closed field `k`,
if an endomorphism `φ` of `Pic⁰(F / k)` sends `[P - P_base]` to a fixed class `c₀` for all but
finitely many places `P : Place k F`, then `φ = 0`. -/
theorem picZeroEnd_eq_zero_of_cofinite_const {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (φ : AddMonoid.End (Divisor.degreeClass hF).ker)
    (P_base : Place k F) (c₀ : (Divisor.degreeClass hF).ker)
    (hconst : ∀ᶠ P : Place k F in Filter.cofinite,
      φ ⟨(Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_base),
        by simp [Divisor.degree_ofPoint,
          Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hF]⟩ = c₀) :
    φ = 0 := by
  classical
  let ptDiff (P Q : Place k F) : (Divisor.degreeClass hF).ker :=
    ⟨(Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q), by
      simp [Divisor.degree_ofPoint, Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hF]⟩
  have hbad_fin : {P : Place k F | ¬ φ (ptDiff P P_base) = c₀}.Finite :=
    Filter.eventually_cofinite.mp hconst
  let S_bad : Finset (Place k F) := hbad_fin.toFinset
  have hgood : ∀ P : Place k F, P ∉ S_bad → φ (ptDiff P P_base) = c₀ := fun P hP ↦ by
    by_contra hne; exact hP (hbad_fin.mem_toFinset.mpr hne)
  obtain ⟨P_good, -, hP_good⟩ :=
    ((Place.infinite_setOf_degree_eq_one hF).sdiff S_bad.finite_toSet).nonempty
  have hP_good_not : P_good ∉ S_bad := fun h ↦ hP_good (Finset.mem_coe.mpr h)
  have hpair_zero : ∀ P : Place k F, P ∉ S_bad → φ (ptDiff P P_good) = 0 := fun P hP ↦ by
    have hsplit : ptDiff P P_good = ptDiff P P_base - ptDiff P_good P_base := by
      apply Subtype.ext
      change (Place.orderSystem hF).divisorClass _ =
        (Place.orderSystem hF).divisorClass _ - (Place.orderSystem hF).divisorClass _
      rw [← map_sub]; congr 1; abel
    rw [hsplit, map_sub, hgood P hP, hgood P_good hP_good_not, sub_self]
  refine AddMonoidHom.ext fun ⟨c, hc⟩ ↦ ?_
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  have hdegD : Divisor.degree D = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  obtain ⟨g, hg0, hg_ord⟩ := Place.exists_ne_zero_forall_mem_ord_eq S_bad (fun P ↦ -D.coeff P)
  let D' : Divisor k F := D + Divisor.principal hF (Units.mk0 g hg0)
  have hD'_class :
      (Place.orderSystem hF).divisorClass D' = (Place.orderSystem hF).divisorClass D := by
    rw [map_add, (Place.orderSystem hF).divisorClass_eq_zero_iff.mpr
      ((Divisor.mem_principalSubgroup_iff hF).mpr ⟨Units.mk0 g hg0, rfl⟩), add_zero]
  have hD'_deg : Divisor.degree D' = 0 := by
    rw [Divisor.degree_add, hdegD, Divisor.degree_principal, add_zero]
  have hD'_disj : ∀ P ∈ D'.support, P ∉ S_bad := fun P hP hbad ↦ by
    have hc0 : D'.coeff P = 0 := by
      dsimp only [D']
      rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0, hg_ord P hbad,
        add_neg_cancel]
    exact WeilDivisor.mem_support_iff.mp hP hc0
  have hD'_eq : D' = ∑ P ∈ D'.support, D'.coeff P •
      (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_good) := by
    have hsum_coeff : ∑ P ∈ D'.support, D'.coeff P = 0 := by
      have h := hD'_deg
      rw [Divisor.degree_eq_sum_support] at h
      simp only [Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hF,
        Nat.cast_one, mul_one] at h
      exact h
    calc D' = ∑ P ∈ D'.support, D'.coeff P • WeilDivisor.ofPoint P := by
          refine WeilDivisor.ext fun Q ↦ ?_
          let evQ : Divisor k F →+ ℤ := AddMonoidHom.mk' (fun C ↦ C.coeff Q) fun _ _ ↦ rfl
          change evQ D' = evQ (∑ P ∈ D'.support, D'.coeff P • WeilDivisor.ofPoint P)
          rw [map_sum]
          by_cases hQ : Q ∈ D'.support
          · rw [Finset.sum_eq_single Q]
            · change D'.coeff Q = (D'.coeff Q • WeilDivisor.ofPoint Q).coeff Q
              rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
            · intro P _ hne
              change (D'.coeff P • WeilDivisor.ofPoint P).coeff Q = 0
              rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne.symm, mul_zero]
            · intro h; exact absurd hQ h
          · rw [Finset.sum_eq_zero]
            · exact WeilDivisor.mem_support_iff.not_left.mp hQ
            · intro P hP
              change (D'.coeff P • WeilDivisor.ofPoint P).coeff Q = 0
              rw [WeilDivisor.coeff_zsmul,
                WeilDivisor.coeff_ofPoint_of_ne (fun heq ↦ hQ (by rw [heq]; exact hP)), mul_zero]
      _ = (∑ P ∈ D'.support, D'.coeff P • WeilDivisor.ofPoint P) -
            (∑ P ∈ D'.support, D'.coeff P) • WeilDivisor.ofPoint P_good := by
          rw [hsum_coeff, zero_zsmul, sub_zero]
      _ = ∑ P ∈ D'.support, D'.coeff P • (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_good) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun P _ ↦ (smul_sub _ _ _).symm
  have hsub_eq : (⟨(Place.orderSystem hF).divisorClass D, hc⟩ : (Divisor.degreeClass hF).ker) =
      ∑ P ∈ D'.support, D'.coeff P •
        ⟨(Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P_good),
          by simp [Divisor.degree_ofPoint,
            Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hF]⟩ := by
    apply Subtype.ext
    change (Place.orderSystem hF).divisorClass D =
      ((Divisor.degreeClass hF).ker.subtype (∑ P ∈ D'.support, _))
    conv_lhs => rw [← hD'_class, hD'_eq]
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun P _ ↦ by rw [map_zsmul]; rfl
  change (φ : (Divisor.degreeClass hF).ker →+ (Divisor.degreeClass hF).ker) _ = 0
  rw [hsub_eq, map_sum]
  exact Finset.sum_eq_zero fun P hP ↦ by rw [map_zsmul, hpair_zero P (hD'_disj P hP), smul_zero]

end PullbackAndSpecialization

/-! ### 4. Tensor Decomposition and Valuation-Ring Specialization Maps -/

section TensorSpecialization

theorem exists_finset_coeffs_tensor {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] (u : K ⊗[k] F) :
    ∃ (n : ℕ) (c : Fin n → K) (f : Fin n → F), u = ∑ i, c i ⊗ₜ[k] f i := by
  induction u using TensorProduct.inductionOn with
  | tmul c f => exact ⟨1, fun _ ↦ c, fun _ ↦ f, by simp⟩
  | add u₁ u₂ h₁ h₂ =>
    obtain ⟨n₁, c₁, f₁, hu₁⟩ := h₁; obtain ⟨n₂, c₂, f₂, hu₂⟩ := h₂
    refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append f₁ f₂, ?_⟩
    rw [hu₁, hu₂, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem exists_finset_coeffs_tensor_indep {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] (u : K ⊗[k] F) :
    ∃ (n : ℕ) (c : Fin n → K) (f : Fin n → F),
      LinearIndependent k f ∧ u = ∑ i, c i ⊗ₜ[k] f i := by
  classical
  let b := Module.Basis.ofVectorSpace k F
  let φ : K ⊗[k] F ≃ₗ[k] (Module.Basis.ofVectorSpaceIndex k F →₀ K) :=
    (TensorProduct.congr (LinearEquiv.refl k K) b.repr).trans
      ((TensorProduct.finsuppRight k k K k _).trans
        (Finsupp.mapRange.linearEquiv (TensorProduct.rid k K)))
  let s := (φ u).support
  let e : Fin s.card ≃ {i // i ∈ s} := s.equivFin.symm
  refine ⟨s.card, fun j ↦ φ u (e j).1, fun j ↦ b (e j).1,
    b.linearIndependent.comp (fun j ↦ (e j).1) (Subtype.val_injective.comp e.injective), ?_⟩
  apply φ.injective; rw [map_sum]; ext idx
  let evIdx : (Module.Basis.ofVectorSpaceIndex k F →₀ K) →+ K :=
    AddMonoidHom.mk' (fun g ↦ g idx) fun _ _ ↦ rfl
  change evIdx (φ u) = evIdx (∑ j, φ (φ u (e j).1 ⊗ₜ[k] b (e j).1))
  rw [map_sum]
  have hterm (j : Fin s.card) :
      evIdx (φ (φ u (e j).1 ⊗ₜ[k] b (e j).1)) = if (e j).1 = idx then φ u idx else 0 := by
    change (φ (φ u (e j).1 ⊗ₜ[k] b (e j).1)) idx = _
    dsimp only [φ]
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      Module.Basis.repr_self, TensorProduct.finsuppRight_tmul_single,
      Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single, TensorProduct.rid_tmul,
      one_smul]
    rw [Finsupp.single_apply]; split_ifs with h
    · rw [h]
    · rfl
  simp_rw [hterm]
  by_cases hidx : idx ∈ s
  · rw [Finset.sum_eq_single (e.symm ⟨idx, hidx⟩)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]; rfl
    · intro j _ hne
      exact ite_eq_right_iff.mpr fun heq ↦
        absurd (e.injective (Subtype.ext (by simpa using heq))) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hidx
    · intro j _
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ (e j).2) hidx

/-- Specialization map `P_L.integers ⊗[k] F →ₐ[k] F` evaluating left factors at `P_L`. -/
noncomputable def specTensorMap {k F L : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Field L] [Algebra k F] [Algebra k L] (hL : IsFunctionField k L) (P_L : Place k L) :
    P_L.integers ⊗[k] F →ₐ[k] F :=
  Algebra.TensorProduct.lift ((Algebra.ofId k F).comp (placeEval hL P_L)) (AlgHom.id k F)
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem specTensorMap_tmul {k F L : Type*} [Field k] [IsAlgClosed k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] (hL : IsFunctionField k L) (P_L : Place k L)
    (c : P_L.integers) (f : F) :
    specTensorMap hL P_L (c ⊗ₜ[k] f) = placeVal hL P_L c.1 • f := by
  dsimp only [specTensorMap]; simp [Algebra.smul_def, placeVal_of_mem hL P_L c.2]

/-- Canonical embedding `P_L.integers ⊗[k] F →ₐ[k] K ⊗[k] F`. -/
noncomputable def embTensorMap {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    (L : IntermediateField F K) (P_L : Place k L) :
    P_L.integers ⊗[k] F →ₐ[k] K ⊗[k] F :=
  Algebra.TensorProduct.map
    ((IsScalarTower.toAlgHom k L K).comp (IsScalarTower.toAlgHom k P_L.integers L))
    (AlgHom.id k F)

@[simp]
theorem embTensorMap_tmul {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    (L : IntermediateField F K) (P_L : Place k L) (c : P_L.integers) (f : F) :
    embTensorMap L P_L (c ⊗ₜ[k] f) = (c.1.1 : K) ⊗ₜ[k] f := by
  simp [embTensorMap]

theorem embTensorMap_injective {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    (L : IntermediateField F K) (P_L : Place k L) :
    Function.Injective (embTensorMap L P_L) := by
  classical
  let bF := Module.Basis.ofVectorSpace k F
  let φ₁ := (TensorProduct.congr (LinearEquiv.refl k P_L.integers) bF.repr).trans
    ((TensorProduct.finsuppRight k k P_L.integers k _).trans
      (Finsupp.mapRange.linearEquiv (TensorProduct.rid k P_L.integers)))
  let φ₂ := (TensorProduct.congr (LinearEquiv.refl k K) bF.repr).trans
    ((TensorProduct.finsuppRight k k K k _).trans
      (Finsupp.mapRange.linearEquiv (TensorProduct.rid k K)))
  have hcomm : ∀ w : P_L.integers ⊗[k] F, ∀ idx,
      φ₂ (embTensorMap L P_L w) idx = (φ₁ w idx).1.1 := fun w idx ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul c f =>
      simp only [embTensorMap_tmul, φ₁, φ₂, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
        TensorProduct.finsuppRight_apply_tmul_apply, TensorProduct.rid_tmul]
      change (bF.repr f idx) • (c.1.1 : K) = (((bF.repr f idx) • c : P_L.integers).1 : K)
      rw [Algebra.smul_def, Algebra.smul_def]
      change algebraMap k K (bF.repr f idx) * (c.1.1 : K) =
        ((algebraMap k L (bF.repr f idx) : K) * (c.1.1 : K))
      congr 1
    | add w₁ w₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂]; rfl
  intro w₁ w₂ h
  have hsub : embTensorMap L P_L (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp; apply φ₁.injective; ext idx
  have h0 := hcomm (w₁ - w₂) idx
  rw [hsub, map_zero, Finsupp.zero_apply] at h0
  rw [map_zero, Finsupp.zero_apply]; exact h0.symm

end TensorSpecialization

end PaperLib.GaloisRepresentation.ModularNewform.SpanDivisorAction
