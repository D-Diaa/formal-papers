/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.CoprimeEulerK0

import Mathlib.Algebra.Field.TransferInstance
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension

/-!
# Equivariant `S`-Brauer Invariants on Open Subgroups of `Q₀`

This file proves Galois conjugation equivariance of finite local Brauer invariants on
`H²(V', Q0SUnits)` for open normal subgroups `V ◁ U ≤ Q₀`.

## Main definitions

* `CopyField`: opaque copy of a field `K` avoiding `Algebra K K` diamonds in `brBaseChange`.
* `instAlgebraQ0FixedFieldOfLe`: canonical `Algebra` inclusion between `Q₀`-fixed fields.
* `q0FixedFieldAct`, `q0FixedFieldQuotEquivGal`: Galois action and isomorphism
  `(U ⧸ V) ≃* Gal(F_{V'} / F_U)`.
* `q0ConjOpenSubgroupMap`: conjugation continuous automorphism `w ↦ u⁻¹ * w * u` on `V'`.

## Main results

* `finiteInvAt_brBaseChange_of_ringEquiv`: invariance of finite local Brauer invariants under a
  field isomorphism of number fields.
* `finiteInvAt_h2Q0SUnitsToBr_conj`: Galois conjugation equivariance of finite local Brauer
  invariants on `H²(V', Q0SUnits)`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Grundlehren 323, Springer,
  Ch. VIII §1 and §7.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField IsDedekindDomain Module MonoidalCategory
open IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.ClassFieldTheory
open TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped AdicCompletionExtension MonoidAlgebra NumberField TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Field Copy Transport and Equivariant `S`-Brauer `p`-Torsion Class -/

section EquivariantSBrauer

/-- Opaque copy of a field `K` used to avoid `Algebra K K` diamonds in `brBaseChange`. -/
@[ext]
structure CopyField (K : Type) : Type where
  ofVal ::
  /-- Underlying element of `K`. -/
  val : K

private def copyFieldEquiv (K : Type) : K ≃ CopyField K where
  toFun := CopyField.ofVal
  invFun := CopyField.val
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFieldCopyField (K : Type) [Field K] : Field (CopyField K) :=
  (copyFieldEquiv K).symm.field

private def copyFieldRingEquiv (K : Type) [Field K] : K ≃+* CopyField K :=
  (copyFieldEquiv K).symm.ringEquiv.symm

private instance instAlgebraRatCopyField (K : Type) [Field K] [Algebra ℚ K] :
    Algebra ℚ (CopyField K) :=
  ((copyFieldRingEquiv K).toRingHom.comp (algebraMap ℚ K)).toAlgebra

private instance instNumberFieldCopyField (K : Type) [Field K] [NumberField K] :
    NumberField (CopyField K) := by
  have _ : CharZero (CopyField K) :=
    ⟨fun a b h ↦ Nat.cast_injective ((copyFieldRingEquiv K).injective (by simpa using h))⟩
  let eQ : K ≃ₗ[ℚ] CopyField K :=
    { (copyFieldRingEquiv K).toAddEquiv with
      map_smul' := fun q x ↦ by
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
        exact _root_.map_mul (copyFieldRingEquiv K) (algebraMap ℚ K q) x }
  have _ : Module.Finite ℚ (CopyField K) := Module.Finite.equiv eQ
  exact NumberField.of_module_finite ℚ (CopyField K)

private theorem adicCompletionExtension_bijective_of_ringEquiv {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] (φ : K ≃+* L)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : ∀ a : 𝓞 K, a ∈ v.asIdeal ↔ NumberField.RingOfIntegers.mapRingEquiv φ a ∈ w.asIdeal) :
    let _ : Algebra K L := φ.toRingHom.toAlgebra
    let _ : Algebra (𝓞 K) (𝓞 L) := (NumberField.RingOfIntegers.mapRingEquiv φ).toRingHom.toAlgebra
    have _ : IsScalarTower (𝓞 K) K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower (𝓞 K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : w.asIdeal.LiesOver v.asIdeal := ⟨Ideal.ext fun a ↦ hvw a⟩
    Function.Bijective (adicCompletionExtension K L v w) := by
  let _ : Algebra K L := φ.toRingHom.toAlgebra
  let _ : Algebra (𝓞 K) (𝓞 L) := (NumberField.RingOfIntegers.mapRingEquiv φ).toRingHom.toAlgebra
  have _ : IsScalarTower (𝓞 K) K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨Ideal.ext fun a ↦ hvw a⟩
  have hinv_vw : ∀ b : 𝓞 L, b ∈ w.asIdeal ↔
      NumberField.RingOfIntegers.mapRingEquiv φ.symm b ∈ v.asIdeal := fun b ↦ by
    have h := hvw (NumberField.RingOfIntegers.mapRingEquiv φ.symm b)
    have hcomp : NumberField.RingOfIntegers.mapRingEquiv φ
        (NumberField.RingOfIntegers.mapRingEquiv φ.symm b) = b :=
      NumberField.RingOfIntegers.ext (φ.apply_symm_apply b.1)
    rw [hcomp] at h
    exact h.symm
  let f : v.adicCompletion K →+* w.adicCompletion L := adicCompletionExtension K L v w
  have hf_cont : Continuous f := continuous_adicCompletionExtension K L v w
  have hsymm : ∃ g : w.adicCompletion L →+* v.adicCompletion K,
      Continuous g ∧
      ∀ y : L, g (y : w.adicCompletion L) = ((φ.symm y : K) : v.adicCompletion K) := by
    let _ : Algebra L K := φ.symm.toRingHom.toAlgebra
    let _ : Algebra (𝓞 L) (𝓞 K) :=
      (NumberField.RingOfIntegers.mapRingEquiv φ.symm).toRingHom.toAlgebra
    have _ : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower (𝓞 L) (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : v.asIdeal.LiesOver w.asIdeal := ⟨Ideal.ext fun b ↦ hinv_vw b⟩
    exact ⟨adicCompletionExtension L K w v, continuous_adicCompletionExtension L K w v,
      fun y ↦ adicCompletionExtension_coe L K w v y⟩
  rcases hsymm with ⟨g, hg_cont, hg_coe⟩
  have hgf : ∀ z : v.adicCompletion K, g (f z) = z := by
    have hdense : DenseRange (fun x : K ↦ (x : v.adicCompletion K)) := by
      have h1 : DenseRange (UniformSpace.Completion.coe' :
          WithVal (v.valuation K) → UniformSpace.Completion (WithVal (v.valuation K))) :=
        UniformSpace.Completion.denseRange_coe
      have h2 : DenseRange ((UniformSpace.Completion.coe' :
          WithVal (v.valuation K) → UniformSpace.Completion (WithVal (v.valuation K))) ∘
            (WithVal.equiv (v.valuation K)).symm) :=
        h1.comp (WithVal.equiv (v.valuation K)).symm.surjective.denseRange
          (UniformSpace.Completion.continuous_coe _)
      have heq : (fun x : K ↦ (x : v.adicCompletion K)) =
          (adicCompletion.ofCompletion (K := K) (v := v)) ∘
            ((UniformSpace.Completion.coe' : WithVal (v.valuation K) → _) ∘
              (WithVal.equiv (v.valuation K)).symm) :=
        funext fun _ ↦ rfl
      rw [heq]
      exact (adicCompletion.equiv K v).symm.surjective.denseRange.comp h2
        (adicCompletion.continuous_ofCompletion K v)
    have hagree : (g.comp f : v.adicCompletion K → v.adicCompletion K) = id := by
      refine hdense.equalizer (hg_cont.comp hf_cont) continuous_id (funext fun x ↦ ?_)
      change g (f (x : v.adicCompletion K)) = (x : v.adicCompletion K)
      rw [adicCompletionExtension_coe K L v w x]
      change g ((φ x : L) : w.adicCompletion L) = (x : v.adicCompletion K)
      rw [hg_coe (φ x), φ.symm_apply_apply]
    exact fun z ↦ congrFun hagree z
  have hfg : ∀ z : w.adicCompletion L, f (g z) = z := by
    have hdense : DenseRange (fun y : L ↦ (y : w.adicCompletion L)) := by
      have h1 : DenseRange (UniformSpace.Completion.coe' :
          WithVal (w.valuation L) → UniformSpace.Completion (WithVal (w.valuation L))) :=
        UniformSpace.Completion.denseRange_coe
      have h2 : DenseRange ((UniformSpace.Completion.coe' :
          WithVal (w.valuation L) → UniformSpace.Completion (WithVal (w.valuation L))) ∘
            (WithVal.equiv (w.valuation L)).symm) :=
        h1.comp (WithVal.equiv (w.valuation L)).symm.surjective.denseRange
          (UniformSpace.Completion.continuous_coe _)
      have heq : (fun y : L ↦ (y : w.adicCompletion L)) =
          (adicCompletion.ofCompletion (K := L) (v := w)) ∘
            ((UniformSpace.Completion.coe' : WithVal (w.valuation L) → _) ∘
              (WithVal.equiv (w.valuation L)).symm) :=
        funext fun _ ↦ rfl
      rw [heq]
      exact (adicCompletion.equiv L w).symm.surjective.denseRange.comp h2
        (adicCompletion.continuous_ofCompletion L w)
    have hagree : (f.comp g : w.adicCompletion L → w.adicCompletion L) = id := by
      refine hdense.equalizer (hf_cont.comp hg_cont) continuous_id (funext fun y ↦ ?_)
      change f (g (y : w.adicCompletion L)) = (y : w.adicCompletion L)
      rw [hg_coe y, adicCompletionExtension_coe K L v w (φ.symm y)]
      change ((φ (φ.symm y) : L) : w.adicCompletion L) = (y : w.adicCompletion L)
      rw [φ.apply_symm_apply]
    exact fun z ↦ congrFun hagree z
  exact Function.bijective_iff_has_inverse.mpr ⟨g, hgf, hfg⟩

/-- **Invariance of finite local Brauer invariants under a field isomorphism**: for any ring
isomorphism `φ : K ≃+* L` of number fields carrying a finite place `v` to `w`,
`finiteInvAt L w (brBaseChange K L b) = finiteInvAt K v b`. -/
theorem finiteInvAt_brBaseChange_of_ringEquiv {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] (φ : K ≃+* L) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hvw : ∀ a : 𝓞 K, a ∈ v.asIdeal ↔ NumberField.RingOfIntegers.mapRingEquiv φ a ∈ w.asIdeal)
    (b : Br K) :
    let _ : Algebra K L := φ.toRingHom.toAlgebra
    finiteInvAt L w (brBaseChange K L b) = finiteInvAt K v b := by
  dsimp only
  let _ : Algebra K L := φ.toRingHom.toAlgebra
  let _ : Algebra (𝓞 K) (𝓞 L) := (NumberField.RingOfIntegers.mapRingEquiv φ).toRingHom.toAlgebra
  have _ : IsScalarTower (𝓞 K) K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨Ideal.ext fun a ↦ hvw a⟩
  have hbij : Function.Bijective (Algebra.linearMap (v.adicCompletion K) (w.adicCompletion L)) := by
    have h1 := adicCompletionExtension_bijective_of_ringEquiv φ v w hvw
    have hfun : (Algebra.linearMap (v.adicCompletion K) (w.adicCompletion L) :
        v.adicCompletion K → w.adicCompletion L) = adicCompletionExtension K L v w :=
      funext fun x ↦ RingHom.congr_fun (algebraMap_adicCompletionExtensionAlgebra K L v w) x
    rw [hfun]
    exact h1
  let eComp : v.adicCompletion K ≃ₗ[v.adicCompletion K] w.adicCompletion L :=
    LinearEquiv.ofBijective (Algebra.linearMap (v.adicCompletion K) (w.adicCompletion L)) hbij
  have _ : FiniteDimensional (v.adicCompletion K) (w.adicCompletion L) :=
    Module.Finite.equiv eComp
  have hfin1 : finrank (v.adicCompletion K) (w.adicCompletion L) = 1 :=
    eComp.symm.finrank_eq.trans (finrank_self (v.adicCompletion K))
  have _ : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [algebraMap_adicCompletionExtensionAlgebra]
      exact (adicCompletionExtension_coe K L v w x).symm
  have _ : IsScalarTower K L (w.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply K (v.adicCompletion K) (w.adicCompletion L),
        algebraMap_adicCompletionExtensionAlgebra]
      exact (adicCompletionExtension_coe K L v w x)
  rw [finiteInvAt_apply, finiteInvAt_apply, brBaseChange_brBaseChange K L (w.adicCompletion L),
    ← brBaseChange_brBaseChange K (v.adicCompletion K) (w.adicCompletion L),
    brBaseChange_eq_brRes (v.adicCompletion K) (w.adicCompletion L) IsSepClosed.lift,
    invMap_brRes, hfin1, one_nsmul]

/-- Membership characterization of `openSubgroupMap U V`. -/
theorem mem_openSubgroupMap_iff {G : Type} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (V : OpenSubgroup U.toSubgroup) (g : G) :
    g ∈ (openSubgroupMap U V).toSubgroup ↔ ∃ u : U.toSubgroup, u ∈ V.toSubgroup ∧ u.1 = g :=
  ⟨fun hg ↦ let v := (openSubgroupMapEquiv U V).symm ⟨g, hg⟩
    ⟨v.1, v.2, (openSubgroupMapEquiv_apply_val U V v).symm.trans
      (congrArg Subtype.val ((openSubgroupMapEquiv U V).apply_symm_apply ⟨g, hg⟩))⟩,
   fun ⟨u, hu, h⟩ ↦ h ▸ (openSubgroupMapEquiv_apply_val U V ⟨u, hu⟩ ▸
    (openSubgroupMapEquiv U V ⟨u, hu⟩).2)⟩

/-- Identification `q0FixedField p N (openSubgroupMap U V) = q0TopField p N U V`. -/
theorem q0FixedField_openSubgroupMap_eq_q0TopField (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    q0FixedField p N (openSubgroupMap U V.toOpenSubgroup) = q0TopField p N U V := by
  rw [q0FixedField_eq, q0TopField_eq]
  rfl

/-- Canonical `Algebra` structure between `q0FixedField p N U` and `q0FixedField p N V'`. -/
@[expose, instance_reducible]
def instAlgebraQ0FixedFieldOfLe (p N : ℕ)
    {U V' : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)} (hVU : V' ≤ U) :
    Algebra (q0FixedField p N U) (q0FixedField p N V') :=
  (IntermediateField.inclusion (by
    rw [q0FixedField_eq, q0FixedField_eq]
    exact IntermediateField.fixedField_antitone fun g hg ↦ hVU hg)).toRingHom.toAlgebra

/-- Underlying `SeparableClosure ℚ` element of `algebraMap` for `instAlgebraQ0FixedFieldOfLe`. -/
theorem instAlgebraQ0FixedFieldOfLe_algebraMap_val (p N : ℕ)
    {U V' : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)} (hVU : V' ≤ U)
    (x : q0FixedField p N U) :
    ((@algebraMap (q0FixedField p N U) (q0FixedField p N V') _ _
      (instAlgebraQ0FixedFieldOfLe p N hVU) x : q0FixedField p N V') : SeparableClosure ℚ) =
      x.1 := by
  rfl

private theorem q0Lift_openSubgroup_normal_in_top (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (W₀ : OpenNormalSubgroup (openSubgroupMap U V.toOpenSubgroup).toSubgroup) :
    ∃ W₁ : OpenNormalSubgroup (openSubgroupMap U V.toOpenSubgroup).toSubgroup,
      W₁.toSubgroup ≤ W₀.toSubgroup ∧
      ∀ (u : U.toSubgroup) (w w' : (openSubgroupMap U V.toOpenSubgroup).toSubgroup),
        w ∈ W₁.toSubgroup → w'.1 = u.1 * w.1 * u.1⁻¹ → w' ∈ W₁.toSubgroup := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  have _ : Finite (U.toSubgroup ⧸ V.toSubgroup) :=
    V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  let _ : Fintype (U.toSubgroup ⧸ V.toSubgroup) := Fintype.ofFinite _
  let conjV' (u : U.toSubgroup) : V'.toSubgroup ≃ₜ* V'.toSubgroup :=
    { toFun := fun w ↦ ⟨u.1 * w.1 * u.1⁻¹, (mem_openSubgroupMap_iff U V.toOpenSubgroup _).mpr <| by
        rcases (mem_openSubgroupMap_iff U V.toOpenSubgroup w.1).mp w.2 with ⟨v, hv, hvw⟩
        refine ⟨u * v * u⁻¹, V.isNormal'.conj_mem v hv u, ?_⟩
        simp [hvw]⟩
      invFun := fun w ↦ ⟨u.1⁻¹ * w.1 * u.1, (mem_openSubgroupMap_iff U V.toOpenSubgroup _).mpr <| by
        rcases (mem_openSubgroupMap_iff U V.toOpenSubgroup w.1).mp w.2 with ⟨v, hv, hvw⟩
        have hconj := V.isNormal'.conj_mem v hv u⁻¹
        refine ⟨u⁻¹ * v * u, ?_, by simp [hvw]⟩
        simpa [inv_inv] using hconj⟩
      left_inv := fun w ↦ Subtype.ext (by group)
      right_inv := fun w ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by
        change u.1 * (a.1 * b.1) * u.1⁻¹ = (u.1 * a.1 * u.1⁻¹) * (u.1 * b.1 * u.1⁻¹)
        group)
      continuous_toFun :=
        (((continuous_const.mul continuous_subtype_val).mul continuous_const)).subtype_mk _
      continuous_invFun :=
        (((continuous_const.mul continuous_subtype_val).mul continuous_const)).subtype_mk _ }
  let K (q : U.toSubgroup ⧸ V.toSubgroup) : OpenNormalSubgroup V'.toSubgroup :=
    { toSubgroup := W₀.toSubgroup.comap (conjV' q.out).toMonoidHom
      isOpen' := W₀.isOpen.preimage (conjV' q.out).continuous
      isNormal' := Subgroup.Normal.comap W₀.isNormal' _ }
  let W₁ : OpenNormalSubgroup V'.toSubgroup :=
    { toSubgroup := ⨅ q : U.toSubgroup ⧸ V.toSubgroup, (K q).toSubgroup
      isOpen' := by
        have hcoe : ((⨅ q : U.toSubgroup ⧸ V.toSubgroup, (K q).toSubgroup :
            Subgroup V'.toSubgroup) : Set V'.toSubgroup) =
            ⋂ q : U.toSubgroup ⧸ V.toSubgroup, ((K q).toSubgroup : Set V'.toSubgroup) := by
          ext x
          simp
        change IsOpen ((⨅ q : U.toSubgroup ⧸ V.toSubgroup, (K q).toSubgroup :
            Subgroup V'.toSubgroup) : Set V'.toSubgroup)
        rw [hcoe]
        exact isOpen_iInter_of_finite fun q ↦ (K q).isOpen
      isNormal' := Subgroup.normal_iInf_normal fun q ↦ (K q).isNormal' }
  refine ⟨W₁, fun w hw ↦ ?_, fun u w w' hw hw' ↦ ?_⟩
  · have hq1 : (1 : U.toSubgroup ⧸ V.toSubgroup).out ∈ V.toSubgroup :=
      (QuotientGroup.eq_one_iff _).mp (Quotient.out_eq (1 : U.toSubgroup ⧸ V.toSubgroup))
    let v1 : V'.toSubgroup := ⟨(1 : U.toSubgroup ⧸ V.toSubgroup).out.1,
      (mem_openSubgroupMap_iff U V.toOpenSubgroup _).mpr ⟨_, hq1, rfl⟩⟩
    have hback := W₀.isNormal'.conj_mem _ (Subgroup.mem_iInf.mp hw 1) v1⁻¹
    have heq : v1⁻¹ * (v1 * w * v1⁻¹) * (v1⁻¹)⁻¹ = w := by group
    exact heq ▸ hback
  · have hw'_eq : w' = conjV' u w := Subtype.ext hw'
    rw [hw'_eq]
    rw [Subgroup.mem_iInf]
    intro q
    let q' : U.toSubgroup ⧸ V.toSubgroup := QuotientGroup.mk (q.out * u)
    have hdiff : q.out * u * q'.out⁻¹ ∈ V.toSubgroup := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change q' * (QuotientGroup.mk q'.out)⁻¹ = 1
      rw [QuotientGroup.out_eq' q', mul_inv_cancel]
    let v0 : V'.toSubgroup := ⟨(q.out * u * q'.out⁻¹).1,
      (mem_openSubgroupMap_iff U V.toOpenSubgroup _).mpr ⟨_, hdiff, rfl⟩⟩
    have heq : v0 * conjV' q'.out w * v0⁻¹ = conjV' q.out (conjV' u w) :=
      Subtype.ext <| by
        change (q.out.1 * u.1 * q'.out.1⁻¹) * (q'.out.1 * w.1 * q'.out.1⁻¹) *
            (q.out.1 * u.1 * q'.out.1⁻¹)⁻¹ = q.out.1 * (u.1 * w.1 * u.1⁻¹) * q.out.1⁻¹
        group
    change conjV' q.out (conjV' u w) ∈ W₀.toSubgroup
    exact heq ▸ W₀.isNormal'.conj_mem _ (Subgroup.mem_iInf.mp hw q') v0

@[instance_reducible]
private def copyFieldAlgebra (K L : Type) [Field K] [Field L] [Algebra K L] :
    Algebra (CopyField K) (CopyField L) :=
  ((copyFieldRingEquiv L).toRingHom.comp
    ((algebraMap K L).comp (copyFieldRingEquiv K).symm.toRingHom)).toAlgebra

private theorem copyFieldFiniteDimensional (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    let _ : Algebra (CopyField K) (CopyField L) := copyFieldAlgebra K L
    FiniteDimensional (CopyField K) (CopyField L) := by
  classical
  let _ : Algebra (CopyField K) (CopyField L) := copyFieldAlgebra K L
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := L)
  refine Module.Finite.of_fg_top ⟨s.image (copyFieldRingEquiv L), eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hmem : ∀ z ∈ Submodule.span K (s : Set L), copyFieldRingEquiv L z ∈
      Submodule.span (CopyField K) ((s.image (copyFieldRingEquiv L) : Finset _) : Set _) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
    | zero => exact (_root_.map_zero (copyFieldRingEquiv L)).symm ▸ Submodule.zero_mem _
    | add _ _ _ _ ha hb =>
      exact (_root_.map_add (copyFieldRingEquiv L) _ _).symm ▸ Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      have hsm : copyFieldRingEquiv L (c • a) =
          copyFieldRingEquiv K c • copyFieldRingEquiv L a := by
        rw [Algebra.smul_def, Algebra.smul_def, _root_.map_mul]
        congr 1
      exact hsm ▸ Submodule.smul_mem _ _ ha
  have hx := hmem ((copyFieldRingEquiv L).symm x) (hs.symm ▸ Submodule.mem_top)
  rwa [(copyFieldRingEquiv L).apply_symm_apply] at hx

private theorem copyFieldNormal (K L : Type) [Field K] [Field L] [Algebra K L] [Normal K L] :
    let _ : Algebra (CopyField K) (CopyField L) := copyFieldAlgebra K L
    Normal (CopyField K) (CopyField L) := by
  let _ : Algebra (CopyField K) (CopyField L) := copyFieldAlgebra K L
  have hcomm : (algebraMap (CopyField K) (CopyField L)).comp (copyFieldRingEquiv K).toRingHom =
      (copyFieldRingEquiv L).toRingHom.comp (algebraMap K L) := RingHom.ext fun c ↦ by
    change copyFieldRingEquiv L
        (algebraMap K L ((copyFieldRingEquiv K).symm (copyFieldRingEquiv K c))) =
      copyFieldRingEquiv L (algebraMap K L c)
    rw [(copyFieldRingEquiv K).symm_apply_apply]
  have hP0 : ∀ x : CopyField L, Polynomial.aeval x
      ((minpoly K ((copyFieldRingEquiv L).symm x)).map (copyFieldRingEquiv K).toRingHom) = 0 := by
    intro x
    let y : L := (copyFieldRingEquiv L).symm x
    have hxy : x = (copyFieldRingEquiv L).toRingHom y :=
      ((copyFieldRingEquiv L).apply_symm_apply x).symm
    change Polynomial.aeval x ((minpoly K y).map (copyFieldRingEquiv K).toRingHom) = 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm, hxy, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, minpoly.aeval, _root_.map_zero]
  have _ : Algebra.IsAlgebraic (CopyField K) (CopyField L) :=
    ⟨fun x ↦ IsIntegral.isAlgebraic
      ⟨(minpoly K ((copyFieldRingEquiv L).symm x)).map (copyFieldRingEquiv K).toRingHom,
        (minpoly.monic (Normal.isIntegral inferInstance _)).map _, hP0 x⟩⟩
  refine ⟨fun x ↦ ?_⟩
  let y : L := (copyFieldRingEquiv L).symm x
  have hy : IsIntegral K y := Normal.isIntegral inferInstance y
  have hdvd : minpoly (CopyField K) x ∣ (minpoly K y).map (copyFieldRingEquiv K).toRingHom :=
    minpoly.dvd (CopyField K) x (hP0 x)
  have heq : ((minpoly K y).map (copyFieldRingEquiv K).toRingHom).map
        (algebraMap (CopyField K) (CopyField L)) =
      ((minpoly K y).map (algebraMap K L)).map (copyFieldRingEquiv L).toRingHom := by
    rw [Polynomial.map_map, Polynomial.map_map, hcomm]
  have hne : ((minpoly K y).map (algebraMap K L)).map (copyFieldRingEquiv L).toRingHom ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (copyFieldRingEquiv L).injective,
      Polynomial.map_ne_zero_iff (algebraMap K L).injective]
    exact minpoly.ne_zero hy
  exact ((Normal.splits (inferInstance : Normal K L) y).map _).of_dvd hne
    (heq ▸ Polynomial.map_dvd _ hdvd)

/-- `openSubgroupMap U V` is contained in `U`. -/
theorem openSubgroupMap_le {G : Type} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (V : OpenSubgroup U.toSubgroup) :
    openSubgroupMap U V ≤ U := fun g hg ↦ by
  rcases (mem_openSubgroupMap_iff U V g).mp hg with ⟨u, _, rfl⟩
  exact u.2

private def q0FixedFieldTopEquiv (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
      instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    q0FixedField p N (openSubgroupMap U V.toOpenSubgroup) ≃ₐ[q0FixedField p N U]
      q0TopField p N U V :=
  let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
    instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
  let eQ := IntermediateField.equivOfEq (q0FixedField_openSubgroupMap_eq_q0TopField p N U V)
  { eQ.toRingEquiv with
    commutes' := fun _ ↦ Subtype.ext rfl }

/-- Galois property of `q0FixedField p N (openSubgroupMap U V) / q0FixedField p N U`. -/
theorem isGalois_q0FixedField_openSubgroupMap (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
      instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    IsGalois (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
  let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
    instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
  let eTop := q0FixedFieldTopEquiv p N U V
  { to_isSeparable := Algebra.IsSeparable.of_algHom _ _ eTop.toAlgHom
    to_normal := Normal.of_algEquiv eTop.symm }

private theorem q0FixedField_mem_of_gal_mem (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) {u : U.toSubgroup}
    {g : TauCeti.AbsoluteGaloisGroup ℚ} (hg : QuotientGroup.mk g = u.1)
    {x : SeparableClosure ℚ} (hx : x ∈ q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :
    g x ∈ q0FixedField p N (openSubgroupMap U V.toOpenSubgroup) := by
  rw [q0FixedField_eq] at hx ⊢
  intro ⟨h, hh⟩
  have hconj : g⁻¹ * h * g ∈
      (q0LiftOpenSubgroup p N (openSubgroupMap U V.toOpenSubgroup)).toSubgroup := by
    change QuotientGroup.mk (g⁻¹ * h * g) ∈ (openSubgroupMap U V.toOpenSubgroup).toSubgroup
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg]
    rcases (mem_openSubgroupMap_iff U V.toOpenSubgroup _).mp hh with ⟨v, hv, hvh⟩
    refine (mem_openSubgroupMap_iff U V.toOpenSubgroup _).mpr
      ⟨u⁻¹ * v * u, ?_, by simp [hvh]⟩
    have hc := V.isNormal'.conj_mem v hv u⁻¹
    simpa [inv_inv] using hc
  have hfix : (g⁻¹ * h * g) x = x := hx ⟨g⁻¹ * h * g, hconj⟩
  calc h (g x) = (g * g⁻¹) (h (g x)) := by rw [mul_inv_cancel, AlgEquiv.one_apply]
    _ = g ((g⁻¹ * h * g) x) := rfl
    _ = g x := congrArg g hfix

/-- Galois automorphism of `q0FixedField p N (openSubgroupMap U V)` over `q0FixedField p N U`
induced by `u : U.toSubgroup`. -/
def q0FixedFieldAct (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup) :
    let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
      instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    q0FixedField p N (openSubgroupMap U V.toOpenSubgroup) ≃ₐ[q0FixedField p N U]
      q0FixedField p N (openSubgroupMap U V.toOpenSubgroup) :=
  let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
    instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
  let g := (QuotientGroup.mk_surjective u.1).choose
  have hg : QuotientGroup.mk g = u.1 := (QuotientGroup.mk_surjective u.1).choose_spec
  have hginv : QuotientGroup.mk g⁻¹ = (u⁻¹).1 := by
    rw [QuotientGroup.mk_inv, hg]
    rfl
  { toFun := fun x ↦ ⟨g x.1, q0FixedField_mem_of_gal_mem p N U V hg x.2⟩
    invFun := fun x ↦ ⟨g⁻¹ x.1, q0FixedField_mem_of_gal_mem p N U V hginv x.2⟩
    left_inv := fun x ↦ Subtype.ext (g.symm_apply_apply x.1)
    right_inv := fun x ↦ Subtype.ext (g.apply_symm_apply x.1)
    map_mul' := fun a b ↦ Subtype.ext (_root_.map_mul g a.1 b.1)
    map_add' := fun a b ↦ Subtype.ext (_root_.map_add g a.1 b.1)
    commutes' := fun a ↦ Subtype.ext <| by
      have hfix : g ∈ (q0FixedField p N U).fixingSubgroup := by
        rw [fixingSubgroup_q0FixedField]
        change QuotientGroup.mk g ∈ U.toSubgroup
        rw [hg]
        exact u.2
      exact hfix a }

/-- Underlying action of `q0FixedFieldAct` on `SeparableClosure ℚ`. -/
theorem q0FixedFieldAct_apply_val (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup)
    {g : TauCeti.AbsoluteGaloisGroup ℚ} (hg : QuotientGroup.mk g = u.1)
    (x : q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :
    ((q0FixedFieldAct p N U V u x :
        q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) : SeparableClosure ℚ) = g x.1 := by
  let g₀ := (QuotientGroup.mk_surjective u.1).choose
  have hg₀ : QuotientGroup.mk g₀ = u.1 := (QuotientGroup.mk_surjective u.1).choose_spec
  have hker : g₀⁻¹ * g ∈ sepSRamifiedKer p N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg₀, hg,
      inv_mul_cancel]
  have hfix : (g₀⁻¹ * g) x.1 = x.1 := by
    let xv : SeparableClosure ℚ := x.1
    have hx : xv ∈ q0FixedField p N (openSubgroupMap U V.toOpenSubgroup) := x.2
    rw [q0FixedField_eq] at hx
    exact hx ⟨g₀⁻¹ * g, sepSRamifiedKer_le_q0LiftOpenSubgroup p N _ hker⟩
  change g₀ x.1 = g x.1
  calc g₀ x.1 = g₀ ((g₀⁻¹ * g) x.1) := (congrArg g₀ hfix).symm
    _ = g x.1 := g₀.apply_symm_apply (g x.1)

/-- Canonical group isomorphism `(U ⧸ V) ≃* Gal(q0FixedField V' / q0FixedField U)`. -/
def q0FixedFieldQuotEquivGal (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
      instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    (U.toSubgroup ⧸ V.toSubgroup) ≃*
      (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup) ≃ₐ[q0FixedField p N U]
        q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) := by
  let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
    instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
  let eTop := q0FixedFieldTopEquiv p N U V
  exact (q0QuotEquivGal p N U V).trans (AlgEquiv.autCongr eTop.symm)

/-- Evaluation of `q0FixedFieldQuotEquivGal` on `QuotientGroup.mk u` equals `q0FixedFieldAct`. -/
@[simp]
theorem q0FixedFieldQuotEquivGal_mk (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup) :
    q0FixedFieldQuotEquivGal p N U V (QuotientGroup.mk u) = q0FixedFieldAct p N U V u := by
  let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
    instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective u.1
  let gL : (q0NormalLayer p N U V).ground :=
    ⟨g, by
      rw [q0NormalLayer_ground]
      change QuotientGroup.mk g ∈ U.toSubgroup
      rw [hg]
      exact u.2⟩
  have hmk : QuotientGroup.mk u = q0LayerGalEquivQuot p N U V (QuotientGroup.mk gL) := by
    rw [q0LayerGalEquivQuot_mk]
    exact congrArg QuotientGroup.mk (Subtype.ext hg.symm)
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  rw [hmk, q0FixedFieldAct_apply_val p N U V u hg]
  change ((q0QuotEquivGal p N U V (q0LayerGalEquivQuot p N U V (QuotientGroup.mk gL))
      (q0FixedFieldTopEquiv p N U V x) : q0TopField p N U V) : SeparableClosure ℚ) = g x.1
  rw [coe_q0QuotEquivGal_mk_apply]
  rfl

private theorem q0TopField_mem_of_normal (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (W₁ : OpenNormalSubgroup (openSubgroupMap U V.toOpenSubgroup).toSubgroup)
    (hnorm : ∀ (u : U.toSubgroup) (w w' : (openSubgroupMap U V.toOpenSubgroup).toSubgroup),
      w ∈ W₁.toSubgroup → w'.1 = u.1 * w.1 * u.1⁻¹ → w' ∈ W₁.toSubgroup)
    {u : U.toSubgroup} {g : TauCeti.AbsoluteGaloisGroup ℚ} (hg : QuotientGroup.mk g = u.1)
    {x : SeparableClosure ℚ} (hx : x ∈ q0TopField p N (openSubgroupMap U V.toOpenSubgroup) W₁) :
    g x ∈ q0TopField p N (openSubgroupMap U V.toOpenSubgroup) W₁ := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  rw [q0TopField_eq] at hx ⊢
  intro ⟨h, hh⟩
  rcases hh with ⟨w, hwW, hwh⟩
  let w' : V'.toSubgroup :=
    ⟨u⁻¹.1 * w.1 * (u⁻¹.1)⁻¹, (mem_openSubgroupMap_iff U V.toOpenSubgroup _).mpr <| by
      rcases (mem_openSubgroupMap_iff U V.toOpenSubgroup w.1).mp w.2 with ⟨v, hv, hvw⟩
      refine ⟨u⁻¹ * v * (u⁻¹)⁻¹, V.isNormal'.conj_mem v hv u⁻¹, ?_⟩
      simp [hvw]⟩
  have hconj_w : w' ∈ W₁.toSubgroup := hnorm u⁻¹ w w' hwW rfl
  have hconj_lift : g⁻¹ * h * g ∈ (q0LiftTopOpenSubgroup p N V' W₁).toSubgroup := by
    refine ⟨w', hconj_w, ?_⟩
    change u⁻¹.1 * w.1 * (u⁻¹.1)⁻¹ = QuotientGroup.mk (g⁻¹ * h * g)
    have hwh' : w.1 = QuotientGroup.mk h := hwh
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg, hwh']
    change u.1⁻¹ * QuotientGroup.mk h * (u.1⁻¹)⁻¹ = u.1⁻¹ * QuotientGroup.mk h * u.1
    rw [inv_inv]
  have hfix : (g⁻¹ * h * g) x = x := hx ⟨g⁻¹ * h * g, hconj_lift⟩
  calc h (g x) = (g * g⁻¹) (h (g x)) := by rw [mul_inv_cancel, AlgEquiv.one_apply]
    _ = g ((g⁻¹ * h * g) x) := rfl
    _ = g x := congrArg g hfix

private def q0TopFieldActOfNormal (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (W₁ : OpenNormalSubgroup (openSubgroupMap U V.toOpenSubgroup).toSubgroup)
    (hnorm : ∀ (u : U.toSubgroup) (w w' : (openSubgroupMap U V.toOpenSubgroup).toSubgroup),
      w ∈ W₁.toSubgroup → w'.1 = u.1 * w.1 * u.1⁻¹ → w' ∈ W₁.toSubgroup)
    (u : U.toSubgroup) :
    q0TopField p N (openSubgroupMap U V.toOpenSubgroup) W₁ ≃+*
      q0TopField p N (openSubgroupMap U V.toOpenSubgroup) W₁ :=
  let g := (QuotientGroup.mk_surjective u.1).choose
  have hg : QuotientGroup.mk g = u.1 := (QuotientGroup.mk_surjective u.1).choose_spec
  have hginv : QuotientGroup.mk g⁻¹ = (u⁻¹).1 := by
    rw [QuotientGroup.mk_inv, hg]
    rfl
  { toFun := fun x ↦ ⟨g x.1, q0TopField_mem_of_normal p N U V W₁ hnorm hg x.2⟩
    invFun := fun x ↦ ⟨g⁻¹ x.1, q0TopField_mem_of_normal p N U V W₁ hnorm hginv x.2⟩
    left_inv := fun x ↦ Subtype.ext (g.symm_apply_apply x.1)
    right_inv := fun x ↦ Subtype.ext (g.apply_symm_apply x.1)
    map_mul' := fun a b ↦ Subtype.ext (_root_.map_mul g a.1 b.1)
    map_add' := fun a b ↦ Subtype.ext (_root_.map_add g a.1 b.1) }

private theorem q0TopFieldActOfNormal_apply_val (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (W₁ : OpenNormalSubgroup (openSubgroupMap U V.toOpenSubgroup).toSubgroup)
    (hnorm : ∀ (u : U.toSubgroup) (w w' : (openSubgroupMap U V.toOpenSubgroup).toSubgroup),
      w ∈ W₁.toSubgroup → w'.1 = u.1 * w.1 * u.1⁻¹ → w' ∈ W₁.toSubgroup)
    (u : U.toSubgroup) {g : TauCeti.AbsoluteGaloisGroup ℚ} (hg : QuotientGroup.mk g = u.1)
    (x : q0TopField p N (openSubgroupMap U V.toOpenSubgroup) W₁) :
    ((q0TopFieldActOfNormal p N U V W₁ hnorm u x :
        q0TopField p N (openSubgroupMap U V.toOpenSubgroup) W₁) : SeparableClosure ℚ) = g x.1 := by
  let g₀ := (QuotientGroup.mk_surjective u.1).choose
  have hg₀ : QuotientGroup.mk g₀ = u.1 := (QuotientGroup.mk_surjective u.1).choose_spec
  have hker : g₀⁻¹ * g ∈ sepSRamifiedKer p N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg₀, hg,
      inv_mul_cancel]
  have hfix : (g₀⁻¹ * g) x.1 = x.1 := by
    let xv : SeparableClosure ℚ := x.1
    have hx : xv ∈ q0TopField p N (openSubgroupMap U V.toOpenSubgroup) W₁ := x.2
    rw [q0TopField_eq] at hx
    exact hx ⟨g₀⁻¹ * g, sepSRamifiedKer_le_q0LiftTop p N _ W₁ hker⟩
  change g₀ x.1 = g x.1
  calc g₀ x.1 = g₀ ((g₀⁻¹ * g) x.1) := (congrArg g₀ hfix).symm
    _ = g x.1 := g₀.apply_symm_apply (g x.1)

/-- Conjugation continuous automorphism `w ↦ u⁻¹ * w * u` on `openSubgroupMap U V`. -/
def q0ConjOpenSubgroupMap (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup) :
    (openSubgroupMap U V.toOpenSubgroup).toSubgroup →ₜ*
      (openSubgroupMap U V.toOpenSubgroup).toSubgroup where
  toFun w := ⟨u.1⁻¹ * w.1 * u.1, (mem_openSubgroupMap_iff U V.toOpenSubgroup _).mpr <| by
    rcases (mem_openSubgroupMap_iff U V.toOpenSubgroup w.1).mp w.2 with ⟨v, hv, hvw⟩
    have hc := V.isNormal'.conj_mem v hv u⁻¹
    refine ⟨u⁻¹ * v * u, ?_, by simp [hvw]⟩
    simpa [inv_inv] using hc⟩
  map_one' := Subtype.ext (by
    change u.1⁻¹ * 1 * u.1 = 1
    group)
  map_mul' a b := Subtype.ext (by
    change u.1⁻¹ * (a.1 * b.1) * u.1 = (u.1⁻¹ * a.1 * u.1) * (u.1⁻¹ * b.1 * u.1)
    group)
  continuous_toFun :=
    (((continuous_const.mul continuous_subtype_val).mul continuous_const)).subtype_mk _

/-- Underlying element formula for `q0ConjOpenSubgroupMap`. -/
@[simp]
theorem q0ConjOpenSubgroupMap_apply_val (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup)
    (w : (openSubgroupMap U V.toOpenSubgroup).toSubgroup) :
    (q0ConjOpenSubgroupMap p N U V u w).1 = u.1⁻¹ * w.1 * u.1 := by
  rfl

private def conjGalOfRingEquiv {E L : Type} [Field E] [Field L] [Algebra E L]
    (σ : E ≃+* E) (τ : L ≃+* L) (hτ : ∀ a : E, τ (algebraMap E L a) = algebraMap E L (σ a))
    (γ : L ≃ₐ[E] L) : L ≃ₐ[E] L :=
  { τ.trans (γ.toRingEquiv.trans τ.symm) with
    commutes' := fun a ↦ τ.injective <| by
      change τ (τ.symm (γ (τ (algebraMap E L a)))) = τ (algebraMap E L a)
      rw [τ.apply_symm_apply, hτ, γ.commutes] }

private theorem conjGalOfRingEquiv_apply {E L : Type} [Field E] [Field L] [Algebra E L]
    (σ : E ≃+* E) (τ : L ≃+* L) (hτ : ∀ a : E, τ (algebraMap E L a) = algebraMap E L (σ a))
    (γ : L ≃ₐ[E] L) (x : L) :
    τ (conjGalOfRingEquiv σ τ hτ γ x) = γ (τ x) :=
  τ.apply_symm_apply (γ (τ x))

private theorem conjGalOfRingEquiv_mul {E L : Type} [Field E] [Field L] [Algebra E L]
    (σ : E ≃+* E) (τ : L ≃+* L) (hτ : ∀ a : E, τ (algebraMap E L a) = algebraMap E L (σ a))
    (γ₁ γ₂ : L ≃ₐ[E] L) :
    conjGalOfRingEquiv σ τ hτ (γ₁ * γ₂) =
      conjGalOfRingEquiv σ τ hτ γ₁ * conjGalOfRingEquiv σ τ hτ γ₂ :=
  AlgEquiv.ext fun x ↦ τ.injective <| by
    rw [conjGalOfRingEquiv_apply]
    change γ₁ (γ₂ (τ x)) = τ (conjGalOfRingEquiv σ τ hτ γ₁ (conjGalOfRingEquiv σ τ hτ γ₂ x))
    rw [conjGalOfRingEquiv_apply, conjGalOfRingEquiv_apply]

private def conjUnitsCocycle₂ {E L : Type} [Field E] [Field L] [Algebra E L]
    (σ : E ≃+* E) (τ : L ≃+* L) (hτ : ∀ a : E, τ (algebraMap E L a) = algebraMap E L (σ a))
    (c₁ : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/E) Lˣ)) :
    groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/E) Lˣ) :=
  let B := Rep.ofMulDistribMulAction Gal(L/E) Lˣ
  let c₂_fun : Gal(L/E) × Gal(L/E) → B.V := fun p ↦
    Rep.toAdditive.symm (.ofMul (Units.map τ.toMonoidHom
      (Rep.toAdditive (c₁ (conjGalOfRingEquiv σ τ hτ p.1, conjGalOfRingEquiv σ τ hτ p.2))).toMul))
  ⟨c₂_fun, by
    rw [groupCohomology.mem_cocycles₂_iff]
    intro γ₁ γ₂ γ₃
    have hc₁ := (groupCohomology.mem_cocycles₂_iff c₁.1).mp c₁.2
      (conjGalOfRingEquiv σ τ hτ γ₁) (conjGalOfRingEquiv σ τ hτ γ₂)
      (conjGalOfRingEquiv σ τ hτ γ₃)
    have hmul := congrArg (fun v : B.V ↦ Units.map τ.toMonoidHom (Rep.toAdditive v).toMul) hc₁
    apply Rep.toAdditive.injective
    apply Additive.toMul.injective
    apply Units.ext
    have h_act : ∀ (γ : L ≃ₐ[E] L) (v : B.V),
        (((Rep.toAdditive (B.ρ γ (Rep.toAdditive.symm
          (.ofMul (Units.map τ.toMonoidHom (Rep.toAdditive v).toMul))))).toMul : Lˣ) : L) =
        τ (((Rep.toAdditive (B.ρ (conjGalOfRingEquiv σ τ hτ γ) v)).toMul : Lˣ) : L) :=
      fun γ v ↦ by
        change γ (τ (((Rep.toAdditive v).toMul : Lˣ) : L)) =
          τ (conjGalOfRingEquiv σ τ hτ γ (((Rep.toAdditive v).toMul : Lˣ) : L))
        exact (conjGalOfRingEquiv_apply σ τ hτ γ _).symm
    have hL := congrArg Units.val hmul
    simp only [_root_.map_add, toMul_add, _root_.map_mul, Units.val_mul, Units.coe_map] at hL ⊢
    dsimp only [c₂_fun]
    rw [h_act]
    simp only [AddEquiv.apply_symm_apply, toMul_ofMul, Units.coe_map, conjGalOfRingEquiv_mul]
    exact hL⟩

private theorem brBaseChange_relBrInfl_with_alg {E L F M : Type} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] [Normal E L]
    [Field F] [Algebra E F] [Field M] [Algebra F M] [FiniteDimensional F M] [Normal F M]
    [Algebra E M] [IsScalarTower E F M] [Algebra L M] [IsScalarTower E L M]
    (σ_top : L →ₐ[E] SeparableClosure E) (σ_copy : M →ₐ[F] SeparableClosure F)
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/E) Lˣ)) :
    brBaseChange E F (relBrInfl E L σ_top (groupCohomology.H2π _ c)) =
      relBrInfl F M σ_copy (groupCohomology.H2π _ (groupCohomology.mapCocycles₂
        ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom E))
        (unitsBaseChangeHom E L F M) c)) := by
  rw [brBaseChange_relBrInfl E F L M σ_top σ_copy, groupCohomology.H2π_comp_map_apply]

private theorem mapCocycles₂_unitsBaseChangeHom_val {E L F M : Type} [Field E] [Field L]
    [Algebra E L] [Normal E L]
    [Field F] [Algebra E F] [Field M] [Algebra F M] [Algebra E M] [IsScalarTower E F M]
    [Algebra L M] [IsScalarTower E L M]
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/E) Lˣ))
    (γ₁' γ₂' : M ≃ₐ[F] M) :
    (((Rep.toAdditive (groupCohomology.mapCocycles₂
      ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom E))
      (unitsBaseChangeHom E L F M) c (γ₁', γ₂'))).toMul : Mˣ) : M) =
      algebraMap L M (((Rep.toAdditive (c
        (((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom E)) γ₁',
         ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom E)) γ₂'))).toMul :
           Lˣ) : L) := by
  have h := congrArg Units.val (toMul_mapCocycles₂_unitsBaseChangeHom E L F M c γ₁' γ₂')
  simpa only [Units.coe_map, MonoidHom.coe_ofClass] using h

private def brBaseChangeOfEquiv {K L : Type} [Field K] [Field L] (e : K ≃+* L) : Br K →+ Br L :=
  @brBaseChange K _ L _ e.toRingHom.toAlgebra

private def uncopyGal {E L : Type} [Field E] [Field L] [Algebra E L]
    (γ' : let _ : Algebra (CopyField E) (CopyField L) := copyFieldAlgebra E L
      CopyField L ≃ₐ[CopyField E] CopyField L) : L ≃ₐ[E] L :=
  let _ : Algebra (CopyField E) (CopyField L) := copyFieldAlgebra E L
  AlgEquiv.ofRingEquiv (f :=
    (copyFieldRingEquiv L).trans (γ'.toRingEquiv.trans (copyFieldRingEquiv L).symm))
    (fun a ↦ (copyFieldRingEquiv L).injective <| by
      change γ' (algebraMap (CopyField E) (CopyField L) (copyFieldRingEquiv E a)) = _
      rw [γ'.commutes]
      rfl)

private theorem brBaseChange_relBrInfl_copyField_conj {E L : Type} [Field E] [CharZero E] [Field L]
    [Algebra E L] [FiniteDimensional E L] [Normal E L]
    (σ : E ≃+* E) (τ : L ≃+* L) (hτ : ∀ a : E, τ (algebraMap E L a) = algebraMap E L (σ a))
    (σ_top : L →ₐ[E] SeparableClosure E)
    (c₁ : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/E) Lˣ)) :
    brBaseChangeOfEquiv (σ.trans (copyFieldRingEquiv E))
      (relBrInfl E L σ_top (groupCohomology.H2π _ c₁)) =
    brBaseChangeOfEquiv (copyFieldRingEquiv E)
      (relBrInfl E L σ_top (groupCohomology.H2π _ (conjUnitsCocycle₂ σ τ hτ c₁))) := by
  let _ : Algebra (CopyField E) (CopyField L) := copyFieldAlgebra E L
  have _ : FiniteDimensional (CopyField E) (CopyField L) := copyFieldFiniteDimensional E L
  have _ : Normal (CopyField E) (CopyField L) := copyFieldNormal E L
  have _ : CharZero (CopyField E) :=
    ⟨fun a b h ↦ Nat.cast_injective ((copyFieldRingEquiv E).injective (by simpa using h))⟩
  let σ_copy : CopyField L →ₐ[CopyField E] SeparableClosure (CopyField E) := IsSepClosed.lift
  have hL : ∃ z₁ : groupCohomology.cocycles₂
      (Rep.ofMulDistribMulAction Gal(CopyField L/CopyField E) (CopyField L)ˣ),
      brBaseChangeOfEquiv (σ.trans (copyFieldRingEquiv E))
        (relBrInfl E L σ_top (groupCohomology.H2π _ c₁)) =
        relBrInfl (CopyField E) (CopyField L) σ_copy (groupCohomology.H2π _ z₁) ∧
      ∀ γ₁' γ₂' : CopyField L ≃ₐ[CopyField E] CopyField L,
        (((Rep.toAdditive (z₁ (γ₁', γ₂'))).toMul : (CopyField L)ˣ) : CopyField L) =
          copyFieldRingEquiv L (τ (((Rep.toAdditive (c₁
            (conjGalOfRingEquiv σ τ hτ (uncopyGal γ₁'),
             conjGalOfRingEquiv σ τ hτ (uncopyGal γ₂')))).toMul : Lˣ) : L)) := by
    let _ : Algebra E (CopyField E) := (σ.trans (copyFieldRingEquiv E)).toRingHom.toAlgebra
    let _ : Algebra L (CopyField L) := (τ.trans (copyFieldRingEquiv L)).toRingHom.toAlgebra
    let _ : Algebra E (CopyField L) :=
      ((τ.trans (copyFieldRingEquiv L)).toRingHom.comp (algebraMap E L)).toAlgebra
    have _ : IsScalarTower E (CopyField E) (CopyField L) :=
      IsScalarTower.of_algebraMap_eq fun a ↦ by
        change copyFieldRingEquiv L (τ (algebraMap E L a)) =
          copyFieldRingEquiv L (algebraMap E L
            ((copyFieldRingEquiv E).symm (copyFieldRingEquiv E (σ a))))
        rw [(copyFieldRingEquiv E).symm_apply_apply, hτ]
    have _ : IsScalarTower E L (CopyField L) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    refine ⟨_, brBaseChange_relBrInfl_with_alg σ_top σ_copy c₁, fun γ₁' γ₂' ↦ ?_⟩
    rw [mapCocycles₂_unitsBaseChangeHom_val]
    have hres : ∀ γ' : CopyField L ≃ₐ[CopyField E] CopyField L,
        ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom E)) γ' =
          conjGalOfRingEquiv σ τ hτ (uncopyGal γ') := fun γ' ↦
      AlgEquiv.ext fun x ↦ τ.injective <| (copyFieldRingEquiv L).injective <| by
        have hc := AlgEquiv.restrictNormal_commutes (γ'.restrictScalars E) L x
        change copyFieldRingEquiv L (τ _) = copyFieldRingEquiv L (τ _)
        rw [conjGalOfRingEquiv_apply]
        exact hc.trans (by
          change γ' (copyFieldRingEquiv L (τ x)) =
            copyFieldRingEquiv L ((copyFieldRingEquiv L).symm (γ' (copyFieldRingEquiv L (τ x))))
          rw [(copyFieldRingEquiv L).apply_symm_apply])
    rw [hres γ₁', hres γ₂']
    rfl
  have hR : ∃ z₂ : groupCohomology.cocycles₂
      (Rep.ofMulDistribMulAction Gal(CopyField L/CopyField E) (CopyField L)ˣ),
      brBaseChangeOfEquiv (copyFieldRingEquiv E)
        (relBrInfl E L σ_top (groupCohomology.H2π _ (conjUnitsCocycle₂ σ τ hτ c₁))) =
        relBrInfl (CopyField E) (CopyField L) σ_copy (groupCohomology.H2π _ z₂) ∧
      ∀ γ₁' γ₂' : CopyField L ≃ₐ[CopyField E] CopyField L,
        (((Rep.toAdditive (z₂ (γ₁', γ₂'))).toMul : (CopyField L)ˣ) : CopyField L) =
          copyFieldRingEquiv L (τ (((Rep.toAdditive (c₁
            (conjGalOfRingEquiv σ τ hτ (uncopyGal γ₁'),
             conjGalOfRingEquiv σ τ hτ (uncopyGal γ₂')))).toMul : Lˣ) : L)) := by
    let _ : Algebra E (CopyField E) := (copyFieldRingEquiv E).toRingHom.toAlgebra
    let _ : Algebra L (CopyField L) := (copyFieldRingEquiv L).toRingHom.toAlgebra
    let _ : Algebra E (CopyField L) :=
      ((copyFieldRingEquiv L).toRingHom.comp (algebraMap E L)).toAlgebra
    have _ : IsScalarTower E (CopyField E) (CopyField L) :=
      IsScalarTower.of_algebraMap_eq fun a ↦ by
        change copyFieldRingEquiv L (algebraMap E L a) =
          copyFieldRingEquiv L (algebraMap E L
            ((copyFieldRingEquiv E).symm (copyFieldRingEquiv E a)))
        rw [(copyFieldRingEquiv E).symm_apply_apply]
    have _ : IsScalarTower E L (CopyField L) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    refine ⟨_, brBaseChange_relBrInfl_with_alg σ_top σ_copy (conjUnitsCocycle₂ σ τ hτ c₁),
      fun γ₁' γ₂' ↦ ?_⟩
    rw [mapCocycles₂_unitsBaseChangeHom_val]
    have hres : ∀ γ' : CopyField L ≃ₐ[CopyField E] CopyField L,
        ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom E)) γ' =
          uncopyGal γ' := fun γ' ↦
      AlgEquiv.ext fun x ↦ (copyFieldRingEquiv L).injective <| by
        have hc := AlgEquiv.restrictNormal_commutes (γ'.restrictScalars E) L x
        exact hc.trans (by
          change γ' (copyFieldRingEquiv L x) =
            copyFieldRingEquiv L ((copyFieldRingEquiv L).symm (γ' (copyFieldRingEquiv L x)))
          rw [(copyFieldRingEquiv L).apply_symm_apply])
    rw [hres γ₁', hres γ₂']
    rfl
  obtain ⟨z₁, hz₁_br, hz₁_val⟩ := hL
  obtain ⟨z₂, hz₂_br, hz₂_val⟩ := hR
  have hz_eq : z₁ = z₂ := Subtype.ext (funext fun ⟨γ₁', γ₂'⟩ ↦
    Rep.toAdditive.injective (Additive.toMul.injective (Units.ext
      ((hz₁_val γ₁' γ₂').trans (hz₂_val γ₁' γ₂').symm))))
  exact hz₁_br.trans ((congrArg (fun t ↦ relBrInfl (CopyField E) (CopyField L) σ_copy
    (groupCohomology.H2π _ t)) hz_eq).trans hz₂_br.symm)

private theorem explicitMap2_explicitInfl2_eq_of_cocycle {G M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (W : Subgroup G) [W.Normal] (φ : G →ₜ* G) (f : M →+ M)
    (hφf : ∀ (g : G) (m : M), f (φ g • m) = g • f m)
    (z₁ z₂ : Z2 (G ⧸ W) (FixedPoints.addSubgroup W M))
    (hval : ∀ g₁ g₂ : G,
      f (z₁.1 (QuotientGroup.mk (φ g₁), QuotientGroup.mk (φ g₂))).1 =
        (z₂.1 (QuotientGroup.mk g₁, QuotientGroup.mk g₂)).1) :
    explicitMap2 G M G M φ f continuous_of_discreteTopology hφf
        (explicitInfl2 G M W (z₁ : H2 (G ⧸ W) (FixedPoints.addSubgroup W M))) =
      explicitInfl2 G M W (z₂ : H2 (G ⧸ W) (FixedPoints.addSubgroup W M)) := by
  rw [explicitInfl2_mk, explicitInfl2_mk, explicitMap2_mk]
  refine congrArg (fun t : Z2 G M ↦ (t : H2 G M)) (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
  have h1 := cocyclesMap2_apply G M G M φ f continuous_of_discreteTopology hφf
    (cocyclesMap2 (G ⧸ W) (FixedPoints.addSubgroup W M) G M W.quotientMkContinuousMonoidHom
      (FixedPoints.addSubgroup W M).subtype (continuous_fixedPoints_addSubgroup_subtype G M W)
      W.fixedPoints_subtype_quotientMk_smul z₁) g₁ g₂
  have h2 := cocyclesMap2_apply (G ⧸ W) (FixedPoints.addSubgroup W M) G M
    W.quotientMkContinuousMonoidHom (FixedPoints.addSubgroup W M).subtype
    (continuous_fixedPoints_addSubgroup_subtype G M W) W.fixedPoints_subtype_quotientMk_smul
    z₁ (φ g₁) (φ g₂)
  have h3 := cocyclesMap2_apply (G ⧸ W) (FixedPoints.addSubgroup W M) G M
    W.quotientMkContinuousMonoidHom (FixedPoints.addSubgroup W M).subtype
    (continuous_fixedPoints_addSubgroup_subtype G M W) W.fixedPoints_subtype_quotientMk_smul
    z₂ g₁ g₂
  rw [Subgroup.quotientMkContinuousMonoidHom_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply] at h2 h3
  exact h1.trans ((congrArg f h2).trans ((hval g₁ g₂).trans h3.symm))

private theorem explicitCoeff2_explicitMap2_comm {G M N : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (ι : M →+[G] N) (φ : G →ₜ* G) (aM : M →+ M) (aN : N →+ N)
    (hM : ∀ g m, aM (φ g • m) = g • aM m) (hN : ∀ g n, aN (φ g • n) = g • aN n)
    (hcomm : ∀ m : M, ι (aM m) = aN (ι m)) (x : H2 G M) :
    explicitCoeff2 G M ι continuous_of_discreteTopology
        (explicitMap2 G M G M φ aM continuous_of_discreteTopology hM x) =
      explicitMap2 G N G N φ aN continuous_of_discreteTopology hN
        (explicitCoeff2 G M ι continuous_of_discreteTopology x) := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitMap2_mk, explicitCoeff2_mk, explicitCoeff2_mk, explicitMap2_mk]
    refine congrArg (fun t : Z2 G N ↦ (t : H2 G N)) (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    let cM := cocyclesMap2 G M G M φ aM continuous_of_discreteTopology hM c
    let cN := cocyclesMap2 G M G N (ContinuousMonoidHom.id G) ι.toAddMonoidHom
      continuous_of_discreteTopology (fun g m ↦ _root_.map_smul ι g m) c
    have h1 := cocyclesMap2_apply G M G N (ContinuousMonoidHom.id G) ι.toAddMonoidHom
      continuous_of_discreteTopology (fun g m ↦ _root_.map_smul ι g m) cM g₁ g₂
    have h2 := cocyclesMap2_apply G M G M φ aM continuous_of_discreteTopology hM c g₁ g₂
    have h3 := cocyclesMap2_apply G N G N φ aN continuous_of_discreteTopology hN cN g₁ g₂
    have h4 := cocyclesMap2_apply G M G N (ContinuousMonoidHom.id G) ι.toAddMonoidHom
      continuous_of_discreteTopology (fun g m ↦ _root_.map_smul ι g m) c (φ g₁) (φ g₂)
    exact h1.trans ((congrArg ι h2).trans ((hcomm _).trans ((congrArg aN h4).symm.trans h3.symm)))

private def layerCocycle2OfCocycles₂ {G H M : Type}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    (B : Rep ℤ H) (φ : G ≃* H) (ψ : B.V ≃+ M)
    (hψ : ∀ g m, ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m))
    (c : groupCohomology.cocycles₂ B) : Z2 G M :=
  ⟨fun q ↦ ψ (c (φ q.1, φ q.2)), by
    refine mem_Z2_iff.mpr ⟨continuous_of_discreteTopology, fun a b d ↦ ?_⟩
    apply ψ.symm.injective
    have hc := (groupCohomology.mem_cocycles₂_iff c.1).mp c.2 (φ a) (φ b) (φ d)
    rw [_root_.map_add, _root_.map_add, hψ, ψ.symm_apply_apply, ψ.symm_apply_apply,
      ψ.symm_apply_apply, ψ.symm_apply_apply, _root_.map_mul, _root_.map_mul]
    exact hc⟩

private theorem layerEquivGroupCohomology_symm_H2π_eq {G H M : Type}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (B : Rep ℤ H) (φ : G ≃* H) (ψ : B.V ≃+ M)
    (hψ : ∀ g m, ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m))
    (c : groupCohomology.cocycles₂ B) :
    (layerEquivGroupCohomology B φ ψ hψ).symm (groupCohomology.H2π B c) =
      (layerCocycle2OfCocycles₂ B φ ψ hψ c : H2 G M) := by
  apply (layerEquivGroupCohomology B φ ψ hψ).injective
  rw [AddEquiv.apply_symm_apply]
  exact (explicitH2AddEquivGroupCohomology_mk φ ψ.symm hψ _ c fun q ↦ by
    change c q = ψ.symm (ψ (c (φ (φ.symm q.1), φ (φ.symm q.2))))
    rw [ψ.symm_apply_apply, φ.apply_symm_apply, φ.apply_symm_apply]).symm

private theorem q0ConjOpenSubgroupMap_smul {p N : ℕ}
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup)
    {M : Type} [AddCommGroup M]
    [DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) M]
    (w : (openSubgroupMap U V.toOpenSubgroup).toSubgroup) (m : M) :
    DistribSMul.toAddMonoidHom M u.1 (q0ConjOpenSubgroupMap p N U V u w • m) =
      w • DistribSMul.toAddMonoidHom M u.1 m := by
  change u.1 • ((u.1⁻¹ * w.1 * u.1) • m) = w.1 • (u.1 • m)
  rw [smul_smul, smul_smul]
  congr 1
  group

private theorem exists_explicitInfl2_q0Units (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (z : H2 W.toSubgroup (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))) :
    ∃ (W₀ : OpenNormalSubgroup W.toSubgroup)
      (z₀ : H2 (W.toSubgroup ⧸ W₀.toSubgroup)
        (FixedPoints.addSubgroup W₀.toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)))),
      explicitInfl2 W.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) W₀.toSubgroup z₀ = z := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : TotallyDisconnectedSpace W.toSubgroup := Subtype.totallyDisconnectedSpace
  exact exists_explicitInfl2_eq z

private theorem explicitMap2_layer_infl_conj {G E L M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field E] [Field L] [Algebra E L]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (W₁ : OpenNormalSubgroup G) (φ_G : G →ₜ* G) (aM : M →+ M)
    (haM : ∀ (g : G) (m : M), aM (φ_G g • m) = g • aM m)
    (σ : E ≃+* E) (τ_u : L ≃+* L)
    (hτ_alg : ∀ a : E, τ_u (algebraMap E L a) = algebraMap E L (σ a))
    (φ : (G ⧸ W₁.toSubgroup) ≃* Gal(L/E))
    (ψ : (Rep.ofMulDistribMulAction Gal(L/E) Lˣ).V ≃+ FixedPoints.addSubgroup W₁.toSubgroup M)
    (hψ : ∀ q m, ψ.symm (q • m) = (Rep.ofMulDistribMulAction Gal(L/E) Lˣ).ρ (φ q) (ψ.symm m))
    (eH2 : H2 (G ⧸ W₁.toSubgroup) (FixedPoints.addSubgroup W₁.toSubgroup M) ≃+
      groupCohomology (Rep.ofMulDistribMulAction Gal(L/E) Lˣ) 2)
    (heH2 : eH2 = layerEquivGroupCohomology _ φ ψ hψ)
    (hconj_quot : ∀ w : G, φ (QuotientGroup.mk (φ_G w)) =
      conjGalOfRingEquiv σ τ_u hτ_alg (φ (QuotientGroup.mk w)))
    (hact : ∀ u : (Rep.ofMulDistribMulAction Gal(L/E) Lˣ).V,
      aM (ψ u).1 = (ψ (Rep.toAdditive.symm (.ofMul (Units.map τ_u.toMonoidHom
        (Rep.toAdditive u).toMul)))).1)
    (c₁ : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(L/E) Lˣ)) :
    explicitMap2 G M G M φ_G aM continuous_of_discreteTopology haM
        (explicitInfl2 G M W₁.toSubgroup (eH2.symm (groupCohomology.H2π _ c₁))) =
      explicitInfl2 G M W₁.toSubgroup
        (eH2.symm (groupCohomology.H2π _ (conjUnitsCocycle₂ σ τ_u hτ_alg c₁))) := by
  have hy₁ : eH2.symm (groupCohomology.H2π _ c₁) =
      (layerCocycle2OfCocycles₂ _ φ ψ hψ c₁ :
        H2 (G ⧸ W₁.toSubgroup) (FixedPoints.addSubgroup W₁.toSubgroup M)) :=
    (congrArg (fun e ↦ e.symm (groupCohomology.H2π _ c₁)) heH2).trans
      (layerEquivGroupCohomology_symm_H2π_eq _ φ ψ hψ c₁)
  have hy₂ : eH2.symm (groupCohomology.H2π _ (conjUnitsCocycle₂ σ τ_u hτ_alg c₁)) =
      (layerCocycle2OfCocycles₂ _ φ ψ hψ (conjUnitsCocycle₂ σ τ_u hτ_alg c₁) :
        H2 (G ⧸ W₁.toSubgroup) (FixedPoints.addSubgroup W₁.toSubgroup M)) :=
    (congrArg (fun e ↦ e.symm (groupCohomology.H2π _ (conjUnitsCocycle₂ σ τ_u hτ_alg c₁)))
      heH2).trans (layerEquivGroupCohomology_symm_H2π_eq _ φ ψ hψ _)
  rw [hy₁, hy₂]
  refine explicitMap2_explicitInfl2_eq_of_cocycle W₁.toSubgroup φ_G aM haM _ _ fun w₁ w₂ ↦ ?_
  change aM (ψ (c₁ (φ (QuotientGroup.mk (φ_G w₁)), φ (QuotientGroup.mk (φ_G w₂))))).1 =
    (ψ (conjUnitsCocycle₂ σ τ_u hτ_alg c₁ (φ (QuotientGroup.mk w₁), φ (QuotientGroup.mk w₂)))).1
  rw [hconj_quot w₁, hconj_quot w₂]
  exact hact _

private def fieldUnitsRep (E L : Type) [Field E] [Field L] [Algebra E L] : Rep ℤ Gal(L/E) :=
  Rep.ofMulDistribMulAction Gal(L/E) Lˣ

private def fieldUnitsVal {L : Type} [Field L] (u : Lˣ) : L := u.1

private theorem brBaseChange_h2_infl_conj {G E L M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field E] [CharZero E] [Field L] [Algebra E L] [FiniteDimensional E L] [Normal E L]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (W₁ : OpenNormalSubgroup G) (φ_G : G →ₜ* G) (aM : M →+ M)
    (haM : ∀ (g : G) (m : M), aM (φ_G g • m) = g • aM m)
    (σ : E ≃+* E) (τ_u : L ≃+* L)
    (hτ_alg : ∀ a : E, τ_u (algebraMap E L a) = algebraMap E L (σ a))
    (σ_top : L →ₐ[E] SeparableClosure E)
    (toBr : H2 G M →+ Br E)
    (φ : (G ⧸ W₁.toSubgroup) ≃* Gal(L/E))
    (ψ : (fieldUnitsRep E L).V ≃+ FixedPoints.addSubgroup W₁.toSubgroup M)
    (hψ : ∀ q m, ψ.symm (q • m) = (fieldUnitsRep E L).ρ (φ q) (ψ.symm m))
    (eH2 : H2 (G ⧸ W₁.toSubgroup) (FixedPoints.addSubgroup W₁.toSubgroup M) ≃+
      groupCohomology (fieldUnitsRep E L) 2)
    (heH2 : eH2 = layerEquivGroupCohomology _ φ ψ hψ)
    (htoBr : ∀ y : groupCohomology (fieldUnitsRep E L) 2,
      toBr (explicitInfl2 G M W₁.toSubgroup (eH2.symm y)) = relBrInfl E L σ_top y)
    (hconj_quot : ∀ w : G, φ (QuotientGroup.mk (φ_G w)) =
      conjGalOfRingEquiv σ τ_u hτ_alg (φ (QuotientGroup.mk w)))
    (hact : ∀ u : (fieldUnitsRep E L).V,
      aM (ψ u).1 = (ψ (Rep.toAdditive.symm (.ofMul (Units.map τ_u.toMonoidHom
        (Rep.toAdditive u).toMul)))).1)
    (y : groupCohomology (fieldUnitsRep E L) 2) :
    brBaseChangeOfEquiv (σ.trans (copyFieldRingEquiv E))
      (toBr (explicitInfl2 G M W₁.toSubgroup (eH2.symm y))) =
    brBaseChangeOfEquiv (copyFieldRingEquiv E)
      (toBr (explicitMap2 G M G M φ_G aM continuous_of_discreteTopology haM
        (explicitInfl2 G M W₁.toSubgroup (eH2.symm y)))) := by
  induction y using groupCohomology.H2_induction_on with
  | h c₁ =>
    have hmap : explicitMap2 G M G M φ_G aM continuous_of_discreteTopology haM
        (explicitInfl2 G M W₁.toSubgroup (eH2.symm (groupCohomology.H2π _ c₁))) =
        explicitInfl2 G M W₁.toSubgroup
          (eH2.symm (groupCohomology.H2π _ (conjUnitsCocycle₂ σ τ_u hτ_alg c₁))) :=
      explicitMap2_layer_infl_conj W₁ φ_G aM haM σ τ_u hτ_alg φ ψ hψ eH2 heH2 hconj_quot hact c₁
    rw [hmap, htoBr, htoBr]
    exact brBaseChange_relBrInfl_copyField_conj σ τ_u hτ_alg σ_top c₁

private theorem q0QuotEquivGal_conj_eq (p N : ℕ)
    (V' : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (u : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
    (φ_V : V'.toSubgroup →ₜ* V'.toSubgroup)
    (hφ_V : ∀ w : V'.toSubgroup, (φ_V w).1 = u⁻¹ * w.1 * u)
    (σ : q0FixedField p N V' ≃+* q0FixedField p N V')
    (W₁ : OpenNormalSubgroup V'.toSubgroup)
    (τ_u : q0TopField p N V' W₁ ≃+* q0TopField p N V' W₁)
    (hτ_val : ∀ (g : TauCeti.AbsoluteGaloisGroup ℚ) (x : q0TopField p N V' W₁),
      QuotientGroup.mk g = u → ((τ_u x : _) : SeparableClosure ℚ) = g x.1)
    (hτ_alg : ∀ a : q0FixedField p N V', τ_u (algebraMap _ _ a) = algebraMap _ _ (σ a))
    (w : V'.toSubgroup) :
    q0QuotEquivGal p N V' W₁ (QuotientGroup.mk (φ_V w)) =
      conjGalOfRingEquiv σ τ_u hτ_alg (q0QuotEquivGal p N V' W₁ (QuotientGroup.mk w)) := by
  obtain ⟨gu, hgu⟩ := QuotientGroup.mk_surjective u
  obtain ⟨gw, hgw⟩ := QuotientGroup.mk_surjective w.1
  let gwL : (q0NormalLayer p N V' W₁).ground :=
    ⟨gw, by
      rw [q0NormalLayer_ground]
      change QuotientGroup.mk gw ∈ V'.toSubgroup
      rw [hgw]
      exact w.2⟩
  let gcL : (q0NormalLayer p N V' W₁).ground :=
    ⟨gu⁻¹ * gw * gu, by
      rw [q0NormalLayer_ground]
      change QuotientGroup.mk (gu⁻¹ * gw * gu) ∈ V'.toSubgroup
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hgu, hgw, ← hφ_V w]
      exact (φ_V w).2⟩
  have hmk1 : QuotientGroup.mk w = q0LayerGalEquivQuot p N V' W₁ (QuotientGroup.mk gwL) := by
    rw [q0LayerGalEquivQuot_mk]
    exact congrArg QuotientGroup.mk (Subtype.ext hgw.symm)
  have hmk2 : QuotientGroup.mk (φ_V w) =
      q0LayerGalEquivQuot p N V' W₁ (QuotientGroup.mk gcL) := by
    rw [q0LayerGalEquivQuot_mk]
    refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    rw [hφ_V w, ← hgu, ← hgw, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul]
  refine AlgEquiv.ext fun x ↦ τ_u.injective (Subtype.ext ?_)
  have hL1 := (hτ_val gu _ hgu).trans <|
    congrArg gu ((congrArg (fun q ↦ ((q0QuotEquivGal p N V' W₁ q x : _) : SeparableClosure ℚ))
      hmk2).trans (coe_q0QuotEquivGal_mk_apply p N V' W₁ gcL x))
  have hR1 := (congrArg Subtype.val (conjGalOfRingEquiv_apply σ τ_u hτ_alg
      (q0QuotEquivGal p N V' W₁ (QuotientGroup.mk w)) x)).trans <|
    (congrArg (fun q ↦ ((q0QuotEquivGal p N V' W₁ q (τ_u x) : _) : SeparableClosure ℚ))
      hmk1).trans <| (coe_q0QuotEquivGal_mk_apply p N V' W₁ gwL (τ_u x)).trans <|
        congrArg gw (hτ_val gu x hgu)
  refine hL1.trans (Eq.trans ?_ hR1.symm)
  change gu (gu⁻¹ (gw (gu x.1))) = gw (gu x.1)
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

private def q0UnitsLayerCoeffEquivField (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    (fieldUnitsRep (q0FixedField p N W) (q0TopField p N W U)).V ≃+
      FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) :=
  q0UnitsLayerCoeffEquiv p N W U

private theorem q0UnitsLayerCoeffEquivField_symm_smul (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (q : W.toSubgroup ⧸ U.toSubgroup)
    (m : FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))) :
    (q0UnitsLayerCoeffEquivField p N W U).symm (q • m) =
      (fieldUnitsRep (q0FixedField p N W) (q0TopField p N W U)).ρ (q0QuotEquivGal p N W U q)
        ((q0UnitsLayerCoeffEquivField p N W U).symm m) :=
  q0UnitsLayerCoeffEquiv_symm_smul p N W U q m

private def q0UnitsLayerEquivH2Field (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))) ≃+
      groupCohomology (fieldUnitsRep (q0FixedField p N W) (q0TopField p N W U)) 2 :=
  q0UnitsLayerEquivH2 p N W U

private theorem q0UnitsLayerEquivH2Field_eq (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    q0UnitsLayerEquivH2Field p N W U =
      layerEquivGroupCohomology _ (q0QuotEquivGal p N W U)
        (q0UnitsLayerCoeffEquivField p N W U) (q0UnitsLayerCoeffEquivField_symm_smul p N W U) :=
  q0UnitsLayerEquivH2_eq p N W U

private theorem h2WFixedUnitsToBr_infl_eq_relBrInflField (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (y : groupCohomology (fieldUnitsRep (q0FixedField p N W) (q0TopField p N W U)) 2) :
    h2WFixedUnitsToBr p N W (explicitInfl2 W.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) U.toSubgroup
      ((q0UnitsLayerEquivH2Field p N W U).symm y)) =
      relBrInfl (q0FixedField p N W) (q0TopField p N W U) (q0TopAlgHom p N W U) y :=
  h2WFixedUnitsToBr_infl_eq_relBrInfl p N W U y

private theorem coe_q0UnitsLayerCoeffEquivField_apply (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (x : (fieldUnitsRep (q0FixedField p N W) (q0TopField p N W U)).V) :
    (((q0UnitsLayerCoeffEquivField p N W U x).1).1.toMul : SeparableClosure ℚ) =
      (fieldUnitsVal (Rep.toAdditive x).toMul).1 :=
  coe_q0UnitsLayerCoeffEquiv_apply p N W U x

private theorem q0UnitsLayerCoeffEquivField_conj (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (u : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
    (gu : TauCeti.AbsoluteGaloisGroup ℚ) (hgu : QuotientGroup.mk gu = u)
    (τ_u : q0TopField p N W U ≃+* q0TopField p N W U)
    (hτ_val : ∀ x : q0TopField p N W U, ((τ_u x : _) : SeparableClosure ℚ) = gu x.1)
    (x : (fieldUnitsRep (q0FixedField p N W) (q0TopField p N W U)).V) :
    DistribSMul.toAddMonoidHom _ u (q0UnitsLayerCoeffEquivField p N W U x).1 =
      (q0UnitsLayerCoeffEquivField p N W U
        (Rep.toAdditive.symm (.ofMul (Units.map τ_u.toMonoidHom (Rep.toAdditive x).toMul)))).1 := by
  refine Subtype.ext (Additive.toMul.injective (Units.ext ?_))
  let u₀ := (Rep.toAdditive x).toMul
  let x' : (fieldUnitsRep (q0FixedField p N W) (q0TopField p N W U)).V :=
    Rep.toAdditive.symm (.ofMul (Units.map τ_u.toMonoidHom u₀))
  have hsmul : ((u • (q0UnitsLayerCoeffEquivField p N W U x).1).1.toMul : SeparableClosure ℚ) =
      gu (((q0UnitsLayerCoeffEquivField p N W U x).1).1.toMul : SeparableClosure ℚ) := hgu ▸ rfl
  have h1 := coe_q0UnitsLayerCoeffEquivField_apply p N W U x
  have h2 := coe_q0UnitsLayerCoeffEquivField_apply p N W U x'
  have hx' : (Rep.toAdditive x').toMul = Units.map τ_u.toMonoidHom u₀ :=
    congrArg Additive.toMul
      (Rep.toAdditive.apply_symm_apply (.ofMul (Units.map τ_u.toMonoidHom u₀)))
  have h2' : (((q0UnitsLayerCoeffEquivField p N W U x').1).1.toMul : SeparableClosure ℚ) =
      ((τ_u (fieldUnitsVal u₀) : _) : SeparableClosure ℚ) :=
    h2.trans <| congrArg (fun v ↦ (fieldUnitsVal v).1) hx'
  exact hsmul.trans ((congrArg gu h1).trans ((hτ_val (fieldUnitsVal u₀)).symm.trans h2'.symm))

private theorem brBaseChange_h2WFixedUnitsToBr_conj (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup)
    (σ : q0FixedField p N (openSubgroupMap U V.toOpenSubgroup) ≃+*
      q0FixedField p N (openSubgroupMap U V.toOpenSubgroup))
    (hσ : ∀ (g : TauCeti.AbsoluteGaloisGroup ℚ)
      (x : q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)),
      QuotientGroup.mk g = u.1 → ((σ x : _) : SeparableClosure ℚ) = g x.1)
    (z : H2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))) :
    brBaseChangeOfEquiv (σ.trans (copyFieldRingEquiv
        (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup))))
      (h2WFixedUnitsToBr p N (openSubgroupMap U V.toOpenSubgroup) z) =
    brBaseChangeOfEquiv (copyFieldRingEquiv
        (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)))
      (h2WFixedUnitsToBr p N (openSubgroupMap U V.toOpenSubgroup)
        (explicitMap2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))
          (openSubgroupMap U V.toOpenSubgroup).toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))
          (q0ConjOpenSubgroupMap p N U V u) (DistribSMul.toAddMonoidHom _ u.1)
          continuous_of_discreteTopology (q0ConjOpenSubgroupMap_smul U V u) z)) := by
  have hex0 := exists_explicitInfl2_q0Units p N (openSubgroupMap U V.toOpenSubgroup) z
  let W₀ := hex0.choose
  let z₀ : H2 ((openSubgroupMap U V.toOpenSubgroup).toSubgroup ⧸ W₀.toSubgroup)
      (FixedPoints.addSubgroup W₀.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))) := hex0.choose_spec.choose
  have hz₀ : explicitInfl2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) W₀.toSubgroup z₀ = z :=
    hex0.choose_spec.choose_spec
  have hex1 := q0Lift_openSubgroup_normal_in_top p N U V W₀
  let W₁ := hex1.choose
  have hW₁ : W₁.toSubgroup ≤ W₀.toSubgroup := hex1.choose_spec.1
  have hnorm : ∀ (u' : U.toSubgroup) (w w' : (openSubgroupMap U V.toOpenSubgroup).toSubgroup),
      w ∈ W₁.toSubgroup → w'.1 = u'.1 * w.1 * u'.1⁻¹ → w' ∈ W₁.toSubgroup := hex1.choose_spec.2
  let z₁ := explicitFiniteQuotientTransition2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup
    (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) W₀ W₁ hW₁ z₀
  let y₁ := q0UnitsLayerEquivH2Field p N (openSubgroupMap U V.toOpenSubgroup) W₁ z₁
  have hz_eq : z = explicitInfl2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) W₁.toSubgroup
      ((q0UnitsLayerEquivH2Field p N (openSubgroupMap U V.toOpenSubgroup) W₁).symm y₁) :=
    hz₀.symm.trans <| (explicitInfl2_explicitFiniteQuotientTransition2 hW₁ z₀).symm.trans <|
      congrArg (explicitInfl2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) W₁.toSubgroup)
        ((q0UnitsLayerEquivH2Field p N (openSubgroupMap U V.toOpenSubgroup)
          W₁).symm_apply_apply z₁).symm
  let gu := (QuotientGroup.mk_surjective u.1).choose
  have hgu : QuotientGroup.mk gu = u.1 := (QuotientGroup.mk_surjective u.1).choose_spec
  let τ_u := q0TopFieldActOfNormal p N U V W₁ hnorm u
  have hτ_val : ∀ (g : TauCeti.AbsoluteGaloisGroup ℚ)
      (x : q0TopField p N (openSubgroupMap U V.toOpenSubgroup) W₁),
      QuotientGroup.mk g = u.1 → ((τ_u x : _) : SeparableClosure ℚ) = g x.1 := fun g x hg ↦
    q0TopFieldActOfNormal_apply_val p N U V W₁ hnorm u hg x
  have hτ_alg : ∀ a : q0FixedField p N (openSubgroupMap U V.toOpenSubgroup),
      τ_u (algebraMap _ _ a) = algebraMap _ _ (σ a) := fun a ↦
    Subtype.ext ((hτ_val gu _ hgu).trans (hσ gu a hgu).symm)
  have hstep := brBaseChange_h2_infl_conj W₁ (q0ConjOpenSubgroupMap p N U V u)
    (DistribSMul.toAddMonoidHom _ u.1) (q0ConjOpenSubgroupMap_smul U V u) σ τ_u hτ_alg
    (q0TopAlgHom p N (openSubgroupMap U V.toOpenSubgroup) W₁)
    (h2WFixedUnitsToBr p N (openSubgroupMap U V.toOpenSubgroup))
    (q0QuotEquivGal p N (openSubgroupMap U V.toOpenSubgroup) W₁)
    (q0UnitsLayerCoeffEquivField p N (openSubgroupMap U V.toOpenSubgroup) W₁)
    (q0UnitsLayerCoeffEquivField_symm_smul p N (openSubgroupMap U V.toOpenSubgroup) W₁)
    (q0UnitsLayerEquivH2Field p N (openSubgroupMap U V.toOpenSubgroup) W₁)
    (q0UnitsLayerEquivH2Field_eq p N (openSubgroupMap U V.toOpenSubgroup) W₁)
    (h2WFixedUnitsToBr_infl_eq_relBrInflField p N (openSubgroupMap U V.toOpenSubgroup) W₁)
    (q0QuotEquivGal_conj_eq p N (openSubgroupMap U V.toOpenSubgroup) u.1
      (q0ConjOpenSubgroupMap p N U V u) (fun _ ↦ rfl) σ W₁ τ_u hτ_val hτ_alg)
    (q0UnitsLayerCoeffEquivField_conj p N (openSubgroupMap U V.toOpenSubgroup) W₁ u.1 gu hgu
      τ_u (fun x ↦ hτ_val gu x hgu)) y₁
  exact (congrArg (fun t ↦ brBaseChangeOfEquiv (σ.trans (copyFieldRingEquiv
        (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup))))
      (h2WFixedUnitsToBr p N (openSubgroupMap U V.toOpenSubgroup) t)) hz_eq).trans <|
    hstep.trans (congrArg (fun t ↦ brBaseChangeOfEquiv (copyFieldRingEquiv
        (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)))
      (h2WFixedUnitsToBr p N (openSubgroupMap U V.toOpenSubgroup)
        (explicitMap2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))
          (openSubgroupMap U V.toOpenSubgroup).toSubgroup
          (FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ))
          (q0ConjOpenSubgroupMap p N U V u) (DistribSMul.toAddMonoidHom _ u.1)
          continuous_of_discreteTopology (q0ConjOpenSubgroupMap_smul U V u) t))) hz_eq.symm)

private def mapHeightOneSpectrum {K L : Type} [Field K] [Field L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 L) :=
  let eO : 𝓞 K ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv e
  { asIdeal := Ideal.map eO.toRingHom v.asIdeal
    isPrime := ⟨fun htop ↦ v.isPrime.ne_top <| (Ideal.eq_top_iff_one _).mpr <| by
        rcases (Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective).mp
          ((Ideal.eq_top_iff_one _).mp htop) with ⟨a, ha, ha1⟩
        have h1 : (1 : 𝓞 K) = a := by
          rw [← _root_.map_one eO.symm, ← ha1]
          exact eO.symm_apply_apply a
        exact h1 ▸ ha,
      fun {x y} hxy ↦ by
        rcases (Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective).mp hxy with
          ⟨a, ha, haxy⟩
        have hprod : eO.symm x * eO.symm y ∈ v.asIdeal := by
          have hxy' : eO.symm x * eO.symm y = a := by
            rw [← _root_.map_mul, ← haxy]
            exact eO.symm_apply_apply a
          exact hxy' ▸ ha
        exact (v.isPrime.mem_or_mem hprod).imp
          (fun hx ↦ (Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective).mpr
            ⟨eO.symm x, hx, eO.apply_symm_apply x⟩)
          (fun hy ↦ (Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective).mpr
            ⟨eO.symm y, hy, eO.apply_symm_apply y⟩)⟩
    ne_bot := fun hbot ↦ by
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
      have hmem : eO a ∈ Ideal.map eO.toRingHom v.asIdeal := Ideal.mem_map_of_mem _ ha
      rw [hbot, Ideal.mem_bot] at hmem
      exact ha0 (eO.injective (hmem.trans (_root_.map_zero eO).symm)) }

private theorem mem_mapHeightOneSpectrum_iff {K L : Type} [Field K] [Field L]
    (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    a ∈ v.asIdeal ↔ NumberField.RingOfIntegers.mapRingEquiv e a ∈
      (mapHeightOneSpectrum e v).asIdeal := by
  let eO : 𝓞 K ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv e
  change a ∈ v.asIdeal ↔ eO a ∈ Ideal.map eO.toRingHom v.asIdeal
  rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
  exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ eO.injective hba ▸ hb⟩

/-- **Galois conjugation equivariance of finite local Brauer invariants on `H²(V', Q0SUnits)`**:
if `σ` is the automorphism of `E = q0FixedField p N V'` induced by `u : U.toSubgroup` and `σ` maps
the finite place `v` of `E` to `w`, then
`finiteInvAt E w (h2Q0SUnitsToBr p N V' (conj_u x)) = finiteInvAt E v (h2Q0SUnitsToBr p N V' x)`. -/
theorem finiteInvAt_h2Q0SUnitsToBr_conj (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup)
    (σ : q0FixedField p N (openSubgroupMap U V.toOpenSubgroup) ≃+*
      q0FixedField p N (openSubgroupMap U V.toOpenSubgroup))
    (hσ : ∀ (g : TauCeti.AbsoluteGaloisGroup ℚ)
      (x : q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)),
      QuotientGroup.mk g = u.1 → ((σ x : _) : SeparableClosure ℚ) = g x.1)
    (v w : HeightOneSpectrum (𝓞 (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup))))
    (hvw : ∀ a : 𝓞 (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)),
      a ∈ v.asIdeal ↔ NumberField.RingOfIntegers.mapRingEquiv σ a ∈ w.asIdeal)
    (x : H2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup (q0SUnitsAddSubgroup p N)) :
    finiteInvAt (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) w
        (h2Q0SUnitsToBr p N (openSubgroupMap U V.toOpenSubgroup)
          (explicitMap2 (openSubgroupMap U V.toOpenSubgroup).toSubgroup _
            (openSubgroupMap U V.toOpenSubgroup).toSubgroup _
            (q0ConjOpenSubgroupMap p N U V u) (DistribSMul.toAddMonoidHom _ u.1)
            continuous_of_discreteTopology (fun g m ↦ by
              change u.1 • ((u.1⁻¹ * g.1 * u.1) • m) = g.1 • (u.1 • m)
              rw [smul_smul, smul_smul]
              congr 1
              group) x)) =
      finiteInvAt (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) v
        (h2Q0SUnitsToBr p N (openSubgroupMap U V.toOpenSubgroup) x) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  let E := q0FixedField p N V'
  let M := FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)
  let wC := mapHeightOneSpectrum (copyFieldRingEquiv E) w
  have hcomm := explicitCoeff2_explicitMap2_comm (q0SUnitsInclMap p N V')
    (q0ConjOpenSubgroupMap p N U V u) (DistribSMul.toAddMonoidHom _ u.1)
    (DistribSMul.toAddMonoidHom M u.1) (q0ConjOpenSubgroupMap_smul U V u)
    (q0ConjOpenSubgroupMap_smul U V u)
    (fun m ↦ (q0SUnitsInclMap_apply p N V' (u.1 • m)).trans
      (congrArg (u.1 • ·) (q0SUnitsInclMap_apply p N V' m)).symm) x
  let z := explicitCoeff2 V'.toSubgroup (q0SUnitsAddSubgroup p N) (q0SUnitsInclMap p N V')
    continuous_of_discreteTopology x
  have h1 := finiteInvAt_brBaseChange_of_ringEquiv (σ.trans (copyFieldRingEquiv E)) v wC
    (fun a ↦ (hvw a).trans <| by
      have heq : NumberField.RingOfIntegers.mapRingEquiv (σ.trans (copyFieldRingEquiv E)) a =
          NumberField.RingOfIntegers.mapRingEquiv (copyFieldRingEquiv E)
            (NumberField.RingOfIntegers.mapRingEquiv σ a) := NumberField.RingOfIntegers.ext rfl
      rw [heq]
      exact mem_mapHeightOneSpectrum_iff (copyFieldRingEquiv E) w _)
    (h2WFixedUnitsToBr p N V' z)
  have h2 := finiteInvAt_brBaseChange_of_ringEquiv (copyFieldRingEquiv E) w wC
    (mem_mapHeightOneSpectrum_iff (copyFieldRingEquiv E) w)
    (h2WFixedUnitsToBr p N V'
      (explicitMap2 V'.toSubgroup M V'.toSubgroup M (q0ConjOpenSubgroupMap p N U V u)
        (DistribSMul.toAddMonoidHom M u.1) continuous_of_discreteTopology
        (q0ConjOpenSubgroupMap_smul U V u) z))
  have hbr := brBaseChange_h2WFixedUnitsToBr_conj p N U V u σ hσ z
  have hL_eq : finiteInvAt E w (h2Q0SUnitsToBr p N V'
        (explicitMap2 V'.toSubgroup (q0SUnitsAddSubgroup p N) V'.toSubgroup
          (q0SUnitsAddSubgroup p N) (q0ConjOpenSubgroupMap p N U V u)
          (DistribSMul.toAddMonoidHom _ u.1) continuous_of_discreteTopology
          (q0ConjOpenSubgroupMap_smul U V u) x)) =
      finiteInvAt E w (h2WFixedUnitsToBr p N V'
        (explicitMap2 V'.toSubgroup M V'.toSubgroup M (q0ConjOpenSubgroupMap p N U V u)
          (DistribSMul.toAddMonoidHom M u.1) continuous_of_discreteTopology
          (q0ConjOpenSubgroupMap_smul U V u) z)) :=
    (congrArg (finiteInvAt E w) (h2Q0SUnitsToBr_apply p N V' _)).trans
      (congrArg (fun t ↦ finiteInvAt E w (h2WFixedUnitsToBr p N V' t)) hcomm)
  exact hL_eq.trans (h2.symm.trans ((congrArg (finiteInvAt (CopyField E) wC) hbr.symm).trans
    (h1.trans (congrArg (finiteInvAt E v) (h2Q0SUnitsToBr_apply p N V' x)).symm)))

end EquivariantSBrauer

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end


