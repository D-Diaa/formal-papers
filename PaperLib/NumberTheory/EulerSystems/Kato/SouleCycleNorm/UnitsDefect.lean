/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.CoprimeEulerFormula

import TauCeti.NumberTheory.ClassFieldTheory.Global.Coefficients
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Basic
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Finite
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation

/-!
# Equivariant `H⁰` `S`-Unit Lattice Defect on Open Subgroups of `Q₀`

This file identifies the conjugation quotient representation on
`H⁰(V, Q0SUnits)` with the Galois `S`-unit module `U_{S_E}(E)` for every open normal subgroup
`V ◁ U ≤ Q₀`, establishing finiteness of its `p`-quotient and `p`-torsion and transporting the
equivariant `S`-unit lattice-defect identity in `G₀(𝔽_p[Gal(E/F)])` to `H⁰(V, Q0SUnits)`.

## Main results

* `primesAbove_q0RamifiedFinset_eq`: primes of `F_{V'}` above `S_{F_U}` coincide with `S_{F_{V'}}`.
* `finite_quotSMulTop_h0_q0SUnits_V`, `finite_torsionBy_h0_q0SUnits_V`: finiteness of
  `H⁰(V, Q0SUnits) / p` and `H⁰(V, Q0SUnits)[p]`.
* `latticeDefect_h0_q0SUnits_eq`:
  `latticeDefect (ZMod p) Gal(E/F) p (CohomAddGroup H⁰(V, Q0SUnits)) + 1 =
   permK0 (ZMod p) Gal(E/F) (InfinitePlace E) + permK0 (ZMod p) Gal(E/F) ↥S_E`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §7.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField IsDedekindDomain Module MonoidalCategory
open IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.ClassFieldTheory
open TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped MonoidAlgebra NumberField Pointwise TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

section UnitsDefect

/-- The finite places of `q0FixedField p N (openSubgroupMap U V)` lying above
`q0RamifiedFinset p N hN U` coincide with `q0RamifiedFinset p N hN (openSubgroupMap U V)`. -/
theorem primesAbove_q0RamifiedFinset_eq (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    let _ : Algebra (q0FixedField p N U) (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)) :=
      instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    primesAbove (𝓞 (q0FixedField p N U))
        (𝓞 (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup)))
        (q0RamifiedFinset p N hN U : Set (HeightOneSpectrum (𝓞 (q0FixedField p N U)))) =
      (q0RamifiedFinset p N hN (openSubgroupMap U V.toOpenSubgroup) :
        Set (HeightOneSpectrum (𝓞 (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup))))) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  let F := q0FixedField p N U
  let E := q0FixedField p N V'
  let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 F) (𝓞 E) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ NumberField.RingOfIntegers.ext <| Subtype.ext <| by
      change ((algebraMap (𝓞 ℚ) (𝓞 E) x : E) : SeparableClosure ℚ) =
        ((algebraMap F E (algebraMap (𝓞 ℚ) (𝓞 F) x : F) : E) : SeparableClosure ℚ)
      rw [instAlgebraQ0FixedFieldOfLe_algebraMap_val]
      rfl
  ext w
  rw [HeightOneSpectrum.mem_primesAbove_iff, Finset.mem_coe, Finset.mem_coe,
    mem_q0RamifiedFinset_iff, mem_q0RamifiedFinset_iff, HeightOneSpectrum.mem_primesAbove_iff,
    HeightOneSpectrum.mem_primesAbove_iff, HeightOneSpectrum.under_under]

private theorem latticeDefect_eq_of_bijective {p : ℕ} [Fact p.Prime] {H A B : Type} [Monoid H]
    [AddCommGroup A] [DistribMulAction H A] [AddCommGroup B] [DistribMulAction H B]
    (f : A →+[H] B) (hf : Bijective f)
    [Finite (QuotSMulTop (p : ℤ) A)] [Finite (Submodule.torsionBy ℤ A (p : ℤ))]
    [Finite (QuotSMulTop (p : ℤ) B)] [Finite (Submodule.torsionBy ℤ B (p : ℤ))] :
    latticeDefect (ZMod p) H p B = latticeDefect (ZMod p) H p A := by
  let g : B →+[H] PUnit :=
    { toFun := fun _ ↦ PUnit.unit
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hex : Exact f g := fun b ↦ ⟨fun _ ↦ hf.2 b, fun _ ↦ rfl⟩
  have hsurj : Surjective g := fun _ ↦ ⟨0, rfl⟩
  rw [latticeDefect_add_of_exact (ZMod p) H p f g hf.1 hex hsurj,
    latticeDefect_eq_zero_of_finite (ZMod p) H p PUnit, add_zero]

private def h0Q0SUnitsEquivV (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    Additive ((q0RamifiedFinset p N hN (openSubgroupMap U V.toOpenSubgroup) :
      Set (HeightOneSpectrum (𝓞 (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup))))).unit
        (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup))) ≃+
      CohomAddGroup (continuousCohomology 0
        (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : CompactSpace V.toSubgroup :=
    isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
  have _ : CompactSpace V'.toSubgroup := compactSpace_openSubgroup V'
  let eV := openSubgroupMapEquiv U V.toOpenSubgroup
  let eH0 : H0 V'.toSubgroup (q0SUnitsAddSubgroup p N) ≃+
      H0 V.toSubgroup (q0SUnitsAddSubgroup p N) :=
    { toFun := fun x ↦ ⟨x.1, (FixedPoints.mem_addSubgroup _ _ _).mpr fun v ↦ by
        have h := (FixedPoints.mem_addSubgroup _ _ _).mp x.2 (eV v)
        change v.1.1 • x.1 = x.1
        rw [← openSubgroupMapEquiv_apply_val U V.toOpenSubgroup v]
        exact h⟩
      invFun := fun x ↦ ⟨x.1, (FixedPoints.mem_addSubgroup _ _ _).mpr fun w ↦ by
        have h := (FixedPoints.mem_addSubgroup _ _ _).mp x.2 (eV.symm w)
        have heq : (eV (eV.symm w) : _).1 = w.1 := congrArg Subtype.val (eV.apply_symm_apply w)
        have hval : ((eV.symm w : U.toSubgroup) : _).1 = w.1 :=
          (openSubgroupMapEquiv_apply_val U V.toOpenSubgroup (eV.symm w)).symm.trans heq
        change w.1 • x.1 = x.1
        rw [← hval]
        exact h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (q0SUnitsH0Equiv p N hN V').symm.trans
    (eH0.trans ((explicitH0IsoContinuousCohomology V.toSubgroup
      (q0SUnitsAddSubgroup p N)).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv.trans
        (cohomAddGroupEquiv _).symm))

/-- Finiteness of `H⁰(V, Q0SUnits) / p H⁰(V, Q0SUnits)` for every open normal subgroup `V ◁ U` of
an open subgroup `U ≤ Q₀`. -/
theorem finite_quotSMulTop_h0_q0SUnits_V (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    Finite (QuotSMulTop (p : ℤ)
      (CohomAddGroup (continuousCohomology 0
        (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))))) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  let E := q0FixedField p N V'
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : CompactSpace V.toSubgroup :=
    isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
  have _ : Module.Finite ℤ (Additive ((q0RamifiedFinset p N hN V' :
      Set (HeightOneSpectrum (𝓞 E))).unit E)) :=
    Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr inferInstance)
  have _ : Finite (QuotSMulTop (p : ℤ) (Additive ((q0RamifiedFinset p N hN V' :
      Set (HeightOneSpectrum (𝓞 E))).unit E))) := finite_quotSMulTop_of_moduleFinite p
  exact finite_quotSMulTop_of_addEquiv (h0Q0SUnitsEquivV p N hN U V) p

/-- Finiteness of the `p`-torsion subgroup `H⁰(V, Q0SUnits)[p]` for every open normal subgroup
`V ◁ U` of an open subgroup `U ≤ Q₀`. -/
theorem finite_torsionBy_h0_q0SUnits_V (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    Finite (Submodule.torsionBy ℤ
      (CohomAddGroup (continuousCohomology 0
        (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) (p : ℤ)) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  let E := q0FixedField p N V'
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : CompactSpace V.toSubgroup :=
    isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
  have _ : Module.Finite ℤ (Additive ((q0RamifiedFinset p N hN V' :
      Set (HeightOneSpectrum (𝓞 E))).unit E)) :=
    Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr inferInstance)
  have _ : Finite (Submodule.torsionBy ℤ (Additive ((q0RamifiedFinset p N hN V' :
      Set (HeightOneSpectrum (𝓞 E))).unit E)) (p : ℤ)) := finite_torsionBy_of_moduleFinite p
  exact finite_torsionBy_of_addEquiv (h0Q0SUnitsEquivV p N hN U V) p

private theorem q0SUnits_smul_val (p N : ℕ)
    (q : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
    (m : q0SUnitsAddSubgroup p N) : (q • m).1 = q • m.1 :=
  rfl

private theorem q0UnitsFixed_smul_mk_val (p N : ℕ) (g : TauCeti.AbsoluteGaloisGroup ℚ)
    (u : FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ)) :
    (((QuotientGroup.mk g :
        TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) • u).1.toMul :
      SeparableClosure ℚ) = g (u.1.toMul : SeparableClosure ℚ) :=
  rfl

private def h0SUnitsToH0 (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    let V' := openSubgroupMap U V.toOpenSubgroup
    let F := q0FixedField p N U
    let E := q0FixedField p N V'
    let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    let S_E := primesAbove (𝓞 F) (𝓞 E)
      (q0RamifiedFinset p N hN U : Set (HeightOneSpectrum (𝓞 F)))
    Additive (S_E.unit E) →+ H0 V.toSubgroup (q0SUnitsAddSubgroup p N) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  let F := q0FixedField p N U
  let E := q0FixedField p N V'
  let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
  let S_E := primesAbove (𝓞 F) (𝓞 E)
    (q0RamifiedFinset p N hN U : Set (HeightOneSpectrum (𝓞 F)))
  have hS_rat : S_E = primesAbove (𝓞 ℚ) (𝓞 E) (ratModularRamifiedSet p N) := by
    rw [show S_E = (q0RamifiedFinset p N hN V' : Set (HeightOneSpectrum (𝓞 E))) from
      primesAbove_q0RamifiedFinset_eq p N hN U V]
    ext w
    rw [Finset.mem_coe, mem_q0RamifiedFinset_iff]
  have hker : sepSRamifiedKer p N ≤ E.fixingSubgroup := fun k hk ↦ by
    rw [fixingSubgroup_q0FixedField]
    change QuotientGroup.mk k ∈ V'.toSubgroup
    rw [(QuotientGroup.eq_one_iff k).mpr hk]
    exact V'.toSubgroup.one_mem
  exact
    { toFun := fun a ↦
        let uSep : UnitsCoeff ℚ :=
          .ofMul (Units.map (algebraMap E (SeparableClosure ℚ)).toMonoidHom a.toMul.1)
        let uKer : FixedPoints.addSubgroup (sepSRamifiedKer p N) (UnitsCoeff ℚ) :=
          ⟨uSep, (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦
            Additive.toMul.injective (Units.ext (hker k.2 a.toMul.1.1))⟩
        have huMem : uKer ∈ q0SUnitsAddSubgroup p N := by
          have hpr : (q0PrincipalShortExact p N).incl uKer =
              ⟨ideleCoeffOfIntermediateField ℚ E
                (.ofMul (IdeleGroup.unitEmbedding (𝓞 E) E a.toMul.1)),
                (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦
                  smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hker k.2) _⟩ :=
            Subtype.ext (principalIdele_ofMul_map_algebraMap a.toMul.1)
          have hs_mem : (q0PrincipalShortExact p N).incl uKer ∈ q0SIdelesAddSubgroup p N := by
            rw [hpr, ideleCoeffOfIntermediateField_mem_q0SIdeles_iff p N E hker,
              GlobalNumberFields.unitEmbedding_mem_sIdeles_iff]
            exact hS_rat ▸ a.toMul.2
          let s : q0SIdelesAddSubgroup p N := ⟨(q0PrincipalShortExact p N).incl uKer, hs_mem⟩
          have hs_proj : (q0SIdeleShortExact p N).proj s = 0 := Subtype.ext <| by
            rw [coe_q0SIdeleShortExact_proj]
            exact ((q0PrincipalShortExact p N).exact _).mpr ⟨uKer, rfl⟩
          obtain ⟨v, hv⟩ := ((q0SIdeleShortExact p N).exact s).mp hs_proj
          have hvu : v.1 = uKer := (q0PrincipalShortExact p N).incl_injective <| by
            rw [← coe_q0SIdeleShortExact_incl p N v, hv]
          exact hvu ▸ v.2
        ⟨⟨uKer, huMem⟩, (FixedPoints.mem_addSubgroup _ _ _).mpr fun v ↦ by
          obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective v.1.1
          have hgE : g ∈ E.fixingSubgroup := by
            rw [fixingSubgroup_q0FixedField]
            change QuotientGroup.mk g ∈ V'.toSubgroup
            rw [hg]
            have hv' := (openSubgroupMapEquiv U V.toOpenSubgroup v).2
            rwa [openSubgroupMapEquiv_apply_val] at hv'
          refine Subtype.ext (Subtype.ext (Additive.toMul.injective (Units.ext ?_)))
          have hsm : ((v.1.1 • uKer).1.toMul : SeparableClosure ℚ) =
              g (uSep.toMul : SeparableClosure ℚ) := by
            rw [← hg]
            exact q0UnitsFixed_smul_mk_val p N g uKer
          exact hsm.trans (hgE a.toMul.1.1)⟩
      map_zero' := Subtype.ext (Subtype.ext (Subtype.ext
        (Additive.toMul.injective (Units.ext (_root_.map_one _)))))
      map_add' := fun a b ↦ Subtype.ext (Subtype.ext (Subtype.ext
        (Additive.toMul.injective (Units.ext (_root_.map_mul _ _ _))))) }

private theorem h0SUnitsToH0_val (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (a : let V' := openSubgroupMap U V.toOpenSubgroup
      let _ : Algebra (q0FixedField p N U) (q0FixedField p N V') :=
        instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
      Additive ((primesAbove (𝓞 (q0FixedField p N U)) (𝓞 (q0FixedField p N V'))
        (q0RamifiedFinset p N hN U :
          Set (HeightOneSpectrum (𝓞 (q0FixedField p N U))))).unit (q0FixedField p N V'))) :
    ((h0SUnitsToH0 p N hN U V a).1.1.1.toMul : SeparableClosure ℚ) = a.toMul.1.1 := by
  rfl

private theorem mem_sUnits_of_q0SUnits_fixed (p N : ℕ)
    (E : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField E]
    (hker : sepSRamifiedKer p N ≤ E.fixingSubgroup)
    (m : q0SUnitsAddSubgroup p N) (uE : Eˣ)
    (huE_eq : m.1.1 = .ofMul (Units.map (algebraMap E (SeparableClosure ℚ)).toMonoidHom uE)) :
    uE ∈ (primesAbove (𝓞 ℚ) (𝓞 E) (ratModularRamifiedSet p N)).unit E := by
  rw [← GlobalNumberFields.unitEmbedding_mem_sIdeles_iff,
    ← ideleCoeffOfIntermediateField_mem_q0SIdeles_iff p N E hker]
  have hpr : (⟨ideleCoeffOfIntermediateField ℚ E (.ofMul (IdeleGroup.unitEmbedding (𝓞 E) E uE)),
      (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦
        smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hker k.2) _⟩ :
      FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ)) =
      ((q0SIdeleShortExact p N).incl m).1 := by
    rw [coe_q0SIdeleShortExact_incl]
    refine Subtype.ext ?_
    have hincl : ((q0PrincipalShortExact p N).incl m.1).1 = principalIdele ℚ m.1.1 := rfl
    exact (principalIdele_ofMul_map_algebraMap uE).symm.trans
      ((congrArg (principalIdele ℚ) huE_eq.symm).trans hincl.symm)
  rw [hpr]
  exact ((q0SIdeleShortExact p N).incl m).2

private theorem h0SUnitsToH0_bijective (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    Bijective (h0SUnitsToH0 p N hN U V) := by
  let V' := openSubgroupMap U V.toOpenSubgroup
  let F := q0FixedField p N U
  let E := q0FixedField p N V'
  let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
  let S_E := primesAbove (𝓞 F) (𝓞 E)
    (q0RamifiedFinset p N hN U : Set (HeightOneSpectrum (𝓞 F)))
  have hS_rat : S_E = primesAbove (𝓞 ℚ) (𝓞 E) (ratModularRamifiedSet p N) := by
    rw [show S_E = (q0RamifiedFinset p N hN V' : Set (HeightOneSpectrum (𝓞 E))) from
      primesAbove_q0RamifiedFinset_eq p N hN U V]
    ext w
    rw [Finset.mem_coe, mem_q0RamifiedFinset_iff]
  have hker : sepSRamifiedKer p N ≤ E.fixingSubgroup := fun k hk ↦ by
    rw [fixingSubgroup_q0FixedField]
    change QuotientGroup.mk k ∈ V'.toSubgroup
    rw [(QuotientGroup.eq_one_iff k).mpr hk]
    exact V'.toSubgroup.one_mem
  refine ⟨fun a b hab ↦ Additive.toMul.injective (Subtype.ext (Units.ext (Subtype.ext <| by
      have h1 := congrArg (fun x : H0 V.toSubgroup (q0SUnitsAddSubgroup p N) ↦
        (x.1.1.1.toMul : SeparableClosure ℚ)) hab
      rwa [h0SUnitsToH0_val, h0SUnitsToH0_val] at h1))), fun m ↦ ?_⟩
  have hm_mem : (m.1.1.1.toMul : SeparableClosure ℚ) ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    intro ⟨g, hg⟩
    rw [fixingSubgroup_q0FixedField] at hg
    let w : V'.toSubgroup := ⟨QuotientGroup.mk g, hg⟩
    let v : V.toSubgroup := (openSubgroupMapEquiv U V.toOpenSubgroup).symm w
    have hv_eq : v.1.1 = QuotientGroup.mk g :=
      (openSubgroupMapEquiv_apply_val U V.toOpenSubgroup v).symm.trans
        (congrArg Subtype.val ((openSubgroupMapEquiv U V.toOpenSubgroup).apply_symm_apply w))
    have hfix := congrArg (fun x : q0SUnitsAddSubgroup p N ↦ (x.1.1.toMul : SeparableClosure ℚ))
      ((FixedPoints.mem_addSubgroup V.toSubgroup _ m.1).mp m.2 v)
    have hsm : ((v.1.1 • m.1).1.1.toMul : SeparableClosure ℚ) =
        g (m.1.1.1.toMul : SeparableClosure ℚ) := by
      rw [q0SUnits_smul_val, hv_eq]
      exact q0UnitsFixed_smul_mk_val p N g m.1.1
    exact hsm.symm.trans hfix
  have hm_ne : (⟨(m.1.1.1.toMul : SeparableClosure ℚ), hm_mem⟩ : E) ≠ 0 :=
    fun h0 ↦ m.1.1.1.toMul.ne_zero (congrArg Subtype.val h0)
  let uE : Eˣ := Units.mk0 ⟨_, hm_mem⟩ hm_ne
  have huE_eq : m.1.1.1 = .ofMul (Units.map (algebraMap E (SeparableClosure ℚ)).toMonoidHom uE) :=
    Additive.toMul.injective (Units.ext rfl)
  have huE_mem : uE ∈ S_E.unit E :=
    hS_rat.symm ▸ mem_sUnits_of_q0SUnits_fixed p N E hker m.1 uE huE_eq
  refine ⟨Additive.ofMul ⟨uE, huE_mem⟩, Subtype.ext (Subtype.ext (Subtype.ext
    (Additive.toMul.injective (Units.ext ?_))))⟩
  exact h0SUnitsToH0_val p N hN U V (Additive.ofMul ⟨uE, huE_mem⟩)

private theorem explicitH0_conjQuot_smul {G H M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (V : Subgroup G) [V.Normal] [CompactSpace V] [Group H] (e : (G ⧸ V) ≃* H)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    (σ : H) (u : G) (hu : e (QuotientGroup.mk u) = σ) (x y : H0 V M) (hxy : y.1 = u • x.1) :
    let _ : DistribMulAction H (continuousCohomology 0 (ofDiscreteModule ℤ V M)) :=
      conjQuotDistribMulAction V e 0
    let _ : DistribMulAction H (CohomAddGroup (continuousCohomology 0 (ofDiscreteModule ℤ V M))) :=
      instDistribMulActionCohomAddGroup
    (cohomAddGroupEquiv _).symm ((explicitH0IsoContinuousCohomology V M).hom y) =
      σ • (cohomAddGroupEquiv _).symm ((explicitH0IsoContinuousCohomology V M).hom x) := by
  intro _ _
  refine CohomAddGroup.ext ?_
  let cU : V →ₜ* V := ContinuousMonoidHom.toContinuousMonoidHom (ContinuousAut.conjNormal u⁻¹)
  have hcU : ∀ v : V, (cU v).1 = u⁻¹ * v.1 * u := fun v ↦ by
    change ((ContinuousAut.conjNormal u⁻¹) v).1 = u⁻¹ * v.1 * u
    simp
  let aM : M →+ M := DistribSMul.toAddMonoidHom M u
  have haM : ∀ (v : V) (m : M), aM (cU v • m) = v • aM m := fun v m ↦ by
    change u • ((cU v).1 • m) = v.1 • (u • m)
    rw [hcU, smul_smul, smul_smul]
    congr 1
    group
  have hpair : conjNormalPair V M u =
      ofDiscreteModulePair (cU : V →* V) aM.toIntLinearMap haM :=
    (ofDiscreteModulePair_eq_of_hom_apply (cU : V →* V) aM.toIntLinearMap haM
      (conjNormalPair V M u) (fun m ↦ conjNormalPair_hom_apply V M u m)).symm
  have hlhs : ((cohomAddGroupEquiv _).symm ((explicitH0IsoContinuousCohomology V M).hom y)).val =
      (explicitH0IsoContinuousCohomology V M).hom y :=
    congrArg CohomAddGroup.val (cohomAddGroupEquiv_symm_apply _)
  have hrhs : (σ • (cohomAddGroupEquiv _).symm
        ((explicitH0IsoContinuousCohomology V M).hom x)).val =
      (conjNormalMap V M u 0).hom ((explicitH0IsoContinuousCohomology V M).hom x) :=
    (cohomAddGroup_smul_val σ _).trans <|
      (congrArg (σ • ·) (congrArg CohomAddGroup.val (cohomAddGroupEquiv_symm_apply _))).trans <|
        (congrArg (· • _) hu.symm).trans (conjQuotDistribMulAction_mk V e 0 u _)
  rw [hlhs, hrhs, conjNormalMap_def, hpair, explicitH0Iso_map V M V M cU aM haM]
  exact congrArg (explicitH0IsoContinuousCohomology V M).hom
    (Subtype.ext (hxy.trans (coe_explicitMap0 V M (cU : V →* V) aM haM x).symm))

private theorem h0SUnitsToH0_smul (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) (u : U.toSubgroup) :
    let V' := openSubgroupMap U V.toOpenSubgroup
    let F := q0FixedField p N U
    let E := q0FixedField p N V'
    let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    let S_E := primesAbove (𝓞 F) (𝓞 E)
      (q0RamifiedFinset p N hN U : Set (HeightOneSpectrum (𝓞 F)))
    ∀ a : Additive (S_E.unit E),
      (h0SUnitsToH0 p N hN U V (q0FixedFieldAct p N U V u • a)).1 =
        u • (h0SUnitsToH0 p N hN U V a).1 := by
  intro V' F E _ S_E a
  let gu := (QuotientGroup.mk_surjective u.1).choose
  have hgu : QuotientGroup.mk gu = u.1 := (QuotientGroup.mk_surjective u.1).choose_spec
  refine Subtype.ext (Subtype.ext (Additive.toMul.injective (Units.ext ?_)))
  let m := (h0SUnitsToH0 p N hN U V a).1
  have hsm : ((u • m).1.1.toMul : SeparableClosure ℚ) =
      gu (m.1.1.toMul : SeparableClosure ℚ) :=
    (congrArg (fun x ↦ (x.1.toMul : SeparableClosure ℚ)) (q0SUnits_smul_val p N u.1 m)).trans <|
      (congrArg (fun q ↦ ((q • m.1).1.toMul : SeparableClosure ℚ)) hgu.symm).trans
        (q0UnitsFixed_smul_mk_val p N gu m.1)
  exact (h0SUnitsToH0_val p N hN U V (q0FixedFieldAct p N U V u • a)).trans <|
    (q0FixedFieldAct_apply_val p N U V u hgu a.toMul.1.1).trans <|
      (congrArg gu (h0SUnitsToH0_val p N hN U V a).symm).trans hsm.symm

/-- **Equivariant `H⁰` `S`-unit lattice defect**: for every open normal subgroup `V ◁ U ≤ Q₀`
with ambient image `V'` and fixed fields `E = F_{V'} / F = F_U`,
`latticeDefect (ZMod p) (E ≃ₐ[F] E) p (CohomAddGroup H⁰(V, Q0SUnits)) + 1 =
 permK0 (ZMod p) (E ≃ₐ[F] E) (InfinitePlace E) + permK0 (ZMod p) (E ≃ₐ[F] E) ↥S_E`. -/
theorem latticeDefect_h0_q0SUnits_eq (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    let V' := openSubgroupMap U V.toOpenSubgroup
    let F := q0FixedField p N U
    let E := q0FixedField p N V'
    let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    let H := E ≃ₐ[F] E
    let S_F := q0RamifiedFinset p N hN U
    let S_E := primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))
    let _ : Finite S_E := (primesAbove_finite (𝓞 F) (𝓞 E) S_F.finite_toSet).to_subtype
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    let _ : DistribMulAction H
        (continuousCohomology 0 (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))) :=
      conjQuotDistribMulAction V.toSubgroup (q0FixedFieldQuotEquivGal p N U V) 0
    let _ : DistribMulAction H (CohomAddGroup
        (continuousCohomology 0 (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) :=
      instDistribMulActionCohomAddGroup
    have _ : Finite (QuotSMulTop (p : ℤ)
        (CohomAddGroup (continuousCohomology 0
          (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))))) :=
      finite_quotSMulTop_h0_q0SUnits_V p N hN U V
    have _ : Finite (Submodule.torsionBy ℤ
        (CohomAddGroup (continuousCohomology 0
          (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) (p : ℤ)) :=
      finite_torsionBy_h0_q0SUnits_V p N hN U V
    latticeDefect (ZMod p) H p
        (CohomAddGroup (continuousCohomology 0
          (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) + 1 =
      permK0 (ZMod p) H (InfinitePlace E) + permK0 (ZMod p) H ↥S_E := by
  intro V' F E _ H S_F S_E _ _ _ _ _ _ _ _
  let eH0 := (explicitH0IsoContinuousCohomology V.toSubgroup
    (q0SUnitsAddSubgroup p N)).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv.toAddMonoidHom
  let Φ : Additive (S_E.unit E) →+[H]
      CohomAddGroup (continuousCohomology 0
        (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))) :=
    { (((cohomAddGroupEquiv _).symm.toAddMonoidHom).comp eH0).comp (h0SUnitsToH0 p N hN U V) with
      map_smul' := fun σ a ↦ by
        let q := (q0FixedFieldQuotEquivGal p N U V).symm σ
        let u := Quotient.out q
        have hqu : q0FixedFieldQuotEquivGal p N U V (QuotientGroup.mk u) = σ := by
          rw [QuotientGroup.out_eq']
          exact (q0FixedFieldQuotEquivGal p N U V).apply_symm_apply σ
        have hσ : σ = q0FixedFieldAct p N U V u :=
          hqu.symm.trans (q0FixedFieldQuotEquivGal_mk p N U V u)
        exact explicitH0_conjQuot_smul V.toSubgroup (q0FixedFieldQuotEquivGal p N U V) σ u hqu
          (h0SUnitsToH0 p N hN U V a) (h0SUnitsToH0 p N hN U V (σ • a))
          (by rw [hσ]; exact h0SUnitsToH0_smul p N hN U V u a) }
  have hΦ_bij : Bijective Φ :=
    ((cohomAddGroupEquiv _).symm.bijective.comp
      (explicitH0IsoContinuousCohomology V.toSubgroup
        (q0SUnitsAddSubgroup p N)).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv.bijective).comp
      (h0SUnitsToH0_bijective p N hN U V)
  have _ : Module.Finite ℤ (Additive (S_E.unit E)) :=
    Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr inferInstance)
  have _ : Finite (QuotSMulTop (p : ℤ) (Additive (S_E.unit E))) :=
    finite_quotSMulTop_of_moduleFinite p
  have _ : Finite (Submodule.torsionBy ℤ (Additive (S_E.unit E)) (p : ℤ)) :=
    finite_torsionBy_of_moduleFinite p
  rw [latticeDefect_eq_of_bijective (p := p) Φ hΦ_bij]
  exact latticeDefect_sUnits_eq S_F p

end UnitsDefect

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
