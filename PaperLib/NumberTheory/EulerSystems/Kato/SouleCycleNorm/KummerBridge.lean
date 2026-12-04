/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisCohomology.KummerSelmerCard
public import PaperLib.NumberTheory.Iwasawa.TateChernBijection.PadicTameInflation
public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Formation
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LiftingObstruction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Kummer.Ramification
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic

import PaperLib.NumberTheory.Iwasawa.TateChernBijection.HermiteMilnorLimit
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Compositum
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Kummer, $S$-Unit, and Idele-Class Exact Sequences over the $S$-Ramified Quotient

Constructs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
tame-and-cyclotomic plus subgroup `sRamifiedPlusSubgroup p N`, the topological group isomorphism
`sepQuotEquivSRamified p N`, the discrete $S$-unit, $S$-idele, and idele-class exact sequences over
`AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N`, and prime-to-`p` torsion annihilation of the
residual idele-class quotient across all continuous cohomological degrees (J. Neukirch, A. Schmidt,
and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., 2008, Ch. VIII, §3).
-/

public section

noncomputable section

open PaperLib

open CategoryTheory Function IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology ValuativeRel
open PaperLib.Iwasawa.TateChernBijection
open scoped AdicCompletionExtension NumberField Pointwise Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-- Finite set of rational primes dividing `2 * N * p`. -/
@[expose] def ratModularRamifiedSet (p N : ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  sPrimesAboveSet ℚ (2 * N * p)

/-- Primes above `p` lie in `ratModularRamifiedSet p N`. -/
theorem sPrimesAboveSet_le_ratModularRamifiedSet (p N : ℕ) :
    sPrimesAboveSet ℚ p ⊆ ratModularRamifiedSet p N := fun v hv ↦ by
  rw [ratModularRamifiedSet, mem_sPrimesAboveSet_iff, Nat.cast_mul]
  exact v.asIdeal.mul_mem_left _ hv

/-- Continuous `ℤ_p`-cyclotomic character on `sRamifiedGaloisGroup ℚ`. -/
def sRamifiedZpChar (p N : ℕ) [Fact p.Prime] :
    sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N) →ₜ* Multiplicative ℤ_[p] :=
  (ContinuousMonoidHom.snd (ZMod (p ^ padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
    (((padicIntUnitsEquivZModUnitsProd p) :
      ℤ_[p]ˣ →ₜ* (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p]).comp
      (sRamifiedCyclotomicChar p ℚ (ratModularRamifiedSet p N)
        (sPrimesAboveSet_le_ratModularRamifiedSet p N)))

/-- Compatibility of `sRamifiedZpChar` with `ratCyclotomicZpChar` along `sRamifiedMk`. -/
@[simp]
theorem sRamifiedZpChar_mk (p N : ℕ) [Fact p.Prime] (σ : Field.absoluteGaloisGroup ℚ) :
    sRamifiedZpChar p N (sRamifiedMk ℚ (ratModularRamifiedSet p N) σ) =
      _root_.Iwasawa.ratCyclotomicZpChar p σ := by
  change (padicIntUnitsEquivZModUnitsProd p (sRamifiedCyclotomicChar p ℚ (ratModularRamifiedSet p N)
    (sPrimesAboveSet_le_ratModularRamifiedSet p N)
    (sRamifiedMk ℚ (ratModularRamifiedSet p N) σ))).2 = _root_.Iwasawa.ratCyclotomicZpChar p σ
  rw [sRamifiedCyclotomicChar_mk, _root_.Iwasawa.ratCyclotomicZpChar_apply]

/-- Layer-`r` open normal subgroup of `sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)`. -/
@[expose] def sRamifiedZpSubgroup (p N r : ℕ) [Fact p.Prime] :
    Subgroup (sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)) :=
  (_root_.Iwasawa.padicIntClosedLevel p r).toSubgroup.comap (sRamifiedZpChar p N).toMonoidHom

/-- Tame component of the `p`-adic cyclotomic character on `sRamifiedGaloisGroup ℚ`. -/
def sRamifiedTameChar (p N : ℕ) [Fact p.Prime] :
    sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N) →ₜ*
      (ZMod (p ^ padicUnitsDepth p))ˣ :=
  (ContinuousMonoidHom.fst (ZMod (p ^ padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
    (((padicIntUnitsEquivZModUnitsProd p) :
      ℤ_[p]ˣ →ₜ* (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p]).comp
      (sRamifiedCyclotomicChar p ℚ (ratModularRamifiedSet p N)
        (sPrimesAboveSet_le_ratModularRamifiedSet p N)))

/-- Compatibility of `sRamifiedTameChar` with `localCyclotomicCharacter` along `sRamifiedMk`. -/
@[simp]
theorem sRamifiedTameChar_mk (p N : ℕ) [Fact p.Prime] (σ : Field.absoluteGaloisGroup ℚ) :
    sRamifiedTameChar p N (sRamifiedMk ℚ (ratModularRamifiedSet p N) σ) =
      (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p ℚ σ)).1 := by
  change (padicIntUnitsEquivZModUnitsProd p
    (sRamifiedCyclotomicChar p ℚ (ratModularRamifiedSet p N)
      (sPrimesAboveSet_le_ratModularRamifiedSet p N)
      (sRamifiedMk ℚ (ratModularRamifiedSet p N) σ))).1 = _
  rw [sRamifiedCyclotomicChar_mk]

/-- Joint surjectivity of `(sRamifiedTameChar p N, sRamifiedZpChar p N)`. -/
theorem surjective_sRamifiedTameAndZp (p N : ℕ) [Fact p.Prime] :
    Surjective (fun g : sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N) ↦
      (sRamifiedTameChar p N g, sRamifiedZpChar p N g)) := fun ⟨u, z⟩ ↦ by
  obtain ⟨σ, hσ⟩ := TauCeti.surjective_localCyclotomicCharacter_rat p
    ((padicIntUnitsEquivZModUnitsProd p).symm (u, z))
  refine ⟨sRamifiedMk ℚ (ratModularRamifiedSet p N) σ, ?_⟩
  apply Prod.ext
  · change sRamifiedTameChar p N (sRamifiedMk ℚ (ratModularRamifiedSet p N) σ) = u
    rw [sRamifiedTameChar_mk, hσ, ContinuousMulEquiv.apply_symm_apply]
  · change sRamifiedZpChar p N (sRamifiedMk ℚ (ratModularRamifiedSet p N) σ) = z
    rw [sRamifiedZpChar_mk, _root_.Iwasawa.ratCyclotomicZpChar_apply, hσ,
      ContinuousMulEquiv.apply_symm_apply]

/-- Totally complex open normal subgroup `U⁺ ≤ sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)`
cut out as the kernel of `sRamifiedTameChar p N`. -/
@[expose] def sRamifiedPlusSubgroup (p N : ℕ) [Fact p.Prime] :
    Subgroup (sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)) :=
  (sRamifiedTameChar p N).toMonoidHom.ker

/-- Membership in `sRamifiedPlusSubgroup p N` is vanishing of `sRamifiedTameChar p N`. -/
@[simp]
theorem mem_sRamifiedPlusSubgroup_iff (p N : ℕ) [Fact p.Prime]
    (g : sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)) :
    g ∈ sRamifiedPlusSubgroup p N ↔ sRamifiedTameChar p N g = 1 :=
  Iff.rfl

/-- Normality of `sRamifiedPlusSubgroup p N`. -/
instance normal_sRamifiedPlusSubgroup (p N : ℕ) [Fact p.Prime] :
    (sRamifiedPlusSubgroup p N).Normal :=
  (sRamifiedTameChar p N).toMonoidHom.normal_ker

/-- Openness of `sRamifiedPlusSubgroup p N` in the Krull topology. -/
theorem isOpen_sRamifiedPlusSubgroup (p N : ℕ) [Fact p.Prime] :
    IsOpen (sRamifiedPlusSubgroup p N :
      Set (sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N))) :=
  (isOpen_discrete ({1} : Set (ZMod (p ^ padicUnitsDepth p))ˣ)).preimage
    (sRamifiedTameChar p N).continuous

/-- Exact index of `sRamifiedPlusSubgroup p N`: `2` at `p = 2` and `p - 1` for odd primes `p`. -/
theorem index_sRamifiedPlusSubgroup (p N : ℕ) [Fact p.Prime] :
    (sRamifiedPlusSubgroup p N).index =
      Fintype.card (ZMod (p ^ padicUnitsDepth p))ˣ := by
  have hsurj : Surjective (sRamifiedTameChar p N) := fun u ↦ by
    obtain ⟨g, hg⟩ := surjective_sRamifiedTameAndZp p N (u, 1)
    exact ⟨g, congrArg Prod.fst hg⟩
  rw [sRamifiedPlusSubgroup, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]

/-- Restriction of `sRamifiedZpChar p N` to `sRamifiedPlusSubgroup p N` remains surjective. -/
theorem surjective_sRamifiedZpChar_plus (p N : ℕ) [Fact p.Prime] :
    Surjective (fun u : sRamifiedPlusSubgroup p N ↦ sRamifiedZpChar p N u.1) := fun z ↦ by
  obtain ⟨g, hg⟩ := surjective_sRamifiedTameAndZp p N (1, z)
  exact ⟨⟨g, congrArg Prod.fst hg⟩, congrArg Prod.snd hg⟩

/-- Exact relative index of `sRamifiedPlusSubgroup p N` inside `sRamifiedZpSubgroup p N r`. -/
theorem relIndex_sRamifiedPlusSubgroup (p N r : ℕ) [Fact p.Prime] :
    (sRamifiedPlusSubgroup p N).relIndex (sRamifiedZpSubgroup p N r) =
      Fintype.card (ZMod (p ^ padicUnitsDepth p))ˣ := by
  let ψ : sRamifiedZpSubgroup p N r →* (ZMod (p ^ padicUnitsDepth p))ˣ :=
    (sRamifiedTameChar p N).toMonoidHom.comp (sRamifiedZpSubgroup p N r).subtype
  have hsurj : Surjective ψ := fun u ↦ by
    obtain ⟨g, hg⟩ := surjective_sRamifiedTameAndZp p N (u, 1)
    have hg_mem : g ∈ sRamifiedZpSubgroup p N r := by
      change sRamifiedZpChar p N g ∈ _root_.Iwasawa.padicIntClosedLevel p r
      have hsnd : sRamifiedZpChar p N g = 1 := congrArg Prod.snd hg
      rw [hsnd]
      exact one_mem _
    exact ⟨⟨g, hg_mem⟩, congrArg Prod.fst hg⟩
  have hker : ψ.ker = (sRamifiedPlusSubgroup p N).subgroupOf (sRamifiedZpSubgroup p N r) := rfl
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]

/-- Continuous quotient homomorphism from `TauCeti.AbsoluteGaloisGroup ℚ` to
`sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)`. -/
def sepToSRamifiedHom (p N : ℕ) :
    TauCeti.AbsoluteGaloisGroup ℚ →ₜ* sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N) :=
  (sRamifiedMk ℚ (ratModularRamifiedSet p N)).comp
    ⟨(TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm.toMonoidHom,
      (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).continuous_invFun⟩

/-- Surjectivity of `sepToSRamifiedHom p N`. -/
theorem surjective_sepToSRamifiedHom (p N : ℕ) :
    Surjective (sepToSRamifiedHom p N) :=
  (surjective_sRamifiedMk ℚ (ratModularRamifiedSet p N)).comp
    (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm.surjective

/-- Closed normal kernel of `sepToSRamifiedHom p N` inside `TauCeti.AbsoluteGaloisGroup ℚ`. -/
@[expose] def sepSRamifiedKer (p N : ℕ) : Subgroup (TauCeti.AbsoluteGaloisGroup ℚ) :=
  (sepToSRamifiedHom p N).toMonoidHom.ker

/-- Normality of `sepSRamifiedKer p N`. -/
instance normal_sepSRamifiedKer (p N : ℕ) : (sepSRamifiedKer p N).Normal :=
  (sepToSRamifiedHom p N).toMonoidHom.normal_ker

/-- Closedness of `sepSRamifiedKer p N`. -/
theorem isClosed_sepSRamifiedKer (p N : ℕ) :
    IsClosed (sepSRamifiedKer p N : Set (TauCeti.AbsoluteGaloisGroup ℚ)) :=
  (@isClosed_singleton _ _ (@T2Space.t1Space _ _ krullTopology_t2) 1).preimage
    (sepToSRamifiedHom p N).continuous

/-- Topological group isomorphism between `AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N` and
`sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)`. -/
def sepQuotEquivSRamified (p N : ℕ) :
    (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) ≃ₜ*
      sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N) := by
  let eMul : (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) ≃*
      sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N) :=
    QuotientGroup.quotientKerEquivOfSurjective (sepToSRamifiedHom p N).toMonoidHom
      (surjective_sepToSRamifiedHom p N)
  have hcont : Continuous eMul :=
    (QuotientGroup.isQuotientMap_mk (sepSRamifiedKer p N)).continuous_iff.mpr
      (sepToSRamifiedHom p N).continuous
  let hHomeo := @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ krullTopology_t2 eMul.toEquiv hcont
  exact { eMul, hHomeo with }

/-- Evaluation of `sepQuotEquivSRamified` on quotient classes. -/
@[simp]
theorem sepQuotEquivSRamified_mk (p N : ℕ) (g : TauCeti.AbsoluteGaloisGroup ℚ) :
    sepQuotEquivSRamified p N (QuotientGroup.mk g) = sepToSRamifiedHom p N g := by
  change QuotientGroup.quotientKerEquivOfSurjective (sepToSRamifiedHom p N).toMonoidHom
    (surjective_sepToSRamifiedHom p N) (QuotientGroup.mk g) = sepToSRamifiedHom p N g
  simp [QuotientGroup.quotientKerEquivOfSurjective]

/-- Every number field `F` in `SeparableClosure ℚ` whose fixing subgroup maps into
`sRamifiedPlusSubgroup p N` is totally complex. -/
theorem isTotallyComplex_of_fixingSubgroup_le_plus (p N : ℕ) [hp : Fact p.Prime]
    (F : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField F]
    (hF : ∀ g ∈ F.fixingSubgroup, sepToSRamifiedHom p N g ∈ sRamifiedPlusSubgroup p N) :
    IsTotallyComplex F := by
  let d := padicUnitsDepth p
  have hd_gt : 2 < p ^ d := by
    rcases eq_or_ne p 2 with rfl | hp2
    · change 2 < 2 ^ padicUnitsDepth 2
      rw [padicUnitsDepth_two]
      norm_num
    · have hp3 : 3 ≤ p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
      change 2 < p ^ padicUnitsDepth p
      rw [padicUnitsDepth_of_ne_two hp2, pow_one]
      omega
  have _ : Fact (1 < p ^ d) := ⟨by omega⟩
  have _ : NeZero (p ^ d) := ⟨by omega⟩
  obtain ⟨ζ, hζ_prim⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) (p ^ d)
  let ζbar : AlgebraicClosure ℚ := ζ
  have hζbar : IsPrimitiveRoot ζbar (p ^ d) :=
    hζ_prim.map_of_injective
      (IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ)).injective
  have hζ_fix : ζ ∈ F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    intro ⟨g, hg⟩
    let σ := (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm g
    have htame : (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p ℚ σ)).1 = 1 := by
      have h1 : sRamifiedTameChar p N (sepToSRamifiedHom p N g) = 1 := hF g hg
      simpa [sepToSRamifiedHom] using h1
    have hχ : PadicInt.toZModPow (p := p) d ↑(localCyclotomicCharacter p ℚ σ) = 1 := by
      rw [padicIntUnitsEquivZModUnitsProd_apply_fst] at htame
      simpa [d] using congrArg Units.val htame
    let σG : Gal(AlgebraicClosure ℚ/ℚ) := σ
    have hσζ : σG ζbar = ζbar := by
      have hspec : σG ζbar =
          ζbar ^ (PadicInt.toZModPow (p := p) d ↑(localCyclotomicCharacter p ℚ σ)).val := by
        rw [localCyclotomicCharacter_apply]
        exact cyclotomicCharacter.spec p σG.toRingEquiv ζbar hζbar.pow_eq_one
      rw [hχ, ZMod.val_one, pow_one] at hspec
      exact hspec
    apply (IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ)).injective
    have h2 := TauCeti.absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ g ζ
    exact h2.symm.trans hσζ
  let ζF : F := ⟨ζ, hζ_fix⟩
  have hprimF : IsPrimitiveRoot ζF (p ^ d) :=
    IsPrimitiveRoot.of_map_of_injective (f := F.val.toRingHom) hζ_prim F.val.injective
  exact nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hd_gt hprimF)


private theorem ringHom_ringOfIntegers_rat_eq {R : Type*} [Ring R] (f₁ f₂ : 𝓞 ℚ →+* R) :
    f₁ = f₂ := by
  ext x
  have hx : x = (RingOfIntegers.equiv ℤ).symm (RingOfIntegers.equiv ℤ x) :=
    ((RingOfIntegers.equiv ℤ).symm_apply_apply x).symm
  rw [hx]
  exact RingHom.congr_fun (Subsingleton.elim
    (f₁.comp (RingOfIntegers.equiv ℤ).symm.toRingHom)
    (f₂.comp (RingOfIntegers.equiv ℤ).symm.toRingHom)) _

private theorem isUnramifiedIn_tower_rat {E L : Type*} [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra E L] (v : HeightOneSpectrum (𝓞 ℚ))
    (hurE : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal)
    (hurL : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 ℚ) = v →
      Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  let _ : Algebra (𝓞 E) (𝓞 L) := (RingOfIntegers.mapRingHom (algebraMap E L)).toAlgebra
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 E) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun z ↦
    RingHom.congr_fun (ringHom_ringOfIntegers_rat_eq (algebraMap (𝓞 ℚ) (𝓞 L))
      ((algebraMap (𝓞 E) (𝓞 L)).comp (algebraMap (𝓞 ℚ) (𝓞 E)))) z
  intro Q hQp hQlies
  have _ : Q.IsPrime := hQp
  have _ : Q.LiesOver v.asIdeal := hQlies
  let w : Ideal (𝓞 E) := Q.under (𝓞 E)
  have hw_ne : w ≠ ⊥ := fun hbot ↦ v.ne_bot <|
    (Ideal.LiesOver.over (p := v.asIdeal) (P := w)).trans <| by
      rw [hbot, Ideal.under_def]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 E))
  let wH : HeightOneSpectrum (𝓞 E) := ⟨w, inferInstance, hw_ne⟩
  have hw_under : wH.under (𝓞 ℚ) = v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := v.asIdeal) (P := w)).symm
  have heE : w.ramificationIdx (𝓞 ℚ) = 1 :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := w)).mpr (hurE w inferInstance inferInstance)
  have heL : Q.ramificationIdx (𝓞 E) = 1 :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 E) (q := Q)).mpr
      (hurL wH hw_under Q hQp inferInstance)
  have heQ : Q.ramificationIdx (𝓞 ℚ) = 1 := by
    rw [Ideal.ramificationIdx_tower (R := 𝓞 ℚ) w Q, heE, heL, mul_one]
  exact (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := Q)).mp heQ

private theorem isUnramifiedIn_normalClosure_rat
    (L₀ : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L₀]
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hur : let _ : NumberField L₀ := NumberField.of_module_finite ℚ L₀
      Algebra.IsUnramifiedIn (𝓞 L₀) v.asIdeal) :
    let _ : NumberField (normalClosure ℚ L₀ (AlgebraicClosure ℚ)) :=
      NumberField.of_module_finite ℚ _
    Algebra.IsUnramifiedIn (𝓞 (normalClosure ℚ L₀ (AlgebraicClosure ℚ))) v.asIdeal := by
  let _ : NumberField L₀ := NumberField.of_module_finite ℚ L₀
  let Ncl := normalClosure ℚ L₀ (AlgebraicClosure ℚ)
  have _ : IsGalois ℚ Ncl := inferInstance
  let _ : NumberField Ncl := NumberField.of_module_finite ℚ Ncl
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  have hur_fixed : ∀ H : Subgroup Gal(Ncl/ℚ),
      let _ : NumberField (fixedField H) := NumberField.of_module_finite ℚ _
      Algebra.IsUnramifiedIn (𝓞 (fixedField H)) v.asIdeal ↔
        ∀ Q ∈ v.asIdeal.primesOver (𝓞 Ncl), Q.inertia Gal(Ncl/ℚ) ≤ H := fun H ↦ by
    let FH := fixedField H
    let _ : NumberField FH := NumberField.of_module_finite ℚ FH
    let _ : Algebra (𝓞 ℚ) FH := RingHom.toAlgebra ((algebraMap ℚ FH).comp (algebraMap (𝓞 ℚ) ℚ))
    have _ : IsScalarTower (𝓞 ℚ) ℚ FH := .of_algebraMap_eq' rfl
    have _ : IsScalarTower (𝓞 ℚ) (𝓞 FH) FH := .of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower (𝓞 ℚ) (𝓞 FH) (𝓞 Ncl) :=
      .of_algebraMap_eq fun _ ↦ RingOfIntegers.ext rfl
    have _ : IsScalarTower (𝓞 FH) (𝓞 Ncl) Ncl := .of_algebraMap_eq fun _ ↦ rfl
    exact Ideal.isUnramifiedIn_iff_forall_inertia_le_of_isIntegralClosure
      (A := 𝓞 ℚ) (K := ℚ) (M := Ncl) (B := 𝓞 Ncl) H (𝓞 FH) v.asIdeal
  let H₀ : Subgroup Gal(Ncl/ℚ) := ⨅ ι : L₀ →ₐ[ℚ] Ncl, ι.fieldRange.fixingSubgroup
  have hH₀_bot : H₀ = ⊥ := eq_bot_iff.mpr fun g hg ↦ AlgEquiv.ext fun z ↦ by
    have hle : Ncl ≤ (fixedField H₀).map Ncl.val := by
      change (⨆ ρ : L₀ →ₐ[ℚ] AlgebraicClosure ℚ, ρ.fieldRange) ≤ (fixedField H₀).map Ncl.val
      refine iSup_le fun ρ : L₀ →ₐ[ℚ] AlgebraicClosure ℚ ↦ ?_
      have hρ_le : ρ.fieldRange ≤ Ncl :=
        le_iSup (fun f : L₀ →ₐ[ℚ] AlgebraicClosure ℚ ↦ f.fieldRange) ρ
      let ι : L₀ →ₐ[ℚ] Ncl := ρ.codRestrict Ncl.toSubalgebra fun w ↦ hρ_le ⟨w, rfl⟩
      rintro _ ⟨w, rfl⟩
      exact ⟨ι w, fun ⟨h, hh⟩ ↦ (Subgroup.mem_iInf.mp hh ι) ⟨ι w, ⟨w, rfl⟩⟩, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hle z.2
    have hzy : y = z := Subtype.ext hyz
    rw [← hzy]
    exact hy ⟨g, hg⟩
  let _ : NumberField (fixedField (⊥ : Subgroup Gal(Ncl/ℚ))) := NumberField.of_module_finite ℚ _
  let eBot : fixedField (⊥ : Subgroup Gal(Ncl/ℚ)) ≃ₐ[ℚ] Ncl :=
    (equivOfEq (fixedField_bot (E := Ncl))).trans topEquiv
  refine (isUnramifiedIn_congr_algEquiv eBot v).mp ((hur_fixed ⊥).mpr fun Q hQ ↦ ?_)
  rw [← hH₀_bot, le_iInf_iff]
  intro ι
  let Hι := ι.fieldRange.fixingSubgroup
  let _ : NumberField (fixedField Hι) := NumberField.of_module_finite ℚ _
  let eι : L₀ ≃ₐ[ℚ] fixedField Hι :=
    (AlgEquiv.ofInjectiveField ι).trans (equivOfEq (fixedField_fixingSubgroup ι.fieldRange).symm)
  exact (hur_fixed Hι).mp ((isUnramifiedIn_congr_algEquiv eι v).mp hur) Q hQ

private theorem valuation_eq_one_map_iff {E₁ E₂ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] (f : E₁ →+* E₂) (w₁ : HeightOneSpectrum (𝓞 E₁))
    (w₂ : HeightOneSpectrum (𝓞 E₂))
    (h_over : w₁.asIdeal = Ideal.comap (RingOfIntegers.mapRingHom f) w₂.asIdeal) (a : E₁) :
    w₂.valuation E₂ (f a) = 1 ↔ w₁.valuation E₁ a = 1 := by
  let _ : Algebra E₁ E₂ := f.toAlgebra
  let _ : Algebra (𝓞 E₁) (𝓞 E₂) := (RingOfIntegers.mapRingHom f).toAlgebra
  have _ : IsScalarTower (𝓞 E₁) E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 E₁) (𝓞 E₂) E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : w₂.asIdeal.LiesOver w₁.asIdeal := ⟨h_over⟩
  have hext : adicCompletionExtension E₁ E₂ w₁ w₂ (a : w₁.adicCompletion E₁) =
      ((f a : E₂) : w₂.adicCompletion E₂) := adicCompletionExtension_coe E₁ E₂ w₁ w₂ a
  have hv₁ : Valued.v (a : w₁.adicCompletion E₁) = w₁.valuation E₁ a := by simp
  have hv₂ : Valued.v ((f a : E₂) : w₂.adicCompletion E₂) = w₂.valuation E₂ (f a) := by simp
  rw [← hv₁, ← hv₂, ← hext]
  have hle := adicCompletionExtension_vle_iff_vle E₁ E₂ w₁ w₂ (a : w₁.adicCompletion E₁) 1
  have hge := adicCompletionExtension_vle_iff_vle E₁ E₂ w₁ w₂ 1 (a : w₁.adicCompletion E₁)
  rw [map_one] at hle hge
  rw [Valuation.vle_iff_le (Valued.v : Valuation (w₂.adicCompletion E₂) _),
    Valuation.vle_iff_le (Valued.v : Valuation (w₁.adicCompletion E₁) _), map_one, map_one] at hle
  rw [Valuation.vle_iff_le (Valued.v : Valuation (w₂.adicCompletion E₂) _),
    Valuation.vle_iff_le (Valued.v : Valuation (w₁.adicCompletion E₁) _), map_one, map_one] at hge
  exact ⟨fun h ↦ le_antisymm (hle.mp h.le) (hge.mp h.ge),
    fun h ↦ le_antisymm (hle.mpr h.le) (hge.mpr h.ge)⟩


private theorem exists_radical_sRamified {p N : ℕ} [hp : Fact p.Prime] {k : ℕ}
    {E : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (hE : E ∈ sRamifiedGenSet ℚ (ratModularRamifiedSet p N)) (a : E)
    (ha_ur : let _ : NumberField E :=
        let _ := hE.1
        NumberField.of_module_finite ℚ E
      ∀ (w : HeightOneSpectrum (𝓞 E)),
        w ∉ primesAbove (𝓞 ℚ) (𝓞 E) (ratModularRamifiedSet p N) →
          ∃ c : Eˣ, w.valuation E (a * (c : E) ^ p ^ k) = 1) :
    ∃ M ∈ sRamifiedGenSet ℚ (ratModularRamifiedSet p N), E ≤ M ∧
      ∃ α : M, (α : AlgebraicClosure ℚ) ^ p ^ k = a.1 := by
  let S₀ := ratModularRamifiedSet p N
  have hpk_pos : 0 < p ^ k := pow_pos hp.out.pos k
  have _ : FiniteDimensional ℚ E := hE.1
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (a : AlgebraicClosure ℚ) hpk_pos
  let L₁ : IntermediateField E (AlgebraicClosure ℚ) := adjoin E {α}
  have hα_int : IsIntegral E α := ⟨Polynomial.X ^ p ^ k - Polynomial.C a,
    Polynomial.monic_X_pow_sub_C _ hpk_pos.ne', by simp [hα]⟩
  have _ : FiniteDimensional E L₁ := adjoin.finiteDimensional hα_int
  have _ : FiniteDimensional ℚ L₁ := Module.Finite.trans E L₁
  let _ : NumberField L₁ := NumberField.of_module_finite ℚ L₁
  let αL₁ : L₁ := ⟨α, mem_adjoin_simple_self E α⟩
  have hur_L₁ : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ primesAbove (𝓞 ℚ) (𝓞 E) S₀ →
      Algebra.IsUnramifiedIn (𝓞 L₁) w.asIdeal := fun w hw ↦ by
    obtain ⟨c, hc_val⟩ := ha_ur w hw
    let βL₁ : L₁ := αL₁ * algebraMap E L₁ (c : E)
    have hadj_β : adjoin E {βL₁} = ⊤ := eq_top_iff.mpr fun ⟨y, hy⟩ _ ↦ by
      have hc_inv_mem : algebraMap E L₁ ((c⁻¹ : Eˣ) : E) ∈ adjoin E {βL₁} :=
        IntermediateField.algebraMap_mem _ _
      have hα_mem : αL₁ ∈ adjoin E {βL₁} := by
        have hmul_eq : βL₁ * algebraMap E L₁ ((c⁻¹ : Eˣ) : E) = αL₁ := by
          change αL₁ * algebraMap E L₁ (c : E) * algebraMap E L₁ ((c⁻¹ : Eˣ) : E) = αL₁
          rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
        exact hmul_eq ▸ mul_mem (mem_adjoin_simple_self E βL₁) hc_inv_mem
      have hsub : L₁ ≤ (adjoin E {βL₁}).map L₁.val := by
        rw [adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨αL₁, hα_mem, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hsub hy
      exact (Subtype.ext hzy : z = ⟨y, hy⟩) ▸ hz
    have hβ_pow : βL₁ ^ p ^ k = algebraMap E L₁ (a * (c : E) ^ p ^ k) := by
      change (αL₁ * algebraMap E L₁ (c : E)) ^ p ^ k = _
      rw [mul_pow, map_mul, map_pow, show αL₁ ^ p ^ k = algebraMap E L₁ a from Subtype.ext hα]
    have hpk_not : ((p ^ k : ℕ) : 𝓞 E) ∉ w.asIdeal := fun hpm ↦ hw <| by
      rw [Nat.cast_pow] at hpm
      have hp_mem : (p : 𝓞 E) ∈ w.asIdeal := w.isPrime.mem_of_pow_mem k hpm
      rw [mem_primesAbove_iff]
      apply sPrimesAboveSet_le_ratModularRamifiedSet p N
      rw [mem_sPrimesAboveSet_iff]
      exact Ideal.mem_comap.mpr (by simpa using hp_mem)
    exact TauCeti.NumberField.isUnramifiedIn_of_pow_eq_of_valuation_eq_one hadj_β hβ_pow
      hpk_not hc_val
  let toBar : L₁ →ₐ[ℚ] AlgebraicClosure ℚ := IsScalarTower.toAlgHom ℚ L₁ (AlgebraicClosure ℚ)
  let L₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := toBar.fieldRange
  have _ : FiniteDimensional ℚ L₀ :=
    Module.Finite.equiv (AlgEquiv.ofInjectiveField toBar).toLinearEquiv
  let _ : NumberField L₀ := NumberField.of_module_finite ℚ L₀
  have hur_L₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S₀ →
      Algebra.IsUnramifiedIn (𝓞 L₀) v.asIdeal := fun v hvS ↦
    (isUnramifiedIn_congr_algEquiv (AlgEquiv.ofInjectiveField toBar) v).mp
      (isUnramifiedIn_tower_rat (E := E) (L := L₁) v (hE.2.2 v hvS)
        fun w hw ↦ hur_L₁ w (by rwa [mem_primesAbove_iff, hw]))
  let Ncl := normalClosure ℚ L₀ (AlgebraicClosure ℚ)
  have _ : IsGalois ℚ Ncl := inferInstance
  let _ : NumberField Ncl := NumberField.of_module_finite ℚ Ncl
  have hE_le_L₀ : E ≤ L₀ := fun x hx ↦ ⟨algebraMap E L₁ ⟨x, hx⟩, rfl⟩
  have hL₀_le_Ncl : L₀ ≤ Ncl := le_normalClosure L₀
  have hα_L₀ : α ∈ L₀ := ⟨αL₁, rfl⟩
  exact ⟨Ncl, ⟨inferInstance, inferInstance,
      fun v hvS ↦ isUnramifiedIn_normalClosure_rat L₀ v (hur_L₀ v hvS)⟩,
    hE_le_L₀.trans hL₀_le_Ncl, ⟨α, hL₀_le_Ncl hα_L₀⟩, hα⟩


/-- Inclusion of `sepSRamifiedKer p N` in `E.fixingSubgroup` is equivalent to `E` mapping into
`sRamifiedMaximalField ℚ (ratModularRamifiedSet p N)`. -/
theorem ker_le_fixingSubgroup_iff_map_le (p N : ℕ)
    (E : IntermediateField ℚ (SeparableClosure ℚ)) :
    sepSRamifiedKer p N ≤ E.fixingSubgroup ↔
      E.map (IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ)) ≤
        sRamifiedMaximalField ℚ (ratModularRamifiedSet p N) := by
  let S₀ := ratModularRamifiedSet p N
  let M₀ := sRamifiedMaximalField ℚ S₀
  let ι := IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ)
  refine ⟨fun hle x hx ↦ ?_, fun hle g hg ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, hyE, rfl⟩ := hx
    rw [← fixedField_fixingSubgroup (sRamifiedMaximalField ℚ (ratModularRamifiedSet p N))]
    intro ⟨σ, hσ⟩
    let σF : Field.absoluteGaloisGroup ℚ := σ
    let g : TauCeti.AbsoluteGaloisGroup ℚ := TauCeti.absoluteGaloisGroupRestrictEquiv ℚ σF
    have hg_ker : g ∈ sepSRamifiedKer p N := by
      change sRamifiedMk ℚ S₀ ((TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm g) = 1
      rw [(TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm_apply_apply σF, sRamifiedMk_apply]
      ext z
      exact (AlgEquiv.restrictNormal_commutes σ (sRamifiedMaximalField ℚ S₀) z).trans (hσ z)
    have hgy : g y = y := hle hg_ker ⟨y, hyE⟩
    exact ((TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply ℚ σ y).symm.trans
      (congrArg ι hgy))
  · have hmy : ι y ∈ M₀ := hle ⟨y, hy, rfl⟩
    let σ := (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm g
    let σG : Gal(AlgebraicClosure ℚ/ℚ) := σ
    have hσM : AlgEquiv.restrictNormalHom M₀ σG = 1 := hg
    have hfix : σG (ι y) = ι y := by
      have h1 := AlgEquiv.congr_fun hσM ⟨ι y, hmy⟩
      exact (AlgEquiv.restrictNormal_commutes σG M₀ ⟨ι y, hmy⟩).symm.trans
        (congrArg Subtype.val h1)
    apply ι.injective
    have h2 := TauCeti.absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ g y
    exact h2.symm.trans hfix

/-- Extension of ideles reflects and preserves `sIdeles` over `ℚ`. -/
theorem ideleExtension_mem_sIdeles_iff
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂] [Algebra E₁ E₂]
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) (a : IdeleGroup (𝓞 E₁) E₁) :
    GlobalNumberFields.ideleExtension E₁ E₂ a ∈ GlobalNumberFields.sIdeles (K := ℚ) E₂ S ↔
      a ∈ GlobalNumberFields.sIdeles (K := ℚ) E₁ S := by
  let _ : Algebra (𝓞 E₁) (𝓞 E₂) := (RingOfIntegers.mapRingHom (algebraMap E₁ E₂)).toAlgebra
  have _ : IsScalarTower (𝓞 E₁) E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 E₁) (𝓞 E₂) E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have heq_under (w : HeightOneSpectrum (𝓞 E₂)) :
      (w.under (𝓞 E₁)).under (𝓞 ℚ) = w.under (𝓞 ℚ) :=
    HeightOneSpectrum.ext <| Ideal.ext fun x ↦ iff_of_eq <|
      congrArg (· ∈ w.asIdeal) <| RingHom.congr_fun
        (ringHom_ringOfIntegers_rat_eq
          ((algebraMap (𝓞 E₁) (𝓞 E₂)).comp (algebraMap (𝓞 ℚ) (𝓞 E₁)))
          (algebraMap (𝓞 ℚ) (𝓞 E₂))) x
  rw [GlobalNumberFields.mem_sIdeles_iff, GlobalNumberFields.mem_sIdeles_iff]
  refine ⟨fun h w₁ hw₁ ↦ ?_, fun h w₂ hw₂ ↦ ?_⟩
  · obtain ⟨w₂, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 E₁) (𝓞 E₂) w₁
    have hw₂ : w₂.under (𝓞 ℚ) ∉ S := by rwa [← heq_under w₂]
    let u₁ := w₂.under (𝓞 E₁)
    have hcoord := GlobalNumberFields.ideleFiniteCoord_ideleExtension (K := E₁) (L := E₂) w₂ a
    have hv := h w₂ hw₂
    rw [hcoord] at hv
    have hle := adicCompletionExtension_vle_iff_vle E₁ E₂ u₁ w₂ (u₁.ideleFiniteCoord a) 1
    have hge := adicCompletionExtension_vle_iff_vle E₁ E₂ u₁ w₂ 1 (u₁.ideleFiniteCoord a)
    rw [map_one] at hle hge
    rw [Valuation.vle_iff_le (Valued.v : Valuation (w₂.adicCompletion E₂) _),
      Valuation.vle_iff_le (Valued.v : Valuation (u₁.adicCompletion E₁) _), map_one, map_one] at hle
    rw [Valuation.vle_iff_le (Valued.v : Valuation (w₂.adicCompletion E₂) _),
      Valuation.vle_iff_le (Valued.v : Valuation (u₁.adicCompletion E₁) _), map_one, map_one] at hge
    exact le_antisymm (hle.mp hv.le) (hge.mp hv.ge)
  · let w₁ := w₂.under (𝓞 E₁)
    have hw₁ : w₁.under (𝓞 ℚ) ∉ S := by rwa [heq_under w₂]
    have _ : w₂.asIdeal.LiesOver w₁.asIdeal := ⟨rfl⟩
    have hcoord := GlobalNumberFields.ideleFiniteCoord_ideleExtension (K := E₁) (L := E₂) w₂ a
    have hv := h w₁ hw₁
    rw [hcoord]
    have hle := adicCompletionExtension_vle_iff_vle E₁ E₂ w₁ w₂ (w₁.ideleFiniteCoord a) 1
    have hge := adicCompletionExtension_vle_iff_vle E₁ E₂ w₁ w₂ 1 (w₁.ideleFiniteCoord a)
    rw [map_one] at hle hge
    rw [Valuation.vle_iff_le (Valued.v : Valuation (w₂.adicCompletion E₂) _),
      Valuation.vle_iff_le (Valued.v : Valuation (w₁.adicCompletion E₁) _), map_one, map_one] at hle
    rw [Valuation.vle_iff_le (Valued.v : Valuation (w₂.adicCompletion E₂) _),
      Valuation.vle_iff_le (Valued.v : Valuation (w₁.adicCompletion E₁) _), map_one, map_one] at hge
    exact le_antisymm (hle.mpr hv.le) (hge.mpr hv.ge)

private def sepEquivAlgClosureRat : SeparableClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
  AlgEquiv.ofBijective (IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ))
    ⟨(IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ)).injective,
      fun x ↦ ⟨⟨x, Algebra.IsSeparable.isSeparable ℚ x⟩, rfl⟩⟩

/-- Radical `(p ^ k)`-th root extraction inside `sRamifiedMaximalField` when local valuations away
from `ratModularRamifiedSet p N` are `(p ^ k)`-th powers. -/
theorem exists_radical_sepSRamified {p N : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    (hE : sepSRamifiedKer p N ≤ E.toIntermediateField.fixingSubgroup) (a : Eˣ)
    (ha_ur : ∀ w : HeightOneSpectrum (𝓞 E),
      w ∉ primesAbove (𝓞 ℚ) (𝓞 E) (ratModularRamifiedSet p N) →
      ∃ c : Eˣ, w.valuation E ((a : E) * (c : E) ^ p ^ k) = 1) :
    ∃ (L : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) (hEL : E ≤ L),
      sepSRamifiedKer p N ≤ L.toIntermediateField.fixingSubgroup ∧
      ∃ α : Lˣ, α ^ p ^ k =
        Units.map (IntermediateField.inclusion (E := E.toIntermediateField)
          (F := L.toIntermediateField) hEL) a := by
  let S₀ := ratModularRamifiedSet p N
  let ι := sepEquivAlgClosureRat.toAlgHom
  let Ebar := E.toIntermediateField.map ι
  let eE : E ≃ₐ[ℚ] Ebar :=
    { toFun := fun x ↦ ⟨ι x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨sepEquivAlgClosureRat.symm y.1, by
        obtain ⟨z, hz, hzy⟩ := y.2
        have h1 : sepEquivAlgClosureRat.symm y.1 = z :=
          sepEquivAlgClosureRat.injective (by simp [← hzy, ι])
        exact h1 ▸ hz⟩
      left_inv := fun x ↦ Subtype.ext (sepEquivAlgClosureRat.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (sepEquivAlgClosureRat.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ι x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add ι x.1 y.1)
      commutes' := fun q ↦ Subtype.ext (ι.commutes q) }
  have _ : FiniteDimensional ℚ Ebar := Module.Finite.equiv eE.toLinearEquiv
  have _ : IsGalois ℚ Ebar := IsGalois.of_algEquiv eE
  let _ : NumberField Ebar := NumberField.of_module_finite ℚ Ebar
  have hEbar_le : Ebar ≤ sRamifiedMaximalField ℚ S₀ :=
    (ker_le_fixingSubgroup_iff_map_le p N E.toIntermediateField).mp hE
  let Ecom : IntermediateField ℚ ↥(sRamifiedMaximalField ℚ S₀) :=
    Ebar.comap (sRamifiedMaximalField ℚ S₀).val
  let eEcom : Ebar ≃ₐ[ℚ] Ecom :=
    { toFun := fun z ↦ ⟨⟨z.1, hEbar_le z.2⟩, z.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have _ : FiniteDimensional ℚ Ecom := Module.Finite.equiv eEcom.toLinearEquiv
  obtain ⟨M₀_gen, hM₀_gen, hEM₀⟩ := exists_mem_sRamifiedGenSet
    (le_rfl : sRamifiedMaximalField ℚ S₀ ≤ _) Ecom
  have _ : FiniteDimensional ℚ M₀_gen := hM₀_gen.1
  let _ : NumberField M₀_gen := NumberField.of_module_finite ℚ M₀_gen
  have hEbar_le_M : Ebar ≤ M₀_gen := fun x hx ↦ hEM₀ ⟨⟨x, hEbar_le hx⟩, hx, rfl⟩
  let _ : Algebra Ebar M₀_gen := (inclusion hEbar_le_M).toRingHom.toAlgebra
  let _ : Algebra (𝓞 Ebar) (𝓞 M₀_gen) :=
    (RingOfIntegers.mapRingHom (algebraMap Ebar M₀_gen)).toAlgebra
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 Ebar) (𝓞 M₀_gen) := IsScalarTower.of_algebraMap_eq fun z ↦
    RingHom.congr_fun (ringHom_ringOfIntegers_rat_eq (algebraMap (𝓞 ℚ) (𝓞 M₀_gen))
      ((algebraMap (𝓞 Ebar) (𝓞 M₀_gen)).comp (algebraMap (𝓞 ℚ) (𝓞 Ebar)))) z
  have hEbar_gen : Ebar ∈ sRamifiedGenSet ℚ S₀ := by
    refine ⟨inferInstance, inferInstance, fun v hv w hwp hwlies ↦ ?_⟩
    have _ : w.IsPrime := hwp
    have _ : w.LiesOver v.asIdeal := hwlies
    have hw_ne : w ≠ ⊥ := fun hb ↦ v.ne_bot <|
      (Ideal.LiesOver.over (p := v.asIdeal) (P := w)).trans <| by
        rw [hb]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 Ebar))
    obtain ⟨Q, hQ⟩ := HeightOneSpectrum.under_surjective (𝓞 Ebar) (𝓞 M₀_gen) ⟨w, hwp, hw_ne⟩
    have _ : Q.asIdeal.LiesOver w := ⟨congrArg HeightOneSpectrum.asIdeal hQ.symm⟩
    have _ : Q.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans Q.asIdeal w v.asIdeal
    have heQ : Q.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
      (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := Q.asIdeal)).mpr
        (hM₀_gen.2.2 v hv Q.asIdeal Q.isPrime inferInstance)
    rw [Ideal.ramificationIdx_tower (R := 𝓞 ℚ) w Q.asIdeal] at heQ
    exact (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := w)).mp
      (Nat.eq_one_of_mul_eq_one_right heQ)
  let abar : Ebarˣ := Units.map eE.toAlgHom.toRingHom.toMonoidHom a
  have habar_ur : ∀ w : HeightOneSpectrum (𝓞 Ebar), w ∉ primesAbove (𝓞 ℚ) (𝓞 Ebar) S₀ →
      ∃ c : Ebarˣ, w.valuation Ebar ((abar : Ebar) * (c : Ebar) ^ p ^ k) = 1 := fun w hw ↦ by
    let wE : HeightOneSpectrum (𝓞 E) :=
      ⟨Ideal.comap (RingOfIntegers.mapRingHom eE.toAlgHom.toRingHom) w.asIdeal,
        Ideal.IsPrime.comap _, fun hb ↦ w.ne_bot <|
          (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
          let yE : 𝓞 E := RingOfIntegers.mapRingHom eE.symm.toAlgHom.toRingHom y
          have hyE : yE ∈
              Ideal.comap (RingOfIntegers.mapRingHom eE.toAlgHom.toRingHom) w.asIdeal := by
            rw [Ideal.mem_comap]
            have h1 : RingOfIntegers.mapRingHom eE.toAlgHom.toRingHom yE = y :=
              RingOfIntegers.ext (eE.apply_symm_apply y.1)
            rwa [h1]
          rw [hb, Ideal.mem_bot] at hyE
          have h1 : RingOfIntegers.mapRingHom eE.toAlgHom.toRingHom yE = y :=
            RingOfIntegers.ext (eE.apply_symm_apply y.1)
          rw [← h1, hyE, map_zero]⟩
    have hwE_not : wE ∉ primesAbove (𝓞 ℚ) (𝓞 E) S₀ := fun hmem ↦ hw <| by
      rw [mem_primesAbove_iff] at hmem ⊢
      have heq_u : wE.under (𝓞 ℚ) = w.under (𝓞 ℚ) := HeightOneSpectrum.ext <| Ideal.ext fun z ↦
        iff_of_eq <| congrArg (· ∈ w.asIdeal) <| RingHom.congr_fun
          (ringHom_ringOfIntegers_rat_eq
            ((RingOfIntegers.mapRingHom eE.toAlgHom.toRingHom).comp (algebraMap (𝓞 ℚ) (𝓞 E)))
            (algebraMap (𝓞 ℚ) (𝓞 Ebar))) z
      rwa [← heq_u]
    obtain ⟨cE, hcE⟩ := ha_ur wE hwE_not
    refine ⟨Units.map eE.toAlgHom.toRingHom.toMonoidHom cE, ?_⟩
    have hmap : eE ((a : E) * (cE : E) ^ p ^ k) =
        (abar : Ebar) * (Units.map eE.toAlgHom.toRingHom.toMonoidHom cE : Ebar) ^ p ^ k := by
      rw [map_mul, map_pow]
      rfl
    rw [← hmap]
    exact (valuation_eq_one_map_iff eE.toAlgHom.toRingHom wE w rfl _).mpr hcE
  obtain ⟨Mbar, hMbar_gen, hEMbar, αbar, hαbar⟩ :=
    exists_radical_sRamified hEbar_gen (abar : Ebar) habar_ur
  have _ : FiniteDimensional ℚ Mbar := hMbar_gen.1
  have _ : IsGalois ℚ Mbar := hMbar_gen.2.1
  let L_if : IntermediateField ℚ (SeparableClosure ℚ) :=
    Mbar.map sepEquivAlgClosureRat.symm.toAlgHom
  let eML : Mbar ≃ₐ[ℚ] L_if :=
    { toFun := fun x ↦ ⟨sepEquivAlgClosureRat.symm x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨sepEquivAlgClosureRat y.1, by
        obtain ⟨z, hz, hzy⟩ := y.2
        have h1 : sepEquivAlgClosureRat y.1 = z := by
          rw [← hzy]
          exact sepEquivAlgClosureRat.apply_symm_apply z
        exact h1 ▸ hz⟩
      left_inv := fun x ↦ Subtype.ext (sepEquivAlgClosureRat.apply_symm_apply x.1)
      right_inv := fun y ↦ Subtype.ext (sepEquivAlgClosureRat.symm_apply_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      commutes' := fun q ↦ Subtype.ext (sepEquivAlgClosureRat.symm.commutes q) }
  have _ : FiniteDimensional ℚ L_if := Module.Finite.equiv eML.toLinearEquiv
  have _ : IsGalois ℚ L_if := IsGalois.of_algEquiv eML
  let L : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    { toIntermediateField := L_if
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  have hEL : E ≤ L := fun x hx ↦
    ⟨ι x, hEMbar ⟨x, hx, rfl⟩, sepEquivAlgClosureRat.symm_apply_apply x⟩
  have hkerL : sepSRamifiedKer p N ≤ L.toIntermediateField.fixingSubgroup := by
    rw [ker_le_fixingSubgroup_iff_map_le]
    rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    change sepEquivAlgClosureRat (sepEquivAlgClosureRat.symm z) ∈ _
    rw [sepEquivAlgClosureRat.apply_symm_apply]
    exact le_sSup hMbar_gen hz
  have hα_ne : eML αbar ≠ 0 := fun h0 ↦ by
    have h1 : (αbar : AlgebraicClosure ℚ) = 0 := by
      have h2 : αbar = 0 := eML.injective (h0.trans (map_zero eML).symm)
      exact congrArg Subtype.val h2
    rw [h1, zero_pow (pow_ne_zero k hp.out.ne_zero)] at hαbar
    exact abar.ne_zero (Subtype.ext hαbar.symm)
  let αu : Lˣ := Units.mk0 (eML αbar) hα_ne
  refine ⟨L, hEL, hkerL, αu, Units.ext (Subtype.ext ?_)⟩
  apply sepEquivAlgClosureRat.injective
  change sepEquivAlgClosureRat ((sepEquivAlgClosureRat.symm αbar.1) ^ p ^ k) =
    sepEquivAlgClosureRat (a : SeparableClosure ℚ)
  rw [map_pow, sepEquivAlgClosureRat.apply_symm_apply, hαbar]
  rfl

section Q0Modules

/-- Every idele of `SeparableClosure ℚ` fixed by `sepSRamifiedKer p N` descends to a finite Galois
subextension `E` whose fixing subgroup contains `sepSRamifiedKer p N`. -/
theorem exists_ideleCoeffOf_ker_le (p N : ℕ)
    (x : FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ)) :
    ∃ (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)),
      sepSRamifiedKer p N ≤ E.toIntermediateField.fixingSubgroup ∧
      ∃ b : IdeleGroup (𝓞 E) E, ideleCoeffOf ℚ E (.ofMul b) = x.1 := by
  obtain ⟨E₁, b₁, hb₁⟩ := exists_ideleCoeffOf_eq x.1
  let V : Subgroup (TauCeti.AbsoluteGaloisGroup ℚ) :=
    sepSRamifiedKer p N ⊔ E₁.toIntermediateField.fixingSubgroup
  have _ : V.Normal := Subgroup.sup_normal (sepSRamifiedKer p N)
    E₁.toIntermediateField.fixingSubgroup
  let V_op : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ) :=
    ⟨V, Subgroup.isOpen_mono le_sup_right E₁.toIntermediateField.fixingSubgroup_isOpen⟩
  let F : IntermediateField ℚ (SeparableClosure ℚ) := fixedField V
  have hFE₁ : F ≤ E₁.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E₁.toIntermediateField]
    exact fun z hz ⟨g, hg⟩ ↦ hz ⟨g, (le_sup_right : E₁.toIntermediateField.fixingSubgroup ≤ V) hg⟩
  have _ : FiniteDimensional ℚ F :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hFE₁).toLinearMap
      (IntermediateField.inclusion hFE₁).injective
  have _ : IsGalois ℚ F := IsGalois.of_fixedField_normal_subgroup V
  let E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    { toIntermediateField := F
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  have hfixE : E.toIntermediateField.fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, V_op.isClosed⟩
  have hkerE : sepSRamifiedKer p N ≤ E.toIntermediateField.fixingSubgroup :=
    hfixE.symm ▸ le_sup_left
  have hxE : ∀ g ∈ E.toIntermediateField.fixingSubgroup, g • x.1 = x.1 := by
    have hle_stab : V ≤ MulAction.stabilizer (TauCeti.AbsoluteGaloisGroup ℚ) x.1 :=
      sup_le (fun k hk ↦ (FixedPoints.mem_addSubgroup _ _ _).mp x.2 ⟨k, hk⟩)
        (fun u hu ↦ hb₁ ▸ smul_ideleCoeffOf_of_mem_fixingSubgroup hu b₁)
    rw [hfixE]
    exact fun g hg ↦ hle_stab hg
  let _ : NumberField E.toIntermediateField := NumberField.of_module_finite ℚ E.toIntermediateField
  obtain ⟨b_add, hb_eq⟩ :=
    (mem_range_ideleCoeffOfIntermediateField_iff (E := E.toIntermediateField)).mpr hxE
  rw [ideleCoeffOfIntermediateField_coe] at hb_eq
  exact ⟨E, hkerE, b_add.toMul, hb_eq⟩

private theorem ideleTransition_eq_ideleExtension
    {E₁ E₂ : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)} (h : E₁ ≤ E₂)
    (a : IdeleGroup (𝓞 E₁) E₁) :
    let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ideleTransition ℚ E₁ E₂ h a = GlobalNumberFields.ideleExtension E₁ E₂ a := by
  let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact Units.ext ((coe_ideleTransition h a).trans
    ((adeleTransition_apply h a).trans (GlobalNumberFields.coe_ideleExtension E₁ E₂ a).symm))

/-- Short exact sequence `0 → (ℚˢˣ)^{K₀} → (I_{ℚˢ})^{K₀} → (C_{ℚˢ})^{K₀} → 0` over the
`S`-ramified Galois quotient. -/
@[expose] def q0PrincipalShortExact (p N : ℕ) :
    DiscreteShortExact (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (TauCeti.UnitsCoeff ℚ))
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ))
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)) where
  incl :=
    { toFun := fun u ↦ ⟨principalIdele ℚ u.1, (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦ by
        change k.1 • principalIdele ℚ u.1 = principalIdele ℚ u.1
        rw [← map_smul]
        exact congrArg (principalIdele ℚ) ((FixedPoints.mem_addSubgroup _ _ _).mp u.2 k)⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
  proj :=
    { toFun := fun x ↦ ⟨ideleClassMk ℚ x.1, (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦ by
        change k.1 • ideleClassMk ℚ x.1 = ideleClassMk ℚ x.1
        rw [← map_smul]
        exact congrArg (ideleClassMk ℚ) ((FixedPoints.mem_addSubgroup _ _ _).mp x.2 k)⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
  incl_equivariant := fun q u ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Subtype.ext (map_smul (principalIdele ℚ) g u.1)
  proj_equivariant := fun q x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Subtype.ext (map_smul (ideleClassMk ℚ) g x.1)
  incl_injective := fun a b h ↦ Subtype.ext (principalIdele_injective (congrArg Subtype.val h))
  proj_surjective := fun c ↦ by
    obtain ⟨x, hx_fix, hx_mk⟩ := exists_ideleClassMk_eq_of_isClosed (sepSRamifiedKer p N)
      (isClosed_sepSRamifiedKer p N) fun v hv ↦
        (FixedPoints.mem_addSubgroup _ _ _).mp c.2 ⟨v, hv⟩
    exact ⟨⟨x, (FixedPoints.mem_addSubgroup _ _ _).mpr fun v ↦ hx_fix v v.2⟩,
      Subtype.ext hx_mk⟩
  exact := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ ↦ Subtype.ext <| by
      have hxu : principalIdele ℚ u.1 = x.1 := congrArg Subtype.val hu
      change ideleClassMk ℚ x.1 = 0
      rw [← hxu]
      exact ideleClassMk_eq_zero_iff.mpr ⟨u.1, rfl⟩⟩
    obtain ⟨u, hu⟩ := ideleClassMk_eq_zero_iff.mp (congrArg Subtype.val hx)
    refine ⟨⟨u, (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦ principalIdele_injective ?_⟩,
      Subtype.ext hu⟩
    change principalIdele ℚ (k.1 • u) = principalIdele ℚ u
    rw [map_smul, hu]
    exact (FixedPoints.mem_addSubgroup _ _ _).mp x.2 k

/-- Additive subgroup of `S`-ideles inside `(I_{ℚˢ})^{K₀}`. -/
def q0SIdelesAddSubgroup (p N : ℕ) :
    AddSubgroup (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ)) where
  carrier := {x | ∃ (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)),
    sepSRamifiedKer p N ≤ E.toIntermediateField.fixingSubgroup ∧
    ∃ a : GlobalNumberFields.sIdeles (K := ℚ) E (ratModularRamifiedSet p N),
      ideleCoeffOf ℚ E (.ofMul a.1) = x.1}
  zero_mem' := ⟨⊥, fun _ _ ⟨_, hz⟩ ↦ by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact AlgEquiv.commutes _ q, 1, by simp⟩
  add_mem' := by
    rintro x₁ x₂ ⟨E₁, hE₁, a₁, ha₁⟩ ⟨E₂, hE₂, a₂, ha₂⟩
    let E := E₁ ⊔ E₂
    have hE : sepSRamifiedKer p N ≤ E.toIntermediateField.fixingSubgroup := by
      change sepSRamifiedKer p N ≤
        (E₁.toIntermediateField ⊔ E₂.toIntermediateField).fixingSubgroup
      rw [IntermediateField.fixingSubgroup_sup]
      exact le_inf hE₁ hE₂
    have h1 : ideleTransition ℚ E₁ E le_sup_left a₁.1 ∈
        GlobalNumberFields.sIdeles (K := ℚ) E (ratModularRamifiedSet p N) := by
      let _ := (IntermediateField.inclusion
        (le_sup_left : E₁.toIntermediateField ≤ E.toIntermediateField)).toRingHom.toAlgebra
      have heq : ideleTransition ℚ E₁ E le_sup_left a₁.1 =
          GlobalNumberFields.ideleExtension E₁ E a₁.1 :=
        ideleTransition_eq_ideleExtension _ a₁.1
      rw [heq]
      exact (ideleExtension_mem_sIdeles_iff _ a₁.1).mpr a₁.2
    have h2 : ideleTransition ℚ E₂ E le_sup_right a₂.1 ∈
        GlobalNumberFields.sIdeles (K := ℚ) E (ratModularRamifiedSet p N) := by
      let _ := (IntermediateField.inclusion
        (le_sup_right : E₂.toIntermediateField ≤ E.toIntermediateField)).toRingHom.toAlgebra
      have heq : ideleTransition ℚ E₂ E le_sup_right a₂.1 =
          GlobalNumberFields.ideleExtension E₂ E a₂.1 :=
        ideleTransition_eq_ideleExtension _ a₂.1
      rw [heq]
      exact (ideleExtension_mem_sIdeles_iff _ a₂.1).mpr a₂.2
    refine ⟨E, hE, ⟨_, mul_mem h1 h2⟩, ?_⟩
    change ideleCoeffOf ℚ E (.ofMul (_ * _)) = x₁.1 + x₂.1
    rw [ofMul_mul, map_add, ideleCoeffOf_ideleTransition,
      ideleCoeffOf_ideleTransition, ha₁, ha₂]
  neg_mem' := by
    rintro x ⟨E, hE, a, ha⟩
    refine ⟨E, hE, a⁻¹, ?_⟩
    change ideleCoeffOf ℚ E (.ofMul (a.1⁻¹)) = -x.1
    rw [eq_neg_iff_add_eq_zero, ← ha, ← map_add, ← ofMul_mul, inv_mul_cancel,
      ofMul_one, map_zero]

/-- `Q₀`-stability of `q0SIdelesAddSubgroup p N`. -/
theorem smul_mem_q0SIdelesAddSubgroup (p N : ℕ)
    (q : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
    (x : FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ))
    (hx : x ∈ q0SIdelesAddSubgroup p N) :
    q • x ∈ q0SIdelesAddSubgroup p N := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨E, hE, a, ha⟩ := hx
  let σ : E ≃ₐ[ℚ] E := g.restrictNormal E
  refine ⟨E, hE, σ • a, ?_⟩
  change ideleCoeffOf ℚ E (.ofMul (σ • a).1) = g • x.1
  rw [GlobalNumberFields.coe_smul_sIdeles, ← ha, smul_ideleCoeffOf]
  exact congrArg (fun u ↦ ideleCoeffOf ℚ E (.ofMul u))
    (Units.ext (GlobalNumberFields.coe_idele_smul σ a.1))

/-- Continuous Galois action on the `S`-idele submodule `q0SIdelesAddSubgroup p N`. -/
instance instDistribMulActionQ0SIdeles (p N : ℕ) :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0SIdelesAddSubgroup p N) :=
  (q0SIdelesAddSubgroup p N).restrictDistribMulAction (smul_mem_q0SIdelesAddSubgroup p N)

/-- Continuity of the Galois action on `q0SIdelesAddSubgroup p N`. -/
instance instContinuousSMulQ0SIdeles (p N : ℕ) :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0SIdelesAddSubgroup p N) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
  exact Subgroup.isOpen_mono (fun q hq ↦ Subtype.ext hq) (stabilizer_isOpen _ x.1)

/-- For any finite subextension `F` with `sepSRamifiedKer p N ≤ F.fixingSubgroup`, an idele of `F`
defines an element of `q0SIdelesAddSubgroup p N` if and only if it belongs to `sIdeles F S₀`. -/
theorem ideleCoeffOfIntermediateField_mem_q0SIdeles_iff (p N : ℕ)
    (F : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField F]
    (hF : sepSRamifiedKer p N ≤ F.fixingSubgroup) (b : IdeleGroup (𝓞 F) F) :
    (⟨ideleCoeffOfIntermediateField ℚ F (.ofMul b),
      (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦
        smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hF k.2) b⟩ :
        FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ)) ∈
      q0SIdelesAddSubgroup p N ↔
      b ∈ GlobalNumberFields.sIdeles (K := ℚ) F (ratModularRamifiedSet p N) := by
  let M : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    FiniteGaloisIntermediateField.normalClosure ℚ F
  have hFM : F ≤ M.toIntermediateField := FiniteGaloisIntermediateField.le_normalClosure ℚ F
  have hkerM : sepSRamifiedKer p N ≤ M.toIntermediateField.fixingSubgroup := by
    rw [FiniteGaloisIntermediateField.normalClosure_toIntermediateField,
      IntermediateField.fixingSubgroup_normalClosure]
    exact Subgroup.normal_le_normalCore.mpr hF
  let _ := (IntermediateField.inclusion hFM).toRingHom.toAlgebra
  refine ⟨fun ⟨E, _, a, ha⟩ ↦ ?_, fun hb ↦ ⟨M, hkerM,
    ⟨GlobalNumberFields.ideleExtension F M b, (ideleExtension_mem_sIdeles_iff _ b).mpr hb⟩,
    ideleCoeffOf_ideleExtension M hFM b⟩⟩
  let K := M ⊔ E
  have h1 : ideleCoeffOf ℚ K (.ofMul (ideleTransition ℚ E K le_sup_right a.1)) =
      ideleCoeffOf ℚ K (.ofMul (ideleTransition ℚ M K le_sup_left
        (GlobalNumberFields.ideleExtension F M b))) := by
    rw [ideleCoeffOf_ideleTransition, ideleCoeffOf_ideleTransition, ha,
      ideleCoeffOf_ideleExtension M hFM b]
  have heq := Additive.ofMul.injective (ideleCoeffOf_injective K h1)
  have hsK : ideleTransition ℚ E K le_sup_right a.1 ∈
      GlobalNumberFields.sIdeles (K := ℚ) K (ratModularRamifiedSet p N) := by
    let _ := (IntermediateField.inclusion
      (le_sup_right : E.toIntermediateField ≤ K.toIntermediateField)).toRingHom.toAlgebra
    have heqE : ideleTransition ℚ E K le_sup_right a.1 =
        GlobalNumberFields.ideleExtension E K a.1 :=
      ideleTransition_eq_ideleExtension _ a.1
    rw [heqE]
    exact (ideleExtension_mem_sIdeles_iff _ a.1).mpr a.2
  rw [heq] at hsK
  have hsM : GlobalNumberFields.ideleExtension F M b ∈
      GlobalNumberFields.sIdeles (K := ℚ) M (ratModularRamifiedSet p N) := by
    let _ := (IntermediateField.inclusion
      (le_sup_left : M.toIntermediateField ≤ K.toIntermediateField)).toRingHom.toAlgebra
    have heqM : ideleTransition ℚ M K le_sup_left (GlobalNumberFields.ideleExtension F M b) =
        GlobalNumberFields.ideleExtension M K (GlobalNumberFields.ideleExtension F M b) :=
      ideleTransition_eq_ideleExtension (le_sup_left : M ≤ K) _
    rw [heqM] at hsK
    exact (ideleExtension_mem_sIdeles_iff _ _).mp hsK
  exact (ideleExtension_mem_sIdeles_iff _ b).mp hsM

/-- Additive subgroup of `S`-units inside `(ℚˢˣ)^{K₀}`. -/
def q0SUnitsAddSubgroup (p N : ℕ) :
    AddSubgroup (FixedPoints.addSubgroup (sepSRamifiedKer p N) (TauCeti.UnitsCoeff ℚ)) :=
  (q0SIdelesAddSubgroup p N).comap (q0PrincipalShortExact p N).incl

/-- `Q₀`-stability of `q0SUnitsAddSubgroup p N`. -/
theorem smul_mem_q0SUnitsAddSubgroup (p N : ℕ)
    (q : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
    (u : FixedPoints.addSubgroup (sepSRamifiedKer p N) (TauCeti.UnitsCoeff ℚ))
    (hu : u ∈ q0SUnitsAddSubgroup p N) :
    q • u ∈ q0SUnitsAddSubgroup p N := by
  change (q0PrincipalShortExact p N).incl (q • u) ∈ q0SIdelesAddSubgroup p N
  rw [(q0PrincipalShortExact p N).incl_equivariant]
  exact smul_mem_q0SIdelesAddSubgroup p N q _ hu

/-- Galois action on the `S`-unit submodule `q0SUnitsAddSubgroup p N`. -/
instance instDistribMulActionQ0SUnits (p N : ℕ) :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0SUnitsAddSubgroup p N) :=
  (q0SUnitsAddSubgroup p N).restrictDistribMulAction (smul_mem_q0SUnitsAddSubgroup p N)

/-- Continuity of the Galois action on `q0SUnitsAddSubgroup p N`. -/
instance instContinuousSMulQ0SUnits (p N : ℕ) :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0SUnitsAddSubgroup p N) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun u ↦ ?_
  exact Subgroup.isOpen_mono (fun q hq ↦ Subtype.ext hq) (stabilizer_isOpen _ u.1)

/-- Image subgroup of `q0SIdelesAddSubgroup p N` inside `(C_{ℚˢ})^{K₀}`. -/
def q0IdeleImAddSubgroup (p N : ℕ) :
    AddSubgroup (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)) :=
  (q0SIdelesAddSubgroup p N).map (q0PrincipalShortExact p N).proj

/-- `Q₀`-stability of `q0IdeleImAddSubgroup p N`. -/
theorem smul_mem_q0IdeleImAddSubgroup (p N : ℕ)
    (q : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
    (c : FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ))
    (hc : c ∈ q0IdeleImAddSubgroup p N) :
    q • c ∈ q0IdeleImAddSubgroup p N := by
  obtain ⟨x, hx, rfl⟩ := hc
  exact ⟨q • x, smul_mem_q0SIdelesAddSubgroup p N q x hx,
    (q0PrincipalShortExact p N).proj_equivariant q x⟩

/-- Galois action on the `S`-idele class image `q0IdeleImAddSubgroup p N`. -/
instance instDistribMulActionQ0IdeleIm (p N : ℕ) :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0IdeleImAddSubgroup p N) :=
  (q0IdeleImAddSubgroup p N).restrictDistribMulAction (smul_mem_q0IdeleImAddSubgroup p N)

/-- Continuity of the Galois action on `q0IdeleImAddSubgroup p N`. -/
instance instContinuousSMulQ0IdeleIm (p N : ℕ) :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0IdeleImAddSubgroup p N) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun c ↦ ?_
  exact Subgroup.isOpen_mono (fun q hq ↦ Subtype.ext hq) (stabilizer_isOpen _ c.1)

/-- Short exact sequence `0 → Q0SUnits → Q0SIdeles → Q0IdeleIm → 0`. -/
def q0SIdeleShortExact (p N : ℕ) :
    DiscreteShortExact (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0SUnitsAddSubgroup p N) (q0SIdelesAddSubgroup p N) (q0IdeleImAddSubgroup p N) where
  incl :=
    { toFun := fun u ↦ ⟨(q0PrincipalShortExact p N).incl u.1, u.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
  proj :=
    { toFun := fun x ↦ ⟨(q0PrincipalShortExact p N).proj x.1, ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
  incl_equivariant := fun q u ↦ Subtype.ext ((q0PrincipalShortExact p N).incl_equivariant q u.1)
  proj_equivariant := fun q x ↦ Subtype.ext ((q0PrincipalShortExact p N).proj_equivariant q x.1)
  incl_injective := fun a b h ↦ Subtype.ext
    ((q0PrincipalShortExact p N).incl_injective (congrArg Subtype.val h))
  proj_surjective := fun c ↦ by
    obtain ⟨x, hx, hxc⟩ := c.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxc⟩
  exact := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ ↦ Subtype.ext <|
      ((q0PrincipalShortExact p N).exact x.1).mpr ⟨u.1, congrArg Subtype.val hu⟩⟩
    obtain ⟨u, hu⟩ := ((q0PrincipalShortExact p N).exact x.1).mp (congrArg Subtype.val hx)
    have hu_mem : u ∈ q0SUnitsAddSubgroup p N := by
      change (q0PrincipalShortExact p N).incl u ∈ q0SIdelesAddSubgroup p N
      rw [hu]
      exact x.2
    exact ⟨⟨u, hu_mem⟩, Subtype.ext hu⟩

/-- Surjectivity of multiplication by `p` on `q0SUnitsAddSubgroup p N`. -/
theorem surjective_nsmul_q0SUnits (p N : ℕ) [hp : Fact p.Prime] :
    Surjective (nsmulAddMonoidHom p : q0SUnitsAddSubgroup p N →+ q0SUnitsAddSubgroup p N) :=
    fun u ↦ by
  obtain ⟨E, hE, a_id, ha_id⟩ := u.2
  have hu_fixE : ∀ g ∈ E.toIntermediateField.fixingSubgroup, g • u.1.1 = u.1.1 := fun g hg ↦
    principalIdele_injective <| by
      rw [map_smul]
      change g • ((q0PrincipalShortExact p N).incl u.1).1 = ((q0PrincipalShortExact p N).incl u.1).1
      rw [← ha_id]
      exact smul_ideleCoeffOf_of_mem_fixingSubgroup hg a_id.1
  have hu_memE : (u.1.1.toMul : SeparableClosure ℚ) ∈ E.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E.toIntermediateField]
    intro ⟨g, hg⟩
    exact congrArg (fun z : TauCeti.UnitsCoeff ℚ ↦ (z.toMul : SeparableClosure ℚ)) (hu_fixE g hg)
  have hu_ne : (⟨(u.1.1.toMul : SeparableClosure ℚ), hu_memE⟩ : E) ≠ 0 :=
    fun h0 ↦ u.1.1.toMul.ne_zero (congrArg Subtype.val h0)
  let uE : Eˣ := Units.mk0 ⟨(u.1.1.toMul : SeparableClosure ℚ), hu_memE⟩ hu_ne
  have huE_map : Additive.ofMul (Units.map (algebraMap E (SeparableClosure ℚ)).toMonoidHom uE) =
      u.1.1 := Additive.toMul.injective (Units.ext rfl)
  have huE_id : IdeleGroup.unitEmbedding (𝓞 E) E uE = a_id.1 := by
    apply Additive.ofMul.injective
    apply ideleCoeffOf_injective E
    have h1 : principalIdele ℚ
        (.ofMul (Units.map (algebraMap E (SeparableClosure ℚ)).toMonoidHom uE)) =
        ideleCoeffOf ℚ E (.ofMul (IdeleGroup.unitEmbedding (𝓞 E) E uE)) := by
      rw [principalIdele_ofMul_map_algebraMap, ideleCoeffOfIntermediateField_coe]
    rw [huE_map] at h1
    exact h1.symm.trans ha_id.symm
  have huE_unit : uE ∈ (primesAbove (𝓞 ℚ) (𝓞 E) (ratModularRamifiedSet p N)).unit E :=
    (GlobalNumberFields.unitEmbedding_mem_sIdeles_iff (ratModularRamifiedSet p N) uE).mp
      (huE_id ▸ a_id.2)
  obtain ⟨L, hEL, hkerL, α, hα_pow1⟩ := exists_radical_sepSRamified (k := 1) E hE uE fun w hw ↦
    ⟨1, by
      rw [Units.val_one, one_pow, mul_one]
      exact (Set.mem_unit_iff _ E).mp huE_unit w hw⟩
  rw [pow_one] at hα_pow1
  have hα_unit : α ∈ (primesAbove (𝓞 ℚ) (𝓞 L) (ratModularRamifiedSet p N)).unit L := by
    rw [Set.mem_unit_iff]
    intro w hw
    have hαp_s : IdeleGroup.unitEmbedding (𝓞 L) L (α ^ p) ∈
        GlobalNumberFields.sIdeles (K := ℚ) L (ratModularRamifiedSet p N) := by
      rw [hα_pow1]
      rw [← ideleTransition_unitEmbedding hEL uE]
      let _ := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
      rw [ideleTransition_eq_ideleExtension hEL]
      exact (ideleExtension_mem_sIdeles_iff _ _).mpr (huE_id ▸ a_id.2)
    have hαp_u :=
      (GlobalNumberFields.unitEmbedding_mem_sIdeles_iff (ratModularRamifiedSet p N) (α ^ p)).mp
        hαp_s
    have hval_pow : (w.valuation L (α : L)) ^ p = 1 := by
      rw [← map_pow]
      exact (Set.mem_unit_iff _ L).mp hαp_u w hw
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact (pow_lt_one₀ zero_le hlt hp.out.ne_zero).ne hval_pow
    · exact (one_lt_pow₀ hgt hp.out.ne_zero).ne' hval_pow
  let v_sep : TauCeti.UnitsCoeff ℚ :=
    Additive.ofMul (Units.map (algebraMap L (SeparableClosure ℚ)).toMonoidHom α)
  have hv_fix : v_sep ∈ FixedPoints.addSubgroup (sepSRamifiedKer p N) (TauCeti.UnitsCoeff ℚ) :=
    (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦ Additive.toMul.injective <| Units.ext <| by
      change k.1 (α : SeparableClosure ℚ) = (α : SeparableClosure ℚ)
      exact hkerL k.2 ⟨(α : L), (α : L).2⟩
  have hv_mem : (⟨v_sep, hv_fix⟩ : FixedPoints.addSubgroup _ _) ∈ q0SUnitsAddSubgroup p N := by
    refine ⟨L, hkerL, ⟨IdeleGroup.unitEmbedding (𝓞 L) L α,
      (GlobalNumberFields.unitEmbedding_mem_sIdeles_iff _ α).mpr hα_unit⟩, ?_⟩
    rw [← ideleCoeffOfIntermediateField_coe, ← principalIdele_ofMul_map_algebraMap]
    rfl
  refine ⟨⟨⟨v_sep, hv_fix⟩, hv_mem⟩, Subtype.ext (Subtype.ext (Additive.toMul.injective ?_))⟩
  change (Units.map (algebraMap L (SeparableClosure ℚ)).toMonoidHom α) ^ p = u.1.1.toMul
  rw [← huE_map, toMul_ofMul, ← map_pow, hα_pow1]
  exact Units.ext rfl

/-- Kernel subgroup of `p`-th roots of unity inside `q0SUnitsAddSubgroup p N`. -/
def q0RootsAddSubgroup (p N : ℕ) : AddSubgroup (q0SUnitsAddSubgroup p N) :=
  (nsmulAddMonoidHom p : q0SUnitsAddSubgroup p N →+ q0SUnitsAddSubgroup p N).ker

/-- `Q₀`-stability of `q0RootsAddSubgroup p N`. -/
theorem smul_mem_q0RootsAddSubgroup (p N : ℕ)
    (q : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
    (x : q0SUnitsAddSubgroup p N) (hx : x ∈ q0RootsAddSubgroup p N) :
    q • x ∈ q0RootsAddSubgroup p N := by
  change p • (q • x) = 0
  rw [smul_comm, show p • x = 0 from hx, smul_zero]

/-- Galois action on the `p`-th roots submodule `q0RootsAddSubgroup p N`. -/
instance instDistribMulActionQ0Roots (p N : ℕ) :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0RootsAddSubgroup p N) :=
  (q0RootsAddSubgroup p N).restrictDistribMulAction (smul_mem_q0RootsAddSubgroup p N)

/-- Continuity of the Galois action on `q0RootsAddSubgroup p N`. -/
instance instContinuousSMulQ0Roots (p N : ℕ) :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0RootsAddSubgroup p N) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ ?_
  exact Subgroup.isOpen_mono (fun q hq ↦ Subtype.ext hq) (stabilizer_isOpen _ x.1)

/-- Kummer short exact sequence `0 → μ_p → Q0SUnits →[· • p] Q0SUnits → 0` over `Q₀`. -/
def q0KummerShortExact (p N : ℕ) [Fact p.Prime] :
    DiscreteShortExact (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0RootsAddSubgroup p N) (q0SUnitsAddSubgroup p N) (q0SUnitsAddSubgroup p N) where
  incl := (q0RootsAddSubgroup p N).subtype
  proj := nsmulAddMonoidHom p
  incl_equivariant := fun _ _ ↦ rfl
  proj_equivariant := fun q x ↦ smul_comm p q x
  incl_injective := Subtype.val_injective
  proj_surjective := surjective_nsmul_q0SUnits p N
  exact := fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

/-- Inclusion map of `q0KummerShortExact`. -/
theorem q0KummerShortExact_incl (p N : ℕ) [Fact p.Prime] :
    (q0KummerShortExact p N).incl = (q0RootsAddSubgroup p N).subtype :=
  (rfl)

/-- Projection map of `q0KummerShortExact`. -/
theorem q0KummerShortExact_proj (p N : ℕ) [Fact p.Prime] :
    (q0KummerShortExact p N).proj = nsmulAddMonoidHom p :=
  (rfl)

/-- Galois action on the `S`-idele class quotient module. -/
instance instDistribMulActionQ0ClassQuot (p N : ℕ) :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ) ⧸
        q0IdeleImAddSubgroup p N) :=
  (q0IdeleImAddSubgroup p N).quotientDistribMulAction (smul_mem_q0IdeleImAddSubgroup p N)

/-- Continuity of the Galois action on the `S`-idele class quotient module. -/
instance instContinuousSMulQ0ClassQuot (p N : ℕ) :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ) ⧸
        q0IdeleImAddSubgroup p N) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun z ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine Subgroup.isOpen_mono (fun q hq ↦ ?_) (stabilizer_isOpen _ c)
  exact ((q0IdeleImAddSubgroup p N).quotientDistribMulAction_smul_mk
    (smul_mem_q0IdeleImAddSubgroup p N) q c).trans (congrArg QuotientAddGroup.mk hq)

/-- Short exact sequence `0 → Q0IdeleIm → Q0IdeleClass → Q0IdeleClass ⧸ Q0IdeleIm → 0` over `Q₀`. -/
def q0ClassQuotShortExact (p N : ℕ) :
    DiscreteShortExact (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
      (q0IdeleImAddSubgroup p N)
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ))
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ) ⧸
        q0IdeleImAddSubgroup p N) :=
  DiscreteShortExact.ofAddSubgroup (q0IdeleImAddSubgroup p N) (smul_mem_q0IdeleImAddSubgroup p N)

/-- Underlying unit coordinate of `q0SIdeleShortExact.incl`. -/
theorem coe_q0SIdeleShortExact_incl (p N : ℕ) (u : q0SUnitsAddSubgroup p N) :
    ((q0SIdeleShortExact p N).incl u).1 = (q0PrincipalShortExact p N).incl u.1 :=
  (rfl)

/-- Underlying idele-class coordinate of `q0SIdeleShortExact.proj`. -/
theorem coe_q0SIdeleShortExact_proj (p N : ℕ) (x : q0SIdelesAddSubgroup p N) :
    ((q0SIdeleShortExact p N).proj x).1 = (q0PrincipalShortExact p N).proj x.1 :=
  (rfl)

/-- Inclusion map of `q0ClassQuotShortExact`. -/
theorem q0ClassQuotShortExact_incl (p N : ℕ) :
    (q0ClassQuotShortExact p N).incl = (q0IdeleImAddSubgroup p N).subtype :=
  DiscreteShortExact.ofAddSubgroup_incl (q0IdeleImAddSubgroup p N)
    (smul_mem_q0IdeleImAddSubgroup p N)

/-- Underlying idele-class coordinate of `q0ClassQuotShortExact.incl ∘ q0SIdeleShortExact.proj`. -/
theorem coe_q0ClassQuot_incl_q0SIdele_proj (p N : ℕ) (x : q0SIdelesAddSubgroup p N) :
    ((q0ClassQuotShortExact p N).incl ((q0SIdeleShortExact p N).proj x)).1 =
      ideleClassMk ℚ x.1.1 := by
  rw [q0ClassQuotShortExact_incl]
  rfl

/-- Every element of the residual idele-class quotient is annihilated by an integer coprime to
  `p`. -/
theorem exists_coprime_nsmul_q0ClassQuot_eq_zero (p N : ℕ) [hp : Fact p.Prime]
    (z : FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ) ⧸
      q0IdeleImAddSubgroup p N) :
    ∃ m : ℕ, m.Coprime p ∧ m • z = 0 := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x, hx_mk⟩ := (q0PrincipalShortExact p N).proj_surjective c
  obtain ⟨E, hE, b, hb⟩ := exists_ideleCoeffOf_ker_le p N x
  let h_card := Fintype.card (ClassGroup (𝓞 E))
  have hh_pos : 0 < h_card := Fintype.card_pos
  obtain ⟨k, m, hm_ndvd, hhm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hh_pos.ne' p hp.out.ne_one
  have hm_cop : m.Coprime p := (hp.out.coprime_iff_not_dvd.mpr hm_ndvd).symm
  have hcls : FiniteAdeleRing.toClassGroup (𝓞 E) E
      (IdeleGroup.toFiniteIdele (𝓞 E) E (b ^ h_card)) ∈
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' (∅ : Set (HeightOneSpectrum (𝓞 E)))) := by
    rw [Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot, map_pow, map_pow]
    exact pow_card_eq_one
  obtain ⟨a₀, ha₀⟩ := (FiniteAdeleRing.toClassGroup_mem_closure_iff _).mp hcls
  let a : Eˣ := a₀⁻¹
  have ha_ur : ∀ w : HeightOneSpectrum (𝓞 E),
      w ∉ primesAbove (𝓞 ℚ) (𝓞 E) (ratModularRamifiedSet p N) →
      ∃ c_w : Eˣ, w.valuation E ((a : E) * (c_w : E) ^ p ^ k) = 1 := fun w _ ↦ by
    obtain ⟨π, hπ⟩ := w.intValuation_exists_uniformizer
    have hπ0 : algebraMap (𝓞 E) E π ≠ 0 := by
      intro h0
      have hπz : π = 0 := Subtype.ext h0
      rw [hπz, map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    let u_w : Eˣ := Units.mk0 (algebraMap (𝓞 E) E π) hπ0
    have hu_val : w.valuation E (u_w : E) = WithZero.exp (-1 : ℤ) := by
      change w.valuation E (algebraMap (𝓞 E) E π) = _
      rw [w.valuation_of_algebraMap, hπ]
    have hcoord_ne : Valued.v ((w.ideleFiniteCoord (b ^ m) : w.adicCompletion E)) ≠ 0 :=
      (Valuation.ne_zero_iff Valued.v).mpr (Units.ne_zero _)
    let d_w : ℤ := WithZero.log (Valued.v ((w.ideleFiniteCoord (b ^ m) : w.adicCompletion E)))
    have hcoord_exp : Valued.v ((w.ideleFiniteCoord (b ^ m) : w.adicCompletion E)) =
        WithZero.exp d_w := (WithZero.exp_log hcoord_ne).symm
    have hprod1 : Valued.v (w.ideleFiniteCoord
        (b ^ h_card * IdeleGroup.unitEmbedding (𝓞 E) E a₀) : w.adicCompletion E) = 1 := by
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele, map_mul,
        IdeleGroup.toFiniteIdele_unitEmbedding]
      exact ha₀ w (Set.notMem_empty w)
    have hbm_pow : b ^ h_card = (b ^ m) ^ (p ^ k) := by rw [hhm, mul_comm, pow_mul]
    have hunit_coord : Valued.v (w.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 E) E a₀) :
        w.adicCompletion E) = w.valuation E (a₀ : E) := by
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele,
        IdeleGroup.toFiniteIdele_unitEmbedding, FiniteAdeleRing.unitEmbedding_apply,
        FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    rw [hbm_pow, map_mul, map_pow, Units.val_mul, map_mul, Units.val_pow_eq_pow_val,
      map_pow, hcoord_exp, hunit_coord] at hprod1
    refine ⟨u_w ^ d_w, ?_⟩
    have ha_val : w.valuation E (a : E) = (WithZero.exp d_w) ^ (p ^ k) := by
      change w.valuation E ((a₀⁻¹ : Eˣ) : E) = _
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_eq_of_mul_eq_one_left hprod1
    have hinv_exp : (WithZero.exp (-1 : ℤ)) ^ d_w = (WithZero.exp d_w)⁻¹ := by
      rw [← WithZero.exp_zsmul, smul_neg, zsmul_one, Int.cast_id, WithZero.exp_neg]
    rw [map_mul, map_pow, Units.val_zpow_eq_zpow_val, map_zpow₀, hu_val, hinv_exp,
      inv_pow, ha_val]
    exact mul_inv_cancel₀ (pow_ne_zero _ WithZero.exp_ne_zero)
  obtain ⟨L, hEL, hkerL, α, hα⟩ := exists_radical_sepSRamified (k := k) E hE a ha_ur
  let y_L : IdeleGroup (𝓞 L) L :=
    ideleTransition ℚ E L hEL (b ^ m) * IdeleGroup.unitEmbedding (𝓞 L) L α⁻¹
  have hy_pow : y_L ^ p ^ k =
      ideleTransition ℚ E L hEL (b ^ h_card * IdeleGroup.unitEmbedding (𝓞 E) E a₀) := by
    have ha₀_inv : (α⁻¹) ^ p ^ k =
        Units.map (IntermediateField.inclusion hEL) a₀ := by
      rw [inv_pow, hα, ← map_inv]
      change (Units.map _ a)⁻¹ = _
      rw [← map_inv, inv_inv]
    rw [mul_pow, ← map_pow (ideleTransition ℚ E L hEL), ← pow_mul, mul_comm m, ← hhm,
      ← map_pow (IdeleGroup.unitEmbedding (𝓞 L) L), ha₀_inv,
      ← ideleTransition_unitEmbedding hEL a₀, map_mul]
  have hy_empty : y_L ∈ GlobalNumberFields.sIdeles (K := ℚ) L ∅ := by
    rw [GlobalNumberFields.mem_sIdeles_iff]
    intro w _
    have hb_empty : b ^ h_card * IdeleGroup.unitEmbedding (𝓞 E) E a₀ ∈
        GlobalNumberFields.sIdeles (K := ℚ) E ∅ := by
      rw [GlobalNumberFields.mem_sIdeles_iff]
      intro v _
      have hv := ha₀ v (Set.notMem_empty v)
      rwa [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele, map_mul,
        IdeleGroup.toFiniteIdele_unitEmbedding]
    have hyp_empty : y_L ^ p ^ k ∈ GlobalNumberFields.sIdeles (K := ℚ) L ∅ := by
      rw [hy_pow]
      let _ := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
      have heq : ideleTransition ℚ E L hEL (b ^ h_card * IdeleGroup.unitEmbedding (𝓞 E) E a₀) =
          GlobalNumberFields.ideleExtension E L
            (b ^ h_card * IdeleGroup.unitEmbedding (𝓞 E) E a₀) :=
        ideleTransition_eq_ideleExtension hEL _
      rw [heq]
      exact (ideleExtension_mem_sIdeles_iff ∅ _).mpr hb_empty
    have hval_pow : (Valued.v (w.ideleFiniteCoord y_L : w.adicCompletion L)) ^ p ^ k = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
      exact GlobalNumberFields.mem_sIdeles_iff.mp hyp_empty w (Set.notMem_empty _)
    have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact (pow_lt_one₀ zero_le hlt hpk_ne).ne hval_pow
    · exact (one_lt_pow₀ hgt hpk_ne).ne' hval_pow
  have hy_S₀ : y_L ∈ GlobalNumberFields.sIdeles (K := ℚ) L (ratModularRamifiedSet p N) :=
    GlobalNumberFields.sIdeles_mono (Set.empty_subset _) hy_empty
  let y_coeff := ideleCoeffOf ℚ L (.ofMul y_L)
  have hy_fix : y_coeff ∈ FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleCoeff ℚ) :=
    (FixedPoints.mem_addSubgroup _ _ _).mpr fun g ↦
      smul_ideleCoeffOf_of_mem_fixingSubgroup (hkerL g.2) y_L
  have hy_s : (⟨y_coeff, hy_fix⟩ : FixedPoints.addSubgroup _ _) ∈ q0SIdelesAddSubgroup p N :=
    ⟨L, hkerL, ⟨y_L, hy_S₀⟩, rfl⟩
  have hmc_mem : m • c ∈ q0IdeleImAddSubgroup p N := by
    refine ⟨⟨y_coeff, hy_fix⟩, hy_s, Subtype.ext ?_⟩
    change ideleClassMk ℚ y_coeff = m • c.1
    have h1 : y_coeff = m • x.1 +
        principalIdele ℚ
          (.ofMul (Units.map (algebraMap L (SeparableClosure ℚ)).toMonoidHom α⁻¹)) := by
      rw [principalIdele_ofMul_map_algebraMap, ideleCoeffOfIntermediateField_coe]
      change ideleCoeffOf ℚ L (.ofMul (_ * _)) = _
      rw [ofMul_mul, map_add, ideleCoeffOf_ideleTransition, ofMul_pow,
        map_nsmul, hb]
    rw [h1, map_add, ideleClassMk_eq_zero_iff.mpr ⟨_, rfl⟩, add_zero, map_nsmul]
    exact congrArg (fun d : FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ) ↦
      m • d.1) hx_mk
  refine ⟨m, hm_cop, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmc_mem

private theorem exists_coprime_nsmul_resolutionX_eq_zero.{u}
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction H M] [ContinuousSMul H M] (p : ℕ)
    (hM : ∀ z : M, ∃ m : ℕ, m.Coprime p ∧ m • z = 0) :
    ∀ (q : ℕ) (F : (TopRep.resolutionX (ofDiscreteModule ℤ H M) q).V),
      ∃ m : ℕ, m.Coprime p ∧ m • F = 0
  | 0, F => hM F
  | q + 1, (F : C(H, (TopRep.resolutionX (ofDiscreteModule ℤ H M) q).V)) => by
      classical
      have hfin : (Set.range F).Finite := (isCompact_range F.continuous).finite_of_discrete
      choose mF hm_cop hm_ann using fun y : (TopRep.resolutionX (ofDiscreteModule ℤ H M) q).V ↦
        exists_coprime_nsmul_resolutionX_eq_zero p hM q y
      refine ⟨∏ y ∈ hfin.toFinset, mF y,
        Nat.Coprime.prod_left fun y _ ↦ hm_cop y, ContinuousMap.ext fun h ↦ ?_⟩
      have hmem : F h ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨h, rfl⟩
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem mF hmem
      change (∏ y ∈ hfin.toFinset, mF y) • F h = 0
      rw [hk, mul_nsmul, hm_ann (F h), smul_zero]

/-- Continuous cohomology in every degree `q ≥ 0` over any compact group `H` with prime-to-`p`
torsion discrete coefficients remains prime-to-`p` torsion. -/
theorem exists_coprime_nsmul_continuousCohomology_eq_zero.{u}
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction H M] [ContinuousSMul H M] (p : ℕ)
    (hM : ∀ z : M, ∃ m : ℕ, m.Coprime p ∧ m • z = 0)
    (q : ℕ) (x : continuousCohomology q (ofDiscreteModule ℤ H M)) :
    ∃ m : ℕ, m.Coprime p ∧ m • x = 0 := by
  set K := TopRep.homogeneousCochains (ofDiscreteModule ℤ H M)
  obtain ⟨z, rfl⟩ := K.homologyπ_surjective q x
  obtain ⟨m, hm_cop, hm_ann⟩ := exists_coprime_nsmul_resolutionX_eq_zero p hM (q + 1)
    (K.iCycles q z).1
  have hz : m • z = 0 := K.iCycles_injective q <| by
    rw [map_nsmul, map_zero]
    exact Subtype.ext hm_ann
  refine ⟨m, hm_cop, ?_⟩
  rw [← map_nsmul, hz, map_zero]


/-- Equivalence between `q0RootsAddSubgroup p N` and `TauCeti.KummerCoeff ℚ p`. -/
def q0RootsEquivKummerCoeff (p N : ℕ) [hp : Fact p.Prime] :
    q0RootsAddSubgroup p N ≃+ TauCeti.KummerCoeff ℚ p where
  toFun x := Additive.ofMul ⟨x.1.1.1.toMul, (mem_rootsOfUnity p _).mpr <| by
    have h0 : p • x.1.1.1 = 0 := congrArg (fun z : q0SUnitsAddSubgroup p N ↦ z.1.1) x.2
    exact Additive.ofMul.injective ((ofMul_pow p _).trans h0)⟩
  invFun ζ :=
    let u : TauCeti.UnitsCoeff ℚ := Additive.ofMul ζ.toMul.1
    have hpow1 : (ζ.toMul.1 : SeparableClosure ℚ) ^ p = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity p _).mp ζ.toMul.2, Units.val_one]
    have hu_fix : u ∈ FixedPoints.addSubgroup (sepSRamifiedKer p N) (TauCeti.UnitsCoeff ℚ) :=
      (FixedPoints.mem_addSubgroup _ _ _).mpr fun k ↦ Additive.toMul.injective <| Units.ext <| by
        let ι := IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ)
        apply ι.injective
        have hmem_M : ι (ζ.toMul.1 : SeparableClosure ℚ) ∈
            sRamifiedMaximalField ℚ (ratModularRamifiedSet p N) :=
          rootOfUnity_mem_sRamifiedMaximalField
            (sPrimesAboveSet_le_ratModularRamifiedSet p N) 1 (by
              rw [pow_one, ← map_pow, hpow1, map_one])
        let σ := (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm k.1
        let σG : Gal(AlgebraicClosure ℚ/ℚ) := σ
        have hσM : AlgEquiv.restrictNormalHom
            (sRamifiedMaximalField ℚ (ratModularRamifiedSet p N)) σG = 1 := k.2
        let ζM : sRamifiedMaximalField ℚ (ratModularRamifiedSet p N) := ⟨_, hmem_M⟩
        have h1 := AlgEquiv.congr_fun hσM ζM
        have h2 : σG (ι (ζ.toMul.1 : SeparableClosure ℚ)) =
            ι (ζ.toMul.1 : SeparableClosure ℚ) :=
          (AlgEquiv.restrictNormal_commutes σG _ ζM).symm.trans (congrArg Subtype.val h1)
        exact (TauCeti.absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ k.1 _).symm.trans h2
    have hu_s : (⟨u, hu_fix⟩ : FixedPoints.addSubgroup _ _) ∈ q0SUnitsAddSubgroup p N := by
      let E := FiniteGaloisIntermediateField.adjoin ℚ {(ζ.toMul.1 : SeparableClosure ℚ)}
      have hkerE : sepSRamifiedKer p N ≤ E.toIntermediateField.fixingSubgroup := by
        have hle_adjoin : adjoin ℚ {(ζ.toMul.1 : SeparableClosure ℚ)} ≤
            fixedField (sepSRamifiedKer p N) := by
          rw [adjoin_le_iff, Set.singleton_subset_iff]
          intro k
          have hk := (FixedPoints.mem_addSubgroup _ _ _).mp hu_fix k
          exact congrArg (fun z : TauCeti.UnitsCoeff ℚ ↦ (z.toMul : SeparableClosure ℚ)) hk
        have hker_adj : sepSRamifiedKer p N ≤
            (adjoin ℚ {(ζ.toMul.1 : SeparableClosure ℚ)}).fixingSubgroup :=
          fun k hk ⟨y, hy⟩ ↦ hle_adjoin hy ⟨k, hk⟩
        change sepSRamifiedKer p N ≤
          (normalClosure ℚ (adjoin ℚ {(ζ.toMul.1 : SeparableClosure ℚ)}) _).fixingSubgroup
        rw [IntermediateField.fixingSubgroup_normalClosure]
        exact Subgroup.normal_le_normalCore.mpr hker_adj
      have hζE_mem : (ζ.toMul.1 : SeparableClosure ℚ) ∈ E.toIntermediateField :=
        FiniteGaloisIntermediateField.subset_adjoin ℚ _ rfl
      have hζE_ne : (⟨(ζ.toMul.1 : SeparableClosure ℚ), hζE_mem⟩ : E) ≠ 0 :=
        fun h0 ↦ ζ.toMul.1.ne_zero (congrArg Subtype.val h0)
      let ζE : Eˣ := Units.mk0 ⟨_, hζE_mem⟩ hζE_ne
      have hζE_pow : ζE ∈ rootsOfUnity p E := (mem_rootsOfUnity p ζE).mpr <|
        Units.ext (Subtype.ext hpow1)
      have hζE_sunit : ζE ∈ (primesAbove (𝓞 ℚ) (𝓞 E) (ratModularRamifiedSet p N)).unit E := by
        have _ : NeZero p := ⟨hp.out.ne_zero⟩
        rw [Set.mem_unit_iff]
        intro w _
        exact GaloisCohomology.KummerSelmer.valuation_eq_one_of_mem_rootsOfUnity hζE_pow w
      refine ⟨E, hkerE, ⟨IdeleGroup.unitEmbedding (𝓞 E) E ζE,
        (GlobalNumberFields.unitEmbedding_mem_sIdeles_iff _ ζE).mpr hζE_sunit⟩, ?_⟩
      change ideleCoeffOf ℚ E (.ofMul (IdeleGroup.unitEmbedding (𝓞 E) E ζE)) = principalIdele ℚ u
      rw [← ideleCoeffOfIntermediateField_coe, ← principalIdele_ofMul_map_algebraMap]
      exact congrArg (principalIdele ℚ) (Additive.toMul.injective (Units.ext rfl))
    ⟨⟨⟨u, hu_fix⟩, hu_s⟩, Subtype.ext (Subtype.ext (Additive.toMul.injective <|
      Units.ext hpow1))⟩
  left_inv x := Subtype.ext (Subtype.ext (Subtype.ext (Additive.toMul.injective (Units.ext rfl))))
  right_inv ζ := Additive.toMul.injective (Subtype.ext (Units.ext rfl))
  map_add' x y := Additive.toMul.injective (Subtype.ext (Units.ext rfl))

/-- Underlying unit of `q0RootsEquivKummerCoeff p N x`. -/
theorem coe_q0RootsEquivKummerCoeff_apply (p N : ℕ) [Fact p.Prime]
    (x : q0RootsAddSubgroup p N) :
    ((q0RootsEquivKummerCoeff p N x).toMul : Units (SeparableClosure ℚ)) = x.1.1.1.toMul :=
  (rfl)

/-- Exact prime cardinality `p` of `q0RootsAddSubgroup p N`. -/
theorem natCard_q0RootsAddSubgroup (p N : ℕ) [hp : Fact p.Prime] :
    Nat.card (q0RootsAddSubgroup p N) = p := by
  have hp_unit : IsUnit (p : ℚ) := Ne.isUnit (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact (Nat.card_congr (q0RootsEquivKummerCoeff p N).toEquiv).trans
    (TauCeti.natCard_kummerCoeff (K := ℚ) hp_unit)

/-- Every element of `Q₀` mapping into `sRamifiedPlusSubgroup p N` acts trivially on
`q0RootsAddSubgroup p N`. -/
theorem smul_q0Roots_eq_self_of_plus (p N : ℕ) [hp : Fact p.Prime]
    (q : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)
    (hq : sepQuotEquivSRamified p N q ∈ sRamifiedPlusSubgroup p N)
    (x : q0RootsAddSubgroup p N) :
    q • x = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hpow1 : (x.1.1.1.toMul : SeparableClosure ℚ) ^ p = 1 := by
    have h0 : p • x.1.1.1 = 0 := congrArg (fun z : q0SUnitsAddSubgroup p N ↦ z.1.1) x.2
    have h1 : x.1.1.1.toMul ^ p = 1 := Additive.ofMul.injective ((ofMul_pow p _).trans h0)
    simpa using congrArg Units.val h1
  rcases eq_or_ne p 2 with rfl | hp2
  · have hpm : (x.1.1.1.toMul : SeparableClosure ℚ) = 1 ∨
        (x.1.1.1.toMul : SeparableClosure ℚ) = -1 :=
      sq_eq_one_iff.mp hpow1
    refine Subtype.ext (Subtype.ext (Subtype.ext (Additive.toMul.injective (Units.ext ?_))))
    change g (x.1.1.1.toMul : SeparableClosure ℚ) = (x.1.1.1.toMul : SeparableClosure ℚ)
    rcases hpm with h1 | hm1
    · rw [h1, map_one]
    · rw [hm1, map_neg, map_one]
  · let σ := (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm g
    let σG : Gal(AlgebraicClosure ℚ/ℚ) := σ
    have htame : (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p ℚ σ)).1 = 1 := by
      rw [sepQuotEquivSRamified_mk, mem_sRamifiedPlusSubgroup_iff] at hq
      simpa [sepToSRamifiedHom] using hq
    have hχ : PadicInt.toZModPow (p := p) 1 ↑(localCyclotomicCharacter p ℚ σ) = 1 := by
      rw [padicIntUnitsEquivZModUnitsProd_apply_fst, padicUnitsDepth_of_ne_two hp2] at htame
      simpa using congrArg Units.val htame
    let ι := IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ)
    have hbar_pow : (ι (x.1.1.1.toMul : SeparableClosure ℚ)) ^ p ^ 1 = 1 := by
      rw [pow_one, ← map_pow, hpow1, map_one]
    have _ : Fact (1 < p ^ 1) := ⟨(pow_one p).symm ▸ hp.out.one_lt⟩
    have hspec : σG (ι (x.1.1.1.toMul : SeparableClosure ℚ)) =
        ι (x.1.1.1.toMul : SeparableClosure ℚ) := by
      have h1 : σG (ι (x.1.1.1.toMul : SeparableClosure ℚ)) =
          (ι (x.1.1.1.toMul : SeparableClosure ℚ)) ^
            (PadicInt.toZModPow (p := p) 1 ↑(localCyclotomicCharacter p ℚ σ)).val := by
        rw [localCyclotomicCharacter_apply]
        exact cyclotomicCharacter.spec p σG.toRingEquiv _ hbar_pow
      rw [hχ, ZMod.val_one, pow_one] at h1
      exact h1
    refine Subtype.ext (Subtype.ext (Subtype.ext (Additive.toMul.injective (Units.ext ?_))))
    apply ι.injective
    exact (TauCeti.absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ g _).symm.trans hspec

end Q0Modules

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
