/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence
public import PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.PlusShaDescent

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension

/-!
# Canonical Lift-Independent Archimedean Plus Shafarevich–Tate Base Change

Develops restriction, corestriction, and canonical archimedean complex-conjugation theory for
divisible $\ell$-adic Shafarevich–Tate modules over arbitrary extensions $E \to E'$ of CM number
fields:
1. Global corestriction-restriction identity $\mathrm{cor} \circ \mathrm{res} = [E' : E] \cdot
   \mathrm{id}$ (`exists_galH1Cor_comp_res_eq_finrank`), local decomposition-group conjugacy
   (`exists_conj_local_map`), $S$-unramified restriction (`exists_unramifiedOutsideRes`), and
   unconditional `tateShaRes` injectivity and $\mathbb{Z}_\ell$-length monotonicity whenever
   $\ell \nmid [E' : E]$.
2. Existence and unconditional inner-conjugacy compatibility of archimedean complex conjugation
   lifts (`exists_isArchimedeanCmConjLift`, `archCmConj_inner_compat_of_algebra`).
3. Canonical lift-independent `archPlusTateShafarevich` submodule (`isArchPlusClass_iff_of_lifts`),
   unconditional bridge equality to `EisensteinCongruence.plusTateShafarevich`
   (`plusTateShafarevich_eq_archPlusTateShafarevich`), and unconditional base-change restriction
   injectivity and $\mathbb{Z}_\ell$-length monotonicity for any enlarged place set
   $S' \supseteq \mathrm{liftPlaceSet}(S)$ on both `archPlusTateShafarevich` and
   `plusTateShafarevich` (`archPlusShaRes_injective_and_length_le`,
   `plusShaRes_injective_and_length_le`).

All results hold strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References
* J. Bellaïche & G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Ch. 1, 9.
* J. Neukirch, A. Schmidt & K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008).
* J. A. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual
  image*, J. Inst. Math. Jussieu **11** (2012), 855–920. -/

public section
noncomputable section
open scoped BigOperators NumberField AdicCompletionExtension
open IsDedekindDomain NumberField Polynomial TauCeti ContCohomology
open Field (absoluteGaloisGroup)
open IsDedekindDomain.HeightOneSpectrum (adicCompletionExtension adicCompletionExtension_coe)
open IntermediateField (adjoin_le_iff fixedField mem_fixedField_zpowers_iff fixingSubgroup_iSup
  le_normalClosure normalClosure_def'' subset_adjoin mem_adjoin_simple_self adjoin_map)
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.PlusShaDescent
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching.ArchimedeanPlusSha
/-- Explicit view of `Field.absoluteGaloisGroup K` as `Gal(AlgebraicClosure K/K)`. -/
abbrev galAut {K : Type*} [Field K] (g : absoluteGaloisGroup K) : Gal(AlgebraicClosure K/K) := g
/-! ### Section 2: Restriction, Corestriction, and Length Monotonicity -/
section RestrictionCorestriction
/-- Lifted place set $S' = \{w \mid \exists v \in S,\; w \mid v\}$ in $E'$ over $S$ in $E$. -/
@[expose] def liftPlaceSet (E E' : Type*) [Field E] [Field E'] [Algebra E E']
    (S : Set (HeightOneSpectrum (𝓞 E))) : Set (HeightOneSpectrum (𝓞 E')) :=
  {w : HeightOneSpectrum (𝓞 E') | ∃ v ∈ S, w.asIdeal.LiesOver v.asIdeal}
/-- Membership simp lemma for `liftPlaceSet`. -/
@[simp] theorem mem_liftPlaceSet (E E' : Type*) [Field E] [Field E'] [Algebra E E']
    (S : Set (HeightOneSpectrum (𝓞 E))) (w : HeightOneSpectrum (𝓞 E')) :
    w ∈ liftPlaceSet E E' S ↔ ∃ v ∈ S, w.asIdeal.LiesOver v.asIdeal := Iff.rfl
/-- Every prime of $E'$ above $\ell$ lies in `liftPlaceSet E E' S` whenever
`primesAboveSet E ℓ ⊆ S`. -/
theorem primesAboveSet_subset_liftPlaceSet (E E' : Type*) [Field E] [NumberField E]
    [Field E'] [Algebra E E'] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) :
    primesAboveSet E' ℓ ⊆ liftPlaceSet E E' S := fun w hw ↦ by
  have hℓP : (ℓ : 𝓞 E) ∈ Ideal.comap (algebraMap (𝓞 E) (𝓞 E')) w.asIdeal := by
    rw [Ideal.mem_comap, map_natCast]; exact mem_primesAboveSet_iff.mp hw
  have hP_ne : Ideal.comap (algebraMap (𝓞 E) (𝓞 E')) w.asIdeal ≠ ⊥ := fun hb ↦
    hℓ.out.ne_zero (Nat.cast_eq_zero.mp (by rwa [hb, Ideal.mem_bot] at hℓP))
  exact ⟨⟨Ideal.comap (algebraMap (𝓞 E) (𝓞 E')) w.asIdeal, Ideal.comap_isPrime _ w.asIdeal, hP_ne⟩,
    hSℓ (mem_primesAboveSet_iff.mpr hℓP), ⟨rfl⟩⟩
/-- `liftPlaceSet E E' S` is finite whenever `S` is finite. -/
theorem finite_liftPlaceSet (E E' : Type*) [Field E]
    [Field E'] [NumberField E'] [Algebra E E']
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) : (liftPlaceSet E E' S).Finite := by
  refine Set.Finite.subset (hS.biUnion fun v _ ↦ ?_)
    (fun w ⟨v, hvS, hlo⟩ ↦ Set.mem_iUnion₂.mpr ⟨v, hvS, hlo⟩ : liftPlaceSet E E' S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum (𝓞 E') | w.asIdeal.LiesOver v.asIdeal})
  let I : Ideal (𝓞 E') := Ideal.map (algebraMap (𝓞 E) (𝓞 E')) v.asIdeal
  have hI_ne : I ≠ ⊥ := fun hb ↦ by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have haI : algebraMap (𝓞 E) (𝓞 E') a ∈ I := Ideal.mem_map_of_mem _ ha
    rw [hb, Ideal.mem_bot] at haI; have h0 := congrArg (algebraMap (𝓞 E') E') haI
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 E) E E', map_zero] at h0
    exact ha0 (Subtype.ext ((algebraMap E E').injective (h0.trans (map_zero _).symm)))
  refine Set.Finite.of_finite_image
    ((UniqueFactorizationMonoid.normalizedFactors I).toFinset.finite_toSet.subset ?_)
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)
  rintro _ ⟨w, hlo, rfl⟩
  have hirr : Irreducible w.asIdeal :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mpr (Ideal.prime_of_isPrime w.ne_bot w.isPrime)
  obtain ⟨q, hq_mem, ⟨u, hu⟩⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI_ne
    hirr (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (le_of_eq hlo.over)))
  exact Multiset.mem_toFinset.mpr
    ((by rw [← hu, Ideal.isUnit_iff.mp u.isUnit, Ideal.mul_top] : q = w.asIdeal) ▸ hq_mem)
/-- Global $\mathbb{Z}_\ell$-linear restriction homomorphism on $H^1$. -/
@[expose] def galH1Res (ℓ : ℕ) [Fact ℓ.Prime] (E E' : Type*) [Field E] [Field E']
    [Algebra E E'] (j : ℤ) : galDivisiblePadicH1 ℓ E j →ₗ[ℤ_[ℓ]] galDivisiblePadicH1 ℓ E' j :=
  let φ := absoluteGaloisGroup.map (algebraMap E E')
  let m : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) j →+
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E') j :=
    { toFun := fun a ↦ ⟨a.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hme : ∀ g' a, m (φ g' • a) = g' • m a := fun g' a ↦ DivisiblePadicTateTwist.ext <| by
    change ((continuousLocalCyclotomicCharacter ℓ E (φ g') ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • a.val = _
    rw [continuousLocalCyclotomicCharacter_apply, localCyclotomicCharacter_map,
      ← continuousLocalCyclotomicCharacter_apply]; rfl
  let f := explicitMap1 _ _ _ _ φ m continuous_of_discreteTopology hme
  { toFun := f, map_add' := f.map_add
    map_smul' := fun z x ↦ by
      induction x using QuotientAddGroup.induction_on with | _ c =>
      change explicitMap1 _ _ _ _ φ m _ _ (explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _) _ _ _
        (QuotientAddGroup.mk c)) = explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _) _ _ _
        (explicitMap1 _ _ _ _ φ m _ _ (QuotientAddGroup.mk c))
      simp only [explicitMap1_mk]
      exact congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g' ↦
        DivisiblePadicTateTwist.ext (by simp [cocyclesMap1_apply, m]))) }
private lemma exists_algLift_map {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ g : AlgebraicClosure K →+* AlgebraicClosure L,
      (∀ a : K, g (algebraMap K (AlgebraicClosure K) a) = algebraMap L (AlgebraicClosure L) (f a)) ∧
      ∀ (σ : absoluteGaloisGroup L) (x : AlgebraicClosure K),
        g (galAut (absoluteGaloisGroup.map f σ) x) = (galAut σ) (g x) := by
  let _ : Algebra K L := f.toAlgebra
  let lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := lift.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    .of_algebraMap_eq fun y ↦ (lift.commutes y).symm
  exact ⟨lift.toRingHom, fun a ↦ lift.commutes a,
    fun σ x ↦ TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K L σ x⟩
private lemma exists_algEquiv_map
    (E E' : Type*) [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E'] :
    ∃ eΩ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E',
      ∀ (σ : absoluteGaloisGroup E') (x : AlgebraicClosure E),
        eΩ (galAut (absoluteGaloisGroup.map (algebraMap E E') σ) x) = (galAut σ) (eΩ x) := by
  obtain ⟨g0, hg0_c, hg0_g⟩ := exists_algLift_map (algebraMap E E')
  let g : AlgebraicClosure E →ₐ[E] AlgebraicClosure E' :=
    { toRingHom := g0, commutes' := fun a ↦ by
        change g0 (algebraMap E _ a) = algebraMap E _ a
        rw [hg0_c a, IsScalarTower.algebraMap_apply E E' (AlgebraicClosure E')] }
  have _ : Algebra.IsAlgebraic E (AlgebraicClosure E') :=
    Algebra.IsAlgebraic.trans E E' (AlgebraicClosure E')
  have _ : IsAlgClosure E (AlgebraicClosure E') := ⟨inferInstance, inferInstance⟩
  exact ⟨AlgEquiv.ofBijective g ((IsAlgClosure.isAlgebraic.algHom_bijective₂ g
    (IsAlgClosed.lift : AlgebraicClosure E' →ₐ[E] AlgebraicClosure E)).1), hg0_g⟩
private lemma range_absoluteGaloisGroup_map_open_and_index
    (E E' : Type*) [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E'] :
    let φ := absoluteGaloisGroup.map (algebraMap E E')
    Function.Injective φ ∧ IsOpen (φ.range : Set (absoluteGaloisGroup E)) ∧
      φ.range.index = Module.finrank E E' := by
  intro φ; obtain ⟨eΩ, heΩ_g⟩ := exists_algEquiv_map E E'
  have hφ_inj : Function.Injective φ := fun σ₁ σ₂ hEq ↦ AlgEquiv.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := eΩ.surjective y; rw [← heΩ_g, ← heΩ_g, hEq]
  let E'in : IntermediateField E (AlgebraicClosure E) :=
    (eΩ.symm.toAlgHom.comp (IsScalarTower.toAlgHom E E' (AlgebraicClosure E'))).fieldRange
  have heE' : E' ≃ₐ[E] E'in := AlgEquiv.ofInjectiveField _
  have _ : FiniteDimensional E E'in := heE'.toLinearEquiv.finiteDimensional
  have hrange_eq : φ.range = E'in.fixingSubgroup := by
    ext σ; constructor
    · rintro ⟨σ', rfl⟩ ⟨_, ⟨a, rfl⟩⟩; apply eΩ.injective
      change eΩ (galAut (φ σ') (eΩ.symm (algebraMap E' _ a))) = eΩ (eΩ.symm (algebraMap E' _ a))
      rw [heΩ_g, eΩ.apply_symm_apply, (galAut σ').commutes]
    · intro hfix
      let σ' : absoluteGaloisGroup E' :=
        { eΩ.symm.toRingEquiv.trans ((galAut σ).toRingEquiv.trans eΩ.toRingEquiv) with
          commutes' := fun a ↦ (congrArg eΩ (hfix ⟨eΩ.symm (algebraMap E' _ a), ⟨a, rfl⟩⟩)).trans
            (eΩ.apply_symm_apply _) }
      exact ⟨σ', AlgEquiv.ext fun x ↦ eΩ.injective (by
        change eΩ (galAut (φ σ') x) = _; rw [heΩ_g]
        change eΩ ((galAut σ) (eΩ.symm (eΩ x))) = _; rw [eΩ.symm_apply_apply])⟩
  refine ⟨hφ_inj, hrange_eq ▸ IntermediateField.fixingSubgroup_isOpen E'in, ?_⟩
  rw [hrange_eq, heE'.toLinearEquiv.finrank_eq]
  let N := IntermediateField.normalClosure E E'in (AlgebraicClosure E)
  have _ : FiniteDimensional E N := normalClosure.is_finiteDimensional E E'in _
  have _ : IsGalois E N := { to_isSeparable := inferInstance }
  have _ : Normal E (AlgebraicClosure E) := { splits' := fun _ ↦ IsAlgClosed.splits _ }
  have hE'leN : E'in ≤ N := le_normalClosure E'in
  let E'N : IntermediateField E N := (IntermediateField.inclusion hE'leN).fieldRange
  let eE'N : E'in ≃ₐ[E] E'N := AlgEquiv.ofInjectiveField (IntermediateField.inclusion hE'leN)
  let resN : Gal(AlgebraicClosure E/E) →* Gal(N/E) := AlgEquiv.restrictNormalHom N
  have hcomap : (E'in.fixingSubgroup : Subgroup Gal(AlgebraicClosure E/E)) =
      E'N.fixingSubgroup.comap resN := by
    ext σ; constructor
    · rintro h ⟨_, a, rfl⟩; apply Subtype.ext
      exact (AlgEquiv.restrictNormal_commutes σ N ⟨a.1, hE'leN a.2⟩).trans (h a)
    · intro h ⟨x, hxE'⟩
      exact (AlgEquiv.restrictNormal_commutes σ N ⟨x, hE'leN hxE'⟩).symm.trans
        (congrArg Subtype.val (h ⟨⟨x, hE'leN hxE'⟩, ⟨⟨x, hxE'⟩, rfl⟩⟩))
  have hIdxN : (E'in.fixingSubgroup : Subgroup Gal(AlgebraicClosure E/E)).index =
      E'N.fixingSubgroup.index := by
    rw [hcomap]
    exact E'N.fixingSubgroup.index_comap_of_surjective
      (AlgEquiv.restrictNormalHom_surjective (K₁ := N) _)
  change (E'in.fixingSubgroup : Subgroup Gal(AlgebraicClosure E/E)).index = Module.finrank E E'in
  rw [hIdxN]; have hmul := Subgroup.index_mul_card E'N.fixingSubgroup
  rw [IsGalois.card_aut_eq_finrank E N,
    Nat.card_congr (IntermediateField.fixingSubgroupEquiv E'N).toEquiv,
    IsGalois.card_aut_eq_finrank E'N N] at hmul
  rw [Nat.eq_of_mul_eq_mul_right Module.finrank_pos
    (hmul.trans (Module.finrank_mul_finrank E E'N N).symm), ← eE'N.toLinearEquiv.finrank_eq]
/-- **Global Corestriction Identity** ($\mathrm{cor} \circ \mathrm{res} = [E' : E] \cdot
\mathrm{id}$) and injectivity of `galH1Res` whenever $\ell \nmid [E' : E]$. -/
theorem exists_galH1Cor_comp_res_eq_finrank
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (E E' : Type*) [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E'] (j : ℤ) :
    (∃ cor : galDivisiblePadicH1 ℓ E' j →ₗ[ℤ_[ℓ]] galDivisiblePadicH1 ℓ E j,
      ∀ x : galDivisiblePadicH1 ℓ E j, cor (galH1Res ℓ E E' j x) = (Module.finrank E E') • x) ∧
    (¬ (ℓ ∣ Module.finrank E E') → Function.Injective (galH1Res ℓ E E' j)) := by
  let φ := absoluteGaloisGroup.map (algebraMap E E')
  obtain ⟨hφ_inj, hOpen, hIdx⟩ := range_absoluteGaloisGroup_map_open_and_index E E'
  let GE := absoluteGaloisGroup E; let GE' := absoluteGaloisGroup E'; let U : Subgroup GE := φ.range
  have _ : U.FiniteIndex := ⟨by rw [hIdx]; exact Module.finrank_pos.ne'⟩
  let eMul : GE' ≃* U := MulEquiv.ofBijective (φ.codRestrict U fun g ↦ ⟨g, rfl⟩)
    ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  let eInv : U →ₜ* GE' := ⟨eMul.symm.toMonoidHom, Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := eMul.toEquiv) (φ.continuous.subtype_mk _)⟩
  let M_E := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E) j
  have hχU : ∀ u : U, continuousLocalCyclotomicCharacter ℓ E' (eInv u) =
      ((continuousLocalCyclotomicCharacter ℓ E).comp (ContinuousMonoidHom.subgroupSubtype U)) u :=
    fun u ↦ by
      have hu : φ (eMul.symm u) = u.1 := congrArg Subtype.val (eMul.apply_symm_apply u)
      change continuousLocalCyclotomicCharacter ℓ E' (eMul.symm u) =
        continuousLocalCyclotomicCharacter ℓ E u.1
      rw [← hu, continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
        localCyclotomicCharacter_map]
  let mU : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ E') j →+ M_E :=
    { toFun := fun m ↦ ⟨m.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hmUe : ∀ (u : U) m, mU (eInv u • m) = u • mU m := fun u m ↦
    DivisiblePadicTateTwist.ext <| by
      change ((continuousLocalCyclotomicCharacter ℓ E' (eInv u) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val = _
      rw [hχU u]; rfl
  let toU := explicitMap1 GE' _ U M_E eInv mU continuous_of_discreteTopology hmUe
  let corAdd := (explicitCor1 GE M_E U hOpen).comp toU
  let cor : galDivisiblePadicH1 ℓ E' j →ₗ[ℤ_[ℓ]] galDivisiblePadicH1 ℓ E j :=
    { toFun := corAdd, map_add' := corAdd.map_add
      map_smul' := fun z x ↦ by
        let zE : M_E →+ M_E :=
          { toFun := fun m ↦ ⟨z • m.val⟩
            map_zero' := DivisiblePadicTateTwist.ext (smul_zero z)
            map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add z a.val b.val) }
        have htoU_smul : toU (z • x) = explicitMap1 U M_E U M_E (ContinuousMonoidHom.id U) zE
            continuous_of_discreteTopology (fun _ _ ↦ DivisiblePadicTateTwist.ext (smul_comm _ _ _))
            (toU x) := by
          induction x using QuotientAddGroup.induction_on with | _ c =>
          change toU (explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _) _ _ _
            (QuotientAddGroup.mk c)) = _
          dsimp only [toU]; simp only [explicitMap1_mk]
          exact congrArg QuotientAddGroup.mk (Subtype.ext (funext fun u ↦
            DivisiblePadicTateTwist.ext (by simp [cocyclesMap1_apply, mU, zE])))
        change explicitCor1 GE M_E U hOpen (toU (z • x)) = _; rw [htoU_smul]
        exact explicitCor1_explicitMap1_id GE M_E U hOpen zE continuous_of_discreteTopology
          (fun _ _ ↦ DivisiblePadicTateTwist.ext (smul_comm _ _ _)) (toU x) }
  have hcomp : ∀ x : galDivisiblePadicH1 ℓ E j,
      cor (galH1Res ℓ E E' j x) = (Module.finrank E E') • x := fun x ↦ by
    have htoU_res : toU (galH1Res ℓ E E' j x) = explicitRes1 GE M_E U x := by
      induction x using QuotientAddGroup.induction_on with | _ c =>
      change toU (explicitMap1 _ _ _ _ φ _ _ _ (QuotientAddGroup.mk c)) = _
      dsimp only [toU]; simp only [explicitMap1_mk, explicitRes1_mk]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun u ↦ ?_))
      have hu : φ (eMul.symm u) = u.1 := congrArg Subtype.val (eMul.apply_symm_apply u)
      simp only [cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
        AddMonoidHom.id_apply]
      exact DivisiblePadicTateTwist.ext (by change (c.1 (φ (eMul.symm u))).val = _; rw [hu])
    change explicitCor1 GE M_E U hOpen (toU (galH1Res ℓ E E' j x)) = _; rw [htoU_res]
    exact (explicitCor1_comp_res1 GE M_E U hOpen x).trans (by rw [hIdx]; rfl)
  refine ⟨⟨cor, hcomp⟩, fun hnd ↦ ?_⟩
  have hu : IsUnit ((Module.finrank E E' : ℕ) : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (hℓ.out.coprime_iff_not_dvd.mpr hnd))
  rw [injective_iff_map_eq_zero]; intro x hx
  exact hu.smul_eq_zero.mp (by rw [Nat.cast_smul_eq_nsmul, ← hcomp x, hx, map_zero])
/-- Local decomposition-group conjugacy: for any $w \mid v$ in $E'/E$, the two lifts
$G_{E'_w} \to G_E$ along $E \to E' \to E'_w$ and $E \to E_v \to E'_w$ are conjugate by a single
$c \in G_E$. -/
theorem exists_conj_local_map
    (E E' : Type*) [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 E'))
    [w.asIdeal.LiesOver v.asIdeal] :
    ∃ c : absoluteGaloisGroup E,
      ∀ τ' : absoluteGaloisGroup (w.adicCompletion E'),
        absoluteGaloisGroup.map (algebraMap E E')
          (absoluteGaloisGroup.map (algebraMap E' (w.adicCompletion E')) τ') =
        c⁻¹ * absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E))
          (absoluteGaloisGroup.map
            (adicCompletionExtension E E' v w) τ') * c := by
  let Ev := v.adicCompletion E; let Ew := w.adicCompletion E'
  let fvw := adicCompletionExtension E E' v w
  obtain ⟨g0, hg0_c, hg0_g⟩ := exists_algLift_map (algebraMap E E')
  obtain ⟨g1, hg1_c, hg1_g⟩ := exists_algLift_map (algebraMap E' Ew)
  obtain ⟨g2, hg2_c, hg2_g⟩ := exists_algLift_map (algebraMap E Ev)
  obtain ⟨g3, hg3_c, hg3_g⟩ := exists_algLift_map fvw
  let h1 : AlgebraicClosure E →ₐ[E] AlgebraicClosure Ew :=
    { toRingHom := g1.comp g0, commutes' := fun a ↦ by
        change g1 (g0 (algebraMap E _ a)) = algebraMap E _ a
        rw [hg0_c a, hg1_c, ← IsScalarTower.algebraMap_apply E E' Ew a,
          ← IsScalarTower.algebraMap_apply E Ew _ a] }
  let h2 : AlgebraicClosure E →ₐ[E] AlgebraicClosure Ew :=
    { toRingHom := g3.comp g2, commutes' := fun a ↦ by
        change g3 (g2 (algebraMap E _ a)) = algebraMap E _ a
        rw [hg2_c a, hg3_c, show fvw (algebraMap E Ev a) = algebraMap E' Ew (algebraMap E E' a) from
          adicCompletionExtension_coe E E' v w a,
          ← IsScalarTower.algebraMap_apply E E' Ew a, ← IsScalarTower.algebraMap_apply E Ew _ a] }
  have _ : Normal E (AlgebraicClosure E) := { splits' := fun _ ↦ IsAlgClosed.splits _ }
  obtain ⟨c, hc⟩ := h2.exists_comp_eq_of_normal h1; let cG : absoluteGaloisGroup E := c
  refine ⟨cG, fun τ' ↦ AlgEquiv.ext fun y ↦ h1.injective ?_⟩
  have hc_y : ∀ z, h2 (c z) = h1 z := fun z ↦ AlgHom.congr_fun hc z
  have hL : h1 (galAut (absoluteGaloisGroup.map (algebraMap E E')
      (absoluteGaloisGroup.map (algebraMap E' Ew) τ')) y) = (galAut τ') (h1 y) := by
    change g1 (g0 _) = _; rw [hg0_g, hg1_g]; rfl
  have hR : h1 (galAut (cG⁻¹ * absoluteGaloisGroup.map (algebraMap E Ev)
      (absoluteGaloisGroup.map fvw τ') * cG) y) = (galAut τ') (h1 y) := by
    change h1 (c.symm (galAut (absoluteGaloisGroup.map (algebraMap E Ev)
      (absoluteGaloisGroup.map fvw τ')) (c y))) = _
    rw [← hc_y, AlgEquiv.apply_symm_apply]
    change g3 (g2 (galAut (absoluteGaloisGroup.map (algebraMap E Ev)
      (absoluteGaloisGroup.map fvw τ')) (c y))) = _
    rw [hg2_g, hg3_g]; exact congrArg _ (hc_y y)
  exact hL.trans hR.symm
private lemma unramifiedOutsideMk_map_ker_le
    (E E' : Type*) [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']
    {S : Set (HeightOneSpectrum (𝓞 E))} {S' : Set (HeightOneSpectrum (𝓞 E'))}
    (hSS' : liftPlaceSet E E' S ⊆ S') {σ' : absoluteGaloisGroup E'}
    (hσ' : unramifiedOutsideMk E' S' σ' = 1) :
    unramifiedOutsideMk E S (absoluteGaloisGroup.map (algebraMap E E') σ') = 1 := by
  let φ := absoluteGaloisGroup.map (algebraMap E E'); obtain ⟨g, hg_g⟩ := exists_algEquiv_map E E'
  let M := unramifiedOutsideMaximalField E S; let M' := unramifiedOutsideMaximalField E' S'
  have hσ'_fix : galAut σ' ∈ M'.fixingSubgroup := fun ⟨y, hy⟩ ↦ by
    have h1 := congrArg Subtype.val (AlgEquiv.congr_fun hσ' ⟨y, hy⟩)
    rw [unramifiedOutsideMk_apply, AlgEquiv.one_apply] at h1
    exact (AlgEquiv.restrictNormal_commutes (galAut σ') M' ⟨y, hy⟩).symm.trans h1
  apply AlgEquiv.ext; intro ⟨x, hx⟩; apply Subtype.ext
  rw [unramifiedOutsideMk_apply, AlgEquiv.one_apply]
  have hfix : galAut (φ σ') ∈ M.fixingSubgroup := by
    rw [show M = _ from unramifiedOutsideMaximalField_def E S, sSup_eq_iSup',
      fixingSubgroup_iSup, Subgroup.mem_iInf]
    rintro ⟨L, hLfd, hLgal, hLur⟩
    have _ : FiniteDimensional E L := hLfd; have _ : IsGalois E L := hLgal
    let Ω' := AlgebraicClosure E'
    let L' : IntermediateField E' Ω' :=
      IntermediateField.adjoin E' (g '' (L : Set (AlgebraicClosure E)))
    have hL'_fd : FiniteDimensional E' L' := by
      obtain ⟨α, hα⟩ := Field.exists_primitive_element E L
      have hL'_eq : L' = IntermediateField.adjoin E' ({g α} : Set Ω') := by
        refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr
          (Set.singleton_subset_iff.mpr (subset_adjoin E' _ ⟨α.1, α.2, rfl⟩)))
        rintro _ ⟨y, hy, rfl⟩
        have hm : g y ∈ (IntermediateField.adjoin E ({α} : Set L)).map (g.toAlgHom.comp L.val) :=
          ⟨⟨y, hy⟩, hα ▸ IntermediateField.mem_top, rfl⟩
        rw [adjoin_map, Set.image_singleton] at hm
        exact (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self E' (g α))) :
          IntermediateField.adjoin E _ ≤
            (IntermediateField.adjoin E' ({g α} : Set Ω')).restrictScalars E) hm
      rw [hL'_eq]
      exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := E') _)
    let N' := IntermediateField.normalClosure E' L' Ω'
    have _ : FiniteDimensional E' N' := normalClosure.is_finiteDimensional E' L' _
    have _ : IsGalois E' N' := { to_isSeparable := inferInstance }
    have hN'_ur : ∀ w ∉ S', Algebra.IsUnramifiedIn (𝓞 N') w.asIdeal := by
      intro w hw; rw [isUnramifiedIn_iff_inertia_le N' w]; intro τ' hτ'
      obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
      let v : HeightOneSpectrum (𝓞 E) := ⟨Ideal.comap (algebraMap (𝓞 E) (𝓞 E')) w.asIdeal,
        Ideal.comap_isPrime _ w.asIdeal,
        Ideal.under_ne_bot_of_integral_mem ha_ne ha_mem (Algebra.IsIntegral.isIntegral a)⟩
      have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
      let τv := absoluteGaloisGroup.map (adicCompletionExtension E E' v w) τ'
      have hτv_in : τv ∈ inertiaSubgroup (v.adicCompletion E) := by
        obtain ⟨fl, _, hfl⟩ := exists_algLift_map (adicCompletionExtension E E' v w)
        refine mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mpr fun z f hf hz ↦ fl.injective ?_
        rw [hfl]
        exact mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hτ' (fl z) f hf
          (pow_natCard_residueField_pow_eq_self (K := v.adicCompletion E) (L := w.adicCompletion E')
            (by rw [← map_pow, hz]))
      obtain ⟨c, hc⟩ := exists_conj_local_map E E' v w
      let σ_w := absoluteGaloisGroup.map (algebraMap E' (w.adicCompletion E')) τ'
      have hφσw_fixL : galAut (φ σ_w) ∈ L.fixingSubgroup := by
        rw [hc τ']
        exact L.fixingSubgroup_normal.conj_mem' _
          ((isUnramifiedIn_iff_inertia_le L v).mp (hLur v fun hv ↦ hw (hSS' ⟨v, hv, ⟨rfl⟩⟩))
            τv hτv_in) c
      have hAllConj : ∀ γ : absoluteGaloisGroup E',
          galAut (γ⁻¹ * σ_w * γ) ∈ L'.fixingSubgroup := fun γ ⟨y, hy⟩ ↦
        (mem_fixedField_zpowers_iff _ _).mp <|
          (show L' ≤ fixedField (Subgroup.zpowers (galAut (γ⁻¹ * σ_w * γ))) from
            adjoin_le_iff.mpr <| by
              rintro _ ⟨a, haL, rfl⟩
              change g a ∈ fixedField (Subgroup.zpowers (galAut (γ⁻¹ * σ_w * γ)))
              rw [mem_fixedField_zpowers_iff, ← hg_g]
              have hm : galAut (φ (γ⁻¹ * σ_w * γ)) ∈ L.fixingSubgroup := by
                rw [map_mul, map_mul, map_inv]
                exact L.fixingSubgroup_normal.conj_mem' _ hφσw_fixL (φ γ)
              exact congrArg g (hm ⟨a, haL⟩)) hy
      intro ⟨y, hy⟩
      refine (mem_fixedField_zpowers_iff _ _).mp <|
        (show N' ≤ fixedField (Subgroup.zpowers (galAut σ_w)) from by
          have _ : Normal E' Ω' := { splits' := fun _ ↦ IsAlgClosed.splits _ }
          dsimp only [N']; rw [normalClosure_def'']
          refine iSup_le fun γ ↦ ?_; rintro _ ⟨z, hz, rfl⟩
          change γ z ∈ fixedField (Subgroup.zpowers (galAut σ_w)); rw [mem_fixedField_zpowers_iff]
          let γG : absoluteGaloisGroup E' := γ
          exact ((γ.apply_symm_apply _ : γ (galAut (γG⁻¹ * σ_w * γG) z) =
            (galAut σ_w) (γ z))).symm.trans (congrArg γ (hAllConj γG ⟨z, hz⟩))) hy
    have hN'_le_M' : N' ≤ M' := by
      rw [show M' = _ from unramifiedOutsideMaximalField_def E' S']
      exact le_sSup ⟨inferInstance, inferInstance, hN'_ur⟩
    intro ⟨a, haL⟩; apply g.injective; change g ((galAut (φ σ')) a) = g a; rw [hg_g]
    exact hσ'_fix ⟨g a, hN'_le_M' (le_normalClosure L' (subset_adjoin E' _ ⟨a, haL, rfl⟩))⟩
  exact (AlgEquiv.restrictNormal_commutes (galAut (φ σ')) M ⟨x, hx⟩).trans (hfix ⟨x, hx⟩)


/-- Abelian inner-conjugation formula for $1$-cocycles into `DivisiblePadicTateTwist`. -/
theorem abelian_conj_cocycle_val {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ}
    (c : ContCohomology.Z1 G (DivisiblePadicTateTwist χ j)) (γ g : G) :
    (c.1 (γ⁻¹ * g * γ)).val = ((χ γ⁻¹ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (c.1 g).val +
      ((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (((χ γ⁻¹ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (c.1 γ).val) -
      ((χ γ⁻¹ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (c.1 γ).val := by
  have hmul : ∀ a b : G, c.1 (a * b) = a • c.1 b + c.1 a := (mem_Z1_iff.mp c.2).2
  have hinv : c.1 γ⁻¹ = -(γ⁻¹ • c.1 γ) := by
    have h0 : γ⁻¹ • c.1 (γ⁻¹)⁻¹ = -c.1 γ⁻¹ := map_inv_of_mem_Z1 c.2 γ⁻¹
    rw [inv_inv] at h0; exact neg_eq_iff_eq_neg.mp h0.symm
  have hval := congrArg DivisiblePadicTateTwist.val
    (show c.1 (γ⁻¹ * g * γ) = (γ⁻¹ * g) • c.1 γ + γ⁻¹ • c.1 g + -(γ⁻¹ • c.1 γ) by
      rw [hmul (γ⁻¹ * g) γ, hmul γ⁻¹ g, hinv, add_assoc])
  simp only [DivisiblePadicTateTwist.val_add, DivisiblePadicTateTwist.val_smul] at hval
  change (c.1 (γ⁻¹ * g * γ)).val = _
  rw [hval, show (-(γ⁻¹ • c.1 γ)).val = -(γ⁻¹ • c.1 γ).val from rfl,
    DivisiblePadicTateTwist.val_smul, map_mul, mul_zpow, Units.val_mul, mul_smul,
    smul_comm (((χ γ⁻¹ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) (((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))]; abel

private lemma tateShaRes_local_inertia_one
    (E E' : Type*) [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']
    {S : Set (HeightOneSpectrum (𝓞 E))} {w : HeightOneSpectrum (𝓞 E')}
    (hw : w ∉ liftPlaceSet E E' S) {τ' : absoluteGaloisGroup (w.adicCompletion E')}
    (hτ' : τ' ∈ inertiaSubgroup (w.adicCompletion E')) :
    unramifiedOutsideMk E S (absoluteGaloisGroup.map (algebraMap E E')
      (absoluteGaloisGroup.map (algebraMap E' (w.adicCompletion E')) τ')) = 1 := by
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let v : HeightOneSpectrum (𝓞 E) := ⟨Ideal.comap (algebraMap (𝓞 E) (𝓞 E')) w.asIdeal,
    Ideal.comap_isPrime _ w.asIdeal,
    Ideal.under_ne_bot_of_integral_mem ha_ne ha_mem (Algebra.IsIntegral.isIntegral a)⟩
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let τv := absoluteGaloisGroup.map (adicCompletionExtension E E' v w) τ'
  have hτv_in : τv ∈ inertiaSubgroup (v.adicCompletion E) := by
    obtain ⟨fl, _, hfl⟩ := exists_algLift_map (adicCompletionExtension E E' v w)
    refine mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mpr fun z f hf hz ↦ fl.injective ?_
    rw [hfl]
    exact mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hτ' (fl z) f hf
      (pow_natCard_residueField_pow_eq_self (K := v.adicCompletion E) (L := w.adicCompletion E')
        (by rw [← map_pow, hz]))
  obtain ⟨c, hc⟩ := exists_conj_local_map E E' v w
  let σE : Gal(AlgebraicClosure E/E) := absoluteGaloisGroup.map (algebraMap E E')
    (absoluteGaloisGroup.map (algebraMap E' (w.adicCompletion E')) τ')
  rw [unramifiedOutsideMk_apply]; apply AlgEquiv.ext; intro y; apply Subtype.ext
  rw [AlgEquiv.one_apply]
  have hfx : σE ∈ (unramifiedOutsideMaximalField E S).fixingSubgroup := by
    rw [show unramifiedOutsideMaximalField E S = _ from unramifiedOutsideMaximalField_def E S,
      sSup_eq_iSup', fixingSubgroup_iSup, Subgroup.mem_iInf]
    rintro ⟨L, _, _, hLur⟩; change galAut (absoluteGaloisGroup.map (algebraMap E E') _) ∈ _
    rw [hc τ']
    exact L.fixingSubgroup_normal.conj_mem' _
      ((isUnramifiedIn_iff_inertia_le L v).mp (hLur v fun hv ↦ hw ⟨v, hv, ⟨rfl⟩⟩) τv hτv_in) c
  exact (AlgEquiv.restrictNormal_commutes σE (unramifiedOutsideMaximalField E S) y).trans (hfx y)
private def exposedInfl {ℓ : ℕ} [Fact ℓ.Prime] (K : Type*) [Field K] [NumberField K]
    (T : Set (HeightOneSpectrum (𝓞 K))) (hT : primesAboveSet K ℓ ⊆ T) (j : ℤ) :
    tateShafarevichPadicMod ℓ K T hT j →+ galDivisiblePadicH1 ℓ K j :=
  let m : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ K T hT) j →+
      DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ K) j :=
    { toFun := fun a ↦ ⟨a.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  (explicitMap1 _ _ _ _ (unramifiedOutsideMk K T) m continuous_of_discreteTopology fun g a ↦
    DivisiblePadicTateTwist.ext <| by
      change ((unramifiedOutsideCyclotomicChar ℓ K T hT (unramifiedOutsideMk K T g) ^ j :
        ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • a.val =
        ((continuousLocalCyclotomicCharacter ℓ K g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • a.val
      rw [unramifiedOutsideCyclotomicChar_mk, continuousLocalCyclotomicCharacter_apply]).comp
    (unramifiedOutsideTateShafarevich ℓ K T hT j).subtype
/-- Predicate characterizing an archimedean complex conjugation lift induced by
$\overline{E} \hookrightarrow \mathbb{C}$. -/
@[expose] def IsArchimedeanCmConjLift (E : Type*) [Field E] [NumberField E]
    (c : Gal(AlgebraicClosure E/ℚ)) : Prop :=
  ∃ ι : AlgebraicClosure E →ₐ[ℚ] ℂ, ∀ x : AlgebraicClosure E, ι (c x) = star (ι x)
private lemma archCmConj_algebraMap {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {c : Gal(AlgebraicClosure E/ℚ)} (hc : IsArchimedeanCmConjLift E c) (a : E) :
    c (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (IsCMField.complexConj E a) := by
  obtain ⟨ι, hι⟩ := hc; apply ι.injective
  let σ : E →+* ℂ := ι.toRingHom.comp (algebraMap E (AlgebraicClosure E))
  change ι (c (algebraMap E _ a)) = σ (IsCMField.complexConj E a)
  rw [hι, RCLike.star_def, IsCMField.complexEmbedding_complexConj]; rfl
private lemma archCmConj_cycChar (ℓ : ℕ) [Fact ℓ.Prime] {E : Type*} [Field E] [NumberField E]
    {c : Gal(AlgebraicClosure E/ℚ)} (hc : IsArchimedeanCmConjLift E c) :
    cyclotomicCharacter (AlgebraicClosure E) ℓ c.toRingEquiv = -1 := by
  obtain ⟨ι, hι⟩ := hc
  refine TauCeti.cyclotomicCharacter_eq_neg_one ℓ fun n t ht ↦ ?_
  have hnorm1 : ‖ι t‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos (Fact.out : ℓ.Prime).pos n).ne').mp <| by
      rw [← norm_pow, ← map_pow, ht, map_one, norm_one]
  apply ι.injective; change ι (c t * t) = ι 1
  rw [map_mul, map_one, hι, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_eq_one,
    Complex.normSq_eq_norm_sq, hnorm1, one_pow]

/-- Exposed conjugation automorphism $g \mapsto c^{-1} g c$ on `Field.absoluteGaloisGroup E`. -/
@[expose] def archCmConjMonoidHom (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (c : Gal(AlgebraicClosure E/ℚ)) (hc : IsArchimedeanCmConjLift E c) :
    absoluteGaloisGroup E →* absoluteGaloisGroup E where
  toFun g := { c.toRingEquiv.trans ((galAut g).toRingEquiv.trans c.symm.toRingEquiv) with
    commutes' := fun a ↦ by
      have hinv : ∀ x, c (c x) = x := fun x ↦ by
        obtain ⟨ι, hι⟩ := hc; apply ι.injective; change ι (c (c x)) = ι x; rw [hι, hι, star_star]
      change c.symm ((galAut g) (c (algebraMap E _ a))) = _
      rw [archCmConj_algebraMap hc, (galAut g).commutes,
        show c.symm = c from AlgEquiv.ext fun x ↦ c.injective (by rw [c.apply_symm_apply, hinv]),
        archCmConj_algebraMap hc, IsCMField.complexConj_apply_apply] }
  map_one' := AlgEquiv.ext fun x ↦ by change c.symm (c x) = x; exact c.symm_apply_apply x
  map_mul' g₁ g₂ := AlgEquiv.ext fun x ↦ by
    change c.symm ((galAut g₁) ((galAut g₂) (c x))) =
      c.symm ((galAut g₁) (c (c.symm ((galAut g₂) (c x))))); rw [c.apply_symm_apply]

/-- **Unconditional Inner-Conjugacy Compatibility of Exposed Archimedean Complex Conjugation
Lifts**: yields $u \in G_E$ with $\chi_{\mathrm{cyc},\ell}(u) = 1$ intertwining
`archCmConjMonoidHom` for any CM extension $E \to E'$ and archimedean lifts `cE`, `cE'`. -/
theorem archCmConj_inner_compat_of_algebra (ℓ : ℕ) [Fact ℓ.Prime]
    (E E' : Type*) [Field E] [NumberField E] [IsCMField E]
    [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E']
    (cE : Gal(AlgebraicClosure E/ℚ)) (hcE : IsArchimedeanCmConjLift E cE)
    (cE' : Gal(AlgebraicClosure E'/ℚ)) (hcE' : IsArchimedeanCmConjLift E' cE') :
    ∃ u : absoluteGaloisGroup E, localCyclotomicCharacter ℓ E u = 1 ∧
      ∀ g' : absoluteGaloisGroup E',
        absoluteGaloisGroup.map (algebraMap E E') (archCmConjMonoidHom E' cE' hcE' g') =
          u⁻¹ * archCmConjMonoidHom E cE hcE
            (absoluteGaloisGroup.map (algebraMap E E') g') * u := by
  let φ := absoluteGaloisGroup.map (algebraMap E E'); obtain ⟨eΩ, heΩ_g⟩ := exists_algEquiv_map E E'
  let cE'_on_E : Gal(AlgebraicClosure E/ℚ) :=
    (eΩ.restrictScalars ℚ).trans (cE'.trans (eΩ.restrictScalars ℚ).symm)
  have hcE'_on_E : IsArchimedeanCmConjLift E cE'_on_E := by
    obtain ⟨ι', hι'⟩ := hcE'
    exact ⟨ι'.comp (eΩ.restrictScalars ℚ).toAlgHom, fun x ↦ by
      change ι' (eΩ (eΩ.symm (cE' (eΩ x)))) = star (ι' (eΩ x)); rw [eΩ.apply_symm_apply, hι']⟩
  let u : absoluteGaloisGroup E := { cE'_on_E.toRingEquiv.trans cE.symm.toRingEquiv with
    commutes' := fun a ↦ by
      change cE.symm (cE'_on_E (algebraMap E _ a)) = algebraMap E _ a
      rw [archCmConj_algebraMap hcE'_on_E, ← archCmConj_algebraMap hcE, cE.symm_apply_apply] }
  have hu_cyc : localCyclotomicCharacter ℓ E u = 1 := by
    rw [localCyclotomicCharacter_apply]
    change cyclotomicCharacter (AlgebraicClosure E) ℓ (galAut u).toRingEquiv = 1
    rw [show (galAut u).toRingEquiv = cE.toRingEquiv⁻¹ * cE'_on_E.toRingEquiv from
      RingEquiv.ext fun _ ↦ rfl, map_mul, map_inv, archCmConj_cycChar ℓ hcE,
      archCmConj_cycChar ℓ hcE'_on_E]
    exact Units.ext (by norm_num)
  refine ⟨u, hu_cyc, fun g' ↦ AlgEquiv.ext fun x ↦ eΩ.injective ?_⟩
  have hu_apply : ∀ z, cE ((galAut u) z) = cE'_on_E z := fun z ↦ cE.apply_symm_apply (cE'_on_E z)
  have hu_symm : ∀ z, (galAut u).symm (cE.symm z) = cE'_on_E.symm z := fun z ↦ by
    apply (galAut u).injective; apply cE.injective
    rw [(galAut u).apply_symm_apply, cE.apply_symm_apply, hu_apply, cE'_on_E.apply_symm_apply]
  have hL : eΩ (galAut (φ (archCmConjMonoidHom E' cE' hcE' g')) x) =
      cE'.symm ((galAut g') (cE' (eΩ x))) := by rw [heΩ_g]; rfl
  have hR : eΩ (galAut (u⁻¹ * archCmConjMonoidHom E cE hcE (φ g') * u) x) =
      cE'.symm ((galAut g') (cE' (eΩ x))) := by
    change eΩ ((galAut u).symm (cE.symm ((galAut (φ g')) (cE ((galAut u) x))))) = _
    rw [hu_apply, hu_symm]
    change eΩ (eΩ.symm (cE'.symm (eΩ ((galAut (φ g')) (eΩ.symm (cE' (eΩ x))))))) = _
    rw [eΩ.apply_symm_apply, heΩ_g, eΩ.apply_symm_apply]
  exact hL.trans hR.symm
/-- Existence of an archimedean complex conjugation lift on `AlgebraicClosure E` for any number
field `E`. -/
theorem exists_isArchimedeanCmConjLift (E : Type*) [Field E] [NumberField E] :
    ∃ c : Gal(AlgebraicClosure E/ℚ), IsArchimedeanCmConjLift E c := by
  have _ : Algebra.IsAlgebraic ℚ (AlgebraicClosure E) := Algebra.IsAlgebraic.trans ℚ E _
  let ψ : AlgebraicClosure E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F : IntermediateField ℚ ℂ := ψ.fieldRange
  let eF : AlgebraicClosure E ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField ψ
  have _ : IsAlgClosed F := IsAlgClosed.of_exists_root F fun p _ hp ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map eF.symm.toRingHom) <| by
      rw [Polynomial.degree_map_eq_of_injective eF.symm.injective]
      exact (Polynomial.degree_pos_of_irreducible hp).ne'
    have hev : eF.toRingEquiv.toRingHom (Polynomial.eval z (p.map eF.symm.toRingHom)) = 0 := by
      rw [Polynomial.IsRoot.def.mp hz, map_zero]
    exact ⟨eF z, by
      rwa [Polynomial.eval_map, Polynomial.hom_eval₂,
        show eF.toRingEquiv.toRingHom.comp eF.symm.toRingEquiv.toRingHom = RingHom.id F from
          RingHom.ext eF.apply_symm_apply, Polynomial.eval₂_id] at hev⟩
  have hex : ∀ x : AlgebraicClosure E, ∃ y, ψ y = star (ψ x) := fun x ↦ by
    let conjQ : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.restrictScalars ℚ).toAlgHom
    have hintF : IsIntegral F (star (ψ x)) := IsIntegral.tower_top <|
      (show star (ψ x) = (conjQ.comp ψ) x from rfl) ▸
        IsIntegral.map (conjQ.comp ψ) (Algebra.IsIntegral.isIntegral (R := ℚ) x)
    let L : IntermediateField F ℂ := IntermediateField.adjoin F {star (ψ x)}
    have _ : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hintF
    have hmem : star (ψ x) ∈ (⊥ : IntermediateField F ℂ) :=
      (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L) ▸
        IntermediateField.mem_adjoin_simple_self F (star (ψ x))
    rcases IntermediateField.mem_bot.mp hmem with ⟨u, hu⟩
    exact ⟨eF.symm u, (congrArg Subtype.val (eF.apply_symm_apply u)).trans hu⟩
  let f := fun x ↦ (hex x).choose
  have hf : ∀ x, ψ (f x) = star (ψ x) := fun x ↦ (hex x).choose_spec
  have hinv : Function.Involutive f := fun x ↦ ψ.injective (by
    change ψ (f (f x)) = ψ x; rw [hf, hf, star_star])
  let c : Gal(AlgebraicClosure E/ℚ) :=
    { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv
      map_mul' := fun x y ↦ ψ.injective (by
        change ψ (f (x * y)) = ψ (f x * f y)
        rw [hf, map_mul, star_mul, mul_comm, map_mul, hf, hf])
      map_add' := fun x y ↦ ψ.injective (by
        change ψ (f (x + y)) = ψ (f x + f y)
        rw [hf, map_add, star_add, map_add, hf, hf])
      commutes' := fun q ↦ ψ.injective (by
        change ψ (f (algebraMap ℚ _ q)) = ψ (algebraMap ℚ _ q)
        rw [hf, AlgHom.commutes]; change (starRingEnd ℂ) (algebraMap ℚ ℂ q) = _
        rw [eq_ratCast, map_ratCast]) }
  exact ⟨c, ψ, hf⟩
private lemma localCyclotomicCharacter_archCmConjMonoidHom (ℓ : ℕ) [Fact ℓ.Prime]
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {c : Gal(AlgebraicClosure E/ℚ)} (hc : IsArchimedeanCmConjLift E c)
    (g : absoluteGaloisGroup E) :
    localCyclotomicCharacter ℓ E (archCmConjMonoidHom E c hc g) =
      localCyclotomicCharacter ℓ E g := by
  rw [localCyclotomicCharacter_apply, localCyclotomicCharacter_apply]
  have hre : (galAut (archCmConjMonoidHom E c hc g)).toRingEquiv =
      c.toRingEquiv⁻¹ * (galAut g).toRingEquiv * c.toRingEquiv := RingEquiv.ext fun _ ↦ rfl
  change cyclotomicCharacter (AlgebraicClosure E) ℓ
      (galAut (archCmConjMonoidHom E c hc g)).toRingEquiv =
    cyclotomicCharacter (AlgebraicClosure E) ℓ (galAut g).toRingEquiv
  rw [hre, map_mul, map_mul, map_inv]
  set u := cyclotomicCharacter (AlgebraicClosure E) ℓ c.toRingEquiv
  set v := cyclotomicCharacter (AlgebraicClosure E) ℓ (galAut g).toRingEquiv
  rw [mul_comm u⁻¹ v, mul_assoc, inv_mul_cancel, mul_one]
/-- Cocycle `+1`-eigenclass predicate on `tateShafarevichPadicMod` under an archimedean complex
conjugation lift `cLift`. -/
@[expose] def IsArchPlusClass (ℓ : ℕ) [Fact ℓ.Prime]
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    (cLift : Gal(AlgebraicClosure E/ℚ)) (hc : IsArchimedeanCmConjLift E cLift)
    (x : tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) : Prop :=
  ∃ (c : ContCohomology.Z1 (unramifiedOutsideGaloisGroup E S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ)))),
    x.1 = (c : ContCohomology.H1 _ _) ∧
    ∃ m : PadicQuotientZ ℓ, ∀ g : absoluteGaloisGroup E,
      ((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m - m =
        (c.1 (unramifiedOutsideMk E S (archCmConjMonoidHom E cLift hc g))).val -
        (c.1 (unramifiedOutsideMk E S g)).val
private lemma isArchPlusClass_mk_iff {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} {hSℓ : primesAboveSet E ℓ ⊆ S} {e : ℕ}
    {cLift : Gal(AlgebraicClosure E/ℚ)} (hc : IsArchimedeanCmConjLift E cLift)
    {x : tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))}
    (c : ContCohomology.Z1 (unramifiedOutsideGaloisGroup E S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ))))
    (hx : x.1 = (c : ContCohomology.H1 _ _)) :
    IsArchPlusClass ℓ hSℓ e cLift hc x ↔
      ∃ m : PadicQuotientZ ℓ, ∀ g : absoluteGaloisGroup E,
        ((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m - m =
          (c.1 (unramifiedOutsideMk E S (archCmConjMonoidHom E cLift hc g))).val -
          (c.1 (unramifiedOutsideMk E S g)).val := by
  refine ⟨fun ⟨c', hc', m, hm⟩ ↦ ⟨m, fun g ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ⟨c, hx, m, hm⟩⟩
  have hdiff : (QuotientAddGroup.mk (c' - c) : ContCohomology.H1 _ _) = 0 := by
    rw [QuotientAddGroup.mk_sub, sub_eq_zero, ← hc', hx]
  obtain ⟨z₀, hz₀⟩ := mem_B1_iff.mp (H1pi_eq_zero_iff.mp hdiff)
  have hv (σ : absoluteGaloisGroup E) :
      (c'.1 (unramifiedOutsideMk E S σ)).val - (c.1 (unramifiedOutsideMk E S σ)).val =
        ((localCyclotomicCharacter ℓ E σ ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • z₀.val - z₀.val := by
    have h1 := congrArg DivisiblePadicTateTwist.val (hz₀ (unramifiedOutsideMk E S σ))
    change ((unramifiedOutsideCyclotomicChar ℓ E S hSℓ (unramifiedOutsideMk E S σ) ^ (-(e : ℤ)) :
      ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • z₀.val - z₀.val =
      (c'.1 (unramifiedOutsideMk E S σ)).val - (c.1 (unramifiedOutsideMk E S σ)).val at h1
    rw [unramifiedOutsideCyclotomicChar_mk] at h1; exact h1.symm
  have h1 := hv (archCmConjMonoidHom E cLift hc g)
  rw [localCyclotomicCharacter_archCmConjMonoidHom ℓ hc g] at h1
  have h2 := hv g
  have h3 : (c'.1 (unramifiedOutsideMk E S (archCmConjMonoidHom E cLift hc g))).val -
      (c'.1 (unramifiedOutsideMk E S g)).val =
      (c.1 (unramifiedOutsideMk E S (archCmConjMonoidHom E cLift hc g))).val -
      (c.1 (unramifiedOutsideMk E S g)).val := by
    have heq := h1.trans h2.symm
    exact sub_eq_sub_iff_sub_eq_sub.mpr heq
  exact (hm g).trans h3
private lemma archPlus_cocycle_conj_transfer {ℓ : ℕ} [Fact ℓ.Prime]
    {E E' : Type*} [Field E] [NumberField E] [IsCMField E]
    [Field E'] [NumberField E'] [IsCMField E']
    {S : Set (HeightOneSpectrum (𝓞 E))} {hSℓ : primesAboveSet E ℓ ⊆ S} {e : ℕ}
    {cE : Gal(AlgebraicClosure E/ℚ)} (hcE : IsArchimedeanCmConjLift E cE)
    {cE' : Gal(AlgebraicClosure E'/ℚ)} (hcE' : IsArchimedeanCmConjLift E' cE')
    (coc : ContCohomology.Z1 (unramifiedOutsideGaloisGroup E S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ))))
    (φ : absoluteGaloisGroup E' →* absoluteGaloisGroup E)
    (hφ_cyc : ∀ g', localCyclotomicCharacter ℓ E (φ g') = localCyclotomicCharacter ℓ E' g')
    {u : absoluteGaloisGroup E} (hu_cyc : localCyclotomicCharacter ℓ E u = 1)
    (hu_conj : ∀ g', φ (archCmConjMonoidHom E' cE' hcE' g') =
      u⁻¹ * archCmConjMonoidHom E cE hcE (φ g') * u)
    {m : PadicQuotientZ ℓ}
    (hm : ∀ g, ((localCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m - m =
      (coc.1 (unramifiedOutsideMk E S (archCmConjMonoidHom E cE hcE g))).val -
      (coc.1 (unramifiedOutsideMk E S g)).val) :
    ∃ m' : PadicQuotientZ ℓ, ∀ g' : absoluteGaloisGroup E',
      ((localCyclotomicCharacter ℓ E' g' ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m' - m' =
        (coc.1 (unramifiedOutsideMk E S (φ (archCmConjMonoidHom E' cE' hcE' g')))).val -
        (coc.1 (unramifiedOutsideMk E S (φ g'))).val := by
  let uBar := unramifiedOutsideMk E S u
  refine ⟨m + (coc.1 uBar).val, fun g' ↦ ?_⟩
  have h1 := hm (φ g'); rw [hφ_cyc] at h1
  let cg := unramifiedOutsideMk E S (archCmConjMonoidHom E cE hcE (φ g'))
  have h2 := abelian_conj_cocycle_val coc uBar cg
  rw [show unramifiedOutsideCyclotomicChar ℓ E S hSℓ uBar⁻¹ = 1 by
      rw [map_inv, unramifiedOutsideCyclotomicChar_mk, hu_cyc, inv_one],
    show unramifiedOutsideCyclotomicChar ℓ E S hSℓ cg = localCyclotomicCharacter ℓ E' g' by
      rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_archCmConjMonoidHom ℓ hcE,
        hφ_cyc]] at h2
  simp only [one_zpow, Units.val_one, one_smul] at h2
  rw [hu_conj g', map_mul, map_mul, map_inv, h2, eq_add_of_sub_eq h1.symm, smul_add]; abel
/-- **Canonical Lift Independence of `IsArchPlusClass`**: any two archimedean complex conjugation
lifts on `AlgebraicClosure E` are inner-conjugate by an element of $G_E$ with trivial cyclotomic
character, hence define the exact same `+1`-eigenclass predicate on `tateShafarevichPadicMod`. -/
theorem isArchPlusClass_iff_of_lifts (ℓ : ℕ) [Fact ℓ.Prime]
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ)
    {c₁ c₂ : Gal(AlgebraicClosure E/ℚ)}
    (hc₁ : IsArchimedeanCmConjLift E c₁) (hc₂ : IsArchimedeanCmConjLift E c₂)
    (x : tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) :
    IsArchPlusClass ℓ hSℓ e c₁ hc₁ x ↔ IsArchPlusClass ℓ hSℓ e c₂ hc₂ x := by
  have hmp : ∀ {a b : Gal(AlgebraicClosure E/ℚ)} (ha : IsArchimedeanCmConjLift E a)
      (hb : IsArchimedeanCmConjLift E b),
      IsArchPlusClass ℓ hSℓ e a ha x → IsArchPlusClass ℓ hSℓ e b hb x := by
    intro a b ha hb hA; obtain ⟨coc, hcoc⟩ := QuotientAddGroup.mk_surjective x.1
    obtain ⟨m, hm⟩ := (isArchPlusClass_mk_iff ha coc hcoc.symm).mp hA
    rw [isArchPlusClass_mk_iff hb coc hcoc.symm]
    let u : absoluteGaloisGroup E := { b.toRingEquiv.trans a.symm.toRingEquiv with
      commutes' := fun r ↦ by
        change a.symm (b (algebraMap E _ r)) = _
        rw [archCmConj_algebraMap hb, ← archCmConj_algebraMap ha, a.symm_apply_apply] }
    have hu_cyc : localCyclotomicCharacter ℓ E u = 1 := by
      rw [localCyclotomicCharacter_apply]
      change cyclotomicCharacter (AlgebraicClosure E) ℓ (galAut u).toRingEquiv = 1
      rw [show (galAut u).toRingEquiv = a.toRingEquiv⁻¹ * b.toRingEquiv from
        RingEquiv.ext fun _ ↦ rfl, map_mul, map_inv, archCmConj_cycChar ℓ ha,
        archCmConj_cycChar ℓ hb]; exact Units.ext (by norm_num)
    exact archPlus_cocycle_conj_transfer ha hb coc (MonoidHom.id _) (fun _ ↦ rfl) hu_cyc
      (fun g ↦ AlgEquiv.ext fun z ↦ by
        have hua : ∀ y, a ((galAut u) y) = b y := fun y ↦ a.apply_symm_apply (b y)
        have hus : ∀ y, (galAut u).symm (a.symm y) = b.symm y := fun y ↦ by
          apply (galAut u).injective; apply a.injective
          rw [(galAut u).apply_symm_apply, a.apply_symm_apply, hua, b.apply_symm_apply]
        change b.symm ((galAut g) (b z)) = (galAut u).symm (a.symm ((galAut g) (a ((galAut u) z))))
        rw [hua, hus]) hm
  exact ⟨hmp hc₁ hc₂, hmp hc₂ hc₁⟩
/-- **Canonical Lift-Independent Archimedean Plus Shafarevich–Tate Submodule**: the
$\mathbb{Z}_\ell$-submodule of `tateShafarevichPadicMod ℓ E S hSℓ (-e)` fixed by every
archimedean complex conjugation lift on `AlgebraicClosure E`. -/
@[expose] def archPlusTateShafarevich (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ) :
    Submodule ℤ_[ℓ] (tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))) where
  carrier := {x | ∀ c (hc : IsArchimedeanCmConjLift E c), IsArchPlusClass ℓ hSℓ e c hc x}
  zero_mem' c hc := ⟨0, rfl, 0, fun _ ↦ by simp⟩
  add_mem' {x y} hx hy c hc := by
    obtain ⟨cx, hcx, mx, hmx⟩ := hx c hc; obtain ⟨cy, hcy, my, hmy⟩ := hy c hc
    refine ⟨cx + cy, by change x.1 + y.1 = QuotientAddGroup.mk (cx + cy); rw [hcx, hcy]; rfl,
      mx + my, fun g ↦ ?_⟩
    change _ = ((cx.1 _).val + (cy.1 _).val) - ((cx.1 _).val + (cy.1 _).val)
    rw [smul_add, show _ • mx + _ • my - (mx + my) = (_ • mx - mx) + (_ • my - my) by abel,
      hmx g, hmy g]; abel
  smul_mem' r {x} hx c hc := by
    obtain ⟨cx, hcx, mx, hmx⟩ := hx c hc
    let mR : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ)) →+
        DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (-(e : ℤ)) :=
      { toFun := fun z ↦ ⟨r • z.val⟩, map_zero' := DivisiblePadicTateTwist.ext (smul_zero r)
        map_add' := fun a b ↦ DivisiblePadicTateTwist.ext (smul_add r a.val b.val) }
    let rcx := cocyclesMap1 _ _ _ _ (ContinuousMonoidHom.id _) mR continuous_of_discreteTopology
      (fun _ _ ↦ DivisiblePadicTateTwist.ext (smul_comm _ _ _)) cx
    refine ⟨rcx, by
      change explicitMap1 _ _ _ _ (ContinuousMonoidHom.id _) mR _ _ x.1 = _
      rw [hcx, explicitMap1_mk], r • mx, fun g ↦ ?_⟩
    have h1 := congrArg (r • ·) (hmx g)
    simp only [smul_sub, smul_comm r] at h1
    dsimp only [rcx]; rw [cocyclesMap1_apply, cocyclesMap1_apply]; exact h1
/-- Canonical single-lift membership characterization for `archPlusTateShafarevich`. -/
theorem mem_archPlusTateShafarevich_iff_of_lift {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} {hSℓ : primesAboveSet E ℓ ⊆ S} {e : ℕ}
    {c : Gal(AlgebraicClosure E/ℚ)} (hc : IsArchimedeanCmConjLift E c)
    {x : tateShafarevichPadicMod ℓ E S hSℓ (-(e : ℤ))} :
    x ∈ archPlusTateShafarevich ℓ E S hSℓ e ↔ IsArchPlusClass ℓ hSℓ e c hc x :=
  ⟨fun hx ↦ hx c hc, fun hx _ hc' ↦ (isArchPlusClass_iff_of_lifts ℓ hSℓ e hc hc' x).mp hx⟩
/-- **Unconditional Bridge Equality to `EisensteinCongruence.plusTateShafarevich`**:
`plusTateShafarevich` equals `archPlusTateShafarevich` identically as submodules of
`tateShafarevichPadicMod`, proved unconditionally from `exists_archimedeanLift_cmConjGalContHom`. -/
theorem plusTateShafarevich_eq_archPlusTateShafarevich (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S) (e : ℕ) :
    plusTateShafarevich ℓ E S hSℓ e = archPlusTateShafarevich ℓ E S hSℓ e := by
  obtain ⟨ψ, cLift, _, hψ, _, hEq⟩ := exists_archimedeanLift_cmConjGalContHom E
  have hcLift : IsArchimedeanCmConjLift E cLift := ⟨ψ, hψ⟩
  have hHom : ∀ g : absoluteGaloisGroup E,
      cmConjGalContHom E g = archCmConjMonoidHom E cLift hcLift g := fun g ↦
    AlgEquiv.ext fun x ↦ hEq g x
  ext x; obtain ⟨coc, hcoc⟩ := QuotientAddGroup.mk_surjective x.1
  rw [mem_plusTateShafarevich_mk_iff coc hcoc.symm,
    mem_archPlusTateShafarevich_iff_of_lift hcLift, isArchPlusClass_mk_iff hcLift coc hcoc.symm]
  exact exists_congr fun _ ↦ forall_congr' fun g ↦ by rw [hHom g]
end RestrictionCorestriction
end PaperLib.NumberTheory.GaloisDeformation.ThornePatching.ArchimedeanPlusSha
