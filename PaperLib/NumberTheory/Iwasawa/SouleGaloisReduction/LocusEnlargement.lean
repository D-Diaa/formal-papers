module

public import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl

import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.BrauerTorsionKernel
import PaperLib.NumberTheory.GaloisCohomology.GlobalEulerCharacteristic
import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerBrauerDescent
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.ShafarevichEnlargementInvariance
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Finite-Locus Enlargement for Étale Tate-Twist Cohomology and Shafarevich Groups

For an odd prime $\ell \ne 2$, a higher integer weight $i \ge 2$, and any algebraic number field
$F : \mathrm{Type}\;u$ with a finite set $S \supseteq S_\ell(F)$ of height-one prime ideals of
$\mathcal{O}_F$, this module proves under standard Lean axioms (`0` megatheorems) that finiteness
of minimal-locus degree-two étale Tate-twist cohomology
$H^2_{\mathrm{cont}}(G_{F_0, S_\ell(F_0)}, \mathbb{Z}_\ell(i))$ over base-universe number fields
$F_0 : \mathrm{Type}$ implies finiteness of both $H^2_{\mathrm{cont}}(G_{F, S}, \mathbb{Z}_\ell(i))$
and $\Sha^1(\mathcal{O}_{F, S}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(1 - i))$ across all finite
enlargements $S \supseteq S_\ell(F)$:

1. **Cyclotomic Global Euler–Poincaré Bockstein induction (`cyclotomic_enlarge_finite`)**: over a
   base-universe number field $E$ containing a primitive $\ell$-th root of unity, combines exact
   level-$1$ Kummer–Brauer–class-group cardinality with nine-term Bockstein multiplicativity and
   local tame-inertia $H^1$ bounds (`ShrinkTameControl.card_enlargeFirst_le`) to bound
   $\# H^2_{\mathrm{cont}}(G_{E, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(i))$ uniformly in $n$ and deduce
   finiteness of $H^2_{\mathrm{cont}}(G_{E, S}, \mathbb{Z}_\ell(i))$.
2. **Coprime cyclotomic descent and universe-polymorphic enlargement (`enlargeLocus_finite`)**:
   combines coprime restriction into $F_0(\zeta_\ell)$, base-universe descent
   (`ShrinkTameControl.exists_shrink_outside`), and Poitou–Tate Shafarevich finiteness transfer,
   together with unconditional closed realizations over $\mathbb{Q}$ at $\ell = 3, 5$ across all
   finite prime sets $S$ (`ratThree_enlarge_finite`, `ratFive_enlarge_finite`).

## Main declarations

* `NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement.cyclotomic_enlarge_finite`
* `NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement.enlargeLocus_finite`
* `NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement.ratThree_enlarge_finite`
* `NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement.ratFive_enlarge_finite`
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology ValuativeRel
open PaperLib.Iwasawa PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.TransgressionClassGroup
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl
open PaperLib.GaloisCohomology.GlobalEuler
open scoped AdicCompletionExtension BigOperators PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.EtaleSelmer NumberField
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.TransgressionClassGroup
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open scoped PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl Pointwise Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSubsingletonZero
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instModulePadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG

/-- Scoped primality instance for $\ell = 5$. -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

universe u

/-! ### 1. Cyclotomic Global Euler–Poincaré Identity Across Torsion Levels -/

section CyclotomicEuler

private theorem ker_absToOutside_eq_sepFixing {E : Type} [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    (absToOutsideHom E S).toMonoidHom.ker = (maximalUnramifiedSep E S).fixingSubgroup := by
  have hsub_eq : maximalUnramifiedSep E S =
      (unramifiedOutsideMaximalField E S).comap
        (separableClosure E (AlgebraicClosure E)).val := by
    apply le_antisymm
    · rw [maximalUnramifiedSep_def]
      refine sSup_le fun L hL y hy ↦ ?_
      obtain ⟨hfin, hgal, hur⟩ := mem_unramifiedSepSet_iff.mp hL
      let _ := hfin
      let _ := hgal
      let Lbar : IntermediateField E (AlgebraicClosure E) :=
        L.map (separableClosure E (AlgebraicClosure E)).val
      let eL : L ≃ₐ[E] Lbar := L.equivMap (separableClosure E (AlgebraicClosure E)).val
      have _ : FiniteDimensional E Lbar := Module.Finite.equiv eL.toLinearEquiv
      have _ : IsGalois E Lbar := IsGalois.of_algEquiv eL
      let _ : NumberField L := NumberField.of_module_finite E L
      let _ : NumberField Lbar := NumberField.of_module_finite E Lbar
      have hur_bar : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
          Algebra.IsUnramifiedIn (𝓞 Lbar) v.asIdeal := by
        intro v hv
        let eInt : 𝓞 L ≃ₐ[𝓞 E] 𝓞 Lbar := RingOfIntegers.mapAlgEquiv eL
        intro Q hQp hQl
        have _ : Q.IsPrime := hQp
        let P : Ideal (𝓞 L) := Q.comap eInt.toRingHom
        have _ : P.IsPrime := Q.comap_isPrime eInt.toRingHom
        have hPl : P.LiesOver v.asIdeal := ⟨by
          rw [hQl.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
          exact congrArg (Ideal.comap · Q) (RingHom.ext fun r ↦ (eInt.commutes r).symm)⟩
        exact (eInt.isUnramifiedAt_iff_of_eq_comap rfl).mp (hur v hv P inferInstance hPl)
      change (y : AlgebraicClosure E) ∈ unramifiedOutsideMaximalField E S
      rw [Iwasawa.unramifiedOutsideMaximalField_def]
      have hmem_bar : Lbar ∈ {K : IntermediateField E (AlgebraicClosure E) |
          FiniteDimensional E K ∧ IsGalois E K ∧
            ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal} :=
        ⟨inferInstance, inferInstance, hur_bar⟩
      exact le_sSup hmem_bar (by
        rw [IntermediateField.mem_map]
        exact ⟨y, hy, rfl⟩)
    · intro y hy
      have hy_mem : (y : AlgebraicClosure E) ∈ unramifiedOutsideMaximalField E S := hy
      have hy' : (y : AlgebraicClosure E) ∈ EtaleSelmer.maximalUnramifiedField E S :=
        ((Iwasawa.unramifiedOutsideMaximalField_def E S).trans
          (EtaleSelmer.unramifiedOutsideMaximalField_eq_sSup E S).symm) ▸ hy_mem
      obtain ⟨Lbar, hfin, hgal, hur, hyL⟩ :=
        EtaleSelmer.exists_finiteGalois_unramified_of_mem_maximalField hy'
      let _ := hfin
      let _ := hgal
      let L : IntermediateField E (SeparableClosure E) :=
        Lbar.comap (separableClosure E (AlgebraicClosure E)).val
      have hmap : L.map (separableClosure E (AlgebraicClosure E)).val = Lbar := by
        ext z
        rw [IntermediateField.mem_map]
        refine ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ?_⟩
        have htop : z ∈ separableClosure E (AlgebraicClosure E) := by
          rw [EtaleSelmer.separableClosure_algebraicClosure_eq_top E]
          exact IntermediateField.mem_top
        exact ⟨⟨z, htop⟩, hz, rfl⟩
      let eL : L ≃ₐ[E] Lbar :=
        (L.equivMap (separableClosure E (AlgebraicClosure E)).val).trans
          (IntermediateField.equivOfEq hmap)
      have _ : FiniteDimensional E L := Module.Finite.equiv eL.symm.toLinearEquiv
      have _ : IsGalois E L := IsGalois.of_algEquiv eL.symm
      let _ : NumberField Lbar := NumberField.of_module_finite E Lbar
      let _ : NumberField L := NumberField.of_module_finite E L
      have hurL : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
          Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
        intro v hv
        let eInt : 𝓞 Lbar ≃ₐ[𝓞 E] 𝓞 L := RingOfIntegers.mapAlgEquiv eL.symm
        intro Q hQp hQl
        have _ : Q.IsPrime := hQp
        let P : Ideal (𝓞 Lbar) := Q.comap eInt.toRingHom
        have _ : P.IsPrime := Q.comap_isPrime eInt.toRingHom
        have hPl : P.LiesOver v.asIdeal := ⟨by
          rw [hQl.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
          exact congrArg (Ideal.comap · Q) (RingHom.ext fun r ↦ (eInt.commutes r).symm)⟩
        exact (eInt.isUnramifiedAt_iff_of_eq_comap rfl).mp (hur v hv P inferInstance hPl)
      rw [maximalUnramifiedSep_def]
      exact le_sSup (mem_unramifiedSepSet_iff.mpr ⟨inferInstance, inferInstance, hurL⟩) hyL
  ext g
  rw [MonoidHom.mem_ker, hsub_eq]
  change absToOutsideHom E S g = 1 ↔ _
  rw [absToOutsideHom_apply, unramifiedOutsideMk_apply, IntermediateField.mem_fixingSubgroup_iff]
  let σ : Gal(AlgebraicClosure E/E) := (absoluteGaloisGroupRestrictEquiv E).symm g
  refine ⟨fun h y hy ↦ ?_, fun h ↦ AlgEquiv.ext fun z ↦ Subtype.ext ?_⟩
  · apply Subtype.ext
    have hy' : (y : AlgebraicClosure E) ∈ unramifiedOutsideMaximalField E S := hy
    have h1 : (AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField E S) σ
        ⟨y.1, hy'⟩ : AlgebraicClosure E) = y.1 := by
      rw [h]
      rfl
    have hc := σ.restrictNormal_commutes (unramifiedOutsideMaximalField E S) ⟨y.1, hy'⟩
    have h2 := absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g y
    exact h2.symm.trans (hc.symm.trans h1)
  · have htop : z.1 ∈ separableClosure E (AlgebraicClosure E) := by
      rw [EtaleSelmer.separableClosure_algebraicClosure_eq_top E]
      exact IntermediateField.mem_top
    have hz_in : (⟨z.1, htop⟩ : SeparableClosure E) ∈
        (unramifiedOutsideMaximalField E S).comap
          (separableClosure E (AlgebraicClosure E)).val := z.2
    have h1 := congrArg Subtype.val (h ⟨z.1, htop⟩ hz_in)
    have h2 := absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g ⟨z.1, htop⟩
    have hc := σ.restrictNormal_commutes (unramifiedOutsideMaximalField E S) z
    exact hc.trans (h2.trans h1)

private theorem mod_one_cyclotomic_eq_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S)
    (g : unramifiedOutsideGaloisGroup E S) :
    PadicInt.toZModPow 1 ((unramifiedOutsideCyclotomicChar ℓ E S hSℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
  have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
  obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E S g
  rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_apply]
  let σG : Gal(AlgebraicClosure E/E) := σ
  have hζ_bar : IsPrimitiveRoot (algebraMap E (AlgebraicClosure E) ζ) (ℓ ^ 1) := by
    rw [pow_one]
    exact hζ.map_of_injective (algebraMap E (AlgebraicClosure E)).injective
  let c := ((cyclotomicCharacter (AlgebraicClosure E) ℓ
    σG.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow 1
  have hspec := cyclotomicCharacter.spec ℓ σG.toRingEquiv
    (algebraMap E (AlgebraicClosure E) ζ) hζ_bar.pow_eq_one
  have hfix : σG.toRingEquiv (algebraMap E (AlgebraicClosure E) ζ) =
      (algebraMap E (AlgebraicClosure E) ζ) ^ 1 := by
    rw [pow_one]
    exact σG.commutes ζ
  have hpow : (algebraMap E (AlgebraicClosure E) ζ) ^ c.val =
      (algebraMap E (AlgebraicClosure E) ζ) ^ (1 : ZMod (ℓ ^ 1)).val := by
    have h1lt : 1 < ℓ ^ 1 := by
      rw [pow_one]
      exact hℓ.out.one_lt
    rw [← hspec, hfix, ZMod.val_one'' h1lt.ne']
  exact ZMod.val_injective (ℓ ^ 1) (hζ_bar.pow_inj (ZMod.val_lt c) (ZMod.val_lt _) hpow)

private def sClosureRootsToKummer {ℓ : ℕ} {E : Type} [Field E] [NumberField E]
    (Ts : Set (HeightOneSpectrum (𝓞 E))) :
    SClosureRootsAdd E Ts (ℓ ^ 1) →+ KummerCoeff E ℓ :=
  let fUnit : (↥(unramifiedOutsideMaximalField E Ts))ˣ →* (SeparableClosure E)ˣ :=
    Units.map
      ((sepEquivAlgClosure E).symm.toRingHom.comp
        (unramifiedOutsideMaximalField E Ts).val.toRingHom).toMonoidHom
  let rootsToSep : rootsOfUnity (ℓ ^ 1) ↥(unramifiedOutsideMaximalField E Ts) →*
      rootsOfUnity ℓ (SeparableClosure E) :=
    { toFun := fun u ↦ ⟨fUnit u.1, (mem_rootsOfUnity ℓ (fUnit u.1)).mpr <| by
        have hu1 : u.1 ^ ℓ = 1 := by
          simpa only [pow_one] using (mem_rootsOfUnity (ℓ ^ 1) u.1).mp u.2
        rw [← map_pow, hu1, map_one]⟩
      map_one' := Subtype.ext (map_one fUnit)
      map_mul' := fun u₁ u₂ ↦ Subtype.ext (map_mul fUnit u₁.1 u₂.1) }
  { toFun := fun x ↦ Additive.ofMul (rootsToSep x.toMul)
    map_zero' := by
      change Additive.ofMul (rootsToSep 1) = 0
      rw [map_one, ofMul_one]
    map_add' := fun x y ↦ by
      change Additive.ofMul (rootsToSep (x.toMul * y.toMul)) = _
      rw [map_mul, ofMul_mul] }

private theorem kummerIncl_sClosureRootsToKummer {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] (Ts : Set (HeightOneSpectrum (𝓞 E)))
    (x : SClosureRootsAdd E Ts (ℓ ^ 1)) :
    kummerCoeffInclHom E ℓ (sClosureRootsToKummer Ts x) =
      sClosureUnitsCoeffHom E Ts
        (sClosureUnitsInclHom E Ts (sClosureRootsInclHom E Ts (pow_pos hℓ.out.pos 1) x)) := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [kummerCoeffInclHom_apply, toMul_kummerCoeffIncl,
    toMul_sClosureUnitsCoeffHom_coe, toMul_sClosureUnitsInclHom, toMul_sClosureRootsInclHom]
  rfl

private theorem sRamifiedMuToBr_mk_exists {E : Type} [Field E] [NumberField E]
    (Ts : Set (HeightOneSpectrum (𝓞 E))) {m : ℕ} (hm : 0 < m)
    (cw : Z2 (unramifiedOutsideGaloisGroup E Ts) (SClosureRootsAdd E Ts m)) :
    ∃ c_br : Z2 (AbsoluteGaloisGroup E) (UnitsCoeff E),
      sRamifiedMuToBr E Ts hm (H2pi _ _ cw) = unitsRepH2Equiv E (H2pi _ _ c_br) ∧
      ∀ g₁ g₂ : AbsoluteGaloisGroup E,
        c_br.1 (g₁, g₂) =
          sClosureUnitsCoeffHom E Ts
            (sClosureUnitsInclHom E Ts
              (sClosureRootsInclHom E Ts hm
                (cw.1 (absToOutsideHom E Ts g₁, absToOutsideHom E Ts g₂)))) := by
  let GT := unramifiedOutsideGaloisGroup E Ts
  let GE := AbsoluteGaloisGroup E
  let r1 := cocyclesMap2 GT (SClosureRootsAdd E Ts m) GT (SClosureUnitsAdd E Ts)
    (ContinuousMonoidHom.id GT) (sClosureRootsInclHom E Ts hm).toAddMonoidHom
    continuous_of_discreteTopology (fun g x ↦ (sClosureRootsInclHom E Ts hm).map_smul g x) cw
  let r2 := cocyclesMap2 GT (SClosureUnitsAdd E Ts) GT (SClosureFieldUnitsAdd E Ts)
    (ContinuousMonoidHom.id GT) (sClosureUnitsInclHom E Ts).toAddMonoidHom
    continuous_of_discreteTopology (fun g x ↦ (sClosureUnitsInclHom E Ts).map_smul g x) r1
  let r3 := cocyclesMap2 GT (SClosureFieldUnitsAdd E Ts) GE (UnitsCoeff E)
    (absToOutsideHom E Ts) (sClosureUnitsCoeffHom E Ts) continuous_of_discreteTopology
    (sClosureUnitsCoeffHom_smul E Ts) r2
  refine ⟨r3, ?_, fun g₁ g₂ ↦ ?_⟩
  · rw [sRamifiedMuToBr_apply, sClosureToBr_apply]
    refine congrArg (unitsRepH2Equiv E) ?_
    have h1 := explicitCoeff2_mk GT (SClosureRootsAdd E Ts m)
      (sClosureRootsInclHom E Ts hm) continuous_of_discreteTopology cw
    have h2 := explicitCoeff2_mk GT (SClosureUnitsAdd E Ts)
      (sClosureUnitsInclHom E Ts) continuous_of_discreteTopology r1
    have h3 := explicitMap2_mk GT (SClosureFieldUnitsAdd E Ts) GE (UnitsCoeff E)
      (absToOutsideHom E Ts) (sClosureUnitsCoeffHom E Ts) continuous_of_discreteTopology
      (sClosureUnitsCoeffHom_smul E Ts) r2
    exact (congrArg _ ((congrArg _ h1).trans h2)).trans h3
  · have hr1 := cocyclesMap2_apply GT (SClosureFieldUnitsAdd E Ts) GE (UnitsCoeff E)
      (absToOutsideHom E Ts) (sClosureUnitsCoeffHom E Ts) continuous_of_discreteTopology
      (sClosureUnitsCoeffHom_smul E Ts) r2 g₁ g₂
    have hr2 := cocyclesMap2_apply GT (SClosureUnitsAdd E Ts) GT (SClosureFieldUnitsAdd E Ts)
      (ContinuousMonoidHom.id GT) (sClosureUnitsInclHom E Ts).toAddMonoidHom
      continuous_of_discreteTopology (fun g x ↦ (sClosureUnitsInclHom E Ts).map_smul g x) r1
      (absToOutsideHom E Ts g₁) (absToOutsideHom E Ts g₂)
    have hr3 := cocyclesMap2_apply GT (SClosureRootsAdd E Ts m) GT (SClosureUnitsAdd E Ts)
      (ContinuousMonoidHom.id GT) (sClosureRootsInclHom E Ts hm).toAddMonoidHom
      continuous_of_discreteTopology (fun g x ↦ (sClosureRootsInclHom E Ts hm).map_smul g x) cw
      (absToOutsideHom E Ts g₁) (absToOutsideHom E Ts g₂)
    exact hr1.trans (congrArg (sClosureUnitsCoeffHom E Ts)
      (hr2.trans (congrArg (sClosureUnitsInclHom E Ts) hr3)))

private theorem kummerInfl_map2_mk_exists {ℓ : ℕ}
    {E : Type} [Field E]
    (N : Subgroup (AbsoluteGaloisGroup E)) [N.Normal]
    {G₂ M₂ : Type} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
    [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    (φQ : (AbsoluteGaloisGroup E ⧸ N) →ₜ* G₂)
    (rHom : M₂ →+ FixedPoints.addSubgroup N (KummerCoeff E ℓ))
    (hr_cont : Continuous rHom)
    (hrf_smul : ∀ (q : AbsoluteGaloisGroup E ⧸ N) (x : M₂), rHom (φQ q • x) = q • rHom x)
    (cw : Z2 G₂ M₂) :
    ∃ c_lhs : Z2 (AbsoluteGaloisGroup E) (UnitsCoeff E),
      explicitCoeff2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (kummerCoeffInclHom E ℓ) continuous_of_discreteTopology
        (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) N
          (explicitMap2 G₂ M₂ (AbsoluteGaloisGroup E ⧸ N)
            (FixedPoints.addSubgroup N (KummerCoeff E ℓ))
            φQ rHom hr_cont hrf_smul (H2pi G₂ M₂ cw))) =
        H2pi (AbsoluteGaloisGroup E) (UnitsCoeff E) c_lhs ∧
      ∀ g₁ g₂ : AbsoluteGaloisGroup E,
        c_lhs.1 (g₁, g₂) =
          kummerCoeffInclHom E ℓ
            (rHom (cw.1 (φQ (QuotientGroup.mk g₁), φQ (QuotientGroup.mk g₂)))).1 := by
  let GE := AbsoluteGaloisGroup E
  let Fix := FixedPoints.addSubgroup N (KummerCoeff E ℓ)
  let cQ := cocyclesMap2 G₂ M₂ (GE ⧸ N) Fix φQ rHom hr_cont hrf_smul cw
  let cInf := cocyclesMap2 (GE ⧸ N) Fix GE (KummerCoeff E ℓ)
    (Subgroup.quotientMkContinuousMonoidHom N) Fix.subtype continuous_subtype_val
    (fun g m ↦ N.fixedPoints_subtype_quotientMk_smul g m) cQ
  let cOut := cocyclesMap2 GE (KummerCoeff E ℓ) GE (UnitsCoeff E)
    (ContinuousMonoidHom.id GE) (kummerCoeffInclHom E ℓ).toAddMonoidHom
    continuous_of_discreteTopology (fun g m ↦ (kummerCoeffInclHom E ℓ).map_smul g m) cInf
  refine ⟨cOut, ?_, fun g₁ g₂ ↦ ?_⟩
  · have h1 := explicitMap2_mk G₂ M₂ (GE ⧸ N) Fix φQ rHom hr_cont hrf_smul cw
    have h2 : explicitInfl2 GE (KummerCoeff E ℓ) N (H2pi (GE ⧸ N) Fix cQ) =
        H2pi GE (KummerCoeff E ℓ) cInf := explicitInfl2_mk GE (KummerCoeff E ℓ) N cQ
    have h3 := explicitCoeff2_mk GE (KummerCoeff E ℓ) (kummerCoeffInclHom E ℓ)
      continuous_of_discreteTopology cInf
    exact (congrArg _ ((congrArg _ h1).trans h2)).trans h3
  · have hl1 := cocyclesMap2_apply GE (KummerCoeff E ℓ) GE (UnitsCoeff E)
      (ContinuousMonoidHom.id GE) (kummerCoeffInclHom E ℓ).toAddMonoidHom
      continuous_of_discreteTopology (fun g m ↦ (kummerCoeffInclHom E ℓ).map_smul g m) cInf g₁ g₂
    have hl2 := cocyclesMap2_apply (GE ⧸ N) Fix GE (KummerCoeff E ℓ)
      (Subgroup.quotientMkContinuousMonoidHom N) Fix.subtype continuous_subtype_val
      (fun g m ↦ N.fixedPoints_subtype_quotientMk_smul g m) cQ g₁ g₂
    rw [Subgroup.quotientMkContinuousMonoidHom_apply,
      Subgroup.quotientMkContinuousMonoidHom_apply] at hl2
    have hl3 := cocyclesMap2_apply G₂ M₂ (GE ⧸ N) Fix φQ rHom hr_cont hrf_smul cw
      (QuotientGroup.mk g₁) (QuotientGroup.mk g₂)
    exact hl1.trans (congrArg (kummerCoeffInclHom E ℓ) (hl2.trans (congrArg Fix.subtype hl3)))

private theorem sClosureRootsToFixed_smul {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] (Ts : Set (HeightOneSpectrum (𝓞 E)))
    (hg_fix : ∀ (g : AbsoluteGaloisGroup E) (m : KummerCoeff E ℓ), g • m = m)
    (eFix : FixedPoints.addSubgroup (maximalUnramifiedSep E Ts).fixingSubgroup
      (KummerCoeff E ℓ) ≃+ KummerCoeff E ℓ)
    (φQ : (AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E Ts).fixingSubgroup) →ₜ*
      unramifiedOutsideGaloisGroup E Ts)
    (hφQ_mk : ∀ g : AbsoluteGaloisGroup E, φQ (QuotientGroup.mk g) = absToOutsideHom E Ts g)
    (q : AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E Ts).fixingSubgroup)
    (x : SClosureRootsAdd E Ts (ℓ ^ 1)) :
    eFix.symm (sClosureRootsToKummer Ts (φQ q • x)) =
      q • eFix.symm (sClosureRootsToKummer Ts x) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    have hq_triv : (QuotientGroup.mk g :
        AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E Ts).fixingSubgroup) •
        eFix.symm (sClosureRootsToKummer Ts x) =
        eFix.symm (sClosureRootsToKummer Ts x) :=
      Subtype.ext (hg_fix g _)
    rw [hq_triv, hφQ_mk g]
    apply eFix.injective
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    apply kummerCoeffIncl_injective E ℓ
    rw [← kummerCoeffInclHom_apply, ← kummerCoeffInclHom_apply,
      kummerIncl_sClosureRootsToKummer]
    have hs1 : absToOutsideHom E Ts g • sClosureRootsInclHom E Ts (pow_pos hℓ.out.pos 1) x =
        sClosureRootsInclHom E Ts (pow_pos hℓ.out.pos 1) (absToOutsideHom E Ts g • x) :=
      ((sClosureRootsInclHom E Ts (pow_pos hℓ.out.pos 1)).map_smul _ x).symm
    have hs2 : absToOutsideHom E Ts g • sClosureUnitsInclHom E Ts
        (sClosureRootsInclHom E Ts (pow_pos hℓ.out.pos 1) x) =
        sClosureUnitsInclHom E Ts
          (absToOutsideHom E Ts g • sClosureRootsInclHom E Ts (pow_pos hℓ.out.pos 1) x) :=
      ((sClosureUnitsInclHom E Ts).map_smul _ _).symm
    rw [← hs1, ← hs2, sClosureUnitsCoeffHom_smul, ← kummerIncl_sClosureRootsToKummer Ts x,
      kummerCoeffInclHom_apply, ← kummerCoeffIncl_equivariant,
      hg_fix g (sClosureRootsToKummer Ts x)]

private theorem unitsRep_infl_sClosureRoots_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] (Ts : Set (HeightOneSpectrum (𝓞 E)))
    (eFix : FixedPoints.addSubgroup (maximalUnramifiedSep E Ts).fixingSubgroup
      (KummerCoeff E ℓ) ≃+ KummerCoeff E ℓ)
    (heFix : ∀ x, (eFix x : KummerCoeff E ℓ) = x.1)
    (φQ : (AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E Ts).fixingSubgroup) →ₜ*
      unramifiedOutsideGaloisGroup E Ts)
    (hφQ_mk : ∀ g : AbsoluteGaloisGroup E, φQ (QuotientGroup.mk g) = absToOutsideHom E Ts g)
    (hrf_smul : ∀ (q : AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E Ts).fixingSubgroup)
      (x : SClosureRootsAdd E Ts (ℓ ^ 1)),
      eFix.symm (sClosureRootsToKummer Ts (φQ q • x)) =
        q • eFix.symm (sClosureRootsToKummer Ts x))
    (w : H2 (unramifiedOutsideGaloisGroup E Ts) (SClosureRootsAdd E Ts (ℓ ^ 1))) :
    unitsRepH2Equiv E
      (explicitCoeff2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (kummerCoeffInclHom E ℓ) continuous_of_discreteTopology
        (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
          (maximalUnramifiedSep E Ts).fixingSubgroup
          (explicitMap2 (unramifiedOutsideGaloisGroup E Ts) (SClosureRootsAdd E Ts (ℓ ^ 1))
            (AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E Ts).fixingSubgroup)
            (FixedPoints.addSubgroup (maximalUnramifiedSep E Ts).fixingSubgroup (KummerCoeff E ℓ))
            φQ (eFix.symm.toAddMonoidHom.comp (sClosureRootsToKummer Ts))
            continuous_of_discreteTopology hrf_smul w))) =
      sRamifiedMuToBr E Ts (pow_pos hℓ.out.pos 1) w := by
  induction w using QuotientAddGroup.induction_on with
  | H cw =>
    obtain ⟨c_l, hc_l, hval_l⟩ := kummerInfl_map2_mk_exists
      (maximalUnramifiedSep E Ts).fixingSubgroup φQ
      (eFix.symm.toAddMonoidHom.comp (sClosureRootsToKummer Ts))
      continuous_of_discreteTopology hrf_smul cw
    obtain ⟨c_r, hc_r, hval_r⟩ := sRamifiedMuToBr_mk_exists Ts (pow_pos hℓ.out.pos 1) cw
    have hc_eq : c_l = c_r := Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ by
      rw [hval_l g₁ g₂, hval_r g₁ g₂]
      change kummerCoeffInclHom E ℓ
        (eFix.symm (sClosureRootsToKummer Ts (cw.1 (φQ (QuotientGroup.mk g₁),
          φQ (QuotientGroup.mk g₂))))).1 = _
      rw [hφQ_mk g₁, hφQ_mk g₂, ← heFix, AddEquiv.apply_symm_apply]
      exact kummerIncl_sClosureRootsToKummer Ts _)
    exact (congrArg (unitsRepH2Equiv E) hc_l).trans
      ((congrArg (unitsRepH2Equiv E) (congrArg (H2pi _ _) hc_eq)).trans hc_r.symm)

private theorem le_natCard_infl_range_cyclotomic {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    (T : Finset (HeightOneSpectrum (𝓞 E)))
    (hTℓ : primesAboveSet E ℓ ⊆ (T : Set (HeightOneSpectrum (𝓞 E))))
    (hT_ne : T.Nonempty)
    (hg_fix : ∀ (g : AbsoluteGaloisGroup E) (m : KummerCoeff E ℓ), g • m = m)
    (eFix : FixedPoints.addSubgroup (maximalUnramifiedSep E (T : Set _)).fixingSubgroup
      (KummerCoeff E ℓ) ≃+ KummerCoeff E ℓ)
    (heFix : ∀ x, (eFix x : KummerCoeff E ℓ) = x.1)
    (qTopEquiv : (AbsoluteGaloisGroup E ⧸
      (maximalUnramifiedSep E (T : Set _)).fixingSubgroup) ≃ₜ*
        unramifiedOutsideGaloisGroup E (T : Set _))
    (hq_mk : ∀ g : AbsoluteGaloisGroup E,
      qTopEquiv (QuotientGroup.mk g) = absToOutsideHom E (T : Set _) g) :
    ℓ ^ (T.card - 1) ≤
      Nat.card (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E (T : Set _)).fixingSubgroup).range := by
  let Ts : Set (HeightOneSpectrum (𝓞 E)) := (T : Set (HeightOneSpectrum (𝓞 E)))
  let NE := (maximalUnramifiedSep E Ts).fixingSubgroup
  let infl := explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE
  have _ : Finite (H2 (AbsoluteGaloisGroup E ⧸ NE)
      (FixedPoints.addSubgroup NE (KummerCoeff E ℓ))) :=
    finite_h2_kummer_quotient E ℓ T.finite_toSet hTℓ
  let ZeroTup := PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.sBrauerZeroSumTuple T ℓ
  have hcard_zt : Nat.card ZeroTup = ℓ ^ (T.card - 1) :=
    PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.natCard_sBrauerZeroSumTuple_of_nonempty
      hT_ne hℓ.out.ne_zero
  let φQ : (AbsoluteGaloisGroup E ⧸ NE) →ₜ* unramifiedOutsideGaloisGroup E Ts :=
    { toMonoidHom := qTopEquiv.toMulEquiv.toMonoidHom
      continuous_toFun := qTopEquiv.continuous_toFun }
  have hrf_smul : ∀ (q : AbsoluteGaloisGroup E ⧸ NE) (x : SClosureRootsAdd E Ts (ℓ ^ 1)),
      eFix.symm (sClosureRootsToKummer Ts (φQ q • x)) =
        q • eFix.symm (sClosureRootsToKummer Ts x) :=
    sClosureRootsToFixed_smul Ts hg_fix eFix φQ hq_mk
  have hex_y : ∀ α : ZeroTup, ∃ y : infl.range,
      ∀ v : T, finiteInvAt E v.1 (unitsRepH2Equiv E
        (explicitCoeff2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
          (kummerCoeffInclHom E ℓ) continuous_of_discreteTopology y.1)) =
        (α.1 v : AddCircle (1 : ℚ)) := fun α ↦ by
    have hα_tors : ∀ v : T, (ℓ ^ 1) • (α.1 v : AddCircle (1 : ℚ)) = 0 := fun v ↦ by
      rw [pow_one]
      exact AddSubgroup.torsionBy.nsmul_iff.mp (α.1 v).2
    have hα_sum : ∑ v : T, (α.1 v : AddCircle (1 : ℚ)) = 0 :=
      PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.mem_sBrauerZeroSumTuple_iff.mp α.2
    obtain ⟨w, hw⟩ := exists_sRamifiedMuCohomology_of_sum_inv_eq_zero T hTℓ 1
      (fun v ↦ (α.1 v : AddCircle (1 : ℚ))) hα_tors hα_sum
    let wQ := explicitMap2 (unramifiedOutsideGaloisGroup E Ts) (SClosureRootsAdd E Ts (ℓ ^ 1))
      (AbsoluteGaloisGroup E ⧸ NE) (FixedPoints.addSubgroup NE (KummerCoeff E ℓ))
      φQ (eFix.symm.toAddMonoidHom.comp (sClosureRootsToKummer Ts))
      continuous_of_discreteTopology hrf_smul w
    refine ⟨⟨infl wQ, ⟨wQ, rfl⟩⟩, fun v ↦ ?_⟩
    rw [unitsRep_infl_sClosureRoots_eq Ts eFix heFix φQ hq_mk hrf_smul w, hw v]
  choose yOf hyOf using hex_y
  have hinj_y : Function.Injective yOf := fun α₁ α₂ heq ↦ by
    ext v
    have h1 := hyOf α₁ v
    have h2 := hyOf α₂ v
    rw [heq] at h1
    exact h1.symm.trans h2
  have _ : Finite infl.range := Finite.of_surjective _ infl.rangeRestrict_surjective
  rw [← hcard_zt]
  exact Nat.card_le_card_of_injective yOf hinj_y

private theorem natCard_h2_modOne_cyclotomic {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {E : Type} [Field E] [NumberField E] {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ)
    (T : Finset (HeightOneSpectrum (𝓞 E)))
    (hTℓ : primesAboveSet E ℓ ⊆ (T : Set (HeightOneSpectrum (𝓞 E)))) (r : ℤ) :
    Nat.card (H2 (unramifiedOutsideGaloisGroup E (T : Set (HeightOneSpectrum (𝓞 E))))
      (ModPowTateTwist
        (unramifiedOutsideCyclotomicChar ℓ E (T : Set (HeightOneSpectrum (𝓞 E))) hTℓ) r 1)) =
      Nat.card (powMonoidHom ℓ :
        ClassGroup ((T : Set (HeightOneSpectrum (𝓞 E))).integer E) →*
          ClassGroup ((T : Set (HeightOneSpectrum (𝓞 E))).integer E)).ker *
        ℓ ^ (T.card - 1) := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
  let Ts : Set (HeightOneSpectrum (𝓞 E)) := (T : Set (HeightOneSpectrum (𝓞 E)))
  let GT := unramifiedOutsideGaloisGroup E Ts
  let χT := unramifiedOutsideCyclotomicChar ℓ E Ts hTℓ
  let NE := (maximalUnramifiedSep E Ts).fixingSubgroup
  have hζ_sep : IsPrimitiveRoot (algebraMap E (SeparableClosure E) ζ) (ℓ ^ 1) := by
    rw [pow_one]
    exact hζ.map_of_injective (algebraMap E (SeparableClosure E)).injective
  let ζu : (SeparableClosure E)ˣ :=
    Units.mk0 (algebraMap E (SeparableClosure E) ζ) (hζ_sep.ne_zero (NeZero.ne (ℓ ^ 1)))
  have hζu : IsPrimitiveRoot ζu (ℓ ^ 1) := IsPrimitiveRoot.coe_units_iff.mp hζ_sep
  have htriv_r : ∀ (g : GT) (x : ModPowTateTwist χT r 1), g • x = x := fun g x ↦ by
    apply ModPowTateTwist.ext
    have h1 := mod_one_cyclotomic_eq_one hζ hTℓ g
    have hu1 : Units.map (PadicInt.toZModPow 1).toMonoidHom (χT g) = 1 := Units.ext h1
    have hpow1 : Units.map (PadicInt.toZModPow 1).toMonoidHom (charPow χT r g) = 1 := by
      rw [charPow_apply, map_zpow, hu1, one_zpow]
    have hscal : PadicInt.toZModPow 1 ((charPow χT r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 :=
      congrArg Units.val hpow1
    rw [ModPowTateTwist.val_smul, charScalar_apply, hscal, one_mul]
  have hζ_prim : IsPrimitiveRoot ζu ℓ := by rwa [pow_one] at hζu
  let eMu : ZMod ℓ ≃+ KummerCoeff E ℓ := hζ_prim.zmodEquivRootsOfUnity
  have hg_fix : ∀ (g : AbsoluteGaloisGroup E) (m : KummerCoeff E ℓ), g • m = m := fun g m ↦ by
    let k : ZMod ℓ := eMu.symm m
    have hm : m = eMu (k.val : ZMod ℓ) := by
      rw [ZMod.natCast_zmod_val, AddEquiv.apply_symm_apply]
    rw [hm]
    apply Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    have hcoe := hζ_prim.coe_zmodEquivRootsOfUnity_apply_natCast k.val
    change g (((((eMu (k.val : ZMod ℓ)).toMul : rootsOfUnity ℓ (SeparableClosure E)) :
        (SeparableClosure E)ˣ) : SeparableClosure E)) = _
    rw [hcoe, Units.val_pow_eq_pow_val]
    change g ((algebraMap E (SeparableClosure E) ζ) ^ k.val) =
      (algebraMap E (SeparableClosure E) ζ) ^ k.val
    rw [map_pow, g.commutes ζ]
  let eFix : FixedPoints.addSubgroup NE (KummerCoeff E ℓ) ≃+ KummerCoeff E ℓ :=
    { toFun := Subtype.val
      invFun := fun m ↦
        ⟨m, (FixedPoints.mem_addSubgroup NE (KummerCoeff E ℓ) m).mpr fun u ↦ hg_fix u.1 m⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hq_triv : ∀ (q : AbsoluteGaloisGroup E ⧸ NE)
      (m : FixedPoints.addSubgroup NE (KummerCoeff E ℓ)), q • m = m := fun q m ↦ by
    induction q using QuotientGroup.induction_on with
    | H g => exact Subtype.ext (hg_fix g m.1)
  have hker_abs : (absToOutsideHom E Ts).toMonoidHom.ker = NE := ker_absToOutside_eq_sepFixing Ts
  let qMulEquiv : (AbsoluteGaloisGroup E ⧸ NE) ≃* GT :=
    (QuotientGroup.quotientMulEquivOfEq hker_abs.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (absToOutsideHom E Ts).toMonoidHom
        (surjective_absToOutsideHom E Ts))
  have hq_cont : Continuous qMulEquiv :=
    (QuotientGroup.isQuotientMap_mk NE).continuous_iff.mpr (absToOutsideHom E Ts).continuous
  have _ : T2Space GT := krullTopology_t2
  let qTopEquiv : (AbsoluteGaloisGroup E ⧸ NE) ≃ₜ* GT :=
    { toMulEquiv := qMulEquiv
      continuous_toFun := hq_cont
      continuous_invFun :=
        (Continuous.homeoOfEquivCompactToT2 (f := qMulEquiv.toEquiv) hq_cont).symm.continuous }
  have hq_mk : ∀ g : AbsoluteGaloisGroup E,
      qTopEquiv (QuotientGroup.mk g) = absToOutsideHom E Ts g := fun g ↦ by
    change qMulEquiv (QuotientGroup.mk g) = absToOutsideHom E Ts g
    rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
    exact QuotientGroup.quotientKerEquivOfSurjective_apply_mk
      (absToOutsideHom E Ts).toMonoidHom (surjective_absToOutsideHom E Ts) g
  let eCoeff : ModPowTateTwist χT r 1 ≃+ FixedPoints.addSubgroup NE (KummerCoeff E ℓ) :=
    (ModPowTateTwist.toZModAddEquiv χT r 1).trans
      ((ZMod.ringEquivCongr (pow_one ℓ)).toAddEquiv.trans (eMu.trans eFix.symm))
  let eH2_Q := explicitMap2Equiv GT (ModPowTateTwist χT r 1)
    (AbsoluteGaloisGroup E ⧸ NE) (FixedPoints.addSubgroup NE (KummerCoeff E ℓ))
    qTopEquiv eCoeff continuous_of_discreteTopology continuous_of_discreteTopology
    (fun q x ↦ by rw [htriv_r (qTopEquiv q) x, hq_triv q (eCoeff x)])
  have _ : Finite (H2 (AbsoluteGaloisGroup E ⧸ NE)
      (FixedPoints.addSubgroup NE (KummerCoeff E ℓ))) :=
    finite_h2_kummer_quotient E ℓ T.finite_toSet hTℓ
  let infl := explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE
  have hcard_ker : Nat.card infl.ker =
      Nat.card (powMonoidHom ℓ :
        ClassGroup (Ts.integer E) →* ClassGroup (Ts.integer E)).ker := by
    let pS : KummerRamification.sClassGroup (𝓞 E) Ts →* KummerRamification.sClassGroup (𝓞 E) Ts :=
      powMonoidHom ℓ
    let pC : ClassGroup (Ts.integer E) →* ClassGroup (Ts.integer E) := powMonoidHom ℓ
    have hk1 : Nat.card infl.ker = Nat.card (KummerRamification.sClassGroup (𝓞 E) Ts ⧸ pS.range) :=
      (Nat.card_congr (transgressionClassEquiv E ℓ hTℓ).toEquiv).trans
        (Nat.card_congr (@Additive.toMul (KummerRamification.sClassGroup (𝓞 E) Ts ⧸ pS.range)))
    let eqCl := (KummerRamification.sClassGroupEquivIntegerClassGroup (𝓞 E) E Ts).symm
    have hrange_eq : Subgroup.map eqCl.toMonoidHom pS.range = pC.range := by
      ext c
      change (∃ a, (∃ x, x ^ ℓ = a) ∧ eqCl a = c) ↔ ∃ y, y ^ ℓ = c
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨eqCl x, (map_pow eqCl x ℓ).symm⟩
      · rintro ⟨y, rfl⟩
        refine ⟨(eqCl.symm y) ^ ℓ, ⟨eqCl.symm y, rfl⟩, ?_⟩
        rw [map_pow, eqCl.apply_symm_apply]
    have hq_eq : Nat.card (KummerRamification.sClassGroup (𝓞 E) Ts ⧸ pS.range) =
        Nat.card (ClassGroup (Ts.integer E) ⧸ pC.range) :=
      Nat.card_congr (QuotientGroup.congr pS.range pC.range eqCl hrange_eq).toEquiv
    exact hk1.trans (hq_eq.trans
      (PaperLib.GaloisCohomology.KummerSelmer.natCard_sClassGroup_quotient_pow_eq_ker E T ℓ))
  have hT_ne : T.Nonempty := by
    obtain ⟨v, hv⟩ := (EtaleSelmer.nonempty_and_finite_primesAboveSet E ℓ).1
    exact ⟨v, Finset.mem_coe.mp (hTℓ hv)⟩
  have hgcd1 : Nat.gcd ℓ 2 = 1 :=
    (hℓ.out.coprime_iff_not_dvd.mpr fun hdvd ↦
      hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).mp hdvd)).gcd_eq_one
  have hcoe : T.finite_toSet.toFinset = T :=
    Finset.ext fun v ↦ (Set.Finite.mem_toFinset _).trans Finset.mem_coe
  have hcard_sbr : Nat.card (GaloisCohomology.BrauerTorsion.sBrauerTorsion E T ℓ) =
      ℓ ^ (T.card - 1) := by
    rw [GaloisCohomology.BrauerTorsion.natCard_sBrauerTorsion E ℓ hT_ne, hgcd1, one_pow, mul_one]
  have hle_range : Nat.card infl.range ≤ ℓ ^ (T.card - 1) := by
    have hℓU : IsUnit (ℓ : E) := IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
    let toSBr : infl.range → GaloisCohomology.BrauerTorsion.sBrauerTorsion E T ℓ :=
      fun y ↦ ⟨h2MuToBr ℓ E (muNRepH2Equiv ℓ E y.1), by
        obtain ⟨z, hz⟩ := y.2
        rw [← hz, ← hcoe]
        exact infl2_mem_sBrauerTorsion E ℓ T.finite_toSet z⟩
    have hinj : Function.Injective toSBr := fun y₁ y₂ heq ↦
      Subtype.ext ((muNRepH2Equiv ℓ E).injective
        (h2MuToBr_injective ℓ E hℓU (congrArg Subtype.val heq)))
    have _ : Finite (GaloisCohomology.BrauerTorsion.sBrauerTorsion E T ℓ) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_sbr]; exact pow_ne_zero _ hℓ.out.ne_zero)
    rw [← hcard_sbr]
    exact Nat.card_le_card_of_injective toSBr hinj
  have hge_range : ℓ ^ (T.card - 1) ≤ Nat.card infl.range :=
    le_natCard_infl_range_cyclotomic T hTℓ hT_ne hg_fix eFix (fun _ ↦ rfl) qTopEquiv hq_mk
  have hcard_range : Nat.card infl.range = ℓ ^ (T.card - 1) := le_antisymm hle_range hge_range
  have hc1 := Nat.card_congr eH2_Q.toEquiv
  have hc2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup infl.ker
  have hc3 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange infl).toEquiv
  exact hc1.trans (hc2.trans ((congrArg₂ (· * ·) (hc3.trans hcard_range) hcard_ker).trans
    (mul_comm _ _)))

private theorem nat_euler_mul_step {a0 a1 a2 b0 b1 b2 c0 c1 c2 p1 pn : ℕ}
    (hpos : 0 < a1 * c1)
    (hmul : (b0 * b2) * (a1 * c1) = (a0 * a2) * (c0 * c2) * b1)
    (ha : a0 * a2 * p1 = a1) (hc : c0 * c2 * pn = c1) :
    b0 * b2 * (p1 * pn) = b1 := by
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (b0 * b2 * (p1 * pn)) * (a1 * c1)
      = ((b0 * b2) * (a1 * c1)) * (p1 * pn) := by ring
    _ = ((a0 * a2) * (c0 * c2) * b1) * (p1 * pn) := by rw [hmul]
    _ = (a0 * a2 * p1) * (c0 * c2 * pn) * b1 := by ring
    _ = b1 * (a1 * c1) := by rw [ha, hc]; ring

private def outsideEquivSRamified (E : Type*) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    unramifiedOutsideGaloisGroup E S ≃ₜ* EtaleSelmer.sRamifiedGaloisGroup E S :=
  have hM : unramifiedOutsideMaximalField E S =
      EtaleSelmer.maximalUnramifiedField E S :=
    (Iwasawa.unramifiedOutsideMaximalField_def E S).trans
      (EtaleSelmer.unramifiedOutsideMaximalField_eq_sSup E S).symm
  { toFun := subextResHom hM.symm.le
    invFun := subextResHom hM.le
    left_inv := fun g ↦ by
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) g
      simp only [subextResHom_restrictNormal]
    right_inv := fun g ↦ by
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) g
      simp only [subextResHom_restrictNormal]
    map_mul' := map_mul (subextResHom hM.symm.le)
    continuous_toFun := (subextResHom hM.symm.le).continuous
    continuous_invFun := (subextResHom hM.le).continuous }

private theorem outsideEquivSRamified_symm_char {ℓ : ℕ} [Fact ℓ.Prime]
    (E : Type*) [Field E] [NumberField E] {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSℓ : primesAboveSet E ℓ ⊆ S) (g : EtaleSelmer.sRamifiedGaloisGroup E S) :
    unramifiedOutsideCyclotomicChar ℓ E S hSℓ ((outsideEquivSRamified E S).symm g) =
      EtaleSelmer.sRamifiedCyclotomicChar ℓ E S hSℓ g := by
  have hM : unramifiedOutsideMaximalField E S =
      EtaleSelmer.maximalUnramifiedField E S :=
    (Iwasawa.unramifiedOutsideMaximalField_def E S).trans
      (EtaleSelmer.unramifiedOutsideMaximalField_eq_sSup E S).symm
  obtain ⟨σ, rfl⟩ := EtaleSelmer.surjective_sRamifiedMk E S g
  let σG : Gal(AlgebraicClosure E/E) := σ
  have hs : (outsideEquivSRamified E S).symm (EtaleSelmer.sRamifiedMk E S σ) =
      AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField E S) σG := by
    rw [EtaleSelmer.sRamifiedMk_apply]
    exact subextResHom_restrictNormal hM.le σG
  rw [hs, unramifiedOutsideChar_mk, EtaleSelmer.sRamifiedCyclotomicChar_mk]

private theorem euler_natCard_modPow_cyclotomic {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {E : Type} [Field E] [NumberField E] {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ)
    (T : Finset (HeightOneSpectrum (𝓞 E)))
    (hTℓ : primesAboveSet E ℓ ⊆ (T : Set (HeightOneSpectrum (𝓞 E)))) (r : ℤ) (n : ℕ) :
    Nat.card (H0 (unramifiedOutsideGaloisGroup E (T : Set (HeightOneSpectrum (𝓞 E))))
      (ModPowTateTwist
        (unramifiedOutsideCyclotomicChar ℓ E (T : Set (HeightOneSpectrum (𝓞 E))) hTℓ) r n)) *
      Nat.card (H2 (unramifiedOutsideGaloisGroup E (T : Set (HeightOneSpectrum (𝓞 E))))
        (ModPowTateTwist
          (unramifiedOutsideCyclotomicChar ℓ E (T : Set (HeightOneSpectrum (𝓞 E))) hTℓ) r n)) *
      (ℓ ^ n) ^ Fintype.card (InfinitePlace E) =
    Nat.card (H1 (unramifiedOutsideGaloisGroup E (T : Set (HeightOneSpectrum (𝓞 E))))
      (ModPowTateTwist
        (unramifiedOutsideCyclotomicChar ℓ E (T : Set (HeightOneSpectrum (𝓞 E))) hTℓ) r n)) := by
  let Ts : Set (HeightOneSpectrum (𝓞 E)) := (T : Set (HeightOneSpectrum (𝓞 E)))
  let GT := unramifiedOutsideGaloisGroup E Ts
  let χT := unramifiedOutsideCyclotomicChar ℓ E Ts hTℓ
  let rInf := Fintype.card (InfinitePlace E)
  let eGT := outsideEquivSRamified E Ts
  have hχ_eGT : ∀ g₂ : EtaleSelmer.sRamifiedGaloisGroup E Ts,
      χT (eGT.symm g₂) = EtaleSelmer.sRamifiedCyclotomicChar ℓ E Ts hTℓ g₂ :=
    outsideEquivSRamified_symm_char E hTℓ
  have hfin_H1 : ∀ m : ℕ, Finite (H1 GT (ModPowTateTwist χT r m)) := fun m ↦ by
    let eC : ModPowTateTwist χT r m ≃+
        ModPowTateTwist (EtaleSelmer.sRamifiedCyclotomicChar ℓ E Ts hTℓ) r m :=
      { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let e1 := explicitMap1Equiv GT _ (EtaleSelmer.sRamifiedGaloisGroup E Ts) _
      eGT.symm eC continuous_of_discreteTopology continuous_of_discreteTopology
      (fun g₂ x ↦ ModPowTateTwist.ext <| by
        change (eGT.symm g₂ • x).val = (g₂ • (⟨x.val⟩ : ModPowTateTwist _ r m)).val
        rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply, charScalar_apply,
          charPow_apply, charPow_apply, hχ_eGT g₂])
    have _ : Finite (H1 (EtaleSelmer.sRamifiedGaloisGroup E Ts)
        (ModPowTateTwist (EtaleSelmer.sRamifiedCyclotomicChar ℓ E Ts hTℓ) r m)) :=
      EtaleSelmer.finite_h1_modPowTateTwist_unramifiedOutside ℓ E T hTℓ r m
    exact Finite.of_equiv _ e1.symm.toEquiv
  have hbase1 :
      Nat.card (H0 GT (ModPowTateTwist χT r 1)) *
        Nat.card (H2 GT (ModPowTateTwist χT r 1)) * (ℓ ^ 1) ^ rInf =
      Nat.card (H1 GT (ModPowTateTwist χT r 1)) := by
    have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    have _ : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
    have htriv_r : ∀ (g : GT) (x : ModPowTateTwist χT r 1), g • x = x := fun g x ↦ by
      apply ModPowTateTwist.ext
      have h1 := mod_one_cyclotomic_eq_one hζ hTℓ g
      have hu1 : Units.map (PadicInt.toZModPow 1).toMonoidHom (χT g) = 1 := Units.ext h1
      have hpow1 : Units.map (PadicInt.toZModPow 1).toMonoidHom (charPow χT r g) = 1 := by
        rw [charPow_apply, map_zpow, hu1, one_zpow]
      have hscal : PadicInt.toZModPow 1 ((charPow χT r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 :=
        congrArg Units.val hpow1
      rw [ModPowTateTwist.val_smul, charScalar_apply, hscal, one_mul]
    have htriv_1 : ∀ (g : GT) (x : ModPowTateTwist χT 1 1), g • x = x := fun g x ↦ by
      apply ModPowTateTwist.ext
      rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_one,
        mod_one_cyclotomic_eq_one hζ hTℓ g, one_mul]
    have hH0 : Nat.card (H0 GT (ModPowTateTwist χT r 1)) = ℓ := by
      let e0 : FixedPoints.addSubgroup GT (ModPowTateTwist χT r 1) ≃+ ZMod ℓ :=
        (AddEquiv.ofBijective (FixedPoints.addSubgroup GT (ModPowTateTwist χT r 1)).subtype
          ⟨Subtype.val_injective, fun x ↦
            ⟨⟨x, (FixedPoints.mem_addSubgroup GT _ x).mpr fun g ↦ htriv_r g x⟩, rfl⟩⟩).trans
          ((ModPowTateTwist.toZModAddEquiv χT r 1).trans
            (ZMod.ringEquivCongr (pow_one ℓ)).toAddEquiv)
      rw [Nat.card_congr e0.toEquiv, Nat.card_zmod]
    let eTw : ModPowTateTwist χT r 1 ≃+
        ModPowTateTwist (EtaleSelmer.sRamifiedCyclotomicChar ℓ E Ts hTℓ) 1 1 :=
      { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let eH1 := explicitMap1Equiv GT (ModPowTateTwist χT r 1)
      (EtaleSelmer.sRamifiedGaloisGroup E Ts) _ eGT.symm eTw
      continuous_of_discreteTopology continuous_of_discreteTopology
      (fun g₂ x ↦ ModPowTateTwist.ext <| by
        rw [htriv_r (eGT.symm g₂) x]
        change x.val = (g₂ • (⟨x.val⟩ : ModPowTateTwist _ 1 1)).val
        rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_one, ← hχ_eGT g₂,
          mod_one_cyclotomic_eq_one hζ hTℓ (eGT.symm g₂), one_mul])
    have hmu : Nat.card (rootsOfUnity (ℓ ^ 1) E) = ℓ := by
      let ζu : Eˣ := Units.mk0 ζ (hζ.ne_zero hℓ.out.ne_zero)
      have hζu : IsPrimitiveRoot ζu ℓ := IsPrimitiveRoot.coe_units_iff.mp hζ
      let ePow1 : rootsOfUnity ℓ E ≃* rootsOfUnity (ℓ ^ 1) E :=
        { toFun := fun u ↦ ⟨u.1, by
            rw [mem_rootsOfUnity, pow_one]
            exact (mem_rootsOfUnity _ _).mp u.2⟩
          invFun := fun u ↦ ⟨u.1, by
            rw [mem_rootsOfUnity]
            simpa only [pow_one] using (mem_rootsOfUnity _ _).mp u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have heq := (hζu.zmodEquivRootsOfUnity.toEquiv.trans
        (Additive.toMul.trans (ePow1.toEquiv)))
      rw [← Nat.card_congr heq, Nat.card_zmod]
    have hH1 : Nat.card (H1 GT (ModPowTateTwist χT r 1)) =
        ℓ * ℓ ^ (T.card + rInf - 1) *
          Nat.card (powMonoidHom ℓ :
            ClassGroup (Ts.integer E) →* ClassGroup (Ts.integer E)).ker := by
      rw [Nat.card_congr eH1.toEquiv,
        (EtaleSelmer.natCard_h1ModPowOne_unramifiedOutside ℓ E T hTℓ 1).2, hmu, pow_one]
    have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr (by
      obtain ⟨v, hv⟩ := (EtaleSelmer.nonempty_and_finite_primesAboveSet E ℓ).1
      exact ⟨v, Finset.mem_coe.mp (hTℓ hv)⟩)
    have hexp : (T.card - 1) + rInf = T.card + rInf - 1 := by omega
    rw [hH0, natCard_h2_modOne_cyclotomic hℓ2 hζ T hTℓ r, hH1, pow_one]
    calc ℓ * (Nat.card (powMonoidHom ℓ : ClassGroup (Ts.integer E) →* _).ker *
          ℓ ^ (T.card - 1)) * ℓ ^ rInf
        = ℓ * (ℓ ^ (T.card - 1) * ℓ ^ rInf) *
            Nat.card (powMonoidHom ℓ : ClassGroup (Ts.integer E) →* _).ker := by ring
      _ = ℓ * ℓ ^ (T.card + rInf - 1) *
            Nat.card (powMonoidHom ℓ : ClassGroup (Ts.integer E) →* _).ker := by
          rw [← pow_add, hexp]
  induction n with
  | zero =>
    have _ : Subsingleton (H0 GT (ModPowTateTwist χT r 0)) := inferInstance
    have _ : Subsingleton (H1 GT (ModPowTateTwist χT r 0)) :=
      subsingleton_H1_of_subsingleton_coefficients GT _
    have _ : Subsingleton (H2 GT (ModPowTateTwist χT r 0)) :=
      subsingleton_H2_of_subsingleton_coefficients GT _
    rw [Nat.card_unique, Nat.card_unique, Nat.card_unique, pow_zero, one_pow, mul_one, mul_one]
  | succ n ih =>
    let S := bocksteinShortExact χT r 1 n
    have hsurj2 : Function.Surjective
        (explicitCoeff2 GT (ModPowTateTwist χT r (n + 1)) S.projDistribMulActionHom
          continuous_of_discreteTopology) := by
      let toPow (m : ℕ) : ModPadicTateTwist χT m r →+[GT] ModPowTateTwist χT r m :=
        { toFun := fun x ↦ ⟨x.val⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun g x ↦ ModPowTateTwist.ext <| by
            change (g • x).val = (g • (⟨x.val⟩ : ModPowTateTwist χT r m)).val
            rw [ModPadicTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply,
              charPow_apply] }
      let fromPow (m : ℕ) : ModPowTateTwist χT r m →+[GT] ModPadicTateTwist χT m r :=
        { toFun := fun y ↦ ⟨y.val⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun g y ↦ ModPadicTateTwist.ext <| by
            change (g • y).val = (g • (⟨y.val⟩ : ModPadicTateTwist χT m r)).val
            rw [ModPowTateTwist.val_smul, ModPadicTateTwist.val_smul, charScalar_apply,
              charPow_apply] }
      intro y
      obtain ⟨x₀, hx₀⟩ := surjective_castHom_h2_modPadicTateTwist hℓ2 E Ts hTℓ n r
        (explicitCoeff2 GT (ModPowTateTwist χT r n) (fromPow n) continuous_of_discreteTopology y)
      refine ⟨explicitCoeff2 GT (ModPadicTateTwist χT (n + 1) r) (toPow (n + 1))
        continuous_of_discreteTopology x₀, ?_⟩
      have hinj_from : Function.Injective
          (explicitCoeff2 GT (ModPowTateTwist χT r n) (fromPow n) continuous_of_discreteTopology) :=
        (explicitCoeff2_bijective GT (ModPowTateTwist χT r n)
          ⟨fun _ _ h ↦ ModPowTateTwist.ext (congrArg ModPadicTateTwist.val h),
           fun z ↦ ⟨⟨z.val⟩, rfl⟩⟩).1
      apply hinj_from
      have hcomp1 := explicitCoeff2_comp GT (ModPowTateTwist χT r (n + 1))
        S.projDistribMulActionHom (fromPow n)
        continuous_of_discreteTopology continuous_of_discreteTopology
      have hcomp2 := explicitCoeff2_comp GT (ModPadicTateTwist χT (n + 1) r)
        (toPow (n + 1)) ((fromPow n).comp S.projDistribMulActionHom)
        continuous_of_discreteTopology continuous_of_discreteTopology
      have hhom_eq : ((fromPow n).comp S.projDistribMulActionHom).comp (toPow (n + 1)) =
          ModPadicTateTwist.castHom χT r (Nat.le_succ n) := by
        ext z
        rw [DistribMulActionHom.comp_apply, DistribMulActionHom.comp_apply,
          S.projDistribMulActionHom_apply]
        change (S.proj (⟨z.val⟩ : ModPowTateTwist χT r (n + 1))).val =
          (ModPadicTateTwist.castHom χT r (Nat.le_succ n) z).val
        rw [bocksteinShortExact_proj_apply, val_modPowReduce, ModPadicTateTwist.val_castHom]
      have hcongr : ∀ (f : ModPadicTateTwist χT (n + 1) r →+[GT] ModPadicTateTwist χT n r)
          (hf : Continuous f), f = ModPadicTateTwist.castHom χT r (Nat.le_succ n) →
          explicitCoeff2 GT _ f hf x₀ =
            explicitCoeff2 GT _ (ModPadicTateTwist.castHom χT r (Nat.le_succ n))
              continuous_of_discreteTopology x₀ := by
        rintro _ _ rfl
        rfl
      have happ1 := DFunLike.congr_fun hcomp1
        (explicitCoeff2 GT (ModPadicTateTwist χT (n + 1) r) (toPow (n + 1))
          continuous_of_discreteTopology x₀)
      have happ2 := DFunLike.congr_fun hcomp2 x₀
      have happ3 := hcongr _
        (continuous_of_discreteTopology.comp continuous_of_discreteTopology) hhom_eq
      rw [AddMonoidHom.comp_apply] at happ1 happ2
      exact happ1.symm.trans (happ2.symm.trans (happ3.trans hx₀))
    have halt := AddMonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact
      (explicitCoeff0 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r 1)
        S.inclDistribMulActionHom)
      (explicitCoeff0 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r (n + 1))
        S.projDistribMulActionHom)
      S.explicitDelta0
      (explicitCoeff1 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r 1)
        S.inclDistribMulActionHom continuous_of_discreteTopology)
      (explicitCoeff1 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r (n + 1))
        S.projDistribMulActionHom continuous_of_discreteTopology)
      S.explicitDelta1
      (explicitCoeff2 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r 1)
        S.inclDistribMulActionHom continuous_of_discreteTopology)
      (explicitCoeff2 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r (n + 1))
        S.projDistribMulActionHom continuous_of_discreteTopology)
      S.explicitLongExact_H0A S.explicitLongExact_H0B S.explicitLongExact_H0C
      S.explicitLongExact_H1A S.explicitLongExact_H1B S.explicitLongExact_H1C
      S.explicitLongExact_H2A S.explicitLongExact_H2B hsurj2
    have hmul : (Nat.card (H0 GT (ModPowTateTwist χT r (n + 1))) *
        Nat.card (H2 GT (ModPowTateTwist χT r (n + 1)))) *
        (Nat.card (H1 GT (ModPowTateTwist χT r 1)) *
          Nat.card (H1 GT (ModPowTateTwist χT r n))) =
        (Nat.card (H0 GT (ModPowTateTwist χT r 1)) *
          Nat.card (H2 GT (ModPowTateTwist χT r 1))) *
          (Nat.card (H0 GT (ModPowTateTwist χT r n)) *
            Nat.card (H2 GT (ModPowTateTwist χT r n))) *
          Nat.card (H1 GT (ModPowTateTwist χT r (n + 1))) := by
      let a0 := Nat.card (H0 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r 1))
      let b0 := Nat.card (H0 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r (n + 1)))
      let c0 := Nat.card (H0 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r n))
      let a1 := Nat.card (H1 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r 1))
      let b1 := Nat.card (H1 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r (n + 1)))
      let c1 := Nat.card (H1 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r n))
      let a2 := Nat.card (H2 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r 1))
      let b2 := Nat.card (H2 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r (n + 1)))
      let c2 := Nat.card (H2 (unramifiedOutsideGaloisGroup E Ts) (ModPowTateTwist χT r n))
      change (b0 * b2) * (a1 * c1) = (a0 * a2) * (c0 * c2) * b1
      have halt' : a0 * c0 * b1 * a2 * c2 = b0 * a1 * c1 * b2 := halt
      calc (b0 * b2) * (a1 * c1) = b0 * a1 * c1 * b2 := by ring
        _ = a0 * c0 * b1 * a2 * c2 := halt'.symm
        _ = (a0 * a2) * (c0 * c2) * b1 := by ring
    have _ : Finite (H1 GT (ModPowTateTwist χT r 1)) := hfin_H1 1
    have _ : Finite (H1 GT (ModPowTateTwist χT r n)) := hfin_H1 n
    have hH1_pos : 0 < Nat.card (H1 GT (ModPowTateTwist χT r 1)) *
        Nat.card (H1 GT (ModPowTateTwist χT r n)) :=
      Nat.mul_pos Nat.card_pos Nat.card_pos
    have hpow_succ : (ℓ ^ (n + 1)) ^ rInf = (ℓ ^ 1) ^ rInf * (ℓ ^ n) ^ rInf := by
      rw [pow_succ', mul_pow, pow_one]
    rw [hpow_succ]
    exact nat_euler_mul_step hH1_pos hmul hbase1 ih

end CyclotomicEuler

/-! ### 2. Cyclotomic and Universe-Polymorphic Finite-Locus Enlargement -/

section FiniteLocusEnlargement

/-- **Cyclotomic finite-locus enlargement for degree-two étale Tate-twist cohomology**:
over a base-universe number field `E : Type` containing a primitive `ℓ`-th root of unity (`ℓ ≠ 2`),
finiteness of `H2 (G_{E, S_ℓ(E)}) (PadicTateTwist χ (i : ℤ))` (`2 ≤ i`) implies finiteness of
`H2 (G_{E, S}) (PadicTateTwist χ_S (i : ℤ))` for every finite `S ⊇ primesAboveSet E ℓ`. -/
theorem cyclotomic_enlarge_finite {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {E : Type} [Field E] [NumberField E] {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSfin : S.Finite) (hSℓ : primesAboveSet E ℓ ⊆ S)
    {i : ℕ} (hi : 2 ≤ i)
    (hfin_min : Finite (H2 (unramifiedOutsideGaloisGroup E (primesAboveSet E ℓ))
      (PadicTateTwist
        (unramifiedOutsideCyclotomicChar ℓ E (primesAboveSet E ℓ) Set.Subset.rfl) (i : ℤ)))) :
    Finite (H2 (unramifiedOutsideGaloisGroup E S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) (i : ℤ))) := by
  classical
  let S₁ : Finset (HeightOneSpectrum (𝓞 E)) := EtaleSelmer.primesAboveFinset E ℓ
  let S₂ : Finset (HeightOneSpectrum (𝓞 E)) := hSfin.toFinset
  have hcoe₁ : (S₁ : Set (HeightOneSpectrum (𝓞 E))) = primesAboveSet E ℓ :=
    EtaleSelmer.coe_primesAboveFinset E ℓ
  have hcoe₂ : (S₂ : Set (HeightOneSpectrum (𝓞 E))) = S := hSfin.coe_toFinset
  have hS₁ℓ : primesAboveSet E ℓ ⊆ (S₁ : Set (HeightOneSpectrum (𝓞 E))) := hcoe₁.symm.subset
  have hsub : S₁ ⊆ S₂ := Finset.coe_subset.mp (hcoe₁.trans_subset (hSℓ.trans hcoe₂.symm.subset))
  let D : Finset (HeightOneSpectrum (𝓞 E)) := S₂ \ S₁
  have hunion : (S₁ : Set (HeightOneSpectrum (𝓞 E))) ∪ (D : Set (HeightOneSpectrum (𝓞 E))) =
      (S₂ : Set (HeightOneSpectrum (𝓞 E))) := by
    rw [← Finset.coe_union, Finset.union_sdiff_of_subset hsub]
  have hdisj : Disjoint (S₁ : Set (HeightOneSpectrum (𝓞 E)))
      (D : Set (HeightOneSpectrum (𝓞 E))) :=
    Finset.disjoint_coe.mpr Finset.disjoint_sdiff
  have hS₂ℓ : primesAboveSet E ℓ ⊆ (S₂ : Set (HeightOneSpectrum (𝓞 E))) :=
    hS₁ℓ.trans (Finset.coe_subset.mpr hsub)
  let G₁ := unramifiedOutsideGaloisGroup E (S₁ : Set (HeightOneSpectrum (𝓞 E)))
  let G₂ := unramifiedOutsideGaloisGroup E (S₂ : Set (HeightOneSpectrum (𝓞 E)))
  let χ₁ := unramifiedOutsideCyclotomicChar ℓ E (S₁ : Set (HeightOneSpectrum (𝓞 E))) hS₁ℓ
  let χ₂ := unramifiedOutsideCyclotomicChar ℓ E (S₂ : Set (HeightOneSpectrum (𝓞 E))) hS₂ℓ
  have hfin₁_padic : Finite (H2 G₁ (PadicTateTwist χ₁ (i : ℤ))) := by
    have hcongr : ∀ (U : Set (HeightOneSpectrum (𝓞 E))) (hU : primesAboveSet E ℓ ⊆ U)
        (_ : U = primesAboveSet E ℓ),
        Finite (H2 (unramifiedOutsideGaloisGroup E U)
          (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E U hU) (i : ℤ))) := by
      rintro U hU rfl
      exact hfin_min
    exact hcongr _ hS₁ℓ hcoe₁
  let Ctame : ℕ :=
    ∏ v ∈ D, (Nat.card 𝓀[v.adicCompletion E] ^ i - Nat.card 𝓀[v.adicCompletion E])
  have hM₂_def : unramifiedOutsideMaximalField E (S₂ : Set (HeightOneSpectrum (𝓞 E))) =
      sSup (unramifiedAlgSet E (S₂ : Set (HeightOneSpectrum (𝓞 E)))) := by
    rw [Iwasawa.unramifiedOutsideMaximalField_def]
    exact congrArg sSup (Set.ext fun _ ↦ mem_unramifiedAlgSet_iff.symm)
  have hfin₂_padic : Finite (H2 G₂ (PadicTateTwist χ₂ (i : ℤ))) := by
    refine finite_h2_padic_of_bdd_modPow χ₂ (i : ℤ)
      (finite_h2_modPow_of_eq_sSup ℓ S₂.finite_toSet hS₂ℓ hM₂_def χ₂ (i : ℤ) 1)
      ⟨Nat.card (H2 G₁ (PadicTateTwist χ₁ (i : ℤ))) * Ctame, fun n ↦ ?_⟩
    have hle_M : unramifiedOutsideMaximalField E (S₁ : Set _) ≤
        unramifiedOutsideMaximalField E (S₂ : Set _) := by
      rw [Iwasawa.unramifiedOutsideMaximalField_def, Iwasawa.unramifiedOutsideMaximalField_def]
      exact sSup_le_sSup fun _ ⟨hf, hg, hu⟩ ↦
        ⟨hf, hg, fun v hv₂ ↦ hu v fun hv₁ ↦ hv₂ (Finset.coe_subset.mpr hsub hv₁)⟩
    let π : G₂ →ₜ* G₁ := subextResHom hle_M
    have hπ_mk : ∀ σ : Field.absoluteGaloisGroup E,
        π (unramifiedOutsideMk E (S₂ : Set _) σ) = unramifiedOutsideMk E (S₁ : Set _) σ :=
      fun σ ↦ by
        rw [unramifiedOutsideMk_apply, unramifiedOutsideMk_apply]
        exact subextResHom_restrictNormal hle_M (σ : Gal(AlgebraicClosure E/E))
    have hπ_surj : Function.Surjective π := fun g₁ ↦ by
      obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E (S₁ : Set _) g₁
      exact ⟨unramifiedOutsideMk E (S₂ : Set _) σ, hπ_mk σ⟩
    have hχ_π : ∀ g₂ : G₂, χ₁ (π g₂) = χ₂ g₂ := fun g₂ ↦ by
      obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk E (S₂ : Set _) g₂
      rw [hπ_mk σ, unramifiedOutsideCyclotomicChar_mk, unramifiedOutsideCyclotomicChar_mk]
    have hH0_eq : Nat.card (H0 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) =
        Nat.card (H0 G₁ (ModPowTateTwist χ₁ (i : ℤ) n)) := by
      let e0 : H0 G₁ (ModPowTateTwist χ₁ (i : ℤ) n) ≃+ H0 G₂ (ModPowTateTwist χ₂ (i : ℤ) n) :=
        { toFun := fun x ↦ ⟨⟨x.1.val⟩, (FixedPoints.mem_addSubgroup G₂ _ _).mpr fun g₂ ↦
            ModPowTateTwist.ext <| by
              have hx := congrArg ModPowTateTwist.val
                ((FixedPoints.mem_addSubgroup G₁ _ x.1).mp x.2 (π g₂))
              rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply, hχ_π g₂] at hx
              simpa [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply] using hx⟩
          invFun := fun y ↦ ⟨⟨y.1.val⟩, (FixedPoints.mem_addSubgroup G₁ _ _).mpr fun g₁ ↦
            ModPowTateTwist.ext <| by
              obtain ⟨g₂, rfl⟩ := hπ_surj g₁
              have hy := congrArg ModPowTateTwist.val
                ((FixedPoints.mem_addSubgroup G₂ _ y.1).mp y.2 g₂)
              rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply, ← hχ_π g₂] at hy
              simpa [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply] using hy⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      exact Nat.card_congr e0.symm.toEquiv
    have he1 := euler_natCard_modPow_cyclotomic hℓ2 hζ S₁ hS₁ℓ (i : ℤ) n
    have he2 := euler_natCard_modPow_cyclotomic hℓ2 hζ S₂ hS₂ℓ (i : ℤ) n
    have htame : Nat.card (H1 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) ≤
        Nat.card (H1 G₁ (ModPowTateTwist χ₁ (i : ℤ) n)) * Ctame := by
      have ht0 := card_enlargeFirst_le S₁.finite_toSet hS₁ℓ D hdisj hi n
      have hcongr_h1 : ∀ (U : Set (HeightOneSpectrum (𝓞 E))) (hU : primesAboveSet E ℓ ⊆ U)
          (_ : U = (S₂ : Set (HeightOneSpectrum (𝓞 E)))),
          Nat.card (H1 (unramifiedOutsideGaloisGroup E U)
            (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ E U hU) (i : ℤ) n)) =
          Nat.card (H1 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) := by
        rintro U hU rfl
        rfl
      rwa [hcongr_h1 _ (hS₁ℓ.trans Set.subset_union_left) hunion] at ht0
    let Kmul : ℕ := Nat.card (H0 G₁ (ModPowTateTwist χ₁ (i : ℤ) n)) *
      (ℓ ^ n) ^ Fintype.card (InfinitePlace E)
    have hK_pos : 0 < Kmul := by
      have _ : Finite (H0 G₁ (ModPowTateTwist χ₁ (i : ℤ) n)) := Subtype.finite
      exact Nat.mul_pos Nat.card_pos (pow_pos (pow_pos hℓ.out.pos n) _)
    have hmul_le : Nat.card (H2 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) * Kmul ≤
        (Nat.card (H2 G₁ (ModPowTateTwist χ₁ (i : ℤ) n)) * Ctame) * Kmul := by
      have hlhs : Nat.card (H2 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) * Kmul =
          Nat.card (H1 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) := by
        dsimp only [Kmul]
        rw [← hH0_eq]
        linarith [show Nat.card (H2 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) *
          (Nat.card (H0 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) *
            (ℓ ^ n) ^ Fintype.card (InfinitePlace E)) =
          Nat.card (H0 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) *
            Nat.card (H2 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) *
            (ℓ ^ n) ^ Fintype.card (InfinitePlace E) by ring, he2]
      have hrhs : (Nat.card (H2 G₁ (ModPowTateTwist χ₁ (i : ℤ) n)) * Ctame) * Kmul =
          Nat.card (H1 G₁ (ModPowTateTwist χ₁ (i : ℤ) n)) * Ctame := by
        dsimp only [Kmul]
        rw [← he1]
        ring
      rw [hlhs, hrhs]
      exact htame
    have hcard_le1 : Nat.card (H2 G₂ (ModPowTateTwist χ₂ (i : ℤ) n)) ≤
        Nat.card (H2 G₁ (ModPowTateTwist χ₁ (i : ℤ) n)) * Ctame :=
      Nat.le_of_mul_le_mul_right hmul_le hK_pos
    have hmod_le_padic : Nat.card (H2 G₁ (ModPowTateTwist χ₁ (i : ℤ) n)) ≤
        Nat.card (H2 G₁ (PadicTateTwist χ₁ (i : ℤ))) := by
      let eMod : ModPadicTateTwist χ₁ n (i : ℤ) ≃+ ModPowTateTwist χ₁ (i : ℤ) n :=
        { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      let e2 := explicitMap2Equiv G₁ (ModPadicTateTwist χ₁ n (i : ℤ)) G₁
        (ModPowTateTwist χ₁ (i : ℤ) n) (ContinuousMulEquiv.refl G₁) eMod
        continuous_of_discreteTopology continuous_of_discreteTopology
        (fun g x ↦ ModPowTateTwist.ext <| by
          change (g • x).val = (g • (⟨x.val⟩ : ModPowTateTwist χ₁ (i : ℤ) n)).val
          rw [ModPadicTateTwist.val_smul, ModPowTateTwist.val_smul, charScalar_apply,
            charPow_apply])
      rw [← Nat.card_congr e2.toEquiv]
      exact Nat.card_le_card_of_surjective _
        (surjective_toModHom_h2_padicTateTwist hℓ2 E _ hS₁ℓ n (i : ℤ))
    exact hcard_le1.trans (Nat.mul_le_mul_right Ctame hmod_le_padic)
  have hcongr₂ : ∀ (U : Set (HeightOneSpectrum (𝓞 E))) (hU : primesAboveSet E ℓ ⊆ U)
      (_ : U = (S₂ : Set (HeightOneSpectrum (𝓞 E)))),
      Finite (H2 (unramifiedOutsideGaloisGroup E U)
        (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E U hU) (i : ℤ))) := by
    rintro U hU rfl
    exact hfin₂_padic
  exact hcongr₂ S hSℓ hcoe₂.symm

private theorem typeZero_enlarge_of_adjoin_finite {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (F₀ : Type) [Field F₀] [NumberField F₀]
    {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} (hS₀_fin : S₀.Finite) (hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀)
    {i : ℕ} (hi : 2 ≤ i)
    (hfin_adj : ∀ (E : IntermediateField F₀ (AlgebraicClosure F₀)) [FiniteDimensional F₀ E]
      [IsCyclotomicExtension {ℓ} F₀ E] (_ : NumberField E),
      (∃ ζ : E, IsPrimitiveRoot ζ ℓ) →
      Finite (H2 (unramifiedOutsideGaloisGroup E (primesAboveSet E ℓ))
        (PadicTateTwist
          (unramifiedOutsideCyclotomicChar ℓ E (primesAboveSet E ℓ) Set.Subset.rfl) (i : ℤ)))) :
    Finite (H2 (unramifiedOutsideGaloisGroup F₀ S₀)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) (i : ℤ))) := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F₀) ℓ
  have hM₀ : unramifiedOutsideMaximalField F₀ S₀ =
      EtaleSelmer.maximalUnramifiedField F₀ S₀ :=
    (Iwasawa.unramifiedOutsideMaximalField_def F₀ S₀).trans
      (EtaleSelmer.unramifiedOutsideMaximalField_eq_sSup F₀ S₀).symm
  have hζ_mem : ζ ∈ EtaleSelmer.maximalUnramifiedField F₀ S₀ :=
    hM₀ ▸ kummer_mem_unramifiedOutsideMaximalField hS₀ℓ 1 1
      (by simpa [pow_one] using hζ.pow_eq_one)
  let E : IntermediateField F₀ (AlgebraicClosure F₀) := IntermediateField.adjoin F₀ {ζ}
  have _ : FiniteDimensional F₀ E :=
    IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral hℓ.out.pos).tower_top)
  have _ : IsCyclotomicExtension {ℓ} F₀ E := hζ.intermediateField_adjoin_isCyclotomicExtension F₀
  have _ : IsGalois F₀ E := IsCyclotomicExtension.isGalois {ℓ} F₀ E
  let instNFE : NumberField E := NumberField.of_module_finite F₀ E
  have _ : Algebra.IsIntegral (𝓞 F₀) (𝓞 E) := Algebra.IsIntegral.tower_top ℤ
  let ζE : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self F₀ ζ⟩
  have hζE : IsPrimitiveRoot ζE ℓ :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val.toRingHom) hζ E.val.injective
  have hE_le : E ≤ EtaleSelmer.maximalUnramifiedField F₀ S₀ :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζ_mem)
  let ι : E →ₐ[F₀] ↥(EtaleSelmer.maximalUnramifiedField F₀ S₀) :=
    IntermediateField.inclusion hE_le
  let G₀s := EtaleSelmer.sRamifiedGaloisGroup F₀ S₀
  let χ₀s := EtaleSelmer.sRamifiedCyclotomicChar ℓ F₀ S₀ hS₀ℓ
  let U : Subgroup G₀s := ι.fieldRange.fixingSubgroup
  have _ : FiniteDimensional F₀ ι.fieldRange := Module.Finite.equiv ι.equivFieldRange.toLinearEquiv
  have hU_open : IsOpen (U : Set G₀s) := ι.fieldRange.fixingSubgroup_isOpen
  have _ : DiscreteTopology (G₀s ⧸ U) := QuotientGroup.discreteTopology hU_open
  have _ : U.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Set.finite_univ_iff.mp
      ((Set.range_eq_univ.mpr (QuotientGroup.mk_surjective (s := U)) ▸
        isCompact_range QuotientGroup.continuous_mk).finite_of_discrete))
  have hU_idx : U.index = Module.finrank F₀ E :=
    ι.fieldRange.finrank_eq_fixingSubgroup_index.symm.trans
      ι.equivFieldRange.symm.toLinearEquiv.finrank_eq
  have hcop : Nat.Coprime U.index ℓ := by
    rw [hU_idx]
    simpa [pow_one] using
      SouleChernSurjectivity.cyclotomic_finrank_coprime_pow F₀ E hℓ.out 1
  have hinj_res : Function.Injective (explicitRes2 G₀s (PadicTateTwist χ₀s (i : ℤ)) U) :=
    injective_res2_padic_coprime χ₀s (i : ℤ) U hU_open hcop
  let SE := HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) S₀
  have hSE_fin : SE.Finite := by
    let S₀_fin := hS₀_fin.toFinset
    have hcoe : (S₀_fin : Set (HeightOneSpectrum (𝓞 F₀))) = S₀ := hS₀_fin.coe_toFinset
    rw [show SE = HeightOneSpectrum.primesAbove (𝓞 F₀) (𝓞 E) (S₀_fin : Set _) by rw [hcoe],
      ← EtaleSelmer.coe_primesAboveFinsetOver E S₀_fin]
    exact (EtaleSelmer.primesAboveFinsetOver E S₀_fin).finite_toSet
  have hSEℓ : primesAboveSet E ℓ ⊆ SE := by
    rw [← EtaleSelmer.primesAbove_primesAboveSet (F := F₀) E ℓ]
    exact HeightOneSpectrum.primesAbove_mono (𝓞 F₀) (𝓞 E) hS₀ℓ
  let eGroup := EtaleSelmer.unramifiedOutsideBaseChangeEquiv ι
  let χEs := EtaleSelmer.sRamifiedCyclotomicChar ℓ E SE hSEℓ
  have hχ_bc : ∀ u : U, χEs (eGroup u) = (χ₀s.comp (ContinuousMonoidHom.subgroupSubtype U)) u :=
    fun u ↦ EtaleSelmer.unramifiedOutsideBaseChangeEquiv_cyclotomicChar hS₀ℓ ι hSEℓ u
  let eGE := outsideEquivSRamified E SE
  have hχ_E : ∀ g : EtaleSelmer.sRamifiedGaloisGroup E SE,
      unramifiedOutsideCyclotomicChar ℓ E SE hSEℓ (eGE.symm g) = χEs g :=
    outsideEquivSRamified_symm_char E hSEℓ
  have hfin_SE_out : Finite (H2 (unramifiedOutsideGaloisGroup E SE)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E SE hSEℓ) (i : ℤ))) :=
    cyclotomic_enlarge_finite hℓ2 hζE hSE_fin hSEℓ hi (hfin_adj E instNFE ⟨ζE, hζE⟩)
  let eTotal : U ≃ₜ* unramifiedOutsideGaloisGroup E SE := eGroup.trans eGE.symm
  let eCoeffU : PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E SE hSEℓ) (i : ℤ) ≃+
      PadicTateTwist χ₀s (i : ℤ) :=
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eH2_U := explicitMap2Equiv (unramifiedOutsideGaloisGroup E SE) _ U _ eTotal eCoeffU
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    (fun u x ↦ PadicTateTwist.ext <| by
      change (eTotal u • x).val = (u.1 • (⟨x.val⟩ : PadicTateTwist χ₀s (i : ℤ))).val
      rw [PadicTateTwist.val_smul, PadicTateTwist.val_smul]
      have h1 : unramifiedOutsideCyclotomicChar ℓ E SE hSEℓ (eTotal u) = χ₀s u.1 :=
        (hχ_E (eGroup u)).trans (hχ_bc u)
      rw [h1])
  have _ : Finite (H2 U (PadicTateTwist χ₀s (i : ℤ))) :=
    @Finite.of_equiv _ _ hfin_SE_out eH2_U.toEquiv
  have hfin_G₀s : Finite (H2 G₀s (PadicTateTwist χ₀s (i : ℤ))) :=
    Finite.of_injective _ hinj_res
  let eG₀ := outsideEquivSRamified F₀ S₀
  have hχ₀ : ∀ g : unramifiedOutsideGaloisGroup F₀ S₀,
      χ₀s (eG₀ g) = unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ g := fun g ↦ by
    have h1 := outsideEquivSRamified_symm_char F₀ hS₀ℓ (eG₀ g)
    rw [eG₀.symm_apply_apply] at h1
    exact h1.symm
  let eCoeff₀ : PadicTateTwist χ₀s (i : ℤ) ≃+
      PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) (i : ℤ) :=
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eH2_0 := explicitMap2Equiv G₀s _ (unramifiedOutsideGaloisGroup F₀ S₀) _ eG₀ eCoeff₀
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    (fun g x ↦ PadicTateTwist.ext <| by
      change (eG₀ g • x).val = (g • (⟨x.val⟩ : PadicTateTwist _ (i : ℤ))).val
      rw [PadicTateTwist.val_smul, PadicTateTwist.val_smul, hχ₀ g])
  exact @Finite.of_equiv _ _ hfin_G₀s eH2_0.toEquiv

/-- **Universe-polymorphic finite-locus enlargement for `H2` and `Sha¹`**:
for any odd prime `ℓ ≠ 2` and weight `2 ≤ i`, if degree-two étale Tate-twist cohomology at the
minimal locus `primesAboveSet F₀ ℓ` is finite over all base-universe number fields `F₀ : Type`,
then both `H2 (unramifiedOutsideGaloisGroup F S) (PadicTateTwist χ (i : ℤ))` and
`unramifiedOutsideTateShafarevich ℓ F S hSℓ (1 - (i : ℤ))` are finite for every number field
`F : Type u` and every finite set of places `S ⊇ primesAboveSet F ℓ`. -/
theorem enlargeLocus_finite {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {i : ℕ} (hi : 2 ≤ i)
    (hfin₀ : ∀ (F₀ : Type) [Field F₀] [NumberField F₀],
      Finite (H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ ℓ))
        (PadicTateTwist
          (unramifiedOutsideCyclotomicChar ℓ F₀ (primesAboveSet F₀ ℓ) Set.Subset.rfl) (i : ℤ))))
    (F : Type u) [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S) :
    Finite (H2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) (i : ℤ))) ∧
    Finite (unramifiedOutsideTateShafarevich ℓ F S hSℓ (1 - (i : ℤ))) := by
  obtain ⟨F₀, _, _, S₀, hS₀_fin, hS₀ℓ, ⟨eH2⟩⟩ := exists_shrink_outside F hSfin hSℓ (i : ℤ)
  have hfin_F₀ : Finite (H2 (unramifiedOutsideGaloisGroup F₀ S₀)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) (i : ℤ))) :=
    typeZero_enlarge_of_adjoin_finite hℓ2 F₀ hS₀_fin hS₀ℓ hi fun E _ _ instNF _ ↦
      @hfin₀ E inferInstance instNF
  have hfin_F : Finite (H2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) (i : ℤ))) :=
    @Finite.of_equiv _ _ hfin_F₀ eH2.toEquiv
  exact ⟨hfin_F,
    finite_unramifiedOutsideTateShafarevich_of_finite_h2 hℓ2 hSfin hSℓ
      (by exact_mod_cast hi) hfin_F⟩

private theorem subsingleton_outside_of_cyclotomic_pid {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {ℓ} ℚ E]
    [IsPrincipalIdealRing (𝓞 E)] (r : ℤ) :
    Subsingleton (H2 (unramifiedOutsideGaloisGroup E (primesAboveSet E ℓ))
      (PadicTateTwist
        (unramifiedOutsideCyclotomicChar ℓ E (primesAboveSet E ℓ) Set.Subset.rfl) r)) := by
  let eG := outsideEquivSRamified E (primesAboveSet E ℓ)
  have hχ : ∀ g₂ : EtaleSelmer.sRamifiedGaloisGroup E (primesAboveSet E ℓ),
      unramifiedOutsideCyclotomicChar ℓ E _ Set.Subset.rfl (eG.symm g₂) =
        EtaleSelmer.sRamifiedCyclotomicChar ℓ E _ Set.Subset.rfl g₂ :=
    outsideEquivSRamified_symm_char E Set.Subset.rfl
  let eC : PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E _ Set.Subset.rfl) r ≃+
      PadicTateTwist (EtaleSelmer.sRamifiedCyclotomicChar ℓ E _ Set.Subset.rfl) r :=
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let e2 := explicitMap2Equiv _ _ _ _ eG.symm eC
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    (fun g₂ x ↦ PadicTateTwist.ext <| by
      change (eG.symm g₂ • x).val = (g₂ • (⟨x.val⟩ : PadicTateTwist _ r)).val
      rw [PadicTateTwist.val_smul, PadicTateTwist.val_smul, hχ g₂])
  have _ : Subsingleton (H2 (EtaleSelmer.sRamifiedGaloisGroup E (primesAboveSet E ℓ))
      (PadicTateTwist (EtaleSelmer.sRamifiedCyclotomicChar ℓ E _ Set.Subset.rfl) r)) :=
    EtaleSelmer.subsingleton_h2_padicTateTwist_of_cyclotomic_pid hℓ2 E r
  exact e2.injective.subsingleton

/-- **Unconditional $3$-adic finite-locus enlargement over $\mathbb{Q}$**:
for every finite set $S \supseteq S_3(\mathbb{Q})$ of rational primes and every weight $i \ge 2$,
both $H^2(G_{\mathbb{Q}, S}, \mathbb{Z}_3(i))$ and
$\Sha^1(\mathbb{Z}_S, \mathbb{Q}_3 / \mathbb{Z}_3(1 - i))$ are unconditionally finite. -/
theorem ratThree_enlarge_finite {S : Set (HeightOneSpectrum (𝓞 ℚ))} (hSfin : S.Finite)
    (hS₃ : primesAboveSet ℚ 3 ⊆ S) {i : ℕ} (hi : 2 ≤ i) :
    Finite (H2 (unramifiedOutsideGaloisGroup ℚ S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ S hS₃) (i : ℤ))) ∧
    Finite (unramifiedOutsideTateShafarevich 3 ℚ S hS₃ (1 - (i : ℤ))) := by
  have hfin_Q : Finite (H2 (unramifiedOutsideGaloisGroup ℚ S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ S hS₃) (i : ℤ))) :=
    typeZero_enlarge_of_adjoin_finite (by decide) ℚ hSfin hS₃ hi fun E _ _ instNF _ ↦ by
      let _ := instNF
      have _ : IsPrincipalIdealRing (𝓞 E) := IsCyclotomicExtension.Rat.three_pid E
      have _ := subsingleton_outside_of_cyclotomic_pid (ℓ := 3) (by decide) E (i : ℤ)
      exact Finite.of_subsingleton
  exact ⟨hfin_Q,
    finite_unramifiedOutsideTateShafarevich_of_finite_h2 (by decide) hSfin hS₃
      (by exact_mod_cast hi) hfin_Q⟩

/-- **Unconditional $5$-adic finite-locus enlargement over $\mathbb{Q}$**:
for every finite set $S \supseteq S_5(\mathbb{Q})$ of rational primes and every weight $i \ge 2$,
both $H^2(G_{\mathbb{Q}, S}, \mathbb{Z}_5(i))$ and
$\Sha^1(\mathbb{Z}_S, \mathbb{Q}_5 / \mathbb{Z}_5(1 - i))$ are unconditionally finite. -/
theorem ratFive_enlarge_finite {S : Set (HeightOneSpectrum (𝓞 ℚ))} (hSfin : S.Finite)
    (hS₅ : primesAboveSet ℚ 5 ⊆ S) {i : ℕ} (hi : 2 ≤ i) :
    Finite (H2 (unramifiedOutsideGaloisGroup ℚ S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar 5 ℚ S hS₅) (i : ℤ))) ∧
    Finite (unramifiedOutsideTateShafarevich 5 ℚ S hS₅ (1 - (i : ℤ))) := by
  have hfin_Q : Finite (H2 (unramifiedOutsideGaloisGroup ℚ S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar 5 ℚ S hS₅) (i : ℤ))) :=
    typeZero_enlarge_of_adjoin_finite (by decide) ℚ hSfin hS₅ hi fun E _ _ instNF _ ↦ by
      let _ := instNF
      have _ : IsPrincipalIdealRing (𝓞 E) := IsCyclotomicExtension.Rat.five_pid E
      have _ := subsingleton_outside_of_cyclotomic_pid (ℓ := 5) (by decide) E (i : ℤ)
      exact Finite.of_subsingleton
  exact ⟨hfin_Q,
    finite_unramifiedOutsideTateShafarevich_of_finite_h2 (by decide) hSfin hS₅
      (by exact_mod_cast hi) hfin_Q⟩

end FiniteLocusEnlargement

end PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement

end
