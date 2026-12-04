module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.ProjectiveLimitComparison

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.ProjectionFormula
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Tate's Unconditional $\ell$-Adic Galois Symbol on Milnor $K_2$ of Number Fields

Building on `Iwasawa.ProjectiveLimitComparison`, this module
constructs Tate's unconditional $\mathbb{Z}_\ell$-adic Galois symbol
$h_{F, \ell} : K_2^{\mathrm{M}}(F) \to H^2(G_F, \mathbb{Z}_\ell(2))$ over every algebraic number
field $F : \mathrm{Type}\ u$ and every prime $\ell$ without importing `SouleEtaleChern`:

1. **$T$-ramified Kummer cup products & Steinberg relation**: defines `sSupTUnitKummer` and
   `sSupTUnitCup`, proves compatibility with `kummerCupSymbol`, and proves $(a, b)_{T, n} = 0$
   for $a + b = 1$ via radical unramifiedness, cocycle corestriction, and the projection formula.
2. **Global $\mathbb{Z}_\ell$-adic Kummer pairing & Tate Galois symbol**: assembles
   `sSupTUnitPadicCup`, descends to `kummerPadicCup` and `tatePadicGaloisSymbol`, and proves
   compatibility with `pAdicTateSymbol` in `CohomInverseLimit F ℓ`.
-/

public section

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open Polynomial hiding funext
open MilnorKTheory TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.ChernTwistDescent PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
  PaperLib.NumberTheory.Iwasawa.DedekindTameFiniteness
open PaperLib.NumberTheory.Iwasawa.InverseLimitSymbol
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol
open PaperLib.NumberTheory.Iwasawa.ProjectiveLimitComparison
open PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
open PaperLib.Iwasawa.TateTwistTower PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerSandwich
  PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
open scoped PaperLib.NumberTheory.Iwasawa.ProjectiveLimitComparison
  PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
  NumberField Topology TensorProduct WithZero

namespace PaperLib.NumberTheory.Iwasawa.MilnorTateSymbol

attribute [local instance]
  PadicTateLine.instAddCommGroup
  PadicTateLine.instTopologicalSpace
  PadicTateLine.instIsTopologicalAddGroup
  PadicTateLine.instSMulG
  PadicTateLine.instDistribMulActionG
  PadicTateLine.instContinuousSMulG
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instContinuousSMulG
  instAddCommGroupKummerTensorSquare
  instModuleZModKummerTensorSquare
  instTopologicalSpaceKummerTensorSquare
  discreteTopology_kummerTensorSquare
  instDistribMulActionKummerTensorSquare
  continuousSMul_kummerTensorSquare
  instModulePadicIntCohomInverseLimit
  projLimPadicSMul
  projLimPadicModule
  Subgroup.fintypeQuotientOfFiniteIndex

universe u

/-! ### 1. `T`-Ramified Kummer Cup Products and Finite-Level Steinberg Relation on `G_{F, T}` -/

section SSupKummer

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
  (T : Set (HeightOneSpectrum (𝓞 F))) (hTℓ : primeDivisorsSet F ℓ ⊆ T)

private def sSupPrimRootUnit (n : ℕ) : (↥(sSup (unramifiedGenSet F T)))ˣ :=
  let ζBar : AlgebraicClosure F := (coherentSepPrimRoot ℓ F n).1
  have hmem : ζBar ∈ sSup (unramifiedGenSet F T) :=
    kummer_tUnit_mem_sSup_unramifiedGenSet hTℓ n (a := 1)
      (fun _ hv ↦ False.elim ((mem_valSupportSet_iff.mp hv) (map_one _)))
      ((congrArg Subtype.val (coherentSepPrimRoot ℓ F n).2.pow_eq_one).trans (map_one _).symm)
  have hne : (⟨ζBar, hmem⟩ : ↥(sSup (unramifiedGenSet F T))) ≠ 0 := fun h0 ↦ by
    have hz : ζBar = 0 := congrArg Subtype.val h0
    exact ((coherentSepPrimRoot ℓ F n).2.ne_zero (pow_ne_zero n hℓ.out.ne_zero))
      (Subtype.ext hz)
  Units.mk0 ⟨ζBar, hmem⟩ hne

private lemma coe_sSupPrimRootUnit (n : ℕ) :
    ((sSupPrimRootUnit ℓ F T hTℓ n : ↥(sSup (unramifiedGenSet F T))) : AlgebraicClosure F) =
      ((coherentSepPrimRoot ℓ F n).1 : AlgebraicClosure F) :=
  rfl

attribute [irreducible] sSupPrimRootUnit

omit [Fact ℓ.Prime] [NumberField F] in
private lemma coe_sSupMk_apply {S : Set (HeightOneSpectrum (𝓞 F))}
    (σ : Field.absoluteGaloisGroup F) (x : ↥(sSup (unramifiedGenSet F S))) :
    ((sSupMk F S σ x : ↥(sSup (unramifiedGenSet F S))) : AlgebraicClosure F) =
      (σ : Gal(AlgebraicClosure F/F)).toRingEquiv (x : AlgebraicClosure F) := by
  let σG : Gal(AlgebraicClosure F/F) := σ
  rw [sSupMk_apply]
  exact σG.restrictNormal_commutes ↥(sSup (unramifiedGenSet F S)) x

private lemma isPrimitiveRoot_sSupPrimRootUnit (n : ℕ) :
    IsPrimitiveRoot (sSupPrimRootUnit ℓ F T hTℓ n) (ℓ ^ n) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun d hd ↦ ?_⟩
  · apply Units.ext
    apply Subtype.ext
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, coe_sSupPrimRootUnit]
    exact (SubmonoidClass.coe_pow (coherentSepPrimRoot ℓ F n).1 (ℓ ^ n)).symm.trans
      (congrArg Subtype.val (coherentSepPrimRoot ℓ F n).2.pow_eq_one)
  · have hd_sep : (coherentSepPrimRoot ℓ F n).1 ^ d = 1 := Subtype.ext <| by
      have hc := congrArg
        (fun u : (↥(sSup (unramifiedGenSet F T)))ˣ ↦ (u.1 : AlgebraicClosure F)) hd
      rwa [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, coe_sSupPrimRootUnit,
        Units.val_one, OneMemClass.coe_one, ← SubmonoidClass.coe_pow] at hc
    exact (coherentSepPrimRoot ℓ F n).2.dvd_of_pow_eq_one d hd_sep

private lemma sSupPrimRootUnit_pow_ell (n : ℕ) :
    sSupPrimRootUnit ℓ F T hTℓ (n + 1) ^ ℓ = sSupPrimRootUnit ℓ F T hTℓ n := by
  apply Units.ext
  apply Subtype.ext
  rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, coe_sSupPrimRootUnit,
    coe_sSupPrimRootUnit]
  exact (SubmonoidClass.coe_pow (coherentSepPrimRoot ℓ F (n + 1)).1 ℓ).symm.trans
    (congrArg Subtype.val (coherentSepPrimRoot_pow_ell ℓ F n))

private lemma smul_sSupPrimRootUnit (n : ℕ) (g : Gal(↥(sSup (unramifiedGenSet F T))/F)) :
    Units.map g.toRingHom.toMonoidHom (sSupPrimRootUnit ℓ F T hTℓ n) =
      sSupPrimRootUnit ℓ F T hTℓ n ^
        (((sSupCyclotomicChar ℓ F T hTℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n).val := by
  obtain ⟨σ, rfl⟩ := surjective_sSupMk F T g
  apply Units.ext
  apply Subtype.ext
  rw [sSupCyclotomicChar_mk]
  let c : ZMod (ℓ ^ n) := ((localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n
  have hc_eq : c = ((cyclotomicCharacter (AlgebraicClosure F) ℓ
      (σ : Gal(AlgebraicClosure F/F)).toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n := by
    dsimp only [c]
    rw [localCyclotomicCharacter_apply]
  change (((sSupMk F T σ) (sSupPrimRootUnit ℓ F T hTℓ n).1) : AlgebraicClosure F) =
    ((sSupPrimRootUnit ℓ F T hTℓ n).1 : AlgebraicClosure F) ^ c.val
  rw [coe_sSupMk_apply F σ, hc_eq, coe_sSupPrimRootUnit]
  exact cyclotomicCharacter.spec ℓ (σ : Gal(AlgebraicClosure F/F)).toRingEquiv _
    (congrArg Subtype.val (coherentSepPrimRoot ℓ F n).2.pow_eq_one)

private def sSupRootsLog (n : ℕ) :
    rootsOfUnity (ℓ ^ n) ↥(sSup (unramifiedGenSet F T)) →*
      Multiplicative (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n) :=
  let _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let eZ := (isPrimitiveRoot_sSupPrimRootUnit ℓ F T hTℓ n).zmodEquivRootsOfUnity.symm
  let eM := (ModPowTateTwist.toZModAddEquiv (sSupCyclotomicChar ℓ F T hTℓ) 1 n).symm
  eM.toAddMonoidHom.toMultiplicative.comp eZ.toAddMonoidHom.toMultiplicativeRight

private lemma sSupPrimRootUnit_pow_val_sSupRootsLog (n : ℕ)
    (u : rootsOfUnity (ℓ ^ n) ↥(sSup (unramifiedGenSet F T))) :
    sSupPrimRootUnit ℓ F T hTℓ n ^ (Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n u)).val.val =
      (u : (↥(sSup (unramifiedGenSet F T)))ˣ) := by
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let hζ := isPrimitiveRoot_sSupPrimRootUnit ℓ F T hTℓ n
  let k : ZMod (ℓ ^ n) := (Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n u)).val
  have hk : hζ.zmodEquivRootsOfUnity k = Additive.ofMul u :=
    hζ.zmodEquivRootsOfUnity.apply_symm_apply (Additive.ofMul u)
  have hnat := IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast hζ k.val
  rw [ZMod.natCast_zmod_val, hk, toMul_ofMul] at hnat
  exact hnat.symm

private def sSupPrimRootElem (n k : ℕ) :
    rootsOfUnity (ℓ ^ n) ↥(sSup (unramifiedGenSet F T)) :=
  ⟨sSupPrimRootUnit ℓ F T hTℓ n ^ k, (mem_rootsOfUnity (ℓ ^ n) _).mpr <| by
    rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_sSupPrimRootUnit ℓ F T hTℓ n).pow_eq_one,
      one_pow]⟩

private lemma sSupRootsLog_pow_nat (n k : ℕ) :
    Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n (sSupPrimRootElem ℓ F T hTℓ n k)) =
      ⟨(k : ZMod (ℓ ^ n))⟩ := by
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let hζ := isPrimitiveRoot_sSupPrimRootUnit ℓ F T hTℓ n
  apply ModPowTateTwist.ext
  change hζ.zmodEquivRootsOfUnity.symm (Additive.ofMul (sSupPrimRootElem ℓ F T hTℓ n k)) =
    (k : ZMod (ℓ ^ n))
  apply hζ.zmodEquivRootsOfUnity.injective
  rw [AddEquiv.apply_symm_apply]
  exact Additive.toMul.injective (Subtype.ext
    (IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast hζ k).symm)

attribute [irreducible] sSupRootsLog

private lemma sSupRootsLog_equivariant (n : ℕ) (g : Gal(↥(sSup (unramifiedGenSet F T))/F))
    (u : rootsOfUnity (ℓ ^ n) ↥(sSup (unramifiedGenSet F T))) :
    Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n
      ⟨Units.map g.toRingHom.toMonoidHom (u : (↥(sSup (unramifiedGenSet F T)))ˣ),
        (mem_rootsOfUnity (ℓ ^ n) _).mpr <| by
          rw [← map_pow, (mem_rootsOfUnity (ℓ ^ n) _).mp u.2, map_one]⟩) =
      g • Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n u) := by
  let k := (Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n u)).val
  have hu := sSupPrimRootUnit_pow_val_sSupRootsLog ℓ F T hTℓ n u
  have hmap : Units.map g.toRingHom.toMonoidHom (u : (↥(sSup (unramifiedGenSet F T)))ˣ) =
      sSupPrimRootUnit ℓ F T hTℓ n ^
        ((((sSupCyclotomicChar ℓ F T hTℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n).val * k.val) := by
    rw [← hu, map_pow, smul_sSupPrimRootUnit, ← pow_mul]
  have hsub : (⟨Units.map g.toRingHom.toMonoidHom (u : (↥(sSup (unramifiedGenSet F T)))ˣ),
      (mem_rootsOfUnity (ℓ ^ n) _).mpr <| by
        rw [← map_pow, (mem_rootsOfUnity (ℓ ^ n) _).mp u.2, map_one]⟩ :
      rootsOfUnity (ℓ ^ n) ↥(sSup (unramifiedGenSet F T))) =
      sSupPrimRootElem ℓ F T hTℓ n
        ((((sSupCyclotomicChar ℓ F T hTℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n).val * k.val) :=
    Subtype.ext hmap
  rw [hsub, sSupRootsLog_pow_nat]
  apply ModPowTateTwist.ext
  rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_apply, zpow_one, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private def sSupSubgroupRootCocycle (n : ℕ)
    (U : Subgroup Gal(↥(sSup (unramifiedGenSet F T))/F))
    {y : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hy_fix : ∀ g : U, Units.map (g : Gal(↥(sSup (unramifiedGenSet F T))/F)).toRingHom.toMonoidHom
      y = y)
    {β : (↥(sSup (unramifiedGenSet F T)))ˣ} (hβ : β ^ ℓ ^ n = y) :
    Z1 U (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n) := by
  let GT := Gal(↥(sSup (unramifiedGenSet F T))/F)
  let M := ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n
  let uElem : U → rootsOfUnity (ℓ ^ n) ↥(sSup (unramifiedGenSet F T)) := fun g ↦
    ⟨Units.map (g : GT).toRingHom.toMonoidHom β * β⁻¹, (mem_rootsOfUnity (ℓ ^ n) _).mpr <| by
      rw [mul_pow, ← map_pow, inv_pow, hβ, hy_fix g, mul_inv_cancel]⟩
  let fn : U → M := fun g ↦ Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n (uElem g))
  have hcont : Continuous fn := by
    let Lβ : IntermediateField F ↥(sSup (unramifiedGenSet F T)) := IntermediateField.adjoin F {β.1}
    have _ : FiniteDimensional F Lβ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic β.1).isIntegral
    have hH : IsOpen (Lβ.fixingSubgroup.subgroupOf U : Set U) :=
      ((InfiniteGalois.isOpen_iff_finite Lβ).mpr inferInstance).preimage continuous_subtype_val
    refine continuous_def.mpr fun S _ ↦ ?_
    have hpre : fn ⁻¹' S =
        ⋃ x ∈ fn ⁻¹' S, (fun u : U ↦ x⁻¹ * u) ⁻¹' (Lβ.fixingSubgroup.subgroupOf U : Set U) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      refine ⟨fun hu ↦ ⟨u, hu, by
        rw [inv_mul_cancel]
        exact Lβ.fixingSubgroup.one_mem⟩, ?_⟩
      rintro ⟨x, hx, hxu⟩
      have hfix : ((x⁻¹ * u : U) : GT) β.1 = β.1 :=
        hxu ⟨β.1, IntermediateField.mem_adjoin_simple_self F β.1⟩
      have hmap : Units.map (u : GT).toRingHom.toMonoidHom β =
          Units.map (x : GT).toRingHom.toMonoidHom β := Units.ext <| by
        change (u : GT) β.1 = (x : GT) β.1
        rw [← mul_inv_cancel_left x u, Subgroup.coe_mul, AlgEquiv.mul_apply, hfix]
      have hfn : fn u = fn x := congrArg
        (fun w ↦ Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n w))
        (Subtype.ext (congrArg (· * β⁻¹) hmap))
      exact hfn.symm ▸ hx
    rw [hpre]
    exact isOpen_biUnion fun x _ ↦ hH.preimage (continuous_const.mul continuous_id)
  refine ⟨fn, mem_Z1_iff.mpr ⟨hcont, fun g h ↦ ?_⟩⟩
  have hp_gh :
      (Units.map (g : GT).toRingHom.toMonoidHom
        (uElem h : (↥(sSup (unramifiedGenSet F T)))ˣ)) ^ (ℓ ^ n) = 1 := by
    rw [← map_pow, (mem_rootsOfUnity (ℓ ^ n) _).mp (uElem h).2, map_one]
  have hmul_u :
      uElem (g * h) =
      ⟨Units.map (g : GT).toRingHom.toMonoidHom (uElem h : (↥(sSup (unramifiedGenSet F T)))ˣ),
        (mem_rootsOfUnity (ℓ ^ n) _).mpr hp_gh⟩ *
      uElem g := by
    ext1
    rw [Subgroup.coe_mul]
    change Units.map ((g * h : U) : GT).toRingHom.toMonoidHom β * β⁻¹ =
      Units.map (g : GT).toRingHom.toMonoidHom
        (Units.map (h : GT).toRingHom.toMonoidHom β * β⁻¹) *
        (Units.map (g : GT).toRingHom.toMonoidHom β * β⁻¹)
    rw [map_mul]
    change Units.map (g : GT).toRingHom.toMonoidHom
        (Units.map (h : GT).toRingHom.toMonoidHom β) * β⁻¹ =
      Units.map (g : GT).toRingHom.toMonoidHom (Units.map (h : GT).toRingHom.toMonoidHom β) *
        (Units.map (g : GT).toRingHom.toMonoidHom β)⁻¹ *
        (Units.map (g : GT).toRingHom.toMonoidHom β * β⁻¹)
    rw [← mul_assoc, inv_mul_cancel_right]
  dsimp only [fn]
  rw [hmul_u, map_mul, toAdd_mul, sSupRootsLog_equivariant ℓ F T hTℓ n (g : GT) (uElem h)]
  rfl

private lemma sSupSubgroupRootCocycle_apply (n : ℕ)
    (U : Subgroup Gal(↥(sSup (unramifiedGenSet F T))/F))
    {y : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hy_fix : ∀ g : U, Units.map (g : Gal(↥(sSup (unramifiedGenSet F T))/F)).toRingHom.toMonoidHom
      y = y)
    {β : (↥(sSup (unramifiedGenSet F T)))ˣ} (hβ : β ^ ℓ ^ n = y) (g : U) :
    (sSupSubgroupRootCocycle ℓ F T hTℓ n U hy_fix hβ).1 g =
      Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n
        ⟨Units.map (g : Gal(↥(sSup (unramifiedGenSet F T))/F)).toRingHom.toMonoidHom β * β⁻¹,
          (mem_rootsOfUnity (ℓ ^ n) _).mpr <| by
            rw [mul_pow, ← map_pow, inv_pow, hβ, hy_fix g, mul_inv_cancel]⟩) :=
  rfl

attribute [irreducible] sSupSubgroupRootCocycle

private def sSupHilbert90Elem (n : ℕ) (a : Fˣ) {α : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hα : α ^ ℓ ^ n = Units.map (algebraMap F ↥(sSup (unramifiedGenSet F T))).toMonoidHom a)
    (g : Gal(↥(sSup (unramifiedGenSet F T))/F)) :
    rootsOfUnity (ℓ ^ n) ↥(sSup (unramifiedGenSet F T)) :=
  ⟨Units.map g.toRingHom.toMonoidHom α * α⁻¹, (mem_rootsOfUnity (ℓ ^ n) _).mpr <| by
    rw [mul_pow, ← map_pow, inv_pow, hα, mul_inv_eq_one]
    exact Units.ext (g.commutes (a : F))⟩

private def sSupRootCocycle (n : ℕ) (a : Fˣ) {α : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hα : α ^ ℓ ^ n = Units.map (algebraMap F ↥(sSup (unramifiedGenSet F T))).toMonoidHom a) :
    Z1 Gal(↥(sSup (unramifiedGenSet F T))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n) :=
  let cTop := sSupSubgroupRootCocycle ℓ F T hTℓ n ⊤
    (y := Units.map (algebraMap F ↥(sSup (unramifiedGenSet F T))).toMonoidHom a)
    (fun g ↦ Units.ext (g.1.commutes (a : F))) hα
  ⟨fun g ↦ cTop.1 ⟨g, Subgroup.mem_top g⟩, mem_Z1_iff.mpr
    ⟨(mem_Z1_iff.mp cTop.2).1.comp (continuous_id.subtype_mk Subgroup.mem_top),
      fun g h ↦ (mem_Z1_iff.mp cTop.2).2 ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩⟩⟩

private lemma sSupRootCocycle_apply (n : ℕ) (a : Fˣ) {α : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hα : α ^ ℓ ^ n = Units.map (algebraMap F ↥(sSup (unramifiedGenSet F T))).toMonoidHom a)
    (g : Gal(↥(sSup (unramifiedGenSet F T))/F)) :
    (sSupRootCocycle ℓ F T hTℓ n a hα).1 g =
      Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n (sSupHilbert90Elem ℓ F T n a hα g)) := by
  unfold sSupRootCocycle
  exact sSupSubgroupRootCocycle_apply ℓ F T hTℓ n ⊤ _ hα ⟨g, Subgroup.mem_top g⟩

attribute [irreducible] sSupRootCocycle

private lemma sSupRootClass_congr (n : ℕ) (a : Fˣ)
    {α₁ α₂ : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hα₁ : α₁ ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom a)
    (hα₂ : α₂ ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom a) :
    (sSupRootCocycle ℓ F T hTℓ n a hα₁ :
      H1 Gal(↥(sSup (unramifiedGenSet F T))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n)) =
    (sSupRootCocycle ℓ F T hTℓ n a hα₂ : H1 _ _) := by
  let u : rootsOfUnity (ℓ ^ n) ↥(sSup (unramifiedGenSet F T)) :=
    ⟨α₁⁻¹ * α₂, (mem_rootsOfUnity (ℓ ^ n) _).mpr <| by
      rw [mul_pow, inv_pow, hα₁, hα₂, inv_mul_cancel]⟩
  let m₀ := Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n u)
  rw [QuotientAddGroup.eq]
  refine AddSubgroup.mem_addSubgroupOf.mpr (mem_B1_iff.mpr ⟨m₀, fun g ↦ ?_⟩)
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
    sSupRootCocycle_apply, sSupRootCocycle_apply]
  have hpu : (Units.map g.toRingHom.toMonoidHom u.1) ^ (ℓ ^ n) = 1 := by
    rw [← map_pow, (mem_rootsOfUnity (ℓ ^ n) _).mp u.2, map_one]
  have hrel :
      sSupHilbert90Elem ℓ F T n a hα₂ g * (sSupHilbert90Elem ℓ F T n a hα₁ g)⁻¹ =
      ⟨Units.map g.toRingHom.toMonoidHom u.1,
        (mem_rootsOfUnity (ℓ ^ n) _).mpr hpu⟩ * u⁻¹ := by
    ext1
    simp only [sSupHilbert90Elem, u, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_comm α₁ _, mul_mul_mul_comm,
      mul_comm (Units.map g.toRingHom.toMonoidHom α₂) _]
  have hlog := congrArg (fun w ↦ Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n w)) hrel
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv, map_mul, map_inv, toAdd_mul, toAdd_inv,
    sSupRootsLog_equivariant] at hlog
  dsimp only [m₀] at hlog ⊢
  calc g • m₀ - m₀ = g • m₀ + -m₀ := sub_eq_add_neg _ _
    _ = _ + -_ := hlog.symm
    _ = _ := add_comm _ _

include hTℓ in
private lemma exists_sSupRoot_pow_eq (n : ℕ) {a : Fˣ} (ha : valSupportSet F a ⊆ T) :
    ∃ α : (↥(sSup (unramifiedGenSet F T)))ˣ,
      α ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom a := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) (a : F))
    (pow_pos hℓ.out.pos n)
  have hmem := kummer_tUnit_mem_sSup_unramifiedGenSet hTℓ n ha hx
  refine ⟨Units.mk0 ⟨x, hmem⟩ fun h0 ↦ ?_, Units.ext (Subtype.ext hx)⟩
  have hz : x = 0 := congrArg Subtype.val h0
  rw [hz, zero_pow (pow_ne_zero n hℓ.out.ne_zero)] at hx
  exact a.ne_zero ((map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mp hx.symm)

/-- Degree-`1` Kummer class on `G_{F, T}` of a `T`-unit `a ∈ Fˣ` (`valSupportSet F a ⊆ T`). -/
def sSupTUnitKummer (n : ℕ) {a : Fˣ} (ha : valSupportSet F a ⊆ T) :
    H1 Gal(↥(sSup (unramifiedGenSet F T))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n) :=
  (sSupRootCocycle ℓ F T hTℓ n a (exists_sSupRoot_pow_eq ℓ F T hTℓ n ha).choose_spec : H1 _ _)

private lemma sSupTUnitKummer_eq_rootCocycle (n : ℕ) {a : Fˣ} (ha : valSupportSet F a ⊆ T)
    {α : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hα : α ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom a) :
    sSupTUnitKummer ℓ F T hTℓ n ha = (sSupRootCocycle ℓ F T hTℓ n a hα : H1 _ _) :=
  sSupRootClass_congr ℓ F T hTℓ n a _ hα

attribute [irreducible] sSupTUnitKummer

/-- Multiplicativity of `sSupTUnitKummer` on `T`-units. -/
theorem sSupTUnitKummer_mul (n : ℕ) {a₁ a₂ : Fˣ} (ha₁ : valSupportSet F a₁ ⊆ T)
    (ha₂ : valSupportSet F a₂ ⊆ T) (ha₁₂ : valSupportSet F (a₁ * a₂) ⊆ T) :
    sSupTUnitKummer ℓ F T hTℓ n ha₁₂ =
      sSupTUnitKummer ℓ F T hTℓ n ha₁ + sSupTUnitKummer ℓ F T hTℓ n ha₂ := by
  obtain ⟨α₁, hα₁⟩ := exists_sSupRoot_pow_eq ℓ F T hTℓ n ha₁
  obtain ⟨α₂, hα₂⟩ := exists_sSupRoot_pow_eq ℓ F T hTℓ n ha₂
  have hα₁₂ : (α₁ * α₂) ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom (a₁ * a₂) := by
    rw [mul_pow, hα₁, hα₂, map_mul]
  rw [sSupTUnitKummer_eq_rootCocycle ℓ F T hTℓ n ha₁ hα₁,
    sSupTUnitKummer_eq_rootCocycle ℓ F T hTℓ n ha₂ hα₂,
    sSupTUnitKummer_eq_rootCocycle ℓ F T hTℓ n ha₁₂ hα₁₂, ← QuotientAddGroup.mk_add]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun g ↦ ?_))
  rw [AddSubgroup.coe_add, Pi.add_apply, sSupRootCocycle_apply, sSupRootCocycle_apply,
    sSupRootCocycle_apply, ← toAdd_mul, ← map_mul]
  congr 2
  ext1
  simp only [sSupHilbert90Elem, Subgroup.coe_mul, map_mul]
  rw [mul_inv_rev, mul_comm α₂⁻¹ α₁⁻¹, mul_mul_mul_comm]

private def modPowTwistPairing {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) :
    ModPowTateTwist χ 1 n →+ ModPowTateTwist χ 1 n →+ ModPowTateTwist χ 2 n :=
  AddMonoidHom.mk'
    (fun x ↦ AddMonoidHom.mk' (fun y ↦ ⟨x.val * y.val⟩)
      fun y₁ y₂ ↦ ModPowTateTwist.ext (mul_add x.val y₁.val y₂.val))
    fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ ModPowTateTwist.ext (add_mul x₁.val x₂.val y.val)

private lemma modPowTwistPairing_smul {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (g : G) (x y : ModPowTateTwist χ 1 n) :
    modPowTwistPairing ℓ χ n (g • x) (g • y) = g • modPowTwistPairing ℓ χ n x y := by
  apply ModPowTateTwist.ext
  change (g • x).val * (g • y).val = (g • (⟨x.val * y.val⟩ : ModPowTateTwist χ 2 n)).val
  rw [ModPowTateTwist.val_smul, ModPowTateTwist.val_smul, ModPowTateTwist.val_smul,
    charScalar_apply, charScalar_apply, charPow_apply, charPow_apply, zpow_one, zpow_two,
    Units.val_mul, map_mul]
  ring

private def sSupCupHom (n : ℕ) :
    H1 Gal(↥(sSup (unramifiedGenSet F T))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n) →+
      H1 Gal(↥(sSup (unramifiedGenSet F T))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n) →+
        H2 Gal(↥(sSup (unramifiedGenSet F T))/F)
          (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 2 n) :=
  explicitCup11 Gal(↥(sSup (unramifiedGenSet F T))/F)
    (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n)
    (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n)
    (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 2 n)
    (modPowTwistPairing ℓ (sSupCyclotomicChar ℓ F T hTℓ) n)
    continuous_of_discreteTopology
    (modPowTwistPairing_smul ℓ (sSupCyclotomicChar ℓ F T hTℓ) n)

/-- Degree-`2` `T`-ramified Kummer cup product on `G_{F, T}` at finite level `n`. -/
def sSupTUnitCup (n : ℕ) {a b : Fˣ} (ha : valSupportSet F a ⊆ T)
    (hb : valSupportSet F b ⊆ T) :
    H2 Gal(↥(sSup (unramifiedGenSet F T))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 2 n) :=
  sSupCupHom ℓ F T hTℓ n (sSupTUnitKummer ℓ F T hTℓ n ha) (sSupTUnitKummer ℓ F T hTℓ n hb)

private def sSupRootCupCocycle (n : ℕ) (a b : Fˣ)
    {α β : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hα : α ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom a)
    (hβ : β ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom b) :
    Z2 Gal(↥(sSup (unramifiedGenSet F T))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 2 n) :=
  ⟨fun q ↦ modPowTwistPairing ℓ (sSupCyclotomicChar ℓ F T hTℓ) n
      ((sSupRootCocycle ℓ F T hTℓ n a hα).1 q.1)
      (q.1 • (sSupRootCocycle ℓ F T hTℓ n b hβ).1 q.2),
    cup11_mem_Z2 _ _ _ _ _ continuous_of_discreteTopology
      (modPowTwistPairing_smul ℓ (sSupCyclotomicChar ℓ F T hTℓ) n)
      (sSupRootCocycle ℓ F T hTℓ n a hα).2
      (sSupRootCocycle ℓ F T hTℓ n b hβ).2⟩

private lemma sSupTUnitCup_eq_mk (n : ℕ) {a b : Fˣ}
    (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T)
    {α β : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hα : α ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom a)
    (hβ : β ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom b) :
    sSupTUnitCup ℓ F T hTℓ n ha hb =
      QuotientAddGroup.mk (sSupRootCupCocycle ℓ F T hTℓ n a b hα hβ) := by
  unfold sSupTUnitCup sSupCupHom
  rw [sSupTUnitKummer_eq_rootCocycle ℓ F T hTℓ n ha hα,
    sSupTUnitKummer_eq_rootCocycle ℓ F T hTℓ n hb hβ]
  exact explicitCup11_mk Gal(↥(sSup (unramifiedGenSet F T))/F)
    (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n)
    (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n)
    (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 2 n)
    (modPowTwistPairing ℓ (sSupCyclotomicChar ℓ F T hTℓ) n)
    continuous_of_discreteTopology
    (modPowTwistPairing_smul ℓ (sSupCyclotomicChar ℓ F T hTℓ) n)
    (sSupRootCocycle ℓ F T hTℓ n a hα) (sSupRootCocycle ℓ F T hTℓ n b hβ)

attribute [irreducible] sSupCupHom sSupTUnitCup

private lemma sSupTUnitCup_mul_left (n : ℕ) {a₁ a₂ b : Fˣ}
    (ha₁ : valSupportSet F a₁ ⊆ T) (ha₂ : valSupportSet F a₂ ⊆ T)
    (ha₁₂ : valSupportSet F (a₁ * a₂) ⊆ T) (hb : valSupportSet F b ⊆ T) :
    sSupTUnitCup ℓ F T hTℓ n ha₁₂ hb =
      sSupTUnitCup ℓ F T hTℓ n ha₁ hb + sSupTUnitCup ℓ F T hTℓ n ha₂ hb := by
  unfold sSupTUnitCup
  exact (congrArg (fun z ↦ sSupCupHom ℓ F T hTℓ n z (sSupTUnitKummer ℓ F T hTℓ n hb))
    (sSupTUnitKummer_mul ℓ F T hTℓ n ha₁ ha₂ ha₁₂)).trans
    (DFunLike.congr_fun ((sSupCupHom ℓ F T hTℓ n).map_add
      (sSupTUnitKummer ℓ F T hTℓ n ha₁) (sSupTUnitKummer ℓ F T hTℓ n ha₂))
      (sSupTUnitKummer ℓ F T hTℓ n hb))

private lemma sSupTUnitCup_mul_right (n : ℕ) {a b₁ b₂ : Fˣ}
    (ha : valSupportSet F a ⊆ T) (hb₁ : valSupportSet F b₁ ⊆ T)
    (hb₂ : valSupportSet F b₂ ⊆ T) (hb₁₂ : valSupportSet F (b₁ * b₂) ⊆ T) :
    sSupTUnitCup ℓ F T hTℓ n ha hb₁₂ =
      sSupTUnitCup ℓ F T hTℓ n ha hb₁ + sSupTUnitCup ℓ F T hTℓ n ha hb₂ := by
  unfold sSupTUnitCup
  exact (congrArg (sSupCupHom ℓ F T hTℓ n (sSupTUnitKummer ℓ F T hTℓ n ha))
    (sSupTUnitKummer_mul ℓ F T hTℓ n hb₁ hb₂ hb₁₂)).trans
    ((sSupCupHom ℓ F T hTℓ n (sSupTUnitKummer ℓ F T hTℓ n ha)).map_add
      (sSupTUnitKummer ℓ F T hTℓ n hb₁) (sSupTUnitKummer ℓ F T hTℓ n hb₂))

private lemma modPowLineH2Step_sSupTUnitCup (n : ℕ) {a b : Fˣ}
    (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T) :
    modPowLineH2Step (sSupCyclotomicChar ℓ F T hTℓ) 2 n (sSupTUnitCup ℓ F T hTℓ (n + 1) ha hb) =
      sSupTUnitCup ℓ F T hTℓ n ha hb := by
  obtain ⟨α₁, hα₁⟩ := exists_sSupRoot_pow_eq ℓ F T hTℓ (n + 1) ha
  obtain ⟨β₁, hβ₁⟩ := exists_sSupRoot_pow_eq ℓ F T hTℓ (n + 1) hb
  have hα₀ : (α₁ ^ ℓ) ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom a := by
    rwa [← pow_mul, ← pow_succ' ℓ n]
  have hβ₀ : (β₁ ^ ℓ) ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom b := by
    rwa [← pow_mul, ← pow_succ' ℓ n]
  have hred_coc : ∀ (x : Fˣ) {γ : (↥(sSup (unramifiedGenSet F T)))ˣ}
      (hγ₁ : γ ^ ℓ ^ (n + 1) = Units.map (algebraMap F _).toMonoidHom x)
      (hγ₀ : (γ ^ ℓ) ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom x)
      (g : Gal(↥(sSup (unramifiedGenSet F T))/F)),
      ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))
          ((sSupRootCocycle ℓ F T hTℓ (n + 1) x hγ₁).1 g).val =
        ((sSupRootCocycle ℓ F T hTℓ n x hγ₀).1 g).val := fun x {γ} hγ₁ hγ₀ g ↦ by
    let u₁ := sSupHilbert90Elem ℓ F T (n + 1) x hγ₁ g
    let k₁ := (Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ (n + 1) u₁)).val
    have hu₁ := sSupPrimRootUnit_pow_val_sSupRootsLog ℓ F T hTℓ (n + 1) u₁
    have hu₀_val : Units.map g.toRingHom.toMonoidHom (γ ^ ℓ) * (γ ^ ℓ)⁻¹ =
        sSupPrimRootUnit ℓ F T hTℓ n ^ k₁.val := by
      calc Units.map g.toRingHom.toMonoidHom (γ ^ ℓ) * (γ ^ ℓ)⁻¹
        _ = (u₁ : (↥(sSup (unramifiedGenSet F T)))ˣ) ^ ℓ := by
            change _ = (Units.map g.toRingHom.toMonoidHom γ * γ⁻¹) ^ ℓ
            rw [map_pow, ← inv_pow, ← mul_pow]
        _ = (sSupPrimRootUnit ℓ F T hTℓ (n + 1) ^ k₁.val) ^ ℓ := by rw [← hu₁]
        _ = (sSupPrimRootUnit ℓ F T hTℓ (n + 1) ^ ℓ) ^ k₁.val := by
            rw [← pow_mul, mul_comm, pow_mul]
        _ = sSupPrimRootUnit ℓ F T hTℓ n ^ k₁.val := by rw [sSupPrimRootUnit_pow_ell]
    have hu₀_eq : sSupHilbert90Elem ℓ F T n x hγ₀ g = sSupPrimRootElem ℓ F T hTℓ n k₁.val :=
      Subtype.ext hu₀_val
    rw [sSupRootCocycle_apply, sSupRootCocycle_apply, hu₀_eq, sSupRootsLog_pow_nat]
    change ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) k₁ = (k₁.val : ZMod (ℓ ^ n))
    rw [← ZMod.natCast_zmod_val k₁, map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨cStep, hcStep, hcStep_val⟩ :=
    exists_rep_modPowLineH2Step_mk (sSupCyclotomicChar ℓ F T hTℓ) 2 n
      (sSupRootCupCocycle ℓ F T hTℓ (n + 1) a b hα₁ hβ₁)
  have hcoc : cStep = sSupRootCupCocycle ℓ F T hTℓ n a b hα₀ hβ₀ :=
    Subtype.ext <| funext fun ⟨g, h⟩ ↦ ModPowTateTwist.ext <| by
      have hcv := congrArg ModPowTateTwist.val (hcStep_val g h)
      rw [hcv, val_modPowReduce]
      have heq_smul :
          ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))
            (g • (sSupRootCocycle ℓ F T hTℓ (n + 1) b hβ₁).1 h).val =
          (g • modPowReduce (sSupCyclotomicChar ℓ F T hTℓ) 1 n.le_succ
            ((sSupRootCocycle ℓ F T hTℓ (n + 1) b hβ₁).1 h)).val :=
        (val_modPowReduce (sSupCyclotomicChar ℓ F T hTℓ) 1 n.le_succ _).symm.trans
          (congrArg ModPowTateTwist.val (modPowReduce_equivariant
            (sSupCyclotomicChar ℓ F T hTℓ) 1 n.le_succ g
            ((sSupRootCocycle ℓ F T hTℓ (n + 1) b hβ₁).1 h)))
      change ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))
          (((sSupRootCocycle ℓ F T hTℓ (n + 1) a hα₁).1 g).val *
            (g • (sSupRootCocycle ℓ F T hTℓ (n + 1) b hβ₁).1 h).val) =
        ((sSupRootCocycle ℓ F T hTℓ n a hα₀).1 g).val *
          (g • (sSupRootCocycle ℓ F T hTℓ n b hβ₀).1 h).val
      rw [map_mul, hred_coc a hα₁ hα₀ g, heq_smul, ModPowTateTwist.val_smul,
        ModPowTateTwist.val_smul, val_modPowReduce, hred_coc b hβ₁ hβ₀ h]
  exact (congrArg (modPowLineH2Step (sSupCyclotomicChar ℓ F T hTℓ) 2 n)
    (sSupTUnitCup_eq_mk ℓ F T hTℓ (n + 1) ha hb hα₁ hβ₁)).trans
    (hcStep.trans ((congrArg QuotientAddGroup.mk hcoc).trans
      (sSupTUnitCup_eq_mk ℓ F T hTℓ n ha hb hα₀ hβ₀).symm))

/-- Inflation of `sSupTUnitCup` to `AbsoluteGaloisGroup F` recovers `kummerCupSymbol`. -/
theorem sSupH2ToKummerLevel_sSupTUnitCup (n : ℕ) {a b : Fˣ}
    (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T) :
    sSupH2ToKummerLevel ℓ F T hTℓ n (sSupTUnitCup ℓ F T hTℓ n ha hb) =
      kummerCupSymbol F (ℓ ^ n)
        (IsUnit.mk0 ((ℓ ^ n : ℕ) : F) (Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero)))
        a b := by
  let hmF : IsUnit ((ℓ ^ n : ℕ) : F) :=
    IsUnit.mk0 ((ℓ ^ n : ℕ) : F) (Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero))
  obtain ⟨αSep, hαSep⟩ := exists_pow_eq_units_map hmF a
  obtain ⟨βSep, hβSep⟩ := exists_pow_eq_units_map hmF b
  let mkT : ∀ (u : (SeparableClosure F)ˣ),
      ((u : SeparableClosure F) : AlgebraicClosure F) ∈ sSup (unramifiedGenSet F T) →
        (↥(sSup (unramifiedGenSet F T)))ˣ :=
    fun u hm ↦ Units.mk0 ⟨(u : SeparableClosure F), hm⟩ fun h0 ↦ by
      have hx : ((u : SeparableClosure F) : AlgebraicClosure F) = 0 := congrArg Subtype.val h0
      exact u.ne_zero (Subtype.ext hx)
  let αT := mkT αSep (kummer_tUnit_mem_sSup_unramifiedGenSet hTℓ n ha
    (congrArg (fun u : (SeparableClosure F)ˣ ↦ (u.1 : AlgebraicClosure F)) hαSep))
  let βT := mkT βSep (kummer_tUnit_mem_sSup_unramifiedGenSet hTℓ n hb
    (congrArg (fun u : (SeparableClosure F)ˣ ↦ (u.1 : AlgebraicClosure F)) hβSep))
  have hαT : αT ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom a :=
    Units.ext (Subtype.ext
      (congrArg (fun u : (SeparableClosure F)ˣ ↦ (u.1 : AlgebraicClosure F)) hαSep))
  have hβT : βT ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom b :=
    Units.ext (Subtype.ext
      (congrArg (fun u : (SeparableClosure F)ˣ ↦ (u.1 : AlgebraicClosure F)) hβSep))
  let eGal := TauCeti.absoluteGaloisGroupRestrictEquiv F
  have hk_eq : ∀ (x : Fˣ) (γSep : (SeparableClosure F)ˣ)
      (hγSep : γSep ^ ℓ ^ n = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom x)
      (γT : (↥(sSup (unramifiedGenSet F T)))ˣ)
      (hγ_coe : (γT.1 : AlgebraicClosure F) = ((γSep : SeparableClosure F) : AlgebraicClosure F))
      (hγT : γT ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom x)
      (g : AbsoluteGaloisGroup F),
      ((sSupRootCocycle ℓ F T hTℓ n x hγT).1 (sSupMk F T (eGal.symm g))).val •
        coherentKummerGen ℓ F n = kummerCocycle hγSep g :=
    fun x γSep hγSep γT hγ_coe hγT g ↦ by
      have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
      let σ := eGal.symm g
      let q := sSupMk F T σ
      let uT := sSupHilbert90Elem ℓ F T n x hγT q
      let k := (Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n uT)).val
      have huT := sSupPrimRootUnit_pow_val_sSupRootsLog ℓ F T hTℓ n uT
      rw [congrArg ModPowTateTwist.val (sSupRootCocycle_apply ℓ F T hTℓ n x hγT q)]
      change k • coherentKummerGen ℓ F n = kummerCocycle hγSep g
      rw [← ZMod.natCast_zmod_val k, Nat.cast_smul_eq_nsmul]
      refine Additive.toMul.injective (Subtype.ext (Units.ext (Subtype.ext ?_)))
      rw [toMul_nsmul, Subgroup.coe_pow, Units.val_pow_eq_pow_val, toMul_kummerCocycle]
      change ((((coherentKummerGen ℓ F n).toMul :
          rootsOfUnity (ℓ ^ n) (SeparableClosure F)) : (SeparableClosure F)ˣ) ^ k.val :
          SeparableClosure F).1 = _
      rw [SubmonoidClass.coe_pow, coe_toMul_coherentKummerGen, ← coe_sSupPrimRootUnit ℓ F T hTℓ n,
        ← SubmonoidClass.coe_pow, ← Units.val_pow_eq_pow_val, huT, Units.val_mul,
        MulMemClass.coe_mul]
      change ((q γT.1 : ↥(sSup (unramifiedGenSet F T))) : AlgebraicClosure F) *
          ((γT⁻¹ : (↥(sSup (unramifiedGenSet F T)))ˣ).1 : AlgebraicClosure F) =
        ((g γSep.1 : SeparableClosure F) : AlgebraicClosure F) *
          ((γSep⁻¹ : (SeparableClosure F)ˣ).1 : AlgebraicClosure F)
      have hqγ : ((q γT.1 : ↥(sSup (unramifiedGenSet F T))) : AlgebraicClosure F) =
          ((g γSep.1 : SeparableClosure F) : AlgebraicClosure F) := by
        rw [coe_sSupMk_apply F σ γT.1, hγ_coe]
        exact (TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) σ γSep.1).symm.trans
          (congrArg (fun φ : AbsoluteGaloisGroup F ↦ ((φ γSep.1 : SeparableClosure F) :
            AlgebraicClosure F)) (eGal.apply_symm_apply g))
      have hinv_eq : ((γT⁻¹ : (↥(sSup (unramifiedGenSet F T)))ˣ).1 : AlgebraicClosure F) =
          ((γSep⁻¹ : (SeparableClosure F)ˣ).1 : AlgebraicClosure F) := by
        rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
          IntermediateField.coe_inv, IntermediateField.coe_inv, hγ_coe]
      rw [hqγ, hinv_eq]
  obtain ⟨dK, hdK, hdK_val⟩ :
      ∃ d : Z2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (ℓ ^ n)),
        kummerCupSymbol F (ℓ ^ n) hmF a b = QuotientAddGroup.mk d ∧
          ∀ g h : AbsoluteGaloisGroup F,
            d.1 (g, h) = tmul F (ℓ ^ n) (kummerCocycle hαSep g) (g • kummerCocycle hβSep h) := by
    rw [kummerCupSymbol_def, kummerMap_eq_kummerCocycleClass hmF hαSep,
      kummerMap_eq_kummerCocycleClass hmF hβSep, kummerCocycleClass_def, kummerCocycleClass_def]
    dsimp only [QuotientAddGroup.mk'_apply]
    rw [explicitCup11_mk (AbsoluteGaloisGroup F)]
    exact ⟨_, rfl, fun _ _ ↦ rfl⟩
  obtain ⟨cK, hcK, hcK_val⟩ := exists_rep_sSupH2ToKummerLevel_mk ℓ F T hTℓ n
    (sSupRootCupCocycle ℓ F T hTℓ n a b hαT hβT)
  have hcoc : cK = dK := Subtype.ext <| funext fun ⟨g, h⟩ ↦ by
    rw [hcK_val g h, hdK_val g h]
    change (((sSupRootCocycle ℓ F T hTℓ n a hαT).1 (sSupMk F T (eGal.symm g))).val *
        (sSupMk F T (eGal.symm g) •
          (sSupRootCocycle ℓ F T hTℓ n b hβT).1 (sSupMk F T (eGal.symm h))).val) •
        tmul F (ℓ ^ n) (coherentKummerGen ℓ F n) (coherentKummerGen ℓ F n) =
      tmul F (ℓ ^ n) (kummerCocycle hαSep g) (g • kummerCocycle hβSep h)
    have hsmul_g : g • coherentKummerGen ℓ F n =
        (((continuousLocalCyclotomicCharacter ℓ F (eGal.symm g) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) •
          coherentKummerGen ℓ F n := by
      conv_lhs => rw [← eGal.apply_symm_apply g]
      exact smul_coherentKummerGen ℓ F n (eGal.symm g)
    rw [← hk_eq a αSep hαSep αT rfl hαT g, ← hk_eq b βSep hβSep βT rfl hβT h,
      ← kummerSmulLinear_apply F (ℓ ^ n) g, LinearMap.map_smul, kummerSmulLinear_apply,
      hsmul_g, smul_smul, smul_tmul_left_zmod, tmul_smul_right_zmod, smul_smul]
    congr 1
    have hchar :
        (((charPow (sSupCyclotomicChar ℓ F T hTℓ) 1 (sSupMk F T (eGal.symm g)) : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]).toZModPow n) =
        (((continuousLocalCyclotomicCharacter ℓ F (eGal.symm g) : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]).toZModPow n) :=
      congrArg (fun u : ℤ_[ℓ]ˣ ↦ (u : ℤ_[ℓ]).toZModPow n)
        ((charPow_apply _ 1 _).trans ((zpow_one _).trans
          ((sSupCyclotomicChar_mk ℓ F T hTℓ (eGal.symm g)).trans
            (continuousLocalCyclotomicCharacter_apply ℓ F (eGal.symm g)).symm)))
    change ((sSupRootCocycle ℓ F T hTℓ n a hαT).1 (sSupMk F T (eGal.symm g))).val *
        ((((charPow (sSupCyclotomicChar ℓ F T hTℓ) 1 (sSupMk F T (eGal.symm g)) : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]).toZModPow n) *
          ((sSupRootCocycle ℓ F T hTℓ n b hβT).1 (sSupMk F T (eGal.symm h))).val) = _
    exact congrArg (_ * ·)
      ((congrArg (· * _) hchar).trans (mul_comm _ _))
  exact (congrArg (sSupH2ToKummerLevel ℓ F T hTℓ n)
    (sSupTUnitCup_eq_mk ℓ F T hTℓ n ha hb hαT hβT)).trans
    (hcK.trans ((congrArg QuotientAddGroup.mk hcoc).trans hdK.symm))

omit [Fact ℓ.Prime] in
private lemma isOpen_fixingSubgroup_fieldRange {L : Type u} [Field L] [Algebra F L]
    [FiniteDimensional F L] (ι : L →ₐ[F] ↥(sSup (unramifiedGenSet F T))) :
    IsOpen (ι.fieldRange.fixingSubgroup : Set Gal(↥(sSup (unramifiedGenSet F T))/F)) := by
  have _ : FiniteDimensional F ι.fieldRange :=
    Module.Finite.equiv ι.equivFieldRange.toLinearEquiv
  exact (InfiniteGalois.isOpen_iff_finite ι.fieldRange).mpr inferInstance

omit [Fact ℓ.Prime] in
private lemma finiteIndex_fixingSubgroup_fieldRange {L : Type u} [Field L] [Algebra F L]
    [FiniteDimensional F L] (ι : L →ₐ[F] ↥(sSup (unramifiedGenSet F T))) :
    ι.fieldRange.fixingSubgroup.FiniteIndex :=
  OpenSubgroup.finiteIndex_toSubgroup ⟨_, isOpen_fixingSubgroup_fieldRange F T ι⟩

private lemma norm_eq_prod_transversal_sSup {L : Type u} [Field L] [Algebra F L]
    [FiniteDimensional F L] (ι : L →ₐ[F] ↥(sSup (unramifiedGenSet F T)))
    [ι.fieldRange.fixingSubgroup.FiniteIndex] (y : L) :
    algebraMap F ↥(sSup (unramifiedGenSet F T)) (Algebra.norm F y) =
      ∏ q : Gal(↥(sSup (unramifiedGenSet F T))/F) ⧸ ι.fieldRange.fixingSubgroup,
        (q.out : Gal(_/F)) (ι y) := by
  let KS := ↥(sSup (unramifiedGenSet F T))
  have _ : Algebra.IsSeparable F L := Algebra.IsSeparable.of_algHom F KS ι
  have hsplits : ∀ w : L, ((minpoly F w).map (algebraMap F KS)).Splits := fun w ↦ by
    rw [← minpoly.algHom_eq ι ι.injective w]
    exact Normal.splits (normal_sSup_unramifiedGenSet F T) (ι w)
  apply (algebraMap KS (AlgebraicClosure F)).injective
  rw [map_prod, ← IsScalarTower.algebraMap_apply F KS (AlgebraicClosure F),
    Algebra.norm_eq_prod_embeddings (K := F) (L := L) (E := AlgebraicClosure F) y]
  refine (Fintype.prod_equiv ((FieldTheory.fixingSubgroupQuotientEquivAlgHom ι).trans
    (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (AlgebraicClosure F) KS hsplits)) _ _
      fun q ↦ ?_).symm
  have hq : FieldTheory.fixingSubgroupQuotientEquivAlgHom ι q =
      (q.out : Gal(KS/F)).toAlgHom.comp ι := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rw [FieldTheory.fixingSubgroupQuotientEquivAlgHom_mk]
  rw [Equiv.trans_apply, hq, Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

private lemma explicitCor1_sSupSubgroupRootCocycle {L : Type u} [Field L] [Algebra F L]
    [FiniteDimensional F L] (ι : L →ₐ[F] ↥(sSup (unramifiedGenSet F T)))
    (hU : IsOpen (ι.fieldRange.fixingSubgroup : Set Gal(↥(sSup (unramifiedGenSet F T))/F)))
    [ι.fieldRange.fixingSubgroup.FiniteIndex] (n : ℕ) (u : Lˣ)
    (hu_fix : ∀ g : ι.fieldRange.fixingSubgroup,
      Units.map (g : Gal(↥(sSup (unramifiedGenSet F T))/F)).toRingHom.toMonoidHom
        (Units.map ι.toRingHom.toMonoidHom u) = Units.map ι.toRingHom.toMonoidHom u)
    {β : (↥(sSup (unramifiedGenSet F T)))ˣ}
    (hβ : β ^ ℓ ^ n = Units.map ι.toRingHom.toMonoidHom u)
    (hc : valSupportSet F (Algebra.normUnits F u) ⊆ T) :
    explicitCor1 Gal(↥(sSup (unramifiedGenSet F T))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n) ι.fieldRange.fixingSubgroup hU
        (QuotientAddGroup.mk
          (sSupSubgroupRootCocycle ℓ F T hTℓ n ι.fieldRange.fixingSubgroup hu_fix hβ)) =
      sSupTUnitKummer ℓ F T hTℓ n hc := by
  let U := ι.fieldRange.fixingSubgroup
  let GT := Gal(↥(sSup (unramifiedGenSet F T))/F)
  let B : (↥(sSup (unramifiedGenSet F T)))ˣ :=
    ∏ q : GT ⧸ U, Units.map (q.out : GT).toRingHom.toMonoidHom β
  have hB : B ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom (Algebra.normUnits F u) := by
    dsimp only [B]
    rw [← Finset.prod_pow]
    apply Units.ext
    change (Units.coeHom _) (∏ q : GT ⧸ U, _) =
      algebraMap F _ ((Algebra.normUnits F u : Fˣ) : F)
    rw [map_prod, Algebra.coe_normUnits]
    simp only [← map_pow, hβ]
    exact (norm_eq_prod_transversal_sSup F T ι u.1).symm
  let t : GT ⧸ U → GT := Quotient.out
  have ht : ∀ q : GT ⧸ U, (QuotientGroup.mk (t q) : GT ⧸ U) = q := Quotient.out_eq
  have h1 : ∀ q : GT ⧸ U, ∀ γ : GT,
      Units.map γ.toRingHom.toMonoidHom (Units.map (t (γ⁻¹ • q)).toRingHom.toMonoidHom β) =
        Units.map (t q).toRingHom.toMonoidHom
          (Units.map (lWord U t q γ).toRingHom.toMonoidHom β) := fun q γ ↦
    Units.ext <| by
      change γ ((t (γ⁻¹ • q)) β.1) = (t q) ((lWord U t q γ) β.1)
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, transversal_mul_lWord U t q γ]
  have hcoc : cocyclesCor1 GT (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n) U t ht hU
      (sSupSubgroupRootCocycle ℓ F T hTℓ n U hu_fix hβ) =
      sSupRootCocycle ℓ F T hTℓ n _ hB := Subtype.ext <| funext fun γ ↦ by
    rw [coe_cocyclesCor1, cochainsCor1_apply]
    change ∑ q : GT ⧸ U, t q • (sSupSubgroupRootCocycle ℓ F T hTℓ n U hu_fix hβ).1
        ⟨lWord U t q γ, lWord_mem U t ht q γ⟩ = (sSupRootCocycle ℓ F T hTℓ n _ hB).1 γ
    have hterm : ∀ q : GT ⧸ U,
        t q • (sSupSubgroupRootCocycle ℓ F T hTℓ n U hu_fix hβ).1
          ⟨lWord U t q γ, lWord_mem U t ht q γ⟩ =
        Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n
          ⟨Units.map γ.toRingHom.toMonoidHom (Units.map (t (γ⁻¹ • q)).toRingHom.toMonoidHom β) *
              (Units.map (t q).toRingHom.toMonoidHom β)⁻¹,
            (mem_rootsOfUnity (ℓ ^ n) _).mpr <| by
              rw [h1 q γ, ← map_inv, ← map_mul, ← map_pow, mul_pow, ← map_pow, inv_pow, hβ,
                hu_fix ⟨lWord U t q γ, lWord_mem U t ht q γ⟩, mul_inv_cancel, map_one]⟩) :=
      fun q ↦ by
        refine (congrArg (t q • ·) (sSupSubgroupRootCocycle_apply ℓ F T hTℓ n U hu_fix hβ
          ⟨lWord U t q γ, lWord_mem U t ht q γ⟩)).trans
          ((sSupRootsLog_equivariant ℓ F T hTℓ n (t q) _).symm.trans ?_)
        congr 2
        ext1
        change Units.map (t q).toRingHom.toMonoidHom
            (Units.map (lWord U t q γ).toRingHom.toMonoidHom β * β⁻¹) =
          Units.map γ.toRingHom.toMonoidHom (Units.map (t (γ⁻¹ • q)).toRingHom.toMonoidHom β) *
            (Units.map (t q).toRingHom.toMonoidHom β)⁻¹
        rw [map_mul, map_inv, h1 q γ]
    refine (Finset.sum_congr rfl fun q _ ↦ hterm q).trans ?_
    refine (toAdd_prod _ _).symm.trans ((congrArg Multiplicative.toAdd (map_prod _ _ _).symm).trans
      ((congrArg (fun w ↦ Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n w)) ?_).trans
        (sSupRootCocycle_apply ℓ F T hTℓ n _ hB γ).symm))
    ext1
    apply Units.ext
    change (Units.coeHom _) ((rootsOfUnity (ℓ ^ n) _).subtype (∏ q : GT ⧸ U, _)) =
      γ B.1 * (B⁻¹ : (↥(sSup (unramifiedGenSet F T)))ˣ).1
    rw [map_prod, map_prod]
    refine (Finset.prod_congr (g := fun x ↦ γ ((t (γ⁻¹ • x)) β.1) * ((t x) β.1)⁻¹)
      rfl fun x _ ↦ ?_).trans ?_
    · change ((Units.map γ.toRingHom.toMonoidHom (Units.map (t (γ⁻¹ • x)).toRingHom.toMonoidHom β) *
          (Units.map (t x).toRingHom.toMonoidHom β)⁻¹ :
          (↥(sSup (unramifiedGenSet F T)))ˣ) : ↥(sSup (unramifiedGenSet F T))) =
        γ ((t (γ⁻¹ • x)) β.1) * ((t x) β.1)⁻¹
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      rfl
    · rw [Finset.prod_mul_distrib, Units.val_inv_eq_inv_val]
      dsimp only [B]
      change _ = γ ((Units.coeHom _) (∏ q : GT ⧸ U, _)) * ((Units.coeHom _) (∏ q : GT ⧸ U, _))⁻¹
      rw [map_prod, ← Finset.prod_inv_distrib]
      change _ = γ (∏ q : GT ⧸ U, (t q) β.1) * ∏ q : GT ⧸ U, ((t q) β.1)⁻¹
      rw [map_prod]
      exact congrArg (· * _) (Fintype.prod_equiv (MulAction.toPerm γ⁻¹) _ _ fun _ ↦ rfl)
  exact (explicitCor1_mk _ _ U hU _).trans
    ((congrArg QuotientAddGroup.mk hcoc).trans
      (sSupTUnitKummer_eq_rootCocycle ℓ F T hTℓ n hc hB).symm)

omit [Fact ℓ.Prime] [NumberField F] [Field F] in
private lemma isUnramifiedIn_of_algEquiv_mts {K E₁ E₂ : Type u} [Field K] [NumberField K]
    [Field E₁] [NumberField E₁] [Algebra K E₁] [Field E₂] [NumberField E₂] [Algebra K E₂]
    (e : E₁ ≃ₐ[K] E₂) {I : Ideal (𝓞 K)} (h₁ : Algebra.IsUnramifiedIn (𝓞 E₁) I) :
    Algebra.IsUnramifiedIn (𝓞 E₂) I := by
  let _ : Algebra E₂ E₁ := e.symm.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower K E₂ E₁ := IsScalarTower.of_algebraMap_eq fun x ↦ (e.symm.commutes x).symm
  have _ : IsScalarTower (𝓞 K) (𝓞 E₂) (𝓞 E₁) := inferInstance
  intro q hq hqI
  have _ : q.IsPrime := hq
  have _ : q.LiesOver I := hqI
  exact TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 E₁) h₁ q

omit [Fact ℓ.Prime] in
private lemma valuation_eq_one_of_notMem {u : Fˣ} (hu : valSupportSet F u ⊆ T)
    {v : HeightOneSpectrum (𝓞 F)} (hvT : v ∉ T) :
    v.valuation F (u : F) = 1 := by
  by_contra hne
  exact hvT (hu (mem_valSupportSet_iff.mpr hne))

omit [Fact ℓ.Prime] in
private lemma valSupportSet_mul_subset {u₁ u₂ : Fˣ}
    (hu₁ : valSupportSet F u₁ ⊆ T) (hu₂ : valSupportSet F u₂ ⊆ T) :
    valSupportSet F (u₁ * u₂) ⊆ T := fun v hv ↦ by
  by_contra hvT
  exact (mem_valSupportSet_iff.mp hv) <| by
    rw [Units.val_mul, map_mul, valuation_eq_one_of_notMem F T hu₁ hvT,
      valuation_eq_one_of_notMem F T hu₂ hvT, mul_one]

private lemma exists_eval_one_sSupTUnitCup_eq_zero (n : ℕ) {a b : Fˣ}
    (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T) (hab : (a : F) + (b : F) = 1)
    {f : F[X]} (hirr : Irreducible f) (hmonic : f.Monic)
    (hdvd : f ∣ X ^ (ℓ ^ n) - C (a : F)) :
    ∃ (c : Fˣ) (hc : valSupportSet F c ⊆ T), (c : F) = f.eval 1 ∧
      sSupTUnitCup ℓ F T hTℓ n ha hc = 0 := by
  let m : ℕ := ℓ ^ n
  have hm_pos : 0 < m := pow_pos hℓ.out.pos n
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have _ : NeZero m := ⟨hm_ne⟩
  have ha1 : (a : F) ≠ 1 := fun h1 ↦ b.ne_zero (by linear_combination hab - h1)
  have _ : Fact (Irreducible f) := ⟨hirr⟩
  let L := AdjoinRoot f
  have _ : FiniteDimensional F L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have _ : NumberField L := NumberField.of_module_finite F L
  let θ : L := AdjoinRoot.root f
  have hθ : θ ^ m = algebraMap F L (a : F) := by
    have h0 := AdjoinRoot.mk_eq_zero.mpr hdvd
    rw [← AdjoinRoot.aeval_eq, map_sub, map_pow, aeval_X, aeval_C] at h0
    exact sub_eq_zero.mp h0
  have hθ1 : (1 : L) - θ ≠ 0 := fun h0 ↦ by
    rw [← sub_eq_zero.mp h0, one_pow, eq_comm, map_eq_one_iff _ (algebraMap F L).injective] at hθ
    exact ha1 hθ
  let uL : Lˣ := Units.mk0 ((1 : L) - θ) hθ1
  let c : Fˣ := Algebra.normUnits F uL
  have hc_eval : (c : F) = f.eval 1 := by
    dsimp only [c, uL]
    rw [Algebra.coe_normUnits, Units.val_mk0, ← map_one (AdjoinRoot.of f),
      AdjoinRoot.norm_algebraMap_sub_root hmonic]
  have hc_supp : valSupportSet F c ⊆ T :=
    valSupportSet_normUnits_one_sub_root_subset ℓ ha hb hab hdvd hθ1
  obtain ⟨xBar, hxBar⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) f
    (degree_pos_of_irreducible hirr).ne'
  have hx_pow : xBar ^ m = algebraMap F (AlgebraicClosure F) (a : F) := by
    rcases hdvd with ⟨q, hq⟩
    have haev := congrArg (aeval xBar) hq
    rw [map_sub, map_pow, aeval_X, aeval_C, map_mul, hxBar, zero_mul, sub_eq_zero] at haev
    exact haev
  have hx_KS : xBar ∈ sSup (unramifiedGenSet F T) :=
    kummer_tUnit_mem_sSup_unramifiedGenSet hTℓ n ha hx_pow
  let KS := ↥(sSup (unramifiedGenSet F T))
  let xKS : KS := ⟨xBar, hx_KS⟩
  have hxKS_eval : aeval xKS f = 0 :=
    Subtype.ext ((aeval_algHom_apply (sSup (unramifiedGenSet F T)).val xKS f).symm.trans hxBar)
  let ι : L →ₐ[F] KS := AdjoinRoot.liftAlgHom f (Algebra.ofId F KS) xKS hxKS_eval
  have hιθ : ι θ = xKS := AdjoinRoot.liftAlgHom_root f _ _ _
  let TL : Set (HeightOneSpectrum (𝓞 L)) := {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 F) ∈ T}
  have hTL_ℓ : primeDivisorsSet L ℓ ⊆ TL := fun w hw ↦ hTℓ <| by
    rw [mem_primeDivisorsSet_iff] at hw ⊢
    exact Ideal.mem_comap.mpr (by simpa using hw)
  have huL_supp : valSupportSet L uL ⊆ TL := fun w hw ↦ by
    by_contra hwT
    let v := w.under (𝓞 F)
    have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have hwa : w.valuation L (algebraMap F L (a : F)) = 1 := by
      rw [← HeightOneSpectrum.valuation_liesOver L v w (a : F),
        valuation_eq_one_of_notMem F T ha hwT, one_pow]
    have hwb : w.valuation L (algebraMap F L (b : F)) = 1 := by
      rw [← HeightOneSpectrum.valuation_liesOver L v w (b : F),
        valuation_eq_one_of_notMem F T hb hwT, one_pow]
    have habL : algebraMap F L (a : F) + algebraMap F L (b : F) = 1 := by
      rw [← map_add, hab, map_one]
    exact (mem_valSupportSet_iff.mp hw)
      (valuation_one_sub_eq_one_of_pow_eq (w.valuation L) hm_pos hwa hwb habL hθ)
  obtain ⟨βBar, hβBar⟩ := IsAlgClosed.exists_pow_nat_eq ((1 : AlgebraicClosure F) - xBar) hm_pos
  have hβ_KS : βBar ∈ sSup (unramifiedGenSet F T) := by
    let ιBar : L →ₐ[F] AlgebraicClosure F := (sSup (unramifiedGenSet F T)).val.comp ι
    let _ : Algebra L (AlgebraicClosure F) := ιBar.toRingHom.toAlgebra
    have _ : IsScalarTower F L (AlgebraicClosure F) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (ιBar.commutes r).symm
    have _ : IsAlgClosure L (AlgebraicClosure F) :=
      { isAlgClosed := inferInstance
        isAlgebraic := Algebra.IsAlgebraic.tower_top L (K := F) (A := AlgebraicClosure F) }
    let eClos : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure F :=
      IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure F)
    have hsymm_pow : (eClos.symm βBar) ^ m = algebraMap L (AlgebraicClosure L) uL.1 := by
      apply eClos.injective
      rw [map_pow, eClos.apply_symm_apply, hβBar, AlgEquiv.commutes]
      change (1 : AlgebraicClosure F) - xBar = ιBar ((1 : L) - θ)
      rw [map_sub, map_one]
      exact congrArg (1 - ·) (congrArg Subtype.val hιθ).symm
    have hmem_L : eClos.symm βBar ∈ sSup (unramifiedGenSet L TL) :=
      kummer_tUnit_mem_sSup_unramifiedGenSet hTL_ℓ n huL_supp hsymm_pow
    obtain ⟨ML, hML, hβ_ML⟩ := exists_mem_unramifiedGenSet_of_mem_sSup hmem_L
    rcases mem_unramifiedGenSet_iff.mp hML with ⟨hfinML, _, hurML⟩
    have _ : FiniteDimensional L ML := hfinML
    let MF : IntermediateField F (AlgebraicClosure F) := (ML.map eClos.toAlgHom).restrictScalars F
    let incLMF : L →ₐ[F] MF :=
      { toRingHom := algebraMap L ↥(ML.map eClos.toAlgHom)
        commutes' := fun r ↦ Subtype.ext (ιBar.commutes r) }
    let _ : Algebra L MF := incLMF.toRingHom.toAlgebra
    have _ : IsScalarTower F L MF :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (incLMF.commutes r).symm
    let eML_MF : ML ≃ₐ[L] MF := IntermediateField.equivMap ML eClos.toAlgHom
    have _ : FiniteDimensional L MF := Module.Finite.equiv eML_MF.toLinearEquiv
    have _ : FiniteDimensional F MF := Module.Finite.trans L MF
    have _ : NumberField MF := NumberField.of_module_finite F MF
    have _ : NumberField ML := NumberField.of_module_finite L ML
    have hur_MF : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T →
        Algebra.IsUnramifiedIn (𝓞 MF) v.asIdeal := fun v hvT ↦ by
      obtain ⟨EL, hEL, hx_EL⟩ := exists_mem_unramifiedGenSet_of_mem_sSup hx_KS
      rcases mem_unramifiedGenSet_iff.mp hEL with ⟨hfinEL, _, hurEL⟩
      have _ : FiniteDimensional F EL := hfinEL
      have _ : NumberField EL := NumberField.of_module_finite F EL
      let xEL : EL := ⟨xBar, hx_EL⟩
      have hxEL_eval : aeval xEL f = 0 :=
        Subtype.ext ((aeval_algHom_apply EL.val xEL f).symm.trans hxBar)
      let ιEL : L →ₐ[F] EL := AdjoinRoot.liftAlgHom f (Algebra.ofId F EL) xEL hxEL_eval
      let _ : Algebra L EL := ιEL.toRingHom.toAlgebra
      have _ : IsScalarTower F L EL :=
        IsScalarTower.of_algebraMap_eq fun r ↦ (ιEL.commutes r).symm
      have _ : IsScalarTower (𝓞 F) (𝓞 L) (𝓞 EL) := inferInstance
      have _ : FaithfulSMul (𝓞 F) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 L) F L
      intro Q hQp hQlies
      have _ : Q.IsPrime := hQp
      have _ : Q.LiesOver v.asIdeal := hQlies
      let PL : Ideal (𝓞 L) := Q.under (𝓞 L)
      have _ : PL.IsPrime := Q.comap_isPrime _
      have _ : Q.LiesOver PL := ⟨rfl⟩
      have hPL_lies : PL.LiesOver v.asIdeal :=
        ⟨by rw [hQlies.over, Ideal.under_def, Ideal.under_def,
          IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 L) (𝓞 MF), Ideal.comap_comap]⟩
      have _ : Algebra.IsUnramifiedAt (𝓞 F) PL :=
        TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 EL) (hurEL v hvT) PL
      have hPL_ne : PL ≠ ⊥ := fun hbot ↦ v.ne_bot
        (hPL_lies.over ▸ hbot ▸
          Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)))
      let wPL : HeightOneSpectrum (𝓞 L) := ⟨PL, inferInstance, hPL_ne⟩
      have hw_eq : wPL.under (𝓞 F) = v := HeightOneSpectrum.ext hPL_lies.over.symm
      have hwPL_not : wPL ∉ TL := fun hm_TL ↦ hvT (hw_eq ▸ hm_TL)
      have _ : Algebra.IsUnramifiedAt (𝓞 L) Q :=
        isUnramifiedIn_of_algEquiv_mts eML_MF (hurML wPL hwPL_not) Q hQp ⟨rfl⟩
      exact Algebra.IsUnramifiedAt.comp PL Q
    let N_MF := IntermediateField.normalClosure F MF (AlgebraicClosure F)
    have hnc_fin : FiniteDimensional F N_MF :=
      normalClosure.is_finiteDimensional F MF (AlgebraicClosure F)
    have hnc_gal : IsGalois F N_MF :=
      { to_isSeparable := Algebra.IsSeparable.of_integral F N_MF
        to_normal := normalClosure.normal F MF (AlgebraicClosure F) }
    have _ : NumberField N_MF := NumberField.of_module_finite F N_MF
    have hur_nc : ∀ v ∉ T, Algebra.IsUnramifiedIn (𝓞 N_MF) v.asIdeal := fun v hvT ↦ by
      let MF_N : IntermediateField F N_MF := MF.comap N_MF.val
      let eMN : MF_N ≃ₐ[F] MF :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩
          invFun := fun z ↦ ⟨⟨z.1, IntermediateField.le_normalClosure MF z.2⟩, z.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      have hur1 : Algebra.IsUnramifiedIn (𝓞 ↥(IntermediateField.normalClosure F MF_N N_MF))
          v.asIdeal :=
        (Ideal.isUnramifiedIn_normalClosure_iff v.asIdeal MF_N).mpr
          (isUnramifiedIn_of_algEquiv_mts eMN.symm (hur_MF v hvT))
      have hnc_top : IntermediateField.normalClosure F MF_N N_MF = ⊤ := by
        rw [eq_top_iff]
        intro z _
        let subN : IntermediateField F (AlgebraicClosure F) :=
          (IntermediateField.normalClosure F MF_N N_MF).map N_MF.val
        have hsub : MF ≤ subN := fun y hy ↦
          ⟨⟨y, IntermediateField.le_normalClosure MF hy⟩,
            IntermediateField.le_normalClosure MF_N hy, rfl⟩
        have _ : Normal F subN := Normal.of_algEquiv
          (IntermediateField.equivMap (IntermediateField.normalClosure F MF_N N_MF) N_MF.val)
        have hle : N_MF ≤ subN :=
          (IntermediateField.normalClosure_mono MF subN hsub).trans_eq
            (IntermediateField.normalClosure_of_normal subN)
        obtain ⟨w, hw, hwz⟩ := hle z.2
        exact (Subtype.ext hwz : w = z) ▸ hw
      exact isUnramifiedIn_of_algEquiv_mts
        ((IntermediateField.equivOfEq hnc_top).trans IntermediateField.topEquiv) hur1
    have hN_mem : N_MF ∈ unramifiedGenSet F T :=
      mem_unramifiedGenSet_iff.mpr ⟨hnc_fin, hnc_gal, hur_nc⟩
    have hβ_MF : βBar ∈ MF := ⟨eClos.symm βBar, hβ_ML, eClos.apply_symm_apply βBar⟩
    exact le_sSup hN_mem ((IntermediateField.le_normalClosure MF) hβ_MF)
  let xUnit : KSˣ := Units.mk0 xKS fun h0 ↦ by
    have hz : xBar = 0 := congrArg Subtype.val h0
    rw [hz, zero_pow hm_ne] at hx_pow
    exact a.ne_zero
      ((map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mp hx_pow.symm)
  have hxUnit_pow : xUnit ^ m = Units.map (algebraMap F KS).toMonoidHom a :=
    Units.ext (Subtype.ext hx_pow)
  let βUnit : KSˣ := Units.mk0 ⟨βBar, hβ_KS⟩ fun h0 ↦ by
    have hz : βBar = 0 := congrArg Subtype.val h0
    rw [hz, zero_pow hm_ne] at hβBar
    have h1x : (1 : KS) - xKS = 0 := Subtype.ext hβBar.symm
    exact hθ1 ((map_eq_zero_iff ι ι.injective).mp (by
      rw [map_sub, map_one, hιθ]
      exact h1x))
  have hβUnit_pow : βUnit ^ m = Units.map ι.toRingHom.toMonoidHom uL := by
    apply Units.ext
    apply Subtype.ext
    change βBar ^ m = ((ι ((1 : L) - θ) : KS) : AlgebraicClosure F)
    rw [hβBar, map_sub, map_one, hιθ]
    rfl
  let U := ι.fieldRange.fixingSubgroup
  have hU := isOpen_fixingSubgroup_fieldRange F T ι
  have _ := finiteIndex_fixingSubgroup_fieldRange F T ι
  have hres_zero : explicitRes1 Gal(KS/F) _ U (sSupTUnitKummer ℓ F T hTℓ n ha) = 0 := by
    refine (congrArg (explicitRes1 Gal(KS/F) _ U)
      (sSupTUnitKummer_eq_rootCocycle ℓ F T hTℓ n ha hxUnit_pow)).trans
      ((explicitRes1_mk Gal(KS/F) _ U _).trans ?_)
    rw [QuotientAddGroup.eq_zero_iff]
    refine AddSubgroup.mem_addSubgroupOf.mpr (mem_B1_iff.mpr ⟨0, fun g ↦ ?_⟩)
    rw [cocyclesMap1_apply, AddMonoidHom.id_apply, smul_zero, sub_self]
    have hg_fix : Units.map (g : Gal(KS/F)).toRingHom.toMonoidHom xUnit = xUnit :=
      Units.ext (g.2 ⟨xKS, ⟨θ, hιθ⟩⟩)
    rw [sSupRootCocycle_apply]
    change 0 = Multiplicative.toAdd (sSupRootsLog ℓ F T hTℓ n
      (sSupHilbert90Elem ℓ F T n a hxUnit_pow (g : Gal(KS/F))))
    have hu1 : sSupHilbert90Elem ℓ F T n a hxUnit_pow (g : Gal(KS/F)) = 1 := by
      ext1
      rw [Subgroup.coe_one]
      change Units.map (g : Gal(KS/F)).toRingHom.toMonoidHom xUnit * xUnit⁻¹ = 1
      rw [hg_fix, mul_inv_cancel]
    rw [hu1, map_one, toAdd_one]
  have hu_fix : ∀ g : U,
      Units.map (g : Gal(KS/F)).toRingHom.toMonoidHom
        (Units.map ι.toRingHom.toMonoidHom uL) = Units.map ι.toRingHom.toMonoidHom uL :=
    fun g ↦ Units.ext (g.2 ⟨ι uL.1, ⟨uL.1, rfl⟩⟩)
  let yU : H1 U (ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n) :=
    QuotientAddGroup.mk (sSupSubgroupRootCocycle ℓ F T hTℓ n U hu_fix hβUnit_pow)
  have hcor := explicitCor1_sSupSubgroupRootCocycle ℓ F T hTℓ ι hU n uL hu_fix hβUnit_pow hc_supp
  refine ⟨c, hc_supp, hc_eval, ?_⟩
  unfold sSupTUnitCup
  refine (congrArg (sSupCupHom ℓ F T hTℓ n (sSupTUnitKummer ℓ F T hTℓ n ha)) hcor.symm).trans ?_
  unfold sSupCupHom
  let M₁ := ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 1 n
  let M₂ := ModPowTateTwist (sSupCyclotomicChar ℓ F T hTℓ) 2 n
  let cupU := explicitCup11 U M₁ M₁ M₂
    (modPowTwistPairing ℓ (sSupCyclotomicChar ℓ F T hTℓ) n)
    continuous_of_discreteTopology
    (fun g m y ↦ modPowTwistPairing_smul ℓ (sSupCyclotomicChar ℓ F T hTℓ) n (g : Gal(KS/F)) m y)
  have hcup0 : cupU 0 yU = 0 := DFunLike.congr_fun cupU.map_zero yU
  exact (explicitCup_projection11 Gal(KS/F) M₁ M₁ M₂ U hU
    (modPowTwistPairing ℓ (sSupCyclotomicChar ℓ F T hTℓ) n)
    continuous_of_discreteTopology (modPowTwistPairing_smul ℓ (sSupCyclotomicChar ℓ F T hTℓ) n)
    (sSupTUnitKummer ℓ F T hTℓ n ha) yU).symm.trans
    ((congrArg (explicitCor2 Gal(KS/F) M₂ U hU)
      ((congrArg (fun z ↦ cupU z yU) hres_zero).trans hcup0)).trans
      (explicitCor2 Gal(KS/F) M₂ U hU).map_zero)

/-- **Steinberg Relation on `G_{F, T}` at Finite Level `n`**: if `(a : F) + (b : F) = 1`, then
`sSupTUnitCup ℓ F T hTℓ n ha hb = 0`. -/
theorem sSupTUnitCup_eq_zero_of_add_eq_one (n : ℕ) {a b : Fˣ}
    (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T) (hab : (a : F) + (b : F) = 1) :
    sSupTUnitCup ℓ F T hTℓ n ha hb = 0 := by
  classical
  let m : ℕ := ℓ ^ n
  have hm_ne : m ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
  let p : F[X] := X ^ m - C (a : F)
  have hpmonic : p.Monic := monic_X_pow_sub_C (a : F) hm_ne
  have hprod := leadingCoeff_mul_prod_normalizedFactors p
  rw [hpmonic.leadingCoeff, C_1, one_mul] at hprod
  obtain ⟨c, hc_supp, hc_eval, hc0⟩ :
      ∃ (c : Fˣ) (hc : valSupportSet F c ⊆ T), (c : F) = p.eval 1 ∧
        sSupTUnitCup ℓ F T hTℓ n ha hc = 0 := by
    rw [← hprod, eval_multiset_prod]
    refine Multiset.prod_induction
      (fun y ↦ ∃ (c : Fˣ) (hc : valSupportSet F c ⊆ T), (c : F) = y ∧
        sSupTUnitCup ℓ F T hTℓ n ha hc = 0) _ ?_ ?_ ?_
    · rintro _ _ ⟨c₁, hc₁, rfl, h₀₁⟩ ⟨c₂, hc₂, rfl, h₀₂⟩
      have hc₁₂ := valSupportSet_mul_subset F T hc₁ hc₂
      refine ⟨c₁ * c₂, hc₁₂, Units.val_mul c₁ c₂, ?_⟩
      exact (sSupTUnitCup_mul_right ℓ F T hTℓ n ha hc₁ hc₂ hc₁₂).trans
        ((congrArg₂ (· + ·) h₀₁ h₀₂).trans (add_zero 0))
    · have h1_supp : valSupportSet F 1 ⊆ T := fun v hv ↦
        False.elim ((mem_valSupportSet_iff.mp hv) (v.valuation F).map_one)
      refine ⟨1, h1_supp, Units.val_one, ?_⟩
      unfold sSupTUnitCup
      have h1_zero : sSupTUnitKummer ℓ F T hTℓ n h1_supp = 0 := by
        have h11 : valSupportSet F (1 * 1) ⊆ T := by rwa [mul_one]
        have hmul := sSupTUnitKummer_mul ℓ F T hTℓ n h1_supp h1_supp h11
        have heq : ∀ {u : Fˣ} (_ : u = 1) (hu : valSupportSet F u ⊆ T),
            sSupTUnitKummer ℓ F T hTℓ n hu = sSupTUnitKummer ℓ F T hTℓ n h1_supp := by
          rintro _ rfl _
          rfl
        exact add_eq_left.mp ((heq (mul_one 1) h11).symm.trans hmul).symm
      exact (congrArg (sSupCupHom ℓ F T hTℓ n (sSupTUnitKummer ℓ F T hTℓ n ha)) h1_zero).trans
        (sSupCupHom ℓ F T hTℓ n (sSupTUnitKummer ℓ F T hTℓ n ha)).map_zero
    · intro y hy
      obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨hirr, hmonic, hdvd⟩ := (Polynomial.mem_normalizedFactors_iff hpmonic.ne_zero).mp hf
      exact exists_eval_one_sSupTUnitCup_eq_zero ℓ F T hTℓ n ha hb hab hirr hmonic hdvd
  have hcb : c = b := Units.ext <| by
    rw [hc_eval, eval_sub, eval_pow, eval_X, eval_C, one_pow, ← hab, add_sub_cancel_left]
  subst hcb
  exact hc0

/-- `T`-ramified `ℤ_ℓ`-adic Kummer cup product on `G_{F, T}` for finite `T ⊇ primeDivisorsSet F ℓ`.
-/
def sSupTUnitPadicCup (hTfin : T.Finite) {a b : Fˣ}
    (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T) :
    H2 Gal(↥(sSup (unramifiedGenSet F T))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F T hTℓ) 2) :=
  (sSupPadicLineH2LinearEquivProjLim ℓ hTfin hTℓ 2).symm
    ⟨fun n ↦ sSupTUnitCup ℓ F T hTℓ n ha hb,
      fun n ↦ modPowLineH2Step_sSupTUnitCup ℓ F T hTℓ n ha hb⟩

private lemma padicLineH2LevelProj_sSupTUnitPadicCup (hTfin : T.Finite) (n : ℕ)
    {a b : Fˣ} (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T) :
    padicLineH2LevelProj (sSupCyclotomicChar ℓ F T hTℓ) 2 n
        (sSupTUnitPadicCup ℓ F T hTℓ hTfin ha hb) =
      sSupTUnitCup ℓ F T hTℓ n ha hb := by
  rw [← val_sSupPadicLineH2LinearEquivProjLim_apply ℓ hTfin hTℓ 2]
  exact congrArg (fun u : ProjLim _ _ ↦ u.1 n)
    ((sSupPadicLineH2LinearEquivProjLim ℓ hTfin hTℓ 2).apply_symm_apply _)

attribute [irreducible] sSupTUnitPadicCup

private lemma eq_of_padicLineH2LevelProj_eq (hTfin : T.Finite)
    {x y : H2 Gal(↥(sSup (unramifiedGenSet F T))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F T hTℓ) 2)}
    (h : ∀ n : ℕ, padicLineH2LevelProj (sSupCyclotomicChar ℓ F T hTℓ) 2 n x =
      padicLineH2LevelProj (sSupCyclotomicChar ℓ F T hTℓ) 2 n y) :
    x = y :=
  (sSupPadicLineH2LinearEquivProjLim ℓ hTfin hTℓ 2).injective <|
    ProjLim.ext fun n ↦
      (val_sSupPadicLineH2LinearEquivProjLim_apply ℓ hTfin hTℓ 2 x n).trans
        ((h n).trans (val_sSupPadicLineH2LinearEquivProjLim_apply ℓ hTfin hTℓ 2 y n).symm)

end SSupKummer

/-! ### 2. Unconditional Global `ℤ_ℓ`-Adic Kummer Pairing and Tate Galois Symbol -/

section GlobalPadicSymbol

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]

omit [Fact ℓ.Prime] in
private def sSupMonoUnit {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂)
    (γ : (↥(sSup (unramifiedGenSet F S₁)))ˣ) : (↥(sSup (unramifiedGenSet F S₂)))ˣ :=
  have hmono : sSup (unramifiedGenSet F S₁) ≤ sSup (unramifiedGenSet F S₂) :=
    sSup_le_sSup fun _ hE ↦
      let ⟨hf, hg, hu⟩ := mem_unramifiedGenSet_iff.mp hE
      mem_unramifiedGenSet_iff.mpr ⟨hf, hg, fun v hv₂ ↦ hu v (fun hv₁ ↦ hv₂ (hS hv₁))⟩
  ⟨⟨γ.val.1, hmono γ.val.2⟩, ⟨γ.inv.1, hmono γ.inv.2⟩,
    Subtype.ext (congrArg (fun z : ↥(sSup (unramifiedGenSet F S₁)) ↦ z.1) γ.val_inv),
    Subtype.ext (congrArg (fun z : ↥(sSup (unramifiedGenSet F S₁)) ↦ z.1) γ.inv_val)⟩

omit [Fact ℓ.Prime] [NumberField F] in
private lemma sSupMonoUnit_pow_eq {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂)
    (n : ℕ) (x : Fˣ) (γ : (↥(sSup (unramifiedGenSet F S₁)))ˣ)
    (hγ : γ ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom x) :
    sSupMonoUnit F hS γ ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom x := by
  apply Units.ext
  apply Subtype.ext
  have hc := congrArg (fun u : (↥(sSup (unramifiedGenSet F S₁)))ˣ ↦ (u.1 : AlgebraicClosure F)) hγ
  rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow] at hc ⊢
  exact hc

private lemma sSupRootCocycle_placeMonoHom {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (h₁ℓ : primeDivisorsSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂) (n : ℕ) (x : Fˣ)
    (γ₁ : (↥(sSup (unramifiedGenSet F S₁)))ˣ)
    (hγ₁ : γ₁ ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom x)
    (hγ₂ : sSupMonoUnit F hS γ₁ ^ ℓ ^ n = Units.map (algebraMap F _).toMonoidHom x)
    (g : Gal(↥(sSup (unramifiedGenSet F S₂))/F)) :
    ((sSupRootCocycle ℓ F S₁ h₁ℓ n x hγ₁).1 (sSupPlaceMonoHom hS g)).val =
      ((sSupRootCocycle ℓ F S₂ (h₁ℓ.trans hS) n x hγ₂).1 g).val := by
  obtain ⟨σ, rfl⟩ := surjective_sSupMk F S₂ g
  let u₁ := sSupHilbert90Elem ℓ F S₁ n x hγ₁ (sSupMk F S₁ σ)
  let k₁ := (Multiplicative.toAdd (sSupRootsLog ℓ F S₁ h₁ℓ n u₁)).val
  have hu₁ : sSupPrimRootUnit ℓ F S₁ h₁ℓ n ^ k₁.val =
      Units.map (sSupMk F S₁ σ).toRingHom.toMonoidHom γ₁ * γ₁⁻¹ :=
    sSupPrimRootUnit_pow_val_sSupRootsLog ℓ F S₁ h₁ℓ n u₁
  have hu₂_val :
      Units.map (sSupMk F S₂ σ).toRingHom.toMonoidHom (sSupMonoUnit F hS γ₁) *
          (sSupMonoUnit F hS γ₁)⁻¹ =
        sSupPrimRootUnit ℓ F S₂ (h₁ℓ.trans hS) n ^ k₁.val := by
    apply Units.ext
    apply Subtype.ext
    have hu₁_coe := congrArg
      (fun u : (↥(sSup (unramifiedGenSet F S₁)))ˣ ↦ (u.1 : AlgebraicClosure F)) hu₁
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, coe_sSupPrimRootUnit,
      Units.val_mul, MulMemClass.coe_mul] at hu₁_coe
    rw [Units.val_mul, MulMemClass.coe_mul, Units.val_pow_eq_pow_val,
      SubmonoidClass.coe_pow, coe_sSupPrimRootUnit, hu₁_coe]
    exact congrArg (· * (γ₁.inv : AlgebraicClosure F))
      ((coe_sSupMk_apply F σ (sSupMonoUnit F hS γ₁).1).trans (coe_sSupMk_apply F σ γ₁.1).symm)
  have hv₁ := congrArg ModPowTateTwist.val
    (sSupRootCocycle_apply ℓ F S₁ h₁ℓ n x hγ₁ (sSupMk F S₁ σ))
  have hv₂ : ((sSupRootCocycle ℓ F S₂ (h₁ℓ.trans hS) n x hγ₂).1 (sSupMk F S₂ σ)).val =
      (k₁.val : ZMod (ℓ ^ n)) :=
    (congrArg ModPowTateTwist.val
      (sSupRootCocycle_apply ℓ F S₂ (h₁ℓ.trans hS) n x hγ₂ (sSupMk F S₂ σ))).trans
      ((congrArg (fun w ↦ (Multiplicative.toAdd (sSupRootsLog ℓ F S₂ (h₁ℓ.trans hS) n w)).val)
        (Subtype.ext hu₂_val)).trans (congrArg ModPowTateTwist.val
          (sSupRootsLog_pow_nat ℓ F S₂ (h₁ℓ.trans hS) n k₁.val)))
  exact (congrArg (fun q ↦ ((sSupRootCocycle ℓ F S₁ h₁ℓ n x hγ₁).1 q).val)
    (sSupPlaceMonoHom_mk hS σ)).trans (hv₁.trans ((ZMod.natCast_zmod_val k₁).symm.trans hv₂.symm))

private lemma sSupEnlarge_sSupTUnitPadicCup {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (h₁fin : S₁.Finite) (h₂fin : S₂.Finite) (h₁ℓ : primeDivisorsSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂)
    {a b : Fˣ} (h_a : valSupportSet F a ⊆ S₁) (h_b : valSupportSet F b ⊆ S₁) :
    sSupEnlargePadicLineH2 ℓ h₁ℓ hS 2 (sSupTUnitPadicCup ℓ F S₁ h₁ℓ h₁fin h_a h_b) =
      sSupTUnitPadicCup ℓ F S₂ (h₁ℓ.trans hS) h₂fin (h_a.trans hS) (h_b.trans hS) := by
  refine eq_of_padicLineH2LevelProj_eq ℓ F S₂ (h₁ℓ.trans hS) h₂fin fun n ↦ ?_
  let α₁ := (exists_sSupRoot_pow_eq ℓ F S₁ h₁ℓ n h_a).choose
  have hα₁ := (exists_sSupRoot_pow_eq ℓ F S₁ h₁ℓ n h_a).choose_spec
  let β₁ := (exists_sSupRoot_pow_eq ℓ F S₁ h₁ℓ n h_b).choose
  have hβ₁ := (exists_sSupRoot_pow_eq ℓ F S₁ h₁ℓ n h_b).choose_spec
  have hα₂ := sSupMonoUnit_pow_eq ℓ F hS n a α₁ hα₁
  have hβ₂ := sSupMonoUnit_pow_eq ℓ F hS n b β₁ hβ₁
  let ex := exists_rep_sSupEnlargeModPowH2_mk ℓ F h₁ℓ hS 2 n
    (sSupRootCupCocycle ℓ F S₁ h₁ℓ n a b hα₁ hβ₁)
  have hcoc : ex.choose = sSupRootCupCocycle ℓ F S₂ (h₁ℓ.trans hS) n a b hα₂ hβ₂ :=
    Subtype.ext <| funext fun ⟨g₁, g₂⟩ ↦ ModPowTateTwist.ext <| by
      have hchar : (((charPow (sSupCyclotomicChar ℓ F S₁ h₁ℓ) 1 (sSupPlaceMonoHom hS g₁) :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) =
        (((charPow (sSupCyclotomicChar ℓ F S₂ (h₁ℓ.trans hS)) 1 g₁ : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]).toZModPow n) :=
        congrArg (fun u : ℤ_[ℓ]ˣ ↦ (u : ℤ_[ℓ]).toZModPow n)
          ((charPow_apply (sSupCyclotomicChar ℓ F S₁ h₁ℓ) 1 (sSupPlaceMonoHom hS g₁)).trans
            ((congrArg (· ^ (1 : ℤ)) (sSupCyclotomicChar_placeMonoHom h₁ℓ hS g₁)).trans
              (charPow_apply (sSupCyclotomicChar ℓ F S₂ (h₁ℓ.trans hS)) 1 g₁).symm))
      exact (ex.choose_spec.2 g₁ g₂).trans (congrArg₂ (· * ·)
        (sSupRootCocycle_placeMonoHom ℓ F h₁ℓ hS n a α₁ hα₁ hα₂ g₁)
        (congrArg₂ (· * ·) hchar (sSupRootCocycle_placeMonoHom ℓ F h₁ℓ hS n b β₁ hβ₁ hβ₂ g₂)))
  let mkH2 : Z2 Gal(↥(sSup (unramifiedGenSet F S₂))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F S₂ (h₁ℓ.trans hS)) 2 n) →
    H2 Gal(↥(sSup (unramifiedGenSet F S₂))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F S₂ (h₁ℓ.trans hS)) 2 n) := QuotientAddGroup.mk
  exact (padicLineH2LevelProj_sSupEnlarge ℓ F h₁ℓ hS 2 n
    (sSupTUnitPadicCup ℓ F S₁ h₁ℓ h₁fin h_a h_b)).trans
    ((congrArg (sSupEnlargeModPowH2 ℓ F h₁ℓ hS 2 n)
      ((padicLineH2LevelProj_sSupTUnitPadicCup ℓ F S₁ h₁ℓ h₁fin n h_a h_b).trans
        (sSupTUnitCup_eq_mk ℓ F S₁ h₁ℓ n h_a h_b hα₁ hβ₁))).trans
      (ex.choose_spec.1.trans ((congrArg mkH2 hcoc).trans
        ((padicLineH2LevelProj_sSupTUnitPadicCup ℓ F S₂ (h₁ℓ.trans hS) h₂fin n
          (h_a.trans hS) (h_b.trans hS)).trans
          (sSupTUnitCup_eq_mk ℓ F S₂ (h₁ℓ.trans hS) n
            (h_a.trans hS) (h_b.trans hS) hα₂ hβ₂)).symm)))

private lemma sSupToAbs_sSupTUnitPadicCup_congr
    {T₁ T₂ : Set (HeightOneSpectrum (𝓞 F))} (hT₁fin : T₁.Finite) (hT₂fin : T₂.Finite)
    (hT₁ℓ : primeDivisorsSet F ℓ ⊆ T₁) (hT₂ℓ : primeDivisorsSet F ℓ ⊆ T₂)
    {a b : Fˣ} (ha₁ : valSupportSet F a ⊆ T₁) (hb₁ : valSupportSet F b ⊆ T₁)
    (ha₂ : valSupportSet F a ⊆ T₂) (hb₂ : valSupportSet F b ⊆ T₂) :
    sSupToAbsPadicLineH2 ℓ hT₁ℓ 2 (sSupTUnitPadicCup ℓ F T₁ hT₁ℓ hT₁fin ha₁ hb₁) =
      sSupToAbsPadicLineH2 ℓ hT₂ℓ 2 (sSupTUnitPadicCup ℓ F T₂ hT₂ℓ hT₂fin ha₂ hb₂) := by
  have he₁ := DFunLike.congr_fun
    (sSupToAbsPadicLineH2_comp_enlarge ℓ (S₂ := T₁ ∪ T₂) hT₁ℓ Set.subset_union_left 2)
    (sSupTUnitPadicCup ℓ F T₁ hT₁ℓ hT₁fin ha₁ hb₁)
  have he₂ := DFunLike.congr_fun
    (sSupToAbsPadicLineH2_comp_enlarge ℓ (S₂ := T₁ ∪ T₂) hT₂ℓ Set.subset_union_right 2)
    (sSupTUnitPadicCup ℓ F T₂ hT₂ℓ hT₂fin ha₂ hb₂)
  exact he₁.symm.trans ((congrArg (sSupToAbsPadicLineH2 ℓ (hT₁ℓ.trans Set.subset_union_left) 2)
    ((sSupEnlarge_sSupTUnitPadicCup ℓ F hT₁fin (hT₁fin.union hT₂fin) hT₁ℓ
      Set.subset_union_left ha₁ hb₁).trans
      (sSupEnlarge_sSupTUnitPadicCup ℓ F hT₂fin (hT₁fin.union hT₂fin) hT₂ℓ
        Set.subset_union_right ha₂ hb₂).symm)).trans he₂)

private def pairPlaceSet (a b : Fˣ) : Set (HeightOneSpectrum (𝓞 F)) :=
  primeDivisorsSet F ℓ ∪ valSupportSet F a ∪ valSupportSet F b

private lemma finite_pairPlaceSet (a b : Fˣ) : (pairPlaceSet ℓ F a b).Finite :=
  (((nonempty_and_finite_primeDivisorsSet F ℓ).2).union (finite_valSupportSet F a)).union
    (finite_valSupportSet F b)

private def triplePlaceSet (u₁ u₂ u₃ : Fˣ) : Set (HeightOneSpectrum (𝓞 F)) :=
  primeDivisorsSet F ℓ ∪ valSupportSet F u₁ ∪ valSupportSet F u₂ ∪ valSupportSet F u₃

private lemma finite_triplePlaceSet (u₁ u₂ u₃ : Fˣ) : (triplePlaceSet ℓ F u₁ u₂ u₃).Finite :=
  ((((nonempty_and_finite_primeDivisorsSet F ℓ).2).union (finite_valSupportSet F u₁)).union
    (finite_valSupportSet F u₂)).union (finite_valSupportSet F u₃)

/-- Global `ℤ_ℓ`-adic Kummer cup pairing `Fˣ → Fˣ → H2 G_F (PadicTateLine χ_F 2)`. -/
def kummerPadicCup (a b : Fˣ) :
    H2 (Field.absoluteGaloisGroup F)
      (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2) :=
  sSupToAbsPadicLineH2 ℓ (Set.subset_union_left.trans Set.subset_union_left) 2
    (sSupTUnitPadicCup ℓ F (pairPlaceSet ℓ F a b)
      (Set.subset_union_left.trans Set.subset_union_left) (finite_pairPlaceSet ℓ F a b)
      (Set.subset_union_right.trans Set.subset_union_left) Set.subset_union_right)

/-- Independence of `T`: for any finite `T ⊇ primeDivisorsSet F ℓ` supporting `a` and `b`,
`kummerPadicCup ℓ F a b` equals the inflation of `sSupTUnitPadicCup ℓ F T hTℓ hTfin ha hb`. -/
theorem kummerPadicCup_eq_sSupToAbs {T : Set (HeightOneSpectrum (𝓞 F))}
    (hTfin : T.Finite) (hTℓ : primeDivisorsSet F ℓ ⊆ T) {a b : Fˣ}
    (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T) :
    kummerPadicCup ℓ F a b =
      sSupToAbsPadicLineH2 ℓ hTℓ 2 (sSupTUnitPadicCup ℓ F T hTℓ hTfin ha hb) := by
  exact sSupToAbs_sSupTUnitPadicCup_congr ℓ F _ hTfin _ hTℓ _ _ ha hb

private lemma kummerPadicCup_add_of_sSupCup {T : Set (HeightOneSpectrum (𝓞 F))}
    (hTfin : T.Finite) (hTℓ : primeDivisorsSet F ℓ ⊆ T) {a b a₁ b₁ a₂ b₂ : Fˣ}
    (ha : valSupportSet F a ⊆ T) (hb : valSupportSet F b ⊆ T)
    (ha₁ : valSupportSet F a₁ ⊆ T) (hb₁ : valSupportSet F b₁ ⊆ T)
    (ha₂ : valSupportSet F a₂ ⊆ T) (hb₂ : valSupportSet F b₂ ⊆ T)
    (h : ∀ n, sSupTUnitCup ℓ F T hTℓ n ha hb =
      sSupTUnitCup ℓ F T hTℓ n ha₁ hb₁ + sSupTUnitCup ℓ F T hTℓ n ha₂ hb₂) :
    kummerPadicCup ℓ F a b = kummerPadicCup ℓ F a₁ b₁ + kummerPadicCup ℓ F a₂ b₂ := by
  refine (kummerPadicCup_eq_sSupToAbs ℓ F hTfin hTℓ ha hb).trans
    (((congrArg (sSupToAbsPadicLineH2 ℓ hTℓ 2)
      (eq_of_padicLineH2LevelProj_eq ℓ F T hTℓ hTfin fun n ↦ ?_)).trans
      ((sSupToAbsPadicLineH2 ℓ hTℓ 2).map_add _ _)).trans
      (congrArg₂ (· + ·) (kummerPadicCup_eq_sSupToAbs ℓ F hTfin hTℓ ha₁ hb₁).symm
        (kummerPadicCup_eq_sSupToAbs ℓ F hTfin hTℓ ha₂ hb₂).symm))
  exact (padicLineH2LevelProj_sSupTUnitPadicCup ℓ F T hTℓ hTfin n ha hb).trans
    ((h n).trans ((congrArg₂ (· + ·)
      (padicLineH2LevelProj_sSupTUnitPadicCup ℓ F T hTℓ hTfin n ha₁ hb₁).symm
      (padicLineH2LevelProj_sSupTUnitPadicCup ℓ F T hTℓ hTfin n ha₂ hb₂).symm).trans
      ((padicLineH2LevelProj (sSupCyclotomicChar ℓ F T hTℓ) 2 n).map_add _ _).symm))

private lemma kummerPadicCup_mul_left (a₁ a₂ b : Fˣ) :
    kummerPadicCup ℓ F (a₁ * a₂) b = kummerPadicCup ℓ F a₁ b + kummerPadicCup ℓ F a₂ b := by
  have ha₁ : valSupportSet F a₁ ⊆ triplePlaceSet ℓ F a₁ a₂ b :=
    (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left
  have ha₂ : valSupportSet F a₂ ⊆ triplePlaceSet ℓ F a₁ a₂ b :=
    Set.subset_union_right.trans Set.subset_union_left
  have ha₁₂ := valSupportSet_mul_subset F (triplePlaceSet ℓ F a₁ a₂ b) ha₁ ha₂
  exact kummerPadicCup_add_of_sSupCup ℓ F (finite_triplePlaceSet ℓ F a₁ a₂ b)
    ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)
    ha₁₂ Set.subset_union_right ha₁ Set.subset_union_right ha₂ Set.subset_union_right
    fun n ↦ sSupTUnitCup_mul_left ℓ F _ _ n ha₁ ha₂ ha₁₂ Set.subset_union_right

private lemma kummerPadicCup_mul_right (a b₁ b₂ : Fˣ) :
    kummerPadicCup ℓ F a (b₁ * b₂) = kummerPadicCup ℓ F a b₁ + kummerPadicCup ℓ F a b₂ := by
  have ha : valSupportSet F a ⊆ triplePlaceSet ℓ F a b₁ b₂ :=
    (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left
  have hb₁ : valSupportSet F b₁ ⊆ triplePlaceSet ℓ F a b₁ b₂ :=
    Set.subset_union_right.trans Set.subset_union_left
  have hb₁₂ := valSupportSet_mul_subset F (triplePlaceSet ℓ F a b₁ b₂) hb₁ Set.subset_union_right
  exact kummerPadicCup_add_of_sSupCup ℓ F (finite_triplePlaceSet ℓ F a b₁ b₂)
    ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)
    ha hb₁₂ ha hb₁ ha Set.subset_union_right
    fun n ↦ sSupTUnitCup_mul_right ℓ F _ _ n ha hb₁ Set.subset_union_right hb₁₂

private lemma kummerPadicCup_eq_zero_of_add_eq_one {a b : Fˣ} (hab : (a : F) + (b : F) = 1) :
    kummerPadicCup ℓ F a b = 0 := by
  let T := pairPlaceSet ℓ F a b
  have hTℓ : primeDivisorsSet F ℓ ⊆ T := Set.subset_union_left.trans Set.subset_union_left
  have ha : valSupportSet F a ⊆ T := Set.subset_union_right.trans Set.subset_union_left
  have hb : valSupportSet F b ⊆ T := Set.subset_union_right
  have h0 : sSupTUnitPadicCup ℓ F T hTℓ (finite_pairPlaceSet ℓ F a b) ha hb = 0 :=
    eq_of_padicLineH2LevelProj_eq ℓ F T hTℓ (finite_pairPlaceSet ℓ F a b) fun n ↦
      (padicLineH2LevelProj_sSupTUnitPadicCup ℓ F T hTℓ (finite_pairPlaceSet ℓ F a b) n ha hb).trans
        ((sSupTUnitCup_eq_zero_of_add_eq_one ℓ F T hTℓ n ha hb hab).trans
          (padicLineH2LevelProj (sSupCyclotomicChar ℓ F T hTℓ) 2 n).map_zero.symm)
  exact (kummerPadicCup_eq_sSupToAbs ℓ F (finite_pairPlaceSet ℓ F a b) hTℓ ha hb).trans
    ((congrArg (sSupToAbsPadicLineH2 ℓ hTℓ 2) h0).trans (sSupToAbsPadicLineH2 ℓ hTℓ 2).map_zero)

private lemma isSteinbergSymbol_ofAdd_kummerPadicCup :
    IsSteinbergSymbol (fun a b : Fˣ ↦ Multiplicative.ofAdd (kummerPadicCup ℓ F a b)) := by
  rw [isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ by rw [kummerPadicCup_mul_left, ofAdd_add],
    fun a b₁ b₂ ↦ by rw [kummerPadicCup_mul_right, ofAdd_add], fun a h ↦ ?_⟩
  have hab : (a : F) + (Units.mk0 (1 - (a : F)) h : F) = 1 := by
    rw [Units.val_mk0, add_sub_cancel]
  rw [kummerPadicCup_eq_zero_of_add_eq_one ℓ F hab, ofAdd_zero]

/-- **Tate's Unconditional `ℤ_ℓ`-Adic Galois Symbol** on `MilnorKGroup F 2` over any number field
`F : Type u`, taking values directly in `H2 G_F (PadicTateLine χ_F 2)`. -/
def tatePadicGaloisSymbol :
    MilnorKGroup F 2 →+
      H2 (Field.absoluteGaloisGroup F)
        (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2) :=
  (steinbergSymbolAddEquiv F
    (H2 (Field.absoluteGaloisGroup F)
      (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2))).symm
    ⟨fun a b ↦ Multiplicative.ofAdd (kummerPadicCup ℓ F a b),
      isSteinbergSymbol_ofAdd_kummerPadicCup ℓ F⟩

/-- Evaluation of `tatePadicGaloisSymbol ℓ F` on a pure Milnor symbol `symbol₂ a b`. -/
@[scoped simp]
theorem tatePadicGaloisSymbol_symbol₂ (a b : Fˣ) :
    tatePadicGaloisSymbol ℓ F (symbol₂ a b) = kummerPadicCup ℓ F a b := by
  dsimp only [tatePadicGaloisSymbol]
  rw [steinbergSymbolAddEquiv_symm_apply_symbol₂, toAdd_ofAdd]

/-- **Compatibility of `tatePadicGaloisSymbol` with `pAdicTateSymbol` in `CohomInverseLimit F ℓ`**:
projecting `tatePadicGaloisSymbol ℓ F z` via `absPadicLineH2ToCohomLim ℓ F` recovers
`pAdicTateSymbol F ℓ _ z` for every `z ∈ MilnorKGroup F 2`. -/
theorem absPadicLineH2ToCohomLim_tatePadicGaloisSymbol (z : MilnorKGroup F 2) :
    absPadicLineH2ToCohomLim ℓ F (tatePadicGaloisSymbol ℓ F z) =
      pAdicTateSymbol F ℓ (IsUnit.mk0 (ℓ : F) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) z := by
  let hℓF : IsUnit (ℓ : F) := IsUnit.mk0 (ℓ : F) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  refine DFunLike.congr_fun (f := (absPadicLineH2ToCohomLim ℓ F).toAddMonoidHom.comp
    (tatePadicGaloisSymbol ℓ F)) (hom_ext_symbol₂ fun a b ↦ cohomInverseLimit_ext F fun n ↦ ?_) z
  change cohomInverseLimitProj F ℓ n (absPadicLineH2ToCohomLim ℓ F
      (tatePadicGaloisSymbol ℓ F (symbol₂ a b))) = _
  rw [tatePadicGaloisSymbol_symbol₂, cohomInverseLimitProj_pAdicTateSymbol,
    galoisSymbolUnmod_symbol₂]
  unfold kummerPadicCup
  exact (sSupH2ToKummerLevel_levelProj ℓ F (pairPlaceSet ℓ F a b) _ n _).symm.trans
    ((congrArg (sSupH2ToKummerLevel ℓ F (pairPlaceSet ℓ F a b) _ n)
      (padicLineH2LevelProj_sSupTUnitPadicCup ℓ F (pairPlaceSet ℓ F a b) _
        (finite_pairPlaceSet ℓ F a b) n _ _)).trans
      (sSupH2ToKummerLevel_sSupTUnitCup ℓ F (pairPlaceSet ℓ F a b) _ n _ _))

end GlobalPadicSymbol

end PaperLib.NumberTheory.Iwasawa.MilnorTateSymbol
