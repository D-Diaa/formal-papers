module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.MilnorTateSymbol
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.PrimePowerSymbol
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwistDescent
public import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.MinkowskiReduction

import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Global $\mathbb{Z}_\ell$-Adic Chern Character, Nakayama Descent, and Residue-Unit Vanishing

Synthesizing `MilnorTateSymbol`, `PrimePowerSymbol`, `ProjectiveLimitComparison`,
`DedekindTameFiniteness`, and `CyclotomicTwistDescent`, this module establishes unconditionally
under standard Lean axioms alone (`propext`, `Classical.choice`, `Quot.sound`) without importing
`SouleEtaleChern`:

1. **Global $\mathbb{Z}_\ell$-adic Chern character on $K_2(F)$ and $K_2(\mathcal{O}_F)$ with
   all-level odd-prime surjectivity (`Type u`)**: `algebraicK2PadicSymbol ℓ F` and
   `integralAlgebraicK2PadicChern ℓ F` into $H^2(G_F, \mathbb{Z}_\ell(2))$, compatibility with
   `CohomInverseLimit F ℓ` and `galoisSymbolUnmod`, unconditional surjectivity of every finite-level
   projection `(padicLineH2LevelProj _ 2 n).comp (algebraicK2PadicSymbol ℓ F)` for $\ell \ne 2$, and
   unconditional $G_{F, S_\ell}$-unramifiedness on global unit Steinberg symbols.
2. **Unconditional $\ell$-adic inflation pullback, finite $\mathbb{Z}_\ell$-module Nakayama
   surjectivity, & unified étale cohomology synthesis**: unique pullback `sSupPadicChernPullback`
   across injective $\ell$-adic inflation $H^2(G_{F, S}, \mathbb{Z}_\ell(2)) \hookrightarrow
   H^2(G_F, \mathbb{Z}_\ell(2))$, automatic $\ell^a$-torsion and mod-$\ell$ Nakayama surjectivity
   into finite $\mathbb{Z}_\ell$-modules, and the joint unconditional cohomological package
   `unconditional_sSup_etale_tate_cohomology_package`.
3. **Prime-to-$\ell$ residue-unit vanishing at $v \mid \ell$, finite-group untensored
   $\mathbb{Z}_\ell$ surjectivity, & concrete cubic/dyadic witnesses**: coprimality of
   $\#(\mathcal{O}_F / \mathfrak{p}_v)^\times$ to $\ell$ and vanishing of
   $(\mathcal{O}_F / \mathfrak{p}_v)^\times \otimes_{\mathbb{Z}} \mathbb{Z}_\ell$ for $v \in
   S_\ell$, surjectivity of $A \to A \otimes_{\mathbb{Z}} \mathbb{Z}_\ell$ for finite $A$, explicit
   non-vanishing of `tatePadicGaloisSymbol 3 (CyclotomicField 3 ℚ)` and `algebraicK2PadicSymbol 3
   (CyclotomicField 3 ℚ)` on a cubic unit pair, and dyadic $\ell = 2$ archimedean Brauer sharpness
   over $\mathbb{Q}$.

## Main declarations

* `ringOfIntegersToFieldK2Hom`, `algebraicK2PadicSymbol`, `algebraicK2PadicSymbol_milnorSym`,
  `absPadicLineH2ToCohomLim_algebraicK2PadicSymbol`,
  `galoisModPowTwoH2EquivKummer_levelProj_algebraicK2PadicSymbol`,
  `surjective_levelProj_tatePadicGaloisSymbol_of_oddPrime`,
  `surjective_levelProj_algebraicK2PadicSymbol_of_oddPrime`,
  `integralAlgebraicK2PadicChern`, `integralAlgebraicK2PadicChern_factors_through_sSup_on_units`.
* `injectiveInflationPullbackHom`, `inf_injectiveInflationPullbackHom`,
  `injectiveInflationPullbackHom_unique`, `sSupPadicChernPullback`,
  `sSupToAbsPadicLineH2_sSupPadicChernPullback`,
  `exists_pow_nsmul_eq_zero_of_finite_padicModule`,
  `surjective_of_finite_padicModule_of_mod_prime`,
  `surjective_padicLineH2_of_finite_of_mod_prime`,
  `surjective_injectiveInflationPullbackHom_of_finite_of_mod_prime`,
  `surjective_sSupPadicChernPullback_of_finite_of_mod_prime`,
  `unconditional_sSup_etale_tate_cohomology_package`.
* `coprime_card_residueUnits_of_mem_primeDivisorsSet`,
  `subsingleton_tensor_padicInt_of_coprime_card`,
  `subsingleton_residueUnits_tensor_padicInt_of_mem_primeDivisorsSet`,
  `padicIntTensorIncl`, `surjective_padicIntTensorIncl_of_finite`,
  `surjective_untensored_of_surjective_padicInt_linear_of_finite`,
  `exists_nontrivial_cubic_padicSymbol_pair`,
  `exists_rat_two_torsion_infiniteInvAt_ne_zero`.

-/

public section

open PaperLib.Algebra.KTheory

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open MilnorKTheory TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.ChernTwistDescent PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwistDescent
open PaperLib.NumberTheory.Iwasawa.DedekindTameFiniteness
open PaperLib.NumberTheory.Iwasawa.InverseLimitSymbol PaperLib.NumberTheory.Iwasawa.MilnorTateSymbol
  PaperLib.NumberTheory.Iwasawa.PrimePowerSymbol
open PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol
  PaperLib.NumberTheory.Iwasawa.ProjectiveLimitComparison
open PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization PaperLib.Iwasawa.TateTwistTower
open PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerSandwich
  PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
open PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol hiding
  MilnorK2 MilnorK2Mod MuTensorTwo KummerTensorSquare instAddCommGroupKummerTensorSquare
open scoped PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol
  PaperLib.NumberTheory.Iwasawa.ProjectiveLimitComparison
  PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport NumberField TensorProduct

open PaperLib PaperLib.TateGaloisSymbol PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.MatsumotoSteinberg
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite

namespace PaperLib.NumberTheory.Iwasawa.NumberFieldChern

attribute [local instance]
  PadicTateLine.instAddCommGroup
  PadicTateLine.instSMulPadicInt
  PadicTateLine.instModulePadicInt
  PadicTateLine.instTopologicalSpace
  PadicTateLine.instT2Space
  PadicTateLine.instCompactSpace
  PadicTateLine.instIsTopologicalAddGroup
  PadicTateLine.instContinuousSMulPadicInt
  PadicTateLine.instSMulG
  PadicTateLine.instDistribMulActionG
  PadicTateLine.instSMulCommClassGPadicInt
  PadicTateLine.instContinuousSMulG
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instContinuousSMulG
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.locallyCompactSpace_absoluteGaloisGroup
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instModuleZModKummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.smulCommClass_zmod_galois_kummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.instModuleZModCohomKummerTensorSquare
  instModulePadicIntCohomInverseLimit
  projLimPadicSMul
  projLimPadicModule
  isDVRValSubring

universe u


/-! ### 1. Global $\mathbb{Z}_\ell$-Adic Chern Character and All-Level Odd-Prime Surjectivity -/

section GlobalPadicChern

/-- Additive homomorphism `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) →+ Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)`
induced by the canonical inclusion `algebraMap (𝓞 F) F`. -/
@[expose]
def ringOfIntegersToFieldK2Hom (F : Type u) [Field F] :
    Additive (AlgebraicK2 (𝓞 F)) →+ Additive (AlgebraicK2 F) where
  toFun z := Additive.ofMul (AlgebraicK2.map (algebraMap (𝓞 F) F) (Additive.toMul z))
  map_zero' := by rw [toMul_zero, map_one, ofMul_one]
  map_add' x y := by rw [toMul_add, map_mul, ofMul_mul]

/-- Evaluation of `ringOfIntegersToFieldK2Hom F` on integral Steinberg symbols `milnorSym u w`. -/
@[scoped simp]
theorem ringOfIntegersToFieldK2Hom_milnorSym (F : Type u) [Field F] (u w : (𝓞 F)ˣ) :
    ringOfIntegersToFieldK2Hom F (Additive.ofMul (Algebra.KTheory.milnorSym u w)) =
      Additive.ofMul (Algebra.KTheory.milnorSym
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom w)) := by
  dsimp only [ringOfIntegersToFieldK2Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [toMul_ofMul, Algebra.KTheory.milnorSym_map]

/-- **Unconditional Global $\mathbb{Z}_\ell$-Adic Galois–Chern Homomorphism on $K_2(F)$**:
transports `tatePadicGaloisSymbol ℓ F` across Matsumoto's
isomorphism `milnorKGroupTwoAddEquivAlgebraicK2 F`. -/
@[expose]
def algebraicK2PadicSymbol (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+
      H2 (Field.absoluteGaloisGroup F)
        (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2) :=
  (tatePadicGaloisSymbol ℓ F).comp (milnorKGroupTwoAddEquivAlgebraicK2 F).symm.toAddMonoidHom

/-- Evaluation of `algebraicK2PadicSymbol ℓ F` on `Additive.ofMul (milnorSym a b)`. -/
@[scoped simp]
theorem algebraicK2PadicSymbol_milnorSym (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F]
    [NumberField F] (a b : Fˣ) :
    algebraicK2PadicSymbol ℓ F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      kummerPadicCup ℓ F a b := by
  dsimp only [algebraicK2PadicSymbol, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [milnorKGroupTwoAddEquivAlgebraicK2_symm_milnorSym, tatePadicGaloisSymbol_symbol₂]

/-- Compatibility of `algebraicK2PadicSymbol ℓ F` with `pAdicTateSymbol` inside
`CohomInverseLimit F ℓ`. -/
theorem absPadicLineH2ToCohomLim_algebraicK2PadicSymbol (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    absPadicLineH2ToCohomLim ℓ F (algebraicK2PadicSymbol ℓ F z) =
      pAdicTateSymbol F ℓ (IsUnit.mk0 (ℓ : F) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero))
        ((milnorKGroupTwoAddEquivAlgebraicK2 F).symm z) :=
  absPadicLineH2ToCohomLim_tatePadicGaloisSymbol ℓ F
    ((milnorKGroupTwoAddEquivAlgebraicK2 F).symm z)

/-- Level-`n` projection of `algebraicK2PadicSymbol ℓ F` recovers `galoisSymbolUnmod F (ℓ ^ n)`
across `galoisModPowTwoH2EquivKummer`. -/
theorem galoisModPowTwoH2EquivKummer_levelProj_algebraicK2PadicSymbol (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (n : ℕ) (z : Additive (AlgebraicK2 F)) :
    galoisModPowTwoH2EquivKummer ℓ F n
        (padicLineH2LevelProj (continuousLocalCyclotomicCharacter ℓ F) 2 n
          (algebraicK2PadicSymbol ℓ F z)) =
      galoisSymbolUnmod F (ℓ ^ n)
        (by
          rw [Nat.cast_pow]
          exact (IsUnit.mk0 (ℓ : F) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)).pow n)
        ((milnorKGroupTwoAddEquivAlgebraicK2 F).symm z) := by
  have hlim := congrArg (cohomInverseLimitProj F ℓ n)
    (absPadicLineH2ToCohomLim_algebraicK2PadicSymbol ℓ F z)
  exact (cohomInverseLimitProj_absPadicLineH2ToCohomLim ℓ F n
      (algebraicK2PadicSymbol ℓ F z)).symm.trans
    (hlim.trans (cohomInverseLimitProj_pAdicTateSymbol F ℓ
      (IsUnit.mk0 (ℓ : F) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) n
      ((milnorKGroupTwoAddEquivAlgebraicK2 F).symm z)))

/-- **Unconditional All-Level Projection Surjectivity of `tatePadicGaloisSymbol`**:
for every number field `F : Type u`, odd prime
`ℓ ≠ 2`, and level `n : ℕ`, the level-`n` projection of `tatePadicGaloisSymbol ℓ F` onto
`H2 G_F (ModPowTateTwist χ_F 2 n)` is surjective. -/
theorem surjective_levelProj_tatePadicGaloisSymbol_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ) :
    Surjective ((padicLineH2LevelProj (continuousLocalCyclotomicCharacter ℓ F) 2 n).comp
      (tatePadicGaloisSymbol ℓ F)) := fun y ↦ by
  have hm : IsUnit ((ℓ ^ n : ℕ) : F) := by
    rw [Nat.cast_pow]
    exact (IsUnit.mk0 (ℓ : F) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)).pow n
  obtain ⟨w, hw⟩ := surjective_galoisSymbolUnmod_prime_pow F hℓ2 n hm
    (galoisModPowTwoH2EquivKummer ℓ F n y)
  refine ⟨w, (galoisModPowTwoH2EquivKummer ℓ F n).injective ?_⟩
  have hlim := congrArg (cohomInverseLimitProj F ℓ n)
    (absPadicLineH2ToCohomLim_tatePadicGaloisSymbol ℓ F w)
  have hproj : galoisModPowTwoH2EquivKummer ℓ F n
      (padicLineH2LevelProj (continuousLocalCyclotomicCharacter ℓ F) 2 n
        (tatePadicGaloisSymbol ℓ F w)) =
      galoisSymbolUnmod F (ℓ ^ n) hm w :=
    (cohomInverseLimitProj_absPadicLineH2ToCohomLim ℓ F n
        (tatePadicGaloisSymbol ℓ F w)).symm.trans
      (hlim.trans (cohomInverseLimitProj_pAdicTateSymbol F ℓ
        (IsUnit.mk0 (ℓ : F) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) n w))
  exact hproj.trans hw

/-- **Unconditional All-Level Projection Surjectivity of `algebraicK2PadicSymbol`**:
for every number field `F : Type u`, odd prime
`ℓ ≠ 2`, and level `n : ℕ`, `(padicLineH2LevelProj _ 2 n).comp (algebraicK2PadicSymbol ℓ F)` is
surjective. -/
theorem surjective_levelProj_algebraicK2PadicSymbol_of_oddPrime
    (F : Type u) [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ) :
    Surjective ((padicLineH2LevelProj (continuousLocalCyclotomicCharacter ℓ F) 2 n).comp
      (algebraicK2PadicSymbol ℓ F)) := fun y ↦ by
  obtain ⟨w, hw⟩ := surjective_levelProj_tatePadicGaloisSymbol_of_oddPrime F hℓ2 n y
  refine ⟨milnorKGroupTwoAddEquivAlgebraicK2 F w, ?_⟩
  dsimp only [AddMonoidHom.comp_apply, algebraicK2PadicSymbol, AddEquiv.coe_toAddMonoidHom]
  rw [AddEquiv.symm_apply_apply]
  exact hw

/-- **Integral Global $\mathbb{Z}_\ell$-Adic Chern Homomorphism on $K_2(\mathcal{O}_F)$**:
precomposes `algebraicK2PadicSymbol ℓ F` with
`ringOfIntegersToFieldK2Hom F`. -/
@[expose]
def integralAlgebraicK2PadicChern (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) →+
      H2 (Field.absoluteGaloisGroup F)
        (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2) :=
  (algebraicK2PadicSymbol ℓ F).comp (ringOfIntegersToFieldK2Hom F)

private lemma valSupportSet_unitsMap_ringOfIntegers_eq_empty {F : Type u} [Field F]
    [NumberField F] (u : (𝓞 F)ˣ) :
    valSupportSet F (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) = ∅ := by
  ext v
  rw [mem_valSupportSet_iff, Set.mem_empty_iff_false, iff_false, not_not]
  let uF := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  have hle1 : v.valuation F (uF : F) ≤ 1 := by
    change v.valuation F (algebraMap (𝓞 F) F (u : 𝓞 F)) ≤ 1
    rw [v.valuation_of_algebraMap]
    exact v.intValuation_le_one (u : 𝓞 F)
  have hle2 : v.valuation F ((uF⁻¹ : Fˣ) : F) ≤ 1 := by
    change v.valuation F (algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) ≤ 1
    rw [v.valuation_of_algebraMap]
    exact v.intValuation_le_one ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
  have hmul : v.valuation F (uF : F) * v.valuation F ((uF⁻¹ : Fˣ) : F) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine le_antisymm hle1 ?_
  by_contra hlt
  have hlt1 : v.valuation F (uF : F) < 1 := lt_of_le_of_ne hle1 (not_le.mp hlt).ne
  have hmul_lt : v.valuation F (uF : F) * v.valuation F ((uF⁻¹ : Fˣ) : F) < 1 * 1 :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt1 hle2 zero_le zero_lt_one
  rw [hmul, mul_one] at hmul_lt
  exact lt_irrefl _ hmul_lt

/-- **Unconditional $S_\ell$-Unramifiedness on Global Unit Steinberg Symbols**: for any global units
$u, w \in \mathcal{O}_F^\times$, `integralAlgebraicK2PadicChern ℓ F` maps
$\{u, w\} \in K_2(\mathcal{O}_F)$ into the image of `sSupToAbsPadicLineH2` over
$S_\ell = \mathrm{primeDivisorsSet}(F, \ell)$. -/
theorem integralAlgebraicK2PadicChern_factors_through_sSup_on_units
    (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F] (u w : (𝓞 F)ˣ) :
    ∃ y : H2 Gal(↥(sSup (unramifiedGenSet F (primeDivisorsSet F ℓ)))/F)
        (PadicTateLine (sSupCyclotomicChar ℓ F (primeDivisorsSet F ℓ) Set.Subset.rfl) 2),
      sSupToAbsPadicLineH2 ℓ (Set.Subset.refl (primeDivisorsSet F ℓ)) 2 y =
        integralAlgebraicK2PadicChern ℓ F
          (Additive.ofMul (Algebra.KTheory.milnorSym u w)) := by
  let uF := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  let wF := Units.map (algebraMap (𝓞 F) F).toMonoidHom w
  have hmap_sym : AlgebraicK2.map (algebraMap (𝓞 F) F) (Algebra.KTheory.milnorSym u w) =
      Algebra.KTheory.milnorSym uF wF :=
    Algebra.KTheory.milnorSym_map (algebraMap (𝓞 F) F) u w
  have heval : integralAlgebraicK2PadicChern ℓ F
      (Additive.ofMul (Algebra.KTheory.milnorSym u w)) = kummerPadicCup ℓ F uF wF := by
    dsimp only [integralAlgebraicK2PadicChern, ringOfIntegersToFieldK2Hom, AddMonoidHom.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [toMul_ofMul, hmap_sym, algebraicK2PadicSymbol_milnorSym]
  have hSfin : (primeDivisorsSet F ℓ).Finite :=
    (nonempty_and_finite_primeDivisorsSet F ℓ).2
  have hu_supp : valSupportSet F uF ⊆ primeDivisorsSet F ℓ := by
    rw [valSupportSet_unitsMap_ringOfIntegers_eq_empty]
    exact Set.empty_subset _
  have hw_supp : valSupportSet F wF ⊆ primeDivisorsSet F ℓ := by
    rw [valSupportSet_unitsMap_ringOfIntegers_eq_empty]
    exact Set.empty_subset _
  refine ⟨sSupTUnitPadicCup ℓ F (primeDivisorsSet F ℓ) Set.Subset.rfl hSfin hu_supp hw_supp, ?_⟩
  rw [heval, kummerPadicCup_eq_sSupToAbs ℓ F hSfin Set.Subset.rfl hu_supp hw_supp]

end GlobalPadicChern

/-! ### 2. $\ell$-Adic Inflation Pullback, Nakayama Surjectivity, and Étale Cohomology Package -/

section InflationNakayama

/-- Abstract injective-inflation pullback homomorphism. -/
@[expose]
def injectiveInflationPullbackHom {K H_S H : Type*} [AddCommGroup K] [AddCommGroup H_S]
    [AddCommGroup H] (inf : H_S →+ H) (hinf : Injective inf)
    (Φ : K →+ H) (hrange : ∀ x : K, ∃ y : H_S, inf y = Φ x) :
    K →+ H_S where
  toFun x := Classical.choose (hrange x)
  map_zero' := hinf (by
    have h0 := Classical.choose_spec (hrange 0)
    rw [h0, Φ.map_zero, inf.map_zero])
  map_add' x₁ x₂ := hinf (by
    have h12 := Classical.choose_spec (hrange (x₁ + x₂))
    have h1 := Classical.choose_spec (hrange x₁)
    have h2 := Classical.choose_spec (hrange x₂)
    rw [inf.map_add, h12, h1, h2, Φ.map_add])

/-- Defining factorization `inf ∘ injectiveInflationPullbackHom = Φ`. -/
@[scoped simp]
theorem inf_injectiveInflationPullbackHom {K H_S H : Type*} [AddCommGroup K] [AddCommGroup H_S]
    [AddCommGroup H] (inf : H_S →+ H) (hinf : Injective inf)
    (Φ : K →+ H) (hrange : ∀ x : K, ∃ y : H_S, inf y = Φ x) (x : K) :
    inf (injectiveInflationPullbackHom inf hinf Φ hrange x) = Φ x :=
  Classical.choose_spec (hrange x)

/-- Uniqueness of `injectiveInflationPullbackHom`. -/
theorem injectiveInflationPullbackHom_unique {K H_S H : Type*} [AddCommGroup K] [AddCommGroup H_S]
    [AddCommGroup H] (inf : H_S →+ H) (hinf : Injective inf)
    (Φ : K →+ H) (hrange : ∀ x : K, ∃ y : H_S, inf y = Φ x)
    (ψ : K →+ H_S) (hψ : ∀ x : K, inf (ψ x) = Φ x) :
    ψ = injectiveInflationPullbackHom inf hinf Φ hrange :=
  AddMonoidHom.ext fun x ↦
    hinf ((hψ x).trans (inf_injectiveInflationPullbackHom inf hinf Φ hrange x).symm)

/-- **Unconditional $\ell$-Adic Inflation Pullback onto $H^2(G_{F, S}, \mathbb{Z}_\ell(2))$**:
uses unconditional weight-`2` inflation injectivity
`injective_sSupToAbsPadicLineH2_of_ne_one` (`2 ≠ 1`). -/
@[expose]
def sSupPadicChernPullback (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    {K : Type*} [AddCommGroup K]
    (Φ : K →+ H2 (Field.absoluteGaloisGroup F)
      (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2))
    (hrange : ∀ x : K, ∃ y, sSupToAbsPadicLineH2 ℓ hSℓ 2 y = Φ x) :
    K →+ H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F S hSℓ) 2) :=
  injectiveInflationPullbackHom (sSupToAbsPadicLineH2 ℓ hSℓ 2)
    (injective_sSupToAbsPadicLineH2_of_ne_one ℓ hSℓ (by decide : (2 : ℤ) ≠ 1)) Φ hrange

/-- Factorization `sSupToAbsPadicLineH2 ∘ sSupPadicChernPullback = Φ`. -/
@[scoped simp]
theorem sSupToAbsPadicLineH2_sSupPadicChernPullback (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    {K : Type*} [AddCommGroup K]
    (Φ : K →+ H2 (Field.absoluteGaloisGroup F)
      (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2))
    (hrange : ∀ x : K, ∃ y, sSupToAbsPadicLineH2 ℓ hSℓ 2 y = Φ x) (x : K) :
    sSupToAbsPadicLineH2 ℓ hSℓ 2 (sSupPadicChernPullback ℓ hSℓ Φ hrange x) = Φ x :=
  inf_injectiveInflationPullbackHom _ _ Φ hrange x

/-- **Finite $\mathbb{Z}_\ell$-Modules Are Automatically $\ell$-Power Torsion**. -/
theorem exists_pow_nsmul_eq_zero_of_finite_padicModule (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M] [Finite M] :
    ∃ a : ℕ, ∀ m : M, (ℓ ^ a) • m = 0 := by
  let N : ℕ := Nat.card M
  have hN_pos : 0 < N := Nat.card_pos
  let a : ℕ := N.factorization ℓ
  let d : ℕ := N / ℓ ^ a
  have hN_eq : ℓ ^ a * d = N := Nat.ordProj_mul_ordCompl_eq_self N ℓ
  have hd_cop : Nat.Coprime ℓ d := Nat.coprime_ordCompl hℓ.out hN_pos.ne'
  obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_of_coprime hd_cop
  refine ⟨a, fun m ↦ ?_⟩
  let _ : Fintype M := Fintype.ofFinite M
  have hcard_zero : N • m = 0 := by
    rw [show N = Fintype.card M from Nat.card_eq_fintype_card]
    exact card_nsmul_eq_zero
  have hd_zero : (d : ℤ_[ℓ]) • ((ℓ ^ a) • m) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← mul_nsmul, hN_eq]
    exact hcard_zero
  calc
    (ℓ ^ a) • m = ((↑u⁻¹ : ℤ_[ℓ]) * (u : ℤ_[ℓ])) • ((ℓ ^ a) • m) := by
      rw [Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : ℤ_[ℓ]) • ((d : ℤ_[ℓ]) • ((ℓ ^ a) • m)) := by
      rw [mul_smul, hu]
    _ = 0 := by rw [hd_zero, smul_zero]

/-- **Nakayama Surjectivity for Additive Homomorphisms into Finite $\mathbb{Z}_\ell$-Modules**. -/
theorem surjective_of_finite_padicModule_of_mod_prime (ℓ : ℕ) [Fact ℓ.Prime]
    {K M : Type*} [AddCommGroup K] [AddCommGroup M] [Module ℤ_[ℓ] M] [Finite M]
    (f : K →+ M) (hmod : ∀ m : M, ∃ (x : K) (m' : M), m = f x + ℓ • m') :
    Surjective f := by
  obtain ⟨a, ha⟩ := exists_pow_nsmul_eq_zero_of_finite_padicModule ℓ M
  have hpow : ∀ (k : ℕ) (m : M), ∃ (x : K) (m' : M), m = f x + (ℓ ^ k) • m' := by
    intro k
    induction k with
    | zero =>
      intro m
      exact ⟨0, m, by rw [f.map_zero, zero_add, pow_zero, one_nsmul]⟩
    | succ k ih =>
      intro m
      obtain ⟨x₁, m₁, hm₁⟩ := ih m
      obtain ⟨x₂, m₂, hm₂⟩ := hmod m₁
      refine ⟨x₁ + (ℓ ^ k) • x₂, m₂, ?_⟩
      rw [hm₁, hm₂, smul_add, f.map_add, f.map_nsmul, ← mul_nsmul, ← pow_succ', add_assoc]
  intro m
  obtain ⟨x, m', hm⟩ := hpow a m
  refine ⟨x, ?_⟩
  rw [hm, ha m', add_zero]

/-- **Nakayama Surjectivity on Finite $H^2(G, \mathbb{Z}_\ell(\chi^r))$**. -/
theorem surjective_padicLineH2_of_finite_of_mod_prime {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {χ : G →ₜ* ℤ_[ℓ]ˣ} {r : ℤ} [Finite (H2 G (PadicTateLine χ r))]
    {K : Type*} [AddCommGroup K] (f : K →+ H2 G (PadicTateLine χ r))
    (hmod : ∀ y : H2 G (PadicTateLine χ r),
      ∃ (x : K) (y' : H2 G (PadicTateLine χ r)), y = f x + ℓ • y') :
    Surjective f :=
  surjective_of_finite_padicModule_of_mod_prime ℓ f hmod

/-- **Nakayama Descent of Surjectivity Across Any Injective Inflation Homomorphism**. -/
theorem surjective_injectiveInflationPullbackHom_of_finite_of_mod_prime
    (ℓ : ℕ) [Fact ℓ.Prime] {K M_S M : Type*} [AddCommGroup K] [AddCommGroup M_S]
    [Module ℤ_[ℓ] M_S] [Finite M_S] [AddCommGroup M]
    (inf : M_S →+ M) (hinf : Injective inf) (Φ : K →+ M)
    (hrange : ∀ x : K, ∃ y : M_S, inf y = Φ x)
    (hmod : ∀ y : M_S, ∃ (x : K) (y' : M_S), inf y = Φ x + ℓ • inf y') :
    Surjective (injectiveInflationPullbackHom inf hinf Φ hrange) := by
  let ch := injectiveInflationPullbackHom inf hinf Φ hrange
  refine surjective_of_finite_padicModule_of_mod_prime ℓ ch fun y ↦ ?_
  obtain ⟨x, y', hglob⟩ := hmod y
  refine ⟨x, y', hinf ?_⟩
  have hrhs : inf (ch x + ℓ • y') = Φ x + ℓ • inf y' := by
    rw [inf.map_add, inf.map_nsmul]
    exact congrArg (· + ℓ • inf y') (inf_injectiveInflationPullbackHom inf hinf Φ hrange x)
  exact hglob.trans hrhs.symm

/-- **Unconditional Descent of Étale Chern Surjectivity onto $H^2(G_{F, S}, \mathbb{Z}_\ell(2))$**:
when $H^2(G_{F, S}, \mathbb{Z}_\ell(2))$ is finite and
$\Phi : K \to_+ H^2(G_F, \mathbb{Z}_\ell(2))$ lands in the image of `sSupToAbsPadicLineH2` and
spans that image modulo $\ell$, `sSupPadicChernPullback ℓ hSℓ Φ hrange` is surjective. -/
theorem surjective_sSupPadicChernPullback_of_finite_of_mod_prime
    (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    [Finite (H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (PadicTateLine (sSupCyclotomicChar ℓ F S hSℓ) 2))]
    {K : Type*} [AddCommGroup K]
    (Φ : K →+ H2 (Field.absoluteGaloisGroup F)
      (PadicTateLine (continuousLocalCyclotomicCharacter ℓ F) 2))
    (hrange : ∀ x : K, ∃ y, sSupToAbsPadicLineH2 ℓ hSℓ 2 y = Φ x)
    (hmod : ∀ y : H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
        (PadicTateLine (sSupCyclotomicChar ℓ F S hSℓ) 2),
      ∃ (x : K) (y' : _),
        sSupToAbsPadicLineH2 ℓ hSℓ 2 y = Φ x + ℓ • sSupToAbsPadicLineH2 ℓ hSℓ 2 y') :
    Surjective (sSupPadicChernPullback ℓ hSℓ Φ hrange) :=
  surjective_injectiveInflationPullbackHom_of_finite_of_mod_prime ℓ _ _ Φ hrange hmod

/-- **Unified Unconditional Étale Tate-Twist Cohomology & Galois–Chern Summary (`Type u`)**:
over any number field `F : Type u`, prime `ℓ`, and
finite set `S ⊇ primeDivisorsSet F ℓ`:
1. `H¹(G_{F, S}, (ℤ/ℓⁿℤ)(r))` and `H²(G_{F, S}, (ℤ/ℓⁿℤ)(r))` are finite for all `r : ℤ` and `n : ℕ`;
2. `padicLineH2ToProjLim` is bijective (`H²(G_{F, S}, ℤ_ℓ(r)) ≃ lim_n H²(G_{F, S}, (ℤ/ℓⁿℤ)(r))`);
3. `sSupToAbsPadicLineH2` (`H²(G_{F, S}, ℤ_ℓ(r)) → H²(G_F, ℤ_ℓ(r))`) is injective for all `r ≠ 1`;
4. when `ℓ ≠ 2`, `(padicLineH2LevelProj _ 2 n).comp (algebraicK2PadicSymbol ℓ F)` is surjective for
   every `n : ℕ`. -/
theorem finite_and_bijective_sSup_tate_cohomology
    (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primeDivisorsSet F ℓ ⊆ S) :
    (∀ (r : ℤ) (n : ℕ), Finite (H1 Gal(↥(sSup (unramifiedGenSet F S))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) r n)) ∧
      Finite (H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
        (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) r n))) ∧
    (∀ r : ℤ, Bijective (padicLineH2ToProjLim (sSupCyclotomicChar ℓ F S hSℓ) r)) ∧
    (∀ {r : ℤ}, r ≠ 1 → Injective (sSupToAbsPadicLineH2 ℓ hSℓ r)) ∧
    (ℓ ≠ 2 → ∀ n : ℕ,
      Surjective ((padicLineH2LevelProj (continuousLocalCyclotomicCharacter ℓ F) 2 n).comp
        (algebraicK2PadicSymbol ℓ F))) := by
  exact ⟨fun r n ↦ ⟨finite_h1_modPowTateTwist_sSup ℓ hSfin hSℓ r n,
      finite_h2_modPowTateTwist_sSup ℓ hSfin hSℓ r n⟩,
    fun r ↦ bijective_padicLineH2ToProjLim_of_finite_H1 (sSupCyclotomicChar ℓ F S hSℓ) r
      (finite_h1_modPowTateTwist_sSup ℓ hSfin hSℓ r),
    fun hr ↦ injective_sSupToAbsPadicLineH2_of_ne_one ℓ hSℓ hr,
    fun hℓ2 n ↦ surjective_levelProj_algebraicK2PadicSymbol_of_oddPrime F hℓ2 n⟩

end InflationNakayama

/-! ### 3. Residue-Unit Vanishing at $v \mid \ell$, Untensored Transfer, and Concrete Witnesses -/

section ResidueVanishing

private lemma exists_pow_mul_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∀ n : ℕ, 0 < n → ∃ k m : ℕ, n = ℓ ^ k * m ∧ ¬ ℓ ∣ m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn_pos
    by_cases hdvd : ℓ ∣ n
    · obtain ⟨q, rfl⟩ := hdvd
      have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hn_pos
      have hq_lt : q < ℓ * q := lt_mul_of_one_lt_left hq_pos hℓ.one_lt
      obtain ⟨k, m, hq_eq, hm_ndvd⟩ := ih q hq_lt hq_pos
      refine ⟨k + 1, m, ?_, hm_ndvd⟩
      rw [hq_eq, pow_succ', mul_assoc]
    · exact ⟨0, n, (one_mul n).symm, hdvd⟩

private lemma fintypeCard_nsmul_eq_zero {A : Type*} [AddCommGroup A] [Fintype A] (x : A) :
    Fintype.card A • x = 0 := by
  have hcard : Fintype.card (Multiplicative A) = Fintype.card A :=
    Fintype.card_congr Multiplicative.toAdd
  have hpow : (Multiplicative.ofAdd x) ^ Fintype.card (Multiplicative A) = 1 := pow_card_eq_one
  rw [hcard, ← ofAdd_nsmul] at hpow
  exact Multiplicative.ofAdd.injective (hpow.trans ofAdd_zero.symm)

/-- **Prime-to-$\ell$ residue-unit cardinality at primes above $\ell$**: at every
$v \in \mathrm{primeDivisorsSet}(F, \ell)$, $\#(\mathcal{O}_F / \mathfrak{p}_v)^\times$ is coprime
to $\ell$. -/
theorem coprime_card_residueUnits_of_mem_primeDivisorsSet (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primeDivisorsSet F ℓ) :
    Nat.Coprime (Nat.card (𝓞 F ⧸ v.asIdeal)ˣ) ℓ := by
  classical
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have _ : Finite (𝓞 F ⧸ v.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F v
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let _ : Fintype (𝓞 F ⧸ v.asIdeal)ˣ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)ˣ
  have hℓ0 : (ℓ : 𝓞 F ⧸ v.asIdeal) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_primeDivisorsSet_iff.mp hv)
  have hdvd_char : ringChar (𝓞 F ⧸ v.asIdeal) ∣ ℓ :=
    (CharP.cast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) ℓ).mp hℓ0
  have hchar_eq : ringChar (𝓞 F ⧸ v.asIdeal) = ℓ :=
    (Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar (𝓞 F ⧸ v.asIdeal)) hℓ.out).mp hdvd_char
  have _ : CharP (𝓞 F ⧸ v.asIdeal) ℓ := hchar_eq ▸ ringChar.charP (𝓞 F ⧸ v.asIdeal)
  let φ : ZMod ℓ →+* (𝓞 F ⧸ v.asIdeal) := ZMod.castHom dvd_rfl (𝓞 F ⧸ v.asIdeal)
  have hcard_rng : Nat.card φ.toAddMonoidHom.range = ℓ := by
    have heqv := Equiv.ofBijective φ.toAddMonoidHom.rangeRestrict
      ⟨fun a b h ↦ φ.injective (congrArg Subtype.val h), φ.toAddMonoidHom.rangeRestrict_surjective⟩
    exact (Nat.card_congr heqv.symm).trans (Nat.card_zmod ℓ)
  have hdvd_K : ℓ ∣ Nat.card (𝓞 F ⧸ v.asIdeal) := by
    rw [← hcard_rng]
    exact ⟨φ.toAddMonoidHom.range.index, (AddSubgroup.card_mul_index φ.toAddMonoidHom.range).symm⟩
  let optEquiv : Option (𝓞 F ⧸ v.asIdeal)ˣ ≃ (𝓞 F ⧸ v.asIdeal) :=
    { toFun := fun o ↦ Option.casesOn o 0 fun u ↦ (u : 𝓞 F ⧸ v.asIdeal)
      invFun := fun x ↦ if hx : x = 0 then none else some (Units.mk0 x hx)
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some u => simp [u.ne_zero]
      right_inv := fun x ↦ by
        by_cases hx : x = 0
        · subst hx
          simp
        · simp [hx] }
  have hcard_K : Nat.card (𝓞 F ⧸ v.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal)ˣ + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr optEquiv,
      Fintype.card_option]
  refine (hℓ.out.coprime_iff_not_dvd.mpr fun hdvd_U ↦ ?_).symm
  rw [hcard_K] at hdvd_K
  exact hℓ.out.not_dvd_one ((Nat.dvd_add_right hdvd_U).mp hdvd_K)

/-- **Vanishing of $\mathbb{Z}_\ell$-tensor product for finite prime-to-$\ell$ abelian groups**. -/
theorem subsingleton_tensor_padicInt_of_coprime_card (ℓ : ℕ) [Fact ℓ.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] (hcop : Nat.Coprime (Nat.card A) ℓ) :
    Subsingleton (TensorProduct ℤ A ℤ_[ℓ]) := by
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_of_coprime (p := ℓ) hcop.symm
  have hzero : ∀ t : TensorProduct ℤ A ℤ_[ℓ], t = 0 := fun t ↦
    TensorProduct.inductionOn (motive := fun z ↦ z = 0) t
      (fun a c ↦ by
        have hc : c = (Nat.card A : ℤ_[ℓ]) * (↑u⁻¹ * c) := by
          rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
        have hsmul_c : c = (Nat.card A : ℤ) • (↑u⁻¹ * c) := by
          rw [natCast_zsmul, nsmul_eq_mul, ← hc]
        rw [hsmul_c, ← TensorProduct.smul_tmul, natCast_zsmul,
          Nat.card_eq_fintype_card, fintypeCard_nsmul_eq_zero a, TensorProduct.zero_tmul])
      fun x y hx hy ↦ by rw [hx, hy, add_zero]
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- **Residue-unit $\mathbb{Z}_\ell$-tensor vanishing at $v \mid \ell$**. -/
theorem subsingleton_residueUnits_tensor_padicInt_of_mem_primeDivisorsSet (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type*} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primeDivisorsSet F ℓ) :
    Subsingleton (TensorProduct ℤ (Additive (𝓞 F ⧸ v.asIdeal)ˣ) ℤ_[ℓ]) := by
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have _ : Finite (𝓞 F ⧸ v.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F v
  have hcard_eq : Nat.card (Additive (𝓞 F ⧸ v.asIdeal)ˣ) = Nat.card (𝓞 F ⧸ v.asIdeal)ˣ :=
    Nat.card_congr Additive.toMul
  exact subsingleton_tensor_padicInt_of_coprime_card ℓ (Additive (𝓞 F ⧸ v.asIdeal)ˣ)
    (hcard_eq ▸ coprime_card_residueUnits_of_mem_primeDivisorsSet ℓ hv)

/-- Canonical untensored inclusion `a ↦ a ⊗ₜ[ℤ] (1 : ℤ_[ℓ])`. -/
@[expose]
def padicIntTensorIncl (ℓ : ℕ) [Fact ℓ.Prime] (A : Type*) [AddCommGroup A] :
    A →+ TensorProduct ℤ A ℤ_[ℓ] where
  toFun a := a ⊗ₜ[ℤ] (1 : ℤ_[ℓ])
  map_zero' := by simp
  map_add' x y := TensorProduct.add_tmul x y (1 : ℤ_[ℓ])

/-- **Unconditional surjectivity of `a ↦ a ⊗ₜ[ℤ] 1` for every finite abelian group**. -/
theorem surjective_padicIntTensorIncl_of_finite (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (A : Type*) [AddCommGroup A] [Finite A] :
    Surjective (padicIntTensorIncl ℓ A) := by
  let _ : Fintype A := Fintype.ofFinite A
  let N : ℕ := Fintype.card A
  have hN_pos : 0 < N := Fintype.card_pos
  obtain ⟨k, m, hN_eq, hm_ndvd⟩ := exists_pow_mul_not_dvd hℓ.out N hN_pos
  have hcop : ℓ.Coprime m := hℓ.out.coprime_iff_not_dvd.mpr hm_ndvd
  obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_of_coprime (p := ℓ) hcop
  have _ : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.out.ne_zero⟩
  intro t
  refine TensorProduct.inductionOn
    (motive := fun z ↦ ∃ y : A, padicIntTensorIncl ℓ A y = z) t
    (fun x c ↦ ?_)
    (fun _ _ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂]⟩)
  let a : ℕ := (PadicInt.toZModPow k c).val
  have hmod_eq : PadicInt.toZModPow k (a : ℤ_[ℓ]) = PadicInt.toZModPow k c := by
    dsimp only [a]
    rw [map_natCast, ZMod.natCast_val, ZMod.cast_id', id_eq]
  obtain ⟨d, hd⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub k).mp hmod_eq
  let s : ℤ_[ℓ] := ↑u⁻¹ * d
  have hc_decomp : c = (a : ℤ) • (1 : ℤ_[ℓ]) + (N : ℤ) • s := by
    rw [natCast_zsmul, nsmul_one, natCast_zsmul, nsmul_eq_mul]
    have hms : (m : ℤ_[ℓ]) * s = d := by
      dsimp only [s]
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    have hNs : (N : ℤ_[ℓ]) * s = (ℓ : ℤ_[ℓ]) ^ k * d := by
      rw [hN_eq, Nat.cast_mul, Nat.cast_pow, mul_assoc, hms]
    rw [hNs]
    linear_combination hd
  refine ⟨a • x, ?_⟩
  change (a • x) ⊗ₜ[ℤ] (1 : ℤ_[ℓ]) = x ⊗ₜ[ℤ] c
  rw [hc_decomp, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, natCast_zsmul,
    ← TensorProduct.smul_tmul, natCast_zsmul, fintypeCard_nsmul_eq_zero x,
    TensorProduct.zero_tmul, add_zero]

/-- **Untensored Chern surjectivity transfer from $\mathbb{Z}_\ell$-tensored surjectivity**. -/
theorem surjective_untensored_of_surjective_padicInt_linear_of_finite (ℓ : ℕ) [Fact ℓ.Prime]
    {A H : Type*} [AddCommGroup A] [Finite A] [AddCommGroup H]
    (Φ : TensorProduct ℤ A ℤ_[ℓ] →+ H) (hsurj : Surjective Φ) :
    Surjective (Φ.comp (padicIntTensorIncl ℓ A)) :=
  hsurj.comp (surjective_padicIntTensorIncl_of_finite ℓ A)

/-- **Concrete Nontrivial $3$-Adic Galois–Chern Pair over $\mathbb{Q}(\zeta_3)$**:
exhibits explicit units $u, v \in
\mathbb{Q}(\zeta_3)^\times$ whose global $3$-adic Tate symbol `tatePadicGaloisSymbol 3` and
algebraic $K_2$ Chern image `algebraicK2PadicSymbol 3` are **strictly nonzero** in
$H^2(G_{\mathbb{Q}(\zeta_3)}, \mathbb{Z}_3(2))$. -/
theorem exists_nontrivial_cubic_padicSymbol_pair :
    ∃ u v : (CyclotomicField 3 ℚ)ˣ,
      tatePadicGaloisSymbol 3 (CyclotomicField 3 ℚ) (MilnorKTheory.symbol₂ u v) ≠ 0 ∧
      algebraicK2PadicSymbol 3 (CyclotomicField 3 ℚ)
        (Additive.ofMul (Algebra.KTheory.milnorSym u v)) ≠ 0 := by
  classical
  let E := CyclotomicField 3 ℚ
  have h3 : Nat.Prime 3 := by decide
  have h3_ne2 : (3 : ℕ) ≠ 2 := by decide
  let _ : Fact (Nat.Prime 3) := ⟨h3⟩
  have _ : NeZero (3 : ℕ) := ⟨by decide⟩
  have halg : CyclotomicField.algebra 3 ℚ = (inferInstance : Algebra ℚ E) :=
    Subsingleton.elim _ _
  have _ : IsCyclotomicExtension {3} ℚ E :=
    @Eq.ndrec (Algebra ℚ E) (CyclotomicField.algebra 3 ℚ)
      (fun alg ↦ @IsCyclotomicExtension {3} ℚ E _ _ alg)
      (CyclotomicField.isCyclotomicExtension 3 ℚ) (inferInstance : Algebra ℚ E) halg
  let ζE : E := IsCyclotomicExtension.zeta 3 ℚ E
  have hζE : IsPrimitiveRoot ζE 3 := IsCyclotomicExtension.zeta_spec 3 ℚ E
  have hm : IsUnit ((3 : ℕ) : E) := by simp
  let p₂ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  let p₅ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨5, by decide⟩
  have hp25 : p₂ ≠ p₅ := fun heq ↦ by
    have hv : (2 : ℕ) = 5 :=
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective heq)
    omega
  obtain ⟨w₁, hw₁⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E) p₂
  obtain ⟨w₂, hw₂⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E) p₅
  have hw12 : w₁ ≠ w₂ := fun heq ↦ hp25 (hw₁.symm.trans ((congrArg _ heq).trans hw₂))
  let t₁ : AddCircle (1 : ℚ) := ((1 / 3 : ℚ) : AddCircle (1 : ℚ))
  let t₂ : AddCircle (1 : ℚ) := ((-1 / 3 : ℚ) : AddCircle (1 : ℚ))
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ by
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨z, hz⟩ := h0
    rw [zsmul_one] at hz
    have hmul : 3 * (z : ℚ) = 1 := by linarith
    have hdvd : (3 : ℤ) ∣ 1 := ⟨z, (by exact_mod_cast hmul : 3 * z = 1).symm⟩
    omega
  let S : Finset (HeightOneSpectrum (𝓞 E)) := {w₁, w₂}
  let f : HeightOneSpectrum (𝓞 E) → AddCircle (1 : ℚ) :=
    fun v ↦ if v = w₁ then t₁ else if v = w₂ then t₂ else 0
  have hS : ∀ v ∉ S, f v = 0 := fun v hv ↦ by
    have hv1 : v ≠ w₁ := fun h ↦ hv (by simp [S, h])
    have hv2 : v ≠ w₂ := fun h ↦ hv (by simp [S, h])
    simp [f, hv1, hv2]
  have hsum : ∑ v ∈ S, f v + ∑ _w : InfinitePlace E, (0 : AddCircle (1 : ℚ)) = 0 := by
    rw [Finset.sum_pair hw12, Finset.sum_const_zero, add_zero]
    simp only [f, ↓reduceIte, hw12.symm]
    dsimp only [t₁, t₂]
    rw [← AddCircle.coe_add]
    norm_num
  obtain ⟨x, hfin_x, hinf_x⟩ := exists_br_of_sum_eq_zero E S f hS (fun _ ↦ 0)
    (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) hsum
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have h := hfin_x w₁
    rw [hx0, map_zero] at h
    simp only [f, ↓reduceIte] at h
    exact ht₁_ne h.symm
  have hx_tors : 3 • x = 0 := by
    apply brLocalization_injective E
    rw [map_zero]
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · rw [Prod.fst_zero, DFinsupp.zero_apply, brLocalization_fst_apply, ← finiteInvAt_eq_zero_iff,
        map_nsmul, hfin_x v]
      by_cases hv1 : v = w₁
      · rw [hv1]
        have hf1 : f w₁ = t₁ := by simp only [f, ↓reduceIte]
        rw [hf1]
        dsimp only [t₁]
        rw [← AddCircle.coe_nsmul]
        norm_num
      · by_cases hv2 : v = w₂
        · rw [hv2]
          have hf2 : f w₂ = t₂ := by simp only [f, hw12.symm, ↓reduceIte]
          rw [hf2]
          dsimp only [t₂]
          rw [← AddCircle.coe_nsmul]
          have hneg : (3 : ℕ) • (-1 / 3 : ℚ) = (-1 : ℤ) • (1 : ℚ) := by norm_num
          rw [hneg, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
        · simp [f, hv1, hv2]
    · rw [Prod.snd_zero, Pi.zero_apply, brLocalization_snd_apply, ← infiniteInvAt_eq_zero_iff,
        map_nsmul, hinf_x w, smul_zero]
  obtain ⟨z_mu, hz_mu⟩ := (h2MuToBr_range 3 E hm x).mpr hx_tors
  let m_mu := (muNRepH2Equiv 3 E).symm z_mu
  let y_tate : H2 (AbsoluteGaloisGroup E) (TateCupSteinberg.MuTensorTwo E 3) :=
    (TateCupSteinberg.zetaContractionH2Equiv ζE hζE).symm m_mu
  let y := tateMuTensorTwoH2EquivCgs E 3 y_tate
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx_ne <| by
    rw [← hz_mu]
    have hyt0 : y_tate = 0 := (tateMuTensorTwoH2EquivCgs E 3).map_eq_zero_iff.mp hy0
    have hm0 : m_mu = 0 :=
      (TateCupSteinberg.zetaContractionH2Equiv ζE hζE).symm.map_eq_zero_iff.mp hyt0
    have hz0 : z_mu = 0 := (muNRepH2Equiv 3 E).symm.map_eq_zero_iff.mp hm0
    rw [hz0, (h2MuToBr 3 E).map_zero]
  obtain ⟨u, v, huv⟩ := exists_milnorSymbMod_tateGaloisSymbolMod_eq_of_oddPrime E h3 h3_ne2 hm y
  have hpadic_ne : tatePadicGaloisSymbol 3 E (MilnorKTheory.symbol₂ u v) ≠ 0 := fun h0 ↦ by
    have hlim0 : cohomInverseLimitProj E 3 1
        (absPadicLineH2ToCohomLim 3 E
          (tatePadicGaloisSymbol 3 E (MilnorKTheory.symbol₂ u v))) = 0 := by
      rw [h0, (absPadicLineH2ToCohomLim 3 E).map_zero,
        (cohomInverseLimitProj E 3 1).map_zero]
    rw [absPadicLineH2ToCohomLim_tatePadicGaloisSymbol,
      cohomInverseLimitProj_pAdicTateSymbol] at hlim0
    have h1 : galoisSymbolUnmod E 3 hm (MilnorKTheory.symbol₂ u v) = 0 := by
      simpa [pow_one] using hlim0
    have h2 := congrArg (kummerTensorSquareH2EquivCgs E 3) h1
    rw [kummerTensorSquareH2EquivCgs_galoisSymbolUnmod_symbol₂,
      (kummerTensorSquareH2EquivCgs E 3).map_zero] at h2
    exact hy_ne (huv.symm.trans h2)
  have hk2_eq : algebraicK2PadicSymbol 3 E (Additive.ofMul (Algebra.KTheory.milnorSym u v)) =
      tatePadicGaloisSymbol 3 E (MilnorKTheory.symbol₂ u v) := by
    rw [algebraicK2PadicSymbol_milnorSym, tatePadicGaloisSymbol_symbol₂]
  exact ⟨u, v, hpadic_ne, hk2_eq ▸ hpadic_ne⟩

/-- **Sharpness at `ℓ = 2` (Archimedean Obstruction to Odd-Prime Vanishing)**:
over `ℚ`, there exists a `2`-torsion Brauer class
`x ∈ Br ℚ` (`2 • x = 0`) and an infinite place `w : InfinitePlace ℚ` with
`infiniteInvAt ℚ w x ≠ 0`. -/
theorem exists_rat_two_torsion_infiniteInvAt_ne_zero :
    ∃ (x : Br ℚ) (w : InfinitePlace ℚ), 2 • x = 0 ∧ infiniteInvAt ℚ w x ≠ 0 := by
  classical
  have _ : NeZero (2 : ℕ) := ⟨by decide⟩
  let p₂ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  let w₀ : InfinitePlace ℚ := default
  have hw_uniq : ∀ w : InfinitePlace ℚ, w = w₀ := fun w ↦ Subsingleton.elim w w₀
  let half : AddCircle (1 : ℚ) := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  have hhalf_ne : half ≠ 0 := fun h0 ↦ by
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨z, hz⟩ := h0
    rw [zsmul_one] at hz
    have hmul : 2 * (z : ℚ) = 1 := by linarith
    have hdvd : (2 : ℤ) ∣ 1 := ⟨z, (by exact_mod_cast hmul : 2 * z = 1).symm⟩
    omega
  have hhalf_tors2 : (2 : ℤ) • half = 0 := by
    change (2 : ℤ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0
    rw [← AddCircle.coe_zsmul]
    norm_num
  let f : HeightOneSpectrum (𝓞 ℚ) → AddCircle (1 : ℚ) := fun v ↦ if v = p₂ then half else 0
  let g : InfinitePlace ℚ → AddCircle (1 : ℚ) := fun _ ↦ half
  have hgc : ∀ w : InfinitePlace ℚ, w.IsComplex → g w = 0 := fun w hwc ↦ by
    exfalso
    have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank ℚ
    rw [Module.finrank_self] at h1
    have hnc_pos : 0 < NumberField.InfinitePlace.nrComplexPlaces ℚ :=
      Fintype.card_pos_iff.mpr ⟨⟨w, hwc⟩⟩
    omega
  have hsum : ∑ v ∈ ({p₂} : Finset (HeightOneSpectrum (𝓞 ℚ))), f v + ∑ w, g w = 0 := by
    have huniv : (Finset.univ : Finset (InfinitePlace ℚ)) = {w₀} := by
      ext w
      rw [Finset.mem_singleton]
      exact ⟨fun _ ↦ hw_uniq w, fun _ ↦ Finset.mem_univ w⟩
    rw [Finset.sum_singleton, huniv, Finset.sum_singleton]
    simp only [f, g, ↓reduceIte, half, ← AddCircle.coe_add]
    norm_num
  have hf_supp : ∀ v ∉ ({p₂} : Finset (HeightOneSpectrum (𝓞 ℚ))), f v = 0 := fun v hv ↦ by
    simp [f, Finset.notMem_singleton.mp hv]
  obtain ⟨x, hfin_x, hinf_x⟩ := exists_br_of_sum_eq_zero ℚ {p₂} f hf_supp g
    (fun _ _ ↦ hhalf_tors2) hgc hsum
  refine ⟨x, w₀, ?_, ?_⟩
  · apply brLocalization_injective ℚ
    rw [map_zero]
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · rw [Prod.fst_zero, DFinsupp.zero_apply, brLocalization_fst_apply, ← finiteInvAt_eq_zero_iff,
        map_nsmul, hfin_x v]
      by_cases hv : v = p₂
      · simp only [f, hv, ↓reduceIte]
        simpa [two_zsmul, two_nsmul] using hhalf_tors2
      · simp [f, hv]
    · rw [Prod.snd_zero, Pi.zero_apply, brLocalization_snd_apply, ← infiniteInvAt_eq_zero_iff,
        map_nsmul, hinf_x w]
      simpa [two_zsmul, two_nsmul] using hhalf_tors2
  · rw [hinf_x w₀]
    exact hhalf_ne

end ResidueVanishing

end PaperLib.NumberTheory.Iwasawa.NumberFieldChern

end
