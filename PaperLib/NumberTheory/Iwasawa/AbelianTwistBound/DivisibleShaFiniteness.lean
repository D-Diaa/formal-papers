/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.AbelianShaFiniteness
public import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha
public import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement
public import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ModularShaDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm

/-!
# Unconditional Divisible Bockstein Finiteness and Canonical $\mathbb{Z}_\ell$-Module Carriers

This module lifts the uniform mod-$\ell^\nu$ Tate–Shafarevich bounds of `AbelianShaFiniteness`
to the divisible Tate–Shafarevich groups
$\Sha^1(\mathcal{O}_{E, S}, \mathbb{Q}_\ell/\mathbb{Z}_\ell(1 - r))$ and constructs their canonical
$\mathbb{Z}_\ell$-module carriers (`OutsideShaPadicMod`, `OddConjShaPadicMod`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Divisible Bockstein finiteness and Coates–Sinnott annihilation**:
   `finite_oddConjMinimalTateShafarevich_abelianCM`, `finite_oddConjTateShafarevich_abelianCM`,
   `pow_smul_and_vanishing_oddConjTateShafarevich_abelianCM`.
2. **Exact non-exceptional Bockstein lifts** (when $\ell > [F : \mathbb{Q}] r + 2$, where local
   $H^0(G_{F_v}, (\mathbb{Q}_\ell/\mathbb{Z}_\ell)(1 - r)) = 0$):
   `exists_injective_oddConjMinimal_to_mod`, `finite_and_exists_injective_outsideSha_to_mod`.
3. **Canonical $\mathbb{Z}_\ell$-module structure and $S$-enlargement length invariance**:
   `DivisibleH1SubgroupMod`, `OutsideShaPadicMod`, `OddConjShaPadicMod`,
   `outsideShaEnlargeLinearEquiv`, `length_outsideSha_enlarge_eq`,
   `length_oddConjSha_ne_top_abelianCM`, `uniform_modSha_card_le_of_finite_h2`, and
   `finite_and_uniform_bound_rat_three_five`.

## References

* J. Coates and W. Sinnott, *An analogue of Stickelberger's theorem for the higher $K$-groups*,
  Invent. Math. **24** (1974), 149–161, doi:10.1007/BF01404303.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295.
-/

public section

noncomputable section

open Finset Function Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
  NumberField PaperLib PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha
  PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement
  PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ModularShaDuality
  PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge TauCeti
  TauCeti.ContCohomology
open scoped AdicCompletionExtension BigOperators NumberField Pointwise Topology
  PaperLib.NumberTheory.Iwasawa

namespace PaperLib.NumberTheory.Iwasawa.AbelianTwistBound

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

universe u

private def toGalAutL {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    Gal(AlgebraicClosure K/K) := g

/-! ### 1. Local $H^0$ Annihilation and Divisible Bockstein Finiteness -/

section DivisibleFinitenessAndPadicLength

private def modPadicEquivModPow {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (j : ℤ) :
    ModPadicTateTwist χ n j ≃+ CyclotomicTwist.ModPowTateTwist χ j n where
  toFun x := ⟨x.val⟩; invFun y := ⟨y.val⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

private theorem modPadicEquivModPow_smul {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (j : ℤ) (g : G)
    (x : ModPadicTateTwist χ n j) :
    modPadicEquivModPow χ n j (g • x) = g • modPadicEquivModPow χ n j x := by
  ext1
  change (g • x).val = (g • (⟨x.val⟩ : CyclotomicTwist.ModPowTateTwist χ j n)).val
  rw [ModPadicTateTwist.val_smul, CyclotomicTwist.ModPowTateTwist.smul_def,
    CyclotomicTwist.ModPowTateTwist.val_padicSMul, CyclotomicTwist.charPow_apply]

private def modDivShortExact {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (j : ℤ) :
    DiscreteShortExact G (ModPadicTateTwist χ n j)
      (DivisiblePadicTateTwist χ j) (DivisiblePadicTateTwist χ j) :=
  let S := divisibleTorsionExact χ j n
  let e := modPadicEquivModPow χ n j
  { incl := S.incl.comp e.toAddMonoidHom
    proj := S.proj
    incl_equivariant := fun g a ↦ by
      change S.incl (e (g • a)) = g • S.incl (e a)
      rw [modPadicEquivModPow_smul, S.incl_equivariant]
    proj_equivariant := S.proj_equivariant
    incl_injective := S.incl_injective.comp e.injective
    proj_surjective := S.proj_surjective
    exact := fun y ↦ (S.exact y).trans ⟨fun ⟨b, hb⟩ ↦ ⟨e.symm b, by
      change S.incl (e (e.symm b)) = y; rwa [e.apply_symm_apply]⟩,
      fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩⟩ }

private def cyclotomicZpChar (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    Field.absoluteGaloisGroup K →ₜ* Multiplicative ℤ_[p] :=
  (ContinuousMonoidHom.snd (ZMod (p ^ padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
    (((padicIntUnitsEquivZModUnitsProd p :
        ℤ_[p]ˣ →ₜ* (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p])).comp
      (continuousLocalCyclotomicCharacter p K))

private theorem cyclotomicZpChar_apply (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (σ : Field.absoluteGaloisGroup K) :
    cyclotomicZpChar p K σ =
      (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p K σ)).2 := by
  simp [cyclotomicZpChar, continuousLocalCyclotomicCharacter_apply]

private theorem exists_local_h0_pow_annihilator {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {j : ℤ} (hj : j ≠ 0) :
    ∃ a : ℕ, ∀ z : ContCohomology.H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j),
      (ℓ ^ a) • z = 0 := by
  let K := v.adicCompletion F
  have hex_h : ∃ h : Field.absoluteGaloisGroup K, cyclotomicZpChar ℓ K h ≠ 1 := by
    by_contra h_all; push Not at h_all
    have _ : NeZero (ℓ ^ padicUnitsDepth ℓ) := ⟨(pow_pos hℓ.out.pos _).ne'⟩
    let M := Nat.card (ZMod (ℓ ^ padicUnitsDepth ℓ))ˣ
    obtain ⟨m, hm_dvd, _⟩ := ((IsCyclotomicExtension.eventually_pow_dvd_finrank_adicCompletion.{0}
      hℓ.out (M + 1) v).and (Filter.eventually_ge_atTop 1)).exists
    have hlm_pos : 0 < ℓ ^ m := pow_pos hℓ.out.pos m
    have _ : NeZero (ℓ ^ m) := ⟨hlm_pos.ne'⟩
    let ζbar : AlgebraicClosure F := (primRootTower ℓ F m).1
    have hζbar : IsPrimitiveRoot ζbar (ℓ ^ m) := (primRootTower ℓ F m).2
    let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζbar}
    have _ : FiniteDimensional F E :=
      IntermediateField.adjoin.finiteDimensional ((hζbar.isIntegral hlm_pos).tower_top)
    have _ : NumberField E := NumberField.of_module_finite F E
    have _ : IsCyclotomicExtension {ℓ ^ m} F E :=
      hζbar.intermediateField_adjoin_isCyclotomicExtension F
    have _ : IsGalois F E := IsCyclotomicExtension.isGalois {ℓ ^ m} F E
    obtain ⟨w, hw_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) v
    have _ : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw_under.symm⟩
    have hdvd_card : ℓ ^ (M + 1) ∣ Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal) :=
      HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w ▸ hm_dvd E w
    have hM_lt : M < Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal) :=
      lt_of_lt_of_le ((Nat.lt_succ_self M).trans_le (Nat.le_of_lt (Nat.lt_pow_self hℓ.out.one_lt)))
        (Nat.le_of_dvd Nat.card_pos hdvd_card)
    let κ_w : w.adicCompletion E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    let _ : Algebra (w.adicCompletion E) (AlgebraicClosure K) := κ_w.toRingHom.toAlgebra
    have _ : IsScalarTower K (w.adicCompletion E) (AlgebraicClosure K) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (κ_w.commutes x).symm
    let ζ_E : E := ⟨ζbar, IntermediateField.mem_adjoin_simple_self F ζbar⟩
    have hζ_E_pow : ζ_E ^ ℓ ^ m = 1 := Subtype.ext hζbar.pow_eq_one
    let z_K : AlgebraicClosure K := κ_w (algebraMap E (w.adicCompletion E) ζ_E)
    have hz_K_pow : z_K ^ ℓ ^ m = 1 := by simp [z_K, ← map_pow, hζ_E_pow]
    let liftD (τ : MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal) : Field.absoluteGaloisGroup K :=
      ((HeightOneSpectrum.decompositionHom v w τ).liftNormal (AlgebraicClosure K)).restrictScalars K
    let toZModUnit (τ : MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal) :
        (ZMod (ℓ ^ padicUnitsDepth ℓ))ˣ :=
      (padicIntUnitsEquivZModUnitsProd ℓ (localCyclotomicCharacter ℓ K (liftD τ))).1
    have hinj : Function.Injective toZModUnit := fun τ₁ τ₂ h_eq ↦ by
      have hchar_eq : localCyclotomicCharacter ℓ K (liftD τ₁) =
          localCyclotomicCharacter ℓ K (liftD τ₂) :=
        (padicIntUnitsEquivZModUnitsProd ℓ).injective <| Prod.ext h_eq <| by
          have h21 := h_all (liftD τ₁); have h22 := h_all (liftD τ₂)
          rw [cyclotomicZpChar_apply] at h21 h22; exact h21.trans h22.symm
      have hz_act : ∀ τ : MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal,
          κ_w (algebraMap E (w.adicCompletion E) (τ.1 ζ_E)) =
            z_K ^ (((localCyclotomicCharacter ℓ K (liftD τ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow m).val :=
        fun τ ↦ ((AlgEquiv.liftNormal_commutes _ _ _).trans
          (congrArg κ_w (HeightOneSpectrum.decompositionHom_algebraMap (v := v) τ ζ_E))).symm.trans
          (by rw [localCyclotomicCharacter_apply]
              exact cyclotomicCharacter.spec ℓ (toGalAutL (liftD τ)).toRingEquiv z_K hz_K_pow)
      have hζ_eq : τ₁.1 ζ_E = τ₂.1 ζ_E := (algebraMap E (w.adicCompletion E)).injective
        (κ_w.injective ((hz_act τ₁).trans (hchar_eq ▸ (hz_act τ₂).symm)))
      refine Subtype.ext (AlgEquiv.ext fun x ↦ ?_)
      let eqField : IntermediateField F E :=
        { τ₁.1.toAlgHom.equalizer τ₂.1.toAlgHom with
          inv_mem' := fun y hy ↦ by simp [map_inv₀, show τ₁.1 y = τ₂.1 y from hy] }
      have hle : E ≤ eqField.map E.val :=
        (IntermediateField.adjoin_le_iff.trans Set.singleton_subset_iff).mpr ⟨ζ_E, hζ_eq, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hle x.2; exact (Subtype.ext hyx : y = x) ▸ hy
    exact (not_le_of_gt hM_lt) (Nat.card_le_card_of_injective toZModUnit hinj)
  obtain ⟨h, hh_ne⟩ := hex_h
  have hjy_ne : ((cyclotomicZpChar ℓ K (h ^ j)).toAdd : ℤ_[ℓ]) ≠ 0 := by
    rw [map_zpow, toAdd_zpow]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hj) fun h0 ↦ hh_ne (Multiplicative.toAdd.injective h0)
  have hu_ne : continuousLocalCyclotomicCharacter ℓ K h ^ j ≠ 1 := fun hu1 ↦ hjy_ne <| by
    have hchar1 : localCyclotomicCharacter ℓ K (h ^ j) = 1 := by
      rwa [← continuousLocalCyclotomicCharacter_apply, map_zpow]
    rw [cyclotomicZpChar_apply, hchar1, map_one]; rfl
  let c : ℤ_[ℓ] := ((continuousLocalCyclotomicCharacter ℓ K h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr fun hv ↦ hu_ne (Units.ext hv)
  obtain ⟨q, hq⟩ := PadicInt.dvd_pow_valuation hc_ne
  refine ⟨c.valuation, fun z ↦ Subtype.ext (DivisiblePadicTateTwist.ext ?_)⟩
  have hz_fix : (h • z.1).val = z.1.val := congrArg DivisiblePadicTateTwist.val
    ((FixedPoints.mem_addSubgroup (Field.absoluteGaloisGroup K) _ z.1).mp z.2 h)
  rw [DivisiblePadicTateTwist.val_smul] at hz_fix
  have hc_kill : c • z.1.val = 0 := by dsimp only [c]; rw [sub_smul, one_smul, hz_fix, sub_self]
  change (ℓ ^ c.valuation) • z.1.val = 0
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow, hq, mul_comm c q, mul_smul, hc_kill, smul_zero]

private theorem exists_pow_kill_local_h0_primesAbove {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]
    (hr : 2 ≤ r) (E : Type) [Field E] [NumberField E] :
    ∃ A_S : ℕ, (Module.finrank ℚ E * r + 2 < ℓ → A_S = 0) ∧
      ∀ (v : primesAboveSet E ℓ)
        (z₀ : ContCohomology.H0 (Field.absoluteGaloisGroup (v.1.adicCompletion E))
          (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E))
            (1 - (r : ℤ)))),
        (ℓ ^ A_S) • z₀ = 0 := by
  by_cases hlg : Module.finrank ℚ E * r + 2 < ℓ
  · refine ⟨0, fun _ ↦ rfl, fun v z₀ ↦ ?_⟩
    rw [pow_zero, one_smul]
    exact @Subsingleton.elim _ (subsingleton_localFixed_large E v.2 hr hlg) z₀ 0
  · have hSfin : (primesAboveSet E ℓ).Finite := finite_primesAboveSet E hℓ.out.ne_zero
    have hj : (1 - (r : ℤ)) ≠ 0 := by omega
    let aLoc (v : HeightOneSpectrum (𝓞 E)) : ℕ :=
      Classical.choose (exists_local_h0_pow_annihilator (ℓ := ℓ) v hj)
    refine ⟨∑ v ∈ hSfin.toFinset, aLoc v, fun h ↦ absurd h hlg, fun v z₀ ↦ ?_⟩
    have hle : aLoc v.1 ≤ ∑ w ∈ hSfin.toFinset, aLoc w :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hSfin.mem_toFinset.mpr v.2)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_nsmul',
      Classical.choose_spec (exists_local_h0_pow_annihilator (ℓ := ℓ) v.1 hj) z₀, smul_zero]

private theorem fS_smul_mem_modSha_of_incl_mem_sha {ℓ : ℕ} [Fact ℓ.Prime]
    (E : Type) [Field E] [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E)))
    (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ) (f_S : ℕ)
    (hf_S : ∀ (v : S) (z₀ : ContCohomology.H0 (Field.absoluteGaloisGroup (v.1.adicCompletion E))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E)) j)),
      f_S • z₀ = 0)
    (n : ℕ) {x : ContCohomology.H1 (unramifiedOutsideGaloisGroup E S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) n j)}
    (hx_sha : explicitCoeff1 _ _ (modDivShortExact _ n j).inclDistribMulActionHom
        continuous_of_discreteTopology x ∈ unramifiedOutsideTateShafarevich ℓ E S hSℓ j) :
    f_S • x ∈ unramifiedOutsideModTateShafarevich ℓ E S hSℓ n j := by
  let χ := unramifiedOutsideCyclotomicChar ℓ E S hSℓ
  let ses := modDivShortExact χ n j
  rw [mem_unramifiedOutsideModTateShafarevich_iff]
  intro v
  let χ_v := continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion E)
  let ses_v := modDivShortExact χ_v n j
  let resMod := (unramifiedOutsideModTateShafarevichStructure ℓ E S hSℓ n j).localization v
  have hloc_ker : resMod x ∈ ses_v.explicitDelta0.range := by
    rw [ses_v.explicitLongExact_H1A, AddMonoidHom.mem_ker]
    have hy_v := (mem_unramifiedOutsideTateShafarevich_iff ℓ E S hSℓ j _).mp hx_sha v
    dsimp only [resMod]; rw [SelmerStructure.localization_eq_explicitMap1]
    exact (explicitCoeff1_explicitMap1_comm _ _ _ ses.inclDistribMulActionHom
      ses_v.inclDistribMulActionHom _ _ (fun m ↦ by
        rw [ses_v.inclDistribMulActionHom_apply, ses.inclDistribMulActionHom_apply]; rfl) x).trans
      hy_v
  obtain ⟨z₀, hz₀⟩ := hloc_ker
  have hres_eq : resMod (f_S • x) = 0 := by
    rw [resMod.map_nsmul, ← hz₀, ← ses_v.explicitDelta0.map_nsmul, hf_S v z₀, map_zero]
  dsimp only [resMod] at hres_eq
  rwa [SelmerStructure.localization_eq_explicitMap1] at hres_eq


/-- **Exact Non-Exceptional Bockstein Finiteness and Level-$K$ Injection for
`unramifiedOutsideTateShafarevich`**:
whenever $\ell > [F : \mathbb{Q}] r + 2$ and $\ell^K$ annihilates
`unramifiedOutsideModTateShafarevich ℓ F S_ℓ ν (1 - r)` uniformly across all $\nu \in \mathbb{N}$,
the divisible group `unramifiedOutsideTateShafarevich ℓ F S_ℓ (1 - r)` is finite and injects into
`unramifiedOutsideModTateShafarevich ℓ F S_ℓ K (1 - r)`. -/
theorem finite_and_exists_injective_outsideSha_to_mod {ℓ r K : ℕ} [hℓ : Fact ℓ.Prime] (hr : 2 ≤ r)
    (F : Type) [Field F] [NumberField F] (hℓ_loc : Module.finrank ℚ F * r + 2 < ℓ)
    (hkill_mod : ∀ (ν : ℕ)
      (x : unramifiedOutsideModTateShafarevich ℓ F (primesAboveSet F ℓ) Set.Subset.rfl ν
        (1 - (r : ℤ))), (ℓ ^ K) • x = 0) :
    Finite (unramifiedOutsideTateShafarevich ℓ F (primesAboveSet F ℓ) Set.Subset.rfl
      (1 - (r : ℤ))) ∧
      ∃ f : unramifiedOutsideTateShafarevich ℓ F (primesAboveSet F ℓ) Set.Subset.rfl
          (1 - (r : ℤ)) →
        unramifiedOutsideModTateShafarevich ℓ F (primesAboveSet F ℓ) Set.Subset.rfl K
          (1 - (r : ℤ)), Function.Injective f := by
  let S₀ := primesAboveSet F ℓ; let G := unramifiedOutsideGaloisGroup F S₀
  let χ := unramifiedOutsideCyclotomicChar ℓ F S₀ Set.Subset.rfl
  have hf_loc : ∀ (v : S₀) (z₀ : ContCohomology.H0
      (Field.absoluteGaloisGroup (v.1.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F))
        (1 - (r : ℤ)))), (1 : ℕ) • z₀ = 0 := fun v z₀ ↦ by
    rw [one_smul]; exact @Subsingleton.elim _ (subsingleton_localFixed_large F v.2 hr hℓ_loc) z₀ 0
  have hlift_ex : ∀ (n : ℕ) (y : unramifiedOutsideTateShafarevich ℓ F S₀ Set.Subset.rfl
      (1 - (r : ℤ))), (ℓ ^ n) • y.1 = 0 →
      ∃ x : unramifiedOutsideModTateShafarevich ℓ F S₀ Set.Subset.rfl n (1 - (r : ℤ)),
        explicitCoeff1 G _ (modDivShortExact χ n (1 - (r : ℤ))).inclDistribMulActionHom
          continuous_of_discreteTopology x.1 = y.1 := fun n y hny ↦ by
    let ses := modDivShortExact χ n (1 - (r : ℤ))
    have hy_ker : y.1 ∈ (explicitCoeff1 G _ ses.projDistribMulActionHom
        continuous_of_discreteTopology).ker := by
      rw [AddMonoidHom.mem_ker]
      exact (explicitCoeff1_eq_nsmul G _ ses.projDistribMulActionHom continuous_of_discreteTopology
        (fun m ↦ ses.projDistribMulActionHom_apply m) y.1).trans hny
    rw [← ses.explicitLongExact_H1B] at hy_ker
    obtain ⟨x, hx_incl⟩ := hy_ker
    have hx_sha : x ∈ unramifiedOutsideModTateShafarevich ℓ F S₀ Set.Subset.rfl n
        (1 - (r : ℤ)) := by
      simpa only [one_smul] using fS_smul_mem_modSha_of_incl_mem_sha F S₀ Set.Subset.rfl
        (1 - (r : ℤ)) 1 hf_loc n (hx_incl.symm ▸ y.2)
    exact ⟨⟨x, hx_sha⟩, hx_incl⟩
  have hkill_min : ∀ y ∈ unramifiedOutsideTateShafarevich ℓ F S₀ Set.Subset.rfl (1 - (r : ℤ)),
      (ℓ ^ K) • y = 0 := fun y hy ↦ by
    obtain ⟨n, hn⟩ := exists_pow_nsmul_divisibleH1 χ (1 - (r : ℤ)) y
    obtain ⟨x, hx⟩ := hlift_ex n ⟨y, hy⟩ hn
    dsimp only at hx
    have hkx : (ℓ ^ K) • x.1 = 0 := congrArg Subtype.val (hkill_mod n x)
    rw [← hx, ← map_nsmul, hkx, map_zero]
  have hfin_min :
      Finite (unramifiedOutsideTateShafarevich ℓ F S₀ Set.Subset.rfl (1 - (r : ℤ))) := by
    refine (finite_divisibleH1_iff_torsion (fun n ↦ ?_) _).mpr ⟨K, hkill_min⟩
    let eH1 := explicitCoeff1Equiv G (ModPadicTateTwist χ n (1 - (r : ℤ)))
      (modPadicEquivModPow χ n (1 - (r : ℤ))) continuous_of_discreteTopology
      continuous_of_discreteTopology (modPadicEquivModPow_smul χ n (1 - (r : ℤ)))
    have _ : Finite (ContCohomology.H1 G (ModPadicTateTwist χ n (1 - (r : ℤ)))) :=
      finite_H1_modPadicTateTwist ℓ (finite_primesAboveSet F hℓ.out.ne_zero) Set.Subset.rfl n _
    exact Finite.of_equiv _ eH1.toEquiv
  choose lift hlift using fun y : unramifiedOutsideTateShafarevich ℓ F S₀ Set.Subset.rfl
      (1 - (r : ℤ)) ↦ hlift_ex K y (hkill_min y.1 y.2)
  refine ⟨hfin_min, lift, fun y₁ y₂ h ↦ Subtype.ext <|
    (hlift y₁).symm.trans ((congrArg (fun x ↦ explicitCoeff1 G _
      (modDivShortExact χ K (1 - (r : ℤ))).inclDistribMulActionHom
      continuous_of_discreteTopology x.1) h).trans (hlift y₂))⟩


/-! ### 2. Canonical $\mathbb{Z}_\ell$-Module Carriers and $S$-Enlargement Length Invariance -/

private theorem padicTorsion_nsmul_eq {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [AddCommGroup A]
    {x : A} {m n : ℕ} (hm : (ℓ ^ m) • x = 0) (hmn : m ≤ n) (z : ℤ_[ℓ]) :
    (z.toZModPow n).val • x = (z.toZModPow m).val • x := by
  have hcast : (((z.toZModPow n).val : ℕ) : ZMod (ℓ ^ m)) = z.toZModPow m := by
    rw [← ZMod.cast_eq_val (z.toZModPow n), PadicInt.cast_toZModPow m n hmn z]
  have h0 : (((((z.toZModPow n).val : ℤ) - ((z.toZModPow m).val : ℤ)) : ℤ) : ZMod (ℓ ^ m)) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hsub : ((z.toZModPow n).val : ℤ) • x - ((z.toZModPow m).val : ℤ) • x = 0 := by
    rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg, hk, mul_comm, mul_zsmul,
      natCast_zsmul, hm, smul_zero]
  simpa only [natCast_zsmul, sub_eq_zero] using hsub

/-- Canonical $\mathbb{Z}_\ell$-module wrapper for an additive subgroup of
$H^1(G, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j))$ over a compact group $G$. -/
@[ext] structure DivisibleH1SubgroupMod {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [CompactSpace G] {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ}
    (W : AddSubgroup (ContCohomology.H1 G (DivisiblePadicTateTwist χ j))) where
  /-- Underlying subgroup element. -/
  val : W

namespace DivisibleH1SubgroupMod

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ} {W : AddSubgroup (ContCohomology.H1 G (DivisiblePadicTateTwist χ j))}

private abbrev torExp (x : DivisibleH1SubgroupMod W) : ℕ :=
  Classical.choose (exists_pow_nsmul_divisibleH1 χ j x.val.1)

private theorem pow_torExp_nsmul (x : DivisibleH1SubgroupMod W) :
    (ℓ ^ torExp x) • x.val = 0 :=
  Subtype.ext (Classical.choose_spec (exists_pow_nsmul_divisibleH1 χ j x.val.1))

instance instAddCommGroup : AddCommGroup (DivisibleH1SubgroupMod W) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := DivisibleH1SubgroupMod.ext (add_assoc _ _ _)
  zero_add _ := DivisibleH1SubgroupMod.ext (zero_add _)
  add_zero _ := DivisibleH1SubgroupMod.ext (add_zero _)
  add_comm _ _ := DivisibleH1SubgroupMod.ext (add_comm _ _)
  neg_add_cancel _ := DivisibleH1SubgroupMod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := DivisibleH1SubgroupMod.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := DivisibleH1SubgroupMod.ext (zero_nsmul _)
  nsmul_succ _ _ := DivisibleH1SubgroupMod.ext (succ_nsmul _ _)
  zsmul_zero' _ := DivisibleH1SubgroupMod.ext (zero_zsmul _)
  zsmul_succ' n x := DivisibleH1SubgroupMod.ext <| by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n x := DivisibleH1SubgroupMod.ext (negSucc_zsmul x.val n)

instance instSMulPadicInt : SMul ℤ_[ℓ] (DivisibleH1SubgroupMod W) where
  smul z x := ⟨(z.toZModPow (Classical.choose (exists_pow_nsmul_divisibleH1 χ j x.val.1))).val •
    x.val⟩

private theorem smul_eq_toZModPow {m : ℕ} (z : ℤ_[ℓ]) (x : DivisibleH1SubgroupMod W)
    (hm : (ℓ ^ m) • x.val = 0) :
    (z • x).val = (z.toZModPow m).val • x.val := by
  have h1 := padicTorsion_nsmul_eq (pow_torExp_nsmul x) (le_max_left (torExp x) m) z
  have h2 := padicTorsion_nsmul_eq hm (le_max_right (torExp x) m) z
  exact h1.symm.trans h2

instance instModulePadicInt : Module ℤ_[ℓ] (DivisibleH1SubgroupMod W) where
  one_smul x := DivisibleH1SubgroupMod.ext <| by
    have h1 := smul_eq_toZModPow 1 x (pow_torExp_nsmul x)
    have hmod : ((1 : ℤ_[ℓ]).toZModPow (torExp x)).val • x.val = 1 • x.val := by
      rw [map_one]
      have hdiv : ∀ a : ℕ, a • x.val = (a % ℓ ^ torExp x) • x.val := fun a ↦ by
        conv_lhs => rw [← Nat.div_add_mod a (ℓ ^ torExp x)]
        rw [add_nsmul, mul_nsmul, pow_torExp_nsmul, nsmul_zero, zero_add]
      rw [ZMod.val_one_eq_one_mod, ← hdiv 1]
    rw [h1, hmod, one_nsmul]
  mul_smul a b x := DivisibleH1SubgroupMod.ext <| by
    let m := torExp x
    have hbx : (ℓ ^ m) • (b • x).val = 0 := by
      rw [smul_eq_toZModPow b x (pow_torExp_nsmul x), ← mul_nsmul', mul_comm, mul_nsmul',
        pow_torExp_nsmul, nsmul_zero]
    rw [smul_eq_toZModPow (a * b) x (pow_torExp_nsmul x), smul_eq_toZModPow a (b • x) hbx,
      smul_eq_toZModPow b x (pow_torExp_nsmul x), ← mul_nsmul', map_mul, ZMod.val_mul]
    conv_rhs => rw [← Nat.div_add_mod ((a.toZModPow m).val * (b.toZModPow m).val) (ℓ ^ m)]
    rw [add_nsmul, mul_nsmul, pow_torExp_nsmul, nsmul_zero, zero_add]
  smul_zero z := DivisibleH1SubgroupMod.ext <| by
    have h0 : (ℓ ^ 0) • (0 : DivisibleH1SubgroupMod W).val = 0 := nsmul_zero _
    rw [smul_eq_toZModPow z 0 h0, show (0 : DivisibleH1SubgroupMod W).val = 0 from rfl, nsmul_zero]
  smul_add z x y := DivisibleH1SubgroupMod.ext <| by
    let m := max (torExp x) (torExp y)
    have hx : (ℓ ^ m) • x.val = 0 := by
      dsimp only [m]
      rw [← Nat.sub_add_cancel (le_max_left (torExp x) (torExp y)), pow_add, mul_nsmul',
        pow_torExp_nsmul, nsmul_zero]
    have hy : (ℓ ^ m) • y.val = 0 := by
      dsimp only [m]
      rw [← Nat.sub_add_cancel (le_max_right (torExp x) (torExp y)), pow_add, mul_nsmul',
        pow_torExp_nsmul, nsmul_zero]
    have hxy : (ℓ ^ m) • (x + y).val = 0 := by
      change (ℓ ^ m) • (x.val + y.val) = 0; rw [nsmul_add, hx, hy, add_zero]
    change (z • (x + y)).val = (z • x).val + (z • y).val
    rw [smul_eq_toZModPow z (x + y) hxy, smul_eq_toZModPow z x hx, smul_eq_toZModPow z y hy]
    exact nsmul_add x.val y.val _
  add_smul a b x := DivisibleH1SubgroupMod.ext <| by
    let m := torExp x
    change ((a + b) • x).val = (a • x).val + (b • x).val
    rw [smul_eq_toZModPow (a + b) x (pow_torExp_nsmul x),
      smul_eq_toZModPow a x (pow_torExp_nsmul x), smul_eq_toZModPow b x (pow_torExp_nsmul x),
      ← add_nsmul, map_add, ZMod.val_add]
    conv_rhs => rw [← Nat.div_add_mod ((a.toZModPow m).val + (b.toZModPow m).val) (ℓ ^ m)]
    rw [add_nsmul, mul_nsmul, pow_torExp_nsmul, nsmul_zero, zero_add]
  zero_smul x := DivisibleH1SubgroupMod.ext <| by
    change (0 • x).val = 0
    rw [smul_eq_toZModPow 0 x (pow_torExp_nsmul x), map_zero, ZMod.val_zero, zero_nsmul]

/-- Canonical additive equivalence `DivisibleH1SubgroupMod W ≃+ W`. -/
@[expose]
def toAddEquiv : DivisibleH1SubgroupMod W ≃+ W where
  toFun := DivisibleH1SubgroupMod.val
  invFun := DivisibleH1SubgroupMod.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- Evaluation formula for `DivisibleH1SubgroupMod.toAddEquiv`. -/
@[simp]
theorem toAddEquiv_apply (x : DivisibleH1SubgroupMod W) :
    (toAddEquiv x : W) = x.val :=
  rfl

/-- Any additive equivalence between compact-group divisible $H^1$ subgroups is automatically
$\mathbb{Z}_\ell$-linear. -/
@[expose]
def linearEquivOfAddEquiv {G' : Type u} [Group G'] [TopologicalSpace G'] [CompactSpace G']
    {χ' : G' →ₜ* ℤ_[ℓ]ˣ} {j' : ℤ}
    {W' : AddSubgroup (ContCohomology.H1 G' (DivisiblePadicTateTwist χ' j'))}
    (e : W ≃+ W') :
    DivisibleH1SubgroupMod W ≃ₗ[ℤ_[ℓ]] DivisibleH1SubgroupMod W' where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := DivisibleH1SubgroupMod.ext (e.symm_apply_apply x.val)
  right_inv y := DivisibleH1SubgroupMod.ext (e.apply_symm_apply y.val)
  map_add' x y := DivisibleH1SubgroupMod.ext (e.map_add x.val y.val)
  map_smul' z x := DivisibleH1SubgroupMod.ext <| by
    have hmx : (ℓ ^ torExp x) • (e x.val) = 0 := by
      have hm1 : e ((ℓ ^ torExp x) • x.val) = (ℓ ^ torExp x) • e x.val :=
        AddMonoidHom.map_nsmul e.toAddMonoidHom (ℓ ^ torExp x) x.val
      rw [← hm1, pow_torExp_nsmul, e.map_zero]
    change e (z • x).val = (z • (⟨e x.val⟩ : DivisibleH1SubgroupMod W')).val
    rw [smul_eq_toZModPow z x (pow_torExp_nsmul x), smul_eq_toZModPow z ⟨e x.val⟩ hmx]
    exact AddMonoidHom.map_nsmul e.toAddMonoidHom (z.toZModPow (torExp x)).val x.val

/-- Evaluation formula for `DivisibleH1SubgroupMod.linearEquivOfAddEquiv`. -/
@[simp]
theorem linearEquivOfAddEquiv_apply {G' : Type u} [Group G'] [TopologicalSpace G']
    [CompactSpace G'] {χ' : G' →ₜ* ℤ_[ℓ]ˣ} {j' : ℤ}
    {W' : AddSubgroup (ContCohomology.H1 G' (DivisiblePadicTateTwist χ' j'))}
    (e : W ≃+ W') (x : DivisibleH1SubgroupMod W) :
    linearEquivOfAddEquiv e x = ⟨e x.val⟩ :=
  rfl

end DivisibleH1SubgroupMod

/-- Canonical $\mathbb{Z}_\ell$-module carrier for
$\Sha^1(\mathcal{O}_{F, S}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j))$. -/
abbrev OutsideShaPadicMod (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) (j : ℤ) : Type u :=
  DivisibleH1SubgroupMod (unramifiedOutsideTateShafarevich ℓ F S hSℓ j)


/-- Canonical $\mathbb{Z}_\ell$-linear $S$-enlargement isomorphism on `OutsideShaPadicMod`
($j \ne 0$). -/
def outsideShaEnlargeLinearEquiv (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂)
    {j : ℤ} (hj : j ≠ 0) :
    OutsideShaPadicMod ℓ F S₁ hS₁ℓ j ≃ₗ[ℤ_[ℓ]] OutsideShaPadicMod ℓ F S₂ (hS₁ℓ.trans hS) j :=
  DivisibleH1SubgroupMod.linearEquivOfAddEquiv (outsideShaEnlargeAddEquiv ℓ F hS₁ℓ hS hj)

/-- Exact $\mathbb{Z}_\ell$-length invariance of `OutsideShaPadicMod` under enlarging
$S_1 \subseteq S_2$ for any nonzero twist $j \ne 0$. -/
theorem length_outsideSha_enlarge_eq (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂)
    {j : ℤ} (hj : j ≠ 0) :
    Module.length ℤ_[ℓ] (OutsideShaPadicMod ℓ F S₁ hS₁ℓ j) =
      Module.length ℤ_[ℓ] (OutsideShaPadicMod ℓ F S₂ (hS₁ℓ.trans hS) j) :=
  (outsideShaEnlargeLinearEquiv ℓ F hS₁ℓ hS hj).length_eq


/-- **Uniform Mod-$\ell^\nu$ Cardinality Bound and Dual Finiteness from Finite $H^2$**:
for any odd prime $\ell \ne 2$, number field $F : \mathrm{Type}$, finite $S \supseteq S_\ell(F)$,
and weight $r \ge 2$, finiteness of $H^2(G_{F, S}, \mathbb{Z}_\ell(r))$ implies:
1. finiteness of $\Sha^1(\mathcal{O}_{F, S}, \mathbb{Q}_\ell/\mathbb{Z}_\ell(1 - r))$ and its
   $\mathbb{Z}_\ell$-length;
2. the uniform-in-$\nu$ bound $\#\Sha^1(\mathcal{O}_{F, S}, (\mathbb{Z}/\ell^\nu)(1 - r)) \le
   \# H^2(G_{F, S}, \mathbb{Z}_\ell(r))$ for every $\nu \in \mathbb{N}$. -/
theorem uniform_modSha_card_le_of_finite_h2 {ℓ r : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hr : 2 ≤ r)
    (F : Type) [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (hfin_h2 : Finite (ContCohomology.H2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) (r : ℤ)))) :
    Finite (unramifiedOutsideTateShafarevich ℓ F S hSℓ (1 - (r : ℤ))) ∧
      Module.length ℤ_[ℓ] (OutsideShaPadicMod ℓ F S hSℓ (1 - (r : ℤ))) ≠ ⊤ ∧
      ∀ ν : ℕ, Nat.card (unramifiedOutsideModTateShafarevich ℓ F S hSℓ ν (1 - (r : ℤ))) ≤
        Nat.card (ContCohomology.H2 (unramifiedOutsideGaloisGroup F S)
          (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) (r : ℤ))) := by
  have hfin_sha : Finite (unramifiedOutsideTateShafarevich ℓ F S hSℓ (1 - (r : ℤ))) :=
    finite_unramifiedOutsideTateShafarevich_of_finite_h2 hℓ2 hSfin hSℓ
      (by exact_mod_cast hr) hfin_h2
  have _ : Finite (OutsideShaPadicMod ℓ F S hSℓ (1 - (r : ℤ))) :=
    Finite.of_equiv _ DivisibleH1SubgroupMod.toAddEquiv.symm.toEquiv
  have _ : IsArtinian ℤ_[ℓ] (OutsideShaPadicMod ℓ F S hSℓ (1 - (r : ℤ))) := inferInstance
  have _ : IsNoetherian ℤ_[ℓ] (OutsideShaPadicMod ℓ F S hSℓ (1 - (r : ℤ))) :=
    isNoetherian_iff.mpr inferInstance
  have _ : Finite (ContCohomology.H2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) (r : ℤ))) := hfin_h2
  refine ⟨hfin_sha, Module.length_ne_top, fun ν ↦ ?_⟩
  exact (card_modSha_le hℓ2 F hSfin hSℓ ν (r : ℤ)).trans
    (Nat.card_le_card_of_surjective _ (surjective_toModHom_h2_padicTateTwist hℓ2 F S hSℓ ν (r : ℤ)))

/-- **Unconditional Finiteness and Uniform Mod-$\ell^\nu$ Boundedness over $\mathbb{Q}$ for
$\ell \in \{3, 5\}$**: across all finite $S \supseteq S_\ell(\mathbb{Q})$ and all $r \ge 2$. -/
theorem finite_and_uniform_bound_rat_three_five {r : ℕ} (hr : 2 ≤ r) :
    (∀ {S : Set (HeightOneSpectrum (𝓞 ℚ))}, S.Finite → ∀ hS₃ : primesAboveSet ℚ 3 ⊆ S,
      Finite (unramifiedOutsideTateShafarevich 3 ℚ S hS₃ (1 - (r : ℤ))) ∧
        ∃ B : ℕ, ∀ ν : ℕ,
          Nat.card (unramifiedOutsideModTateShafarevich 3 ℚ S hS₃ ν (1 - (r : ℤ))) ≤ B) ∧
    (∀ {S : Set (HeightOneSpectrum (𝓞 ℚ))}, S.Finite → ∀ hS₅ : primesAboveSet ℚ 5 ⊆ S,
      Finite (unramifiedOutsideTateShafarevich 5 ℚ S hS₅ (1 - (r : ℤ))) ∧
        ∃ B : ℕ, ∀ ν : ℕ,
          Nat.card (unramifiedOutsideModTateShafarevich 5 ℚ S hS₅ ν (1 - (r : ℤ))) ≤ B) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨fun hSfin hS₃ ↦ ?_, fun hSfin hS₅ ↦ ?_⟩
  · have h := uniform_modSha_card_le_of_finite_h2 (ℓ := 3) (by omega) hr ℚ hSfin hS₃
      (ratThree_enlarge_finite hSfin hS₃ hr).1
    exact ⟨h.1, _, h.2.2⟩
  · have h := uniform_modSha_card_le_of_finite_h2 (ℓ := 5) (by omega) hr ℚ hSfin hS₅
      (ratFive_enlarge_finite hSfin hS₅ hr).1
    exact ⟨h.1, _, h.2.2⟩

end DivisibleFinitenessAndPadicLength

end PaperLib.NumberTheory.Iwasawa.AbelianTwistBound
