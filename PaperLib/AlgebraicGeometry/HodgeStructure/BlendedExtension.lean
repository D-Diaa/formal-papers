module

public import PaperLib.AlgebraicGeometry.HodgeStructure.IntermediateJacobian.Carlson
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Geometry.Hodge.Mixed.DeligneSplitting

import PaperLib.Geometry.Hodge.MixedNumber
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Geometry.Hodge.Mixed.Bigrading
import TauCeti.Geometry.Hodge.Mixed.Conjugation
import TauCeti.Geometry.Hodge.Mixed.Prod

/-!
# Blended Extensions of Mixed Hodge Structures, Monodromy Splittings, and Height Asymptotics

Domain-agnostic Layer 3 theory of blended extensions (biextensions) of mixed Hodge structures,
their Hain / Brosnan–Pearlstein heights, Brosnan–Pearlstein monodromy decompositions, continuous
logarithmic asymptotics on punctured disks, and explicit degenerating biextension families.

## Main declarations

* `TauCeti.Hodge.blendedInclusionHom`, `TauCeti.Hodge.blendedProjectionHom`,
  `TauCeti.Hodge.existsUnique_deligneZeroZero_lift`, `TauCeti.Hodge.blendedDeligneSection`,
  `TauCeti.Hodge.blendedDeligneSection_sub_conj_mem_WC`, `TauCeti.Hodge.blendedExtensionDefect`,
  `TauCeti.Hodge.blendedExtensionHeight`, `TauCeti.Hodge.blendedExtensionHeight_eq_of_hom`,
  `TauCeti.Hodge.blendedExtensionHeight_eq_of_mem_deligneSplitting`,
  `TauCeti.Hodge.blendedExtensionHeight_eq_two_mul_pi_mul_im`,
  `TauCeti.Hodge.blendedExtensionHeight_neg_inclusion`.
* `TauCeti.Hodge.IsBlendedMonodromySplitting`, `TauCeti.Hodge.exists_isBlendedMonodromySplitting`,
  `TauCeti.Hodge.exists_isBlendedMonodromySplitting_iff`,
  `TauCeti.Hodge.IsBlendedMonodromySplitting.monodromyDefect_eq`,
  `TauCeti.Hodge.IsBlendedMonodromySplitting.monodromyDefect_scalar_eq`,
  `TauCeti.Hodge.pow_sub_self_apply_eq_nsmul`, `TauCeti.Hodge.nilpotentLog`,
  `TauCeti.Hodge.nilpotentLog_apply_eq_sub`.
* `TauCeti.Hodge.HasContinuousLogAsymptotic`,
  `TauCeti.Hodge.hasContinuousLogAsymptotic_iff_tendsto`,
  `TauCeti.Hodge.HasContinuousLogAsymptotic.unique`,
  `TauCeti.Hodge.HasContinuousLogAsymptotic.comp_mul`,
  `TauCeti.Hodge.hasContinuousLogAsymptotic_comp_iff_of_hasStrictDerivAt`,
  `TauCeti.Hodge.hasContinuousLogAsymptotic_pow_iff`.
* `TauCeti.Hodge.kummerBiextension`, `TauCeti.Hodge.kummerBiextension_blendedExtensionHeight`,
  `TauCeti.Hodge.hasContinuousLogAsymptotic_kummerBiextension`,
  `TauCeti.Hodge.not_hasContinuousLogAsymptotic_kummerBiextension_of_ne`,
  `TauCeti.Hodge.rankFourRatBC`, `TauCeti.Hodge.rankFourComplexBC`,
  `TauCeti.Hodge.rankFourBiextension`, `TauCeti.Hodge.rankFourBiextension_blendedExtensionHeight`,
  `TauCeti.Hodge.degeneratingEllipticMonodromy`,
  `TauCeti.Hodge.isBlendedMonodromySplitting_degeneratingElliptic`,
  `TauCeti.Hodge.degeneratingEllipticBiextension`, `TauCeti.Hodge.degeneratingEllipticHeight`,
  `TauCeti.Hodge.tendsto_degeneratingEllipticHeight`,
  `TauCeti.Hodge.hasContinuousLogAsymptotic_degeneratingEllipticHeight`.
-/

public section
namespace TauCeti.Hodge
open IsBaseChange Filter
open scoped Topology
universe u v w u' v' w'

/-! ### 1. Blended extensions of mixed Hodge structures and Hain / Brosnan–Pearlstein height -/

section BlendedExtension
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
  [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
local notation "hℚ0" => IsBaseChange.linearMap ℤ ℚ
local notation "hℂ0" => isBaseChange_tateLatticeMap

private theorem piece_eq_bot_of_ne_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ω : Conjugation W} {m : ℤ} (hs : HodgeStructureOn W ω (2 * m)) (e : W ≃ₗ[ℂ] ℂ) {p : ℤ}
    (hp : p ≠ m) : hs.piece p = ⊥ := by
  have : FiniteDimensional ℂ W := Module.Finite.equiv e.symm
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (hs.piece p) (hs.piece (2 * m - p))
  rw [disjoint_iff.mp ((hs.piece_iSupIndep p).mono_right
    (le_iSup₂_of_le (2 * m - p) (by omega) le_rfl)), finrank_bot, add_zero] at h1
  have hsum : Module.finrank ℂ (hs.piece p) + Module.finrank ℂ (hs.piece (2 * m - p)) ≤ 1 :=
    h1 ▸ (Submodule.finrank_le _).trans_eq (by rw [e.finrank_eq, Module.finrank_self])
  have hsymm : Module.finrank ℂ (hs.piece (2 * m - p)) = Module.finrank ℂ (hs.piece p) := by
    simpa only [HodgeStructureOn.hodgeNumber_def] using (hs.hodgeNumber_symm p).symm
  exact Submodule.finrank_eq_zero.mp (by omega)

private theorem piece_eq_top_of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W}
    {m : ℤ} (hs : HodgeStructureOn W ω (2 * m)) (e : W ≃ₗ[ℂ] ℂ) : hs.piece m = ⊤ :=
  hs.iSup_piece_eq_top ▸ le_antisymm (le_iSup hs.piece m) (iSup_le fun p ↦ by
    by_cases hp : p = m; · rw [hp]
    · rw [piece_eq_bot_of_ne_equiv hs e hp]; exact bot_le)

private noncomputable def gradedZeroEquivComplex (mhs : MixedHodgeStructure hℚ hℂ)
    (pℚ : Vℚ →ₗ[ℚ] ℚ) (hp : Function.Surjective pℚ) (hWneg1 : mhs.WQ (-1) = LinearMap.ker pℚ)
    (hW0 : mhs.WQ 0 = ⊤) : weightGradedComplex mhs.WC 0 ≃ₗ[ℂ] ℂ := by
  let pℂ := rationalMapToComplex hℚ hℂ hℚ0 hℂ0 pℚ
  have hker : LinearMap.ker pℂ = mhs.WC (-1) := by
    rw [ker_rationalMapToComplex, ← hWneg1, MixedHodgeStructure.WC_def]
  have hsurj : Function.Surjective pℂ := LinearMap.range_eq_top.mp <| by
    rw [range_rationalMapToComplex, LinearMap.range_eq_top.mpr hp, rationalToComplexSubmodule_top]
  let f : mhs.WC 0 →ₗ[ℂ] ℂ := pℂ.comp (mhs.WC 0).subtype
  have hf : LinearMap.ker f = (mhs.WC (-1)).submoduleOf (mhs.WC 0) := by
    ext ⟨_, _⟩; simp [f, Submodule.submoduleOf, ← hker]
  exact (Submodule.quotEquivOfEq _ _ (by simpa using hf.symm)).trans
    (f.quotKerEquivOfSurjective fun c ↦ let ⟨x, hx⟩ := hsurj c
      ⟨⟨x, by rw [MixedHodgeStructure.WC_def, hW0, rationalToComplexSubmodule_top]; trivial⟩, hx⟩)

private theorem mem_deligneZeroZero_of_sub_conj {mhs : MixedHodgeStructure hℚ hℂ} {e : Vℂ}
    (heF : e ∈ mhs.F 0) (hW0 : mhs.WQ 0 = ⊤) (heW2 : e - latticeConj hℂ e ∈ mhs.WC (-2))
    (heFneg1 : e - latticeConj hℂ e ∈ mhs.conjF (-1)) : e ∈ mhs.deligneSplitting 0 0 := by
  have hW0C : ∀ v : Vℂ, v ∈ mhs.WC 0 := fun _ ↦ by
    rw [MixedHodgeStructure.WC_def, hW0, rationalToComplexSubmodule_top]; trivial
  rw [MixedHodgeStructure.mem_deligneSplitting_iff]; refine ⟨heF, hW0C e, ?_⟩
  rw [show e = latticeConj hℂ e + (e - latticeConj hℂ e) by abel]
  refine Submodule.add_mem_sup ⟨?_, by rw [add_zero]; exact hW0C _⟩
    (Submodule.mem_iSup_of_mem 0 ⟨by simpa using heFneg1, by simpa using heW2⟩)
  simpa only [SetLike.mem_coe, MixedHodgeStructure.mem_conjF_iff, latticeConj_apply_apply] using heF

section Projection
variable (mhs : MixedHodgeStructure hℚ hℂ) (pℚ : Vℚ →ₗ[ℚ] ℚ) (hp : Function.Surjective pℚ)
  (hWneg1 : mhs.WQ (-1) = LinearMap.ker pℚ) (hW0 : mhs.WQ 0 = ⊤)
include hp hWneg1 hW0

/-- The framing projection `pℚ : Vℚ →ₗ[ℚ] ℚ` induces a morphism `mhs → tateMixed 0`. -/
noncomputable def blendedProjectionHom : MixedHodgeStructure.Hom mhs (tateMixed 0) where
  toRatLinearMap := pℚ
  map_mem_WQ k x hx := by
    rw [tateMixed_WQ, mul_zero]; rcases lt_or_ge k 0 with hk | hk
    · rw [concentratedWeightFiltration_of_lt hk, Submodule.mem_bot]
      exact LinearMap.mem_ker.mp (hWneg1 ▸ mhs.WQ_monotone (by omega) hx)
    · rw [concentratedWeightFiltration_of_le hk]; exact Submodule.mem_top
  map_mem_F p x hx := by
    rw [tateMixed_F, tate_F, neg_zero]; split_ifs with hp0; · exact Submodule.mem_top
    have hbot : (mhs.complexGradedHodgeStructure 0).F p = ⊥ :=
      ((mhs.complexGradedHodgeStructure 0).F_eq_iSup_piece p).trans <| iSup_eq_bot.mpr fun _ ↦
        iSup_eq_bot.mpr fun _ ↦ piece_eq_bot_of_ne_equiv (m := 0) _
          (gradedZeroEquivComplex mhs pℚ hp hWneg1 hW0) (by omega)
    have hxW0 : x ∈ mhs.WC 0 := by
      rw [MixedHodgeStructure.WC_def, hW0, rationalToComplexSubmodule_top]; trivial
    have hmk := mhs.mk_mem_complexGradedHodgeStructure_F 0 p ⟨x, hxW0⟩ hx
    rw [hbot, Submodule.mem_bot] at hmk
    have hxW1 : x ∈ mhs.WC (-1) := by
      simpa using (weightGradedComplex_mk_eq_zero_iff mhs.WC 0 ⟨x, hxW0⟩).mp hmk
    rwa [Submodule.mem_bot, ← LinearMap.mem_ker, ker_rationalMapToComplex, ← hWneg1,
      ← MixedHodgeStructure.WC_def]

@[simp, grind =] theorem blendedProjectionHom_toRatLinearMap :
    (blendedProjectionHom mhs pℚ hp hWneg1 hW0).toRatLinearMap = pℚ := by rw [blendedProjectionHom]

/-- **Existence and uniqueness of the canonical Deligne `(0, 0)`-lift**: there is a unique
`e₀₀ ∈ mhs.deligneSplitting 0 0` mapping to `1 : ℂ` under the complexification of `pℚ`. -/
theorem existsUnique_deligneZeroZero_lift :
    ∃! e : Vℂ, e ∈ mhs.deligneSplitting 0 0 ∧ rationalMapToComplex hℚ hℂ hℚ0 hℂ0 pℚ e = 1 := by
  let pℂ := rationalMapToComplex hℚ hℂ hℚ0 hℂ0 pℚ
  have hker : LinearMap.ker pℂ = mhs.WC (-1) := by
    rw [ker_rationalMapToComplex, ← hWneg1, MixedHodgeStructure.WC_def]
  have hsurj : Function.Surjective pℂ := LinearMap.range_eq_top.mp <| by
    rw [range_rationalMapToComplex, LinearMap.range_eq_top.mpr hp, rationalToComplexSubmodule_top]
  have hW0C : mhs.WC 0 = ⊤ := by
    rw [MixedHodgeStructure.WC_def, hW0, rationalToComplexSubmodule_top]
  obtain ⟨v, hv⟩ := hsurj 1
  have htop := piece_eq_top_of_equiv (m := 0) (mhs.complexGradedHodgeStructure 0)
    (gradedZeroEquivComplex mhs pℚ hp hWneg1 hW0)
  obtain ⟨e, heI, heq⟩ : Submodule.Quotient.mk (⟨v, hW0C ▸ trivial⟩ : mhs.WC 0) ∈
      ((mhs.deligneSplitting 0 0).submoduleOf (mhs.WC 0)).map
        ((mhs.WC (0 + 0 - 1)).submoduleOf (mhs.WC 0)).mkQ := by
    simpa only [add_zero] using (mhs.map_deligneSplitting_eq_piece 0 0).symm ▸ (htop ▸ trivial)
  have hdiff : (e : Vℂ) - v ∈ mhs.WC (-1) := by
    simpa using (weightGradedComplex_mk_eq_mk_iff mhs.WC 0 e ⟨v, hW0C ▸ trivial⟩).mp heq
  have hep : pℂ e = 1 := (sub_eq_zero.mp (map_sub pℂ (e : Vℂ) v ▸
    LinearMap.mem_ker.mp (hker.symm ▸ hdiff))).trans hv
  refine ⟨e, ⟨heI, hep⟩, fun y ⟨hyI, hyp⟩ ↦ sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp
    ((mhs.deligneSplitting_disjoint_WC 0 0).le_bot ⟨Submodule.sub_mem _ hyI heI, ?_⟩))⟩
  rw [show (0 : ℤ) + 0 - 1 = -1 by rfl, ← hker, SetLike.mem_coe, LinearMap.mem_ker, map_sub,
    hyp, hep, sub_self]

/-- The canonical Deligne `(0, 0)`-section `e₀₀ ∈ mhs.deligneSplitting 0 0` lifting `1 : ℂ`. -/
noncomputable def blendedDeligneSection : Vℂ :=
  (existsUnique_deligneZeroZero_lift mhs pℚ hp hWneg1 hW0).choose

theorem blendedDeligneSection_mem_deligneSplitting :
    blendedDeligneSection mhs pℚ hp hWneg1 hW0 ∈ mhs.deligneSplitting 0 0 :=
  (existsUnique_deligneZeroZero_lift mhs pℚ hp hWneg1 hW0).choose_spec.1.1

@[simp] theorem blendedDeligneSection_map_proj :
    rationalMapToComplex hℚ hℂ hℚ0 hℂ0 pℚ (blendedDeligneSection mhs pℚ hp hWneg1 hW0) = 1 :=
  (existsUnique_deligneZeroZero_lift mhs pℚ hp hWneg1 hW0).choose_spec.1.2

/-- Uniqueness characterization of `blendedDeligneSection`. -/
theorem blendedDeligneSection_eq_of_mem {e : Vℂ} (heI : e ∈ mhs.deligneSplitting 0 0)
    (hep : rationalMapToComplex hℚ hℂ hℚ0 hℂ0 pℚ e = 1) :
    e = blendedDeligneSection mhs pℚ hp hWneg1 hW0 :=
  (existsUnique_deligneZeroZero_lift mhs pℚ hp hWneg1 hW0).choose_spec.2 e ⟨heI, hep⟩

/-- **Purity of the conjugation defect**: `e₀₀ - latticeConj hℂ e₀₀ ∈ mhs.WC (-2)`. -/
theorem blendedDeligneSection_sub_conj_mem_WC :
    blendedDeligneSection mhs pℚ hp hWneg1 hW0 -
      latticeConj hℂ (blendedDeligneSection mhs pℚ hp hWneg1 hW0) ∈ mhs.WC (-2) := by
  set e := blendedDeligneSection mhs pℚ hp hWneg1 hW0
  obtain ⟨y, hyI, hmod⟩ := mhs.exists_mem_deligneSplitting_smodEq_latticeConj 0 0
    (blendedDeligneSection_mem_deligneSplitting ..)
  have hsubW : latticeConj hℂ e - y ∈ mhs.WC (-2) := by
    simpa only [add_zero, zero_sub] using SModEq.sub_mem.mp hmod
  have hpdiff : rationalMapToComplex hℚ hℂ hℚ0 hℂ0 pℚ (latticeConj hℂ e - y) = 0 := by
    rw [← LinearMap.mem_ker, ker_rationalMapToComplex, ← hWneg1, ← MixedHodgeStructure.WC_def]
    exact mhs.WC_monotone (by omega : (-2 : ℤ) ≤ -1) hsubW
  have hpy : rationalMapToComplex hℚ hℂ hℚ0 hℂ0 pℚ y = 1 := by
    rw [map_sub, sub_eq_zero, rationalMapToComplex_commutes_conj] at hpdiff
    rw [← hpdiff, blendedDeligneSection_map_proj, latticeConj_tateLatticeMap, map_one]
  rw [blendedDeligneSection_eq_of_mem mhs pℚ hp hWneg1 hW0 hyI hpy] at hsubW
  simpa only [neg_sub] using Submodule.neg_mem _ hsubW
end Projection

/-- The framing inclusion `iℚ : ℚ →ₗ[ℚ] Vℚ` induces a morphism `tateMixed 1 → mhs`. -/
noncomputable def blendedInclusionHom (mhs : MixedHodgeStructure hℚ hℂ) (iℚ : ℚ →ₗ[ℚ] Vℚ)
    (hi : Function.Injective iℚ) (hWneg3 : mhs.WQ (-3) = ⊥)
    (hWneg2 : mhs.WQ (-2) = LinearMap.range iℚ) : MixedHodgeStructure.Hom (tateMixed 1) mhs where
  toRatLinearMap := iℚ
  map_mem_WQ k q hq := by
    rw [tateMixed_WQ, show -2 * (1 : ℤ) = -2 by rfl] at hq; rcases lt_or_ge k (-2) with hk | hk
    · rw [concentratedWeightFiltration_of_lt hk, Submodule.mem_bot] at hq; subst hq; simp
    · exact mhs.WQ_monotone hk (hWneg2 ▸ LinearMap.mem_range_self iℚ q)
  map_mem_F p z hz := by
    rw [tateMixed_F, tate_F] at hz; split_ifs at hz with hp1
    · let iℂ := rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ
      have hinj : Function.Injective iℂ := LinearMap.ker_eq_bot.mp <| by
        rw [ker_rationalMapToComplex, LinearMap.ker_eq_bot.mpr hi, rationalToComplexSubmodule_bot]
      have hrange : LinearMap.range iℂ = mhs.WC (-2) := by
        rw [range_rationalMapToComplex, ← hWneg2, MixedHodgeStructure.WC_def]
      have hbot : (mhs.WC (-2 - 1)).submoduleOf (mhs.WC (-2)) = ⊥ := by
        ext ⟨_, _⟩; simp [Submodule.submoduleOf, show (-2 : ℤ) - 1 = -3 by rfl,
          MixedHodgeStructure.WC_def, hWneg3, rationalToComplexSubmodule_bot]
      have htop := piece_eq_top_of_equiv (m := -1) (mhs.complexGradedHodgeStructure (-2))
        ((Submodule.quotEquivOfEq _ _ hbot).trans ((Submodule.quotEquivOfEqBot ⊥ rfl).trans
          ((LinearEquiv.ofEq _ _ hrange.symm).trans (LinearEquiv.ofInjective iℂ hinj).symm)))
      obtain ⟨y, hyI, hyq⟩ : Submodule.Quotient.mk ⟨iℂ z, hrange ▸ LinearMap.mem_range_self _ z⟩ ∈
          ((mhs.deligneSplitting (-1) (-1)).submoduleOf (mhs.WC (-2))).map
            ((mhs.WC (-3)).submoduleOf (mhs.WC (-2))).mkQ := by
        simpa only [show (-1 : ℤ) + (-1) = -2 by rfl, show (-2 : ℤ) - 1 = -3 by rfl] using
          (mhs.map_deligneSplitting_eq_piece (-1) (-1)).symm ▸ (htop ▸ trivial)
      have hdiff : (y : Vℂ) - iℂ z ∈ mhs.WC (-3) := by
        simpa [show (-2 : ℤ) - 1 = -3 by rfl] using
          (weightGradedComplex_mk_eq_mk_iff mhs.WC (-2) y ⟨_, hrange ▸
            LinearMap.mem_range_self _ z⟩).mp hyq
      rw [MixedHodgeStructure.WC_def, hWneg3, rationalToComplexSubmodule_bot, Submodule.mem_bot,
        sub_eq_zero] at hdiff
      exact hdiff ▸ mhs.F_antitone hp1 (mhs.deligneSplitting_le_F (-1) (-1) hyI)
    · rw [Submodule.mem_bot] at hz; subst hz; simp

@[simp, grind =] theorem blendedInclusionHom_toRatLinearMap (mhs : MixedHodgeStructure hℚ hℂ)
    (iℚ : ℚ →ₗ[ℚ] Vℚ) (hi : Function.Injective iℚ) (hWneg3 : mhs.WQ (-3) = ⊥)
    (hWneg2 : mhs.WQ (-2) = LinearMap.range iℚ) :
    (blendedInclusionHom mhs iℚ hi hWneg3 hWneg2).toRatLinearMap = iℚ := by rw [blendedInclusionHom]

section Height
variable (mhs : MixedHodgeStructure hℚ hℂ) (iℚ : ℚ →ₗ[ℚ] Vℚ) (hi : Function.Injective iℚ)
  (pℚ : Vℚ →ₗ[ℚ] ℚ) (hp : Function.Surjective pℚ) (hWneg2 : mhs.WQ (-2) = LinearMap.range iℚ)
  (hWneg1 : mhs.WQ (-1) = LinearMap.ker pℚ) (hW0 : mhs.WQ 0 = ⊤)
include hi hp hWneg2 hWneg1 hW0

/-- Unique complex coordinate of `e₀₀ - latticeConj hℂ e₀₀` along the framing inclusion `iℚ`. -/
theorem existsUnique_blendedExtensionDefect :
    ∃! c : ℂ, rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ c =
        blendedDeligneSection mhs pℚ hp hWneg1 hW0 -
          latticeConj hℂ (blendedDeligneSection mhs pℚ hp hWneg1 hW0) := by
  have hinj : Function.Injective (rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ) :=
    LinearMap.ker_eq_bot.mp <| by
      rw [ker_rationalMapToComplex, LinearMap.ker_eq_bot.mpr hi, rationalToComplexSubmodule_bot]
  have hmem := blendedDeligneSection_sub_conj_mem_WC mhs pℚ hp hWneg1 hW0
  rw [MixedHodgeStructure.WC_def, hWneg2, ← range_rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ] at hmem
  obtain ⟨c, hc⟩ := hmem; exact ⟨c, hc, fun c' hc' ↦ hinj (hc'.trans hc.symm)⟩

/-- Unique complex coordinate `c : ℂ` along `iℂ` of `e₀₀ - latticeConj hℂ e₀₀`. -/
noncomputable def blendedExtensionDefect : ℂ :=
  (existsUnique_blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0).choose

theorem blendedExtensionDefect_spec :
    rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ
        (blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0) =
      blendedDeligneSection mhs pℚ hp hWneg1 hW0 -
        latticeConj hℂ (blendedDeligneSection mhs pℚ hp hWneg1 hW0) :=
  (existsUnique_blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0).choose_spec.1

theorem blendedExtensionDefect_eq_of_eq {c : ℂ}
    (hc : rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ c = blendedDeligneSection mhs pℚ hp hWneg1 hW0 -
        latticeConj hℂ (blendedDeligneSection mhs pℚ hp hWneg1 hW0)) :
    c = blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0 :=
  (existsUnique_blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0).choose_spec.2 c hc

/-- The conjugation defect coordinate `blendedExtensionDefect` is purely imaginary (`c.re = 0`). -/
@[simp] theorem blendedExtensionDefect_re :
    (blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0).re = 0 := by
  set c := blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0
  let iℂ := rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ
  have hinj : Function.Injective iℂ := LinearMap.ker_eq_bot.mp <| by
    rw [ker_rationalMapToComplex, LinearMap.ker_eq_bot.mpr hi, rationalToComplexSubmodule_bot]
  have hconj : iℂ (starRingEnd ℂ c) = iℂ (-c) := by
    calc iℂ (starRingEnd ℂ c) = latticeConj hℂ (iℂ c) := by
          rw [← latticeConj_tateLatticeMap, rationalMapToComplex_commutes_conj hℚ0 hℂ0 hℚ hℂ iℚ c]
      _ = -(iℂ c) := by rw [blendedExtensionDefect_spec, map_sub, latticeConj_apply_apply]; abel
      _ = iℂ (-c) := (map_neg iℂ c).symm
  have hre := congrArg Complex.re (hinj hconj); simp only [Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- **Hain / Brosnan–Pearlstein height** of a framed blended extension `mhs`, defined as
$\pi \cdot \mathrm{Im}(c)$ where $i_{\mathbb{C}}(c) = e_{0, 0} - \overline{e_{0, 0}}$. -/
noncomputable def blendedExtensionHeight : ℝ :=
  Real.pi * (blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0).im

theorem blendedExtensionHeight_def :
    blendedExtensionHeight mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0 =
      Real.pi * (blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0).im := by
  rw [blendedExtensionHeight]

/-- Explicit height from an explicit Deligne `(0, 0)`-lift `e` and defect coordinate `c`. -/
theorem blendedExtensionHeight_eq_of_mem_deligneSplitting {e : Vℂ}
    (heI : e ∈ mhs.deligneSplitting 0 0) (hep : rationalMapToComplex hℚ hℂ hℚ0 hℂ0 pℚ e = 1)
    {c : ℂ} (hc : rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ c = e - latticeConj hℂ e) :
    blendedExtensionHeight mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0 = Real.pi * c.im := by
  rw [blendedDeligneSection_eq_of_mem mhs pℚ hp hWneg1 hW0 heI hep] at hc
  rw [blendedExtensionHeight_def,
    ← blendedExtensionDefect_eq_of_eq mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0 hc]

/-- For a real lift `v` (`latticeConj hℂ v = v`) with `e = v + τ • iℂ 1 ∈ I^{0, 0}`,
the Hain / Brosnan–Pearlstein height equals `2 * Real.pi * τ.im`. -/
theorem blendedExtensionHeight_eq_two_mul_pi_mul_im {e v : Vℂ} {τ : ℂ}
    (heI : e ∈ mhs.deligneSplitting 0 0) (hep : rationalMapToComplex hℚ hℂ hℚ0 hℂ0 pℚ e = 1)
    (hv : latticeConj hℂ v = v) (hev : e = v + τ • rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ 1) :
    blendedExtensionHeight mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0 = 2 * Real.pi * τ.im := by
  let iℂ := rationalMapToComplex hℚ0 hℂ0 hℚ hℂ iℚ
  have hc : iℂ (τ - starRingEnd ℂ τ) = e - latticeConj hℂ e := by
    rw [hev, map_add, hv, map_smulₛₗ, show latticeConj hℂ (iℂ 1) = iℂ 1 by
      rw [← rationalMapToComplex_commutes_conj, latticeConj_tateLatticeMap, map_one]]
    rw [show iℂ (τ - starRingEnd ℂ τ) = (τ - starRingEnd ℂ τ) • iℂ 1 by
      rw [← map_smul, smul_eq_mul, mul_one], sub_smul]; abel
  rw [blendedExtensionHeight_eq_of_mem_deligneSplitting mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0
    heI hep hc, Complex.sub_im, Complex.conj_im]; ring

/-- **Sign flip under framing negation**: replacing `iℚ` by `-iℚ` negates
`blendedExtensionHeight`. -/
theorem blendedExtensionHeight_neg_inclusion (hi' : Function.Injective (-iℚ))
    (hW' : mhs.WQ (-2) = LinearMap.range (-iℚ)) :
    blendedExtensionHeight mhs (-iℚ) hi' pℚ hp hW' hWneg1 hW0 =
      -blendedExtensionHeight mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0 := by
  have hneg : rationalMapToComplex hℚ0 hℂ0 hℚ hℂ (-iℚ)
      (-blendedExtensionDefect mhs iℚ hi pℚ hp hWneg2 hWneg1 hW0) =
      blendedDeligneSection mhs pℚ hp hWneg1 hW0 -
        latticeConj hℂ (blendedDeligneSection mhs pℚ hp hWneg1 hW0) := by
    rw [rationalMapToComplex_neg, LinearMap.neg_apply, map_neg, neg_neg]
    exact blendedExtensionDefect_spec ..
  rw [blendedExtensionHeight_eq_of_mem_deligneSplitting mhs (-iℚ) hi' pℚ hp hW' hWneg1 hW0
    (blendedDeligneSection_mem_deligneSplitting ..) (blendedDeligneSection_map_proj ..) hneg,
    blendedExtensionHeight_def, Complex.neg_im, mul_neg]
end Height

/-- **Invariance under framed morphisms (and isomorphisms) of mixed Hodge structures**: any
`f : MixedHodgeStructure.Hom mhs₁ mhs₂` intertwining `iℚ` and `pℚ` preserves
`blendedExtensionHeight`. -/
theorem blendedExtensionHeight_eq_of_hom {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
    [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
    {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ} {h'ℚ : IsBaseChange ℚ ι'ℚ}
    {h'ℂ : IsBaseChange ℂ ι'ℂ} {mhs₁ : MixedHodgeStructure hℚ hℂ}
    {mhs₂ : MixedHodgeStructure h'ℚ h'ℂ} (iℚ₁ : ℚ →ₗ[ℚ] Vℚ) (hi₁ : Function.Injective iℚ₁)
    (pℚ₁ : Vℚ →ₗ[ℚ] ℚ) (hp₁ : Function.Surjective pℚ₁)
    (hWneg2₁ : mhs₁.WQ (-2) = LinearMap.range iℚ₁) (hWneg1₁ : mhs₁.WQ (-1) = LinearMap.ker pℚ₁)
    (hW0₁ : mhs₁.WQ 0 = ⊤) (iℚ₂ : ℚ →ₗ[ℚ] V'ℚ) (hi₂ : Function.Injective iℚ₂) (pℚ₂ : V'ℚ →ₗ[ℚ] ℚ)
    (hp₂ : Function.Surjective pℚ₂) (hWneg2₂ : mhs₂.WQ (-2) = LinearMap.range iℚ₂)
    (hWneg1₂ : mhs₂.WQ (-1) = LinearMap.ker pℚ₂) (hW0₂ : mhs₂.WQ 0 = ⊤)
    (f : MixedHodgeStructure.Hom mhs₁ mhs₂) (hfi : f.toRatLinearMap.comp iℚ₁ = iℚ₂)
    (hfp : pℚ₂.comp f.toRatLinearMap = pℚ₁) :
    blendedExtensionHeight mhs₁ iℚ₁ hi₁ pℚ₁ hp₁ hWneg2₁ hWneg1₁ hW0₁ =
      blendedExtensionHeight mhs₂ iℚ₂ hi₂ pℚ₂ hp₂ hWneg2₂ hWneg1₂ hW0₂ := by
  set e₁ := blendedDeligneSection mhs₁ pℚ₁ hp₁ hWneg1₁ hW0₁
  set c₁ := blendedExtensionDefect mhs₁ iℚ₁ hi₁ pℚ₁ hp₁ hWneg2₁ hWneg1₁ hW0₁
  have hfep : rationalMapToComplex h'ℚ h'ℂ hℚ0 hℂ0 pℚ₂ (f e₁) = 1 := by
    have hc := LinearMap.congr_fun
      (rationalMapToComplex_comp hℚ hℂ h'ℚ h'ℂ hℚ0 hℂ0 f.toRatLinearMap pℚ₂) e₁
    rw [hfp, LinearMap.comp_apply, ← f.toLinearMap_def] at hc
    rw [← hc]; exact blendedDeligneSection_map_proj ..
  have hfc : rationalMapToComplex hℚ0 hℂ0 h'ℚ h'ℂ iℚ₂ c₁ = f e₁ - latticeConj h'ℂ (f e₁) := by
    have hc := LinearMap.congr_fun
      (rationalMapToComplex_comp hℚ0 hℂ0 hℚ hℂ h'ℚ h'ℂ iℚ₁ f.toRatLinearMap) c₁
    rw [hfi, LinearMap.comp_apply, ← f.toLinearMap_def] at hc
    rw [hc, blendedExtensionDefect_spec, map_sub]
    change f e₁ - f (latticeConj hℂ e₁) = _; rw [f.commutes_conj]
  rw [blendedExtensionHeight_eq_of_mem_deligneSplitting mhs₂ iℚ₂ hi₂ pℚ₂ hp₂ hWneg2₂ hWneg1₂ hW0₂
    (f.map_mem_deligneSplitting 0 0 (blendedDeligneSection_mem_deligneSplitting ..)) hfep hfc,
    blendedExtensionHeight_def]
end BlendedExtension

/-! ### 2. Brosnan–Pearlstein monodromy decomposition -/

section MonodromySplitting
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Brosnan–Pearlstein monodromy splitting**: `(v₀, U)` decomposes `(V, i, p)` relative to
`T : Module.End K V` into $V = K v_0 \oplus U \oplus \mathrm{im}(i)$ with `(T - 1)`-stable `U`
and `T v₀ - v₀ ∈ range i`. -/
def IsBlendedMonodromySplitting (i : K →ₗ[K] V) (p : V →ₗ[K] K) (T : Module.End K V)
    (v₀ : V) (U : Submodule K V) : Prop :=
  U ⊔ LinearMap.range i = LinearMap.ker p ∧ Disjoint U (LinearMap.range i) ∧
    (∀ u ∈ U, T u - u ∈ U) ∧ T v₀ - v₀ ∈ LinearMap.range i ∧ p v₀ = 1

@[simp, grind =] theorem isBlendedMonodromySplitting_iff (i : K →ₗ[K] V) (p : V →ₗ[K] K)
    (T : Module.End K V) (v₀ : V) (U : Submodule K V) :
    IsBlendedMonodromySplitting i p T v₀ U ↔
      U ⊔ LinearMap.range i = LinearMap.ker p ∧ Disjoint U (LinearMap.range i) ∧
      (∀ u ∈ U, T u - u ∈ U) ∧ T v₀ - v₀ ∈ LinearMap.range i ∧ p v₀ = 1 := Iff.rfl

theorem IsBlendedMonodromySplitting.le_ker {i : K →ₗ[K] V} {p : V →ₗ[K] K} {T : Module.End K V}
    {v₀ : V} {U : Submodule K V} (h : IsBlendedMonodromySplitting i p T v₀ U) :
    U ≤ LinearMap.ker p := le_sup_left.trans_eq h.1

theorem IsBlendedMonodromySplitting.range_le_ker {i : K →ₗ[K] V} {p : V →ₗ[K] K}
    {T : Module.End K V} {v₀ : V} {U : Submodule K V}
    (h : IsBlendedMonodromySplitting i p T v₀ U) : LinearMap.range i ≤ LinearMap.ker p :=
  le_sup_right.trans_eq h.1

private theorem apply_range_sub_self_eq_zero {i : K →ₗ[K] V} {T : Module.End K V}
    (hTi : T (i 1) = i 1) {x : V} (hx : x ∈ LinearMap.range i) : T x - x = 0 := by
  obtain ⟨c, rfl⟩ := hx
  rw [show i c = c • i 1 by rw [← map_smul, smul_eq_mul, mul_one], map_smul, hTi, sub_self]

/-- **Existence criterion for a Brosnan–Pearlstein monodromy lift**: given a `(T - 1)`-stable
complement `U` of `range i` in `ker p` and `w₀` with `p w₀ = 1`, a monodromy lift `v₀` exists iff
`(T w₀ - w₀) - (T u - u) ∈ range i` for some `u ∈ U`. -/
theorem exists_isBlendedMonodromySplitting_iff {i : K →ₗ[K] V} {p : V →ₗ[K] K}
    {T : Module.End K V} {U : Submodule K V} {w₀ : V}
    (hTi : T (i 1) = i 1) (hUsup : U ⊔ LinearMap.range i = LinearMap.ker p)
    (hUdisj : Disjoint U (LinearMap.range i)) (hUstab : ∀ u ∈ U, T u - u ∈ U) (hw₀ : p w₀ = 1) :
    (∃ v₀, IsBlendedMonodromySplitting i p T v₀ U) ↔
      ∃ u ∈ U, (T w₀ - w₀) - (T u - u) ∈ LinearMap.range i := by
  refine ⟨fun ⟨v₀, _, _, _, hv₀T, hv₀p⟩ ↦ ?_, fun ⟨u, hu, hmem⟩ ↦ ⟨w₀ - u, hUsup, hUdisj, hUstab,
    by rwa [show T (w₀ - u) - (w₀ - u) = (T w₀ - w₀) - (T u - u) by rw [map_sub]; abel],
    by rw [map_sub, hw₀, LinearMap.mem_ker.mp ((le_sup_left.trans_eq hUsup) hu), sub_zero]⟩⟩
  obtain ⟨u, hu, r, hr, hur⟩ := Submodule.mem_sup.mp (hUsup.symm ▸
    (LinearMap.mem_ker.mpr (by rw [map_sub, hw₀, hv₀p, sub_self]) : w₀ - v₀ ∈ LinearMap.ker p))
  refine ⟨u, hu, ?_⟩
  have hdiff : (T w₀ - w₀) - (T u - u) = T v₀ - v₀ := by
    rw [show w₀ = v₀ + u + r by rw [eq_add_of_sub_eq hur.symm]; abel, map_add, map_add]
    calc (T v₀ + T u + T r - (v₀ + u + r)) - (T u - u) = (T v₀ - v₀) + (T r - r) := by abel
      _ = T v₀ - v₀ := by rw [apply_range_sub_self_eq_zero hTi hr, add_zero]
  exact hdiff ▸ hv₀T

/-- **Existence of a Brosnan–Pearlstein monodromy splitting** when the `U`-component of
`T w₀ - w₀` lies in the image of `(T - 1)` on `U`. -/
theorem exists_isBlendedMonodromySplitting {i : K →ₗ[K] V} {p : V →ₗ[K] K}
    {T : Module.End K V} {U : Submodule K V} {w₀ : V}
    (hTi : T (i 1) = i 1) (hUsup : U ⊔ LinearMap.range i = LinearMap.ker p)
    (hUdisj : Disjoint U (LinearMap.range i)) (hUstab : ∀ u ∈ U, T u - u ∈ U) (hw₀ : p w₀ = 1)
    (hsplit : ∃ u ∈ U, ∃ r ∈ LinearMap.range i, T w₀ - w₀ = (T u - u) + r) :
    ∃ v₀, IsBlendedMonodromySplitting i p T v₀ U := by
  rw [exists_isBlendedMonodromySplitting_iff hTi hUsup hUdisj hUstab hw₀]
  obtain ⟨u, hu, r, hr, heq⟩ := hsplit; exact ⟨u, hu, by rw [heq, add_sub_cancel_left]; exact hr⟩

/-- **Canonical invariance of the monodromy defect**: for any two Brosnan–Pearlstein splittings
`(v₀, U)` and `(v₀', U')`, we have `T v₀ - v₀ = T v₀' - v₀'`. -/
theorem IsBlendedMonodromySplitting.monodromyDefect_eq {i : K →ₗ[K] V} {p : V →ₗ[K] K}
    {T : Module.End K V} {v₀ v₀' : V} {U U' : Submodule K V}
    (hTi : T (i 1) = i 1) (h₁ : IsBlendedMonodromySplitting i p T v₀ U)
    (h₂ : IsBlendedMonodromySplitting i p T v₀' U') : T v₀ - v₀ = T v₀' - v₀' := by
  obtain ⟨u, hu, r, hr, hur⟩ := Submodule.mem_sup.mp (h₁.1.symm ▸ (LinearMap.mem_ker.mpr
    (by rw [map_sub, h₁.2.2.2.2, h₂.2.2.2.2, sub_self]) : v₀ - v₀' ∈ LinearMap.ker p))
  have hdiff : (T v₀ - v₀) - (T v₀' - v₀') = T u - u := by
    calc (T v₀ - v₀) - (T v₀' - v₀') = T (v₀ - v₀') - (v₀ - v₀') := by rw [map_sub]; abel
      _ = (T u - u) + (T r - r) := by rw [← hur, map_add]; abel
      _ = T u - u := by rw [apply_range_sub_self_eq_zero hTi hr, add_zero]
  exact sub_eq_zero.mp ((Submodule.mem_bot K).mp (h₁.2.1.le_bot
    ⟨hdiff ▸ h₁.2.2.1 u hu, Submodule.sub_mem _ h₁.2.2.2.1 h₂.2.2.2.1⟩))

/-- Scalar form of canonical invariance along an injective inclusion `i`. -/
theorem IsBlendedMonodromySplitting.monodromyDefect_scalar_eq {i : K →ₗ[K] V} {p : V →ₗ[K] K}
    {T : Module.End K V} {v₀ v₀' : V} {U U' : Submodule K V} {c c' : K}
    (hi : Function.Injective i) (hTi : T (i 1) = i 1)
    (h₁ : IsBlendedMonodromySplitting i p T v₀ U) (h₂ : IsBlendedMonodromySplitting i p T v₀' U')
    (hc : i c = T v₀ - v₀) (hc' : i c' = T v₀' - v₀') : c = c' :=
  hi (hc.trans ((h₁.monodromyDefect_eq hTi h₂).trans hc'.symm))

/-- **Power identity on a monodromy lift**: `(T ^ m) v₀ - v₀ = m • (T v₀ - v₀)` for all `m`. -/
theorem pow_sub_self_apply_eq_nsmul {i : K →ₗ[K] V} {T : Module.End K V} {v₀ : V}
    (hTi : T (i 1) = i 1) (hv₀ : T v₀ - v₀ ∈ LinearMap.range i) (m : ℕ) :
    (T ^ m) v₀ - v₀ = (m : K) • (T v₀ - v₀) := by
  have hTfix : T (T v₀ - v₀) = T v₀ - v₀ := sub_eq_zero.mp (apply_range_sub_self_eq_zero hTi hv₀)
  induction m with
  | zero => simp
  | succ m ih =>
    calc (T ^ (m + 1)) v₀ - v₀ = T (v₀ + (m : K) • (T v₀ - v₀)) - v₀ := by
          rw [pow_succ', mul_apply_eq_comp, eq_add_of_sub_eq' ih]
      _ = (T v₀ - v₀) + (m : K) • (T v₀ - v₀) := by rw [map_add, map_smul, hTfix]; abel
      _ = ((m + 1 : ℕ) : K) • (T v₀ - v₀) := by push_cast; rw [add_smul, one_smul, add_comm]

/-- Finite nilpotent logarithm truncation
$\sum_{k = 1}^{r} \frac{(-1)^{k - 1}}{k} (T - 1)^k$ of `T : Module.End K V`. -/
def nilpotentLog (T : Module.End K V) (r : ℕ) : Module.End K V :=
  ∑ k ∈ Finset.Icc 1 r, ((-1 : K) ^ (k - 1) / (k : K)) • (T - 1) ^ k

theorem nilpotentLog_def (T : Module.End K V) (r : ℕ) :
    nilpotentLog T r = ∑ k ∈ Finset.Icc 1 r, ((-1 : K) ^ (k - 1) / (k : K)) • (T - 1) ^ k := by
  rw [nilpotentLog]

theorem nilpotentLog_apply_of_mem_range {i : K →ₗ[K] V} {T : Module.End K V}
    (hTi : T (i 1) = i 1) (r : ℕ) {x : V} (hx : x ∈ LinearMap.range i) :
    nilpotentLog T r x = 0 := by
  have hD : (T - 1) x = 0 := by
    rw [LinearMap.sub_apply, one_apply_eq_self]; exact apply_range_sub_self_eq_zero hTi hx
  rw [nilpotentLog_def, LinearMap.sum_apply]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  rw [LinearMap.smul_apply, show k = (k - 1) + 1 by omega, pow_succ, mul_apply_eq_comp,
    hD, map_zero, smul_zero]

/-- **Logarithm identity on a monodromy lift**: for `1 ≤ r`, `nilpotentLog T r v₀ = T v₀ - v₀`. -/
theorem nilpotentLog_apply_eq_sub {i : K →ₗ[K] V} {T : Module.End K V} {v₀ : V}
    (hTi : T (i 1) = i 1) (hv₀ : T v₀ - v₀ ∈ LinearMap.range i) {r : ℕ} (hr : 1 ≤ r) :
    nilpotentLog T r v₀ = T v₀ - v₀ := by
  have hD2 : ((T - 1 : Module.End K V) ^ 2) v₀ = 0 := by
    rw [sq, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.sub_apply, one_apply_eq_self]; exact apply_range_sub_self_eq_zero hTi hv₀
  rw [nilpotentLog_def, LinearMap.sum_apply, Finset.sum_eq_single 1]
  · simp [LinearMap.sub_apply]
  · intro k hk hk1; have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [LinearMap.smul_apply, show k = (k - 2) + 2 by omega, pow_add, mul_apply_eq_comp,
      hD2, map_zero, smul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩) hnot

theorem IsBlendedMonodromySplitting.nilpotentLog_apply {i : K →ₗ[K] V} {p : V →ₗ[K] K}
    {T : Module.End K V} {v₀ : V} {U : Submodule K V}
    (hTi : T (i 1) = i 1) (h : IsBlendedMonodromySplitting i p T v₀ U) {r : ℕ} (hr : 1 ≤ r) :
    nilpotentLog T r v₀ = T v₀ - v₀ := nilpotentLog_apply_eq_sub hTi h.2.2.2.1 hr
end MonodromySplitting

/-! ### 3. Analytic logarithmic asymptotics on punctured disks -/

section LogAsymptotics

/-- `h : ℂ → ℝ` has **continuous logarithmic asymptotic** with slope `μ` at `0` if
`h t - μ * Real.log ‖t‖` agrees on a punctured ball `0 < ‖t‖ < r` with a function continuous
at `0`. -/
def HasContinuousLogAsymptotic (h : ℂ → ℝ) (μ : ℝ) : Prop :=
  ∃ g : ℂ → ℝ, ContinuousAt g 0 ∧ ∃ r > 0,
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < r → g t = h t - μ * Real.log ‖t‖

theorem hasContinuousLogAsymptotic_def (h : ℂ → ℝ) (μ : ℝ) :
    HasContinuousLogAsymptotic h μ ↔
      ∃ g : ℂ → ℝ, ContinuousAt g 0 ∧ ∃ r > 0,
        ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < r → g t = h t - μ * Real.log ‖t‖ := Iff.rfl

/-- `HasContinuousLogAsymptotic h μ` iff `h t - μ * Real.log ‖t‖` converges along
`nhdsWithin 0 {0}ᶜ`. -/
theorem hasContinuousLogAsymptotic_iff_tendsto (h : ℂ → ℝ) (μ : ℝ) :
    HasContinuousLogAsymptotic h μ ↔
      ∃ L : ℝ, Tendsto (fun t : ℂ ↦ h t - μ * Real.log ‖t‖) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  refine ⟨fun ⟨g, hg, r, hr, hgr⟩ ↦ ⟨g 0, (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩,
    fun ⟨L, hL⟩ ↦ ⟨fun t ↦ if t = 0 then L else h t - μ * Real.log ‖t‖, ?_, 1, one_pos,
      fun t ht0 _ ↦ by simp [norm_pos_iff.mp ht0]⟩⟩
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with t htr ht0
    exact hgr t (norm_pos_iff.mpr ht0) (by simpa [Metric.mem_ball, dist_zero_right] using htr)
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hL) ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    by_cases ht0 : t = 0; · subst ht0; simpa using hε
    · simpa [ht0] using hdist ht0 ht

theorem HasContinuousLogAsymptotic.congr_eventually {h₁ h₂ : ℂ → ℝ} {μ : ℝ}
    (h : HasContinuousLogAsymptotic h₁ μ) (heq : h₁ =ᶠ[nhdsWithin 0 {0}ᶜ] h₂) :
    HasContinuousLogAsymptotic h₂ μ := by
  rw [hasContinuousLogAsymptotic_iff_tendsto] at h ⊢
  obtain ⟨L, hL⟩ := h; exact ⟨L, hL.congr' (heq.mono fun t ht ↦ by simp [ht])⟩

/-- **Uniqueness of the logarithmic slope** for `HasContinuousLogAsymptotic`. -/
theorem HasContinuousLogAsymptotic.unique {h : ℂ → ℝ} {μ₁ μ₂ : ℝ}
    (h₁ : HasContinuousLogAsymptotic h μ₁) (h₂ : HasContinuousLogAsymptotic h μ₂) :
    μ₁ = μ₂ := by
  rw [hasContinuousLogAsymptotic_iff_tendsto] at h₁ h₂
  obtain ⟨L₁, hL₁⟩ := h₁; obtain ⟨L₂, hL₂⟩ := h₂
  have hdiff : Tendsto (fun t : ℂ ↦ (μ₂ - μ₁) * Real.log ‖t‖)
      (nhdsWithin 0 {0}ᶜ) (nhds (L₁ - L₂)) := by simpa [sub_mul] using hL₁.sub hL₂
  let seq : ℕ → ℂ := fun n ↦ ((Real.exp (-(n : ℝ)) : ℝ) : ℂ)
  have hseq : Tendsto seq atTop (nhdsWithin 0 {0}ᶜ) := tendsto_nhdsWithin_iff.mpr
    ⟨(Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)),
      Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)⟩
  have hcomp := hdiff.comp hseq
  have hval : ∀ n : ℕ, (μ₂ - μ₁) * Real.log ‖seq n‖ = (μ₁ - μ₂) * (n : ℝ) := fun n ↦ by
    simp only [seq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.log_exp]; ring
  simp only [Function.comp_def, hval] at hcomp; by_contra hne
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop (nhds ((μ₁ - μ₂)⁻¹ * (L₁ - L₂))) := by
    simpa [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using hcomp.const_mul (μ₁ - μ₂)⁻¹
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _ hnat

/-- Forward coordinate-change invariance along `q t = t * g t` with `ContinuousAt g 0`,
`g 0 ≠ 0`. -/
theorem HasContinuousLogAsymptotic.comp_mul {h : ℂ → ℝ} {μ : ℝ} {q g : ℂ → ℂ}
    (hh : HasContinuousLogAsymptotic h μ) (hq : ∀ t, q t = t * g t)
    (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) : HasContinuousLogAsymptotic (h ∘ q) μ := by
  rw [hasContinuousLogAsymptotic_iff_tendsto] at hh ⊢; obtain ⟨L, hL⟩ := hh
  have hg_ne : ∀ᶠ t in nhds (0 : ℂ), g t ≠ 0 := hg.eventually (isOpen_ne.mem_nhds hg0)
  have hq_tendsto : Tendsto q (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    have hqc : ContinuousAt q 0 := (funext hq : q = fun t ↦ t * g t) ▸ continuousAt_id.mul hg
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((by rw [hq, zero_mul] : q 0 = 0) ▸ hqc.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hg_ne, self_mem_nhdsWithin] with t hgt ht0
    exact (hq t).symm ▸ mul_ne_zero ht0 hgt
  have hlog_g : Tendsto (fun t : ℂ ↦ μ * Real.log ‖g t‖) (nhdsWithin 0 {0}ᶜ)
      (nhds (μ * Real.log ‖g 0‖)) :=
    (continuousAt_const.mul (hg.norm.log (norm_ne_zero_iff.mpr hg0))).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ⟨L + μ * Real.log ‖g 0‖, ((hL.comp hq_tendsto).add hlog_g).congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds hg_ne, self_mem_nhdsWithin] with t hgt ht0
  simp only [Function.comp_apply, hq t, norm_mul]
  rw [Real.log_mul (norm_ne_zero_iff.mpr ht0) (norm_ne_zero_iff.mpr hgt)]; ring

/-- **Holomorphic coordinate-change invariance**: if `q 0 = 0` and `HasStrictDerivAt q c 0` with
`c ≠ 0`, then `h` and `h ∘ q` have identical continuous logarithmic asymptotics at `0`. -/
theorem hasContinuousLogAsymptotic_comp_iff_of_hasStrictDerivAt {h : ℂ → ℝ} {μ : ℝ}
    {q : ℂ → ℂ} {c : ℂ} (hq0 : q 0 = 0) (hq : HasStrictDerivAt q c 0) (hc : c ≠ 0) :
    HasContinuousLogAsymptotic h μ ↔ HasContinuousLogAsymptotic (h ∘ q) μ := by
  have hfwd : ∀ (f : ℂ → ℝ) (φ : ℂ → ℂ) (a : ℂ), φ 0 = 0 → HasStrictDerivAt φ a 0 → a ≠ 0 →
      HasContinuousLogAsymptotic f μ → HasContinuousLogAsymptotic (f ∘ φ) μ := by
    intro f φ a hφ0 hφ ha hf; let g : ℂ → ℂ := fun t ↦ if t = 0 then a else φ t / t
    have hg_cont : ContinuousAt g 0 := by
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hφ.hasDerivAt
      simp only [hφ0, sub_zero, smul_eq_mul, inv_mul_eq_div] at hslope
      rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hdist⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hslope) ε hε
      exact ⟨δ, hδ, fun t ht ↦ by
        by_cases ht0 : t = 0; · subst ht0; simpa [g] using hε
        · simpa [g, ht0] using hdist ht0 ht⟩
    exact hf.comp_mul (fun t ↦ by by_cases ht : t = 0 <;> simp [g, ht, hφ0, mul_div_cancel₀])
      hg_cont (by simp [g, ha])
  refine ⟨hfwd h q c hq0 hq hc, fun hcomp ↦ ?_⟩
  let q' := hq.localInverse q c 0 hc
  have hq'0 : q' 0 = 0 := by
    simpa [q', hq0] using (hq.eventually_left_inverse (hf' := hc)).self_of_nhds
  have hright : ∀ᶠ w in nhds (0 : ℂ), q (q' w) = w := by
    simpa [q', hq0] using hq.eventually_right_inverse (hf' := hc)
  exact (hfwd (h ∘ q) q' c⁻¹ hq'0 (by simpa [q', hq0] using hq.to_localInverse (hf' := hc))
    (inv_ne_zero hc) hcomp).congr_eventually
    (Eventually.mono (nhdsWithin_le_nhds hright) fun w hw ↦ by simp [Function.comp_apply, hw])

/-- **$N$-fold branched cover scaling**: for `1 ≤ N`, `HasContinuousLogAsymptotic h μ` iff
`HasContinuousLogAsymptotic (fun z ↦ h (z ^ N)) ((N : ℝ) * μ)`. -/
theorem hasContinuousLogAsymptotic_pow_iff {h : ℂ → ℝ} {μ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    HasContinuousLogAsymptotic h μ ↔
      HasContinuousLogAsymptotic (fun z : ℂ ↦ h (z ^ N)) ((N : ℝ) * μ) := by
  have hN0 : N ≠ 0 := by omega
  rw [hasContinuousLogAsymptotic_iff_tendsto, hasContinuousLogAsymptotic_iff_tendsto]; constructor
  · rintro ⟨L, hL⟩
    have hpow : Tendsto (fun z : ℂ ↦ z ^ N) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨((zero_pow hN0 : (0 : ℂ) ^ N = 0) ▸
        (continuous_pow N).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with z hz; exact pow_ne_zero N hz⟩
    refine ⟨L, (hL.comp hpow).congr' (Eventually.of_forall fun z ↦ ?_)⟩
    simp only [Function.comp_apply, norm_pow, Real.log_pow]; ring
  · rintro ⟨L, hL⟩; refine ⟨L, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hdist⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hL) ε hε
    refine ⟨δ ^ N, pow_pos hδ N, fun t ht0 ht ↦ ?_⟩
    set z : ℂ := Complex.exp (Complex.log t / (N : ℂ))
    have hz_pow : z ^ N = t := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN0), Complex.exp_log ht0]
    have hz_norm : ‖z‖ < δ := by
      have hlt : ‖z‖ ^ N < δ ^ N := by rw [← norm_pow, hz_pow]; simpa [dist_zero_right] using ht
      by_contra hge; exact not_lt.mpr (pow_le_pow_left₀ hδ.le (not_lt.mp hge) N) hlt
    have harg : h t - μ * Real.log ‖t‖ = h (z ^ N) - (N : ℝ) * μ * Real.log ‖z‖ := by
      rw [hz_pow, show Real.log ‖t‖ = (N : ℝ) * Real.log ‖z‖ by rw [← hz_pow, norm_pow,
        Real.log_pow]]; ring
    simpa only [harg] using hdist (Complex.exp_ne_zero _) (by simpa [dist_zero_right] using hz_norm)
end LogAsymptotics

/-! ### 4. Explicit rank-2 Kummer and rank-4 degenerating elliptic curve biextensions -/

section ExplicitBiextensions
local notation "hℚ0" => IsBaseChange.linearMap ℤ ℚ
local notation "hℂ0" => isBaseChange_tateLatticeMap

private theorem log_div_two_pi_I_mul_im (N : ℕ) (t : ℂ) :
    (Complex.log t / (2 * Real.pi * Complex.I * (N : ℂ))).im =
      -Real.log ‖t‖ / (2 * Real.pi * (N : ℝ)) := by
  have hrew : Complex.log t / (2 * Real.pi * Complex.I * (N : ℂ)) =
      (Complex.log t * (-Complex.I)) * ((((2 * Real.pi * (N : ℝ))⁻¹ : ℝ) : ℂ)) := by
    have h1 : (2 : ℂ) * Real.pi * Complex.I * (N : ℂ) =
        Complex.I * ((2 * Real.pi * (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, div_eq_mul_inv, mul_inv, Complex.inv_I, Complex.ofReal_inv]; ring
  rw [hrew, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    neg_zero, mul_zero, add_zero, Complex.log_re]; ring

/-- Explicit **rank-2 Kummer biextension** on `ℤ × ℤ` with parameter `τ : ℂ`. -/
noncomputable def kummerBiextension (τ : ℂ) :
    MixedHodgeStructure
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ) hℚ0 hℚ0)
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap hℂ0 hℂ0) :=
  carlsonExtension hℚ0 hℂ0 (tate 1) (by decide) (-τ)

theorem kummerBiextension_def (τ : ℂ) :
    kummerBiextension τ = carlsonExtension hℚ0 hℂ0 (tate 1) (by decide) (-τ) := by
  rw [kummerBiextension]

theorem kummerBiextension_WQ_neg2 (τ : ℂ) :
    (kummerBiextension τ).WQ (-2) = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by
  rw [kummerBiextension_def, carlsonExtension_WQ,
    carlsonWeightFiltration_of_ge_of_neg (by omega) (by omega)]; ext ⟨_, _⟩; simp [eq_comm]

theorem kummerBiextension_WQ_neg1 (τ : ℂ) :
    (kummerBiextension τ).WQ (-1) = LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
  rw [kummerBiextension_def, carlsonExtension_WQ,
    carlsonWeightFiltration_of_ge_of_neg (by omega) (by omega)]; ext ⟨_, _⟩; simp

theorem kummerBiextension_WQ_zero (τ : ℂ) : (kummerBiextension τ).WQ 0 = ⊤ := by
  rw [kummerBiextension_def, carlsonExtension_WQ,
    carlsonWeightFiltration_of_nonneg (by omega) le_rfl]

/-- The Hain / Brosnan–Pearlstein height of `kummerBiextension τ` equals `2 * Real.pi * τ.im`. -/
@[simp] theorem kummerBiextension_blendedExtensionHeight (τ : ℂ) :
    blendedExtensionHeight (kummerBiextension τ) (LinearMap.inl ℚ ℚ ℚ) LinearMap.inl_injective
        (LinearMap.snd ℚ ℚ ℚ) (fun q ↦ ⟨(0, q), rfl⟩) (kummerBiextension_WQ_neg2 τ)
        (kummerBiextension_WQ_neg1 τ) (kummerBiextension_WQ_zero τ) = 2 * Real.pi * τ.im := by
  refine blendedExtensionHeight_eq_two_mul_pi_mul_im _ _ _ _ _ _ _ _ (e := (τ, 1)) (v := (0, 1))
    (mem_deligneZeroZero_of_sub_conj ?_ (kummerBiextension_WQ_zero τ) ?_ ?_)
    (by rw [rationalMapToComplex_snd hℚ0 hℂ0 hℚ0 hℂ0]; rfl)
    (by rw [latticeConj_prodMap hℂ0 hℂ0, latticeConj_tateLatticeMap, latticeConj_tateLatticeMap,
      map_zero, map_one]) (by rw [rationalMapToComplex_inl hℚ0 hℂ0 hℚ0 hℂ0]; ext <;> simp)
  · rw [kummerBiextension_def, carlsonExtension_F, mem_carlsonHodgeFiltration_iff]
    exact ⟨0, Submodule.zero_mem _, 1, by simp [tate_F], by simp⟩
  · rw [MixedHodgeStructure.WC_def, kummerBiextension_WQ_neg2,
      ← range_rationalMapToComplex hℚ0 hℂ0 _ _ (LinearMap.inl ℚ ℚ ℚ),
      rationalMapToComplex_inl hℚ0 hℂ0 hℚ0 hℂ0]
    exact ⟨τ - starRingEnd ℂ τ, by simp [latticeConj_prodMap hℂ0 hℂ0, latticeConj_tateLatticeMap]⟩
  · rw [MixedHodgeStructure.mem_conjF_iff, kummerBiextension_def, carlsonExtension_F,
      mem_carlsonHodgeFiltration_iff]
    exact ⟨starRingEnd ℂ (τ - starRingEnd ℂ τ), by simp [tate_F], 0, Submodule.zero_mem _,
      by simp [latticeConj_prodMap hℂ0 hℂ0, latticeConj_tateLatticeMap]⟩

/-- Degenerating Kummer period parameter $\tau(t) = c_\infty + \frac{\log t}{2 \pi i N} \lambda$. -/
noncomputable def kummerDegeneratingParam (cInf : ℂ) (lam : ℚ) (N : ℕ) (t : ℂ) : ℂ :=
  cInf + (Complex.log t / (2 * Real.pi * Complex.I * (N : ℂ))) * (lam : ℂ)

/-- Single-valuedness and exact logarithmic formula for the degenerating Kummer height. -/
theorem kummerBiextension_height_degenerating (cInf : ℂ) (lam : ℚ) {N : ℕ} (hN : 1 ≤ N) (t : ℂ) :
    blendedExtensionHeight (kummerBiextension (kummerDegeneratingParam cInf lam N t))
        (LinearMap.inl ℚ ℚ ℚ) LinearMap.inl_injective (LinearMap.snd ℚ ℚ ℚ)
        (fun q ↦ ⟨(0, q), rfl⟩) (kummerBiextension_WQ_neg2 _) (kummerBiextension_WQ_neg1 _)
        (kummerBiextension_WQ_zero _) =
      2 * Real.pi * cInf.im - ((lam : ℝ) / (N : ℝ)) * Real.log ‖t‖ := by
  have hpi := Real.pi_ne_zero; have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kummerBiextension_blendedExtensionHeight, kummerDegeneratingParam, Complex.add_im,
    show (lam : ℂ) = ((lam : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add, log_div_two_pi_I_mul_im N t]; field_simp [hpi, hN']; ring

/-- The degenerating rank-2 Kummer biextension height satisfies `HasContinuousLogAsymptotic` with
slope `-(lam : ℝ) / (N : ℝ)`. -/
theorem hasContinuousLogAsymptotic_kummerBiextension (cInf : ℂ) (lam : ℚ) {N : ℕ} (hN : 1 ≤ N) :
    HasContinuousLogAsymptotic (fun t : ℂ ↦ blendedExtensionHeight
      (kummerBiextension (kummerDegeneratingParam cInf lam N t)) (LinearMap.inl ℚ ℚ ℚ)
      LinearMap.inl_injective (LinearMap.snd ℚ ℚ ℚ) (fun q ↦ ⟨(0, q), rfl⟩)
      (kummerBiextension_WQ_neg2 _) (kummerBiextension_WQ_neg1 _) (kummerBiextension_WQ_zero _))
      (-(lam : ℝ) / (N : ℝ)) :=
  ⟨fun _ ↦ 2 * Real.pi * cInf.im, continuousAt_const, 1, one_pos, fun t _ _ ↦ by
    dsimp only; rw [kummerBiextension_height_degenerating cInf lam hN t]; ring⟩

/-- Negative witness: `kummerBiextension` fails `HasContinuousLogAsymptotic` for any slope
`μ' ≠ -(lam : ℝ) / (N : ℝ)`. -/
theorem not_hasContinuousLogAsymptotic_kummerBiextension_of_ne (cInf : ℂ) (lam : ℚ) {N : ℕ}
    (hN : 1 ≤ N) {μ' : ℝ} (hμ : μ' ≠ -(lam : ℝ) / (N : ℝ)) :
    ¬ HasContinuousLogAsymptotic (fun t : ℂ ↦ blendedExtensionHeight
      (kummerBiextension (kummerDegeneratingParam cInf lam N t)) (LinearMap.inl ℚ ℚ ℚ)
      LinearMap.inl_injective (LinearMap.snd ℚ ℚ ℚ) (fun q ↦ ⟨(0, q), rfl⟩)
      (kummerBiextension_WQ_neg2 _) (kummerBiextension_WQ_neg1 _) (kummerBiextension_WQ_zero _))
      μ' :=
  fun h ↦ hμ (h.unique (hasContinuousLogAsymptotic_kummerBiextension cInf lam hN))

private theorem rankTwoRatBC : IsBaseChange ℚ
    ((Algebra.linearMap ℤ ℚ).prodMap (Algebra.linearMap ℤ ℚ)) := IsBaseChange.prodMap _ _ hℚ0 hℚ0

private theorem rankTwoComplexBC : IsBaseChange ℂ (tateLatticeMap.prodMap tateLatticeMap) :=
  IsBaseChange.prodMap _ _ hℂ0 hℂ0

/-- Rational base-change proof for `ℤ × (ℤ × ℤ) × ℤ → ℚ × (ℚ × ℚ) × ℚ`. -/
theorem rankFourRatBC : IsBaseChange ℚ ((Algebra.linearMap ℤ ℚ).prodMap
    (((Algebra.linearMap ℤ ℚ).prodMap (Algebra.linearMap ℤ ℚ)).prodMap (Algebra.linearMap ℤ ℚ))) :=
  IsBaseChange.prodMap _ _ hℚ0 (IsBaseChange.prodMap _ _ rankTwoRatBC hℚ0)

/-- Complex base-change proof for `ℤ × (ℤ × ℤ) × ℤ → ℂ × (ℂ × ℂ) × ℂ`. -/
theorem rankFourComplexBC : IsBaseChange ℂ
    (tateLatticeMap.prodMap ((tateLatticeMap.prodMap tateLatticeMap).prodMap tateLatticeMap)) :=
  IsBaseChange.prodMap _ _ hℂ0 (IsBaseChange.prodMap _ _ rankTwoComplexBC hℂ0)

/-- Framing inclusion `ℚ →ₗ[ℚ] ℚ × (ℚ × ℚ) × ℚ` sending `q ↦ (q, (0, 0), 0)`. -/
def rankFourIncl : ℚ →ₗ[ℚ] ℚ × (ℚ × ℚ) × ℚ := LinearMap.inl ℚ ℚ ((ℚ × ℚ) × ℚ)

/-- Framing projection `ℚ × (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ` sending `(x, (y₁, y₂), z) ↦ z`. -/
def rankFourProj : ℚ × (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ :=
  (LinearMap.snd ℚ (ℚ × ℚ) ℚ).comp (LinearMap.snd ℚ ℚ ((ℚ × ℚ) × ℚ))

@[simp, grind =] theorem rankFourIncl_apply (q : ℚ) : rankFourIncl q = (q, (0, 0), 0) := by
  rw [rankFourIncl]; rfl

@[simp, grind =] theorem rankFourProj_apply (x : ℚ × (ℚ × ℚ) × ℚ) : rankFourProj x = x.2.2 := by
  rw [rankFourProj]; rfl

theorem rankFourIncl_injective : Function.Injective rankFourIncl := by
  rw [rankFourIncl]; exact LinearMap.inl_injective

theorem rankFourProj_surjective : Function.Surjective rankFourProj :=
  fun q ↦ ⟨(0, (0, 0), q), by simp⟩

private noncomputable def ellipticWeightNegOne (τ_E : ℂ) (hτ : τ_E.im ≠ 0) :
    HodgeStructure rankTwoComplexBC (-1) where
  F p := if p ≤ -1 then ⊤ else if p ≤ 0 then Submodule.span ℂ {(1, τ_E)} else ⊥
  F_antitone p q hpq := by
    dsimp only; split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  F_top := ⟨-1, by simp⟩
  opposed p := by
    have hconj : (Submodule.span ℂ {((1 : ℂ), τ_E)}).map (latticeConj rankTwoComplexBC) =
        Submodule.span ℂ {((1 : ℂ), starRingEnd ℂ τ_E)} := by
      rw [Submodule.map_span, Set.image_singleton, latticeConj_prodMap hℂ0 hℂ0,
        latticeConj_tateLatticeMap, latticeConj_tateLatticeMap, map_one]
    have hne : τ_E - starRingEnd ℂ τ_E ≠ 0 := fun h ↦ hτ <| by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him; linarith
    by_cases hp1 : p ≤ -1
    · simp only [hp1, show ¬ (-1 + 1 - p ≤ -1) by omega, show ¬ (-1 + 1 - p ≤ 0) by omega,
        ↓reduceIte, Submodule.map_bot]; exact isCompl_top_bot
    · by_cases hp0 : p ≤ 0
      · obtain rfl : p = 0 := by omega
        simp only [show ¬ ((0 : ℤ) ≤ -1) by omega, le_refl, ↓reduceIte,
          show (-1 : ℤ) + 1 - 0 = 0 by rfl, latticeConjugation_toLinearMap, hconj]
        refine ⟨disjoint_iff.mpr (le_bot_iff.mp fun x ⟨hx1, hx2⟩ ↦ ?_),
          codisjoint_iff.mpr (top_unique fun ⟨a, b⟩ _ ↦ ?_)⟩
        · obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hx1
          obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hx2
          obtain rfl : c₁ = c₂ := by simpa using congrArg Prod.fst (hc₁.trans hc₂.symm)
          have h2 : c₁ * (τ_E - starRingEnd ℂ τ_E) = 0 := by
            rw [mul_sub, sub_eq_zero]; simpa using congrArg Prod.snd (hc₁.trans hc₂.symm)
          rw [← hc₁, (mul_eq_zero.mp h2).resolve_right hne, zero_smul]; exact Submodule.zero_mem _
        · let c₁ := (b - a * starRingEnd ℂ τ_E) / (τ_E - starRingEnd ℂ τ_E)
          let c₂ := (a * τ_E - b) / (τ_E - starRingEnd ℂ τ_E)
          rw [show (a, b) = c₁ • ((1 : ℂ), τ_E) + c₂ • ((1 : ℂ), starRingEnd ℂ τ_E) by
            ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul, mul_one, c₁, c₂]; field_simp [hne]; ring)]
          exact Submodule.add_mem_sup (Submodule.smul_mem _ c₁ (Submodule.subset_span rfl))
            (Submodule.smul_mem _ c₂ (Submodule.subset_span rfl))
      · simp only [hp1, hp0, show -1 + 1 - p ≤ -1 by omega, ↓reduceIte,
          latticeConjugation_toLinearMap, Submodule.map_top,
          LinearMap.range_eq_top.mpr (latticeConj_involutive _).surjective]; exact isCompl_bot_top

private def rankFourShearEquiv (α β₁ β₂ γ : ℂ) : (ℂ × (ℂ × ℂ) × ℂ) ≃ₗ[ℂ] (ℂ × (ℂ × ℂ) × ℂ) where
  toFun v := (v.1 + v.2.1.1 * α + v.2.2 * γ, (v.2.1.1 + v.2.2 * β₁, v.2.1.2 + v.2.2 * β₂), v.2.2)
  invFun v := (v.1 - (v.2.1.1 - v.2.2 * β₁) * α - v.2.2 * γ,
    (v.2.1.1 - v.2.2 * β₁, v.2.1.2 - v.2.2 * β₂), v.2.2)
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring
  left_inv _ := by ext <;> dsimp <;> ring
  right_inv _ := by ext <;> dsimp <;> ring

private def rankFourWeightFiltration (k : ℤ) : Submodule ℚ (ℚ × (ℚ × ℚ) × ℚ) :=
  if k < -2 then ⊥ else if k < -1 then LinearMap.range rankFourIncl
  else if k < 0 then LinearMap.ker rankFourProj else ⊤

private theorem latticeConj_rankFour (v : ℂ × (ℂ × ℂ) × ℂ) :
    latticeConj rankFourComplexBC v =
      (starRingEnd ℂ v.1, (starRingEnd ℂ v.2.1.1, starRingEnd ℂ v.2.1.2), starRingEnd ℂ v.2.2) :=
  LinearMap.congr_fun (latticeConj_unique rankFourComplexBC
    ({ toFun := fun x ↦ (starRingEnd ℂ x.1, (starRingEnd ℂ x.2.1.1, starRingEnd ℂ x.2.1.2),
          starRingEnd ℂ x.2.2)
       map_add' := fun _ _ ↦ by ext <;> simp
       map_smul' := fun _ _ ↦ by ext <;> simp } : _ →ₛₗ[starRingEnd ℂ] _)
    fun ⟨_, ⟨_, _⟩, _⟩ ↦ by ext <;> simp).symm v

private theorem rationalMapToComplex_rankFourIncl (c : ℂ) :
    rationalMapToComplex hℚ0 hℂ0 rankFourRatBC rankFourComplexBC rankFourIncl c =
      (c, (0, 0), 0) := by
  let iℂ := rationalMapToComplex hℚ0 hℂ0 rankFourRatBC rankFourComplexBC rankFourIncl
  have h1 : iℂ 1 = (1, (0, 0), 0) := by
    calc iℂ 1 = iℂ (rationalToComplexMap hℚ0 tateLatticeMap 1) := by
          rw [show rationalToComplexMap hℚ0 tateLatticeMap 1 = (1 : ℂ) by
            simpa using rationalToComplexMap_apply_ι hℚ0 tateLatticeMap 1]
      _ = rationalToComplexMap rankFourRatBC _ (rankFourIncl 1) :=
            rationalMapToComplex_rationalToComplexMap _ _ _ _ _ 1
      _ = (1, (0, 0), 0) := by
            simpa [rankFourIncl_apply] using rationalToComplexMap_apply_ι rankFourRatBC
              (tateLatticeMap.prodMap ((tateLatticeMap.prodMap tateLatticeMap).prodMap
                tateLatticeMap)) (1, (0, 0), 0)
  change iℂ c = _; rw [show c = c • (1 : ℂ) by simp, map_smul, h1]; ext <;> simp

private theorem rationalMapToComplex_rankFourProj (v : ℂ × (ℂ × ℂ) × ℂ) :
    rationalMapToComplex rankFourRatBC rankFourComplexBC hℚ0 hℂ0 rankFourProj v = v.2.2 := by
  let f := rationalMapToComplex rankFourRatBC rankFourComplexBC hℚ0 hℂ0 rankFourProj
  have heval : ∀ n : ℤ × (ℤ × ℤ) × ℤ,
      f ((n.1 : ℂ), ((n.2.1.1 : ℂ), (n.2.1.2 : ℂ)), (n.2.2 : ℂ)) = (n.2.2 : ℂ) := fun n ↦ by
    have hι := rationalToComplexMap_apply_ι rankFourRatBC
      (tateLatticeMap.prodMap ((tateLatticeMap.prodMap tateLatticeMap).prodMap tateLatticeMap)) n
    calc f ((n.1 : ℂ), ((n.2.1.1 : ℂ), (n.2.1.2 : ℂ)), (n.2.2 : ℂ))
        = f (rationalToComplexMap rankFourRatBC _ (((Algebra.linearMap ℤ ℚ).prodMap
            (((Algebra.linearMap ℤ ℚ).prodMap (Algebra.linearMap ℤ ℚ)).prodMap
              (Algebra.linearMap ℤ ℚ))) n)) := by rw [hι]; simp
      _ = rationalToComplexMap hℚ0 tateLatticeMap (Algebra.linearMap ℤ ℚ n.2.2) := by
            simp [f, rankFourProj_apply]
      _ = (n.2.2 : ℂ) := by simpa using rationalToComplexMap_apply_ι hℚ0 tateLatticeMap n.2.2
  have hv : v = v.1 • ((1 : ℂ), (0, 0), 0) + v.2.1.1 • ((0 : ℂ), (1, 0), 0) +
      v.2.1.2 • ((0 : ℂ), (0, 1), 0) + v.2.2 • ((0 : ℂ), (0, 0), 1) := by ext <;> simp
  change f v = v.2.2; rw [hv, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  have h1 := heval (1, (0, 0), 0); have h2 := heval (0, (1, 0), 0)
  have h3 := heval (0, (0, 1), 0); have h4 := heval (0, (0, 0), 1)
  simp only [Int.cast_one, Int.cast_zero] at h1 h2 h3 h4; simp [h1, h2, h3, h4]

private theorem mem_rankFourWC_iff (k : ℤ) (v : ℂ × (ℂ × ℂ) × ℂ) :
    v ∈ rationalToComplexSubmodule rankFourRatBC rankFourComplexBC (rankFourWeightFiltration k) ↔
      (k < -2 → v = 0) ∧ (k = -2 → v.2 = ((0, 0), 0)) ∧ (k = -1 → v.2.2 = 0) := by
  rw [rankFourWeightFiltration]; split_ifs with h1 h2 h3
  · rw [rationalToComplexSubmodule_bot, Submodule.mem_bot]
    exact ⟨fun hv ↦ ⟨fun _ ↦ hv, fun _ ↦ by omega, fun _ ↦ by omega⟩, fun h ↦ h.1 h1⟩
  · rw [← range_rationalMapToComplex hℚ0 hℂ0 _ _ rankFourIncl]
    exact ⟨fun ⟨c, hc⟩ ↦ by rw [rationalMapToComplex_rankFourIncl] at hc; subst hc; exact
      ⟨fun _ ↦ by omega, fun _ ↦ rfl, fun _ ↦ by omega⟩, fun h ↦ ⟨v.1, by
        rw [rationalMapToComplex_rankFourIncl]; exact Prod.ext rfl (h.2.1 (by omega)).symm⟩⟩
  · rw [← ker_rationalMapToComplex _ _ hℚ0 hℂ0 rankFourProj, LinearMap.mem_ker,
      rationalMapToComplex_rankFourProj]
    exact ⟨fun hv ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ hv⟩, fun h ↦ h.2.2 (by omega)⟩
  · rw [rationalToComplexSubmodule_top]
    exact ⟨fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ trivial⟩

private theorem rankFourShear_WC (α β₁ β₂ γ : ℂ) (k : ℤ) :
    (rationalToComplexSubmodule rankFourRatBC rankFourComplexBC (rankFourWeightFiltration k)).map
        (rankFourShearEquiv α β₁ β₂ γ).toLinearMap =
      rationalToComplexSubmodule rankFourRatBC rankFourComplexBC (rankFourWeightFiltration k) := by
  ext v; refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, fun hv ↦ ⟨(rankFourShearEquiv α β₁ β₂ γ).symm v, ?_,
    (rankFourShearEquiv α β₁ β₂ γ).apply_symm_apply v⟩⟩
  · subst hwv; simp only [SetLike.mem_coe, mem_rankFourWC_iff] at hw ⊢
    exact ⟨fun h1 ↦ by simp [rankFourShearEquiv, hw.1 h1], fun h2 ↦ by
      have hw2 := hw.2.1 h2
      simp [rankFourShearEquiv, congrArg Prod.fst hw2, congrArg Prod.snd hw2],
      fun h3 ↦ by simp [rankFourShearEquiv, hw.2.2 h3]⟩
  · simp only [SetLike.mem_coe, mem_rankFourWC_iff] at hv ⊢
    exact ⟨fun h1 ↦ by simp [hv.1 h1, rankFourShearEquiv], fun h2 ↦ by
      have hv2 := hv.2.1 h2
      simp [rankFourShearEquiv, congrArg Prod.fst hv2, congrArg Prod.snd hv2],
      fun h3 ↦ by simp [rankFourShearEquiv, hv.2.2 h3]⟩

private theorem isHodgeBigrading_rankFour (τ_E : ℂ) (hτ : τ_E.im ≠ 0) (α β₁ β₂ γ : ℂ) :
    let m0 := (tateMixed 1).prod ((MixedHodgeStructure.ofPure rankTwoRatBC rankTwoComplexBC
      (ellipticWeightNegOne τ_E hτ)).prod (tateMixed 0))
    IsHodgeBigrading rankFourRatBC rankFourComplexBC rankFourWeightFiltration
      (fun p ↦ (m0.F p).map (rankFourShearEquiv α β₁ β₂ γ).toLinearMap)
      (fun pq ↦ (m0.deligneSplittingFamily pq).map (rankFourShearEquiv α β₁ β₂ γ).toLinearMap) := by
  intro m0; let h0 := m0.isHodgeBigrading_deligneSplittingFamily
  let S := (rankFourShearEquiv α β₁ β₂ γ).toLinearMap
  have hWQ : m0.WQ = rankFourWeightFiltration := funext fun k ↦ by
    rw [MixedHodgeStructure.prod_WQ, MixedHodgeStructure.prod_WQ, tateMixed_WQ, tateMixed_WQ,
      MixedHodgeStructure.ofPure_WQ, rankFourWeightFiltration]
    simp only [show -2 * (1 : ℤ) = -2 by rfl, mul_zero]; split_ifs with h1 h2 h3
    · rw [concentratedWeightFiltration_of_lt h1, concentratedWeightFiltration_of_lt (by omega),
        concentratedWeightFiltration_of_lt (by omega), Submodule.prod_bot, Submodule.prod_bot]
    · rw [concentratedWeightFiltration_of_le (not_lt.mp h1), concentratedWeightFiltration_of_lt h2,
        concentratedWeightFiltration_of_lt (by omega), Submodule.prod_bot]
      ext ⟨_, ⟨_, _⟩, _⟩; simp [Prod.ext_iff, eq_comm]
    · rw [concentratedWeightFiltration_of_le (not_lt.mp h1),
        concentratedWeightFiltration_of_le (not_lt.mp h2), concentratedWeightFiltration_of_lt h3]
      ext ⟨_, ⟨_, _⟩, _⟩; simp
    · rw [concentratedWeightFiltration_of_le (not_lt.mp h1),
        concentratedWeightFiltration_of_le (not_lt.mp h2),
        concentratedWeightFiltration_of_le (not_lt.mp h3), Submodule.prod_top, Submodule.prod_top]
  refine ⟨fun pq ↦ ?_, fun k ↦ ?_, fun p ↦ ?_, fun pq ↦ ?_⟩
  · rw [disjoint_iff, show (⨆ j, ⨆ (_ : j ≠ pq), (m0.deligneSplittingFamily j).map S) =
        (⨆ j, ⨆ (_ : j ≠ pq), m0.deligneSplittingFamily j).map S by
        rw [Submodule.map_iSup]; exact iSup_congr fun _ ↦ (Submodule.map_iSup _ _).symm,
      ← Submodule.map_inf _ (rankFourShearEquiv α β₁ β₂ γ).injective,
      disjoint_iff.mp (h0.iSupIndep pq), Submodule.map_bot]
  · rw [← rankFourShear_WC α β₁ β₂ γ k, ← hWQ, h0.rationalToComplexSubmodule_eq_iSup k,
      Submodule.map_iSup]; exact iSup_congr fun _ ↦ Submodule.map_iSup _ _
  · rw [h0.F_eq_iSup p, Submodule.map_iSup]; exact iSup_congr fun _ ↦ Submodule.map_iSup _ _
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hvW := (mem_rankFourWC_iff (pq.1 + pq.2) v).mp
      (hWQ ▸ h0.le_rationalToComplexSubmodule le_rfl hv)
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp (hWQ ▸ h0.map_latticeConj_le pq ⟨v, hv, rfl⟩)
    have hdiff : latticeConj rankFourComplexBC (S v) - S (latticeConj rankFourComplexBC v) ∈
        rationalToComplexSubmodule rankFourRatBC rankFourComplexBC
          (rankFourWeightFiltration (pq.1 + pq.2 - 1)) := by
      rw [mem_rankFourWC_iff, show latticeConj rankFourComplexBC (S v) -
          S (latticeConj rankFourComplexBC v) = (starRingEnd ℂ v.2.1.1 * (starRingEnd ℂ α - α) +
              starRingEnd ℂ v.2.2 * (starRingEnd ℂ γ - γ),
            (starRingEnd ℂ v.2.2 * (starRingEnd ℂ β₁ - β₁),
              starRingEnd ℂ v.2.2 * (starRingEnd ℂ β₂ - β₂)), 0) by
        rw [latticeConj_rankFour, latticeConj_rankFour]; ext <;>
          simp [S, rankFourShearEquiv] <;> ring]
      refine ⟨fun hlt ↦ ?_, fun _ ↦ by simp [hvW.2.2 (by omega)], fun _ ↦ rfl⟩
      rcases lt_or_eq_of_le (by omega : pq.1 + pq.2 ≤ -2) with h2 | h2
      · simp [hvW.1 h2]
      · have hv2 := hvW.2.1 h2
        simp [congrArg (fun x : (ℂ × ℂ) × ℂ ↦ x.1.1) hv2, congrArg Prod.snd hv2]
    rw [show latticeConj rankFourComplexBC (S v) =
        S u + (S w + (latticeConj rankFourComplexBC (S v) - S (latticeConj rankFourComplexBC v))) by
      rw [← huw, map_add]; abel]
    exact Submodule.add_mem_sup ⟨u, hu, rfl⟩
      (Submodule.add_mem _ (rankFourShear_WC α β₁ β₂ γ _ ▸ ⟨w, hw, rfl⟩) hdiff)

/-- **Explicit rank-4 elliptic curve biextension `MixedHodgeStructure`** on `ℤ × (ℤ × ℤ) × ℤ`
with weight-`-1` middle piece `ellipticWeightNegOne τ_E hτ` and parameters `(α, β₁, β₂, γ)`. -/
noncomputable def rankFourBiextension (τ_E : ℂ) (hτ : τ_E.im ≠ 0) (α β₁ β₂ γ : ℂ) :
    MixedHodgeStructure rankFourRatBC rankFourComplexBC :=
  MixedHodgeStructure.ofIsHodgeBigrading (isHodgeBigrading_rankFour τ_E hτ α β₁ β₂ γ)
    ⟨0, by simp [rankFourWeightFiltration]⟩ ⟨-3, by simp [rankFourWeightFiltration]⟩
    ⟨-1, by
      simp only [MixedHodgeStructure.prod_F, tateMixed_F, tate_F, MixedHodgeStructure.ofPure_F,
        ellipticWeightNegOne, neg_zero, show (-1 : ℤ) ≤ -1 by omega, show (-1 : ℤ) ≤ 0 by omega,
        ↓reduceIte, Submodule.prod_top, Submodule.map_top, LinearMap.range_eq_top]
      exact (rankFourShearEquiv α β₁ β₂ γ).surjective⟩
    ⟨1, by simp [MixedHodgeStructure.prod_F, tateMixed_F, tate_F, MixedHodgeStructure.ofPure_F,
      ellipticWeightNegOne]⟩

theorem rankFourBiextension_WQ_neg3 (τ_E : ℂ) (hτ : τ_E.im ≠ 0) (α β₁ β₂ γ : ℂ) :
    (rankFourBiextension τ_E hτ α β₁ β₂ γ).WQ (-3) = ⊥ := by
  simp [rankFourBiextension, rankFourWeightFiltration]

theorem rankFourBiextension_WQ_neg2 (τ_E : ℂ) (hτ : τ_E.im ≠ 0) (α β₁ β₂ γ : ℂ) :
    (rankFourBiextension τ_E hτ α β₁ β₂ γ).WQ (-2) = LinearMap.range rankFourIncl := by
  simp [rankFourBiextension, rankFourWeightFiltration]

theorem rankFourBiextension_WQ_neg1 (τ_E : ℂ) (hτ : τ_E.im ≠ 0) (α β₁ β₂ γ : ℂ) :
    (rankFourBiextension τ_E hτ α β₁ β₂ γ).WQ (-1) = LinearMap.ker rankFourProj := by
  simp [rankFourBiextension, rankFourWeightFiltration]

theorem rankFourBiextension_WQ_zero (τ_E : ℂ) (hτ : τ_E.im ≠ 0) (α β₁ β₂ γ : ℂ) :
    (rankFourBiextension τ_E hτ α β₁ β₂ γ).WQ 0 = ⊤ := by
  simp [rankFourBiextension, rankFourWeightFiltration]

/-- Exact Hain / Brosnan–Pearlstein height formula for `rankFourBiextension τ_E hτ α β₁ β₂ γ`. -/
theorem rankFourBiextension_blendedExtensionHeight (τ_E : ℂ) (hτ : τ_E.im ≠ 0) (α β₁ β₂ γ : ℂ) :
    blendedExtensionHeight (rankFourBiextension τ_E hτ α β₁ β₂ γ)
        rankFourIncl rankFourIncl_injective rankFourProj rankFourProj_surjective
        (rankFourBiextension_WQ_neg2 τ_E hτ α β₁ β₂ γ)
        (rankFourBiextension_WQ_neg1 τ_E hτ α β₁ β₂ γ)
        (rankFourBiextension_WQ_zero τ_E hτ α β₁ β₂ γ) =
      2 * Real.pi *
        (γ + (((β₁.im : ℂ) * starRingEnd ℂ τ_E - (β₂.im : ℂ)) / (τ_E.im : ℂ)) * α).im := by
  let s : ℂ := ((β₁.im : ℂ) * starRingEnd ℂ τ_E - (β₂.im : ℂ)) / (τ_E.im : ℂ)
  let e : ℂ × (ℂ × ℂ) × ℂ := (γ + s * α, (β₁ + s, β₂ + s * τ_E), 1)
  have hτC : (τ_E.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hreal1 : starRingEnd ℂ (β₁ + s) = β₁ + s := Complex.conj_eq_iff_im.mpr <| by
    simp only [Complex.add_im, s, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.sub_im, Complex.conj_im]
    field_simp [hτ]; ring
  have hreal2 : starRingEnd ℂ (β₂ + s * τ_E) = β₂ + s * τ_E := Complex.conj_eq_iff_im.mpr <| by
    have hmul : s * τ_E = (((β₁.im * Complex.normSq τ_E / τ_E.im : ℝ) : ℂ) -
        ((β₂.im / τ_E.im : ℝ) : ℂ) * τ_E) := by
      have hconj : starRingEnd ℂ τ_E * τ_E = (Complex.normSq τ_E : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      simp only [s, Complex.ofReal_div, Complex.ofReal_mul]
      field_simp [hτC]; linear_combination (β₁.im : ℂ) * hconj
    rw [Complex.add_im, hmul, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]; field_simp [hτ]; ring
  refine blendedExtensionHeight_eq_two_mul_pi_mul_im _ _ _ _ _ _ _ _
    (e := e) (v := (0, (β₁ + s, β₂ + s * τ_E), 1)) (τ := γ + s * α)
    (mem_deligneZeroZero_of_sub_conj ?_ (rankFourBiextension_WQ_zero ..) ?_ ?_)
    (rationalMapToComplex_rankFourProj e) (by rw [latticeConj_rankFour]; simp [hreal1, hreal2])
    (by rw [rationalMapToComplex_rankFourIncl]; ext <;> simp [e])
  · rw [rankFourBiextension, MixedHodgeStructure.ofIsHodgeBigrading_F]
    refine ⟨(0, (s, s * τ_E), 1), ?_, by ext <;> simp [e, rankFourShearEquiv] <;> ring⟩
    simp only [MixedHodgeStructure.prod_F, tateMixed_F, tate_F, MixedHodgeStructure.ofPure_F,
      ellipticWeightNegOne, show ¬ ((0 : ℤ) ≤ -1) by omega, le_refl, neg_zero, ↓reduceIte]
    refine ⟨Submodule.zero_mem _, ?_, trivial⟩
    rw [show (s, s * τ_E) = s • ((1 : ℂ), τ_E) by ext <;> simp]
    exact Submodule.smul_mem _ s (Submodule.subset_span rfl)
  · rw [MixedHodgeStructure.WC_def, rankFourBiextension_WQ_neg2,
      ← range_rationalMapToComplex hℚ0 hℂ0 _ _ rankFourIncl]
    exact ⟨(γ + s * α) - starRingEnd ℂ (γ + s * α), by
      rw [rationalMapToComplex_rankFourIncl, latticeConj_rankFour]
      ext <;> simp [e, hreal1, hreal2]⟩
  · have htop : (rankFourBiextension τ_E hτ α β₁ β₂ γ).F (-1) = ⊤ := by
      rw [rankFourBiextension, MixedHodgeStructure.ofIsHodgeBigrading_F]
      simp only [MixedHodgeStructure.prod_F, tateMixed_F, tate_F, MixedHodgeStructure.ofPure_F,
        ellipticWeightNegOne, neg_zero, show (-1 : ℤ) ≤ -1 by omega, show (-1 : ℤ) ≤ 0 by omega,
        ↓reduceIte, Submodule.prod_top, Submodule.map_top, LinearMap.range_eq_top]
      exact (rankFourShearEquiv α β₁ β₂ γ).surjective
    rw [(rankFourBiextension τ_E hτ α β₁ β₂ γ).conjF_eq_top_of_F_eq_top htop]; trivial

/-- Unipotent rational monodromy operator $T^N = 1 + N_V$ on `ℚ × (ℚ × ℚ) × ℚ` with nontrivial
Jordan block $N_U(e_1) = e_2$ on `H = gr^W_{-1}`, extension parameters `a, b : ℚ`, and
monodromy defect `lam • e_{-2}` on `v₀ = (0, (-a, 0), 1)`. -/
def degeneratingEllipticMonodromy (a b lam : ℚ) : Module.End ℚ (ℚ × (ℚ × ℚ) × ℚ) where
  toFun v := (v.1 + b * v.2.1.1 + (lam + a * b) * v.2.2,
    (v.2.1.1, v.2.1.2 + v.2.1.1 + a * v.2.2), v.2.2)
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

@[simp, grind =] theorem degeneratingEllipticMonodromy_apply (a b lam : ℚ)
    (v : ℚ × (ℚ × ℚ) × ℚ) :
    degeneratingEllipticMonodromy a b lam v =
      (v.1 + b * v.2.1.1 + (lam + a * b) * v.2.2,
        (v.2.1.1, v.2.1.2 + v.2.1.1 + a * v.2.2), v.2.2) := by
  rw [degeneratingEllipticMonodromy]; rfl

/-- `degeneratingEllipticMonodromy a b lam` admits an explicit Brosnan–Pearlstein monodromy
splitting with `v₀ = (0, (-a, 0), 1)`, Jordan block `N_V e₁ = (b, (0, 1), 0)`, `(T - 1)^2 = 0`,
and monodromy defect `T v₀ - v₀ = rankFourIncl lam`. -/
theorem isBlendedMonodromySplitting_degeneratingElliptic (a b lam : ℚ) :
    let T := degeneratingEllipticMonodromy a b lam
    let v₀ : ℚ × (ℚ × ℚ) × ℚ := (0, (-a, 0), 1)
    let U : Submodule ℚ (ℚ × (ℚ × ℚ) × ℚ) :=
      Submodule.span ℚ {((0 : ℚ), ((1 : ℚ), (0 : ℚ)), (0 : ℚ)), (b, (0, 1), 0)}
    IsBlendedMonodromySplitting rankFourIncl rankFourProj T v₀ U ∧
      T v₀ - v₀ = rankFourIncl lam ∧ (T - 1) ^ 2 = 0 ∧
      T (0, (1, 0), 0) - (0, (1, 0), 0) = (b, (0, 1), 0) := by
  intro T v₀ U
  have hmemU_iff : ∀ v : ℚ × (ℚ × ℚ) × ℚ, v ∈ U ↔ v.1 = b * v.2.1.2 ∧ v.2.2 = 0 := by
    intro ⟨x, ⟨y₁, y₂⟩, z⟩; constructor
    · intro hv; refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
        (fun _ _ _ _ h1 h2 ↦ ⟨by simp [h1.1, h2.1]; ring, by simp [h1.2, h2.2]⟩)
        (fun _ _ _ hw ↦ ⟨by simp [hw.1]; ring, by simp [hw.2]⟩) hv
      rcases Set.mem_insert_iff.mp hw with rfl | h2; · simp
      · rcases Set.mem_singleton_iff.mp h2 with rfl; simp
    · rintro ⟨hx, hz⟩; dsimp only at hx hz; subst hx; subst hz
      rw [show (b * y₂, (y₁, y₂), (0 : ℚ)) =
        y₁ • ((0 : ℚ), ((1 : ℚ), (0 : ℚ)), (0 : ℚ)) + y₂ • (b, (0, 1), 0) by
        ext <;> simp [mul_comm]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ y₁ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ y₂ (Submodule.subset_span (by simp)))
  have hv₀_def : T v₀ - v₀ = rankFourIncl lam := by ext <;> simp [T, v₀]; ring
  refine ⟨⟨?_, ?_, ?_, ⟨lam, hv₀_def.symm⟩, by simp [v₀]⟩, hv₀_def,
    LinearMap.ext fun ⟨_, ⟨_, _⟩, _⟩ ↦ by ext <;> simp [sq, T], by ext <;> simp [T]⟩
  · refine le_antisymm (sup_le (fun v hv ↦ ((hmemU_iff v).mp hv).2)
        (fun _ ⟨_, h⟩ ↦ by subst h; simp)) (fun ⟨x, ⟨y₁, y₂⟩, z⟩ hz ↦ ?_)
    rw [LinearMap.mem_ker, rankFourProj_apply] at hz; dsimp only at hz; subst hz
    rw [show (x, (y₁, y₂), (0 : ℚ)) = (b * y₂, (y₁, y₂), 0) + rankFourIncl (x - b * y₂) by
      ext <;> simp]
    exact Submodule.add_mem_sup ((hmemU_iff _).mpr ⟨rfl, rfl⟩) (LinearMap.mem_range_self _ _)
  · rw [Submodule.disjoint_def]; rintro v hvU ⟨q, rfl⟩
    have hq := ((hmemU_iff _).mp hvU).1; simp only [rankFourIncl_apply, mul_zero] at hq
    subst hq; simp
  · intro u hu; obtain ⟨_, huz⟩ := (hmemU_iff u).mp hu
    rw [hmemU_iff]; exact ⟨by simp [T, huz], by simp [T]⟩

/-- Negative witness for `IsBlendedMonodromySplitting`: `v₀ = 0` fails `p v₀ = 1`. -/
theorem not_isBlendedMonodromySplitting_zero (a b lam : ℚ) (U : Submodule ℚ (ℚ × (ℚ × ℚ) × ℚ)) :
    ¬ IsBlendedMonodromySplitting rankFourIncl rankFourProj
      (degeneratingEllipticMonodromy a b lam) 0 U := fun h ↦ by simpa using h.2.2.2.2

/-- Explicit **rank-4 degenerating elliptic curve biextension `MixedHodgeStructure`** on
`ℤ × (ℤ × ℤ) × ℤ` over `0 < ‖t‖ < 1`. -/
noncomputable def degeneratingEllipticBiextension (a b lam : ℚ) (N : ℕ) (hN : 1 ≤ N)
    (α₁ cInf t : ℂ) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1) :
    MixedHodgeStructure rankFourRatBC rankFourComplexBC :=
  let ℓ : ℂ := Complex.log t / (2 * Real.pi * Complex.I * (N : ℂ))
  have hℓ : ℓ.im ≠ 0 := by
    rw [log_div_two_pi_I_mul_im N t]
    exact div_ne_zero (neg_ne_zero.mpr (ne_of_lt (Real.log_neg ht0 ht1)))
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Nat.cast_ne_zero.mpr (by omega)))
  rankFourBiextension ℓ hℓ (α₁ + ℓ * (b : ℂ)) 0 (ℓ * (a : ℂ))
    (cInf + ℓ * ((lam : ℂ) + (a : ℂ) * (b : ℂ)))

/-- Height function of `degeneratingEllipticBiextension` extended by `0` outside `0 < ‖t‖ < 1`. -/
noncomputable def degeneratingEllipticHeight (a b lam : ℚ) (N : ℕ) (hN : 1 ≤ N)
    (α₁ cInf t : ℂ) : ℝ :=
  if ht : 0 < ‖t‖ ∧ ‖t‖ < 1 then
    blendedExtensionHeight (degeneratingEllipticBiextension a b lam N hN α₁ cInf t ht.1 ht.2)
      rankFourIncl rankFourIncl_injective rankFourProj rankFourProj_surjective
      (rankFourBiextension_WQ_neg2 _ _ _ _ _ _) (rankFourBiextension_WQ_neg1 _ _ _ _ _ _)
      (rankFourBiextension_WQ_zero _ _ _ _ _ _)
  else 0

/-- On `0 < ‖t‖ < 1`, `degeneratingEllipticHeight` is single-valued and equals
`2 * Real.pi * (cInf - a * α₁).im - (lam / N) * Real.log ‖t‖`. -/
theorem degeneratingEllipticHeight_eq_of_norm_lt_one (a b lam : ℚ) {N : ℕ} (hN : 1 ≤ N)
    (α₁ cInf t : ℂ) (ht0 : 0 < ‖t‖) (ht1 : ‖t‖ < 1) :
    degeneratingEllipticHeight a b lam N hN α₁ cInf t =
      2 * Real.pi * (cInf - (a : ℂ) * α₁).im - ((lam : ℝ) / (N : ℝ)) * Real.log ‖t‖ := by
  have hpi := Real.pi_ne_zero; have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [degeneratingEllipticHeight, ht0, ht1, and_self, ↓reduceDIte,
    degeneratingEllipticBiextension]; rw [rankFourBiextension_blendedExtensionHeight]
  set ℓ : ℂ := Complex.log t / (2 * Real.pi * Complex.I * (N : ℂ))
  have hℓ_im := log_div_two_pi_I_mul_im N t
  have hℓ_ne : (ℓ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
    rw [hℓ_im]; exact div_ne_zero (neg_ne_zero.mpr (ne_of_lt (Real.log_neg ht0 ht1)))
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hN')
  have hbeta2 : (ℓ * (a : ℂ)).im = ℓ.im * (a : ℝ) := by
    rw [show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
  have hs : (((0 : ℂ).im : ℂ) * starRingEnd ℂ ℓ - ((ℓ * (a : ℂ)).im : ℂ)) / (ℓ.im : ℂ) =
      -(a : ℂ) := by
    rw [Complex.zero_im, Complex.ofReal_zero, zero_mul, zero_sub, hbeta2, Complex.ofReal_mul,
      neg_div, mul_div_cancel_left₀ _ hℓ_ne]; norm_cast
  rw [hs, show cInf + ℓ * ((lam : ℂ) + (a : ℂ) * (b : ℂ)) + -(a : ℂ) * (α₁ + ℓ * (b : ℂ)) =
    (cInf - (a : ℂ) * α₁) + ℓ * (lam : ℂ) by ring, Complex.add_im,
    show (lam : ℂ) = ((lam : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add, hℓ_im]; field_simp [hpi, hN']; ring

/-- Exact limit of the regularized height of `degeneratingEllipticBiextension` as `t → 0`. -/
theorem tendsto_degeneratingEllipticHeight (a b lam : ℚ) {N : ℕ} (hN : 1 ≤ N) (α₁ cInf : ℂ) :
    Tendsto (fun t : ℂ ↦ degeneratingEllipticHeight a b lam N hN α₁ cInf t -
        (-(lam : ℝ) / (N : ℝ)) * Real.log ‖t‖)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * Real.pi * (cInf - (a : ℂ) * α₁).im)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
    with t ht1 ht0
  rw [degeneratingEllipticHeight_eq_of_norm_lt_one a b lam hN α₁ cInf t (norm_pos_iff.mpr ht0)
    (by simpa [Metric.mem_ball, dist_zero_right] using ht1)]; ring

/-- The height of `degeneratingEllipticBiextension` satisfies `HasContinuousLogAsymptotic` with
slope `-(lam : ℝ) / (N : ℝ)`. -/
theorem hasContinuousLogAsymptotic_degeneratingEllipticHeight (a b lam : ℚ) {N : ℕ} (hN : 1 ≤ N)
    (α₁ cInf : ℂ) :
    HasContinuousLogAsymptotic (degeneratingEllipticHeight a b lam N hN α₁ cInf)
      (-(lam : ℝ) / (N : ℝ)) :=
  (hasContinuousLogAsymptotic_iff_tendsto _ _).mpr
    ⟨2 * Real.pi * (cInf - (a : ℂ) * α₁).im, tendsto_degeneratingEllipticHeight a b lam hN α₁ cInf⟩
end ExplicitBiextensions

end TauCeti.Hodge
