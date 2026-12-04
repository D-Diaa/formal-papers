/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic

import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.GammaStripBounds
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

/-!
# Global meromorphic continuation, symmetries, and vertical-strip bounds for Hecke L-functions

For every number field `K` (universe-polymorphic `K : Type*`) and every unitary Hecke character
`χ : HeckeCharacter K` (`χ.shift = 0`), this file defines the canonical global finite Hecke
L-function `unitaryHeckeLFunctionC χ hχ : ℂ → ℂ` via `TauCeti.meromorphicContinuation`, establishes
its global meromorphic continuation, holomorphy away from the possible simple pole at
`1 - I * t`, symmetries (Dedekind zeta at `1`, imaginary norm-power shifts, functional conjugation
`χ⁻¹` at `conj s`, and coincidence with primitive ray class L-functions), and polynomial
vertical-strip bounds on `-1/2 ≤ Re s ≤ 3/2` via Phragmén–Lindelöf interpolation.

## Main declarations

* `HeckeAnalytic.unitaryHeckeLFunctionC`
* `HeckeAnalytic.unitaryHeckeLFunctionC_def`
* `HeckeAnalytic.meromorphicNFOn_unitaryHeckeLFunctionC`
* `HeckeAnalytic.unitaryHeckeLFunctionC_congr_char`
* `HeckeAnalytic.unitaryHeckeLFunctionC_eq_LSeries`
* `HeckeAnalytic.unitaryHeckeLFunctionC_mul_normPow`
* `HeckeAnalytic.differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow`
* `HeckeAnalytic.analyticAt_unitaryHeckeLFunctionC_of_ne_pole`
* `HeckeAnalytic.unitaryHeckeLFunctionC_one_eq_dedekindZetaC`
* `HeckeAnalytic.unitaryHeckeLFunctionC_inv_conj`
* `HeckeAnalytic.unitaryHeckeLFunctionC_ofRayClassCharacter`
* `HeckeAnalytic.exists_strip_poly_bound_normalized`
* `HeckeAnalytic.exists_strip_poly_bound_unitary`
* `HeckeAnalytic.exists_strip_poly_bound_entire`
* `HeckeAnalytic.exists_halfPlane_poly_bound_entire`
-/

public noncomputable section

open Asymptotics Bornology Complex Filter IsDedekindDomain MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.Units Set Submodule TauCeti TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
  TauCeti.NumberField.mixedEmbedding Topology

open scoped ComplexConjugate nonZeroDivisors NumberField Pointwise

namespace HeckeAnalytic

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Canonical global finite Hecke L-function and global entire continuation -/

/-- **The canonical global finite Hecke L-function** of a unitary Hecke character `χ`
(`χ.shift = 0`): the canonical meromorphic continuation (`TauCeti.meromorphicContinuation`) from
`Re s > 1` of the L-series of `unitaryHeckeWeight χ hχ`. -/
def unitaryHeckeLFunctionC (χ : HeckeCharacter K) (hχ : χ.shift = 0) : ℂ → ℂ :=
  TauCeti.meromorphicContinuation 1
    (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))

/-- The defining equation of `unitaryHeckeLFunctionC`. -/
theorem unitaryHeckeLFunctionC_def (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeLFunctionC χ hχ = TauCeti.meromorphicContinuation 1
      (LSeries (TauCeti.normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)) := (rfl)

/-- Every unitary Hecke L-function is in meromorphic normal form on the complex plane. -/
theorem meromorphicNFOn_unitaryHeckeLFunctionC (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    MeromorphicNFOn (unitaryHeckeLFunctionC χ hχ) univ :=
  meromorphicNFOn_meromorphicContinuation _ _

private theorem absNorm_pos_nz (J : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (J : Ideal (𝓞 K)))).not.mpr
    (nonZeroDivisors.coe_ne_zero J))

private theorem exists_rep_coprime (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 J = c := by
  obtain ⟨r, rfl⟩ := rayClassToClassGroup_surjective (finiteConductorModulus χ) c
  obtain ⟨J, rfl⟩ := idealClass_surjective (finiteConductorModulus χ) r
  have hcop := Modulus.mem_integralIdealsPrimeTo.mp J.2
  refine ⟨⟨J.1, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩, hcop, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  exact congrArg _ (Units.ext
    (NumberFieldArithmetic.coe_integralIdealsAwayHom (finiteConductorModulus χ).support J).symm)

private theorem archChar_unit_eq_one_of_finiteConductor_eq_top
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (h𝔣 : χ.finiteConductor = ⊤) (u : (𝓞 K)ˣ) :
    archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (mixedEmbedding K ((u : 𝓞 K) : K)) = 1 := by
  have hsupp : (finiteConductorModulus χ).support = ∅ := by
    ext w; simp only [mem_support_finiteConductorModulus_iff, h𝔣, Finset.notMem_empty, iff_false]
    exact fun hdvd ↦ w.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))
  set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) (by exact_mod_cast Units.ne_zero u)
  have hprin : toPrincipalIdeal (𝓞 K) K uK = 1 := Units.ext <| by
    rw [Units.val_one, coe_toPrincipalIdeal]
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1
    rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
      FractionalIdeal.coeIdeal_top]
  have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
    rw [hprin]; exact Subgroup.one_mem _
  have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem
  rw [hsupp, Finset.prod_empty, inv_one, one_mul] at hu_id
  change archChar _ _ _ (mixedEmbedding K (uK : K)) = 1
  rw [← prod_infiniteComponent_inv_eq_archChar hχ havg uK, ← hu_id,
    show (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : idealsPrimeTo (finiteConductorModulus χ)) = 1
      from Subtype.ext hprin, map_one, Units.val_one]

private theorem finiteCondLatticeWeight_zero_eq_zero_of_ne_top {χ : HeckeCharacter K}
    (h𝔣 : χ.finiteConductor ≠ ⊤) (J : (Ideal (𝓞 K))⁰) :
    finiteCondLatticeWeight χ J 0 = 0 := by
  rw [finiteCondLatticeWeight_eq χ J 0 (a := (0 : 𝓞 K)) (by simp)]
  refine finiteCondWeightRing_apply_of_not_coprime χ fun h ↦ h𝔣 ?_
  by_contra hne_top
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal χ.finiteConductor hne_top
  exact h ⟨P, hPmax.isPrime, fun hb ↦ χ.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))⟩
    ((mem_support_finiteConductorModulus_iff χ _).mpr (Ideal.dvd_iff_le.mpr hle))
    (Submodule.zero_mem _)

private theorem weightedMellinConst_eq_zero_of_deg_or_v
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (J : (Ideal (𝓞 K))⁰)
    (hne : harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) ≠ 0 ∨ heckeImagExp χ ≠ 0) :
    weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (unitFundamentalDomain K) (idealLattice K (FractionalIdeal.mk0 K J))
      (finiteCondLatticeWeight χ J) = 0 := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  by_cases hdeg : harmonicDeg p m ≠ 0
  · rw [weightedMellinConst_def, ite_eq_right hdeg]
  · push Not at hdeg; have hv_ne : v ≠ 0 := hne.resolve_left (not_not.mpr hdeg)
    rw [weightedMellinConst_def, ite_eq_left hdeg]
    by_cases h𝔣 : χ.finiteConductor ≠ ⊤
    · rw [finiteCondLatticeWeight_zero_eq_zero_of_ne_top h𝔣 J, zero_mul]
    · push Not at h𝔣
      have hd0 (w : InfinitePlace K) := harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
      have hinv_u (u : (𝓞 K)ˣ) (x : normOneSurface K) :
          archWeight p m v (unitScale u x.1) = archWeight p m v x.1 := by
        have huK_ne : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast Units.ne_zero u
        have hu_pos (w : InfinitePlace K) : 0 < (w ((u : 𝓞 K) : K)) ^ 2 :=
          sq_pos_of_pos (InfinitePlace.pos_iff.mpr huK_ne)
        rw [show unitScale u x.1 = (fun w : InfinitePlace K ↦ (w ((u : 𝓞 K) : K)) ^ 2) * x.1 from
            funext fun w ↦ by rw [unitScale_apply]; rfl,
          archWeight_mul p m v hu_pos (mem_normOneSurface.mp x.2).1]
        suffices h1 : archWeight p m v (fun w ↦ (w ((u : 𝓞 K) : K)) ^ 2) = 1 by rw [h1, one_mul]
        have hhp1 : harmonicPoly p m (mixedEmbedding K ((u : 𝓞 K) : K)) = 1 := by
          rw [harmonicPoly_def, Finset.prod_eq_one (s := Finset.univ) fun w _ ↦ by
              have h := hd0 w.1; rw [harmonicPlaceDeg_isReal] at h
              cases hp : p w <;> simp [hp] at h ⊢,
            Finset.prod_eq_one (s := Finset.univ) fun w _ ↦ by
              have h := hd0 w.1; rw [harmonicPlaceDeg_isComplex] at h; simp [h], mul_one]
        have harch_inv : (archChar p m v (mixedEmbedding K ((u : 𝓞 K) : K)))⁻¹ = 1 := by
          rw [archChar_unit_eq_one_of_finiteConductor_eq_top hχ havg h𝔣 u, inv_one]
        rw [archWeight_def, ← harch_inv, archChar_def, hhp1, one_mul, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        have hw_pos : 0 < w ((u : 𝓞 K) : K) := InfinitePlace.pos_iff.mpr huK_ne
        rw [normAtPlace_apply, hd0 w, ← cpow_neg]
        simp only [Nat.cast_zero, zero_div, zero_sub, neg_zero, zero_add]
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (sq_pos_of_pos hw_pos).ne'),
          cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw_pos.ne'),
          ← ofReal_log (sq_pos_of_pos hw_pos).le, ← ofReal_log hw_pos.le, Real.log_pow]
        congr 1; push_cast; ring
      rw [integral_archWeight_eq_zero_of_ne_zero hdeg (sum_mult_heckeImagExp_eq_zero χ) hv_ne
        hinv_u isUnitFundamentalDomain_unitFundamentalDomain, mul_zero]

private structure NormalizedHeckeFE (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) where
  J : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰
  instFintypeQ : ∀ c, Fintype (idealLattice K (FractionalIdeal.mk0 K (J c)) ⧸
    (idealLattice K (FractionalIdeal.mk0 K (J c * ⟨χ.finiteConductor,
      mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
      (idealLattice K (FractionalIdeal.mk0 K (J c))).subtype)
  fePair : ClassGroup (𝓞 K) → WeakFEPair ℂ
  hfePair_k : ∀ c, (fePair c).k = 1 / 2
  hfePair_ε : ∀ c, (fePair c).ε = 1
  hfePair_g_sub : ∀ c u,
    let 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
      mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
    let M := idealLattice K (FractionalIdeal.mk0 K (J c))
    let L := idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0))
    let _ := instFintypeQ c
    (fePair c).g u - (fePair c).g₀ =
      (ZLattice.covolume L volume : ℂ)⁻¹ * (-I) ^ harmonicDeg (heckeRealParity χ)
        (heckeComplexFreq χ) *
        (weightedMellinKernel (heckeRealParity χ) (heckeComplexFreq χ) (-(heckeImagExp χ))
          (unitFundamentalDomain K)⁻¹ (mixedDual K L)
            (fun ξ ↦ stripCosetWeight L M (finiteCondLatticeWeight χ (J c)) ξ.1) u -
          weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (-(heckeImagExp χ))
            (unitFundamentalDomain K)⁻¹ (mixedDual K L)
            (fun ξ ↦ stripCosetWeight L M (finiteCondLatticeWeight χ (J c)) ξ.1))
  classCoeff : ClassGroup (𝓞 K) → ℂ
  G : ℂ → ℂ
  hG_diff : Differentiable ℂ G
  hG_eq_fe : ∀ s : ℂ, s ≠ 0 →
    G s = (torsionOrder K : ℂ)⁻¹ * (heckeGammaFactor (heckeRealParity χ)
      (heckeComplexFreq χ) (heckeImagExp χ) s)⁻¹ *
      ∑ c : ClassGroup (𝓞 K), classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
        ((s - 1) * (fePair c).Λ₀ (s / 2) - (2 * (s - 1) / s) * (fePair c).f₀ + 2 * (fePair c).g₀)
  hG_eq_LSeries : ∀ s : ℂ, 1 < s.re →
    G s = (s - 1) *
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s
  hG1 : χ ≠ 1 → G 1 = 0

private theorem unfold_class_mellin_eq {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (c : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ_cop : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)))
    (hJ_cls : ClassGroup.mk0 J = c⁻¹) {s : ℂ} (hs : 1 < s.re) :
    (((χ.idealCharacter ⟨FractionalIdeal.mk0 K J, coe_mk0_mem_idealsPrimeTo hJ_cop⟩)⁻¹ : ℂˣ) : ℂ) *
      ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s) *
      mellin (fun u ↦ weightedMellinKernel (heckeRealParity χ) (heckeComplexFreq χ)
          (heckeImagExp χ) (unitFundamentalDomain K) (idealLattice K (FractionalIdeal.mk0 K J))
          (finiteCondLatticeWeight χ J) u -
        weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (unitFundamentalDomain K) (idealLattice K (FractionalIdeal.mk0 K J))
          (finiteCondLatticeWeight χ J)) (s / 2) =
    ((torsionOrder K : ℂ) * heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ)
      (heckeImagExp χ) s) *
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
        (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  have hv_sum := sum_mult_heckeImagExp_eq_zero χ
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  set classCoeff : ℂ :=
    (((χ.idealCharacter ⟨FractionalIdeal.mk0 K J, coe_mk0_mem_idealsPrimeTo hJ_cop⟩)⁻¹ : ℂˣ) : ℂ)
  rw [mellin_weightedMellinKernel_sub_const p m v hv_sum hD J zero_le_one
      (norm_finiteCondLatticeWeight_le_one hχ J) (finiteCondLatticeWeight_unit_compat hχ havg J) hs]
  have ha_val (a : idealSet K J) :
      finiteCondLatticeWeight χ J ⟨a.1, a.2.2⟩ * archChar p m v a.1 =
        (unitaryHeckeWeight χ hχ).1 ((idealSetEquivPrincipal K J a).1 : Ideal (𝓞 K)) := by
    set x0 : 𝓞 K := idealLatticePreimage J ⟨a.1, a.2.2⟩
    have hx0 := idealLatticePreimage_spec J ⟨a.1, a.2.2⟩
    have hI_eq : ((idealSetEquivPrincipal K J a).1 : Ideal (𝓞 K)) = Ideal.span {x0} :=
      idealSetEquivPrincipal_apply_fst a hx0.2
    have hx0_ne : x0 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero
      (idealSetEquivPrincipal K J a).1.1.2 (by rw [hI_eq, h0, Ideal.span_singleton_zero]; rfl)
    rw [finiteCondLatticeWeight_eq χ J ⟨a.1, a.2.2⟩ hx0.2, hI_eq]
    have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
        ∀ w ∈ (finiteConductorModulus χ).support, x0 ∉ w.asIdeal := by
      rw [Modulus.isCoprimeTo_iff]
      exact ⟨fun h w hw hmem ↦
          h.2 w hw (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)),
        fun h ↦ ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun w hw hdvd ↦
          h w hw ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd hdvd))⟩⟩
    by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
    · set xK : Kˣ := Units.mk0 (x0 : K) (by exact_mod_cast hx0_ne)
      have hprin : toPrincipalIdeal (𝓞 K) K xK = FractionalIdeal.mk0 K ⟨Ideal.span {x0},
          mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ :=
        Units.ext <| by rw [coe_toPrincipalIdeal]; simp [xK]
      have hxK_mem : toPrincipalIdeal (𝓞 K) K xK ∈ idealsPrimeTo (finiteConductorModulus χ) :=
        hprin ▸ coe_mk0_mem_idealsPrimeTo hcop
      rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
        finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
      change _ * archChar p m v (mixedEmbedding K (xK : K)) = _
      rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xK, ← Units.val_mul,
        ← idealCharacter_apply_toPrincipalIdeal_general χ xK hxK_mem]
      congr 2; exact Subtype.ext hprin
    · rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
        finiteCondWeightRing_apply_of_not_coprime χ (fun h ↦ hcop (hcop_iff.mpr h)), zero_mul]
  set F_I : {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} →
      ℂ := fun I ↦ (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
  have hFn : Summable fun I ↦ ‖F_I I‖ :=
    ((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm.subtype
      _).congr fun I ↦ by simp [F_I, idealTerm_def, cpow_neg, div_eq_mul_inv]
  have htsum_idealSet : (∑' a : idealSet K J,
        finiteCondLatticeWeight χ J ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
          ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) = (torsionOrder K : ℂ) * ∑' I, F_I I := by
    have h1_sum : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
    rw [show (∑' a : idealSet K J, finiteCondLatticeWeight χ J ⟨a.1, a.2.2⟩ *
          archChar p m v a.1 * ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
        ∑' a : idealSet K J, F_I (idealSetEquivPrincipal K J a).1 * 1 from
      tsum_congr fun a ↦ by
        rw [ha_val a, ← absNorm_idealSetEquivPrincipal_fst a, ofReal_natCast, mul_one],
      (idealSetEquivPrincipal K J).tsum_eq (fun q ↦ F_I q.1 * (1 : ℂ)),
      ← tsum_mul_tsum_of_summable_norm hFn h1_sum, tsum_const, torsionOrder, nsmul_eq_mul,
      mul_one, mul_comm]
  let e_dvd : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} ≃
      {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} :=
    (Equiv.subtypeEquivRight fun 𝔟 ↦ by
      rw [show (ClassGroup.mk0 𝔟 = c ↔ ClassGroup.mk0 (𝔟 * J) = 1) by
        rw [map_mul, hJ_cls, mul_inv_eq_one], ClassGroup.mk0_eq_one_iff]).trans <|
      ((Equiv.dvd J).subtypeEquiv (q := fun I ↦ IsPrincipal (I.1 : Ideal (𝓞 K)))
        fun 𝔟 ↦ by rw [Equiv.dvd_apply, Submonoid.coe_mul, mul_comm]; rfl).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J ∣ I)
        fun I : (Ideal (𝓞 K))⁰ ↦ IsPrincipal (I : Ideal (𝓞 K))).trans <|
      Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
  have htsum_dvd : (∑' I, F_I I) = (unitaryHeckeWeight χ hχ).1 (J : Ideal (𝓞 K)) *
      ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
        (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    rw [← e_dvd.tsum_eq, ← tsum_mul_left]; refine tsum_congr fun 𝔟 ↦ ?_
    have he_val : ((e_dvd 𝔟).1 : Ideal (𝓞 K)) = (J : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := rfl
    simp only [F_I, he_val, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]; ring
  rw [htsum_idealSet, htsum_dvd]
  have hcoeff_mul : classCoeff * (unitaryHeckeWeight χ hχ).1 (J : Ideal (𝓞 K)) = 1 := by
    rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hJ_cop]
    dsimp only [classCoeff]; rw [← Units.val_mul]
    exact congrArg Units.val (inv_mul_cancel (χ.idealCharacter ⟨FractionalIdeal.mk0 K J,
      coe_mk0_mem_idealsPrimeTo hJ_cop⟩))
  have hN_mul : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr (absNorm_pos_nz J).ne'), add_neg_cancel, cpow_zero]
  linear_combination heckeGammaFactor p m v s * (torsionOrder K : ℂ) *
    (∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
      (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
        (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
    ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) * hcoeff_mul + hN_mul)

private def mkNormalizedHeckeFE (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) : NormalizedHeckeFE χ hχ havg := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  have hv_sum := sum_mult_heckeImagExp_eq_zero χ
  set D := unitFundamentalDomain K
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  let J (c : ClassGroup (𝓞 K)) := (exists_rep_coprime χ c⁻¹).choose
  have hJ_cop (c) := (exists_rep_coprime χ c⁻¹).choose_spec.1
  have hJ_cls (c) := (exists_rep_coprime χ c⁻¹).choose_spec.2
  let 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M (c : ClassGroup (𝓞 K)) := idealLattice K (FractionalIdeal.mk0 K (J c))
  let L (c : ClassGroup (𝓞 K)) := idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0))
  let instQ (c : ClassGroup (𝓞 K)) : Fintype (M c ⧸ (L c).comap (M c).subtype) :=
    have _ : Finite (𝓞 K ⧸ χ.finiteConductor) :=
      Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
    @Fintype.ofFinite _
      (Finite.of_equiv _ (latticeQuotientEquivQuotient χ (J c) (hJ_cop c)).symm.toEquiv)
  let fePair (c : ClassGroup (𝓞 K)) : WeakFEPair ℂ :=
    let _ := instQ c
    stripWeightedFEPair p m v hv_sum hD (idealLattice_mul_le (J c) 𝔣0)
      (finiteCondLatticeWeight_add_mem χ (J c))
  let classCoeff (c : ClassGroup (𝓞 K)) : ℂ :=
    ((χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c), coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ : ℂˣ)
  let snum (s : ℂ) : ℂ := ∑ c : ClassGroup (𝓞 K),
    classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) *
      (s * (s - 1) * (fePair c).Λ₀ (s / 2) - 2 * (s - 1) * (fePair c).f₀ + 2 * s * (fePair c).g₀)
  let num0 (s : ℂ) : ℂ := ∑ c : ClassGroup (𝓞 K),
    classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) *
      ((s - 1) * (fePair c).Λ₀ (s / 2) + 2 * (fePair c).g₀)
  let G : ℂ → ℂ := if harmonicDeg p m = 0 ∧ v = 0 then
      fun s ↦ (torsionOrder K : ℂ)⁻¹ * dslope (fun z ↦ (heckeGammaFactor p m v z)⁻¹) 0 s * snum s
    else fun s ↦ (torsionOrder K : ℂ)⁻¹ * (heckeGammaFactor p m v s)⁻¹ * num0 s
  have hcpow_diff (c) :
      Differentiable ℂ (fun s : ℂ ↦ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) := fun _ ↦
    differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'))
  have hΛ₀_diff (c) : Differentiable ℂ (fun s : ℂ ↦ (fePair c).Λ₀ (s / 2)) :=
    (fePair c).differentiable_Λ₀.comp (differentiable_id.div_const 2)
  have hG_diff : Differentiable ℂ G := by
    dsimp only [G]; split_ifs
    · have hdsl : Differentiable ℂ (dslope (fun z ↦ (heckeGammaFactor p m v z)⁻¹) 0) :=
        differentiableOn_univ.mp <| (Complex.differentiableOn_dslope univ_mem).mpr
          (differentiable_heckeGammaFactor_inv p m v).differentiableOn
      exact (hdsl.const_mul _).mul (Differentiable.fun_sum fun c _ ↦
        ((hcpow_diff c).const_mul _).mul ((((differentiable_id.mul
          (differentiable_id.sub (differentiable_const 1))).mul (hΛ₀_diff c)).sub
            (((differentiable_id.sub (differentiable_const 1)).const_mul 2).mul
              (differentiable_const _))).add ((differentiable_id.const_mul 2).mul
                (differentiable_const _))))
    · exact ((differentiable_heckeGammaFactor_inv p m v).const_mul _).mul
        (Differentiable.fun_sum fun c _ ↦ ((hcpow_diff c).const_mul _).mul
          (((differentiable_id.sub (differentiable_const 1)).mul (hΛ₀_diff c)).add
            (differentiable_const _)))
  have hG_eq_fe (s : ℂ) (hs0 : s ≠ 0) :
      G s = (torsionOrder K : ℂ)⁻¹ * (heckeGammaFactor p m v s)⁻¹ *
        ∑ c : ClassGroup (𝓞 K), classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          ((s - 1) * (fePair c).Λ₀ (s / 2) - (2 * (s - 1) / s) * (fePair c).f₀ +
            2 * (fePair c).g₀) := by
    dsimp only [G]; split_ifs with h0
    · dsimp only
      rw [dslope_of_ne _ hs0, slope_def_field, heckeGammaFactor_zero_inv_eq_zero h0.1 h0.2,
        sub_zero, sub_zero, div_eq_inv_mul,
        show snum s = s * ∑ c : ClassGroup (𝓞 K),
          classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            ((s - 1) * (fePair c).Λ₀ (s / 2) - (2 * (s - 1) / s) * (fePair c).f₀ +
              2 * (fePair c).g₀) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by field_simp [hs0]]
      field_simp [hs0]
    · have hne : harmonicDeg p m ≠ 0 ∨ v ≠ 0 := by by_contra h; push Not at h; exact h0 h
      dsimp only [num0]; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [show (fePair c).f₀ = 0 from by
          dsimp only [fePair]; rw [stripWeightedFEPair_f₀]
          exact weightedMellinConst_eq_zero_of_deg_or_v hχ havg (J c) hne,
        mul_zero, sub_zero]
  have hG_eq_LSeries (s : ℂ) (hs : 1 < s.re) :
      G s = (s - 1) *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
    have hs_pos : 0 < s.re := zero_lt_one.trans hs
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have ht0 : (torsionOrder K : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (show 0 < torsionOrder K by rw [torsionOrder]; exact Nat.card_pos).ne'
    have hγ0 : heckeGammaFactor p m v s ≠ 0 := heckeGammaFactor_ne_zero_of_re_pos p m v hs_pos
    rw [hG_eq_fe s hs0]
    have hΦ_eq (c : ClassGroup (𝓞 K)) : ((s - 1) * (fePair c).Λ₀ (s / 2) -
        (2 * (s - 1) / s) * (fePair c).f₀ + 2 * (fePair c).g₀) =
        (s - 1) * mellin (fun u ↦ (fePair c).f u - (fePair c).f₀) (s / 2) := by
      have hhalf : (fePair c).k < (s / 2).re := by
        dsimp only [fePair]; rw [stripWeightedFEPair_k, div_ofNat_re]; linarith
      rw [((fePair c).hasMellin hhalf).2, WeakFEPair.Λ]
      dsimp only [fePair]; rw [stripWeightedFEPair_ε, stripWeightedFEPair_k]
      simp only [smul_eq_mul]
      have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := fun h ↦ hs1 (by linear_combination -2 * h)
      push_cast; field_simp [hs0, h1s]; ring
    have hunfold (c : ClassGroup (𝓞 K)) :
        classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) *
          mellin (fun u ↦ (fePair c).f u - (fePair c).f₀) (s / 2) =
        ((torsionOrder K : ℂ) * heckeGammaFactor p m v s) *
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      dsimp only [fePair]; simp only [stripWeightedFEPair_f, stripWeightedFEPair_f₀]
      exact unfold_class_mellin_eq hχ havg c (J c) (hJ_cop c) (hJ_cls c) hs
    have hL_eq : LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s =
        ∑ c : ClassGroup (𝓞 K), ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
          (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
      let e_fib := Equiv.sigmaFiberEquiv (f := ClassGroup.mk0 (R := 𝓞 K))
      have hsum_sig := e_fib.summable_iff.mpr hsum_all
      rw [LSeries_normCoeff K hsum_all, ← e_fib.tsum_eq]
      change (∑' q,
        (idealTerm K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction s ∘ e_fib) q) = _
      rw [Summable.tsum_sigma' (fun _ ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
        tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ tsum_congr fun _ ↦ by
        simp [e_fib, idealTerm_def, cpow_neg, div_eq_mul_inv]
    rw [show (∑ c : ClassGroup (𝓞 K), classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          ((s - 1) * (fePair c).Λ₀ (s / 2) - (2 * (s - 1) / s) * (fePair c).f₀ +
            2 * (fePair c).g₀)) =
        (s - 1) * ((torsionOrder K : ℂ) * heckeGammaFactor p m v s) *
          LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s by
      rw [hL_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hΦ_eq c]; linear_combination (s - 1) * hunfold c]
    field_simp [ht0, hγ0]
  have hG1 (hχ_ne : χ ≠ 1) : G 1 = 0 := by
    obtain ⟨G_pos, hGpos_an, hGpos_eq, hGpos1⟩ :=
      exists_analyticOnNhd_sub_one_mul_LSeries_normalized hχ havg
    have heq_nhds : G =ᶠ[𝓝 (2 : ℂ)] G_pos := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (by simp : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with z hz
      rw [hG_eq_LSeries z hz, hGpos_eq z hz]
    have hG_an : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} := fun z _ ↦ hG_diff.analyticAt z
    rw [hG_an.eqOn_of_preconnected_of_eventuallyEq hGpos_an
      (convex_halfSpace_re_gt 0).isPreconnected (by simp : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) heq_nhds
      (by simp : (1 : ℂ) ∈ {s : ℂ | 0 < s.re}), hGpos1 hχ_ne]
  exact ⟨J, instQ, fePair, fun c ↦ stripWeightedFEPair_k _ _ _ _ _ _ _,
    fun c ↦ stripWeightedFEPair_ε _ _ _ _ _ _ _,
    fun c u ↦ by dsimp only [fePair]; rw [stripWeightedFEPair_g, stripWeightedFEPair_g₀, ← mul_sub],
    classCoeff, G, hG_diff, hG_eq_fe, hG_eq_LSeries, hG1⟩

/-! ### 2. Global meromorphic continuation, holomorphy, and symmetries -/

private theorem LSeries_unitaryHeckeWeight_mul_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (t : ℝ) (s : ℂ) :
    LSeries (normCoeff K (unitaryHeckeWeight (χ * normPow K (I * t))
        (shift_mul_normPow_I_mul hχ t)).toIdealArithmeticFunction) s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) (s + I * t) := by
  rw [unitaryHeckeWeight_mul_normPow χ hχ t,
    funext (UnitaryIdealWeight.normCoeff_normTwist (I * t) (by simp) (unitaryHeckeWeight χ hχ))]
  exact LSeries.LSeries_mul_natCast_cpow_neg _ (I * t) s

/-- Congruence of `unitaryHeckeLFunctionC` in the unitary Hecke character argument. -/
theorem unitaryHeckeLFunctionC_congr_char {χ₁ χ₂ : HeckeCharacter K}
    (h : χ₁ = χ₂) (h₁ : χ₁.shift = 0) (h₂ : χ₂.shift = 0) :
    unitaryHeckeLFunctionC χ₁ h₁ = unitaryHeckeLFunctionC χ₂ h₂ := by subst h; rfl

private theorem normalized_unitaryHeckeLFunctionC_apply_of_ne_one
    {χ₀ : HeckeCharacter K} (hχ₀ : χ₀.shift = 0) (havg : heckeAvgImShift χ₀ = 0)
    (D : NormalizedHeckeFE χ₀ hχ₀ havg) {z : ℂ} (hz : z ≠ 1) :
    unitaryHeckeLFunctionC χ₀ hχ₀ z = D.G z / (z - 1) := by
  have hm (s : ℂ) : MeromorphicAt (fun w ↦ D.G w / (w - 1)) s :=
    (D.hG_diff.analyticAt s).meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hdiv : unitaryHeckeLFunctionC χ₀ hχ₀ = toMeromorphicNFOn (fun s ↦ D.G s / (s - 1)) univ :=
    meromorphicContinuation_eq_toMeromorphicNFOn hm
      (fun s hs ↦ (D.hG_diff.analyticAt s).div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr fun h ↦ by simp [h] at hs))
      (fun s hs ↦ by
        have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
        rw [D.hG_eq_LSeries s hs, mul_div_cancel_left₀ _ hs1])
  rw [hdiv]
  exact toMeromorphicNFOn_apply_of_analyticAt hm
    ((D.hG_diff.analyticAt z).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz))

private theorem normalized_shift_eq (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    let t₀ : ℝ := heckeAvgImShift χ
    let χ₀ : HeckeCharacter K := χ * normPow K (-(I * (t₀ : ℂ)))
    have hχ₀ : χ₀.shift = 0 := by simp [χ₀, shift_mul, shift_normPow, hχ]
    unitaryHeckeLFunctionC χ hχ = fun z ↦ unitaryHeckeLFunctionC χ₀ hχ₀ (z + I * (t₀ : ℂ)) := by
  intro t₀ χ₀ hχ₀
  have hχ₀_avg : heckeAvgImShift χ₀ = 0 := heckeAvgImShift_mul_normPow_neg χ
  have hχ_eq : χ = χ₀ * normPow K (I * (t₀ : ℂ)) := by
    dsimp only [χ₀]; rw [mul_assoc, ← normPow_add, neg_add_cancel, normPow_zero, mul_one]
  let D₀ := mkNormalizedHeckeFE χ₀ hχ₀ hχ₀_avg
  refine meromorphicContinuation_eq (fun z _ ↦ (meromorphicNFAt_comp_add_const_iff_meromorphicNFAt
      (f := unitaryHeckeLFunctionC χ₀ hχ₀) (c := I * (t₀ : ℂ))).mpr
      (meromorphicNFOn_unitaryHeckeLFunctionC χ₀ hχ₀ (mem_univ _))) fun z hz ↦ ?_
  have hz' : 1 < (z + I * (t₀ : ℂ)).re := by simpa using hz
  have hz1 : z + I * (t₀ : ℂ) ≠ 1 := fun h ↦ by simp [h] at hz'
  rw [normalized_unitaryHeckeLFunctionC_apply_of_ne_one hχ₀ hχ₀_avg D₀ hz1, D₀.hG_eq_LSeries _ hz',
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz1),
    ← LSeries_unitaryHeckeWeight_mul_normPow χ₀ hχ₀ t₀,
    show unitaryHeckeWeight (χ₀ * normPow K (I * (t₀ : ℂ))) (shift_mul_normPow_I_mul hχ₀ t₀) =
      unitaryHeckeWeight χ hχ from Subtype.ext (by simp [val_unitaryHeckeWeight, hχ_eq])]

/-- On `Re s > 1`, `unitaryHeckeLFunctionC χ hχ` agrees with the Dirichlet series of
`unitaryHeckeWeight χ hχ`. -/
theorem unitaryHeckeLFunctionC_eq_LSeries (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {s : ℂ} (hs : 1 < s.re) :
    unitaryHeckeLFunctionC χ hχ s =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
  set t₀ : ℝ := heckeAvgImShift χ; set χ₀ : HeckeCharacter K := χ * normPow K (-(I * (t₀ : ℂ)))
  have hχ₀ : χ₀.shift = 0 := by simp [χ₀, shift_mul, shift_normPow, hχ]
  have hχ₀_avg : heckeAvgImShift χ₀ = 0 := heckeAvgImShift_mul_normPow_neg χ
  have hχ_eq : χ = χ₀ * normPow K (I * (t₀ : ℂ)) := by
    dsimp only [χ₀]; rw [mul_assoc, ← normPow_add, neg_add_cancel, normPow_zero, mul_one]
  let D₀ := mkNormalizedHeckeFE χ₀ hχ₀ hχ₀_avg
  have hs' : 1 < (s + I * (t₀ : ℂ)).re := by simpa using hs
  have hs1 : s + I * (t₀ : ℂ) ≠ 1 := fun h ↦ by simp [h] at hs'
  rw [congrFun (normalized_shift_eq χ hχ) s,
    normalized_unitaryHeckeLFunctionC_apply_of_ne_one hχ₀ hχ₀_avg D₀ hs1, D₀.hG_eq_LSeries _ hs',
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1),
    ← LSeries_unitaryHeckeWeight_mul_normPow χ₀ hχ₀ t₀,
    show unitaryHeckeWeight (χ₀ * normPow K (I * (t₀ : ℂ))) (shift_mul_normPow_I_mul hχ₀ t₀) =
      unitaryHeckeWeight χ hχ from Subtype.ext (by simp [val_unitaryHeckeWeight, hχ_eq])]

/-- **Shift symmetry under imaginary norm powers**: twisting `χ` by `|·|^{i t}` shifts the
argument of `unitaryHeckeLFunctionC` by `+ i t` on the entire complex plane. -/
theorem unitaryHeckeLFunctionC_mul_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (t : ℝ) (s : ℂ) :
    unitaryHeckeLFunctionC (χ * normPow K (I * (t : ℂ))) (shift_mul_normPow_I_mul hχ t) s =
      unitaryHeckeLFunctionC χ hχ (s + I * (t : ℂ)) :=
  congrFun (meromorphicContinuation_eq
    (fun z _ ↦ (meromorphicNFAt_comp_add_const_iff_meromorphicNFAt
      (f := unitaryHeckeLFunctionC χ hχ) (c := I * (t : ℂ))).mpr
      (meromorphicNFOn_unitaryHeckeLFunctionC χ hχ (mem_univ _)))
    fun z hz ↦ by
      dsimp only [Function.comp_apply]
      rw [unitaryHeckeLFunctionC_eq_LSeries χ hχ (by simpa using hz),
        LSeries_unitaryHeckeWeight_mul_normPow χ hχ t z]) s

/-- **Entireness for non-norm-power unitary Hecke characters**: if `χ` is not of the form
`normPow K (I * t)`, then `unitaryHeckeLFunctionC χ hχ` is differentiable on all of `ℂ`. -/
theorem differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) :
    Differentiable ℂ (unitaryHeckeLFunctionC χ hχ) := by
  set t₀ : ℝ := heckeAvgImShift χ; set χ₀ : HeckeCharacter K := χ * normPow K (-(I * (t₀ : ℂ)))
  have hχ₀ : χ₀.shift = 0 := by simp [χ₀, shift_mul, shift_normPow, hχ]
  have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hnt t₀ <| by
    have hmul := congrArg (· * normPow K (I * (t₀ : ℂ))) h1
    dsimp only [χ₀] at hmul
    rwa [mul_assoc, ← normPow_add, neg_add_cancel, normPow_zero, mul_one, one_mul] at hmul
  let D₀ := mkNormalizedHeckeFE χ₀ hχ₀ (heckeAvgImShift_mul_normPow_neg χ)
  have hdsl_diff : Differentiable ℂ (dslope D₀.G 1) :=
    differentiableOn_univ.mp <| (Complex.differentiableOn_dslope univ_mem).mpr
      D₀.hG_diff.differentiableOn
  have hdsl_eq : unitaryHeckeLFunctionC χ₀ hχ₀ = dslope D₀.G 1 :=
    meromorphicContinuation_eq (fun z _ ↦ (hdsl_diff.analyticAt z).meromorphicNFAt) fun s hs ↦ by
      have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
      rw [dslope_of_ne _ hs1, slope_def_field, D₀.hG1 hχ₀_ne, sub_zero, D₀.hG_eq_LSeries s hs,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)]
  rw [normalized_shift_eq χ hχ, hdsl_eq]
  exact hdsl_diff.comp (differentiable_id.add (differentiable_const _))

/-- **Analyticity away from the possible pole**: `unitaryHeckeLFunctionC χ hχ` is analytic at `s`
whenever `s ≠ 1 - I * t` for any `t : ℝ` with `χ = normPow K (I * t)`. -/
theorem analyticAt_unitaryHeckeLFunctionC_of_ne_pole
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ}
    (hs : ∀ t : ℝ, χ = normPow K (I * (t : ℂ)) → s ≠ 1 - I * (t : ℂ)) :
    AnalyticAt ℂ (unitaryHeckeLFunctionC χ hχ) s := by
  by_cases hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))
  · exact (differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow hχ hnt).analyticAt s
  · push Not at hnt; obtain ⟨t, ht⟩ := hnt
    have hne1 : s + I * (t : ℂ) - 1 ≠ 0 := fun h ↦ hs t ht (by linear_combination h)
    let D₁ := mkNormalizedHeckeFE (1 : HeckeCharacter K) shift_one heckeAvgImShift_one
    have han_1 : AnalyticAt ℂ (unitaryHeckeLFunctionC 1 shift_one) (s + I * (t : ℂ)) :=
      ((D₁.hG_diff.analyticAt _).div (analyticAt_id.sub analyticAt_const) hne1).congr <| by
        filter_upwards [isOpen_ne.mem_nhds (sub_ne_zero.mp hne1)] with z hz
        exact (normalized_unitaryHeckeLFunctionC_apply_of_ne_one shift_one
          heckeAvgImShift_one D₁ hz).symm
    have ht1 : χ = (1 : HeckeCharacter K) * normPow K (I * (t : ℂ)) := by rw [one_mul]; exact ht
    rw [show unitaryHeckeLFunctionC χ hχ =
        fun z ↦ unitaryHeckeLFunctionC 1 shift_one (z + I * (t : ℂ)) from funext fun z ↦ by
      rw [unitaryHeckeLFunctionC_congr_char ht1 hχ (shift_mul_normPow_I_mul shift_one t),
        unitaryHeckeLFunctionC_mul_normPow 1 shift_one t z]]
    exact AnalyticAt.comp (g := unitaryHeckeLFunctionC 1 shift_one)
      (f := fun z ↦ z + I * (t : ℂ)) han_1 (analyticAt_id.add analyticAt_const)

/-- For the trivial character `1`, `unitaryHeckeLFunctionC` equals the continued Dedekind zeta
function `dedekindZetaC K`. -/
theorem unitaryHeckeLFunctionC_one_eq_dedekindZetaC :
    unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one = dedekindZetaC K := by
  rw [unitaryHeckeLFunctionC_def, dedekindZetaC_def, unitaryHeckeWeight_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_one]
  exact meromorphicContinuation_congr fun s _ ↦ (dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- **Conjugation symmetry**: the Hecke L-function of `χ⁻¹` at `conj s` is the complex conjugate of
the Hecke L-function of `χ` at `s`, on the entire complex plane. -/
theorem unitaryHeckeLFunctionC_inv_conj (χ : HeckeCharacter K) (hχ : χ.shift = 0) (s : ℂ) :
    unitaryHeckeLFunctionC χ⁻¹ (by rw [shift_inv, hχ, neg_zero]) (starRingEnd ℂ s) =
      starRingEnd ℂ (unitaryHeckeLFunctionC χ hχ s) := by
  set hχ_inv : χ⁻¹.shift = 0 := by rw [shift_inv, hχ, neg_zero]
  suffices hfun : unitaryHeckeLFunctionC χ⁻¹ hχ_inv = conj ∘ unitaryHeckeLFunctionC χ hχ ∘ conj by
    simpa [Function.comp_def] using congrFun hfun (conj s)
  have hnf_conj : MeromorphicNFOn (conj ∘ unitaryHeckeLFunctionC χ hχ ∘ conj) univ := fun x _ ↦ by
    rw [meromorphicNFAt_iff_analyticAt_or]
    rcases (meromorphicNFAt_iff_analyticAt_or).mp
        (meromorphicNFOn_unitaryHeckeLFunctionC χ hχ (mem_univ (conj x))) with
      han | ⟨hmero, hord, hval⟩
    · exact Or.inl (TauCeti.analyticAt_conj_conj_iff.mpr han)
    · exact Or.inr ⟨TauCeti.meromorphicAt_conj_conj_iff.mpr hmero,
        by rwa [TauCeti.meromorphicOrderAt_conj_conj], by simp [Function.comp_def, hval]⟩
  refine meromorphicContinuation_eq hnf_conj fun z hz ↦ ?_
  simp only [Function.comp_def]
  rw [unitaryHeckeLFunctionC_eq_LSeries χ hχ (by simpa using hz),
    show (unitaryHeckeWeight χ⁻¹ hχ_inv).toIdealArithmeticFunction =
      star (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction from funext fun I ↦ by
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply, Pi.star_apply,
        UnitaryIdealWeight.toIdealArithmeticFunction_apply, unitaryHeckeWeight_inv χ hχ]
      simp [UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply]]
  simpa using (LSeries_normCoeff_star K
    (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction (conj z)).symm

/-- **Agreement with primitive ray class L-functions**: for any ray class character `η` of modulus
`𝔪`, the global Hecke L-function of `ofRayClassCharacter 𝔪 η` equals `heckeLFunctionC` of the
underlying primitive ray class character `PrimitiveRayClassCharacter.of η`. -/
theorem unitaryHeckeLFunctionC_ofRayClassCharacter {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    unitaryHeckeLFunctionC (ofRayClassCharacter 𝔪 η) (shift_ofRayClassCharacter η) =
      heckeLFunctionC (PrimitiveRayClassCharacter.of η).character := by
  set ψ := PrimitiveRayClassCharacter.of η; set χ := ofRayClassCharacter 𝔪 η
  have hχ_eq : χ = ofRayClassCharacter ψ.conductor ψ.character := by
    conv_lhs => rw [show χ = ofRayClassCharacter 𝔪 η from rfl,
      ← PrimitiveRayClassCharacter.induced_character_of η]
    exact ofRayClassCharacter_induced _ _
  have hfin := isFiniteOrder_ofRayClassCharacter η
  have hcond_eq : χ.finiteConductor = ψ.conductor.finitePart := by
    rw [← finitePart_conductor hfin, conductor_ofRayClassCharacter η hfin,
      PrimitiveRayClassCharacter.conductor_of η]
  have hsupp_eq : (finiteConductorModulus χ).support = ψ.conductor.support := by
    ext v; rw [mem_support_finiteConductorModulus_iff, Modulus.mem_support_iff, hcond_eq]
  have hw_eq : unitaryHeckeWeight χ (shift_ofRayClassCharacter η) =
      ψ.character.toUnitaryIdealWeight := by
    apply Subtype.ext; apply MultiplicativeIdealWeight.ext_heightOneSpectrum; intro v
    rw [val_unitaryHeckeWeight, RayClassCharacter.val_toUnitaryIdealWeight]
    by_cases hv : v ∈ ψ.conductor.support
    · rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ fun hcop ↦
          (Modulus.isCoprimeTo_iff.mp hcop).2 v (hsupp_eq ▸ hv) dvd_rfl,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo ψ.character
          fun h ↦ (Ideal.isPrimeTo_asIdeal_iff.mp h) hv]
    · obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (v.adicCompletion K)
      rw [heckeMultiplicativeWeight_apply_prime χ (fun hdvd ↦
            hv (hsupp_eq ▸ (mem_support_finiteConductorModulus_iff χ v).mpr hdvd)) ϖ
          (v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ),
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo ψ.character
          (Ideal.isPrimeTo_asIdeal_iff.mpr hv), hχ_eq,
        finiteComponent_ofRayClassCharacter_of_isUniformizer ψ.character hv hϖ]
  rw [unitaryHeckeLFunctionC_def, heckeLFunctionC_def, hw_eq]

/-! ### 3. Polynomial vertical-strip bounds on `-1/2 ≤ Re s ≤ 3/2` -/

private theorem stripCosetWeight_unit_compat {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (J : (Ideal (𝓞 K))⁰) (b : ℕ+) (J_dual : (Ideal (𝓞 K))⁰)
    [instQ : Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)]
    (hmem_dual : ∀ x : idealLattice K (FractionalIdeal.mk0 K J_dual),
      traceToEuclidean K ((b : ℝ)⁻¹ • (x : mixedSpace K)) ∈
        mixedDual K (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))))
    (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J_dual)) :
    stripCosetWeight (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
        (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
        (traceToEuclidean K ((b : ℝ)⁻¹ •
          ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J_dual) x : mixedSpace K)))) *
        archChar (heckeRealParity χ) (-(heckeComplexFreq χ)) (-(heckeImagExp χ))
          (u • (x : mixedSpace K)) =
      stripCosetWeight (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
        (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
        (traceToEuclidean K ((b : ℝ)⁻¹ • (x : mixedSpace K))) *
        archChar (heckeRealParity χ) (-(heckeComplexFreq χ)) (-(heckeImagExp χ))
          (x : mixedSpace K) := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  let 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M := idealLattice K (FractionalIdeal.mk0 K J)
  let L := idealLattice K (FractionalIdeal.mk0 K (J * 𝔣0))
  have hLM : L ≤ M := idealLattice_mul_le J 𝔣0
  set ξ : mixedSpace K := traceToEuclidean K ((b : ℝ)⁻¹ • (x : mixedSpace K))
  have hξ : ξ ∈ mixedDual K L := hmem_dual x
  let actFun (w : (𝓞 K)ˣ) (q : M ⧸ L.comap M.subtype) : M ⧸ L.comap M.subtype :=
    Quotient.liftOn' q (fun z : M ↦ Submodule.Quotient.mk (p := L.comap M.subtype)
      (w.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z)) fun a b hab ↦ by
        rw [Submodule.Quotient.eq]
        have hsub : a - b ∈ L.comap M.subtype := (Submodule.quotientRel_def _).mp hab
        change ((w.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) a : mixedSpace K) -
          (w.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) b : mixedSpace K)) ∈ L
        rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
          unitSMul_smul, unitSMul_smul, ← mul_sub, ← unitSMul_smul]
        exact (w.unitSMul_mem_idealLattice_iff
          (FractionalIdeal.mk0 K (J * 𝔣0)) (a.1 - b.1)).mpr hsub
  let actQ : (M ⧸ L.comap M.subtype) ≃ (M ⧸ L.comap M.subtype) :=
    { toFun := actFun u
      invFun := actFun u⁻¹
      left_inv := fun q ↦ Quotient.inductionOn' q fun z ↦ congrArg Submodule.Quotient.mk <|
        Subtype.ext <| by
          change (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
            (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z) : mixedSpace K) = z.1
          rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
            inv_smul_smul]
      right_inv := fun q ↦ Quotient.inductionOn' q fun z ↦ congrArg Submodule.Quotient.mk <|
        Subtype.ext <| by
          change (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
            (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) z) : mixedSpace K) = z.1
          rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
            smul_inv_smul] }
  have hactQ (q : M ⧸ L.comap M.subtype) : actQ q = Submodule.Quotient.mk
      ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) q.out) := by
    have hq := (Submodule.Quotient.mk_out q).symm
    conv_lhs => rw [hq]
    rfl
  have hsmul_compat (q : M ⧸ L.comap M.subtype) :
      let uq : M := (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) q.out
      let q' : M ⧸ L.comap M.subtype := Submodule.Quotient.mk uq
      finiteCondLatticeWeight χ J q'.out *
          exp (2 * (Real.pi : ℂ) * I * (mixedInner K (q'.out : mixedSpace K) ξ : ℂ)) =
        finiteCondLatticeWeight χ J uq *
          exp (2 * (Real.pi : ℂ) * I * (mixedInner K (uq : mixedSpace K) ξ : ℂ)) := by
    intro uq q'
    have hdiff : q'.out - uq ∈ L.comap M.subtype :=
      (Submodule.Quotient.eq (L.comap M.subtype)).mp (Submodule.Quotient.mk_out q')
    have hwt : finiteCondLatticeWeight χ J q'.out = finiteCondLatticeWeight χ J uq := by
      conv_lhs => rw [show q'.out = uq + ⟨(q'.out - uq : M).1, hLM hdiff⟩ from
        Subtype.ext (by simp)]
      exact finiteCondLatticeWeight_add_mem χ J uq ⟨(q'.out - uq : M).1, hdiff⟩
    obtain ⟨k, hk⟩ := (mem_mixedDual.mp hξ) (q'.out - uq : M).1 hdiff
    have hinner : mixedInner K (q'.out : mixedSpace K) ξ =
        mixedInner K (uq : mixedSpace K) ξ + k := by
      have : mixedInner K (q'.out : mixedSpace K) ξ - mixedInner K (uq : mixedSpace K) ξ = k := by
        rw [← mixedInnerBilin_apply, ← mixedInnerBilin_apply, ← LinearMap.sub_apply, ← map_sub,
          mixedInnerBilin_apply]; exact hk
      linarith
    rw [hwt, hinner, ofReal_add, ofReal_intCast, mul_add, exp_add,
      show 2 * (Real.pi : ℂ) * I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * I) by ring,
      exp_int_mul_two_pi_mul_I k, mul_one]
  have hu_norm : mixedEmbedding.norm (mixedEmbedding K ((u : 𝓞 K) : K)) ≠ 0 := by
    rw [mixedEmbedding.norm_eq_norm]
    exact Rat.cast_ne_zero (α := ℝ).mpr (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr
      (by exact_mod_cast Units.ne_zero u)))
  have harch_ne : archChar p m v (mixedEmbedding K ((u : 𝓞 K) : K)) ≠ 0 := fun h0 ↦ by
    have h1 := norm_archChar p m v hu_norm; rw [h0, norm_zero] at h1; norm_num at h1
  have hwt_u (z : M) :
      finiteCondLatticeWeight χ J ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) z) *
          archChar p m v (mixedEmbedding K ((u : 𝓞 K) : K)) = finiteCondLatticeWeight χ J z := by
    by_cases hz0 : (z : mixedSpace K) = 0
    · rw [show z = 0 from Subtype.ext hz0,
        show (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) 0 = 0 from
          Subtype.ext (by simp [Units.unitSMulIdealLatticeEquiv_apply])]
      by_cases h𝔣 : χ.finiteConductor = ⊤
      · rw [archChar_unit_eq_one_of_finiteConductor_eq_top hχ havg h𝔣 u, mul_one]
      · rw [finiteCondLatticeWeight_zero_eq_zero_of_ne_top h𝔣 J, zero_mul]
    · have hz_norm : mixedEmbedding.norm (z : mixedSpace K) ≠ 0 := by
        obtain ⟨α, _, hα⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp z.2
        have hα0 : α ≠ 0 := fun h ↦ hz0 (by rw [← hα, h, map_zero])
        rw [← hα, mixedEmbedding.norm_eq_norm]
        exact Rat.cast_ne_zero (α := ℝ).mpr (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hα0))
      have harch_z_ne : archChar p m v (z : mixedSpace K) ≠ 0 := fun h0 ↦ by
        have h1 := norm_archChar p m v hz_norm; rw [h0, norm_zero] at h1; norm_num at h1
      have hcompat := finiteCondLatticeWeight_unit_compat hχ havg J u z
      rw [unitSMul_smul, archChar_mul] at hcompat
      exact mul_right_cancel₀ harch_z_ne (by linear_combination hcompat)
  have hc_pull_eq : stripCosetWeight L M (finiteCondLatticeWeight χ J)
      (traceToEuclidean K ((b : ℝ)⁻¹ •
        ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J_dual) x : mixedSpace K)))) =
      archChar p m v (mixedEmbedding K ((u : 𝓞 K) : K)) *
        stripCosetWeight L M (finiteCondLatticeWeight χ J) ξ := by
    rw [stripCosetWeight_def, stripCosetWeight_def,
      ← Equiv.sum_comp actQ (fun q ↦ finiteCondLatticeWeight χ J q.out *
        exp (2 * (Real.pi : ℂ) * I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hactQ q, hsmul_compat q,
      show mixedInner K (q.out : mixedSpace K) (traceToEuclidean K ((b : ℝ)⁻¹ •
          ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J_dual) x : mixedSpace K)))) =
        mixedInner K (((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) q.out :
          M) : mixedSpace K) ξ by
        rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
          show (b : ℝ)⁻¹ • (u • (x : mixedSpace K)) = u • ((b : ℝ)⁻¹ • (x : mixedSpace K)) by
            rw [unitSMul_smul, unitSMul_smul, mul_smul_comm],
          mixedInner_unit_smul_traceToEuclidean u], ← hwt_u q.out]; ring
  change stripCosetWeight L M (finiteCondLatticeWeight χ J) _ * _ =
    stripCosetWeight L M (finiteCondLatticeWeight χ J) ξ * _
  rw [hc_pull_eq, unitSMul_smul, archChar_mul, archChar_neg_eq_inv p m v hu_norm]
  field_simp [harch_ne]

private theorem dual_weightedMellin_eq
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0)
    (D : Set (realSpace K)) {L : Submodule ℤ (mixedSpace K)}
    (b : ℕ+) (J_dual : (Ideal (𝓞 K))⁰)
    (e_lat : idealLattice K (FractionalIdeal.mk0 K J_dual) ≃ mixedDual K L)
    (he_lat : ∀ x, (e_lat x : mixedSpace K) = traceToEuclidean K ((b : ℝ)⁻¹ • (x : mixedSpace K)))
    (c_w : mixedDual K L → ℂ) :
    let α : ℝ := ((16 : ℝ) ^ nrComplexPlaces K) / ((b : ℝ) ^ (2 * Module.finrank ℚ K))
    let D_dual : Set (realSpace K) := (traceShift K * ·) '' D⁻¹
    let γ : ℂ := ((b : ℂ)⁻¹ ^ harmonicDeg p m *
        ∏ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) ^ (m w).natAbs) *
      ((archWeight p (-m) (-v) (traceShift K))⁻¹ *
        ((α : ℂ) ^ (-(harmonicDeg p m : ℂ) / (2 * (Module.finrank ℚ K : ℂ)))))
    (∀ u : ℝ, 0 < u →
      weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L) c_w u =
        γ * weightedMellinKernel p (-m) (-v) D_dual
          (idealLattice K (FractionalIdeal.mk0 K J_dual)) (fun x ↦ c_w (e_lat x)) (α * u)) ∧
    weightedMellinConst p m (-v) D⁻¹ (mixedDual K L) c_w =
      γ * weightedMellinConst p (-m) (-v) D_dual
        (idealLattice K (FractionalIdeal.mk0 K J_dual)) (fun x ↦ c_w (e_lat x)) := by
  intro α D_dual γ
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr b.pos
  have hα_pos : 0 < α := by positivity
  set d_sh : realSpace K := traceShift K
  have hd_sh_mem : d_sh ∈ normOneSurface K := traceShift_mem_normOneSurface
  set c_sh : normOneSurface K := ⟨d_sh, hd_sh_mem⟩
  have hpre : surfaceMul c_sh ⁻¹' (Subtype.val ⁻¹' D_dual) = Subtype.val ⁻¹' D⁻¹ := by
    ext x; simp only [mem_preimage, surfaceMul_apply, D_dual]
    exact Function.Injective.mem_set_image fun _ _ hy ↦ funext fun w ↦
      mul_left_cancel₀ ((mem_normOneSurface.mp hd_sh_mem).1 w).ne' (congrFun hy w)
  have hpos_d : ∀ w, 0 < d_sh w := (mem_normOneSurface.mp hd_sh_mem).1
  have hd_wt_ne : archWeight p (-m) (-v) d_sh ≠ 0 := by
    rw [archWeight_def, Finset.prod_ne_zero_iff]
    exact fun w _ ↦ cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (hpos_d w).ne'))
  set γ_harm : ℂ := ((b : ℂ)⁻¹ ^ harmonicDeg p m *
    ∏ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) ^ (m w).natAbs)
  set γ_wt : ℂ := (archWeight p (-m) (-v) d_sh)⁻¹ *
    ((α : ℂ) ^ (-(harmonicDeg p m : ℂ) / (2 * (Module.finrank ℚ K : ℂ))))
  have hγ_eq : γ = γ_harm * γ_wt := rfl
  rw [hγ_eq]
  constructor
  · intro u hu
    have hpt (x : normOneSurface K) :
        weightedLatticeTheta p m (-v) (mixedDual K L) c_w (surfaceScale x.1 u) =
          (γ_harm * γ_wt) * weightedLatticeTheta p (-m) (-v)
            (idealLattice K (FractionalIdeal.mk0 K J_dual)) (fun z ↦ c_w (e_lat z))
            (surfaceScale (surfaceMul c_sh x).1 (α * u)) := by
      have hscale_eq : (fun w ↦ (mult w : ℝ) ^ 2 / (b : ℝ) ^ 2) * surfaceScale x.1 u =
          surfaceScale (surfaceMul c_sh x).1 (α * u) := by
        ext w; simp only [Pi.mul_apply, surfaceScale_apply, surfaceMul_apply, c_sh, d_sh,
          traceShift_apply, α]
        have hpos16 : (0 : ℝ) < (16 : ℝ) ^ nrComplexPlaces K := by positivity
        have hposb : (0 : ℝ) < (b : ℝ) ^ (2 * Module.finrank ℚ K) := by positivity
        have hdim_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
        have hrpow_b : ((b : ℝ) ^ (2 * Module.finrank ℚ K)) ^ ((Module.finrank ℚ K : ℝ)⁻¹) =
            (b : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; push_cast
          rw [mul_assoc, mul_inv_cancel₀ hdim_ne, mul_one, Real.rpow_two]
        rw [one_div, Real.mul_rpow (div_nonneg hpos16.le hposb.le) hu.le,
          Real.div_rpow hpos16.le hposb.le, hrpow_b]
        field_simp [hb_pos.ne', (Real.rpow_pos_of_pos hpos16 _).ne']
      have harchG (z : mixedSpace K) :
          archGaussian (surfaceScale x.1 u) (traceToEuclidean K ((b : ℝ)⁻¹ • z)) =
            archGaussian (surfaceScale (surfaceMul c_sh x).1 (α * u)) z := by
        rw [← hscale_eq, archGaussian_apply, archGaussian_apply]; congr 3
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [normAtPlace_traceToEuclidean, normAtPlace_smul,
          abs_of_nonneg (inv_nonneg.mpr hb_pos.le)]; simp only [Pi.mul_apply]; ring
      have htsum : (∑' ξ : mixedDual K L,
            c_w ξ * archGaussianHarmonic p m (surfaceScale x.1 u) ξ.1) =
          γ_harm * ∑' z : idealLattice K (FractionalIdeal.mk0 K J_dual),
            c_w (e_lat z) * archGaussianHarmonic p (-m)
              (surfaceScale (surfaceMul c_sh x).1 (α * u)) z.1 := by
        rw [← e_lat.tsum_eq, ← tsum_mul_left]; refine tsum_congr fun z ↦ ?_
        rw [archGaussianHarmonic_apply, archGaussianHarmonic_apply, he_lat, harchG,
          harmonicPoly_traceToEuclidean_smul]
        simp only [γ_harm, ofReal_inv, ofReal_natCast]; ring
      have hwt_ratio : archWeight p m (-v) (surfaceScale x.1 u) = γ_wt *
          archWeight p (-m) (-v) (surfaceScale (surfaceMul c_sh x).1 (α * u)) := by
        rw [← archWeight_neg_m p m (-v),
          archWeight_surfaceScale p (-m) (-v) hnegv (mem_normOneSurface.mp x.2).1 hu,
          archWeight_surfaceScale p (-m) (-v) hnegv
            (mem_normOneSurface.mp (surfaceMul c_sh x).2).1 (mul_pos hα_pos hu),
          harmonicDeg_neg_m, surfaceMul_apply,
          archWeight_mul p (-m) (-v) hpos_d (mem_normOneSurface.mp x.2).1,
          ofReal_mul, mul_cpow_ofReal_nonneg hα_pos.le hu.le]
        have hα_cancel : (α : ℂ) ^ (-(harmonicDeg p m : ℂ) / (2 * (Module.finrank ℚ K : ℂ))) *
            (α : ℂ) ^ ((harmonicDeg p m : ℂ) / (2 * (Module.finrank ℚ K : ℂ))) = 1 := by
          rw [← cpow_add _ _ (ofReal_ne_zero.mpr hα_pos.ne'), show _ + _ = (0 : ℂ) by ring,
            cpow_zero]
        dsimp only [γ_wt]
        calc _ = ((archWeight p (-m) (-v) d_sh)⁻¹ * archWeight p (-m) (-v) d_sh) *
              ((α : ℂ) ^ (-(harmonicDeg p m : ℂ) / (2 * (Module.finrank ℚ K : ℂ))) *
                (α : ℂ) ^ ((harmonicDeg p m : ℂ) / (2 * (Module.finrank ℚ K : ℂ)))) *
              (archWeight p (-m) (-v) x.1 *
                (u : ℂ) ^ ((harmonicDeg p m : ℂ) / (2 * (Module.finrank ℚ K : ℂ)))) := by
              rw [inv_mul_cancel₀ hd_wt_ne, hα_cancel, one_mul, one_mul]
          _ = _ := by ring
      rw [weightedLatticeTheta_def, weightedLatticeTheta_def, htsum, hwt_ratio]; ring
    rw [weightedMellinKernel_def, weightedMellinKernel_def,
      integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, ← hpre,
      (measurePreserving_surfaceMul c_sh).setIntegral_preimage_emb
        (surfaceMul c_sh).measurableEmbedding (fun y : normOneSurface K ↦
          weightedLatticeTheta p (-m) (-v) (idealLattice K (FractionalIdeal.mk0 K J_dual))
            (fun z ↦ c_w (e_lat z)) (surfaceScale y.1 (α * u)))]
  · rw [weightedMellinConst_def, weightedMellinConst_def, harmonicDeg_neg_m]; split_ifs with hdeg
    · have hγ_harm : γ_harm = 1 := by
        dsimp only [γ_harm]; rw [hdeg, pow_zero, one_mul]
        exact Finset.prod_eq_one fun w _ ↦ by
          have := harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w.1
          rw [harmonicPlaceDeg_isComplex] at this; rw [this, pow_zero]
      have hγ_wt : γ_wt = (archWeight p (-m) (-v) d_sh)⁻¹ := by dsimp only [γ_wt]; rw [hdeg]; simp
      have he0 : e_lat 0 = 0 := Subtype.ext <| by simp [he_lat]
      have hint_eq : (∫ x in Subtype.val ⁻¹' D⁻¹, archWeight p m (-v) x.1 ∂surfaceHaar K) =
          (archWeight p (-m) (-v) d_sh)⁻¹ *
            ∫ x in Subtype.val ⁻¹' D_dual, archWeight p (-m) (-v) x.1 ∂surfaceHaar K := by
        symm
        rw [← (measurePreserving_surfaceMul c_sh).setIntegral_preimage_emb
            (surfaceMul c_sh).measurableEmbedding
            (fun y : normOneSurface K ↦ archWeight p (-m) (-v) y.1), hpre,
          integral_congr_ae (Eventually.of_forall fun x : normOneSurface K ↦ by
            rw [surfaceMul_apply, archWeight_mul p (-m) (-v) hpos_d (mem_normOneSurface.mp x.2).1]),
          integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hd_wt_ne, one_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ archWeight_neg_m p m (-v) x.1)
      rw [hγ_harm, hγ_wt, one_mul, he0, hint_eq]; ring
    · rw [mul_zero]

private theorem exists_dual_mellin_bound (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (D₀ : NormalizedHeckeFE χ hχ havg)
    (c : ClassGroup (𝓞 K)) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re = -1 / 2 →
      ‖(D₀.fePair c).Λ (s / 2)‖ ≤
        C * ‖heckeGammaFactor (heckeRealParity χ) (-(heckeComplexFreq χ))
          (-(heckeImagExp χ)) (1 - s)‖ := by
  set p := heckeRealParity χ; set m := heckeComplexFreq χ; set v := heckeImagExp χ
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 := sum_mult_heckeImagExp_eq_zero χ
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv_sum, neg_zero]
  set D := unitFundamentalDomain K
  have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
  let 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M := idealLattice K (FractionalIdeal.mk0 K (D₀.J c))
  let L := idealLattice K (FractionalIdeal.mk0 K (D₀.J c * 𝔣0))
  let _ := D₀.instFintypeQ c
  set I_L : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K (D₀.J c * 𝔣0)
  let I_dual : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 _ (FractionalIdeal.dual_ne_zero ℤ ℚ I_L.ne_zero)
  obtain ⟨b, J_dual, hI_dual_eq⟩ := exists_pnat_mul_fractionalIdeal_eq_coeIdeal I_dual
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr b.pos
  let scaleMap : mixedSpace K →ₗ[ℤ] mixedSpace K :=
    ((traceToEuclidean K).toLinearMap.comp
      (LinearMap.lsmul ℝ (mixedSpace K) ((b : ℝ)⁻¹))).restrictScalars ℤ
  have hscale_inj : Function.Injective scaleMap :=
    (traceToEuclidean K).injective.comp
      (smul_right_injective (mixedSpace K) (inv_ne_zero hb_pos.ne'))
  have hsm_emb (β : K) : mixedEmbedding K ((b : K)⁻¹ * β) = (b : ℝ)⁻¹ • mixedEmbedding K β := by
    rw [map_mul]; ext w <;> simp [smul_eq_mul, real_smul, map_inv₀, map_natCast]
  have hdual_map : mixedDual K L =
      (idealLattice K (FractionalIdeal.mk0 K J_dual)).map scaleMap := by
    rw [mixedDual_idealLattice (I := I_L) (J := I_dual) rfl]
    ext ξ; simp only [Submodule.mem_map, LinearMap.coe_restrictScalars]; constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨α, hα, rfl⟩ := (mem_idealLattice K I_dual).mp hy
      rw [SetLike.mem_coe, hI_dual_eq, FractionalIdeal.mem_singleton_mul] at hα
      obtain ⟨β, hβ, rfl⟩ := hα
      refine ⟨mixedEmbedding K β, (mem_idealLattice K _).mpr ⟨β, hβ, rfl⟩, ?_⟩
      change traceToEuclidean K ((b : ℝ)⁻¹ • mixedEmbedding K β) =
        traceToEuclidean K (mixedEmbedding K ((b : K)⁻¹ * β)); rw [hsm_emb]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨β, hβ, rfl⟩ := (mem_idealLattice K _).mp hx
      refine ⟨(b : ℝ)⁻¹ • mixedEmbedding K β, (mem_idealLattice K I_dual).mpr
        ⟨(b : K)⁻¹ * β, ?_, hsm_emb β⟩, rfl⟩
      rw [SetLike.mem_coe, hI_dual_eq, FractionalIdeal.mem_singleton_mul]; exact ⟨β, hβ, rfl⟩
  let e_lat : idealLattice K (FractionalIdeal.mk0 K J_dual) ≃ mixedDual K L :=
    (equivMapOfInjective scaleMap hscale_inj _).toEquiv.trans
      (Equiv.subtypeEquivRight fun ξ ↦ by rw [hdual_map])
  have he_lat (x : idealLattice K (FractionalIdeal.mk0 K J_dual)) :
      (e_lat x : mixedSpace K) = traceToEuclidean K ((b : ℝ)⁻¹ • (x : mixedSpace K)) := rfl
  let c_w : mixedDual K L → ℂ := fun ξ ↦
    stripCosetWeight L M (finiteCondLatticeWeight χ (D₀.J c)) ξ.1
  let c_pull (x : idealLattice K (FractionalIdeal.mk0 K J_dual)) : ℂ := c_w (e_lat x)
  set B_c : ℝ := ∑ q : M ⧸ L.comap M.subtype, ‖finiteCondLatticeWeight χ (D₀.J c) q.out‖
  have hB_c : 0 ≤ B_c := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc_pull_bdd (x) : ‖c_pull x‖ ≤ B_c :=
    norm_stripCosetWeight_le L M (finiteCondLatticeWeight χ (D₀.J c)) (e_lat x : mixedSpace K)
  have hc_pull_unit (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J_dual)) :
      c_pull (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J_dual) x) *
          archChar p (-m) (-v) (u • (x : mixedSpace K)) =
        c_pull x * archChar p (-m) (-v) (x : mixedSpace K) :=
    stripCosetWeight_unit_compat hχ havg (D₀.J c) b J_dual (fun y ↦ (e_lat y).2) u x
  set α : ℝ := ((16 : ℝ) ^ nrComplexPlaces K) / ((b : ℝ) ^ (2 * Module.finrank ℚ K))
  have hα_pos : 0 < α := by positivity
  set D_dual : Set (realSpace K) := (traceShift K * ·) '' D⁻¹
  have hD_dual : IsUnitFundamentalDomain K D_dual := hD.inv.mul traceShift_mem_normOneSurface
  set γ : ℂ := ((b : ℂ)⁻¹ ^ harmonicDeg p m *
      ∏ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) ^ (m w).natAbs) *
    ((archWeight p (-m) (-v) (traceShift K))⁻¹ *
      ((α : ℂ) ^ (-(harmonicDeg p m : ℂ) / (2 * (Module.finrank ℚ K : ℂ)))))
  set γ_tot : ℂ := ((ZLattice.covolume L : ℂ)⁻¹ * (-I) ^ harmonicDeg p m) * γ
  obtain ⟨hkernel_eq, hconst_eq⟩ := dual_weightedMellin_eq p m v hnegv D b J_dual e_lat he_lat c_w
  set S_dual : ℝ := (torsionOrder K : ℝ) *
    (Ideal.absNorm (J_dual : Ideal (𝓞 K)) : ℝ) ^ (-(3 / 2 : ℝ)) *
    ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(3 / 2 : ℝ))
  have hS_dual_nn : 0 ≤ S_dual := by
    have : 0 ≤ ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  refine ⟨‖γ_tot‖ * (α ^ (-(3 / 4 : ℝ))) * B_c * S_dual + 1, by positivity, fun s hs ↦ ?_⟩
  have h1s_re : (1 - s).re = 3 / 2 := by simp [sub_re, hs]; norm_num
  have h1s_half_re : ((1 - s) / 2).re = 3 / 4 := by simp [div_ofNat_re, h1s_re]; norm_num
  have hΛ_eq : (D₀.fePair c).Λ (s / 2) =
      mellin (fun u ↦ (D₀.fePair c).g u - (D₀.fePair c).g₀) ((1 - s) / 2) := by
    have hfe := (D₀.fePair c).functional_equation ((1 - s) / 2)
    rw [show ((D₀.fePair c).k : ℂ) - (1 - s) / 2 = s / 2 by rw [D₀.hfePair_k c]; push_cast; ring,
      D₀.hfePair_ε c, one_smul] at hfe
    rw [hfe]
    have hgt : (D₀.fePair c).symm.k < ((1 - s) / 2).re := by
      change (D₀.fePair c).k < _; rw [D₀.hfePair_k c, h1s_half_re]; norm_num
    exact ((D₀.fePair c).symm.hasMellin hgt).2.symm
  have hg_sub_eq (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      (D₀.fePair c).g u - (D₀.fePair c).g₀ = γ_tot * (weightedMellinKernel p (-m) (-v) D_dual
        (idealLattice K (FractionalIdeal.mk0 K J_dual)) c_pull (α * u) -
        weightedMellinConst p (-m) (-v) D_dual
          (idealLattice K (FractionalIdeal.mk0 K J_dual)) c_pull) := by
    have hsub := D₀.hfePair_g_sub c u; dsimp only at hsub; rw [hsub]
    have hsc_eq : (fun ξ : mixedDual K L ↦ @stripCosetWeight K _ _ L M (D₀.instFintypeQ c)
          (finiteCondLatticeWeight χ (D₀.J c)) ξ.1) = c_w :=
      funext fun ξ ↦ congrArg (fun inst ↦ @stripCosetWeight K _ _ L M inst _ ξ.1)
        (Subsingleton.elim _ _)
    change _ * (weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L) _ u -
      weightedMellinConst p m (-v) D⁻¹ (mixedDual K L) _) = _
    rw [hsc_eq, hkernel_eq u hu, hconst_eq]; dsimp only [γ_tot]; ring
  set F_dual : ℝ → ℂ := fun t ↦ weightedMellinKernel p (-m) (-v) D_dual
    (idealLattice K (FractionalIdeal.mk0 K J_dual)) c_pull t -
    weightedMellinConst p (-m) (-v) D_dual (idealLattice K (FractionalIdeal.mk0 K J_dual)) c_pull
  have hmellin_eq : mellin (fun u ↦ (D₀.fePair c).g u - (D₀.fePair c).g₀) ((1 - s) / 2) =
      γ_tot * (α : ℂ) ^ (-((1 - s) / 2)) * mellin F_dual ((1 - s) / 2) := by
    rw [show mellin (fun u ↦ (D₀.fePair c).g u - (D₀.fePair c).g₀) ((1 - s) / 2) =
        mellin (fun u ↦ γ_tot • F_dual (α * u)) ((1 - s) / 2) from
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by dsimp only; rw [hg_sub_eq u hu]; rfl,
      mellin_const_smul, mellin_comp_mul_left F_dual ((1 - s) / 2) hα_pos, smul_eq_mul, smul_eq_mul]
    ring
  rw [hΛ_eq, hmellin_eq, mellin_weightedMellinKernel_sub_const p (-m) (-v) hnegv hD_dual J_dual
    hB_c hc_pull_bdd hc_pull_unit (s := 1 - s) (by rw [h1s_re]; norm_num)]
  have ha_pos (a : idealSet K J_dual) : 0 < mixedEmbedding.norm (a : mixedSpace K) :=
    fundamentalCone.norm_pos_of_mem a.2.1
  have hsum_real : Summable fun a : idealSet K J_dual ↦
      (mixedEmbedding.norm (a : mixedSpace K)) ^ (-(3 / 2 : ℝ)) :=
    (hasSum_norm_cpow_idealSet J_dual (s := (3 / 2 : ℂ)) (by norm_num)).summable.norm.congr
      fun a ↦ by rw [norm_cpow_eq_rpow_re_of_pos (ha_pos a)]; norm_num
  have hterm_le (a : idealSet K J_dual) : ‖c_pull ⟨a.1, a.2.2⟩ * archChar p (-m) (-v) a.1 *
        (mixedEmbedding.norm a.1 : ℂ) ^ (-(1 - s))‖ ≤
      B_c * (mixedEmbedding.norm (a : mixedSpace K)) ^ (-(3 / 2 : ℝ)) := by
    rw [norm_mul, norm_mul, norm_archChar p (-m) (-v) (ha_pos a).ne', mul_one,
      norm_cpow_eq_rpow_re_of_pos (ha_pos a), neg_re, h1s_re]
    exact mul_le_mul_of_nonneg_right (hc_pull_bdd ⟨a.1, a.2.2⟩) (Real.rpow_nonneg (ha_pos a).le _)
  have hsumm : Summable fun a : idealSet K J_dual ↦
      ‖c_pull ⟨a.1, a.2.2⟩ * archChar p (-m) (-v) a.1 *
        (mixedEmbedding.norm a.1 : ℂ) ^ (-(1 - s))‖ :=
    (hsum_real.mul_left B_c).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  set S_val := ∑' a : idealSet K J_dual, c_pull ⟨a.1, a.2.2⟩ * archChar p (-m) (-v) a.1 *
    (mixedEmbedding.norm a.1 : ℂ) ^ (-(1 - s))
  have htsum_bound : ‖S_val‖ ≤ B_c * S_dual := (norm_tsum_le_tsum_norm hsumm).trans <|
    (Summable.tsum_le_tsum hterm_le hsumm (hsum_real.mul_left B_c)).trans <| by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_idealSet_rpow_le J_dual (by norm_num)) hB_c
  rw [norm_mul (γ_tot * _), norm_mul γ_tot, norm_mul (heckeGammaFactor p (-m) (-v) (1 - s)),
    norm_cpow_eq_rpow_re_of_pos hα_pos, neg_re, h1s_half_re]
  have h1 : ‖γ_tot‖ * α ^ (-(3 / 4 : ℝ)) * (‖heckeGammaFactor p (-m) (-v) (1 - s)‖ * ‖S_val‖) ≤
      ‖γ_tot‖ * α ^ (-(3 / 4 : ℝ)) * (‖heckeGammaFactor p (-m) (-v) (1 - s)‖ * (B_c * S_dual)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htsum_bound (norm_nonneg _)) (by positivity)
  nlinarith [norm_nonneg (heckeGammaFactor p (-m) (-v) (1 - s))]

private theorem normalized_fe_strip_growth {χ₀ : HeckeCharacter K} (hχ₀ : χ₀.shift = 0)
    (havg : heckeAvgImShift χ₀ = 0) (D₀ : NormalizedHeckeFE χ₀ hχ₀ havg) :
    ∃ A B : ℝ, (fun s : ℂ ↦ D₀.G s / (s + 2) ^ (Module.finrank ℚ K + 1))
      =O[cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-1 / 2) (3 / 2))]
      (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
  set p := heckeRealParity χ₀; set m := heckeComplexFreq χ₀; set v := heckeImagExp χ₀
  set N : ℕ := Module.finrank ℚ K + 1
  obtain ⟨A_Γ, hΓ_bigO⟩ := ((orderLE_heckeGammaFactor_inv p m v).isBigO
    (by norm_num : (1 : ℝ) < 3 / 2)).bound
  choose C_Λ hC_Λ hΛ_bd using fun c ↦ exists_strip_Λ₀_bound (D₀.fePair c) (-1 / 4) (3 / 4)
  refine ⟨3 / 2, 1, ?_⟩
  set C_num : ℝ := ∑ c : ClassGroup (𝓞 K),
    ‖D₀.classCoeff c‖ * (Ideal.absNorm (D₀.J c : Ideal (𝓞 K)) : ℝ) ^ (3 / 2 : ℝ) *
      (4 * C_Λ c + 4 * ‖(D₀.fePair c).f₀‖ + 2 * ‖(D₀.fePair c).g₀‖)
  have hC_num_nn : 0 ≤ C_num := Finset.sum_nonneg fun c _ ↦ by have := (hC_Λ c).le; positivity
  set C_big : ℝ := 2 * ((torsionOrder K : ℝ)⁻¹ * max A_Γ 0 * C_num + 1)
  rw [isBigO_iff]; refine ⟨C_big, ?_⟩
  filter_upwards [eventually_inf_principal.mpr ((hΓ_bigO.and
    (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 2))).mono
    fun w ⟨hΓw, hw⟩ (hstrip : w.re ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) ↦
      (⟨hΓw, hw, hstrip⟩ : _ ∧ 2 ≤ ‖w‖ ∧ w.re ∈ Ioo (-1 / 2 : ℝ) (3 / 2)))]
    with w ⟨hΓw, hw_norm, hw_strip⟩
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hsum_bd : ‖∑ c : ClassGroup (𝓞 K), D₀.classCoeff c *
        (Ideal.absNorm (D₀.J c : Ideal (𝓞 K)) : ℂ) ^ w *
          ((w - 1) * (D₀.fePair c).Λ₀ (w / 2) - (2 * (w - 1) / w) * (D₀.fePair c).f₀ +
            2 * (D₀.fePair c).g₀)‖ ≤ C_num * ‖w‖ := by
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm
    rw [norm_mul, norm_mul, norm_natCast_cpow_of_pos (absNorm_pos_nz (D₀.J c))]
    have hN1 : (1 : ℝ) ≤ (Ideal.absNorm (D₀.J c : Ideal (𝓞 K)) : ℝ) := by
      exact_mod_cast absNorm_pos_nz (D₀.J c)
    have hNpow := Real.rpow_le_rpow_of_exponent_le hN1 hw_strip.2.le
    have hw1 : ‖w - 1‖ ≤ 2 * ‖w‖ := by linarith [norm_sub_le w 1, norm_one (α := ℂ)]
    have hdiv : ‖2 * (w - 1) / w‖ ≤ 4 := by
      rw [norm_div, norm_mul, Complex.norm_two, div_le_iff₀ (by linarith)]; linarith
    have hterm : ‖(w - 1) * (D₀.fePair c).Λ₀ (w / 2) - (2 * (w - 1) / w) * (D₀.fePair c).f₀ +
          2 * (D₀.fePair c).g₀‖ ≤
        (4 * C_Λ c + 4 * ‖(D₀.fePair c).f₀‖ + 2 * ‖(D₀.fePair c).g₀‖) * ‖w‖ := by
      have hΛ := hΛ_bd c (w / 2) (by rw [div_ofNat_re]; linarith [hw_strip.1])
        (by rw [div_ofNat_re]; linarith [hw_strip.2])
      have h1 := norm_add_le ((w - 1) * (D₀.fePair c).Λ₀ (w / 2) -
        (2 * (w - 1) / w) * (D₀.fePair c).f₀) (2 * (D₀.fePair c).g₀)
      have h2 := norm_sub_le ((w - 1) * (D₀.fePair c).Λ₀ (w / 2))
        ((2 * (w - 1) / w) * (D₀.fePair c).f₀)
      rw [norm_mul, Complex.norm_two] at h1; rw [norm_mul, norm_mul] at h2
      have hm1 := mul_le_mul hw1 hΛ (norm_nonneg _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hdiv (norm_nonneg (D₀.fePair c).f₀)
      nlinarith [(hC_Λ c).le, norm_nonneg (D₀.fePair c).f₀, norm_nonneg (D₀.fePair c).g₀]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hNpow (norm_nonneg _)) hterm (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hre_w2 : 3 / 2 ≤ ‖w + 2‖ :=
    (by simp; linarith [hw_strip.1] : (3 / 2 : ℝ) ≤ (w + 2).re).trans <|
      (le_abs_self _).trans (abs_re_le_norm _)
  have hdiv_w : ‖w‖ / ‖w + 2‖ ^ N ≤ 2 := by
    rw [div_le_iff₀ (pow_pos (by linarith) N)]
    have hre_w : |w.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hw_strip.1], by linarith [hw_strip.2]⟩
    have him_w2 : |w.im| ≤ ‖w + 2‖ := by
      simpa only [add_im, im_ofNat, add_zero] using abs_im_le_norm (w + 2)
    have hpow1 : ‖w + 2‖ ≤ ‖w + 2‖ ^ N :=
      le_self_pow₀ (by linarith : (1 : ℝ) ≤ ‖w + 2‖) (Nat.succ_ne_zero _)
    linarith [norm_le_abs_re_add_abs_im w]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hΓw
  have hΓw' : ‖(heckeGammaFactor p m v w)⁻¹‖ ≤ max A_Γ 0 * Real.exp (1 * ‖w‖ ^ (3 / 2 : ℝ)) := by
    rw [one_mul]
    exact hΓw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  rw [norm_div, norm_pow, D₀.hG_eq_fe w hw0, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ (torsionOrder K : ℝ)⁻¹ * (max A_Γ 0 * Real.exp (1 * ‖w‖ ^ (3 / 2 : ℝ))) *
        (C_num * ‖w‖) / ‖w + 2‖ ^ N := by gcongr
    _ = ((torsionOrder K : ℝ)⁻¹ * max A_Γ 0 * C_num) * (‖w‖ / ‖w + 2‖ ^ N) *
        Real.exp (1 * ‖w‖ ^ (3 / 2 : ℝ)) := by ring
    _ ≤ ((torsionOrder K : ℝ)⁻¹ * max A_Γ 0 * C_num) * 2 *
        Real.exp (1 * ‖w‖ ^ (3 / 2 : ℝ)) := by gcongr
    _ ≤ C_big * Real.exp (1 * ‖w‖ ^ (3 / 2 : ℝ)) := by
        dsimp only [C_big]; nlinarith [Real.exp_pos (1 * ‖w‖ ^ (3 / 2 : ℝ))]

/-- **Polynomial vertical-strip bound for normalized unitary Hecke L-functions**: for every
unitary Hecke character `χ₀` with `heckeAvgImShift χ₀ = 0`,
`‖(s - 1) * L_f(s, χ₀)‖ ≤ C * (|Im s| + 3) ^ ([K : ℚ] + 1)` on `-1/2 ≤ Re s ≤ 3/2`. -/
theorem exists_strip_poly_bound_normalized (χ₀ : HeckeCharacter K) (hχ₀ : χ₀.shift = 0)
    (havg : heckeAvgImShift χ₀ = 0) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 →
      ‖(s - 1) * unitaryHeckeLFunctionC χ₀ hχ₀ s‖ ≤
        C * (|s.im| + 3) ^ (Module.finrank ℚ K + 1) := by
  let D₀ := mkNormalizedHeckeFE χ₀ hχ₀ havg
  set p := heckeRealParity χ₀; set m := heckeComplexFreq χ₀; set v := heckeImagExp χ₀
  set N : ℕ := Module.finrank ℚ K + 1; let h : ℂ → ℂ := fun s ↦ D₀.G s / (s + 2) ^ N
  have hdiff : DiffContOnCl ℂ h (Complex.re ⁻¹' Ioo (-1 / 2) (3 / 2)) := by
    have hdiff_on : DifferentiableOn ℂ h {z : ℂ | -1 / 2 ≤ z.re} := fun z hz ↦
      (D₀.hG_diff z).differentiableWithinAt.div
        ((differentiableAt_id.add (differentiableAt_const 2)).pow N).differentiableWithinAt
        (pow_ne_zero N fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this; linarith [mem_ofPred.mp hz])
    exact ⟨hdiff_on.mono fun _ hz ↦ le_of_lt hz.1,
      hdiff_on.continuousOn.mono (closure_minimal (fun _ hz ↦ le_of_lt hz.1)
        (isClosed_le continuous_const continuous_re))⟩
  set Z32 : ℝ := ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(3 / 2 : ℝ))
  have hZ32_nn : 0 ≤ Z32 := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hright (s : ℂ) (hs : s.re = 3 / 2) : ‖h s‖ ≤ Z32 + 1 := by
    have hs1_le : ‖s - 1‖ ≤ ‖s + 2‖ := le_of_sq_le_sq (by
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]; simp [hs]; nlinarith)
      (norm_nonneg _)
    have hs2_ge1 : 1 ≤ ‖s + 2‖ := (by simp [hs]; norm_num : (1 : ℝ) ≤ (s + 2).re).trans <|
      (le_abs_self _).trans (abs_re_le_norm _)
    dsimp only [h]; rw [D₀.hG_eq_LSeries s (by rw [hs]; norm_num), norm_div, norm_mul, norm_pow,
      div_le_iff₀ (pow_pos (by linarith) N)]
    have hL := norm_LSeries_unitary_le_of_re_ge χ₀ hχ₀ (by norm_num) hs.ge
    have hpow : ‖s + 2‖ ≤ ‖s + 2‖ ^ N := le_self_pow₀ hs2_ge1 (Nat.succ_ne_zero _)
    calc ‖s - 1‖ * ‖LSeries _ s‖ ≤ ‖s + 2‖ * Z32 :=
          mul_le_mul hs1_le hL (norm_nonneg _) (by linarith)
      _ ≤ ‖s + 2‖ ^ N * Z32 := mul_le_mul_of_nonneg_right hpow hZ32_nn
      _ ≤ (Z32 + 1) * ‖s + 2‖ ^ N := by nlinarith
  obtain ⟨C_Γ, hC_Γ, hΓ_ratio⟩ := norm_heckeGammaFactor_one_sub_mul_inv_le p m v
  choose C_dual hC_dual hdual_bd using fun c ↦ exists_dual_mellin_bound χ₀ hχ₀ havg D₀ c
  set C_left_sum : ℝ := ∑ c : ClassGroup (𝓞 K),
    ‖D₀.classCoeff c‖ * (Ideal.absNorm (D₀.J c : Ideal (𝓞 K)) : ℝ) ^ (-1 / 2 : ℝ) * C_dual c
  have hC_left_sum_nn : 0 ≤ C_left_sum := Finset.sum_nonneg fun c _ ↦ by
    have := (hC_dual c).le; positivity
  set C_left : ℝ := (torsionOrder K : ℝ)⁻¹ * C_left_sum * C_Γ * 6 ^ N + 1
  have hleft (s : ℂ) (hs : s.re = -1 / 2) : ‖h s‖ ≤ C_left := by
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hs; norm_num at hs
    have hGs := D₀.hG_eq_fe s hs0
    have hΛ_rel (c : ClassGroup (𝓞 K)) : (s - 1) * (D₀.fePair c).Λ₀ (s / 2) -
        (2 * (s - 1) / s) * (D₀.fePair c).f₀ + 2 * (D₀.fePair c).g₀ =
        (s - 1) * (D₀.fePair c).Λ (s / 2) := by
      rw [(D₀.fePair c).Λ₀_eq (s / 2), D₀.hfePair_k c, D₀.hfePair_ε c]; simp only [smul_eq_mul]
      have hs1 : s - 1 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp [hs] at this; norm_num at this
      push_cast; rw [show (1 / 2 : ℂ) - s / 2 = -(s - 1) / 2 by ring]
      field_simp [hs0, hs1]; ring
    simp_rw [hΛ_rel] at hGs
    have hsum_bd : ‖∑ c : ClassGroup (𝓞 K), D₀.classCoeff c *
          (Ideal.absNorm (D₀.J c : Ideal (𝓞 K)) : ℂ) ^ s * ((s - 1) * (D₀.fePair c).Λ (s / 2))‖ ≤
        ‖s - 1‖ * C_left_sum * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ := by
      have hterm (c : ClassGroup (𝓞 K)) :
          ‖D₀.classCoeff c * (Ideal.absNorm (D₀.J c : Ideal (𝓞 K)) : ℂ) ^ s *
              ((s - 1) * (D₀.fePair c).Λ (s / 2))‖ ≤
            ‖s - 1‖ * (‖D₀.classCoeff c‖ *
              (Ideal.absNorm (D₀.J c : Ideal (𝓞 K)) : ℝ) ^ (-1 / 2 : ℝ) * C_dual c) *
              ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_of_pos (absNorm_pos_nz (D₀.J c)), hs]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hdual_bd c s hs) (norm_nonneg (s - 1)))
          (mul_nonneg (norm_nonneg (D₀.classCoeff c))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_eq (by ring)
      exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun c _ ↦ hterm c).trans_eq (by
        dsimp only [C_left_sum]; rw [Finset.mul_sum, Finset.sum_mul])
    have hs1_bd : ‖s - 1‖ ≤ |s.im| + 3 := by
      have hre : |(s - 1).re| = 3 / 2 := by simp [hs]; norm_num
      have him : |(s - 1).im| = |s.im| := by simp
      linarith [norm_le_abs_re_add_abs_im (s - 1)]
    have hΓ := hΓ_ratio s hs; rw [norm_mul] at hΓ
    have hGs_bd : ‖D₀.G s‖ ≤ (torsionOrder K : ℝ)⁻¹ * C_left_sum * C_Γ * (|s.im| + 3) ^ N := by
      rw [hGs, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      calc _ ≤ (torsionOrder K : ℝ)⁻¹ * ‖(heckeGammaFactor p m v s)⁻¹‖ *
            (‖s - 1‖ * C_left_sum * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖) := by gcongr
        _ = (torsionOrder K : ℝ)⁻¹ * C_left_sum * ‖s - 1‖ *
            (‖heckeGammaFactor p (-m) (-v) (1 - s)‖ * ‖(heckeGammaFactor p m v s)⁻¹‖) := by ring
        _ ≤ (torsionOrder K : ℝ)⁻¹ * C_left_sum * (|s.im| + 3) *
            (C_Γ * (|s.im| + 3) ^ Module.finrank ℚ K) := by
            have h1 : 0 ≤ (torsionOrder K : ℝ)⁻¹ * C_left_sum := by positivity
            gcongr
        _ = _ := by dsimp only [N]; rw [pow_succ]; ring
    have hs2_ge : (|s.im| + 3) / 6 ≤ ‖s + 2‖ := by
      have h1 : 3 / 2 ≤ ‖s + 2‖ := (by simp [hs]; norm_num : (3 / 2 : ℝ) = |(s + 2).re|).trans_le
        (abs_re_le_norm _)
      have h2 : |s.im| ≤ ‖s + 2‖ := by
        simpa only [add_im, im_ofNat, add_zero] using abs_im_le_norm (s + 2)
      linarith
    have hs2_pos : 0 < ‖s + 2‖ := by linarith [abs_nonneg s.im]
    dsimp only [h]; rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hs2_pos N)]
    have hpow_bd : (|s.im| + 3) ^ N ≤ 6 ^ N * ‖s + 2‖ ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) N
    calc ‖D₀.G s‖ ≤ (torsionOrder K : ℝ)⁻¹ * C_left_sum * C_Γ * (|s.im| + 3) ^ N := hGs_bd
      _ ≤ (torsionOrder K : ℝ)⁻¹ * C_left_sum * C_Γ * (6 ^ N * ‖s + 2‖ ^ N) :=
          mul_le_mul_of_nonneg_left hpow_bd (by positivity)
      _ ≤ C_left * ‖s + 2‖ ^ N := by dsimp only [C_left]; nlinarith [pow_nonneg hs2_pos.le N]
  have hgrowth := normalized_fe_strip_growth hχ₀ havg D₀
  set C_edge : ℝ := max (Z32 + 1) C_left
  have hC_edge_pos : 0 < C_edge := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hstrip (s : ℂ) (hs1 : -1 / 2 ≤ s.re) (hs2 : s.re ≤ 3 / 2) : ‖h s‖ ≤ C_edge :=
    TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow (by norm_num : (-1 / 2 : ℝ) < 3 / 2)
      hdiff hgrowth (fun w hw ↦ (hleft w hw).trans (le_max_right _ _))
      (fun w hw ↦ (hright w hw).trans (le_max_left _ _)) ⟨hs1, hs2⟩
  refine ⟨C_edge * 2 ^ N, by positivity, fun s hs1 hs2 ↦ ?_⟩
  by_cases hs1_eq : s = 1
  · rw [hs1_eq, sub_self, zero_mul, norm_zero]; positivity
  · rw [normalized_unitaryHeckeLFunctionC_apply_of_ne_one hχ₀ havg D₀ hs1_eq,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hs1_eq)]
    have hhs := hstrip s hs1 hs2; dsimp only [h] at hhs; rw [norm_div, norm_pow] at hhs
    have hs2_pos : 0 < ‖s + 2‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2) <|
      (by simp; linarith : (3 / 2 : ℝ) ≤ (s + 2).re).trans <|
        (le_abs_self _).trans (abs_re_le_norm _)
    rw [div_le_iff₀ (pow_pos hs2_pos N)] at hhs
    have hs2_le : ‖s + 2‖ ≤ 2 * (|s.im| + 3) := by
      have hre : |(s + 2).re| ≤ 7 / 2 := abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
      have him : |(s + 2).im| = |s.im| := by simp
      linarith [norm_le_abs_re_add_abs_im (s + 2), abs_nonneg s.im]
    exact hhs.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs2_pos.le hs2_le N)
      hC_edge_pos.le).trans_eq (by rw [mul_pow]; ring)

/-- **Polynomial vertical-strip bound for arbitrary unitary Hecke L-functions**: for every
unitary Hecke character `χ` (`χ.shift = 0`),
`‖(s - (1 - I * t₀)) * L_f(s, χ)‖ ≤ C * (|Im s| + 3) ^ ([K : ℚ] + 1)` on `-1/2 ≤ Re s ≤ 3/2`,
where `t₀ = heckeAvgImShift χ`. -/
theorem exists_strip_poly_bound_unitary (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 →
      ‖(s - (1 - I * (heckeAvgImShift χ : ℂ))) * unitaryHeckeLFunctionC χ hχ s‖ ≤
        C * (|s.im| + 3) ^ (Module.finrank ℚ K + 1) := by
  set t₀ : ℝ := heckeAvgImShift χ; set χ₀ : HeckeCharacter K := χ * normPow K (-(I * (t₀ : ℂ)))
  have hχ₀ : χ₀.shift = 0 := by simp [χ₀, shift_mul, shift_normPow, hχ]
  obtain ⟨C₀, hC₀, hbd⟩ := exists_strip_poly_bound_normalized χ₀ hχ₀
    (heckeAvgImShift_mul_normPow_neg χ)
  set N : ℕ := Module.finrank ℚ K + 1
  refine ⟨C₀ * (1 + |t₀|) ^ N, by positivity, fun s hs1 hs2 ↦ ?_⟩
  rw [congrFun (normalized_shift_eq χ hχ) s,
    show s - (1 - I * (t₀ : ℂ)) = (s + I * (t₀ : ℂ)) - 1 by ring]
  have hstep := hbd (s + I * (t₀ : ℂ)) (by simpa using hs1) (by simpa using hs2)
  simp only [add_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add] at hstep
  have htri : |s.im + t₀| + 3 ≤ (1 + |t₀|) * (|s.im| + 3) := by
    nlinarith [abs_add_le s.im t₀, abs_nonneg s.im, abs_nonneg t₀]
  exact hstep.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htri N)
    hC₀.le).trans_eq (by rw [mul_pow]; ring)

/-- **Polynomial vertical-strip bound for entire unitary Hecke L-functions**: if `χ` is not of
the form `normPow K (I * t)`, then `‖L_f(s, χ)‖ ≤ C * (|Im s| + 3) ^ ([K : ℚ] + 1)` on
`-1/2 ≤ Re s ≤ 3/2`. -/
theorem exists_strip_poly_bound_entire {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 →
      ‖unitaryHeckeLFunctionC χ hχ s‖ ≤ C * (|s.im| + 3) ^ (Module.finrank ℚ K + 1) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_strip_poly_bound_unitary χ hχ
  set p₀ : ℂ := 1 - I * (heckeAvgImShift χ : ℂ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall p₀ 1).exists_bound_of_continuousOn
    (differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow hχ hnt).continuous.continuousOn
  set C_ball : ℝ := max M 0
  refine ⟨max C₁ C_ball + 1, by positivity, fun s hs1 hs2 ↦ ?_⟩
  by_cases hdist : ‖s - p₀‖ < 1
  · exact (((hM s (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist.le)).trans
        (le_max_left _ _)).trans (by linarith [le_max_right C₁ C_ball])).trans <|
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg s.im]))
  · push Not at hdist; have h1 := hbd s hs1 hs2; rw [norm_mul] at h1
    exact ((le_mul_of_one_le_left (norm_nonneg _) hdist).trans h1).trans <|
      mul_le_mul_of_nonneg_right (by linarith [le_max_left C₁ C_ball]) (by positivity)

/-- **Polynomial half-plane bound for entire unitary Hecke L-functions**: if `χ` is not of
the form `normPow K (I * t)`, then `‖L_f(s, χ)‖ ≤ C * (|Im s| + 3) ^ ([K : ℚ] + 1)` on the
entire right half-plane `-1/2 ≤ Re s`. -/
theorem exists_halfPlane_poly_bound_entire {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, -1 / 2 ≤ s.re →
      ‖unitaryHeckeLFunctionC χ hχ s‖ ≤ C * (|s.im| + 3) ^ (Module.finrank ℚ K + 1) := by
  obtain ⟨C₁, hC₁, hstrip⟩ := exists_strip_poly_bound_entire hχ hnt
  set Z32 : ℝ := ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(3 / 2 : ℝ))
  have hZ32_nn : 0 ≤ Z32 := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨max C₁ Z32 + 1, by positivity, fun s hs ↦ ?_⟩
  by_cases hs2 : s.re ≤ 3 / 2
  · exact (hstrip s hs hs2).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left C₁ Z32]) (by positivity))
  · push Not at hs2; rw [unitaryHeckeLFunctionC_eq_LSeries χ hχ (by linarith)]
    exact ((norm_LSeries_unitary_le_of_re_ge χ hχ (by norm_num : (1 : ℝ) < 3 / 2) hs2.le).trans
      (by linarith [le_max_right C₁ Z32])).trans <|
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg s.im]))
end HeckeAnalytic
