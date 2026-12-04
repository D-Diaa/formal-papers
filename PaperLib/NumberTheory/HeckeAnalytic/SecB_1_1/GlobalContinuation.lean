/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1_1.DualUnfolding
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1_1.GammaAsymptotics
public import TauCeti.NumberTheory.LSeries.MellinGrowth

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Global entire continuation and vertical-strip bounds for unitary Hecke L-functions

This file establishes:
1. Uniform boundedness of `WeakFEPair.Λ₀` on every closed vertical strip `a ≤ Re z ≤ b`
   (`exists_norm_Λ₀_le_of_re_mem_Icc`).
2. Global entire continuation of `s ↦ (s - 1) * L(χ, s)` for any normalized unitary Hecke
   character `χ` (`χ.shift = 0`, `heckeAvgImShift χ = 0`), together with vanishing at `s = 1`
   when `χ ≠ 1`, vertical-strip order-two growth, and a left vertical-line bound on `Re s = -δ`
   expressed through the dual Gamma ratio
   `heckeGammaFactor p (-m) (-v) (1 + δ - t * I) * (heckeGammaFactor p m v (-δ + t * I))⁻¹`
   (`exists_entire_sub_one_mul_LSeries_normalized`).
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexConjugate ComplexOrder NumberField Pointwise nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

/-! ### 1. Uniform strip boundedness of `WeakFEPair.Λ₀` -/

private theorem integrableOn_rpow_mul_norm_sub_of_isBigO {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {f₀ : E}
    (hf_int : LocallyIntegrableOn f (Ioi 0))
    (hf_top : ∀ r : ℝ, (fun u ↦ f u - f₀) =O[atTop] (fun u ↦ u ^ r)) (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ c * ‖f u - f₀‖) (Ioi 1) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hf_top (-(c + 2)))
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hC
  set R : ℝ := max 2 R₀
  have h1R : 1 ≤ R := by
    have : (1 : ℝ) ≤ 2 := by norm_num
    exact this.trans (le_max_left 2 R₀)
  have hR_pos : 0 < R := by linarith
  have hsplit : Ioi (1 : ℝ) = Ioc 1 R ∪ Ioi R := (Set.Ioc_union_Ioi_eq_Ioi h1R).symm
  have hsub_loc : LocallyIntegrableOn (fun u ↦ f u - f₀) (Ioi 0) :=
    hf_int.sub (locallyIntegrableOn_const f₀)
  have hmeas_Ioi1 : AEStronglyMeasurable (fun u : ℝ ↦ u ^ c * ‖f u - f₀‖)
      (volume.restrict (Ioi 1)) := by
    have h1 : AEStronglyMeasurable (fun u : ℝ ↦ u ^ c) (volume.restrict (Ioi 1)) :=
      (ContinuousOn.rpow_const continuousOn_id fun u (hu : 1 < u) ↦
        Or.inl (by change u ≠ 0; linarith)).aestronglyMeasurable measurableSet_Ioi
    have h2 : AEStronglyMeasurable (fun u : ℝ ↦ ‖f u - f₀‖) (volume.restrict (Ioi 1)) :=
      ((hsub_loc.mono_set (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable).norm
    exact h1.mul h2
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hsub_Ioc : IntegrableOn (fun u ↦ ‖f u - f₀‖) (Ioc 1 R) := by
      have hsub_Icc : Icc 1 R ⊆ Ioi (0 : ℝ) := fun u hu ↦ lt_of_lt_of_le zero_lt_one hu.1
      exact (((hsub_loc.mono_set hsub_Icc).integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).norm
    refine (hsub_Ioc.const_mul (max 1 (R ^ c))).mono'
      (hmeas_Ioi1.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu.1
    have huc_nonneg : 0 ≤ u ^ c := Real.rpow_nonneg hu_pos.le c
    have huc_le : u ^ c ≤ max 1 (R ^ c) := by
      rcases le_total 0 c with hc | hc
      · exact (Real.rpow_le_rpow hu_pos.le hu.2 hc).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hu.1.le hc).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg huc_nonneg (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right huc_le (norm_nonneg _)
  · have hdom : IntegrableOn (fun u : ℝ ↦ max C 0 * u ^ (-2 : ℝ)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hR_pos).const_mul (max C 0)
    refine hdom.mono'
      (hmeas_Ioi1.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi h1R) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : R < u)
    have hu_pos : 0 < u := lt_trans hR_pos hu
    have huR₀ : R₀ ≤ u := (le_max_right 2 R₀).trans hu.le
    have hbd := hR₀ u huR₀
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at hbd
    have hbd' : ‖f u - f₀‖ ≤ max C 0 * u ^ (-(c + 2)) :=
      hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hu_pos.le _))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (norm_nonneg _))]
    calc u ^ c * ‖f u - f₀‖
        ≤ u ^ c * (max C 0 * u ^ (-(c + 2))) :=
          mul_le_mul_of_nonneg_left hbd' (Real.rpow_nonneg hu_pos.le _)
      _ = max C 0 * (u ^ c * u ^ (-(c + 2))) := by ring
      _ = max C 0 * u ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hu_pos]
          congr 2; ring

/-- On every vertical strip `a ≤ Re z ≤ b`, the entire part `P.Λ₀` of a `WeakFEPair` is uniformly
bounded. -/
theorem exists_norm_Λ₀_le_of_re_mem_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : WeakFEPair E) (a b : ℝ) :
    ∃ M ≥ 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖P.Λ₀ z‖ ≤ M := by
  have hf_dom := integrableOn_rpow_mul_norm_sub_of_isBigO P.hf_int P.hf_top (b - 1)
  have hg_dom := integrableOn_rpow_mul_norm_sub_of_isBigO P.hg_int P.hg_top (P.k - a - 1)
  set M : ℝ := (∫ u in Ioi (1 : ℝ), u ^ (b - 1) * ‖P.f u - P.f₀‖) +
    ‖P.ε‖ * (∫ u in Ioi (1 : ℝ), u ^ (P.k - a - 1) * ‖P.g u - P.g₀‖)
  have hM0 : 0 ≤ M :=
    add_nonneg (setIntegral_nonneg measurableSet_Ioi fun u (hu : 1 < u) ↦
        mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hu).le _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun u (hu : 1 < u) ↦
        mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hu).le _) (norm_nonneg _)))
  refine ⟨M, hM0, fun z hza hzb ↦ ?_⟩
  have hf_meas : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ (z - 1) • (P.f u - P.f₀))
      (volume.restrict (Ioi (1 : ℝ))) := by
    have h1 : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ (z - 1))
        (volume.restrict (Ioi (1 : ℝ))) :=
      (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun u (hu : 1 < u) ↦
        Or.inl (by simpa using lt_trans zero_lt_one hu)).aestronglyMeasurable measurableSet_Ioi
    have h2 : AEStronglyMeasurable (fun u : ℝ ↦ P.f u - P.f₀) (volume.restrict (Ioi (1 : ℝ))) :=
      ((P.hf_int.sub (locallyIntegrableOn_const P.f₀)).mono_set
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
    exact h1.smul h2
  have hg_meas : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ ((P.k - z) - 1) • (P.g u - P.g₀))
      (volume.restrict (Ioi (1 : ℝ))) := by
    have h1 : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ ((P.k - z) - 1))
        (volume.restrict (Ioi (1 : ℝ))) :=
      (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun u (hu : 1 < u) ↦
        Or.inl (by simpa using lt_trans zero_lt_one hu)).aestronglyMeasurable measurableSet_Ioi
    have h2 : AEStronglyMeasurable (fun u : ℝ ↦ P.g u - P.g₀) (volume.restrict (Ioi (1 : ℝ))) :=
      ((P.hg_int.sub (locallyIntegrableOn_const P.g₀)).mono_set
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
    exact h1.smul h2
  have hf_bd : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi (1 : ℝ)),
      ‖(u : ℂ) ^ (z - 1) • (P.f u - P.f₀)‖ ≤ u ^ (b - 1) * ‖P.f u - P.f₀‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    rw [_root_.norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hu)]
    simp only [Complex.sub_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)) (norm_nonneg _)
  have hg_bd : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi (1 : ℝ)),
      ‖(u : ℂ) ^ ((P.k - z) - 1) • (P.g u - P.g₀)‖ ≤ u ^ (P.k - a - 1) * ‖P.g u - P.g₀‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    rw [_root_.norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hu)]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)) (norm_nonneg _)
  have hf_int_z : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (z - 1) • (P.f u - P.f₀)) (Ioi (1 : ℝ)) :=
    hf_dom.mono' hf_meas hf_bd
  have hg_int_z :
      IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((P.k - z) - 1) • (P.g u - P.g₀)) (Ioi (1 : ℝ)) :=
    hg_dom.mono' hg_meas hg_bd
  rw [P.Λ₀_eq_integral_add_smul_integral z hf_int_z hg_int_z]
  calc ‖(∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (z - 1) • (P.f u - P.f₀)) +
          P.ε • (∫ u in Ioi (1 : ℝ), (u : ℂ) ^ ((P.k - z) - 1) • (P.g u - P.g₀))‖
      ≤ ‖∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (z - 1) • (P.f u - P.f₀)‖ +
          ‖P.ε‖ * ‖∫ u in Ioi (1 : ℝ), (u : ℂ) ^ ((P.k - z) - 1) • (P.g u - P.g₀)‖ :=
        (norm_add_le _ _).trans_eq (by rw [_root_.norm_smul])
    _ ≤ (∫ u in Ioi (1 : ℝ), ‖(u : ℂ) ^ (z - 1) • (P.f u - P.f₀)‖) +
          ‖P.ε‖ * (∫ u in Ioi (1 : ℝ), ‖(u : ℂ) ^ ((P.k - z) - 1) • (P.g u - P.g₀)‖) :=
        add_le_add (norm_integral_le_integral_norm _)
          (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _))
    _ ≤ M :=
        add_le_add (integral_mono_ae hf_int_z.norm hf_dom hf_bd)
          (mul_le_mul_of_nonneg_left (integral_mono_ae hg_int_z.norm hg_dom hg_bd) (norm_nonneg _))

/-! ### 2. Auxiliary lemmas for global continuation and dual unfolding -/

section GlobalHecke

variable {K : Type*} [Field K] [NumberField K]

private theorem absNorm_pos_nz (J : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (J : Ideal (𝓞 K)))).not.mpr
    (nonZeroDivisors.coe_ne_zero J))

private theorem exists_rep_coprime (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 J = c := by
  obtain ⟨r, rfl⟩ := rayClassToClassGroup_surjective (finiteConductorModulus χ) c
  obtain ⟨J, rfl⟩ := idealClass_surjective (finiteConductorModulus χ) r
  have hcop : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) :=
    Modulus.mem_integralIdealsPrimeTo.mp J.2
  refine ⟨⟨J.1, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩, hcop, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1
  apply Units.ext
  exact (NumberFieldArithmetic.coe_integralIdealsAwayHom
    (finiteConductorModulus χ).support J).symm

private theorem exists_norm_inv_heckeGammaFactor_le_exp_sq
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) :
    ∃ C ≥ 0, ∀ w : ℂ, 1 ≤ ‖w‖ →
      ‖(heckeGammaFactor p m v w)⁻¹‖ ≤ Real.exp (C * ‖w‖ ^ (2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_inv_heckeGammaFactor_le_exp_mul_log p m v
  refine ⟨6 * C, by linarith, fun w hw1 ↦ (hbd w).trans (Real.exp_le_exp.mpr ?_)⟩
  have hlog : Real.log (2 + ‖w‖) ≤ 1 + ‖w‖ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + ‖w‖)]
  have hsq : (1 + ‖w‖) * Real.log (2 + ‖w‖) ≤ 6 * ‖w‖ ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + ‖w‖)]
  nlinarith


private theorem weightedMellinConst_eq_zero_of_not_trivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (hnot : ¬ (harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) = 0 ∧
      χ.finiteConductor = ⊤ ∧ heckeImagExp χ = 0))
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (Ideal (𝓞 K))⁰) :
    weightedMellinConst (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) D
      (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J) = 0 := by
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  rw [weightedMellinConst_def]
  by_cases hdeg : harmonicDeg p m = 0
  · rw [ite_eq_left hdeg]
    by_cases h𝔣 : χ.finiteConductor = ⊤
    · have hv0 : v ≠ 0 := fun hv ↦ hnot ⟨hdeg, h𝔣, hv⟩
      have hunit : ∀ (u : (𝓞 K)ˣ) (x : normOneSurface K),
          archWeight p m v (unitScale u x.1) = archWeight p m v x.1 := by
        intro u x
        have hx_pos : ∀ w, 0 < x.1 w := (mem_normOneSurface.mp x.2).1
        rw [archWeight_unitScale p m v u hx_pos]
        suffices h1 : (∏ w : InfinitePlace K,
            (normAtPlace w (mixedEmbedding K (u : K)) : ℂ) ^
              ((harmonicPlaceDeg p m w : ℂ) - Complex.I * (mult w : ℂ) * (v w : ℂ))) = 1 by
          rw [h1, one_mul]
        have huK_ne : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast Units.ne_zero u
        set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) huK_ne
        have hprin_u : toPrincipalIdeal (𝓞 K) K uK = 1 := by
          apply Units.ext
          rw [Units.val_one, coe_toPrincipalIdeal]
          change FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1
          rw [← FractionalIdeal.coeIdeal_span_singleton,
            Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top]
        have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈
            idealsPrimeTo (finiteConductorModulus χ) := by
          rw [hprin_u]; exact Subgroup.one_mem _
        have hsupp_empty : (finiteConductorModulus χ).support = ∅ := by
          ext w
          simp only [mem_support_finiteConductorModulus_iff, h𝔣, Finset.notMem_empty, iff_false]
          exact fun hdvd ↦ w.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))
        have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem
        have harch1 : archChar p m v (mixedEmbedding K (uK : K)) = 1 := by
          rw [← prod_infiniteComponent_inv_eq_archChar hχ havg uK]
          have h1 : (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : ℂ) = 1 := by
            have heq : (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ :
                idealsPrimeTo (finiteConductorModulus χ)) = 1 := Subtype.ext hprin_u
            rw [heq, map_one, Units.val_one]
          rw [hsupp_empty, Finset.prod_empty, inv_one, one_mul] at hu_id
          rw [← hu_id, h1]
        have hd0 (w : InfinitePlace K) : harmonicPlaceDeg p m w = 0 :=
          harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
        have hhp1 : harmonicPoly p m (mixedEmbedding K (uK : K)) = 1 := by
          rw [harmonicPoly_def]
          have h1 : (∏ w : {w : InfinitePlace K // w.IsReal},
              if p w then ((mixedEmbedding K (uK : K)).1 w : ℂ) else 1) = 1 :=
            Finset.prod_eq_one fun w _ ↦ by
              have hpw : p w = false := by
                have h := hd0 w.1
                rw [harmonicPlaceDeg_isReal] at h
                cases hp : p w <;> simp [hp] at h ⊢
              simp [hpw]
          have h2 : (∏ w : {w : InfinitePlace K // w.IsComplex},
              if 0 ≤ m w then ((mixedEmbedding K (uK : K)).2 w) ^ (m w).natAbs
              else starRingEnd ℂ ((mixedEmbedding K (uK : K)).2 w) ^ (m w).natAbs) = 1 :=
            Finset.prod_eq_one fun w _ ↦ by
              have hmw : (m w).natAbs = 0 := by
                have h := hd0 w.1
                rwa [harmonicPlaceDeg_isComplex] at h
              simp [hmw]
          rw [h1, h2, mul_one]
        rw [archChar_def, hhp1, one_mul] at harch1
        have hprod_inv :
            (∏ w : InfinitePlace K,
              (normAtPlace w (mixedEmbedding K (u : K)) : ℂ) ^
                ((harmonicPlaceDeg p m w : ℂ) - Complex.I * (mult w : ℂ) * (v w : ℂ))) *
            (∏ w : InfinitePlace K,
              (normAtPlace w (mixedEmbedding K (uK : K)) : ℂ) ^
                (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ))) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun w _ ↦ ?_
          have hnw : normAtPlace w (mixedEmbedding K (u : K)) =
              normAtPlace w (mixedEmbedding K (uK : K)) := rfl
          have hw_pos : 0 < normAtPlace w (mixedEmbedding K (uK : K)) := by
            rw [normAtPlace_apply]; exact InfinitePlace.pos_iff.mpr huK_ne
          rw [hnw, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')]
          have hexp : ((harmonicPlaceDeg p m w : ℂ) - Complex.I * (mult w : ℂ) * (v w : ℂ)) +
              (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) = 0 := by ring
          rw [hexp, Complex.cpow_zero]
        rw [harch1, mul_one] at hprod_inv
        exact hprod_inv
      rw [integral_archWeight_eq_zero_of_ne_zero hdeg (sum_mult_heckeImagExp_eq_zero χ)
        hv0 hunit hD, mul_zero]
    · have hzero : finiteCondLatticeWeight χ J 0 = 0 := by
        rw [finiteCondLatticeWeight_eq χ J 0 (a := (0 : 𝓞 K)) (by simp)]
        obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal χ.finiteConductor h𝔣
        have h𝔪_bot : 𝔪 ≠ ⊥ := fun hb ↦ χ.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))
        let v₀ : HeightOneSpectrum (𝓞 K) := ⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩
        have hv₀ : v₀ ∈ (finiteConductorModulus χ).support :=
          (mem_support_finiteConductorModulus_iff χ v₀).mpr (Ideal.dvd_iff_le.mpr hle)
        refine finiteCondWeightRing_apply_of_not_coprime χ fun hall ↦ ?_
        exact hall v₀ hv₀ v₀.asIdeal.zero_mem
      rw [hzero, zero_mul]
  · exact ite_eq_right hdeg

/-! ### 4. Global entire continuation, strip growth, and left-line bound -/

/-- For a normalized unitary Hecke character `χ` (`χ.shift = 0`, `heckeAvgImShift χ = 0`), the
function `s ↦ (s - 1) * L(χ, s)` extends to an entire function `G : ℂ → ℂ` that vanishes at
`s = 1` whenever `χ ≠ 1`, has order-two growth `O(exp(B ‖w‖^2))` on every open vertical strip
`a < Re w < b`, and satisfies the dual Gamma-ratio bound on every left vertical line `Re s = -δ`
(`δ > 0`). -/
theorem exists_entire_sub_one_mul_LSeries_normalized
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ s : ℂ, 1 < s.re →
        G s = (s - 1) *
          LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) ∧
      (χ ≠ 1 → G 1 = 0) ∧
      (∀ a b : ℝ, a < b →
        ∃ B > 0, G =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
          (fun w ↦ Real.exp (B * ‖w‖ ^ (2 : ℝ)))) ∧
      (∀ δ : ℝ, 0 < δ → ∃ M > 0, ∀ t : ℝ,
        ‖G (((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          ((((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤
          M * ‖heckeGammaFactor (heckeRealParity χ) (-heckeComplexFreq χ)
                (-heckeImagExp χ) (((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I) *
              (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ)
                (heckeImagExp χ) (((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖) := by
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  choose J hJ_cop hJ_cls using fun c : ClassGroup (𝓞 K) ↦ exists_rep_coprime χ c⁻¹
  set 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c))
  let L (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0))
  have hLM (c : ClassGroup (𝓞 K)) : L c ≤ M c := idealLattice_mul_le (J c) 𝔣0
  have hfinQ (c : ClassGroup (𝓞 K)) :
      Finite (M c ⧸ (L c).comap (M c).subtype) := by
    have hfin_q : Finite (𝓞 K ⧸ χ.finiteConductor) :=
      Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ χ.finiteConductor)
      (latticeQuotientEquivQuotient χ (J c) (hJ_cop c)).symm.toEquiv
  let _ (c : ClassGroup (𝓞 K)) : Fintype (M c ⧸ (L c).comap (M c).subtype) :=
    Fintype.ofFinite _
  let fePair (c : ClassGroup (𝓞 K)) : WeakFEPair ℂ :=
    heckeClassFEPair p m v hv_sum hD (hLM c) (finiteCondLatticeWeight_add_mem χ (J c))
  let classCoeff (c : ClassGroup (𝓞 K)) : ℂ :=
    ((χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c), coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ : ℂˣ)
  let F : ℂ → ℂ := fun s ↦ (heckeGammaFactor p m v s)⁻¹
  let G : ℂ → ℂ := fun s ↦
    (torsionOrder K : ℂ)⁻¹ *
      (F s * (∑ c : ClassGroup (𝓞 K),
          classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            ((s - 1) * (fePair c).Λ₀ (s / 2) + 2 * (fePair c).g₀)) -
       2 * (s - 1) *
         (if harmonicDeg p m = 0 ∧ χ.finiteConductor = ⊤ ∧ v = 0 then
           dslope F 0 s * ∑ c : ClassGroup (𝓞 K),
             classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s * (fePair c).f₀
         else 0))
  have ht0 : (torsionOrder K : ℂ) ≠ 0 := by
    have hpos : 0 < torsionOrder K := by rw [torsionOrder]; exact Nat.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hF_diff : Differentiable ℂ F := differentiable_inv_heckeGammaFactor p m v
  have hdslopeF_diff : Differentiable ℂ (dslope F 0) := fun s ↦
    ((analyticOnNhd_univ_iff_differentiable.mpr hF_diff).dslope 0 s (mem_univ s)).differentiableAt
  have hcpow_diff (c : ClassGroup (𝓞 K)) :
      Differentiable ℂ (fun s : ℂ ↦ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) := fun s ↦
    differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'))
  have hG_diff : Differentiable ℂ G := by
    have hsum1 : Differentiable ℂ (fun s : ℂ ↦ ∑ c : ClassGroup (𝓞 K),
        classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          ((s - 1) * (fePair c).Λ₀ (s / 2) + 2 * (fePair c).g₀)) := by
      refine Differentiable.fun_sum fun c _ ↦ ?_
      have hΛ₀ : Differentiable ℂ (fun s : ℂ ↦ (fePair c).Λ₀ (s / 2)) :=
        (fePair c).differentiable_Λ₀.comp (differentiable_id.div_const 2)
      exact ((differentiable_const _).mul (hcpow_diff c)).mul
        (((differentiable_id.sub (differentiable_const _)).mul hΛ₀).add (differentiable_const _))
    have hsum2 : Differentiable ℂ (fun s : ℂ ↦
        if harmonicDeg p m = 0 ∧ χ.finiteConductor = ⊤ ∧ v = 0 then
          dslope F 0 s * ∑ c : ClassGroup (𝓞 K),
            classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s * (fePair c).f₀
        else 0) := by
      by_cases htriv : harmonicDeg p m = 0 ∧ χ.finiteConductor = ⊤ ∧ v = 0
      · simp only [htriv, and_self, ↓reduceIte]
        refine hdslopeF_diff.mul (Differentiable.fun_sum fun c _ ↦ ?_)
        exact ((differentiable_const _).mul (hcpow_diff c)).mul (differentiable_const _)
      · simp only [htriv, ↓reduceIte]
        exact differentiable_const 0
    exact (differentiable_const _).mul
      ((hF_diff.mul hsum1).sub
        (((differentiable_const _).mul (differentiable_id.sub (differentiable_const _))).mul hsum2))
  have hG_ne0 : ∀ {s : ℂ}, s ≠ 0 →
      G s = (torsionOrder K : ℂ)⁻¹ * F s *
        ∑ c : ClassGroup (𝓞 K),
          classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            ((s - 1) * (fePair c).Λ₀ (s / 2) -
              (2 * (s - 1) / s) * (fePair c).f₀ + 2 * (fePair c).g₀) := by
    intro s hs0
    dsimp only [G]
    by_cases htriv : harmonicDeg p m = 0 ∧ χ.finiteConductor = ⊤ ∧ v = 0
    · have hF0 : F 0 = 0 := inv_heckeGammaFactor_zero_eq_zero p m v htriv.1 htriv.2.2
      have hdslope_s : dslope F 0 s = F s / s := by
        rw [dslope_of_ne F hs0, slope_def_field, hF0, sub_zero, sub_zero]
      simp only [htriv, and_self, ↓reduceIte, hdslope_s]
      have hrhs :
          F s * (∑ c : ClassGroup (𝓞 K),
              classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
                ((s - 1) * (fePair c).Λ₀ (s / 2) -
                  (2 * (s - 1) / s) * (fePair c).f₀ + 2 * (fePair c).g₀)) =
          F s * (∑ c : ClassGroup (𝓞 K),
              classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
                ((s - 1) * (fePair c).Λ₀ (s / 2) + 2 * (fePair c).g₀)) -
          2 * (s - 1) * (F s / s * ∑ c : ClassGroup (𝓞 K),
              classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s * (fePair c).f₀) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        field_simp [hs0]
        ring
      rw [mul_assoc, ← mul_assoc (2 : ℂ) (s - 1), ← hrhs, mul_assoc]
    · simp only [htriv, ↓reduceIte, mul_zero, sub_zero]
      rw [mul_assoc]
      congr 2
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hf0 : (fePair c).f₀ = 0 := by
        rw [heckeClassFEPair_f₀]
        exact weightedMellinConst_eq_zero_of_not_trivial hχ havg htriv hD (J c)
      rw [hf0]; ring
  have hG_div_sub_one : ∀ {s : ℂ}, s ≠ 0 → s ≠ 1 →
      G s / (s - 1) = (torsionOrder K : ℂ)⁻¹ * F s *
        ∑ c : ClassGroup (𝓞 K),
          classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            (fePair c).Λ (s / 2) := by
    intro s hs0 hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [div_eq_iff hs1', hG_ne0 hs0]
    have hterm (c : ClassGroup (𝓞 K)) :
        (s - 1) * (fePair c).Λ₀ (s / 2) - (2 * (s - 1) / s) * (fePair c).f₀ + 2 * (fePair c).g₀ =
          (s - 1) * (fePair c).Λ (s / 2) := by
      rw [WeakFEPair.Λ]
      have hε : (fePair c).ε = 1 := heckeClassFEPair_ε _ _ _ _ _ _ _
      have hk : (fePair c).k = 1 / 2 := heckeClassFEPair_k _ _ _ _ _ _ _
      rw [hε, hk]
      simp only [smul_eq_mul]
      have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := fun h ↦ hs1 (by linear_combination -2 * h)
      push_cast
      field_simp [hs0, h1s]
      ring
    simp_rw [hterm]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hG_LSeries : ∀ s : ℂ, 1 < s.re →
      G s = (s - 1) *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
    intro s hs
    have hs0 : 0 < s.re := zero_lt_one.trans hs
    have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
    have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have hgamma0 : heckeGammaFactor p m v s ≠ 0 := heckeGammaFactor_ne_zero_of_re_pos p m v hs0
    have hdiv := hG_div_sub_one hs_ne0 hs_ne1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    rw [div_eq_iff hs1'] at hdiv
    rw [hdiv]
    have hΛ_eq (c : ClassGroup (𝓞 K)) :
        (fePair c).Λ (s / 2) = mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) := by
      have hhalf : (fePair c).k < (s / 2).re := by
        rw [heckeClassFEPair_k, Complex.div_ofNat_re]; linarith
      exact ((fePair c).hasMellin hhalf).2.symm
    have hunfold (c : ClassGroup (𝓞 K)) :
        classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) *
          mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) =
        ((torsionOrder K : ℂ) * heckeGammaFactor p m v s) *
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hm_eq := mellin_weightedMellinKernel_sub_const p m v hv_sum hD (J c)
        zero_le_one (norm_finiteCondLatticeWeight_le_one hχ (J c))
        (finiteCondLatticeWeight_unit_compat hχ havg (J c)) hs
      have hfe_f : (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) =
          fun u : ℝ ↦ weightedMellinKernel p m v D (M c) (finiteCondLatticeWeight χ (J c)) u -
            weightedMellinConst p m v D (M c) (finiteCondLatticeWeight χ (J c)) := by
        funext u
        rw [heckeClassFEPair_f, heckeClassFEPair_f₀]
      rw [hfe_f, hm_eq]
      have ha_val (a : idealSet K (J c)) :
          finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 =
            (unitaryHeckeWeight χ hχ).1 ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) := by
        set x0 : 𝓞 K := idealLatticePreimage (J c) ⟨a.1, a.2.2⟩
        have hx0 := idealLatticePreimage_spec (J c) ⟨a.1, a.2.2⟩
        have hI_eq : ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) = Ideal.span {x0} :=
          idealSetEquivPrincipal_apply_fst a hx0.2
        have hx0_ne : x0 ≠ 0 := by
          intro h0
          have hbot : ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) = ⊥ := by
            rw [hI_eq, h0, Ideal.span_singleton_eq_bot]
          exact nonZeroDivisors.ne_zero (idealSetEquivPrincipal K (J c) a).1.1.2 hbot
        rw [finiteCondLatticeWeight_eq χ (J c) ⟨a.1, a.2.2⟩ hx0.2, hI_eq]
        have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
            ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal := by
          rw [Modulus.isCoprimeTo_iff]
          constructor
          · intro h v hv hmem
            exact h.2 v hv
              (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hmem))
          · intro h
            refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun v hv hdvd ↦ ?_⟩
            exact h v hv ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp (Ideal.le_of_dvd hdvd))
        by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
        · have hx0K : (x0 : K) ≠ 0 := by exact_mod_cast hx0_ne
          set xK : Kˣ := Units.mk0 (x0 : K) hx0K
          have hprin : toPrincipalIdeal (𝓞 K) K xK =
              FractionalIdeal.mk0 K ⟨Ideal.span {x0},
                mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ := by
            apply Units.ext
            rw [coe_toPrincipalIdeal]
            simp [xK]
          have hxK_mem :
              toPrincipalIdeal (𝓞 K) K xK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
            rw [hprin]; exact coe_mk0_mem_idealsPrimeTo hcop
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
          change _ * archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
              (mixedEmbedding K (xK : K)) = _
          rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xK, ← Units.val_mul,
            ← idealCharacter_apply_toPrincipalIdeal_general χ xK hxK_mem]
          congr 2
          exact Subtype.ext hprin
        · have hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal :=
            fun h ↦ hcop (hcop_iff.mpr h)
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_not_coprime χ hnot, zero_mul]
      set F_I : {I : (Ideal (𝓞 K))⁰ // (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} →
          ℂ := fun I ↦ (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
      have hFn : Summable fun I ↦ ‖F_I I‖ := by
        have hbase :=
          ((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm).subtype
            (fun I : (Ideal (𝓞 K))⁰ ↦ (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)))
        refine hbase.congr fun I ↦ ?_
        simp only [Function.comp_apply, F_I, idealTerm_def,
          UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, Complex.cpow_neg,
          div_eq_mul_inv]
      have h1_sum : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
      have htsum_idealSet :
          (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            (torsionOrder K : ℂ) * ∑' I, F_I I := by
        have hcongr : (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            ∑' a : idealSet K (J c), F_I (idealSetEquivPrincipal K (J c) a).1 * 1 := by
          refine tsum_congr fun a ↦ ?_
          rw [ha_val a, ← absNorm_idealSetEquivPrincipal_fst a, Complex.ofReal_natCast, mul_one]
        rw [hcongr, (idealSetEquivPrincipal K (J c)).tsum_eq
          (fun q ↦ F_I q.1 * (1 : ℂ)), ← tsum_mul_tsum_of_summable_norm hFn h1_sum]
        rw [tsum_const, torsionOrder, nsmul_eq_mul, mul_one, mul_comm]
      have hclass_iff (𝔟 : (Ideal (𝓞 K))⁰) :
          ClassGroup.mk0 𝔟 = c ↔ IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J c : Ideal (𝓞 K))) := by
        have h1 : ClassGroup.mk0 𝔟 = c ↔ ClassGroup.mk0 (𝔟 * J c) = 1 := by
          rw [map_mul, hJ_cls c, mul_inv_eq_one]
        rw [h1, ClassGroup.mk0_eq_one_iff]
        rfl
      let e_dvd : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} ≃
          {I : (Ideal (𝓞 K))⁰ // (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} :=
        (Equiv.subtypeEquivRight hclass_iff).trans <|
          ((Equiv.dvd (J c)).subtypeEquiv (q := fun I ↦ IsPrincipal (I.1 : Ideal (𝓞 K)))
            fun 𝔟 ↦ by rw [Equiv.dvd_apply, Submonoid.coe_mul, mul_comm]).trans <|
          (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J c ∣ I)
            fun I : (Ideal (𝓞 K))⁰ ↦ IsPrincipal (I : Ideal (𝓞 K))).trans <|
          Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
      have htsum_dvd : (∑' I, F_I I) =
          (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) *
            ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
              (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
        rw [← e_dvd.tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun 𝔟 ↦ ?_
        have he_val : ((e_dvd 𝔟).1 : Ideal (𝓞 K)) = (J c : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := rfl
        simp only [F_I, he_val, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring
      rw [htsum_idealSet, htsum_dvd]
      have hcoeff_mul : classCoeff c * (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) = 1 := by
        rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ (hJ_cop c)]
        dsimp only [classCoeff]
        rw [← Units.val_mul]
        have hinv : (χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c),
            coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ *
            χ.idealCharacter ⟨FractionalIdeal.mk0 K ⟨(J c : Ideal (𝓞 K)),
              mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp (hJ_cop c)).1⟩,
              coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩ = 1 := inv_mul_cancel _
        rw [hinv, Units.val_one]
      have hN_mul : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
        have hN0 : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'
        rw [← Complex.cpow_add _ _ hN0, add_neg_cancel, Complex.cpow_zero]
      calc classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            (heckeGammaFactor p m v s * ((torsionOrder K : ℂ) *
              ((unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) *
                (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) *
                ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                  (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                    (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))))
          = (classCoeff c * (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K))) *
            ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
              (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            (((torsionOrder K : ℂ) * heckeGammaFactor p m v s) *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by ring
        _ = ((torsionOrder K : ℂ) * heckeGammaFactor p m v s) *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
            rw [hcoeff_mul, hN_mul, one_mul, one_mul]
    have hL_eq : LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s =
        ∑ c : ClassGroup (𝓞 K),
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
      rw [LSeries_normCoeff K hsum_all]
      let e_fib : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}) ≃
          (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv ClassGroup.mk0
      rw [← e_fib.tsum_eq]
      have hsum_sig := e_fib.summable_iff.mpr hsum_all
      change (∑' p : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}),
          (idealTerm K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction s ∘ e_fib) p) = _
      rw [Summable.tsum_sigma' (fun c ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
        tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ tsum_congr fun 𝔟 ↦ ?_
      simp [e_fib, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
    simp_rw [hΛ_eq, hunfold]
    rw [← Finset.mul_sum, ← hL_eq]
    dsimp only [F]
    field_simp [ht0, hgamma0]
  refine ⟨G, hG_diff, hG_LSeries, ?_, ?_, ?_⟩
  · -- Vanishing at `s = 1` when `χ ≠ 1` via identity principle against `HeckeCharacterL`.
    intro hχ_ne
    obtain ⟨G₁, hG₁_an, hG₁_eq, hG₁_zero⟩ :=
      exists_analyticOnNhd_sub_one_mul_LSeries_normalized hχ havg
    have hG_an : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} :=
      (analyticOnNhd_univ_iff_differentiable.mpr hG_diff).mono (subset_univ _)
    have hU_preconn : IsPreconnected {s : ℂ | 0 < s.re} := by
      have hconv : Convex ℝ {s : ℂ | 0 < s.re} := fun x hx y hy a b ha hb hab ↦ by
        change 0 < (a • x + b • y).re
        rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy
        · nlinarith [show 0 < x.re from hx, show 0 < y.re from hy]
      exact hconv.isPreconnected
    have hev : G =ᶠ[𝓝 (2 : ℂ)] G₁ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨{s : ℂ | 1 < s.re},
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num),
        fun s hs ↦ (hG_LSeries s hs).trans (hG₁_eq s hs).symm⟩
    have hEqOn : EqOn G G₁ {s : ℂ | 0 < s.re} :=
      hG_an.eqOn_of_preconnected_of_eventuallyEq hG₁_an hU_preconn (by norm_num) hev
    rw [hEqOn (by norm_num : (1 : ℂ) ∈ {s : ℂ | 0 < s.re}), hG₁_zero hχ_ne]
  · -- Vertical-strip growth `O(exp(B ‖w‖^2))`.
    intro a b hab
    obtain ⟨C_F, hC_F0, hF_bd⟩ := exists_norm_inv_heckeGammaFactor_le_exp_sq p m v
    choose M_c hM_c0 hΛ_bd using fun c : ClassGroup (𝓞 K) ↦
      exists_norm_Λ₀_le_of_re_mem_Icc (fePair c) (a / 2) (b / 2)
    set K₁ : ℝ := ∑ c : ClassGroup (𝓞 K),
      ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ b *
        (2 * M_c c + 2 * ‖(fePair c).g₀‖)
    set K₂ : ℝ := 4 * (1 + ‖F 0‖) * ∑ c : ClassGroup (𝓞 K),
      ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ b * ‖(fePair c).f₀‖
    set K_tot : ℝ := ‖(torsionOrder K : ℂ)⁻¹‖ * (K₁ + K₂)
    refine ⟨C_F + 1, by linarith, Asymptotics.IsBigO.of_bound K_tot ?_⟩
    have hmem_cob : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, (1 : ℝ) ≤ ‖w‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1 : ℝ))
    have hmem_strip : ∀ᶠ w : ℂ in 𝓟 (Complex.re ⁻¹' Set.Ioo a b),
        a < w.re ∧ w.re < b :=
      Filter.eventually_principal.mpr fun w hw ↦ hw
    filter_upwards [Filter.Eventually.filter_mono inf_le_left hmem_cob,
      Filter.Eventually.filter_mono inf_le_right hmem_strip] with w hw1 ⟨haw, hwb⟩
    have hw_exp : 1 ≤ Real.exp (‖w‖ ^ (2 : ℝ)) :=
      Real.one_le_exp (by rw [Real.rpow_two]; positivity)
    have hF_exp : 1 ≤ Real.exp (C_F * ‖w‖ ^ (2 : ℝ)) :=
      Real.one_le_exp (mul_nonneg hC_F0 (by rw [Real.rpow_two]; positivity))
    have hw_sub1 : ‖w - 1‖ ≤ 2 * Real.exp (‖w‖ ^ (2 : ℝ)) := by
      have h1 : ‖w - 1‖ ≤ ‖w‖ + 1 := by simpa using norm_sub_le w (1 : ℂ)
      have h2 : ‖w‖ + 1 ≤ 2 * ‖w‖ := by linarith
      have h3 : ‖w‖ ≤ ‖w‖ ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
      have h4 : ‖w‖ ^ (2 : ℝ) ≤ Real.exp (‖w‖ ^ (2 : ℝ)) := by
        linarith [Real.add_one_le_exp (‖w‖ ^ (2 : ℝ))]
      linarith
    have hN_bd (c : ClassGroup (𝓞 K)) :
        ‖(Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w‖ ≤
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ b := by
      have hN1 : (1 : ℝ) ≤ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (absNorm_pos_nz (J c))
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one hN1)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 hwb.le
    have hsum1_bd :
        ‖F w * ∑ c : ClassGroup (𝓞 K),
            classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w *
              ((w - 1) * (fePair c).Λ₀ (w / 2) + 2 * (fePair c).g₀)‖ ≤
          K₁ * Real.exp ((C_F + 1) * ‖w‖ ^ (2 : ℝ)) := by
      rw [norm_mul]
      have hsum_le :
          ‖∑ c : ClassGroup (𝓞 K),
              classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w *
                ((w - 1) * (fePair c).Λ₀ (w / 2) + 2 * (fePair c).g₀)‖ ≤
            K₁ * Real.exp (‖w‖ ^ (2 : ℝ)) := by
        rw [show K₁ * Real.exp (‖w‖ ^ (2 : ℝ)) =
          ∑ c : ClassGroup (𝓞 K),
            ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ b *
              (2 * M_c c + 2 * ‖(fePair c).g₀‖) * Real.exp (‖w‖ ^ (2 : ℝ)) by
          rw [Finset.sum_mul]]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
        rw [norm_mul, norm_mul]
        have hΛw : ‖(fePair c).Λ₀ (w / 2)‖ ≤ M_c c := by
          refine hΛ_bd c (w / 2) ?_ ?_ <;> (rw [Complex.div_ofNat_re]; linarith)
        have hinner : ‖(w - 1) * (fePair c).Λ₀ (w / 2) + 2 * (fePair c).g₀‖ ≤
            (2 * M_c c + 2 * ‖(fePair c).g₀‖) * Real.exp (‖w‖ ^ (2 : ℝ)) := by
          calc ‖(w - 1) * (fePair c).Λ₀ (w / 2) + 2 * (fePair c).g₀‖
              ≤ ‖w - 1‖ * ‖(fePair c).Λ₀ (w / 2)‖ + 2 * ‖(fePair c).g₀‖ := by
                simpa [norm_mul] using norm_add_le ((w - 1) * (fePair c).Λ₀ (w / 2))
                  (2 * (fePair c).g₀)
            _ ≤ (2 * Real.exp (‖w‖ ^ (2 : ℝ))) * M_c c +
                  2 * ‖(fePair c).g₀‖ * Real.exp (‖w‖ ^ (2 : ℝ)) := by
                refine add_le_add (mul_le_mul hw_sub1 hΛw (norm_nonneg _) (by positivity)) ?_
                nlinarith [norm_nonneg (fePair c).g₀]
            _ = (2 * M_c c + 2 * ‖(fePair c).g₀‖) * Real.exp (‖w‖ ^ (2 : ℝ)) := by ring
        calc ‖classCoeff c‖ * ‖(Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w‖ *
              ‖(w - 1) * (fePair c).Λ₀ (w / 2) + 2 * (fePair c).g₀‖
            ≤ ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ b *
                ((2 * M_c c + 2 * ‖(fePair c).g₀‖) * Real.exp (‖w‖ ^ (2 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hN_bd c) (norm_nonneg _)) hinner
                (norm_nonneg _) (mul_nonneg (norm_nonneg _)
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          _ = _ := by ring
      calc ‖F w‖ * ‖∑ c : ClassGroup (𝓞 K),
              classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w *
                ((w - 1) * (fePair c).Λ₀ (w / 2) + 2 * (fePair c).g₀)‖
          ≤ Real.exp (C_F * ‖w‖ ^ (2 : ℝ)) * (K₁ * Real.exp (‖w‖ ^ (2 : ℝ))) :=
            mul_le_mul (hF_bd w hw1) hsum_le (norm_nonneg _) (Real.exp_pos _).le
        _ = K₁ * Real.exp ((C_F + 1) * ‖w‖ ^ (2 : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hsum2_bd :
        ‖2 * (w - 1) *
            (if harmonicDeg p m = 0 ∧ χ.finiteConductor = ⊤ ∧ v = 0 then
              dslope F 0 w * ∑ c : ClassGroup (𝓞 K),
                classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w * (fePair c).f₀
            else 0)‖ ≤
          K₂ * Real.exp ((C_F + 1) * ‖w‖ ^ (2 : ℝ)) := by
      have hK2_nonneg : 0 ≤ K₂ := mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (norm_nonneg _))
      split_ifs with htriv
      · have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw1; linarith
        have hdslope_bd : ‖dslope F 0 w‖ ≤ (1 + ‖F 0‖) * Real.exp (C_F * ‖w‖ ^ (2 : ℝ)) := by
          rw [dslope_of_ne F hw0, slope_def_field, sub_zero, norm_div]
          calc ‖F w - F 0‖ / ‖w‖
              ≤ ‖F w - F 0‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hw1
            _ = ‖F w - F 0‖ := div_one _
            _ ≤ ‖F w‖ + ‖F 0‖ := norm_sub_le _ _
            _ ≤ Real.exp (C_F * ‖w‖ ^ (2 : ℝ)) + ‖F 0‖ * Real.exp (C_F * ‖w‖ ^ (2 : ℝ)) := by
                refine add_le_add (hF_bd w hw1) ?_
                nlinarith [norm_nonneg (F 0)]
            _ = (1 + ‖F 0‖) * Real.exp (C_F * ‖w‖ ^ (2 : ℝ)) := by ring
        have hsumf_bd :
            ‖∑ c : ClassGroup (𝓞 K),
                classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w * (fePair c).f₀‖ ≤
              ∑ c : ClassGroup (𝓞 K),
                ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ b * ‖(fePair c).f₀‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hN_bd c) (norm_nonneg _)) (norm_nonneg _)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
        calc 2 * ‖w - 1‖ * (‖dslope F 0 w‖ *
              ‖∑ c : ClassGroup (𝓞 K),
                classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w * (fePair c).f₀‖)
            ≤ 2 * (2 * Real.exp (‖w‖ ^ (2 : ℝ))) *
                (((1 + ‖F 0‖) * Real.exp (C_F * ‖w‖ ^ (2 : ℝ))) *
                  ∑ c : ClassGroup (𝓞 K),
                    ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ b *
                      ‖(fePair c).f₀‖) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hw_sub1 zero_le_two)
                (mul_le_mul hdslope_bd hsumf_bd (norm_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = K₂ * (Real.exp (C_F * ‖w‖ ^ (2 : ℝ)) * Real.exp (‖w‖ ^ (2 : ℝ))) := by
              dsimp only [K₂]; ring
          _ = K₂ * Real.exp ((C_F + 1) * ‖w‖ ^ (2 : ℝ)) := by
              rw [← Real.exp_add]; congr 2; ring
      · simp only [mul_zero, norm_zero]
        exact mul_nonneg hK2_nonneg (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    dsimp only [G]
    rw [norm_mul]
    calc ‖(torsionOrder K : ℂ)⁻¹‖ *
          ‖F w * (∑ c : ClassGroup (𝓞 K),
              classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w *
                ((w - 1) * (fePair c).Λ₀ (w / 2) + 2 * (fePair c).g₀)) -
           2 * (w - 1) *
             (if harmonicDeg p m = 0 ∧ χ.finiteConductor = ⊤ ∧ v = 0 then
               dslope F 0 w * ∑ c : ClassGroup (𝓞 K),
                 classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ w * (fePair c).f₀
             else 0)‖
        ≤ ‖(torsionOrder K : ℂ)⁻¹‖ *
            (K₁ * Real.exp ((C_F + 1) * ‖w‖ ^ (2 : ℝ)) +
              K₂ * Real.exp ((C_F + 1) * ‖w‖ ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add hsum1_bd hsum2_bd)) (norm_nonneg _)
      _ = K_tot * Real.exp ((C_F + 1) * ‖w‖ ^ (2 : ℝ)) := by dsimp only [K_tot]; ring
  · -- Left vertical-line dual bound on `Re s = -δ`.
    intro δ hδ
    choose C_cls hC_cls0 hZ_cls using fun c : ClassGroup (𝓞 K) ↦
      mellin_dual_bound_for_class hχ havg (J c) hD hδ
    set M_bound : ℝ := 1 + ‖(torsionOrder K : ℂ)⁻¹‖ *
      ∑ c : ClassGroup (𝓞 K),
        ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (-δ) * C_cls c
    have hM_pos : 0 < M_bound := by
      have hsum0 : 0 ≤ ∑ c : ClassGroup (𝓞 K),
          ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (-δ) * C_cls c :=
        Finset.sum_nonneg fun c _ ↦
          mul_nonneg (mul_nonneg (norm_nonneg _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hC_cls0 c)
      dsimp only [M_bound]
      linarith [mul_nonneg (norm_nonneg (torsionOrder K : ℂ)⁻¹) hsum0]
    refine ⟨M_bound, hM_pos, fun t ↦ ?_⟩
    set s : ℂ := ((-δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = -δ := by simp [s]
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs_re; linarith
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs_re; linarith
    choose Z hZ_norm hZ_eq using fun c : ClassGroup (𝓞 K) ↦ hZ_cls c t
    rw [hG_div_sub_one hs0 hs1]
    have hfact :
        (torsionOrder K : ℂ)⁻¹ * F s *
          ∑ c : ClassGroup (𝓞 K),
            classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s * (fePair c).Λ (s / 2) =
        (heckeGammaFactor p (-m) (-v) (((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I) * F s) *
          ((torsionOrder K : ℂ)⁻¹ * ∑ c : ClassGroup (𝓞 K),
            classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s * Z c) := by
      have hsum_eq :
          (∑ c : ClassGroup (𝓞 K),
            classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s * (fePair c).Λ (s / 2)) =
          heckeGammaFactor p (-m) (-v) (((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I) *
            ∑ c : ClassGroup (𝓞 K),
              classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s * Z c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hZ_eq c]; ring
      rw [hsum_eq]; ring
    rw [hfact, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_mul]
    have hsum_le :
        ‖∑ c : ClassGroup (𝓞 K),
            classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s * Z c‖ ≤
          ∑ c : ClassGroup (𝓞 K),
            ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (-δ) * C_cls c := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (absNorm_pos_nz (J c))), hs_re]
      exact mul_le_mul_of_nonneg_left (hZ_norm c)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    calc ‖(torsionOrder K : ℂ)⁻¹‖ *
          ‖∑ c : ClassGroup (𝓞 K),
            classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s * Z c‖
        ≤ ‖(torsionOrder K : ℂ)⁻¹‖ *
            ∑ c : ClassGroup (𝓞 K),
              ‖classCoeff c‖ * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℝ) ^ (-δ) * C_cls c :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ ≤ M_bound := by dsimp only [M_bound]; linarith

end GlobalHecke

end TauCeti.LFunctions
