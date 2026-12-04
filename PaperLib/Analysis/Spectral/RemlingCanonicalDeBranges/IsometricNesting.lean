module

public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.WeylKernelODE

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Isometric Nesting Characterization via Indivisible Intervals

This module characterizes when one de Branges space `ℋ(E(x₁))` in a canonical Hamiltonian chain
embeds isometrically into `ℋ(E(x₂))` (`PaperLib.CanonicalSystem.deBrangesSpace_isometric_iff`): the
inclusion is isometric if and only if `[a, x₂]` contains no indivisible interval surrounding `x₁`.

## Main results

* `PaperLib.CanonicalSystem.deBrangesSpace_isometric_self`: reflexivity at `x₁ = x₂`.
* `PaperLib.CanonicalSystem.deBrangesSpace_isometric_iff`: exact equivalence between isometric
  inclusion `ℋ(E(x₁)) ↪ ℋ(E(x₂))` and absence of an indivisible interval surrounding `x₁` in
  `[a, x₂]`.
* `PaperLib.CanonicalSystem.deBrangesSpace_strictly_contractive_of_isIndivisibleAround`: strict
  contraction at interior points of indivisible intervals.
* `PaperLib.CanonicalSystem.not_isIndivisibleOn_one`: the constant identity Hamiltonian has no
  indivisible intervals.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70, 2018.

All results are proved under standard Lean axioms.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal Topology

open CanonicalSystem

namespace PaperLib.CanonicalSystem

section IndivisibleCharacterization

private noncomputable abbrev L2C (a x : ℝ) := Lp (EuclideanSpace ℂ (Fin 2)) 2 (canonicalMeasure a x)

private noncomputable def projC (i : Fin 2) : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i

private theorem isIsometricSubspace_iff_restrict_mem_ker
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0) :
    DeBranges.IsIsometricSubspace
        ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁) (deBrangesE_ne_zero_ofReal hH hx₁)
        ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
          (integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁))
        (deBrangesE_ne_zero_ofReal hH hx₂) ↔
      ∀ g ∈ LinearMap.ker (weylTransform hH hx₂
          (integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁)).toLinearMap,
        restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g ∈
          LinearMap.ker (weylTransform hH hx₁ hpos₁).toLinearMap := by
  have hpos₂ := integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁
  let W₁ := weylTransform hH hx₁ hpos₁
  let W₂ := weylTransform hH hx₂ hpos₂
  let S₁ := Submodule.span ℂ (Set.range (WeightedL2H.basisVec hH hx₁))
  let S₂ := Submodule.span ℂ (Set.range (WeightedL2H.basisVec hH hx₂))
  let C₂ := S₂.topologicalClosure
  have hK₁ : LinearMap.ker W₁.toLinearMap = S₁ᗮ := ker_weylTransform hH hx₁ hpos₁
  have hK₂ : LinearMap.ker W₂.toLinearMap = S₂ᗮ := ker_weylTransform hH hx₂ hpos₂
  have hC₂_eq : C₂ = (LinearMap.ker W₂.toLinearMap)ᗮ := by
    rw [hK₂, Submodule.orthogonal_orthogonal_eq_closure]
  have hw₂_norm : ∀ v : WeightedL2H H a x₂,
      ‖W₂ v‖ ^ 2 + ‖v - C₂.starProjection v‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    let p : WeightedL2H H a x₂ := (C₂.orthogonalProjectionOnto v : WeightedL2H H a x₂)
    have hp_def : C₂.starProjection v = p := rfl
    have hsub_mem : v - p ∈ C₂ᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hsub_ker : v - p ∈ LinearMap.ker W₂.toLinearMap := by
      rw [hK₂]; exact Submodule.orthogonal_le (Submodule.le_topologicalClosure S₂) hsub_mem
    have hker : W₂ (v - p) = 0 := LinearMap.mem_ker.mp hsub_ker
    have hp_perp : p ∈ (LinearMap.ker W₂.toLinearMap)ᗮ := by
      rw [← hC₂_eq]; exact (C₂.orthogonalProjectionOnto v).2
    have hW₂_eq : W₂ v = W₂ p := by
      rw [show v = p + (v - p) by abel, map_add, hker, add_zero]
    have hW₂_iso : ‖W₂ p‖ = ‖p‖ := by
      have ha := congrArg norm (weylTransformEquiv_apply hH hx₂ hpos₂ ⟨p, hp_perp⟩)
      exact ha.symm.trans ((weylTransformEquiv hH hx₂ hpos₂).norm_map _)
    have hinn : ⟪p, v - p⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hsub_mem p (C₂.orthogonalProjectionOnto v).2
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (v - p) hinn
    rw [show p + (v - p) = v by abel, ← sq, ← sq, ← sq] at hpyth
    rw [hp_def, hW₂_eq, hW₂_iso, ← hpyth]
  constructor
  · intro hiso g hg
    rw [DeBranges.isIsometricSubspace_iff] at hiso
    rw [hK₁, ← Submodule.triorthogonal_eq_orthogonal (K := S₁), Submodule.mem_orthogonal]
    intro u₁ hu₁
    have hu₁' : u₁ ∈ (LinearMap.ker W₁.toLinearMap)ᗮ := by rwa [hK₁]
    let F := W₁ u₁
    have hF_norm : ‖F‖ = ‖u₁‖ := by
      have ha := congrArg norm (weylTransformEquiv_apply hH hx₁ hpos₁ ⟨u₁, hu₁'⟩)
      exact ha.symm.trans ((weylTransformEquiv hH hx₁ hpos₁).norm_map _)
    obtain ⟨G, hGF, hG_norm⟩ := hiso F
    let ι := extendWeightedL2H hH hx₁ hx₂ hx₁₂
    have hG_eq : G = W₂ (ι u₁) := DeBranges.deBrangesSpace_ext_apply fun z ↦
      (hGF z).trans (weylTransform_extendWeightedL2H hH hx₁ hx₂ hx₁₂ hpos₁ hpos₂ u₁ z).symm
    have hW₂_norm : ‖W₂ (ι u₁)‖ = ‖ι u₁‖ := by rw [← hG_eq, hG_norm, hF_norm, ι.norm_map]
    have hsub0 : ι u₁ - C₂.starProjection (ι u₁) = 0 := by
      have hsq := hw₂_norm (ι u₁)
      rw [hW₂_norm] at hsq
      have hn : ‖ι u₁ - C₂.starProjection (ι u₁)‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    have hperp : ι u₁ ∈ (LinearMap.ker W₂.toLinearMap)ᗮ := by
      rw [← hC₂_eq, show ι u₁ = (C₂.orthogonalProjectionOnto (ι u₁) : WeightedL2H H a x₂) from
        sub_eq_zero.mp hsub0]
      exact (C₂.orthogonalProjectionOnto (ι u₁)).2
    have h0 : ⟪ι u₁, g⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hperp g hg)
    rw [inner_extendWeightedL2H hH hx₁ hx₂ hx₁₂ u₁ g] at h0
    simpa [inner_eq_zero_symm] using h0
  · intro hker
    rw [DeBranges.isIsometricSubspace_iff]; intro F
    let u₁ : (LinearMap.ker W₁.toLinearMap)ᗮ := (weylTransformEquiv hH hx₁ hpos₁).symm F
    have hFu₁ : W₁ u₁.1 = F := by
      rw [← weylTransformEquiv_apply hH hx₁ hpos₁ u₁]
      exact (weylTransformEquiv hH hx₁ hpos₁).apply_symm_apply F
    have hu₁_norm : ‖u₁.1‖ = ‖F‖ := (weylTransformEquiv hH hx₁ hpos₁).symm.norm_map F
    let ι := extendWeightedL2H hH hx₁ hx₂ hx₁₂
    refine ⟨W₂ (ι u₁.1), fun z ↦ ?_, ?_⟩
    · rw [weylTransform_extendWeightedL2H hH hx₁ hx₂ hx₁₂ hpos₁ hpos₂ u₁.1 z, hFu₁]
    · have hperp : ι u₁.1 ∈ (LinearMap.ker W₂.toLinearMap)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro g hg
        rw [inner_eq_zero_symm, inner_extendWeightedL2H hH hx₁ hx₂ hx₁₂ u₁.1 g]
        exact inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal _ _).mp u₁.2 _ (hker g hg))
      have hmemC₂ : ι u₁.1 ∈ C₂ := hC₂_eq ▸ hperp
      have hproj : C₂.starProjection (ι u₁.1) = ι u₁.1 :=
        Submodule.starProjection_eq_self_iff.mpr hmemC₂
      have hsq := hw₂_norm (ι u₁.1)
      rw [hproj, sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
      have hnorm : ‖W₂ (ι u₁.1)‖ = ‖ι u₁.1‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact hnorm.trans ((ι.norm_map u₁.1).trans hu₁_norm)

private theorem transferMatrix_on_indivisible
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b c d : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsRankOneProj P)
    (hI : ∀ᵐ s ∂volume.restrict (Icc c d), H s = (H s).trace • P)
    {t : ℝ} (ht : t ∈ Icc c d) (z : ℂ) :
    transferMatrix H a t z =
      (1 + (z * ((∫ s in c..t, (H s).trace) : ℂ)) • (symplecticJ * liftRealMatrix P)) *
        transferMatrix H a c z := by
  have hHcd : IsCanonicalHamiltonianOn H c d := hH.mono hac hcd hdb
  have htr_int : IntegrableOn (fun s ↦ (H s).trace) (Icc c d) :=
    (isCanonicalHamiltonianOn_iff_trace.mp hHcd).2.2.1
  let F : ℝ → ℝ := fun s ↦ ∫ r in c..s, (H r).trace
  let U : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    1 + (z * (F s : ℂ)) • (symplecticJ * liftRealMatrix P)
  have hU_cont : ContinuousOn U (Icc c d) := by
    have hprim : ContinuousOn F (Icc c d) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (uIcc_of_le hcd ▸ htr_int)
      rwa [uIcc_of_le hcd] at h
    have h1 : ContinuousOn (fun s ↦ z * (F s : ℂ)) (Icc c d) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hprim)
    exact continuousOn_const.add (h1.smul continuousOn_const)
  have hU_sol : ∀ s ∈ Icc c d, U s = U c + z • ∫ r in c..s,
      (symplecticJ * liftRealMatrix (H r)) * U r := by
    intro s hs
    have hUc : U c = 1 := by simp [U, F]
    have hsq : (symplecticJ * liftRealMatrix P) * (symplecticJ * liftRealMatrix P) = 0 :=
      symplecticJ_mul_liftRealMatrix_sq_of_isRankOneProj hP
    have hcongr : ∫ r in c..s, (symplecticJ * liftRealMatrix (H r)) * U r =
        ∫ r in c..s, ((H r).trace : ℂ) • (symplecticJ * liftRealMatrix P) := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hI)] with r hr hrm
      have hHr := hr hrm
      dsimp only [U]
      conv_lhs =>
        rw [hHr, liftRealMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
          Matrix.mul_one, Matrix.mul_smul, hsq, smul_zero, add_zero]
    rw [hUc, hcongr, intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal]
    simp only [U, F, smul_smul]
  have hU_eq := transferMatrix_unique hHcd z hU_cont hU_sol t ht
  rw [show U c = 1 by simp [U, F], mul_one] at hU_eq
  rw [transferMatrix_cocycle hH hac ht.1 (ht.2.trans hdb) z, ← hU_eq]
  simp only [U, F, intervalIntegral.integral_ofReal]

private theorem not_isIsometricSubspace_of_isIndivisibleAround
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0)
    (hind : IsIndivisibleAround H a x₂ x₁) :
    ¬ DeBranges.IsIsometricSubspace
        ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁) (deBrangesE_ne_zero_ofReal hH hx₁)
        ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
          (integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁))
        (deBrangesE_ne_zero_ofReal hH hx₂) := by
  rw [isIsometricSubspace_iff_restrict_mem_ker hH hx₁ hx₂ hx₁₂ hpos₁]
  push Not
  rw [isIndivisibleAround_iff] at hind
  obtain ⟨c, d, hac, hcx₁, hx₁d, hdx₂, hcd_ind, hA₁_pos, hA₂_pos⟩ := hind
  rw [isIndivisibleOn_iff] at hcd_ind
  obtain ⟨hcd, P, hP, hI⟩ := hcd_ind
  obtain ⟨v, hv0, rfl⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP
  let A₁ := ∫ t in c..x₁, (H t).trace
  let A₂ := ∫ t in x₁..d, (H t).trace
  let vC : Fin 2 → ℂ := fun i ↦ (v i : ℂ)
  let cfun : ℝ → ℂ := fun t ↦ if t ∈ Icc c d then (if t ≤ x₁ then (A₂ : ℂ) else -(A₁ : ℂ)) else 0
  let graw : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦
    WithLp.toLp 2 (cfun t • (liftRealMatrix (CFC.sqrt (H t)) *ᵥ vC))
  have hc_meas' : Measurable cfun :=
    Measurable.ite measurableSet_Icc
      (Measurable.ite measurableSet_Iic measurable_const measurable_const) measurable_const
  have hgraw_meas : AEStronglyMeasurable graw (canonicalMeasure a x₂) := by
    rw [canonicalMeasure_def]
    refine AEStronglyMeasurable.smul_measure ?_ _
    have hm_sqrt : ∀ i j, AEStronglyMeasurable (fun t ↦ (CFC.sqrt (H t) i j : ℂ))
        (volume.restrict (Icc a x₂)) := fun i j ↦
      (Complex.continuous_ofReal.measurable.comp ((measurable_pi_iff.mp
        (measurable_pi_iff.mp Matrix.measurable_cfc_sqrt i) j))).comp_aemeasurable
        (hH.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right hx₂.2) le_rfl)).aemeasurable
        |>.aestronglyMeasurable
    have hcomp : ∀ i, AEStronglyMeasurable (fun t ↦ (graw t).ofLp i)
        (volume.restrict (Icc a x₂)) := fun i ↦ by
      have heq : (fun t ↦ (graw t).ofLp i) = fun t ↦
          cfun t * ((CFC.sqrt (H t) i 0 : ℂ) * vC 0 + (CFC.sqrt (H t) i 1 : ℂ) * vC 1) := by
        ext t
        simp only [graw, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, liftRealMatrix_apply]
      rw [heq]
      exact hc_meas'.aestronglyMeasurable.mul
        (((hm_sqrt i 0).mul aestronglyMeasurable_const).add
          ((hm_sqrt i 1).mul aestronglyMeasurable_const))
    have hpi : AEStronglyMeasurable (fun t ↦ (graw t).ofLp) (volume.restrict (Icc a x₂)) := by
      have heq : (fun t ↦ (graw t).ofLp) = fun t ↦ ![(graw t).ofLp 0, (graw t).ofLp 1] := by
        ext t i; fin_cases i <;> rfl
      rw [heq]
      have hc : Continuous (fun p : ℂ × ℂ ↦ ![p.1, p.2]) :=
        continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
      exact hc.comp_aestronglyMeasurable ((hcomp 0).prodMk (hcomp 1))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp_aestronglyMeasurable hpi
  have hgraw_memLp : MemLp graw 2 (canonicalMeasure a x₂) := by
    rw [memLp_two_iff_integrable_sq_norm hgraw_meas]
    have htr_int : IntegrableOn (fun t ↦ (H t).trace) (Icc a x₂) :=
      (isCanonicalHamiltonianOn_iff_trace.mp hH).2.2.1.mono_set (Icc_subset_Icc_right hx₂.2)
    let C := max |A₁| |A₂|
    let vn := ‖WithLp.toLp 2 vC‖
    have hsq_int : IntegrableOn (fun t ↦ ‖graw t‖ ^ 2) (Icc a x₂) := by
      refine (htr_int.const_mul (2 * C ^ 2 * vn ^ 2)).mono' ?_ ?_
      · rw [volume_restrict_Icc_eq_smul_cm]
        exact (hgraw_meas.smul_measure _).norm.pow 2
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have htm : t ∈ Icc a b := ⟨ht.1, ht.2.trans hx₂.2⟩
        have hpsd := hH.posSemidef htm
        have htr_nn : 0 ≤ (H t).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
          linarith [hpsd.diag_nonneg (i := 0), hpsd.diag_nonneg (i := 1)]
        have hnorm_le := norm_liftRealMatrix_cfc_sqrt_apply_le hpsd (WithLp.toLp 2 vC)
        have hc_le : ‖cfun t‖ ≤ C := by
          dsimp only [cfun, C]
          split_ifs
          · simp
          · simp
          · simp
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hgw2 : ‖graw t‖ ^ 2 =
            ‖cfun t * (liftRealMatrix (CFC.sqrt (H t)) *ᵥ vC) 0‖ ^ 2 +
              ‖cfun t * (liftRealMatrix (CFC.sqrt (H t)) *ᵥ vC) 1‖ ^ 2 := by
          simpa [graw, Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq (graw t)
        have hcomp_le : ∀ i : Fin 2,
            ‖cfun t * (liftRealMatrix (CFC.sqrt (H t)) *ᵥ vC) i‖ ≤ C * (√(H t).trace * vn) :=
          fun i ↦ by
            rw [norm_mul]
            exact mul_le_mul hc_le ((norm_le_pi_norm _ i).trans hnorm_le) (norm_nonneg _)
              (by positivity)
        calc ‖graw t‖ ^ 2 ≤ (C * (√(H t).trace * vn)) ^ 2 + (C * (√(H t).trace * vn)) ^ 2 := by
              rw [hgw2]
              exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hcomp_le 0) 2)
                (pow_le_pow_left₀ (norm_nonneg _) (hcomp_le 1) 2)
          _ = 2 * C ^ 2 * vn ^ 2 * (√(H t).trace) ^ 2 := by ring
          _ = 2 * C ^ 2 * vn ^ 2 * (H t).trace := by rw [Real.sq_sqrt htr_nn]
    have heq : Integrable (fun t ↦ ‖graw t‖ ^ 2) (canonicalMeasure a x₂) := by
      rw [canonicalMeasure_def]; exact hsq_int.smul_measure ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs] using heq
  let gL : L2C a x₂ := hgraw_memLp.toLp graw
  have hgL_mem : gL ∈ WeightedL2H H a x₂ := by
    rw [mem_weightedL2H_iff hH hx₂]
    filter_upwards [hgraw_memLp.coeFn_toLp,
      (ae_volume_Icc_iff_ae_canonicalMeasure _).mp (ae_restrict_mem measurableSet_Icc)]
      with t h1 h2
    have htm : t ∈ Icc a b := ⟨h2.1, h2.2.trans hx₂.2⟩
    have hpsd := hH.posSemidef htm
    have hS_h : (CFC.sqrt (H t)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    rw [h1]; ext i
    simp only [graw, Pi.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [← liftRealMatrix_mul, ← Matrix.hermitianRangeProj_cfc_sqrt hpsd,
      Matrix.hermitianRangeProj_mul_eq hS_h]
  let g : WeightedL2H H a x₂ := ⟨gL, hgL_mem⟩
  have hg_ae : ∀ᵐ t ∂volume.restrict (Icc a x₂), (g : L2C a x₂) t = graw t :=
    (ae_volume_Icc_iff_ae_canonicalMeasure _).mpr hgraw_memLp.coeFn_toLp
  have hv_fix : liftRealMatrix (orthProjVec v) *ᵥ vC = vC := by
    have hv_real := orthProjVec_mulVec_self v
    ext i; have hri := congrFun hv_real i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftRealMatrix_apply, vC] at hri ⊢
    exact_mod_cast hri
  have hg_core : ∀ᵐ t ∂volume.restrict (Icc c d),
      liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp =
        (cfun t * ((H t).trace : ℂ)) • vC := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hac hdx₂) hg_ae,
      hI, ae_restrict_mem measurableSet_Icc] with t hgt hHt htm
    have htm_ab : t ∈ Icc a b := ⟨hac.trans htm.1, htm.2.trans (hdx₂.trans hx₂.2)⟩
    rw [hgt]
    simp only [graw, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← liftRealMatrix_mul,
      CFC.sqrt_mul_sqrt_self _ (hH.posSemidef htm_ab).nonneg]
    conv_lhs =>
      rw [hHt, liftRealMatrix_smul, Matrix.smul_mulVec, hv_fix, smul_smul]
  have hrow_const : ∀ (z : ℂ) {t : ℝ}, t ∈ Icc c d →
      ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1 =
        ((transferMatrix H a c z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1 := fun z {t} ht ↦ by
    have htm := transferMatrix_on_indivisible hH hac hcd.le (hdx₂.trans hx₂.2) hP hI ht z
    have hinv_M : (transferMatrix H a t z)⁻¹ =
        (transferMatrix H a c z)⁻¹ *
          (1 - (z * ((∫ s in c..t, (H s).trace) : ℂ)) •
            (symplecticJ * liftRealMatrix (orthProjVec v))) := by
      rw [htm, Matrix.mul_inv_rev, one_add_smul_symplecticJ_mul_liftRealMatrix_inv hP _]
    have hnil : (symplecticJ * liftRealMatrix (orthProjVec v)) *ᵥ (symplecticJ *ᵥ vC) = 0 := by
      calc (symplecticJ * liftRealMatrix (orthProjVec v)) *ᵥ (symplecticJ *ᵥ vC)
          = (symplecticJ * liftRealMatrix (orthProjVec v)) *ᵥ
              (symplecticJ *ᵥ (liftRealMatrix (orthProjVec v) *ᵥ vC)) := by rw [hv_fix]
        _ = ((symplecticJ * liftRealMatrix (orthProjVec v)) *
              (symplecticJ * liftRealMatrix (orthProjVec v))) *ᵥ vC := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [symplecticJ_mul_liftRealMatrix_sq_of_isRankOneProj hP, Matrix.zero_mulVec]
    rw [hinv_M, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      hnil, smul_zero, sub_zero]
  have hint_sub : ∀ (z : ℂ) {p q : ℝ}, p ∈ Icc a x₂ → q ∈ Icc a x₂ → p ≤ q →
      IntervalIntegrable (fun t ↦ ((transferMatrix H a t z)⁻¹ *ᵥ
        (symplecticJ *ᵥ (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp))) 1)
        volume p q := fun z {p q} hp hq hpq ↦ by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr ?_
    have hii := (intervalIntegrable_iff_integrableOn_Icc_of_le hx₂.1).mp
      (intervalIntegrable_weylIntegrand hH hx₂ g z)
    exact (projC 1).integrable_comp (hii.mono_set (Icc_subset_Icc hp.1 hq.2))
  have ha_c : ∀ z : ℂ, ∫ t in a..c, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
      (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp))) 1 = 0 := fun z ↦ by
    rw [intervalIntegral.integral_of_le hac, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_ae] with t hgt ht
    rw [hgt ⟨ht.1.le, ht.2.le.trans (hcd.le.trans hdx₂)⟩]
    have hcf : cfun t = 0 := by simp [cfun, not_le.mpr ht.2]
    simp [graw, hcf]
  have hc_x1 : ∀ z : ℂ, ∫ t in c..x₁, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
      (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp))) 1 =
      (A₂ : ℂ) * (A₁ : ℂ) * ((transferMatrix H a c z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1 := fun z ↦ by
    rw [intervalIntegral.integral_of_le hcx₁.le]
    have hcg : ∫ t in Ioc c x₁, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
        (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp))) 1 =
        ∫ t in Ioc c x₁, (A₂ : ℂ) * ((H t).trace : ℂ) *
          ((transferMatrix H a c z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1 := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx₁d.le)) hg_core)] with t hgt ht
      have htm : t ∈ Icc c d := ⟨ht.1.le, ht.2.trans hx₁d.le⟩
      have hcf : cfun t = (A₂ : ℂ) := by simp only [cfun, htm, ht.2, ↓reduceIte]
      rw [hgt ht, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        hrow_const z htm, hcf]
    rw [hcg, ← intervalIntegral.integral_of_le hcx₁.le, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hpos₂ := integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁
  refine ⟨g, ?_, ?_⟩
  · rw [LinearMap.mem_ker]; change weylTransform hH hx₂ hpos₂ g = 0
    apply DeBranges.deBrangesSpace_ext_apply; intro z
    rw [DeBranges.deBrangesSpace_zero_apply, weylTransform_eq_integral_sqrt hH hx₂ hpos₂ g z]
    have hd_x2 : ∫ t in d..x₂, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
        (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp))) 1 = 0 := by
      rw [intervalIntegral.integral_of_le hdx₂]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_ae] with t hgt ht
      rw [hgt ⟨(hac.trans hcd.le).trans ht.1.le, ht.2⟩]
      have hcf : cfun t = 0 := by simp [cfun, not_le.mpr ht.1]
      simp [graw, hcf]
    have hx1_d : ∫ t in x₁..d, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
        (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp))) 1 =
        -(A₁ : ℂ) * (A₂ : ℂ) * ((transferMatrix H a c z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1 := by
      rw [intervalIntegral.integral_of_le hx₁d.le]
      have hcg : ∫ t in Ioc x₁ d, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
          (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp))) 1 =
          ∫ t in Ioc x₁ d, (-(A₁ : ℂ)) * ((H t).trace : ℂ) *
            ((transferMatrix H a c z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1 := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hcx₁.le)) hg_core)] with t hgt ht
        have htm : t ∈ Icc c d := ⟨hcx₁.le.trans ht.1.le, ht.2⟩
        have hcf : cfun t = -(A₁ : ℂ) := by simp only [cfun, htm, not_le.mpr ht.1, ↓reduceIte]
        rw [hgt ht, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          hrow_const z htm, hcf]
      rw [hcg, ← intervalIntegral.integral_of_le hx₁d.le, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hac_m : a ∈ Icc a x₂ := left_mem_Icc.mpr hx₂.1
    have hcc_m : c ∈ Icc a x₂ := ⟨hac, hcd.le.trans hdx₂⟩
    have hx1_m : x₁ ∈ Icc a x₂ := ⟨hx₁.1, hx₁₂⟩
    have hdd_m : d ∈ Icc a x₂ := ⟨hac.trans hcd.le, hdx₂⟩
    have hx2_m : x₂ ∈ Icc a x₂ := right_mem_Icc.mpr hx₂.1
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub z hac_m hcc_m hac) (hint_sub z hcc_m hx2_m (hcd.le.trans hdx₂))
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub z hcc_m hx1_m hcx₁.le) (hint_sub z hx1_m hx2_m hx₁₂)
    have hs3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub z hx1_m hdd_m hx₁d.le) (hint_sub z hdd_m hx2_m hdx₂)
    rw [← hs1, ha_c z, zero_add, ← hs2, ← hs3, hd_x2, add_zero, hc_x1 z, hx1_d]
    ring
  · intro hker1
    rw [LinearMap.mem_ker] at hker1
    change weylTransform hH hx₁ hpos₁ (restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g) = 0 at hker1
    have hzero : ∀ z : ℂ,
        weylTransform hH hx₁ hpos₁ (restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g) z = 0 :=
      fun z ↦ by rw [hker1, DeBranges.deBrangesSpace_zero_apply]
    have hres_ae : ∀ᵐ t ∂volume.restrict (Ioc a x₁),
        ((restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g : L2C a x₁) t) = (g : L2C a x₂) t :=
      ae_Ioc_of_ae_cm (coeFn_restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g)
    have hW₁_eq : ∀ z : ℂ, weylTransform hH hx₁ hpos₁ (restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g) z =
        (Real.pi : ℂ)⁻¹ * ((A₂ : ℂ) * (A₁ : ℂ) *
          ((transferMatrix H a c z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1) := fun z ↦ by
      rw [weylTransform_eq_integral_sqrt hH hx₁ hpos₁ _ z]; congr 1
      have hcongr_res : ∫ t in a..x₁, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
          (liftRealMatrix (CFC.sqrt (H t)) *ᵥ
            ((restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g : L2C a x₁) t).ofLp))) 1 =
          ∫ t in a..x₁, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
            (liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp))) 1 := by
        rw [intervalIntegral.integral_of_le hx₁.1, intervalIntegral.integral_of_le hx₁.1]
        exact setIntegral_congr_ae measurableSet_Ioc
          ((ae_restrict_iff' measurableSet_Ioc).mp hres_ae |>.mono fun t ht htm ↦ by rw [ht htm])
      rw [hcongr_res, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub z (left_mem_Icc.mpr hx₂.1) ⟨hac, hcd.le.trans hdx₂⟩ hac)
        (hint_sub z ⟨hac, hcd.le.trans hdx₂⟩ ⟨hx₁.1, hx₁₂⟩ hcx₁.le), ha_c z, zero_add, hc_x1 z]
    have hcoeff_ne : (Real.pi : ℂ)⁻¹ * ((A₂ : ℂ) * (A₁ : ℂ)) ≠ 0 := by
      refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hA₂_pos.ne')
          (Complex.ofReal_ne_zero.mpr hA₁_pos.ne'))
    have hvan : ∀ z : ℂ, ((transferMatrix H a c z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1 = 0 := fun z ↦ by
      have hz := hzero z
      rw [hW₁_eq z, show (Real.pi : ℂ)⁻¹ * ((A₂ : ℂ) * (A₁ : ℂ) *
          ((transferMatrix H a c z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1) =
          ((Real.pi : ℂ)⁻¹ * ((A₂ : ℂ) * (A₁ : ℂ))) *
            ((transferMatrix H a c z)⁻¹ *ᵥ (symplecticJ *ᵥ vC)) 1 by ring,
        mul_eq_zero] at hz
      exact hz.resolve_left hcoeff_ne
    have hcm : c ∈ Icc a b := ⟨hac, (hcd.le.trans hdx₂).trans hx₂.2⟩
    have hcomb : ∀ z : ℂ,
        transferMatrix H a c z 0 0 * (v 0 : ℂ) + transferMatrix H a c z 1 0 * (v 1 : ℂ) = 0 := by
      intro z; have hz := hvan z
      have hinv := inv_mul_symplecticJ_of_det_eq_one (det_transferMatrix hH hcm z)
      rw [Matrix.mulVec_mulVec, hinv] at hz
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
        symplecticJ_one_zero, symplecticJ_one_one, vC] using hz
    have hv0_0 : v 0 = 0 := by
      have h0 := hcomb 0; rw [transferMatrix_zero] at h0; simpa using h0
    have hv1_ne : v 1 ≠ 0 := fun h1 ↦
      hv0 (funext fun i ↦ by fin_cases i <;> [exact hv0_0; exact h1])
    have hB0 : ∀ z : ℂ, transferMatrix H a c z 1 0 = 0 := fun z ↦ by
      have hz := hcomb z
      rw [hv0_0, Complex.ofReal_zero, mul_zero, zero_add, mul_eq_zero] at hz
      exact hz.resolve_right (Complex.ofReal_ne_zero.mpr hv1_ne)
    have hH00 : ∫ t in a..x₁, H t 0 0 = ∫ t in a..c, H t 0 0 := by
      have hint00 : ∀ p q, a ≤ p → p ≤ q → q ≤ x₁ →
          IntervalIntegrable (fun t ↦ H t 0 0) volume p q := fun p q hap hpq hqx ↦ by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr ?_
        refine IntegrableOn.mono_set ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.2.1.mono'
          ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.1 0 0) ?_)
          (Icc_subset_Icc hap (hqx.trans hx₁.2))
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hpsd := hH.posSemidef ht
        rw [Real.norm_of_nonneg hpsd.diag_nonneg]
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
        linarith [hpsd.diag_nonneg (i := 1)]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint00 a c le_rfl hac hcx₁.le) (hint00 c x₁ hac hcx₁.le le_rfl)]
      have hcx0 : ∫ t in c..x₁, H t 0 0 = 0 := by
        rw [intervalIntegral.integral_of_le hcx₁.le]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hI] with t hHt ht
        rw [hHt ⟨ht.1.le, ht.2.trans hx₁d.le⟩, Matrix.smul_apply, smul_eq_mul,
          orthProjVec_apply, hv0_0, mul_zero, mul_zero, mul_zero]
      rw [hcx0, add_zero]
    have hpos_c : 0 < ∫ t in a..c, H t 0 0 := hH00 ▸ hpos₁
    have hE_hb := (isHermiteBiehler_deBrangesE_iff hH hcm).mpr hpos_c
    have him := ((DeBranges.isHermiteBiehler_iff_im_star_deBrangesA_mul_deBrangesB_pos
      (deBrangesE H a c)).mp hE_hb).2 Complex.I zero_lt_one
    rw [deBrangesB_deBrangesE, hB0 Complex.I, mul_zero, Complex.zero_im] at him
    exact lt_irrefl 0 him

private theorem ac_projC {y : ℝ → Fin 2 → ℂ} {a b : ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t ↦ y t i) a b :=
  hy.comp_of_contDiffAt (fun _ _ ↦ (projC i).contDiff.contDiffAt)

private theorem ratio_const_of_wronskian_zero_0 {a x₂ p q : ℝ} (hax : a ≤ x₂) (hpq : p ≤ q)
    (hp : p ∈ Icc a x₂) (hq : q ∈ Icc a x₂) {y v' : ℝ → Fin 2 → ℂ}
    (hy_ac : AbsolutelyContinuousOnInterval y a x₂)
    (hy_drv : ∀ᵐ t ∂volume.restrict (Icc a x₂), HasDerivAt y (v' t) t)
    (hy_wr : ∀ᵐ t ∂volume.restrict (Icc a x₂), y t 0 * v' t 1 - y t 1 * v' t 0 = 0)
    (hnz : ∀ t ∈ Icc p q, y t 0 ≠ 0) :
    ∀ t ∈ Icc p q, y t 1 / y t 0 = y p 1 / y p 0 := by
  have hy0 : AbsolutelyContinuousOnInterval (fun t ↦ y t 0) p q :=
    (ac_projC hy_ac 0).mono (by rw [uIcc_of_le hpq, uIcc_of_le hax]; exact Icc_subset_Icc hp.1 hq.2)
  have hy1 : AbsolutelyContinuousOnInterval (fun t ↦ y t 1) p q :=
    (ac_projC hy_ac 1).mono (by rw [uIcc_of_le hpq, uIcc_of_le hax]; exact Icc_subset_Icc hp.1 hq.2)
  have hdiv : AbsolutelyContinuousOnInterval (fun t ↦ y t 1 / y t 0) p q :=
    hy1.div hy0 (by rw [uIcc_of_le hpq]; exact hnz)
  have hae : ∀ᵐ t, t ∈ Icc a x₂ → HasDerivAt y (v' t) t ∧ y t 0 * v' t 1 - y t 1 * v' t 0 = 0 :=
    (ae_restrict_iff' measurableSet_Icc).mp (hy_drv.and hy_wr)
  intro t ht
  have hdiv_t : AbsolutelyContinuousOnInterval (fun s ↦ y s 1 / y s 0) p t :=
    hdiv.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hpq]; exact Icc_subset_Icc_right ht.2)
  have hdrv_zero : ∀ᵐ s, s ∈ uIoc p t → HasDerivAt (fun u ↦ y u 1 / y u 0) (0 : ℂ) s := by
    filter_upwards [hae] with s hs hsm
    rw [uIoc_of_le ht.1] at hsm
    have hs_pq : s ∈ Icc p q := ⟨hsm.1.le, hsm.2.trans ht.2⟩
    obtain ⟨hds, hws⟩ := hs ⟨hp.1.trans hs_pq.1, hs_pq.2.trans hq.2⟩
    have hd0 : HasDerivAt (fun u ↦ y u 0) (v' s 0) s :=
      (projC 0).hasFDerivAt.comp_hasDerivAt s hds
    have hd1 : HasDerivAt (fun u ↦ y u 1) (v' s 1) s :=
      (projC 1).hasFDerivAt.comp_hasDerivAt s hds
    have hdiv_s := hd1.div hd0 (hnz s hs_pq)
    have hnum : v' s 1 * y s 0 - y s 1 * v' s 0 = 0 := by linear_combination hws
    rwa [hnum, zero_div] at hdiv_s
  have hint := hdiv_t.integral_eq_sub_of_ae_hasDerivAt hdrv_zero
  rw [intervalIntegral.integral_zero] at hint
  exact eq_of_sub_eq_zero hint.symm

private theorem ratio_const_of_wronskian_zero_1 {a x₂ p q : ℝ} (hax : a ≤ x₂) (hpq : p ≤ q)
    (hp : p ∈ Icc a x₂) (hq : q ∈ Icc a x₂) {y v' : ℝ → Fin 2 → ℂ}
    (hy_ac : AbsolutelyContinuousOnInterval y a x₂)
    (hy_drv : ∀ᵐ t ∂volume.restrict (Icc a x₂), HasDerivAt y (v' t) t)
    (hy_wr : ∀ᵐ t ∂volume.restrict (Icc a x₂), y t 0 * v' t 1 - y t 1 * v' t 0 = 0)
    (hnz : ∀ t ∈ Icc p q, y t 1 ≠ 0) :
    ∀ t ∈ Icc p q, y t 0 / y t 1 = y p 0 / y p 1 := by
  have hy0 : AbsolutelyContinuousOnInterval (fun t ↦ y t 0) p q :=
    (ac_projC hy_ac 0).mono (by rw [uIcc_of_le hpq, uIcc_of_le hax]; exact Icc_subset_Icc hp.1 hq.2)
  have hy1 : AbsolutelyContinuousOnInterval (fun t ↦ y t 1) p q :=
    (ac_projC hy_ac 1).mono (by rw [uIcc_of_le hpq, uIcc_of_le hax]; exact Icc_subset_Icc hp.1 hq.2)
  have hdiv : AbsolutelyContinuousOnInterval (fun t ↦ y t 0 / y t 1) p q :=
    hy0.div hy1 (by rw [uIcc_of_le hpq]; exact hnz)
  have hae : ∀ᵐ t, t ∈ Icc a x₂ → HasDerivAt y (v' t) t ∧ y t 0 * v' t 1 - y t 1 * v' t 0 = 0 :=
    (ae_restrict_iff' measurableSet_Icc).mp (hy_drv.and hy_wr)
  intro t ht
  have hdiv_t : AbsolutelyContinuousOnInterval (fun s ↦ y s 0 / y s 1) p t :=
    hdiv.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hpq]; exact Icc_subset_Icc_right ht.2)
  have hdrv_zero : ∀ᵐ s, s ∈ uIoc p t → HasDerivAt (fun u ↦ y u 0 / y u 1) (0 : ℂ) s := by
    filter_upwards [hae] with s hs hsm
    rw [uIoc_of_le ht.1] at hsm
    have hs_pq : s ∈ Icc p q := ⟨hsm.1.le, hsm.2.trans ht.2⟩
    obtain ⟨hds, hws⟩ := hs ⟨hp.1.trans hs_pq.1, hs_pq.2.trans hq.2⟩
    have hd0 : HasDerivAt (fun u ↦ y u 0) (v' s 0) s :=
      (projC 0).hasFDerivAt.comp_hasDerivAt s hds
    have hd1 : HasDerivAt (fun u ↦ y u 1) (v' s 1) s :=
      (projC 1).hasFDerivAt.comp_hasDerivAt s hds
    have hdiv_s := hd0.div hd1 (hnz s hs_pq)
    have hnum : v' s 0 * y s 1 - y s 0 * v' s 1 = 0 := by linear_combination -hws
    rwa [hnum, zero_div] at hdiv_s
  have hint := hdiv_t.integral_eq_sub_of_ae_hasDerivAt hdrv_zero
  rw [intervalIntegral.integral_zero] at hint
  exact eq_of_sub_eq_zero hint.symm

private theorem wronskian_zero_collinear_on_Ioo {a x₂ c d x₁ : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdx₂ : d ≤ x₂) (hx₁ : x₁ ∈ Ioo c d) {y v' : ℝ → Fin 2 → ℂ}
    (hy_ac : AbsolutelyContinuousOnInterval y a x₂) (hy_cont : ContinuousOn y (Icc a x₂))
    (hy_drv : ∀ᵐ t ∂volume.restrict (Icc a x₂), HasDerivAt y (v' t) t)
    (hy_wr : ∀ᵐ t ∂volume.restrict (Icc a x₂), y t 0 * v' t 1 - y t 1 * v' t 0 = 0)
    (hne : ∀ t ∈ Ioo c d, y t ≠ 0) :
    ∀ t ∈ Ioo c d, y t 0 * y x₁ 1 - y t 1 * y x₁ 0 = 0 := by
  let w₀ := y x₁
  let D : ℝ → ℂ := fun t ↦ y t 0 * w₀ 1 - y t 1 * w₀ 0
  let U : Set ℝ := {t ∈ Ioo c d | D t = 0}
  let V : Set ℝ := {t ∈ Ioo c d | D t ≠ 0}
  have hax₂ : a ≤ x₂ := hac.trans (hcd.le.trans hdx₂)
  have hcont_Ioo : ContinuousOn y (Ioo c d) :=
    hy_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hac hdx₂))
  have hD_cont : ContinuousOn D (Ioo c d) :=
    (((continuous_apply 0).comp_continuousOn hcont_Ioo).mul continuousOn_const).sub
      (((continuous_apply 1).comp_continuousOn hcont_Ioo).mul continuousOn_const)
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ⟨ht₀, hDt₀⟩
    have ht₀_ne : y t₀ 0 ≠ 0 ∨ y t₀ 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne t₀ ht₀ (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases ht₀_ne with h0 | h1
    · have hc0 : ContinuousAt (fun t ↦ y t 0) t₀ :=
        ((continuous_apply 0).comp_continuousOn hcont_Ioo).continuousAt (isOpen_Ioo.mem_nhds ht₀)
      have hev : {s | s ∈ Ioo c d ∧ y s 0 ≠ 0} ∈ 𝓝 t₀ :=
        Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀) (hc0.eventually_ne h0)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
      refine Filter.mem_of_superset (Ioo_mem_nhds (sub_lt_self t₀ hε) (lt_add_of_pos_right t₀ hε))
        fun s hs ↦ ⟨(hball (by simpa [Real.ball_eq_Ioo] using hs)).1, ?_⟩
      let p := min t₀ s
      let q := max t₀ s
      have hpq : p ≤ q := min_le_max
      have hsub_ball : Icc p q ⊆ Ioo (t₀ - ε) (t₀ + ε) := fun u hu ↦ by
        have hlt_a : t₀ - ε < p := lt_min (sub_lt_self t₀ hε) hs.1
        have hlt_b : q < t₀ + ε := max_lt (lt_add_of_pos_right t₀ hε) hs.2
        exact ⟨hlt_a.trans_le hu.1, hu.2.trans_lt hlt_b⟩
      have hsub_ax₂ : ∀ u ∈ Icc p q, u ∈ Icc a x₂ := fun u hu ↦
        Ioo_subset_Icc_self.trans (Icc_subset_Icc hac hdx₂)
          (hball (by simpa [Real.ball_eq_Ioo] using hsub_ball hu)).1
      have hp_ax₂ : p ∈ Icc a x₂ := hsub_ax₂ p (left_mem_Icc.mpr hpq)
      have hq_ax₂ : q ∈ Icc a x₂ := hsub_ax₂ q (right_mem_Icc.mpr hpq)
      have hnz_pq : ∀ u ∈ Icc p q, y u 0 ≠ 0 := fun u hu ↦
        (hball (by simpa [Real.ball_eq_Ioo] using hsub_ball hu)).2
      have hrat := ratio_const_of_wronskian_zero_0 hax₂ hpq hp_ax₂ hq_ax₂ hy_ac hy_drv hy_wr hnz_pq
      have hrs : y s 1 / y s 0 = y t₀ 1 / y t₀ 0 :=
        (hrat s ⟨min_le_right _ _, le_max_right _ _⟩).trans
          (hrat t₀ ⟨min_le_left _ _, le_max_left _ _⟩).symm
      have hs0 : y s 0 ≠ 0 := (hball (by simpa [Real.ball_eq_Ioo] using hs)).2
      have hcross : y s 1 * y t₀ 0 = y t₀ 1 * y s 0 := by
        calc y s 1 * y t₀ 0 = (y s 1 / y s 0) * y s 0 * y t₀ 0 := by rw [div_mul_cancel₀ _ hs0]
          _ = (y t₀ 1 / y t₀ 0) * y s 0 * y t₀ 0 := by rw [hrs]
          _ = y t₀ 1 * y s 0 := by rw [mul_right_comm, div_mul_cancel₀ _ h0]
      have hDmul : D s * y t₀ 0 = 0 := by
        have hD0 : y t₀ 0 * w₀ 1 = y t₀ 1 * w₀ 0 := sub_eq_zero.mp hDt₀
        dsimp only [D]
        calc (y s 0 * w₀ 1 - y s 1 * w₀ 0) * y t₀ 0
            = y s 0 * (y t₀ 0 * w₀ 1) - (y s 1 * y t₀ 0) * w₀ 0 := by ring
          _ = y s 0 * (y t₀ 1 * w₀ 0) - (y t₀ 1 * y s 0) * w₀ 0 := by rw [hD0, hcross]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hDmul).resolve_right h0
    · have hc1 : ContinuousAt (fun t ↦ y t 1) t₀ :=
        ((continuous_apply 1).comp_continuousOn hcont_Ioo).continuousAt (isOpen_Ioo.mem_nhds ht₀)
      have hev : {s | s ∈ Ioo c d ∧ y s 1 ≠ 0} ∈ 𝓝 t₀ :=
        Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀) (hc1.eventually_ne h1)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
      refine Filter.mem_of_superset (Ioo_mem_nhds (sub_lt_self t₀ hε) (lt_add_of_pos_right t₀ hε))
        fun s hs ↦ ⟨(hball (by simpa [Real.ball_eq_Ioo] using hs)).1, ?_⟩
      let p := min t₀ s
      let q := max t₀ s
      have hpq : p ≤ q := min_le_max
      have hsub_ball : Icc p q ⊆ Ioo (t₀ - ε) (t₀ + ε) := fun u hu ↦
        ⟨(lt_min (sub_lt_self t₀ hε) hs.1).trans_le hu.1,
          hu.2.trans_lt (max_lt (lt_add_of_pos_right t₀ hε) hs.2)⟩
      have hsub_ax₂ : ∀ u ∈ Icc p q, u ∈ Icc a x₂ := fun u hu ↦
        Ioo_subset_Icc_self.trans (Icc_subset_Icc hac hdx₂)
          (hball (by simpa [Real.ball_eq_Ioo] using hsub_ball hu)).1
      have hp_ax₂ : p ∈ Icc a x₂ := hsub_ax₂ p (left_mem_Icc.mpr hpq)
      have hq_ax₂ : q ∈ Icc a x₂ := hsub_ax₂ q (right_mem_Icc.mpr hpq)
      have hnz_pq : ∀ u ∈ Icc p q, y u 1 ≠ 0 := fun u hu ↦
        (hball (by simpa [Real.ball_eq_Ioo] using hsub_ball hu)).2
      have hrat := ratio_const_of_wronskian_zero_1 hax₂ hpq hp_ax₂ hq_ax₂ hy_ac hy_drv hy_wr hnz_pq
      have hrs : y s 0 / y s 1 = y t₀ 0 / y t₀ 1 :=
        (hrat s ⟨min_le_right _ _, le_max_right _ _⟩).trans
          (hrat t₀ ⟨min_le_left _ _, le_max_left _ _⟩).symm
      have hs1 : y s 1 ≠ 0 := (hball (by simpa [Real.ball_eq_Ioo] using hs)).2
      have hcross : y s 0 * y t₀ 1 = y t₀ 0 * y s 1 := by
        calc y s 0 * y t₀ 1 = (y s 0 / y s 1) * y s 1 * y t₀ 1 := by rw [div_mul_cancel₀ _ hs1]
          _ = (y t₀ 0 / y t₀ 1) * y s 1 * y t₀ 1 := by rw [hrs]
          _ = y t₀ 0 * y s 1 := by rw [mul_right_comm, div_mul_cancel₀ _ h1]
      have hDmul : D s * y t₀ 1 = 0 := by
        have hD0 : y t₀ 0 * w₀ 1 = y t₀ 1 * w₀ 0 := sub_eq_zero.mp hDt₀
        dsimp only [D]
        calc (y s 0 * w₀ 1 - y s 1 * w₀ 0) * y t₀ 1
            = (y s 0 * y t₀ 1) * w₀ 1 - y s 1 * (y t₀ 1 * w₀ 0) := by ring
          _ = (y t₀ 0 * y s 1) * w₀ 1 - y s 1 * (y t₀ 0 * w₀ 1) := by rw [hcross, hD0]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hDmul).resolve_right h1
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ⟨ht₀, hDt₀⟩
    have hcD : ContinuousAt D t₀ := hD_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀)
    exact Filter.mem_of_superset
      (Filter.inter_mem (isOpen_Ioo.mem_nhds ht₀) (hcD.eventually_ne hDt₀))
      fun _ h ↦ h
  have hdisj : Disjoint U V := Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ h2.2 h1.2
  have hsub : Ioo c d ⊆ U ∪ V := fun t ht ↦ by
    by_cases h : D t = 0 <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩]
  have hne_U : (Ioo c d ∩ U).Nonempty := ⟨x₁, hx₁, hx₁, by dsimp only [D, w₀]; ring⟩
  exact fun t ht ↦ (isPreconnected_Ioo.subset_left_of_subset_union hU_open hV_open hdisj hsub hne_U
    ht).2

private theorem real_symm_eq_trace_smul_orthProjVec_of_mulVec_eq_zero
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : Aᵀ = A) {v₀ : Fin 2 → ℝ} (hv₀ : v₀ ≠ 0)
    (hAv : A *ᵥ v₀ = 0) :
    A = A.trace • orthProjVec (symplecticJReal *ᵥ v₀) := by
  have h10 : A 1 0 = A 0 1 := by simpa using congrArg (fun M ↦ M 1 0) hA.symm
  have hr0 : A 0 0 * v₀ 0 + A 0 1 * v₀ 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAv 0
  have hr1 : A 0 1 * v₀ 0 + A 1 1 * v₀ 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10] using congrFun hAv 1
  have hn2 : v₀ 0 ^ 2 + v₀ 1 ^ 2 ≠ 0 := fun h ↦ by
    have hv00 : v₀ 0 = 0 := by nlinarith [sq_nonneg (v₀ 1)]
    have hv01 : v₀ 1 = 0 := by nlinarith [sq_nonneg (v₀ 0)]
    exact hv₀ (funext fun i ↦ by fin_cases i <;> [exact hv00; exact hv01])
  have hj0 : (symplecticJReal *ᵥ v₀) 0 = -v₀ 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symplecticJReal_def]
  have hj1 : (symplecticJReal *ᵥ v₀) 1 = v₀ 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symplecticJReal_def]
  have hsq1 : v₀ 1 ^ 2 + v₀ 0 ^ 2 ≠ 0 := fun h ↦ hn2 (by linear_combination h)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, orthProjVec_apply,
      hj0, hj1, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  · field_simp [hn2, hsq1]
    linear_combination v₀ 0 * hr0 - v₀ 1 * hr1
  · field_simp [hn2, hsq1]
    linear_combination v₀ 1 * hr0 + v₀ 0 * hr1
  · rw [h10]; field_simp [hn2, hsq1]
    linear_combination v₀ 1 * hr0 + v₀ 0 * hr1
  · field_simp [hn2, hsq1]
    linear_combination v₀ 1 * hr1 - v₀ 0 * hr0

private theorem isIndivisibleAround_of_not_isIsometricSubspace
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0)
    (hnot : ¬ DeBranges.IsIsometricSubspace
        ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁) (deBrangesE_ne_zero_ofReal hH hx₁)
        ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
          (integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁))
        (deBrangesE_ne_zero_ofReal hH hx₂)) :
    IsIndivisibleAround H a x₂ x₁ := by
  have hpos₂ := integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁
  rw [isIsometricSubspace_iff_restrict_mem_ker hH hx₁ hx₂ hx₁₂ hpos₁] at hnot
  push Not at hnot
  obtain ⟨g, hg, hnot_ker⟩ := hnot
  obtain ⟨y₀, hy₀_ac, hy₀_cont, hy₀_x2, _, hy₀_Z, hy₀_drv, hy₀_H, hy₀_wr⟩ :=
    exists_y0_of_mem_ker_weylTransform hH hx₂ hpos₂ g hg
  let gtilde : ℝ → Fin 2 → ℂ := fun t ↦
    liftRealMatrix (CFC.sqrt (H t)) *ᵥ ((g : L2C a x₂) t).ofLp
  let Z : ℝ → ℂ → Fin 2 → ℂ := fun t z ↦
    ∫ s in a..t, (transferMatrix H a s z)⁻¹ *ᵥ (symplecticJ *ᵥ gtilde s)
  have hZx2_1 : ∀ z : ℂ, Z x₂ z 1 = 0 := fun z ↦ by
    have hker0 : weylTransform hH hx₂ hpos₂ g = 0 := LinearMap.mem_ker.mp hg
    have hker := congrArg
      (fun F : DeBranges.DeBrangesSpace ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr hpos₂)
          (deBrangesE_ne_zero_ofReal hH hx₂) ↦ F z) hker0
    rw [DeBranges.deBrangesSpace_zero_apply, weylTransform_eq_integral_sqrt hH hx₂ hpos₂ g z,
      mul_eq_zero] at hker
    have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hcomm := (projC 1).intervalIntegral_comp_comm
      (intervalIntegrable_weylIntegrand hH hx₂ g z)
    exact hcomm.symm.trans (hker.resolve_left hpi)
  have hy₀_x1_ne : y₀ x₁ ≠ 0 := by
    intro hy0
    apply hnot_ker
    rw [LinearMap.mem_ker]; change weylTransform hH hx₁ hpos₁ _ = 0
    apply DeBranges.deBrangesSpace_ext_apply; intro z
    rw [DeBranges.deBrangesSpace_zero_apply, weylTransform_eq_integral_sqrt hH hx₁ hpos₁ _ z]
    have hres_ae : ∀ᵐ t ∂volume.restrict (Ioc a x₁),
        ((restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g : L2C a x₁) t) = (g : L2C a x₂) t :=
      ae_Ioc_of_ae_cm (coeFn_restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g)
    have hcongr_res : ∫ t in a..x₁, ((transferMatrix H a t z)⁻¹ *ᵥ (symplecticJ *ᵥ
        (liftRealMatrix (CFC.sqrt (H t)) *ᵥ
          ((restrictWeightedL2H hH hx₁ hx₂ hx₁₂ g : L2C a x₁) t).ofLp))) 1 = Z x₁ z 1 := by
      have hii1 : IntervalIntegrable (fun t ↦ (transferMatrix H a t z)⁻¹ *ᵥ
          (symplecticJ *ᵥ gtilde t)) volume a x₁ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx₁.1).mpr
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hx₂.1).mp
            (intervalIntegrable_weylIntegrand hH hx₂ g z)).mono_set (Icc_subset_Icc_right hx₁₂))
      have hcomm := (projC 1).intervalIntegral_comp_comm hii1
      rw [show Z x₁ z 1 = (projC 1) (Z x₁ z) from rfl, ← hcomm,
        intervalIntegral.integral_of_le hx₁.1, intervalIntegral.integral_of_le hx₁.1]
      exact setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mp hres_ae |>.mono fun t ht htm ↦ by
          dsimp only [gtilde, projC]; rw [ht htm]; rfl)
    have hZ_sub := hy₀_Z x₁ ⟨hx₁.1, hx₁₂⟩ z
    rw [hy0, Matrix.mulVec_zero] at hZ_sub
    have hZ1 : Z x₁ z 1 = 0 := by
      have h1 := congrFun hZ_sub.symm 1
      change Z x₁ z 1 - Z x₂ z 1 = 0 at h1
      rw [hZx2_1 z, sub_zero] at h1
      exact h1
    rw [hcongr_res, hZ1, mul_zero]
  have hax₁ : a < x₁ := by
    rcases eq_or_lt_of_le hx₁.1 with h_eq | hlt
    · exfalso; rw [← h_eq, intervalIntegral.integral_same] at hpos₁; exact lt_irrefl 0 hpos₁
    · exact hlt
  let c_zero := {t ∈ Icc a x₁ | y₀ t = 0}
  let c_set := insert a c_zero
  have hc_closed : IsClosed c_set :=
    isClosed_singleton.union
      ((hy₀_cont.mono (Icc_subset_Icc_right hx₁₂)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton)
  let c := sSup c_set
  have hc_mem : c ∈ c_set := hc_closed.csSup_mem ⟨a, Or.inl rfl⟩ ⟨x₁, fun t ht ↦ by
    rcases ht with rfl | ht
    · exact hx₁.1
    · exact ht.1.2⟩
  have hc_Icc : c ∈ Icc a x₁ := by
    rcases hc_mem with hca | ht
    · rw [hca]; exact left_mem_Icc.mpr hx₁.1
    · exact ht.1
  have hcx₁ : c < x₁ := lt_of_le_of_ne hc_Icc.2 fun h_eq ↦ by
    rcases hc_mem with hca | ht
    · exact hax₁.ne (hca.symm.trans h_eq)
    · exact hy₀_x1_ne (h_eq ▸ ht.2)
  let d_set := {t ∈ Icc x₁ x₂ | y₀ t = 0}
  have hd_closed : IsClosed d_set :=
    (hy₀_cont.mono (Icc_subset_Icc_left hx₁.1)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  let d := sInf d_set
  have hd_mem : d ∈ d_set := hd_closed.csInf_mem ⟨x₂, ⟨⟨hx₁₂, le_rfl⟩, hy₀_x2⟩⟩
    ⟨x₁, fun t ht ↦ ht.1.1⟩
  have hx₁d : x₁ < d := lt_of_le_of_ne hd_mem.1.1 fun h_eq ↦ hy₀_x1_ne (h_eq ▸ hd_mem.2)
  have hdx₂ : d ≤ x₂ := hd_mem.1.2
  have hcd : c < d := hcx₁.trans hx₁d
  have hne_Ioo : ∀ t ∈ Ioo c d, y₀ t ≠ 0 := fun t ht hy0 ↦ by
    rcases le_total t x₁ with hle | hge
    · have hmem : t ∈ c_set := Or.inr ⟨⟨hc_Icc.1.trans ht.1.le, hle⟩, hy0⟩
      have hle_c : t ≤ c := le_csSup ⟨x₁, fun u hu ↦ by
        rcases hu with rfl | hu
        · exact hx₁.1
        · exact hu.1.2⟩ hmem
      exact not_lt_of_ge hle_c ht.1
    · have hmem : t ∈ d_set := ⟨⟨hge, ht.2.le.trans hdx₂⟩, hy0⟩
      have hd_le : d ≤ t := csInf_le ⟨x₁, fun u hu ↦ hu.1.1⟩ hmem
      exact not_lt_of_ge hd_le ht.2
  have hcol : ∀ t ∈ Ioo c d, y₀ t 0 * y₀ x₁ 1 - y₀ t 1 * y₀ x₁ 0 = 0 :=
    wronskian_zero_collinear_on_Ioo hc_Icc.1 hcd hdx₂ ⟨hcx₁, hx₁d⟩ hy₀_ac hy₀_cont hy₀_drv hy₀_wr
      hne_Ioo
  let v_re : Fin 2 → ℝ := fun i ↦ (y₀ x₁ i).re
  let v_im : Fin 2 → ℝ := fun i ↦ (y₀ x₁ i).im
  have hv_disj : v_re ≠ 0 ∨ v_im ≠ 0 := by
    by_contra h
    push Not at h
    exact hy₀_x1_ne (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  let v₀ : Fin 2 → ℝ := if v_re ≠ 0 then v_re else v_im
  have hv₀ : v₀ ≠ 0 := by
    dsimp only [v₀]; split_ifs with h
    · exact h
    · exact hv_disj.resolve_left h
  let P := orthProjVec (symplecticJReal *ᵥ v₀)
  have hJ_ne : symplecticJReal *ᵥ v₀ ≠ 0 := fun h ↦ hv₀ <| by
    have hjj : (symplecticJReal * symplecticJReal) *ᵥ v₀ = 0 := by
      rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    rwa [symplecticJReal_sq, Matrix.neg_mulVec, Matrix.one_mulVec, neg_eq_zero] at hjj
  have hP : IsRankOneProj P := isRankOneProj_iff_exists_orthProjVec.mpr ⟨_, hJ_ne, rfl⟩
  have hI : ∀ᵐ t ∂volume.restrict (Icc c d), H t = (H t).trace • P := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hy₀_H_Ioo := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc hc_Icc.1 hdx₂)) hy₀_H
    filter_upwards [hy₀_H_Ioo, ae_restrict_mem measurableSet_Ioo] with t hHt ht
    have htm_ab : t ∈ Icc a b := ⟨hc_Icc.1.trans ht.1.le, ht.2.le.trans (hdx₂.trans hx₂.2)⟩
    have hcol_t : y₀ t 0 * y₀ x₁ 1 = y₀ t 1 * y₀ x₁ 0 := sub_eq_zero.mp (hcol t ht)
    have hyt_ne := hne_Ioo t ht
    obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, y₀ x₁ = lam • y₀ t := by
      have hdisj : y₀ t 0 ≠ 0 ∨ y₀ t 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hyt_ne (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      rcases hdisj with h0 | h1
      · refine ⟨y₀ x₁ 0 / y₀ t 0, funext fun i ↦ ?_⟩
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, mul_comm (y₀ x₁ 0), ← hcol_t, mul_div_cancel_left₀ _ h0]
      · refine ⟨y₀ x₁ 1 / y₀ t 1, funext fun i ↦ ?_⟩
        fin_cases i
        · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, mul_comm (y₀ x₁ 1), hcol_t, mul_div_cancel_left₀ _ h1]
        · simp [div_mul_cancel₀ _ h1]
    have hHx1 : liftRealMatrix (H t) *ᵥ y₀ x₁ = 0 := by
      rw [hlam, Matrix.mulVec_smul, hHt, smul_zero]
    have hv₀_mul : H t *ᵥ v₀ = 0 := by
      have hre : H t *ᵥ v_re = 0 := funext fun i ↦ by
        have hi := congrArg Complex.re (congrFun hHx1 i)
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftRealMatrix_apply, v_re] using hi
      have him : H t *ᵥ v_im = 0 := funext fun i ↦ by
        have hi := congrArg Complex.im (congrFun hHx1 i)
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftRealMatrix_apply, v_im] using hi
      dsimp only [v₀]; split_ifs
      · exact hre
      · exact him
    exact real_symm_eq_trace_smul_orthProjVec_of_mulVec_eq_zero (hH.transpose_eq htm_ab) hv₀ hv₀_mul
  have htr_nonneg : ∀ t ∈ Icc a x₂, 0 ≤ (H t).trace := fun t ht ↦ by
    have hpsd := hH.posSemidef ⟨ht.1, ht.2.trans hx₂.2⟩
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    linarith [hpsd.diag_nonneg (i := 0), hpsd.diag_nonneg (i := 1)]
  have htr_int_sub : ∀ {p q : ℝ}, p ∈ Icc a x₂ → q ∈ Icc a x₂ → p ≤ q →
      IntervalIntegrable (fun t ↦ (H t).trace) volume p q := fun {p q} hp hq hpq ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
      ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.2.1.mono_set
        (Icc_subset_Icc hp.1 (hq.2.trans hx₂.2)))
  have hdiff_y0 : ∀ {p q : ℝ}, p ∈ Icc a x₂ → q ∈ Icc a x₂ → p ≤ q →
      (∫ t in p..q, (H t).trace) = 0 → y₀ q = y₀ p := fun {p q} hp hq hpq htr0 ↦ by
    have htr_ae0 : ∀ᵐ t ∂volume.restrict (Ioc p q), (H t).trace = 0 := by
      rw [intervalIntegral.integral_of_le hpq] at htr0
      refine (integral_eq_zero_iff_of_nonneg_ae ?_
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mp (htr_int_sub hp hq hpq))).mp
        htr0
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact htr_nonneg t ⟨hp.1.trans ht.1.le, ht.2.trans hq.2⟩
    have hax₂ : a ≤ x₂ := hx₁.1.trans hx₁₂
    have hy_sub : AbsolutelyContinuousOnInterval y₀ p q :=
      hy₀_ac.mono (by rw [uIcc_of_le hpq, uIcc_of_le hax₂]; exact Icc_subset_Icc hp.1 hq.2)
    have hdrv0 : ∀ᵐ t, t ∈ uIoc p q → HasDerivAt y₀ (0 : Fin 2 → ℂ) t := by
      have hae_d := (ae_restrict_iff' measurableSet_Icc).mp hy₀_drv
      have hae_t := (ae_restrict_iff' measurableSet_Ioc).mp htr_ae0
      filter_upwards [hae_d, hae_t] with t hdt htt htm
      rw [uIoc_of_le hpq] at htm
      have ht_ax2 : t ∈ Icc a x₂ := ⟨hp.1.trans htm.1.le, htm.2.trans hq.2⟩
      have hgt0 : gtilde t = 0 := by
        have hbd := norm_liftRealMatrix_cfc_sqrt_apply_le
          (hH.posSemidef ⟨ht_ax2.1, ht_ax2.2.trans hx₂.2⟩) ((g : L2C a x₂) t)
        rw [htt htm, Real.sqrt_zero, zero_mul, norm_le_zero_iff] at hbd
        exact hbd
      have hd := hdt ht_ax2
      have hdrv_z : symplecticJ *ᵥ liftRealMatrix (CFC.sqrt (H t)) *ᵥ
          ((g : L2C a x₂) t).ofLp = 0 := by
        change symplecticJ *ᵥ gtilde t = 0
        rw [hgt0, Matrix.mulVec_zero]
      rwa [hdrv_z] at hd
    have hint := hy_sub.integral_eq_sub_of_ae_hasDerivAt hdrv0
    rw [intervalIntegral.integral_zero] at hint
    exact eq_of_sub_eq_zero hint.symm
  have hA₁_pos : 0 < ∫ t in c..x₁, (H t).trace := by
    have hnn : 0 ≤ ∫ t in c..x₁, (H t).trace :=
      intervalIntegral.integral_nonneg hcx₁.le fun t ht ↦
        htr_nonneg t ⟨hc_Icc.1.trans ht.1, ht.2.trans hx₁₂⟩
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    rcases hc_mem with hca | hc_z
    · have hca' : c = a := hca
      rw [hca'] at hcx₁ h0
      have hle : ∫ t in a..x₁, H t 0 0 ≤ ∫ t in a..x₁, (H t).trace := by
        have hint00 : IntervalIntegrable (fun t ↦ H t 0 0) volume a x₁ :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hx₁.1).mpr
            (IntegrableOn.mono_set ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.2.1.mono'
              ((isCanonicalHamiltonianOn_iff_trace.mp hH).2.1 0 0) (by
                filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
                have hpsd := hH.posSemidef ht
                rw [Real.norm_of_nonneg hpsd.diag_nonneg]
                simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
                linarith [hpsd.diag_nonneg (i := 1)]))
              (Icc_subset_Icc le_rfl hx₁.2))
        refine intervalIntegral.integral_mono_on hx₁.1 hint00
          (htr_int_sub (left_mem_Icc.mpr hx₂.1) ⟨hx₁.1, hx₁₂⟩ hx₁.1) fun t ht ↦ ?_
        have hpsd := hH.posSemidef ⟨ht.1, ht.2.trans hx₁.2⟩
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
        linarith [hpsd.diag_nonneg (i := 1)]
      linarith [hpos₁, h0.symm ▸ hle]
    · exact hy₀_x1_ne <| (hdiff_y0 ⟨hc_Icc.1, hc_Icc.2.trans hx₁₂⟩ ⟨hx₁.1, hx₁₂⟩ hcx₁.le
        h0.symm).trans hc_z.2
  have hA₂_pos : 0 < ∫ t in x₁..d, (H t).trace := by
    have hnn : 0 ≤ ∫ t in x₁..d, (H t).trace :=
      intervalIntegral.integral_nonneg hx₁d.le fun t ht ↦
        htr_nonneg t ⟨hx₁.1.trans ht.1, ht.2.trans hdx₂⟩
    refine lt_of_le_of_ne hnn fun h0 ↦ hy₀_x1_ne <|
      (hdiff_y0 ⟨hx₁.1, hx₁₂⟩ ⟨hx₁.1.trans hx₁d.le, hdx₂⟩ hx₁d.le h0.symm).symm.trans hd_mem.2
  rw [isIndivisibleAround_iff]
  exact ⟨c, d, hc_Icc.1, hcx₁, hx₁d, hdx₂, (isIndivisibleOn_iff H c d).mpr ⟨hcd, P, hP, hI⟩,
    hA₁_pos, hA₂_pos⟩

/-- If `x₁ = x₂`, the de Branges spaces coincide isometrically. -/
theorem deBrangesSpace_isometric_self {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx : x ∈ Icc a b) (hpos : 0 < ∫ t in a..x, H t 0 0) :
    DeBranges.IsIsometricSubspace
      ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos) (deBrangesE_ne_zero_ofReal hH hx)
      ((isHermiteBiehler_deBrangesE_iff hH hx).mpr hpos) (deBrangesE_ne_zero_ofReal hH hx) :=
  DeBranges.IsIsometricSubspace.refl _ _

/-- Isometric nesting characterization (de Branges–Remling): for `a ≤ x₁ ≤ x₂ ≤ b`, `ℋ(E(x₁))`
embeds isometrically into `ℋ(E(x₂))` if and only if `[a, x₂]` contains no indivisible interval
surrounding `x₁`. -/
theorem deBrangesSpace_isometric_iff {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0) :
    DeBranges.IsIsometricSubspace
        ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁) (deBrangesE_ne_zero_ofReal hH hx₁)
        ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
          (integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁))
        (deBrangesE_ne_zero_ofReal hH hx₂) ↔
      ¬ IsIndivisibleAround H a x₂ x₁ :=
  ⟨fun hiso hind ↦ not_isIsometricSubspace_of_isIndivisibleAround hH hx₁ hx₂ hx₁₂ hpos₁ hind hiso,
    fun hnot_ind ↦ by
      by_contra hnot_iso
      exact hnot_ind
        (isIndivisibleAround_of_not_isIsometricSubspace hH hx₁ hx₂ hx₁₂ hpos₁ hnot_iso)⟩

/-- If `[a, x₂]` contains an indivisible interval surrounding `x₁`, then `ℋ(E(x₁))` embeds strictly
contractively (not isometrically) into `ℋ(E(x₂))`. -/
theorem deBrangesSpace_strictly_contractive_of_isIndivisibleAround
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a b x₁ x₂ : ℝ}
    (hH : IsCanonicalHamiltonianOn H a b) (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b)
    (hx₁₂ : x₁ ≤ x₂) (hpos₁ : 0 < ∫ t in a..x₁, H t 0 0)
    (hind : IsIndivisibleAround H a x₂ x₁) :
    DeBranges.IsContractiveSubspace
        ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁) (deBrangesE_ne_zero_ofReal hH hx₁)
        ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
          (integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁))
        (deBrangesE_ne_zero_ofReal hH hx₂) ∧
      ∃ F : DeBranges.DeBrangesSpace
          ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁) (deBrangesE_ne_zero_ofReal hH hx₁),
        let G := (deBrangesSpace_contractive_of_le hH hx₁ hx₂ hx₁₂ hpos₁).toContinuousLinearMap F
        ‖G‖ < ‖F‖ := by
  refine ⟨deBrangesSpace_contractive_of_le hH hx₁ hx₂ hx₁₂ hpos₁, ?_⟩
  by_contra hno
  push Not at hno
  have hiso : DeBranges.IsIsometricSubspace
      ((isHermiteBiehler_deBrangesE_iff hH hx₁).mpr hpos₁) (deBrangesE_ne_zero_ofReal hH hx₁)
      ((isHermiteBiehler_deBrangesE_iff hH hx₂).mpr
        (integral_zero_zero_pos_of_le hH hx₁ hx₂ hx₁₂ hpos₁))
      (deBrangesE_ne_zero_ofReal hH hx₂) := by
    rw [DeBranges.isIsometricSubspace_iff]
    intro F
    let hcon := deBrangesSpace_contractive_of_le hH hx₁ hx₂ hx₁₂ hpos₁
    exact ⟨hcon.toContinuousLinearMap F, hcon.toContinuousLinearMap_apply F,
      le_antisymm (hcon.norm_toContinuousLinearMap_le F) (not_lt.mp (hno F))⟩
  exact (deBrangesSpace_isometric_iff hH hx₁ hx₂ hx₁₂ hpos₁).mp hiso hind

/-- A Hamiltonian with positive-measure subset of `[c, d]` where `det (H t) ≠ 0` is not
indivisible on `[c, d]`. -/
theorem not_isIndivisibleOn_of_pos_measure_det_ne_zero
    {H : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {c d : ℝ}
    (hpos : 0 < volume.restrict (Icc c d) {t | (H t).det ≠ 0}) :
    ¬ IsIndivisibleOn H c d := by
  intro hind
  rw [isIndivisibleOn_iff] at hind
  obtain ⟨_, P, hP, hI⟩ := hind
  have hae0 : ∀ᵐ t ∂volume.restrict (Icc c d), (H t).det = 0 := hI.mono fun t ht ↦ by
    rw [ht, Matrix.det_smul, Fintype.card_fin, hP.det_eq_zero, mul_zero]
  have hm0 : volume.restrict (Icc c d) {t | (H t).det ≠ 0} = 0 := ae_iff.mp hae0
  exact hpos.ne' hm0

/-- The constant identity Hamiltonian `H(t) = I₂` has no indivisible intervals. -/
theorem not_isIndivisibleOn_one (c d : ℝ) :
    ¬ IsIndivisibleOn (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) c d := by
  intro hind
  rw [isIndivisibleOn_iff] at hind
  obtain ⟨hcd, P, hP, hI⟩ := hind
  have hset : {_t : ℝ | ((1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0} = univ := by
    ext; simp
  have hpos : 0 < volume.restrict (Icc c d)
      {_t : ℝ | ((1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0} := by
    rw [hset, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  exact not_isIndivisibleOn_of_pos_measure_det_ne_zero hpos
    ((isIndivisibleOn_iff _ c d).mpr ⟨hcd, P, hP, hI⟩)

end IndivisibleCharacterization

end PaperLib.CanonicalSystem
