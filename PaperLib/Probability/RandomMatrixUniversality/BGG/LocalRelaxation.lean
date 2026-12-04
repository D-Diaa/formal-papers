/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockRelaxation

/-!
# Local Relaxation to Conditional Block Equilibrium (`goeCondBlockMeasure`)

This module combines:
- fast global entropy and Fisher information decay from `LocalEntropyDecay`
  (`I_eig(f_{t₀} | μ) ≤ 8 * N^{121/100 + 9τ}` at `t₀ = N^{-1/10}`),
- bulk block strong convexity and exact disintegration from `BlockRelaxation`
  (`c_y ≥ blockConvexConst κ' * N^{7/4}` on `extRigidEvent N a K τ`),
- Csiszár--Kullback--Pinsker (`WeylLocalized.integral_abs_sub_one_sq_le_two_mul_kl`), and
- Bakry--Émery conditional block LSI (`BlockDisintegration.goeCondBlockMeasure_lsi_density`)

to prove the main local relaxation theorems:
- `local_relaxation_error_le`
- `local_relaxation_ouCoord` (`ouCoordMeasure N t₀ μ₀` and `realIncreasingEigenvalues`)
- `local_relaxation_ouEntry` (`Measure.pi (ouFlowEntryMeasure N t₀)` and `eigenvalues₀`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ## Section 1: Conditional Block Relaxation Error Estimate -/

/-- Quantitative local relaxation estimate for any bounded measurable block observable
`F : (Fin K → ℝ) → ℝ` (`|F u| ≤ M_F`), given a uniform lower bound `c_low > 0` on the
strong convexity of `condBlockPotential` across `extRigidEvent N a K τ`. -/
theorem local_relaxation_error_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {t B₀ τ c_low M_F : ℝ} (ht : 0 < t) (hc : 0 < c_low) (hM : 0 ≤ M_F)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (hconv : ∀ y ∈ extRigidEvent N a K τ, ∃ c_y : ℝ, c_low ≤ c_y ∧
      IsStronglyConvexOn
        (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
        (condBlockPotential (le_of_lt hN) y) c_y)
    {F : (Fin K → ℝ) → ℝ} (hF_m : Measurable F) (hF_bd : ∀ u, |F u| ≤ M_F) :
    let ν := (ouCoordMeasure N t μ₀).map
      (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c))
    |(∫ x, F (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν) -
     (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN y)) ∂(ouExtMarginal N a K t μ₀))| ≤
      M_F * Real.sqrt
          ((∫ x, sqGradNorm (ouEigDensity N t μ₀) x / ouEigDensity N t μ₀ x
              ∂(goeEigenvalueMeasure N)) / c_low) +
        2 * M_F * (ouExtMarginal N a K t μ₀).real (extRigidEvent N a K τ)ᶜ := by
  have hN1 : 1 ≤ N := by omega
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN1
  have _ : IsProbabilityMeasure (goeExtMarginal N a K) :=
    isProbabilityMeasure_goeExtMarginal hN1
  have _ : IsProbabilityMeasure (ouExtMarginal N a K t μ₀) :=
    isProbabilityMeasure_ouExtMarginal N a K t μ₀
  let f := ouEigDensity N t μ₀
  let Z := ouExtDensity ha hN t μ₀
  let ν := (ouCoordMeasure N t μ₀).map
    (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c))
  let ν_ext := ouExtMarginal N a K t μ₀
  let G_rig := extRigidEvent N a K τ
  have hG_m : MeasurableSet G_rig := measurableSet_extRigidEvent N a K τ
  have hprob_ν : IsProbabilityMeasure ν := by
    have hm : Measurable
        (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦
          realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)) :=
      (continuous_realIncreasingEigenvalues N).measurable
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae_ch : ∀ᵐ y ∂ν_ext, y ∈ extWeylChamber N a K := by
    dsimp only [ν_ext]
    rw [ouExtMarginal_eq_withDensity ha hN ht μ₀ hbd]
    have hmZ : Measurable (fun y ↦ ENNReal.ofReal (ouExtDensity ha hN t μ₀ y)) :=
      ENNReal.measurable_ofReal.comp (measurable_ouExtDensity ha hN ht μ₀ hbd)
    exact (ae_withDensity_iff hmZ).mpr (by
      filter_upwards [ae_extWeylChamber_goeExtMarginal ha hN] with y hy _
      exact hy)
  let Fp : (Fin K → ℝ) → ℝ := fun u ↦ max (F u) 0
  let Fm : (Fin K → ℝ) → ℝ := fun u ↦ max (-F u) 0
  have hFp_m : Measurable Fp := hF_m.max measurable_const
  have hFm_m : Measurable Fm := hF_m.neg.max measurable_const
  have hFp_nn : ∀ u, 0 ≤ Fp u := fun _ ↦ le_max_right _ _
  have hFm_nn : ∀ u, 0 ≤ Fm u := fun _ ↦ le_max_right _ _
  have hFp_le : ∀ u, Fp u ≤ M_F := fun u ↦ max_le ((abs_le.mp (hF_bd u)).2) hM
  have hFm_le : ∀ u, Fm u ≤ M_F := fun u ↦ max_le (by linarith [(abs_le.mp (hF_bd u)).1]) hM
  have hF_split : ∀ u, F u = Fp u - Fm u := fun u ↦ by
    dsimp only [Fp, Fm]
    rcases le_total 0 (F u) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hdis_p := bochner_disintegrate_ou_nonneg ha hN ht μ₀ hbd hFp_m hFp_nn hFp_le
  have hdis_m := bochner_disintegrate_ou_nonneg ha hN ht μ₀ hbd hFm_m hFm_nn hFm_le
  have hFb_int : ∀ H : (Fin K → ℝ) → ℝ,
      Measurable H → (∀ u, 0 ≤ H u) → (∀ u, H u ≤ M_F) →
      Integrable (fun x : Fin N → ℝ ↦ H (fun j ↦ x (blockIdx (le_of_lt hN) j))) ν := by
    intro H hHm hHnn hHle
    refine (integrable_const M_F).mono'
      (hHm.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hHnn _)]; exact hHle _
  have hinner_int_f : ∀ H : (Fin K → ℝ) → ℝ,
      Measurable H → (∀ u, 0 ≤ H u) → (∀ u, H u ≤ M_F) →
      Integrable (fun y ↦ ∫ u, H u * (f (blockMerge (le_of_lt hN) u y) / Z y)
        ∂(goeCondBlockMeasure ha hN y)) ν_ext := by
    intro H hHm hHnn hHle
    let g_m : (BlockExt N a K → ℝ) → ℝ := fun y ↦
      (Z y)⁻¹ * (∫⁻ u, ENNReal.ofReal (H u * f (blockMerge (le_of_lt hN) u y))
        ∂(goeCondBlockMeasure ha hN y)).toReal
    have hg_meas : Measurable g_m := by
      have hprod_m : Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
          ENNReal.ofReal (H p.1 * f (blockMerge (le_of_lt hN) p.1 p.2))) :=
        ENNReal.measurable_ofReal.comp ((hHm.comp measurable_fst).mul
          ((contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.measurable.comp
            (measurable_blockMerge_uncurry (le_of_lt hN))))
      exact (measurable_ouExtDensity ha hN ht μ₀ hbd).inv.mul
        (ENNReal.measurable_toReal.comp (measurable_lintegral_goeCondBlock ha hN hprod_m))
    have hae_eq : (fun y ↦ ∫ u, H u * (f (blockMerge (le_of_lt hN) u y) / Z y)
        ∂(goeCondBlockMeasure ha hN y)) =ᵐ[ν_ext] g_m := by
      filter_upwards [hae_ch] with y hy
      have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
        isProbabilityMeasure_goeCondBlockMeasure ha hN hy
      have hf_cont : Continuous (fun u ↦ f (blockMerge (le_of_lt hN) u y)) :=
        (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp (continuous_blockMerge_left _ y)
      have hm_uf : Measurable (fun u ↦ H u * f (blockMerge (le_of_lt hN) u y)) :=
        hHm.mul hf_cont.measurable
      have hint_u : Integrable (fun u ↦ H u * f (blockMerge (le_of_lt hN) u y))
          (goeCondBlockMeasure ha hN y) := by
        refine (integrable_const (M_F * ouMatrixUpperBound N B₀ t)).mono'
          hm_uf.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hHnn u) (ouEigDensity_nonneg _ _ _ _))]
        exact mul_le_mul (hHle u) (ouEigDensity_le hN1 ht μ₀ hbd _)
          (ouEigDensity_nonneg _ _ _ _) hM
      dsimp only [g_m]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_of_all _ fun u ↦ mul_nonneg (hHnn u) (ouEigDensity_nonneg _ _ _ _)),
        ENNReal.toReal_ofReal (integral_nonneg fun u ↦
          mul_nonneg (hHnn u) (ouEigDensity_nonneg _ _ _ _)),
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
    refine (integrable_const M_F).mono'
      (hg_meas.aestronglyMeasurable.congr hae_eq.symm) ?_
    filter_upwards [hae_ch] with y hy
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hZy_pos : 0 < Z y := ouExtDensity_pos ha hN ht μ₀ hbd hy
    have hf_cont : Continuous (fun u ↦ f (blockMerge (le_of_lt hN) u y)) :=
      (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp (continuous_blockMerge_left _ y)
    have hm_uf : Measurable (fun u ↦ H u * f (blockMerge (le_of_lt hN) u y)) :=
      hHm.mul hf_cont.measurable
    have h1 : Integrable (fun u ↦ H u * (f (blockMerge (le_of_lt hN) u y) / Z y))
        (goeCondBlockMeasure ha hN y) := by
      have heq : (fun u ↦ H u * (f (blockMerge (le_of_lt hN) u y) / Z y)) =
          fun u ↦ (Z y)⁻¹ * (H u * f (blockMerge (le_of_lt hN) u y)) :=
        funext fun u ↦ by ring
      rw [heq]
      refine ((integrable_const (M_F * ouMatrixUpperBound N B₀ t)).mono'
        hm_uf.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)).const_mul _
      rw [Real.norm_of_nonneg (mul_nonneg (hHnn u) (ouEigDensity_nonneg _ _ _ _))]
      exact mul_le_mul (hHle u) (ouEigDensity_le hN1 ht μ₀ hbd _)
        (ouEigDensity_nonneg _ _ _ _) hM
    have h2 : Integrable (fun u ↦ M_F * (f (blockMerge (le_of_lt hN) u y) / Z y))
        (goeCondBlockMeasure ha hN y) :=
      ((integrable_of_continuous_goeCondBlock ha hN hy hf_cont).div_const _).const_mul M_F
    rw [Real.norm_of_nonneg (integral_nonneg fun u ↦
      mul_nonneg (hHnn u) (div_nonneg (ouEigDensity_nonneg _ _ _ _) hZy_pos.le))]
    calc ∫ u, H u * (f (blockMerge (le_of_lt hN) u y) / Z y) ∂(goeCondBlockMeasure ha hN y)
        ≤ ∫ u, M_F * (f (blockMerge (le_of_lt hN) u y) / Z y)
            ∂(goeCondBlockMeasure ha hN y) :=
          integral_mono h1 h2 fun u ↦ mul_le_mul_of_nonneg_right (hHle u)
            (div_nonneg (ouEigDensity_nonneg _ _ _ _) hZy_pos.le)
      _ = M_F * ((∫ u, f (blockMerge (le_of_lt hN) u y)
            ∂(goeCondBlockMeasure ha hN y)) / Z y) := by
          rw [integral_const_mul, integral_div]
      _ = M_F := by
          rw [← ouExtDensity_eq_integral ha hN ht μ₀ hbd hy, div_self hZy_pos.ne', mul_one]
  have hi_u : ∀ (y : BlockExt N a K → ℝ) (_hy : y ∈ extWeylChamber N a K)
      (H : (Fin K → ℝ) → ℝ),
      Measurable H → (∀ u, 0 ≤ H u) → (∀ u, H u ≤ M_F) →
      Integrable (fun u ↦ H u * (f (blockMerge (le_of_lt hN) u y) / Z y))
        (goeCondBlockMeasure ha hN y) := by
    intro y hy H hHm hHnn hHle
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hf_cont : Continuous (fun u ↦ f (blockMerge (le_of_lt hN) u y)) :=
      (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp (continuous_blockMerge_left _ y)
    have hm_uf : Measurable (fun u ↦ H u * f (blockMerge (le_of_lt hN) u y)) :=
      hHm.mul hf_cont.measurable
    have heq : (fun u ↦ H u * (f (blockMerge (le_of_lt hN) u y) / Z y)) =
        fun u ↦ (Z y)⁻¹ * (H u * f (blockMerge (le_of_lt hN) u y)) :=
      funext fun u ↦ by ring
    rw [heq]
    refine ((integrable_const (M_F * ouMatrixUpperBound N B₀ t)).mono'
      hm_uf.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)).const_mul _
    rw [Real.norm_of_nonneg (mul_nonneg (hHnn u) (ouEigDensity_nonneg _ _ _ _))]
    exact mul_le_mul (hHle u) (ouEigDensity_le hN1 ht μ₀ hbd _)
      (ouEigDensity_nonneg _ _ _ _) hM
  have hdis_F :
      ∫ x, F (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν =
        ∫ y, (∫ u, F u * (f (blockMerge (le_of_lt hN) u y) / Z y)
          ∂(goeCondBlockMeasure ha hN y)) ∂ν_ext := by
    have hsub_l : (fun x : Fin N → ℝ ↦ F (fun j ↦ x (blockIdx (le_of_lt hN) j))) =
        fun x ↦ Fp (fun j ↦ x (blockIdx (le_of_lt hN) j)) -
          Fm (fun j ↦ x (blockIdx (le_of_lt hN) j)) := funext fun x ↦ hF_split _
    rw [hsub_l, integral_sub (hFb_int Fp hFp_m hFp_nn hFp_le) (hFb_int Fm hFm_m hFm_nn hFm_le)]
    have hp : ∫ x, Fp (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν =
        ∫ y, (∫ u, Fp u * (f (blockMerge (le_of_lt hN) u y) / Z y)
          ∂(goeCondBlockMeasure ha hN y)) ∂ν_ext := hdis_p
    have hm : ∫ x, Fm (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν =
        ∫ y, (∫ u, Fm u * (f (blockMerge (le_of_lt hN) u y) / Z y)
          ∂(goeCondBlockMeasure ha hN y)) ∂ν_ext := hdis_m
    rw [hp, hm,
      ← integral_sub (hinner_int_f Fp hFp_m hFp_nn hFp_le) (hinner_int_f Fm hFm_m hFm_nn hFm_le)]
    refine integral_congr_ae ?_
    filter_upwards [hae_ch] with y hy
    rw [← integral_sub (hi_u y hy Fp hFp_m hFp_nn hFp_le) (hi_u y hy Fm hFm_m hFm_nn hFm_le)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [hF_split u]; ring)
  have hinner_int_1 : ∀ H : (Fin K → ℝ) → ℝ,
      Measurable H → (∀ u, 0 ≤ H u) → (∀ u, H u ≤ M_F) →
      Integrable (fun y ↦ ∫ u, H u ∂(goeCondBlockMeasure ha hN y)) ν_ext := by
    intro H hHm hHnn hHle
    let g1 : (BlockExt N a K → ℝ) → ℝ := fun y ↦
      (∫⁻ u, ENNReal.ofReal (H u) ∂(goeCondBlockMeasure ha hN y)).toReal
    have hg1_m : Measurable g1 :=
      ENNReal.measurable_toReal.comp (measurable_lintegral_goeCondBlock ha hN
        (ENNReal.measurable_ofReal.comp (hHm.comp measurable_fst)))
    have hae_eq : (fun y ↦ ∫ u, H u ∂(goeCondBlockMeasure ha hN y)) =ᵐ[ν_ext] g1 := by
      filter_upwards [hae_ch] with y hy
      have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
        isProbabilityMeasure_goeCondBlockMeasure ha hN hy
      have hH_int : Integrable H (goeCondBlockMeasure ha hN y) := by
        refine (integrable_const M_F).mono' hHm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_of_nonneg (hHnn u)]; exact hHle u
      dsimp only [g1]
      rw [← ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ hHnn),
        ENNReal.toReal_ofReal (integral_nonneg hHnn)]
    refine (integrable_const M_F).mono' (hg1_m.aestronglyMeasurable.congr hae_eq.symm) ?_
    filter_upwards [hae_ch] with y hy
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hH_int : Integrable H (goeCondBlockMeasure ha hN y) := by
      refine (integrable_const M_F).mono' hHm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (hHnn u)]; exact hHle u
    rw [Real.norm_of_nonneg (integral_nonneg hHnn)]
    calc ∫ u, H u ∂(goeCondBlockMeasure ha hN y)
        ≤ ∫ _u, M_F ∂(goeCondBlockMeasure ha hN y) :=
          integral_mono hH_int (integrable_const M_F) hHle
      _ = M_F := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hF_ext_int : Integrable (fun y ↦ ∫ u, F u * (f (blockMerge (le_of_lt hN) u y) / Z y)
      ∂(goeCondBlockMeasure ha hN y)) ν_ext := by
    refine ((hinner_int_f Fp hFp_m hFp_nn hFp_le).sub
      (hinner_int_f Fm hFm_m hFm_nn hFm_le)).congr ?_
    filter_upwards [hae_ch] with y hy
    change (∫ u, Fp u * (f (blockMerge (le_of_lt hN) u y) / Z y)
          ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, Fm u * (f (blockMerge (le_of_lt hN) u y) / Z y)
          ∂(goeCondBlockMeasure ha hN y)) = _
    rw [← integral_sub (hi_u y hy Fp hFp_m hFp_nn hFp_le) (hi_u y hy Fm hFm_m hFm_nn hFm_le)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [hF_split u]; ring)
  have hF_base_int : Integrable (fun y ↦ ∫ u, F u ∂(goeCondBlockMeasure ha hN y)) ν_ext := by
    refine ((hinner_int_1 Fp hFp_m hFp_nn hFp_le).sub
      (hinner_int_1 Fm hFm_m hFm_nn hFm_le)).congr ?_
    filter_upwards [hae_ch] with y hy
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hi : ∀ H : (Fin K → ℝ) → ℝ,
        Measurable H → (∀ u, 0 ≤ H u) → (∀ u, H u ≤ M_F) →
        Integrable H (goeCondBlockMeasure ha hN y) := fun H hHm hHnn hHle ↦ by
      refine (integrable_const M_F).mono' hHm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (hHnn u)]; exact hHle u
    change (∫ u, Fp u ∂(goeCondBlockMeasure ha hN y)) -
        (∫ u, Fm u ∂(goeCondBlockMeasure ha hN y)) = _
    rw [← integral_sub (hi Fp hFp_m hFp_nn hFp_le) (hi Fm hFm_m hFm_nn hFm_le)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ (hF_split u).symm)
  let D : (BlockExt N a K → ℝ) → ℝ := fun y ↦
    (∫⁻ u, ENNReal.ofReal |f (blockMerge (le_of_lt hN) u y) / Z y - 1|
      ∂(goeCondBlockMeasure ha hN y)).toReal
  have hD_m : Measurable D := by
    have hf_m : Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
        f (blockMerge (le_of_lt hN) p.1 p.2)) :=
      (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.measurable.comp
        (measurable_blockMerge_uncurry (le_of_lt hN))
    have hZ_m : Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦ Z p.2) :=
      (measurable_ouExtDensity ha hN ht μ₀ hbd).comp measurable_snd
    exact ENNReal.measurable_toReal.comp (measurable_lintegral_goeCondBlock ha hN
      (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hf_m.div hZ_m).sub measurable_const))))
  have hD_nn : ∀ y, 0 ≤ D y := fun _ ↦ ENNReal.toReal_nonneg
  have hD_eq : ∀ y ∈ extWeylChamber N a K,
      D y = ∫ u, |f (blockMerge (le_of_lt hN) u y) / Z y - 1|
        ∂(goeCondBlockMeasure ha hN y) := fun y hy ↦ by
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hcont : Continuous (fun u ↦ |f (blockMerge (le_of_lt hN) u y) / Z y - 1|) :=
      ((((contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp
        (continuous_blockMerge_left _ y)).div_const (Z y)).sub continuous_const).abs
    have hint := integrable_of_continuous_goeCondBlock ha hN hy hcont
    dsimp only [D]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hD_le2 : ∀ y ∈ extWeylChamber N a K, D y ≤ 2 := fun y hy ↦ by
    rw [hD_eq y hy]
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hZy_pos : 0 < Z y := ouExtDensity_pos ha hN ht μ₀ hbd hy
    have hf_cont : Continuous (fun u ↦ f (blockMerge (le_of_lt hN) u y)) :=
      (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp (continuous_blockMerge_left _ y)
    have h1 : Integrable (fun u ↦ |f (blockMerge (le_of_lt hN) u y) / Z y - 1|)
        (goeCondBlockMeasure ha hN y) :=
      integrable_of_continuous_goeCondBlock ha hN hy
        ((hf_cont.div_const (Z y)).sub continuous_const).abs
    have h2 : Integrable (fun u ↦ f (blockMerge (le_of_lt hN) u y) / Z y + 1)
        (goeCondBlockMeasure ha hN y) :=
      ((integrable_of_continuous_goeCondBlock ha hN hy hf_cont).div_const _).add
        (integrable_const 1)
    calc ∫ u, |f (blockMerge (le_of_lt hN) u y) / Z y - 1| ∂(goeCondBlockMeasure ha hN y)
        ≤ ∫ u, (f (blockMerge (le_of_lt hN) u y) / Z y + 1) ∂(goeCondBlockMeasure ha hN y) :=
          integral_mono h1 h2 fun u ↦ by
            have hnn : 0 ≤ f (blockMerge (le_of_lt hN) u y) / Z y :=
              div_nonneg (ouEigDensity_nonneg _ _ _ _) hZy_pos.le
            have htri := abs_sub_le (f (blockMerge (le_of_lt hN) u y) / Z y) 0 1
            simpa only [sub_zero, zero_sub, abs_neg, abs_one, abs_of_nonneg hnn] using htri
      _ = (∫ u, f (blockMerge (le_of_lt hN) u y) ∂(goeCondBlockMeasure ha hN y)) / Z y + 1 := by
          rw [integral_add ((integrable_of_continuous_goeCondBlock ha hN hy hf_cont).div_const _)
            (integrable_const 1), integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ = 2 := by
          rw [← ouExtDensity_eq_integral ha hN ht μ₀ hbd hy, div_self hZy_pos.ne']; norm_num
  have hpt_err : ∀ y ∈ extWeylChamber N a K,
      |(∫ u, F u * (f (blockMerge (le_of_lt hN) u y) / Z y) ∂(goeCondBlockMeasure ha hN y)) -
       (∫ u, F u ∂(goeCondBlockMeasure ha hN y))| ≤ M_F * D y := fun y hy ↦ by
    rw [hD_eq y hy]
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hf_cont : Continuous (fun u ↦ f (blockMerge (le_of_lt hN) u y)) :=
      (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous.comp (continuous_blockMerge_left _ y)
    have hF_int : Integrable F (goeCondBlockMeasure ha hN y) := by
      refine (integrable_const M_F).mono' hF_m.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs]; exact hF_bd u
    have hFf_int : Integrable (fun u ↦ F u * (f (blockMerge (le_of_lt hN) u y) / Z y))
        (goeCondBlockMeasure ha hN y) := by
      have hZy_pos : 0 < Z y := ouExtDensity_pos ha hN ht μ₀ hbd hy
      have hm_Ff : Measurable (fun u ↦ F u * (f (blockMerge (le_of_lt hN) u y) / Z y)) :=
        hF_m.mul (hf_cont.measurable.div_const _)
      refine (integrable_const (M_F * (ouMatrixUpperBound N B₀ t / Z y))).mono'
        hm_Ff.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (ouEigDensity_nonneg _ _ _ _) hZy_pos.le)]
      exact mul_le_mul (hF_bd u)
        (div_le_div_of_nonneg_right (ouEigDensity_le hN1 ht μ₀ hbd _) hZy_pos.le)
        (div_nonneg (ouEigDensity_nonneg _ _ _ _) hZy_pos.le) hM
    rw [← integral_sub hFf_int hF_int]
    have hrew : (fun u ↦ F u * (f (blockMerge (le_of_lt hN) u y) / Z y) - F u) =
        fun u ↦ F u * (f (blockMerge (le_of_lt hN) u y) / Z y - 1) := funext fun u ↦ by ring
    rw [hrew]
    have hdiff_int : Integrable (fun u ↦ |f (blockMerge (le_of_lt hN) u y) / Z y - 1|)
        (goeCondBlockMeasure ha hN y) :=
      integrable_of_continuous_goeCondBlock ha hN hy
        ((hf_cont.div_const (Z y)).sub continuous_const).abs
    calc |∫ u, F u * (f (blockMerge (le_of_lt hN) u y) / Z y - 1)
            ∂(goeCondBlockMeasure ha hN y)|
        ≤ ∫ u, |F u * (f (blockMerge (le_of_lt hN) u y) / Z y - 1)|
            ∂(goeCondBlockMeasure ha hN y) := abs_integral_le_integral_abs
      _ ≤ ∫ u, M_F * |f (blockMerge (le_of_lt hN) u y) / Z y - 1|
            ∂(goeCondBlockMeasure ha hN y) := by
          have hint_abs : Integrable
              (fun u ↦ |F u * (f (blockMerge (le_of_lt hN) u y) / Z y - 1)|)
              (goeCondBlockMeasure ha hN y) :=
            ((hFf_int.sub hF_int).congr (ae_of_all _ fun u ↦ by
              change F u * (f (blockMerge (le_of_lt hN) u y) / Z y) - F u =
                F u * (f (blockMerge (le_of_lt hN) u y) / Z y - 1)
              ring)).abs
          refine integral_mono hint_abs (hdiff_int.const_mul M_F) fun u ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF_bd u) (abs_nonneg _)
      _ = M_F * ∫ u, |f (blockMerge (le_of_lt hN) u y) / Z y - 1|
            ∂(goeCondBlockMeasure ha hN y) := integral_const_mul _ _
  have hD_ind_int : Integrable (G_rig.indicator D) ν_ext := by
    refine (integrable_const (2 : ℝ)).mono' (hD_m.indicator hG_m).aestronglyMeasurable ?_
    filter_upwards [hae_ch] with y hy
    by_cases hyg : y ∈ G_rig
    · rw [Set.indicator_of_mem hyg, Real.norm_of_nonneg (hD_nn y)]; exact hD_le2 y hy
    · rw [Set.indicator_of_notMem hyg, norm_zero]; norm_num
  have hD2_ind_int : Integrable (fun y ↦ (G_rig.indicator D y) ^ 2) ν_ext := by
    refine (integrable_const (4 : ℝ)).mono'
      ((hD_m.indicator hG_m).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_ch] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hyg : y ∈ G_rig
    · rw [Set.indicator_of_mem hyg]; nlinarith [hD_nn y, hD_le2 y hy]
    · rw [Set.indicator_of_notMem hyg]; norm_num
  have hc_ind_int :
      Integrable (G_rigᶜ.indicator (fun _ : BlockExt N a K → ℝ ↦ (2 * M_F : ℝ))) ν_ext :=
    (integrable_const (2 * M_F)).indicator hG_m.compl
  have hD_split : ∀ y ∈ extWeylChamber N a K,
      M_F * D y ≤ M_F * G_rig.indicator D y + G_rigᶜ.indicator (fun _ ↦ 2 * M_F) y :=
    fun y hy ↦ by
      by_cases hyg : y ∈ G_rig
      · have hnot : y ∉ G_rigᶜ := fun h ↦ h hyg
        rw [Set.indicator_of_mem hyg, Set.indicator_of_notMem hnot, add_zero]
      · have hmem : y ∈ G_rigᶜ := hyg
        rw [Set.indicator_of_notMem hyg, Set.indicator_of_mem hmem, mul_zero, zero_add]
        nlinarith [hD_le2 y hy]
  set I_tv : ℝ := ∫ y, G_rig.indicator D y ∂ν_ext
  have hI_tv_nn : 0 ≤ I_tv :=
    integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ hD_nn _) _
  have herr_bound :
      |(∫ x, F (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂ν) -
       (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN y)) ∂ν_ext)| ≤
        M_F * I_tv + 2 * M_F * ν_ext.real G_rigᶜ := by
    rw [hdis_F, ← integral_sub hF_ext_int hF_base_int]
    calc |∫ y, ((∫ u, F u * (f (blockMerge (le_of_lt hN) u y) / Z y)
              ∂(goeCondBlockMeasure ha hN y)) -
            (∫ u, F u ∂(goeCondBlockMeasure ha hN y))) ∂ν_ext|
        ≤ ∫ y, |(∫ u, F u * (f (blockMerge (le_of_lt hN) u y) / Z y)
              ∂(goeCondBlockMeasure ha hN y)) -
            (∫ u, F u ∂(goeCondBlockMeasure ha hN y))| ∂ν_ext := abs_integral_le_integral_abs
      _ ≤ ∫ y, (M_F * G_rig.indicator D y + G_rigᶜ.indicator (fun _ ↦ 2 * M_F) y)
            ∂ν_ext := by
          refine integral_mono_ae (hF_ext_int.sub hF_base_int).abs
            ((hD_ind_int.const_mul M_F).add hc_ind_int) ?_
          filter_upwards [hae_ch] with y hy
          exact (hpt_err y hy).trans (hD_split y hy)
      _ = M_F * I_tv + 2 * M_F * ν_ext.real G_rigᶜ := by
          rw [integral_add (hD_ind_int.const_mul M_F) hc_ind_int, integral_const_mul,
            integral_indicator_const _ hG_m.compl, smul_eq_mul, mul_comm (ν_ext.real G_rigᶜ)]
  have hCS : I_tv ^ 2 ≤ ∫ y, (G_rig.indicator D y) ^ 2 ∂ν_ext := by
    have hsq_nn : 0 ≤ ∫ y, (G_rig.indicator D y - I_tv) ^ 2 ∂ν_ext :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun y ↦ (G_rig.indicator D y - I_tv) ^ 2) =
        fun y ↦ (G_rig.indicator D y) ^ 2 - (2 * I_tv) * G_rig.indicator D y + I_tv ^ 2 :=
      funext fun _ ↦ by ring
    rw [hexp, integral_add (f := fun y ↦ (G_rig.indicator D y) ^ 2 - (2 * I_tv) *
          G_rig.indicator D y) (g := fun _ ↦ I_tv ^ 2)
        (hD2_ind_int.sub (hD_ind_int.const_mul (2 * I_tv))) (integrable_const (I_tv ^ 2)),
      integral_sub hD2_ind_int (hD_ind_int.const_mul (2 * I_tv)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hsq_nn
    dsimp only [I_tv] at hsq_nn ⊢; linarith
  have hpt_lsi : ∀ y ∈ G_rig,
      ENNReal.ofReal (Z y) * ENNReal.ofReal ((D y) ^ 2) ≤
        ENNReal.ofReal (c_low⁻¹) *
          ∫⁻ u, ENNReal.ofReal
              (sqGradNorm f (blockMerge (le_of_lt hN) u y) / f (blockMerge (le_of_lt hN) u y))
            ∂(goeCondBlockMeasure ha hN y) := by
    intro y hyg
    have hy : y ∈ extWeylChamber N a K := by
      dsimp only [G_rig] at hyg; rw [extRigidEvent_def] at hyg; exact hyg.1
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hZy_pos : 0 < Z y := ouExtDensity_pos ha hN ht μ₀ hbd hy
    obtain ⟨c_y, hc_le, hV_sc⟩ := hconv y hyg
    have hcy_pos : 0 < c_y := lt_of_lt_of_le hc hc_le
    let fy : (Fin K → ℝ) → ℝ := fun u ↦ f (blockMerge (le_of_lt hN) u y) / Z y
    have hfy_c1 : ContDiff ℝ 1 fy :=
      ((contDiff_ouEigDensity hN1 ht μ₀ hbd).comp (contDiff_blockMerge_left _ y)).div_const (Z y)
    have hfy_pos : ∀ u, 0 < fy u := fun u ↦
      div_pos (ouEigDensity_pos hN1 ht μ₀ hbd _) hZy_pos
    have hfy_int : Integrable fy (goeCondBlockMeasure ha hN y) :=
      integrable_of_continuous_goeCondBlock ha hN hy hfy_c1.continuous
    have hfy_prob : ∫ u, fy u ∂(goeCondBlockMeasure ha hN y) = 1 := by
      dsimp only [fy]
      rw [integral_div, ← ouExtDensity_eq_integral ha hN ht μ₀ hbd hy, div_self hZy_pos.ne']
    have hkl_int : Integrable (fun u ↦ fy u * Real.log (fy u)) (goeCondBlockMeasure ha hN y) :=
      integrable_of_continuous_goeCondBlock ha hN hy
        (hfy_c1.continuous.mul (hfy_c1.continuous.log fun u ↦ (hfy_pos u).ne'))
    have hpinsker : (D y) ^ 2 ≤
        2 * ∫ u, fy u * Real.log (fy u) ∂(goeCondBlockMeasure ha hN y) := by
      rw [hD_eq y hy]
      exact integral_abs_sub_one_sq_le_two_mul_kl hfy_pos hfy_int hfy_prob hkl_int
    have hlsi := goeCondBlockMeasure_lsi_density ha hN hy hcy_pos hV_sc hfy_c1 hfy_pos hfy_prob
    have hsq_le : ∀ u, sqGradNorm fy u / fy u ≤
        (Z y)⁻¹ * (sqGradNorm f (blockMerge (le_of_lt hN) u y) /
          f (blockMerge (le_of_lt hN) u y)) := fun u ↦ by
      have hf_pos : 0 < f (blockMerge (le_of_lt hN) u y) := ouEigDensity_pos hN1 ht μ₀ hbd _
      have hfd : fderiv ℝ fy u =
          (Z y)⁻¹ • fderiv ℝ (fun v ↦ f (blockMerge (le_of_lt hN) v y)) u := by
        have hb := (((contDiff_ouEigDensity hN1 ht μ₀ hbd).comp
          (contDiff_blockMerge_left (le_of_lt hN) y)).differentiable (by norm_num) u).hasFDerivAt
        have heq_f : fy = fun v ↦ (Z y)⁻¹ * f (blockMerge (le_of_lt hN) v y) :=
          funext fun v ↦ by dsimp only [fy]; ring
        rw [heq_f]
        exact (hb.const_mul (Z y)⁻¹).fderiv
      have hsq_fy : sqGradNorm fy u =
          (Z y)⁻¹ ^ 2 * sqGradNorm (fun v ↦ f (blockMerge (le_of_lt hN) v y)) u := by
        rw [sqGradNorm_def, sqGradNorm_def, hfd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
      have hle_g := sqGradNorm_blockMerge_le (le_of_lt hN)
        (contDiff_ouEigDensity hN1 ht μ₀ hbd) y u
      calc sqGradNorm fy u / fy u
          = ((Z y)⁻¹ ^ 2 * sqGradNorm (fun v ↦ f (blockMerge (le_of_lt hN) v y)) u) /
              (f (blockMerge (le_of_lt hN) u y) / Z y) := by rw [hsq_fy]
        _ = (Z y)⁻¹ * (sqGradNorm (fun v ↦ f (blockMerge (le_of_lt hN) v y)) u /
              f (blockMerge (le_of_lt hN) u y)) := by
            field_simp [hZy_pos.ne', hf_pos.ne']
        _ ≤ (Z y)⁻¹ * (sqGradNorm f (blockMerge (le_of_lt hN) u y) /
              f (blockMerge (le_of_lt hN) u y)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hle_g hf_pos.le) (inv_nonneg.mpr hZy_pos.le)
    have hfish_f_cont : Continuous (fun u ↦
        sqGradNorm f (blockMerge (le_of_lt hN) u y) / f (blockMerge (le_of_lt hN) u y)) := by
      have hsq_c : Continuous (sqGradNorm f) := by
        have heq : sqGradNorm f = fun x ↦ ∑ i : Fin N, (fderiv ℝ f x (Pi.single i 1)) ^ 2 :=
          funext fun x ↦ sqGradNorm_def _ x
        rw [heq]
        exact continuous_finsetSum _ fun i _ ↦
          (((contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous_fderiv
            (by norm_num)).clm_apply continuous_const).pow 2
      exact (hsq_c.div (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous
        fun x ↦ (ouEigDensity_pos hN1 ht μ₀ hbd x).ne').comp (continuous_blockMerge_left _ y)
    have hfish_fy_cont : Continuous (fun u ↦ sqGradNorm fy u / fy u) := by
      have hsq_c : Continuous (sqGradNorm fy) := by
        have heq : sqGradNorm fy = fun u ↦ ∑ j : Fin K, (fderiv ℝ fy u (Pi.single j 1)) ^ 2 :=
          funext fun u ↦ sqGradNorm_def _ u
        rw [heq]
        exact continuous_finsetSum _ fun j _ ↦
          ((hfy_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2
      exact hsq_c.div hfy_c1.continuous fun u ↦ (hfy_pos u).ne'
    have hfish_f_int := integrable_of_continuous_goeCondBlock ha hN hy hfish_f_cont
    have hfish_fy_int := integrable_of_continuous_goeCondBlock ha hN hy hfish_fy_cont
    have hfish_int_le : ∫ u, sqGradNorm fy u / fy u ∂(goeCondBlockMeasure ha hN y) ≤
        (Z y)⁻¹ * ∫ u, sqGradNorm f (blockMerge (le_of_lt hN) u y) /
          f (blockMerge (le_of_lt hN) u y) ∂(goeCondBlockMeasure ha hN y) := by
      rw [← integral_const_mul]
      exact integral_mono hfish_fy_int (hfish_f_int.const_mul _) hsq_le
    have hfish_nn : 0 ≤ ∫ u, sqGradNorm fy u / fy u ∂(goeCondBlockMeasure ha hN y) :=
      integral_nonneg fun u ↦ div_nonneg (by
        rw [sqGradNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hfy_pos u).le
    have hreal : Z y * (D y) ^ 2 ≤ c_low⁻¹ * ∫ u,
        sqGradNorm f (blockMerge (le_of_lt hN) u y) / f (blockMerge (le_of_lt hN) u y)
          ∂(goeCondBlockMeasure ha hN y) := by
      have h1 : (D y) ^ 2 ≤
          c_y⁻¹ * ∫ u, sqGradNorm fy u / fy u ∂(goeCondBlockMeasure ha hN y) := by
        have hm := mul_le_mul_of_nonneg_left hlsi (by norm_num : (0 : ℝ) ≤ 2)
        have hcoef : 2 * (1 / (2 * c_y)) = c_y⁻¹ := by field_simp [hcy_pos.ne']
        rw [← mul_assoc, hcoef] at hm
        exact hpinsker.trans hm
      have h2 : (D y) ^ 2 ≤ c_low⁻¹ * ((Z y)⁻¹ * ∫ u,
          sqGradNorm f (blockMerge (le_of_lt hN) u y) / f (blockMerge (le_of_lt hN) u y)
            ∂(goeCondBlockMeasure ha hN y)) :=
        h1.trans ((mul_le_mul_of_nonneg_right (inv_anti₀ hc hc_le) hfish_nn).trans
          (mul_le_mul_of_nonneg_left hfish_int_le (inv_nonneg.mpr hc.le)))
      have hm := mul_le_mul_of_nonneg_left h2 hZy_pos.le
      calc Z y * (D y) ^ 2 ≤ Z y * (c_low⁻¹ * ((Z y)⁻¹ * _)) := hm
        _ = c_low⁻¹ * _ := by field_simp [hZy_pos.ne']
    have hlin_f : ENNReal.ofReal (∫ u,
          sqGradNorm f (blockMerge (le_of_lt hN) u y) / f (blockMerge (le_of_lt hN) u y)
            ∂(goeCondBlockMeasure ha hN y)) =
        ∫⁻ u, ENNReal.ofReal
            (sqGradNorm f (blockMerge (le_of_lt hN) u y) / f (blockMerge (le_of_lt hN) u y))
          ∂(goeCondBlockMeasure ha hN y) :=
      ofReal_integral_eq_lintegral_ofReal hfish_f_int (ae_of_all _ fun u ↦ div_nonneg (by
        rw [sqGradNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (ouEigDensity_nonneg _ _ _ _))
    rw [← ENNReal.ofReal_mul hZy_pos.le, ← hlin_f,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    exact ENNReal.ofReal_le_ofReal hreal
  obtain ⟨hfish_int, _⟩ := integral_sqGradNorm_div_ouEigDensity_le hN1 ht μ₀ hbd
  have hfish_m : Measurable (fun x : Fin N → ℝ ↦
      ENNReal.ofReal (sqGradNorm f x / f x)) := by
    have hsq_c : Continuous (sqGradNorm f) := by
      have heq : sqGradNorm f = fun x ↦ ∑ i : Fin N, (fderiv ℝ f x (Pi.single i 1)) ^ 2 :=
        funext fun x ↦ sqGradNorm_def _ x
      rw [heq]
      exact continuous_finsetSum _ fun i _ ↦
        (((contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous_fderiv
          (by norm_num)).clm_apply continuous_const).pow 2
    exact ENNReal.measurable_ofReal.comp
      (hsq_c.div (contDiff_ouEigDensity hN1 ht μ₀ hbd).continuous
        fun x ↦ (ouEigDensity_pos hN1 ht μ₀ hbd x).ne').measurable
  have hI_sq_enn : ENNReal.ofReal (∫ y, (G_rig.indicator D y) ^ 2 ∂ν_ext) ≤
      ENNReal.ofReal ((∫ x, sqGradNorm f x / f x ∂(goeEigenvalueMeasure N)) / c_low) := by
    rw [ofReal_integral_eq_lintegral_ofReal hD2_ind_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    dsimp only [ν_ext]
    have hZm_enn : Measurable (fun y ↦ ENNReal.ofReal (Z y)) :=
      ENNReal.measurable_ofReal.comp (measurable_ouExtDensity ha hN ht μ₀ hbd)
    have hD2_enn : Measurable (fun y ↦ ENNReal.ofReal ((G_rig.indicator D y) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hD_m.indicator hG_m).pow_const 2)
    rw [ouExtMarginal_eq_withDensity ha hN ht μ₀ hbd]
    change ∫⁻ y, ENNReal.ofReal ((G_rig.indicator D y) ^ 2)
        ∂((goeExtMarginal N a K).withDensity (fun y ↦ ENNReal.ofReal (Z y))) ≤ _
    rw [lintegral_withDensity_eq_lintegral_mul _ hZm_enn hD2_enn]
    have hstep1 : ∫⁻ y, ENNReal.ofReal (Z y) * ENNReal.ofReal ((G_rig.indicator D y) ^ 2)
          ∂(goeExtMarginal N a K) ≤
        ∫⁻ y, ENNReal.ofReal (c_low⁻¹) *
          (∫⁻ u, ENNReal.ofReal (sqGradNorm f (blockMerge (le_of_lt hN) u y) /
            f (blockMerge (le_of_lt hN) u y)) ∂(goeCondBlockMeasure ha hN y))
          ∂(goeExtMarginal N a K) := by
      refine lintegral_mono fun y ↦ ?_
      by_cases hyg : y ∈ G_rig
      · rw [Set.indicator_of_mem hyg]; exact hpt_lsi y hyg
      · rw [Set.indicator_of_notMem hyg, sq, mul_zero, ENNReal.ofReal_zero, mul_zero]
        exact bot_le
    have hfish_inner_m : Measurable (fun y : BlockExt N a K → ℝ ↦
        ∫⁻ u, ENNReal.ofReal (sqGradNorm f (blockMerge (le_of_lt hN) u y) /
          f (blockMerge (le_of_lt hN) u y)) ∂(goeCondBlockMeasure ha hN y)) :=
      measurable_lintegral_goeCondBlock ha hN
        (hfish_m.comp (measurable_blockMerge_uncurry (le_of_lt hN)))
    calc ∫⁻ y, ENNReal.ofReal (Z y) * ENNReal.ofReal ((G_rig.indicator D y) ^ 2)
            ∂(goeExtMarginal N a K)
        ≤ ∫⁻ y, ENNReal.ofReal (c_low⁻¹) *
            (∫⁻ u, ENNReal.ofReal (sqGradNorm f (blockMerge (le_of_lt hN) u y) /
              f (blockMerge (le_of_lt hN) u y)) ∂(goeCondBlockMeasure ha hN y))
            ∂(goeExtMarginal N a K) := hstep1
      _ = ENNReal.ofReal (c_low⁻¹) *
            ∫⁻ y, (∫⁻ u, ENNReal.ofReal (sqGradNorm f (blockMerge (le_of_lt hN) u y) /
              f (blockMerge (le_of_lt hN) u y)) ∂(goeCondBlockMeasure ha hN y))
            ∂(goeExtMarginal N a K) := lintegral_const_mul _ hfish_inner_m
      _ = ENNReal.ofReal (c_low⁻¹) *
            ∫⁻ x, ENNReal.ofReal (sqGradNorm f x / f x) ∂(goeEigenvalueMeasure N) := by
          rw [← lintegral_goeEigenvalueMeasure_disintegrate ha hN hfish_m]
      _ = ENNReal.ofReal (c_low⁻¹) *
            ENNReal.ofReal (∫ x, sqGradNorm f x / f x ∂(goeEigenvalueMeasure N)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hfish_int (ae_of_all _ fun x ↦ div_nonneg (by
            rw [sqGradNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (ouEigDensity_nonneg _ _ _ _))]
      _ = ENNReal.ofReal ((∫ x, sqGradNorm f x / f x ∂(goeEigenvalueMeasure N)) / c_low) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), div_eq_inv_mul]
  have hfish_glob_nn : 0 ≤ (∫ x, sqGradNorm f x / f x ∂(goeEigenvalueMeasure N)) / c_low :=
    div_nonneg (integral_nonneg fun x ↦ div_nonneg (by
      rw [sqGradNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (ouEigDensity_nonneg _ _ _ _)) hc.le
  have hI_sq : I_tv ^ 2 ≤ (∫ x, sqGradNorm f x / f x ∂(goeEigenvalueMeasure N)) / c_low :=
    hCS.trans ((ENNReal.ofReal_le_ofReal_iff hfish_glob_nn).mp hI_sq_enn)
  have hI_le : I_tv ≤
      Real.sqrt ((∫ x, sqGradNorm f x / f x ∂(goeEigenvalueMeasure N)) / c_low) := by
    have h := Real.sqrt_le_sqrt hI_sq
    rwa [Real.sqrt_sq hI_tv_nn] at h
  have h1 := mul_le_mul_of_nonneg_left hI_le hM
  dsimp only
  linarith [herr_bound]

/-! ## Section 2: Master Local Relaxation Theorems at `t₀ = N^{-1/10}` -/

/-- **Master local relaxation theorem (`ouCoordMeasure` / `realIncreasingEigenvalues` form)**:
for every bulk margin `κ' ∈ (0, 1/2)` and parameters `(c₁, c₂, c₃, B₀, C_K, τ)`
with `0 < τ ≤ 1/1000`, there exist `N₀ : ℕ` and `C_rel > 0` such that for all `N ≥ N₀`,
at `t₀ := N^{-1/10}`, on every bulk block `[a, a + K)` with `(1/2) N^{1/4} ≤ K ≤ N^{1/4}`:
1. `(ouExtMarginal N a K t₀ μ₀).real (extRigidEvent N a K τ)ᶜ ≤ N^{-100}`;
2. For every measurable `F : (Fin K → ℝ) → ℝ` with `∀ u, |F u| ≤ M_F`:
   `|𝔼[F(λ_{a..a+K-1})] - ∫ (∫ F ∂σ_y) ∂ν_ext| ≤ M_F * C_rel * N^{-1/4}`. -/
theorem local_relaxation_ouCoord {c₁ c₂ c₃ B₀ C_K κ' τ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hB₀ : 0 < B₀)
    (hCK : 0 < C_K) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    ∃ (N₀ : ℕ) (C_rel : ℝ), 0 < C_rel ∧
      ∀ (N : ℕ), N₀ ≤ N →
        let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
        ∀ (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
          [∀ p, IsProbabilityMeasure (μ₀ p)],
          (∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) →
          (∀ s : ℝ, 0 < s → s ≤ t₀ →
            let μ_s := fun p ↦ ouFlowEntryMeasure N s p (μ₀ p)
            (∀ p, HasSubgaussianMGF id (Real.toNNReal (C_K / (N : ℝ))) (μ_s p)) ∧
            (∀ p, ∫ y, y ∂(μ_s p) = 0) ∧
            (∀ i j : Fin N, i ≠ j →
              c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_s (upperIdx i j))) ∧
            (∀ i j : Fin N, ∫ y, y ^ 2 ∂(μ_s (upperIdx i j)) ≤ c₂ / (N : ℝ)) ∧
            (∀ i : Fin N,
              |∑ j : Fin N, (∫ y, y ^ 2 ∂(μ_s (upperIdx i j))) - 1| ≤
                c₃ / (N : ℝ))) →
          ∀ (a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
            κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
            ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
            (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
            (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
            (ouExtMarginal N a K t₀ μ₀).real (extRigidEvent N a K τ)ᶜ ≤
              (N : ℝ) ^ (-(100 : ℝ)) ∧
            (∀ (F : (Fin K → ℝ) → ℝ) (M_F : ℝ),
              0 ≤ M_F → Measurable F → (∀ u, |F u| ≤ M_F) →
              |(∫ c, F (fun j ↦ realIncreasingEigenvalues (realSymOfCoord c)
                    (isHermitian_realSymOfCoord c) (blockIdx (le_of_lt hN) j))
                  ∂(ouCoordMeasure N t₀ μ₀)) -
               (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN y))
                  ∂(ouExtMarginal N a K t₀ μ₀))| ≤
                M_F * C_rel * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨N_dec, hN_dec⟩ :=
    local_entropy_and_fisher_decay hc₁ hc₂ hc₃ hB₀ hCK hτ_pos hτ_le
  obtain ⟨N_cvx, hN_cvx⟩ := condBlockPotential_stronglyConvex_of_extRigid hκ' hτ_pos hτ_le
  set c_cvx : ℝ := blockConvexConst κ'
  have hc_cvx_pos : 0 < c_cvx := blockConvexConst_pos hκ'.1
  set C_rel : ℝ := Real.sqrt (8 / c_cvx) + 2
  have hC_rel_pos : 0 < C_rel := by dsimp only [C_rel]; positivity
  refine ⟨max 1 (max N_dec N_cvx), C_rel, hC_rel_pos,
    fun N hN0 μ₀ _ hbd hsub a K ha hN ha_lo hR_hi hK_lo hK_hi ↦ ?_⟩
  let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN0
  have hN_dec_le : N_dec ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hN_cvx_le : N_cvx ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN0)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hN_pos _
  obtain ⟨_, _, ⟨_, hfish_le⟩, htail_full⟩ := hN_dec N hN_dec_le μ₀ hbd hsub
  have htail_ext : (ouExtMarginal N a K t₀ μ₀).real (extRigidEvent N a K τ)ᶜ ≤
      (N : ℝ) ^ (-(100 : ℝ)) :=
    (ouExtMarginal_extRigidEvent_compl_le t₀ τ μ₀).trans htail_full
  refine ⟨htail_ext, fun F M_F hM hF_m hF_bd ↦ ?_⟩
  set c_low : ℝ := c_cvx * (N : ℝ) ^ (7 / 4 : ℝ)
  have hc_low_pos : 0 < c_low := by positivity
  have hconv : ∀ y ∈ extRigidEvent N a K τ, ∃ c_y : ℝ, c_low ≤ c_y ∧
      IsStronglyConvexOn
        (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
        (condBlockPotential (le_of_lt hN) y) c_y :=
    fun y hy ↦ hN_cvx N a K hN_cvx_le ha hN ha_lo hR_hi hK_lo hK_hi y hy
  have hrel := local_relaxation_error_le ha hN ht₀_pos hc_low_pos hM μ₀ hbd hconv hF_m hF_bd
  let eig : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → Fin N → ℝ :=
    fun c ↦ realIncreasingEigenvalues (realSymOfCoord c) (isHermitian_realSymOfCoord c)
  have hm_eig : Measurable eig := (continuous_realIncreasingEigenvalues N).measurable
  have hFb_m : Measurable (fun x : Fin N → ℝ ↦ F (fun j ↦ x (blockIdx (le_of_lt hN) j))) :=
    hF_m.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
  have hint_eq : ∫ x, F (fun j ↦ x (blockIdx (le_of_lt hN) j))
        ∂((ouCoordMeasure N t₀ μ₀).map eig) =
      ∫ c, F (fun j ↦ eig c (blockIdx (le_of_lt hN) j)) ∂(ouCoordMeasure N t₀ μ₀) :=
    integral_map hm_eig.aemeasurable hFb_m.aestronglyMeasurable
  dsimp only at hrel
  have hint_eq' : ∫ x, F (fun j ↦ x (blockIdx (le_of_lt hN) j))
        ∂((ouCoordMeasure N t₀ μ₀).map
          (fun c ↦ realIncreasingEigenvalues (realSymOfCoord c)
            (isHermitian_realSymOfCoord c))) =
      ∫ c, F (fun j ↦ eig c (blockIdx (le_of_lt hN) j))
        ∂(ouCoordMeasure N t₀ μ₀) := hint_eq
  rw [hint_eq'] at hrel
  have hfish_div :
      (∫ x, sqGradNorm (ouEigDensity N t₀ μ₀) x / ouEigDensity N t₀ μ₀ x
          ∂(goeEigenvalueMeasure N)) / c_low ≤
        (8 / c_cvx) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hpow_le : (N : ℝ) ^ (121 / 100 + 9 * τ) / (N : ℝ) ^ (7 / 4 : ℝ) ≤
        (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_sub hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc (∫ x, sqGradNorm (ouEigDensity N t₀ μ₀) x / ouEigDensity N t₀ μ₀ x
            ∂(goeEigenvalueMeasure N)) / c_low
        ≤ (8 * (N : ℝ) ^ (121 / 100 + 9 * τ)) / (c_cvx * (N : ℝ) ^ (7 / 4 : ℝ)) :=
          div_le_div_of_nonneg_right hfish_le hc_low_pos.le
      _ = (8 / c_cvx) * ((N : ℝ) ^ (121 / 100 + 9 * τ) / (N : ℝ) ^ (7 / 4 : ℝ)) := by ring
      _ ≤ (8 / c_cvx) * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hsqrt_le :
      Real.sqrt ((∫ x, sqGradNorm (ouEigDensity N t₀ μ₀) x / ouEigDensity N t₀ μ₀ x
          ∂(goeEigenvalueMeasure N)) / c_low) ≤
        Real.sqrt (8 / c_cvx) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc Real.sqrt _
        ≤ Real.sqrt ((8 / c_cvx) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := Real.sqrt_le_sqrt hfish_div
      _ = Real.sqrt (8 / c_cvx) * Real.sqrt ((N : ℝ) ^ (-(1 / 2 : ℝ))) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (8 / c_cvx) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
          congr 1; norm_num
  have htail_pow : (N : ℝ) ^ (-(100 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  calc |(∫ c, F (fun j ↦ eig c (blockIdx (le_of_lt hN) j)) ∂(ouCoordMeasure N t₀ μ₀)) -
        (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN y)) ∂(ouExtMarginal N a K t₀ μ₀))|
      ≤ M_F * Real.sqrt _ +
          2 * M_F * (ouExtMarginal N a K t₀ μ₀).real (extRigidEvent N a K τ)ᶜ := hrel
    _ ≤ M_F * (Real.sqrt (8 / c_cvx) * (N : ℝ) ^ (-(1 / 4 : ℝ))) +
          2 * M_F * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsqrt_le hM)
          (mul_le_mul_of_nonneg_left (htail_ext.trans htail_pow) (by positivity))
    _ = M_F * C_rel * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by dsimp only [C_rel]; ring

/-- **Master local relaxation theorem (`Measure.pi (ouFlowEntryMeasure)` / `eigenvalues₀` form)**,
directly pluggable into the bulk gap universality proof alongside `GapComparison`. -/
theorem local_relaxation_ouEntry {c₁ c₂ c₃ B₀ C_K κ' τ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hB₀ : 0 < B₀)
    (hCK : 0 < C_K) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    ∃ (N₀ : ℕ) (C_rel : ℝ), 0 < C_rel ∧
      ∀ (N : ℕ), N₀ ≤ N →
        let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
        ∀ (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
          [∀ p, IsProbabilityMeasure (μ₀ p)],
          (∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) →
          (∀ s : ℝ, 0 < s → s ≤ t₀ →
            let μ_s := fun p ↦ ouFlowEntryMeasure N s p (μ₀ p)
            (∀ p, HasSubgaussianMGF id (Real.toNNReal (C_K / (N : ℝ))) (μ_s p)) ∧
            (∀ p, ∫ y, y ∂(μ_s p) = 0) ∧
            (∀ i j : Fin N, i ≠ j →
              c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_s (upperIdx i j))) ∧
            (∀ i j : Fin N, ∫ y, y ^ 2 ∂(μ_s (upperIdx i j)) ≤ c₂ / (N : ℝ)) ∧
            (∀ i : Fin N,
              |∑ j : Fin N, (∫ y, y ^ 2 ∂(μ_s (upperIdx i j))) - 1| ≤
                c₃ / (N : ℝ))) →
          ∀ (a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
            κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
            ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
            (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
            (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
            (ouExtMarginal N a K t₀ μ₀).real (extRigidEvent N a K τ)ᶜ ≤
              (N : ℝ) ^ (-(100 : ℝ)) ∧
            (∀ (F : (Fin K → ℝ) → ℝ) (M_F : ℝ),
              0 ≤ M_F → Measurable F → (∀ u, |F u| ≤ M_F) →
              |(∫ x, F (fun j ↦ (isHermitian_symMatrixOfUpper x).eigenvalues₀
                    ((blockIdx (le_of_lt hN) j).rev.cast (Fintype.card_fin N).symm))
                  ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p))) -
               (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN y))
                  ∂(ouExtMarginal N a K t₀ μ₀))| ≤
                M_F * C_rel * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨N₀, C_rel, hC_pos, hmain⟩ :=
    local_relaxation_ouCoord hc₁ hc₂ hc₃ hB₀ hCK hκ' hτ_pos hτ_le
  refine ⟨N₀, C_rel, hC_pos,
    fun N hN0 μ₀ _ hbd hsub a K ha hN ha_lo hR_hi hK_lo hK_hi ↦ ?_⟩
  let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  obtain ⟨htail, hrel⟩ := hmain N hN0 μ₀ hbd hsub a K ha hN ha_lo hR_hi hK_lo hK_hi
  refine ⟨htail, fun F M_F hM hF_m hF_bd ↦ ?_⟩
  have heq_int :
      ∫ x, F (fun j ↦ (isHermitian_symMatrixOfUpper x).eigenvalues₀
            ((blockIdx (le_of_lt hN) j).rev.cast (Fintype.card_fin N).symm))
          ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)) =
        ∫ c, F (fun j ↦ realIncreasingEigenvalues (realSymOfCoord c)
            (isHermitian_realSymOfCoord c) (blockIdx (le_of_lt hN) j))
          ∂(ouCoordMeasure N t₀ μ₀) := by
    let g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ :=
      fun c ↦ F (fun j ↦ realIncreasingEigenvalues (realSymOfCoord c)
        (isHermitian_realSymOfCoord c) (blockIdx (le_of_lt hN) j))
    have hg_m : Measurable g :=
      hF_m.comp (measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply _).comp (continuous_realIncreasingEigenvalues N).measurable)
    have hcomp : ∀ x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ,
        F (fun j ↦ (isHermitian_symMatrixOfUpper x).eigenvalues₀
            ((blockIdx (le_of_lt hN) j).rev.cast (Fintype.card_fin N).symm)) =
          g (upperEquivSymCoord N x) := fun x ↦ by
      dsimp only [g]
      congr 1; funext j
      have hmat := symMatrixOfUpper_eq_map_realSymOfCoord x
      have hEq := realIncreasingEigenvalues_eq_complex
        (realSymOfCoord (upperEquivSymCoord N x)) (isHermitian_realSymOfCoord _)
        (by rw [← hmat]; exact isHermitian_symMatrixOfUpper x) (blockIdx (le_of_lt hN) j)
      rw [hEq]; congr 1
    rw [ouCoordMeasure_def, integral_map (upperEquivSymCoord N).measurable.aemeasurable
      hg_m.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hcomp)
  rw [heq_int]
  exact hrel F M_F hM hF_m hF_bd

end ProbabilityTheory
