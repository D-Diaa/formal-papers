/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.GapComparison
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Probability.RandomMatrixUniversality.BGG.FixedEnergyComparison
import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalRelaxation
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Proof of Bourgade--Erdős--Yau Fixed-Index Bulk Gap Universality (`β = 1`)

Assembles the three pillars of the Bourgade--Erdős--Yau--Yin universality proof for real symmetric
asymptotic generalized Wigner matrices (`β = 1`, GOE):

1. **Four-moment / short-time OU matching** (`GapComparison.exists_ou_matched_gap_comparison`):
   replaces `H` by a matched matrix Ornstein--Uhlenbeck flow `H_{t₀}` at `t₀ = N^{-1/10}` within
   `O(N^{-4 τ})` (`τ = 1 / 1000`, so `4 τ = 1 / 250`).
2. **Local relaxation to conditional block equilibrium**
   (`LocalRelaxation.local_relaxation_ouEntry`): replaces the bulk `K`-particle block
   (`K = ⌊N^{1/4}⌋`) under `H_{t₀}` by its mixture of conditional GOE block Gibbs measures `σ_y`
   over `ouExtMarginal N a K t₀ μ₀`, within `O(N^{-1/4})` plus an exterior rigidity tail
   `≤ N^{-100}`.
3. **Fixed-energy block comparison** (`FixedEnergyComparison.fixed_energy_block_comparison`):
   compares both `ouExtMarginal` and `goeExtMarginal` mixtures of `σ_y` against a single rigid
   anchor `y₀ ∈ extRigidEvent N a K τ` within `O(N^{-1/25})`, avoiding product-measure Fubini.

Exports `bourgade_erdos_yau_bulk_gap_observable_goe`, expressed in terms of
`LindebergSwap.bulkGapObservable` so `BulkGapUniversality` can discharge
`bourgade_erdos_yau_bulk_gap_universality_goe` without circular imports.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

private lemma stdSemicircleDensity_le_one (x : ℝ) : stdSemicircleDensity x ≤ 1 := by
  rw [stdSemicircleDensity_def]
  have hsq : Real.sqrt (4 - x ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2)
      ≤ (2 * Real.pi)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / Real.pi := by field_simp
    _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)

private lemma abs_integral_le_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  by_cases hint : Integrable f μ
  · calc |∫ x, f x ∂μ|
        ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂μ := integral_mono hint.abs (integrable_const M) hf
      _ = M := by simp
  · rw [integral_undef hint, abs_zero]; exact hM

private lemma hermitianPart_isHermitian {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ((1 / 2 : ℂ) • (M + Mᴴ)).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    star_mul', star_add, star_star]
  rw [show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp]
  ring

private lemma hermitianPart_eq_self {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) : (1 / 2 : ℂ) • (M + Mᴴ) = M := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, hM.eq, smul_eq_mul]
  ring

private lemma continuous_hermitianPart (N : ℕ) :
    Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦
      (⟨(1 / 2 : ℂ) • (M + Mᴴ), hermitianPart_isHermitian M⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) := by
  refine Continuous.subtype_mk
    ((continuous_const (y := (1 / 2 : ℂ))).smul (continuous_id.add ?_)) _
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  have heq : (fun M : Matrix (Fin N) (Fin N) ℂ ↦ Mᴴ a b) = fun M ↦ star (M b a) := by
    funext M; rfl
  rw [heq]
  exact continuous_star.comp ((continuous_apply a).comp (continuous_apply b))

private lemma bulkGapObservable_eq_blockGapFn {N a K m : ℕ} (hN : a + K < N)
    (O : (Fin m → ℝ) → ℝ) (i : Fin N) (him : i.val + 1 + m ≤ N)
    (j₀ : Fin K) (hj₀ : j₀.val + m < K) (hij : a + j₀.val = i.val)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    bulkGapObservable O i him ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ =
      blockGapFn O ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev))
        j₀ hj₀ (fun j : Fin K ↦ (isHermitian_symMatrixOfUpper x).eigenvalues₀
          ((blockIdx (le_of_lt hN) j).rev.cast (Fintype.card_fin N).symm)) := by
  rw [bulkGapObservable_def, blockGapFn_def]
  congr 1
  funext q
  rw [blockGapTuple_def]
  have h1 : blockIdx (le_of_lt hN) j₀ = i := by
    apply Fin.ext
    rw [blockIdx_def]
    exact hij
  have h2 : blockIdx (le_of_lt hN) ⟨j₀.val + (q.val + 1), by omega⟩ =
      ⟨i.val + (q.val + 1), by omega⟩ := by
    apply Fin.ext
    rw [blockIdx_def]
    dsimp only
    omega
  rw [h1, h2]

private lemma integrable_condBlockExpect {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {ν : Measure (BlockExt N a K → ℝ)} [IsProbabilityMeasure ν]
    (hae : ∀ᵐ y ∂ν, y ∈ extWeylChamber N a K)
    {F : (Fin K → ℝ) → ℝ} {M_F : ℝ} (hM : 0 ≤ M_F) (hF_m : Measurable F)
    (hF_bd : ∀ u, |F u| ≤ M_F) :
    Integrable (fun y ↦ ∫ u, F u ∂(goeCondBlockMeasure ha hN y)) ν ∧
      (∀ᵐ y ∂ν, |∫ u, F u ∂(goeCondBlockMeasure ha hN y)| ≤ M_F) := by
  let G : (Fin K → ℝ) → ℝ := fun u ↦ F u + M_F
  have hG_m : Measurable G := hF_m.add measurable_const
  have hG_nn : ∀ u, 0 ≤ G u := fun u ↦ by linarith [(abs_le.mp (hF_bd u)).1]
  let h_meas : (BlockExt N a K → ℝ) → ℝ := fun y ↦
    (∫⁻ u, ENNReal.ofReal (G u) ∂(goeCondBlockMeasure ha hN y)).toReal - M_F
  have hm_h : Measurable h_meas := by
    have hprod_m : Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
        ENNReal.ofReal (G p.1)) :=
      ENNReal.measurable_ofReal.comp (hG_m.comp measurable_fst)
    exact (measurable_lintegral_goeCondBlock ha hN hprod_m).ennreal_toReal.sub measurable_const
  have hae_eq : (fun y ↦ ∫ u, F u ∂(goeCondBlockMeasure ha hN y)) =ᵐ[ν] h_meas := by
    filter_upwards [hae] with y hy
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hF_int : Integrable F (goeCondBlockMeasure ha hN y) :=
      (integrable_const M_F).mono' hF_m.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hF_bd u)
    have hG_int : Integrable G (goeCondBlockMeasure ha hN y) :=
      hF_int.add (integrable_const M_F)
    have hl : ∫⁻ u, ENNReal.ofReal (G u) ∂(goeCondBlockMeasure ha hN y) =
        ENNReal.ofReal (∫ u, G u ∂(goeCondBlockMeasure ha hN y)) :=
      (ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nn)).symm
    have hG_int_nn : 0 ≤ ∫ u, G u ∂(goeCondBlockMeasure ha hN y) :=
      integral_nonneg hG_nn
    have hadd : ∫ u, G u ∂(goeCondBlockMeasure ha hN y) =
        (∫ u, F u ∂(goeCondBlockMeasure ha hN y)) + M_F := by
      dsimp only [G]
      rw [integral_add hF_int (integrable_const M_F), integral_const, probReal_univ, one_smul]
    dsimp only [h_meas]
    rw [hl, ENNReal.toReal_ofReal hG_int_nn, hadd, add_sub_cancel_right]
  have hae_bd : ∀ᵐ y ∂ν, |∫ u, F u ∂(goeCondBlockMeasure ha hN y)| ≤ M_F := by
    filter_upwards [hae] with y hy
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    exact abs_integral_le_of_bdd hM hF_bd
  refine ⟨?_, hae_bd⟩
  have hnorm_ae : ∀ᵐ y ∂ν, ‖∫ u, F u ∂(goeCondBlockMeasure ha hN y)‖ ≤ M_F := by
    filter_upwards [hae_bd] with y hy
    rwa [Real.norm_eq_abs]
  exact (integrable_const M_F).mono'
    (hm_h.aestronglyMeasurable.congr hae_eq.symm) hnorm_ae

private lemma bochner_disintegrate_goe_bdd {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {F : (Fin K → ℝ) → ℝ} {M_F : ℝ} (hM : 0 ≤ M_F) (hF_m : Measurable F)
    (hF_bd : ∀ u, |F u| ≤ M_F) :
    ∫ x, F (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂(goeEigenvalueMeasure N) =
      ∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN y)) ∂(goeExtMarginal N a K) := by
  have hN1 : 1 ≤ N := by omega
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN1
  have _ : IsProbabilityMeasure (goeExtMarginal N a K) :=
    isProbabilityMeasure_goeExtMarginal hN1
  let G : (Fin K → ℝ) → ℝ := fun u ↦ F u + M_F
  have hG_m : Measurable G := hF_m.add measurable_const
  have hG_nn : ∀ u, 0 ≤ G u := fun u ↦ by linarith [(abs_le.mp (hF_bd u)).1]
  have hG_bd : ∀ u, |G u| ≤ 2 * M_F := fun u ↦ by
    rw [abs_of_nonneg (hG_nn u)]; linarith [(abs_le.mp (hF_bd u)).2]
  have hblk_m : Measurable (fun x : Fin N → ℝ ↦ fun j : Fin K ↦ x (blockIdx (le_of_lt hN) j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  have hFb_int : Integrable (fun x : Fin N → ℝ ↦
      F (fun j ↦ x (blockIdx (le_of_lt hN) j))) (goeEigenvalueMeasure N) :=
    (integrable_const M_F).mono' (hF_m.comp hblk_m).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
  have hGb_int : Integrable (fun x : Fin N → ℝ ↦
      G (fun j ↦ x (blockIdx (le_of_lt hN) j))) (goeEigenvalueMeasure N) :=
    hFb_int.add (integrable_const M_F)
  have hG_lhs : ENNReal.ofReal (∫ x, G (fun j ↦ x (blockIdx (le_of_lt hN) j))
        ∂(goeEigenvalueMeasure N)) =
      ∫⁻ x, ENNReal.ofReal (G (fun j ↦ x (blockIdx (le_of_lt hN) j)))
        ∂(goeEigenvalueMeasure N) :=
    ofReal_integral_eq_lintegral_ofReal hGb_int (ae_of_all _ fun _ ↦ hG_nn _)
  have hdis := lintegral_goeEigenvalueMeasure_disintegrate ha hN
    (F := fun x : Fin N → ℝ ↦ ENNReal.ofReal (G (fun j ↦ x (blockIdx (le_of_lt hN) j))))
    (ENNReal.measurable_ofReal.comp (hG_m.comp hblk_m))
  have hdis' : ∫⁻ y, (∫⁻ u, ENNReal.ofReal
        (G (fun j ↦ blockMerge (le_of_lt hN) u y (blockIdx (le_of_lt hN) j)))
        ∂(goeCondBlockMeasure ha hN y)) ∂(goeExtMarginal N a K) =
      ∫⁻ y, ENNReal.ofReal (∫ u, G u ∂(goeCondBlockMeasure ha hN y))
        ∂(goeExtMarginal N a K) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_extWeylChamber_goeExtMarginal ha hN] with y hy
    have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy
    have hG_int_y : Integrable G (goeCondBlockMeasure ha hN y) :=
      (integrable_const (2 * M_F)).mono' hG_m.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hG_bd u)
    have hbm : (fun u : Fin K → ℝ ↦ ENNReal.ofReal
        (G (fun j ↦ blockMerge (le_of_lt hN) u y (blockIdx (le_of_lt hN) j)))) =
        fun u ↦ ENNReal.ofReal (G u) := by
      funext u; congr 2; funext j; exact blockMerge_blockIdx (le_of_lt hN) u y j
    rw [hbm, ← ofReal_integral_eq_lintegral_ofReal hG_int_y (ae_of_all _ hG_nn)]
  have hF_ext_int := (integrable_condBlockExpect ha hN
    (ae_extWeylChamber_goeExtMarginal ha hN) hM hF_m hF_bd).1
  have hG_ext_int := (integrable_condBlockExpect ha hN
    (ae_extWeylChamber_goeExtMarginal ha hN) (by linarith) hG_m hG_bd).1
  have hG_ext_nn : ∀ᵐ y ∂(goeExtMarginal N a K), 0 ≤ ∫ u, G u ∂(goeCondBlockMeasure ha hN y) :=
    ae_of_all _ fun _ ↦ integral_nonneg hG_nn
  have hG_rhs : ENNReal.ofReal (∫ y, (∫ u, G u ∂(goeCondBlockMeasure ha hN y))
        ∂(goeExtMarginal N a K)) =
      ∫⁻ y, ENNReal.ofReal (∫ u, G u ∂(goeCondBlockMeasure ha hN y))
        ∂(goeExtMarginal N a K) :=
    ofReal_integral_eq_lintegral_ofReal hG_ext_int hG_ext_nn
  have hG_eq : ∫ x, G (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂(goeEigenvalueMeasure N) =
      ∫ y, (∫ u, G u ∂(goeCondBlockMeasure ha hN y)) ∂(goeExtMarginal N a K) := by
    have hof : ENNReal.ofReal (∫ x, G (fun j ↦ x (blockIdx (le_of_lt hN) j))
          ∂(goeEigenvalueMeasure N)) =
        ENNReal.ofReal (∫ y, (∫ u, G u ∂(goeCondBlockMeasure ha hN y))
          ∂(goeExtMarginal N a K)) := by
      rw [hG_lhs, hdis, hdis', ← hG_rhs]
    have h1_nn : 0 ≤ ∫ x, G (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂(goeEigenvalueMeasure N) :=
      integral_nonneg fun _ ↦ hG_nn _
    have h2_nn : 0 ≤ ∫ y, (∫ u, G u ∂(goeCondBlockMeasure ha hN y)) ∂(goeExtMarginal N a K) :=
      integral_nonneg_of_ae hG_ext_nn
    exact (ENNReal.ofReal_eq_ofReal_iff h1_nn h2_nn).mp hof
  have hlhs_shift : ∫ x, G (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂(goeEigenvalueMeasure N) =
      (∫ x, F (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂(goeEigenvalueMeasure N)) + M_F := by
    dsimp only [G]
    rw [integral_add hFb_int (integrable_const M_F), integral_const, probReal_univ, one_smul]
  have hrhs_shift : ∫ y, (∫ u, G u ∂(goeCondBlockMeasure ha hN y)) ∂(goeExtMarginal N a K) =
      (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha hN y)) ∂(goeExtMarginal N a K)) + M_F := by
    have hae_add : (fun y ↦ ∫ u, G u ∂(goeCondBlockMeasure ha hN y)) =ᵐ[goeExtMarginal N a K]
        fun y ↦ (∫ u, F u ∂(goeCondBlockMeasure ha hN y)) + M_F := by
      filter_upwards [ae_extWeylChamber_goeExtMarginal ha hN] with y hy
      have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
        isProbabilityMeasure_goeCondBlockMeasure ha hN hy
      have hF_int_y : Integrable F (goeCondBlockMeasure ha hN y) :=
        (integrable_const M_F).mono' hF_m.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hF_bd u)
      dsimp only [G]
      rw [integral_add hF_int_y (integrable_const M_F), integral_const, probReal_univ, one_smul]
    rw [integral_congr_ae hae_add, integral_add hF_ext_int (integrable_const M_F),
      integral_const, probReal_univ, one_smul]
  linarith

private lemma integral_goe_eq_disintegrated {N a K m : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {O : (Fin m → ℝ) → ℝ} (hO : Continuous O) {M_O : ℝ} (hMO : 0 ≤ M_O)
    (hO_bd : ∀ x, |O x| ≤ M_O) (i : Fin N) (him : i.val + 1 + m ≤ N)
    (j₀ : Fin K) (hj₀ : j₀.val + m < K) (hij : a + j₀.val = i.val) :
    ∫ g, bulkGapObservable O i him
        ⟨gaussianEnsemble 1 N g, isHermitian_gaussianEnsemble 1 N g⟩
        ∂(gaussianMatrixMeasure N) =
      ∫ y, (∫ u, blockGapFn O
          ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev)) j₀ hj₀ u
          ∂(goeCondBlockMeasure ha hN y))
        ∂(goeExtMarginal N a K) := by
  have hN1 : 1 ≤ N := by omega
  let f : Matrix (Fin N) (Fin N) ℂ → ℝ := fun M ↦
    bulkGapObservable O i him ⟨(1 / 2 : ℂ) • (M + Mᴴ), hermitianPart_isHermitian M⟩
  have hf_cont : Continuous f :=
    (continuous_bulkGapObservable hO i him).comp (continuous_hermitianPart N)
  have hf_eq_herm : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian),
      f M = bulkGapObservable O i him ⟨M, hM⟩ := fun M hM ↦ by
    dsimp only [f]
    congr 1
    exact Subtype.ext (hermitianPart_eq_self hM)
  have hstep1 : ∫ g, bulkGapObservable O i him
        ⟨gaussianEnsemble 1 N g, isHermitian_gaussianEnsemble 1 N g⟩
        ∂(gaussianMatrixMeasure N) =
      ∫ g, f (gaussianEnsemble 1 N g) ∂(gaussianMatrixMeasure N) :=
    integral_congr_ae (ae_of_all _ fun g ↦
      (hf_eq_herm _ (isHermitian_gaussianEnsemble 1 N g)).symm)
  have hstep2 : ∫ g, f (gaussianEnsemble 1 N g) ∂(gaussianMatrixMeasure N) =
      ∫ x, f (symMatrixOfUpper x) ∂(Measure.pi (goeEntryMeasure N)) :=
    integral_gaussianEnsemble_one_eq_pi hN1 hf_cont.stronglyMeasurable
  let α : ℝ := (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev)
  let F : (Fin K → ℝ) → ℝ := blockGapFn O α j₀ hj₀
  have hF_m : Measurable F := (continuous_blockGapFn hO α j₀ hj₀).measurable
  have hF_bd : ∀ u, |F u| ≤ M_O := fun u ↦ by
    dsimp only [F]; rw [blockGapFn_def]; exact hO_bd _
  let ev : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → Fin N → ℝ := fun u k ↦
    (isHermitian_symMatrixOfUpper u).eigenvalues₀ (k.rev.cast (Fintype.card_fin N).symm)
  have hev_cont : Continuous ev :=
    continuous_pi fun k ↦ (continuous_apply _).comp
      (Matrix.continuous_eigenvalues₀.comp
        (Continuous.subtype_mk (continuous_symMatrixOfUpper N) isHermitian_symMatrixOfUpper))
  have hstep3 : ∫ x, f (symMatrixOfUpper x) ∂(Measure.pi (goeEntryMeasure N)) =
      ∫ x, F (fun j ↦ ev x (blockIdx (le_of_lt hN) j)) ∂(Measure.pi (goeEntryMeasure N)) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hf_eq_herm _ (isHermitian_symMatrixOfUpper x)]
    exact bulkGapObservable_eq_blockGapFn hN O i him j₀ hj₀ hij x
  have hFb_m : Measurable (fun x : Fin N → ℝ ↦ F (fun j ↦ x (blockIdx (le_of_lt hN) j))) :=
    hF_m.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
  have hstep4 : ∫ x, F (fun j ↦ ev x (blockIdx (le_of_lt hN) j))
        ∂(Measure.pi (goeEntryMeasure N)) =
      ∫ x, F (fun j ↦ x (blockIdx (le_of_lt hN) j)) ∂(goeEigenvalueMeasure N) := by
    rw [← map_complexIncreasingEigenvalues_goeEntry hN1,
      integral_map hev_cont.measurable.aemeasurable hFb_m.aestronglyMeasurable]
  rw [hstep1, hstep2, hstep3, hstep4]
  exact bochner_disintegrate_goe_bdd ha hN hMO hF_m hF_bd

private lemma abs_integral_sub_anchor_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {E : Set Y} (hE : MeasurableSet E)
    {h : Y → ℝ} {y₀ : Y} {M ε : ℝ} (hε : 0 ≤ ε)
    (hint : Integrable h ν) (hbd : ∀ᵐ y ∂ν, |h y| ≤ M) (hbd0 : |h y₀| ≤ M)
    (hcmp : ∀ y ∈ E, |h y - h y₀| ≤ ε) :
    |(∫ y, h y ∂ν) - h y₀| ≤ ε + 2 * M * ν.real Eᶜ := by
  have heq : (∫ y, h y ∂ν) - h y₀ = ∫ y, (h y - h y₀) ∂ν := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [heq]
  have hind_int : Integrable (Eᶜ.indicator (fun _ : Y ↦ 2 * M)) ν :=
    (integrable_const (2 * M)).indicator hE.compl
  have hmaj : ∀ᵐ y ∂ν, |h y - h y₀| ≤ ε + Eᶜ.indicator (fun _ : Y ↦ 2 * M) y := by
    filter_upwards [hbd] with y hy
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyE), add_zero]
      exact hcmp y hyE
    · rw [Set.indicator_of_mem hyE]
      have hsub := abs_sub (h y) (h y₀)
      linarith
  calc |∫ y, (h y - h y₀) ∂ν|
      ≤ ∫ y, |h y - h y₀| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ y, (ε + Eᶜ.indicator (fun _ : Y ↦ 2 * M) y) ∂ν :=
        integral_mono_ae (hint.sub (integrable_const _)).abs ((integrable_const ε).add hind_int)
          hmaj
    _ = (∫ _, ε ∂ν) + ∫ y, Eᶜ.indicator (fun _ : Y ↦ 2 * M) y ∂ν :=
        integral_add (integrable_const ε) hind_int
    _ = ε + 2 * M * ν.real Eᶜ := by
        rw [integral_const, probReal_univ, one_smul, integral_indicator hE.compl,
          setIntegral_const, smul_eq_mul, mul_comm (ν.real Eᶜ)]

private lemma block_geom_params {κ' : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (m N : ℕ)
    (hN_ge : max ((2 * (4 * m + 8)) ^ 4) ((Nat.ceil (6 / κ') + 1) ^ 2) ≤ N)
    (i : Fin N) (hi_lo : κ' * (N : ℝ) ≤ (i.val + 1 : ℝ))
    (hi_hi : (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ)) :
    let K : ℕ := Nat.floor ((N : ℝ) ^ (1 / 4 : ℝ))
    let a : ℕ := i.val - K / 2
    1 ≤ a ∧ a + K < N ∧
      (κ' / 2) * (N : ℝ) ≤ (a : ℝ) + 1 ∧
      ((a + K : ℕ) : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) ∧
      (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) ∧
      (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
      K / 2 < K ∧ K / 2 + m < K ∧
      (K : ℝ) / 4 ≤ ((K / 2 : ℕ) : ℝ) ∧
      ((K / 2 + m : ℕ) : ℝ) ≤ 3 * (K : ℝ) / 4 ∧
      a + K / 2 = i.val := by
  intro K a
  have hM_le : (2 * (4 * m + 8)) ^ 4 ≤ N := (le_max_left _ _).trans hN_ge
  have hS_le : (Nat.ceil (6 / κ') + 1) ^ 2 ≤ N := (le_max_right _ _).trans hN_ge
  have hN1 : 1 ≤ N := by
    have : 1 ≤ (2 * (4 * m + 8)) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hκ_pos : 0 < κ' := hκ'.1
  have hpow4 : ((2 * (4 * m + 8) : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hr : (((2 * (4 * m + 8) : ℕ) : ℝ) ^ (4 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hM_le
    have h1 := Real.rpow_le_rpow (by positivity) hr (by positivity : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    push_cast
    linarith
  have hN4_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have : (2 : ℝ) ≤ ((2 * (4 * m + 8) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * (4 * m + 8))
    linarith
  have hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hK_lo_sub : (N : ℝ) ^ (1 / 4 : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hK_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) := by linarith
  have hK_ge_nat : 4 * m + 8 ≤ K := by
    have hr : ((4 * m + 8 : ℕ) : ℝ) ≤ (K : ℝ) := by
      have : ((2 * (4 * m + 8) : ℕ) : ℝ) = 2 * ((4 * m + 8 : ℕ) : ℝ) := by push_cast; ring
      linarith
    exact_mod_cast hr
  have hsqrt_ge : 6 / κ' ≤ Real.sqrt (N : ℝ) := by
    have hceil : 6 / κ' ≤ ((Nat.ceil (6 / κ') + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (6 / κ')]
    have hsq : (((Nat.ceil (6 / κ') + 1 : ℕ) : ℝ) ^ 2) ≤ (N : ℝ) := by exact_mod_cast hS_le
    have hsq' : ((Nat.ceil (6 / κ') + 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((Nat.ceil (6 / κ') + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hsq
    exact hceil.trans hsq'
  have hN4_le_sqrt : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_ge1
  have hK_add2_le : (K : ℝ) + 2 ≤ (κ' / 2) * (N : ℝ) := by
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    calc (K : ℝ) + 2
        ≤ Real.sqrt (N : ℝ) + 2 * Real.sqrt (N : ℝ) := by linarith
      _ = (κ' / 2) * (6 / κ') * Real.sqrt (N : ℝ) := by field_simp; ring
      _ ≤ (κ' / 2) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
          gcongr
      _ = (κ' / 2) * (N : ℝ) := by rw [mul_assoc, hsqN]
  have hj0_le_K : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.div_le_self K 2
  have hji_nat : K / 2 + 1 ≤ i.val := by
    have hκN : 2 ≤ (κ' / 2) * (N : ℝ) := by
      have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith
    have hr : ((K / 2 + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  have ha_ge1 : 1 ≤ a := by dsimp only [a]; omega
  have ha_add_j0 : a + K / 2 = i.val := by dsimp only [a]; omega
  have ha_lo : (κ' / 2) * (N : ℝ) ≤ (a : ℝ) + 1 := by
    have hcast : (a : ℝ) + ((K / 2 : ℕ) : ℝ) = (i.val : ℝ) := by exact_mod_cast ha_add_j0
    linarith
  have haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
    have hcast1 : (a : ℝ) + ((K / 2 : ℕ) : ℝ) = (i.val : ℝ) := by exact_mod_cast ha_add_j0
    have hcast2 : ((a + K : ℕ) : ℝ) = (a : ℝ) + (K : ℝ) := Nat.cast_add a K
    have hj_nn : (0 : ℝ) ≤ ((K / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have haK_lt_N : a + K < N := by
    have hr : ((a + K : ℕ) : ℝ) < (N : ℝ) := by
      have : (0 : ℝ) < (κ' / 2) * (N : ℝ) := by positivity
      linarith
    exact_mod_cast hr
  have hj0_lt : K / 2 < K := by omega
  have hj0_m_lt : K / 2 + m < K := by omega
  have hj0_lo : (K : ℝ) / 4 ≤ ((K / 2 : ℕ) : ℝ) := by
    have hnat : K ≤ 4 * (K / 2) := by omega
    have hr : (K : ℝ) ≤ 4 * ((K / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hj0_hi : ((K / 2 + m : ℕ) : ℝ) ≤ 3 * (K : ℝ) / 4 := by
    have hnat : 4 * (K / 2 + m) ≤ 3 * K := by omega
    have hr : 4 * ((K / 2 + m : ℕ) : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast hnat
    linarith
  exact ⟨ha_ge1, haK_lt_N, ha_lo, haK_hi, hK_lo, hK_hi, hj0_lt, hj0_m_lt,
    hj0_lo, hj0_hi, ha_add_j0⟩

/-- **Bourgade--Erdős--Yau fixed-index bulk gap universality (`β = 1`, `bulkGapObservable` form)**:
parameter-uniform `O(N^{-c})` comparison of rescaled bulk `m`-gap expectations against `GOE(N)`
across all real symmetric asymptotic generalized Wigner ensembles sharing `(c₁, c₂, c₃, μ)`. -/
theorem bourgade_erdos_yau_bulk_gap_observable_goe.{u}
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (μ : ℕ → ℝ) (hμ : ∀ p, 1 ≤ p → 0 < μ p)
    (κ' : ℝ) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (m : ℕ) (_hm : 1 ≤ m)
    (O : (Fin m → ℝ) → ℝ) (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
        (∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N)) →
        HasUniformMoments H P μ →
        ∀ (N : ℕ) (hN : 1 ≤ N) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) →
          (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          (him : i.val + 1 + m ≤ N) →
          |(∫ s, bulkGapObservable O i him
              ⟨H N s, (hW N hN).isHermitian s⟩ ∂(P N)) -
           (∫ g, bulkGapObservable O i him
              ⟨gaussianEnsemble 1 N g, isHermitian_gaussianEnsemble 1 N g⟩
              ∂(gaussianMatrixMeasure N))| ≤
            C * (N : ℝ) ^ (-c) := by
  set τ : ℝ := 1 / 1000
  have hτ_pos : 0 < τ := by norm_num [τ]
  have hτ_le : τ ≤ 1 / 1000 := by norm_num [τ]
  have hτ_le6 : τ ≤ 1 / 6 := by norm_num [τ]
  set κ_blk : ℝ := κ' / 2
  have hκ_blk : κ_blk ∈ Ioo (0 : ℝ) (1 / 2) := by
    dsimp only [κ_blk]; exact ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩
  obtain ⟨M_O, _, _, hMO, _, _, hO_bd, _, _⟩ :=
    exists_bounds_smooth_compact_supp hO_smooth hO_supp
  -- Pillar 1: four-moment / short-time OU matching
  obtain ⟨N_cmp, C_cmp, B₀, C_K, hCcmp_pos, hB₀_pos, hCK_pos, hmatch⟩ :=
    exists_ou_matched_gap_comparison.{u} hc₁ hc₂ hc₃ hμ hκ' hO_smooth hO_supp hτ_pos hτ_le
  -- Pillar 2: local relaxation of matched OU flow at t₀ = N^{-1/10}
  set c₁' : ℝ := c₁ / 6
  set c₂' : ℝ := 3 * c₂ + 2
  set c₃' : ℝ := 2 * c₃ + 3 * c₂ + 3
  have hc₁' : 0 < c₁' := by dsimp only [c₁']; positivity
  have hc₂' : c₁' ≤ c₂' := by dsimp only [c₁', c₂']; linarith
  have hc₃' : 0 ≤ c₃' := by dsimp only [c₃']; linarith
  obtain ⟨N_rel, C_rel, hCrel_pos, hrel_all⟩ :=
    local_relaxation_ouEntry hc₁' hc₂' hc₃' hB₀_pos hCK_pos hκ_blk hτ_pos hτ_le
  -- Pillar 3: fixed-energy conditional block comparison
  obtain ⟨N_fe, C_fe, hCfe_pos, hfe_all⟩ :=
    fixed_energy_block_comparison hκ_blk hτ_pos hτ_le hO_smooth hO_supp
  -- GOE exterior rigidity tail
  obtain ⟨N_tail, htail_goe_all⟩ :=
    goeExtMarginal_extRigidEvent_compl_le hτ_pos hτ_le6 (by norm_num : (0 : ℝ) < 100)
  set N_geom : ℕ := max ((2 * (4 * m + 8)) ^ 4) ((Nat.ceil (6 / κ') + 1) ^ 2)
  set N_max : ℕ := max 2 (max N_geom (max N_cmp (max N_rel (max N_fe N_tail))))
  set c : ℝ := 1 / 250
  have hc_pos : 0 < c := by norm_num [c]
  set C_large : ℝ := C_cmp + M_O * C_rel + 2 * C_fe + 4 * M_O
  set C_small : ℝ := 2 * M_O * (N_max : ℝ) ^ c
  set C : ℝ := max C_large C_small + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C_large := by positivity
    have h2 : 0 ≤ C_small := by positivity
    linarith [le_max_left C_large C_small]
  refine ⟨c, hc_pos, C, hC_pos, ?_⟩
  intro Ω _ P _ H hW hReal hMom N hN1 i hi_lo hi_hi him
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  by_cases hN_big : N_max ≤ N
  · have hN2 : 2 ≤ N := (le_max_left _ _).trans hN_big
    have hN_geom : N_geom ≤ N :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hN_big
    have hN_cmp : N_cmp ≤ N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_big
    have hN_rel : N_rel ≤ N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_big
    have hN_fe : N_fe ≤ N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hN_big
    have hN_tail : N_tail ≤ N :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hN_big
    -- Block geometry
    set K : ℕ := Nat.floor ((N : ℝ) ^ (1 / 4 : ℝ))
    set a : ℕ := i.val - K / 2
    obtain ⟨ha, haK_lt, ha_lo, haK_hi, hK_lo, hK_hi, hj0_lt, hj0_m_lt, hj0_lo, hj0_hi, hij⟩ :=
      block_geom_params hκ' m N hN_geom i hi_lo hi_hi
    set j₀ : Fin K := ⟨K / 2, hj0_lt⟩
    have hj₀ : j₀.val + m < K := hj0_m_lt
    set α : ℝ := (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev)
    have hα_nn : 0 ≤ α := mul_nonneg (Nat.cast_nonneg N) (stdSemicircleDensity_nonneg _)
    have hα_le : α ≤ (N : ℝ) := by
      calc α = (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) := rfl
        _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left (stdSemicircleDensity_le_one _) (by positivity)
        _ = (N : ℝ) := mul_one _
    set F : (Fin K → ℝ) → ℝ := blockGapFn O α j₀ hj₀
    have hF_m : Measurable F := (continuous_blockGapFn hO_smooth.continuous α j₀ hj₀).measurable
    have hF_bd : ∀ u, |F u| ≤ M_O := fun u ↦ by
      dsimp only [F]; rw [blockGapFn_def]; exact hO_bd _
    -- Step 1: Four-moment comparison with matched OU flow at t₀ = N^{-1/10}
    obtain ⟨μ₀, hprob, hbd, _, hou_props, hgap_cmp⟩ :=
      hmatch P H hW hReal hMom N hN_cmp
    have _ : ∀ p, IsProbabilityMeasure (μ₀ p) := hprob
    set t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
    have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hN_pos _
    have hstep1 : |(∫ s, bulkGapObservable O i him
          ⟨H N s, (hW N hN1).isHermitian s⟩ ∂(P N)) -
        (∫ x, bulkGapObservable O i him
          ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
          ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))| ≤
        C_cmp * (N : ℝ) ^ (-c) := by
      have h := hgap_cmp i hi_lo hi_hi him
      have hexp : (-4 * τ : ℝ) = -c := by norm_num [τ, c]
      rw [hexp] at h
      exact h
    -- Rewrite matched OU expectation as block observable expectation
    have hou_obs_eq :
        ∫ x, bulkGapObservable O i him
            ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
            ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)) =
          ∫ x, F (fun j ↦ (isHermitian_symMatrixOfUpper x).eigenvalues₀
              ((blockIdx (le_of_lt haK_lt) j).rev.cast (Fintype.card_fin N).symm))
            ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)) :=
      integral_congr_ae (ae_of_all _ fun x ↦
        bulkGapObservable_eq_blockGapFn haK_lt O i him j₀ hj₀ hij x)
    -- Step 2: Local relaxation for matched OU flow
    obtain ⟨htail_ou, hrel_F⟩ :=
      hrel_all N hN_rel μ₀ hbd (fun s hs_pos hs_le ↦ hou_props s hs_pos.le hs_le)
        a K ha haK_lt ha_lo haK_hi hK_lo hK_hi
    have hstep2_raw := hrel_F F M_O hMO hF_m hF_bd
    have hstep2 :
        |(∫ x, bulkGapObservable O i him
            ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
            ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p))) -
         (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y))
            ∂(ouExtMarginal N a K t₀ μ₀))| ≤
          M_O * C_rel * (N : ℝ) ^ (-c) := by
      rw [hou_obs_eq]
      refine hstep2_raw.trans ?_
      have hr : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-c) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num [c])
      gcongr
    -- Step 3: Disintegrate GOE expectation
    have hgoe_dis :
        ∫ g, bulkGapObservable O i him
            ⟨gaussianEnsemble 1 N g, isHermitian_gaussianEnsemble 1 N g⟩
            ∂(gaussianMatrixMeasure N) =
          ∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y)) ∂(goeExtMarginal N a K) :=
      integral_goe_eq_disintegrated ha haK_lt hO_smooth.continuous hMO hO_bd i him j₀ hj₀ hij
    -- Step 4: Compare ouExtMarginal and goeExtMarginal mixtures via a single rigid anchor y₀
    have _ : IsProbabilityMeasure (goeExtMarginal N a K) :=
      isProbabilityMeasure_goeExtMarginal hN1
    have _ : IsProbabilityMeasure (ouExtMarginal N a K t₀ μ₀) :=
      isProbabilityMeasure_ouExtMarginal N a K t₀ μ₀
    have htail_goe : (goeExtMarginal N a K).real (extRigidEvent N a K τ)ᶜ ≤
        (N : ℝ) ^ (-(100 : ℝ)) :=
      htail_goe_all N a K hN_tail
    have hN100_lt1 : (N : ℝ) ^ (-(100 : ℝ)) < 1 := by
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      calc (N : ℝ) ^ (-(100 : ℝ))
          ≤ (N : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        _ = (N : ℝ)⁻¹ := Real.rpow_neg_one (N : ℝ)
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN_ge2
        _ < 1 := by norm_num
    have hE_ne : (extRigidEvent N a K τ).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      have h1 : (goeExtMarginal N a K).real (extRigidEvent N a K τ)ᶜ = 1 := by
        rw [hempty, Set.compl_empty, probReal_univ]
      linarith
    obtain ⟨y₀, hy₀⟩ := hE_ne
    have hy₀_ch : y₀ ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy₀).1
    have hbd_y₀ : |∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y₀)| ≤ M_O := by
      have _ : IsProbabilityMeasure (goeCondBlockMeasure ha haK_lt y₀) :=
        isProbabilityMeasure_goeCondBlockMeasure ha haK_lt hy₀_ch
      exact abs_integral_le_of_bdd hMO hF_bd
    have hae_ou : ∀ᵐ y ∂(ouExtMarginal N a K t₀ μ₀), y ∈ extWeylChamber N a K := by
      rw [ouExtMarginal_eq_withDensity ha haK_lt ht₀_pos μ₀ hbd]
      have hmZ : Measurable (fun y ↦ ENNReal.ofReal (ouExtDensity ha haK_lt t₀ μ₀ y)) :=
        ENNReal.measurable_ofReal.comp (measurable_ouExtDensity ha haK_lt ht₀_pos μ₀ hbd)
      exact (ae_withDensity_iff hmZ).mpr (by
        filter_upwards [ae_extWeylChamber_goeExtMarginal ha haK_lt] with y hy _
        exact hy)
    obtain ⟨hint_ou, hbd_ou⟩ := integrable_condBlockExpect ha haK_lt hae_ou hMO hF_m hF_bd
    obtain ⟨hint_goe, hbd_goe⟩ := integrable_condBlockExpect ha haK_lt
      (ae_extWeylChamber_goeExtMarginal ha haK_lt) hMO hF_m hF_bd
    have hfe_y₀ : ∀ y ∈ extRigidEvent N a K τ,
        |(∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y)) -
          (∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y₀))| ≤
          C_fe * (N : ℝ) ^ (-(1 / 25 : ℝ)) := fun y hy ↦
      hfe_all N a K ha haK_lt hN_fe ha_lo haK_hi hK_lo hK_hi α hα_nn hα_le j₀ hj₀
        hj0_lo hj0_hi hy hy₀
    have hou_anc := abs_integral_sub_anchor_le (measurableSet_extRigidEvent N a K τ)
      (by positivity) hint_ou hbd_ou hbd_y₀ hfe_y₀
    have hgoe_anc := abs_integral_sub_anchor_le (measurableSet_extRigidEvent N a K τ)
      (by positivity) hint_goe hbd_goe hbd_y₀ hfe_y₀
    have hpow25 : (N : ℝ) ^ (-(1 / 25 : ℝ)) ≤ (N : ℝ) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num [c])
    have hpow100 : (N : ℝ) ^ (-(100 : ℝ)) ≤ (N : ℝ) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num [c])
    have hstep3 :
        |(∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y))
            ∂(ouExtMarginal N a K t₀ μ₀)) -
         (∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y))
            ∂(goeExtMarginal N a K))| ≤
          (2 * C_fe + 4 * M_O) * (N : ℝ) ^ (-c) := by
      set h0 := ∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y₀)
      set I_ou := ∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y))
        ∂(ouExtMarginal N a K t₀ μ₀)
      set I_goe := ∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y))
        ∂(goeExtMarginal N a K)
      have htri : |I_ou - I_goe| ≤ |I_ou - h0| + |I_goe - h0| := by
        have heq : I_ou - I_goe = (I_ou - h0) - (I_goe - h0) := by ring
        rw [heq]; exact abs_sub _ _
      have h1 : 2 * M_O * (ouExtMarginal N a K t₀ μ₀).real (extRigidEvent N a K τ)ᶜ ≤
          2 * M_O * (N : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_left (htail_ou.trans hpow100) (by positivity)
      have h2 : 2 * M_O * (goeExtMarginal N a K).real (extRigidEvent N a K τ)ᶜ ≤
          2 * M_O * (N : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_left (htail_goe.trans hpow100) (by positivity)
      have h3 : C_fe * (N : ℝ) ^ (-(1 / 25 : ℝ)) ≤ C_fe * (N : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_left hpow25 hCfe_pos.le
      linarith
    -- Combine Steps 1, 2, 3 via triangle inequality
    rw [hgoe_dis]
    set A₁ := ∫ s, bulkGapObservable O i him ⟨H N s, (hW N hN1).isHermitian s⟩ ∂(P N)
    set A₂ := ∫ x, bulkGapObservable O i him
      ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
      ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p))
    set A₃ := ∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y))
      ∂(ouExtMarginal N a K t₀ μ₀)
    set A₄ := ∫ y, (∫ u, F u ∂(goeCondBlockMeasure ha haK_lt y)) ∂(goeExtMarginal N a K)
    have htri3 : |A₁ - A₄| ≤ |A₁ - A₂| + |A₂ - A₃| + |A₃ - A₄| := by
      have heq : A₁ - A₄ = (A₁ - A₂) + (A₂ - A₃) + (A₃ - A₄) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hpow_nn : 0 ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg hN_pos.le _
    have hC_ge : C_large ≤ C := le_trans (le_max_left _ _) (by dsimp only [C]; linarith)
    calc |A₁ - A₄|
        ≤ C_cmp * (N : ℝ) ^ (-c) + M_O * C_rel * (N : ℝ) ^ (-c) +
            (2 * C_fe + 4 * M_O) * (N : ℝ) ^ (-c) := by linarith
      _ = C_large * (N : ℝ) ^ (-c) := by dsimp only [C_large]; ring
      _ ≤ C * (N : ℝ) ^ (-c) := mul_le_mul_of_nonneg_right hC_ge hpow_nn
  · -- Small N (`1 ≤ N < N_max`): trivial uniform bound `2 * M_O`
    have hN_le : (N : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (Nat.le_of_not_ge hN_big)
    set I₁ := ∫ s, bulkGapObservable O i him ⟨H N s, (hW N hN1).isHermitian s⟩ ∂(P N)
    set I₂ := ∫ g, bulkGapObservable O i him
      ⟨gaussianEnsemble 1 N g, isHermitian_gaussianEnsemble 1 N g⟩ ∂(gaussianMatrixMeasure N)
    have h1 : |I₁| ≤ M_O :=
      abs_integral_le_of_bdd hMO fun s ↦ by rw [bulkGapObservable_def]; exact hO_bd _
    have h2 : |I₂| ≤ M_O :=
      abs_integral_le_of_bdd hMO fun g ↦ by rw [bulkGapObservable_def]; exact hO_bd _
    have hpow_le : (N : ℝ) ^ c ≤ (N_max : ℝ) ^ c :=
      Real.rpow_le_rpow hN_pos.le hN_le hc_pos.le
    have hcancel : (N : ℝ) ^ c * (N : ℝ) ^ (-c) = 1 := by
      rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
    have hpow_nn : 0 ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg hN_pos.le _
    have hC_ge : C_small ≤ C := le_trans (le_max_right _ _) (by dsimp only [C]; linarith)
    calc |I₁ - I₂|
        ≤ 2 * M_O := (abs_sub I₁ I₂).trans (by linarith)
      _ = (2 * M_O * (N : ℝ) ^ c) * (N : ℝ) ^ (-c) := by rw [mul_assoc, hcancel, mul_one]
      _ ≤ (2 * M_O * (N_max : ℝ) ^ c) * (N : ℝ) ^ (-c) := by gcongr
      _ = C_small * (N : ℝ) ^ (-c) := rfl
      _ ≤ C * (N : ℝ) ^ (-c) := mul_le_mul_of_nonneg_right hC_ge hpow_nn

end ProbabilityTheory
