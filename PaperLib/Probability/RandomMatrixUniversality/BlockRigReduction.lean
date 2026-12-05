/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.FixedEnergyCmp
public import PaperLib.Probability.RandomMatrixUniversality.SubgaussianTruncation
public import PaperLib.Probability.RandomMatrixUniversality.OuGreenComparison
public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalRelaxation
public import PaperLib.Probability.RandomMatrixUniversality.CorrReduction

/-!
# Conditional Block Disintegration and Rigidity Reduction Helpers

Provides public Bochner disintegration of `goeEigenvalueMeasure N` into `goeExtMarginal N a K`
and `goeCondBlockMeasure ha hN y`, together with a general good-set tail comparison estimate for
expectations of bounded measurable functions.

## Main results

* `ProbabilityTheory.integrable_condBlockExpect_pub`: integrability and a.e. bound for conditional
  GOE block expectations against an exterior probability measure supported a.e. on
  `extWeylChamber N a K`.
* `ProbabilityTheory.bochner_disintegrate_goe_bdd_pub`: Bochner disintegration of
  `goeEigenvalueMeasure N` into `goeExtMarginal N a K` and `goeCondBlockMeasure ha hN y`.
* `ProbabilityTheory.abs_integral_sub_of_goodSet_bound`: expectation difference bound for two
  probability measures with small tail mass outside a measurable good set `S`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

private lemma abs_integral_le_of_bdd_rig {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  by_cases hint : Integrable f μ
  · calc |∫ x, f x ∂μ|
        ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂μ := integral_mono hint.abs (integrable_const M) hf
      _ = M := by simp
  · rw [integral_undef hint, abs_zero]; exact hM

/-- Bounded measurable Bochner integration bound for conditional GOE block expectations against
any exterior probability measure supported a.e. on `extWeylChamber N a K`. -/
theorem integrable_condBlockExpect_pub {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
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
    exact abs_integral_le_of_bdd_rig hM hF_bd
  refine ⟨?_, hae_bd⟩
  have hnorm_ae : ∀ᵐ y ∂ν, ‖∫ u, F u ∂(goeCondBlockMeasure ha hN y)‖ ≤ M_F := by
    filter_upwards [hae_bd] with y hy
    rwa [Real.norm_eq_abs]
  exact (integrable_const M_F).mono'
    (hm_h.aestronglyMeasurable.congr hae_eq.symm) hnorm_ae

/-- Exact Bochner disintegration of `goeEigenvalueMeasure N` into `goeExtMarginal N a K`
and `goeCondBlockMeasure ha hN y` for any bounded measurable block observable. -/
theorem bochner_disintegrate_goe_bdd_pub {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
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
  have hF_ext_int := (integrable_condBlockExpect_pub ha hN
    (ae_extWeylChamber_goeExtMarginal ha hN) hM hF_m hF_bd).1
  have hG_ext_int := (integrable_condBlockExpect_pub ha hN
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

/-- If two probability measures `ν₁, ν₂` assign tail mass at most `t₁, t₂` to `Sᶜ` and
integrable functions `g₁, g₂` with a.e. bound `|gᵢ| ≤ M_F` satisfy `|g₁ y - g₂ y'| ≤ δ` for all
`y, y' ∈ S`, then their expectations differ by at most `3 * δ + 2 * M_F * (t₁ + t₂)`. -/
theorem abs_integral_sub_of_goodSet_bound {α : Type*} [MeasurableSpace α]
    {ν₁ ν₂ : Measure α} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {S : Set α} (hS : MeasurableSet S)
    {g₁ g₂ : α → ℝ} {M_F δ t₁ t₂ : ℝ} (hM : 0 ≤ M_F) (hδ : 0 ≤ δ)
    (hg₁_int : Integrable g₁ ν₁) (hg₂_int : Integrable g₂ ν₂)
    (hg₁_bd : ∀ᵐ y ∂ν₁, |g₁ y| ≤ M_F) (hg₂_bd : ∀ᵐ y ∂ν₂, |g₂ y| ≤ M_F)
    (ht₁ : ν₁.real Sᶜ ≤ t₁) (ht₂ : ν₂.real Sᶜ ≤ t₂)
    (hdiff : ∀ y ∈ S, ∀ y' ∈ S, |g₁ y - g₂ y'| ≤ δ) :
    |(∫ y, g₁ y ∂ν₁) - (∫ y', g₂ y' ∂ν₂)| ≤ 3 * δ + 2 * M_F * (t₁ + t₂) := by
  have h1_bd : |∫ y, g₁ y ∂ν₁| ≤ M_F := by
    calc |∫ y, g₁ y ∂ν₁| ≤ ∫ y, |g₁ y| ∂ν₁ := abs_integral_le_integral_abs
      _ ≤ ∫ _, M_F ∂ν₁ := integral_mono_ae hg₁_int.abs (integrable_const M_F) hg₁_bd
      _ = M_F := by simp
  have h2_bd : |∫ y', g₂ y' ∂ν₂| ≤ M_F := by
    calc |∫ y', g₂ y' ∂ν₂| ≤ ∫ y', |g₂ y'| ∂ν₂ := abs_integral_le_integral_abs
      _ ≤ ∫ _, M_F ∂ν₂ := integral_mono_ae hg₂_int.abs (integrable_const M_F) hg₂_bd
      _ = M_F := by simp
  have ht₁_nn : 0 ≤ t₁ := le_trans measureReal_nonneg ht₁
  have ht₂_nn : 0 ≤ t₂ := le_trans measureReal_nonneg ht₂
  let G₁ : Set α := S ∩ {y | |g₁ y| ≤ M_F}
  let G₂ : Set α := S ∩ {y' | |g₂ y'| ≤ M_F}
  by_cases hG₁ : G₁.Nonempty
  · by_cases hG₂ : G₂.Nonempty
    · obtain ⟨y₁, hy₁S, hy₁M⟩ := hG₁
      obtain ⟨y₂, hy₂S, hy₂M⟩ := hG₂
      have hanchor : ∀ (ν : Measure α) [IsProbabilityMeasure ν] (g : α → ℝ) (c t : ℝ),
          |c| ≤ M_F → Integrable g ν → (∀ᵐ y ∂ν, |g y| ≤ M_F) → ν.real Sᶜ ≤ t →
          (∀ y ∈ S, |g y - c| ≤ δ) →
          |(∫ y, g y ∂ν) - c| ≤ δ + 2 * M_F * t := by
        intro ν _ g c t hcM hg_int hg_bd ht hcmp
        rw [show (∫ y, g y ∂ν) - c = ∫ y, (g y - c) ∂ν by
          rw [integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul]]
        have hind_int : Integrable (Sᶜ.indicator (fun _ : α ↦ 2 * M_F)) ν :=
          (integrable_const (2 * M_F)).indicator hS.compl
        have hmaj : ∀ᵐ y ∂ν, |g y - c| ≤ δ + Sᶜ.indicator (fun _ : α ↦ 2 * M_F) y := by
          filter_upwards [hg_bd] with y hy
          by_cases hyS : y ∈ S
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyS), add_zero]
            exact hcmp y hyS
          · rw [Set.indicator_of_mem hyS]
            exact (abs_sub _ _).trans (by linarith)
        calc |∫ y, (g y - c) ∂ν|
            ≤ ∫ y, |g y - c| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ y, (δ + Sᶜ.indicator (fun _ : α ↦ 2 * M_F) y) ∂ν :=
              integral_mono_ae (hg_int.sub (integrable_const _)).abs
                ((integrable_const δ).add hind_int) hmaj
          _ = δ + 2 * M_F * ν.real Sᶜ := by
              rw [integral_add (integrable_const δ) hind_int, integral_const, probReal_univ,
                one_smul, integral_indicator hS.compl, setIntegral_const, smul_eq_mul,
                mul_comm (ν.real Sᶜ)]
          _ ≤ δ + 2 * M_F * t := by gcongr
      have hb1 := hanchor ν₁ g₁ (g₂ y₂) t₁ hy₂M hg₁_int hg₁_bd ht₁
        (fun y hy ↦ hdiff y hy y₂ hy₂S)
      have hb2 := hanchor ν₂ g₂ (g₁ y₁) t₂ hy₁M hg₂_int hg₂_bd ht₂
        (fun y' hy' ↦ by rw [abs_sub_comm]; exact hdiff y₁ hy₁S y' hy')
      have hmid : |g₂ y₂ - g₁ y₁| ≤ δ := by
        rw [abs_sub_comm]; exact hdiff y₁ hy₁S y₂ hy₂S
      calc |(∫ y, g₁ y ∂ν₁) - (∫ y', g₂ y' ∂ν₂)|
          = |((∫ y, g₁ y ∂ν₁) - g₂ y₂) + (g₂ y₂ - g₁ y₁) + (g₁ y₁ - (∫ y', g₂ y' ∂ν₂))| := by
              ring_nf
        _ ≤ |(∫ y, g₁ y ∂ν₁) - g₂ y₂| + |g₂ y₂ - g₁ y₁| + |g₁ y₁ - (∫ y', g₂ y' ∂ν₂)| := by
              have ha := abs_add_le ((∫ y, g₁ y ∂ν₁) - g₂ y₂ + (g₂ y₂ - g₁ y₁))
                (g₁ y₁ - ∫ y', g₂ y' ∂ν₂)
              have hb := abs_add_le ((∫ y, g₁ y ∂ν₁) - g₂ y₂) (g₂ y₂ - g₁ y₁)
              linarith
        _ ≤ (δ + 2 * M_F * t₁) + δ + (δ + 2 * M_F * t₂) := by
              rw [abs_sub_comm (g₁ y₁)]
              exact add_le_add (add_le_add hb1 hmid) hb2
        _ = 3 * δ + 2 * M_F * (t₁ + t₂) := by ring
    · have hS_sub : S ⊆ {y' | |g₂ y'| ≤ M_F}ᶜ := fun y hy hy_bd ↦ hG₂ ⟨y, hy, hy_bd⟩
      have hnu2_S : ν₂.real S = 0 := by
        have h0 : ν₂.real {y' | |g₂ y'| ≤ M_F}ᶜ = 0 := by
          rw [Measure.real_def, Set.compl_ofPred, ae_iff.mp hg₂_bd, ENNReal.toReal_zero]
        exact le_antisymm ((measureReal_mono hS_sub).trans h0.le) measureReal_nonneg
      have ht2_ge1 : 1 ≤ t₂ := by
        have huniv : ν₂.real S + ν₂.real Sᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right hS.compl,
            Set.union_compl_self, probReal_univ]
        linarith
      calc |(∫ y, g₁ y ∂ν₁) - (∫ y', g₂ y' ∂ν₂)|
          ≤ |∫ y, g₁ y ∂ν₁| + |∫ y', g₂ y' ∂ν₂| := abs_sub _ _
        _ ≤ 2 * M_F := by linarith
        _ = 2 * M_F * 1 := by ring
        _ ≤ 3 * δ + 2 * M_F * (t₁ + t₂) := by
            have h2m : 2 * M_F * 1 ≤ 2 * M_F * (t₁ + t₂) := by gcongr; linarith
            linarith
  · have hS_sub : S ⊆ {y | |g₁ y| ≤ M_F}ᶜ := fun y hy hy_bd ↦ hG₁ ⟨y, hy, hy_bd⟩
    have hnu1_S : ν₁.real S = 0 := by
      have h0 : ν₁.real {y | |g₁ y| ≤ M_F}ᶜ = 0 := by
        rw [Measure.real_def, Set.compl_ofPred, ae_iff.mp hg₁_bd, ENNReal.toReal_zero]
      exact le_antisymm ((measureReal_mono hS_sub).trans h0.le) measureReal_nonneg
    have ht1_ge1 : 1 ≤ t₁ := by
      have huniv : ν₁.real S + ν₁.real Sᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hS.compl,
          Set.union_compl_self, probReal_univ]
      linarith
    calc |(∫ y, g₁ y ∂ν₁) - (∫ y', g₂ y' ∂ν₂)|
        ≤ |∫ y, g₁ y ∂ν₁| + |∫ y', g₂ y' ∂ν₂| := abs_sub _ _
      _ ≤ 2 * M_F := by linarith
      _ = 2 * M_F * 1 := by ring
      _ ≤ 3 * δ + 2 * M_F * (t₁ + t₂) := by
          have h2m : 2 * M_F * 1 ≤ 2 * M_F * (t₁ + t₂) := by gcongr; linarith
          linarith

end ProbabilityTheory
