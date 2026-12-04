/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DirichletClosure

import PaperLib.MeasureTheory.Function.VitaliConvergence
import PaperLib.MeasureTheory.VectorMeasure.FrechetNikodym
import PaperLib.MeasureTheory.VectorMeasure.Nikodym
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Uniform Data Bounds and Single-Solution Renormalized Estimates

Foundational weak $L^1$ compactness estimates, uniform data bounds for signed capacity
decompositions, canonical component unpacking for signed renormalized $p$-Laplace solutions, and
single-solution energy and test-function identities on bounded open domains
$\Omega \subseteq \mathbb{R}^N$:

1. **Weak $L^1$ equi-integrability and Dunford–Pettis pairing**: on an arbitrary measure space
   $(\alpha, \mu)$, weak $L^1(\mu)$ convergence against bounded measurable test functions yields
   uniform $L^1$ boundedness and equi-integrability via the Nikodym boundedness and
   Vitali–Hahn–Saks theorems; on a finite measure space, pairing against uniformly bounded
   almost-everywhere convergent multipliers passes to the limit by Egorov's theorem.
2. **Uniform data bounds**: uniform $L^1(\Omega)$, $L^{p'}(\Omega)$, singular-mass, and diffuse
   Hahn total-variation bounds for approximating sequences of signed capacity decompositions.
3. **Canonical renormalized solution components and sign-reversal symmetry**: $L^{p'}$ flux
   integrability, $C^1$ weak-Dirichlet product rule, canonical projections `renormGradU`,
   `renormGradTrunc`, `renormLamPos`, `renormLamNeg` directly on
   `TauCeti.PDE.IsSignedRenormalizedPLaplaceSol`, almost-everywhere uniqueness of gradients, and
   sign-reversal symmetry.
4. **Single-solution renormalized estimates**: strict truncation gradient characterization, linear
   truncation energy bound, diffuse-measure almost-everywhere finiteness, and the compactly
   supported renormalized identity.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.exists_weakL1_bounds_and_equiIntegrable`,
  `PaperLib.Analysis.NonlinearPotentialPDE.tendsto_integral_mul_of_weakL1_ae`,
  `PaperLib.Analysis.NonlinearPotentialPDE.exists_uniform_data_bounds`: weak $L^1$
  equi-integrability, Dunford–Pettis pairing, and uniform data bounds.
* `PaperLib.Analysis.NonlinearPotentialPDE.memLp_pLaplaceVec_of_memLp`,
  `PaperLib.Analysis.NonlinearPotentialPDE.hasWeakDirichletGrad_mul_comp_contDiff`,
  `PaperLib.Analysis.NonlinearPotentialPDE.setIntegral_eq_const_mul_toReal_of_concentrated`,
  `PaperLib.Analysis.NonlinearPotentialPDE.tendsto_measure_toReal_of_tendstoNarrowOn`:
  flux integrability, $C^1$ product rule, concentrated-measure evaluation, and narrow mass limits.
* `PaperLib.Analysis.NonlinearPotentialPDE.renormGradU`,
  `PaperLib.Analysis.NonlinearPotentialPDE.renormGradTrunc`,
  `PaperLib.Analysis.NonlinearPotentialPDE.renormLamPos`,
  `PaperLib.Analysis.NonlinearPotentialPDE.renormLamNeg`,
  `PaperLib.Analysis.NonlinearPotentialPDE.isSignedRenormalizedPLaplaceSol_neg`,
  `PaperLib.Analysis.NonlinearPotentialPDE.renormGradTrunc_ae_eq_of_hasWeakDirichletGrad`,
  `PaperLib.Analysis.NonlinearPotentialPDE.renormGradU_ae_eq_of_trunc`,
  `PaperLib.Analysis.NonlinearPotentialPDE.renormGradU_neg_ae`,
  `PaperLib.Analysis.NonlinearPotentialPDE.renormGradTrunc_neg_ae`: canonical unpacking,
  almost-everywhere gradient uniqueness, and sign-reversal symmetry for
  `TauCeti.PDE.IsSignedRenormalizedPLaplaceSol`.
* `PaperLib.Analysis.NonlinearPotentialPDE.gradTrunc_ae_strict`,
  `PaperLib.Analysis.NonlinearPotentialPDE.integral_norm_gradTrunc_rpow_le`,
  `PaperLib.Analysis.NonlinearPotentialPDE.ae_ne_bot_and_top`,
  `PaperLib.Analysis.NonlinearPotentialPDE.renorm_mul_comp_compact`: strict truncation gradient
  characterization, linear truncation energy bound, diffuse-measure finiteness, and compactly
  supported renormalized identity.
-/

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.NonlinearPotentialPDE

open TauCeti.PDE PaperLib.MeasureTheory

/-! ### 1. Weak $L^1$ Equi-Integrability and Uniform Data Bounds -/

section WeakL1AndDataBounds

/-- From weak $L^1(\mu)$ convergence `fSeq n ⇀ f` against bounded measurable test functions on an
arbitrary measure space `(α, μ)`, deduce uniform $L^1(\mu)$ boundedness and equi-integrability via
Nikodym boundedness and Vitali–Hahn–Saks. -/
public theorem exists_weakL1_bounds_and_equiIntegrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {fSeq : ℕ → α → ℝ} {f : α → ℝ}
    (hfSeq : ∀ n, Integrable (fSeq n) μ) (hf : Integrable f μ)
    (hf_weak : ∀ ψ : α → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x, fSeq n x * ψ x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ))) :
    ∃ C_f : ℝ, 0 ≤ C_f ∧ (∀ n, ∫ x, |fSeq n x| ∂μ ≤ C_f) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (n : ℕ) (s : Set α), MeasurableSet s →
          μ s < ENNReal.ofReal δ → ∫ x in s, |fSeq n x| ∂μ ≤ ε := by
  let μSeq : ℕ → VectorMeasure α ℝ := fun n ↦ μ.withDensityᵥ (fSeq n)
  let μLim : VectorMeasure α ℝ := μ.withDensityᵥ f
  have hset_tend : ∀ s : Set α, MeasurableSet s →
      Tendsto (fun n ↦ μSeq n s) atTop (𝓝 (μLim s)) := fun s hs ↦ by
    have hψm : Measurable (s.indicator fun _ : α ↦ (1 : ℝ)) := measurable_const.indicator hs
    have hψb : ∃ M : ℝ, ∀ x, |s.indicator (fun _ ↦ (1 : ℝ)) x| ≤ M := ⟨1, fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx]⟩
    have hrew : ∀ (h : α → ℝ), Integrable h μ →
        μ.withDensityᵥ h s = ∫ x, h x * s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := fun h hh ↦ by
      rw [withDensityᵥ_apply hh hs, ← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ s <;> simp [hx]
    simpa only [μSeq, μLim, hrew _ (hfSeq _), hrew _ hf] using hf_weak _ hψm hψb
  have hset_bdd : ∀ s : Set α, MeasurableSet s → ∃ C : ℝ, ∀ n, ‖μSeq n s‖ ≤ C := fun s hs ↦ by
    obtain ⟨C, hC⟩ := Metric.isBounded_range_of_tendsto _ (hset_tend s hs) |>.subset_closedBall 0
    exact ⟨C, fun n ↦ by simpa [mem_closedBall, dist_zero_right] using hC (mem_range_self n)⟩
  obtain ⟨M, hM, hM_le, -⟩ := VectorMeasure.nikodym_boundedness hset_bdd
  have habs_split : ∀ (n : ℕ) (s : Set α), MeasurableSet s →
      ∃ P : Set α, MeasurableSet P ∧
        ∫ x in s, |fSeq n x| ∂μ ≤ ‖μSeq n (s ∩ P)‖ + ‖μSeq n (s ∩ Pᶜ)‖ := fun n s hs ↦ by
    let g := (hfSeq n).aestronglyMeasurable.mk (fSeq n)
    have hgm : Measurable g := (hfSeq n).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hae : fSeq n =ᵐ[μ] g := (hfSeq n).aestronglyMeasurable.ae_eq_mk
    have hg_int : Integrable g μ := (hfSeq n).congr hae
    let P : Set α := {x | 0 ≤ g x}
    have hPm : MeasurableSet P := measurableSet_le measurable_const hgm
    refine ⟨P, hPm, ?_⟩
    have h1 : ∫ x in s, |fSeq n x| ∂μ = ∫ x in s, |g x| ∂μ :=
      setIntegral_congr_ae hs (hae.mono fun x hx _ ↦ by rw [hx])
    have hsplit : ∫ x in s, |g x| ∂μ =
        (∫ x in s ∩ P, |g x| ∂μ) + ∫ x in s ∩ Pᶜ, |g x| ∂μ := by
      have hdisj : Disjoint (s ∩ P) (s ∩ Pᶜ) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ h2.2 h1.2
      rw [← setIntegral_union hdisj (hs.inter hPm.compl) hg_int.abs.integrableOn
        hg_int.abs.integrableOn, inter_union_compl]
    have hpos : ∫ x in s ∩ P, |g x| ∂μ = μSeq n (s ∩ P) := by
      rw [withDensityᵥ_apply (hfSeq n) (hs.inter hPm)]
      exact setIntegral_congr_ae (hs.inter hPm)
        (hae.mono fun x hx hmem ↦ by rw [abs_of_nonneg hmem.2, hx])
    have hneg : ∫ x in s ∩ Pᶜ, |g x| ∂μ = -(μSeq n (s ∩ Pᶜ)) := by
      rw [withDensityᵥ_apply (hfSeq n) (hs.inter hPm.compl), ← integral_neg]
      exact setIntegral_congr_ae (hs.inter hPm.compl)
        (hae.mono fun x hx hmem ↦ by rw [abs_of_neg (lt_of_not_ge hmem.2), hx])
    rw [h1, hsplit, hpos, hneg, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [le_abs_self (μSeq n (s ∩ P)), neg_le_abs (μSeq n (s ∩ Pᶜ))]
  refine ⟨2 * M, by positivity, fun n ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨P, _, hle⟩ := habs_split n univ MeasurableSet.univ
    rw [← Measure.restrict_univ (μ := μ)]
    calc ∫ x in univ, |fSeq n x| ∂μ ≤ ‖μSeq n (univ ∩ P)‖ + ‖μSeq n (univ ∩ Pᶜ)‖ := hle
      _ ≤ M + M := add_le_add (hM_le n _) (hM_le n _)
      _ = 2 * M := by ring
  · have h_ac : ∀ n, μSeq n ≪ᵥ μ.toENNRealVectorMeasure := fun n ↦
      Measure.withDensityᵥ_absolutelyContinuous μ (fSeq n)
    obtain ⟨δ, hδ, hvhs⟩ := VectorMeasure.vitali_hahn_saks_of_tendsto h_ac hset_tend (half_pos hε)
    refine ⟨δ, hδ, fun n s hs hμs ↦ ?_⟩
    obtain ⟨P, hPm, hle⟩ := habs_split n s hs
    have h1 : ‖μSeq n (s ∩ P)‖ < ε / 2 :=
      hvhs n (hs.inter hPm) ((measure_mono inter_subset_left).trans_lt hμs)
    have h2 : ‖μSeq n (s ∩ Pᶜ)‖ < ε / 2 :=
      hvhs n (hs.inter hPm.compl) ((measure_mono inter_subset_left).trans_lt hμs)
    linarith

/-- Dunford–Pettis / Vitali pairing for weak $L^1(\mu)$ convergence against uniformly bounded
almost-everywhere convergent multipliers on a finite measure space `(α, μ)`. -/
public theorem tendsto_integral_mul_of_weakL1_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {fSeq : ℕ → α → ℝ} {f : α → ℝ}
    (hfSeq : ∀ n, Integrable (fSeq n) μ) (hf : Integrable f μ)
    (hf_weak : ∀ ψ : α → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x, fSeq n x * ψ x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)))
    {ψSeq : ℕ → α → ℝ} {ψ : α → ℝ}
    (hψSeq_m : ∀ n, AEStronglyMeasurable (ψSeq n) μ)
    (hψ_m : AEStronglyMeasurable ψ μ)
    {B : ℝ} (hB : 0 ≤ B)
    (hψSeq_b : ∀ n, ∀ᵐ x ∂μ, |ψSeq n x| ≤ B)
    (hψ_b : ∀ᵐ x ∂μ, |ψ x| ≤ B)
    (hψ_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ψSeq n x) atTop (𝓝 (ψ x))) :
    Tendsto (fun n ↦ ∫ x, fSeq n x * ψSeq n x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)) := by
  obtain ⟨C_f, hCf_nn, hCf_le, hequi⟩ :=
    exists_weakL1_bounds_and_equiIntegrable hfSeq hf hf_weak
  let ψm : α → ℝ := fun x ↦ max (-B) (min B (hψ_m.mk ψ x))
  have hψm_meas : Measurable ψm :=
    measurable_const.max (measurable_const.min hψ_m.stronglyMeasurable_mk.measurable)
  have hψm_bdd : ∀ x, |ψm x| ≤ B := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hψm_ae : ψm =ᵐ[μ] ψ := by
    filter_upwards [hψ_m.ae_eq_mk, hψ_b] with x hmk hb
    simp only [ψm, ← hmk]
    rw [min_eq_right (abs_le.mp hb).2, max_eq_right (abs_le.mp hb).1]
  have hbase : Tendsto (fun n ↦ ∫ x, fSeq n x * ψm x ∂μ) atTop (𝓝 (∫ x, f x * ψm x ∂μ)) :=
    hf_weak ψm hψm_meas ⟨B, hψm_bdd⟩
  have hlim_eq : ∫ x, f x * ψm x ∂μ = ∫ x, f x * ψ x ∂μ :=
    integral_congr_ae (hψm_ae.mono fun x (hx : ψm x = ψ x) ↦ by simp only [hx])
  rw [← hlim_eq]
  rw [Metric.tendsto_atTop] at hbase ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_equi⟩ := hequi (ε / (8 * (B + 1))) (by positivity)
  have hδ2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (half_pos hδ)
  obtain ⟨t, htm, ht_le, hunif⟩ := tendstoUniformlyOn_of_ae_tendsto' hψSeq_m hψ_ae hδ2_pos
  have ht_lt : μ t < ENNReal.ofReal δ :=
    ht_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))
  obtain ⟨N₁, hN₁⟩ := hbase (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (4 * (C_f + 1))) (by positivity))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hint_prod : ∀ {g h : α → ℝ}, Integrable g μ → AEStronglyMeasurable h μ →
      (∀ᵐ x ∂μ, |h x| ≤ B) → Integrable (fun x ↦ g x * h x) μ := fun hg hh hb ↦
    (hg.norm.const_mul B).mono (hg.aestronglyMeasurable.mul hh)
      (hb.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact ((mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq (mul_comm _ _)).trans
          (le_abs_self _))
  have hi1 := hint_prod (hfSeq n) (hψSeq_m n) (hψSeq_b n)
  have hi2 := hint_prod (hfSeq n) hψm_meas.aestronglyMeasurable (Eventually.of_forall hψm_bdd)
  have hi_diff : Integrable (fun x ↦ fSeq n x * (ψSeq n x - ψm x)) μ :=
    (hi1.sub hi2).congr (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, ← mul_sub])
  have hdiff_split : (∫ x, fSeq n x * ψSeq n x ∂μ) - (∫ x, fSeq n x * ψm x ∂μ) =
      (∫ x in t, fSeq n x * (ψSeq n x - ψm x) ∂μ) +
      (∫ x in tᶜ, fSeq n x * (ψSeq n x - ψm x) ∂μ) := by
    rw [← integral_sub hi1 hi2,
      integral_congr_ae (Eventually.of_forall fun x ↦ (mul_sub _ _ _).symm),
      ← integral_add_compl htm hi_diff]
  have hterm_t : |∫ x in t, fSeq n x * (ψSeq n x - ψm x) ∂μ| ≤ ε / 4 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in t, fSeq n x * (ψSeq n x - ψm x) ∂μ‖
        ≤ ∫ x in t, ‖fSeq n x * (ψSeq n x - ψm x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in t, (2 * B) * |fSeq n x| ∂μ := by
          refine integral_mono_ae ((hi1.sub hi2).integrableOn.norm.congr (Eventually.of_forall
              fun x ↦ by simp only [Pi.sub_apply, ← mul_sub]))
            ((hfSeq n).abs.const_mul (2 * B)).integrableOn ?_
          filter_upwards [ae_restrict_of_ae (hψSeq_b n)] with x hbx
          rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * B)]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          linarith [abs_sub (ψSeq n x) (ψm x), hψm_bdd x]
      _ = (2 * B) * ∫ x in t, |fSeq n x| ∂μ := integral_const_mul _ _
      _ ≤ (2 * B) * (ε / (8 * (B + 1))) :=
          mul_le_mul_of_nonneg_left (hδ_equi n t htm ht_lt) (by positivity)
      _ ≤ ε / 4 := by
          have hfrac : 2 * B / (8 * (B + 1)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          calc (2 * B) * (ε / (8 * (B + 1))) = (2 * B / (8 * (B + 1))) * ε := by ring
            _ ≤ (1 / 4) * ε := mul_le_mul_of_nonneg_right hfrac hε.le
            _ = ε / 4 := by ring
  have hterm_tc : |∫ x in tᶜ, fSeq n x * (ψSeq n x - ψm x) ∂μ| ≤ ε / 4 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in tᶜ, fSeq n x * (ψSeq n x - ψm x) ∂μ‖
        ≤ ∫ x in tᶜ, ‖fSeq n x * (ψSeq n x - ψm x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in tᶜ, (ε / (4 * (C_f + 1))) * |fSeq n x| ∂μ := by
          refine integral_mono_ae ((hi1.sub hi2).integrableOn.norm.congr (Eventually.of_forall
              fun x ↦ by simp only [Pi.sub_apply, ← mul_sub]))
            ((hfSeq n).abs.const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_mem htm.compl, ae_restrict_of_ae hψm_ae] with x hxt hmeq
          rw [Real.norm_eq_abs, abs_mul, mul_comm (ε / (4 * (C_f + 1)))]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [hmeq, abs_sub_comm, ← Real.dist_eq]
          exact (hN₂ n hn2 x hxt).le
      _ = (ε / (4 * (C_f + 1))) * ∫ x in tᶜ, |fSeq n x| ∂μ := integral_const_mul _ _
      _ ≤ (ε / (4 * (C_f + 1))) * ∫ x, |fSeq n x| ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral (hfSeq n).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ ≤ (ε / (4 * (C_f + 1))) * C_f :=
          mul_le_mul_of_nonneg_left (hCf_le n) (by positivity)
      _ ≤ ε / 4 := by
          have hfrac : C_f / (4 * (C_f + 1)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          calc (ε / (4 * (C_f + 1))) * C_f = (C_f / (4 * (C_f + 1))) * ε := by ring
            _ ≤ (1 / 4) * ε := mul_le_mul_of_nonneg_right hfrac hε.le
            _ = ε / 4 := by ring
  have hbase_n := hN₁ n hn1
  rw [Real.dist_eq] at hbase_n ⊢
  have hstep : |(∫ x, fSeq n x * ψSeq n x ∂μ) - (∫ x, fSeq n x * ψm x ∂μ)| ≤ ε / 2 := by
    rw [hdiff_split]
    linarith [abs_add_le (∫ x in t, fSeq n x * (ψSeq n x - ψm x) ∂μ)
      (∫ x in tᶜ, fSeq n x * (ψSeq n x - ψm x) ∂μ)]
  have htri := abs_add_le
    ((∫ x, fSeq n x * ψSeq n x ∂μ) - (∫ x, fSeq n x * ψm x ∂μ))
    ((∫ x, fSeq n x * ψm x ∂μ) - (∫ x, f x * ψm x ∂μ))
  rw [sub_add_sub_cancel] at htri
  linarith

variable {N : ℕ}

/-- Uniform data bounds across an approximating sequence `(fSeq, gSeq, μsPosSeq, μsNegSeq)` of
signed capacity decompositions and the Hahn total variation of `μ₀PosSeq n - μ₀NegSeq n`. -/
public theorem exists_uniform_data_bounds {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdSeq : ∀ n, IsSignedCapacityDecomp p Ω
      (μ₀PosSeq n) (μ₀NegSeq n) (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n))
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hg_bdd : ∃ C : ℝ, ∀ n, ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, |φ x| ≤ 1) →
      |∫ x in Ω, (fderiv ℝ φ x) (gSeq n x) ∂volume| ≤ C)
    (hμsPos : TendstoNarrowOn Ω atTop μsPosSeq μsPos)
    (hμsNeg : TendstoNarrowOn Ω atTop μsNegSeq μsNeg) :
    ∃ M_data : ℝ, 0 ≤ M_data ∧
      (∀ n, ∫ x in Ω, |fSeq n x| ∂volume ≤ M_data) ∧
      (∀ n, (eLpNorm (gSeq n) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal ≤
        M_data) ∧
      (∀ n, (μsPosSeq n Ω).toReal ≤ M_data) ∧
      (∀ n, (μsNegSeq n Ω).toReal ≤ M_data) ∧
      (∀ n, ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
        Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
        |(∫ x in Ω, ψ x ∂(μ₀PosSeq n)) - (∫ x in Ω, ψ x ∂(μ₀NegSeq n))| ≤ B * M_data) := by
  have hfSeq : ∀ n, IntegrableOn (fSeq n) Ω volume :=
    fun n ↦ (isSignedCapacityDecomp_iff.mp (hdSeq n)).2.2.2.2.2.2.2.2.2.1
  have hf : IntegrableOn f Ω volume :=
    (isSignedCapacityDecomp_iff.mp hdLim).2.2.2.2.2.2.2.2.2.1
  have hg_lp : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
    (isSignedCapacityDecomp_iff.mp hdLim).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C_f, hCf_nn, hCf_le, -⟩ :=
    exists_weakL1_bounds_and_equiIntegrable (μ := volume.restrict Ω) hfSeq hf hf_weak
  obtain ⟨C_g, hCg⟩ := hg_bdd
  have hCg' : ∀ n φ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, |φ x| ≤ 1) →
      |∫ x in Ω, (fderiv ℝ φ x) (gSeq n x) ∂volume| ≤ max C_g 0 :=
    fun n φ h1 h2 h3 h4 ↦ (hCg n φ h1 h2 h3 h4).trans (le_max_left _ _)
  have hTV : ∀ n, ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂(μ₀PosSeq n)) - (∫ x in Ω, ψ x ∂(μ₀NegSeq n))| ≤
        B * (C_f + max C_g 0) := by
    intro n ψ B hψm hB hψb
    have hd_n := isSignedCapacityDecomp_iff.mp (hdSeq n)
    have : IsFiniteMeasure ((μ₀PosSeq n).restrict Ω) := hd_n.1
    have : IsFiniteMeasure ((μ₀NegSeq n).restrict Ω) := hd_n.2.1
    refine abs_sub_integral_le_of_contDiff_one (μPos := μ₀PosSeq n) (μNeg := μ₀NegSeq n) hΩ
      (fun φ hcd hcs hts hbdd ↦ ?_) hψm hB hψb
    rw [hd_n.2.2.2.2.2.2.2.2.2.2.2 φ hcd hcs hts]
    have h1 : |∫ x in Ω, fSeq n x * φ x ∂volume| ≤ C_f := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in Ω, fSeq n x * φ x ∂volume‖
          ≤ ∫ x in Ω, ‖fSeq n x * φ x‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, |fSeq n x| ∂volume := by
            refine integral_mono ?_ (hfSeq n).abs fun x ↦ ?_
            · exact ((hfSeq n).abs.mono ((hfSeq n).aestronglyMeasurable.mul
                hcd.continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
                  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs, abs_abs]
                  exact mul_le_of_le_one_right (abs_nonneg _) (hbdd x))).norm
            · rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (hbdd x)
        _ ≤ C_f := hCf_le n
    linarith [abs_add_le (∫ x in Ω, fSeq n x * φ x ∂volume)
      (∫ x in Ω, (fderiv ℝ φ x) (gSeq n x) ∂volume), hCg' n φ hcd hcs hts hbdd]
  have hmass_bdd : ∀ (νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N)))
      (ν : Measure (EuclideanSpace ℝ (Fin N))),
      TendstoNarrowOn Ω atTop νSeq ν → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (νSeq n Ω).toReal ≤ C :=
    fun νSeq ν hnar ↦ by
      have ht := (tendstoNarrowOn_iff.mp hnar) (fun _ ↦ (1 : ℝ)) continuous_const
        ⟨1, fun _ ↦ by norm_num⟩
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at ht
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).subset_closedBall 0
      refine ⟨max C 0, le_max_right _ _, fun n ↦ ?_⟩
      have hn : |(νSeq n Ω).toReal| ≤ C := by
        simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hC (mem_range_self n)
      exact (le_abs_self _).trans (hn.trans (le_max_left _ _))
  obtain ⟨CsP, hCsP_nn, hCsP⟩ := hmass_bdd μsPosSeq μsPos hμsPos
  obtain ⟨CsN, hCsN_nn, hCsN⟩ := hmass_bdd μsNegSeq μsNeg hμsNeg
  set qE := ENNReal.ofReal (p / (p - 1))
  have hqE_ge : (1 : ℝ≥0∞) ≤ qE :=
    ENNReal.one_le_ofReal.mpr ((one_le_div (sub_pos.mpr hp1)).mpr (by linarith))
  have hg_diff_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (eLpNorm (fun x ↦ gSeq n x - g x) qE (volume.restrict Ω)).toReal ≤ C := by
    have hreal : Tendsto (fun n ↦ (eLpNorm (fun x ↦ gSeq n x - g x) qE
        (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hg_conv
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hreal).subset_closedBall 0
    refine ⟨max C 0, le_max_right _ _, fun n ↦ ?_⟩
    have hn := hC (mem_range_self n)
    simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans (hn.trans (le_max_left _ _))
  obtain ⟨Cd, hCd_nn, hCd⟩ := hg_diff_bdd
  let C_gLp : ℝ := Cd + (eLpNorm g qE (volume.restrict Ω)).toReal
  have hg_norm_le : ∀ n, (eLpNorm (gSeq n) qE (volume.restrict Ω)).toReal ≤ C_gLp := fun n ↦ by
    have hg_n := (isSignedCapacityDecomp_iff.mp (hdSeq n)).2.2.2.2.2.2.2.2.2.2.1
    have hadd : (fun x ↦ gSeq n x - g x) + g = gSeq n := funext fun x ↦ by simp
    have hle : eLpNorm (gSeq n) qE (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ gSeq n x - g x) qE (volume.restrict Ω) +
        eLpNorm g qE (volume.restrict Ω) := by
      simpa only [hadd] using eLpNorm_add_le (f := fun x ↦ gSeq n x - g x) (g := g)
        (p := qE) (μ := volume.restrict Ω) hqE_ge
    have htop1 : eLpNorm (fun x ↦ gSeq n x - g x) qE (volume.restrict Ω) ≠ ⊤ :=
      (hg_n.sub hg_lp).eLpNorm_lt_top.ne
    have htop2 : eLpNorm g qE (volume.restrict Ω) ≠ ⊤ := hg_lp.eLpNorm_lt_top.ne
    calc (eLpNorm (gSeq n) qE (volume.restrict Ω)).toReal
        ≤ (eLpNorm (fun x ↦ gSeq n x - g x) qE (volume.restrict Ω) +
            eLpNorm g qE (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop1, htop2⟩) hle
      _ = (eLpNorm (fun x ↦ gSeq n x - g x) qE (volume.restrict Ω)).toReal +
            (eLpNorm g qE (volume.restrict Ω)).toReal := ENNReal.toReal_add htop1 htop2
      _ ≤ Cd + (eLpNorm g qE (volume.restrict Ω)).toReal := add_le_add (hCd n) le_rfl
  let M_data := max (C_f + max C_g 0) (max C_gLp (max CsP CsN))
  have hM_nn : 0 ≤ M_data := (by positivity : 0 ≤ C_f + max C_g 0).trans (le_max_left _ _)
  refine ⟨M_data, hM_nn, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ψ B hψm hB hψb ↦ ?_⟩
  · exact (hCf_le n).trans ((le_add_of_nonneg_right (le_max_right _ _)).trans (le_max_left _ _))
  · exact (hg_norm_le n).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hCsP n).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hCsN n).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hTV n hψm hB hψb).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hB)

end WeakL1AndDataBounds

/-! ### 2. Flux Integrability, $C^1$ Product Rule, and Canonical Solution Components -/

section CanonicalComponents

variable {N : ℕ}

/-- If `g ∈ L^p(μ)`, then `pLaplaceVec p ∘ g ∈ L^{p/(p-1)}(μ)` for `1 < p`. -/
public theorem memLp_pLaplaceVec_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {p : ℝ} (hp : 1 < p) {g : α → E}
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    MemLp (fun x ↦ pLaplaceVec p (g x)) (ENNReal.ofReal (p / (p - 1))) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hasm : AEStronglyMeasurable (fun x ↦ pLaplaceVec p (g x)) μ :=
    (continuous_pLaplaceVec hp).comp_aestronglyMeasurable hg.aestronglyMeasurable
  rw [memLp_iff,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hasm,
    ENNReal.toReal_ofReal hq0.le]
  have heq : ∫⁻ x, ‖pLaplaceVec p (g x)‖ₑ ^ (p / (p - 1)) ∂μ = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, norm_pLaplaceVec hp,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
      ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp1.ne',
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [heq]
  have hlt : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ < ⊤ := by
    have := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at this
    by_contra htop
    push Not at htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at this
    exact lt_irrefl _ this
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

/-- Product of `h(w)` (with `h ∈ C^1` bounded and bounded derivative, not necessarily vanishing at
`0`) with a bounded `HasWeakDirichletGrad` function `φ` is `HasWeakDirichletGrad`. -/
public theorem hasWeakDirichletGrad_mul_comp_contDiff {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) (hφ : HasWeakDirichletGrad p Ω φ gφ)
    {h : ℝ → ℝ} (hh_cd : ContDiff ℝ 1 h)
    {Mh Dh Mφ : ℝ} (hMh : 0 ≤ Mh) (hDh : 0 ≤ Dh) (hMφ : 0 ≤ Mφ)
    (hh_b : ∀ t, |h t| ≤ Mh) (hh_db : ∀ t, |deriv h t| ≤ Dh) (hφ_b : ∀ x, |φ x| ≤ Mφ) :
    HasWeakDirichletGrad p Ω (fun x ↦ h (w x) * φ x)
      (Ω.indicator fun x ↦ (deriv h (w x) * φ x) • gw x + h (w x) • gφ x) := by
  let h₁ : ℝ → ℝ := fun t ↦ h t - h 0
  have hh₁_cd : ContDiff ℝ 1 h₁ := hh_cd.sub contDiff_const
  have hh₁_deriv : ∀ t, deriv h₁ t = deriv h t := fun t ↦ deriv_sub_const (h 0)
  have hh₁_hw := hw.comp_contDiff_zero hp hΩ hh₁_cd (sub_self (h 0)) hDh
    (fun t ↦ by rw [hh₁_deriv]; exact hh_db t)
  have hprod := hh₁_hw.mul_bounded hp hΩ hΩb hφ (by positivity : 0 ≤ 2 * Mh) hMφ
    (fun x ↦ by linarith [abs_sub (h (w x)) (h 0), hh_b (w x), hh_b 0]) hφ_b
  have hcomb := hprod.add' hp hΩ (hφ.smul' hp hΩ (h 0))
  have hfun : (fun x ↦ h₁ (w x) * φ x) + (h 0 • φ) = fun x ↦ h (w x) * φ x := funext fun x ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁]; ring
  rw [hfun] at hcomb
  refine hcomb.congr_grad hp hΩ ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  simp only [Pi.add_apply, Pi.smul_apply, indicator_of_mem hx, hh₁_deriv, h₁, sub_smul,
    smul_smul, mul_comm (φ x) (deriv h (w x))]
  abel

/-- Integration against a measure `lam` concentrated on `{x ∈ Ω | u x = a}` evaluates any
function constant with value `c` on that level set to `c * (lam Ω).toReal`. -/
public theorem setIntegral_eq_const_mul_toReal_of_concentrated {α β : Type*} [MeasurableSpace α]
    {Ω : Set α} {u : α → β} {a : β} {lam : Measure α}
    (hconc : lam {x | x ∈ Ω ∧ u x = a}ᶜ = 0)
    {φ : α → ℝ} {c : ℝ} (hconst : ∀ x ∈ Ω, u x = a → φ x = c) :
    ∫ x in Ω, φ x ∂lam = c * (lam Ω).toReal := by
  have hae : φ =ᵐ[lam.restrict Ω] fun _ ↦ c := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x | ¬ φ x = c} ⊆ {x | x ∈ Ω ∧ u x = a}ᶜ :=
      fun x hx hmem ↦ hx (hconst x hmem.1 hmem.2)
    exact measure_mono_null hsub (nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ _).trans_eq hconc))
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]

/-- Narrow convergence `TendstoNarrowOn Ω l μSeq μ` implies convergence of total masses
`(μSeq i Ω).toReal → (μ Ω).toReal`. -/
public theorem tendsto_measure_toReal_of_tendstoNarrowOn {ι : Type*} {l : Filter ι}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μSeq : ι → Measure (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (h : TendstoNarrowOn Ω l μSeq μ) :
    Tendsto (fun i ↦ (μSeq i Ω).toReal) l (𝓝 (μ Ω).toReal) := by
  simpa [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] using
    (tendstoNarrowOn_iff.mp h) (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by norm_num⟩

variable {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
  {f : EuclideanSpace ℝ (Fin N) → ℝ}
  {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {u : EuclideanSpace ℝ (Fin N) → EReal}

/-- Canonical generalized gradient `∇u` extracted from `IsSignedRenormalizedPLaplaceSol`. -/
@[expose] public def renormGradU
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
  hu.2.2.2.2.choose

/-- Canonical truncation gradients `∇T_k(u)` (`k > 0`) extracted from
`IsSignedRenormalizedPLaplaceSol`. -/
@[expose] public def renormGradTrunc
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
  hu.2.2.2.2.choose_spec.choose

/-- Canonical positive renormalized level measures `λ_k^+` extracted from
`IsSignedRenormalizedPLaplaceSol`. -/
@[expose] public def renormLamPos
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    ℝ → Measure (EuclideanSpace ℝ (Fin N)) :=
  hu.2.2.2.2.choose_spec.choose_spec.choose

/-- Canonical negative renormalized level measures `λ_k^-` extracted from
`IsSignedRenormalizedPLaplaceSol`. -/
@[expose] public def renormLamNeg
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    ℝ → Measure (EuclideanSpace ℝ (Fin N)) :=
  hu.2.2.2.2.choose_spec.choose_spec.choose_spec.choose

private theorem renorm_spec
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    AEStronglyMeasurable (renormGradU hu) (volume.restrict Ω) ∧
    (∀ k : ℝ, 0 < k →
      HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (renormGradTrunc hu k) ∧
      renormGradTrunc hu k =ᵐ[volume.restrict Ω]
        fun x ↦ if ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal) then renormGradU hu x else 0) ∧
    (∀ r : ℝ, 1 < r → r < (N : ℝ) / ((N : ℝ) - 1) →
      MemLp (fun x ↦ pLaplaceVec p (renormGradU hu x)) (ENNReal.ofReal r) (volume.restrict Ω)) ∧
    (∀ k : ℝ, 0 < k →
      IsFiniteMeasure ((renormLamPos hu k).restrict Ω) ∧
      IsFiniteMeasure ((renormLamNeg hu k).restrict Ω) ∧
      IsPCapDiffuseOn p Ω (renormLamPos hu k) ∧ IsPCapDiffuseOn p Ω (renormLamNeg hu k) ∧
      (renormLamPos hu k) {x | x ∈ Ω ∧ u x = (k : EReal)}ᶜ = 0 ∧
      (renormLamNeg hu k) {x | x ∈ Ω ∧ u x = ((-k : ℝ) : EReal)}ᶜ = 0) ∧
    TendstoNarrowOn Ω atTop (renormLamPos hu) μsPos ∧
    TendstoNarrowOn Ω atTop (renormLamNeg hu) μsNeg ∧
    ∀ k : ℝ, 0 < k → ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)},
          ⟪pLaplaceVec p (renormGradU hu x), gradPhi x⟫_ℝ ∂volume) -
        (∫ x in Ω, φ x ∂(renormLamPos hu k)) + (∫ x in Ω, φ x ∂(renormLamNeg hu k)) =
      (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, φ x ∂μ₀Pos) -
        (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, φ x ∂μ₀Neg) :=
  hu.2.2.2.2.choose_spec.choose_spec.choose_spec.choose_spec

/-- Strong a.e.-measurability of `renormGradU hu` on `Ω`. -/
@[fun_prop] public theorem aestronglyMeasurable_renormGradU
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    AEStronglyMeasurable (renormGradU hu) (volume.restrict Ω) :=
  (renorm_spec hu).1

/-- Weak Dirichlet gradient membership `T_k(u) ∈ W_0^{1,p}(Ω)` with gradient
`renormGradTrunc hu k` for `k > 0`. -/
public theorem hasWeakDirichletGrad_renormGradTrunc
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) :
    HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (renormGradTrunc hu k) :=
  ((renorm_spec hu).2.1 k hk).1

/-- Consistency `renormGradTrunc hu k = 1_{-k ≤ u ≤ k} renormGradU hu` a.e. on `Ω`. -/
public theorem renormGradTrunc_ae
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) :
    renormGradTrunc hu k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal) then renormGradU hu x else 0 :=
  ((renorm_spec hu).2.1 k hk).2

/-- Boccardo–Gallouët flux regularity `J_p(renormGradU hu) ∈ L^r(Ω)` for
`1 < r < N / (N - 1)`. -/
public theorem memLp_pLaplaceVec_renormGradU
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {r : ℝ} (hr1 : 1 < r) (hrN : r < (N : ℝ) / ((N : ℝ) - 1)) :
    MemLp (fun x ↦ pLaplaceVec p (renormGradU hu x)) (ENNReal.ofReal r) (volume.restrict Ω) :=
  (renorm_spec hu).2.2.1 r hr1 hrN

/-- Finiteness of `(renormLamPos hu k).restrict Ω` for `k > 0`. -/
public theorem isFiniteMeasure_renormLamPos
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) : IsFiniteMeasure ((renormLamPos hu k).restrict Ω) :=
  ((renorm_spec hu).2.2.2.1 k hk).1

/-- Finiteness of `(renormLamNeg hu k).restrict Ω` for `k > 0`. -/
public theorem isFiniteMeasure_renormLamNeg
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) : IsFiniteMeasure ((renormLamNeg hu k).restrict Ω) :=
  ((renorm_spec hu).2.2.2.1 k hk).2.1

/-- `p`-capacity diffuseness of `renormLamPos hu k` on `Ω` for `k > 0`. -/
public theorem isPCapDiffuseOn_renormLamPos
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) : IsPCapDiffuseOn p Ω (renormLamPos hu k) :=
  ((renorm_spec hu).2.2.2.1 k hk).2.2.1

/-- `p`-capacity diffuseness of `renormLamNeg hu k` on `Ω` for `k > 0`. -/
public theorem isPCapDiffuseOn_renormLamNeg
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) : IsPCapDiffuseOn p Ω (renormLamNeg hu k) :=
  ((renorm_spec hu).2.2.2.1 k hk).2.2.2.1

/-- Concentration of `renormLamPos hu k` on `{x ∈ Ω | u x = k}` for `k > 0`. -/
public theorem concentrated_renormLamPos
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) : (renormLamPos hu k) {x | x ∈ Ω ∧ u x = (k : EReal)}ᶜ = 0 :=
  ((renorm_spec hu).2.2.2.1 k hk).2.2.2.2.1

/-- Concentration of `renormLamNeg hu k` on `{x ∈ Ω | u x = -k}` for `k > 0`. -/
public theorem concentrated_renormLamNeg
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) :
    (renormLamNeg hu k) {x | x ∈ Ω ∧ u x = ((-k : ℝ) : EReal)}ᶜ = 0 :=
  ((renorm_spec hu).2.2.2.1 k hk).2.2.2.2.2

/-- Narrow convergence `renormLamPos hu k → μsPos` on `Ω` as `k → ∞`. -/
public theorem tendstoNarrowOn_renormLamPos
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    TendstoNarrowOn Ω atTop (renormLamPos hu) μsPos :=
  (renorm_spec hu).2.2.2.2.1

/-- Narrow convergence `renormLamNeg hu k → μsNeg` on `Ω` as `k → ∞`. -/
public theorem tendstoNarrowOn_renormLamNeg
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    TendstoNarrowOn Ω atTop (renormLamNeg hu) μsNeg :=
  (renorm_spec hu).2.2.2.2.2.1

/-- Renormalized variational identity at height `k > 0` for the canonical components of `hu`. -/
public theorem renorm_eq_of_isSignedRenormalizedPLaplaceSol
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi) (hφb : ∃ M : ℝ, ∀ x, |φ x| ≤ M) :
    (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)},
        ⟪pLaplaceVec p (renormGradU hu x), gradPhi x⟫_ℝ ∂volume) -
      (∫ x in Ω, φ x ∂(renormLamPos hu k)) + (∫ x in Ω, φ x ∂(renormLamNeg hu k)) =
    (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, φ x ∂μ₀Pos) -
      (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, φ x ∂μ₀Neg) :=
  (renorm_spec hu).2.2.2.2.2.2 k hk φ gradPhi hφ hφb

/-- Sign-reversal symmetry of `IsSignedRenormalizedPLaplaceSol`: negating `(u, f, g)` and swapping
the positive and negative data measures preserves signed renormalized $p$-Laplace solutions. -/
public theorem isSignedRenormalizedPLaplaceSol_neg (hp : 1 < p) (hΩ : IsOpen Ω)
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    IsSignedRenormalizedPLaplaceSol p Ω μ₀Neg μ₀Pos μsNeg μsPos (-f) (-g) (-u) := by
  refine ⟨continuous_neg.measurable.comp hu.1, ?_, fun x hx ↦ by simp [hu.2.2.1 x hx],
    hu.2.2.2.1.mono fun x ⟨hb, ht⟩ ↦
      ⟨fun h ↦ ht (by simpa using congrArg Neg.neg h),
        fun h ↦ hb (by simpa using congrArg Neg.neg h)⟩,
    -renormGradU hu, fun k ↦ Ω.indicator (-renormGradTrunc hu k),
    renormLamNeg hu, renormLamPos hu,
    (aestronglyMeasurable_renormGradU hu).neg, fun k hk ↦ ⟨?_, ?_⟩, fun r hr1 hrN ↦ ?_,
    fun k hk ↦ ⟨isFiniteMeasure_renormLamNeg hu hk, isFiniteMeasure_renormLamPos hu hk,
      isPCapDiffuseOn_renormLamNeg hu hk, isPCapDiffuseOn_renormLamPos hu hk, ?_, ?_⟩,
    tendstoNarrowOn_renormLamNeg hu, tendstoNarrowOn_renormLamPos hu,
    fun k hk φ gradPhi hφ hφb ↦ ?_⟩
  · rcases isSignedCapacityDecomp_iff.mp hu.2.1 with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine isSignedCapacityDecomp_iff.mpr
      ⟨h2, h1, h4, h3, h6, h5, h8, h7, h9.symm, h10.neg, h11.neg, fun φ hcd hcs hts ↦ ?_⟩
    have hrep := h12 φ hcd hcs hts
    have h1eq : ∫ x in Ω, (-f) x * φ x ∂volume = -(∫ x in Ω, f x * φ x ∂volume) := by
      rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
    have h2eq : ∫ x in Ω, (fderiv ℝ φ x) ((-g) x) ∂volume =
        -(∫ x in Ω, (fderiv ℝ φ x) (g x) ∂volume) := by
      rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
    linarith
  · have hfun : (fun x ↦ symmTruncEReal k ((-u) x)) = -(fun x ↦ symmTruncEReal k (u x)) :=
      funext fun x ↦ symmTruncEReal_neg hk.le (u x)
    rw [hfun]
    exact (hasWeakDirichletGrad_renormGradTrunc hu hk).neg hp hΩ
  · filter_upwards [renormGradTrunc_ae hu hk, ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
    rw [indicator_of_mem hxΩ, Pi.neg_apply, hgt]
    have hiff : (((-k : ℝ) : EReal) ≤ (-u) x ∧ (-u) x ≤ (k : EReal)) ↔
        (((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal)) := by
      simp only [Pi.neg_apply, EReal.coe_neg]
      constructor <;> rintro ⟨a, b⟩
      · exact ⟨by simpa using EReal.neg_le_neg_iff.mpr b, by simpa using EReal.neg_le_neg_iff.mpr a⟩
      · exact ⟨by simpa using EReal.neg_le_neg_iff.mpr b, by simpa using EReal.neg_le_neg_iff.mpr a⟩
    by_cases h : ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal)
    · have h' := hiff.mpr h
      simp only [Pi.neg_apply] at h' ⊢
      simp only [h, h', and_self, ↓reduceIte]
    · have h' : ¬(((-k : ℝ) : EReal) ≤ (-u) x ∧ (-u) x ≤ (k : EReal)) := mt hiff.mp h
      simp only [Pi.neg_apply] at h' ⊢
      simp only [h, h', ↓reduceIte, neg_zero]
  · convert (memLp_pLaplaceVec_renormGradU hu hr1 hrN).neg using 1
    ext x
    simp [pLaplaceVec_neg]
  · have heq : {x | x ∈ Ω ∧ (-u) x = (k : EReal)}ᶜ =
        {x | x ∈ Ω ∧ u x = ((-k : ℝ) : EReal)}ᶜ := by
      ext x; simp only [mem_compl_iff, mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg]
      exact not_congr (and_congr_right fun _ ↦
        ⟨fun h ↦ by simpa using congrArg Neg.neg h, fun h ↦ by simp [h]⟩)
    rw [heq]; exact concentrated_renormLamNeg hu hk
  · have heq : {x | x ∈ Ω ∧ (-u) x = ((-k : ℝ) : EReal)}ᶜ =
        {x | x ∈ Ω ∧ u x = (k : EReal)}ᶜ := by
      ext x; simp only [mem_compl_iff, mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg]
      exact not_congr (and_congr_right fun _ ↦
        ⟨fun h ↦ by simpa using congrArg Neg.neg h, fun h ↦ by simp [h]⟩)
    rw [heq]; exact concentrated_renormLamPos hu hk
  · have hset : {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < (-u) y ∧ (-u) y < (k : EReal)} =
        {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)} := by
      ext y; simp only [mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg]
      refine and_congr_right fun _ ↦ ⟨fun ⟨a, b⟩ ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
      · exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr b, by simpa using EReal.neg_lt_neg_iff.mpr a⟩
      · exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr b, by simpa using EReal.neg_lt_neg_iff.mpr a⟩
    have hreq := renorm_eq_of_isSignedRenormalizedPLaplaceSol hu hk hφ hφb
    rw [hset]
    have hgrad : ∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)},
        ⟪pLaplaceVec p ((-renormGradU hu) x), gradPhi x⟫_ℝ ∂volume =
        -(∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)},
          ⟪pLaplaceVec p (renormGradU hu x), gradPhi x⟫_ℝ ∂volume) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [Pi.neg_apply, pLaplaceVec_neg, inner_neg_left])
    linarith

/-- Any weak Dirichlet gradient of `T_k(u)` agrees `volume`-a.e. on `Ω` with
`renormGradTrunc hu k`. -/
public theorem renormGradTrunc_ae_eq_of_hasWeakDirichletGrad (hp : 1 < p) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k)
    {gradTruncK : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hgt : HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) gradTruncK) :
    renormGradTrunc hu k =ᵐ[volume.restrict Ω] gradTruncK :=
  (ae_eq_of_ae_eq hp hΩ hΩb (hasWeakDirichletGrad_renormGradTrunc hu hk) hgt EventuallyEq.rfl).1

/-- Almost-everywhere uniqueness of `renormGradU hu` on `Ω`: any vector field `gradU'` consistent
with `renormGradTrunc hu k` for all `k > 0` agrees with `renormGradU hu` `volume`-a.e. on `Ω`. -/
public theorem renormGradU_ae_eq_of_trunc
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {gradU' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hgt : ∀ k : ℝ, 0 < k →
      renormGradTrunc hu k =ᵐ[volume.restrict Ω]
        fun x ↦ if ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal) then gradU' x else 0) :
    renormGradU hu =ᵐ[volume.restrict Ω] gradU' := by
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ n : ℕ,
      (if ((-((n : ℝ) + 1) : ℝ) : EReal) ≤ u x ∧ u x ≤ (((n : ℝ) + 1 : ℝ) : EReal) then
          renormGradU hu x else 0) =
      (if ((-((n : ℝ) + 1) : ℝ) : EReal) ≤ u x ∧ u x ≤ (((n : ℝ) + 1 : ℝ) : EReal) then
          gradU' x else 0) :=
    ae_all_iff.mpr fun n ↦
      (renormGradTrunc_ae hu (by positivity : (0 : ℝ) < (n : ℝ) + 1)).symm.trans
        (hgt ((n : ℝ) + 1) (by positivity))
  filter_upwards [hu.2.2.2.1, hall] with x ⟨hbot, htop⟩ hnx
  obtain ⟨n, hn⟩ := exists_nat_ge |(u x).toReal|
  have hcoe : u x = ((u x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  have hle : ((-((n : ℝ) + 1) : ℝ) : EReal) ≤ u x ∧ u x ≤ (((n : ℝ) + 1 : ℝ) : EReal) := by
    rw [hcoe, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩
  have hEq := hnx n
  simp only [hle, and_self, ↓reduceIte] at hEq
  exact hEq

/-- Sign-reversal transformation of `renormGradTrunc` on `Ω` (almost everywhere). -/
public theorem renormGradTrunc_neg_ae (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {k : ℝ} (hk : 0 < k) :
    renormGradTrunc (isSignedRenormalizedPLaplaceSol_neg hp hΩ hu) k =ᵐ[volume.restrict Ω]
      -(renormGradTrunc hu k) := by
  have hgt_neg : HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k ((-u) x))
      (Ω.indicator (-renormGradTrunc hu k)) := by
    have hfun : (fun x ↦ symmTruncEReal k ((-u) x)) = -(fun x ↦ symmTruncEReal k (u x)) :=
      funext fun x ↦ symmTruncEReal_neg hk.le (u x)
    rw [hfun]
    exact (hasWeakDirichletGrad_renormGradTrunc hu hk).neg hp hΩ
  exact (renormGradTrunc_ae_eq_of_hasWeakDirichletGrad hp hΩ hΩb
      (isSignedRenormalizedPLaplaceSol_neg hp hΩ hu) hk hgt_neg).trans
    (indicator_ae_eq_restrict hΩ.measurableSet _)

/-- Sign-reversal transformation of `renormGradU` on `Ω` (almost everywhere). -/
public theorem renormGradU_neg_ae (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u) :
    renormGradU (isSignedRenormalizedPLaplaceSol_neg hp hΩ hu) =ᵐ[volume.restrict Ω]
      -(renormGradU hu) := by
  refine renormGradU_ae_eq_of_trunc (isSignedRenormalizedPLaplaceSol_neg hp hΩ hu) fun k hk ↦ ?_
  filter_upwards [renormGradTrunc_neg_ae hp hΩ hΩb hu hk, renormGradTrunc_ae hu hk] with x hneg hgt
  rw [hneg, Pi.neg_apply, hgt]
  have hiff : (((-k : ℝ) : EReal) ≤ (-u) x ∧ (-u) x ≤ (k : EReal)) ↔
      (((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal)) := by
    simp only [Pi.neg_apply, EReal.coe_neg]
    constructor <;> rintro ⟨a, b⟩
    · exact ⟨by simpa using EReal.neg_le_neg_iff.mpr b, by simpa using EReal.neg_le_neg_iff.mpr a⟩
    · exact ⟨by simpa using EReal.neg_le_neg_iff.mpr b, by simpa using EReal.neg_le_neg_iff.mpr a⟩
  by_cases h : ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal)
  · have h' := hiff.mpr h
    simp only [Pi.neg_apply] at h' ⊢
    simp only [h, h', and_self, ↓reduceIte]
  · have h' : ¬(((-k : ℝ) : EReal) ≤ (-u) x ∧ (-u) x ≤ (k : EReal)) := mt hiff.mp h
    simp only [Pi.neg_apply] at h' ⊢
    simp only [h, h', ↓reduceIte, neg_zero]

end CanonicalComponents

/-! ### 3. Core Single-Solution Renormalized Estimates -/

section SingleSolutionEstimates

variable {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
  {f : EuclideanSpace ℝ (Fin N) → ℝ}
  {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {u : EuclideanSpace ℝ (Fin N) → EReal}

/-- The generalized gradient `renormGradU hu` vanishes a.e. on level sets `{u = ±k}`, so
`renormGradTrunc hu k` agrees a.e. with `1_{-k < u < k} • renormGradU hu` on `Ω`. -/
public theorem gradTrunc_ae_strict
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {k : ℝ} (hk : 0 < k) :
    renormGradTrunc hu k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal) then renormGradU hu x else 0 := by
  have hk1 : 0 < k + 1 := by linarith
  have hlvP := gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp hΩ hΩb
    (hasWeakDirichletGrad_renormGradTrunc hu hk1) k
  have hlvN := gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp hΩ hΩb
    (hasWeakDirichletGrad_renormGradTrunc hu hk1) (-k)
  filter_upwards [renormGradTrunc_ae hu hk, renormGradTrunc_ae hu hk1, hlvP, hlvN] with
    x htk htk1 hP hN
  rw [htk]
  by_cases hst : ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)
  · simp only [hst, hst.1.le, hst.2.le, and_self, ↓reduceIte]
  · simp only [hst, ↓reduceIte]
    by_cases hle : ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal)
    · simp only [hle, and_self, ↓reduceIte]
      have hmid : ((-(k + 1) : ℝ) : EReal) ≤ u x ∧ u x ≤ ((k + 1 : ℝ) : EReal) :=
        ⟨(EReal.coe_le_coe_iff.mpr (by linarith)).trans hle.1,
          hle.2.trans (EReal.coe_le_coe_iff.mpr (by linarith))⟩
      simp only [htk1, hmid, and_self, ↓reduceIte] at hP hN
      rcases hle.1.eq_or_lt with h1 | h1
      · refine hN ?_
        rw [← h1, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
          max_eq_right (by linarith)]
      · rcases hle.2.eq_or_lt with h2 | h2
        · refine hP ?_
          rw [h2, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
            max_eq_right (by linarith)]
        · exact absurd ⟨h1, h2⟩ hst
    · simp only [hle, ↓reduceIte]

/-- Linear truncation energy bound: if `μ₀Pos - μ₀Neg` has Hahn total variation at most `C_TV`,
then `∫_Ω ‖∇T_k(u)‖ ^ p ≤ k * ((μsPos Ω).toReal + (μsNeg Ω).toReal + C_TV)` for all `k > 0`. -/
public theorem integral_norm_gradTrunc_rpow_le
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {C_TV : ℝ}
    (hTV : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂μ₀Pos) - (∫ x in Ω, ψ x ∂μ₀Neg)| ≤ B * C_TV)
    {k : ℝ} (hk : 0 < k) :
    ∫ x in Ω, ‖renormGradTrunc hu k x‖ ^ p ∂volume ≤
      k * ((μsPos Ω).toReal + (μsNeg Ω).toReal + C_TV) := by
  have hbound_M : ∀ M : ℝ, k < M →
      ∫ x in Ω, ‖renormGradTrunc hu k x‖ ^ p ∂volume ≤
        k * ((renormLamPos hu M Ω).toReal + (renormLamNeg hu M Ω).toReal + C_TV) := fun M hM ↦ by
    have hMpos : 0 < M := hk.trans hM
    let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal k (u x)
    have hreq := renorm_eq_of_isSignedRenormalizedPLaplaceSol hu hMpos
      (hasWeakDirichletGrad_renormGradTrunc hu hk) ⟨k, fun x ↦ abs_symmTruncEReal_le hk.le (u x)⟩
    set S_M : Set (EuclideanSpace ℝ (Fin N)) :=
      {y | y ∈ Ω ∧ ((-M : ℝ) : EReal) < u y ∧ u y < (M : EReal)}
    have hSM_m : MeasurableSet S_M :=
      hΩ.measurableSet.inter ((measurableSet_lt measurable_const hu.1).inter
        (measurableSet_lt hu.1 measurable_const))
    have hSM_sub : S_M ⊆ Ω := fun _ hx ↦ hx.1
    have hgrad_eq : ∫ x in S_M, ⟪pLaplaceVec p (renormGradU hu x),
          renormGradTrunc hu k x⟫_ℝ ∂volume =
        ∫ x in Ω, ‖renormGradTrunc hu k x‖ ^ p ∂volume := by
      have h_ind : ∫ x in S_M, ⟪pLaplaceVec p (renormGradU hu x),
            renormGradTrunc hu k x⟫_ℝ ∂volume =
          ∫ x in Ω, S_M.indicator (fun x ↦ ⟪pLaplaceVec p (renormGradU hu x),
            renormGradTrunc hu k x⟫_ℝ) x ∂volume := by
        rw [setIntegral_indicator hSM_m, inter_eq_right.mpr hSM_sub]
      rw [h_ind]
      refine integral_congr_ae ?_
      filter_upwards [gradTrunc_ae_strict hu hp hΩ hΩb hk, ae_restrict_mem hΩ.measurableSet] with
        x hgt hxΩ
      by_cases hk_in : ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)
      · have hxSM : x ∈ S_M := ⟨hxΩ,
          (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hk_in.1,
          hk_in.2.trans (EReal.coe_lt_coe_iff.mpr hM)⟩
        rw [indicator_of_mem hxSM, hgt]
        simp only [hk_in, and_self, ↓reduceIte, inner_pLaplaceVec_self hp]
      · rw [hgt]
        simp only [hk_in, ↓reduceIte, norm_zero, Real.zero_rpow (zero_lt_one.trans hp).ne']
        by_cases hxSM : x ∈ S_M
        · rw [indicator_of_mem hxSM, hgt]
          simp only [hk_in, ↓reduceIte, inner_zero_right]
        · rw [indicator_of_notMem hxSM]
    have hlamP : ∫ x in Ω, φ x ∂(renormLamPos hu M) = k * (renormLamPos hu M Ω).toReal :=
      setIntegral_eq_const_mul_toReal_of_concentrated (concentrated_renormLamPos hu hMpos)
        fun x _ hx ↦ by
          dsimp only [φ]; rw [hx, symmTruncEReal_coe, symmTrunc_def, min_eq_left hM.le,
            max_eq_right (by linarith)]
    have hlamN : ∫ x in Ω, φ x ∂(renormLamNeg hu M) = (-k) * (renormLamNeg hu M Ω).toReal :=
      setIntegral_eq_const_mul_toReal_of_concentrated (concentrated_renormLamNeg hu hMpos)
        fun x _ hx ↦ by
          dsimp only [φ]; rw [hx, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
            max_eq_left (by linarith)]
    have hRHS_eq : (∫ x in S_M, φ x ∂μ₀Pos) - (∫ x in S_M, φ x ∂μ₀Neg) =
        (∫ x in Ω, S_M.indicator φ x ∂μ₀Pos) - (∫ x in Ω, S_M.indicator φ x ∂μ₀Neg) := by
      congr 1 <;> rw [setIntegral_indicator hSM_m, inter_eq_right.mpr hSM_sub]
    have hψm : Measurable (S_M.indicator φ) :=
      ((continuous_symmTruncEReal hk.le).measurable.comp hu.1).indicator hSM_m
    have hψb : ∀ x, |S_M.indicator φ x| ≤ k := fun x ↦ by
      by_cases hx : x ∈ S_M
      · rw [indicator_of_mem hx]; exact abs_symmTruncEReal_le hk.le _
      · rw [indicator_of_notMem hx, abs_zero]; exact hk.le
    have hRHS_le := (le_abs_self _).trans (hTV hψm hk.le hψb)
    rw [hgrad_eq, hlamP, hlamN, hRHS_eq] at hreq
    linarith
  have htend : Tendsto
      (fun M ↦ k * ((renormLamPos hu M Ω).toReal + (renormLamNeg hu M Ω).toReal + C_TV))
      atTop (𝓝 (k * ((μsPos Ω).toReal + (μsNeg Ω).toReal + C_TV))) :=
    tendsto_const_nhds.mul
      (((tendsto_measure_toReal_of_tendstoNarrowOn (tendstoNarrowOn_renormLamPos hu)).add
        (tendsto_measure_toReal_of_tendstoNarrowOn (tendstoNarrowOn_renormLamNeg hu))).add
        tendsto_const_nhds)
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨k + 1, fun M hM ↦ hbound_M M (by linarith)⟩)

/-- Every finite `p`-capacity diffuse measure `ν` gives zero mass to `{x ∈ Ω | u x = ±∞}` for a
signed renormalized solution `u`. -/
public theorem ae_ne_bot_and_top
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) :
    ∀ᵐ x ∂(ν.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤ := by
  have hd := isSignedCapacityDecomp_iff.mp hu.2.1
  have : IsFiniteMeasure (μ₀Pos.restrict Ω) := hd.1
  have : IsFiniteMeasure (μ₀Neg.restrict Ω) := hd.2.1
  set C₀ := (μ₀Pos Ω).toReal + (μ₀Neg Ω).toReal
  have hTV0 : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂μ₀Pos) - (∫ x in Ω, ψ x ∂μ₀Neg)| ≤ B * C₀ := fun {ψ B} hψm hB hψb ↦ by
    have h1 : ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure (μ.restrict Ω)],
        |∫ x in Ω, ψ x ∂μ| ≤ B * (μ Ω).toReal := fun μ _ ↦ by
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in Ω, ψ x ∂μ‖ ≤ ∫ x in Ω, ‖ψ x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ω, B ∂μ := integral_mono
            ((Integrable.of_bound hψm.aestronglyMeasurable B
              (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψb x)).norm)
            (integrable_const B) fun x ↦ by simpa [Real.norm_eq_abs] using hψb x
        _ = B * (μ Ω).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    calc |(∫ x in Ω, ψ x ∂μ₀Pos) - (∫ x in Ω, ψ x ∂μ₀Neg)|
        ≤ |∫ x in Ω, ψ x ∂μ₀Pos| + |∫ x in Ω, ψ x ∂μ₀Neg| := abs_sub _ _
      _ ≤ B * (μ₀Pos Ω).toReal + B * (μ₀Neg Ω).toReal := add_le_add (h1 μ₀Pos) (h1 μ₀Neg)
      _ = B * C₀ := by ring
  set M₀ := (μsPos Ω).toReal + (μsNeg Ω).toReal + C₀
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let base : ℝ := (4 : ℝ) ^ (p / (p - 1))
  have hbase_pos : 0 < base := Real.rpow_pos_of_pos (by norm_num) _
  let kSeq : ℕ → ℝ := fun n ↦ base ^ n
  have hk_pos : ∀ n, 0 < kSeq n := fun n ↦ pow_pos hbase_pos n
  let zSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n ↦ (kSeq n)⁻¹ • fun x ↦ symmTruncEReal (kSeq n) (u x)
  let gzSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun n ↦ Ω.indicator ((kSeq n)⁻¹ • renormGradTrunc hu (kSeq n))
  have hz : ∀ n, HasWeakDirichletGrad p Ω (zSeq n) (gzSeq n) :=
    fun n ↦ (hasWeakDirichletGrad_renormGradTrunc hu (hk_pos n)).smul' hp hΩ (kSeq n)⁻¹
  have hfast : ∀ n, (eLpNorm (gzSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      M₀ ^ (1 / p) * (1 / 4 : ℝ) ^ n := fun n ↦ by
    have hgt_lp : MemLp (renormGradTrunc hu (kSeq n)) (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc hu (hk_pos n))).2.2.1
    have hen := integral_norm_gradTrunc_rpow_le hu hp hΩ hΩb hTV0 (hk_pos n)
    have heq := eLpNorm_toReal_rpow_eq_integral hp0 hgt_lp
    have hnorm_gt : (eLpNorm (renormGradTrunc hu (kSeq n)) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal ≤ (kSeq n * M₀) ^ (1 / p) := by
      have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hen (by positivity :
        (0 : ℝ) ≤ 1 / p)
      rwa [← heq, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
        Real.rpow_one] at h1
    have hsmul : (eLpNorm (gzSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal =
        (kSeq n)⁻¹ * (eLpNorm (renormGradTrunc hu (kSeq n)) (ENNReal.ofReal p)
          (volume.restrict Ω)).toReal := by
      rw [eLpNorm_congr_ae (indicator_ae_eq_restrict hΩ.measurableSet _), eLpNorm_const_smul,
        ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (hk_pos n).le), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (hk_pos n).le)]
    rw [hsmul]
    calc (kSeq n)⁻¹ * (eLpNorm (renormGradTrunc hu (kSeq n)) (ENNReal.ofReal p)
            (volume.restrict Ω)).toReal
        ≤ (kSeq n)⁻¹ * (kSeq n * M₀) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left hnorm_gt (inv_nonneg.mpr (hk_pos n).le)
      _ = M₀ ^ (1 / p) * ((kSeq n)⁻¹ * (kSeq n) ^ (1 / p)) := by
          rw [Real.mul_rpow (hk_pos n).le hM₀_nn]; ring
      _ = M₀ ^ (1 / p) * (1 / 4 : ℝ) ^ n := by
          congr 1
          have hpow : (kSeq n)⁻¹ * (kSeq n) ^ (1 / p) = (kSeq n) ^ (-(p - 1) / p) := by
            rw [← Real.rpow_neg_one (kSeq n), ← Real.rpow_add (hk_pos n)]
            congr 1; field_simp; ring
          rw [hpow]
          calc (base ^ n) ^ (-(p - 1) / p)
              = (base ^ (-(p - 1) / p)) ^ n := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le, mul_comm,
                  Real.rpow_mul hbase_pos.le, Real.rpow_natCast]
            _ = (1 / 4 : ℝ) ^ n := by
                congr 1
                dsimp only [base]
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
                  show p / (p - 1) * (-(p - 1) / p) = -1 by field_simp, Real.rpow_neg_one]
                norm_num
  filter_upwards [ae_tendsto_zero_of_hasWeakDirichletGrad_fast hp.le hΩ hΩb hz
    (Real.rpow_nonneg hM₀_nn _) hfast hν] with x hx
  constructor
  · intro hbot
    have hconst : (fun n ↦ zSeq n x) = fun _ ↦ (-1 : ℝ) := funext fun n ↦ by
      simp only [zSeq, Pi.smul_apply, smul_eq_mul, hbot, symmTruncEReal_bot]
      field_simp [(hk_pos n).ne']
    rw [hconst] at hx
    exact (by norm_num : (-1 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds hx)
  · intro htop
    have hconst : (fun n ↦ zSeq n x) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
      simp only [zSeq, Pi.smul_apply, smul_eq_mul, htop, symmTruncEReal_top]
      field_simp [(hk_pos n).ne']
    rw [hconst] at hx
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hx)

/-- **Compactly supported renormalized test-function identity**: for any `R > 0`, `h ∈ C^1(ℝ)`
vanishing on `{|t| ≥ R}`, and bounded `φ ∈ W_0^{1,p}(Ω)`, testing `h(T_R(u)) φ` at height `R`
annihilates both `renormLamPos hu R` and `renormLamNeg hu R` and pairs the diffuse measure via
`(f, g)`. -/
public theorem renorm_mul_comp_compact
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hh_cd : ContDiff ℝ 1 h)
    (hh_zero : ∀ t : ℝ, R ≤ |t| → h t = 0)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi) {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_b : ∀ x, |φ x| ≤ Mφ) :
    (∫ x in Ω, h (symmTruncEReal R (u x)) *
        ⟪pLaplaceVec p (renormGradTrunc hu R x), gradPhi x⟫_ℝ ∂volume) +
      (∫ x in Ω, deriv h (symmTruncEReal R (u x)) * φ x *
        ‖renormGradTrunc hu R x‖ ^ p ∂volume) =
      (∫ x in Ω, f x * (h (symmTruncEReal R (u x)) * φ x) ∂volume) +
      (∫ x in Ω, ⟪(deriv h (symmTruncEReal R (u x)) * φ x) • renormGradTrunc hu R x +
        h (symmTruncEReal R (u x)) • gradPhi x, g x⟫_ℝ ∂volume) := by
  obtain ⟨Mh, hMh_bound⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hh_cd.continuous.continuousOn
  obtain ⟨Dh, hDh_bound⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (hh_cd.continuous_deriv le_rfl).continuousOn
  have hh_b : ∀ t, |h t| ≤ max Mh 0 := fun t ↦ by
    by_cases ht : |t| ≤ R
    · have hb := hMh_bound t (abs_le.mp ht)
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)
    · rw [hh_zero t (le_of_not_ge ht), abs_zero]; exact le_max_right _ _
  have hh_db : ∀ t, |deriv h t| ≤ max Dh 0 := fun t ↦ by
    by_cases ht : |t| ≤ R
    · have hb := hDh_bound t (abs_le.mp ht)
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)
    · push Not at ht
      have heq : h =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
        exact hh_zero s (le_of_lt hs)
      rw [heq.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ h (symmTruncEReal R (u x)) * φ x
  let gψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ (deriv h (symmTruncEReal R (u x)) * φ x) • renormGradTrunc hu R x +
      h (symmTruncEReal R (u x)) • gradPhi x
  have hψ_hw : HasWeakDirichletGrad p Ω ψ gψ :=
    hasWeakDirichletGrad_mul_comp_contDiff hp hΩ hΩb
      (hasWeakDirichletGrad_renormGradTrunc hu hR) hφ hh_cd
      (le_max_right _ _) (le_max_right _ _) hMφ hh_b hh_db hφ_b
  have hψ_bdd : ∀ x, |ψ x| ≤ max Mh 0 * Mφ := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) (le_max_right _ _)
  have hreq := renorm_eq_of_isSignedRenormalizedPLaplaceSol hu hR hψ_hw ⟨max Mh 0 * Mφ, hψ_bdd⟩
  have hlamP : ∫ x in Ω, ψ x ∂(renormLamPos hu R) = 0 := by
    rw [setIntegral_eq_const_mul_toReal_of_concentrated (concentrated_renormLamPos hu hR)
      (c := 0) (fun x _ hx ↦ by
        dsimp only [ψ]
        rw [hx, symmTruncEReal_coe, symmTrunc_def, min_self, max_eq_right (by linarith),
          hh_zero R (by rw [abs_of_pos hR]), zero_mul]), zero_mul]
  have hlamN : ∫ x in Ω, ψ x ∂(renormLamNeg hu R) = 0 := by
    rw [setIntegral_eq_const_mul_toReal_of_concentrated (concentrated_renormLamNeg hu hR)
      (c := 0) (fun x _ hx ↦ by
        dsimp only [ψ]
        rw [hx, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith), max_self,
          hh_zero (-R) (by rw [abs_neg, abs_of_pos hR]), zero_mul]), zero_mul]
  set SR := {y | y ∈ Ω ∧ ((-R : ℝ) : EReal) < u y ∧ u y < (R : EReal)}
  have hSR_m : MeasurableSet SR :=
    hΩ.measurableSet.inter ((measurableSet_lt measurable_const hu.1).inter
      (measurableSet_lt hu.1 measurable_const))
  have hSR_sub : SR ⊆ Ω := fun _ hx ↦ hx.1
  have hRHS_mu : ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))),
      ∫ x in SR, ψ x ∂μ = ∫ x in Ω, ψ x ∂μ := fun μ ↦ by
    rw [← inter_eq_right.mpr hSR_sub, ← setIntegral_indicator hSR_m]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
    by_cases hxSR : x ∈ SR
    · rw [indicator_of_mem hxSR]
    · rw [indicator_of_notMem hxSR]
      have hge : R ≤ |symmTruncEReal R (u x)| := by
        cases hu_eq : u x with
        | bot => simp [abs_of_pos hR]
        | top => simp [abs_of_pos hR]
        | coe t =>
          have hnot : ¬(-R < t ∧ t < R) := fun ⟨h1, h2⟩ ↦
            hxSR ⟨hxΩ, hu_eq ▸ EReal.coe_lt_coe_iff.mpr h1, hu_eq ▸ EReal.coe_lt_coe_iff.mpr h2⟩
          simp only [symmTruncEReal_coe, symmTrunc_def]
          by_cases h1 : t ≤ -R
          · rw [min_eq_right (by linarith), max_eq_left h1, abs_neg, abs_of_pos hR]
          · push Not at h1
            have h2 : R ≤ t := by by_contra hlt; push Not at hlt; exact hnot ⟨h1, hlt⟩
            rw [min_eq_left h2, max_eq_right (by linarith), abs_of_pos hR]
      simp [ψ, hh_zero _ hge]
  have hpair := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp hu.2.1 hψ_hw
    (mul_nonneg (le_max_right _ _) hMφ) hψ_bdd
  have hpair_g : ∫ x in Ω, ⟪gψ x, g x⟫_ℝ ∂volume =
      ∫ x in Ω, ⟪(deriv h (symmTruncEReal R (u x)) * φ x) • renormGradTrunc hu R x +
        h (symmTruncEReal R (u x)) • gradPhi x, g x⟫_ℝ ∂volume :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by simp [gψ, indicator_of_mem hx]
  have hgt_lp : MemLp (renormGradTrunc hu R) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc hu hR)).2.2.1
  have hgφ_lp : MemLp gradPhi (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp hφ).2.2.1
  have hJp_lp : MemLp (fun x ↦ pLaplaceVec p (renormGradTrunc hu R x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) := memLp_pLaplaceVec_of_memLp hp hgt_lp
  have hint1 : Integrable (fun x ↦ h (symmTruncEReal R (u x)) *
      ⟪pLaplaceVec p (renormGradTrunc hu R x), gradPhi x⟫_ℝ) (volume.restrict Ω) := by
    have hbase : Integrable (fun x ↦ ⟪pLaplaceVec p (renormGradTrunc hu R x), gradPhi x⟫_ℝ)
        (volume.restrict Ω) :=
      (integrable_inner_of_memLp hp hgφ_lp hJp_lp).congr
        (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    refine (hbase.norm.const_mul (max Mh 0)).mono
      ((hh_cd.continuous.comp (continuous_symmTruncEReal hR.le)).measurable.comp_aemeasurable
        hu.1.aemeasurable |>.aestronglyMeasurable.mul hbase.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (a := max Mh 0 * |⟪pLaplaceVec p (renormGradTrunc hu R x), gradPhi x⟫_ℝ|)
        (mul_nonneg (le_max_right _ _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hh_b _) (abs_nonneg _)
  have hint2 : Integrable (fun x ↦ deriv h (symmTruncEReal R (u x)) * φ x *
      ‖renormGradTrunc hu R x‖ ^ p) (volume.restrict Ω) := by
    have hnp : Integrable (fun x ↦ ‖renormGradTrunc hu R x‖ ^ p) (volume.restrict Ω) := by
      simpa [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le] using
        hgt_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
          ENNReal.ofReal_ne_top
    have hφ_asm := (hasWeakDirichletGrad_iff.mp hφ).2.1.aestronglyMeasurable
    refine (hnp.const_mul (max Dh 0 * Mφ)).mono
      ((((hh_cd.continuous_deriv le_rfl).comp
          (continuous_symmTruncEReal hR.le)).measurable.comp_aemeasurable
          hu.1.aemeasurable |>.aestronglyMeasurable.mul hφ_asm).mul
        hnp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hrp_nn : 0 ≤ ‖renormGradTrunc hu R x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hrp_nn,
      abs_of_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hMφ) hrp_nn)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hh_db _) (hφ_b x) (abs_nonneg _) (le_max_right _ _)) hrp_nn
  have hLHS_eq : ∫ x in SR, ⟪pLaplaceVec p (renormGradU hu x), gψ x⟫_ℝ ∂volume =
      (∫ x in Ω, h (symmTruncEReal R (u x)) *
        ⟪pLaplaceVec p (renormGradTrunc hu R x), gradPhi x⟫_ℝ ∂volume) +
      (∫ x in Ω, deriv h (symmTruncEReal R (u x)) * φ x *
        ‖renormGradTrunc hu R x‖ ^ p ∂volume) := by
    rw [← integral_add hint1 hint2, ← inter_eq_right.mpr hSR_sub, ← setIntegral_indicator hSR_m]
    refine integral_congr_ae ?_
    filter_upwards [gradTrunc_ae_strict hu hp hΩ hΩb hR, ae_restrict_mem hΩ.measurableSet] with
      x hgt hxΩ
    by_cases hxSR : x ∈ SR
    · have hst : ((-R : ℝ) : EReal) < u x ∧ u x < (R : EReal) := hxSR.2
      rw [indicator_of_mem hxSR]
      simp only [gψ, indicator_of_mem hxΩ, inner_add_right, real_inner_smul_right, hgt, hst,
        and_self, ↓reduceIte, inner_pLaplaceVec_self hp]
      ring
    · rw [indicator_of_notMem hxSR]
      have hnot : ¬(((-R : ℝ) : EReal) < u x ∧ u x < (R : EReal)) := fun h ↦ hxSR ⟨hxΩ, h⟩
      rw [hgt]
      simp only [hnot, ↓reduceIte, pLaplaceVec_zero, inner_zero_left, mul_zero, norm_zero,
        Real.zero_rpow (zero_lt_one.trans hp).ne', add_zero]
  rw [hLHS_eq, hlamP, hlamN, sub_zero, add_zero, hRHS_mu μ₀Pos, hRHS_mu μ₀Neg, hpair, hpair_g]
    at hreq
  exact hreq

end SingleSolutionEstimates

end PaperLib.Analysis.NonlinearPotentialPDE

end
