/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic

import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianApprox
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianBarrier
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianCompactness
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMollify
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianPerron
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianRegularize
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianVague
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Phuc–Verbitsky Additive-Measure $k$-Hessian Comparison and Existence Theorem

Assembles the pure-proof under standard Lean axioms of the Phuc–Verbitsky additive-measure
$k$-Hessian comparison and
existence theorem (`TauCeti.PDE.phucVerbitsky_kHessianComparison_proved`): on a bounded uniformly
$(k - 1)$-convex $C^2$ domain $\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$) with
Trudinger–Wang measure operator $\mu_{\mathrm{op}}$, if $\mu(\Omega) < \infty$, $u$ solves
$F_k[-u] = \mu$, and $\nu|_\Omega \le \bar{\nu}|_\Omega$ for a finite solvable measure $\bar{\nu}$,
then there exists a Dirichlet solution $w$ of $F_k[-w] = \mu + \nu$ with $u \le w$ on $\Omega$.

The proof combines:
1. Vague additivity of locally finite measure sequences (`tendstoVaguelyOn_add`).
2. Local $L^1$ bounds for $C^2$ mollified approximations (`exists_l1_bound_of_c2_approx`).
3. Uniform collar equicontinuity for Perron solutions (`equicontinuous_on_collar`) via Trudinger's
   interior Lipschitz estimate and ball subadditive comparison.
4. Mollifier-based collar identification (`eq_of_ae_eq_continuousOn_of_isKSubharmonicOn`) and
   everywhere comparison (`le_of_ae_le_of_isKSubharmonicOn`) for viscosity $k$-subharmonic
   functions.
5. Diagonal Radon–Nikodym vague approximation, global Perron solving, Hörmander $L^1_{\mathrm{loc}}$
   compactness, Arzelà–Ascoli collar extraction, and Trudinger–Wang measure-limit transfer.
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal

namespace TauCeti.PDE

section KHessianComparison

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Vague Additivity and Uniform Equicontinuity Helpers -/

private lemma integrable_cc_restrict_of_compact_lt_top {Ω : Set E} {η : Measure E}
    (hη_fin : ∀ K : Set E, IsCompact K → K ⊆ Ω → η K < ⊤)
    (φ : C_c(E, ℝ)) (hφ : tsupport φ ⊆ Ω) :
    Integrable φ (η.restrict Ω) := by
  obtain ⟨M0, hM0⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set C : ℝ := max M0 0
  refine ⟨φ.continuous.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ x : E, ‖φ x‖ₑ ≤ (tsupport φ).indicator (fun _ => ENNReal.ofReal C) x := fun x => by
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hM0 x).trans (le_max_left _ _))
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, eNorm_zero]
  refine ((lintegral_mono_set (subset_univ Ω)).trans (lintegral_mono hpt)).trans_lt ?_
  rw [lintegral_indicator (isClosed_tsupport _).measurableSet, setLIntegral_const,
    Measure.restrict_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hη_fin _ φ.hasCompactSupport hφ)

private lemma tendstoVaguelyOn_add {Ω : Set E}
    {μSeq νSeq : ℕ → Measure E} {μ ν : Measure E}
    (hμSeq_fin : ∀ m, ∀ K : Set E, IsCompact K → K ⊆ Ω → μSeq m K < ⊤)
    (hνSeq_fin : ∀ m, ∀ K : Set E, IsCompact K → K ⊆ Ω → νSeq m K < ⊤)
    (hμ_fin : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ⊤)
    (hν_fin : ∀ K : Set E, IsCompact K → K ⊆ Ω → ν K < ⊤)
    (hμ_vague : TendstoVaguelyOn Ω μSeq μ) (hν_vague : TendstoVaguelyOn Ω νSeq ν) :
    TendstoVaguelyOn Ω (fun m => μSeq m + νSeq m) (μ + ν) := by
  rw [tendstoVaguelyOn_iff] at hμ_vague hν_vague ⊢
  intro φ hφ
  have h_lhs : ∀ m, ∫ x in Ω, φ x ∂(μSeq m + νSeq m) =
      (∫ x in Ω, φ x ∂(μSeq m)) + ∫ x in Ω, φ x ∂(νSeq m) := fun m => by
    rw [Measure.restrict_add]
    exact integral_add_measure
      (integrable_cc_restrict_of_compact_lt_top (hμSeq_fin m) φ hφ)
      (integrable_cc_restrict_of_compact_lt_top (hνSeq_fin m) φ hφ)
  have h_rhs : ∫ x in Ω, φ x ∂(μ + ν) = (∫ x in Ω, φ x ∂μ) + ∫ x in Ω, φ x ∂ν := by
    rw [Measure.restrict_add]
    exact integral_add_measure
      (integrable_cc_restrict_of_compact_lt_top hμ_fin φ hφ)
      (integrable_cc_restrict_of_compact_lt_top hν_fin φ hφ)
  simp_rw [h_lhs]
  rw [h_rhs]
  exact (hμ_vague φ hφ).add (hν_vague φ hφ)

private lemma ereal_coe_max (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma tendstoUniformlyOn_comp_strictMono {K : Set E}
    {fSeq : ℕ → E → ℝ} {f : E → ℝ} {τ : ℕ → ℕ}
    (hτ : StrictMono τ) (h : TendstoUniformlyOn fSeq f atTop K) :
    TendstoUniformlyOn (fun m => fSeq (τ m)) f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
  exact eventually_atTop.mpr ⟨N, fun m hm x hx => hN (τ m) (hm.trans (hτ.id_le m)) x hx⟩

private lemma tendstoVaguelyOn_comp_strictMono {Ω : Set E}
    {μSeq : ℕ → Measure E} {μ : Measure E} {τ : ℕ → ℕ}
    (hτ : StrictMono τ) (h : TendstoVaguelyOn Ω μSeq μ) :
    TendstoVaguelyOn Ω (fun m => μSeq (τ m)) μ := by
  rw [tendstoVaguelyOn_iff] at h ⊢
  intro φ hφ
  exact (h φ hφ).comp hτ.tendsto_atTop

private lemma equicontinuous_of_tendstoUniformlyOn {K : Set E}
    {fSeq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_cont : ∀ m, ContinuousOn (fSeq m) K)
    (hunif : TendstoUniformlyOn fSeq f atTop K) :
    ∀ x ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ m, ∀ y ∈ K, ‖y - x‖ < δ → |fSeq m y - fSeq m x| < ε := by
  have hlim_cont : ContinuousOn f K :=
    hunif.continuousOn (Eventually.of_forall hf_cont).frequently
  intro x hx ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 3)
    (by positivity))
  obtain ⟨δ_lim, hδ_lim_pos, hδ_lim⟩ :=
    Metric.continuousOn_iff.mp hlim_cont x hx (ε / 3) (by positivity)
  have hδm : ∀ m : ℕ, ∃ δ > 0, ∀ y ∈ K, ‖y - x‖ < δ → |fSeq m y - fSeq m x| < ε := fun m => by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hf_cont m) x hx ε hε
    exact ⟨δ, hδ_pos, fun y hy hdist => by
      simpa only [Real.dist_eq] using hδ y hy (by simpa only [dist_eq_norm] using hdist)⟩
  choose δSeq hδSeq_pos hδSeq using hδm
  let δ : ℝ := (Finset.range N).fold min δ_lim δSeq
  have hδ_pos : 0 < δ := by
    have hfold : ∀ (s : Finset ℕ), 0 < s.fold min δ_lim δSeq := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using hδ_lim_pos
      | insert a s' _ ih =>
        rw [Finset.fold_insert_idem]
        exact lt_min (hδSeq_pos a) ih
    exact hfold (Finset.range N)
  have hδ_le_lim : δ ≤ δ_lim := by
    have hfold : ∀ (s : Finset ℕ), s.fold min δ_lim δSeq ≤ δ_lim := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' _ ih =>
        rw [Finset.fold_insert_idem]
        exact (min_le_right _ _).trans ih
    exact hfold (Finset.range N)
  have hδ_le_mem : ∀ m < N, δ ≤ δSeq m := fun m hm => by
    have hfold : ∀ (s : Finset ℕ), m ∈ s → s.fold min δ_lim δSeq ≤ δSeq m := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' _ ih =>
        intro hmem
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem')
    exact hfold (Finset.range N) (Finset.mem_range.mpr hm)
  refine ⟨δ, hδ_pos, fun m y hy hdist => ?_⟩
  by_cases hm : m < N
  · exact hδSeq m y hy (hdist.trans_le (hδ_le_mem m hm))
  · push Not at hm
    have h1 : |fSeq m y - f y| < ε / 3 := by
      have := hN m hm y hy
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this
    have h2 : |f y - f x| < ε / 3 := by
      simpa only [Real.dist_eq] using
        hδ_lim y hy (by simpa only [dist_eq_norm] using hdist.trans_le hδ_le_lim)
    have h3 : |f x - fSeq m x| < ε / 3 := by
      simpa only [Real.dist_eq] using hN m hm x hx
    have t1 := abs_sub_le (fSeq m y) (f y) (fSeq m x)
    have t2 := abs_sub_le (f y) (f x) (fSeq m x)
    linarith

private lemma exists_unif_bound_of_tendstoUniformlyOn {K : Set E} (hK : IsCompact K)
    {fSeq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_cont : ∀ m, ContinuousOn (fSeq m) K)
    (hunif : TendstoUniformlyOn fSeq f atTop K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, ∀ x ∈ K, |fSeq m x| ≤ B := by
  have hlim_cont : ContinuousOn f K :=
    hunif.continuousOn (Eventually.of_forall hf_cont).frequently
  obtain ⟨Mlim, hMlim⟩ := hK.exists_bound_of_continuousOn hlim_cont
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) 1 one_pos)
  have hbm : ∀ m : ℕ, ∃ M : ℝ, ∀ x ∈ K, |fSeq m x| ≤ M := fun m => by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf_cont m)
    exact ⟨M, fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx⟩
  choose Mseq hMseq using hbm
  let B₀ : ℝ := max (max Mlim 0 + 1) 0
  let B : ℝ := (Finset.range N).fold max B₀ Mseq
  have hB_ge0 : B₀ ≤ B := by
    have hfold : ∀ (s : Finset ℕ), B₀ ≤ s.fold max B₀ Mseq := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' _ ih =>
        rw [Finset.fold_insert_idem]
        exact ih.trans (le_max_right _ _)
    exact hfold (Finset.range N)
  have hB_ge_mem : ∀ m < N, Mseq m ≤ B := fun m hm => by
    have hfold : ∀ (s : Finset ℕ), m ∈ s → Mseq m ≤ s.fold max B₀ Mseq := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' _ ih =>
        intro hmem
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact le_max_left _ _
        · exact (ih hmem').trans (le_max_right _ _)
    exact hfold (Finset.range N) (Finset.mem_range.mpr hm)
  refine ⟨B, (le_max_right _ _).trans hB_ge0, fun m x hx => ?_⟩
  by_cases hm : m < N
  · exact (hMseq m x hx).trans (hB_ge_mem m hm)
  · push Not at hm
    have h1 : |f x - fSeq m x| < 1 := by simpa only [Real.dist_eq] using hN m hm x hx
    have h2 : |f x| ≤ Mlim := by simpa only [Real.norm_eq_abs] using hMlim x hx
    have h3 : |fSeq m x| ≤ |f x| + |f x - fSeq m x| := by
      have := abs_sub_le (fSeq m x) (f x) 0
      rw [sub_zero, sub_zero, abs_sub_comm (fSeq m x) (f x)] at this
      linarith
    have h4 : |fSeq m x| ≤ max Mlim 0 + 1 := by linarith [le_max_left Mlim 0]
    exact h4.trans ((le_max_left _ _).trans hB_ge0)

/-! ### 2. Local $L^1$ Bounds for $C^2$ Mollified Approximations -/

private lemma exists_l1_bound_of_c2_approx {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u₀ : E → EReal} (hu₀_sub : IsKSubharmonicOn k Ω u₀)
    (hu₀_nonpos : ∀ x ∈ Ω, u₀ x ≤ 0) (hu₀_ne_bot : ∃ x₀ ∈ Ω, u₀ x₀ ≠ ⊥)
    {φSeq : ℕ → E → ℝ} {δSeq : ℕ → ℝ}
    (hδ_pos : ∀ j, 0 < δSeq j) (hδ_lim : Tendsto δSeq atTop (𝓝 0))
    (hφ_c2 : ∀ j, ContDiff ℝ 2 (φSeq j))
    (hφ_moll : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∀ᶠ j in atTop, ∀ x ∈ K,
        φSeq j x = pvMoll (n := n) (δSeq j)
          (Ω.indicator (fun y => (max (u₀ y) (-((j : ℝ) + 1) : EReal)).toReal)) x -
          1 / ((j : ℝ) + 1)) :
    ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ j, ∫ x in K, |φSeq j x| ≤ C := by
  classical
  obtain ⟨hu₀_ae, hu₀_loc⟩ :=
    locallyIntegrableOn_and_ae_ne_bot_of_isKSubharmonicOn hk1 hkN hΩ_open hΩ_conn hu₀_sub
      hu₀_ne_bot
  intro K hK hKΩ
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ => by simp⟩
  have hball_of : ∀ a : K, ∃ r : ℝ, 0 < r ∧ closedBall a.1 (2 * r) ⊆ Ω := fun a => by
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hΩ_open a.1 (hKΩ a.2)
    exact ⟨r₁ / 3, by positivity, (closedBall_subset_ball (by linarith)).trans hr₁_sub⟩
  choose rad hrad_pos hrad_sub using hball_of
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun a ha => ball a (rad ⟨a, ha⟩))
    (fun a ha => isOpen_ball.mem_nhds (mem_ball_self (hrad_pos ⟨a, ha⟩)))
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨a, hat, _⟩ := mem_iUnion₂.mp (ht hx₀)
    exact ⟨a, hat⟩
  let ρ : ℝ := t.inf' ht_ne rad
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff ht_ne).mpr fun a _ => hrad_pos a
  let K' : Set E := ⋃ a ∈ t, closedBall a.1 (2 * rad a)
  have hK'_comp : IsCompact K' :=
    t.isCompact_biUnion fun a _ => isCompact_closedBall _ _
  have hK'_sub : K' ⊆ Ω := iUnion₂_subset fun a _ => hrad_sub a
  have hshift_mem : ∀ x ∈ K, ∀ z : E, ‖z‖ ≤ ρ → x - z ∈ K' := fun x hx z hz => by
    obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion₂.mpr ⟨a, hat, ?_⟩
    rw [mem_closedBall]
    have h1 : dist x a.1 < rad a := mem_ball.mp hxa
    have h2 : dist (x - z) x = ‖z‖ := by
      rw [dist_eq_norm, show x - z - x = -z by abel, norm_neg]
    have h3 : ρ ≤ rad a := Finset.inf'_le rad hat
    calc dist (x - z) a.1 ≤ dist (x - z) x + dist x a.1 := dist_triangle _ _ _
      _ ≤ 2 * rad a := by linarith
  have hu₀_int_K' : IntegrableOn (fun y => (u₀ y).toReal) K' volume :=
    hu₀_loc K' hK'_comp hK'_sub
  let g0 : E → ℝ := K'.indicator (fun y => |(u₀ y).toReal|)
  have hg0_int : Integrable g0 volume :=
    IntegrableOn.integrable_indicator hu₀_int_K'.abs hK'_comp.measurableSet
  let g : E → ℝ := hg0_int.aestronglyMeasurable.mk g0
  have hg_meas : Measurable g := hg0_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g0 =ᵐ[volume] g := hg0_int.aestronglyMeasurable.ae_eq_mk
  have hg_lint : ∫⁻ y, ENNReal.ofReal (g y) ∂volume =
      ENNReal.ofReal (∫ y in K', |(u₀ y).toReal|) := by
    have h1 : ∫⁻ y, ENNReal.ofReal (g y) ∂volume = ∫⁻ y, ENNReal.ofReal (g0 y) ∂volume :=
      lintegral_congr_ae (hg_ae.symm.mono fun y hy => congrArg ENNReal.ofReal hy)
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hg0_int
      (Eventually.of_forall fun y => indicator_nonneg (fun _ _ => abs_nonneg _) y),
      integral_indicator hK'_comp.measurableSet]
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hφ_moll K hK hKΩ)
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hδ_lim ρ hρ_pos
  let J : ℕ := max J₁ J₂
  let I₀ : ℝ := ∫ y in K', |(u₀ y).toReal|
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg hK'_comp.measurableSet fun _ _ => abs_nonneg _
  have htail : ∀ j ≥ J, ∫ x in K, |φSeq j x| ≤ I₀ + volume.real K := fun j hj => by
    have hj1 : J₁ ≤ j := (le_max_left _ _).trans hj
    have hj2 : J₂ ≤ j := (le_max_right _ _).trans hj
    have hδ_lt : δSeq j < ρ := by
      have := hJ₂ j hj2
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos j)] at this
    let trunc : E → ℝ := fun y => (max (u₀ y) (-((j : ℝ) + 1) : EReal)).toReal
    have htrunc_ae : ∀ᵐ y ∂volume, K'.indicator trunc y = K'.indicator
        (fun z => max ((u₀ z).toReal) (-((j : ℝ) + 1))) y := by
      have hae_K' : ∀ᵐ y ∂volume, y ∈ K' → u₀ y ≠ ⊥ := by
        have h1 := ae_restrict_of_ae_restrict_of_subset hK'_sub hu₀_ae
        exact (ae_restrict_iff' hK'_comp.measurableSet).mp h1
      filter_upwards [hae_K'] with y hy
      by_cases hyK' : y ∈ K'
      · rw [indicator_of_mem hyK', indicator_of_mem hyK']
        have hne_bot : u₀ y ≠ ⊥ := hy hyK'
        have hne_top : u₀ y ≠ ⊤ :=
          ((hu₀_nonpos y (hK'_sub hyK')).trans_lt (EReal.coe_lt_top 0)).ne
        have hu_eq : u₀ y = ((u₀ y).toReal : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
        have hneg_coe : (-((j : ℝ) + 1) : EReal) = ((-((j : ℝ) + 1) : ℝ) : EReal) := by
          rw [EReal.coe_neg, EReal.coe_add, EReal.coe_one]
        dsimp only [trunc]
        rw [show max (u₀ y) (-((j : ℝ) + 1) : EReal) =
            ((max (u₀ y).toReal (-((j : ℝ) + 1)) : ℝ) : EReal) by
          rw [hu_eq, hneg_coe, ← ereal_coe_max, EReal.toReal_coe], EReal.toReal_coe]
      · rw [indicator_of_notMem hyK', indicator_of_notMem hyK']
    have htrunc_bound : ∀ y : E,
        |K'.indicator (fun z => max ((u₀ z).toReal) (-((j : ℝ) + 1))) y| ≤ g0 y := fun y => by
      dsimp only [g0]
      by_cases hyK' : y ∈ K'
      · rw [indicator_of_mem hyK', indicator_of_mem hyK']
        have hu_np : (u₀ y).toReal ≤ 0 := EReal.toReal_nonpos (hu₀_nonpos y (hK'_sub hyK'))
        have hneg : -((j : ℝ) + 1) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hmax_np : max ((u₀ y).toReal) (-((j : ℝ) + 1)) ≤ 0 := max_le hu_np hneg
        rw [abs_of_nonpos hmax_np, abs_of_nonpos hu_np]
        linarith [le_max_left ((u₀ y).toReal) (-((j : ℝ) + 1))]
      · rw [indicator_of_notMem hyK', indicator_of_notMem hyK', abs_zero]
    have hpt_enorm : ∀ x ∈ K, ‖φSeq j x‖ₑ ≤
        (∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
          ENNReal.ofReal (g (x - z)) ∂volume) + ENNReal.ofReal 1 := fun x hx => by
      have hm_eq : φSeq j x = pvMoll (n := n) (δSeq j) (K'.indicator trunc) x -
          1 / ((j : ℝ) + 1) := by
        rw [hJ₁ j hj1 x hx]
        congr 1
        rw [mollify_apply, mollify_apply]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        by_cases hz : ‖z‖ < δSeq j
        · have hxz_K' : x - z ∈ K' := hshift_mem x hx z (hz.le.trans hδ_lt.le)
          rw [indicator_of_mem (hK'_sub hxz_K'), indicator_of_mem hxz_K']
        · push Not at hz
          rw [radMollifier_eq_zero_of_le_norm (hδ_pos j) hz, zero_mul, zero_mul]
      have hm_trunc : pvMoll (n := n) (δSeq j) (K'.indicator trunc) x =
          ∫ z, radMollifier (n := n) (δSeq j) z *
            K'.indicator (fun w => max ((u₀ w).toReal) (-((j : ℝ) + 1))) (x - z) := by
        rw [mollify_apply]
        have hshift := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
          htrunc_ae
        refine integral_congr_ae (hshift.mono fun z hz => ?_)
        dsimp only at hz ⊢
        rw [hz]
      have hdiv_le : 1 / ((j : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      have h1 : |φSeq j x| ≤
          |∫ z, radMollifier (n := n) (δSeq j) z *
            K'.indicator (fun w => max ((u₀ w).toReal) (-((j : ℝ) + 1))) (x - z)| + 1 := by
        rw [hm_eq, hm_trunc]
        have htri := abs_sub
          (∫ z, radMollifier (n := n) (δSeq j) z *
            K'.indicator (fun w => max ((u₀ w).toReal) (-((j : ℝ) + 1))) (x - z))
          (1 / ((j : ℝ) + 1))
        rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))] at htri
        linarith
      calc ‖φSeq j x‖ₑ
          = ENNReal.ofReal |φSeq j x| := Real.eNorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal (|∫ z, radMollifier (n := n) (δSeq j) z *
              K'.indicator (fun w => max ((u₀ w).toReal) (-((j : ℝ) + 1))) (x - z)| + 1) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ‖∫ z, radMollifier (n := n) (δSeq j) z *
              K'.indicator (fun w => max ((u₀ w).toReal) (-((j : ℝ) + 1))) (x - z)‖ₑ +
            ENNReal.ofReal 1 := by
            rw [ENNReal.ofReal_add (abs_nonneg _) zero_le_one, Real.eNorm_eq_ofReal_abs]
        _ ≤ (∫⁻ z, ‖radMollifier (n := n) (δSeq j) z *
              K'.indicator (fun w => max ((u₀ w).toReal) (-((j : ℝ) + 1))) (x - z)‖ₑ ∂volume) +
            ENNReal.ofReal 1 :=
            add_le_add (eNorm_integral_le_lintegral_eNorm _) le_rfl
        _ ≤ (∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
              ENNReal.ofReal (g (x - z)) ∂volume) + ENNReal.ofReal 1 := by
            refine add_le_add (lintegral_mono_ae ?_) le_rfl
            have hshift_g :=
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hg_ae
            filter_upwards [hshift_g] with z hz
            rw [eNorm_mul, Real.eNorm_eq_ofReal (radMollifier_nonneg (hδ_pos j) z),
              Real.eNorm_eq_ofReal_abs, ← hz]
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (htrunc_bound (x - z)))
              zero_le
    have hprod_meas : Measurable (fun p : E × E =>
        ENNReal.ofReal (radMollifier (n := n) (δSeq j) p.2) *
          ENNReal.ofReal (g (p.1 - p.2))) :=
      (ENNReal.continuous_ofReal.measurable.comp
        ((contDiff_radMollifier (δSeq j)).continuous.measurable.comp measurable_snd)).mul
        (ENNReal.continuous_ofReal.measurable.comp
          (hg_meas.comp (measurable_fst.sub measurable_snd)))
    have htonelli : ∫⁻ x in K,
        (∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
          ENNReal.ofReal (g (x - z)) ∂volume) ∂volume ≤ ENNReal.ofReal I₀ := by
      calc ∫⁻ x in K,
            (∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
              ENNReal.ofReal (g (x - z)) ∂volume) ∂volume
          ≤ ∫⁻ x, (∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
              ENNReal.ofReal (g (x - z)) ∂volume) ∂volume :=
            setLIntegral_le_lintegral K _
        _ = ∫⁻ z, (∫⁻ x, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
              ENNReal.ofReal (g (x - z)) ∂volume) ∂volume :=
            lintegral_lintegral_swap hprod_meas.aemeasurable
        _ = ∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
              (∫⁻ x, ENNReal.ofReal (g (x - z)) ∂volume) ∂volume := by
            refine lintegral_congr fun z => lintegral_const_mul _
              (ENNReal.continuous_ofReal.measurable.comp (hg_meas.comp (measurable_id.sub_const z)))
        _ = ∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
              ENNReal.ofReal I₀ ∂volume := by
            refine lintegral_congr fun z => ?_
            rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (g x)) z, hg_lint]
        _ = (∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) ∂volume) *
              ENNReal.ofReal I₀ :=
            lintegral_mul_const _
              (ENNReal.continuous_ofReal.measurable.comp
                (contDiff_radMollifier (δSeq j)).continuous.measurable)
        _ = ENNReal.ofReal I₀ := by
            have hr_int : Integrable (radMollifier (n := n) (δSeq j)) volume :=
              (contDiff_radMollifier (δSeq j)).continuous.integrable_of_hasCompactSupport
                (hasCompactSupport_radMollifier (hδ_pos j))
            rw [← ofReal_integral_eq_lintegral_ofReal hr_int
              (Eventually.of_forall (radMollifier_nonneg (hδ_pos j))),
              integral_radMollifier (hδ_pos j), ENNReal.ofReal_one, one_mul]
    have hφ_int : IntegrableOn (fun x => |φSeq j x|) K volume :=
      ((hφ_c2 j).continuous.abs.continuousOn).integrableOn_compact hK
    rw [Measure.real_def,
      ← ENNReal.ofReal_le_ofReal_iff (add_nonneg hI₀_nn ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall fun _ => abs_nonneg _),
      ENNReal.ofReal_add hI₀_nn ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hK.measure_lt_top.ne]
    calc ∫⁻ x in K, ENNReal.ofReal |φSeq j x| ∂volume
        = ∫⁻ x in K, ‖φSeq j x‖ₑ ∂volume :=
          lintegral_congr fun _ => (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ x in K, ((∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
            ENNReal.ofReal (g (x - z)) ∂volume) + ENNReal.ofReal 1) ∂volume :=
          setLIntegral_mono' hK.measurableSet hpt_enorm
      _ = (∫⁻ x in K, (∫⁻ z, ENNReal.ofReal (radMollifier (n := n) (δSeq j) z) *
            ENNReal.ofReal (g (x - z)) ∂volume) ∂volume) +
          ∫⁻ _ in K, ENNReal.ofReal 1 ∂volume :=
          lintegral_add_right _ measurable_const
      _ ≤ ENNReal.ofReal I₀ + volume K := by
          rw [setLIntegral_const, ENNReal.ofReal_one, one_mul]
          exact add_le_add htonelli le_rfl
  let C : ℝ := (Finset.range J).fold max (I₀ + volume.real K) (fun j => ∫ x in K, |φSeq j x|)
  have hC_ge_tail : I₀ + volume.real K ≤ C := by
    have hfold : ∀ (s : Finset ℕ),
        I₀ + volume.real K ≤ s.fold max (I₀ + volume.real K) (fun j => ∫ x in K, |φSeq j x|) :=
      fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s' _ ih =>
          rw [Finset.fold_insert_idem]
          exact ih.trans (le_max_right _ _)
    exact hfold (Finset.range J)
  have hC_ge_head : ∀ j < J, ∫ x in K, |φSeq j x| ≤ C := fun j hj => by
    have hfold : ∀ (s : Finset ℕ), j ∈ s →
        ∫ x in K, |φSeq j x| ≤
          s.fold max (I₀ + volume.real K) (fun i => ∫ x in K, |φSeq i x|) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' _ ih =>
        intro hmem
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact le_max_left _ _
        · exact (ih hmem').trans (le_max_right _ _)
    exact hfold (Finset.range J) (Finset.mem_range.mpr hj)
  refine ⟨C, fun j => ?_⟩
  by_cases hj : j < J
  · exact hC_ge_head j hj
  · push Not at hj
    exact (htail j hj).trans hC_ge_tail

/-! ### 3. Uniform Collar Equicontinuity for Perron Approximants -/

private lemma equicontinuous_on_collar {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    {Ψ : E → ℝ} (hΨ_cont : Continuous Ψ)
    {c_col : ℝ} (hc_col : 0 < c_col)
    {φSeq ψSeq hSeq WSeq : ℕ → E → ℝ} {uR vR : E → ℝ}
    (hφ_c2 : ∀ m, ContDiff ℝ 2 (φSeq m))
    (hφ_fr : ∀ m, ∀ x ∈ frontier Ω, φSeq m x = 0)
    (hφ_adm : ∀ m, ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian (φSeq m) x))
    (hφ_unif : TendstoUniformlyOn φSeq uR atTop {x ∈ closure Ω | -c_col ≤ Ψ x})
    (hψ_c2 : ∀ m, ContDiff ℝ 2 (ψSeq m))
    (hψ_fr : ∀ m, ∀ x ∈ frontier Ω, ψSeq m x = 0)
    (hψ_adm : ∀ m, ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian (ψSeq m) x))
    (hψ_unif : TendstoUniformlyOn ψSeq vR atTop {x ∈ closure Ω | -c_col ≤ Ψ x})
    (hh_nn : ∀ m, ∀ x ∈ Ω, 0 ≤ hSeq m x)
    (hh_le : ∀ m, ∀ x ∈ Ω, hSeq m x ≤ kHessianOp k (φSeq m) x + kHessianOp k (ψSeq m) x)
    (hW_cont : ∀ m, ContinuousOn (WSeq m) (closure Ω))
    (hW_nonpos : ∀ m, ∀ x ∈ closure Ω, WSeq m x ≤ 0)
    (hW_fr : ∀ m, ∀ x ∈ frontier Ω, WSeq m x = 0)
    (hW_lo : ∀ m, ∀ x ∈ closure Ω, φSeq m x + ψSeq m x ≤ WSeq m x)
    (hW_ball : ∀ m, ∀ x₀ : E, ∀ R : ℝ, 0 < R → closedBall x₀ R ⊆ Ω →
      IsBallKHessianSol k x₀ R (WSeq m) (hSeq m) (WSeq m)) :
    (∃ M : ℝ, ∀ m, ∀ x ∈ {x ∈ closure Ω | -(c_col / 2) ≤ Ψ x}, |WSeq m x| ≤ M) ∧
    (∀ x ∈ {x ∈ closure Ω | -(c_col / 2) ≤ Ψ x}, ∀ ε > 0, ∃ δ > 0,
      ∀ m, ∀ y ∈ {x ∈ closure Ω | -(c_col / 2) ≤ Ψ x}, ‖y - x‖ < δ →
        |WSeq m y - WSeq m x| < ε) := by
  let K_col : Set E := {x ∈ closure Ω | -c_col ≤ Ψ x}
  let K_col' : Set E := {x ∈ closure Ω | -(c_col / 2) ≤ Ψ x}
  have hK_col_comp : IsCompact K_col :=
    hΩ.isBounded.isCompact_closure.inter_right (isClosed_le continuous_const hΨ_cont)
  have hK_col'_sub : K_col' ⊆ K_col := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hφ_eq := equicontinuous_of_tendstoUniformlyOn
    (fun m => (hφ_c2 m).continuous.continuousOn) hφ_unif
  have hψ_eq := equicontinuous_of_tendstoUniformlyOn
    (fun m => (hψ_c2 m).continuous.continuousOn) hψ_unif
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_unif_bound_of_tendstoUniformlyOn hK_col_comp
    (fun m => (hφ_c2 m).continuous.continuousOn) hφ_unif
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_unif_bound_of_tendstoUniformlyOn hK_col_comp
    (fun m => (hψ_c2 m).continuous.continuousOn) hψ_unif
  have hW_bdd : ∀ m, ∀ x ∈ K_col, |WSeq m x| ≤ B₁ + B₂ := fun m x hx => by
    have hlo : -(B₁ + B₂) ≤ WSeq m x := by
      have h1 := (abs_le.mp (hB₁ m x hx)).1
      have h2 := (abs_le.mp (hB₂ m x hx)).1
      linarith [hW_lo m x hx.1]
    rw [abs_of_nonpos (hW_nonpos m x hx.1)]
    linarith
  refine ⟨⟨B₁ + B₂, fun m x hx => hW_bdd m x (hK_col'_sub hx)⟩, fun x₀ hx₀ ε hε => ?_⟩
  by_cases hfr : x₀ ∈ frontier Ω
  · obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hφ_eq x₀ (hK_col'_sub hx₀) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hψ_eq x₀ (hK_col'_sub hx₀) (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun m y hy hdist => ?_⟩
    have h1 := hδ₁ m y (hK_col'_sub hy) (hdist.trans_le (min_le_left _ _))
    have h2 := hδ₂ m y (hK_col'_sub hy) (hdist.trans_le (min_le_right _ _))
    rw [hφ_fr m x₀ hfr, sub_zero] at h1
    rw [hψ_fr m x₀ hfr, sub_zero] at h2
    rw [hW_fr m x₀ hfr, sub_zero, abs_of_nonpos (hW_nonpos m y hy.1)]
    have h1' := (abs_lt.mp h1).1
    have h2' := (abs_lt.mp h2).1
    linarith [hW_lo m y hy.1]
  · have hx₀_Ω : x₀ ∈ Ω := by
      by_contra hnot
      exact hfr ⟨hx₀.1, by rwa [hΩ.isOpen.interior_eq]⟩
    have hx₀_open : x₀ ∈ Ω ∩ {y : E | -c_col < Ψ y} :=
      ⟨hx₀_Ω, by change -c_col < Ψ x₀; linarith [hx₀.2, hc_col]⟩
    have hU_open : IsOpen (Ω ∩ {y : E | -c_col < Ψ y}) :=
      hΩ.isOpen.inter (isOpen_lt continuous_const hΨ_cont)
    obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_open
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hφ_eq x₀ (hK_col'_sub hx₀) (ε / 12) (by positivity)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hψ_eq x₀ (hK_col'_sub hx₀) (ε / 12) (by positivity)
    let R : ℝ := min (R₁ / 2) (min (δ₁ / 2) (δ₂ / 2))
    have hR_pos : 0 < R := lt_min (half_pos hR₁_pos) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
    have hcl_sub_U : closedBall x₀ R ⊆ Ω ∩ {y : E | -c_col < Ψ y} :=
      (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hR₁_pos))).trans hR₁_sub
    have hcl_sub_Ω : closedBall x₀ R ⊆ Ω := hcl_sub_U.trans inter_subset_left
    have hcl_sub_K : closedBall x₀ R ⊆ K_col := fun q hq =>
      ⟨subset_closure (hcl_sub_Ω hq), (hcl_sub_U hq).2.le⟩
    let L : ℝ := 128 * Real.sqrt ((n : ℝ) + 1) * (0 - (-(B₁ + B₂))) / R
    have hL_nn : 0 ≤ L := by
      dsimp only [L]
      rw [sub_neg_eq_add, zero_add]
      positivity
    let δ : ℝ := min (R / 2) (ε / (3 * (L + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos hR_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun m y hy hdist => ?_⟩
    have hy_ball : y ∈ ball x₀ (R / 2) := by
      rw [mem_ball, dist_eq_norm]
      exact hdist.trans_le (min_le_left _ _)
    have hx₀_ball : x₀ ∈ ball x₀ (R / 2) := mem_ball_self (half_pos hR_pos)
    let h₀ : E → ℝ := ballKHessianSol k x₀ R (WSeq m) 0
    have hh₀ : IsBallKHessianSol k x₀ R (WSeq m) 0 h₀ :=
      isBallKHessianSol_ballKHessianSol hk1 hkN hR_pos
        ((hW_cont m).mono (hcl_sub_Ω.trans subset_closure)) continuousOn_const
        (fun _ _ => le_rfl)
    have hsub := isBallKHessianSol_subadd_lower_bound hk1 hkN hR_pos
      (hW_ball m x₀ R hR_pos hcl_sub_Ω) hh₀
      (fun q hq => hh_nn m q (hcl_sub_Ω (ball_subset_closedBall hq)))
      (hφ_c2 m).contDiffOn (hφ_c2 m).continuous.continuousOn
      (fun q hq => hφ_adm m q (hcl_sub_Ω (ball_subset_closedBall hq)))
      (hψ_c2 m).contDiffOn (hψ_c2 m).continuous.continuousOn
      (fun q hq => hψ_adm m q (hcl_sub_Ω (ball_subset_closedBall hq)))
      (fun q hq => hh_le m q (hcl_sub_Ω (ball_subset_closedBall hq)))
      (M₁ := φSeq m x₀ + ε / 12) (M₂ := ψSeq m x₀ + ε / 12)
      (fun q hq => by
        have hq_cl : q ∈ closedBall x₀ R := sphere_subset_closedBall hq
        have hq_d : ‖q - x₀‖ < δ₁ := by
          have h1 : ‖q - x₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hq_cl
          have h2 : R ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        linarith [(abs_lt.mp (hδ₁ m q (hcl_sub_K hq_cl) hq_d)).2])
      (fun q hq => by
        have hq_cl : q ∈ closedBall x₀ R := sphere_subset_closedBall hq
        have hq_d : ‖q - x₀‖ < δ₂ := by
          have h1 : ‖q - x₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hq_cl
          have h2 : R ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        linarith [(abs_lt.mp (hδ₂ m q (hcl_sub_K hq_cl) hq_d)).2])
    have hclose : ∀ q ∈ closedBall x₀ R, |WSeq m q - h₀ q| < ε / 3 := fun q hq => by
      have hq1 : ‖q - x₀‖ < δ₁ := by
        have h1 : ‖q - x₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hq
        have h2 : R ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hq2 : ‖q - x₀‖ < δ₂ := by
        have h1 : ‖q - x₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hq
        have h2 : R ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have h1 := (abs_lt.mp (hδ₁ m q (hcl_sub_K hq) hq1)).1
      have h2 := (abs_lt.mp (hδ₂ m q (hcl_sub_K hq) hq2)).1
      have h3 := hsub q hq
      rw [abs_of_nonpos (by linarith [h3.2])]
      linarith
    have hlip := (isBallKHessianSol_zero_lipschitz hk1 hkN hR_pos
      ((hW_cont m).mono (hcl_sub_Ω.trans subset_closure)) hh₀
      (m := -(B₁ + B₂)) (M := 0) (fun q hq => by
        have hq_cl : q ∈ closedBall x₀ R := sphere_subset_closedBall hq
        exact ⟨(abs_le.mp (hW_bdd m q (hcl_sub_K hq_cl))).1,
          hW_nonpos m q (subset_closure (hcl_sub_Ω hq_cl))⟩)).2
      y hy_ball x₀ hx₀_ball
    have hlip_lt : |h₀ y - h₀ x₀| < ε / 3 := by
      have hdist_lt : ‖y - x₀‖ < ε / (3 * (L + 1)) := hdist.trans_le (min_le_right _ _)
      have hmul : L * ‖y - x₀‖ ≤ L * (ε / (3 * (L + 1))) :=
        mul_le_mul_of_nonneg_left hdist_lt.le hL_nn
      have hfrac : L * (ε / (3 * (L + 1))) < ε / 3 := by
        rw [show L * (ε / (3 * (L + 1))) = (ε / 3) * (L / (L + 1)) by field_simp]
        have hlt1 : L / (L + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith
      exact (hlip.trans hmul).trans_lt hfrac
    have hy_cl : y ∈ closedBall x₀ R :=
      ball_subset_closedBall (ball_subset_ball (half_lt_self hR_pos).le hy_ball)
    have hc1 := hclose y hy_cl
    have hc2 := hclose x₀ (mem_closedBall_self hR_pos.le)
    have t1 := abs_sub_le (WSeq m y) (h₀ y) (WSeq m x₀)
    have t2 := abs_sub_le (h₀ y) (h₀ x₀) (WSeq m x₀)
    rw [abs_sub_comm (h₀ x₀) (WSeq m x₀)] at t2
    linarith

/-! ### 4. Mollifier Identification and Comparison for Viscosity $k$-Subharmonic Functions -/

private lemma eq_of_ae_eq_continuousOn_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U) (hU_sub : U ⊆ Ω)
    {W : E → EReal} (hW_sub : IsKSubharmonicOn k Ω W) (hW_nonpos : ∀ x ∈ Ω, W x ≤ 0)
    {f : E → ℝ} (hf_cont : ContinuousOn f U)
    (hae : ∀ᵐ x ∂(volume.restrict U), W x = (f x : EReal)) :
    ∀ x ∈ U, W x = (f x : EReal) := by
  intro x₀ hx₀
  obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let R : ℝ := R₁ / 2
  have hR_pos : 0 < R := half_pos hR₁_pos
  have hcl_sub_U : closedBall x₀ R ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR₁_pos)).trans hR₁_sub
  have hball_sub_U : ball x₀ R ⊆ U := ball_subset_closedBall.trans hcl_sub_U
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hf_cont.mono hcl_sub_U)
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right M₀ 0]
  have hf_bound : ∀ x ∈ closedBall x₀ R, |f x| ≤ M - 1 := fun x hx => by
    have h1 : |f x| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ x hx
    dsimp only [M]; linarith [le_max_left M₀ 0]
  let W_M : E → EReal := fun x => max (W x) ((-M : ℝ) : EReal)
  let W_MR : E → ℝ := fun x => (W_M x).toReal
  have hW_M_sub : IsKSubharmonicOn k Ω W_M := isKSubharmonicOn_max_const hkN hW_sub (-M)
  have hW_M_eq : ∀ x ∈ Ω, W_M x = (W_MR x : EReal) := fun x hx => by
    have hlo : ((-M : ℝ) : EReal) ≤ W_M x := le_max_right _ _
    have hhi : W_M x ≤ (0 : EReal) := max_le (hW_nonpos x hx)
      (EReal.coe_le_coe_iff.mpr (by linarith))
    exact (EReal.coe_toReal (hhi.trans_lt (EReal.coe_lt_top 0)).ne
      ((EReal.bot_lt_coe (-M)).trans_le hlo).ne').symm
  have hW_MR_bdd : ∀ x ∈ ball x₀ R, |W_MR x| ≤ M := fun x hx => by
    have hxΩ : x ∈ Ω := hU_sub (hball_sub_U hx)
    have hlo : -M ≤ W_MR x := by
      have h1 : ((-M : ℝ) : EReal) ≤ (W_MR x : EReal) :=
        (le_max_right (W x) ((-M : ℝ) : EReal)).trans_eq (hW_M_eq x hxΩ)
      exact EReal.coe_le_coe_iff.mp h1
    have hhi : W_MR x ≤ 0 := by
      have h1 : (W_MR x : EReal) ≤ ((0 : ℝ) : EReal) :=
        (hW_M_eq x hxΩ).symm.trans_le
          (max_le (hW_nonpos x hxΩ) (EReal.coe_le_coe_iff.mpr (by linarith)))
      exact EReal.coe_le_coe_iff.mp h1
    rw [abs_of_nonpos hhi]; linarith
  have hlim_W : Tendsto (fun ε : ℝ => pvMoll (n := n) ε W_MR x₀) (𝓝[>] 0) (𝓝 (W_MR x₀)) :=
    tendsto_mollify_of_isKSubharmonicOn hk1 hkN hΩ hW_M_sub hR_pos (hball_sub_U.trans hU_sub)
      (fun x hx => hW_M_eq x (hU_sub (hball_sub_U hx))) hW_MR_bdd
  let f_ind : E → ℝ := (ball x₀ R).indicator f
  have hf_ind_cont : ContinuousAt f_ind x₀ := by
    have hev : f_ind =ᶠ[𝓝 x₀] f := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR_pos)] with y hy
      exact indicator_of_mem hy f
    exact (hf_cont.continuousAt (hU.mem_nhds hx₀)).congr hev.symm
  have hf_ind_int : ∀ ε ∈ Ioo 0 R,
      Integrable (fun y : E => radMollifier (n := n) ε y * f_ind (x₀ - y)) := fun ε hε => by
    have hr_int : Integrable (radMollifier (n := n) ε) volume :=
      (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radMollifier hε.1)
    have hf_aesm : AEStronglyMeasurable f_ind volume :=
      ((((hf_cont.mono hcl_sub_U).integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set
          ball_subset_closedBall).integrable_indicator
            measurableSet_ball).aestronglyMeasurable
    refine (hr_int.norm.const_mul M).mono'
      ((contDiff_radMollifier ε).continuous.aestronglyMeasurable.mul
        (hf_aesm.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x₀).quasiMeasurePreserving))
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, mul_comm M, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    dsimp only [f_ind]
    by_cases hy : x₀ - y ∈ ball x₀ R
    · rw [indicator_of_mem hy]
      linarith [hf_bound (x₀ - y) (ball_subset_closedBall hy)]
    · rw [indicator_of_notMem hy, abs_zero]
      exact hM_pos.le
  have hlim_f : Tendsto (fun ε : ℝ => pvMoll (n := n) ε f_ind x₀) (𝓝[>] 0) (𝓝 (f x₀)) := by
    have h1 := tendsto_mollify_of_continuousAt hR_pos hf_ind_int hf_ind_cont
    dsimp only [f_ind] at h1
    rwa [indicator_of_mem (mem_ball_self hR_pos)] at h1
  have hmoll_eq : ∀ ε ∈ Ioo 0 R, pvMoll (n := n) ε W_MR x₀ = pvMoll (n := n) ε f_ind x₀ :=
    fun ε hε => by
      rw [mollify_apply, mollify_apply]
      have hae_ball : ∀ᵐ z ∂volume, z ∈ ball x₀ R → W z = (f z : EReal) :=
        (ae_restrict_iff' measurableSet_ball).mp
          (ae_restrict_of_ae_restrict_of_subset hball_sub_U hae)
      have hshift := (Measure.measurePreserving_sub_left volume x₀).quasiMeasurePreserving.ae
        hae_ball
      refine integral_congr_ae (hshift.mono fun y hy => ?_)
      dsimp only at hy ⊢
      by_cases hyε : ‖y‖ < ε
      · have hmem : x₀ - y ∈ ball x₀ R := by
          rw [mem_ball, dist_eq_norm, show x₀ - y - x₀ = -y by abel, norm_neg]
          exact hyε.trans hε.2
        have hWz := hy hmem
        have hle_f : -M ≤ f (x₀ - y) := by
          have := (abs_le.mp (hf_bound (x₀ - y) (ball_subset_closedBall hmem))).1
          linarith
        have hWM : W_MR (x₀ - y) = f (x₀ - y) := by
          dsimp only [W_MR, W_M]
          rw [hWz, ← ereal_coe_max, EReal.toReal_coe, max_eq_left hle_f]
        dsimp only [f_ind]
        rw [hWM, indicator_of_mem hmem]
      · push Not at hyε
        rw [radMollifier_eq_zero_of_le_norm hε.1 hyε, zero_mul, zero_mul]
  have hW_MR_eq_f : W_MR x₀ = f x₀ :=
    tendsto_nhds_unique
      (hlim_W.congr' (eventually_of_mem (Ioo_mem_nhdsGT hR_pos) hmoll_eq)) hlim_f
  have hmax_eq : max (W x₀) ((-M : ℝ) : EReal) = (f x₀ : EReal) := by
    change W_M x₀ = (f x₀ : EReal)
    rw [hW_M_eq x₀ (hU_sub hx₀), hW_MR_eq_f]
  have hM_lt : ((-M : ℝ) : EReal) < (f x₀ : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    linarith [(abs_le.mp (hf_bound x₀ (mem_closedBall_self hR_pos.le))).1]
  rcases lt_trichotomy (W x₀) (f x₀ : EReal) with hlt | heq | hgt
  · exact absurd (max_lt hlt hM_lt) (by rw [hmax_eq]; exact lt_irrefl _)
  · exact heq
  · exact absurd (lt_max_of_lt_left hgt) (by rw [hmax_eq]; exact lt_irrefl _)

private lemma le_of_ae_le_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {W U : E → EReal}
    (hW_sub : IsKSubharmonicOn k Ω W) (hW_nonpos : ∀ x ∈ Ω, W x ≤ 0)
    (hU_sub : IsKSubharmonicOn k Ω U) (hU_nonpos : ∀ x ∈ Ω, U x ≤ 0)
    (hae : ∀ᵐ x ∂(volume.restrict Ω), W x ≤ U x) :
    ∀ x ∈ Ω, W x ≤ U x := by
  intro x₀ hx₀
  cases hWx : W x₀ with
  | bot => exact bot_le
  | top =>
    have h := hW_nonpos x₀ hx₀
    rw [hWx] at h
    exact absurd h (not_le_of_gt (EReal.coe_lt_top 0))
  | coe a =>
    let M : ℝ := |a| + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith [abs_nonneg a]
    have hM_lt_a : -M < a := by dsimp only [M]; linarith [neg_abs_le a]
    obtain ⟨R, hR_pos, hball_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    let W_M : E → EReal := fun x => max (W x) ((-M : ℝ) : EReal)
    let U_M : E → EReal := fun x => max (U x) ((-M : ℝ) : EReal)
    let W_MR : E → ℝ := fun x => (W_M x).toReal
    let U_MR : E → ℝ := fun x => (U_M x).toReal
    have hW_M_sub : IsKSubharmonicOn k Ω W_M := isKSubharmonicOn_max_const hkN hW_sub (-M)
    have hU_M_sub : IsKSubharmonicOn k Ω U_M := isKSubharmonicOn_max_const hkN hU_sub (-M)
    have hM_eq : ∀ {F : E → EReal}, (∀ x ∈ Ω, F x ≤ 0) →
        ∀ x ∈ Ω, max (F x) ((-M : ℝ) : EReal) = ((max (F x) ((-M : ℝ) : EReal)).toReal : EReal) ∧
          |(max (F x) ((-M : ℝ) : EReal)).toReal| ≤ M := fun {F} hF_np x hx => by
      have hlo : ((-M : ℝ) : EReal) ≤ max (F x) ((-M : ℝ) : EReal) := le_max_right _ _
      have hhi : max (F x) ((-M : ℝ) : EReal) ≤ (0 : EReal) :=
        max_le (hF_np x hx) (EReal.coe_le_coe_iff.mpr (by linarith))
      have heq : max (F x) ((-M : ℝ) : EReal) = ((max (F x) ((-M : ℝ) : EReal)).toReal : EReal) :=
        (EReal.coe_toReal (hhi.trans_lt (EReal.coe_lt_top 0)).ne
          ((EReal.bot_lt_coe (-M)).trans_le hlo).ne').symm
      refine ⟨heq, ?_⟩
      have hlo' : -M ≤ (max (F x) ((-M : ℝ) : EReal)).toReal :=
        EReal.coe_le_coe_iff.mp (hlo.trans_eq heq)
      have hhi' : (max (F x) ((-M : ℝ) : EReal)).toReal ≤ 0 :=
        EReal.coe_le_coe_iff.mp (heq.symm.trans_le hhi)
      rw [abs_of_nonpos hhi']; linarith
    have hconn_ball : IsConnected (ball x₀ R) :=
      (convex_ball x₀ R).isConnected ⟨x₀, mem_ball_self hR_pos⟩
    have hW_MR_loc : ∀ K : Set E, IsCompact K → K ⊆ ball x₀ R → IntegrableOn W_MR K volume :=
      (locallyIntegrableOn_and_ae_ne_bot_of_isKSubharmonicOn hk1 hkN isOpen_ball hconn_ball
        (isKSubharmonicOn_mono_set hball_sub hW_M_sub)
        ⟨x₀, mem_ball_self hR_pos,
          ((EReal.bot_lt_coe (-M)).trans_le (le_max_right _ _)).ne'⟩).2
    have hU_MR_loc : ∀ K : Set E, IsCompact K → K ⊆ ball x₀ R → IntegrableOn U_MR K volume :=
      (locallyIntegrableOn_and_ae_ne_bot_of_isKSubharmonicOn hk1 hkN isOpen_ball hconn_ball
        (isKSubharmonicOn_mono_set hball_sub hU_M_sub)
        ⟨x₀, mem_ball_self hR_pos,
          ((EReal.bot_lt_coe (-M)).trans_le (le_max_right _ _)).ne'⟩).2
    have hint_moll : ∀ {F : E → ℝ},
        (∀ K : Set E, IsCompact K → K ⊆ ball x₀ R → IntegrableOn F K volume) →
        (∀ x ∈ ball x₀ R, |F x| ≤ M) → ∀ ε ∈ Ioo 0 R,
          Integrable (fun y : E => radMollifier (n := n) ε y * F (x₀ - y)) :=
      fun {F} hF_loc hF_bdd ε hε => by
        have hcl_sub : closedBall x₀ ε ⊆ ball x₀ R := closedBall_subset_ball hε.2
        have hF_ind_aesm : AEStronglyMeasurable ((closedBall x₀ ε).indicator F) volume :=
          ((hF_loc (closedBall x₀ ε) (isCompact_closedBall x₀ ε) hcl_sub).integrable_indicator
            measurableSet_closedBall).aestronglyMeasurable
        have hr_int : Integrable (radMollifier (n := n) ε) volume :=
          (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_radMollifier hε.1)
        have hcongr : (fun y : E => radMollifier (n := n) ε y *
            (closedBall x₀ ε).indicator F (x₀ - y)) =
            fun y : E => radMollifier (n := n) ε y * F (x₀ - y) := funext fun y => by
          by_cases hy : ‖y‖ ≤ ε
          · have hmem : x₀ - y ∈ closedBall x₀ ε := by
              rw [mem_closedBall, dist_eq_norm, show x₀ - y - x₀ = -y by abel, norm_neg]
              exact hy
            rw [indicator_of_mem hmem]
          · push Not at hy
            rw [radMollifier_eq_zero_of_le_norm hε.1 hy.le, zero_mul, zero_mul]
        rw [← hcongr]
        refine (hr_int.norm.const_mul M).mono'
          ((contDiff_radMollifier ε).continuous.aestronglyMeasurable.mul
            (hF_ind_aesm.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume x₀).quasiMeasurePreserving))
          (Eventually.of_forall fun y => ?_)
        rw [norm_mul, mul_comm M, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        by_cases hy : x₀ - y ∈ closedBall x₀ ε
        · rw [indicator_of_mem hy]; exact hF_bdd (x₀ - y) (hcl_sub hy)
        · rw [indicator_of_notMem hy, abs_zero]; exact hM_pos.le
    have hmoll_le : ∀ ε ∈ Ioo 0 R,
        pvMoll (n := n) ε W_MR x₀ ≤ pvMoll (n := n) ε U_MR x₀ := fun ε hε => by
      rw [mollify_apply, mollify_apply]
      refine integral_mono_ae
        (hint_moll hW_MR_loc (fun x hx => (hM_eq hW_nonpos x (hball_sub hx)).2) ε hε)
        (hint_moll hU_MR_loc (fun x hx => (hM_eq hU_nonpos x (hball_sub hx)).2) ε hε) ?_
      have hae_Ω : ∀ᵐ z ∂volume, z ∈ Ω → W z ≤ U z :=
        (ae_restrict_iff' hΩ.measurableSet).mp hae
      have hshift := (Measure.measurePreserving_sub_left volume x₀).quasiMeasurePreserving.ae hae_Ω
      filter_upwards [hshift] with y hy
      by_cases hyε : ‖y‖ < ε
      · have hmem : x₀ - y ∈ Ω := hball_sub (by
          rw [mem_ball, dist_eq_norm, show x₀ - y - x₀ = -y by abel, norm_neg]
          exact hyε.trans hε.2)
        have hle_M : W_M (x₀ - y) ≤ U_M (x₀ - y) := max_le_max_right _ (hy hmem)
        have hle_R : W_MR (x₀ - y) ≤ U_MR (x₀ - y) := EReal.coe_le_coe_iff.mp (by
          rw [← (hM_eq hW_nonpos (x₀ - y) hmem).1, ← (hM_eq hU_nonpos (x₀ - y) hmem).1]
          exact hle_M)
        exact mul_le_mul_of_nonneg_left hle_R (radMollifier_nonneg hε.1 y)
      · push Not at hyε
        rw [radMollifier_eq_zero_of_le_norm hε.1 hyε, zero_mul, zero_mul]
    have hlim_W := tendsto_mollify_of_isKSubharmonicOn hk1 hkN hΩ hW_M_sub hR_pos hball_sub
      (fun x hx => (hM_eq hW_nonpos x (hball_sub hx)).1)
      (fun x hx => (hM_eq hW_nonpos x (hball_sub hx)).2)
    have hlim_U := tendsto_mollify_of_isKSubharmonicOn hk1 hkN hΩ hU_M_sub hR_pos hball_sub
      (fun x hx => (hM_eq hU_nonpos x (hball_sub hx)).1)
      (fun x hx => (hM_eq hU_nonpos x (hball_sub hx)).2)
    have hMR_le : W_MR x₀ ≤ U_MR x₀ :=
      le_of_tendsto_of_tendsto hlim_W hlim_U (eventually_of_mem (Ioo_mem_nhdsGT hR_pos) hmoll_le)
    have hM_le : W_M x₀ ≤ U_M x₀ := by
      dsimp only [W_M, U_M]
      rw [(hM_eq hW_nonpos x₀ hx₀).1, (hM_eq hU_nonpos x₀ hx₀).1]
      exact EReal.coe_le_coe_iff.mpr hMR_le
    have hW_M_a : W_M x₀ = (a : EReal) := by
      dsimp only [W_M]
      rw [hWx, max_eq_left (EReal.coe_le_coe_iff.mpr hM_lt_a.le)]
    rw [hW_M_a] at hM_le
    by_contra hnot
    push Not at hnot
    have hlt_max : U_M x₀ < (a : EReal) := max_lt hnot (EReal.coe_lt_coe_iff.mpr hM_lt_a)
    exact (lt_of_le_of_lt hM_le hlt_max).false

/-! ### 5. Main Proof of Phuc–Verbitsky Additive-Measure Comparison (`N = n + 1` and General `N`) -/

private lemma phucVerbitsky_kHessianComparison_aux
    {k : ℕ} {Ω : Set E}
    {μOp : (E → EReal) → Measure E}
    {μ ν νBar : Measure E} {u : E → EReal}
    (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    (hμ : μ Ω < ⊤) (hνBar : νBar Ω < ⊤) (hν_le : ν.restrict Ω ≤ νBar.restrict Ω)
    (hu : IsKHessianDirichletSol k Ω μOp μ u)
    (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar) :
    ∃ w, IsKHessianDirichletSol k Ω μOp (μ + ν) w ∧ ∀ x ∈ Ω, u x ≤ w x := by
  classical
  obtain ⟨vBar, hvBar⟩ := hνBar_sol
  have hu' := (isKHessianDirichletSol_iff k Ω μOp μ u).mp hu
  have hvBar' := (isKHessianDirichletSol_iff k Ω μOp νBar vBar).mp hvBar
  let U : E → EReal := -u
  let V : E → EReal := -vBar
  have hU_phi : U ∈ PhiKSubharmonic k Ω := hu'.2.1
  have hV_phi : V ∈ PhiKSubharmonic k Ω := hvBar'.2.1
  have hU_sub : IsKSubharmonicOn k Ω U := ((mem_phiKSubharmonic_iff U).mp hU_phi).1
  have hU_ne_bot : ∃ x₀ ∈ Ω, U x₀ ≠ ⊥ := ((mem_phiKSubharmonic_iff U).mp hU_phi).2
  have hV_sub : IsKSubharmonicOn k Ω V := ((mem_phiKSubharmonic_iff V).mp hV_phi).1
  have hV_ne_bot : ∃ x₀ ∈ Ω, V x₀ ≠ ⊥ := ((mem_phiKSubharmonic_iff V).mp hV_phi).2
  have hU_nonpos : ∀ x ∈ Ω, U x ≤ 0 := fun x hx => by
    have h := EReal.neg_le_neg_iff.mpr (hu'.1 x hx)
    simpa only [U, Pi.neg_apply, neg_zero] using h
  have hV_nonpos : ∀ x ∈ Ω, V x ≤ 0 := fun x hx => by
    have h := EReal.neg_le_neg_iff.mpr (hvBar'.1 x hx)
    simpa only [V, Pi.neg_apply, neg_zero] using h
  have hU_bdry : ContinuousNearBoundaryZero Ω (-U) := by
    simpa only [U, neg_neg] using hu'.2.2.1
  have hV_bdry : ContinuousNearBoundaryZero Ω (-V) := by
    simpa only [V, neg_neg] using hvBar'.2.2.1
  -- Step 1: Global defining function `Ψ` and global `C²` approximations of `U` and `V`
  obtain ⟨W₀, Ψ, _, hW₀_sub, hΨ_c2, hΨ_neg, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨c_φ, φSeq, δ_φ, hc_φ, hδφ_pos, hδφ_lim, hφ_c2, hφ_nonpos, hφ_fr, hφ_adm, hφ_pt,
      hφ_moll, hφ_unif⟩ :=
    exists_c2_approx_of_continuousNearBoundaryZero hk1 hkN hΩ hW₀_sub hΨ_c2 hΨ_neg hΨ_zero hΨ_adm
      hU_sub hU_nonpos hU_bdry
  obtain ⟨c_ψ, ψSeq, δ_ψ, hc_ψ, hδψ_pos, hδψ_lim, hψ_c2, hψ_nonpos, hψ_fr, hψ_adm, hψ_pt,
      hψ_moll, hψ_unif⟩ :=
    exists_c2_approx_of_continuousNearBoundaryZero hk1 hkN hΩ hW₀_sub hΨ_c2 hΨ_neg hΨ_zero hΨ_adm
      hV_sub hV_nonpos hV_bdry
  -- Step 2: Hessian measure identification and vague convergence for `φSeq` and `ψSeq`
  have hφ_phi : ∀ j, (fun x => (φSeq j x : EReal)) ∈ PhiKSubharmonic k Ω := fun j =>
    (mem_phiKSubharmonic_iff _).mpr
      ⟨isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN hΩ.isOpen (hφ_c2 j).contDiffOn
          (hφ_adm j),
        let ⟨x, hx⟩ := hΩ.nonempty; ⟨x, hx, EReal.coe_ne_bot _⟩⟩
  have hψ_phi : ∀ j, (fun x => (ψSeq j x : EReal)) ∈ PhiKSubharmonic k Ω := fun j =>
    (mem_phiKSubharmonic_iff _).mpr
      ⟨isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN hΩ.isOpen (hψ_c2 j).contDiffOn
          (hψ_adm j),
        let ⟨x, hx⟩ := hΩ.nonempty; ⟨x, hx, EReal.coe_ne_bot _⟩⟩
  let μSeq : ℕ → Measure E := fun j =>
    volume.withDensity fun x => ENNReal.ofReal (kHessianOp k (φSeq j) x)
  let νBarSeq : ℕ → Measure E := fun j =>
    volume.withDensity fun x => ENNReal.ofReal (kHessianOp k (ψSeq j) x)
  have hμSeq_eq : ∀ j, (μOp (fun x => (φSeq j x : EReal))).restrict Ω = (μSeq j).restrict Ω :=
    fun j => hTW.classical_consistent (hφ_phi j) (hφ_c2 j).contDiffOn (fun _ _ => rfl)
  have hνBarSeq_eq : ∀ j, (μOp (fun x => (ψSeq j x : EReal))).restrict Ω =
      (νBarSeq j).restrict Ω :=
    fun j => hTW.classical_consistent (hψ_phi j) (hψ_c2 j).contDiffOn (fun _ _ => rfl)
  have hμSeq_vague : TendstoVaguelyOn Ω μSeq μ :=
    (tendstoVaguelyOn_congr_restrict hμSeq_eq hu'.2.2.2).mp
      (hTW.tendstoVaguelyOn hφ_phi hU_phi
        (fun K _ hKΩ => ⟨0, fun j x hx => EReal.coe_le_coe_iff.mpr (hφ_nonpos j x (hKΩ hx))⟩)
        ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (Eventually.of_forall hφ_pt)))
  have hνBarSeq_vague : TendstoVaguelyOn Ω νBarSeq νBar :=
    (tendstoVaguelyOn_congr_restrict hνBarSeq_eq hvBar'.2.2.2).mp
      (hTW.tendstoVaguelyOn hψ_phi hV_phi
        (fun K _ hKΩ => ⟨0, fun j x hx => EReal.coe_le_coe_iff.mpr (hψ_nonpos j x (hKΩ hx))⟩)
        ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (Eventually.of_forall hψ_pt)))
  have hμ_fin_K : ∀ K : Set E, IsCompact K → K ⊆ Ω → μ K < ⊤ := fun K _ hKΩ =>
    (measure_mono hKΩ).trans_lt hμ
  have hνBar_fin_K : ∀ K : Set E, IsCompact K → K ⊆ Ω → νBar K < ⊤ := fun K _ hKΩ =>
    (measure_mono hKΩ).trans_lt hνBar
  have hν_fin_K : ∀ K : Set E, IsCompact K → K ⊆ Ω → ν K < ⊤ := fun K hK hKΩ => by
    have h1 : ν K = (ν.restrict Ω) K := by
      rw [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKΩ]
    have h2 : (νBar.restrict Ω) K = νBar K := by
      rw [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKΩ]
    rw [h1]
    exact (hν_le K).trans_lt (h2.symm ▸ hνBar_fin_K K hK hKΩ)
  have hμSeq_fin : ∀ j, ∀ K : Set E, IsCompact K → K ⊆ Ω → μSeq j K < ⊤ := fun j K hK hKΩ => by
    have h1 : μSeq j K = (μSeq j).restrict Ω K := by
      rw [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKΩ]
    rw [h1, ← hμSeq_eq j, Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKΩ]
    exact hTW.measure_compact_lt_top (hφ_phi j) hK hKΩ
  have hνBarSeq_fin : ∀ j, ∀ K : Set E, IsCompact K → K ⊆ Ω → νBarSeq j K < ⊤ :=
    fun j K hK hKΩ => by
      have h1 : νBarSeq j K = (νBarSeq j).restrict Ω K := by
        rw [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKΩ]
      rw [h1, ← hνBarSeq_eq j, Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKΩ]
      exact hTW.measure_compact_lt_top (hψ_phi j) hK hKΩ
  -- Step 3: Continuous Radon–Nikodym approximation and diagonal vague extraction
  obtain ⟨gSeq, hg_cont, hg_range, hg_vague⟩ :=
    exists_continuous_rnDeriv_approx hΩ.isOpen hνBar hν_le
  obtain ⟨jSeq, hj_mono, hj_vague⟩ :=
    exists_diagonal_tendstoVaguelyOn hΩ.isOpen hνBarSeq_fin hνBar_fin_K hνBarSeq_vague
      hg_cont hg_range hg_vague
  -- Step 4: Clamped continuous nonnegative densities `hSeq` and global Perron solutions `WSeq`
  let hSeq : ℕ → E → ℝ := fun m x =>
    max (kHessianOp k (φSeq (jSeq m)) x) 0 +
      gSeq m x * max (kHessianOp k (ψSeq (jSeq m)) x) 0
  have hφ_op_cont : ∀ j, Continuous (kHessianOp k (φSeq j)) := fun j =>
    ((cont_pvElemSymm k).comp
      (continuousOn_univ.mp
        (continuousOn_hessianMatrix_of_contDiffOn isOpen_univ (hφ_c2 j).contDiffOn))).congr
      fun x => (kHessianOp_def k (φSeq j) x).symm
  have hψ_op_cont : ∀ j, Continuous (kHessianOp k (ψSeq j)) := fun j =>
    ((cont_pvElemSymm k).comp
      (continuousOn_univ.mp
        (continuousOn_hessianMatrix_of_contDiffOn isOpen_univ (hψ_c2 j).contDiffOn))).congr
      fun x => (kHessianOp_def k (ψSeq j) x).symm
  have hh_cont : ∀ m, ContinuousOn (hSeq m) (closure Ω) := fun m =>
    (((hφ_op_cont (jSeq m)).max continuous_const).add
      ((hg_cont m).mul ((hψ_op_cont (jSeq m)).max continuous_const))).continuousOn
  have hh_nn_all : ∀ m x, 0 ≤ hSeq m x := fun m x =>
    add_nonneg (le_max_right _ _) (mul_nonneg (hg_range m x).1 (le_max_right _ _))
  have hφ_op_nn : ∀ j, ∀ x ∈ Ω, 0 ≤ kHessianOp k (φSeq j) x := fun j x hx => by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hφ_adm j x hx)).2 k hk1 le_rfl
  have hψ_op_nn : ∀ j, ∀ x ∈ Ω, 0 ≤ kHessianOp k (ψSeq j) x := fun j x hx => by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hψ_adm j x hx)).2 k hk1 le_rfl
  have hh_eq_Ω : ∀ m, ∀ x ∈ Ω,
      hSeq m x = kHessianOp k (φSeq (jSeq m)) x + gSeq m x * kHessianOp k (ψSeq (jSeq m)) x :=
    fun m x hx => by
      dsimp only [hSeq]
      rw [max_eq_left (hφ_op_nn (jSeq m) x hx), max_eq_left (hψ_op_nn (jSeq m) x hx)]
  have hh_ge_φ : ∀ m, ∀ x ∈ Ω, kHessianOp k (φSeq (jSeq m)) x ≤ hSeq m x := fun m x hx => by
    rw [hh_eq_Ω m x hx]
    linarith [mul_nonneg (hg_range m x).1 (hψ_op_nn (jSeq m) x hx)]
  have hh_le_sum : ∀ m, ∀ x ∈ Ω,
      hSeq m x ≤ kHessianOp k (φSeq (jSeq m)) x + kHessianOp k (ψSeq (jSeq m)) x :=
    fun m x hx => by
      rw [hh_eq_Ω m x hx]
      have h1 : gSeq m x * kHessianOp k (ψSeq (jSeq m)) x ≤ kHessianOp k (ψSeq (jSeq m)) x := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hg_range m x).2 (hψ_op_nn (jSeq m) x hx)
      linarith
  let νSeq : ℕ → Measure E := fun m =>
    μSeq (jSeq m) + (νBarSeq (jSeq m)).withDensity fun x => ENNReal.ofReal (gSeq m x)
  have hh_meas_eq : ∀ m,
      (volume.withDensity fun x => ENNReal.ofReal (hSeq m x)).restrict Ω =
        (νSeq m).restrict Ω := fun m => by
    have hf1_m : Measurable (fun x => ENNReal.ofReal (kHessianOp k (φSeq (jSeq m)) x)) :=
      ENNReal.continuous_ofReal.measurable.comp (hφ_op_cont (jSeq m)).measurable
    have hf2_m : Measurable (fun x => ENNReal.ofReal (kHessianOp k (ψSeq (jSeq m)) x)) :=
      ENNReal.continuous_ofReal.measurable.comp (hψ_op_cont (jSeq m)).measurable
    have hg_m : Measurable (fun x => ENNReal.ofReal (gSeq m x)) :=
      ENNReal.continuous_ofReal.measurable.comp (hg_cont m).measurable
    dsimp only [νSeq, μSeq, νBarSeq]
    rw [Measure.restrict_add, ← withDensity_mul volume hf2_m hg_m,
      restrict_withDensity hΩ.isOpen.measurableSet,
      restrict_withDensity hΩ.isOpen.measurableSet,
      restrict_withDensity hΩ.isOpen.measurableSet,
      ← withDensity_add_left hf1_m]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [hh_eq_Ω m x hx,
      ENNReal.ofReal_add (hφ_op_nn (jSeq m) x hx)
        (mul_nonneg (hg_range m x).1 (hψ_op_nn (jSeq m) x hx)),
      ENNReal.ofReal_mul (hg_range m x).1, mul_comm (ENNReal.ofReal (gSeq m x))]
  have hνSeq_vague : TendstoVaguelyOn Ω νSeq (μ + ν) := by
    refine tendstoVaguelyOn_add (fun m => hμSeq_fin (jSeq m)) (fun m K hK hKΩ => ?_)
      hμ_fin_K hν_fin_K (tendstoVaguelyOn_comp_strictMono hj_mono hμSeq_vague) hj_vague
    rw [withDensity_apply _ hK.measurableSet]
    have hle : ∫⁻ x in K, ENNReal.ofReal (gSeq m x) ∂(νBarSeq (jSeq m)) ≤
        νBarSeq (jSeq m) K := by
      calc ∫⁻ x in K, ENNReal.ofReal (gSeq m x) ∂(νBarSeq (jSeq m))
          ≤ ∫⁻ _ in K, 1 ∂(νBarSeq (jSeq m)) :=
            setLIntegral_mono' hK.measurableSet fun x _ =>
              (ENNReal.ofReal_le_ofReal (hg_range m x).2).trans_eq ENNReal.ofReal_one
        _ = νBarSeq (jSeq m) K := by rw [setLIntegral_const, one_mul]
    exact hle.trans_lt (hνBarSeq_fin (jSeq m) K hK hKΩ)
  let WSeq : ℕ → E → ℝ := fun m => perronSol k Ω (hSeq m)
  have hW_cont : ∀ m, ContinuousOn (WSeq m) (closure Ω) := fun m =>
    continuousOn_perronSol hk1 hkN hΩ (hh_cont m) (fun x _ => hh_nn_all m x)
  have hW_nonpos : ∀ m, ∀ x ∈ closure Ω, WSeq m x ≤ 0 := fun m _ hx =>
    perronSol_nonpos hk1 hkN hΩ (hh_cont m) (fun x _ => hh_nn_all m x) hx
  have hW_fr : ∀ m, ∀ x ∈ frontier Ω, WSeq m x = 0 := fun m _ hx =>
    perronSol_eq_zero_frontier hk1 hkN hΩ (hh_cont m) (fun x _ => hh_nn_all m x) hx
  have hW_phi : ∀ m, (fun x => (WSeq m x : EReal)) ∈ PhiKSubharmonic k Ω := fun m =>
    perronSol_mem_phiKSubharmonic hk1 hkN hΩ (hh_cont m) (fun x _ => hh_nn_all m x)
  have hW_meas : ∀ m, (μOp (fun x => (WSeq m x : EReal))).restrict Ω = (νSeq m).restrict Ω :=
    fun m =>
      (hTW.restrict_perronSol_eq hk1 hkN hΩ (hh_cont m) (fun x _ => hh_nn_all m x)).trans
        (hh_meas_eq m)
  have hW_le_φ : ∀ m, ∀ x ∈ closure Ω, WSeq m x ≤ φSeq (jSeq m) x := fun m x hx =>
    perronSol_le_classical hk1 hkN hΩ (hh_cont m) (fun y _ => hh_nn_all m y)
      (hφ_c2 (jSeq m)).contDiffOn (hφ_c2 (jSeq m)).continuous.continuousOn
      (hφ_adm (jSeq m)) (hh_ge_φ m) (fun y hy => (hφ_fr (jSeq m) y hy).ge) x hx
  have hsum_le_W : ∀ m, ∀ x ∈ closure Ω, φSeq (jSeq m) x + ψSeq (jSeq m) x ≤ WSeq m x :=
    fun m x hx =>
      classical_le_perronSol hk1 hkN hΩ.isOpen hΩ.isBounded (hh_cont m) (fun y _ => hh_nn_all m y)
        ((hφ_c2 (jSeq m)).add (hψ_c2 (jSeq m))).contDiffOn
        ((hφ_c2 (jSeq m)).continuous.add (hψ_c2 (jSeq m)).continuous).continuousOn
        (fun y hy =>
          (kHessianOp_add_ge hk1 hkN hΩ.isOpen hy (hφ_c2 (jSeq m)).contDiffOn
            (hψ_c2 (jSeq m)).contDiffOn (hφ_adm (jSeq m) y hy) (hψ_adm (jSeq m) y hy)).1)
        (fun y hy =>
          (hh_le_sum m y hy).trans
            (kHessianOp_add_ge hk1 hkN hΩ.isOpen hy (hφ_c2 (jSeq m)).contDiffOn
              (hψ_c2 (jSeq m)).contDiffOn (hφ_adm (jSeq m) y hy) (hψ_adm (jSeq m) y hy)).2)
        (fun y hy => by rw [hφ_fr (jSeq m) y hy, hψ_fr (jSeq m) y hy, add_zero]) x hx
  -- Step 5: Local `L^1` bounds and Hörmander compactness extraction
  have hφ_l1 := exists_l1_bound_of_c2_approx hk1 hkN hΩ.isOpen hΩ.isConnected hU_sub hU_nonpos
    hU_ne_bot hδφ_pos hδφ_lim hφ_c2 hφ_moll
  have hψ_l1 := exists_l1_bound_of_c2_approx hk1 hkN hΩ.isOpen hΩ.isConnected hV_sub hV_nonpos
    hV_ne_bot hδψ_pos hδψ_lim hψ_c2 hψ_moll
  have hW_l1 : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ m, ∫ x in K, |WSeq m x| ≤ C :=
    fun K hK hKΩ => by
      obtain ⟨C₁, hC₁⟩ := hφ_l1 K hK hKΩ
      obtain ⟨C₂, hC₂⟩ := hψ_l1 K hK hKΩ
      refine ⟨C₁ + C₂, fun m => ?_⟩
      have h1 : IntegrableOn (fun x => |φSeq (jSeq m) x|) K volume :=
        (hφ_c2 (jSeq m)).continuous.abs.continuousOn.integrableOn_compact hK
      have h2 : IntegrableOn (fun x => |ψSeq (jSeq m) x|) K volume :=
        (hψ_c2 (jSeq m)).continuous.abs.continuousOn.integrableOn_compact hK
      have hW_int : IntegrableOn (fun x => |WSeq m x|) K volume :=
        ((hW_cont m).mono (hKΩ.trans subset_closure)).abs.integrableOn_compact hK
      have hle : ∫ x in K, |WSeq m x| ≤
          ∫ x in K, (|φSeq (jSeq m) x| + |ψSeq (jSeq m) x|) := by
        refine setIntegral_mono_on hW_int (h1.add h2) hK.measurableSet fun x hx => ?_
        have hlo := hsum_le_W m x (subset_closure (hKΩ hx))
        rw [abs_of_nonpos (hW_nonpos m x (subset_closure (hKΩ hx))),
          abs_of_nonpos (hφ_nonpos (jSeq m) x (hKΩ hx)),
          abs_of_nonpos (hψ_nonpos (jSeq m) x (hKΩ hx))]
        linarith
      rw [integral_add h1 h2] at hle
      linarith [hC₁ (jSeq m), hC₂ (jSeq m)]
  obtain ⟨φ₁, W, hφ₁_mono, hW_lim_phi, hW_lim_nonpos, hW_ae_tendsto⟩ :=
    exists_subseq_ae_tendsto_of_isKSubharmonicOn hk1 hkN hΩ.isOpen hΩ.nonempty
      (fun m => (hW_cont m).mono subset_closure)
      (fun m => ((mem_phiKSubharmonic_iff _).mp (hW_phi m)).1)
      (fun m x hx => hW_nonpos m x (subset_closure hx)) hW_l1
  have hW_lim_sub : IsKSubharmonicOn k Ω W := ((mem_phiKSubharmonic_iff W).mp hW_lim_phi).1
  -- Step 6: Uniform collar Arzelà–Ascoli extraction and collar identification of `W`
  let c_col : ℝ := min c_φ c_ψ
  have hc_col : 0 < c_col := lt_min hc_φ hc_ψ
  let K_col : Set E := {x ∈ closure Ω | -c_col ≤ Ψ x}
  let K_col' : Set E := {x ∈ closure Ω | -(c_col / 2) ≤ Ψ x}
  have hK_col'_comp : IsCompact K_col' :=
    hΩ.isBounded.isCompact_closure.inter_right (isClosed_le continuous_const hΨ_c2.continuous)
  have hK_col_sub_φ : K_col ⊆ {x ∈ closure Ω | -c_φ ≤ Ψ x} := fun x hx =>
    ⟨hx.1, by linarith [hx.2, min_le_left c_φ c_ψ]⟩
  have hK_col_sub_ψ : K_col ⊆ {x ∈ closure Ω | -c_ψ ≤ Ψ x} := fun x hx =>
    ⟨hx.1, by linarith [hx.2, min_le_right c_φ c_ψ]⟩
  have hφ₁_j_mono : StrictMono (fun m => jSeq (φ₁ m)) := hj_mono.comp hφ₁_mono
  obtain ⟨hcol_bdd, hcol_equi⟩ := equicontinuous_on_collar hk1 hkN hΩ hΨ_c2.continuous hc_col
    (φSeq := fun m => φSeq (jSeq (φ₁ m))) (ψSeq := fun m => ψSeq (jSeq (φ₁ m)))
    (hSeq := fun m => hSeq (φ₁ m)) (WSeq := fun m => WSeq (φ₁ m))
    (fun m => hφ_c2 _) (fun m => hφ_fr _) (fun m => hφ_adm _)
    (tendstoUniformlyOn_comp_strictMono hφ₁_j_mono (hφ_unif.mono hK_col_sub_φ))
    (fun m => hψ_c2 _) (fun m => hψ_fr _) (fun m => hψ_adm _)
    (tendstoUniformlyOn_comp_strictMono hφ₁_j_mono (hψ_unif.mono hK_col_sub_ψ))
    (fun m x _ => hh_nn_all _ x) (fun m => hh_le_sum _)
    (fun m => hW_cont _) (fun m => hW_nonpos _) (fun m => hW_fr _)
    (fun m => hsum_le_W _)
    (fun m x₀ R hR hball =>
      isBallKHessianSol_perronSol hk1 hkN hΩ (hh_cont _) (fun y _ => hh_nn_all _ y) hR hball)
  obtain ⟨φ₂, W_bdry, hφ₂_mono, hW_bdry_cont, hW_bdry_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_of_equicontinuous hK_col'_comp hcol_bdd hcol_equi
  have hW_bdry_fr : ∀ x ∈ frontier Ω, W_bdry x = 0 := fun x hx => by
    have hxK : x ∈ K_col' :=
      ⟨frontier_subset_closure hx, by rw [hΨ_zero x hx]; linarith⟩
    have h1 := hW_bdry_unif.tendsto_at hxK
    have h2 : Tendsto (fun m => WSeq (φ₁ (φ₂ m)) x) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun m => (hW_fr (φ₁ (φ₂ m)) x hx).symm
    exact tendsto_nhds_unique h1 h2
  let V' : Set E := {x : E | -(c_col / 2) < Ψ x}
  have hV'_open : IsOpen V' := isOpen_lt continuous_const hΨ_c2.continuous
  have hfr_sub_V' : frontier Ω ⊆ V' := fun x hx => by
    change -(c_col / 2) < Ψ x
    rw [hΨ_zero x hx]; linarith
  have hV'_cl_sub : V' ∩ closure Ω ⊆ K_col' := fun x hx => ⟨hx.2, hx.1.le⟩
  have hW_eq_bdry : ∀ x ∈ V' ∩ Ω, W x = (W_bdry x : EReal) := by
    refine eq_of_ae_eq_continuousOn_of_isKSubharmonicOn hk1 hkN hΩ.isOpen
      (hV'_open.inter hΩ.isOpen) inter_subset_right hW_lim_sub hW_lim_nonpos
      (hW_bdry_cont.mono (fun x hx => hV'_cl_sub ⟨hx.1, subset_closure hx.2⟩)) ?_
    have hae_sub := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right : V' ∩ Ω ⊆ Ω) hW_ae_tendsto
    filter_upwards [ae_restrict_mem (hV'_open.inter hΩ.isOpen).measurableSet, hae_sub] with
      x hx hlim
    have hlim1 : Tendsto (fun m => (WSeq (φ₁ (φ₂ m)) x : EReal)) atTop (𝓝 (W x)) :=
      hlim.comp hφ₂_mono.tendsto_atTop
    have hlim2 : Tendsto (fun m => (WSeq (φ₁ (φ₂ m)) x : EReal)) atTop (𝓝 (W_bdry x : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
        (hW_bdry_unif.tendsto_at (hV'_cl_sub ⟨hx.1, subset_closure hx.2⟩))
    exact tendsto_nhds_unique hlim1 hlim2
  -- Step 7: Assemble `w`, verify Dirichlet solution properties, and prove `u ≤ w` everywhere on `Ω`
  let w : E → EReal := fun x => if x ∈ Ω then -(W x) else 0
  have hw_nonneg : ∀ x ∈ Ω, (0 : EReal) ≤ w x := fun x hx => by
    dsimp only [w]; simp only [hx, ↓reduceIte]
    simpa using EReal.neg_le_neg_iff.mpr (hW_lim_nonpos x hx)
  have hnegw_eq_W : EqOn (-w) W Ω := fun x hx => by
    change -(w x) = W x
    dsimp only [w]; simp only [hx, ↓reduceIte, neg_neg]
  have hnegw_phi : (-w) ∈ PhiKSubharmonic k Ω := by
    refine (mem_phiKSubharmonic_iff (-w)).mpr ⟨?_, ?_⟩
    · exact (isKSubharmonicOn_congr fun x hx => (hnegw_eq_W hx).symm).mp hW_lim_sub
    · obtain ⟨x₀, hx₀, hne⟩ := ((mem_phiKSubharmonic_iff W).mp hW_lim_phi).2
      exact ⟨x₀, hx₀, (hnegw_eq_W hx₀).symm ▸ hne⟩
  have hw_bdry : ContinuousNearBoundaryZero Ω w := by
    rw [continuousNearBoundaryZero_iff]
    have hw_eq_neg : ∀ x ∈ V' ∩ closure Ω, w x = ((-(W_bdry x) : ℝ) : EReal) := fun x hx => by
      by_cases hxΩ : x ∈ Ω
      · dsimp only [w]; simp only [hxΩ, ↓reduceIte]
        rw [hW_eq_bdry x ⟨hx.1, hxΩ⟩, EReal.coe_neg]
      · have hxfr : x ∈ frontier Ω := ⟨hx.2, by rwa [hΩ.isOpen.interior_eq]⟩
        dsimp only [w]; simp only [hxΩ, ↓reduceIte]
        rw [hW_bdry_fr x hxfr, neg_zero, EReal.coe_zero]
    refine ⟨V', hV'_open, hfr_sub_V', fun x hx => ?_, ?_, fun x hx => ?_⟩
    · rw [hw_eq_neg x hx]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    · exact ((EReal.continuous_coe_iff.mpr continuous_id).comp_continuousOn
        ((hW_bdry_cont.mono hV'_cl_sub).neg)).congr fun x hx => hw_eq_neg x hx
    · have hxnot : x ∉ Ω := by
        have h := hx.2
        rwa [hΩ.isOpen.interior_eq] at h
      dsimp only [w]; simp only [hxnot, ↓reduceIte]
  have hnegw_meas : (μOp (-w)).restrict Ω = (μ + ν).restrict Ω := by
    rw [hTW.restrict_congr_of_eqOn hΩ.isOpen hnegw_phi hW_lim_phi hnegw_eq_W]
    refine hTW.restrict_eq_of_ae_tendsto hΩ.isOpen
      (fun K hK hKΩ => by
        simp only [FunLike.coe_add, Pi.add_apply]
        exact ENNReal.add_lt_top.mpr ⟨hμ_fin_K K hK hKΩ, hν_fin_K K hK hKΩ⟩)
      (fun m => hW_phi (φ₁ m)) hW_lim_phi
      (fun K _ hKΩ => ⟨0, fun m x hx =>
        EReal.coe_le_coe_iff.mpr (hW_nonpos (φ₁ m) x (subset_closure (hKΩ hx)))⟩)
      hW_ae_tendsto (fun m => hW_meas (φ₁ m))
      (tendstoVaguelyOn_comp_strictMono hφ₁_mono hνSeq_vague)
  have hW_le_U_ae : ∀ᵐ x ∂(volume.restrict Ω), W x ≤ U x := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hW_ae_tendsto] with x hx hlimW
    have hlimU : Tendsto (fun m => (φSeq (jSeq (φ₁ m)) x : EReal)) atTop (𝓝 (U x)) :=
      (hφ_pt x hx).comp hφ₁_j_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hlimW hlimU
      (Eventually.of_forall fun m =>
        EReal.coe_le_coe_iff.mpr (hW_le_φ (φ₁ m) x (subset_closure hx)))
  have hW_le_U : ∀ x ∈ Ω, W x ≤ U x :=
    le_of_ae_le_of_isKSubharmonicOn hk1 hkN hΩ.isOpen hW_lim_sub hW_lim_nonpos hU_sub hU_nonpos
      hW_le_U_ae
  refine ⟨w, (isKHessianDirichletSol_iff k Ω μOp (μ + ν) w).mpr
    ⟨hw_nonneg, hnegw_phi, hw_bdry, hnegw_meas⟩, fun x hx => ?_⟩
  dsimp only [w]; simp only [hx, ↓reduceIte]
  have h1 := EReal.neg_le_neg_iff.mpr (hW_le_U x hx)
  simpa only [U, Pi.neg_apply, neg_neg] using h1

public section

/-- Complete proof under standard Lean axioms of the Phuc–Verbitsky additive-measure $k$-Hessian
comparison and
existence theorem for arbitrary dimension `N : ℕ`. -/
theorem phucVerbitsky_kHessianComparison_proved
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {μ ν νBar : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    (hμ : μ Ω < ⊤) (hνBar : νBar Ω < ⊤) (hν_le : ν.restrict Ω ≤ νBar.restrict Ω)
    (hu : IsKHessianDirichletSol k Ω μOp μ u)
    (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar) :
    ∃ w, IsKHessianDirichletSol k Ω μOp (μ + ν) w ∧ ∀ x ∈ Ω, u x ≤ w x := by
  cases N with
  | zero => omega
  | succ n =>
    exact phucVerbitsky_kHessianComparison_aux hk1 hkN hΩ hTW hμ hνBar hν_le hu hνBar_sol

end

end KHessianComparison

end TauCeti.PDE
