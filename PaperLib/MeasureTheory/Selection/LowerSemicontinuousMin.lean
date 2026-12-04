/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Bases
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Parametric Fatou Lower Semicontinuity and Measurable Argmin Selection

This module proves textbook results on lower semicontinuity of parametric Lebesgue integrals,
coercive minimization on $\mathbb{R}$, and Borel measurable argmin selection for jointly lower
semicontinuous extended-nonnegative kernels on $\mathbb{R} \times \mathbb{R}$ (proved directly
from Mathlib via Kuratowski--Ryll-Nardzewski Cauchy ball refinement under standard Lean axioms):

* `PaperLib.MeasureTheory.Selection.lowerSemicontinuous_lintegral_of_continuous`: parametric
  Fatou lower semicontinuity for functions continuous in the parameter and measurable in the
  integration variable.
* `PaperLib.MeasureTheory.Selection.exists_isMinOn_univ_of_coercive`: global minimum attainment on
  $\mathbb{R}$ for coercive lower semicontinuous functions into $[0, \infty]$.
* `PaperLib.MeasureTheory.Selection.exists_measurable_isMinOn_real_of_lowerSemicontinuous`: Borel
  measurable argmin selector for jointly lower semicontinuous kernels
  $G : \mathbb{R} \times \mathbb{R} \to [0, \infty]$ with nonempty fiberwise minimizer sets.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory.Selection

/-- Parametric Fatou lower semicontinuity: if $x \mapsto F(x, z)$ is continuous on a
first-countable space $X$ for every $z \in Z$ and $z \mapsto F(x, z)$ is measurable for every
$x \in X$, then $x \mapsto \int^- z, F(x, z)\,d\nu(z)$ is lower semicontinuous. -/
theorem lowerSemicontinuous_lintegral_of_continuous {X Z : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace Z] (ν : Measure Z)
    {F : X → Z → ℝ≥0∞} (hF_meas : ∀ x, Measurable (F x))
    (hF_cont : ∀ z, Continuous (fun x ↦ F x z)) :
    LowerSemicontinuous (fun x ↦ ∫⁻ z, F x z ∂ν) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro x₀
  calc
    ∫⁻ z, F x₀ z ∂ν = ∫⁻ z, liminf (fun x ↦ F x z) (𝓝 x₀) ∂ν :=
      lintegral_congr fun z ↦ (((hF_cont z).tendsto x₀).liminf_eq).symm
    _ ≤ liminf (fun x ↦ ∫⁻ z, F x z ∂ν) (𝓝 x₀) :=
      lintegral_liminf_le hF_meas

/-- Any lower semicontinuous coercive function $g : \mathbb{R} \to [0, \infty]$ attains its global
minimum on $\mathbb{R}$. -/
theorem exists_isMinOn_univ_of_coercive {g : ℝ → ℝ≥0∞}
    (hg_lsc : LowerSemicontinuous g)
    (hg_coercive : ∀ B : ℝ≥0∞, B ≠ ⊤ → ∃ L : ℝ, 0 ≤ L ∧ ∀ u : ℝ, L < |u| → B < g u) :
    ∃ u₀ : ℝ, IsMinOn g Set.univ u₀ := by
  by_cases hfin : ∃ u₁ : ℝ, g u₁ ≠ ⊤
  · obtain ⟨u₁, hu₁⟩ := hfin
    obtain ⟨L, _, hL⟩ := hg_coercive (g u₁) hu₁
    let R : ℝ := max L |u₁|
    have hu₁_mem : u₁ ∈ Set.Icc (-R) R :=
      ⟨neg_le_of_abs_le (le_max_right L |u₁|), le_of_abs_le (le_max_right L |u₁|)⟩
    obtain ⟨u₀, _, hu₀_min⟩ :=
      (hg_lsc.lowerSemicontinuousOn (Set.Icc (-R) R)).exists_isMinOn
        ⟨u₁, hu₁_mem⟩ isCompact_Icc
    refine ⟨u₀, fun u _ ↦ ?_⟩
    by_cases hu_mem : u ∈ Set.Icc (-R) R
    · exact hu₀_min hu_mem
    · have habs : R < |u| := by
        by_contra hle
        have hle' : |u| ≤ R := not_lt.mp hle
        exact hu_mem ⟨neg_le_of_abs_le hle', le_of_abs_le hle'⟩
      have hL_lt : L < |u| := lt_of_le_of_lt (le_max_left L |u₁|) habs
      exact (hu₀_min hu₁_mem).trans (hL u hL_lt).le
  · refine ⟨0, fun u _ ↦ ?_⟩
    change g 0 ≤ g u
    have hu_top : g u = ⊤ := by
      by_contra hne
      exact hfin ⟨u, hne⟩
    rw [hu_top]
    exact le_top

private theorem lowerSemicontinuous_inf_compact {G : ℝ → ℝ → ℝ≥0∞}
    (hG_lsc : LowerSemicontinuous (Function.uncurry G))
    {K : Set ℝ} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) :
    LowerSemicontinuous (fun y : ℝ ↦ ⨅ u : K, G y u.1) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  have hsub_closed : IsClosed {p : ℝ × K | G p.1 p.2.1 ≤ a} := by
    have hcomp_lsc : LowerSemicontinuous (fun p : ℝ × K ↦ G p.1 p.2.1) :=
      hG_lsc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact lowerSemicontinuous_iff_isClosed_preimage.mp hcomp_lsc a
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have himg_closed : IsClosed (Prod.fst '' {p : ℝ × K | G p.1 p.2.1 ≤ a}) :=
    isClosedMap_fst_of_compactSpace _ hsub_closed
  have heq : (fun y : ℝ ↦ ⨅ u : K, G y u.1) ⁻¹' Set.Iic a =
      Prod.fst '' {p : ℝ × K | G p.1 p.2.1 ≤ a} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_image, mem_ofPred_eq]
    constructor
    · intro hle
      have hy_lsc : LowerSemicontinuousOn (G y) K :=
        (hG_lsc.comp (continuous_const.prodMk continuous_id :
          Continuous fun u : ℝ ↦ (y, u))).lowerSemicontinuousOn K
      obtain ⟨u₀, hu₀K, hu₀_min⟩ := hy_lsc.exists_isMinOn hK_ne hK_comp
      refine ⟨(y, ⟨u₀, hu₀K⟩), ?_, rfl⟩
      have h_eq : (⨅ u : K, G y u.1) = G y u₀ :=
        le_antisymm (iInf_le (fun u : K ↦ G y u.1) ⟨u₀, hu₀K⟩)
          (le_iInf fun u : K ↦ hu₀_min u.2)
      rwa [← h_eq]
    · rintro ⟨⟨y', ⟨u₀, hu₀K⟩⟩, hu₀_le, rfl⟩
      exact (iInf_le (fun u : K ↦ G y' u.1) ⟨u₀, hu₀K⟩).trans hu₀_le
  rw [heq]
  exact himg_closed

private lemma exists_ball_zero_real (d : ℕ → ℝ) (hd : DenseRange d)
    {A : Set ℝ} (h_ne : A.Nonempty) :
    ∃ k : ℕ, (A ∩ Metric.ball (d k) ((1 / 2 : ℝ) ^ 0)).Nonempty := by
  obtain ⟨z, hz⟩ := h_ne
  obtain ⟨k, hk⟩ := hd.exists_dist_lt z (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ 0)
  exact ⟨k, z, hz, by simpa [Metric.mem_ball, dist_comm] using hk⟩

private lemma exists_ball_step_real (d : ℕ → ℝ) (hd : DenseRange d)
    {A : Set ℝ} {c : ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h_ne : (A ∩ Metric.ball c r₂).Nonempty) :
    ∃ k : ℕ, (A ∩ (Metric.ball (d k) r₁ ∩ Metric.ball c r₂)).Nonempty := by
  obtain ⟨z, hzA, hzc⟩ := h_ne
  obtain ⟨k, hk⟩ := hd.exists_dist_lt z hr₁
  exact ⟨k, z, hzA, by simpa [Metric.mem_ball, dist_comm] using hk, hzc⟩

private noncomputable def realKrnData (d : ℕ → ℝ) (hd : DenseRange d)
    {F : ℝ → Set ℝ} (h_ne : ∀ ω, (F ω).Nonempty) :
    (n : ℕ) → (ω : ℝ) → { k : ℕ // (F ω ∩ Metric.ball (d k) ((1 / 2 : ℝ) ^ n)).Nonempty }
  | 0, ω => by
      classical
      let h_ex := exists_ball_zero_real d hd (h_ne ω)
      exact ⟨Nat.find h_ex, Nat.find_spec h_ex⟩
  | n + 1, ω => by
      classical
      let prev := realKrnData d hd h_ne n ω
      let h_step := exists_ball_step_real d hd (r₁ := (1 / 2 : ℝ) ^ (n + 1)) (by positivity) prev.2
      exact ⟨Nat.find h_step,
        (Nat.find_spec h_step).mono (Set.inter_subset_inter_right _ Set.inter_subset_left)⟩

private noncomputable def realKrnIndex (d : ℕ → ℝ) (hd : DenseRange d)
    {F : ℝ → Set ℝ} (h_ne : ∀ ω, (F ω).Nonempty) (n : ℕ) (ω : ℝ) : ℕ :=
  (realKrnData d hd h_ne n ω).1

private lemma realKrnIndex_ball_nonempty (d : ℕ → ℝ) (hd : DenseRange d)
    {F : ℝ → Set ℝ} (h_ne : ∀ ω, (F ω).Nonempty) (n : ℕ) (ω : ℝ) :
    (F ω ∩ Metric.ball (d (realKrnIndex d hd h_ne n ω)) ((1 / 2 : ℝ) ^ n)).Nonempty :=
  (realKrnData d hd h_ne n ω).2

private lemma realKrnIndex_step_inter_nonempty (d : ℕ → ℝ) (hd : DenseRange d)
    {F : ℝ → Set ℝ} (h_ne : ∀ ω, (F ω).Nonempty) (n : ℕ) (ω : ℝ) :
    (F ω ∩ (Metric.ball (d (realKrnIndex d hd h_ne (n + 1) ω)) ((1 / 2 : ℝ) ^ (n + 1)) ∩
      Metric.ball (d (realKrnIndex d hd h_ne n ω)) ((1 / 2 : ℝ) ^ n))).Nonempty := by
  classical
  exact Nat.find_spec
    (exists_ball_step_real d hd (r₁ := (1 / 2 : ℝ) ^ (n + 1)) (by positivity)
      (realKrnData d hd h_ne n ω).2)

private lemma measurable_realKrnIndex (d : ℕ → ℝ) (hd : DenseRange d)
    {F : ℝ → Set ℝ} (h_ne : ∀ ω, (F ω).Nonempty)
    (h_meas : ∀ U : Set ℝ, IsOpen U → MeasurableSet {ω : ℝ | (F ω ∩ U).Nonempty}) (n : ℕ) :
    Measurable (realKrnIndex d hd h_ne n) := by
  classical
  induction n with
  | zero =>
    change Measurable fun ω ↦ Nat.find (exists_ball_zero_real d hd (h_ne ω))
    exact measurable_find (fun ω ↦ exists_ball_zero_real d hd (h_ne ω)) fun k ↦
      h_meas (Metric.ball (d k) ((1 / 2 : ℝ) ^ 0)) Metric.isOpen_ball
  | succ m ih =>
    change Measurable fun ω ↦
      Nat.find (exists_ball_step_real d hd (r₁ := (1 / 2 : ℝ) ^ (m + 1)) (by positivity)
        (realKrnData d hd h_ne m ω).2)
    refine measurable_find
      (fun ω ↦ exists_ball_step_real d hd (r₁ := (1 / 2 : ℝ) ^ (m + 1)) (by positivity)
        (realKrnData d hd h_ne m ω).2)
      fun k ↦ ?_
    have h_eq :
        {ω : ℝ | (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (m + 1)) ∩
          Metric.ball (d (realKrnIndex d hd h_ne m ω)) ((1 / 2 : ℝ) ^ m))).Nonempty} =
        ⋃ j : ℕ, (realKrnIndex d hd h_ne m ⁻¹' {j}) ∩
          {ω : ℝ | (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (m + 1)) ∩
            Metric.ball (d j) ((1 / 2 : ℝ) ^ m))).Nonempty} := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro h
        exact ⟨realKrnIndex d hd h_ne m ω, rfl, h⟩
      · rintro ⟨j, rfl, h⟩
        exact h
    change MeasurableSet
      {ω : ℝ | (F ω ∩ (Metric.ball (d k) ((1 / 2 : ℝ) ^ (m + 1)) ∩
        Metric.ball (d (realKrnIndex d hd h_ne m ω)) ((1 / 2 : ℝ) ^ m))).Nonempty}
    rw [h_eq]
    refine MeasurableSet.iUnion fun j ↦ (ih (MeasurableSet.singleton j)).inter ?_
    exact h_meas _ (Metric.isOpen_ball.inter Metric.isOpen_ball)

private theorem kuratowskiRyllNardzewski_real {F : ℝ → Set ℝ}
    (h_closed : ∀ y, IsClosed (F y)) (h_ne : ∀ y, (F y).Nonempty)
    (h_meas : ∀ U : Set ℝ, IsOpen U → MeasurableSet {y : ℝ | (F y ∩ U).Nonempty}) :
    ∃ γ : ℝ → ℝ, Measurable γ ∧ ∀ y : ℝ, γ y ∈ F y := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ
  let f : ℕ → ℝ → ℝ := fun n y ↦ d (realKrnIndex d hd h_ne n y)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    (measurable_of_countable d).comp (measurable_realKrnIndex d hd h_ne h_meas n)
  have hf_ball : ∀ n y, (F y ∩ Metric.ball (f n y) ((1 / 2 : ℝ) ^ n)).Nonempty :=
    fun n y ↦ realKrnIndex_ball_nonempty d hd h_ne n y
  have hf_step : ∀ n y, dist (f (n + 1) y) (f n y) < 2 * (1 / 2 : ℝ) ^ n := by
    intro n y
    obtain ⟨z, _, hz₁, hz₀⟩ := realKrnIndex_step_inter_nonempty d hd h_ne n y
    rw [Metric.mem_ball] at hz₁ hz₀
    have h_tri : dist (f (n + 1) y) (f n y) ≤ dist (f (n + 1) y) z + dist z (f n y) :=
      dist_triangle _ _ _
    rw [dist_comm (f (n + 1) y) z] at h_tri
    have h_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have h_pow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
    linarith
  have h_cauchy : ∀ y, CauchySeq (fun n ↦ f n y) := by
    intro y
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 2 (by norm_num) fun n ↦ ?_
    have h_lt := hf_step n y
    rw [dist_comm] at h_lt
    exact h_lt.le
  let γ : ℝ → ℝ := fun y ↦ Classical.choose (cauchySeq_tendsto_of_complete (h_cauchy y))
  have hγ_tendsto : ∀ y, Tendsto (fun n ↦ f n y) atTop (𝓝 (γ y)) :=
    fun y ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (h_cauchy y))
  have hγ_meas : Measurable γ :=
    measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hγ_tendsto)
  have hγ_mem : ∀ y, γ y ∈ F y := by
    intro y
    let z : ℕ → ℝ := fun n ↦ (hf_ball n y).choose
    have hz_mem : ∀ n, z n ∈ F y := fun n ↦ (hf_ball n y).choose_spec.1
    have hz_ball : ∀ n, dist (z n) (f n y) < (1 / 2 : ℝ) ^ n := fun n ↦ by
      simpa [z, Metric.mem_ball] using (hf_ball n y).choose_spec.2
    have hz_tendsto : Tendsto z atTop (𝓝 (γ y)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hγ_tendsto y) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (half_pos hε) one_half_lt_one
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : dist (f n y) (γ y) < ε / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
      have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₂ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hn)
      have h3 : dist (z n) (f n y) < ε / 2 := lt_of_lt_of_le (hz_ball n) (le_trans h2 hN₂.le)
      have h_tri : dist (z n) (γ y) ≤ dist (z n) (f n y) + dist (f n y) (γ y) :=
        dist_triangle _ _ _
      linarith
    exact (h_closed y).mem_of_tendsto hz_tendsto (Filter.Eventually.of_forall hz_mem)
  exact ⟨γ, hγ_meas, hγ_mem⟩

/-- Measurable argmin selection for jointly lower semicontinuous kernels $G : \mathbb{R} \times
\mathbb{R} \to [0, \infty]$ with nonempty fiberwise minimizer sets. -/
theorem exists_measurable_isMinOn_real_of_lowerSemicontinuous {G : ℝ → ℝ → ℝ≥0∞}
    (hG_lsc : LowerSemicontinuous (Function.uncurry G))
    (hG_min : ∀ y : ℝ, ∃ u : ℝ, IsMinOn (G y) Set.univ u) :
    ∃ γ : ℝ → ℝ, Measurable γ ∧ ∀ y : ℝ, IsMinOn (G y) Set.univ (γ y) := by
  let V : ℝ → ℝ≥0∞ := fun y ↦ ⨅ u : ℝ, G y u
  let M : ℝ → Set ℝ := fun y ↦ {u : ℝ | IsMinOn (G y) Set.univ u}
  have hM_eq : ∀ y : ℝ, M y = {u : ℝ | G y u ≤ V y} := fun y ↦ by
    ext u
    simp only [M, IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ,
      true_implies, mem_ofPred_eq, V, le_iInf_iff]
  have hM_closed : ∀ y : ℝ, IsClosed (M y) := fun y ↦ by
    rw [hM_eq y]
    exact lowerSemicontinuous_iff_isClosed_preimage.mp
      (hG_lsc.comp (continuous_const.prodMk continuous_id : Continuous fun u : ℝ ↦ (y, u))) (V y)
  have hV_eq_nat : ∀ y : ℝ,
      V y = ⨅ n : ℕ, ⨅ u : Set.Icc (-(n : ℝ) - 1) ((n : ℝ) + 1), G y u.1 := fun y ↦ by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun n ↦ le_iInf fun u ↦ iInf_le (G y) u.1
    · refine le_iInf fun u ↦ ?_
      let n : ℕ := ⌈|u|⌉₊
      have hu_mem : u ∈ Set.Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
        have hle : |u| ≤ (n : ℝ) + 1 := (Nat.le_ceil |u|).trans (by linarith)
        exact ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
      exact (iInf_le _ n).trans (iInf_le (fun v : Set.Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) ↦
        G y v.1) ⟨u, hu_mem⟩)
  have hV_meas : Measurable V := by
    have hfun : V = fun y ↦ ⨅ n : ℕ, ⨅ u : Set.Icc (-(n : ℝ) - 1) ((n : ℝ) + 1), G y u.1 :=
      funext hV_eq_nat
    rw [hfun]
    refine Measurable.iInf fun n ↦
      (lowerSemicontinuous_inf_compact hG_lsc ?_ isCompact_Icc).measurable
    exact Set.nonempty_Icc.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hK_meas : ∀ (K : Set ℝ), K.Nonempty → IsCompact K →
      MeasurableSet {y : ℝ | (M y ∩ K).Nonempty} := fun K hK_ne hK_comp ↦ by
    have hVK_meas : Measurable (fun y : ℝ ↦ ⨅ u : K, G y u.1) :=
      (lowerSemicontinuous_inf_compact hG_lsc hK_ne hK_comp).measurable
    have hset_eq : {y : ℝ | (M y ∩ K).Nonempty} = {y : ℝ | (⨅ u : K, G y u.1) ≤ V y} := by
      ext y
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨u₀, hu₀M, hu₀K⟩
        rw [hM_eq y, mem_ofPred_eq] at hu₀M
        exact (iInf_le (fun u : K ↦ G y u.1) ⟨u₀, hu₀K⟩).trans hu₀M
      · intro hle
        have hy_lsc : LowerSemicontinuousOn (G y) K :=
          (hG_lsc.comp (continuous_const.prodMk continuous_id :
            Continuous fun u : ℝ ↦ (y, u))).lowerSemicontinuousOn K
        obtain ⟨u₀, hu₀K, hu₀_min⟩ := hy_lsc.exists_isMinOn hK_ne hK_comp
        have hGu₀ : G y u₀ ≤ V y := by
          have h_eq : G y u₀ = ⨅ u : K, G y u.1 :=
            le_antisymm (le_iInf fun u : K ↦ hu₀_min u.2)
              (iInf_le (fun u : K ↦ G y u.1) ⟨u₀, hu₀K⟩)
          rwa [h_eq]
        refine ⟨u₀, ?_, hu₀K⟩
        rw [hM_eq y, mem_ofPred_eq]
        exact hGu₀
    rw [hset_eq]
    exact measurableSet_le hVK_meas hV_meas
  refine kuratowskiRyllNardzewski_real hM_closed hG_min fun U hU ↦ ?_
  let Idx := {q : ℚ × ℚ // (q.1 : ℝ) ≤ (q.2 : ℝ) ∧ Set.Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ U}
  have hU_eq : U = ⋃ q : Idx, Set.Icc (q.1.1 : ℝ) (q.1.2 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hxU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      obtain ⟨q₁, _, hq₁_hi⟩ := exists_rat_btwn (by linarith : x - ε / 2 < x)
      obtain ⟨q₂, hq₂_lo, _⟩ := exists_rat_btwn (by linarith : x < x + ε / 2)
      have hle : (q₁ : ℝ) ≤ (q₂ : ℝ) := by linarith
      have hsub : Set.Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ U := fun z hz ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact ⟨⟨(q₁, q₂), hle, hsub⟩, hq₁_hi.le, hq₂_lo.le⟩
    · rintro ⟨q, hxq⟩
      exact q.2.2 hxq
  have hpre_eq : {y : ℝ | (M y ∩ U).Nonempty} =
      ⋃ q : Idx, {y : ℝ | (M y ∩ Set.Icc (q.1.1 : ℝ) (q.1.2 : ℝ)).Nonempty} := by
    ext y
    simp only [hU_eq, Set.inter_iUnion, Set.nonempty_iUnion, mem_ofPred_eq, Set.mem_iUnion]
  rw [hpre_eq]
  exact MeasurableSet.iUnion fun q ↦ hK_meas _ (Set.nonempty_Icc.mpr q.2.1) isCompact_Icc

/-! ### Unconditional Non-Degenerate Witnesses (Standard Lean Axioms) -/

example :
    ∃ γ : ℝ → ℝ, Measurable γ ∧
      ∀ y : ℝ, IsMinOn (fun u : ℝ ↦ ENNReal.ofReal ((u - y) ^ 2)) Set.univ (γ y) := by
  have hG_lsc : LowerSemicontinuous
      (Function.uncurry fun y u : ℝ ↦ ENNReal.ofReal ((u - y) ^ 2)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_snd.sub continuous_fst).pow 2)).lowerSemicontinuous
  refine exists_measurable_isMinOn_real_of_lowerSemicontinuous hG_lsc fun y ↦ ?_
  refine exists_isMinOn_univ_of_coercive ?_ fun B hB ↦ ?_
  · exact (ENNReal.continuous_ofReal.comp
      ((continuous_id.sub continuous_const).pow 2)).lowerSemicontinuous
  · refine ⟨|y| + (B.toReal + 1) + 1, by positivity, fun u hu ↦ ?_⟩
    have hB_nn : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    have hdiff : B.toReal + 2 ≤ |u - y| := by
      have htri : |u| ≤ |u - y| + |y| := by
        simpa using abs_add_le (u - y) y
      linarith
    have hsq : B.toReal + 1 < (u - y) ^ 2 := by
      have hsq' : |u - y| ≤ |u - y| ^ 2 := by nlinarith
      rw [sq_abs] at hsq'
      linarith
    rw [← ENNReal.ofReal_toReal hB]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

example :
    LowerSemicontinuous
      (fun x : ℝ ↦ ∫⁻ z : ℝ, ENNReal.ofReal ((x - z) ^ 2) ∂Measure.dirac 0) :=
  lowerSemicontinuous_lintegral_of_continuous (Measure.dirac 0)
    (fun _ ↦ ((continuous_const.sub continuous_id).pow 2).measurable.ennreal_ofReal)
    fun _ ↦ ENNReal.continuous_ofReal.comp ((continuous_id.sub continuous_const).pow 2)

end PaperLib.MeasureTheory.Selection

end
