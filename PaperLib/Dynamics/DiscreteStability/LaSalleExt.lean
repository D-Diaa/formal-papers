/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Mathlib.Dynamics.OmegaLimit

/-!
# Discrete-Time LaSalle Invariance Principle

This module develops the general discrete-time LaSalle invariance principle on closed sets and
proper metric spaces on top of `PaperLib.Optimization.omegaLimitSet` (from
`PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic`) and `Mathlib.Dynamics.OmegaLimit`:

1. **Omega-limit bridges and confinement**: equivalence between
   `PaperLib.Optimization.omegaLimitSet z` and Mathlib's
   `omegaLimit Filter.atTop (fun n (_ : Unit) ↦ z n) {()}` (`Dynamics.omegaLimitSet_eq_omegaLimit`),
   confinement of `PaperLib.Optimization.omegaLimitSet z` inside any eventually visited closed set
   `G` (`Dynamics.omegaLimitSet_subset_of_eventually_mem`), and positive invariance under continuous
   maps `T` on `G` (`Dynamics.mapsTo_omegaLimitSet_of_discrete`) for discrete-time trajectories
   satisfying `z (k + 1) = T (z k)` eventually.
2. **Full invariance on proper metric spaces**: surjectivity and exact invariance
   `T '' PaperLib.Optimization.omegaLimitSet z = PaperLib.Optimization.omegaLimitSet z` for bounded
   trajectories (`Dynamics.surjOn_omegaLimitSet_of_discrete`,
   `Dynamics.image_omegaLimitSet_of_discrete`).
3. **Discrete-time LaSalle invariance and convergence**: asymptotic constancy of a continuous
   eventually nonincreasing Lyapunov function `V` along bounded trajectories and invariance inside
   the Lyapunov-invariant locus (`Dynamics.laSalle_discrete_constancy`,
   `Dynamics.omegaLimitSet_subset_invariant_lyapunov`), distance convergence
   `Metric.infDist (z k) M → 0` (`Dynamics.laSalle_discrete_tendsto_infDist`), unique-point
   convergence (`Dynamics.laSalle_discrete_tendsto_unique`), and exact-iterate specializations
   (`z k = T^[k] z₀`) for positively invariant closed sets `G`.
4. **Non-vacuity and sharpness witnesses**: concrete contractive convergence on `[-1, 1]`
   (`Dynamics.laSalle_discrete_contraction_witness`) and an unbounded trajectory sharpness
   counterexample showing boundedness cannot be omitted
   (`Dynamics.exists_laSalle_discrete_unbounded_sharpness_witness`).

## Main declarations

* `Dynamics.omegaLimitSet_eq_omegaLimit`, `Dynamics.omegaLimitSet_subset_of_eventually_mem`,
  `Dynamics.mapsTo_omegaLimitSet_of_discrete`, `Dynamics.surjOn_omegaLimitSet_of_discrete`,
  `Dynamics.image_omegaLimitSet_of_discrete`.
* `Dynamics.omegaLimitSet_subset_invariant_lyapunov`, `Dynamics.laSalle_discrete_constancy`,
  `Dynamics.laSalle_discrete_tendsto_infDist`,
  `Dynamics.laSalle_discrete_tendsto_infDist_of_subset`,
  `Dynamics.laSalle_discrete_tendsto_infDist_omegaLimitSet`,
  `Dynamics.laSalle_discrete_tendsto_unique`,
  `Dynamics.laSalle_discrete_constancy_iterate`,
  `Dynamics.laSalle_discrete_tendsto_infDist_iterate`,
  `Dynamics.laSalle_discrete_tendsto_unique_iterate`.
* `Dynamics.laSalle_discrete_contraction_witness`,
  `Dynamics.exists_laSalle_discrete_unbounded_sharpness_witness`.
-/

public section

open Filter Set Topology

namespace Dynamics

/-! ### 1. Omega-Limit Set Bridges, Confinement, and Topological Invariance -/

section TopologicalOmegaLimit

/-- Bridge identifying `PaperLib.Optimization.omegaLimitSet z` with Mathlib's `omegaLimit` for the
singleton initial condition `{() : Set Unit}`. -/
theorem omegaLimitSet_eq_omegaLimit {E : Type*} [TopologicalSpace E] (z : ℕ → E) :
    PaperLib.Optimization.omegaLimitSet z =
      omegaLimit Filter.atTop (fun n (_ : Unit) ↦ z n) {()} := by
  ext x
  rw [PaperLib.Optimization.mem_omegaLimitSet_iff, mem_omegaLimit_singleton_iff_mapClusterPt]

/-- If `G` is closed and `z k ∈ G` holds eventually, then
`PaperLib.Optimization.omegaLimitSet z ⊆ G`. -/
theorem omegaLimitSet_subset_of_eventually_mem {E : Type*} [TopologicalSpace E]
    {G : Set E} (hG : IsClosed G) {z : ℕ → E} (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G) :
    PaperLib.Optimization.omegaLimitSet z ⊆ G := by
  intro y hy
  rw [PaperLib.Optimization.mem_omegaLimitSet_iff] at hy
  exact hG.mem_of_mapClusterPt hy hzG

/-- On a first-countable space, if `G` is closed, `T` is continuous on `G`, `z k ∈ G` holds
eventually, and `z (k + 1) = T (z k)` holds eventually, then `T` maps
`PaperLib.Optimization.omegaLimitSet z` into itself. -/
theorem mapsTo_omegaLimitSet_of_discrete {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {G : Set E} (hG : IsClosed G) {T : E → E}
    (hT : ContinuousOn T G) {z : ℕ → E} (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G)
    (hzT : ∀ᶠ k in Filter.atTop, z (k + 1) = T (z k)) :
    Set.MapsTo T (PaperLib.Optimization.omegaLimitSet z)
      (PaperLib.Optimization.omegaLimitSet z) := by
  intro y hy
  have hyG : y ∈ G := omegaLimitSet_subset_of_eventually_mem hG hzG hy
  obtain ⟨σ, hσ, hlim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hy
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hzG
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hzT
  let N : ℕ := max N₁ N₂
  have hσ_ge : ∀ᶠ n in Filter.atTop, N ≤ σ n :=
    hσ.tendsto_atTop.eventually (eventually_ge_atTop N)
  have hlim_within : Tendsto (fun n ↦ z (σ n)) Filter.atTop (𝓝[G] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
    filter_upwards [hσ_ge] with n hn
    exact hN₁ (σ n) ((le_max_left _ _).trans hn)
  have hT_lim : Tendsto (fun n ↦ T (z (σ n))) Filter.atTop (𝓝 (T y)) :=
    (hT.continuousWithinAt hyG).tendsto.comp hlim_within
  have hz_shift : Tendsto (fun n ↦ z (σ n + 1)) Filter.atTop (𝓝 (T y)) := by
    refine hT_lim.congr' ?_
    filter_upwards [hσ_ge] with n hn
    exact (hN₂ (σ n) ((le_max_right _ _).trans hn)).symm
  refine PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.2 ⟨fun n ↦ σ n + 1, ?_, hz_shift⟩
  exact fun a b hab ↦ Nat.succ_lt_succ (hσ hab)

end TopologicalOmegaLimit

/-! ### 2. Full Invariance and Discrete LaSalle Constancy on Proper Metric Spaces -/

section ProperMetricLaSalle

/-- Surjectivity of `T` on `PaperLib.Optimization.omegaLimitSet z` for bounded trajectories in a
proper metric space. -/
theorem surjOn_omegaLimitSet_of_discrete {E : Type*} [MetricSpace E] [ProperSpace E]
    {G : Set E} (hG : IsClosed G) {T : E → E} (hT : ContinuousOn T G) {z : ℕ → E}
    (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G) (hzT : ∀ᶠ k in Filter.atTop, z (k + 1) = T (z k))
    (hbdd : Bornology.IsBounded (Set.range z)) :
    Set.SurjOn T (PaperLib.Optimization.omegaLimitSet z)
      (PaperLib.Optimization.omegaLimitSet z) := by
  intro y hy
  obtain ⟨σ, hσ, hlim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hy
  let τ : ℕ → ℕ := fun n ↦ σ (n + 1) - 1
  have hτ_mono : StrictMono τ := by
    intro a b hab
    have hlt : σ (a + 1) < σ (b + 1) := hσ (Nat.succ_lt_succ hab)
    have hpos : 1 ≤ σ (a + 1) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hσ (Nat.zero_lt_succ a)))
    exact Nat.sub_lt_sub_right hpos hlt
  have hσ_succ : ∀ n, τ n + 1 = σ (n + 1) := fun n ↦ by
    have hpos : 1 ≤ σ (n + 1) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hσ (Nat.zero_lt_succ n)))
    exact Nat.sub_add_cancel hpos
  obtain ⟨w, -, ρ, hρ, hw_lim⟩ :=
    hbdd.isCompact_closure.tendsto_subseq (x := fun n ↦ z (τ n))
      fun n ↦ subset_closure (mem_range_self (τ n))
  have hw_omega : w ∈ PaperLib.Optimization.omegaLimitSet z :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.2 ⟨τ ∘ ρ, hτ_mono.comp hρ, hw_lim⟩
  have hwG : w ∈ G := omegaLimitSet_subset_of_eventually_mem hG hzG hw_omega
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hzG
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hzT
  let N : ℕ := max N₁ N₂
  have hτρ_ge : ∀ᶠ j in Filter.atTop, N ≤ τ (ρ j) :=
    (hτ_mono.comp hρ).tendsto_atTop.eventually (eventually_ge_atTop N)
  have hw_within : Tendsto (fun j ↦ z (τ (ρ j))) Filter.atTop (𝓝[G] w) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hw_lim, ?_⟩
    filter_upwards [hτρ_ge] with j hj
    exact hN₁ (τ (ρ j)) ((le_max_left _ _).trans hj)
  have hT_lim : Tendsto (fun j ↦ T (z (τ (ρ j)))) Filter.atTop (𝓝 (T w)) :=
    (hT.continuousWithinAt hwG).tendsto.comp hw_within
  have hz_sub_lim : Tendsto (fun j ↦ z (τ (ρ j) + 1)) Filter.atTop (𝓝 (T w)) := by
    refine hT_lim.congr' ?_
    filter_upwards [hτρ_ge] with j hj
    exact (hN₂ (τ (ρ j)) ((le_max_right _ _).trans hj)).symm
  have hz_y_lim : Tendsto (fun j ↦ z (τ (ρ j) + 1)) Filter.atTop (𝓝 y) := by
    have hshift : Tendsto (fun n ↦ z (σ (n + 1))) Filter.atTop (𝓝 y) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, hσ_succ] using hshift.comp hρ.tendsto_atTop
  exact ⟨w, hw_omega, tendsto_nhds_unique hz_sub_lim hz_y_lim⟩

/-- Exact invariance
`T '' PaperLib.Optimization.omegaLimitSet z = PaperLib.Optimization.omegaLimitSet z` for bounded
discrete-time trajectories in a proper metric space. -/
theorem image_omegaLimitSet_of_discrete {E : Type*} [MetricSpace E] [ProperSpace E]
    {G : Set E} (hG : IsClosed G) {T : E → E} (hT : ContinuousOn T G) {z : ℕ → E}
    (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G) (hzT : ∀ᶠ k in Filter.atTop, z (k + 1) = T (z k))
    (hbdd : Bornology.IsBounded (Set.range z)) :
    T '' PaperLib.Optimization.omegaLimitSet z = PaperLib.Optimization.omegaLimitSet z :=
  Set.Subset.antisymm (mapsTo_omegaLimitSet_of_discrete hG hT hzG hzT).image_subset
    (surjOn_omegaLimitSet_of_discrete hG hT hzG hzT hbdd)

private lemma iterate_mem_omegaLimitSet {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {G : Set E} (hG : IsClosed G) {T : E → E}
    (hT : ContinuousOn T G) {z : ℕ → E} (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G)
    (hzT : ∀ᶠ k in Filter.atTop, z (k + 1) = T (z k)) {y : E}
    (hy : y ∈ PaperLib.Optimization.omegaLimitSet z) : ∀ n : ℕ,
      T^[n] y ∈ PaperLib.Optimization.omegaLimitSet z := by
  intro n
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact mapsTo_omegaLimitSet_of_discrete hG hT hzG hzT ih

private lemma bddBelow_tail_of_antitone_eventually {E : Type*} [MetricSpace E] [ProperSpace E]
    {V : E → ℝ} {z : ℕ → E} {G : Set E} (hG : IsClosed G) (hV : ContinuousOn V G)
    (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G) (hbdd : Bornology.IsBounded (Set.range z))
    (hmono : ∀ᶠ k in Filter.atTop, V (z (k + 1)) ≤ V (z k)) :
    ∃ N : ℕ, (∀ k ≥ N, z k ∈ G) ∧ (∀ k ≥ N, V (z (k + 1)) ≤ V (z k)) ∧
      BddBelow (Set.range fun j ↦ V (z (j + N))) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hzG
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hmono
  let N : ℕ := max N₁ N₂
  have hG_tail : ∀ k ≥ N, z k ∈ G := fun k hk ↦ hN₁ k ((le_max_left _ _).trans hk)
  have hmono_tail : ∀ k ≥ N, V (z (k + 1)) ≤ V (z k) :=
    fun k hk ↦ hN₂ k ((le_max_right _ _).trans hk)
  let K : Set E := G ∩ closure (Set.range z)
  have hK : IsCompact K := hbdd.isCompact_closure.inter_left hG
  have hKV : ContinuousOn V K := hV.mono Set.inter_subset_left
  obtain ⟨m, hm⟩ := (hK.image_of_continuousOn hKV).bddBelow
  refine ⟨N, hG_tail, hmono_tail, m, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hm ⟨z (j + N), ⟨hG_tail (j + N) (Nat.le_add_left N j),
    subset_closure (mem_range_self (j + N))⟩, rfl⟩

/-- **Discrete-time LaSalle constancy theorem**: along any bounded discrete-time trajectory in a
proper metric space remaining eventually in a closed set `G` where `T` and `V` are continuous and
`V (z (k + 1)) ≤ V (z k)` eventually, `V (z k)` converges to a finite constant `c`, and every
`y ∈ PaperLib.Optimization.omegaLimitSet z` satisfies `V y = c` and `V (T y) = V y`. -/
theorem laSalle_discrete_constancy {E : Type*} [MetricSpace E] [ProperSpace E]
    {G : Set E} (hG : IsClosed G) {T : E → E} (hT : ContinuousOn T G)
    {V : E → ℝ} (hV : ContinuousOn V G) {z : ℕ → E}
    (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G) (hzT : ∀ᶠ k in Filter.atTop, z (k + 1) = T (z k))
    (hbdd : Bornology.IsBounded (Set.range z))
    (hmono : ∀ᶠ k in Filter.atTop, V (z (k + 1)) ≤ V (z k)) :
    ∃ c : ℝ, Filter.Tendsto (fun k ↦ V (z k)) Filter.atTop (𝓝 c) ∧
      ∀ y ∈ PaperLib.Optimization.omegaLimitSet z, V y = c ∧ V (T y) = V y := by
  obtain ⟨N, -, hmono_tail, hbdd_tail⟩ :=
    bddBelow_tail_of_antitone_eventually hG hV hzG hbdd hmono
  have hanti : Antitone (fun j ↦ V (z (j + N))) :=
    antitone_nat_of_succ_le fun j ↦ by
      simpa only [Nat.succ_add] using hmono_tail (j + N) (Nat.le_add_left N j)
  let c : ℝ := ⨅ j, V (z (j + N))
  have hc_tail : Filter.Tendsto (fun j ↦ V (z (j + N))) Filter.atTop (𝓝 c) :=
    tendsto_atTop_ciInf hanti hbdd_tail
  have hc : Filter.Tendsto (fun k ↦ V (z k)) Filter.atTop (𝓝 c) :=
    (Filter.tendsto_add_atTop_iff_nat N).1 hc_tail
  have hval : ∀ y ∈ PaperLib.Optimization.omegaLimitSet z, V y = c := by
    intro y hy
    have hyG : y ∈ G := omegaLimitSet_subset_of_eventually_mem hG hzG hy
    obtain ⟨σ, hσ, hlim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hy
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hzG
    have hlim_within : Tendsto (fun n ↦ z (σ n)) Filter.atTop (𝓝[G] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
      filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop N₁)] with n hn
      exact hN₁ (σ n) hn
    have hVy_lim : Tendsto (fun n ↦ V (z (σ n))) Filter.atTop (𝓝 (V y)) :=
      (hV.continuousWithinAt hyG).tendsto.comp hlim_within
    have hVc_lim : Tendsto (fun n ↦ V (z (σ n))) Filter.atTop (𝓝 c) :=
      hc.comp hσ.tendsto_atTop
    exact tendsto_nhds_unique hVy_lim hVc_lim
  refine ⟨c, hc, fun y hy ↦ ⟨hval y hy, ?_⟩⟩
  have hTy_omega : T y ∈ PaperLib.Optimization.omegaLimitSet z :=
    mapsTo_omegaLimitSet_of_discrete hG hT hzG hzT hy
  exact (hval (T y) hTy_omega).trans (hval y hy).symm

/-- Every point of `PaperLib.Optimization.omegaLimitSet z` has all forward iterates under `T` in
`PaperLib.Optimization.omegaLimitSet z` and lies in the maximal forward-invariant Lyapunov constancy
set `{y ∈ G | ∀ n : ℕ, T^[n] y ∈ G ∧ V (T^[n + 1] y) = V (T^[n] y)}`. -/
theorem omegaLimitSet_subset_invariant_lyapunov {E : Type*} [MetricSpace E] [ProperSpace E]
    {G : Set E} (hG : IsClosed G) {T : E → E} (hT : ContinuousOn T G)
    {V : E → ℝ} (hV : ContinuousOn V G) {z : ℕ → E}
    (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G) (hzT : ∀ᶠ k in Filter.atTop, z (k + 1) = T (z k))
    (hbdd : Bornology.IsBounded (Set.range z))
    (hmono : ∀ᶠ k in Filter.atTop, V (z (k + 1)) ≤ V (z k)) :
    (∀ y ∈ PaperLib.Optimization.omegaLimitSet z, ∀ n : ℕ,
      T^[n] y ∈ PaperLib.Optimization.omegaLimitSet z) ∧
      PaperLib.Optimization.omegaLimitSet z ⊆
        {y ∈ G | ∀ n : ℕ, T^[n] y ∈ G ∧ V (T^[n + 1] y) = V (T^[n] y)} := by
  obtain ⟨c, -, hconst⟩ := laSalle_discrete_constancy hG hT hV hzG hzT hbdd hmono
  have hforw : ∀ y ∈ PaperLib.Optimization.omegaLimitSet z, ∀ n : ℕ,
    T^[n] y ∈ PaperLib.Optimization.omegaLimitSet z :=
    fun y hy n ↦ iterate_mem_omegaLimitSet hG hT hzG hzT hy n
  refine ⟨hforw, fun y hy ↦ ⟨omegaLimitSet_subset_of_eventually_mem hG hzG hy, fun n ↦ ?_⟩⟩
  have hyn : T^[n] y ∈ PaperLib.Optimization.omegaLimitSet z := hforw y hy n
  refine ⟨omegaLimitSet_subset_of_eventually_mem hG hzG hyn, ?_⟩
  rw [Function.iterate_succ_apply']
  exact (hconst (T^[n] y) hyn).2

/-! ### 3. Discrete-Time LaSalle Convergence Principles -/

/-- **Set convergence in discrete-time LaSalle invariance**: if `M'` contains
`PaperLib.Optimization.omegaLimitSet z`, then `Metric.infDist (z k) M' → 0` as `k → ∞`. -/
theorem laSalle_discrete_tendsto_infDist_of_subset {E : Type*} [MetricSpace E] [ProperSpace E]
    {z : ℕ → E} (hbdd : Bornology.IsBounded (Set.range z)) {M' : Set E}
    (hsub : PaperLib.Optimization.omegaLimitSet z ⊆ M') :
    Filter.Tendsto (fun k ↦ Metric.infDist (z k) M') Filter.atTop (𝓝 0) := by
  have hω_ne : (PaperLib.Optimization.omegaLimitSet z).Nonempty :=
    PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd
  have hω_dist :
      Filter.Tendsto (fun k ↦ Metric.infDist (z k) (PaperLib.Optimization.omegaLimitSet z))
        Filter.atTop (𝓝 0) := PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hbdd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω_dist
    (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ Metric.infDist_le_infDist_of_subset hsub hω_ne)

/-- Specialization of `Dynamics.laSalle_discrete_tendsto_infDist_of_subset` to
`PaperLib.Optimization.omegaLimitSet z` itself. -/
theorem laSalle_discrete_tendsto_infDist_omegaLimitSet {E : Type*} [MetricSpace E] [ProperSpace E]
    {z : ℕ → E} (hbdd : Bornology.IsBounded (Set.range z)) :
    Filter.Tendsto (fun k ↦ Metric.infDist (z k) (PaperLib.Optimization.omegaLimitSet z))
      Filter.atTop (𝓝 0) :=
  PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hbdd

/-- **Discrete-time LaSalle invariance principle (distance convergence)**: under the hypotheses of
`Dynamics.laSalle_discrete_constancy`, `Metric.infDist (z k) M → 0` as `k → ∞`, where
`M = {y ∈ G | ∀ n : ℕ, T^[n] y ∈ G ∧ V (T^[n + 1] y) = V (T^[n] y)}`. -/
theorem laSalle_discrete_tendsto_infDist {E : Type*} [MetricSpace E] [ProperSpace E]
    {G : Set E} (hG : IsClosed G) {T : E → E} (hT : ContinuousOn T G)
    {V : E → ℝ} (hV : ContinuousOn V G) {z : ℕ → E}
    (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G) (hzT : ∀ᶠ k in Filter.atTop, z (k + 1) = T (z k))
    (hbdd : Bornology.IsBounded (Set.range z))
    (hmono : ∀ᶠ k in Filter.atTop, V (z (k + 1)) ≤ V (z k)) :
    Filter.Tendsto
      (fun k ↦ Metric.infDist (z k)
        {y ∈ G | ∀ n : ℕ, T^[n] y ∈ G ∧ V (T^[n + 1] y) = V (T^[n] y)})
      Filter.atTop (𝓝 0) :=
  laSalle_discrete_tendsto_infDist_of_subset hbdd
    (omegaLimitSet_subset_invariant_lyapunov hG hT hV hzG hzT hbdd hmono).2

/-- **Discrete-time LaSalle unique-point convergence**: if
`PaperLib.Optimization.omegaLimitSet z ⊆ {xStar}` for a bounded trajectory in a proper metric space,
then `z k → xStar` as `k → ∞`. -/
theorem laSalle_discrete_tendsto_unique_of_subset {E : Type*} [MetricSpace E] [ProperSpace E]
    {z : ℕ → E} (hbdd : Bornology.IsBounded (Set.range z)) {xStar : E}
    (hsub : PaperLib.Optimization.omegaLimitSet z ⊆ {xStar}) :
    Filter.Tendsto z Filter.atTop (𝓝 xStar) := by
  have hdist : Filter.Tendsto (fun k ↦ dist (z k) xStar) Filter.atTop (𝓝 0) := by
    have hinf := laSalle_discrete_tendsto_infDist_of_subset hbdd hsub
    simpa only [Metric.infDist_singleton] using hinf
  exact tendsto_iff_dist_tendsto_zero.2 hdist

/-- **Discrete-time LaSalle unique-limit corollary**: if the maximal forward-invariant Lyapunov
constancy set `M = {y ∈ G | ∀ n : ℕ, T^[n] y ∈ G ∧ V (T^[n + 1] y) = V (T^[n] y)}` is contained in
`{xStar}`, then `z k → xStar` as `k → ∞`. -/
theorem laSalle_discrete_tendsto_unique {E : Type*} [MetricSpace E] [ProperSpace E]
    {G : Set E} (hG : IsClosed G) {T : E → E} (hT : ContinuousOn T G)
    {V : E → ℝ} (hV : ContinuousOn V G) {z : ℕ → E}
    (hzG : ∀ᶠ k in Filter.atTop, z k ∈ G) (hzT : ∀ᶠ k in Filter.atTop, z (k + 1) = T (z k))
    (hbdd : Bornology.IsBounded (Set.range z))
    (hmono : ∀ᶠ k in Filter.atTop, V (z (k + 1)) ≤ V (z k)) {xStar : E}
    (huniq : {y ∈ G | ∀ n : ℕ, T^[n] y ∈ G ∧ V (T^[n + 1] y) = V (T^[n] y)} ⊆ {xStar}) :
    Filter.Tendsto z Filter.atTop (𝓝 xStar) :=
  laSalle_discrete_tendsto_unique_of_subset hbdd
    ((omegaLimitSet_subset_invariant_lyapunov hG hT hV hzG hzT hbdd hmono).2.trans huniq)

private lemma iterate_lasalle_hypotheses {E : Type*} {G : Set E} {T : E → E}
    (hmaps : Set.MapsTo T G G) {V : E → ℝ} (hdec : ∀ x ∈ G, V (T x) ≤ V x)
    {z₀ : E} (hz₀ : z₀ ∈ G) :
    (∀ᶠ k in Filter.atTop, T^[k] z₀ ∈ G) ∧
      (∀ᶠ k in Filter.atTop, T^[k + 1] z₀ = T (T^[k] z₀)) ∧
      (∀ᶠ k in Filter.atTop, V (T^[k + 1] z₀) ≤ V (T^[k] z₀)) := by
  refine ⟨Filter.Eventually.of_forall fun k ↦ hmaps.iterate k hz₀,
    Filter.Eventually.of_forall fun k ↦ Function.iterate_succ_apply' T k z₀,
    Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [Function.iterate_succ_apply']
  exact hdec (T^[k] z₀) (hmaps.iterate k hz₀)

/-- Exact-iterate specialization of `Dynamics.laSalle_discrete_constancy` for a positively invariant
closed set `G` (`Set.MapsTo T G G`), starting from `z₀ ∈ G`. -/
theorem laSalle_discrete_constancy_iterate {E : Type*} [MetricSpace E] [ProperSpace E]
    {G : Set E} (hG : IsClosed G) {T : E → E} (hT : ContinuousOn T G)
    (hmaps : Set.MapsTo T G G) {V : E → ℝ} (hV : ContinuousOn V G)
    (hdec : ∀ x ∈ G, V (T x) ≤ V x) {z₀ : E} (hz₀ : z₀ ∈ G)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ T^[k] z₀)) :
    ∃ c : ℝ, Filter.Tendsto (fun k ↦ V (T^[k] z₀)) Filter.atTop (𝓝 c) ∧
      ∀ y ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ T^[k] z₀), V y = c ∧ V (T y) = V y := by
  obtain ⟨hzG, hzT, hmono⟩ := iterate_lasalle_hypotheses hmaps hdec hz₀
  exact laSalle_discrete_constancy hG hT hV hzG hzT hbdd hmono

/-- Exact-iterate specialization of `Dynamics.laSalle_discrete_tendsto_infDist` for a positively
invariant closed set `G` (`Set.MapsTo T G G`), starting from `z₀ ∈ G`. -/
theorem laSalle_discrete_tendsto_infDist_iterate {E : Type*} [MetricSpace E] [ProperSpace E]
    {G : Set E} (hG : IsClosed G) {T : E → E} (hT : ContinuousOn T G)
    (hmaps : Set.MapsTo T G G) {V : E → ℝ} (hV : ContinuousOn V G)
    (hdec : ∀ x ∈ G, V (T x) ≤ V x) {z₀ : E} (hz₀ : z₀ ∈ G)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ T^[k] z₀)) :
    Filter.Tendsto
      (fun k ↦ Metric.infDist (T^[k] z₀)
        {y ∈ G | ∀ n : ℕ, T^[n] y ∈ G ∧ V (T^[n + 1] y) = V (T^[n] y)})
      Filter.atTop (𝓝 0) := by
  obtain ⟨hzG, hzT, hmono⟩ := iterate_lasalle_hypotheses hmaps hdec hz₀
  exact laSalle_discrete_tendsto_infDist hG hT hV hzG hzT hbdd hmono

/-- Exact-iterate specialization of `Dynamics.laSalle_discrete_tendsto_unique` for a positively
invariant closed set `G` (`Set.MapsTo T G G`), starting from `z₀ ∈ G`. -/
theorem laSalle_discrete_tendsto_unique_iterate {E : Type*} [MetricSpace E] [ProperSpace E]
    {G : Set E} (hG : IsClosed G) {T : E → E} (hT : ContinuousOn T G)
    (hmaps : Set.MapsTo T G G) {V : E → ℝ} (hV : ContinuousOn V G)
    (hdec : ∀ x ∈ G, V (T x) ≤ V x) {z₀ : E} (hz₀ : z₀ ∈ G)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ T^[k] z₀)) {xStar : E}
    (huniq : {y ∈ G | ∀ n : ℕ, T^[n] y ∈ G ∧ V (T^[n + 1] y) = V (T^[n] y)} ⊆ {xStar}) :
    Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (𝓝 xStar) := by
  obtain ⟨hzG, hzT, hmono⟩ := iterate_lasalle_hypotheses hmaps hdec hz₀
  exact laSalle_discrete_tendsto_unique hG hT hV hzG hzT hbdd hmono huniq

end ProperMetricLaSalle

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: for the contraction `T x = (1 / 2 : ℝ) * x` on `G = Set.Icc (-1) 1`
with Lyapunov function `V x = x ^ 2`, every iterate sequence starting in `G` converges to `0` by
`Dynamics.laSalle_discrete_tendsto_unique_iterate`,
  and `PaperLib.Optimization.omegaLimitSet (T^[·] z₀) = {0}`. -/
theorem laSalle_discrete_contraction_witness {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1) :
    let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (𝓝 0) ∧
      PaperLib.Optimization.omegaLimitSet (fun k ↦ T^[k] z₀) = {0} := by
  intro T
  let G : Set ℝ := Set.Icc (-1 : ℝ) 1
  let V : ℝ → ℝ := fun x ↦ x ^ 2
  have hG : IsClosed G := isClosed_Icc
  have hT : ContinuousOn T G := (continuous_const.mul continuous_id).continuousOn
  have hmaps : Set.MapsTo T G G := fun x hx ↦ by
    dsimp only [T]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hV : ContinuousOn V G := (continuous_pow 2).continuousOn
  have hdec : ∀ x ∈ G, V (T x) ≤ V x := fun x _ ↦ by
    dsimp only [V, T]
    nlinarith [sq_nonneg x]
  have hbdd : Bornology.IsBounded (Set.range fun k ↦ T^[k] z₀) :=
    (Metric.isBounded_Icc (-1 : ℝ) 1).subset fun _ ⟨k, hk⟩ ↦ hk ▸ hmaps.iterate k hz₀
  have huniq : {y ∈ G | ∀ n : ℕ, T^[n] y ∈ G ∧ V (T^[n + 1] y) = V (T^[n] y)} ⊆ {(0 : ℝ)} := by
    intro y hy
    have hy1 := (hy.2 0).2
    rw [Function.iterate_one, Function.iterate_zero_apply] at hy1
    have hy0 : y ^ 2 = 0 := by
      dsimp only [V, T] at hy1
      linarith
    exact Set.mem_singleton_iff.2 (sq_eq_zero_iff.1 hy0)
  have hlim : Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (𝓝 0) :=
    laSalle_discrete_tendsto_unique_iterate hG hT hmaps hV hdec hz₀ hbdd huniq
  refine ⟨hlim, Set.Subset.antisymm ?_ ?_⟩
  · exact (omegaLimitSet_subset_invariant_lyapunov hG hT hV
      (Filter.Eventually.of_forall fun k ↦ hmaps.iterate k hz₀)
      (Filter.Eventually.of_forall fun k ↦ Function.iterate_succ_apply' T k z₀)
      hbdd (Filter.Eventually.of_forall fun k ↦ by
        rw [Function.iterate_succ_apply']
        exact hdec (T^[k] z₀) (hmaps.iterate k hz₀))).2.trans huniq
  · rintro _ rfl
    exact PaperLib.Optimization.mem_omegaLimitSet_of_tendsto hlim

/-- **Boundedness sharpness witness**: for `T x = x + 1`, `G = Set.univ`,
`V x = 1 / (1 + x ^ 2)`, and `z k = (k : ℝ)`, all continuity and Lyapunov monotonicity assumptions
hold (`V (T (z k)) ≤ V (z k)`), yet `Set.range z` is unbounded and
`PaperLib.Optimization.omegaLimitSet z = ∅` (so boundedness cannot be omitted from discrete-time
LaSalle invariance). -/
theorem exists_laSalle_discrete_unbounded_sharpness_witness :
    ∃ (T : ℝ → ℝ) (V : ℝ → ℝ) (G : Set ℝ) (z : ℕ → ℝ),
      IsClosed G ∧ ContinuousOn T G ∧ ContinuousOn V G ∧
        (∀ k : ℕ, z k ∈ G) ∧ (∀ k : ℕ, z (k + 1) = T (z k)) ∧
        (∀ k : ℕ, V (z (k + 1)) ≤ V (z k)) ∧
        ¬ Bornology.IsBounded (Set.range z) ∧
        PaperLib.Optimization.omegaLimitSet z = ∅ := by
  let T : ℝ → ℝ := fun x ↦ x + 1
  let V : ℝ → ℝ := fun x ↦ 1 / (1 + x ^ 2)
  let G : Set ℝ := Set.univ
  let z : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hT : ContinuousOn T G := (continuous_id.add continuous_const).continuousOn
  have hV_cont : Continuous V := continuous_const.div (continuous_const.add (continuous_pow 2))
    fun x ↦ by positivity
  have hzT : ∀ k : ℕ, z (k + 1) = T (z k) := fun k ↦ by simp [z, T]
  have hmono : ∀ k : ℕ, V (z (k + 1)) ≤ V (z k) := fun k ↦ by
    dsimp only [V, z]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have _hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    nlinarith
  have hnot_bdd : ¬ Bornology.IsBounded (Set.range z) := by
    intro hbdd
    obtain ⟨R, hR⟩ := hbdd.exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_gt R
    have hle := hR (z N) (mem_range_self N)
    have hnorm : ‖z N‖ = (N : ℝ) := by
      simp [z]
    linarith
  have hω_empty : PaperLib.Optimization.omegaLimitSet z = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨σ, hσ, hlim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hx
    have hsub_top : Filter.Tendsto (fun n ↦ z (σ n)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    have hge : ∀ᶠ n in Filter.atTop, x + 1 ≤ z (σ n) := hsub_top.eventually (eventually_ge_atTop _)
    have hlt : ∀ᶠ n in Filter.atTop, z (σ n) < x + 1 :=
      hlim.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨n, hn1, hn2⟩ := (hge.and hlt).exists
    linarith
  exact ⟨T, V, G, z, isClosed_univ, hT, hV_cont.continuousOn, fun _ ↦ Set.mem_univ _,
    hzT, hmono, hnot_bdd, hω_empty⟩

end Witnesses

end Dynamics
