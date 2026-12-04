/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.CommonLines.Defs
public import PaperLib.Optimization.GameTheory.CommonLines.InverseWaiting
public import PaperLib.Optimization.GameTheory.CommonLines.SocialOptimum
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# KKT Characterization of Social Optimum and Price of Anarchy in Common-Lines Networks

This module formalizes the threshold characterization of system-optimal flows, existence of
social optima, optimal system social cost `OSC`, and the Price of Anarchy inequality `PoA \ge 1`
in congested single-OD common-lines transit networks:

1. **Social-optimum demand thresholds and waiting-level existence**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.socialDemandLower` (`\hat{x}(\alpha)`),
     `PaperLib.Optimization.CommonLines.TransitNetwork.socialDemandUpper` (`\check{x}(\alpha)`),
     `PaperLib.Optimization.CommonLines.TransitNetwork.socialDemandUpper_lt_socialDemandLower`,
     and `PaperLib.Optimization.CommonLines.TransitNetwork.existsUnique_socialWaitingLevel`.
2. **KKT characterization and existence of social optima**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.isSocialOptimumLine_of_kkt` and
     `PaperLib.Optimization.CommonLines.TransitNetwork.isSocialOptimumLine_iff_exists_alpha`:
     exact characterization of social optimum line flows via `\bar{\lambda}(\alpha_x)`.
   - `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isSocialOptimumLine` and
     `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isSocialOptimumStrategy`.
3. **Optimal system social cost and Price of Anarchy**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.optimalSocialCost` (`OSC`),
     `IsUserEquilibrium.optimalSocialCost_le_strategyTotalCost`, and
     `PaperLib.Optimization.CommonLines.TransitNetwork.IsUserEquilibrium.one_le_priceOfAnarchy`
     (`WSC / OSC \ge 1`).

## Main definitions

* `PaperLib.Optimization.CommonLines.TransitNetwork.socialDemandLower`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.socialDemandUpper`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.optimalSocialCost`

## Main results

* `PaperLib.Optimization.CommonLines.TransitNetwork.socialDemandUpper_lt_socialDemandLower`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.existsUnique_socialWaitingLevel`
* `PaperLib.Optimization.CommonLines.TransitNetwork.isSocialOptimumLine_of_kkt`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.isSocialOptimumLine_iff_exists_alpha`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isSocialOptimumLine`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isSocialOptimumStrategy`
* `PaperLib.Optimization.CommonLines.TransitNetwork.IsUserEquilibrium.one_le_priceOfAnarchy`

## References

* R. Cominetti and J. Correa, *Common-lines and passenger assignment in congested transit
  networks*, Transportation Science 35(3) (2001), 250–267, doi:10.1287/trsc.35.3.250.10154.
* T. Roughgarden and É. Tardos, *How bad is selfish routing?*, Journal of the ACM 49(2) (2002),
  236–259, doi:10.1145/506147.506153.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace PaperLib.Optimization.CommonLines

namespace TransitNetwork

section SocialOptimumCharacterization
variable {ι : Type*} [Fintype ι] (net : TransitNetwork ι)

private theorem tendsto_sum {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {s : Finset ι} {f : ι → α → β} {l : Filter α}
    {g : ι → β} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Lower social-optimum demand threshold
`\hat{x}(\alpha) = \sum_{t_i < \bar{\lambda}(\alpha)} w_i(\alpha)`. -/
noncomputable def socialDemandLower [Nonempty ι] (α : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i ↦ net.travelTime i < net.socialMultiplier α),
    invWaiting (net.freq i) (net.satFlow i) α

/-- Unfolding lemma for `socialDemandLower`. -/
theorem socialDemandLower_def [Nonempty ι] (α : ℝ) :
    net.socialDemandLower α =
      ∑ i, by
        classical
        exact if net.travelTime i < net.socialMultiplier α then
          invWaiting (net.freq i) (net.satFlow i) α else 0 := by
  classical
  unfold socialDemandLower
  rw [Finset.sum_filter]

/-- Evaluation at zero: `\hat{x}(0) = 0`. -/
@[simp, grind =]
theorem socialDemandLower_zero [Nonempty ι] : net.socialDemandLower 0 = 0 := by
  classical
  simp [socialDemandLower, invWaiting_zero]

/-- Upper social-optimum demand threshold
`\check{x}(\alpha) = \sum_{t_i \le \bar{\lambda}(\alpha)} w_i(\alpha)`. -/
noncomputable def socialDemandUpper [Nonempty ι] (α : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i ↦ net.travelTime i ≤ net.socialMultiplier α),
    invWaiting (net.freq i) (net.satFlow i) α

/-- Unfolding lemma for `socialDemandUpper`. -/
theorem socialDemandUpper_def [Nonempty ι] (α : ℝ) :
    net.socialDemandUpper α =
      ∑ i, by
        classical
        exact if net.travelTime i ≤ net.socialMultiplier α then
          invWaiting (net.freq i) (net.satFlow i) α else 0 := by
  classical
  unfold socialDemandUpper
  rw [Finset.sum_filter]

/-- Evaluation at zero: `\check{x}(0) = 0`. -/
@[simp, grind =]
theorem socialDemandUpper_zero [Nonempty ι] : net.socialDemandUpper 0 = 0 := by
  classical
  simp [socialDemandUpper, invWaiting_zero]

/-- Ordering `\hat{x}(\alpha) \le \check{x}(\alpha)` for `\alpha \ge 0`. -/
theorem socialDemandLower_le_socialDemandUpper [Nonempty ι] (hnet : net.IsCongested)
    {α : ℝ} (hα : 0 ≤ α) :
    net.socialDemandLower α ≤ net.socialDemandUpper α := by
  classical
  unfold socialDemandLower socialDemandUpper
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.le⟩
  · exact (invWaiting_mem_domain (hnet i) hα).1

/-- Strict positivity `0 < \hat{x}(\alpha)` for `\alpha > 0`. -/
theorem socialDemandLower_pos [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    {α : ℝ} (hα : 0 < α) :
    0 < net.socialDemandLower α := by
  classical
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
  have hi0_mem : i0 ∈ Finset.univ.filter (fun i ↦ net.travelTime i < net.socialMultiplier α) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ?_⟩
    rw [← hi0]
    exact net.min_travelTime_lt_socialMultiplier hnet hf1 hα
  unfold socialDemandLower
  refine lt_of_lt_of_le (invWaiting_pos (hnet i0) hα) ?_
  refine Finset.single_le_sum (fun i _ ↦ (invWaiting_mem_domain (hnet i) hα.le).1) hi0_mem

/-- Upper bound `\check{x}(\alpha) < \sum_i \bar{v}_i` for `\alpha \ge 0`. -/
theorem socialDemandUpper_lt_totalSatFlow [Nonempty ι] (hnet : net.IsCongested)
    {α : ℝ} (hα : 0 ≤ α) :
    ((net.socialDemandUpper α : ℝ) : WithTop ℝ) < net.totalSatFlow := by
  classical
  unfold socialDemandUpper
  rw [totalSatFlow_def]
  have hle_all : net.socialDemandUpper α ≤ ∑ i, invWaiting (net.freq i) (net.satFlow i) α := by
    unfold socialDemandUpper
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ ↦ (invWaiting_mem_domain (hnet i) hα).1
  have hsum_lt : ∀ S : Finset ι, S.Nonempty →
      (∀ i ∈ S, (invWaiting (net.freq i) (net.satFlow i) α : WithTop ℝ) < net.satFlow i) →
      ((∑ i ∈ S, invWaiting (net.freq i) (net.satFlow i) α : ℝ) : WithTop ℝ) <
        ∑ i ∈ S, net.satFlow i := by
    intro S hSne hS
    induction S using Finset.induction_on with
    | empty => simp at hSne
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add]
      have ha_lt := hS a (Finset.mem_insert_self a S)
      rcases S.eq_empty_or_nonempty with rfl | hS_ne
      · simpa using ha_lt
      · have hS_lt := ih hS_ne (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
        cases hb : net.satFlow a with
        | top => simp [WithTop.coe_lt_top]
        | coe b =>
          rw [hb] at ha_lt
          have hab := WithTop.coe_lt_coe.mp ha_lt
          cases hs : ∑ i ∈ S, net.satFlow i with
          | top => simp [WithTop.coe_lt_top]
          | coe s =>
            rw [hs] at hS_lt
            have hws := WithTop.coe_lt_coe.mp hS_lt
            rw [← WithTop.coe_add, ← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (add_lt_add hab hws)
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle_all)
    (hsum_lt Finset.univ Finset.univ_nonempty fun i _ ↦ (invWaiting_mem_domain (hnet i) hα).2)

/-- Strict separation `\check{x}(\alpha_1) < \hat{x}(\alpha_2)` for `0 < \alpha_1 < \alpha_2`
when `w_i` are strictly concave and `C^1`. -/
theorem socialDemandUpper_lt_socialDemandLower [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i)))
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hlt : α₁ < α₂) :
    net.socialDemandUpper α₁ < net.socialDemandLower α₂ := by
  classical
  have hα₂ : 0 < α₂ := hα₁.trans hlt
  have hlam_lt : net.socialMultiplier α₁ < net.socialMultiplier α₂ :=
    net.strictMonoOn_socialMultiplier hnet hf1 hw_strict hα₁ hα₂ hlt
  let S1 := Finset.univ.filter (fun i ↦ net.travelTime i ≤ net.socialMultiplier α₁)
  let S2 := Finset.univ.filter (fun i ↦ net.travelTime i < net.socialMultiplier α₂)
  have hsub : S1 ⊆ S2 := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hlam_lt⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
  have hi0_S2 : i0 ∈ S2 := Finset.mem_filter.mpr
    ⟨Finset.mem_univ i0, by rw [← hi0]; exact net.min_travelTime_lt_socialMultiplier hnet hf1 hα₂⟩
  unfold socialDemandUpper socialDemandLower
  calc
    ∑ i ∈ S1, invWaiting (net.freq i) (net.satFlow i) α₁ ≤
        ∑ i ∈ S2, invWaiting (net.freq i) (net.satFlow i) α₁ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun i _ _ ↦ (invWaiting_mem_domain (hnet i) hα₁.le).1
    _ < ∑ i ∈ S2, invWaiting (net.freq i) (net.satFlow i) α₂ := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, hi0_S2, ?_⟩
      · exact (strictMonoOn_invWaiting (hnet i)).monotoneOn hα₁.le hα₂.le hlt.le
      · exact strictMonoOn_invWaiting (hnet i0)
          (Set.mem_Ici.mpr hα₁.le) (Set.mem_Ici.mpr hα₂.le) hlt

/-- Convergence `\check{x}(\alpha) \to 0` as `\alpha \to 0^+`. -/
theorem tendsto_socialDemandUpper_zero [Nonempty ι] (hnet : net.IsCongested) :
    Filter.Tendsto net.socialDemandUpper (𝓝[>] 0) (𝓝 0) := by
  classical
  have h0_sum : Filter.Tendsto
      (fun α ↦ ∑ i : ι, invWaiting (net.freq i) (net.satFlow i) α) (𝓝[>] 0) (𝓝 0) := by
    have h0_eq : (∑ _i : ι, (0 : ℝ)) = 0 := by simp
    rw [← h0_eq]
    refine tendsto_sum fun i _ ↦ ?_
    have hcont0 := (continuousOn_invWaiting (hnet i)).continuousWithinAt (Set.mem_Ici.mpr le_rfl)
    have ht0 : Filter.Tendsto (invWaiting (net.freq i) (net.satFlow i)) (𝓝[>] 0) (𝓝 0) := by
      simpa [invWaiting_zero] using hcont0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    simpa using ht0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0_sum ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    unfold socialDemandUpper
    exact Finset.sum_nonneg fun i _ ↦ (invWaiting_mem_domain (hnet i) hα.le).1
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    unfold socialDemandUpper
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ ↦ (invWaiting_mem_domain (hnet i) hα.le).1

private theorem tendsto_invWaiting_atTop_top {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) (hv : vBar = ⊤) :
    Filter.Tendsto (invWaiting f vBar) Filter.atTop Filter.atTop := by
  subst hv
  exact tendsto_invWaiting_atTop hf

private theorem tendsto_invWaiting_atTop_coe {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {b : ℝ} (hv : vBar = (b : WithTop ℝ)) :
    Filter.Tendsto (invWaiting f vBar) Filter.atTop (𝓝 b) := by
  subst hv
  exact (tendsto_invWaiting_atTop hf).mono_right nhdsWithin_le_nhds

/-- For every demand `x < \sum_i \bar{v}_i`, eventually `x < \hat{x}(\alpha)` as
`\alpha \to +\infty`. -/
theorem eventually_lt_socialDemandLower [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i)))
    {x : ℝ} (hx_cap : (x : WithTop ℝ) < net.totalSatFlow) :
    ∀ᶠ α in Filter.atTop, x < net.socialDemandLower α := by
  classical
  have hev_sum : ∀ᶠ α in Filter.atTop,
      x < ∑ i : ι, invWaiting (net.freq i) (net.satFlow i) α := by
    cases htot : net.totalSatFlow with
    | top =>
      have hex_top : ∃ i0 : ι, net.satFlow i0 = ⊤ := by
        by_contra! hall
        have hfin : ∀ i, ∃ b : ℝ, net.satFlow i = (b : WithTop ℝ) := by
          intro i
          obtain ⟨bi, hbi⟩ := WithTop.ne_top_iff_exists.mp (hall i)
          exact ⟨bi, hbi.symm⟩
        choose b hb using hfin
        have hsum_coe : net.totalSatFlow = ((∑ i : ι, b i : ℝ) : WithTop ℝ) := by
          rw [totalSatFlow_def]
          simp [hb, WithTop.coe_sum]
        rw [htot] at hsum_coe
        exact WithTop.top_ne_coe hsum_coe
      obtain ⟨i0, hi0⟩ := hex_top
      have hlim_i0 := tendsto_invWaiting_atTop_top (hnet i0) hi0
      filter_upwards [(tendsto_atTop.mp hlim_i0) (x + 1), Filter.eventually_gt_atTop (0 : ℝ)] with
        α hα hα_pos
      have hle_sum : invWaiting (net.freq i0) (net.satFlow i0) α ≤
          ∑ i : ι, invWaiting (net.freq i) (net.satFlow i) α :=
        Finset.single_le_sum
          (fun i _ ↦ (invWaiting_mem_domain (hnet i) hα_pos.le).1)
          (Finset.mem_univ i0)
      linarith
    | coe cap =>
      rw [htot] at hx_cap
      have hx_lt_cap : x < cap := WithTop.coe_lt_coe.mp hx_cap
      have hfin : ∀ i, ∃ b : ℝ, net.satFlow i = (b : WithTop ℝ) := by
        intro i
        have hne_top : net.satFlow i ≠ ⊤ := by
          intro htop
          rw [totalSatFlow_def] at htot
          have hle : net.satFlow i ≤ (cap : WithTop ℝ) := by
            rw [← htot]
            exact Finset.single_le_sum (fun j _ ↦ (hnet j).satFlow_pos.le) (Finset.mem_univ i)
          rw [htop] at hle
          exact not_lt_of_ge hle (WithTop.coe_lt_top cap)
        obtain ⟨bi, hbi⟩ := WithTop.ne_top_iff_exists.mp hne_top
        exact ⟨bi, hbi.symm⟩
      choose b hb using hfin
      have hcap_eq : ∑ i : ι, b i = cap := by
        have hsum_coe : net.totalSatFlow = ((∑ i : ι, b i : ℝ) : WithTop ℝ) := by
          rw [totalSatFlow_def]
          simp [hb, WithTop.coe_sum]
        rw [htot] at hsum_coe
        exact WithTop.coe_eq_coe.mp hsum_coe.symm
      have hsum_lim : Filter.Tendsto
          (fun α ↦ ∑ i : ι, invWaiting (net.freq i) (net.satFlow i) α)
          Filter.atTop (𝓝 cap) := by
        rw [← hcap_eq]
        refine tendsto_sum fun i _ ↦ ?_
        exact tendsto_invWaiting_atTop_coe (hnet i) (hb i)
      exact (tendsto_order.mp hsum_lim).1 x hx_lt_cap
  have hev_lam : ∀ᶠ α in Filter.atTop,
      ∀ i, net.travelTime i < net.socialMultiplier α := by
    rw [Filter.eventually_all]
    intro i
    let L := max (net.travelTime i + 1)
      ((1 + net.travelTime i * net.freq i 0) / net.freq i 0 + 1)
    have hL_gt : (1 + net.travelTime i * net.freq i 0) / net.freq i 0 < L :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨α₀, hα₀_pos, hα₀_eq⟩ :=
      net.exists_socialMultiplier_eq_of_gt hnet hf1 (fun j ↦ (hw_strict j).concaveOn) i hL_gt
    have hmult_α₀ : net.socialMultiplier α₀ = L :=
      (net.socialMultiplier_eq_iff hnet hf1 hα₀_pos L).mpr hα₀_eq
    filter_upwards [Filter.eventually_gt_atTop α₀] with α hα
    have hlt_L : net.travelTime i < L := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hmult_lt : net.socialMultiplier α₀ < net.socialMultiplier α :=
      net.strictMonoOn_socialMultiplier hnet hf1 hw_strict hα₀_pos (hα₀_pos.trans hα) hα
    linarith
  filter_upwards [hev_sum, hev_lam] with α hsum hlam
  have hfilt : Finset.univ.filter (fun i ↦ net.travelTime i < net.socialMultiplier α) =
      Finset.univ := by
    ext i
    simp [hlam i]
  unfold socialDemandLower
  rw [hfilt]
  exact hsum

/-- **Existence and uniqueness of the social-optimum waiting level**: for every demand
`x ∈ (0, \sum_i \bar{v}_i)`, there exists a unique `\alpha_x^{\mathrm{so}} > 0` such that
`x ∈ [\hat{x}(\alpha_x^{\mathrm{so}}), \check{x}(\alpha_x^{\mathrm{so}})]`. -/
theorem existsUnique_socialWaitingLevel [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i)))
    {x : ℝ} (hx_pos : 0 < x) (hx_cap : (x : WithTop ℝ) < net.totalSatFlow) :
    ∃! α > 0, net.socialDemandLower α ≤ x ∧ x ≤ net.socialDemandUpper α := by
  classical
  let S : Set ℝ := {α | 0 < α ∧ net.socialDemandUpper α < x}
  have hS_ne : S.Nonempty := by
    have hev := (tendsto_order.mp (net.tendsto_socialDemandUpper_zero hnet)).2 x hx_pos
    obtain ⟨α, hlt, hα_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨α, hα_pos, hlt⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨M, hM⟩ :=
      Filter.eventually_atTop.mp (net.eventually_lt_socialDemandLower hnet hf1 hw_strict hx_cap)
    refine ⟨max M 1, fun α hα ↦ ?_⟩
    by_contra! hgt
    have hM_le : M ≤ α := le_trans (le_max_left M 1) hgt.le
    have hlt2 : x < net.socialDemandLower α := hM α hM_le
    have hle3 : net.socialDemandLower α ≤ net.socialDemandUpper α :=
      net.socialDemandLower_le_socialDemandUpper hnet hα.1.le
    linarith [hα.2]
  let αx := sSup S
  have hαx_pos : 0 < αx := by
    obtain ⟨α₀, hα₀⟩ := hS_ne
    exact lt_of_lt_of_le hα₀.1 (le_csSup hS_bdd hα₀)
  have hcont_lam : ContinuousAt net.socialMultiplier αx :=
    (net.continuousOn_socialMultiplier hnet hf1).continuousAt (Ioi_mem_nhds hαx_pos)
  have hlow_le : net.socialDemandLower αx ≤ x := by
    have hleft_lim : Filter.Tendsto net.socialDemandUpper (𝓝[<] αx)
        (𝓝 (net.socialDemandLower αx)) := by
      have hU_eq : net.socialDemandUpper =
          fun α ↦ ∑ i, if net.travelTime i ≤ net.socialMultiplier α then
            invWaiting (net.freq i) (net.satFlow i) α else 0 := by
        ext α; simp [socialDemandUpper, Finset.sum_filter]
      have hL_eq : net.socialDemandLower αx =
          ∑ i, if net.travelTime i < net.socialMultiplier αx then
            invWaiting (net.freq i) (net.satFlow i) αx else 0 := by
        simp [socialDemandLower, Finset.sum_filter]
      rw [hU_eq, hL_eq]
      refine tendsto_sum fun i _ ↦ ?_
      have hw_lim : Filter.Tendsto (invWaiting (net.freq i) (net.satFlow i)) (𝓝[<] αx)
          (𝓝 (invWaiting (net.freq i) (net.satFlow i) αx)) :=
        ((continuousOn_invWaiting (hnet i)).continuousAt (Ici_mem_nhds hαx_pos)).tendsto.mono_left
          nhdsWithin_le_nhds
      rcases lt_trichotomy (net.travelTime i) (net.socialMultiplier αx) with hlt | heq | hgt
      · simp only [hlt, ↓reduceIte]
        have hev_lt : ∀ᶠ α in 𝓝[<] αx, net.travelTime i < net.socialMultiplier α :=
          ((tendsto_order.mp (hcont_lam.tendsto.mono_left nhdsWithin_le_nhds)).1
            (net.travelTime i) hlt)
        refine Filter.Tendsto.congr' ?_ hw_lim
        filter_upwards [hev_lt] with α hα_lt
        simp [hα_lt.le]
      · have hnot_lt : ¬ (net.travelTime i < net.socialMultiplier αx) := by linarith
        simp only [hnot_lt, ↓reduceIte]
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [Ioo_mem_nhdsLT hαx_pos] with α hα_Ioo
        have hlam_lt : net.socialMultiplier α < net.socialMultiplier αx :=
          net.strictMonoOn_socialMultiplier hnet hf1 hw_strict hα_Ioo.1 hαx_pos hα_Ioo.2
        have hnot_le : ¬ (net.travelTime i ≤ net.socialMultiplier α) := by linarith
        simp [hnot_le]
      · have hnot_lt : ¬ (net.travelTime i < net.socialMultiplier αx) := by linarith
        simp only [hnot_lt, ↓reduceIte]
        have hev_gt : ∀ᶠ α in 𝓝[<] αx, net.socialMultiplier α < net.travelTime i :=
          ((tendsto_order.mp (hcont_lam.tendsto.mono_left nhdsWithin_le_nhds)).2
            (net.travelTime i) hgt)
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hev_gt] with α hα_gt
        simp [not_le_of_gt hα_gt]
    refine le_of_tendsto hleft_lim ?_
    filter_upwards [Ioo_mem_nhdsLT hαx_pos] with α hα_Ioo
    obtain ⟨β, hβS, hαβ⟩ := exists_lt_of_lt_csSup hS_ne hα_Ioo.2
    have hlt_u : net.socialDemandUpper α < net.socialDemandUpper β :=
      lt_of_lt_of_le
        (net.socialDemandUpper_lt_socialDemandLower hnet hf1 hw_strict hα_Ioo.1 hαβ)
        (net.socialDemandLower_le_socialDemandUpper hnet hβS.1.le)
    exact (lt_trans hlt_u hβS.2).le
  have hle_high : x ≤ net.socialDemandUpper αx := by
    have hright_lim : Filter.Tendsto net.socialDemandUpper (𝓝[>] αx)
        (𝓝 (net.socialDemandUpper αx)) := by
      have hU_eq : net.socialDemandUpper =
          fun α ↦ ∑ i, if net.travelTime i ≤ net.socialMultiplier α then
            invWaiting (net.freq i) (net.satFlow i) α else 0 := by
        ext α; simp [socialDemandUpper, Finset.sum_filter]
      rw [hU_eq]
      refine tendsto_sum fun i _ ↦ ?_
      have hw_lim : Filter.Tendsto (invWaiting (net.freq i) (net.satFlow i)) (𝓝[>] αx)
          (𝓝 (invWaiting (net.freq i) (net.satFlow i) αx)) :=
        ((continuousOn_invWaiting (hnet i)).continuousAt (Ici_mem_nhds hαx_pos)).tendsto.mono_left
          nhdsWithin_le_nhds
      by_cases hle : net.travelTime i ≤ net.socialMultiplier αx
      · simp only [hle, ↓reduceIte]
        refine Filter.Tendsto.congr' ?_ hw_lim
        filter_upwards [self_mem_nhdsWithin] with α (hα_gt : αx < α)
        have hlam_gt : net.socialMultiplier αx < net.socialMultiplier α :=
          net.strictMonoOn_socialMultiplier hnet hf1 hw_strict hαx_pos (hαx_pos.trans hα_gt) hα_gt
        simp [hle.trans hlam_gt.le]
      · simp only [hle, ↓reduceIte]
        push Not at hle
        have hev_gt : ∀ᶠ α in 𝓝[>] αx, net.socialMultiplier α < net.travelTime i :=
          ((tendsto_order.mp (hcont_lam.tendsto.mono_left nhdsWithin_le_nhds)).2
            (net.travelTime i) hle)
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hev_gt] with α hα_gt
        simp [not_le_of_gt hα_gt]
    refine ge_of_tendsto hright_lim ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα_gt : αx < α)
    by_contra! hlt
    have hmem : α ∈ S := ⟨hαx_pos.trans hα_gt, hlt⟩
    exact not_lt_of_ge (le_csSup hS_bdd hmem) hα_gt
  refine ⟨αx, ⟨hαx_pos, hlow_le, hle_high⟩, fun α' ⟨hα'_pos, hlow', hhigh'⟩ ↦ ?_⟩
  rcases lt_trichotomy α' αx with h1 | h2 | h3
  · have hsep := net.socialDemandUpper_lt_socialDemandLower hnet hf1 hw_strict hα'_pos h1
    linarith
  · exact h2
  · have hsep := net.socialDemandUpper_lt_socialDemandLower hnet hf1 hw_strict hαx_pos h3
    linarith

private theorem concaveOn_sub_le_deriv_mul {w : ℝ → ℝ} (hw_conc : ConcaveOn ℝ (Set.Ici 0) w)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hw_diff : DifferentiableAt ℝ w α) :
    w β - w α ≤ deriv w α * (β - α) := by
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · have hslope := hw_conc.deriv_le_slope (Set.mem_Ici.mpr hβ) (Set.mem_Ici.mpr hα.le) hlt hw_diff
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hslope
    linarith
  · simp
  · have hslope := hw_conc.slope_le_deriv (Set.mem_Ici.mpr hα.le) (Set.mem_Ici.mpr hβ) hgt hw_diff
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hslope
    linarith

private theorem strictConcaveOn_sub_lt_deriv_mul {w : ℝ → ℝ}
    (hw_strict : StrictConcaveOn ℝ (Set.Ioi 0) w) (hw_cont : ContinuousOn w (Set.Ici 0))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hne : β ≠ α) (hw_diff : DifferentiableAt ℝ w α) :
    w β - w α < deriv w α * (β - α) := by
  have hw_conc := concaveOn_Ici_of_Ioi hw_strict.concaveOn hw_cont
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · let m := (β + α) / 2
    let q := (m + α) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    have hq_pos : 0 < q := by dsimp only [q, m]; linarith
    have hm_lt : m < α := by dsimp only [m]; linarith
    have hq_lt : q < α := by dsimp only [q, m]; linarith
    have h1 : deriv w α ≤ slope w q α :=
      hw_conc.deriv_le_slope (Set.mem_Ici.mpr hq_pos.le) (Set.mem_Ici.mpr hα.le) hq_lt hw_diff
    have hstrict_q := hw_strict.2 (Set.mem_Ioi.mpr hm_pos) (Set.mem_Ioi.mpr hα) hm_lt.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hq_eq : (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • α = q := by
      simp only [smul_eq_mul, q]; ring
    rw [hq_eq] at hstrict_q
    have h2 : slope w q α < slope w m α := by
      rw [slope_def_field, slope_def_field, div_lt_div_iff₀ (sub_pos.mpr hq_lt) (sub_pos.mpr hm_lt)]
      simp only [smul_eq_mul] at hstrict_q
      have hq_sub : α - q = (α - m) / 2 := by dsimp only [q]; ring
      rw [hq_sub]
      nlinarith [sub_pos.mpr hm_lt]
    have hconc_m := hw_conc.2 (Set.mem_Ici.mpr hβ) (Set.mem_Ici.mpr hα.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm_eq : (1 / 2 : ℝ) • β + (1 / 2 : ℝ) • α = m := by
      simp only [smul_eq_mul, m]; ring
    rw [hm_eq] at hconc_m
    have h3 : slope w m α ≤ slope w β α := by
      rw [slope_def_field, slope_def_field, div_le_div_iff₀ (sub_pos.mpr hm_lt) (sub_pos.mpr hlt)]
      simp only [smul_eq_mul] at hconc_m
      have hm_sub : α - m = (α - β) / 2 := by dsimp only [m]; ring
      rw [hm_sub]
      nlinarith [sub_pos.mpr hlt]
    have hlt_slope : deriv w α < slope w β α := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hlt_slope
    linarith
  · exact absurd rfl hne
  · let m := (α + β) / 2
    let q := (α + m) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    have hq_pos : 0 < q := by dsimp only [q, m]; linarith
    have hm_gt : α < m := by dsimp only [m]; linarith
    have hq_gt : α < q := by dsimp only [q, m]; linarith
    have hconc_m := hw_conc.2 (Set.mem_Ici.mpr hα.le) (Set.mem_Ici.mpr hβ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm_eq : (1 / 2 : ℝ) • α + (1 / 2 : ℝ) • β = m := by
      simp only [smul_eq_mul, m]; ring
    rw [hm_eq] at hconc_m
    have h1 : slope w α β ≤ slope w α m := by
      rw [slope_def_field, slope_def_field, div_le_div_iff₀ (sub_pos.mpr hgt) (sub_pos.mpr hm_gt)]
      simp only [smul_eq_mul] at hconc_m
      have hm_sub : m - α = (β - α) / 2 := by dsimp only [m]; ring
      rw [hm_sub]
      nlinarith [sub_pos.mpr hgt]
    have hstrict_q := hw_strict.2 (Set.mem_Ioi.mpr hα) (Set.mem_Ioi.mpr hm_pos) hm_gt.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hq_eq : (1 / 2 : ℝ) • α + (1 / 2 : ℝ) • m = q := by
      simp only [smul_eq_mul, q]; ring
    rw [hq_eq] at hstrict_q
    have h2 : slope w α m < slope w α q := by
      rw [slope_def_field, slope_def_field, div_lt_div_iff₀ (sub_pos.mpr hm_gt) (sub_pos.mpr hq_gt)]
      simp only [smul_eq_mul] at hstrict_q
      have hq_sub : q - α = (m - α) / 2 := by dsimp only [q]; ring
      rw [hq_sub]
      nlinarith [sub_pos.mpr hm_gt]
    have h3 : slope w α q ≤ deriv w α :=
      hw_conc.slope_le_deriv (Set.mem_Ici.mpr hα.le) (Set.mem_Ici.mpr hq_pos.le) hq_gt hw_diff
    have hlt_slope : slope w α β < deriv w α := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hlt_slope
    linarith

/-- **KKT sufficiency for social optimum (`teo:characterization`, `eq:characterization_so`)**:
when `w_i` are concave and `C^1`, any feasible line flow `v` satisfying `v_i = 0` for
`t_i > \bar{\lambda}(\alpha)`, `v_i = w_i(\alpha)` for `t_i < \bar{\lambda}(\alpha)`, and
`v_i \le w_i(\alpha)` for `t_i = \bar{\lambda}(\alpha)` is a global social optimum line flow. -/
theorem isSocialOptimumLine_of_kkt [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_conc : ∀ i, ConcaveOn ℝ (Set.Ioi 0) (invWaiting (net.freq i) (net.satFlow i)))
    {x : ℝ} {v : ι → ℝ} (hv_feas : net.IsFeasibleLineFlow x v)
    {α : ℝ} (hα : 0 < α)
    (hcases : ∀ i,
      (net.socialMultiplier α < net.travelTime i → v i = 0) ∧
      (net.travelTime i < net.socialMultiplier α →
        v i = invWaiting (net.freq i) (net.satFlow i) α) ∧
      (net.travelTime i = net.socialMultiplier α →
        v i ≤ invWaiting (net.freq i) (net.satFlow i) α)) :
    net.IsSocialOptimumLine x v := by
  let lam := net.socialMultiplier α
  have hwait_v : net.lineSocialWaitingCost v = α := by
    apply le_antisymm
    · rw [lineSocialWaitingCost_def, Finset.sup'_le_iff]
      intro i _
      have hvi_le : v i ≤ invWaiting (net.freq i) (net.satFlow i) α := by
        rcases lt_trichotomy (net.travelTime i) lam with h1 | h2 | h3
        · exact ((hcases i).2.1 h1).le
        · exact (hcases i).2.2 h2
        · rw [(hcases i).1 h3]
          exact (invWaiting_mem_domain (hnet i) hα.le).1
      calc
        v i / net.freq i (v i) = socialWaiting (net.freq i) (v i) := rfl
        _ ≤ socialWaiting (net.freq i) (invWaiting (net.freq i) (net.satFlow i) α) :=
          (strictMonoOn_socialWaiting (hnet i)).monotoneOn (hv_feas.1 i)
            (invWaiting_mem_domain (hnet i) hα.le) hvi_le
        _ = α := socialWaiting_invWaiting (hnet i) hα.le
    · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
      have ht0_lt : net.travelTime i0 < lam := by
        rw [← hi0]; exact net.min_travelTime_lt_socialMultiplier hnet hf1 hα
      have hvi0 : v i0 = invWaiting (net.freq i0) (net.satFlow i0) α := (hcases i0).2.1 ht0_lt
      calc
        α = socialWaiting (net.freq i0) (invWaiting (net.freq i0) (net.satFlow i0) α) :=
          (socialWaiting_invWaiting (hnet i0) hα.le).symm
        _ = v i0 / net.freq i0 (v i0) := by rw [← hvi0, socialWaiting_def]
        _ ≤ net.lineSocialWaitingCost v := net.div_le_lineSocialWaitingCost v i0
  refine ⟨hv_feas, fun u hu_feas ↦ ?_⟩
  let β := net.lineSocialWaitingCost u
  have hβ_nonneg : 0 ≤ β := net.lineSocialWaitingCost_nonneg hnet hu_feas.1
  have hu_le_w : ∀ i, u i ≤ invWaiting (net.freq i) (net.satFlow i) β := by
    intro i
    have hsw_le : socialWaiting (net.freq i) (u i) ≤ β := net.div_le_lineSocialWaitingCost u i
    calc
      u i = invWaiting (net.freq i) (net.satFlow i) (socialWaiting (net.freq i) (u i)) :=
        (invWaiting_socialWaiting (hnet i) (hu_feas.1 i)).symm
      _ ≤ invWaiting (net.freq i) (net.satFlow i) β :=
        (strictMonoOn_invWaiting (hnet i)).monotoneOn
          (socialWaiting_nonneg (hnet i) (hu_feas.1 i)) hβ_nonneg hsw_le
  have hterm_ge : ∀ i,
      max 0 (lam - net.travelTime i) *
        (invWaiting (net.freq i) (net.satFlow i) α -
          invWaiting (net.freq i) (net.satFlow i) β) ≤
        (net.travelTime i - lam) * (u i - v i) := by
    intro i
    rcases lt_trichotomy (net.travelTime i) lam with hlt | heq | hgt
    · rw [max_eq_right (sub_nonneg.mpr hlt.le), (hcases i).2.1 hlt]
      have hdiff_le := hu_le_w i
      nlinarith
    · rw [heq, sub_self, max_self, zero_mul, zero_mul]
    · rw [max_eq_left (sub_nonpos.mpr hgt.le), zero_mul, (hcases i).1 hgt, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr hgt.le) (hu_feas.1 i).1
  have hconc_ge : ∀ i,
      max 0 (lam - net.travelTime i) *
        deriv (invWaiting (net.freq i) (net.satFlow i)) α * (α - β) ≤
        max 0 (lam - net.travelTime i) *
          (invWaiting (net.freq i) (net.satFlow i) α -
            invWaiting (net.freq i) (net.satFlow i) β) := by
    intro i
    have hsub := concaveOn_sub_le_deriv_mul
      (concaveOn_Ici_of_Ioi (hw_conc i) (continuousOn_invWaiting (hnet i))) hα hβ_nonneg
      (net.invWaiting_differentiableAt_of_c1 hnet hf1 i hα)
    have hmax_nonneg : 0 ≤ max 0 (lam - net.travelTime i) := le_max_left 0 _
    nlinarith
  have hsum_lam : ∑ i, (net.travelTime i - lam) * (u i - v i) =
      (∑ i, net.travelTime i * u i) - ∑ i, net.travelTime i * v i := by
    have h1 : ∑ i, (net.travelTime i - lam) * (u i - v i) =
        ((∑ i, net.travelTime i * u i) - ∑ i, net.travelTime i * v i) -
          lam * ((∑ i, u i) - ∑ i, v i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hu_feas.2, hv_feas.2, sub_self, mul_zero, sub_zero]
  have hpsi1 : (∑ i, max 0 (lam - net.travelTime i) *
      deriv (invWaiting (net.freq i) (net.satFlow i)) α) * (α - β) = α - β := by
    have h := net.socialMultiplierSum_socialMultiplier hnet hf1 hα
    rw [socialMultiplierSum_def] at h
    dsimp only [lam]
    rw [h, one_mul]
  have hsum_conc : α - β ≤ ∑ i, max 0 (lam - net.travelTime i) *
      (invWaiting (net.freq i) (net.satFlow i) α - invWaiting (net.freq i) (net.satFlow i) β) := by
    calc
      α - β = (∑ i, max 0 (lam - net.travelTime i) *
          deriv (invWaiting (net.freq i) (net.satFlow i)) α) * (α - β) := hpsi1.symm
      _ = ∑ i, max 0 (lam - net.travelTime i) *
          deriv (invWaiting (net.freq i) (net.satFlow i)) α * (α - β) := Finset.sum_mul _ _ _
      _ ≤ ∑ i, max 0 (lam - net.travelTime i) *
          (invWaiting (net.freq i) (net.satFlow i) α -
            invWaiting (net.freq i) (net.satFlow i) β) :=
          Finset.sum_le_sum fun i _ ↦ hconc_ge i
  have hsum_diff : α - β ≤ (∑ i, net.travelTime i * u i) - ∑ i, net.travelTime i * v i := by
    rw [← hsum_lam]
    exact hsum_conc.trans (Finset.sum_le_sum fun i _ ↦ hterm_ge i)
  rw [lineTotalCost_def, lineTotalCost_def, hwait_v]
  dsimp only [β] at hsum_diff
  linarith

/-- **Existence of a social optimum line flow**: for every demand `x ∈ (0, \sum_i \bar{v}_i)`,
when `w_i` are strictly concave and `C^1`, there exists a social optimum line flow `v` satisfying
the KKT conditions at `\alpha_x^{\mathrm{so}}`. -/
theorem exists_isSocialOptimumLine [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i)))
    {x : ℝ} (hx_pos : 0 < x) (hx_cap : (x : WithTop ℝ) < net.totalSatFlow) :
    ∃ v : ι → ℝ, net.IsSocialOptimumLine x v := by
  classical
  obtain ⟨α, ⟨hα_pos, hlow, hhigh⟩, _⟩ :=
    net.existsUnique_socialWaitingLevel hnet hf1 hw_strict hx_pos hx_cap
  let L := net.socialDemandLower α
  let U := net.socialDemandUpper α
  let lam := net.socialMultiplier α
  let w : ι → ℝ := fun i ↦ invWaiting (net.freq i) (net.satFlow i) α
  have hUL_diff : U - L = ∑ i, if net.travelTime i = lam then w i else 0 := by
    dsimp only [U, L, socialDemandUpper, socialDemandLower, lam, w]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (net.travelTime i) (net.socialMultiplier α) with h1 | h2 | h3
    · simp [h1, h1.le, ne_of_lt h1]
    · simp [h2]
    · simp [not_lt_of_gt h3, not_le_of_gt h3, h3.ne']
  let θ : ℝ := if L = U then 0 else (x - L) / (U - L)
  have hθ_nonneg : 0 ≤ θ := by
    dsimp only [θ]
    split_ifs with heq
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr (hlow.trans hhigh))
  have hθ_le_one : θ ≤ 1 := by
    dsimp only [θ]
    split_ifs with heq
    · exact zero_le_one
    · have hlt : L < U := lt_of_le_of_ne (hlow.trans hhigh) heq
      rw [div_le_one (sub_pos.mpr hlt)]
      linarith
  let v : ι → ℝ := fun i ↦
    if net.travelTime i < lam then w i
    else if net.travelTime i = lam then θ * w i
    else 0
  have hv_dom : net.IsLineFlowInDomain v := by
    intro i
    have hwi := invWaiting_mem_domain (hnet i) hα_pos.le
    dsimp only [v]
    split_ifs with h1 h2
    · exact hwi
    · refine ⟨mul_nonneg hθ_nonneg hwi.1, ?_⟩
      have hle : θ * w i ≤ w i := mul_le_of_le_one_left hwi.1 hθ_le_one
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) hwi.2
    · exact isDomainVal_zero (hnet i).satFlow_pos
  have hv_sum : ∑ i, v i = x := by
    have hsplit : ∑ i, v i = L + θ * (U - L) := by
      rw [hUL_diff, Finset.mul_sum]
      dsimp only [v, L, socialDemandLower, lam, w]
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases lt_trichotomy (net.travelTime i) (net.socialMultiplier α) with h1 | h2 | h3
      · simp [h1, ne_of_lt h1]
      · simp [h2]
      · simp [not_lt_of_gt h3, h3.ne']
    rw [hsplit]
    dsimp only [θ]
    split_ifs with heq
    · linarith
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm heq))]
      ring
  refine ⟨v, net.isSocialOptimumLine_of_kkt hnet hf1 (fun i ↦ (hw_strict i).concaveOn)
    ⟨hv_dom, hv_sum⟩ hα_pos fun i ↦ ?_⟩
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · dsimp only [v, lam, w]
    split_ifs <;> linarith
  · dsimp only [v, lam, w]
    split_ifs
    simp_all
  · dsimp only [v, lam, w]
    split_ifs
    · linarith
    · exact mul_le_of_le_one_left (invWaiting_mem_domain (hnet i) hα_pos.le).1 hθ_le_one

/-- **Theorem 3.3 (`teo:characterization`, `eq:characterization_so`)**: for demand
`x ∈ (0, \sum_i \bar{v}_i)` and strictly concave `C^1` functions `w_i`, a line flow `u` is a social
optimum line flow if and only if `u` is feasible and there exists `\alpha > 0` such that
`u_i = 0` for `t_i > \bar{\lambda}(\alpha)`, `u_i = w_i(\alpha)` for `t_i < \bar{\lambda}(\alpha)`,
and `u_i \le w_i(\alpha)` for `t_i = \bar{\lambda}(\alpha)`. -/
theorem isSocialOptimumLine_iff_exists_alpha [Nonempty ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i)))
    {x : ℝ} (hx_pos : 0 < x) (hx_cap : (x : WithTop ℝ) < net.totalSatFlow) (u : ι → ℝ) :
    net.IsSocialOptimumLine x u ↔
      net.IsFeasibleLineFlow x u ∧
        ∃ α > 0, ∀ i,
          (net.socialMultiplier α < net.travelTime i → u i = 0) ∧
          (net.travelTime i < net.socialMultiplier α →
            u i = invWaiting (net.freq i) (net.satFlow i) α) ∧
          (net.travelTime i = net.socialMultiplier α →
            u i ≤ invWaiting (net.freq i) (net.satFlow i) α) := by
  constructor
  · intro hu_opt
    obtain ⟨α, ⟨hα_pos, hlow, hhigh⟩, _⟩ :=
      net.existsUnique_socialWaitingLevel hnet hf1 hw_strict hx_pos hx_cap
    classical
    let L := net.socialDemandLower α
    let U := net.socialDemandUpper α
    let lam := net.socialMultiplier α
    let w : ι → ℝ := fun i ↦ invWaiting (net.freq i) (net.satFlow i) α
    have hUL_diff : U - L = ∑ i, if net.travelTime i = lam then w i else 0 := by
      dsimp only [U, L, socialDemandUpper, socialDemandLower, lam, w]
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases lt_trichotomy (net.travelTime i) (net.socialMultiplier α) with h1 | h2 | h3
      · simp [h1, h1.le, ne_of_lt h1]
      · simp [h2]
      · simp [not_lt_of_gt h3, not_le_of_gt h3, h3.ne']
    let θ : ℝ := if L = U then 0 else (x - L) / (U - L)
    have hθ_nonneg : 0 ≤ θ := by
      dsimp only [θ]
      split_ifs with heq
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr (hlow.trans hhigh))
    have hθ_le_one : θ ≤ 1 := by
      dsimp only [θ]
      split_ifs with heq
      · exact zero_le_one
      · have hlt : L < U := lt_of_le_of_ne (hlow.trans hhigh) heq
        rw [div_le_one (sub_pos.mpr hlt)]
        linarith
    let v0 : ι → ℝ := fun i ↦
      if net.travelTime i < lam then w i
      else if net.travelTime i = lam then θ * w i
      else 0
    have hv0_dom : net.IsLineFlowInDomain v0 := by
      intro i
      have hwi := invWaiting_mem_domain (hnet i) hα_pos.le
      dsimp only [v0]
      split_ifs with h1 h2
      · exact hwi
      · refine ⟨mul_nonneg hθ_nonneg hwi.1, ?_⟩
        exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (mul_le_of_le_one_left hwi.1 hθ_le_one)) hwi.2
      · exact isDomainVal_zero (hnet i).satFlow_pos
    have hv0_sum : ∑ i, v0 i = x := by
      have hsplit : ∑ i, v0 i = L + θ * (U - L) := by
        rw [hUL_diff, Finset.mul_sum]
        dsimp only [v0, L, socialDemandLower, lam, w]
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases lt_trichotomy (net.travelTime i) (net.socialMultiplier α) with h1 | h2 | h3
        · simp [h1, ne_of_lt h1]
        · simp [h2]
        · simp [not_lt_of_gt h3, h3.ne']
      rw [hsplit]
      dsimp only [θ]
      split_ifs with heq
      · linarith
      · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm heq))]
        ring
    have hv0_kkt : ∀ i,
        (net.socialMultiplier α < net.travelTime i → v0 i = 0) ∧
        (net.travelTime i < net.socialMultiplier α →
          v0 i = invWaiting (net.freq i) (net.satFlow i) α) ∧
        (net.travelTime i = net.socialMultiplier α →
          v0 i ≤ invWaiting (net.freq i) (net.satFlow i) α) := by
      intro i
      refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
      · dsimp only [v0, lam, w]
        split_ifs <;> linarith
      · dsimp only [v0, lam, w]
        split_ifs
        simp_all
      · dsimp only [v0, lam, w]
        split_ifs
        · linarith
        · exact mul_le_of_le_one_left (invWaiting_mem_domain (hnet i) hα_pos.le).1 hθ_le_one
    have hv0_opt := net.isSocialOptimumLine_of_kkt hnet hf1 (fun i ↦ (hw_strict i).concaveOn)
      ⟨hv0_dom, hv0_sum⟩ hα_pos hv0_kkt
    have hcost_eq : net.lineTotalCost u = net.lineTotalCost v0 :=
      le_antisymm (hu_opt.2 v0 hv0_opt.1) (hv0_opt.2 u hu_opt.1)
    let β := net.lineSocialWaitingCost u
    have hβ_nonneg : 0 ≤ β := net.lineSocialWaitingCost_nonneg hnet hu_opt.1.1
    have hu_le_w : ∀ i, u i ≤ invWaiting (net.freq i) (net.satFlow i) β := by
      intro i
      have hsw_le : socialWaiting (net.freq i) (u i) ≤ β := net.div_le_lineSocialWaitingCost u i
      calc
        u i = invWaiting (net.freq i) (net.satFlow i) (socialWaiting (net.freq i) (u i)) :=
          (invWaiting_socialWaiting (hnet i) (hu_opt.1.1 i)).symm
        _ ≤ invWaiting (net.freq i) (net.satFlow i) β :=
          (strictMonoOn_invWaiting (hnet i)).monotoneOn
            (socialWaiting_nonneg (hnet i) (hu_opt.1.1 i)) hβ_nonneg hsw_le
    have hwait_v0 : net.lineSocialWaitingCost v0 = α := by
      apply le_antisymm
      · rw [lineSocialWaitingCost_def, Finset.sup'_le_iff]
        intro i _
        have hvi_le : v0 i ≤ invWaiting (net.freq i) (net.satFlow i) α := by
          rcases lt_trichotomy (net.travelTime i) lam with h1 | h2 | h3
          · exact ((hv0_kkt i).2.1 h1).le
          · exact (hv0_kkt i).2.2 h2
          · rw [(hv0_kkt i).1 h3]; exact (invWaiting_mem_domain (hnet i) hα_pos.le).1
        calc
          v0 i / net.freq i (v0 i) = socialWaiting (net.freq i) (v0 i) := rfl
          _ ≤ socialWaiting (net.freq i) (invWaiting (net.freq i) (net.satFlow i) α) :=
            (strictMonoOn_socialWaiting (hnet i)).monotoneOn (hv0_dom i)
              (invWaiting_mem_domain (hnet i) hα_pos.le) hvi_le
          _ = α := socialWaiting_invWaiting (hnet i) hα_pos.le
      · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
        have ht0_lt : net.travelTime i0 < lam := by
          rw [← hi0]; exact net.min_travelTime_lt_socialMultiplier hnet hf1 hα_pos
        have hvi0 : v0 i0 = invWaiting (net.freq i0) (net.satFlow i0) α := (hv0_kkt i0).2.1 ht0_lt
        calc
          α = socialWaiting (net.freq i0) (invWaiting (net.freq i0) (net.satFlow i0) α) :=
            (socialWaiting_invWaiting (hnet i0) hα_pos.le).symm
          _ = v0 i0 / net.freq i0 (v0 i0) := by rw [← hvi0, socialWaiting_def]
          _ ≤ net.lineSocialWaitingCost v0 := net.div_le_lineSocialWaitingCost v0 i0
    have hterm_ge : ∀ i,
        max 0 (lam - net.travelTime i) *
          (invWaiting (net.freq i) (net.satFlow i) α - invWaiting (net.freq i) (net.satFlow i) β) ≤
          (net.travelTime i - lam) * (u i - v0 i) := by
      intro i
      rcases lt_trichotomy (net.travelTime i) lam with hlt | heq | hgt
      · rw [max_eq_right (sub_nonneg.mpr hlt.le), (hv0_kkt i).2.1 hlt]
        have hdiff_le := hu_le_w i
        nlinarith
      · rw [heq, sub_self, max_self, zero_mul, zero_mul]
      · rw [max_eq_left (sub_nonpos.mpr hgt.le), zero_mul, (hv0_kkt i).1 hgt, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr hgt.le) (hu_opt.1.1 i).1
    have hconc_ge : ∀ i,
        max 0 (lam - net.travelTime i) *
          deriv (invWaiting (net.freq i) (net.satFlow i)) α * (α - β) ≤
          max 0 (lam - net.travelTime i) *
            (invWaiting (net.freq i) (net.satFlow i) α -
              invWaiting (net.freq i) (net.satFlow i) β) := by
      intro i
      have hsub := concaveOn_sub_le_deriv_mul
        (concaveOn_Ici_of_Ioi (hw_strict i).concaveOn (continuousOn_invWaiting (hnet i)))
        hα_pos hβ_nonneg (net.invWaiting_differentiableAt_of_c1 hnet hf1 i hα_pos)
      have hmax_nonneg : 0 ≤ max 0 (lam - net.travelTime i) := le_max_left 0 _
      nlinarith
    have hsum_lam : ∑ i, (net.travelTime i - lam) * (u i - v0 i) =
        (∑ i, net.travelTime i * u i) - ∑ i, net.travelTime i * v0 i := by
      have h1 : ∑ i, (net.travelTime i - lam) * (u i - v0 i) =
          ((∑ i, net.travelTime i * u i) - ∑ i, net.travelTime i * v0 i) -
            lam * ((∑ i, u i) - ∑ i, v0 i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hu_opt.1.2, hv0_sum, sub_self, mul_zero, sub_zero]
    have hpsi1 : (∑ i, max 0 (lam - net.travelTime i) *
        deriv (invWaiting (net.freq i) (net.satFlow i)) α) * (α - β) = α - β := by
      have h := net.socialMultiplierSum_socialMultiplier hnet hf1 hα_pos
      rw [socialMultiplierSum_def] at h
      dsimp only [lam]
      rw [h, one_mul]
    have hsum_eq1 :
        ∑ i, max 0 (lam - net.travelTime i) *
          deriv (invWaiting (net.freq i) (net.satFlow i)) α * (α - β) =
          ∑ i, max 0 (lam - net.travelTime i) *
            (invWaiting (net.freq i) (net.satFlow i) α -
              invWaiting (net.freq i) (net.satFlow i) β) := by
      have h1 : ∑ i, max 0 (lam - net.travelTime i) *
          deriv (invWaiting (net.freq i) (net.satFlow i)) α * (α - β) ≤
          ∑ i, max 0 (lam - net.travelTime i) *
            (invWaiting (net.freq i) (net.satFlow i) α -
              invWaiting (net.freq i) (net.satFlow i) β) :=
        Finset.sum_le_sum fun i _ ↦ hconc_ge i
      have h2 : ∑ i, max 0 (lam - net.travelTime i) *
          (invWaiting (net.freq i) (net.satFlow i) α -
            invWaiting (net.freq i) (net.satFlow i) β) ≤
          ∑ i, (net.travelTime i - lam) * (u i - v0 i) :=
        Finset.sum_le_sum fun i _ ↦ hterm_ge i
      rw [lineTotalCost_def, lineTotalCost_def, hwait_v0] at hcost_eq
      rw [← Finset.sum_mul, hpsi1] at h1 ⊢
      dsimp only [β] at *
      linarith
    have hβ_eq_α : β = α := by
      by_contra hne_βα
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
      have ht0_lt : net.travelTime i0 < lam := by
        rw [← hi0]; exact net.min_travelTime_lt_socialMultiplier hnet hf1 hα_pos
      have hlt_i0 : max 0 (lam - net.travelTime i0) *
          deriv (invWaiting (net.freq i0) (net.satFlow i0)) α * (α - β) <
          max 0 (lam - net.travelTime i0) *
            (invWaiting (net.freq i0) (net.satFlow i0) α -
              invWaiting (net.freq i0) (net.satFlow i0) β) := by
        have hstrict_i0 := strictConcaveOn_sub_lt_deriv_mul (hw_strict i0)
          (continuousOn_invWaiting (hnet i0)) hα_pos hβ_nonneg hne_βα
          (net.invWaiting_differentiableAt_of_c1 hnet hf1 i0 hα_pos)
        have hmax_pos : 0 < max 0 (lam - net.travelTime i0) :=
          lt_max_of_lt_right (sub_pos.mpr ht0_lt)
        nlinarith
      have hlt_sum := Finset.sum_lt_sum (fun i _ ↦ hconc_ge i) ⟨i0, Finset.mem_univ i0, hlt_i0⟩
      dsimp only [β] at *
      linarith
    have hterm_eq : ∀ i,
        (net.travelTime i - lam) * (u i - v0 i) = 0 := by
      have hsum_zero : ∑ i, (net.travelTime i - lam) * (u i - v0 i) = 0 := by
        rw [lineTotalCost_def, lineTotalCost_def, hwait_v0] at hcost_eq
        dsimp only [β] at hβ_eq_α
        rw [hsum_lam]
        linarith
      have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
          0 ≤ (net.travelTime i - lam) * (u i - v0 i) := fun i _ ↦ by
        have h1 := hterm_ge i
        rw [hβ_eq_α, sub_self, mul_zero] at h1
        exact h1
      exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i (Finset.mem_univ i)
    refine ⟨hu_opt.1, α, hα_pos, fun i ↦ ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun _ ↦ ?_⟩⟩
    · have hti := hterm_eq i
      rw [(hv0_kkt i).1 hgt, sub_zero] at hti
      exact (mul_eq_zero.mp hti).resolve_left (sub_ne_zero.mpr hgt.ne')
    · have hti := hterm_eq i
      rw [(hv0_kkt i).2.1 hlt] at hti
      have hsub0 : u i - invWaiting (net.freq i) (net.satFlow i) α = 0 :=
        (mul_eq_zero.mp hti).resolve_left (sub_ne_zero.mpr (ne_of_lt hlt))
      linarith
    · rw [← hβ_eq_α]
      exact hu_le_w i
  · rintro ⟨hu_feas, α, hα_pos, hcases⟩
    exact net.isSocialOptimumLine_of_kkt hnet hf1 (fun i ↦ (hw_strict i).concaveOn)
      hu_feas hα_pos hcases

/-- **Existence of a social optimum strategy flow**: for every demand `x ∈ (0, \sum_i \bar{v}_i)`,
when `w_i` are strictly concave and `C^1`, there exists a social optimum strategy flow `h`. -/
theorem exists_isSocialOptimumStrategy [Nonempty ι] [DecidableEq ι] (hnet : net.IsCongested)
    (hf1 : ∀ i, ContDiffOn ℝ 1 (net.freq i) {v | IsDomainVal (net.satFlow i) v})
    (hw_strict : ∀ i, StrictConcaveOn ℝ (Set.Ioi 0)
      (invWaiting (net.freq i) (net.satFlow i)))
    {x : ℝ} (hx_pos : 0 < x) (hx_cap : (x : WithTop ℝ) < net.totalSatFlow) :
    ∃ h : Strategy ι → ℝ, net.IsSocialOptimumStrategy x h := by
  obtain ⟨v, hv_opt⟩ := net.exists_isSocialOptimumLine hnet hf1 hw_strict hx_pos hx_cap
  obtain ⟨h, hopt, _⟩ := net.exists_isSocialOptimumStrategy_of_line hnet hv_opt
  exact ⟨h, hopt⟩

/-- Optimal system social cost `OSC(x)` for demand `x`, defined as the infimum of `lineTotalCost v`
over all feasible line flows `v` for demand `x`. -/
noncomputable def optimalSocialCost [Nonempty ι] (x : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ v : ι → ℝ, net.IsFeasibleLineFlow x v ∧ c = net.lineTotalCost v}

/-- Unfolding lemma for `optimalSocialCost`. -/
theorem optimalSocialCost_def [Nonempty ι] (x : ℝ) :
    net.optimalSocialCost x =
      sInf {c : ℝ | ∃ v : ι → ℝ, net.IsFeasibleLineFlow x v ∧ c = net.lineTotalCost v} := by
  unfold optimalSocialCost
  rfl

/-- Every social optimum line flow attains `optimalSocialCost x`. -/
theorem IsSocialOptimumLine.lineTotalCost_eq_optimalSocialCost [Nonempty ι]
    {x : ℝ} {v : ι → ℝ} (hv_opt : net.IsSocialOptimumLine x v) :
    net.lineTotalCost v = net.optimalSocialCost x := by
  unfold optimalSocialCost
  apply le_antisymm
  · refine le_csInf ⟨net.lineTotalCost v, v, hv_opt.1, rfl⟩ ?_
    rintro _ ⟨v', hv', rfl⟩
    exact hv_opt.2 v' hv'
  · exact csInf_le ⟨net.lineTotalCost v, by rintro _ ⟨v', hv', rfl⟩; exact hv_opt.2 v' hv'⟩
      ⟨v, hv_opt.1, rfl⟩

/-- Every social optimum strategy flow attains `optimalSocialCost x`. -/
theorem IsSocialOptimumStrategy.strategyTotalCost_eq_optimalSocialCost [Nonempty ι] [DecidableEq ι]
    (hnet : net.IsCongested) {x : ℝ} {h : Strategy ι → ℝ}
    (hopt : net.IsSocialOptimumStrategy x h) :
    net.strategyTotalCost h = net.optimalSocialCost x := by
  obtain ⟨hv_opt, hcost⟩ := (net.isSocialOptimumStrategy_iff_line hnet hopt.1).mp hopt
  exact hcost.trans hv_opt.lineTotalCost_eq_optimalSocialCost

/-- Whenever a social optimum line flow exists, `optimalSocialCost x` bounds every feasible line
flow's total cost from below. -/
theorem optimalSocialCost_le_lineTotalCost [Nonempty ι]
    {x : ℝ} {v₀ : ι → ℝ} (hv₀_opt : net.IsSocialOptimumLine x v₀)
    {v : ι → ℝ} (hv : net.IsFeasibleLineFlow x v) :
    net.optimalSocialCost x ≤ net.lineTotalCost v := by
  rw [← hv₀_opt.lineTotalCost_eq_optimalSocialCost]
  exact hv₀_opt.2 v hv

/-- Whenever a social optimum line flow exists, `optimalSocialCost x` bounds every feasible
strategy flow's total cost from below. -/
theorem optimalSocialCost_le_strategyTotalCost [Nonempty ι] [DecidableEq ι] (hnet : net.IsCongested)
    {x : ℝ} {v₀ : ι → ℝ} (hv₀_opt : net.IsSocialOptimumLine x v₀)
    {h : Strategy ι → ℝ} (hfeas : net.IsFeasibleStrategyFlow x h) :
    net.optimalSocialCost x ≤ net.strategyTotalCost h := by
  obtain ⟨hh, hh_sum, hEx⟩ := hfeas
  have hind := net.isInducedFlow_inducedFlow hEx
  have hv_feas : net.IsFeasibleLineFlow x (net.inducedFlow h) :=
    ⟨hind.1, (hind.sum_eq net hnet).trans hh_sum⟩
  calc
    net.optimalSocialCost x ≤ net.lineTotalCost (net.inducedFlow h) :=
      net.optimalSocialCost_le_lineTotalCost hv₀_opt hv_feas
    _ ≤ net.strategyTotalCost h := net.lineTotalCost_le_strategyTotalCost hnet hh hind

/-- Strict positivity `0 < optimalSocialCost x` for positive demand `x > 0` whenever a social
optimum line flow exists. -/
theorem optimalSocialCost_pos [Nonempty ι] (hnet : net.IsCongested)
    (htt : net.HasNonnegTravelTime) {x : ℝ} (hx_pos : 0 < x)
    {v₀ : ι → ℝ} (hv₀_opt : net.IsSocialOptimumLine x v₀) :
    0 < net.optimalSocialCost x := by
  rw [← hv₀_opt.lineTotalCost_eq_optimalSocialCost, lineTotalCost_def]
  have hsum_nonneg : 0 ≤ ∑ i, net.travelTime i * v₀ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (htt i) (hv₀_opt.1.1 i).1
  have hex_pos : ∃ i, 0 < v₀ i := by
    by_contra! hall
    have hle0 : ∑ i, v₀ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith [hv₀_opt.1.2]
  obtain ⟨i0, hi0⟩ := hex_pos
  have hwait_pos : 0 < net.lineSocialWaitingCost v₀ :=
    lt_of_lt_of_le (div_pos hi0 ((hnet i0).pos (hv₀_opt.1.1 i0)))
      (net.div_le_lineSocialWaitingCost v₀ i0)
  linarith

/-- **Price of Anarchy lower bound (`WSC \ge OSC`)**: for any Wardrop user equilibrium strategy flow
`h` at demand `x`, the equilibrium social cost dominates `optimalSocialCost x`. -/
theorem IsUserEquilibrium.optimalSocialCost_le_strategyTotalCost [Nonempty ι] [DecidableEq ι]
    (hnet : net.IsCongested) {x : ℝ} {v₀ : ι → ℝ} (hv₀_opt : net.IsSocialOptimumLine x v₀)
    {h : Strategy ι → ℝ} (hue : net.IsUserEquilibrium x h) :
    net.optimalSocialCost x ≤ net.strategyTotalCost h :=
  net.optimalSocialCost_le_strategyTotalCost hnet hv₀_opt hue.1

/-- **Price of Anarchy inequality (`PoA = WSC / OSC \ge 1`)**: for positive demand `x > 0`, the
ratio of equilibrium social cost to optimal system cost is at least `1`. -/
theorem IsUserEquilibrium.one_le_priceOfAnarchy [Nonempty ι] [DecidableEq ι]
    (hnet : net.IsCongested) (htt : net.HasNonnegTravelTime) {x : ℝ} (hx_pos : 0 < x)
    {v₀ : ι → ℝ} (hv₀_opt : net.IsSocialOptimumLine x v₀)
    {h : Strategy ι → ℝ} (hue : net.IsUserEquilibrium x h) :
    1 ≤ net.strategyTotalCost h / net.optimalSocialCost x := by
  have hosc_pos := net.optimalSocialCost_pos hnet htt hx_pos hv₀_opt
  rw [one_le_div hosc_pos]
  exact net.optimalSocialCost_le_strategyTotalCost hnet hv₀_opt hue.1

end SocialOptimumCharacterization

end TransitNetwork

end PaperLib.Optimization.CommonLines
