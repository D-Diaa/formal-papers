/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.CommonLines.InverseWaiting

import PaperLib.Optimization.GameTheory.CommonLines.InducedFlow
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wardrop User Equilibrium in Single-OD Congested Common-Lines Transit Networks

This module formalizes the optimal-strategy structure, the Cominetti--Correa threshold
characterization, and existence and waiting-level uniqueness of Wardrop user equilibria for
single-origin single-destination congested common-lines transit networks:

1. **Optimal strategy characterization (`\widehat{T}(v)`)**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.min_travelTime_lt_minStrategyCost`: the
     minimum expected strategy travel time strictly exceeds `\min_i t_i`.
   - `PaperLib.Optimization.CommonLines.TransitNetwork.strategyCost_eq_minStrategyCost_iff`: a
     strategy `s` attains `\widehat{T}(v)` if and only if
     `{i | t_i < \widehat{T}(v)} \subseteq s \subseteq {i | t_i \le \widehat{T}(v)}`.
   - `PaperLib.Optimization.CommonLines.TransitNetwork.minStrategyCost_eq_iff`: fixed-point
     identity `\widehat{T}(v) = \tau \iff \sum_i \max(0, \tau - t_i) f_i(v_i) = 1`.
2. **Cominetti--Correa Wardrop equilibrium characterization**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.IsEquilibriumLineFlow`: line flows
     induced by a Wardrop user equilibrium strategy flow.
   - `PaperLib.Optimization.CommonLines.TransitNetwork.isEquilibriumLineFlow_iff_exists_alpha`:
     equivalence with the waiting-threshold characterization `v_i = 0` for
     `t_i > \widehat{T}(v)`, `v_i = w_i(\alpha)` for `t_i < \widehat{T}(v)`, and
     `0 \le v_i \le w_i(\alpha)` for `t_i = \widehat{T}(v)`.
3. **Equilibrium waiting level and existence**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.equilibriumWaitingCost`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.equilibriumDemandLower`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.equilibriumDemandUpper`: threshold
     functions of the social waiting level `\alpha > 0`.
   - `PaperLib.Optimization.CommonLines.TransitNetwork.existsUnique_equilibriumWaitingLevel`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isEquilibriumLineFlow`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isUserEquilibrium`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.strategyTotalCost_eq_minStrategyCost_mul`.

## Main declarations

* `PaperLib.Optimization.CommonLines.TransitNetwork.min_travelTime_lt_minStrategyCost`
* `PaperLib.Optimization.CommonLines.TransitNetwork.strategyCost_eq_minStrategyCost_iff`
* `PaperLib.Optimization.CommonLines.TransitNetwork.minStrategyCost_eq_iff`
* `PaperLib.Optimization.CommonLines.TransitNetwork.IsEquilibriumLineFlow`
* `PaperLib.Optimization.CommonLines.TransitNetwork.isEquilibriumLineFlow_iff_exists_alpha`
* `PaperLib.Optimization.CommonLines.TransitNetwork.equilibriumWaitingCost`
* `PaperLib.Optimization.CommonLines.TransitNetwork.equilibriumDemandLower`
* `PaperLib.Optimization.CommonLines.TransitNetwork.equilibriumDemandUpper`
* `PaperLib.Optimization.CommonLines.TransitNetwork.existsUnique_equilibriumWaitingLevel`
* `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isEquilibriumLineFlow`
* `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isUserEquilibrium`
* `PaperLib.Optimization.CommonLines.TransitNetwork.strategyTotalCost_eq_minStrategyCost_mul`
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace PaperLib.Optimization.CommonLines

namespace TransitNetwork

section Helpers

private theorem tendsto_sum {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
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

end Helpers

section OptimalStrategies
variable {ι : Type*} (net : TransitNetwork ι)

/-- The minimum expected strategy travel time strictly exceeds the smallest in-vehicle travel
time `\min_i t_i` on any congested network. -/
theorem min_travelTime_lt_minStrategyCost [Fintype ι] [Nonempty ι] (hnet : net.IsCongested)
    {v : ι → ℝ} (hv : net.IsLineFlowInDomain v) :
    Finset.univ.inf' Finset.univ_nonempty net.travelTime < net.minStrategyCost v := by
  obtain ⟨s, hs⟩ := net.exists_strategyCost_eq_min v
  rw [← hs, strategyCost_def]
  set tmin := Finset.univ.inf' Finset.univ_nonempty net.travelTime
  have hfreq_pos : 0 < net.strategyFreqSum v s := net.strategyFreqSum_pos hnet hv s
  have hsum_ge : tmin * net.strategyFreqSum v s ≤
      ∑ i ∈ s.1, net.travelTime i * net.freq i (v i) := by
    rw [strategyFreqSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le net.travelTime (Finset.mem_univ i))
      ((hnet i).pos (hv i)).le
  rw [lt_div_iff₀ hfreq_pos]
  linarith

/-- Adding a line `i ∉ s` strictly decreases expected strategy cost if and only if
`t_i < T_s(v)`. -/
theorem strategyCost_insert_lt_iff [DecidableEq ι] (hnet : net.IsCongested) {v : ι → ℝ}
    (hv : net.IsLineFlowInDomain v) (s : Strategy ι) {i : ι} (hi : i ∉ s.1) :
    net.strategyCost v ⟨insert i s.1, Finset.insert_nonempty i s.1⟩ < net.strategyCost v s ↔
      net.travelTime i < net.strategyCost v s := by
  have hB : 0 < net.strategyFreqSum v s := net.strategyFreqSum_pos hnet hv s
  have hfi : 0 < net.freq i (v i) := (hnet i).pos (hv i)
  let s' : Strategy ι := ⟨insert i s.1, Finset.insert_nonempty i s.1⟩
  have hB' : net.strategyFreqSum v s' = net.freq i (v i) + net.strategyFreqSum v s := by
    simp only [s', strategyFreqSum_def, Finset.sum_insert hi]
  have hnum' : (1 + ∑ j ∈ s'.1, net.travelTime j * net.freq j (v j)) =
      net.travelTime i * net.freq i (v i) +
        (1 + ∑ j ∈ s.1, net.travelTime j * net.freq j (v j)) := by
    simp only [s', Finset.sum_insert hi]
    ring
  rw [strategyCost_def, strategyCost_def, hB', hnum',
    div_lt_div_iff₀ (add_pos hfi hB) hB, lt_div_iff₀ hB]
  constructor <;> intro h <;> nlinarith

/-- Adding a line `i ∉ s` leaves expected strategy cost unchanged if and only if
`t_i = T_s(v)`. -/
theorem strategyCost_insert_eq_iff [DecidableEq ι] (hnet : net.IsCongested) {v : ι → ℝ}
    (hv : net.IsLineFlowInDomain v) (s : Strategy ι) {i : ι} (hi : i ∉ s.1) :
    net.strategyCost v ⟨insert i s.1, Finset.insert_nonempty i s.1⟩ = net.strategyCost v s ↔
      net.travelTime i = net.strategyCost v s := by
  have hB : 0 < net.strategyFreqSum v s := net.strategyFreqSum_pos hnet hv s
  have hfi : 0 < net.freq i (v i) := (hnet i).pos (hv i)
  let s' : Strategy ι := ⟨insert i s.1, Finset.insert_nonempty i s.1⟩
  have hB' : net.strategyFreqSum v s' = net.freq i (v i) + net.strategyFreqSum v s := by
    simp only [s', strategyFreqSum_def, Finset.sum_insert hi]
  have hnum' : (1 + ∑ j ∈ s'.1, net.travelTime j * net.freq j (v j)) =
      net.travelTime i * net.freq i (v i) +
        (1 + ∑ j ∈ s.1, net.travelTime j * net.freq j (v j)) := by
    simp only [s', Finset.sum_insert hi]
    ring
  rw [strategyCost_def, strategyCost_def, hB', hnum',
    div_eq_div_iff (add_pos hfi hB).ne' hB.ne', eq_div_iff hB.ne']
  constructor
  · intro h
    have hmul : (net.travelTime i * net.strategyFreqSum v s -
        (1 + ∑ j ∈ s.1, net.travelTime j * net.freq j (v j))) * net.freq i (v i) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · exact absurd h2 hfi.ne'
  · intro h
    nlinarith

/-- Removing a line `i ∈ s` (leaving a nonempty strategy `s \ {i}`) strictly decreases expected
strategy cost if and only if `T_s(v) < t_i`. -/
theorem strategyCost_erase_lt_iff [DecidableEq ι] (hnet : net.IsCongested) {v : ι → ℝ}
    (hv : net.IsLineFlowInDomain v) (s : Strategy ι) {i : ι} (hi : i ∈ s.1)
    (hne : (s.1.erase i).Nonempty) :
    net.strategyCost v ⟨s.1.erase i, hne⟩ < net.strategyCost v s ↔
      net.strategyCost v s < net.travelTime i := by
  let s' : Strategy ι := ⟨s.1.erase i, hne⟩
  have hni : i ∉ s'.1 := Finset.notMem_erase i s.1
  have hins : (⟨insert i s'.1, Finset.insert_nonempty i s'.1⟩ : Strategy ι) = s := by
    ext j
    simp [s', Finset.insert_erase hi]
  have hB' : 0 < net.strategyFreqSum v s' := net.strategyFreqSum_pos hnet hv s'
  have hfi : 0 < net.freq i (v i) := (hnet i).pos (hv i)
  have hB_eq : net.strategyFreqSum v s = net.freq i (v i) + net.strategyFreqSum v s' := by
    rw [← hins]
    simp only [strategyFreqSum_def, Finset.sum_insert hni]
  have hnum_eq : (1 + ∑ j ∈ s.1, net.travelTime j * net.freq j (v j)) =
      net.travelTime i * net.freq i (v i) +
        (1 + ∑ j ∈ s'.1, net.travelTime j * net.freq j (v j)) := by
    rw [← hins]
    simp only [Finset.sum_insert hni]
    ring
  rw [strategyCost_def, strategyCost_def, hB_eq, hnum_eq,
    div_lt_div_iff₀ hB' (add_pos hfi hB'), div_lt_iff₀ (add_pos hfi hB')]
  constructor <;> intro h <;> nlinarith

/-- **Optimal strategy characterization**: a strategy `s` attains `\widehat{T}(v)` if and only if
it contains all lines with `t_i < \widehat{T}(v)` and no lines with `t_i > \widehat{T}(v)`. -/
theorem strategyCost_eq_minStrategyCost_iff [Fintype ι] [Nonempty ι] (hnet : net.IsCongested)
    {v : ι → ℝ} (hv : net.IsLineFlowInDomain v) (s : Strategy ι) :
    net.strategyCost v s = net.minStrategyCost v ↔
      (∀ i, net.travelTime i < net.minStrategyCost v → i ∈ s.1) ∧
        (∀ i ∈ s.1, net.travelTime i ≤ net.minStrategyCost v) := by
  classical
  constructor
  · intro hs_min
    refine ⟨fun i hlt ↦ ?_, fun i hi ↦ ?_⟩
    · by_contra hni
      rw [← hs_min] at hlt
      have hlt' := (net.strategyCost_insert_lt_iff hnet hv s hni).mpr hlt
      rw [hs_min] at hlt'
      exact not_lt_of_ge (net.minStrategyCost_le v _) hlt'
    · by_contra! hgt
      rw [← hs_min] at hgt
      by_cases hne : (s.1.erase i).Nonempty
      · have hlt' := (net.strategyCost_erase_lt_iff hnet hv s hi hne).mpr hgt
        rw [hs_min] at hlt'
        exact not_lt_of_ge (net.minStrategyCost_le v _) hlt'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hs_eq : s.1 = {i} := by
          ext j
          have hj := Finset.ext_iff.mp hne j
          simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and] at hj
          simp only [Finset.mem_singleton]
          exact ⟨fun hjs ↦ by_contra fun hne' ↦ hj hne' hjs, fun hji ↦ hji ▸ hi⟩
        have hcost_sing : net.strategyCost v s =
            net.travelTime i + (net.freq i (v i))⁻¹ := by
          rw [strategyCost_def, strategyFreqSum_def, hs_eq, Finset.sum_singleton,
            Finset.sum_singleton]
          have hfi_ne : net.freq i (v i) ≠ 0 := ((hnet i).pos (hv i)).ne'
          field_simp [hfi_ne]
          ring
        have hfi_inv : 0 < (net.freq i (v i))⁻¹ := inv_pos.mpr ((hnet i).pos (hv i))
        linarith
  · rintro ⟨hsub, hsup⟩
    obtain ⟨sstar, hsstar_min⟩ := net.exists_strategyCost_eq_min v
    have hstar_bounds :
        (∀ i, net.travelTime i < net.minStrategyCost v → i ∈ sstar.1) ∧
          (∀ i ∈ sstar.1, net.travelTime i ≤ net.minStrategyCost v) := by
      refine ⟨fun i hlt ↦ ?_, fun i hi ↦ ?_⟩
      · by_contra hni
        rw [← hsstar_min] at hlt
        have hlt' := (net.strategyCost_insert_lt_iff hnet hv sstar hni).mpr hlt
        rw [hsstar_min] at hlt'
        exact not_lt_of_ge (net.minStrategyCost_le v _) hlt'
      · by_contra! hgt
        rw [← hsstar_min] at hgt
        by_cases hne : (sstar.1.erase i).Nonempty
        · have hlt' := (net.strategyCost_erase_lt_iff hnet hv sstar hi hne).mpr hgt
          rw [hsstar_min] at hlt'
          exact not_lt_of_ge (net.minStrategyCost_le v _) hlt'
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hs_eq : sstar.1 = {i} := by
            ext j
            have hj := Finset.ext_iff.mp hne j
            simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and] at hj
            simp only [Finset.mem_singleton]
            exact ⟨fun hjs ↦ by_contra fun hne' ↦ hj hne' hjs, fun hji ↦ hji ▸ hi⟩
          have hcost_sing : net.strategyCost v sstar =
              net.travelTime i + (net.freq i (v i))⁻¹ := by
            rw [strategyCost_def, strategyFreqSum_def, hs_eq, Finset.sum_singleton,
              Finset.sum_singleton]
            have hfi_ne : net.freq i (v i) ≠ 0 := ((hnet i).pos (hv i)).ne'
            field_simp [hfi_ne]
            ring
          have hfi_inv : 0 < (net.freq i (v i))⁻¹ := inv_pos.mpr ((hnet i).pos (hv i))
          linarith
    have hadd_eq : ∀ (A B : Finset ι) (hA : A.Nonempty),
        (∀ i ∈ B, net.travelTime i = net.strategyCost v ⟨A, hA⟩) →
        net.strategyCost v ⟨A ∪ B, hA.mono Finset.subset_union_left⟩ =
          net.strategyCost v ⟨A, hA⟩ := by
      intro A B hA hB
      induction B using Finset.induction_on with
      | empty => simp
      | @insert a B ha ih =>
        have hB' : ∀ i ∈ B, net.travelTime i = net.strategyCost v ⟨A, hA⟩ :=
          fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)
        have h_ih := ih hB'
        by_cases haAB : a ∈ A ∪ B
        · have hunion : A ∪ insert a B = A ∪ B := by
            ext j
            simp only [Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro (hjA | rfl | hjB)
              · exact Or.inl hjA
              · exact Finset.mem_union.mp haAB
              · exact Or.inr hjB
            · rintro (hjA | hjB)
              · exact Or.inl hjA
              · exact Or.inr (Or.inr hjB)
          simp only [hunion, h_ih]
        · have hunion : A ∪ insert a B = insert a (A ∪ B) := Finset.union_insert a A B
          have ha_eq : net.travelTime a =
              net.strategyCost v ⟨A ∪ B, hA.mono Finset.subset_union_left⟩ :=
            (hB a (Finset.mem_insert_self a B)).trans h_ih.symm
          have hstep : net.strategyCost v
              ⟨insert a (A ∪ B), Finset.insert_nonempty a (A ∪ B)⟩ =
                net.strategyCost v ⟨A ∪ B, hA.mono Finset.subset_union_left⟩ :=
            (net.strategyCost_insert_eq_iff hnet hv
              ⟨A ∪ B, hA.mono Finset.subset_union_left⟩ haAB).mpr ha_eq
          simpa only [hunion] using hstep.trans h_ih
    let sunion : Strategy ι := ⟨s.1 ∪ sstar.1, s.2.mono Finset.subset_union_left⟩
    have hunion_symm : sunion =
        ⟨sstar.1 ∪ (s.1 \ sstar.1), sstar.2.mono Finset.subset_union_left⟩ := by
      ext j; simp [sunion]; tauto
    have h2 : net.strategyCost v sunion = net.strategyCost v sstar := by
      rw [hunion_symm]
      refine hadd_eq sstar.1 (s.1 \ sstar.1) sstar.2 fun i hi ↦ ?_
      rw [Finset.mem_sdiff] at hi
      have hge : net.minStrategyCost v ≤ net.travelTime i :=
        not_lt.mp fun hlt ↦ hi.2 (hstar_bounds.1 i hlt)
      exact (le_antisymm (hsup i hi.1) hge).trans hsstar_min.symm
    have hdisj : Disjoint s.1 (sstar.1 \ s.1) := disjoint_sdiff_self_right
    have hunion_eq : sunion.1 = s.1 ∪ (sstar.1 \ s.1) := by
      ext j; simp [sunion]
    have hBs_pos : 0 < net.strategyFreqSum v s := net.strategyFreqSum_pos hnet hv s
    have hBu_pos : 0 < net.strategyFreqSum v sunion := net.strategyFreqSum_pos hnet hv sunion
    have hBu_eq : net.strategyFreqSum v sunion =
        net.strategyFreqSum v s + ∑ i ∈ sstar.1 \ s.1, net.freq i (v i) := by
      simp only [strategyFreqSum_def, hunion_eq, Finset.sum_union hdisj]
    have hnum_u : (1 + ∑ j ∈ sunion.1, net.travelTime j * net.freq j (v j)) =
        (1 + ∑ j ∈ s.1, net.travelTime j * net.freq j (v j)) +
          net.minStrategyCost v * ∑ i ∈ sstar.1 \ s.1, net.freq i (v i) := by
      rw [hunion_eq, Finset.sum_union hdisj, Finset.mul_sum]
      have hdiff_sum : ∑ i ∈ sstar.1 \ s.1, net.travelTime i * net.freq i (v i) =
          ∑ i ∈ sstar.1 \ s.1, net.minStrategyCost v * net.freq i (v i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_sdiff] at hi
        have hge : net.minStrategyCost v ≤ net.travelTime i :=
          not_lt.mp fun hlt ↦ hi.2 (hsub i hlt)
        rw [le_antisymm (hstar_bounds.2 i hi.1) hge]
      linarith
    have hu_min : net.strategyCost v sunion = net.minStrategyCost v := h2.trans hsstar_min
    rw [strategyCost_def, div_eq_iff hBu_pos.ne', hnum_u, hBu_eq] at hu_min
    rw [strategyCost_def, div_eq_iff hBs_pos.ne']
    linarith

/-- Fixed-point equation for `\widehat{T}(v)`: `\widehat{T}(v) = \tau` if and only if
`\sum_i \max(0, \tau - t_i) f_i(v_i) = 1`. -/
theorem minStrategyCost_eq_iff [Fintype ι] [Nonempty ι] (hnet : net.IsCongested)
    {v : ι → ℝ} (hv : net.IsLineFlowInDomain v) (τ : ℝ) :
    net.minStrategyCost v = τ ↔
      ∑ i, max 0 (τ - net.travelTime i) * net.freq i (v i) = 1 := by
  classical
  let φ : ℝ → ℝ := fun u ↦ ∑ i, max 0 (u - net.travelTime i) * net.freq i (v i)
  have hφ_at_min : φ (net.minStrategyCost v) = 1 := by
    let s0 : Finset ι := Finset.univ.filter fun i ↦ net.travelTime i < net.minStrategyCost v
    have hs0_ne : s0.Nonempty := by
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
      refine ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ?_⟩⟩
      rw [← hi0]
      exact net.min_travelTime_lt_minStrategyCost hnet hv
    let s : Strategy ι := ⟨s0, hs0_ne⟩
    have hs_cost : net.strategyCost v s = net.minStrategyCost v :=
      (net.strategyCost_eq_minStrategyCost_iff hnet hv s).mpr
        ⟨fun i hlt ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩,
         fun i hi ↦ (Finset.mem_filter.mp hi).2.le⟩
    rw [strategyCost_def, div_eq_iff (net.strategyFreqSum_pos hnet hv s).ne',
      strategyFreqSum_def, Finset.mul_sum] at hs_cost
    have hsum_s0 : ∑ i ∈ s0, (net.minStrategyCost v - net.travelTime i) * net.freq i (v i) = 1 := by
      have hrearr :
          ∑ i ∈ s0, (net.minStrategyCost v - net.travelTime i) * net.freq i (v i) =
            (∑ i ∈ s0, net.minStrategyCost v * net.freq i (v i)) -
              ∑ i ∈ s0, net.travelTime i * net.freq i (v i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [s] at hs_cost
      linarith
    calc
      φ (net.minStrategyCost v) =
          ∑ i ∈ s0, max 0 (net.minStrategyCost v - net.travelTime i) * net.freq i (v i) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hni ↦ ?_
        have hle : net.minStrategyCost v ≤ net.travelTime i :=
          not_lt.mp fun hlt ↦ hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        rw [max_eq_left (sub_nonpos.mpr hle), zero_mul]
      _ = ∑ i ∈ s0, (net.minStrategyCost v - net.travelTime i) * net.freq i (v i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt := (Finset.mem_filter.mp hi).2
        rw [max_eq_right (sub_nonneg.mpr hlt.le)]
      _ = 1 := hsum_s0
  have hφ_strict :
      StrictMonoOn φ (Set.Ici (Finset.univ.inf' Finset.univ_nonempty net.travelTime)) := by
    intro u₁ hu₁ u₂ _ hlt
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
    · exact mul_le_mul_of_nonneg_right (max_le_max_left 0 (sub_le_sub_right hlt.le _))
        ((hnet i).pos (hv i)).le
    · have ht0_le : net.travelTime i0 ≤ u₁ := by
        rw [← hi0]; exact Set.mem_Ici.mp hu₁
      rw [max_eq_right (sub_nonneg.mpr ht0_le), max_eq_right (sub_nonneg.mpr (ht0_le.trans hlt.le))]
      exact mul_lt_mul_of_pos_right (sub_lt_sub_right hlt _) ((hnet i0).pos (hv i0))
  constructor
  · rintro rfl; exact hφ_at_min
  · intro hφτ
    have htmin_lt : Finset.univ.inf' Finset.univ_nonempty net.travelTime < τ := by
      by_contra! hle
      have hφ0 : φ τ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hti : τ ≤ net.travelTime i :=
          hle.trans (Finset.inf'_le net.travelTime (Finset.mem_univ i))
        rw [max_eq_left (sub_nonpos.mpr hti), zero_mul]
      linarith
    have hmin_mem : net.minStrategyCost v ∈
        Set.Ici (Finset.univ.inf' Finset.univ_nonempty net.travelTime) :=
      (net.min_travelTime_lt_minStrategyCost hnet hv).le
    have hτ_mem : τ ∈ Set.Ici (Finset.univ.inf' Finset.univ_nonempty net.travelTime) := htmin_lt.le
    rcases lt_trichotomy (net.minStrategyCost v) τ with h1 | h2 | h3
    · linarith [hφ_strict hmin_mem hτ_mem h1]
    · exact h2
    · linarith [hφ_strict hτ_mem hmin_mem h3]

end OptimalStrategies

/-! ### 2. Cominetti--Correa Equilibrium Line-Flow Characterization -/

section EquilibriumCharacterization
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (net : TransitNetwork ι)

/-- A line-flow vector `v` is an equilibrium line flow for demand `x` if it is induced by some
Wardrop user equilibrium strategy flow `h`. -/
@[expose] def IsEquilibriumLineFlow [Nonempty ι] (x : ℝ) (v : ι → ℝ) : Prop :=
  ∃ h : Strategy ι → ℝ, net.IsUserEquilibrium x h ∧ net.IsInducedFlow h v

/-- Definitional expansion of `IsEquilibriumLineFlow`. -/
theorem isEquilibriumLineFlow_def [Nonempty ι] (x : ℝ) (v : ι → ℝ) :
    net.IsEquilibriumLineFlow x v =
      (∃ h : Strategy ι → ℝ, net.IsUserEquilibrium x h ∧ net.IsInducedFlow h v) := rfl

@[grind =]
theorem isEquilibriumLineFlow_iff [Nonempty ι] (x : ℝ) (v : ι → ℝ) :
    net.IsEquilibriumLineFlow x v ↔
      ∃ h : Strategy ι → ℝ, net.IsUserEquilibrium x h ∧ net.IsInducedFlow h v := Iff.rfl

/-- Every equilibrium line flow is feasible for demand `x`. -/
theorem IsEquilibriumLineFlow.isFeasibleLineFlow [Nonempty ι] (hnet : net.IsCongested)
    {x : ℝ} {v : ι → ℝ} (hv : net.IsEquilibriumLineFlow x v) :
    net.IsFeasibleLineFlow x v := by
  obtain ⟨h, hfeas, hind⟩ := hv
  exact ⟨hind.1, (hind.sum_eq net hnet).trans hfeas.1.2.1⟩

/-- **Cominetti--Correa characterization (`eq:uschar`)**: for positive demand `x`, a line flow `v`
is an equilibrium line flow if and only if `v` is feasible and there exists `\alpha > 0` such that
`v_i = 0` when `t_i > \widehat{T}(v)`, `v_i = w_i(\alpha)` when `t_i < \widehat{T}(v)`, and
`0 \le v_i \le w_i(\alpha)` when `t_i = \widehat{T}(v)`. -/
theorem isEquilibriumLineFlow_iff_exists_alpha [Nonempty ι] (hnet : net.IsCongested)
    {x : ℝ} (hx_pos : 0 < x) (v : ι → ℝ) :
    net.IsEquilibriumLineFlow x v ↔
      net.IsFeasibleLineFlow x v ∧
        ∃ α > 0, ∀ i,
          (net.minStrategyCost v < net.travelTime i → v i = 0) ∧
          (net.travelTime i < net.minStrategyCost v →
            v i = invWaiting (net.freq i) (net.satFlow i) α) ∧
          (net.travelTime i = net.minStrategyCost v →
            v i ≤ invWaiting (net.freq i) (net.satFlow i) α) := by
  constructor
  · intro heq
    have hfeas := heq.isFeasibleLineFlow net hnet
    obtain ⟨h, ⟨⟨hh_nonneg, hh_sum, _⟩, hue⟩, hind⟩ := heq
    have hv_eq_ind : net.inducedFlow h = v := hind.inducedFlow_eq net hnet hh_nonneg
    let α : ℝ := ∑ s : Strategy ι, h s * net.strategyRate v s
    have hα_pos : 0 < α := by
      have hex_s : ∃ s : Strategy ι, 0 < h s := by
        by_contra! hall
        have hle0 : ∑ s : Strategy ι, h s ≤ 0 := Finset.sum_nonpos fun s _ ↦ hall s
        linarith
      obtain ⟨s0, hs0⟩ := hex_s
      have hterm_pos : 0 < h s0 * net.strategyRate v s0 :=
        mul_pos hs0 (net.strategyRate_pos hnet hind.1 s0)
      have hle_sum : h s0 * net.strategyRate v s0 ≤ α :=
        Finset.single_le_sum (fun s _ ↦ mul_nonneg (hh_nonneg s)
          (net.strategyRate_pos hnet hind.1 s).le) (Finset.mem_univ s0)
      linarith
    refine ⟨hfeas, α, hα_pos, fun i ↦ ?_⟩
    have hfi_pos : 0 < net.freq i (v i) := (hnet i).pos (hind.1 i)
    have hratio_eq : v i / net.freq i (v i) =
        ∑ s : Strategy ι, if i ∈ s.1 then h s * net.strategyRate v s else 0 := by
      have hind_i := hind.2 i
      rw [div_eq_iff hfi_pos.ne']
      nth_rw 1 [hind_i]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with his
      · ring
      · simp
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun _ ↦ ?_⟩
    · rw [hind.2 i]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      split_ifs with his
      · by_cases hhs : h s = 0
        · simp [hhs]
        · exfalso
          have hhs_pos : 0 < h s := lt_of_le_of_ne (hh_nonneg s) (Ne.symm hhs)
          have hs_opt : net.strategyCost v s = net.minStrategyCost v := by
            rw [← hv_eq_ind]; exact hue s hhs_pos
          have hbound := ((net.strategyCost_eq_minStrategyCost_iff hnet hind.1 s).mp hs_opt).2 i his
          linarith
      · rfl
    · have hsum_eq_α :
          (∑ s : Strategy ι, if i ∈ s.1 then h s * net.strategyRate v s else 0) = α := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with his
        · rfl
        · by_cases hhs : h s = 0
          · simp [hhs]
          · exfalso
            have hhs_pos : 0 < h s := lt_of_le_of_ne (hh_nonneg s) (Ne.symm hhs)
            have hs_opt : net.strategyCost v s = net.minStrategyCost v := by
              rw [← hv_eq_ind]; exact hue s hhs_pos
            have hmem :=
              ((net.strategyCost_eq_minStrategyCost_iff hnet hind.1 s).mp hs_opt).1 i hlt
            exact his hmem
      have hsw : socialWaiting (net.freq i) (v i) = α := by
        rw [socialWaiting_def, hratio_eq, hsum_eq_α]
      rw [← hsw, invWaiting_socialWaiting (hnet i) (hind.1 i)]
    · have hratio_le : v i / net.freq i (v i) ≤ α := by
        rw [hratio_eq]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hh_nonneg s) (net.strategyRate_pos hnet hind.1 s).le
      have hsw_le : socialWaiting (net.freq i) (v i) ≤ α := hratio_le
      calc
        v i = invWaiting (net.freq i) (net.satFlow i) (socialWaiting (net.freq i) (v i)) :=
          (invWaiting_socialWaiting (hnet i) (hind.1 i)).symm
        _ ≤ invWaiting (net.freq i) (net.satFlow i) α :=
          (strictMonoOn_invWaiting (hnet i)).monotoneOn
            (socialWaiting_nonneg (hnet i) (hind.1 i)) hα_pos.le hsw_le
  · rintro ⟨⟨hv_dom, hv_sum⟩, α, hα_pos, hcases⟩
    obtain ⟨h, hh_nonneg, hind, _, hsupp⟩ :=
      net.exists_isInducedFlow_of_lineFlow hnet hv_dom
    have hh_sum : ∑ s : Strategy ι, h s = x := (hind.sum_eq net hnet).symm.trans hv_sum
    have hv_eq_ind : net.inducedFlow h = v := hind.inducedFlow_eq net hnet hh_nonneg
    refine ⟨h, ⟨⟨hh_nonneg, hh_sum, ⟨v, hind⟩⟩, fun s hhs ↦ ?_⟩, hind⟩
    rw [hv_eq_ind]
    obtain ⟨c, hc_pos, hs_eq⟩ := hsupp s hhs
    have hc_le_α : c ≤ α := by
      obtain ⟨i0, hi0⟩ := s.2
      have hi0_mem : c ≤ v i0 / net.freq i0 (v i0) := by
        rw [hs_eq] at hi0; exact (Finset.mem_filter.mp hi0).2
      have hvi0_le : v i0 ≤ invWaiting (net.freq i0) (net.satFlow i0) α := by
        rcases lt_trichotomy (net.travelTime i0) (net.minStrategyCost v) with h1 | h2 | h3
        · exact ((hcases i0).2.1 h1).le
        · exact (hcases i0).2.2 h2
        · exfalso
          have hv0 : v i0 = 0 := (hcases i0).1 h3
          rw [hv0, zero_div] at hi0_mem
          linarith
      calc
        c ≤ socialWaiting (net.freq i0) (v i0) := hi0_mem
        _ ≤ socialWaiting (net.freq i0) (invWaiting (net.freq i0) (net.satFlow i0) α) :=
          (strictMonoOn_socialWaiting (hnet i0)).monotoneOn (hv_dom i0)
            (invWaiting_mem_domain (hnet i0) hα_pos.le) hvi0_le
        _ = α := socialWaiting_invWaiting (hnet i0) hα_pos.le
    refine (net.strategyCost_eq_minStrategyCost_iff hnet hv_dom s).mpr
      ⟨fun i hlt ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hs_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have hvi_eq : v i = invWaiting (net.freq i) (net.satFlow i) α := (hcases i).2.1 hlt
      calc
        c ≤ α := hc_le_α
        _ = socialWaiting (net.freq i) (invWaiting (net.freq i) (net.satFlow i) α) :=
          (socialWaiting_invWaiting (hnet i) hα_pos.le).symm
        _ = v i / net.freq i (v i) := by rw [← hvi_eq, socialWaiting_def]
    · rw [hs_eq] at hi
      have hci : c ≤ v i / net.freq i (v i) := (Finset.mem_filter.mp hi).2
      by_contra! hgt
      have hv0 : v i = 0 := (hcases i).1 hgt
      rw [hv0, zero_div] at hci
      linarith

end EquilibriumCharacterization

/-! ### 3. Equilibrium Waiting Level and Existence -/

section EquilibriumExistence
variable {ι : Type*} [Fintype ι] (net : TransitNetwork ι)

/-- Minimum strategy travel time `\widehat{T}(w(\alpha))` evaluated along the inverse social
waiting curve `w(\alpha) = (w_i(\alpha))_i`. -/
@[expose] noncomputable def equilibriumWaitingCost [Nonempty ι] (α : ℝ) : ℝ :=
  net.minStrategyCost (fun i ↦ invWaiting (net.freq i) (net.satFlow i) α)

/-- Definitional expansion of `equilibriumWaitingCost`. -/
theorem equilibriumWaitingCost_def [Nonempty ι] (α : ℝ) :
    net.equilibriumWaitingCost α =
      net.minStrategyCost (fun i ↦ invWaiting (net.freq i) (net.satFlow i) α) := rfl

/-- Along `w(\alpha)`, `\min_i t_i < \widehat{T}(w(\alpha))` for all `\alpha \ge 0`. -/
theorem min_travelTime_lt_equilibriumWaitingCost [Nonempty ι] (hnet : net.IsCongested)
    {α : ℝ} (hα : 0 ≤ α) :
    Finset.univ.inf' Finset.univ_nonempty net.travelTime < net.equilibriumWaitingCost α :=
  net.min_travelTime_lt_minStrategyCost hnet
    (fun i ↦ invWaiting_mem_domain (hnet i) hα)

/-- Fixed-point characterization `\widehat{T}(w(\alpha)) = \tau \iff
\sum_i \max(0, \tau - t_i) f_i(w_i(\alpha)) = 1`. -/
theorem equilibriumWaitingCost_eq_iff [Nonempty ι] (hnet : net.IsCongested)
    {α : ℝ} (hα : 0 ≤ α) (τ : ℝ) :
    net.equilibriumWaitingCost α = τ ↔
      ∑ i, max 0 (τ - net.travelTime i) *
        net.freq i (invWaiting (net.freq i) (net.satFlow i) α) = 1 :=
  net.minStrategyCost_eq_iff hnet (fun i ↦ invWaiting_mem_domain (hnet i) hα) τ

/-- Strict monotonicity of `equilibriumWaitingCost` on `[0, ∞)`: larger waiting cost `\alpha`
induces lower frequencies `f_i(w_i(\alpha))` and hence strictly higher minimum expected travel
time `\widehat{T}(w(\alpha))`. -/
theorem strictMonoOn_equilibriumWaitingCost [Nonempty ι] (hnet : net.IsCongested) :
    StrictMonoOn net.equilibriumWaitingCost (Set.Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  set τ₁ := net.equilibriumWaitingCost α₁
  set τ₂ := net.equilibriumWaitingCost α₂
  have h1 : ∑ i, max 0 (τ₁ - net.travelTime i) *
      net.freq i (invWaiting (net.freq i) (net.satFlow i) α₁) = 1 :=
    (net.equilibriumWaitingCost_eq_iff hnet hα₁ τ₁).mp rfl
  have h2 : ∑ i, max 0 (τ₂ - net.travelTime i) *
      net.freq i (invWaiting (net.freq i) (net.satFlow i) α₂) = 1 :=
    (net.equilibriumWaitingCost_eq_iff hnet hα₂ τ₂).mp rfl
  by_contra! hle
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
  have ht0_lt : net.travelTime i0 < τ₁ := by
    rw [← hi0]; exact net.min_travelTime_lt_equilibriumWaitingCost hnet hα₁
  have hsum_lt :
      ∑ i, max 0 (τ₂ - net.travelTime i) *
        net.freq i (invWaiting (net.freq i) (net.satFlow i) α₂) <
      ∑ i, max 0 (τ₁ - net.travelTime i) *
        net.freq i (invWaiting (net.freq i) (net.satFlow i) α₁) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
    · have hf_le : net.freq i (invWaiting (net.freq i) (net.satFlow i) α₂) ≤
          net.freq i (invWaiting (net.freq i) (net.satFlow i) α₁) :=
        (hnet i).strictAntiOn.antitoneOn
          (invWaiting_mem_domain (hnet i) hα₁)
          (invWaiting_mem_domain (hnet i) hα₂)
          ((strictMonoOn_invWaiting (hnet i)).monotoneOn hα₁ hα₂ hlt.le)
      exact mul_le_mul (max_le_max_left 0 (sub_le_sub_right hle _)) hf_le
        ((hnet i).pos (invWaiting_mem_domain (hnet i) hα₂)).le
        (le_max_left 0 _)
    · have hf_lt : net.freq i0 (invWaiting (net.freq i0) (net.satFlow i0) α₂) <
          net.freq i0 (invWaiting (net.freq i0) (net.satFlow i0) α₁) :=
        (hnet i0).strictAntiOn
          (invWaiting_mem_domain (hnet i0) hα₁)
          (invWaiting_mem_domain (hnet i0) hα₂)
          (strictMonoOn_invWaiting (hnet i0) hα₁ hα₂ hlt)
      have hmax_pos : 0 < max 0 (τ₁ - net.travelTime i0) :=
        lt_max_of_lt_right (sub_pos.mpr ht0_lt)
      exact mul_lt_mul_of_nonneg_of_pos' (max_le_max_left 0 (sub_le_sub_right hle _))
        hf_lt ((hnet i0).pos (invWaiting_mem_domain (hnet i0) hα₂)).le hmax_pos
  linarith

/-- Continuity of `equilibriumWaitingCost` on `[0, ∞)`. -/
theorem continuousOn_equilibriumWaitingCost [Nonempty ι] (hnet : net.IsCongested) :
    ContinuousOn net.equilibriumWaitingCost (Set.Ici 0) := by
  intro α₀ hα₀
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  set τ₀ := net.equilibriumWaitingCost α₀
  have htmin_lt : Finset.univ.inf' Finset.univ_nonempty net.travelTime < τ₀ :=
    net.min_travelTime_lt_equilibriumWaitingCost hnet hα₀
  let ε' := min ε ((τ₀ - Finset.univ.inf' Finset.univ_nonempty net.travelTime) / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hlo_gt : Finset.univ.inf' Finset.univ_nonempty net.travelTime < τ₀ - ε' := by
    have : ε' ≤ (τ₀ - Finset.univ.inf' Finset.univ_nonempty net.travelTime) / 2 := min_le_right _ _
    linarith
  let g : ℝ → ℝ → ℝ := fun τ α ↦
    ∑ i, max 0 (τ - net.travelTime i) *
      net.freq i (invWaiting (net.freq i) (net.satFlow i) α)
  have hg_cont : ∀ τ : ℝ, ContinuousOn (g τ) (Set.Ici 0) := by
    intro τ α hα
    refine tendsto_sum fun i _ ↦ ?_
    have hw_cont := (continuousOn_invWaiting (hnet i)).continuousWithinAt hα
    have hf_cont := ((hnet i).continuousOn.continuousWithinAt
      (invWaiting_mem_domain (hnet i) hα)).comp hw_cont
      (fun u hu ↦ invWaiting_mem_domain (hnet i) hu)
    exact tendsto_const_nhds.mul hf_cont
  have hg_lo_lt : g (τ₀ - ε') α₀ < 1 := by
    have h0 : g τ₀ α₀ = 1 := (net.equilibriumWaitingCost_eq_iff hnet hα₀ τ₀).mp rfl
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
    have ht0_lt : net.travelTime i0 < τ₀ - ε' := by rw [← hi0]; exact hlo_gt
    have hlt_sum : g (τ₀ - ε') α₀ < g τ₀ α₀ := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · exact mul_le_mul_of_nonneg_right
          (max_le_max_left 0 (sub_le_sub_right (by linarith) _))
          ((hnet i).pos (invWaiting_mem_domain (hnet i) hα₀)).le
      · rw [max_eq_right (sub_nonneg.mpr ht0_lt.le),
          max_eq_right (sub_nonneg.mpr (by linarith))]
        exact mul_lt_mul_of_pos_right (by linarith)
          ((hnet i0).pos (invWaiting_mem_domain (hnet i0) hα₀))
    linarith
  have hg_hi_gt : 1 < g (τ₀ + ε') α₀ := by
    have h0 : g τ₀ α₀ = 1 := (net.equilibriumWaitingCost_eq_iff hnet hα₀ τ₀).mp rfl
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
    have ht0_lt : net.travelTime i0 < τ₀ := by rw [← hi0]; exact htmin_lt
    have hlt_sum : g τ₀ α₀ < g (τ₀ + ε') α₀ := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · exact mul_le_mul_of_nonneg_right
          (max_le_max_left 0 (sub_le_sub_right (by linarith) _))
          ((hnet i).pos (invWaiting_mem_domain (hnet i) hα₀)).le
      · rw [max_eq_right (sub_nonneg.mpr ht0_lt.le),
          max_eq_right (sub_nonneg.mpr (by linarith))]
        exact mul_lt_mul_of_pos_right (by linarith)
          ((hnet i0).pos (invWaiting_mem_domain (hnet i0) hα₀))
    linarith
  have hev_lo : ∀ᶠ α in 𝓝[Set.Ici 0] α₀, g (τ₀ - ε') α < 1 :=
    (tendsto_order.mp (hg_cont (τ₀ - ε') α₀ hα₀)).2 1 hg_lo_lt
  have hev_hi : ∀ᶠ α in 𝓝[Set.Ici 0] α₀, 1 < g (τ₀ + ε') α :=
    (tendsto_order.mp (hg_cont (τ₀ + ε') α₀ hα₀)).1 1 hg_hi_gt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hev_lo.and hev_hi))
  refine ⟨δ, hδ_pos, fun α hα hdist ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hδ_ball hdist hα
  have h1 : τ₀ - ε' < net.equilibriumWaitingCost α := by
    by_contra! hle
    have hge : 1 ≤ g (τ₀ - ε') α := by
      rw [← (net.equilibriumWaitingCost_eq_iff hnet hα (net.equilibriumWaitingCost α)).mp rfl]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (max_le_max_left 0 (sub_le_sub_right hle _))
          ((hnet i).pos (invWaiting_mem_domain (hnet i) hα)).le
    linarith
  have h2 : net.equilibriumWaitingCost α < τ₀ + ε' := by
    by_contra! hge
    have hle : g (τ₀ + ε') α ≤ 1 := by
      rw [← (net.equilibriumWaitingCost_eq_iff hnet hα (net.equilibriumWaitingCost α)).mp rfl]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (max_le_max_left 0 (sub_le_sub_right hge _))
          ((hnet i).pos (invWaiting_mem_domain (hnet i) hα)).le
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Saturation limit: `\widehat{T}(w(\alpha)) \to +\infty` as `\alpha \to \infty`. -/
theorem tendsto_equilibriumWaitingCost_atTop [Nonempty ι] (hnet : net.IsCongested) :
    Filter.Tendsto net.equilibriumWaitingCost Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun M ↦ ?_
  let M' := max M (Finset.univ.inf' Finset.univ_nonempty net.travelTime + 1)
  have hf_zero : ∀ i : ι, Filter.Tendsto
      (fun α ↦ net.freq i (invWaiting (net.freq i) (net.satFlow i) α)) Filter.atTop (𝓝 0) := by
    intro i
    have hfi := hnet i
    have hw_lim := tendsto_invWaiting_atTop hfi
    have hf_tz := hfi.tendstoZero
    revert hw_lim hf_tz hfi
    cases net.satFlow i with
    | top =>
      intro _ hw_lim hf_tz
      exact (tendstoZeroAtCap_top _ |>.mp hf_tz).comp hw_lim
    | coe b =>
      intro _ hw_lim hf_tz
      exact (tendstoZeroAtCap_coe _ _ |>.mp hf_tz).comp hw_lim
  have hsum_lim : Filter.Tendsto
      (fun α ↦ ∑ i, max 0 (M' - net.travelTime i) *
        net.freq i (invWaiting (net.freq i) (net.satFlow i) α)) Filter.atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ : ι, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_sum fun i _ ↦ ?_
    simpa using tendsto_const_nhds.mul (hf_zero i)
  have hev := (tendsto_order.mp hsum_lim).2 1 zero_lt_one
  filter_upwards [hev, Filter.eventually_ge_atTop (0 : ℝ)] with α hlt hα
  have hle_M' : M ≤ M' := le_max_left _ _
  suffices hM'_lt : M' < net.equilibriumWaitingCost α from hle_M'.trans hM'_lt.le
  by_contra! hle
  have h1 : 1 ≤ ∑ i, max 0 (M' - net.travelTime i) *
      net.freq i (invWaiting (net.freq i) (net.satFlow i) α) := by
    rw [← (net.equilibriumWaitingCost_eq_iff hnet hα (net.equilibriumWaitingCost α)).mp rfl]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (max_le_max_left 0 (sub_le_sub_right hle _))
        ((hnet i).pos (invWaiting_mem_domain (hnet i) hα)).le
  linarith

/-- Lower cumulative equilibrium demand
`l^w(\alpha) = \sum_{t_i < \widehat{T}(w(\alpha))} w_i(\alpha)`. -/
noncomputable def equilibriumDemandLower [Nonempty ι] (α : ℝ) : ℝ :=
  ∑ i, if net.travelTime i < net.equilibriumWaitingCost α then
    invWaiting (net.freq i) (net.satFlow i) α
  else 0

/-- Definitional expansion of `equilibriumDemandLower`. -/
theorem equilibriumDemandLower_def [Nonempty ι] (α : ℝ) :
    net.equilibriumDemandLower α =
      ∑ i, if net.travelTime i < net.equilibriumWaitingCost α then
        invWaiting (net.freq i) (net.satFlow i) α
      else 0 := by
  unfold equilibriumDemandLower
  rfl

/-- Upper cumulative equilibrium demand
`u^w(\alpha) = \sum_{t_i \le \widehat{T}(w(\alpha))} w_i(\alpha)`. -/
noncomputable def equilibriumDemandUpper [Nonempty ι] (α : ℝ) : ℝ :=
  ∑ i, if net.travelTime i ≤ net.equilibriumWaitingCost α then
    invWaiting (net.freq i) (net.satFlow i) α
  else 0

/-- Definitional expansion of `equilibriumDemandUpper`. -/
theorem equilibriumDemandUpper_def [Nonempty ι] (α : ℝ) :
    net.equilibriumDemandUpper α =
      ∑ i, if net.travelTime i ≤ net.equilibriumWaitingCost α then
        invWaiting (net.freq i) (net.satFlow i) α
      else 0 := by
  unfold equilibriumDemandUpper
  rfl

/-- `equilibriumDemandLower α ≤ equilibriumDemandUpper α` for all `α ≥ 0`. -/
theorem equilibriumDemandLower_le_upper [Nonempty ι] (hnet : net.IsCongested)
    {α : ℝ} (hα : 0 ≤ α) :
    net.equilibriumDemandLower α ≤ net.equilibriumDemandUpper α := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.le h2
  · exact (invWaiting_mem_domain (hnet i) hα).1
  · exact le_rfl

/-- Strict separation `equilibriumDemandUpper α₁ < equilibriumDemandLower α₂` for `0 ≤ α₁ < α₂`. -/
theorem equilibriumDemandUpper_lt_lower [Nonempty ι] (hnet : net.IsCongested)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hlt : α₁ < α₂) :
    net.equilibriumDemandUpper α₁ < net.equilibriumDemandLower α₂ := by
  have hα₂ : 0 ≤ α₂ := hα₁.trans hlt.le
  have hT_lt : net.equilibriumWaitingCost α₁ < net.equilibriumWaitingCost α₂ :=
    strictMonoOn_equilibriumWaitingCost net hnet hα₁ hα₂ hlt
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.travelTime
  have ht0_le : net.travelTime i0 ≤ net.equilibriumWaitingCost α₁ := by
    rw [← hi0]; exact (net.min_travelTime_lt_equilibriumWaitingCost hnet hα₁).le
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
  · split_ifs with h1 h2
    · exact (strictMonoOn_invWaiting (hnet i) hα₁ hα₂ hlt).le
    · exact absurd (lt_of_le_of_lt h1 hT_lt) h2
    · exact (invWaiting_mem_domain (hnet i) hα₂).1
    · exact le_rfl
  · have h2 : net.travelTime i0 < net.equilibriumWaitingCost α₂ := lt_of_le_of_lt ht0_le hT_lt
    simp only [ht0_le, h2, ↓reduceIte]
    exact strictMonoOn_invWaiting (hnet i0) hα₁ hα₂ hlt

/-- Zero-limit `u^w(\alpha) \to 0` as `\alpha \to 0^+`. -/
theorem tendsto_equilibriumDemandUpper_zero [Nonempty ι] (hnet : net.IsCongested) :
    Filter.Tendsto net.equilibriumDemandUpper (𝓝[>] 0) (𝓝 0) := by
  have h_lim : ∀ i ∈ (Finset.univ : Finset ι),
      Filter.Tendsto (invWaiting (net.freq i) (net.satFlow i))
        (𝓝[>] (0 : ℝ)) (𝓝 (invWaiting (net.freq i) (net.satFlow i) 0)) := by
    intro i _
    have hc : Filter.Tendsto (invWaiting (net.freq i) (net.satFlow i))
        (𝓝[Set.Ici 0] 0) (𝓝 (invWaiting (net.freq i) (net.satFlow i) 0)) :=
      ((continuousOn_invWaiting (hnet i)).continuousWithinAt (Set.mem_Ici.mpr le_rfl)).tendsto
    exact hc.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
  have hsum_zero : Filter.Tendsto
      (fun α ↦ ∑ i, invWaiting (net.freq i) (net.satFlow i) α) (𝓝[>] 0) (𝓝 0) := by
    have hsum_raw : Filter.Tendsto
        (fun α ↦ ∑ i, invWaiting (net.freq i) (net.satFlow i) α)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : ι, invWaiting (net.freq i) (net.satFlow i) 0)) :=
      tendsto_sum h_lim
    simpa [invWaiting_zero] using hsum_raw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact (invWaiting_mem_domain (hnet i) hα.le).1
      · exact le_rfl
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact (invWaiting_mem_domain (hnet i) hα.le).1

/-- Saturation exhaustion: for every target demand `b < \sum_i \bar{v}_i`,
`b < l^w(\alpha)` for all sufficiently large `\alpha`. -/
theorem eventually_lt_equilibriumDemandLower [Nonempty ι] (hnet : net.IsCongested)
    {b : ℝ} (hb : (b : WithTop ℝ) < net.totalSatFlow) :
    ∀ᶠ α in Filter.atTop, b < net.equilibriumDemandLower α := by
  classical
  let tmax := Finset.univ.sup' Finset.univ_nonempty net.travelTime
  have hev_gt : ∀ᶠ α in Filter.atTop, tmax < net.equilibriumWaitingCost α :=
    (Filter.tendsto_atTop.mp (net.tendsto_equilibriumWaitingCost_atTop hnet)) (tmax + 1) |>.mono
      fun α hα ↦ by linarith
  by_cases hex_top : ∃ i0 : ι, net.satFlow i0 = ⊤
  · obtain ⟨i0, hi0⟩ := hex_top
    have hfi0 := hnet i0
    have hw_lim := tendsto_invWaiting_atTop hfi0
    revert hw_lim hfi0
    rw [hi0]
    intro _ hw_lim
    have hev_i0 := (Filter.tendsto_atTop.mp hw_lim) (max b 0 + 1)
    filter_upwards [hev_gt, hev_i0, Filter.eventually_ge_atTop (0 : ℝ)] with α hα_t hα_w hα0
    have hsum_eq : net.equilibriumDemandLower α =
        ∑ i, invWaiting (net.freq i) (net.satFlow i) α := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hti : net.travelTime i < net.equilibriumWaitingCost α :=
        lt_of_le_of_lt (Finset.le_sup' net.travelTime (Finset.mem_univ i)) hα_t
      simp [hti]
    have hle_sum : invWaiting (net.freq i0) ⊤ α ≤ ∑ i, invWaiting (net.freq i) (net.satFlow i) α :=
      by
        have hterm : invWaiting (net.freq i0) (net.satFlow i0) α ≤
            ∑ i, invWaiting (net.freq i) (net.satFlow i) α :=
          Finset.single_le_sum (fun i _ ↦ (invWaiting_mem_domain (hnet i) hα0).1)
            (Finset.mem_univ i0)
        rwa [hi0] at hterm
    have hmax : b ≤ max b 0 := le_max_left _ _
    linarith
  · push Not at hex_top
    let cap : ι → ℝ := fun i ↦ Classical.choose (WithTop.ne_top_iff_exists.mp (hex_top i))
    have hcap_eq : ∀ i, (cap i : WithTop ℝ) = net.satFlow i := fun i ↦
      Classical.choose_spec (WithTop.ne_top_iff_exists.mp (hex_top i))
    have hb_lt_sum : b < ∑ i, cap i := by
      have htot : net.totalSatFlow = ((∑ i, cap i : ℝ) : WithTop ℝ) := by
        rw [totalSatFlow_def, WithTop.coe_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hcap_eq i).symm
      rw [htot] at hb
      exact WithTop.coe_lt_coe.mp hb
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    let δ := (∑ i, cap i - b) / (Fintype.card ι : ℝ)
    have hδ_pos : 0 < δ := div_pos (by linarith) hcard_pos
    have hev_each : ∀ i : ι, ∀ᶠ α in Filter.atTop,
        cap i - δ < invWaiting (net.freq i) (net.satFlow i) α := by
      intro i
      have hfi := hnet i
      have hw_lim := tendsto_invWaiting_atTop hfi
      revert hw_lim hfi
      rw [← hcap_eq i]
      intro _ hw_lim
      exact (tendsto_order.mp (hw_lim.mono_right nhdsWithin_le_nhds)).1 (cap i - δ) (by linarith)
    have hev_all : ∀ᶠ α in Filter.atTop,
        ∀ i ∈ (Finset.univ : Finset ι), cap i - δ < invWaiting (net.freq i) (net.satFlow i) α := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
      | @insert a S _ ih =>
        filter_upwards [hev_each a, ih] with α ha hS i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · exact ha
        · exact hS i hiS
    filter_upwards [hev_gt, hev_all] with α hα_t hα_all
    have hsum_eq : net.equilibriumDemandLower α =
        ∑ i, invWaiting (net.freq i) (net.satFlow i) α := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hti : net.travelTime i < net.equilibriumWaitingCost α :=
        lt_of_le_of_lt (Finset.le_sup' net.travelTime (Finset.mem_univ i)) hα_t
      simp [hti]
    rw [hsum_eq]
    have hlt_s := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hα_all
    have hsum_sub : ∑ i : ι, (cap i - δ) = b := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [δ]
      rw [mul_div_cancel₀ _ hcard_pos.ne']
      ring
    linarith

/-- **Existence and uniqueness of the Wardrop equilibrium waiting level**: for every demand
`x ∈ (0, \sum_i \bar{v}_i)`, there exists a unique `\alpha_x^w > 0` such that
`x ∈ [l^w(\alpha_x^w), u^w(\alpha_x^w)]`. -/
theorem existsUnique_equilibriumWaitingLevel [Nonempty ι] (hnet : net.IsCongested)
    {x : ℝ} (hx_pos : 0 < x) (hx_cap : (x : WithTop ℝ) < net.totalSatFlow) :
    ∃! α > 0, net.equilibriumDemandLower α ≤ x ∧ x ≤ net.equilibriumDemandUpper α := by
  let S : Set ℝ := {α | 0 < α ∧ net.equilibriumDemandUpper α < x}
  have hS_ne : S.Nonempty := by
    have hev := (tendsto_order.mp (net.tendsto_equilibriumDemandUpper_zero hnet)).2 x hx_pos
    obtain ⟨α, hlt, hα_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨α, hα_pos, hlt⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨M, hM⟩ :=
      Filter.eventually_atTop.mp (net.eventually_lt_equilibriumDemandLower hnet hx_cap)
    refine ⟨max M 1, fun α hα ↦ ?_⟩
    by_contra! hgt
    have hM_le : M ≤ α := le_trans (le_max_left M 1) hgt.le
    have hlt2 : x < net.equilibriumDemandLower α := hM α hM_le
    have hle3 : net.equilibriumDemandLower α ≤ net.equilibriumDemandUpper α :=
      net.equilibriumDemandLower_le_upper hnet hα.1.le
    linarith [hα.2]
  let αx := sSup S
  have hαx_pos : 0 < αx := by
    obtain ⟨α₀, hα₀⟩ := hS_ne
    exact lt_of_lt_of_le hα₀.1 (le_csSup hS_bdd hα₀)
  have hcont_T : ContinuousAt net.equilibriumWaitingCost αx :=
    (net.continuousOn_equilibriumWaitingCost hnet).continuousAt (Ici_mem_nhds hαx_pos)
  have hlow_le : net.equilibriumDemandLower αx ≤ x := by
    have hleft_lim : Filter.Tendsto net.equilibriumDemandUpper (𝓝[<] αx)
        (𝓝 (net.equilibriumDemandLower αx)) := by
      refine tendsto_sum fun i _ ↦ ?_
      have hw_lim : Filter.Tendsto (invWaiting (net.freq i) (net.satFlow i)) (𝓝[<] αx)
          (𝓝 (invWaiting (net.freq i) (net.satFlow i) αx)) :=
        ((continuousOn_invWaiting (hnet i)).continuousAt (Ici_mem_nhds hαx_pos)).tendsto.mono_left
          nhdsWithin_le_nhds
      rcases lt_trichotomy (net.travelTime i) (net.equilibriumWaitingCost αx) with hlt | heq | hgt
      · simp only [hlt, ↓reduceIte]
        have hev_lt : ∀ᶠ α in 𝓝[<] αx, net.travelTime i < net.equilibriumWaitingCost α :=
          ((tendsto_order.mp (hcont_T.tendsto.mono_left nhdsWithin_le_nhds)).1
            (net.travelTime i) hlt)
        refine Filter.Tendsto.congr' ?_ hw_lim
        filter_upwards [hev_lt] with α hα_lt
        simp [hα_lt.le]
      · have hnot_lt : ¬ (net.travelTime i < net.equilibriumWaitingCost αx) := by linarith
        simp only [hnot_lt, ↓reduceIte]
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [Ioo_mem_nhdsLT hαx_pos] with α hα_Ioo
        have hT_lt : net.equilibriumWaitingCost α < net.equilibriumWaitingCost αx :=
          strictMonoOn_equilibriumWaitingCost net hnet hα_Ioo.1.le hαx_pos.le hα_Ioo.2
        have hnot_le : ¬ (net.travelTime i ≤ net.equilibriumWaitingCost α) := by linarith
        simp [hnot_le]
      · have hnot_lt : ¬ (net.travelTime i < net.equilibriumWaitingCost αx) := by linarith
        simp only [hnot_lt, ↓reduceIte]
        have hev_gt : ∀ᶠ α in 𝓝[<] αx, net.equilibriumWaitingCost α < net.travelTime i :=
          ((tendsto_order.mp (hcont_T.tendsto.mono_left nhdsWithin_le_nhds)).2
            (net.travelTime i) hgt)
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hev_gt] with α hα_gt
        simp [not_le_of_gt hα_gt]
    refine le_of_tendsto hleft_lim ?_
    filter_upwards [Ioo_mem_nhdsLT hαx_pos] with α hα_Ioo
    obtain ⟨β, hβS, hαβ⟩ := exists_lt_of_lt_csSup hS_ne hα_Ioo.2
    have hlt_u : net.equilibriumDemandUpper α < net.equilibriumDemandUpper β :=
      lt_of_lt_of_le (net.equilibriumDemandUpper_lt_lower hnet hα_Ioo.1.le hαβ)
        (net.equilibriumDemandLower_le_upper hnet hβS.1.le)
    exact (lt_trans hlt_u hβS.2).le
  have hle_high : x ≤ net.equilibriumDemandUpper αx := by
    have hright_lim : Filter.Tendsto net.equilibriumDemandUpper (𝓝[>] αx)
        (𝓝 (net.equilibriumDemandUpper αx)) := by
      refine tendsto_sum fun i _ ↦ ?_
      have hw_lim : Filter.Tendsto (invWaiting (net.freq i) (net.satFlow i)) (𝓝[>] αx)
          (𝓝 (invWaiting (net.freq i) (net.satFlow i) αx)) :=
        ((continuousOn_invWaiting (hnet i)).continuousAt (Ici_mem_nhds hαx_pos)).tendsto.mono_left
          nhdsWithin_le_nhds
      by_cases hle : net.travelTime i ≤ net.equilibriumWaitingCost αx
      · simp only [hle, ↓reduceIte]
        refine Filter.Tendsto.congr' ?_ hw_lim
        filter_upwards [self_mem_nhdsWithin] with α (hα_gt : αx < α)
        have hT_gt : net.equilibriumWaitingCost αx < net.equilibriumWaitingCost α :=
          strictMonoOn_equilibriumWaitingCost net hnet hαx_pos.le (hαx_pos.le.trans hα_gt.le) hα_gt
        simp [hle.trans hT_gt.le]
      · simp only [hle, ↓reduceIte]
        push Not at hle
        have hev_gt : ∀ᶠ α in 𝓝[>] αx, net.equilibriumWaitingCost α < net.travelTime i :=
          ((tendsto_order.mp (hcont_T.tendsto.mono_left nhdsWithin_le_nhds)).2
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
  · have hsep := net.equilibriumDemandUpper_lt_lower hnet hα'_pos.le h1
    linarith
  · exact h2
  · have hsep := net.equilibriumDemandUpper_lt_lower hnet hαx_pos.le h3
    linarith

/-- **Existence of a Wardrop equilibrium line flow**: for every demand `x ∈ (0, \sum_i \bar{v}_i)`,
there exists a feasible line flow `v` satisfying the Cominetti--Correa equilibrium conditions. -/
theorem exists_isEquilibriumLineFlow [DecidableEq ι] [Nonempty ι] (hnet : net.IsCongested)
    {x : ℝ} (hx_pos : 0 < x) (hx_cap : (x : WithTop ℝ) < net.totalSatFlow) :
    ∃ v : ι → ℝ, net.IsEquilibriumLineFlow x v := by
  obtain ⟨α, ⟨hα_pos, hlow, hhigh⟩, _⟩ :=
    net.existsUnique_equilibriumWaitingLevel hnet hx_pos hx_cap
  let L := net.equilibriumDemandLower α
  let U := net.equilibriumDemandUpper α
  let τ := net.equilibriumWaitingCost α
  let w : ι → ℝ := fun i ↦ invWaiting (net.freq i) (net.satFlow i) α
  have hUL_diff : U - L = ∑ i, if net.travelTime i = τ then w i else 0 := by
    dsimp only [U, L, equilibriumDemandUpper, equilibriumDemandLower, τ, w]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (net.travelTime i) (net.equilibriumWaitingCost α) with h1 | h2 | h3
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
    if net.travelTime i < τ then w i
    else if net.travelTime i = τ then θ * w i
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
      dsimp only [v, L, equilibriumDemandLower, τ, w]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases lt_trichotomy (net.travelTime i) (net.equilibriumWaitingCost α) with h1 | h2 | h3
      · simp [h1, ne_of_lt h1]
      · simp [h2]
      · simp [not_lt_of_gt h3, h3.ne']
    rw [hsplit]
    dsimp only [θ]
    split_ifs with heq
    · linarith
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm heq))]
      ring
  have hT_eq : net.minStrategyCost v = τ := by
    rw [net.minStrategyCost_eq_iff hnet hv_dom τ]
    have h1 := (net.equilibriumWaitingCost_eq_iff hnet hα_pos.le τ).mp rfl
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : net.travelTime i < τ
    · have hvi : v i = w i := by simp [v, hlt]
      rw [hvi]
    · have hle : τ - net.travelTime i ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
      rw [max_eq_left hle, zero_mul, zero_mul]
  refine ⟨v, (net.isEquilibriumLineFlow_iff_exists_alpha hnet hx_pos v).mpr
    ⟨⟨hv_dom, hv_sum⟩, α, hα_pos, fun i ↦ ?_⟩⟩
  rw [hT_eq]
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · simp [v, not_lt_of_gt hgt, hgt.ne']
  · simp [v, hlt, w]
  · simp only [v, lt_irrefl, ↓reduceIte, heq]
    exact mul_le_of_le_one_left (invWaiting_mem_domain (hnet i) hα_pos.le).1 hθ_le_one

/-- **Existence of a Wardrop user equilibrium strategy flow**: for every demand
`x ∈ (0, \sum_i \bar{v}_i)`, there exists a user equilibrium strategy flow `h`. -/
theorem exists_isUserEquilibrium [DecidableEq ι] [Nonempty ι] (hnet : net.IsCongested)
    {x : ℝ} (hx_pos : 0 < x) (hx_cap : (x : WithTop ℝ) < net.totalSatFlow) :
    ∃ h : Strategy ι → ℝ, net.IsUserEquilibrium x h := by
  obtain ⟨v, h, hue, _⟩ := net.exists_isEquilibriumLineFlow hnet hx_pos hx_cap
  exact ⟨h, hue⟩

/-- **Equilibrium social cost identity (`eq:social_cost_equilibrium`)**: for any Wardrop user
equilibrium strategy flow `h` with total demand `x`,
`WSC = \sum_s h_s T_s(v(h)) = \widehat{T}(v(h)) \cdot x`. -/
theorem strategyTotalCost_eq_minStrategyCost_mul [DecidableEq ι] [Nonempty ι] {x : ℝ}
    {h : Strategy ι → ℝ} (hue : net.IsUserEquilibrium x h) :
    net.strategyTotalCost h = net.minStrategyCost (net.inducedFlow h) * x := by
  calc
    net.strategyTotalCost h =
        ∑ s : Strategy ι, h s * net.minStrategyCost (net.inducedFlow h) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hhs : h s = 0
      · simp [hhs]
      · have hpos : 0 < h s := lt_of_le_of_ne (hue.1.1 s) (Ne.symm hhs)
        rw [hue.2 s hpos]
    _ = (∑ s : Strategy ι, h s) * net.minStrategyCost (net.inducedFlow h) := by
      rw [Finset.sum_mul]
    _ = net.minStrategyCost (net.inducedFlow h) * x := by
      rw [hue.1.2.1, mul_comm]

end EquilibriumExistence

end TransitNetwork

end PaperLib.Optimization.CommonLines
