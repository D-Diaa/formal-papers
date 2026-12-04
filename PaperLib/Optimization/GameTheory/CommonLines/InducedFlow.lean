/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.CommonLines.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Induced Line Flows and Nested Strategy Lifting in Common-Lines Transit Networks

This module establishes the Cominetti--Correa uniqueness, Hall-capacity existence characterization,
and nested upper-level strategy lifting for single-OD congested common-lines transit networks:

1. **Induced-flow uniqueness**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.IsInducedFlow.unique`: at most one
     domain-feasible line flow `v` is induced by a given nonnegative strategy flow `h`.
   - `PaperLib.Optimization.CommonLines.TransitNetwork.IsInducedFlow.inducedFlow_eq`:
     `net.inducedFlow h = v` whenever `v` is induced by `h`.
2. **Nested strategy lifting (`\Phi(v)` attainment)**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isInducedFlow_of_lineFlow`: given
     any domain-feasible line flow `v`, explicit construction of a nonnegative strategy flow `h`
     supported on nested upper level sets `{i | c_r ≤ v i / f_i(v_i)}` that induces `v` and
     attains `\sum_s h_s \tau_s(v) = \max_i (v_i / f_i(v_i))`.
3. **Hall-capacity existence characterization**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isInducedFlow_of_hasHallCapacity`
     and `PaperLib.Optimization.CommonLines.TransitNetwork.existsUnique_isInducedFlow_iff`:
     existence and uniqueness of the induced line flow `v(h)` if and only if `h` satisfies
     `HasHallCapacity`.

## Main declarations

* `PaperLib.Optimization.CommonLines.TransitNetwork.IsInducedFlow.unique`
* `PaperLib.Optimization.CommonLines.TransitNetwork.IsInducedFlow.inducedFlow_eq`
* `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isInducedFlow_of_lineFlow`
* `PaperLib.Optimization.CommonLines.TransitNetwork.exists_isInducedFlow_of_hasHallCapacity`
* `PaperLib.Optimization.CommonLines.TransitNetwork.existsUnique_isInducedFlow_iff`
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace PaperLib.Optimization.CommonLines

namespace TransitNetwork

section Helpers

private theorem continuousOn_sum {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ}
    [TopologicalSpace α] {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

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

section InducedFlowTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (net : TransitNetwork ι)

/-- **Induced-flow uniqueness (Cominetti--Correa)**: on a congested network, any nonnegative
strategy flow `h` induces at most one domain-feasible line flow `v`. -/
theorem IsInducedFlow.unique (hnet : net.IsCongested) {h : Strategy ι → ℝ} (hh : ∀ s, 0 ≤ h s)
    {v v' : ι → ℝ} (hv : net.IsInducedFlow h v) (hv' : net.IsInducedFlow h v') :
    v = v' := by
  suffices hle : ∀ u u', net.IsInducedFlow h u → net.IsInducedFlow h u' → ∀ i, u i ≤ u' i from
    funext fun i ↦ le_antisymm (hle v v' hv hv' i) (hle v' v hv' hv i)
  clear v v' hv hv'
  intro u u' hu hu'
  by_contra! hnot
  let Iplus : Finset ι := Finset.univ.filter fun i ↦ u' i < u i
  have hIplus_ne : Iplus.Nonempty := by
    obtain ⟨i, hi⟩ := hnot
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hdiff_pos : 0 < ∑ i ∈ Iplus, (u i - u' i) :=
    Finset.sum_pos (fun i hi ↦ sub_pos.mpr (Finset.mem_filter.mp hi).2) hIplus_ne
  have hsum_le : ∑ i ∈ Iplus, u i ≤ ∑ i ∈ Iplus, u' i := by
    have hs : ∀ s : Strategy ι,
        ∑ i ∈ Iplus, (if i ∈ s.1 then h s * (net.freq i (u i) * net.strategyRate u s) else 0) ≤
          ∑ i ∈ Iplus,
            (if i ∈ s.1 then h s * (net.freq i (u' i) * net.strategyRate u' s) else 0) := by
      intro s
      have hterm_rewrite : ∀ (w : ι → ℝ),
          ∑ i ∈ Iplus,
            (if i ∈ s.1 then h s * (net.freq i (w i) * net.strategyRate w s) else 0) =
            h s * ((∑ i ∈ s.1 ∩ Iplus, net.freq i (w i)) * net.strategyRate w s) := by
        intro w
        rw [← Finset.sum_filter]
        have heq_flt : Finset.filter (fun i ↦ i ∈ s.1) Iplus = s.1 ∩ Iplus := by
          ext i; simp [and_comm]
        rw [heq_flt, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hterm_rewrite u, hterm_rewrite u']
      refine mul_le_mul_of_nonneg_left ?_ (hh s)
      by_cases hsI : (s.1 ∩ Iplus).Nonempty
      · let A := ∑ i ∈ s.1 ∩ Iplus, net.freq i (u i)
        let A' := ∑ i ∈ s.1 ∩ Iplus, net.freq i (u' i)
        let B := ∑ i ∈ s.1 \ Iplus, net.freq i (u i)
        let B' := ∑ i ∈ s.1 \ Iplus, net.freq i (u' i)
        have hA_lt : A < A' := Finset.sum_lt_sum_of_nonempty hsI fun i hi ↦
          (hnet i).strictAntiOn (hu'.1 i) (hu.1 i)
            (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
        have hB_le : B' ≤ B := Finset.sum_le_sum fun i hi ↦ by
          have hi_not : i ∉ Iplus := (Finset.mem_sdiff.mp hi).2
          have hle : u i ≤ u' i := not_lt.mp fun hlt ↦
            hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
          exact (hnet i).strictAntiOn.antitoneOn (hu.1 i) (hu'.1 i) hle
        have hsplit : ∀ w : ι → ℝ,
            net.strategyFreqSum w s =
              (∑ i ∈ s.1 ∩ Iplus, net.freq i (w i)) +
                ∑ i ∈ s.1 \ Iplus, net.freq i (w i) := by
          intro w
          rw [strategyFreqSum_def,
            ← Finset.sum_filter_add_sum_filter_not s.1 (· ∈ Iplus) (fun i ↦ net.freq i (w i))]
          have hinter_eq : s.1.filter (· ∈ Iplus) = s.1 ∩ Iplus := by
            ext i; simp
          have hsdiff_eq : s.1.filter (· ∉ Iplus) = s.1 \ Iplus := by
            ext i; simp
          rw [hinter_eq, hsdiff_eq]
        have hFu : net.strategyFreqSum u s = A + B := hsplit u
        have hFu' : net.strategyFreqSum u' s = A' + B' := hsplit u'
        have hFu_pos : 0 < net.strategyFreqSum u s := net.strategyFreqSum_pos hnet hu.1 s
        have hFu'_pos : 0 < net.strategyFreqSum u' s := net.strategyFreqSum_pos hnet hu'.1 s
        have hA_pos : 0 < A := Finset.sum_pos (fun i _ ↦ (hnet i).pos (hu.1 i)) hsI
        have hB'_nonneg : 0 ≤ B' := Finset.sum_nonneg fun i _ ↦ ((hnet i).pos (hu'.1 i)).le
        rw [strategyRate_def, strategyRate_def, ← div_eq_mul_inv, ← div_eq_mul_inv]
        rw [div_le_div_iff₀ hFu_pos hFu'_pos, hFu, hFu']
        nlinarith [hA_lt, hB_le, hA_pos, hB'_nonneg]
      · rw [Finset.not_nonempty_iff_eq_empty] at hsI
        simp [hsI]
    calc
      ∑ i ∈ Iplus, u i = ∑ i ∈ Iplus, ∑ s : Strategy ι,
          (if i ∈ s.1 then h s * (net.freq i (u i) * net.strategyRate u s) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ hu.2 i
      _ = ∑ s : Strategy ι, ∑ i ∈ Iplus,
          (if i ∈ s.1 then h s * (net.freq i (u i) * net.strategyRate u s) else 0) :=
            Finset.sum_comm
      _ ≤ ∑ s : Strategy ι, ∑ i ∈ Iplus,
          (if i ∈ s.1 then h s * (net.freq i (u' i) * net.strategyRate u' s) else 0) :=
            Finset.sum_le_sum fun s _ ↦ hs s
      _ = ∑ i ∈ Iplus, ∑ s : Strategy ι,
          (if i ∈ s.1 then h s * (net.freq i (u' i) * net.strategyRate u' s) else 0) :=
            Finset.sum_comm
      _ = ∑ i ∈ Iplus, u' i := Finset.sum_congr rfl fun i _ ↦ (hu'.2 i).symm
  linarith [Finset.sum_sub_distrib (s := Iplus) (f := u) (g := u')]

/-- If `v` is induced by `h`, then `net.inducedFlow h = v`. -/
theorem IsInducedFlow.inducedFlow_eq (hnet : net.IsCongested) {h : Strategy ι → ℝ}
    (hh : ∀ s, 0 ≤ h s) {v : ι → ℝ} (hv : net.IsInducedFlow h v) :
    net.inducedFlow h = v :=
  IsInducedFlow.unique net hnet hh (net.isInducedFlow_inducedFlow ⟨v, hv⟩) hv

/-- Nested strategy lifting: every domain-feasible line flow `v` (for `[Nonempty ι]`) is induced
by an explicit nonnegative strategy flow `h` supported on nested upper level sets of
`a_i = v_i / f_i(v_i)` such that `\sum_s h_s \tau_s(v) = \max_i (v_i / f_i(v_i))`. -/
theorem exists_isInducedFlow_of_lineFlow [Nonempty ι] (hnet : net.IsCongested)
    {v : ι → ℝ} (hv : net.IsLineFlowInDomain v) :
    ∃ h : Strategy ι → ℝ,
      (∀ s, 0 ≤ h s) ∧
      net.IsInducedFlow h v ∧
      (∑ s : Strategy ι, h s * net.strategyRate v s = net.lineSocialWaitingCost v) ∧
      (∀ s, 0 < h s →
        ∃ c : ℝ, 0 < c ∧ s.1 = Finset.univ.filter fun i ↦ c ≤ v i / net.freq i (v i)) := by
  classical
  let a : ι → ℝ := fun i ↦ v i / net.freq i (v i)
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ div_nonneg (hv i).1 ((hnet i).pos (hv i)).le
  let levels : Finset ℝ := (Finset.image a Finset.univ).filter (0 < ·)
  let prevLevel : ℝ → ℝ := fun c ↦
    if hc : 0 < c then
      (((insert (0 : ℝ) levels).filter (· < c)) : Finset ℝ).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hc⟩⟩
    else 0
  have hprev_lt : ∀ {c : ℝ}, 0 < c → prevLevel c < c := fun {c} hc ↦ by
    simp only [prevLevel, hc, ↓reduceDIte]
    exact (Finset.mem_filter.mp
      (Finset.max'_mem ((insert (0 : ℝ) levels).filter (· < c)) _)).2
  let levelSet : ℝ → Finset ι := fun c ↦ Finset.univ.filter fun i ↦ c ≤ a i
  have hlevelSet_ne : ∀ {c : ℝ}, c ∈ levels → (levelSet c).Nonempty := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  have hlevelSet_inj : Set.InjOn levelSet (levels : Set ℝ) := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₁).1
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₂).1
    have h1 : i₁ ∈ levelSet (a i₂) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have h2 : i₂ ∈ levelSet (a i₁) :=
      heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    exact le_antisymm (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let h : Strategy ι → ℝ := fun s ↦
    if hs : ∃ c ∈ levels, s.1 = levelSet c then
      (Classical.choose hs - prevLevel (Classical.choose hs)) * net.strategyFreqSum v s
    else 0
  have hh_nonneg : ∀ s, 0 ≤ h s := by
    intro s
    by_cases hs : ∃ c ∈ levels, s.1 = levelSet c
    · simp only [h, hs, ↓reduceDIte]
      have hc_pos : 0 < Classical.choose hs :=
        (Finset.mem_filter.mp (Classical.choose_spec hs).1).2
      exact mul_nonneg (sub_nonneg.mpr (hprev_lt hc_pos).le)
        (net.strategyFreqSum_pos hnet hv s).le
    · simp [h, hs]
  have hsum_telescoping : ∀ b : ℝ, b = 0 ∨ b ∈ levels →
      ∑ c ∈ levels.filter (· ≤ b), (c - prevLevel c) = b := by
    have hcard : ∀ k : ℕ, ∀ b : ℝ, (b = 0 ∨ b ∈ levels) →
        (levels.filter (· ≤ b)).card = k →
        ∑ c ∈ levels.filter (· ≤ b), (c - prevLevel c) = b := by
      intro k
      induction k with
      | zero =>
        intro b hb hk
        rw [Finset.card_eq_zero] at hk
        rcases hb with rfl | hb_mem
        · rw [hk, Finset.sum_empty]
        · have hmem_empty : b ∈ levels.filter (· ≤ b) :=
            Finset.mem_filter.mpr ⟨hb_mem, le_rfl⟩
          rw [hk] at hmem_empty
          simp at hmem_empty
      | succ k ih =>
        intro b hb hk
        have hbnz : b ≠ 0 := by
          rintro rfl
          have he : levels.filter (· ≤ (0 : ℝ)) = ∅ := by
            rw [Finset.filter_eq_empty_iff (s := levels)]
            intro c hc
            exact not_le_of_gt (Finset.mem_filter.mp hc).2
          rw [he, Finset.card_empty] at hk
          omega
        have hb_mem : b ∈ levels := hb.resolve_left hbnz
        have hb_pos : 0 < b := (Finset.mem_filter.mp hb_mem).2
        let p := prevLevel b
        have hp_in : p ∈ (insert (0 : ℝ) levels).filter (· < b) := by
          simp only [p, prevLevel, hb_pos, ↓reduceDIte]
          exact Finset.max'_mem ((insert (0 : ℝ) levels).filter (· < b)) _
        have hp_mem : p ∈ insert (0 : ℝ) levels := (Finset.mem_filter.mp hp_in).1
        have hp_or : p = 0 ∨ p ∈ levels := Finset.mem_insert.mp hp_mem
        have hp_lt : p < b := hprev_lt hb_pos
        have hsplit : levels.filter (· ≤ b) = insert b (levels.filter (· ≤ p)) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hc_mem, hcb⟩
            rcases eq_or_lt_of_le hcb with rfl | hlt
            · exact Or.inl rfl
            · refine Or.inr ⟨hc_mem, ?_⟩
              have hc_in : c ∈ (insert (0 : ℝ) levels).filter (· < b) :=
                Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hc_mem, hlt⟩
              dsimp only [p]
              simpa only [prevLevel, hb_pos, ↓reduceDIte] using Finset.le_max' _ _ hc_in
          · rintro (rfl | ⟨hc_mem, hcp⟩)
            · exact ⟨hb_mem, le_rfl⟩
            · exact ⟨hc_mem, (hcp.trans_lt hp_lt).le⟩
        have hb_notin : b ∉ levels.filter (· ≤ p) := by
          intro hmem
          exact not_le_of_gt hp_lt (Finset.mem_filter.mp hmem).2
        rw [hsplit, Finset.card_insert_of_notMem hb_notin] at hk
        have hcard_p : (levels.filter (· ≤ p)).card = k := by omega
        rw [hsplit, Finset.sum_insert hb_notin, ih p hp_or hcard_p]
        ring
    exact fun b hb ↦ hcard _ b hb rfl
  have hhr_val : ∀ {s : Strategy ι},
      h s * net.strategyRate v s =
        if hs : ∃ c ∈ levels, s.1 = levelSet c then
          Classical.choose hs - prevLevel (Classical.choose hs)
        else 0 := by
    intro s
    by_cases hs : ∃ c ∈ levels, s.1 = levelSet c
    · simp only [h, hs, ↓reduceDIte]
      rw [mul_assoc, strategyRate_def, mul_inv_cancel₀
        (ne_of_gt (net.strategyFreqSum_pos hnet hv s)), mul_one]
    · simp [h, hs]
  have hsum_levels : ∀ (P : Strategy ι → Prop) [DecidablePred P],
      (∀ c₁ ∈ levels, ∀ c₂ ∈ levels, levelSet c₁ = levelSet c₂ → c₁ = c₂) →
      ∑ s : Strategy ι, (if P s then h s * net.strategyRate v s else 0) =
        ∑ c ∈ levels,
          if hc : c ∈ levels then
            if P ⟨levelSet c, hlevelSet_ne hc⟩ then c - prevLevel c else 0
          else 0 := by
    intro P _ hinj
    have h1 :
        ∑ s : Strategy ι, (if P s then h s * net.strategyRate v s else 0) =
          ∑ s ∈ Finset.univ.filter (fun s : Strategy ι ↦ ∃ c ∈ levels, s.1 = levelSet c),
            if P s then h s * net.strategyRate v s else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro s _ hnot
      rw [Finset.mem_filter] at hnot
      have hns : ¬ ∃ c ∈ levels, s.1 = levelSet c := fun hx ↦ hnot ⟨Finset.mem_univ s, hx⟩
      simp [h, hns]
    rw [h1]
    refine Finset.sum_bij
      (fun (s : Strategy ι) (hs : s ∈ Finset.univ.filter (fun s : Strategy ι ↦
        ∃ c ∈ levels, s.1 = levelSet c)) ↦
        Classical.choose (Finset.mem_filter.mp hs).2)
      ?_ ?_ ?_ ?_
    · intro s hs
      exact (Classical.choose_spec (Finset.mem_filter.mp hs).2).1
    · intro s₁ hs₁ s₂ hs₂ heq
      have hsp₁ := (Classical.choose_spec (Finset.mem_filter.mp hs₁).2).2
      have hsp₂ := (Classical.choose_spec (Finset.mem_filter.mp hs₂).2).2
      ext
      simp only [Finset.ext_iff] at *
      rw [hsp₁, heq, ← hsp₂]
    · intro c hc
      let s0 : Strategy ι := ⟨levelSet c, hlevelSet_ne hc⟩
      have hs0 : s0 ∈ Finset.univ.filter (fun s : Strategy ι ↦ ∃ c' ∈ levels, s.1 = levelSet c') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hc, rfl⟩⟩
      refine ⟨s0, hs0, ?_⟩
      have hspec := Classical.choose_spec (Finset.mem_filter.mp hs0).2
      exact hinj _ hspec.1 _ hc hspec.2.symm
    · intro s hs
      have hspec := Classical.choose_spec (Finset.mem_filter.mp hs).2
      have hcs : Classical.choose (Finset.mem_filter.mp hs).2 ∈ levels := hspec.1
      have hs_eq : (⟨levelSet (Classical.choose (Finset.mem_filter.mp hs).2),
          hlevelSet_ne hcs⟩ : Strategy ι) = s := by
        ext i; exact (Finset.ext_iff.mp hspec.2 i).symm
      simp only [hcs, ↓reduceDIte, hs_eq, hhr_val, (Finset.mem_filter.mp hs).2]
  have hsum_eq_a : ∀ i : ι,
      ∑ s : Strategy ι, (if i ∈ s.1 then h s * net.strategyRate v s else 0) = a i := by
    intro i
    rw [hsum_levels (fun s : Strategy ι ↦ i ∈ s.1) hlevelSet_inj]
    have hrewrite :
        ∑ c ∈ levels, (if hc : c ∈ levels then
            if i ∈ (⟨levelSet c, hlevelSet_ne hc⟩ : Strategy ι).1 then c - prevLevel c else 0
          else 0) =
          ∑ c ∈ levels.filter (· ≤ a i), (c - prevLevel c) := by
      calc
        ∑ c ∈ levels, (if hc : c ∈ levels then
            if i ∈ (⟨levelSet c, hlevelSet_ne hc⟩ : Strategy ι).1 then c - prevLevel c else 0
          else 0)
          = ∑ c ∈ levels, (if c ≤ a i then c - prevLevel c else 0) := by
              refine Finset.sum_congr rfl fun c hc ↦ ?_
              simp [hc, levelSet]
        _ = ∑ c ∈ levels.filter (· ≤ a i), (c - prevLevel c) := by
              rw [← Finset.sum_filter]
    rw [hrewrite]
    by_cases hai : a i = 0
    · rw [hai, hsum_telescoping 0 (Or.inl rfl)]
    · have hai_mem : a i ∈ levels :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
          lt_of_le_of_ne (ha_nonneg i) (Ne.symm hai)⟩
      exact hsum_telescoping (a i) (Or.inr hai_mem)
  have hind : net.IsInducedFlow h v := by
    refine ⟨hv, fun i ↦ ?_⟩
    have hfi_pos : 0 < net.freq i (v i) := (hnet i).pos (hv i)
    have hsum_i := hsum_eq_a i
    have hmul := congrArg (· * net.freq i (v i)) hsum_i
    rw [Finset.sum_mul] at hmul
    have hleft :
        ∑ s : Strategy ι,
            (if i ∈ s.1 then h s * net.strategyRate v s else 0) * net.freq i (v i) =
          ∑ s : Strategy ι,
            if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring
    have hright : a i * net.freq i (v i) = v i := by
      dsimp only [a]
      exact div_mul_cancel₀ _ hfi_pos.ne'
    rw [hleft, hright] at hmul
    exact hmul.symm
  have hcost : ∑ s : Strategy ι, h s * net.strategyRate v s = net.lineSocialWaitingCost v := by
    have htriv :
        ∑ s : Strategy ι, h s * net.strategyRate v s =
          ∑ s : Strategy ι, (if True then h s * net.strategyRate v s else 0) := by
      simp
    rw [htriv, hsum_levels (fun _ : Strategy ι ↦ True) hlevelSet_inj]
    have hrewrite :
        ∑ c ∈ levels, (if _ : c ∈ levels then
            if True then c - prevLevel c else 0
          else 0) =
          ∑ c ∈ levels, (c - prevLevel c) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_all only [↓reduceDIte, ↓reduceIte]
    rw [hrewrite]
    have hmax_mem_le :
        net.lineSocialWaitingCost v = Finset.univ.sup' Finset.univ_nonempty a :=
      lineSocialWaitingCost_def net v
    rw [hmax_mem_le]
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
    have ha_le : ∀ c ∈ levels, c ≤ a i0 := by
      intro c hc
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
      rw [← hi0]
      exact Finset.le_sup' a (Finset.mem_univ j)
    have hflt_eq : levels.filter (· ≤ a i0) = levels :=
      Finset.filter_true_of_mem ha_le
    rw [← hflt_eq, hi0]
    by_cases hai0 : a i0 = 0
    · exact hsum_telescoping (a i0) (Or.inl hai0)
    · exact hsum_telescoping (a i0) (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i0, Finset.mem_univ i0, rfl⟩,
          lt_of_le_of_ne (ha_nonneg i0) (Ne.symm hai0)⟩))
  refine ⟨h, hh_nonneg, hind, hcost, fun s hs_pos ↦ ?_⟩
  by_cases hs : ∃ c ∈ levels, s.1 = levelSet c
  · obtain ⟨c, hc, hsc⟩ := hs
    exact ⟨c, (Finset.mem_filter.mp hc).2, hsc⟩
  · have hz : h s = 0 := by simp [h, hs]
    exact absurd hs_pos (not_lt_of_ge hz.le)

/-- **Induced-flow existence (Cominetti--Correa)**: on a congested network, if a nonnegative
strategy flow `h` satisfies `HasHallCapacity`, then there exists a unique domain-feasible line flow
`v` induced by `h`. Constructed as the monotone limit of coordinatewise fixed-point iterations
starting at `0`. -/
theorem exists_isInducedFlow_of_hasHallCapacity (hnet : net.IsCongested) {h : Strategy ι → ℝ}
    (hh : ∀ s, 0 ≤ h s) (hhall : net.HasHallCapacity h) :
    ∃ v, net.IsInducedFlow h v := by
  by_cases hI : IsEmpty ι
  · exact ⟨0, fun i ↦ (hI.false i).elim, fun i ↦ (hI.false i).elim⟩
  rw [not_isEmpty_iff] at hI
  let coordRHS : ι → (ι → ℝ) → ℝ → ℝ := fun i v z ↦
    ∑ s : Strategy ι,
      if i ∈ s.1 then
        h s * (net.freq i z / (net.freq i z + ∑ j ∈ s.1.erase i, net.freq j (v j)))
      else 0
  have hcoord_cont : ∀ i (v : ι → ℝ), net.IsLineFlowInDomain v →
      ContinuousOn (coordRHS i v) {z | IsDomainVal (net.satFlow i) z} := by
    intro i v hv
    refine continuousOn_sum fun s _ ↦ ?_
    split_ifs with his
    · refine continuousOn_const.mul ((hnet i).continuousOn.div ?_ fun z hz ↦ ?_)
      · exact (hnet i).continuousOn.add continuousOn_const
      · have h1 : 0 < net.freq i z := (hnet i).pos hz
        have h2 : 0 ≤ ∑ j ∈ s.1.erase i, net.freq j (v j) :=
          Finset.sum_nonneg fun j _ ↦ ((hnet j).pos (hv j)).le
        exact (add_pos_of_pos_of_nonneg h1 h2).ne'
    · exact continuousOn_const
  have hcoord_anti : ∀ i (v : ι → ℝ), net.IsLineFlowInDomain v →
      AntitoneOn (coordRHS i v) {z | IsDomainVal (net.satFlow i) z} := by
    intro i v hv z₁ hz₁ z₂ hz₂ hle
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs with his
    · refine mul_le_mul_of_nonneg_left ?_ (hh s)
      let c := ∑ j ∈ s.1.erase i, net.freq j (v j)
      have hc : 0 ≤ c := Finset.sum_nonneg fun j _ ↦ ((hnet j).pos (hv j)).le
      have hf1 : 0 < net.freq i z₁ := (hnet i).pos hz₁
      have hf2 : 0 < net.freq i z₂ := (hnet i).pos hz₂
      have hfreq : net.freq i z₂ ≤ net.freq i z₁ :=
        (hnet i).strictAntiOn.antitoneOn hz₁ hz₂ hle
      rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hf2 hc) (add_pos_of_pos_of_nonneg hf1 hc)]
      nlinarith
    · exact le_rfl
  have hcoord_le_sum : ∀ i (v : ι → ℝ), net.IsLineFlowInDomain v →
      ∀ z, IsDomainVal (net.satFlow i) z → coordRHS i v z ≤ ∑ s : Strategy ι, h s := by
    intro i v hv z hz
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs with his
    · have h1 : 0 < net.freq i z := (hnet i).pos hz
      have h2 : 0 ≤ ∑ j ∈ s.1.erase i, net.freq j (v j) :=
        Finset.sum_nonneg fun j _ ↦ ((hnet j).pos (hv j)).le
      have hdiv : net.freq i z / (net.freq i z + ∑ j ∈ s.1.erase i, net.freq j (v j)) ≤ 1 :=
        div_le_one_of_le₀ (le_add_of_nonneg_right h2) (add_pos_of_pos_of_nonneg h1 h2).le
      exact mul_le_of_le_one_right (hh s) hdiv
    · exact hh s
  have hex_coord : ∀ i (v : ι → ℝ), net.IsLineFlowInDomain v →
      ∃! z : ℝ, IsDomainVal (net.satFlow i) z ∧ z = coordRHS i v z := by
    intro i v hv
    let gap : ℝ → ℝ := fun z ↦ z - coordRHS i v z
    have hgap_cont : ContinuousOn gap {z | IsDomainVal (net.satFlow i) z} :=
      continuousOn_id.sub (hcoord_cont i v hv)
    have hgap_smono : StrictMonoOn gap {z | IsDomainVal (net.satFlow i) z} := by
      intro z₁ hz₁ z₂ hz₂ hlt
      have hanti := hcoord_anti i v hv hz₁ hz₂ hlt.le
      dsimp only [gap]
      linarith
    have hgap0 : gap 0 ≤ 0 := by
      have h0 : 0 ≤ coordRHS i v 0 := by
        refine Finset.sum_nonneg fun s _ ↦ ?_
        split_ifs with his
        · have h1 : 0 < net.freq i 0 := (hnet i).pos (isDomainVal_zero (hnet i).satFlow_pos)
          have h2 : 0 ≤ ∑ j ∈ s.1.erase i, net.freq j (v j) :=
            Finset.sum_nonneg fun j _ ↦ ((hnet j).pos (hv j)).le
          exact mul_nonneg (hh s) (div_nonneg h1.le (add_pos_of_pos_of_nonneg h1 h2).le)
        · exact le_rfl
      dsimp only [gap]; exact sub_nonpos.mpr h0
    have h_ex_top : ∃ u : ℝ, IsDomainVal (net.satFlow i) u ∧ 0 ≤ gap u := by
      cases hcap : net.satFlow i with
      | top =>
        let B := ∑ s : Strategy ι, h s
        have hB : 0 ≤ B := Finset.sum_nonneg fun s _ ↦ hh s
        have hu_dom : IsDomainVal (net.satFlow i) B := by
          rw [hcap]; exact ⟨hB, WithTop.coe_lt_top B⟩
        refine ⟨B, hcap ▸ hu_dom, ?_⟩
        exact sub_nonneg.mpr (hcoord_le_sum i v hv B hu_dom)
      | coe b =>
        have hb_pos : 0 < b := WithTop.coe_pos.mp (hcap ▸ (hnet i).satFlow_pos)
        have h_lim_RHS :
            Filter.Tendsto (coordRHS i v) (𝓝[<] b) (𝓝 (h (Strategy.singleton i))) := by
          have hterm : ∀ s : Strategy ι,
              Filter.Tendsto (fun z ↦ if i ∈ s.1 then
                h s * (net.freq i z / (net.freq i z + ∑ j ∈ s.1.erase i, net.freq j (v j)))
                else 0) (𝓝[<] b) (𝓝 (if s = Strategy.singleton i then h s else 0)) := by
            intro s
            by_cases his : i ∈ s.1
            · by_cases hs_sing : s = Strategy.singleton i
              · subst hs_sing
                have herase : (Strategy.singleton i).1.erase i = ∅ := by simp
                simp only [his, ↓reduceIte, herase, Finset.sum_empty, add_zero]
                have hev : ∀ᶠ z in 𝓝[<] b,
                    h (Strategy.singleton i) =
                      h (Strategy.singleton i) * (net.freq i z / net.freq i z) := by
                  filter_upwards [Ioo_mem_nhdsLT hb_pos] with z hz
                  have hz_dom : IsDomainVal (net.satFlow i) z := by
                    rw [hcap]; exact ⟨hz.1.le, WithTop.coe_lt_coe.mpr hz.2⟩
                  rw [div_self ((hnet i).pos hz_dom).ne', mul_one]
                exact tendsto_const_nhds.congr' hev
              · simp only [his, hs_sing, ↓reduceIte]
                have herase_ne : (s.1.erase i).Nonempty := by
                  rcases Finset.eq_empty_or_nonempty (s.1.erase i) with he | hne
                  · exfalso; apply hs_sing
                    ext j
                    simp only [Strategy.singleton_val, Finset.mem_singleton]
                    constructor
                    · intro hj
                      by_contra hji
                      have hj_er : j ∈ s.1.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
                      rw [he] at hj_er; simp at hj_er
                    · rintro rfl; exact his
                  · exact hne
                have hc_pos : 0 < ∑ j ∈ s.1.erase i, net.freq j (v j) :=
                  Finset.sum_pos (fun j _ ↦ (hnet j).pos (hv j)) herase_ne
                have hf_zero : Filter.Tendsto (net.freq i) (𝓝[<] b) (𝓝 0) := by
                  have ht := (hnet i).tendstoZero
                  rw [hcap] at ht
                  simpa using ht
                have hdiv : Filter.Tendsto
                    (fun z ↦
                      h s * (net.freq i z / (net.freq i z + ∑ j ∈ s.1.erase i, net.freq j (v j))))
                    (𝓝[<] b) (𝓝 (h s * (0 / (0 + ∑ j ∈ s.1.erase i, net.freq j (v j))))) :=
                  tendsto_const_nhds.mul
                    (hf_zero.div (hf_zero.add tendsto_const_nhds) (by linarith))
                simpa using hdiv
            · have hs_not_sing : s ≠ Strategy.singleton i := fun heq ↦
                his (heq ▸ Finset.mem_singleton_self i)
              simp only [his, hs_not_sing, ↓reduceIte]
              exact tendsto_const_nhds
          have hsum_t := tendsto_sum fun s (_ : s ∈ Finset.univ) ↦ hterm s
          have hsing_val :
              ∑ s : Strategy ι, (if s = Strategy.singleton i then h s else 0) =
                h (Strategy.singleton i) := by
            simp [Finset.sum_ite_eq']
          rw [hsing_val] at hsum_t
          exact hsum_t
        have hhall_i := hhall {i} (Finset.singleton_nonempty i)
        have hh_sing_lt : h (Strategy.singleton i) < b := by
          have hsub :
              (∑ s : Strategy ι, if s.1 ⊆ ({i} : Finset ι) then h s else 0) =
                h (Strategy.singleton i) := by
            have heq_if : ∀ s : Strategy ι,
                (if s.1 ⊆ ({i} : Finset ι) then h s else 0) =
                  if s = Strategy.singleton i then h s else 0 := by
              intro s
              have hiff : s.1 ⊆ ({i} : Finset ι) ↔ s = Strategy.singleton i := by
                constructor
                · intro hsub
                  obtain ⟨j, hj⟩ := s.2
                  have hji : j = i := Finset.mem_singleton.mp (hsub hj)
                  subst hji
                  ext k
                  exact ⟨fun hk ↦ hsub hk, fun hk ↦ (Finset.mem_singleton.mp hk) ▸ hj⟩
                · rintro rfl; simp
              simp [hiff]
            simp only [heq_if, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsub] at hhall_i
          simpa [hcap, WithTop.coe_lt_coe] using hhall_i
        have hgap_lim : Filter.Tendsto gap (𝓝[<] b) (𝓝 (b - h (Strategy.singleton i))) :=
          tendsto_id.mono_left nhdsWithin_le_nhds |>.sub h_lim_RHS
        have hgap_pos : 0 < b - h (Strategy.singleton i) := sub_pos.mpr hh_sing_lt
        have hev := ((tendsto_order.mp hgap_lim).1 0 hgap_pos).and (Ioo_mem_nhdsLT hb_pos)
        obtain ⟨u, hu_pos, hu_Ioo⟩ := hev.exists
        have hu_dom : IsDomainVal (net.satFlow i) u := by
          rw [hcap]; exact ⟨hu_Ioo.1.le, WithTop.coe_lt_coe.mpr hu_Ioo.2⟩
        exact ⟨u, hcap ▸ hu_dom, hu_pos.le⟩
    obtain ⟨u, hu_dom, hgu⟩ := h_ex_top
    have hsub : Set.Icc 0 u ⊆ {z | IsDomainVal (net.satFlow i) z} := fun z hz ↦
      ⟨hz.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hz.2) hu_dom.2⟩
    obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc hu_dom.1 (hgap_cont.mono hsub) ⟨hgap0, hgu⟩
    refine ⟨z, ⟨hsub hz_Icc, sub_eq_zero.mp hz_eq⟩, fun w ⟨hw_dom, hw_eq⟩ ↦ ?_⟩
    exact hgap_smono.injOn hw_dom (hsub hz_Icc) ((sub_eq_zero.mpr hw_eq).trans hz_eq.symm)
  classical
  let Ψ : (ι → ℝ) → (ι → ℝ) := fun v i ↦
    if hv : net.IsLineFlowInDomain v then
      Classical.choose (hex_coord i v hv).exists
    else 0
  have hΨ_dom : ∀ {v}, net.IsLineFlowInDomain v → net.IsLineFlowInDomain (Ψ v) := by
    intro v hv i
    simp only [Ψ, hv, ↓reduceDIte]
    exact (Classical.choose_spec (hex_coord i v hv).exists).1
  have hΨ_eq : ∀ {v}, net.IsLineFlowInDomain v → ∀ i, Ψ v i = coordRHS i v (Ψ v i) := by
    intro v hv i
    simp only [Ψ, hv, ↓reduceDIte]
    exact (Classical.choose_spec (hex_coord i v hv).exists).2
  have hΨ_le_sum : ∀ {v}, net.IsLineFlowInDomain v → ∀ i, Ψ v i ≤ ∑ s : Strategy ι, h s := by
    intro v hv i
    rw [hΨ_eq hv i]
    exact hcoord_le_sum i v hv (Ψ v i) (hΨ_dom hv i)
  have hΨ_mono : ∀ {v v' : ι → ℝ}, net.IsLineFlowInDomain v → net.IsLineFlowInDomain v' →
      (∀ i, v i ≤ v' i) → ∀ i, Ψ v i ≤ Ψ v' i := by
    intro v v' hv hv' hle i
    by_contra! hlt
    have hlt' : Ψ v' i < Ψ v i := hlt
    have hrhs_mono : ∀ z, IsDomainVal (net.satFlow i) z → coordRHS i v z ≤ coordRHS i v' z := by
      intro z hz
      refine Finset.sum_le_sum fun s _ ↦ ?_
      split_ifs with his
      · refine mul_le_mul_of_nonneg_left ?_ (hh s)
        have hf_pos : 0 < net.freq i z := (hnet i).pos hz
        have hsum_le :
            ∑ j ∈ s.1.erase i, net.freq j (v' j) ≤ ∑ j ∈ s.1.erase i, net.freq j (v j) :=
          Finset.sum_le_sum fun j _ ↦ (hnet j).strictAntiOn.antitoneOn (hv j) (hv' j) (hle j)
        have hdenom1 : 0 < net.freq i z + ∑ j ∈ s.1.erase i, net.freq j (v' j) :=
          add_pos_of_pos_of_nonneg hf_pos
            (Finset.sum_nonneg fun j _ ↦ ((hnet j).pos (hv' j)).le)
        exact div_le_div_of_nonneg_left hf_pos.le hdenom1 (add_le_add_right hsum_le _)
      · exact le_rfl
    have h1 := hcoord_anti i v' hv' (hΨ_dom hv' i) (hΨ_dom hv i) hlt'.le
    have h2 := hrhs_mono (Ψ v i) (hΨ_dom hv i)
    linarith [h1, h2, hlt', hΨ_eq hv i, hΨ_eq hv' i]
  let iter : ℕ → ι → ℝ := Nat.rec 0 (fun _ prev ↦ Ψ prev)
  have hiter_dom : ∀ k, net.IsLineFlowInDomain (iter k) := by
    intro k
    induction k with
    | zero => exact net.isLineFlowInDomain_zero hnet
    | succ k ih => exact hΨ_dom ih
  have hiter_mono : ∀ k i, iter k i ≤ iter (k + 1) i := by
    intro k
    induction k with
    | zero => intro i; exact (hiter_dom 1 i).1
    | succ k ih => intro i; exact hΨ_mono (hiter_dom k) (hiter_dom (k + 1)) ih i
  have hiter_bdd : ∀ k i, iter k i ≤ ∑ s : Strategy ι, h s := by
    intro k i
    cases k with
    | zero => exact Finset.sum_nonneg fun s _ ↦ hh s
    | succ k => exact hΨ_le_sum (hiter_dom k) i
  have hiter_monotone : ∀ i, Monotone (fun k ↦ iter k i) := fun i ↦
    monotone_nat_of_le_succ (fun k ↦ hiter_mono k i)
  let vstar : ι → ℝ := fun i ↦ ⨆ k : ℕ, iter k i
  have hvstar_tendsto : ∀ i, Filter.Tendsto (fun k ↦ iter k i) Filter.atTop (𝓝 (vstar i)) :=
    fun i ↦ tendsto_atTop_ciSup (hiter_monotone i) ⟨∑ s : Strategy ι, h s,
      Set.forall_mem_range.mpr (fun k ↦ hiter_bdd k i)⟩
  have hvstar_nonneg : ∀ i, 0 ≤ vstar i := fun i ↦
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hvstar_tendsto i) (fun k ↦ (hiter_dom k i).1)
  have hvstar_le_cap : ∀ i, (vstar i : WithTop ℝ) ≤ net.satFlow i := by
    intro i
    cases hcap : net.satFlow i with
    | top => exact le_top
    | coe b =>
      rw [WithTop.coe_le_coe]
      refine le_of_tendsto (hvstar_tendsto i) (Filter.Eventually.of_forall fun k ↦ ?_)
      have hk := (hiter_dom k i).2
      rw [hcap] at hk
      exact (WithTop.coe_lt_coe.mp hk).le
  let U : Finset ι := Finset.univ.filter fun i ↦ (vstar i : WithTop ℝ) = net.satFlow i
  by_cases hU : U.Nonempty
  · exfalso
    have hlim_U : ∀ i ∈ U, Filter.Tendsto (fun k ↦ net.freq i (iter k i)) Filter.atTop (𝓝 0) := by
      intro i hi
      have hsat := (Finset.mem_filter.mp hi).2
      have hne_top : net.satFlow i ≠ ⊤ := by
        rw [← hsat]
        exact WithTop.coe_ne_top
      obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hne_top
      rw [← hb] at hsat
      have hveq : vstar i = b := WithTop.coe_inj.mp hsat
      have ht_left : Filter.Tendsto (fun k ↦ iter k i) Filter.atTop (𝓝[<] b) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hveq ▸ hvstar_tendsto i, ?_⟩
        refine Filter.Eventually.of_forall fun k ↦ ?_
        have hk := (hiter_dom k i).2
        rw [← hb] at hk
        exact WithTop.coe_lt_coe.mp hk
      have hf_tz := (hnet i).tendstoZero
      rw [← hb] at hf_tz
      exact (tendstoZeroAtCap_coe _ _ |>.mp hf_tz).comp ht_left
    have hlim_notU : ∀ j ∉ U,
        Filter.Tendsto (fun k ↦ net.freq j (iter k j)) Filter.atTop
          (𝓝 (net.freq j (vstar j))) := by
      intro j hj
      have hj_lt : (vstar j : WithTop ℝ) < net.satFlow j :=
        lt_of_le_of_ne (hvstar_le_cap j)
          (fun heq ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩))
      have hvstar_dom : IsDomainVal (net.satFlow j) (vstar j) := ⟨hvstar_nonneg j, hj_lt⟩
      have hcont := (hnet j).continuousOn.continuousWithinAt hvstar_dom
      have ht_dom : Filter.Tendsto (fun k ↦ iter k j) Filter.atTop
          (𝓝[{v | IsDomainVal (net.satFlow j) v}] (vstar j)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hvstar_tendsto j,
          Filter.Eventually.of_forall fun k ↦ hiter_dom k j⟩
      exact hcont.tendsto.comp ht_dom
    have hvstar_notU_pos : ∀ j ∉ U, 0 < net.freq j (vstar j) := by
      intro j hj
      have hj_lt : (vstar j : WithTop ℝ) < net.satFlow j :=
        lt_of_le_of_ne (hvstar_le_cap j) fun heq ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
      exact (hnet j).pos ⟨hvstar_nonneg j, hj_lt⟩
    let term : Strategy ι → ℕ → ℝ := fun s k ↦
      h s * ∑ i ∈ s.1 ∩ U,
        net.freq i (iter (k + 1) i) /
          (net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j))
    have hsum_U_eq : ∀ k : ℕ, ∑ i ∈ U, iter (k + 1) i = ∑ s : Strategy ι, term s k := by
      intro k
      calc
        ∑ i ∈ U, iter (k + 1) i = ∑ i ∈ U, ∑ s : Strategy ι,
            (if i ∈ s.1 then h s * (net.freq i (iter (k + 1) i) /
              (net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j))) else 0) :=
                Finset.sum_congr rfl fun i _ ↦ hΨ_eq (hiter_dom k) i
        _ = ∑ s : Strategy ι, ∑ i ∈ U,
            (if i ∈ s.1 then h s * (net.freq i (iter (k + 1) i) /
              (net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j))) else 0) :=
                Finset.sum_comm
        _ = ∑ s : Strategy ι, term s k := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [← Finset.sum_filter, ← Finset.mul_sum]
                have hflt : U.filter (fun i ↦ i ∈ s.1) = s.1 ∩ U := by
                  ext i; simp [and_comm]
                rw [hflt]
    have hterm_sub : ∀ {s : Strategy ι}, s.1 ⊆ U → ∀ k : ℕ, term s k ≤ h s := by
      intro s hsU k
      dsimp only [term]
      refine mul_le_of_le_one_right (hh s) ?_
      have hinter : s.1 ∩ U = s.1 := Finset.inter_eq_left.mpr hsU
      rw [hinter]
      have hden_ge : ∀ i ∈ s.1,
          net.strategyFreqSum (iter (k + 1)) s ≤
            net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j) := by
        intro i hi
        rw [strategyFreqSum_def,
          ← Finset.add_sum_erase s.1 (fun j ↦ net.freq j (iter (k + 1) j)) hi]
        have hsum_er_le : ∑ j ∈ s.1.erase i, net.freq j (iter (k + 1) j) ≤
            ∑ j ∈ s.1.erase i, net.freq j (iter k j) :=
          Finset.sum_le_sum fun j _ ↦
            (hnet j).strictAntiOn.antitoneOn (hiter_dom k j) (hiter_dom (k + 1) j)
              (hiter_mono k j)
        linarith
      have hsum_pos : 0 < net.strategyFreqSum (iter (k + 1)) s :=
        net.strategyFreqSum_pos hnet (hiter_dom (k + 1)) s
      have hle_each : ∑ i ∈ s.1,
          net.freq i (iter (k + 1) i) /
            (net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j)) ≤
          ∑ i ∈ s.1, net.freq i (iter (k + 1) i) / net.strategyFreqSum (iter (k + 1)) s := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hnum_nonneg : 0 ≤ net.freq i (iter (k + 1) i) :=
          ((hnet i).pos (hiter_dom (k + 1) i)).le
        exact div_le_div_of_nonneg_left hnum_nonneg hsum_pos (hden_ge i hi)
      refine hle_each.trans_eq ?_
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← strategyFreqSum_def, mul_inv_cancel₀ hsum_pos.ne']
    have hterm_notsub : ∀ {s : Strategy ι}, ¬ (s.1 ⊆ U) →
        Filter.Tendsto (term s) Filter.atTop (𝓝 0) := by
      intro s hsNotU
      obtain ⟨j0, hj0s, hj0U⟩ := Finset.not_subset.mp hsNotU
      have hnonneg : ∀ k : ℕ, 0 ≤ term s k := by
        intro k
        refine mul_nonneg (hh s) (Finset.sum_nonneg fun i _ ↦ ?_)
        have h1 : 0 < net.freq i (iter (k + 1) i) := (hnet i).pos (hiter_dom (k + 1) i)
        have h2 : 0 ≤ ∑ j ∈ s.1.erase i, net.freq j (iter k j) :=
          Finset.sum_nonneg fun j _ ↦ ((hnet j).pos (hiter_dom k j)).le
        exact div_nonneg h1.le (add_pos_of_pos_of_nonneg h1 h2).le
      let upper : ℕ → ℝ := fun k ↦
        h s * ((∑ i ∈ s.1 ∩ U, net.freq i (iter (k + 1) i)) / net.freq j0 (iter k j0))
      have hle_upper : ∀ k : ℕ, term s k ≤ upper k := by
        intro k
        dsimp only [term, upper]
        refine mul_le_mul_of_nonneg_left ?_ (hh s)
        have hfj0_pos : 0 < net.freq j0 (iter k j0) := (hnet j0).pos (hiter_dom k j0)
        have hle_sum : ∑ i ∈ s.1 ∩ U,
            net.freq i (iter (k + 1) i) /
              (net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j)) ≤
            ∑ i ∈ s.1 ∩ U, net.freq i (iter (k + 1) i) / net.freq j0 (iter k j0) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiU : i ∈ U := (Finset.mem_inter.mp hi).2
          have hne : j0 ≠ i := fun heq ↦ hj0U (heq ▸ hiU)
          have hj0_er : j0 ∈ s.1.erase i := Finset.mem_erase.mpr ⟨hne, hj0s⟩
          have hden_ge : net.freq j0 (iter k j0) ≤
              net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j) := by
            have h1 : 0 ≤ net.freq i (iter (k + 1) i) :=
              ((hnet i).pos (hiter_dom (k + 1) i)).le
            have h2 : net.freq j0 (iter k j0) ≤ ∑ j ∈ s.1.erase i, net.freq j (iter k j) :=
              Finset.single_le_sum (fun j _ ↦ ((hnet j).pos (hiter_dom k j)).le) hj0_er
            linarith
          exact div_le_div_of_nonneg_left ((hnet i).pos (hiter_dom (k + 1) i)).le
            hfj0_pos hden_ge
        refine hle_sum.trans_eq ?_
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
      have hupper_lim : Filter.Tendsto upper Filter.atTop (𝓝 0) := by
        have hnum : Filter.Tendsto (fun k ↦ ∑ i ∈ s.1 ∩ U, net.freq i (iter (k + 1) i))
            Filter.atTop (𝓝 0) := by
          have h0 : (0 : ℝ) = ∑ _ ∈ s.1 ∩ U, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_sum fun i hi ↦ ?_
          exact (hlim_U i (Finset.mem_inter.mp hi).2).comp (tendsto_add_atTop_nat 1)
        have hden := hlim_notU j0 hj0U
        have hdiv : Filter.Tendsto
            (fun k ↦ (∑ i ∈ s.1 ∩ U, net.freq i (iter (k + 1) i)) / net.freq j0 (iter k j0))
            Filter.atTop (𝓝 (0 / net.freq j0 (vstar j0))) :=
          hnum.div hden (hvstar_notU_pos j0 hj0U).ne'
        simpa [upper] using tendsto_const_nhds.mul hdiv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
        (Filter.Eventually.of_forall hnonneg) (Filter.Eventually.of_forall hle_upper)
    let rem : ℕ → ℝ := fun k ↦ ∑ s : Strategy ι, if ¬ (s.1 ⊆ U) then term s k else 0
    have hrem_lim : Filter.Tendsto rem Filter.atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _ : Strategy ι, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_sum fun s (_ : s ∈ Finset.univ) ↦ ?_
      by_cases hsU : s.1 ⊆ U
      · simp only [hsU, not_true_eq_false, ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [hsU, not_false_eq_true, ↓reduceIte]
        exact hterm_notsub hsU
    have hstep_le : ∀ k : ℕ,
        ∑ i ∈ U, iter (k + 1) i ≤ (∑ s : Strategy ι, if s.1 ⊆ U then h s else 0) + rem k := by
      intro k
      rw [hsum_U_eq k, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      split_ifs with hsU
      · rw [add_zero]
        exact hterm_sub hsU k
      · rw [zero_add]
    have hlim_lhs : Filter.Tendsto (fun k ↦ ∑ i ∈ U, iter (k + 1) i) Filter.atTop
        (𝓝 (∑ i ∈ U, vstar i)) :=
      tendsto_sum fun i (_ : i ∈ U) ↦ (hvstar_tendsto i).comp (tendsto_add_atTop_nat 1)
    have hlim_rhs : Filter.Tendsto
        (fun k ↦ (∑ s : Strategy ι, if s.1 ⊆ U then h s else 0) + rem k)
        Filter.atTop (𝓝 (∑ s : Strategy ι, if s.1 ⊆ U then h s else 0)) := by
      simpa using tendsto_const_nhds.add hrem_lim
    have hvstar_le_h : ∑ i ∈ U, vstar i ≤ ∑ s : Strategy ι, if s.1 ⊆ U then h s else 0 :=
      le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hstep_le
    have hsat_eq : ∑ i ∈ U, net.satFlow i = ((∑ i ∈ U, vstar i : ℝ) : WithTop ℝ) := by
      have hsum_coe : ∀ S : Finset ι, (∀ i ∈ S, net.satFlow i = (vstar i : WithTop ℝ)) →
          ∑ i ∈ S, net.satFlow i = ((∑ i ∈ S, vstar i : ℝ) : WithTop ℝ) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a S ha ih =>
          intro hS
          rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add,
            hS a (Finset.mem_insert_self a S),
            ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)]
      exact hsum_coe U fun i hi ↦ (Finset.mem_filter.mp hi).2.symm
    have hhall_U := hhall U hU
    rw [hsat_eq] at hhall_U
    exact not_lt_of_ge (WithTop.coe_le_coe.mpr hvstar_le_h) hhall_U
  · have hvstar_dom : net.IsLineFlowInDomain vstar := fun i ↦
      ⟨hvstar_nonneg i, lt_of_le_of_ne (hvstar_le_cap i) fun heq ↦
        hU ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩⟩⟩
    refine ⟨vstar, hvstar_dom, fun i ↦ ?_⟩
    have hstep_lim : Filter.Tendsto (fun k ↦ iter (k + 1) i) Filter.atTop (𝓝 (vstar i)) :=
      (hvstar_tendsto i).comp (tendsto_add_atTop_nat 1)
    have hrhs_lim : Filter.Tendsto
        (fun k ↦ ∑ s : Strategy ι, if i ∈ s.1 then
          h s * (net.freq i (iter (k + 1) i) /
            (net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j)))
          else 0)
        Filter.atTop
        (𝓝 (∑ s : Strategy ι, if i ∈ s.1 then
          h s * (net.freq i (vstar i) * net.strategyRate vstar s) else 0)) := by
      refine tendsto_sum fun s (_ : s ∈ Finset.univ) ↦ ?_
      split_ifs with his
      · have hf_lim : ∀ j, Filter.Tendsto (fun k ↦ net.freq j (iter k j)) Filter.atTop
            (𝓝 (net.freq j (vstar j))) := fun j ↦
          ((hnet j).continuousOn.continuousWithinAt (hvstar_dom j)).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hvstar_tendsto j,
              Filter.Eventually.of_forall fun k ↦ hiter_dom k j⟩)
        have hfi_next : Filter.Tendsto (fun k ↦ net.freq i (iter (k + 1) i)) Filter.atTop
            (𝓝 (net.freq i (vstar i))) := (hf_lim i).comp (tendsto_add_atTop_nat 1)
        have hsum_er : Filter.Tendsto
            (fun k ↦ ∑ j ∈ s.1.erase i, net.freq j (iter k j)) Filter.atTop
            (𝓝 (∑ j ∈ s.1.erase i, net.freq j (vstar j))) :=
          tendsto_sum fun j (_ : j ∈ s.1.erase i) ↦ hf_lim j
        have hsum_eq : net.freq i (vstar i) + ∑ j ∈ s.1.erase i, net.freq j (vstar j) =
            net.strategyFreqSum vstar s := by
          rw [strategyFreqSum_def, Finset.add_sum_erase s.1 (fun j ↦ net.freq j (vstar j)) his]
        have hden_pos : 0 < net.strategyFreqSum vstar s := net.strategyFreqSum_pos hnet hvstar_dom s
        have hdiv_lim : Filter.Tendsto
            (fun k ↦ h s * (net.freq i (iter (k + 1) i) /
              (net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j))))
            Filter.atTop
            (𝓝 (h s * (net.freq i (vstar i) / net.strategyFreqSum vstar s))) :=
          tendsto_const_nhds.mul (hfi_next.div (hsum_eq ▸ hfi_next.add hsum_er) hden_pos.ne')
        simpa only [strategyRate_def, div_eq_mul_inv] using hdiv_lim
      · exact tendsto_const_nhds
    have heq_fn : (fun k ↦ iter (k + 1) i) =
        fun k ↦ ∑ s : Strategy ι, if i ∈ s.1 then
          h s * (net.freq i (iter (k + 1) i) /
            (net.freq i (iter (k + 1) i) + ∑ j ∈ s.1.erase i, net.freq j (iter k j)))
          else 0 := funext fun k ↦ hΨ_eq (hiter_dom k) i
    rw [← heq_fn] at hrhs_lim
    exact tendsto_nhds_unique hstep_lim hrhs_lim

/-- **Hall-capacity characterization of induced flows**: on a congested network, a nonnegative
strategy flow `h` admits a unique domain-feasible induced line flow if and only if `h` satisfies
`HasHallCapacity`. -/
theorem existsUnique_isInducedFlow_iff (hnet : net.IsCongested) {h : Strategy ι → ℝ}
    (hh : ∀ s, 0 ≤ h s) :
    (∃! v, net.IsInducedFlow h v) ↔ net.HasHallCapacity h := by
  constructor
  · rintro ⟨v, hv, _⟩
    exact hv.hasHallCapacity net hh hnet
  · intro hhall
    obtain ⟨v, hv⟩ := net.exists_isInducedFlow_of_hasHallCapacity hnet hh hhall
    exact ⟨v, hv, fun v' hv' ↦ hv'.unique net hnet hh hv⟩

end InducedFlowTheory

end TransitNetwork

end PaperLib.Optimization.CommonLines
