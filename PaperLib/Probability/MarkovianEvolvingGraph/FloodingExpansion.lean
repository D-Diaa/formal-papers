/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovianEvolvingGraph.FloodingProcess
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Positivity

/-!
# Parameterized Vertex Expanders and Multi-Scale Flooding Time Bounds

This module defines parameterized `(h, k)`-vertex expanders on finite simple graphs and proves
explicit finite-horizon flooding-time upper bounds via a piecewise-logarithmic forward/backward
potential argument:

1. **Parameterized `(h, k)`-node expanders (`SimpleGraph.IsNodeExpander`)**: every vertex subset
   `I` with `|I| ≤ h` satisfies `|N_G(I)| ≥ k * |I|`.
2. **Multi-scale and harmonic potential sums (`SimpleGraph.expansionTimeSum`,
   `SimpleGraph.harmonicExpansionSum`)**: forward expansion up to size `|V| / 2` and backward
   contraction of the uninformed set from step `2 * ⌊Σ⌋₊ + 4` yield universal bounds
   `floodingTime G ≤ 2 * ⌊Σ⌋₊ + 4` for all nonempty `V`, pure multiplicative `14 * Σ` bounds when
   `3 ≤ Fintype.card V`, and unit-step harmonic `22 * H` bounds when `2 ≤ Fintype.card V`,
   inspecting `G t` only for `t < Fintype.card V - 1`.

## Main declarations

* `SimpleGraph.IsNodeExpander`, `SimpleGraph.expansionTimeSum`,
  `SimpleGraph.harmonicExpansionSum`.
* `SimpleGraph.isNodeExpander_top`,
  `SimpleGraph.not_isNodeExpander_bot_of_nontrivial`: concrete positive and negative `[Nontrivial]`
  witnesses.
* `SimpleGraph.floodingTime_le_card_sub_one_of_isNodeExpander`,
  `SimpleGraph.floodingTime_le_two_mul_floor_expansionTimeSum_add_four`,
  `SimpleGraph.one_third_le_expansionTimeSum_of_three_le_card`,
  `SimpleGraph.exists_floodingTime_le_mul_expansionTimeSum`,
  `SimpleGraph.exists_floodingTime_le_mul_harmonicExpansionSum`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

section NodeExpansionAndFlooding

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is an **`(h, k)`-node expander** if every vertex subset `I` of size
`|I| ≤ h` has external neighborhood size `|N_G(I)| ≥ k * |I|`. -/
def IsNodeExpander (G : SimpleGraph V) (h k : ℝ) : Prop :=
  ∀ I : Finset V, (I.card : ℝ) ≤ h → k * (I.card : ℝ) ≤ ((G.externalNeighborFinset I).card : ℝ)

/-- Definitional unfolding of `SimpleGraph.IsNodeExpander`. -/
theorem isNodeExpander_def (G : SimpleGraph V) (h k : ℝ) :
    G.IsNodeExpander h k =
      (∀ I : Finset V, (I.card : ℝ) ≤ h →
        k * (I.card : ℝ) ≤ ((G.externalNeighborFinset I).card : ℝ)) := rfl

/-- Decreasing the size threshold `h` preserves `IsNodeExpander`. -/
theorem IsNodeExpander.anti_threshold {G : SimpleGraph V} {h₁ h₂ k : ℝ}
    (hG : G.IsNodeExpander h₂ k) (hh : h₁ ≤ h₂) :
    G.IsNodeExpander h₁ k :=
  fun I hI ↦ hG I (hI.trans hh)

/-- Decreasing the expansion factor `k` preserves `IsNodeExpander`. -/
theorem IsNodeExpander.mono_rate {G : SimpleGraph V} {h k₁ k₂ : ℝ}
    (hG : G.IsNodeExpander h k₂) (hk : k₁ ≤ k₂) :
    G.IsNodeExpander h k₁ :=
  fun I hI ↦ (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans (hG I hI)

/-- Adding edges to `G` preserves `IsNodeExpander`. -/
theorem IsNodeExpander.mono_graph {G₁ G₂ : SimpleGraph V} {h k : ℝ}
    (hG : G₁.IsNodeExpander h k) (hle : G₁ ≤ G₂) :
    G₂.IsNodeExpander h k := by
  intro I hI
  refine (hG I hI).trans ?_
  exact Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ by
    obtain ⟨hvI, u, hu, huv⟩ := G₁.mem_externalNeighborFinset_iff.mp hv
    exact G₂.mem_externalNeighborFinset_iff.mpr ⟨hvI, u, hu, hle huv⟩)

/-- Concrete positive witness: on any finite vertex type `V`, the complete graph `⊤` is an
`(|V| / 2, 1)`-node expander. -/
theorem isNodeExpander_top :
    (⊤ : SimpleGraph V).IsNodeExpander ((Fintype.card V : ℝ) / 2) 1 := by
  classical
  intro I hI
  by_cases hne : I.Nonempty
  · obtain ⟨u, hu⟩ := hne
    have hext : (⊤ : SimpleGraph V).externalNeighborFinset I = Finset.univ \ I := by
      ext v
      simp only [mem_externalNeighborFinset_iff, top_adj, Finset.mem_sdiff, Finset.mem_univ,
        true_and, and_iff_left_iff_imp]
      intro hvI
      exact ⟨u, hu, fun hvu ↦ hvI (hvu ▸ hu)⟩
    rw [hext, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, one_mul]
    have h2I : 2 * I.card ≤ Fintype.card V := by
      have : 2 * (I.card : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
      exact_mod_cast this
    exact_mod_cast (show I.card ≤ Fintype.card V - I.card by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Concrete negative witness: on any nontrivial finite vertex type `V`, the edgeless graph `⊥` is
not a `(1, k)`-node expander for any `k > 0`. -/
theorem not_isNodeExpander_bot_of_nontrivial [Nontrivial V] {k : ℝ} (hk : 0 < k) :
    ¬ (⊥ : SimpleGraph V).IsNodeExpander 1 k := by
  obtain ⟨s, _, _⟩ := exists_pair_ne V
  intro hbot
  have h1 := hbot {s} (by simp)
  have hempty : (⊥ : SimpleGraph V).externalNeighborFinset {s} = ∅ := by
    ext v
    simp
  rw [hempty] at h1
  simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.card_empty,
    Nat.cast_zero] at h1
  linarith

/-- Every `(h, k)`-node expander on a nonempty finite vertex set `V` with `1 ≤ h` satisfies
`1 + k ≤ |V|`. -/
theorem IsNodeExpander.one_add_le_card [Nonempty V] {G : SimpleGraph V} {h k : ℝ}
    (hG : G.IsNodeExpander h k) (hh : 1 ≤ h) :
    1 + k ≤ (Fintype.card V : ℝ) := by
  obtain ⟨s⟩ := ‹Nonempty V›
  have h1 := hG {s} (by simpa using hh)
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h1
  have hcard : ({s} : Finset V).card + (G.externalNeighborFinset {s}).card ≤ Fintype.card V := by
    classical
    rw [← G.card_union_externalNeighborFinset {s}]
    exact Finset.card_le_univ _
  have hcardR : (1 : ℝ) + ((G.externalNeighborFinset {s}).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- In an `(|V| / 2, k)`-node expander with `0 < k`, every proper nonempty vertex subset `I` has a
nonempty external neighborhood. -/
theorem IsNodeExpander.one_le_card_externalNeighborFinset
    {G : SimpleGraph V} {k : ℝ} (hG : G.IsNodeExpander ((Fintype.card V : ℝ) / 2) k)
    (hk : 0 < k) {I : Finset V} (hne : I.Nonempty) (hproper : I ≠ Finset.univ) :
    1 ≤ (G.externalNeighborFinset I).card := by
  classical
  have hlt : I.card < Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hproper)
  have hposI : 0 < I.card := Finset.card_pos.mpr hne
  by_cases hhalf : 2 * I.card ≤ Fintype.card V
  · have hIR : (I.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have : (2 : ℝ) * (I.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hhalf
      linarith
    have hposR : (0 : ℝ) < ((G.externalNeighborFinset I).card : ℝ) :=
      (mul_pos hk (Nat.cast_pos.mpr hposI)).trans_le (hG I hIR)
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hposR)
  · let U : Finset V := Finset.univ \ I
    have hU_card : U.card = Fintype.card V - I.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hU_pos : 0 < U.card := by omega
    have hU_half : (U.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have h2U : 2 * U.card ≤ Fintype.card V := by omega
      have : (2 : ℝ) * (U.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2U
      linarith
    have hposU : (0 : ℝ) < ((G.externalNeighborFinset U).card : ℝ) :=
      (mul_pos hk (Nat.cast_pos.mpr hU_pos)).trans_le (hG U hU_half)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hposU)
    obtain ⟨hwU, u, huU, huw⟩ := G.mem_externalNeighborFinset_iff.mp hw
    have hwI : w ∈ I := by
      by_contra hwI
      exact hwU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwI⟩)
    have hu_notI : u ∉ I := (Finset.mem_sdiff.mp huU).2
    have hu_ext : u ∈ G.externalNeighborFinset I :=
      G.mem_externalNeighborFinset_iff.mpr ⟨hu_notI, w, hwI, huw.symm⟩
    exact Finset.card_pos.mpr ⟨u, hu_ext⟩

/-- Finite-horizon connectivity bound: if `G t` is an `(|V| / 2, k)`-node expander with `0 < k` for
every `t < |V| - 1`, then flooding completes within at most `|V| - 1` steps. -/
theorem floodingTime_le_card_sub_one_of_isNodeExpander [Nonempty V]
    {G : ℕ → SimpleGraph V} {k : ℝ} (hk : 0 < k)
    (hexp : ∀ t < Fintype.card V - 1, (G t).IsNodeExpander ((Fintype.card V : ℝ) / 2) k) :
    floodingTime G ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  rw [floodingTime_le_coe_iff]
  intro s
  have hprogress : ∀ t ≤ Fintype.card V - 1,
      min (Fintype.card V) (t + 1) ≤ (floodingInformed G s t).card := by
    intro t ht
    induction t with
    | zero =>
      have : 1 ≤ Fintype.card V := Fintype.card_pos
      simp [Nat.min_eq_right this]
    | succ t ih =>
      have ht_lt : t < Fintype.card V - 1 := Nat.lt_of_succ_le ht
      have ih' := ih (Nat.le_of_succ_le ht)
      by_cases huniv : floodingInformed G s t = Finset.univ
      · rw [floodingInformed_eq_univ_of_le huniv (Nat.le_succ t), Finset.card_univ]
        exact min_le_left _ _
      · have hstep := (hexp t ht_lt).one_le_card_externalNeighborFinset hk
          (floodingInformed_nonempty G s t) huniv
        rw [card_floodingInformed_succ]
        omega
  have hfin := hprogress (Fintype.card V - 1) le_rfl
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hge : Fintype.card V ≤ (floodingInformed G s (Fintype.card V - 1)).card := by omega
  exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hge)

/-- Multi-scale expansion-to-flooding sum
`∑_{i=1}^s log (h_i / h_{i-1}) / log (1 + k_i)`. -/
noncomputable def expansionTimeSum (h k : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 s, Real.log (h i / h (i - 1)) / Real.log (1 + k i)

/-- Definitional unfolding of `SimpleGraph.expansionTimeSum`. -/
theorem expansionTimeSum_def (h k : ℕ → ℝ) (s : ℕ) :
    expansionTimeSum h k s =
      ∑ i ∈ Finset.Icc 1 s, Real.log (h i / h (i - 1)) / Real.log (1 + k i) := rfl

/-- Harmonic unit-step expansion sum `∑_{i=1}^m 1 / (i * log (1 + k_i))`. -/
noncomputable def harmonicExpansionSum (k : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, 1 / ((i : ℝ) * Real.log (1 + k i))

/-- Definitional unfolding of `SimpleGraph.harmonicExpansionSum`. -/
theorem harmonicExpansionSum_def (k : ℕ → ℝ) (m : ℕ) :
    harmonicExpansionSum k m =
      ∑ i ∈ Finset.Icc 1 m, 1 / ((i : ℝ) * Real.log (1 + k i)) := rfl

private lemma h_mono_le {h : ℕ → ℝ} {s : ℕ}
    (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i) {a b : ℕ} (hab : a ≤ b) (hbs : b ≤ s) :
    h a ≤ h b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    by_cases h_eq : a = b + 1
    · subst h_eq; exact le_rfl
    · exact (ih (by omega) (by omega)).trans
        (hmono (b + 1) (Finset.mem_Icc.mpr ⟨by omega, hbs⟩))

private lemma one_le_h_of_le {h : ℕ → ℝ} {s : ℕ} (hh0 : h 0 = 1)
    (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i) {j : ℕ} (hjs : j ≤ s) :
    1 ≤ h j :=
  hh0 ▸ h_mono_le hmono (Nat.zero_le j) hjs

private noncomputable def potentialFn (h k : ℕ → ℝ) (s : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 s,
    Real.log (min x (h i) / min x (h (i - 1))) / Real.log (1 + k i)

private lemma min_div_min_ge_one {a b x : ℝ} (ha : 0 < a) (hx : 0 < x) (hab : a ≤ b) :
    1 ≤ min x b / min x a := by
  rw [one_le_div (lt_min hx ha)]
  exact min_le_min_left x hab

private lemma potentialFn_one {h k : ℕ → ℝ} {s : ℕ} (hh0 : h 0 = 1)
    (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i) :
    potentialFn h k s 1 = 0 := by
  unfold potentialFn
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
  rw [min_eq_left (one_le_h_of_le hh0 hmono his),
    min_eq_left (one_le_h_of_le hh0 hmono (by omega)), div_self one_ne_zero, Real.log_one,
    zero_div]

private lemma potentialFn_le_expansionTimeSum {h k : ℕ → ℝ} {s : ℕ} {x : ℝ}
    (hh0 : h 0 = 1) (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i)
    (hk_pos : ∀ i ∈ Finset.Icc 1 s, 0 < k i) (hx1 : 1 ≤ x) :
    potentialFn h k s x ≤ expansionTimeSum h k s := by
  unfold potentialFn expansionTimeSum
  refine Finset.sum_le_sum fun i hi ↦ ?_
  obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
  have hlog_pos : 0 < Real.log (1 + k i) := Real.log_pos (by linarith [hk_pos i hi])
  refine div_le_div_of_nonneg_right ?_ hlog_pos.le
  have ha1 : 1 ≤ h (i - 1) := one_le_h_of_le hh0 hmono (by omega)
  have hab : h (i - 1) ≤ h i := hmono i hi
  refine Real.log_le_log (div_pos (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))) ?_
  by_cases hxa : x ≤ h (i - 1)
  · rw [min_eq_left (hxa.trans hab), min_eq_left hxa, div_self (by linarith)]
    exact (one_le_div (by linarith)).mpr hab
  · push Not at hxa
    rw [min_eq_right hxa.le]
    exact div_le_div_of_nonneg_right (min_le_right x (h i)) (by linarith)

private lemma sum_log_ratio_min_eq {h : ℕ → ℝ} {s : ℕ} {x y : ℝ}
    (hh0 : h 0 = 1) (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i)
    (hx1 : 1 ≤ x) (hxy : x ≤ y) (hys : y ≤ h s) :
    ∑ i ∈ Finset.Icc 1 s,
      (Real.log (min y (h i) / min y (h (i - 1))) -
        Real.log (min x (h i) / min x (h (i - 1)))) = Real.log (y / x) := by
  have hterm : ∀ i ∈ Finset.Icc 1 s,
      Real.log (min y (h i) / min y (h (i - 1))) -
          Real.log (min x (h i) / min x (h (i - 1))) =
        (Real.log (min y (h i)) - Real.log (min x (h i))) -
          (Real.log (min y (h (i - 1))) - Real.log (min x (h (i - 1)))) := by
    intro i hi
    obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
    have hi1 : 1 ≤ h i := one_le_h_of_le hh0 hmono his
    have him1 : 1 ≤ h (i - 1) := one_le_h_of_le hh0 hmono (by omega)
    have hyi : 0 < min y (h i) := lt_min (by linarith) (by linarith)
    have hyim : 0 < min y (h (i - 1)) := lt_min (by linarith) (by linarith)
    have hxi : 0 < min x (h i) := lt_min (by linarith) (by linarith)
    have hxim : 0 < min x (h (i - 1)) := lt_min (by linarith) (by linarith)
    rw [Real.log_div hyi.ne' hyim.ne', Real.log_div hxi.ne' hxim.ne']
    ring
  rw [Finset.sum_congr rfl hterm]
  have htele : ∀ m ≤ s,
      ∑ i ∈ Finset.Icc 1 m,
        ((Real.log (min y (h i)) - Real.log (min x (h i))) -
          (Real.log (min y (h (i - 1))) - Real.log (min x (h (i - 1))))) =
        (Real.log (min y (h m)) - Real.log (min x (h m))) -
          (Real.log (min y (h 0)) - Real.log (min x (h 0))) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htele s le_rfl, hh0, min_eq_right (by linarith : 1 ≤ y), min_eq_right hx1,
    min_eq_left hys, min_eq_left (hxy.trans hys), Real.log_one, sub_self, sub_zero,
    Real.log_div (by linarith) (by linarith)]

private lemma potentialFn_step_ge_one {h k : ℕ → ℝ} {s : ℕ} (hs1 : 1 ≤ s)
    (hh0 : h 0 = 1) (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i)
    (hk_pos : ∀ i ∈ Finset.Icc 1 s, 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc i s, k j ≤ k i)
    {x y : ℝ} (hx1 : 1 ≤ x) (hys : y ≤ h s)
    (hexp : ∃ i₀ ∈ Finset.Icc 1 s, h (i₀ - 1) ≤ x ∧ x < h i₀ ∧ (1 + k i₀) * x ≤ y) :
    1 ≤ potentialFn h k s y - potentialFn h k s x := by
  have _ := hs1
  obtain ⟨i₀, hi₀_mem, hxi₀_lo, _, hy_step⟩ := hexp
  obtain ⟨_, hi₀s⟩ := Finset.mem_Icc.mp hi₀_mem
  have hk₀_pos : 0 < k i₀ := hk_pos i₀ hi₀_mem
  have hxy : x ≤ y := by nlinarith
  have hterm_nonneg : ∀ i ∈ Finset.Icc 1 s,
      0 ≤ Real.log (min y (h i) / min y (h (i - 1))) -
        Real.log (min x (h i) / min x (h (i - 1))) := by
    intro i hi
    obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
    have hab := hmono i hi
    have ha1 := one_le_h_of_le hh0 hmono (j := i - 1) (by omega)
    refine sub_nonneg.mpr (Real.log_le_log
      (div_pos (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))) ?_)
    by_cases hya : y ≤ h (i - 1)
    · have hxa : x ≤ h (i - 1) := hxy.trans hya
      rw [min_eq_left (hya.trans hab), min_eq_left hya, div_self (by linarith),
        min_eq_left (hxa.trans hab), min_eq_left hxa, div_self (by linarith)]
    · push Not at hya
      rw [min_eq_right hya.le]
      by_cases hxa : x ≤ h (i - 1)
      · rw [min_eq_left (hxa.trans hab), min_eq_left hxa, div_self (by linarith)]
        exact (one_le_div (by linarith)).mpr (le_min hya.le hab)
      · push Not at hxa
        rw [min_eq_right hxa.le]
        exact div_le_div_of_nonneg_right (min_le_min_right (h i) hxy) (by linarith)
  have hterm_zero_lt : ∀ i ∈ Finset.Icc 1 s, i < i₀ →
      Real.log (min y (h i) / min y (h (i - 1))) -
        Real.log (min x (h i) / min x (h (i - 1))) = 0 := by
    intro i hi hlt
    have hhi_le_x : h i ≤ x :=
      (h_mono_le hmono (b := i₀ - 1) (by omega) (by omega)).trans hxi₀_lo
    have hhi1_le_x : h (i - 1) ≤ x := (hmono i hi).trans hhi_le_x
    rw [min_eq_right (hhi_le_x.trans hxy), min_eq_right (hhi1_le_x.trans hxy),
      min_eq_right hhi_le_x, min_eq_right hhi1_le_x, sub_self]
  unfold potentialFn
  rw [← Finset.sum_sub_distrib]
  have hpointwise : ∀ i ∈ Finset.Icc 1 s,
      (Real.log (min y (h i) / min y (h (i - 1))) -
          Real.log (min x (h i) / min x (h (i - 1)))) / Real.log (1 + k i₀) ≤
        Real.log (min y (h i) / min y (h (i - 1))) / Real.log (1 + k i) -
          Real.log (min x (h i) / min x (h (i - 1))) / Real.log (1 + k i) := by
    intro i hi
    rw [← sub_div]
    by_cases hlt : i < i₀
    · rw [hterm_zero_lt i hi hlt, zero_div, zero_div]
    · have hi_ge : i₀ ≤ i := by omega
      have hki_le : k i ≤ k i₀ :=
        hk_anti i₀ hi₀_mem i (Finset.mem_Icc.mpr ⟨hi_ge, (Finset.mem_Icc.mp hi).2⟩)
      have hlog_pos : 0 < Real.log (1 + k i) := Real.log_pos (by linarith [hk_pos i hi])
      have hlog_le : Real.log (1 + k i) ≤ Real.log (1 + k i₀) :=
        Real.log_le_log (by linarith [hk_pos i hi]) (by linarith)
      exact div_le_div_of_nonneg_left (hterm_nonneg i hi) hlog_pos hlog_le
  calc (1 : ℝ) = Real.log (1 + k i₀) / Real.log (1 + k i₀) :=
        (div_self (Real.log_pos (by linarith)).ne').symm
    _ ≤ Real.log (y / x) / Real.log (1 + k i₀) := by
        refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by linarith)).le
        refine Real.log_le_log (by linarith) ?_
        rwa [le_div_iff₀ (by linarith)]
    _ = ∑ i ∈ Finset.Icc 1 s,
          (Real.log (min y (h i) / min y (h (i - 1))) -
            Real.log (min x (h i) / min x (h (i - 1)))) / Real.log (1 + k i₀) := by
        rw [← Finset.sum_div, sum_log_ratio_min_eq hh0 hmono hx1 hxy hys]
    _ ≤ ∑ i ∈ Finset.Icc 1 s,
          (Real.log (min y (h i) / min y (h (i - 1))) / Real.log (1 + k i) -
            Real.log (min x (h i) / min x (h (i - 1))) / Real.log (1 + k i)) :=
        Finset.sum_le_sum hpointwise

private lemma exists_bucket_of_lt {h : ℕ → ℝ} {s : ℕ} (hh0 : h 0 = 1)
    {x : ℝ} (hx1 : 1 ≤ x) (hxs : x < h s) :
    ∃ i₀ ∈ Finset.Icc 1 s, h (i₀ - 1) ≤ x ∧ x < h i₀ := by
  induction s with
  | zero => linarith
  | succ s ih =>
    by_cases hlt : x < h s
    · obtain ⟨i₀, hi₀, hlo, hhi⟩ := ih hlt
      obtain ⟨hi₀1, hi₀s⟩ := Finset.mem_Icc.mp hi₀
      exact ⟨i₀, Finset.mem_Icc.mpr ⟨hi₀1, Nat.le_succ_of_le hi₀s⟩, hlo, hhi⟩
    · push Not at hlt
      exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hlt, hxs⟩

private lemma forward_half_flooding_of_isNodeExpander
    {G : ℕ → SimpleGraph V} {h k : ℕ → ℝ} {s : ℕ} (hs1 : 1 ≤ s)
    (hh0 : h 0 = 1) (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i)
    (hhs : h s = (Fintype.card V : ℝ) / 2)
    (hk_pos : ∀ i ∈ Finset.Icc 1 s, 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc i s, k j ≤ k i)
    (hexp : ∀ t < Fintype.card V - 1, ∀ i ∈ Finset.Icc 1 s, (G t).IsNodeExpander (h i) (k i))
    (hn_large : 2 * Nat.floor (expansionTimeSum h k s) + 4 < Fintype.card V - 1)
    (src : V) :
    (Fintype.card V : ℝ) / 2 <
      ((floodingInformed G src (Nat.floor (expansionTimeSum h k s) + 2)).card : ℝ) := by
  let K : ℕ := Nat.floor (expansionTimeSum h k s)
  have hs_mem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩
  have hK_lt : expansionTimeSum h k s < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  by_contra hle_half
  push Not at hle_half
  rw [← hhs] at hle_half
  have hlt_K1 : ((floodingInformed G src (K + 1)).card : ℝ) < h s := by
    by_contra hge_hs
    push Not at hge_hs
    have h_eq : ((floodingInformed G src (K + 1)).card : ℝ) = h s :=
      le_antisymm ((Nat.cast_le.mpr (Finset.card_le_card
        (floodingInformed_mono G src (Nat.le_succ (K + 1))))).trans hle_half) hge_hs
    have hex := hexp (K + 1) (by omega) s hs_mem (floodingInformed G src (K + 1)) h_eq.le
    have hcR : ((floodingInformed G src (K + 2)).card : ℝ) =
        ((floodingInformed G src (K + 1)).card : ℝ) +
        (((G (K + 1)).externalNeighborFinset (floodingInformed G src (K + 1))).card : ℝ) := by
      exact_mod_cast card_floodingInformed_succ G src (K + 1)
    have hge1 : 1 ≤ h s := one_le_h_of_le hh0 hmono le_rfl
    have hks_pos : 0 < k s := hk_pos s hs_mem
    nlinarith
  have hstep_fwd : ∀ t ≤ K,
      1 ≤ potentialFn h k s ((floodingInformed G src (t + 1)).card : ℝ) -
          potentialFn h k s ((floodingInformed G src t).card : ℝ) := by
    intro t htK
    have hx1 : (1 : ℝ) ≤ ((floodingInformed G src t).card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr (floodingInformed_nonempty G src t))
    have hxs : ((floodingInformed G src t).card : ℝ) < h s :=
      (Nat.cast_le.mpr (Finset.card_le_card
        (floodingInformed_mono G src (by omega : t ≤ K + 1)))).trans_lt hlt_K1
    have hys : ((floodingInformed G src (t + 1)).card : ℝ) ≤ h s :=
      (Nat.cast_le.mpr (Finset.card_le_card
        (floodingInformed_mono G src (by omega : t + 1 ≤ K + 1)))).trans hlt_K1.le
    obtain ⟨i₀, hi₀_mem, hlo, hhi⟩ := exists_bucket_of_lt hh0 hx1 hxs
    have hex := hexp t (by omega) i₀ hi₀_mem (floodingInformed G src t) hhi.le
    have hcR : ((floodingInformed G src (t + 1)).card : ℝ) =
        ((floodingInformed G src t).card : ℝ) +
        (((G t).externalNeighborFinset (floodingInformed G src t)).card : ℝ) := by
      exact_mod_cast card_floodingInformed_succ G src t
    exact potentialFn_step_ge_one hs1 hh0 hmono hk_pos hk_anti hx1 hys
      ⟨i₀, hi₀_mem, hlo, hhi, by linarith⟩
  have hsum_fwd : ((K + 1 : ℕ) : ℝ) ≤
      potentialFn h k s ((floodingInformed G src (K + 1)).card : ℝ) -
        potentialFn h k s ((floodingInformed G src 0).card : ℝ) := by
    rw [← Finset.sum_range_sub
      (fun t ↦ potentialFn h k s ((floodingInformed G src t).card : ℝ)) (K + 1)]
    calc ((K + 1 : ℕ) : ℝ) = ∑ _t ∈ Finset.range (K + 1), (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun t ht ↦ hstep_fwd t (by simp at ht; omega)
  rw [floodingInformed_zero, Finset.card_singleton, Nat.cast_one, potentialFn_one hh0 hmono,
    sub_zero] at hsum_fwd
  have hpot_le := potentialFn_le_expansionTimeSum hh0 hmono hk_pos
    (Nat.one_le_cast.mpr (Finset.card_pos.mpr (floodingInformed_nonempty G src (K + 1))))
  push_cast at hsum_fwd
  linarith

/-- **Explicit Multi-Scale Expansion Flooding Bound**: if `1 = h 0 ≤ h 1 ≤ ... ≤ h s = |V| / 2`,
`k 1 ≥ ... ≥ k s > 0`, and `G t` is an `(h i, k i)`-node expander for every `t < |V| - 1` and
`1 ≤ i ≤ s`, then `floodingTime G ≤ 2 * ⌊expansionTimeSum h k s⌋₊ + 4`. -/
theorem floodingTime_le_two_mul_floor_expansionTimeSum_add_four [Nonempty V]
    {G : ℕ → SimpleGraph V} {h k : ℕ → ℝ} {s : ℕ} (hs1 : 1 ≤ s)
    (hh0 : h 0 = 1) (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i)
    (hhs : h s = (Fintype.card V : ℝ) / 2)
    (hk_pos : ∀ i ∈ Finset.Icc 1 s, 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc i s, k j ≤ k i)
    (hexp : ∀ t < Fintype.card V - 1, ∀ i ∈ Finset.Icc 1 s, (G t).IsNodeExpander (h i) (k i)) :
    floodingTime G ≤ ((2 * Nat.floor (expansionTimeSum h k s) + 4 : ℕ) : ℕ∞) := by
  have hs_mem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩
  have htriv : floodingTime G ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
    floodingTime_le_card_sub_one_of_isNodeExpander (hk_pos s hs_mem) fun t ht ↦ by
      rw [← hhs]; exact hexp t ht s hs_mem
  let K : ℕ := Nat.floor (expansionTimeSum h k s)
  by_cases hn_small : Fintype.card V - 1 ≤ 2 * K + 4
  · exact htriv.trans (by exact_mod_cast hn_small)
  push Not at hn_small
  rw [floodingTime_le_coe_iff]
  intro src
  have hphase1 := forward_half_flooding_of_isNodeExpander hs1 hh0 hmono hhs hk_pos hk_anti hexp
    hn_small src
  have hK_lt : expansionTimeSum h k s < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  by_contra hnot_univ
  have hun_nonempty : (floodingUninformed G src (2 * K + 4)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (floodingUninformed_eq_empty_iff.not.mpr hnot_univ)
  let u : ℕ → ℕ := fun r ↦ (floodingUninformed G src (2 * K + 4 - r)).card
  have hu_K2 : (u (K + 2) : ℝ) < h s := by
    have hpart : (floodingInformed G src (K + 2)).card + u (K + 2) = Fintype.card V := by
      simpa [u, show 2 * K + 4 - (K + 2) = K + 2 by omega] using
        card_floodingInformed_add_uninformed G src (K + 2)
    have hpartR : ((floodingInformed G src (K + 2)).card : ℝ) + (u (K + 2) : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast hpart
    linarith
  have hu_mono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ K + 2 → u r₁ ≤ u r₂ := by
    intro r₁ r₂ hr₁₂ hr₂
    dsimp [u]
    classical
    refine Finset.card_le_card fun v hv ↦ ?_
    rw [mem_floodingUninformed_iff] at hv ⊢
    exact fun h_in ↦ hv (floodingInformed_mono G src (by omega) h_in)
  have hu_pos : ∀ r ≤ K + 1, 1 ≤ u r := fun r hr ↦
    Nat.le_trans (Finset.card_pos.mpr hun_nonempty) (hu_mono 0 r (Nat.zero_le r) (by omega))
  have hstep_bwd : ∀ r ≤ K,
      1 ≤ potentialFn h k s (u (r + 1) : ℝ) - potentialFn h k s (u r : ℝ) := by
    intro r hrK
    have hx1 : (1 : ℝ) ≤ (u r : ℝ) := Nat.one_le_cast.mpr (hu_pos r (by omega))
    have hxs : (u r : ℝ) < h s :=
      (Nat.cast_le.mpr (hu_mono r (K + 2) (by omega) le_rfl)).trans_lt hu_K2
    have hys : (u (r + 1) : ℝ) ≤ h s :=
      ((Nat.cast_le.mpr (hu_mono (r + 1) (K + 2) (by omega) le_rfl)).trans_lt hu_K2).le
    obtain ⟨i₀, hi₀_mem, hlo, hhi⟩ := exists_bucket_of_lt hh0 hx1 hxs
    let t := 2 * K + 3 - r
    have ht_succ : t + 1 = 2 * K + 4 - r := by omega
    have ht_eq : t = 2 * K + 4 - (r + 1) := by omega
    have hex := hexp t (by omega) i₀ hi₀_mem (floodingUninformed G src (t + 1))
      (by simpa [u, ht_succ] using hhi.le)
    have hbwdR : ((floodingUninformed G src (t + 1)).card : ℝ) +
        (((G t).externalNeighborFinset (floodingUninformed G src (t + 1))).card : ℝ) ≤
        ((floodingUninformed G src t).card : ℝ) := by
      exact_mod_cast card_floodingUninformed_add_externalNeighbor_le G src t
    have hur_eq : ((floodingUninformed G src (t + 1)).card : ℝ) = (u r : ℝ) := by
      simp [u, ht_succ]
    have hur1_eq : ((floodingUninformed G src t).card : ℝ) = (u (r + 1) : ℝ) := by
      simp [u, ht_eq]
    rw [hur_eq] at hex hbwdR
    rw [hur1_eq] at hbwdR
    have hgrow : (1 + k i₀) * (u r : ℝ) ≤ (u (r + 1) : ℝ) := by
      calc (1 + k i₀) * (u r : ℝ) = (u r : ℝ) + k i₀ * (u r : ℝ) := by ring
        _ ≤ (u (r + 1) : ℝ) := by linarith
    exact potentialFn_step_ge_one hs1 hh0 hmono hk_pos hk_anti hx1 hys
      ⟨i₀, hi₀_mem, hlo, hhi, hgrow⟩
  have hsum_bwd : ((K + 1 : ℕ) : ℝ) ≤
      potentialFn h k s (u (K + 1) : ℝ) - potentialFn h k s (u 0 : ℝ) := by
    rw [← Finset.sum_range_sub (fun r ↦ potentialFn h k s (u r : ℝ)) (K + 1)]
    calc ((K + 1 : ℕ) : ℝ) = ∑ _r ∈ Finset.range (K + 1), (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun r hr ↦ hstep_bwd r (by simp at hr; omega)
  have hpot_u0_nonneg : 0 ≤ potentialFn h k s (u 0 : ℝ) := by
    unfold potentialFn
    refine Finset.sum_nonneg fun i hi ↦ div_nonneg ?_
      (Real.log_pos (by linarith [hk_pos i hi])).le
    obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
    refine Real.log_nonneg (min_div_min_ge_one ?_ ?_ (hmono i hi))
    · linarith [one_le_h_of_le hh0 hmono (j := i - 1) (by omega)]
    · have hu0 : (1 : ℝ) ≤ (u 0 : ℝ) := Nat.one_le_cast.mpr (hu_pos 0 (by omega))
      linarith
  have hpot_le := potentialFn_le_expansionTimeSum hh0 hmono hk_pos
    (Nat.one_le_cast.mpr (hu_pos (K + 1) le_rfl))
  push_cast at hsum_bwd
  linarith

/-- Lower bound on `expansionTimeSum h k s` when `3 ≤ |V|`: since `1 + k 1 ≤ |V|`, the telescoping
numerator `log ((|V| / 2) / 1)` yields `expansionTimeSum h k s ≥ 1 / 3`. -/
theorem one_third_le_expansionTimeSum_of_three_le_card
    (hcard : 3 ≤ Fintype.card V) {G₀ : SimpleGraph V} {h k : ℕ → ℝ} {s : ℕ} (hs1 : 1 ≤ s)
    (hh0 : h 0 = 1) (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i)
    (hhs : h s = (Fintype.card V : ℝ) / 2)
    (hk_pos : ∀ i ∈ Finset.Icc 1 s, 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc i s, k j ≤ k i)
    (hexp0 : G₀.IsNodeExpander (h 1) (k 1)) :
    (1 : ℝ) / 3 ≤ expansionTimeSum h k s := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1_mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩
  have hh1_ge : 1 ≤ h 1 := by simpa [hh0] using hmono 1 h1_mem
  have hk1_le : 1 + k 1 ≤ (Fintype.card V : ℝ) := hexp0.one_add_le_card hh1_ge
  have hn_pos : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hlog_n_pos : 0 < Real.log (Fintype.card V : ℝ) := Real.log_pos (by linarith)
  have hsum_ge : Real.log ((Fintype.card V : ℝ) / 2) / Real.log (Fintype.card V : ℝ) ≤
      expansionTimeSum h k s := by
    have htel := sum_log_ratio_min_eq hh0 hmono le_rfl
      (one_le_h_of_le hh0 hmono le_rfl) le_rfl
    have hzero : ∀ i ∈ Finset.Icc 1 s, Real.log (min 1 (h i) / min 1 (h (i - 1))) = 0 := by
      intro i hi
      obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
      rw [min_eq_left (one_le_h_of_le hh0 hmono his),
        min_eq_left (one_le_h_of_le hh0 hmono (by omega)), div_self one_ne_zero, Real.log_one]
    have hmax : ∀ i ∈ Finset.Icc 1 s,
        Real.log (min (h s) (h i) / min (h s) (h (i - 1))) = Real.log (h i / h (i - 1)) := by
      intro i hi
      obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
      rw [min_eq_right (h_mono_le hmono his le_rfl),
        min_eq_right (h_mono_le hmono (by omega) le_rfl)]
    have hnum_eq : ∑ i ∈ Finset.Icc 1 s, Real.log (h i / h (i - 1)) =
        Real.log ((Fintype.card V : ℝ) / 2) := by
      calc ∑ i ∈ Finset.Icc 1 s, Real.log (h i / h (i - 1))
          = ∑ i ∈ Finset.Icc 1 s,
              (Real.log (min (h s) (h i) / min (h s) (h (i - 1))) -
                Real.log (min 1 (h i) / min 1 (h (i - 1)))) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hmax i hi, hzero i hi, sub_zero]
        _ = Real.log (h s / 1) := htel
        _ = Real.log ((Fintype.card V : ℝ) / 2) := by rw [div_one, hhs]
    rw [← hnum_eq, Finset.sum_div, expansionTimeSum_def]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
    have hki_le : k i ≤ k 1 := hk_anti 1 h1_mem i hi
    have hlog_pos : 0 < Real.log (1 + k i) := Real.log_pos (by linarith [hk_pos i hi])
    have hlog_le : Real.log (1 + k i) ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_le_log (by linarith [hk_pos i hi]) (by linarith)
    have hnum_nonneg : 0 ≤ Real.log (h i / h (i - 1)) :=
      Real.log_nonneg
        ((one_le_div (by linarith [one_le_h_of_le hh0 hmono (j := i - 1) (by omega)])).mpr
          (hmono i hi))
    exact div_le_div_of_nonneg_left hnum_nonneg hlog_pos hlog_le
  refine le_trans ?_ hsum_ge
  rw [div_le_div_iff₀ (by norm_num) hlog_n_pos, one_mul]
  have hcube : (Fintype.card V : ℝ) ≤ ((Fintype.card V : ℝ) / 2) ^ (3 : ℕ) := by
    let x : ℝ := (Fintype.card V : ℝ)
    have hx : 3 ≤ x := hn_pos
    have hprod : 0 ≤ (x - 3) * (x ^ 2 + 3 * x + 1) := mul_nonneg (by linarith) (by positivity)
    calc x ≤ x + ((x - 3) * (x ^ 2 + 3 * x + 1) + 3) / 8 := by linarith
      _ = (x / 2) ^ (3 : ℕ) := by ring
  have hlog_pow : (3 : ℝ) * Real.log ((Fintype.card V : ℝ) / 2) =
      Real.log (((Fintype.card V : ℝ) / 2) ^ (3 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  rw [mul_comm, hlog_pow]
  exact Real.log_le_log (by linarith) hcube

/-- **Pure Multiplicative Multi-Scale Expansion Flooding Bound (`3 ≤ |V|`)**: when `3 ≤ |V|`, there
exists an integer step bound `B ≤ 14 * expansionTimeSum h k s` such that `floodingTime G ≤ B`. -/
theorem exists_floodingTime_le_mul_expansionTimeSum
    (hcard : 3 ≤ Fintype.card V) {G : ℕ → SimpleGraph V} {h k : ℕ → ℝ} {s : ℕ} (hs1 : 1 ≤ s)
    (hh0 : h 0 = 1) (hmono : ∀ i ∈ Finset.Icc 1 s, h (i - 1) ≤ h i)
    (hhs : h s = (Fintype.card V : ℝ) / 2)
    (hk_pos : ∀ i ∈ Finset.Icc 1 s, 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 s, ∀ j ∈ Finset.Icc i s, k j ≤ k i)
    (hexp : ∀ t < Fintype.card V - 1, ∀ i ∈ Finset.Icc 1 s, (G t).IsNodeExpander (h i) (k i)) :
    ∃ B : ℕ, floodingTime G ≤ (B : ℕ∞) ∧ (B : ℝ) ≤ 14 * expansionTimeSum h k s := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let K := Nat.floor (expansionTimeSum h k s)
  refine ⟨2 * K + 4, floodingTime_le_two_mul_floor_expansionTimeSum_add_four
    hs1 hh0 hmono hhs hk_pos hk_anti hexp, ?_⟩
  have hlb := one_third_le_expansionTimeSum_of_three_le_card hcard hs1 hh0 hmono hhs hk_pos
    hk_anti (hexp 0 (by omega) 1 (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩))
  have hK_le : (K : ℝ) ≤ expansionTimeSum h k s := Nat.floor_le (by linarith)
  push_cast
  linarith

/-- Lower bound `1 / 4 ≤ harmonicExpansionSum k (|V| / 2)` whenever `2 ≤ |V|` and some graph `G₀`
is an `(i, k i)`-node expander for every `1 ≤ i ≤ |V| / 2`. -/
theorem one_fourth_le_harmonicExpansionSum
    (hcard : 2 ≤ Fintype.card V) {G₀ : SimpleGraph V} {k : ℕ → ℝ}
    (hk_pos : ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2), 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2),
      ∀ j ∈ Finset.Icc i (Fintype.card V / 2), k j ≤ k i)
    (hexp0 : ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2), G₀.IsNodeExpander (i : ℝ) (k i)) :
    (1 : ℝ) / 4 ≤ harmonicExpansionSum k (Fintype.card V / 2) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set m := Fintype.card V / 2
  have hm1 : 1 ≤ m := by omega
  have hlog5_lt_two : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hgt : (2.5 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    nlinarith
  have h14_le : (1 : ℝ) / 4 ≤ 1 / (2 * Real.log 5) :=
    div_le_div_of_nonneg_left zero_le_one
      (mul_pos two_pos (Real.log_pos (by norm_num))) (by linarith)
  refine h14_le.trans ?_
  by_cases hm_eq1 : m = 1
  · have hn_le3 : Fintype.card V ≤ 3 := by omega
    have h1_mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩
    have hk1_le : 1 + k 1 ≤ (Fintype.card V : ℝ) :=
      (hexp0 1 h1_mem).one_add_le_card (by norm_num)
    have h5 : 1 + k 1 ≤ 5 := by
      have : (Fintype.card V : ℝ) ≤ 3 := by exact_mod_cast hn_le3
      linarith
    rw [harmonicExpansionSum_def, hm_eq1]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul]
    have hlog_pos : 0 < Real.log (1 + k 1) := Real.log_pos (by linarith [hk_pos 1 h1_mem])
    have hlog_le : Real.log (1 + k 1) ≤ Real.log 5 :=
      Real.log_le_log (by linarith [hk_pos 1 h1_mem]) h5
    calc 1 / (2 * Real.log 5) ≤ 1 / Real.log 5 :=
          div_le_div_of_nonneg_left zero_le_one (Real.log_pos (by norm_num))
            (by linarith [Real.log_pos (show (1 : ℝ) < 5 by norm_num)])
      _ ≤ 1 / Real.log (1 + k 1) := div_le_div_of_nonneg_left zero_le_one hlog_pos hlog_le
  · let a := (m + 1) / 2
    have ha_mem : a ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hka_le : 1 + k a ≤ 5 := by
      obtain ⟨I, _, hI_card⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
          (by simpa [Finset.card_univ] using (show a ≤ Fintype.card V by omega))
      have hex_a := hexp0 a ha_mem I (by rw [hI_card])
      have htot : I.card + (G₀.externalNeighborFinset I).card ≤ Fintype.card V := by
        classical
        rw [← G₀.card_union_externalNeighborFinset I]
        exact Finset.card_le_univ _
      have htotR : (a : ℝ) + ((G₀.externalNeighborFinset I).card : ℝ) ≤ (Fintype.card V : ℝ) := by
        rw [← hI_card]; exact_mod_cast htot
      have hnR : (Fintype.card V : ℝ) ≤ 5 * (a : ℝ) := by
        exact_mod_cast (show Fintype.card V ≤ 5 * a by omega)
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      rw [hI_card] at hex_a
      nlinarith
    have hsub : Finset.Icc a m ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc (by omega) le_rfl
    calc 1 / (2 * Real.log 5)
        = ((1 : ℝ) / 2) / Real.log 5 := by ring
      _ ≤ (((m - a + 1 : ℕ) : ℝ) / (m : ℝ)) / Real.log 5 := by
          refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
          rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega))]
          have hcntR : (m : ℝ) ≤ 2 * ((m - a + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show m ≤ 2 * (m - a + 1) by omega)
          linarith
      _ = ∑ _i ∈ Finset.Icc a m, 1 / ((m : ℝ) * Real.log 5) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show m + 1 - a = m - a + 1 by omega]
          ring
      _ ≤ ∑ i ∈ Finset.Icc a m, 1 / ((i : ℝ) * Real.log (1 + k i)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨hai, him⟩ := Finset.mem_Icc.mp hi
          have hi_mem : i ∈ Finset.Icc 1 m := hsub hi
          have hki_le : k i ≤ k a := hk_anti a ha_mem i (Finset.mem_Icc.mpr ⟨hai, him⟩)
          have hlog_pos : 0 < Real.log (1 + k i) := Real.log_pos (by linarith [hk_pos i hi_mem])
          have hlog_le : Real.log (1 + k i) ≤ Real.log 5 :=
            Real.log_le_log (by linarith [hk_pos i hi_mem]) (by linarith)
          have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
          have himR : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast him
          exact div_le_div_of_nonneg_left zero_le_one (mul_pos hi_pos hlog_pos)
            (mul_le_mul himR hlog_le hlog_pos.le (by positivity))
      _ ≤ harmonicExpansionSum k m := by
          rw [harmonicExpansionSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
            div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
              (Real.log_pos (by linarith [hk_pos i hi])).le)

private lemma expansionTimeSum_unitStep_le {N : ℕ} (hcard : 2 ≤ N) {k : ℕ → ℝ}
    (hk_pos : ∀ i ∈ Finset.Icc 1 (N / 2), 0 < k i) :
    expansionTimeSum
        (fun i ↦ if i = 0 then 1 else if i ≤ N / 2 then (i : ℝ) else (N : ℝ) / 2)
        (fun i ↦ if i ≤ N / 2 then k i else k (N / 2))
        (N / 2 + 1) ≤
      3 * harmonicExpansionSum k (N / 2) := by
  let m := N / 2
  have hm1 : 1 ≤ m := by omega
  let h : ℕ → ℝ := fun i ↦ if i = 0 then 1 else if i ≤ m then (i : ℝ) else (N : ℝ) / 2
  let k' : ℕ → ℝ := fun i ↦ if i ≤ m then k i else k m
  change expansionTimeSum h k' (m + 1) ≤ 3 * harmonicExpansionSum k m
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [expansionTimeSum_def, hsplit, Finset.sum_insert (by simp), Nat.add_sub_cancel]
  have hfirst : ∑ i ∈ Finset.Icc 1 m, Real.log (h i / h (i - 1)) / Real.log (1 + k' i) ≤
      2 * harmonicExpansionSum k m := by
    rw [harmonicExpansionSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨_, him⟩ := Finset.mem_Icc.mp hi
    simp only [k', him, ↓reduceIte]
    have hlog_pos : 0 < Real.log (1 + k i) := Real.log_pos (by linarith [hk_pos i hi])
    by_cases hi_eq1 : i = 1
    · subst hi_eq1
      simp only [h, one_ne_zero, hm1, ↓reduceIte, Nat.sub_self, Nat.cast_one,
        div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.log_one, zero_div]
      exact mul_nonneg zero_le_two
        (div_nonneg zero_le_one (mul_nonneg (by positivity) hlog_pos.le))
    · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have him1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [h, show i ≠ 0 by omega, him, show i - 1 ≠ 0 by omega,
        show i - 1 ≤ m by omega, ↓reduceIte]
      have hratio_le : Real.log ((i : ℝ) / ((i - 1 : ℕ) : ℝ)) ≤ 2 / (i : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hi_pos him1_pos)
        have h2 : (i : ℝ) / ((i - 1 : ℕ) : ℝ) - 1 = 1 / ((i - 1 : ℕ) : ℝ) := by
          rw [div_sub_one him1_pos.ne', Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
          ring
        have h3 : 1 / ((i - 1 : ℕ) : ℝ) ≤ 2 / (i : ℝ) := by
          rw [div_le_div_iff₀ him1_pos hi_pos, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
          have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 2 ≤ i by omega)
          linarith
        exact h1.trans (h2 ▸ h3)
      calc Real.log ((i : ℝ) / ((i - 1 : ℕ) : ℝ)) / Real.log (1 + k i)
          ≤ (2 / (i : ℝ)) / Real.log (1 + k i) :=
            div_le_div_of_nonneg_right hratio_le hlog_pos.le
        _ = 2 * (1 / ((i : ℝ) * Real.log (1 + k i))) := by ring
  have hlast : Real.log (h (m + 1) / h m) / Real.log (1 + k' (m + 1)) ≤
      harmonicExpansionSum k m := by
    have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩
    have hlog_pos : 0 < Real.log (1 + k m) := Real.log_pos (by linarith [hk_pos m hm_mem])
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    simp only [h, k', show m ≠ 0 by omega, le_rfl, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, show ¬ m + 1 ≤ m by omega, ↓reduceIte]
    have hcard_le : (N : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      exact_mod_cast (show N ≤ 2 * m + 1 by omega)
    have hcard_ge : 2 * (m : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.mul_div_le N 2
    have hlog_le : Real.log ((N : ℝ) / 2 / (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hm_pos)).trans ?_
      rw [div_sub_one hm_pos.ne', div_le_div_iff₀ hm_pos (by positivity)]
      nlinarith
    have hterm_le : Real.log ((N : ℝ) / 2 / (m : ℝ)) / Real.log (1 + k m) ≤
        1 / ((m : ℝ) * Real.log (1 + k m)) := by
      calc Real.log ((N : ℝ) / 2 / (m : ℝ)) / Real.log (1 + k m)
          ≤ (1 / (2 * (m : ℝ))) / Real.log (1 + k m) :=
            div_le_div_of_nonneg_right hlog_le hlog_pos.le
        _ ≤ (1 / (m : ℝ)) / Real.log (1 + k m) := by
            refine div_le_div_of_nonneg_right ?_ hlog_pos.le
            exact div_le_div_of_nonneg_left zero_le_one hm_pos (by linarith)
        _ = 1 / ((m : ℝ) * Real.log (1 + k m)) := by ring
    refine hterm_le.trans ?_
    rw [harmonicExpansionSum_def]
    exact Finset.single_le_sum
      (f := fun j : ℕ ↦ 1 / ((j : ℝ) * Real.log (1 + k j)))
      (fun j hj ↦ div_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg j) (Real.log_pos (by linarith [hk_pos j hj])).le)) hm_mem
  linarith

/-- **Explicit Harmonic Unit-Step Expansion Flooding Bound (`2 ≤ |V|`)**: if
`k 1 ≥ ... ≥ k ⌊|V| / 2⌋ > 0` and `G t` is an `(i, k i)`-node expander for every `t < |V| - 1` and
`1 ≤ i ≤ |V| / 2`, then
`floodingTime G ≤ 2 * ⌊3 * harmonicExpansionSum k (|V| / 2)⌋₊ + 4`. -/
theorem floodingTime_le_two_mul_floor_three_mul_harmonicExpansionSum_add_four
    (hcard : 2 ≤ Fintype.card V) {G : ℕ → SimpleGraph V} {k : ℕ → ℝ}
    (hk_pos : ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2), 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2),
      ∀ j ∈ Finset.Icc i (Fintype.card V / 2), k j ≤ k i)
    (hexp : ∀ t < Fintype.card V - 1,
      ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2), (G t).IsNodeExpander (i : ℝ) (k i)) :
    floodingTime G ≤
      ((2 * Nat.floor (3 * harmonicExpansionSum k (Fintype.card V / 2)) + 4 : ℕ) : ℕ∞) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let m := Fintype.card V / 2
  have hm1 : 1 ≤ m := by omega
  let h : ℕ → ℝ := fun i ↦
    if i = 0 then 1 else if i ≤ m then (i : ℝ) else (Fintype.card V : ℝ) / 2
  let k' : ℕ → ℝ := fun i ↦ if i ≤ m then k i else k m
  have hh0 : h 0 = 1 := rfl
  have hhs : h (m + 1) = (Fintype.card V : ℝ) / 2 := by simp [h]
  have hmono : ∀ i ∈ Finset.Icc 1 (m + 1), h (i - 1) ≤ h i := by
    intro i hi
    obtain ⟨_, him1⟩ := Finset.mem_Icc.mp hi
    by_cases hi_eq1 : i = 1
    · subst hi_eq1; simp [h, hm1]
    · by_cases hi_le : i ≤ m
      · simp only [h, show i - 1 ≠ 0 by omega, show i - 1 ≤ m by omega,
          show i ≠ 0 by omega, hi_le, ↓reduceIte]
        exact_mod_cast (by omega : i - 1 ≤ i)
      · have hi_eq : i = m + 1 := by omega
        subst hi_eq
        simp only [h, Nat.add_sub_cancel, show m ≠ 0 by omega, le_rfl, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, show ¬ m + 1 ≤ m by omega, ↓reduceIte]
        have h2mR : 2 * (m : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Nat.mul_div_le (Fintype.card V) 2
        linarith
  have hk'_pos : ∀ i ∈ Finset.Icc 1 (m + 1), 0 < k' i := fun i hi ↦ by
    dsimp [k']; split_ifs with hle
    · exact hk_pos i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hle⟩)
    · exact hk_pos m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩)
  have hk'_anti : ∀ i ∈ Finset.Icc 1 (m + 1), ∀ j ∈ Finset.Icc i (m + 1), k' j ≤ k' i := by
    intro i hi j hj
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hij, _⟩ := Finset.mem_Icc.mp hj
    dsimp [k']; split_ifs with hjm him him2
    · exact hk_anti i (Finset.mem_Icc.mpr ⟨hi1, him⟩) j (Finset.mem_Icc.mpr ⟨hij, hjm⟩)
    · omega
    · exact hk_anti i (Finset.mem_Icc.mpr ⟨hi1, him2⟩) m (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    · exact le_rfl
  have hexp' : ∀ t < Fintype.card V - 1,
      ∀ i ∈ Finset.Icc 1 (m + 1), (G t).IsNodeExpander (h i) (k' i) := by
    intro t ht i hi
    obtain ⟨hi1, him1⟩ := Finset.mem_Icc.mp hi
    by_cases hle : i ≤ m
    · simp only [h, k', show i ≠ 0 by omega, hle, ↓reduceIte]
      exact hexp t ht i (Finset.mem_Icc.mpr ⟨hi1, hle⟩)
    · have hi_eq : i = m + 1 := by omega
      subst hi_eq
      simp only [h, k', Nat.add_eq_zero_iff, one_ne_zero, and_false,
        show ¬ m + 1 ≤ m by omega, ↓reduceIte]
      intro I hI
      have h2I : 2 * I.card ≤ Fintype.card V := by
        have : 2 * (I.card : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
        exact_mod_cast this
      exact hexp t ht m (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩) I
        (by exact_mod_cast (show I.card ≤ m by omega))
  have hsum_le : expansionTimeSum h k' (m + 1) ≤ 3 * harmonicExpansionSum k m :=
    expansionTimeSum_unitStep_le hcard hk_pos
  have hbase := floodingTime_le_two_mul_floor_expansionTimeSum_add_four
    (by omega) hh0 hmono hhs hk'_pos hk'_anti hexp'
  have hfloor : Nat.floor (expansionTimeSum h k' (m + 1)) ≤
      Nat.floor (3 * harmonicExpansionSum k m) := Nat.floor_mono hsum_le
  exact hbase.trans (by exact_mod_cast (show
    2 * Nat.floor (expansionTimeSum h k' (m + 1)) + 4 ≤
      2 * Nat.floor (3 * harmonicExpansionSum k m) + 4 by omega))

/-- **Harmonic Unit-Step Expansion Flooding Bound (`2 ≤ |V|`)**: if `k 1 ≥ ... ≥ k ⌊|V| / 2⌋ > 0`
and `G t` is an `(i, k i)`-node expander for every `t < |V| - 1` and `1 ≤ i ≤ |V| / 2`, then there
exists `B : ℕ` with `floodingTime G ≤ B` and `B ≤ 22 * harmonicExpansionSum k (|V| / 2)`. -/
theorem exists_floodingTime_le_mul_harmonicExpansionSum
    (hcard : 2 ≤ Fintype.card V) {G : ℕ → SimpleGraph V} {k : ℕ → ℝ}
    (hk_pos : ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2), 0 < k i)
    (hk_anti : ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2),
      ∀ j ∈ Finset.Icc i (Fintype.card V / 2), k j ≤ k i)
    (hexp : ∀ t < Fintype.card V - 1,
      ∀ i ∈ Finset.Icc 1 (Fintype.card V / 2), (G t).IsNodeExpander (i : ℝ) (k i)) :
    ∃ B : ℕ, floodingTime G ≤ (B : ℕ∞) ∧
      (B : ℝ) ≤ 22 * harmonicExpansionSum k (Fintype.card V / 2) := by
  let H := harmonicExpansionSum k (Fintype.card V / 2)
  have hlb : (1 : ℝ) / 4 ≤ H := one_fourth_le_harmonicExpansionSum (G₀ := G 0) hcard hk_pos hk_anti
    (fun i hi ↦ hexp 0 (by omega) i hi)
  refine ⟨2 * Nat.floor (3 * H) + 4,
    floodingTime_le_two_mul_floor_three_mul_harmonicExpansionSum_add_four hcard hk_pos hk_anti
      hexp, ?_⟩
  have hfl : (Nat.floor (3 * H) : ℝ) ≤ 3 * H := Nat.floor_le (by linarith)
  push_cast
  linarith

end NodeExpansionAndFlooding

end SimpleGraph
