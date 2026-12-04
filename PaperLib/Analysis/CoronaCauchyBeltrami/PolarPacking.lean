/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.PolarHalving


/-!
# Polar Dyadic Stopping-Time Decomposition and Boundary Carleson Packing

This module builds the top-down `{IN, OUT}` polar stopping-time decomposition of the unit disk
associated to a function `B : ℂ → ℂ` and general outer/inner thresholds `ε, ε₁ : ℝ` (with
`ε₁ ≤ ε`), and proves (all under standard Lean axioms):

1. **Polar dyadic tree combinatorics**: ancestor maps (`polarAnc`), finite polar grids
   (`polarGrid`), circular angular neighbors (`polarLeftNbr`, `polarRightNbr`), pairwise
   non-nested descendant length packing (`sum_polarLen_le_of_pairwise_not_desc`), and the
   geometric tail bound (`sum_polarLen_Ico_le`).
2. **Transition Carleson bounds** (`polar_transition_bounds_of_halving`,
   `polar_transition_bounds`): downward induction bounds both `OUT → IN` and `IN → OUT`
   transitions strictly inside any polar dyadic box `I₀` by `2 * polarLen I₀.1`, abstractly from
   any polar halving hypothesis at `(ε, ε₁)` and concretely for finite Blaschke products with
   `ε₁ = ε ^ 200000` via `Complex.polar_halving_lemma`.
3. **Combinatorial boundary Carleson bound** (`polar_bdry_sum_le_transitions`,
   `polar_bdry_carleson_sum`): the lengths of combinatorial boundary boxes `IsPolarBdry` inside
   any `I₀` are controlled linearly by `polarLen I₀.1` and the interior transition sums, giving
   at most `28 * polarLen I₀.1` for finite Blaschke products.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Real

namespace PaperLib.Analysis.CoronaCauchyBeltrami

/-! ### 1. Polar Dyadic Combinatorics and `{IN, OUT}` Stopping-Time Recursion -/

section PolarCombinatorics

private theorem sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private theorem sum_biUnion_le {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le fun b _ ↦ hf b).trans (add_le_add le_rfl ih)

/-- Level-`m` dyadic ancestor of `b = (k, j)` (for `m ≤ k`). -/
@[expose] public def polarAnc (b : ℕ × ℕ) (m : ℕ) : ℕ × ℕ := (m, b.2 / 2 ^ (b.1 - m))

/-- Finite grid of valid polar boxes `(k, j)` with `3 ≤ k < K` and `j < 2 ^ k`. -/
@[expose] public def polarGrid (K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 3 K).biUnion fun k ↦ (Finset.range (2 ^ k)).image fun j ↦ (k, j)

/-- Circular left neighbor index at level `k`. -/
@[expose] public def polarLeftNbr (k j : ℕ) : ℕ := (j + 2 ^ k - 1) % 2 ^ k

/-- Circular right neighbor index at level `k`. -/
@[expose] public def polarRightNbr (k j : ℕ) : ℕ := (j + 1) % 2 ^ k

/-- The polar grid at cutoff `0` is empty. -/
@[simp] public lemma polarGrid_zero : polarGrid 0 = ∅ := by simp [polarGrid]

/-- Membership characterization for `polarGrid K`. -/
public theorem mem_polarGrid_iff {K : ℕ} {b : ℕ × ℕ} :
    b ∈ polarGrid K ↔ 3 ≤ b.1 ∧ b.1 < K ∧ b.2 < 2 ^ b.1 := by
  simp only [polarGrid, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, j, hj, rfl⟩
    exact ⟨hk1, hk2, hj⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨b.1, ⟨h1, h2⟩, b.2, h3, rfl⟩

/-- The circular left neighbor index at level `k` is strictly less than `2 ^ k`. -/
public theorem polarLeftNbr_lt (k j : ℕ) : polarLeftNbr k j < 2 ^ k :=
  Nat.mod_lt _ (by positivity)

/-- The circular right neighbor index at level `k` is strictly less than `2 ^ k`. -/
public theorem polarRightNbr_lt (k j : ℕ) : polarRightNbr k j < 2 ^ k :=
  Nat.mod_lt _ (by positivity)

/-- At `j = 0`, the circular left neighbor wraps around to `2 ^ k - 1`. -/
public theorem polarLeftNbr_zero (k : ℕ) : polarLeftNbr k 0 = 2 ^ k - 1 := by
  unfold polarLeftNbr
  simp [Nat.mod_eq_of_lt (Nat.sub_lt (by positivity : 0 < 2 ^ k) Nat.zero_lt_one)]

/-- For `1 ≤ j < 2 ^ k`, the circular left neighbor is `j - 1`. -/
public theorem polarLeftNbr_of_pos {k j : ℕ} (hj0 : 1 ≤ j) (hj : j < 2 ^ k) :
    polarLeftNbr k j = j - 1 := by
  unfold polarLeftNbr
  have h1 : j + 2 ^ k - 1 = (j - 1) + 2 ^ k := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- When `j + 1 = 2 ^ k`, the circular right neighbor wraps around to `0`. -/
public theorem polarRightNbr_of_add_one_eq {k j : ℕ} (h : j + 1 = 2 ^ k) :
    polarRightNbr k j = 0 := by
  unfold polarRightNbr
  rw [h, Nat.mod_self]

/-- When `j + 1 < 2 ^ k`, the circular right neighbor is `j + 1`. -/
public theorem polarRightNbr_of_add_one_lt {k j : ℕ} (h : j + 1 < 2 ^ k) :
    polarRightNbr k j = j + 1 := by
  unfold polarRightNbr
  exact Nat.mod_eq_of_lt h

/-- The level-`b.1` ancestor of `b` is `b` itself. -/
public theorem polarAnc_self (b : ℕ × ℕ) : polarAnc b b.1 = b := by
  ext <;> simp [polarAnc]

/-- Every box `b` is a descendant of its level-`m` ancestor for `m ≤ b.1`. -/
public theorem isDesc_polarAnc {b : ℕ × ℕ} {m : ℕ} (hm : m ≤ b.1) :
    IsDesc b (polarAnc b m) := by
  refine ⟨hm, ?_, ?_⟩
  · simpa [polarAnc] using Nat.div_mul_le_self b.2 (2 ^ (b.1 - m))
  · dsimp [polarAnc]
    have hpos : 0 < 2 ^ (b.1 - m) := by positivity
    have := Nat.lt_div_mul_add (a := b.2) hpos
    linarith

/-- If `b` is a descendant of `a`, then the level-`a.1` ancestor of `b` equals `a`. -/
public theorem polarAnc_eq_of_isDesc {b a : ℕ × ℕ} (h : IsDesc b a) :
    polarAnc b a.1 = a := by
  ext
  · rfl
  · dsimp [polarAnc]
    have hpos : 0 < 2 ^ (b.1 - a.1) := by positivity
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr h.2.2)
    · exact (Nat.le_div_iff_mul_le hpos).mpr h.2.1

/-- An intermediate ancestor `polarAnc b m` (`a.1 ≤ m ≤ b.1`) of a descendant `b` of `a` is
still a descendant of `a`. -/
public theorem polarAnc_isDesc {b a : ℕ × ℕ} {m : ℕ} (hba : IsDesc b a) (h1 : a.1 ≤ m)
    (h2 : m ≤ b.1) : IsDesc (polarAnc b m) a := by
  have hpow : 2 ^ (b.1 - a.1) = 2 ^ (m - a.1) * 2 ^ (b.1 - m) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (b.1 - m) := by positivity
  refine ⟨h1, ?_, ?_⟩
  · dsimp [polarAnc]
    rw [Nat.le_div_iff_mul_le hpos, mul_assoc, ← hpow]
    exact hba.2.1
  · dsimp [polarAnc]
    rw [Nat.div_lt_iff_lt_mul hpos, mul_assoc, ← hpow]
    exact hba.2.2

/-- The level-`(m - 1)` ancestor of `b` is the dyadic parent of its level-`m` ancestor. -/
public theorem polarAnc_pred {b : ℕ × ℕ} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ b.1) :
    polarAnc b (m - 1) = (m - 1, (polarAnc b m).2 / 2) := by
  ext
  · rfl
  · dsimp [polarAnc]
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    congr 2; omega

/-- Antisymmetry of the polar dyadic descendant relation `IsDesc`. -/
public theorem isDesc_antisymm {a b : ℕ × ℕ} (hab : IsDesc a b) (hba : IsDesc b a) : a = b := by
  have h1 : a.1 = b.1 := le_antisymm hba.1 hab.1
  ext
  · exact h1
  · have := polarAnc_eq_of_isDesc hab
    rw [← h1, polarAnc_self] at this
    exact congrArg Prod.snd this

/-- A box `b` is a descendant of `a` iff it is a strict descendant of `a` or equals `a`. -/
public theorem isDesc_iff_strict_or_eq {b a : ℕ × ℕ} :
    IsDesc b a ↔ IsStrictDesc b a ∨ b = a := by
  constructor
  · intro h
    by_cases hlt : a.1 < b.1
    · exact Or.inl ⟨hlt, h.2.1, h.2.2⟩
    · right
      have heq : a.1 = b.1 := le_antisymm h.1 (not_lt.mp hlt)
      have := polarAnc_eq_of_isDesc h
      rw [heq, polarAnc_self] at this
      exact this
  · rintro (h | rfl)
    · exact isDesc_of_isStrictDesc h
    · exact isDesc_refl _

/-- Taking an ancestor preserves the angular index upper bound `j < 2 ^ k`. -/
public theorem polarAnc_lt_pow {b : ℕ × ℕ} {m : ℕ} (hb : b.2 < 2 ^ b.1) (hm : m ≤ b.1) :
    (polarAnc b m).2 < 2 ^ m := by
  dsimp [polarAnc]
  rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (b.1 - m)), ← pow_add]
  have h1 : m + (b.1 - m) = b.1 := by omega
  rwa [h1]

/-- For a finite family `G` of pairwise non-nested descendants of `I₀`,
`∑ J ∈ G, polarLen J.1 ≤ polarLen I₀.1`. -/
public theorem sum_polarLen_le_of_pairwise_not_desc {I₀ : ℕ × ℕ} {G : Finset (ℕ × ℕ)}
    (hG_desc : ∀ J ∈ G, IsDesc J I₀)
    (hG_disj : ∀ J₁ ∈ G, ∀ J₂ ∈ G, J₁ ≠ J₂ → ¬ IsDesc J₁ J₂) :
    ∑ J ∈ G, polarLen J.1 ≤ polarLen I₀.1 := by
  classical
  set M : ℕ := max I₀.1 (G.sup Prod.fst)
  have hI₀_le : I₀.1 ≤ M := le_max_left _ _
  have hJ_le : ∀ J ∈ G, J.1 ≤ M := fun J hJ ↦
    le_trans (Finset.le_sup (f := Prod.fst) hJ) (le_max_right _ _)
  let D : ℕ × ℕ → Finset ℕ := fun J ↦
    Finset.Ico (J.2 * 2 ^ (M - J.1)) ((J.2 + 1) * 2 ^ (M - J.1))
  have hD_card : ∀ J : ℕ × ℕ, (D J).card = 2 ^ (M - J.1) := fun J ↦ by
    dsimp [D]; rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
  have hD_sub : ∀ J ∈ G, D J ⊆ D I₀ := by
    intro J hJ x hx
    simp only [D, Finset.mem_Ico] at hx ⊢
    have hdesc := hG_desc J hJ
    have hpow : 2 ^ (M - I₀.1) = 2 ^ (J.1 - I₀.1) * 2 ^ (M - J.1) := by
      rw [← pow_add]; congr 1
      have := hdesc.1; have := hJ_le J hJ; omega
    constructor
    · rw [hpow, ← mul_assoc]
      exact (Nat.mul_le_mul_right _ hdesc.2.1).trans hx.1
    · rw [hpow, ← mul_assoc]
      have hlt : J.2 + 1 ≤ (I₀.2 + 1) * 2 ^ (J.1 - I₀.1) := hdesc.2.2
      exact hx.2.trans_le (Nat.mul_le_mul_right _ hlt)
  have hD_disj : Set.PairwiseDisjoint (G : Set (ℕ × ℕ)) D := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [D, Finset.mem_Ico] at hx₁ hx₂
    have hx_desc₁ : IsDesc (M, x) J₁ := ⟨hJ_le J₁ hJ₁, hx₁.1, hx₁.2⟩
    have hx_desc₂ : IsDesc (M, x) J₂ := ⟨hJ_le J₂ hJ₂, hx₂.1, hx₂.2⟩
    rcases le_total J₁.1 J₂.1 with hle | hle
    · have ha1 : polarAnc (M, x) J₁.1 = J₁ := polarAnc_eq_of_isDesc hx_desc₁
      have ha2 : polarAnc (M, x) J₂.1 = J₂ := polarAnc_eq_of_isDesc hx_desc₂
      have hdesc : IsDesc J₂ J₁ := by
        rw [← ha2]
        exact polarAnc_isDesc hx_desc₁ hle (hJ_le J₂ hJ₂)
      exact hG_disj J₂ hJ₂ J₁ hJ₁ hne.symm hdesc
    · have ha1 : polarAnc (M, x) J₁.1 = J₁ := polarAnc_eq_of_isDesc hx_desc₁
      have hdesc : IsDesc J₁ J₂ := by
        rw [← ha1]
        exact polarAnc_isDesc hx_desc₂ hle (hJ_le J₁ hJ₁)
      exact hG_disj J₁ hJ₁ J₂ hJ₂ hne hdesc
  have hcard_le : ∑ J ∈ G, 2 ^ (M - J.1) ≤ 2 ^ (M - I₀.1) := by
    calc ∑ J ∈ G, 2 ^ (M - J.1)
        = ∑ J ∈ G, (D J).card := Finset.sum_congr rfl fun J _ ↦ (hD_card J).symm
      _ = (G.biUnion D).card := (Finset.card_biUnion hD_disj).symm
      _ ≤ (D I₀).card := Finset.card_le_card (Finset.biUnion_subset.mpr hD_sub)
      _ = 2 ^ (M - I₀.1) := hD_card I₀
  have hreal : ∑ J ∈ G, ((2 : ℝ) ^ (M - J.1)) ≤ (2 : ℝ) ^ (M - I₀.1) := by
    exact_mod_cast hcard_le
  have hmul := mul_le_mul_of_nonneg_right hreal (polarLen_pos M).le
  rw [Finset.sum_mul] at hmul
  calc ∑ J ∈ G, polarLen J.1
      = ∑ J ∈ G, (2 : ℝ) ^ (M - J.1) * polarLen M :=
        Finset.sum_congr rfl fun J hJ ↦ polarLen_eq_pow_mul (hJ_le J hJ)
    _ ≤ (2 : ℝ) ^ (M - I₀.1) * polarLen M := hmul
    _ = polarLen I₀.1 := (polarLen_eq_pow_mul hI₀_le).symm

/-- Geometric tail bound `∑ k ∈ Ico m K, polarLen k ≤ 2 * polarLen m`. -/
public theorem sum_polarLen_Ico_le (m K : ℕ) :
    ∑ k ∈ Finset.Ico m K, polarLen k ≤ 2 * polarLen m := by
  by_cases hmK : K ≤ m
  · rw [Finset.Ico_eq_empty_of_le hmK, Finset.sum_empty]
    linarith [polarLen_pos m]
  · push Not at hmK
    have hsplit : ∀ d : ℕ,
        ∑ k ∈ Finset.Ico m (m + d), polarLen k ≤ 2 * polarLen m - 2 * polarLen (m + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
        have hstep : polarLen (m + d) = 2 * polarLen (m + d + 1) := by
          rw [polarLen_succ]; ring
        linarith
    have hEq : m + (K - m) = K := by omega
    have h1 := hsplit (K - m)
    rw [hEq] at h1
    linarith [polarLen_pos K]

/-- Top-down `{IN, OUT}` polar stopping-time classification for `B` with outer threshold `ε`
and inner threshold `ε₁`. -/
@[expose] public def PolarIsIn (B : ℂ → ℂ) (ε ε₁ : ℝ) : ℕ → ℕ → Prop
  | 0, _ => False
  | 1, _ => False
  | 2, _ => False
  | 3, j => ∀ z ∈ polarBox 3 j, ‖B z‖ < ε₁
  | k + 4, j =>
      (PolarIsIn B ε ε₁ (k + 3) (j / 2) ∧ ∀ z ∈ polarBox (k + 4) j, ‖B z‖ < ε) ∨
      (¬ PolarIsIn B ε ε₁ (k + 3) (j / 2) ∧ ∀ z ∈ polarBox (k + 4) j, ‖B z‖ < ε₁)

/-- Transition from an `OUT` parent to an `IN` child under thresholds `(ε, ε₁)`. -/
@[expose] public def IsOutToIn (B : ℂ → ℂ) (ε ε₁ : ℝ) (b : ℕ × ℕ) : Prop :=
  4 ≤ b.1 ∧ PolarIsIn B ε ε₁ b.1 b.2 ∧ ¬ PolarIsIn B ε ε₁ (b.1 - 1) (b.2 / 2)

/-- Transition from an `IN` parent to an `OUT` child under thresholds `(ε, ε₁)`. -/
@[expose] public def IsInToOut (B : ℂ → ℂ) (ε ε₁ : ℝ) (b : ℕ × ℕ) : Prop :=
  4 ≤ b.1 ∧ ¬ PolarIsIn B ε ε₁ b.1 b.2 ∧ PolarIsIn B ε ε₁ (b.1 - 1) (b.2 / 2)

/-- Every `IN` polar box has level at least `3`. -/
public theorem polarIsIn_imp_level_ge {B : ℂ → ℂ} {ε ε₁ : ℝ} {k j : ℕ}
    (h : PolarIsIn B ε ε₁ k j) : 3 ≤ k := by
  match k with
  | 0 | 1 | 2 => simp [PolarIsIn] at h
  | k + 3 => omega

/-- On any `IN` polar box (with `ε₁ ≤ ε`), `‖B z‖ < ε` everywhere in the box. -/
public theorem polarIsIn_imp_norm_lt {B : ℂ → ℂ} {ε ε₁ : ℝ} (hε₁ : ε₁ ≤ ε)
    {k j : ℕ} (h : PolarIsIn B ε ε₁ k j) : ∀ z ∈ polarBox k j, ‖B z‖ < ε := by
  match k with
  | 0 | 1 | 2 => simp [PolarIsIn] at h
  | 3 =>
    intro z hz
    exact lt_of_lt_of_le (h z hz) hε₁
  | k + 4 =>
    rcases h with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · exact hlt
    · intro z hz; exact lt_of_lt_of_le (hlt z hz) hε₁

/-- At an `OUT → IN` transition box `b`, `‖B z‖ < ε₁` everywhere in `polarBox b.1 b.2`. -/
public theorem isOutToIn_imp_norm_lt {B : ℂ → ℂ} {ε ε₁ : ℝ} {b : ℕ × ℕ}
    (h : IsOutToIn B ε ε₁ b) : ∀ z ∈ polarBox b.1 b.2, ‖B z‖ < ε₁ := by
  rcases b with ⟨k, j⟩
  rcases h with ⟨hk, hin, hout⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hin hout ⊢
  simp only [PolarIsIn] at hin hout
  rcases hin with ⟨hp, _⟩ | ⟨_, hsmall⟩
  · exact absurd hp hout
  · exact hsmall

/-- At an `IN → OUT` transition box `b`, there is a point `z ∈ polarBox b.1 b.2` with `ε ≤ ‖B z‖`.
-/
public theorem isInToOut_imp_exists_ge {B : ℂ → ℂ} {ε ε₁ : ℝ} {b : ℕ × ℕ}
    (h : IsInToOut B ε ε₁ b) : ∃ z ∈ polarBox b.1 b.2, ε ≤ ‖B z‖ := by
  rcases b with ⟨k, j⟩
  rcases h with ⟨hk, hout, hin⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hin hout ⊢
  simp only [PolarIsIn] at hin hout
  by_contra hno
  push Not at hno
  exact hout (Or.inl ⟨hin, hno⟩)

/-- Any `OUT` polar box of level `k ≥ 3` (with `ε₁ ≤ ε`) contains a point where `ε₁ ≤ ‖B z‖`. -/
public theorem not_polarIsIn_imp_exists_ge {B : ℂ → ℂ} {ε ε₁ : ℝ} (hε₁ : ε₁ ≤ ε)
    {k j : ℕ} (hk : 3 ≤ k) (h : ¬ PolarIsIn B ε ε₁ k j) :
    ∃ z ∈ polarBox k j, ε₁ ≤ ‖B z‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  cases m with
  | zero =>
    simp only [PolarIsIn] at h
    push Not at h
    exact h
  | succ m =>
    rw [show 3 + (m + 1) = m + 4 by omega] at h ⊢
    by_cases hp : PolarIsIn B ε ε₁ (m + 3) (j / 2)
    · have hno : ¬ ∀ z ∈ polarBox (m + 4) j, ‖B z‖ < ε := fun hall ↦
        h (Or.inl ⟨hp, hall⟩)
      push Not at hno
      rcases hno with ⟨z, hz, hge⟩
      exact ⟨z, hz, hε₁.trans hge⟩
    · have hno : ¬ ∀ z ∈ polarBox (m + 4) j, ‖B z‖ < ε₁ := fun hall ↦
        h (Or.inr ⟨hp, hall⟩)
      push Not at hno
      exact hno

/-- If `ε ≤ ‖B z‖` near the boundary (`1 - polarLen K_max ≤ ‖z‖`) and `ε₁ ≤ ε`, then no polar
box of level `k ≥ K_max` is `IN`. -/
public theorem polarIsIn_false_of_ge_Kmax {B : ℂ → ℂ} {ε ε₁ : ℝ} (hε₁ : ε₁ ≤ ε)
    {K_max : ℕ} (hK : 3 ≤ K_max)
    (hbig : ∀ z ∈ ball (0 : ℂ) 1, 1 - polarLen K_max ≤ ‖z‖ → ε ≤ ‖B z‖)
    {k j : ℕ} (hk : K_max ≤ k) : ¬ PolarIsIn B ε ε₁ k j := by
  intro hin
  have hk3 : 3 ≤ k := le_trans hK hk
  have hzc_mem : polarBoxCenter k j ∈ polarBox k j :=
    ball_polarBoxCenter_subset_polarBox hk3 (mem_ball_self (by have := polarLen_pos k; positivity))
  have hzc_ball : polarBoxCenter k j ∈ ball (0 : ℂ) 1 := polarBoxCenter_mem_ball hk3
  have hlen_le : polarLen k ≤ polarLen K_max := by
    rw [polarLen_eq_pow_mul hk]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - K_max) := one_le_pow₀ (by norm_num)
    nlinarith [polarLen_pos k]
  have hzc_ge : 1 - polarLen K_max ≤ ‖polarBoxCenter k j‖ := by
    rw [polarBoxCenter_norm hk3]; linarith [polarLen_pos k]
  have hge := hbig (polarBoxCenter k j) hzc_ball hzc_ge
  have hlt := polarIsIn_imp_norm_lt hε₁ hin (polarBoxCenter k j) hzc_mem
  linarith

/-! ### 2. Downward Induction for `OUT → IN` and `IN → OUT` Transitions -/

private theorem exists_minimal_transition_above {P : ℕ × ℕ → Prop} {I₀ b : ℕ × ℕ}
    (hb : IsStrictDesc b I₀) (hPb : P b) :
    ∃ J : ℕ × ℕ, IsStrictDesc J I₀ ∧ IsDesc b J ∧ P J ∧
      ∀ m : ℕ, I₀.1 < m → m < J.1 → ¬ P (polarAnc J m) := by
  classical
  let S : Finset ℕ := (Finset.Ioc I₀.1 b.1).filter fun m ↦ P (polarAnc b m)
  have hS_ne : S.Nonempty := by
    refine ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hb.1, le_rfl⟩, ?_⟩⟩
    rwa [polarAnc_self]
  let m₀ := S.min' hS_ne
  have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hS_ne
  have hm₀_Ioc : I₀.1 < m₀ ∧ m₀ ≤ b.1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₀_mem).1
  have hm₀_P : P (polarAnc b m₀) := (Finset.mem_filter.mp hm₀_mem).2
  refine ⟨polarAnc b m₀, ?_, isDesc_polarAnc hm₀_Ioc.2, hm₀_P, ?_⟩
  · have hd := polarAnc_isDesc (isDesc_of_isStrictDesc hb) hm₀_Ioc.1.le hm₀_Ioc.2
    exact ⟨hm₀_Ioc.1, hd.2.1, hd.2.2⟩
  · intro m hm1 hm2 hPm
    have hanc_eq : polarAnc (polarAnc b m₀) m = polarAnc b m := by
      have hd1 : IsDesc b (polarAnc b m₀) := isDesc_polarAnc hm₀_Ioc.2
      have hd2 : IsDesc (polarAnc b m₀) (polarAnc b m) := by
        have hbm : IsDesc b (polarAnc b m) := isDesc_polarAnc (le_trans hm2.le hm₀_Ioc.2)
        exact polarAnc_isDesc hbm hm2.le hm₀_Ioc.2
      exact polarAnc_eq_of_isDesc hd2
    rw [hanc_eq] at hPm
    have hm_S : m ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm1, le_trans hm2.le hm₀_Ioc.2⟩, hPm⟩
    have hle : m₀ ≤ m := Finset.min'_le S m hm_S
    dsimp [polarAnc] at hm2; omega

/-- **Abstract Transition Carleson Bounds**: given any function `B : ℂ → ℂ` and thresholds
`ε, ε₁ : ℝ` satisfying the polar halving property at `(ε, ε₁)`, inside any polar box `I₀`
(`3 ≤ I₀.1`, `I₀.2 < 2 ^ I₀.1`), the lengths of strict descendants in `polarGrid K_grid` where
`{IN, OUT}` flips are bounded by `polarLen I₀.1` or `2 * polarLen I₀.1`, depending on the state
of `I₀`. -/
public theorem polar_transition_bounds_of_halving (B : ℂ → ℂ) {ε ε₁ : ℝ}
    (hhalv : ∀ I₀ : ℕ × ℕ, 3 ≤ I₀.1 → I₀.2 < 2 ^ I₀.1 →
      (∃ z₀ ∈ polarBox I₀.1 I₀.2, ε ≤ ‖B z₀‖) →
      ∀ G : Finset (ℕ × ℕ),
        (∀ J ∈ G, IsStrictDesc J I₀) →
        (∀ J₁ ∈ G, ∀ J₂ ∈ G, J₁ ≠ J₂ → ¬ IsDesc J₁ J₂) →
        (∀ J ∈ G, ∀ z ∈ polarBox J.1 J.2, ‖B z‖ ≤ ε₁) →
        ∑ J ∈ G, polarLen J.1 ≤ (1 / 2 : ℝ) * polarLen I₀.1)
    (K_grid : ℕ) {I₀ : ℕ × ℕ} (hk₀ : 3 ≤ I₀.1) (hj₀ : I₀.2 < 2 ^ I₀.1)
    [DecidablePred (IsOutToIn B ε ε₁)] [DecidablePred (IsInToOut B ε ε₁)] :
    (PolarIsIn B ε ε₁ I₀.1 I₀.2 →
      (∑ b ∈ (polarGrid K_grid).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn B ε ε₁ b),
          polarLen b.1 ≤ polarLen I₀.1) ∧
      (∑ b ∈ (polarGrid K_grid).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut B ε ε₁ b),
          polarLen b.1 ≤ 2 * polarLen I₀.1)) ∧
    (¬ PolarIsIn B ε ε₁ I₀.1 I₀.2 → (∃ z ∈ polarBox I₀.1 I₀.2, ε ≤ ‖B z‖) →
      (∑ b ∈ (polarGrid K_grid).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn B ε ε₁ b),
          polarLen b.1 ≤ polarLen I₀.1) ∧
      (∑ b ∈ (polarGrid K_grid).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut B ε ε₁ b),
          polarLen b.1 ≤ polarLen I₀.1)) ∧
    ((∑ b ∈ (polarGrid K_grid).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn B ε ε₁ b),
        polarLen b.1 ≤ 2 * polarLen I₀.1) ∧
     (∑ b ∈ (polarGrid K_grid).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut B ε ε₁ b),
        polarLen b.1 ≤ 2 * polarLen I₀.1)) := by
  let As : ℕ × ℕ → ℝ := fun I₀ ↦
    ∑ b ∈ (polarGrid K_grid).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn B ε ε₁ b), polarLen b.1
  let Bs : ℕ × ℕ → ℝ := fun I₀ ↦
    ∑ b ∈ (polarGrid K_grid).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut B ε ε₁ b), polarLen b.1
  suffices hmain : ∀ d : ℕ, ∀ I₀ : ℕ × ℕ, K_grid - I₀.1 = d → 3 ≤ I₀.1 → I₀.2 < 2 ^ I₀.1 →
      (PolarIsIn B ε ε₁ I₀.1 I₀.2 → As I₀ ≤ polarLen I₀.1 ∧ Bs I₀ ≤ 2 * polarLen I₀.1) ∧
      (¬ PolarIsIn B ε ε₁ I₀.1 I₀.2 → (∃ z ∈ polarBox I₀.1 I₀.2, ε ≤ ‖B z‖) →
        As I₀ ≤ polarLen I₀.1 ∧ Bs I₀ ≤ polarLen I₀.1) ∧
      (As I₀ ≤ 2 * polarLen I₀.1 ∧ Bs I₀ ≤ 2 * polarLen I₀.1) by
    exact hmain (K_grid - I₀.1) I₀ rfl hk₀ hj₀
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro I₀ hd hk₀ hj₀
    by_cases htop : K_grid ≤ I₀.1
    · have hemptyA : (polarGrid K_grid).filter
          (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn B ε ε₁ b) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
          mem_polarGrid_iff]
        rintro ⟨_, hbK, _⟩ hdesc; have := hdesc.1; omega
      have hemptyB : (polarGrid K_grid).filter
          (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut B ε ε₁ b) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
          mem_polarGrid_iff]
        rintro ⟨_, hbK, _⟩ hdesc; have := hdesc.1; omega
      have hA0 : As I₀ = 0 := by dsimp [As]; rw [hemptyA, Finset.sum_empty]
      have hB0 : Bs I₀ = 0 := by dsimp [Bs]; rw [hemptyB, Finset.sum_empty]
      have hL : 0 < polarLen I₀.1 := polarLen_pos I₀.1
      refine ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ _ ↦ ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩
    · push Not at htop
      -- Helper to partition a filtered set by a pairwise non-nested minimal family `G`.
      have hsum_biUnion_strict :
          ∀ (G : Finset (ℕ × ℕ)) (Q : ℕ × ℕ → Prop) [DecidablePred Q],
            (∀ J₁ ∈ G, ∀ J₂ ∈ G, J₁ ≠ J₂ → ¬ IsDesc J₁ J₂) →
            (∑ J ∈ G, ∑ b ∈ (polarGrid K_grid).filter
                (fun b ↦ IsStrictDesc b J ∧ Q b), polarLen b.1) =
              ∑ b ∈ G.biUnion (fun J ↦ (polarGrid K_grid).filter
                (fun b ↦ IsStrictDesc b J ∧ Q b)), polarLen b.1 := by
        intro G Q _ hdisj
        symm
        refine Finset.sum_biUnion fun J₁ hJ₁ J₂ hJ₂ hne ↦ ?_
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro b hb₁ hb₂
        have hd₁ := (Finset.mem_filter.mp hb₁).2.1
        have hd₂ := (Finset.mem_filter.mp hb₂).2.1
        rcases le_total J₁.1 J₂.1 with hle | hle
        · have hanc : polarAnc b J₂.1 = J₂ := polarAnc_eq_of_isDesc (isDesc_of_isStrictDesc hd₂)
          have h21 : IsDesc J₂ J₁ := by
            rw [← hanc]
            exact polarAnc_isDesc (isDesc_of_isStrictDesc hd₁) hle hd₂.1.le
          exact hdisj J₂ hJ₂ J₁ hJ₁ hne.symm h21
        · have hanc : polarAnc b J₁.1 = J₁ := polarAnc_eq_of_isDesc (isDesc_of_isStrictDesc hd₁)
          have h12 : IsDesc J₁ J₂ := by
            rw [← hanc]
            exact polarAnc_isDesc (isDesc_of_isStrictDesc hd₂) hle hd₁.1.le
          exact hdisj J₁ hJ₁ J₂ hJ₂ hne h12
      -- Case 1: `I₀` is `IN`.
      have hcase_in : PolarIsIn B ε ε₁ I₀.1 I₀.2 →
          As I₀ ≤ polarLen I₀.1 ∧ Bs I₀ ≤ 2 * polarLen I₀.1 := by
        intro hI₀_in
        classical
        let G : Finset (ℕ × ℕ) := (polarGrid K_grid).filter fun J ↦
          IsStrictDesc J I₀ ∧ ¬ PolarIsIn B ε ε₁ J.1 J.2 ∧
            ∀ m : ℕ, I₀.1 < m → m < J.1 → PolarIsIn B ε ε₁ (polarAnc J m).1 (polarAnc J m).2
        have hG_desc : ∀ J ∈ G, IsStrictDesc J I₀ := fun J hJ ↦
          (Finset.mem_filter.mp hJ).2.1
        have hG_disj : ∀ J₁ ∈ G, ∀ J₂ ∈ G, J₁ ≠ J₂ → ¬ IsDesc J₁ J₂ := by
          intro J₁ hJ₁ J₂ hJ₂ hne hd12
          have hlt : J₂.1 < J₁.1 := by
            rcases isDesc_iff_strict_or_eq.mp hd12 with hs | rfl
            · exact hs.1
            · exact absurd rfl hne
          have hanc : polarAnc J₁ J₂.1 = J₂ := polarAnc_eq_of_isDesc hd12
          have hin2 : PolarIsIn B ε ε₁ (polarAnc J₁ J₂.1).1 (polarAnc J₁ J₂.1).2 :=
            (Finset.mem_filter.mp hJ₁).2.2.2 J₂.1 (hG_desc J₂ hJ₂).1 hlt
          rw [hanc] at hin2
          exact (Finset.mem_filter.mp hJ₂).2.2.1 hin2
        have hG_i2o : ∀ J ∈ G, IsInToOut B ε ε₁ J := by
          intro J hJ
          have hJ_spec := (Finset.mem_filter.mp hJ).2
          have hJ1 : 4 ≤ J.1 := by have := hJ_spec.1.1; omega
          refine ⟨hJ1, hJ_spec.2.1, ?_⟩
          by_cases heq : J.1 - 1 = I₀.1
          · have hpar := polarAnc_eq_of_isDesc (isDesc_of_isStrictDesc hJ_spec.1)
            have hpred := polarAnc_pred (m := J.1) (by omega) le_rfl
            rw [polarAnc_self, heq, hpar] at hpred
            have h2 : J.2 / 2 = I₀.2 := (congrArg Prod.snd hpred).symm
            rwa [heq, h2]
          · have hpred := polarAnc_pred (m := J.1) (by omega) le_rfl
            rw [polarAnc_self] at hpred
            have hm1 : I₀.1 < J.1 - 1 := by have := hJ_spec.1.1; omega
            have hm2 : J.1 - 1 < J.1 := by omega
            have hin := hJ_spec.2.2 (J.1 - 1) hm1 hm2
            rw [hpred] at hin
            exact hin
        have hG_sum : ∑ J ∈ G, polarLen J.1 ≤ polarLen I₀.1 :=
          sum_polarLen_le_of_pairwise_not_desc
            (fun J hJ ↦ isDesc_of_isStrictDesc (hG_desc J hJ)) hG_disj
        -- Every `O2I` strict descendant of `I₀` is a strict descendant of some `J ∈ G`.
        have hA_sub : (polarGrid K_grid).filter
              (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn B ε ε₁ b) ⊆
            G.biUnion (fun J ↦ (polarGrid K_grid).filter
              (fun b ↦ IsStrictDesc b J ∧ IsOutToIn B ε ε₁ b)) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hb_g, hb_desc, hb_o2i⟩
          have hb_grid := mem_polarGrid_iff.mp hb_g
          have hpar_out : ¬ PolarIsIn B ε ε₁ (b.1 - 1) (b.2 / 2) := hb_o2i.2.2
          have hpar_gt : I₀.1 < b.1 - 1 := by
            have h1 : I₀.1 ≤ b.1 - 1 := by have := hb_desc.1; omega
            by_contra hle
            have heq : b.1 - 1 = I₀.1 := by omega
            have hanc := polarAnc_eq_of_isDesc (isDesc_of_isStrictDesc hb_desc)
            have hpred := polarAnc_pred (m := b.1) (by omega) le_rfl
            rw [polarAnc_self, heq, hanc] at hpred
            have h2' : b.2 / 2 = I₀.2 := (congrArg Prod.snd hpred).symm
            rw [heq, h2'] at hpar_out
            exact hpar_out hI₀_in
          have hpar_desc : IsStrictDesc (b.1 - 1, b.2 / 2) I₀ := by
            have hpred := polarAnc_pred (m := b.1) (by omega) le_rfl
            rw [polarAnc_self] at hpred
            have hd' := polarAnc_isDesc (isDesc_of_isStrictDesc hb_desc) hpar_gt.le (by omega)
            rw [hpred] at hd'
            exact ⟨hpar_gt, hd'.2.1, hd'.2.2⟩
          obtain ⟨J, hJ_desc, hpar_J, hJ_out, hJ_min⟩ :=
            exists_minimal_transition_above (P := fun x ↦ ¬ PolarIsIn B ε ε₁ x.1 x.2)
              hpar_desc hpar_out
          have hJ_grid : J ∈ polarGrid K_grid := by
            rw [mem_polarGrid_iff]
            have hJ_le_b : J.1 ≤ b.1 := le_trans hpar_J.1 (by omega)
            have hJ_anc : polarAnc b J.1 = J :=
              polarAnc_eq_of_isDesc (isDesc_trans (isDesc_parent (by omega)) hpar_J)
            refine ⟨by have := hJ_desc.1; omega, lt_of_le_of_lt hJ_le_b hb_grid.2.1, ?_⟩
            rw [← hJ_anc]
            exact polarAnc_lt_pow hb_grid.2.2 hJ_le_b
          have hJ_G : J ∈ G := Finset.mem_filter.mpr
            ⟨hJ_grid, hJ_desc, hJ_out, fun m hm1 hm2 ↦ not_not.mp (hJ_min m hm1 hm2)⟩
          have hb_J : IsStrictDesc b J := by
            have hd := isDesc_trans (isDesc_parent (by omega)) hpar_J
            exact ⟨by have := hpar_J.1; omega, hd.2.1, hd.2.2⟩
          exact Finset.mem_biUnion.mpr ⟨J, hJ_G, Finset.mem_filter.mpr ⟨hb_g, hb_J, hb_o2i⟩⟩
        -- Every `I2O` strict descendant of `I₀` is either in `G` or a strict descendant of `J ∈ G`.
        have hB_sub : (polarGrid K_grid).filter
              (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut B ε ε₁ b) ⊆
            G ∪ G.biUnion (fun J ↦ (polarGrid K_grid).filter
              (fun b ↦ IsStrictDesc b J ∧ IsInToOut B ε ε₁ b)) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hb_g, hb_desc, hb_i2o⟩
          have hb_grid := mem_polarGrid_iff.mp hb_g
          obtain ⟨J, hJ_desc, hb_J, hJ_out, hJ_min⟩ :=
            exists_minimal_transition_above (P := fun x ↦ ¬ PolarIsIn B ε ε₁ x.1 x.2)
              hb_desc hb_i2o.2.1
          have hJ_grid : J ∈ polarGrid K_grid := by
            rw [mem_polarGrid_iff]
            have hJ_anc : polarAnc b J.1 = J := polarAnc_eq_of_isDesc hb_J
            refine ⟨by have := hJ_desc.1; omega, lt_of_le_of_lt hb_J.1 hb_grid.2.1, ?_⟩
            rw [← hJ_anc]
            exact polarAnc_lt_pow hb_grid.2.2 hb_J.1
          have hJ_G : J ∈ G := Finset.mem_filter.mpr
            ⟨hJ_grid, hJ_desc, hJ_out, fun m hm1 hm2 ↦ not_not.mp (hJ_min m hm1 hm2)⟩
          rw [Finset.mem_union]
          rcases isDesc_iff_strict_or_eq.mp hb_J with hs | rfl
          · exact Or.inr (Finset.mem_biUnion.mpr
              ⟨J, hJ_G, Finset.mem_filter.mpr ⟨hb_g, hs, hb_i2o⟩⟩)
          · exact Or.inl hJ_G
        have hIH_G : ∀ J ∈ G, As J ≤ polarLen J.1 ∧ Bs J ≤ polarLen J.1 := by
          intro J hJ
          have hJ_g := mem_polarGrid_iff.mp (Finset.mem_filter.mp hJ).1
          have hJ_d : K_grid - J.1 < d := by have := (hG_desc J hJ).1; omega
          have hJ_ih := ih (K_grid - J.1) hJ_d J rfl hJ_g.1 hJ_g.2.2
          exact hJ_ih.2.1 (Finset.mem_filter.mp hJ).2.2.1 (isInToOut_imp_exists_ge (hG_i2o J hJ))
        constructor
        · calc As I₀ ≤ ∑ b ∈ G.biUnion (fun J ↦ (polarGrid K_grid).filter
                (fun b ↦ IsStrictDesc b J ∧ IsOutToIn B ε ε₁ b)), polarLen b.1 :=
              Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun b _ _ ↦ (polarLen_pos b.1).le
            _ = ∑ J ∈ G, As J := (hsum_biUnion_strict G (IsOutToIn B ε ε₁) hG_disj).symm
            _ ≤ ∑ J ∈ G, polarLen J.1 := Finset.sum_le_sum fun J hJ ↦ (hIH_G J hJ).1
            _ ≤ polarLen I₀.1 := hG_sum
        · calc Bs I₀ ≤ ∑ b ∈ G ∪ G.biUnion (fun J ↦ (polarGrid K_grid).filter
                (fun b ↦ IsStrictDesc b J ∧ IsInToOut B ε ε₁ b)), polarLen b.1 :=
              Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun b _ _ ↦ (polarLen_pos b.1).le
            _ ≤ (∑ J ∈ G, polarLen J.1) + ∑ b ∈ G.biUnion (fun J ↦ (polarGrid K_grid).filter
                (fun b ↦ IsStrictDesc b J ∧ IsInToOut B ε ε₁ b)), polarLen b.1 :=
              sum_union_le fun b _ ↦ (polarLen_pos b.1).le
            _ = (∑ J ∈ G, polarLen J.1) + ∑ J ∈ G, Bs J := by
              rw [hsum_biUnion_strict G (IsInToOut B ε ε₁) hG_disj]
            _ ≤ (∑ J ∈ G, polarLen J.1) + ∑ J ∈ G, polarLen J.1 :=
              add_le_add le_rfl (Finset.sum_le_sum fun J hJ ↦ (hIH_G J hJ).2)
            _ ≤ 2 * polarLen I₀.1 := by linarith
      -- Case 2 & 3: `I₀` is `OUT`.
      have hcase_out : ¬ PolarIsIn B ε ε₁ I₀.1 I₀.2 →
          (∀ Gsum : ℝ,
            (∀ G : Finset (ℕ × ℕ),
              (∀ J ∈ G, IsStrictDesc J I₀) →
              (∀ J₁ ∈ G, ∀ J₂ ∈ G, J₁ ≠ J₂ → ¬ IsDesc J₁ J₂) →
              (∀ J ∈ G, ∀ z ∈ polarBox J.1 J.2, ‖B z‖ ≤ ε₁) →
              ∑ J ∈ G, polarLen J.1 ≤ Gsum) →
            As I₀ ≤ 2 * Gsum ∧ Bs I₀ ≤ 2 * Gsum) := by
        intro hI₀_out Gsum hGsum
        classical
        let G : Finset (ℕ × ℕ) := (polarGrid K_grid).filter fun J ↦
          IsStrictDesc J I₀ ∧ PolarIsIn B ε ε₁ J.1 J.2 ∧
            ∀ m : ℕ, I₀.1 < m → m < J.1 → ¬ PolarIsIn B ε ε₁ (polarAnc J m).1 (polarAnc J m).2
        have hG_desc : ∀ J ∈ G, IsStrictDesc J I₀ := fun J hJ ↦
          (Finset.mem_filter.mp hJ).2.1
        have hG_disj : ∀ J₁ ∈ G, ∀ J₂ ∈ G, J₁ ≠ J₂ → ¬ IsDesc J₁ J₂ := by
          intro J₁ hJ₁ J₂ hJ₂ hne hd12
          have hlt : J₂.1 < J₁.1 := by
            rcases isDesc_iff_strict_or_eq.mp hd12 with hs | rfl
            · exact hs.1
            · exact absurd rfl hne
          have hanc : polarAnc J₁ J₂.1 = J₂ := polarAnc_eq_of_isDesc hd12
          have hout2 : ¬ PolarIsIn B ε ε₁ (polarAnc J₁ J₂.1).1 (polarAnc J₁ J₂.1).2 :=
            (Finset.mem_filter.mp hJ₁).2.2.2 J₂.1 (hG_desc J₂ hJ₂).1 hlt
          rw [hanc] at hout2
          exact hout2 (Finset.mem_filter.mp hJ₂).2.2.1
        have hG_o2i : ∀ J ∈ G, IsOutToIn B ε ε₁ J := by
          intro J hJ
          have hJ_spec := (Finset.mem_filter.mp hJ).2
          have hJ1 : 4 ≤ J.1 := by have := hJ_spec.1.1; omega
          refine ⟨hJ1, hJ_spec.2.1, ?_⟩
          by_cases heq : J.1 - 1 = I₀.1
          · have hpar := polarAnc_eq_of_isDesc (isDesc_of_isStrictDesc hJ_spec.1)
            have hpred := polarAnc_pred (m := J.1) (by omega) le_rfl
            rw [polarAnc_self, heq, hpar] at hpred
            have h2 : J.2 / 2 = I₀.2 := (congrArg Prod.snd hpred).symm
            rwa [heq, h2]
          · have hpred := polarAnc_pred (m := J.1) (by omega) le_rfl
            rw [polarAnc_self] at hpred
            have hm1 : I₀.1 < J.1 - 1 := by have := hJ_spec.1.1; omega
            have hm2 : J.1 - 1 < J.1 := by omega
            have hout := hJ_spec.2.2 (J.1 - 1) hm1 hm2
            rw [hpred] at hout
            exact hout
        have hG_small : ∀ J ∈ G, ∀ z ∈ polarBox J.1 J.2, ‖B z‖ ≤ ε₁ :=
          fun J hJ z hz ↦ (isOutToIn_imp_norm_lt (hG_o2i J hJ) z hz).le
        have hG_le : ∑ J ∈ G, polarLen J.1 ≤ Gsum := hGsum G hG_desc hG_disj hG_small
        have hA_sub : (polarGrid K_grid).filter
              (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn B ε ε₁ b) ⊆
            G ∪ G.biUnion (fun J ↦ (polarGrid K_grid).filter
              (fun b ↦ IsStrictDesc b J ∧ IsOutToIn B ε ε₁ b)) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hb_g, hb_desc, hb_o2i⟩
          have hb_grid := mem_polarGrid_iff.mp hb_g
          obtain ⟨J, hJ_desc, hb_J, hJ_in, hJ_min⟩ :=
            exists_minimal_transition_above (P := fun x ↦ PolarIsIn B ε ε₁ x.1 x.2)
              hb_desc hb_o2i.2.1
          have hJ_grid : J ∈ polarGrid K_grid := by
            rw [mem_polarGrid_iff]
            have hJ_anc : polarAnc b J.1 = J := polarAnc_eq_of_isDesc hb_J
            refine ⟨by have := hJ_desc.1; omega, lt_of_le_of_lt hb_J.1 hb_grid.2.1, ?_⟩
            rw [← hJ_anc]
            exact polarAnc_lt_pow hb_grid.2.2 hb_J.1
          have hJ_G : J ∈ G := Finset.mem_filter.mpr ⟨hJ_grid, hJ_desc, hJ_in, hJ_min⟩
          rw [Finset.mem_union]
          rcases isDesc_iff_strict_or_eq.mp hb_J with hs | rfl
          · exact Or.inr (Finset.mem_biUnion.mpr
              ⟨J, hJ_G, Finset.mem_filter.mpr ⟨hb_g, hs, hb_o2i⟩⟩)
          · exact Or.inl hJ_G
        have hB_sub : (polarGrid K_grid).filter
              (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut B ε ε₁ b) ⊆
            G.biUnion (fun J ↦ (polarGrid K_grid).filter
              (fun b ↦ IsStrictDesc b J ∧ IsInToOut B ε ε₁ b)) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hb_g, hb_desc, hb_i2o⟩
          have hb_grid := mem_polarGrid_iff.mp hb_g
          have hpar_in : PolarIsIn B ε ε₁ (b.1 - 1) (b.2 / 2) := hb_i2o.2.2
          have hpar_gt : I₀.1 < b.1 - 1 := by
            have h1 : I₀.1 ≤ b.1 - 1 := by have := hb_desc.1; omega
            by_contra hle
            have heq : b.1 - 1 = I₀.1 := by omega
            have hanc := polarAnc_eq_of_isDesc (isDesc_of_isStrictDesc hb_desc)
            have hpred := polarAnc_pred (m := b.1) (by omega) le_rfl
            rw [polarAnc_self, heq, hanc] at hpred
            have h2' : b.2 / 2 = I₀.2 := (congrArg Prod.snd hpred).symm
            rw [heq, h2'] at hpar_in
            exact hI₀_out hpar_in
          have hpar_desc : IsStrictDesc (b.1 - 1, b.2 / 2) I₀ := by
            have hpred := polarAnc_pred (m := b.1) (by omega) le_rfl
            rw [polarAnc_self] at hpred
            have hd' := polarAnc_isDesc (isDesc_of_isStrictDesc hb_desc) hpar_gt.le (by omega)
            rw [hpred] at hd'
            exact ⟨hpar_gt, hd'.2.1, hd'.2.2⟩
          obtain ⟨J, hJ_desc, hpar_J, hJ_in, hJ_min⟩ :=
            exists_minimal_transition_above (P := fun x ↦ PolarIsIn B ε ε₁ x.1 x.2)
              hpar_desc hpar_in
          have hJ_grid : J ∈ polarGrid K_grid := by
            rw [mem_polarGrid_iff]
            have hJ_le_b : J.1 ≤ b.1 := le_trans hpar_J.1 (by omega)
            have hJ_anc : polarAnc b J.1 = J :=
              polarAnc_eq_of_isDesc (isDesc_trans (isDesc_parent (by omega)) hpar_J)
            refine ⟨by have := hJ_desc.1; omega, lt_of_le_of_lt hJ_le_b hb_grid.2.1, ?_⟩
            rw [← hJ_anc]
            exact polarAnc_lt_pow hb_grid.2.2 hJ_le_b
          have hJ_G : J ∈ G := Finset.mem_filter.mpr ⟨hJ_grid, hJ_desc, hJ_in, hJ_min⟩
          have hb_J : IsStrictDesc b J := by
            have hd := isDesc_trans (isDesc_parent (by omega)) hpar_J
            exact ⟨by have := hpar_J.1; omega, hd.2.1, hd.2.2⟩
          exact Finset.mem_biUnion.mpr ⟨J, hJ_G, Finset.mem_filter.mpr ⟨hb_g, hb_J, hb_i2o⟩⟩
        have hIH_G : ∀ J ∈ G, As J ≤ polarLen J.1 ∧ Bs J ≤ 2 * polarLen J.1 := by
          intro J hJ
          have hJ_g := mem_polarGrid_iff.mp (Finset.mem_filter.mp hJ).1
          have hJ_d : K_grid - J.1 < d := by have := (hG_desc J hJ).1; omega
          have hJ_ih := ih (K_grid - J.1) hJ_d J rfl hJ_g.1 hJ_g.2.2
          exact hJ_ih.1 (Finset.mem_filter.mp hJ).2.2.1
        constructor
        · calc As I₀ ≤ ∑ b ∈ G ∪ G.biUnion (fun J ↦ (polarGrid K_grid).filter
                (fun b ↦ IsStrictDesc b J ∧ IsOutToIn B ε ε₁ b)), polarLen b.1 :=
              Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun b _ _ ↦ (polarLen_pos b.1).le
            _ ≤ (∑ J ∈ G, polarLen J.1) + ∑ b ∈ G.biUnion (fun J ↦ (polarGrid K_grid).filter
                (fun b ↦ IsStrictDesc b J ∧ IsOutToIn B ε ε₁ b)), polarLen b.1 :=
              sum_union_le fun b _ ↦ (polarLen_pos b.1).le
            _ = (∑ J ∈ G, polarLen J.1) + ∑ J ∈ G, As J := by
              rw [hsum_biUnion_strict G (IsOutToIn B ε ε₁) hG_disj]
            _ ≤ (∑ J ∈ G, polarLen J.1) + ∑ J ∈ G, polarLen J.1 :=
              add_le_add le_rfl (Finset.sum_le_sum fun J hJ ↦ (hIH_G J hJ).1)
            _ ≤ 2 * Gsum := by linarith
        · calc Bs I₀ ≤ ∑ b ∈ G.biUnion (fun J ↦ (polarGrid K_grid).filter
                (fun b ↦ IsStrictDesc b J ∧ IsInToOut B ε ε₁ b)), polarLen b.1 :=
              Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun b _ _ ↦ (polarLen_pos b.1).le
            _ = ∑ J ∈ G, Bs J := (hsum_biUnion_strict G (IsInToOut B ε ε₁) hG_disj).symm
            _ ≤ ∑ J ∈ G, 2 * polarLen J.1 := Finset.sum_le_sum fun J hJ ↦ (hIH_G J hJ).2
            _ = 2 * ∑ J ∈ G, polarLen J.1 := (Finset.mul_sum G _ 2).symm
            _ ≤ 2 * Gsum := by linarith
      refine ⟨hcase_in, ?_, ?_⟩
      · intro hout hge
        have h := hcase_out hout ((1 / 2 : ℝ) * polarLen I₀.1) (hhalv I₀ hk₀ hj₀ hge)
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · by_cases hin : PolarIsIn B ε ε₁ I₀.1 I₀.2
        · have h := hcase_in hin
          exact ⟨by linarith [polarLen_pos I₀.1], h.2⟩
        · exact hcase_out hin (polarLen I₀.1) fun G hGd hGdisj _ ↦
            sum_polarLen_le_of_pairwise_not_desc (fun J hJ ↦ isDesc_of_isStrictDesc (hGd J hJ))
              hGdisj

/-- **Transition Carleson Bounds for Finite Blaschke Products**: instantiating
`polar_transition_bounds_of_halving` with `B = blaschkeProduct u A` and `ε₁ = ε ^ 200000` via
`Complex.polar_halving_lemma`. -/
public theorem polar_transition_bounds (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (K_grid : ℕ) {I₀ : ℕ × ℕ} (hk₀ : 3 ≤ I₀.1) (hj₀ : I₀.2 < 2 ^ I₀.1)
    [DecidablePred (IsOutToIn (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)))]
    [DecidablePred (IsInToOut (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)))] :
    (PolarIsIn (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)) I₀.1 I₀.2 →
      (∑ b ∈ (polarGrid K_grid).filter
          (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)) b),
          polarLen b.1 ≤ polarLen I₀.1) ∧
      (∑ b ∈ (polarGrid K_grid).filter
          (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)) b),
          polarLen b.1 ≤ 2 * polarLen I₀.1)) ∧
    (¬ PolarIsIn (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)) I₀.1 I₀.2 →
      (∃ z ∈ polarBox I₀.1 I₀.2, ε ≤ ‖blaschkeProduct u A z‖) →
      (∑ b ∈ (polarGrid K_grid).filter
          (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)) b),
          polarLen b.1 ≤ polarLen I₀.1) ∧
      (∑ b ∈ (polarGrid K_grid).filter
          (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)) b),
          polarLen b.1 ≤ polarLen I₀.1)) ∧
    ((∑ b ∈ (polarGrid K_grid).filter
        (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)) b),
        polarLen b.1 ≤ 2 * polarLen I₀.1) ∧
     (∑ b ∈ (polarGrid K_grid).filter
        (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)) b),
        polarLen b.1 ≤ 2 * polarLen I₀.1)) :=
  polar_transition_bounds_of_halving (blaschkeProduct u A)
    (fun _ hk _ ⟨_, hz₀_mem, hz₀_ge⟩ _ hGd hGdisj hGsm ↦
      polar_halving_lemma hA hε0 hε1 hk hz₀_mem hz₀_ge hGd hGdisj hGsm)
    K_grid hk₀ hj₀

end PolarCombinatorics

/-! ### 3. Combinatorial Boundary Carleson Bound -/

section PolarBoundary

/-- Combinatorial boundary predicate for `IN` polar boxes under thresholds `(ε, ε₁)`: at least
one of the 6 adjacent boxes (or the level-`3` inner edge) fails to be `IN`. -/
@[expose] public def IsPolarBdry (B : ℂ → ℂ) (ε ε₁ : ℝ) (b : ℕ × ℕ) : Prop :=
  PolarIsIn B ε ε₁ b.1 b.2 ∧
    (b.1 = 3 ∨
      (4 ≤ b.1 ∧ ¬ PolarIsIn B ε ε₁ (b.1 - 1) (b.2 / 2)) ∨
      ¬ PolarIsIn B ε ε₁ (b.1 + 1) (2 * b.2) ∨
      ¬ PolarIsIn B ε ε₁ (b.1 + 1) (2 * b.2 + 1) ∨
      ¬ PolarIsIn B ε ε₁ b.1 (polarLeftNbr b.1 b.2) ∨
      ¬ PolarIsIn B ε ε₁ b.1 (polarRightNbr b.1 b.2))

private theorem div_pow_two_sub_one_of_ne {j d : ℕ} (hj : 1 ≤ j)
    (hne : j / 2 ^ d ≠ (j - 1) / 2 ^ d) :
    j = (j / 2 ^ d) * 2 ^ d ∧ j = ((j - 1) / 2 ^ d + 1) * 2 ^ d := by
  have hpos : 0 < 2 ^ d := by positivity
  have hle : (j - 1) / 2 ^ d ≤ j / 2 ^ d := Nat.div_le_div_right (by omega)
  have hlt : (j - 1) / 2 ^ d < j / 2 ^ d := lt_of_le_of_ne hle (Ne.symm hne)
  have h1 : (j - 1) / 2 ^ d + 1 ≤ j / 2 ^ d := hlt
  have h2 : ((j - 1) / 2 ^ d + 1) * 2 ^ d ≤ (j / 2 ^ d) * 2 ^ d :=
    Nat.mul_le_mul_right _ h1
  have h3 : (j / 2 ^ d) * 2 ^ d ≤ j := Nat.div_mul_le_self j (2 ^ d)
  have h4 : j - 1 < ((j - 1) / 2 ^ d + 1) * 2 ^ d := by
    have := Nat.lt_div_mul_add (a := j - 1) hpos
    linarith
  have h5 : j ≤ ((j - 1) / 2 ^ d + 1) * 2 ^ d := by omega
  omega

/-- Charging lemma for interior side-neighbor transitions: if `b, b'` are adjacent at the same
level strictly inside `I₀`, with `P b` and `¬ P b'`, then at some level `I₀.1 < m ≤ b.1` either
`anc b m` flips `¬P → P` (and `b` is its edge descendant) or `anc b' m` flips `P → ¬P` (and `b'`
is its edge descendant). -/
private theorem exists_side_transition_charge {P : ℕ × ℕ → Prop} {I₀ : ℕ × ℕ} {k j j' : ℕ}
    (hdesc : IsDesc (k, j) I₀) (hdesc' : IsDesc (k, j') I₀)
    (hPb : P (k, j)) (hPb' : ¬ P (k, j')) :
    ∃ m : ℕ, I₀.1 < m ∧ m ≤ k ∧
      polarAnc (k, j) m ≠ polarAnc (k, j') m ∧
      ((P (polarAnc (k, j) m) ∧ ¬ P (polarAnc (k, j) (m - 1))) ∨
        (¬ P (polarAnc (k, j') m) ∧ P (polarAnc (k, j') (m - 1)))) := by
  classical
  let Q : ℕ → Prop := fun r ↦
    ∀ s : ℕ, r ≤ s → s ≤ k → P (polarAnc (k, j) s) ∧ ¬ P (polarAnc (k, j') s)
  let S : Finset ℕ := (Finset.Icc I₀.1 k).filter Q
  have hk_S : k ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdesc.1, le_rfl⟩, fun s hs1 hs2 ↦ ?_⟩
    have hsk : s = k := le_antisymm hs2 hs1
    subst hsk
    rw [polarAnc_self, polarAnc_self]
    exact ⟨hPb, hPb'⟩
  let m := S.min' ⟨k, hk_S⟩
  have hm_mem : m ∈ S := Finset.min'_mem S ⟨k, hk_S⟩
  have hm_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
  have hm_Q : Q m := (Finset.mem_filter.mp hm_mem).2
  have hm_gt : I₀.1 < m := by
    by_contra hle
    have hmeq : m = I₀.1 := le_antisymm (not_lt.mp hle) hm_Icc.1
    have hpair := hm_Q m le_rfl hm_Icc.2
    rw [hmeq, polarAnc_eq_of_isDesc hdesc, polarAnc_eq_of_isDesc hdesc'] at hpair
    exact hpair.2 hpair.1
  have hm_pair := hm_Q m le_rfl hm_Icc.2
  have hne : polarAnc (k, j) m ≠ polarAnc (k, j') m := fun heq ↦ by
    rw [heq] at hm_pair; exact hm_pair.2 hm_pair.1
  have hpred_not : ¬ (P (polarAnc (k, j) (m - 1)) ∧ ¬ P (polarAnc (k, j') (m - 1))) := by
    intro hgood
    have hm1_Q : Q (m - 1) := by
      intro s hs1 hs2
      by_cases hsm : m ≤ s
      · exact hm_Q s hsm hs2
      · have hseq : s = m - 1 := by omega
        rwa [hseq]
    have hm1_S : m - 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm1_Q⟩
    have hle := Finset.min'_le S (m - 1) hm1_S
    omega
  refine ⟨m, hm_gt, hm_Icc.2, hne, ?_⟩
  by_cases hp : P (polarAnc (k, j) (m - 1))
  · right
    have hp' : P (polarAnc (k, j') (m - 1)) := by
      by_contra hnp'; exact hpred_not ⟨hp, hnp'⟩
    exact ⟨hm_pair.2, hp'⟩
  · exact Or.inl ⟨hm_pair.1, hp⟩

/-- **Combinatorial Boundary-to-Transition Bound**: for any function `B : ℂ → ℂ` and thresholds
`ε, ε₁ : ℝ`, the total length of combinatorial boundary boxes `b ∈ polarGrid K_max` inside `I₀`
is bounded linearly by `polarLen I₀.1` and the interior `OUT → IN` and `IN → OUT` transition sums
at cutoff `K_max + 1`. -/
public theorem polar_bdry_sum_le_transitions (B : ℂ → ℂ) (ε ε₁ : ℝ)
    (K_max : ℕ) {I₀ : ℕ × ℕ} (hk₀ : 3 ≤ I₀.1) (hj₀ : I₀.2 < 2 ^ I₀.1)
    [DecidablePred (IsOutToIn B ε ε₁)] [DecidablePred (IsInToOut B ε ε₁)]
    {G : Finset (ℕ × ℕ)}
    (hG : ∀ b ∈ G, b ∈ polarGrid K_max ∧ IsDesc b I₀ ∧ IsPolarBdry B ε ε₁ b) :
    ∑ b ∈ G, polarLen b.1 ≤
      6 * polarLen I₀.1 +
        5 * (∑ b ∈ (polarGrid (K_max + 1)).filter
              (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn B ε ε₁ b), polarLen b.1) +
        6 * (∑ b ∈ (polarGrid (K_max + 1)).filter
              (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut B ε ε₁ b), polarLen b.1) := by
  set K_g := K_max + 1
  set S_O2I := (polarGrid K_g).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsOutToIn B ε ε₁ b)
  set S_I2O := (polarGrid K_g).filter (fun b ↦ IsStrictDesc b I₀ ∧ IsInToOut B ε ε₁ b)
  classical
  -- Define the 6 pieces of `IsPolarBdry`.
  let G0 := (polarGrid K_max).filter (fun b ↦ IsDesc b I₀ ∧ PolarIsIn B ε ε₁ b.1 b.2)
  let S1 := G0.filter (fun b ↦ b.1 = 3)
  let S2 := G0.filter (fun b ↦ 4 ≤ b.1 ∧ ¬ PolarIsIn B ε ε₁ (b.1 - 1) (b.2 / 2))
  let S3 := G0.filter (fun b ↦ ¬ PolarIsIn B ε ε₁ (b.1 + 1) (2 * b.2))
  let S4 := G0.filter (fun b ↦ ¬ PolarIsIn B ε ε₁ (b.1 + 1) (2 * b.2 + 1))
  let S5 := G0.filter (fun b ↦ ¬ PolarIsIn B ε ε₁ b.1 (polarLeftNbr b.1 b.2))
  let S6 := G0.filter (fun b ↦ ¬ PolarIsIn B ε ε₁ b.1 (polarRightNbr b.1 b.2))
  -- 1. Bound `S1` (`k = 3`): at most `{I₀}` ⇒ `≤ polarLen I₀.1`.
  have hS1 : ∑ b ∈ S1, polarLen b.1 ≤ polarLen I₀.1 := by
    have hsub : S1 ⊆ {I₀} := by
      intro b hb
      have hdesc := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
      have hb3 : b.1 = 3 := (Finset.mem_filter.mp hb).2
      have heq : b.1 = I₀.1 := by have := hdesc.1; omega
      have hanc := polarAnc_eq_of_isDesc hdesc
      rw [← heq, polarAnc_self] at hanc
      exact Finset.mem_singleton.mpr hanc
    calc ∑ b ∈ S1, polarLen b.1 ≤ ∑ b ∈ ({I₀} : Finset (ℕ × ℕ)), polarLen b.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ (polarLen_pos b.1).le
      _ = polarLen I₀.1 := Finset.sum_singleton _ _
  -- 2. Bound `S2` (`IsOutToIn`): `S2 ⊆ {I₀} ∪ S_O2I`.
  have hS2 : ∑ b ∈ S2, polarLen b.1 ≤ polarLen I₀.1 + ∑ b ∈ S_O2I, polarLen b.1 := by
    have hsub : S2 ⊆ {I₀} ∪ S_O2I := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbG0, hb4, hpar⟩
      rcases Finset.mem_filter.mp hbG0 with ⟨hb_g, hb_desc, hb_in⟩
      rw [Finset.mem_union, Finset.mem_singleton]
      rcases isDesc_iff_strict_or_eq.mp hb_desc with hs | rfl
      · right
        have hbg' : b ∈ polarGrid K_g := by
          rw [mem_polarGrid_iff] at hb_g ⊢; exact ⟨hb_g.1, by omega, hb_g.2.2⟩
        exact Finset.mem_filter.mpr ⟨hbg', hs, hb4, hb_in, hpar⟩
      · exact Or.inl rfl
    calc ∑ b ∈ S2, polarLen b.1 ≤ ∑ b ∈ {I₀} ∪ S_O2I, polarLen b.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ (polarLen_pos b.1).le
      _ ≤ (∑ b ∈ ({I₀} : Finset (ℕ × ℕ)), polarLen b.1) + ∑ b ∈ S_O2I, polarLen b.1 :=
          sum_union_le fun b _ ↦ (polarLen_pos b.1).le
      _ = polarLen I₀.1 + ∑ b ∈ S_O2I, polarLen b.1 := by rw [Finset.sum_singleton]
  -- Helper: sum of `polarLen` over an edge-descendant column `k ↦ (k, h k)` is `≤ 2 * polarLen m`.
  have hcol_le : ∀ (m c : ℕ) (h : ℕ → ℕ),
      ∑ b ∈ (Finset.Ico m K_max).image (fun k ↦ (k, h k)), polarLen b.1 ≤ 2 * polarLen m := by
    intro m _ h
    have hinj : Set.InjOn (fun k ↦ (k, h k)) (Finset.Ico m K_max) :=
      fun _ _ _ _ heq ↦ congrArg Prod.fst heq
    rw [Finset.sum_image hinj]
    exact sum_polarLen_Ico_le m K_max
  -- 5. Bound `S5` (left neighbor is `OUT`).
  have hS5 : ∑ b ∈ S5, polarLen b.1 ≤
      2 * polarLen I₀.1 + 2 * (∑ a ∈ S_O2I, polarLen a.1) + 2 * ∑ a ∈ S_I2O, polarLen a.1 := by
    let E0 := (Finset.Ico I₀.1 K_max).image (fun k ↦ (k, I₀.2 * 2 ^ (k - I₀.1)))
    let E1 := S_O2I.biUnion fun a ↦
      (Finset.Ico a.1 K_max).image (fun k ↦ (k, a.2 * 2 ^ (k - a.1)))
    let E2 := S_I2O.biUnion fun a ↦
      (Finset.Ico a.1 K_max).image (fun k ↦ (k, (a.2 + 1) * 2 ^ (k - a.1)))
    have hsub : S5 ⊆ E0 ∪ (E1 ∪ E2) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbG0, hleft_out⟩
      rcases Finset.mem_filter.mp hbG0 with ⟨hb_g, hb_desc, hb_in⟩
      have hbg := mem_polarGrid_iff.mp hb_g
      by_cases hedge : b.2 = I₀.2 * 2 ^ (b.1 - I₀.1)
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b.1, ?_, ?_⟩)
        · exact Finset.mem_Ico.mpr ⟨hb_desc.1, hbg.2.1⟩
        · exact Prod.ext rfl hedge.symm
      · have hgt : I₀.2 * 2 ^ (b.1 - I₀.1) < b.2 := lt_of_le_of_ne hb_desc.2.1 (Ne.symm hedge)
        have hb2_pos : 1 ≤ b.2 := by omega
        have hleft_eq : polarLeftNbr b.1 b.2 = b.2 - 1 := polarLeftNbr_of_pos hb2_pos hbg.2.2
        rw [hleft_eq] at hleft_out
        have hdesc' : IsDesc (b.1, b.2 - 1) I₀ :=
          ⟨hb_desc.1, by dsimp; omega, lt_of_le_of_lt (Nat.sub_le _ _) hb_desc.2.2⟩
        obtain ⟨m, hm1, hm2, hne_anc, hflip⟩ :=
          exists_side_transition_charge (P := fun x ↦ PolarIsIn B ε ε₁ x.1 x.2)
            hb_desc hdesc' hb_in hleft_out
        have hne_snd : b.2 / 2 ^ (b.1 - m) ≠ (b.2 - 1) / 2 ^ (b.1 - m) := by
          intro h; apply hne_anc; exact Prod.ext rfl h
        have hdiv := div_pow_two_sub_one_of_ne hb2_pos hne_snd
        have hm4 : 4 ≤ m := by omega
        refine Finset.mem_union_right _ ?_
        rcases hflip with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨polarAnc b m, ?_, ?_⟩)
          · have hd_a := polarAnc_isDesc hb_desc hm1.le hm2
            have ha_grid : polarAnc b m ∈ polarGrid K_g :=
              mem_polarGrid_iff.mpr ⟨by dsimp [polarAnc]; omega,
                by dsimp [polarAnc]; omega, polarAnc_lt_pow hbg.2.2 hm2⟩
            have hpred := polarAnc_pred (b := b) (m := m) (by omega) hm2
            rw [hpred] at h2
            exact Finset.mem_filter.mpr ⟨ha_grid, ⟨hm1, hd_a.2.1, hd_a.2.2⟩, hm4, h1, h2⟩
          · refine Finset.mem_image.mpr ⟨b.1, Finset.mem_Ico.mpr ⟨hm2, hbg.2.1⟩, ?_⟩
            exact Prod.ext rfl hdiv.1.symm
        · refine Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨polarAnc (b.1, b.2 - 1) m, ?_, ?_⟩)
          · have hd_a := polarAnc_isDesc hdesc' hm1.le hm2
            have ha_grid : polarAnc (b.1, b.2 - 1) m ∈ polarGrid K_g :=
              mem_polarGrid_iff.mpr ⟨by dsimp [polarAnc]; omega, by dsimp [polarAnc]; omega,
                polarAnc_lt_pow (b := (b.1, b.2 - 1)) (by dsimp; omega) hm2⟩
            have hpred := polarAnc_pred (b := (b.1, b.2 - 1)) (m := m) (by omega) hm2
            rw [hpred] at h2
            exact Finset.mem_filter.mpr ⟨ha_grid, ⟨hm1, hd_a.2.1, hd_a.2.2⟩, hm4, h1, h2⟩
          · refine Finset.mem_image.mpr ⟨b.1, Finset.mem_Ico.mpr ⟨hm2, hbg.2.1⟩, ?_⟩
            exact Prod.ext rfl hdiv.2.symm
    have hE0 : ∑ b ∈ E0, polarLen b.1 ≤ 2 * polarLen I₀.1 := hcol_le I₀.1 0 _
    have hE1 : ∑ b ∈ E1, polarLen b.1 ≤ 2 * ∑ a ∈ S_O2I, polarLen a.1 := by
      calc ∑ b ∈ E1, polarLen b.1
          ≤ ∑ a ∈ S_O2I, ∑ b ∈ (Finset.Ico a.1 K_max).image
              (fun k ↦ (k, a.2 * 2 ^ (k - a.1))), polarLen b.1 :=
            sum_biUnion_le fun b ↦ (polarLen_pos b.1).le
        _ ≤ ∑ a ∈ S_O2I, 2 * polarLen a.1 :=
            Finset.sum_le_sum fun a _ ↦ hcol_le a.1 0 _
        _ = 2 * ∑ a ∈ S_O2I, polarLen a.1 := (Finset.mul_sum _ _ _).symm
    have hE2 : ∑ b ∈ E2, polarLen b.1 ≤ 2 * ∑ a ∈ S_I2O, polarLen a.1 := by
      calc ∑ b ∈ E2, polarLen b.1
          ≤ ∑ a ∈ S_I2O, ∑ b ∈ (Finset.Ico a.1 K_max).image
              (fun k ↦ (k, (a.2 + 1) * 2 ^ (k - a.1))), polarLen b.1 :=
            sum_biUnion_le fun b ↦ (polarLen_pos b.1).le
        _ ≤ ∑ a ∈ S_I2O, 2 * polarLen a.1 :=
            Finset.sum_le_sum fun a _ ↦ hcol_le a.1 0 _
        _ = 2 * ∑ a ∈ S_I2O, polarLen a.1 := (Finset.mul_sum _ _ _).symm
    calc ∑ b ∈ S5, polarLen b.1 ≤ ∑ b ∈ E0 ∪ (E1 ∪ E2), polarLen b.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ (polarLen_pos b.1).le
      _ ≤ (∑ b ∈ E0, polarLen b.1) + ∑ b ∈ E1 ∪ E2, polarLen b.1 :=
          sum_union_le fun b _ ↦ (polarLen_pos b.1).le
      _ ≤ (∑ b ∈ E0, polarLen b.1) + ((∑ b ∈ E1, polarLen b.1) + ∑ b ∈ E2, polarLen b.1) :=
          add_le_add le_rfl (sum_union_le fun b _ ↦ (polarLen_pos b.1).le)
      _ ≤ 2 * polarLen I₀.1 + 2 * (∑ a ∈ S_O2I, polarLen a.1) +
            2 * ∑ a ∈ S_I2O, polarLen a.1 := by linarith
  -- 6. Bound `S6` (right neighbor is `OUT`): symmetric.
  have hS6 : ∑ b ∈ S6, polarLen b.1 ≤
      2 * polarLen I₀.1 + 2 * (∑ a ∈ S_O2I, polarLen a.1) + 2 * ∑ a ∈ S_I2O, polarLen a.1 := by
    let F0 := (Finset.Ico I₀.1 K_max).image (fun k ↦ (k, (I₀.2 + 1) * 2 ^ (k - I₀.1) - 1))
    let F1 := S_O2I.biUnion fun a ↦
      (Finset.Ico a.1 K_max).image (fun k ↦ (k, (a.2 + 1) * 2 ^ (k - a.1) - 1))
    let F2 := S_I2O.biUnion fun a ↦
      (Finset.Ico a.1 K_max).image (fun k ↦ (k, a.2 * 2 ^ (k - a.1) - 1))
    have hsub : S6 ⊆ F0 ∪ (F1 ∪ F2) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbG0, hright_out⟩
      rcases Finset.mem_filter.mp hbG0 with ⟨hb_g, hb_desc, hb_in⟩
      have hbg := mem_polarGrid_iff.mp hb_g
      by_cases hedge : b.2 + 1 = (I₀.2 + 1) * 2 ^ (b.1 - I₀.1)
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b.1, ?_, ?_⟩)
        · exact Finset.mem_Ico.mpr ⟨hb_desc.1, hbg.2.1⟩
        · exact Prod.ext rfl (by omega)
      · have hlt : b.2 + 1 < (I₀.2 + 1) * 2 ^ (b.1 - I₀.1) :=
          lt_of_le_of_ne hb_desc.2.2 hedge
        have hright_eq : polarRightNbr b.1 b.2 = b.2 + 1 := by
          have hlt2 : b.2 + 1 < 2 ^ b.1 := by
            have hpow : 2 ^ b.1 = 2 ^ I₀.1 * 2 ^ (b.1 - I₀.1) := by
              rw [← pow_add]; congr 1; have := hb_desc.1; omega
            have h1 : (I₀.2 + 1) * 2 ^ (b.1 - I₀.1) ≤ 2 ^ I₀.1 * 2 ^ (b.1 - I₀.1) :=
              Nat.mul_le_mul_right _ hj₀
            omega
          exact polarRightNbr_of_add_one_lt hlt2
        rw [hright_eq] at hright_out
        have hdesc' : IsDesc (b.1, b.2 + 1) I₀ :=
          ⟨hb_desc.1, le_trans hb_desc.2.1 (Nat.le_succ _), hlt⟩
        obtain ⟨m, hm1, hm2, hne_anc, hflip⟩ :=
          exists_side_transition_charge (P := fun x ↦ PolarIsIn B ε ε₁ x.1 x.2)
            hb_desc hdesc' hb_in hright_out
        have hne_snd : (b.2 + 1) / 2 ^ (b.1 - m) ≠ b.2 / 2 ^ (b.1 - m) := by
          intro h; apply hne_anc; exact Prod.ext rfl h.symm
        have hdiv := div_pow_two_sub_one_of_ne (j := b.2 + 1) (d := b.1 - m) (by omega)
          (by simpa using hne_snd)
        simp only [Nat.add_sub_cancel] at hdiv
        have hm4 : 4 ≤ m := by omega
        refine Finset.mem_union_right _ ?_
        rcases hflip with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨polarAnc b m, ?_, ?_⟩)
          · have hd_a := polarAnc_isDesc hb_desc hm1.le hm2
            have ha_grid : polarAnc b m ∈ polarGrid K_g :=
              mem_polarGrid_iff.mpr ⟨by dsimp [polarAnc]; omega,
                by dsimp [polarAnc]; omega, polarAnc_lt_pow hbg.2.2 hm2⟩
            have hpred := polarAnc_pred (b := b) (m := m) (by omega) hm2
            rw [hpred] at h2
            exact Finset.mem_filter.mpr ⟨ha_grid, ⟨hm1, hd_a.2.1, hd_a.2.2⟩, hm4, h1, h2⟩
          · refine Finset.mem_image.mpr ⟨b.1, Finset.mem_Ico.mpr ⟨hm2, hbg.2.1⟩, ?_⟩
            exact Prod.ext rfl (by dsimp [polarAnc]; omega)
        · refine Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨polarAnc (b.1, b.2 + 1) m, ?_, ?_⟩)
          · have hd_a := polarAnc_isDesc hdesc' hm1.le hm2
            have hlt2 : b.2 + 1 < 2 ^ b.1 := by
              have hpow : 2 ^ b.1 = 2 ^ I₀.1 * 2 ^ (b.1 - I₀.1) := by
                rw [← pow_add]; congr 1; have := hb_desc.1; omega
              have h1' : (I₀.2 + 1) * 2 ^ (b.1 - I₀.1) ≤ 2 ^ I₀.1 * 2 ^ (b.1 - I₀.1) :=
                Nat.mul_le_mul_right _ hj₀
              omega
            have ha_grid : polarAnc (b.1, b.2 + 1) m ∈ polarGrid K_g :=
              mem_polarGrid_iff.mpr ⟨by dsimp [polarAnc]; omega, by dsimp [polarAnc]; omega,
                polarAnc_lt_pow (b := (b.1, b.2 + 1)) hlt2 hm2⟩
            have hpred := polarAnc_pred (b := (b.1, b.2 + 1)) (m := m) (by omega) hm2
            rw [hpred] at h2
            exact Finset.mem_filter.mpr ⟨ha_grid, ⟨hm1, hd_a.2.1, hd_a.2.2⟩, hm4, h1, h2⟩
          · refine Finset.mem_image.mpr ⟨b.1, Finset.mem_Ico.mpr ⟨hm2, hbg.2.1⟩, ?_⟩
            exact Prod.ext rfl (by dsimp [polarAnc]; omega)
    have hF0 : ∑ b ∈ F0, polarLen b.1 ≤ 2 * polarLen I₀.1 := hcol_le I₀.1 0 _
    have hF1 : ∑ b ∈ F1, polarLen b.1 ≤ 2 * ∑ a ∈ S_O2I, polarLen a.1 := by
      calc ∑ b ∈ F1, polarLen b.1
          ≤ ∑ a ∈ S_O2I, ∑ b ∈ (Finset.Ico a.1 K_max).image
              (fun k ↦ (k, (a.2 + 1) * 2 ^ (k - a.1) - 1)), polarLen b.1 :=
            sum_biUnion_le fun b ↦ (polarLen_pos b.1).le
        _ ≤ ∑ a ∈ S_O2I, 2 * polarLen a.1 :=
            Finset.sum_le_sum fun a _ ↦ hcol_le a.1 0 _
        _ = 2 * ∑ a ∈ S_O2I, polarLen a.1 := (Finset.mul_sum _ _ _).symm
    have hF2 : ∑ b ∈ F2, polarLen b.1 ≤ 2 * ∑ a ∈ S_I2O, polarLen a.1 := by
      calc ∑ b ∈ F2, polarLen b.1
          ≤ ∑ a ∈ S_I2O, ∑ b ∈ (Finset.Ico a.1 K_max).image
              (fun k ↦ (k, a.2 * 2 ^ (k - a.1) - 1)), polarLen b.1 :=
            sum_biUnion_le fun b ↦ (polarLen_pos b.1).le
        _ ≤ ∑ a ∈ S_I2O, 2 * polarLen a.1 :=
            Finset.sum_le_sum fun a _ ↦ hcol_le a.1 0 _
        _ = 2 * ∑ a ∈ S_I2O, polarLen a.1 := (Finset.mul_sum _ _ _).symm
    calc ∑ b ∈ S6, polarLen b.1 ≤ ∑ b ∈ F0 ∪ (F1 ∪ F2), polarLen b.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ (polarLen_pos b.1).le
      _ ≤ (∑ b ∈ F0, polarLen b.1) + ∑ b ∈ F1 ∪ F2, polarLen b.1 :=
          sum_union_le fun b _ ↦ (polarLen_pos b.1).le
      _ ≤ (∑ b ∈ F0, polarLen b.1) + ((∑ b ∈ F1, polarLen b.1) + ∑ b ∈ F2, polarLen b.1) :=
          add_le_add le_rfl (sum_union_le fun b _ ↦ (polarLen_pos b.1).le)
      _ ≤ 2 * polarLen I₀.1 + 2 * (∑ a ∈ S_O2I, polarLen a.1) +
            2 * ∑ a ∈ S_I2O, polarLen a.1 := by linarith
  -- 3 & 4. Bound `S3 ∪ S4` by injecting left and right `OUT` children disjointly into `S_I2O`.
  have hS34 : ∑ b ∈ S3 ∪ S4, polarLen b.1 ≤ 2 * ∑ c ∈ S_I2O, polarLen c.1 := by
    have hdisj_img : Disjoint (S3.image fun b ↦ (b.1 + 1, 2 * b.2))
        (S4.image fun b ↦ (b.1 + 1, 2 * b.2 + 1)) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rcases Finset.mem_image.mp hc1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hc2 with ⟨b, _, h⟩
      have := congrArg Prod.snd h; omega
    let fL : ℕ × ℕ → ℕ × ℕ := fun b ↦ (b.1 + 1, 2 * b.2)
    let fR : ℕ × ℕ → ℕ × ℕ := fun b ↦ (b.1 + 1, 2 * b.2 + 1)
    have hfL_inj : Function.Injective fL := fun a b h ↦ by
      have h1 : a.1 + 1 = b.1 + 1 := congrArg Prod.fst h
      have h2 : 2 * a.2 = 2 * b.2 := congrArg Prod.snd h
      ext <;> omega
    have hfR_inj : Function.Injective fR := fun a b h ↦ by
      have h1 : a.1 + 1 = b.1 + 1 := congrArg Prod.fst h
      have h2 : 2 * a.2 + 1 = 2 * b.2 + 1 := congrArg Prod.snd h
      ext <;> omega
    have hfL_sub : S3.image fL ⊆ S_I2O := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp hb with ⟨hbG0, hch⟩
      rcases Finset.mem_filter.mp hbG0 with ⟨hb_g, hb_desc, hb_in⟩
      have hbg := mem_polarGrid_iff.mp hb_g
      dsimp only [fL]
      refine Finset.mem_filter.mpr ⟨mem_polarGrid_iff.mpr ⟨by omega, by omega, ?_⟩, ?_, ?_⟩
      · rw [pow_succ]; omega
      · have hch_b : IsDesc (b.1 + 1, 2 * b.2) b := by
          refine ⟨by omega, ?_, ?_⟩ <;> simp only [Nat.add_sub_cancel_left, pow_one] <;> omega
        have hd := isDesc_trans hch_b hb_desc
        exact ⟨by have := hb_desc.1; omega, hd.2.1, hd.2.2⟩
      · refine ⟨by omega, hch, ?_⟩
        have h2 : 2 * b.2 / 2 = b.2 := by omega
        rwa [Nat.add_sub_cancel, h2]
    have hfR_sub : S4.image fR ⊆ S_I2O := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp hb with ⟨hbG0, hch⟩
      rcases Finset.mem_filter.mp hbG0 with ⟨hb_g, hb_desc, hb_in⟩
      have hbg := mem_polarGrid_iff.mp hb_g
      dsimp only [fR]
      refine Finset.mem_filter.mpr ⟨mem_polarGrid_iff.mpr ⟨by omega, by omega, ?_⟩, ?_, ?_⟩
      · rw [pow_succ]; omega
      · have hch_b : IsDesc (b.1 + 1, 2 * b.2 + 1) b := by
          refine ⟨by omega, ?_, ?_⟩ <;> simp only [Nat.add_sub_cancel_left, pow_one] <;> omega
        have hd := isDesc_trans hch_b hb_desc
        exact ⟨by have := hb_desc.1; omega, hd.2.1, hd.2.2⟩
      · refine ⟨by omega, hch, ?_⟩
        have h2 : (2 * b.2 + 1) / 2 = b.2 := by omega
        rwa [Nat.add_sub_cancel, h2]
    have hsumL : ∑ b ∈ S3, polarLen b.1 = 2 * ∑ c ∈ S3.image fL, polarLen c.1 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hfL_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; dsimp [fL]; rw [polarLen_succ]; ring
    have hsumR : ∑ b ∈ S4, polarLen b.1 = 2 * ∑ c ∈ S4.image fR, polarLen c.1 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hfR_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; dsimp [fR]; rw [polarLen_succ]; ring
    have hunion_sub : S3.image fL ∪ S4.image fR ⊆ S_I2O := Finset.union_subset hfL_sub hfR_sub
    have hunion_sum : (∑ c ∈ S3.image fL, polarLen c.1) + ∑ c ∈ S4.image fR, polarLen c.1 ≤
        ∑ c ∈ S_I2O, polarLen c.1 := by
      rw [← Finset.sum_union hdisj_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun c _ _ ↦ (polarLen_pos c.1).le
    calc ∑ b ∈ S3 ∪ S4, polarLen b.1
        ≤ (∑ b ∈ S3, polarLen b.1) + ∑ b ∈ S4, polarLen b.1 :=
          sum_union_le fun b _ ↦ (polarLen_pos b.1).le
      _ = 2 * ((∑ c ∈ S3.image fL, polarLen c.1) + ∑ c ∈ S4.image fR, polarLen c.1) := by
          rw [hsumL, hsumR]; ring
      _ ≤ 2 * ∑ c ∈ S_I2O, polarLen c.1 := by linarith
  have hBdry_sub : (polarGrid K_max).filter (fun b ↦ IsDesc b I₀ ∧ IsPolarBdry B ε ε₁ b) ⊆
      S1 ∪ (S2 ∪ ((S3 ∪ S4) ∪ (S5 ∪ S6))) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb_g, hb_desc, hb_in, hdisj⟩
    have hbG0 : b ∈ G0 := Finset.mem_filter.mpr ⟨hb_g, hb_desc, hb_in⟩
    rcases hdisj with h1 | h2 | h3 | h4 | h5 | h6
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbG0, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbG0, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbG0, h3⟩))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbG0, h4⟩))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbG0, h5⟩))))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbG0, h6⟩))))
  have hG_sub : G ⊆ (polarGrid K_max).filter (fun b ↦ IsDesc b I₀ ∧ IsPolarBdry B ε ε₁ b) := by
    intro b hb
    rcases hG b hb with ⟨h1, h2, h3⟩
    exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
  calc ∑ b ∈ G, polarLen b.1
      ≤ ∑ b ∈ (polarGrid K_max).filter (fun b ↦ IsDesc b I₀ ∧ IsPolarBdry B ε ε₁ b),
          polarLen b.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun b _ _ ↦ (polarLen_pos b.1).le
    _ ≤ ∑ b ∈ S1 ∪ (S2 ∪ ((S3 ∪ S4) ∪ (S5 ∪ S6))), polarLen b.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hBdry_sub fun b _ _ ↦ (polarLen_pos b.1).le
    _ ≤ (∑ b ∈ S1, polarLen b.1) +
        ((∑ b ∈ S2, polarLen b.1) +
          ((∑ b ∈ S3 ∪ S4, polarLen b.1) +
            ((∑ b ∈ S5, polarLen b.1) + ∑ b ∈ S6, polarLen b.1))) := by
        refine (sum_union_le fun b _ ↦ (polarLen_pos b.1).le).trans ?_
        gcongr
        refine (sum_union_le fun b _ ↦ (polarLen_pos b.1).le).trans ?_
        gcongr
        refine (sum_union_le fun b _ ↦ (polarLen_pos b.1).le).trans ?_
        gcongr
        exact sum_union_le fun b _ ↦ (polarLen_pos b.1).le
    _ ≤ 6 * polarLen I₀.1 + 5 * (∑ b ∈ S_O2I, polarLen b.1) +
          6 * ∑ b ∈ S_I2O, polarLen b.1 := by linarith

/-- **Combinatorial Boundary Carleson Bound**: for a finite Blaschke product `B` and
`0 < ε ≤ 1 / 2` (with inner threshold `ε₁ = ε ^ 200000`), the sum of `polarLen b.1` over all
combinatorial boundary boxes `b ∈ polarGrid K_max` inside any `I₀` is at most
`28 * polarLen I₀.1`. -/
public theorem polar_bdry_carleson_sum (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (K_max : ℕ) {I₀ : ℕ × ℕ} (hk₀ : 3 ≤ I₀.1) (hj₀ : I₀.2 < 2 ^ I₀.1)
    {G : Finset (ℕ × ℕ)}
    (hG : ∀ b ∈ G, b ∈ polarGrid K_max ∧ IsDesc b I₀ ∧
      IsPolarBdry (blaschkeProduct u A) ε (ε ^ (200000 : ℕ)) b) :
    ∑ b ∈ G, polarLen b.1 ≤ 28 * polarLen I₀.1 := by
  classical
  have htr := (polar_transition_bounds u hA hε0 hε1 (K_max + 1) hk₀ hj₀).2.2
  have hlin := polar_bdry_sum_le_transitions (blaschkeProduct u A) ε (ε ^ (200000 : ℕ))
    K_max hk₀ hj₀ hG
  linarith [htr.1, htr.2]

end PolarBoundary

end PaperLib.Analysis.CoronaCauchyBeltrami
