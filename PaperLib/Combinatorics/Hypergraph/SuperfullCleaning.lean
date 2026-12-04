module

public import PaperLib.Combinatorics.Hypergraph.PairCodegree

import Mathlib.Tactic.Linarith

/-!
# Superfullness and the Hypergraph Cleaning Algorithm

This module defines `(d, k)`-superfullness and formalizes the Kostochka–Mubayi–Verstraëte
cleaning algorithm for finite `3`-uniform hypergraphs over `TauCeti.UniformHypergraph`:

1. **Superfullness (`IsSuperfull`)**: `(d, k)`-superfullness, unfolding lemmas, downward
   monotonicity in `d` and `k`, emptiness, and `IsSuperfull.isDFull`.
2. **Cleaning algorithm**: `cleaningInit`, `cleaningEdgeType`, `CleaningTrace`,
   `CleaningTrace.output`, `CleaningTrace.seq_edges_subset`,
   `CleaningTrace.output_edges_subset_cleaningInit`, `CleaningTrace.edges_subset`,
   `CleaningTrace.isSuperfull_output`, and `nonempty_cleaningTrace`.

## Main declarations

- `TauCeti.UniformHypergraph.IsSuperfull`, `isSuperfull_def`, `isSuperfull_iff`,
  `IsSuperfull.isDFull`, `IsSuperfull.mono_left`, `IsSuperfull.mono_right`
- `TauCeti.UniformHypergraph.cleaningInit`, `cleaningEdgeType`, `CleaningTrace`,
  `CleaningTrace.output`, `CleaningTrace.edges_subset`, `CleaningTrace.isSuperfull_output`,
  `nonempty_cleaningTrace`
-/

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Superfullness -/

section Superfullness

variable {V : Type*} [DecidableEq V]

/-- A `3`-uniform hypergraph `H` is **`(d, k)`-superfull** if it is `d`-full and every hyperedge
`e ∈ H.edges` contains at most one `2`-element subset `p ⊆ e` with `H.codegree p < k`. -/
@[expose]
public def IsSuperfull (H : UniformHypergraph 3 V) (d k : ℕ) : Prop :=
  H.IsDFull d ∧ ∀ e ∈ H.edges, #(e.powersetCard 2 |>.filter fun p ↦ H.codegree p < k) ≤ 1

/-- Definitional unfolding of `H.IsSuperfull d k`. -/
public lemma isSuperfull_def (H : UniformHypergraph 3 V) (d k : ℕ) :
    H.IsSuperfull d k =
      (H.IsDFull d ∧ ∀ e ∈ H.edges, #(e.powersetCard 2 |>.filter fun p ↦ H.codegree p < k) ≤ 1) :=
  rfl

/-- Logical characterization of `H.IsSuperfull d k`. -/
public lemma isSuperfull_iff {H : UniformHypergraph 3 V} {d k : ℕ} :
    H.IsSuperfull d k ↔
      H.IsDFull d ∧ ∀ e ∈ H.edges, #(e.powersetCard 2 |>.filter fun p ↦ H.codegree p < k) ≤ 1 :=
  Iff.rfl

/-- A `(d, k)`-superfull `3`-uniform hypergraph is `d`-full. -/
public lemma IsSuperfull.isDFull {H : UniformHypergraph 3 V} {d k : ℕ} (hH : H.IsSuperfull d k) :
    H.IsDFull d :=
  hH.1

/-- Downward monotonicity of `(d, k)`-superfullness in `d`. -/
public lemma IsSuperfull.mono_left {H : UniformHypergraph 3 V} {d₁ d₂ k : ℕ} (hd : d₁ ≤ d₂)
    (hH : H.IsSuperfull d₂ k) :
    H.IsSuperfull d₁ k :=
  ⟨hH.1.mono hd, hH.2⟩

/-- Downward monotonicity of `(d, k)`-superfullness in `k`. -/
public lemma IsSuperfull.mono_right {H : UniformHypergraph 3 V} {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hH : H.IsSuperfull d k₂) :
    H.IsSuperfull d k₁ := by
  refine ⟨hH.1, fun e he ↦ (card_le_card ?_).trans (hH.2 e he)⟩
  intro p hp
  rcases mem_filter.mp hp with ⟨hp_sub, hlt⟩
  exact mem_filter.mpr ⟨hp_sub, hlt.trans_le hk⟩

/-- The empty `3`-uniform hypergraph is `(d, k)`-superfull for all `d, k`. -/
@[simp]
public lemma isSuperfull_empty (d k : ℕ) : (empty 3 V).IsSuperfull d k := by
  refine ⟨isDFull_empty d, fun e he ↦ ?_⟩
  simp at he

end Superfullness

/-! ### Cleaning Algorithm -/

section CleaningAlgorithm

variable {V : Type*} [DecidableEq V]

/-- Initialization `H₀ = {e ∈ H.edges | 3 * k < H.edgeMaxCodegree e}` of the cleaning
algorithm. -/
@[expose]
public def cleaningInit (H : UniformHypergraph 3 V) (k : ℕ) : UniformHypergraph 3 V where
  edges := H.edges.filter fun e ↦ 3 * k < H.edgeMaxCodegree e
  edge_card _ he := H.edge_card _ (mem_filter.mp he).1

/-- Definitional unfolding of `cleaningInit H k`. -/
public lemma cleaningInit_def (H : UniformHypergraph 3 V) (k : ℕ) :
    cleaningInit H k =
      ⟨H.edges.filter fun e ↦ 3 * k < H.edgeMaxCodegree e,
        fun _ he ↦ H.edge_card _ (mem_filter.mp he).1⟩ :=
  rfl

/-- Hyperedge set of `cleaningInit H k`. -/
public lemma edges_cleaningInit (H : UniformHypergraph 3 V) (k : ℕ) :
    (cleaningInit H k).edges = H.edges.filter fun e ↦ 3 * k < H.edgeMaxCodegree e :=
  rfl

/-- Membership characterization for `(cleaningInit H k).edges`. -/
@[simp, grind =]
public lemma mem_cleaningInit_edges_iff {H : UniformHypergraph 3 V} {k : ℕ} {e : Finset V} :
    e ∈ (cleaningInit H k).edges ↔ e ∈ H.edges ∧ 3 * k < H.edgeMaxCodegree e := by
  rw [edges_cleaningInit, mem_filter]

/-- `cleaningInit H k` is a subhypergraph of `H`. -/
public lemma cleaningInit_edges_subset (H : UniformHypergraph 3 V) (k : ℕ) :
    (cleaningInit H k).edges ⊆ H.edges :=
  filter_subset _ _

/-- Classification of a `2`-element subset `e` in the cleaning algorithm for `(H, k, t)`:
- `some 1`: `e ∈ H.shadow` and `H.codegree e < t`;
- `some 2`: `e ∈ H.shadow`, `H.codegree e = t`, and there exists `f' ∈ H.shadow` with
  `#(e ∩ f') = 1`, `H.codegree f' = t`, and `e ∪ f' ∈ H.edges`;
- `some 3`: `e ∈ H.shadow` and `t + 1 ≤ H.codegree e ≤ 3 * k - 1`;
- `none`: otherwise. -/
@[expose]
public def cleaningEdgeType (H : UniformHypergraph 3 V) (k t : ℕ) (e : Finset V) : Option ℕ :=
  if e ∈ H.shadow then
    if H.codegree e < t then some 1
    else if H.codegree e = t ∧
        ∃ f' ∈ H.shadow, #(e ∩ f') = 1 ∧ H.codegree f' = t ∧ e ∪ f' ∈ H.edges then
      some 2
    else if t + 1 ≤ H.codegree e ∧ H.codegree e ≤ 3 * k - 1 then some 3
    else none
  else none

/-- Definitional unfolding of `H.cleaningEdgeType k t e`. -/
public lemma cleaningEdgeType_def (H : UniformHypergraph 3 V) (k t : ℕ) (e : Finset V) :
    H.cleaningEdgeType k t e =
      if e ∈ H.shadow then
        if H.codegree e < t then some 1
        else if H.codegree e = t ∧
            ∃ f' ∈ H.shadow, #(e ∩ f') = 1 ∧ H.codegree f' = t ∧ e ∪ f' ∈ H.edges then
          some 2
        else if t + 1 ≤ H.codegree e ∧ H.codegree e ≤ 3 * k - 1 then some 3
        else none
      else none :=
  rfl

/-- Characterization of `H.cleaningEdgeType k t e = some 1`. -/
public theorem cleaningEdgeType_eq_some_one {H : UniformHypergraph 3 V} {k t : ℕ} {e : Finset V} :
    H.cleaningEdgeType k t e = some 1 ↔ e ∈ H.shadow ∧ H.codegree e < t := by
  rw [cleaningEdgeType_def]
  by_cases hs : e ∈ H.shadow
  · simp only [hs, ↓reduceIte]
    by_cases h1 : H.codegree e < t
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> simp
  · simp [hs]

/-- Characterization of `H.cleaningEdgeType k t e = some 2`. -/
public theorem cleaningEdgeType_eq_some_two {H : UniformHypergraph 3 V} {k t : ℕ} {e : Finset V} :
    H.cleaningEdgeType k t e = some 2 ↔
      e ∈ H.shadow ∧ H.codegree e = t ∧
        ∃ f' ∈ H.shadow, #(e ∩ f') = 1 ∧ H.codegree f' = t ∧ e ∪ f' ∈ H.edges := by
  rw [cleaningEdgeType_def]
  by_cases hs : e ∈ H.shadow
  · simp only [hs, ↓reduceIte]
    by_cases h1 : H.codegree e < t
    · have hne : H.codegree e ≠ t := Nat.ne_of_lt h1
      simp [h1, hne]
    · simp only [h1, ↓reduceIte]
      split_ifs with h2 h3
      · simp [h2]
      · simp [h2]
      · simp [h2]
  · simp [hs]

/-- Characterization of `H.cleaningEdgeType k t e = some 3`. -/
public theorem cleaningEdgeType_eq_some_three {H : UniformHypergraph 3 V} {k t : ℕ}
    {e : Finset V} :
    H.cleaningEdgeType k t e = some 3 ↔
      e ∈ H.shadow ∧ t + 1 ≤ H.codegree e ∧ H.codegree e ≤ 3 * k - 1 := by
  rw [cleaningEdgeType_def]
  by_cases hs : e ∈ H.shadow
  · simp only [hs, ↓reduceIte]
    by_cases h1 : H.codegree e < t
    · have hnot : ¬ t + 1 ≤ H.codegree e := by omega
      simp [h1, hnot]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : H.codegree e = t ∧
          ∃ f' ∈ H.shadow, #(e ∩ f') = 1 ∧ H.codegree f' = t ∧ e ∪ f' ∈ H.edges
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        split_ifs with h3
        · simp [h3]
        · simp only [false_iff, not_and]
          omega
  · simp [hs]

/-- Characterization of `H.cleaningEdgeType k t e = none`. -/
public theorem cleaningEdgeType_eq_none {H : UniformHypergraph 3 V} {k t : ℕ} {e : Finset V} :
    H.cleaningEdgeType k t e = none ↔
      e ∉ H.shadow ∨
        (t ≤ H.codegree e ∧
          (H.codegree e = t →
            ∀ f' ∈ H.shadow, #(e ∩ f') = 1 → H.codegree f' = t → e ∪ f' ∉ H.edges) ∧
          (t + 1 ≤ H.codegree e → 3 * k ≤ H.codegree e)) := by
  rw [cleaningEdgeType_def]
  by_cases hs : e ∈ H.shadow
  · simp only [hs, ↓reduceIte, not_true_eq_false, false_or]
    by_cases h1 : H.codegree e < t
    · have hnot : ¬ t ≤ H.codegree e := by omega
      simp [h1, hnot]
    · have hle : t ≤ H.codegree e := Nat.le_of_not_lt h1
      simp only [h1, ↓reduceIte, hle, true_and]
      by_cases h2 : H.codegree e = t ∧
          ∃ f' ∈ H.shadow, #(e ∩ f') = 1 ∧ H.codegree f' = t ∧ e ∪ f' ∈ H.edges
      · simp only [h2, and_self, ↓reduceIte, reduceCtorEq, false_iff]
        rcases h2 with ⟨_, f', hf', hcard, hcf', hunion⟩
        exact fun h ↦ h.1 trivial f' hf' hcard hcf' hunion
      · simp only [h2, ↓reduceIte]
        by_cases h3 : t + 1 ≤ H.codegree e ∧ H.codegree e ≤ 3 * k - 1
        · simp only [h3, and_self, ↓reduceIte, reduceCtorEq, false_iff]
          exact fun h ↦ absurd (h.2 trivial) (by omega)
        · simp only [h3, ↓reduceIte, true_iff]
          refine ⟨fun heq f' hf' hcard hcf' hunion ↦ h2 ⟨heq, f', hf', hcard, hcf', hunion⟩,
            fun hgt ↦ ?_⟩
          by_contra hlt
          exact h3 ⟨hgt, by omega⟩
  · simp [hs]

/-- Any value returned by `cleaningEdgeType` is one of `1`, `2`, or `3`. -/
lemma cleaningEdgeType_eq_some_range {H : UniformHypergraph 3 V} {k t : ℕ} {e : Finset V}
    {ty : ℕ} (h : H.cleaningEdgeType k t e = some ty) :
    ty = 1 ∨ ty = 2 ∨ ty = 3 := by
  rw [cleaningEdgeType_def] at h
  split_ifs at h <;> simp_all

/-- A finite execution trace of the cleaning algorithm on `(H, k, t)`. -/
structure CleaningTrace (H : UniformHypergraph 3 V) (k t : ℕ) where
  /-- Number of edge-pair deletion steps. -/
  length : ℕ
  /-- Sequence of `3`-uniform hypergraphs `H₀, H₁, ..., H_q`. -/
  seq : Fin (length + 1) → UniformHypergraph 3 V
  /-- Sequence of deleted shadow pairs `f₁, ..., f_q`. -/
  deleted : Fin length → Finset V
  /-- Initial hypergraph equals `cleaningInit H k`. -/
  init_eq : seq 0 = cleaningInit H k
  /-- At each step, `deleted i` is a shadow pair of minimum cleaning type in `seq i`. -/
  step_spec : ∀ i : Fin length,
    deleted i ∈ (seq i.castSucc).shadow ∧
      ∃ ty : ℕ, (seq i.castSucc).cleaningEdgeType k t (deleted i) = some ty ∧
        ∀ e ∈ (seq i.castSucc).shadow, ∀ ty' : ℕ,
          (seq i.castSucc).cleaningEdgeType k t e = some ty' → ty ≤ ty'
  /-- Each step deletes all hyperedges containing `deleted i`. -/
  step_next : ∀ i : Fin length,
    (seq i.succ).edges = (seq i.castSucc).edges.filter (fun E ↦ ¬ deleted i ⊆ E)
  /-- The terminal hypergraph has no type-1, type-2, or type-3 shadow edges. -/
  terminal : ∀ e ∈ (seq (Fin.last length)).shadow,
    (seq (Fin.last length)).cleaningEdgeType k t e = none

/-- The terminal `3`-uniform hypergraph `H_q` produced by a cleaning trace `tr`. -/
def CleaningTrace.output {H : UniformHypergraph 3 V} {k t : ℕ} (tr : CleaningTrace H k t) :
    UniformHypergraph 3 V :=
  tr.seq (Fin.last tr.length)

/-- Definitional unfolding of `tr.output`. -/
lemma CleaningTrace.output_def {H : UniformHypergraph 3 V} {k t : ℕ} (tr : CleaningTrace H k t) :
    tr.output = tr.seq (Fin.last tr.length) :=
  rfl

/-- Every hypergraph `tr.seq i` in a cleaning trace has edge set contained in
`(cleaningInit H k).edges`. -/
theorem CleaningTrace.seq_edges_subset {H : UniformHypergraph 3 V} {k t : ℕ}
    (tr : CleaningTrace H k t) (i : Fin (tr.length + 1)) :
    (tr.seq i).edges ⊆ (cleaningInit H k).edges := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
      change (tr.seq 0).edges ⊆ (cleaningInit H k).edges
      rw [tr.init_eq]
  | succ m ih =>
      have hm0 : m < tr.length := Nat.lt_of_succ_lt_succ hm
      have hih := ih (Nat.lt_succ_of_lt hm0)
      have hnext := tr.step_next ⟨m, hm0⟩
      have hsub : (tr.seq ⟨m + 1, hm⟩).edges ⊆ (tr.seq ⟨m, Nat.lt_succ_of_lt hm0⟩).edges := by
        change (tr.seq (Fin.succ ⟨m, hm0⟩)).edges ⊆ (tr.seq (Fin.castSucc ⟨m, hm0⟩)).edges
        rw [hnext]
        exact filter_subset _ _
      exact hsub.trans hih

/-- The output of a cleaning trace is a subhypergraph of `cleaningInit H k`. -/
theorem CleaningTrace.output_edges_subset_cleaningInit {H : UniformHypergraph 3 V} {k t : ℕ}
    (tr : CleaningTrace H k t) :
    tr.output.edges ⊆ (cleaningInit H k).edges :=
  tr.seq_edges_subset (Fin.last tr.length)

/-- The output of a cleaning trace is a subhypergraph of `H`. -/
theorem CleaningTrace.edges_subset {H : UniformHypergraph 3 V} {k t : ℕ}
    (tr : CleaningTrace H k t) :
    tr.output.edges ⊆ H.edges :=
  tr.output_edges_subset_cleaningInit.trans (cleaningInit_edges_subset H k)

/-- Every shadow pair of `tr.output` has `cleaningEdgeType` equal to `none`. -/
lemma CleaningTrace.terminal_output {H : UniformHypergraph 3 V} {k t : ℕ}
    (tr : CleaningTrace H k t) {e : Finset V} (he : e ∈ tr.output.shadow) :
    tr.output.cleaningEdgeType k t e = none :=
  tr.terminal e he

/-- The output hypergraph `tr.output` of any cleaning trace on `(H, k, t)` is
`(t, 3 * k)`-superfull. -/
theorem CleaningTrace.isSuperfull_output {H : UniformHypergraph 3 V} {k t : ℕ}
    (tr : CleaningTrace H k t) :
    tr.output.IsSuperfull t (3 * k) := by
  have hfull : tr.output.IsDFull t := by
    intro s hs
    have hnone := (cleaningEdgeType_eq_none).mp (tr.terminal_output hs)
    rcases hnone with hs_not | hcond
    · exact absurd hs hs_not
    · exact hcond.1
  refine ⟨hfull, fun E hE ↦ ?_⟩
  by_contra hlt
  have hgt : 1 < #(E.powersetCard 2 |>.filter fun p ↦ tr.output.codegree p < 3 * k) :=
    Nat.lt_of_not_le hlt
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hgt
  rcases mem_filter.mp hp₁ with ⟨hp₁_sub, hlt₁⟩
  rcases mem_filter.mp hp₂ with ⟨hp₂_sub, hlt₂⟩
  rcases mem_powersetCard.mp hp₁_sub with ⟨hp₁E, hp₁_card⟩
  rcases mem_powersetCard.mp hp₂_sub with ⟨hp₂E, hp₂_card⟩
  have hE_card : #E = 3 := tr.output.edge_card E hE
  have hp₁_shad : p₁ ∈ tr.output.shadow :=
    (mem_shadow_iff (by decide : 1 ≤ 3)).mpr ⟨hp₁_card, E, hE, hp₁E⟩
  have hp₂_shad : p₂ ∈ tr.output.shadow :=
    (mem_shadow_iff (by decide : 1 ≤ 3)).mpr ⟨hp₂_card, E, hE, hp₂E⟩
  have hnone₁ := (cleaningEdgeType_eq_none).mp (tr.terminal_output hp₁_shad)
  rcases hnone₁ with hnot | ⟨ht₁, hnot2, h3₁⟩
  · exact absurd hp₁_shad hnot
  have hnone₂ := (cleaningEdgeType_eq_none).mp (tr.terminal_output hp₂_shad)
  rcases hnone₂ with hnot | ⟨ht₂, _, h3₂⟩
  · exact absurd hp₂_shad hnot
  have hcodeg₁ : tr.output.codegree p₁ = t := by
    by_contra hne₁
    have hle := h3₁ (Nat.lt_of_le_of_ne ht₁ (Ne.symm hne₁))
    exact Nat.not_le_of_lt hlt₁ hle
  have hcodeg₂ : tr.output.codegree p₂ = t := by
    by_contra hne₂
    have hle := h3₂ (Nat.lt_of_le_of_ne ht₂ (Ne.symm hne₂))
    exact Nat.not_le_of_lt hlt₂ hle
  have hunion_sub : p₁ ∪ p₂ ⊆ E := union_subset hp₁E hp₂E
  have hunion_card_le : #(p₁ ∪ p₂) ≤ 3 := hE_card ▸ card_le_card hunion_sub
  have hunion_card_ge : 3 ≤ #(p₁ ∪ p₂) := by
    by_contra hlt_u
    have hle_u : #(p₁ ∪ p₂) ≤ 2 := by omega
    have h1 : p₁ = p₁ ∪ p₂ := eq_of_subset_of_card_le subset_union_left (by omega)
    have h2 : p₂ = p₁ ∪ p₂ := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (h1.trans h2.symm)
  have hunion_eq : p₁ ∪ p₂ = E := eq_of_subset_of_card_le hunion_sub (by omega)
  have hinter_card : #(p₁ ∩ p₂) = 1 := by
    have h := card_inter_add_card_union p₁ p₂
    rw [hp₁_card, hp₂_card, hunion_eq, hE_card] at h
    omega
  exact hnot2 hcodeg₁ p₂ hp₂_shad hinter_card hcodeg₂ (hunion_eq.symm ▸ hE)

private lemma exists_minType_shadow_edge {H : UniformHypergraph 3 V} {k t : ℕ}
    (hbad : ∃ e ∈ H.shadow, H.cleaningEdgeType k t e ≠ none) :
    ∃ e ∈ H.shadow, ∃ ty : ℕ, H.cleaningEdgeType k t e = some ty ∧
      ∀ e' ∈ H.shadow, ∀ ty' : ℕ, H.cleaningEdgeType k t e' = some ty' → ty ≤ ty' := by
  by_cases h1 : ∃ e ∈ H.shadow, H.cleaningEdgeType k t e = some 1
  · rcases h1 with ⟨e, he, hty⟩
    refine ⟨e, he, 1, hty, fun e' _ ty' hty' ↦ ?_⟩
    rcases cleaningEdgeType_eq_some_range hty' with rfl | rfl | rfl <;> omega
  · by_cases h2 : ∃ e ∈ H.shadow, H.cleaningEdgeType k t e = some 2
    · rcases h2 with ⟨e, he, hty⟩
      refine ⟨e, he, 2, hty, fun e' he' ty' hty' ↦ ?_⟩
      rcases cleaningEdgeType_eq_some_range hty' with rfl | rfl | rfl
      · exact absurd ⟨e', he', hty'⟩ h1
      · omega
      · omega
    · rcases hbad with ⟨e, he, hne⟩
      cases hty : H.cleaningEdgeType k t e with
      | none => exact absurd hty hne
      | some ty =>
          rcases cleaningEdgeType_eq_some_range hty with rfl | rfl | rfl
          · exact absurd ⟨e, he, hty⟩ h1
          · exact absurd ⟨e, he, hty⟩ h2
          · refine ⟨e, he, 3, hty, fun e' he' ty' hty' ↦ ?_⟩
            rcases cleaningEdgeType_eq_some_range hty' with rfl | rfl | rfl
            · exact absurd ⟨e', he', hty'⟩ h1
            · exact absurd ⟨e', he', hty'⟩ h2
            · omega

private lemma exists_cleaningTrace_from (k t : ℕ) :
    ∀ (n : ℕ) (H₀ : UniformHypergraph 3 V), #H₀.edges ≤ n →
      ∃ (len : ℕ) (seq : Fin (len + 1) → UniformHypergraph 3 V) (del : Fin len → Finset V),
        seq 0 = H₀ ∧
        (∀ i : Fin len, del i ∈ (seq i.castSucc).shadow ∧
          ∃ ty : ℕ, (seq i.castSucc).cleaningEdgeType k t (del i) = some ty ∧
            ∀ e ∈ (seq i.castSucc).shadow, ∀ ty' : ℕ,
              (seq i.castSucc).cleaningEdgeType k t e = some ty' → ty ≤ ty') ∧
        (∀ i : Fin len,
          (seq i.succ).edges = (seq i.castSucc).edges.filter (fun E ↦ ¬ del i ⊆ E)) ∧
        (∀ e ∈ (seq (Fin.last len)).shadow,
          (seq (Fin.last len)).cleaningEdgeType k t e = none) := by
  intro n
  induction n with
  | zero =>
      intro H₀ hn
      have hempty : H₀.edges = ∅ := card_eq_zero.mp (Nat.le_zero.mp hn)
      refine ⟨0, fun _ ↦ H₀, Fin.elim0, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      intro e he
      rw [shadow_def, hempty, Finset.shadow_empty] at he
      simp at he
  | succ n ih =>
      intro H₀ hn
      by_cases hbad : ∃ e ∈ H₀.shadow, H₀.cleaningEdgeType k t e ≠ none
      · obtain ⟨e₀, he₀_shad, ty, hty, hmin⟩ := exists_minType_shadow_edge hbad
        let H₁ : UniformHypergraph 3 V :=
          ⟨H₀.edges.filter fun E ↦ ¬ e₀ ⊆ E, fun E hE ↦ H₀.edge_card E (mem_filter.mp hE).1⟩
        obtain ⟨E₀, hE₀, x, _, hx⟩ := mem_shadow_iff_exists_erase.mp he₀_shad
        have he₀E₀ : e₀ ⊆ E₀ := hx ▸ erase_subset x E₀
        have hlt : #H₁.edges < #H₀.edges := by
          refine card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun hEq ↦ ?_⟩)
          have hmem : E₀ ∈ H₁.edges := hEq.symm ▸ hE₀
          exact (mem_filter.mp hmem).2 he₀E₀
        have hle : #H₁.edges ≤ n := by omega
        obtain ⟨len', seq', del', hinit', hspec', hnext', hterm'⟩ := ih H₁ hle
        refine ⟨len' + 1, Fin.cons (α := fun _ ↦ UniformHypergraph 3 V) H₀ seq',
          Fin.cons (α := fun _ ↦ Finset V) e₀ del', rfl, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact ⟨he₀_shad, ty, hty, hmin⟩
          · intro j
            simpa [Fin.castSucc_succ, Fin.cons_succ] using hspec' j
        · intro i
          refine Fin.cases ?_ ?_ i
          · change (Fin.cons (α := fun _ ↦ UniformHypergraph 3 V) H₀ seq' (Fin.succ 0)).edges =
              (Fin.cons (α := fun _ ↦ UniformHypergraph 3 V) H₀ seq' (Fin.castSucc 0)).edges.filter
                (fun E ↦ ¬ Fin.cons (α := fun _ ↦ Finset V) e₀ del' 0 ⊆ E)
            rw [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero, hinit']
          · intro j
            change (Fin.cons (α := fun _ ↦ UniformHypergraph 3 V) H₀ seq' j.succ.succ).edges =
              (Fin.cons (α := fun _ ↦ UniformHypergraph 3 V) H₀ seq'
                j.castSucc.succ).edges.filter
                (fun E ↦ ¬ Fin.cons (α := fun _ ↦ Finset V) e₀ del' j.succ ⊆ E)
            rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
            exact hnext' j
        · intro e he
          have hlast :
              Fin.cons (α := fun _ ↦ UniformHypergraph 3 V) H₀ seq' (Fin.last (len' + 1)) =
                seq' (Fin.last len') := by
            rw [← Fin.succ_last]
            exact Fin.cons_succ _ _ _
          rw [hlast] at he ⊢
          exact hterm' e he
      · push Not at hbad
        exact ⟨0, fun _ ↦ H₀, Fin.elim0, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hbad⟩

/-- Every `(H, k, t)` admits a finite terminating `CleaningTrace`. -/
theorem nonempty_cleaningTrace (H : UniformHypergraph 3 V) (k t : ℕ) :
    Nonempty (CleaningTrace H k t) := by
  obtain ⟨len, seq, del, hinit, hspec, hnext, hterm⟩ :=
    exists_cleaningTrace_from k t (#(cleaningInit H k).edges) (cleaningInit H k) le_rfl
  exact ⟨⟨len, seq, del, hinit, hspec, hnext, hterm⟩⟩

end CleaningAlgorithm

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witnesses for `IsSuperfull` on `complete 3 (Fin 4)` and
`empty 3 (Fin 4)`. -/
theorem exists_isSuperfull_and_not_isSuperfull_complete :
    (complete 3 (Fin 4)).IsSuperfull 2 2 ∧
      ¬ (complete 3 (Fin 4)).IsSuperfull 2 3 ∧
      (empty 3 (Fin 4)).IsSuperfull 5 10 := by
  have hfull2 : (complete 3 (Fin 4)).IsDFull 2 := by
    intro s hs
    have hs2 := card_eq_of_mem_shadow hs
    rw [codegree_complete (by decide : 2 ≤ 3) hs2]
    simp only [Fintype.card_fin]
    decide
  refine ⟨⟨hfull2, fun e he ↦ ?_⟩, ?_, isSuperfull_empty 5 10⟩
  · have hfilter :
        (e.powersetCard 2 |>.filter fun p ↦ (complete 3 (Fin 4)).codegree p < 2) = ∅ := by
      rw [filter_eq_empty_iff]
      intro p hp
      rw [codegree_complete (by decide : 2 ≤ 3) (mem_powersetCard.mp hp).2]
      simp only [Fintype.card_fin]
      decide
    rw [hfilter, card_empty]
    decide
  · intro h
    have he : ({0, 1, 2} : Finset (Fin 4)) ∈ (complete 3 (Fin 4)).edges := by
      rw [mem_edges_complete]
      decide
    have hcard := h.2 {0, 1, 2} he
    have hsub : ({0, 1, 2} : Finset (Fin 4)).powersetCard 2 ⊆
        (({0, 1, 2} : Finset (Fin 4)).powersetCard 2 |>.filter
          fun p ↦ (complete 3 (Fin 4)).codegree p < 3) := by
      intro p hp
      refine mem_filter.mpr ⟨hp, ?_⟩
      rw [codegree_complete (by decide : 2 ≤ 3) (mem_powersetCard.mp hp).2]
      simp only [Fintype.card_fin]
      decide
    have hle : #(({0, 1, 2} : Finset (Fin 4)).powersetCard 2) ≤ 1 :=
      (card_le_card hsub).trans hcard
    have h3 : #({0, 1, 2} : Finset (Fin 4)) = 3 := by decide
    rw [card_powersetCard, h3] at hle
    exact absurd hle (by decide)

/-- Non-vacuity witnesses for `cleaningInit`, `cleaningEdgeType`, and `CleaningTrace` on
`complete 3 (Fin 5)`. -/
theorem exists_cleaningTrace_and_cleaningEdgeType_witnesses :
    cleaningInit (complete 3 (Fin 5)) 0 = complete 3 (Fin 5) ∧
      cleaningInit (complete 3 (Fin 5)) 1 = empty 3 (Fin 5) ∧
      (complete 3 (Fin 5)).cleaningEdgeType 0 4 {0, 1} = some 1 ∧
      (complete 3 (Fin 5)).cleaningEdgeType 2 2 {0, 1} = some 3 ∧
      (complete 3 (Fin 5)).cleaningEdgeType 0 2 {0, 1} = none ∧
      Nonempty (CleaningTrace (complete 3 (Fin 5)) 1 1) := by
  have hmax : ∀ e : Finset (Fin 5), e ∈ (complete 3 (Fin 5)).edges →
      (complete 3 (Fin 5)).edgeMaxCodegree e = 3 := by
    intro e he
    have he3 : #e = 3 := (complete 3 (Fin 5)).edge_card e he
    apply le_antisymm
    · refine edgeMaxCodegree_le_iff.mpr fun p _ hp2 ↦ ?_
      rw [codegree_complete (by decide : 2 ≤ 3) hp2]
      simp only [Fintype.card_fin]
      decide
    · obtain ⟨p, hp⟩ := powersetCard_nonempty.mpr (by omega : 2 ≤ #e)
      rcases mem_powersetCard.mp hp with ⟨hpe, hp2⟩
      have hle := (complete 3 (Fin 5)).codegree_le_edgeMaxCodegree hpe hp2
      rw [codegree_complete (by decide : 2 ≤ 3) hp2] at hle
      simp only [Fintype.card_fin] at hle
      exact (by decide : 3 ≤ (5 - 2).choose (3 - 2)).trans hle
  have hs01 : ({0, 1} : Finset (Fin 5)) ∈ (complete 3 (Fin 5)).shadow := by
    rw [mem_shadow_iff (by decide : 1 ≤ 3)]
    refine ⟨by decide, {0, 1, 2}, ?_, fun x hx ↦ ?_⟩
    · rw [mem_edges_complete]
      decide
    · simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
  have hc01 : (complete 3 (Fin 5)).codegree {0, 1} = 3 := by
    rw [codegree_complete (by decide : 2 ≤ 3) (by decide : #({0, 1} : Finset (Fin 5)) = 2)]
    simp only [Fintype.card_fin]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, nonempty_cleaningTrace (complete 3 (Fin 5)) 1 1⟩
  · ext e
    rw [mem_cleaningInit_edges_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [hmax e h]; decide⟩⟩
  · ext e
    rw [mem_cleaningInit_edges_iff, edges_empty]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩
    rw [hmax e h1] at h2
    omega
  · rw [cleaningEdgeType_eq_some_one, hc01]
    exact ⟨hs01, by omega⟩
  · rw [cleaningEdgeType_eq_some_three, hc01]
    exact ⟨hs01, by omega, by omega⟩
  · rw [cleaningEdgeType_eq_none, hc01]
    exact Or.inr ⟨by omega, fun h ↦ by omega, fun _ ↦ by omega⟩

end Witnesses

end TauCeti.UniformHypergraph
