module

public import PaperLib.Combinatorics.SimpleGraph.TokenGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.List.Chain

import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Defs

/-!
# Solution Discovery and Token Reconfiguration

This module formalizes the three standard token reconfiguration models for solution discovery on a
simple graph `G : SimpleGraph V` (Fellows et al. 2023; Grobler et al. 2024): unrestricted token
addition/removal (`TokenModel.addRem`), token jumping (`TokenModel.jumping`), and token sliding
(`TokenModel.sliding`), together with edge-token reconfiguration on `G.lineGraph`, discovery
sequences, exact minimum-step characterizations, and finite-graph budget upper bounds under
standard Lean axioms:

1. **Token reconfiguration models**: single-step relations for addition/removal, jumping, sliding,
   and edge-token steps, with identifications to `johnsonGraph`, `tokenGraph`, and `lineGraph`.
2. **Discovery sequences and discoverability**: `IsDiscoverySeq`, `TokenReachableIn`,
   `SolutionDiscoverable`, reflexivity, symmetry, monotonicity, transitivity, and step recursion.
3. **Exact distance characterizations and budget bounds**: symmetric-difference distance for
   addition/removal, set-difference distance for jumping, the exact min-cost bijection theorem for
   token sliding, and `|S| * (|V| - 1)` / `|S| * |V|` bounds for both vertex and edge tokens.
4. **Concrete witnesses**: exact sliding (`4`), jumping (`2`), and addition/removal (`4`)
   distances between `{0, 1}` and `{2, 3}` in `pathGraph 4`.

## Main declarations

- `SimpleGraph.TokenModel`, `SimpleGraph.TokenAddRemStep`, `SimpleGraph.TokenJumpStep`,
  `SimpleGraph.TokenSlideStep`, `SimpleGraph.TokenStep`, `SimpleGraph.EdgeTokenStep`,
  `SimpleGraph.tokenAddRemStep_iff_card_symmDiff_eq_one`,
  `SimpleGraph.tokenJumpStep_iff_johnsonGraph_adj`,
  `SimpleGraph.tokenSlideStep_iff_tokenGraph_adj`, `SimpleGraph.tokenSlideStep_lineGraph_iff`
- `SimpleGraph.IsDiscoverySeq`, `SimpleGraph.TokenReachableIn`,
  `SimpleGraph.SolutionDiscoverable`, `SimpleGraph.tokenReachableIn_zero_iff`,
  `SimpleGraph.tokenReachableIn_succ_iff`
- `SimpleGraph.tokenReachableIn_addRem_iff`, `SimpleGraph.tokenReachableIn_addRem_card`,
  `SimpleGraph.tokenReachableIn_jumping_iff`,
  `SimpleGraph.tokenReachableIn_jumping_iff_sdiff_left`,
  `SimpleGraph.tokenReachableIn_jumping_card`,
  `SimpleGraph.tokenReachableIn_addRem_iff_jumping_div_two`
- `SimpleGraph.tokenReachableIn_sliding_iff_exists_equiv`,
  `SimpleGraph.tokenReachableIn_sliding_of_exists`,
  `SimpleGraph.tokenReachableIn_sliding_card_mul`,
  `SimpleGraph.edgeTokenReachableIn_sliding_of_exists`,
  `SimpleGraph.edgeTokenReachableIn_sliding_card_mul`
- `SimpleGraph.tokenReachableIn_sliding_pathGraph_four`,
  `SimpleGraph.not_tokenReachableIn_sliding_pathGraph_four`,
  `SimpleGraph.tokenReachableIn_jumping_pathGraph_four`,
  `SimpleGraph.not_tokenReachableIn_jumping_pathGraph_four`,
  `SimpleGraph.tokenReachableIn_addRem_pathGraph_four`,
  `SimpleGraph.not_tokenReachableIn_addRem_pathGraph_four`
-/

public section

open Finset Function
open scoped symmDiff

namespace SimpleGraph

/-! ### 1. Token Reconfiguration Models and Single-Step Relations -/

section Models

variable {V : Type*}

/-- The three standard token reconfiguration models for solution discovery: unrestricted token
addition/removal (`addRem`), token jumping (`jumping`), and token sliding (`sliding`). -/
inductive TokenModel : Type
  | addRem
  | jumping
  | sliding
  deriving DecidableEq, Repr

/-- Single-step relation for unrestricted token addition/removal: either one absent vertex is
inserted into `C`, or one present vertex is erased from `C`. -/
def TokenAddRemStep [DecidableEq V] (C C' : Finset V) : Prop :=
  (∃ x ∉ C, C' = insert x C) ∨ (∃ x ∈ C, C' = C.erase x)

/-- Definitional unfolding of `SimpleGraph.TokenAddRemStep`. -/
theorem tokenAddRemStep_def [DecidableEq V] :
    (TokenAddRemStep : Finset V → Finset V → Prop) =
      fun C C' ↦ (∃ x ∉ C, C' = insert x C) ∨ (∃ x ∈ C, C' = C.erase x) := by
  funext C C'; rfl

/-- Characterization of `SimpleGraph.TokenAddRemStep`. -/
@[simp, grind =]
theorem tokenAddRemStep_iff [DecidableEq V] (C C' : Finset V) :
    TokenAddRemStep C C' ↔ (∃ x ∉ C, C' = insert x C) ∨ (∃ x ∈ C, C' = C.erase x) := Iff.rfl

/-- An addition/removal step occurs between `C` and `C'` if and only if their symmetric difference
has cardinality `1`. -/
theorem tokenAddRemStep_iff_card_symmDiff_eq_one [DecidableEq V] (C C' : Finset V) :
    TokenAddRemStep C C' ↔ (C ∆ C').card = 1 := by
  rw [tokenAddRemStep_iff]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hsd : C ∆ insert x C = {x} := by
        ext y; by_cases hy : y = x <;> simp [Finset.mem_symmDiff, hy, hx]
      rw [hsd, Finset.card_singleton]
    · have hsd : C ∆ C.erase x = {x} := by
        ext y; by_cases hy : y = x <;> simp [Finset.mem_symmDiff, hy, hx]
      rw [hsd, Finset.card_singleton]
  · intro hcard
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hmem := Finset.mem_symmDiff.mp (hx ▸ Finset.mem_singleton_self x)
    have hother : ∀ y ≠ x, (y ∈ C' ↔ y ∈ C) := fun y hy ↦ by
      have hnot : y ∉ C ∆ C' := by rw [hx, Finset.mem_singleton]; exact hy
      rw [Finset.mem_symmDiff] at hnot; tauto
    rcases hmem with ⟨hxC, hxC'⟩ | ⟨hxC', hxC⟩
    · refine Or.inr ⟨x, hxC, ?_⟩
      ext y; by_cases hy : y = x
      · subst hy; simp [hxC']
      · simp [hy, hother y hy]
    · refine Or.inl ⟨x, hxC, ?_⟩
      ext y; by_cases hy : y = x
      · subst hy; simp [hxC']
      · simp [hy, hother y hy]

/-- `SimpleGraph.TokenAddRemStep` is symmetric. -/
theorem TokenAddRemStep.symm [DecidableEq V] {C C' : Finset V} (h : TokenAddRemStep C C') :
    TokenAddRemStep C' C := by
  rw [tokenAddRemStep_iff_card_symmDiff_eq_one] at h ⊢; rwa [symmDiff_comm]

/-- Single-step relation for token jumping: one token at `y ∈ C` jumps to an unoccupied vertex
`x ∉ C`. -/
def TokenJumpStep [DecidableEq V] (C C' : Finset V) : Prop :=
  ∃ y ∈ C, ∃ x ∉ C, C' = insert x (C.erase y)

/-- Definitional unfolding of `SimpleGraph.TokenJumpStep`. -/
theorem tokenJumpStep_def [DecidableEq V] :
    (TokenJumpStep : Finset V → Finset V → Prop) =
      fun C C' ↦ ∃ y ∈ C, ∃ x ∉ C, C' = insert x (C.erase y) := by
  funext C C'; rfl

/-- Characterization of `SimpleGraph.TokenJumpStep`. -/
@[simp, grind =]
theorem tokenJumpStep_iff [DecidableEq V] (C C' : Finset V) :
    TokenJumpStep C C' ↔ ∃ y ∈ C, ∃ x ∉ C, C' = insert x (C.erase y) := Iff.rfl

/-- A token-jumping step preserves configuration cardinality. -/
theorem TokenJumpStep.card_eq [DecidableEq V] {C C' : Finset V} (h : TokenJumpStep C C') :
    C.card = C'.card := by
  obtain ⟨y, hy, x, hx, rfl⟩ := h
  rw [Finset.card_insert_of_notMem (fun hmem ↦ hx (Finset.mem_of_mem_erase hmem)),
    Finset.card_erase_add_one hy]

private lemma insert_erase_swap [DecidableEq V] {C : Finset V} {y x : V}
    (hy : y ∈ C) (hx : x ∉ C) :
    C = insert y ((insert x (C.erase y)).erase x) := by
  ext z; by_cases hzy : z = y
  · subst hzy; simp [hy]
  · by_cases hzx : z = x
    · subst hzx; simp [hx, hzy]
    · simp [hzy, hzx]

/-- `SimpleGraph.TokenJumpStep` is symmetric. -/
theorem TokenJumpStep.symm [DecidableEq V] {C C' : Finset V} (h : TokenJumpStep C C') :
    TokenJumpStep C' C := by
  obtain ⟨y, hy, x, hx, rfl⟩ := h
  have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
  exact ⟨x, Finset.mem_insert_self x _, y, by simp [hyx], insert_erase_swap hy hx⟩

/-- On `k`-element configurations, token jumping coincides with adjacency in the Johnson graph
`SimpleGraph.johnsonGraph V k`. -/
theorem tokenJumpStep_iff_johnsonGraph_adj [DecidableEq V] (k : ℕ)
    (C C' : {s : Finset V // s.card = k}) :
    TokenJumpStep C.1 C'.1 ↔ (johnsonGraph V k).Adj C C' := by
  rw [← tokenGraph_top_eq_johnsonGraph, tokenGraph_adj_iff_exists_insert_erase, tokenJumpStep_iff]
  exact ⟨fun ⟨y, hy, x, hx, hC'⟩ ↦ ⟨y, x, fun heq ↦ hx (heq ▸ hy), hy, hx, hC'⟩,
    fun ⟨y, x, _, hy, hx, hC'⟩ ↦ ⟨y, hy, x, hx, hC'⟩⟩

/-- Single-step relation for token sliding: one token at `y ∈ C` slides along an edge `G.Adj y x`
to an unoccupied vertex `x ∉ C`. -/
def TokenSlideStep [DecidableEq V] (G : SimpleGraph V) (C C' : Finset V) : Prop :=
  ∃ y ∈ C, ∃ x ∉ C, G.Adj y x ∧ C' = insert x (C.erase y)

/-- Definitional unfolding of `SimpleGraph.TokenSlideStep`. -/
theorem tokenSlideStep_def [DecidableEq V] (G : SimpleGraph V) :
    TokenSlideStep G =
      fun C C' ↦ ∃ y ∈ C, ∃ x ∉ C, G.Adj y x ∧ C' = insert x (C.erase y) := by
  funext C C'; rfl

/-- Characterization of `SimpleGraph.TokenSlideStep`. -/
@[simp, grind =]
theorem tokenSlideStep_iff [DecidableEq V] (G : SimpleGraph V) (C C' : Finset V) :
    TokenSlideStep G C C' ↔ ∃ y ∈ C, ∃ x ∉ C, G.Adj y x ∧ C' = insert x (C.erase y) := Iff.rfl

/-- Every token-sliding step is in particular a token-jumping step. -/
theorem TokenSlideStep.tokenJumpStep [DecidableEq V] {G : SimpleGraph V} {C C' : Finset V}
    (h : TokenSlideStep G C C') : TokenJumpStep C C' := by
  obtain ⟨y, hy, x, hx, _, hC'⟩ := h; exact ⟨y, hy, x, hx, hC'⟩

/-- A token-sliding step preserves configuration cardinality. -/
theorem TokenSlideStep.card_eq [DecidableEq V] {G : SimpleGraph V} {C C' : Finset V}
    (h : TokenSlideStep G C C') : C.card = C'.card :=
  h.tokenJumpStep.card_eq

/-- `SimpleGraph.TokenSlideStep` is symmetric. -/
theorem TokenSlideStep.symm [DecidableEq V] {G : SimpleGraph V} {C C' : Finset V}
    (h : TokenSlideStep G C C') : TokenSlideStep G C' C := by
  obtain ⟨y, hy, x, hx, hadj, rfl⟩ := h
  exact ⟨x, Finset.mem_insert_self x _, y, by simp [hadj.ne], hadj.symm, insert_erase_swap hy hx⟩

/-- On `k`-element configurations, token sliding on `G` coincides with adjacency in the `k`-token
graph `SimpleGraph.tokenGraph G k`. -/
theorem tokenSlideStep_iff_tokenGraph_adj [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (C C' : {s : Finset V // s.card = k}) :
    TokenSlideStep G C.1 C'.1 ↔ (tokenGraph G k).Adj C C' := by
  rw [tokenGraph_adj_iff_exists_insert_erase, tokenSlideStep_iff]
  exact ⟨fun ⟨y, hy, x, hx, hadj, hC'⟩ ↦ ⟨y, x, hadj, hy, hx, hC'⟩,
    fun ⟨y, x, hadj, hy, hx, hC'⟩ ↦ ⟨y, hy, x, hx, hadj, hC'⟩⟩

/-- Unified single-step relation dispatching on `m : TokenModel`. -/
def TokenStep [DecidableEq V] (G : SimpleGraph V) :
    TokenModel → Finset V → Finset V → Prop
  | .addRem, C, C' => TokenAddRemStep C C'
  | .jumping, C, C' => TokenJumpStep C C'
  | .sliding, C, C' => TokenSlideStep G C C'

/-- Definitional unfolding of `SimpleGraph.TokenStep`. -/
theorem tokenStep_def [DecidableEq V] (G : SimpleGraph V) :
    TokenStep G = fun m C C' ↦
      match m with
      | .addRem => TokenAddRemStep C C'
      | .jumping => TokenJumpStep C C'
      | .sliding => TokenSlideStep G C C' := by
  funext m C C'; cases m <;> rfl

/-- Reduction of `TokenStep` in the addition/removal model. -/
@[simp, grind =]
theorem tokenStep_addRem [DecidableEq V] (G : SimpleGraph V) (C C' : Finset V) :
    TokenStep G .addRem C C' ↔ TokenAddRemStep C C' := Iff.rfl

/-- Reduction of `TokenStep` in the token-jumping model. -/
@[simp, grind =]
theorem tokenStep_jumping [DecidableEq V] (G : SimpleGraph V) (C C' : Finset V) :
    TokenStep G .jumping C C' ↔ TokenJumpStep C C' := Iff.rfl

/-- Reduction of `TokenStep` in the token-sliding model. -/
@[simp, grind =]
theorem tokenStep_sliding [DecidableEq V] (G : SimpleGraph V) (C C' : Finset V) :
    TokenStep G .sliding C C' ↔ TokenSlideStep G C C' := Iff.rfl

/-- `SimpleGraph.TokenStep` is symmetric in every model. -/
theorem TokenStep.symm [DecidableEq V] {G : SimpleGraph V} {m : TokenModel} {C C' : Finset V}
    (h : TokenStep G m C C') : TokenStep G m C' C := by
  cases m with
  | addRem => exact TokenAddRemStep.symm h
  | jumping => exact TokenJumpStep.symm h
  | sliding => exact TokenSlideStep.symm h

/-- Edge-token reconfiguration step on `G`, defined as a vertex-token step on `G.lineGraph`. -/
abbrev EdgeTokenStep [DecidableEq V] (G : SimpleGraph V) (m : TokenModel)
    (C C' : Finset G.edgeSet) : Prop :=
  TokenStep G.lineGraph m C C'

/-- Explicit incidence characterization of token sliding on `G.lineGraph`. -/
theorem tokenSlideStep_lineGraph_iff [DecidableEq V] (G : SimpleGraph V)
    (C C' : Finset G.edgeSet) :
    TokenSlideStep G.lineGraph C C' ↔
      ∃ y ∈ C, ∃ x ∉ C, y ≠ x ∧ (∃ v : V, v ∈ y.1 ∧ v ∈ x.1) ∧ C' = insert x (C.erase y) := by
  rw [tokenSlideStep_iff]
  refine exists_congr fun y ↦ and_congr_right fun hy ↦
    exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
  have hadj : G.lineGraph.Adj y x ↔ y ≠ x ∧ ∃ v : V, v ∈ y.1 ∧ v ∈ x.1 := by
    rw [← lineGraph_edist_le_one_iff, edist_le_one_iff_adj_or_eq]; simp [hne]
  rw [hadj, and_assoc]

end Models

/-! ### 2. Discovery Sequences and Solution Discoverability -/

section Discovery

variable {V : Type*}

/-- A list `L` of token configurations is a valid discovery sequence in model `m` on `G` if
consecutive configurations are related by `TokenStep G m`. -/
def IsDiscoverySeq [DecidableEq V] (G : SimpleGraph V) (m : TokenModel)
    (L : List (Finset V)) : Prop :=
  L.IsChain (TokenStep G m)

/-- Definitional unfolding of `SimpleGraph.IsDiscoverySeq`. -/
theorem isDiscoverySeq_def [DecidableEq V] (G : SimpleGraph V) (m : TokenModel) :
    IsDiscoverySeq G m = fun L ↦ L.IsChain (TokenStep G m) := by
  funext L; rfl

/-- Characterization of `SimpleGraph.IsDiscoverySeq`. -/
@[simp, grind =]
theorem isDiscoverySeq_iff [DecidableEq V] (G : SimpleGraph V) (m : TokenModel)
    (L : List (Finset V)) :
    IsDiscoverySeq G m L ↔ L.IsChain (TokenStep G m) := Iff.rfl

/-- Configuration `T` is reachable from `S` within budget `b` in model `m` on `G` if there is a
discovery sequence from `S` to `T` of length at most `b + 1` (i.e., at most `b` steps). -/
def TokenReachableIn [DecidableEq V] (G : SimpleGraph V) (m : TokenModel) (b : ℕ)
    (S T : Finset V) : Prop :=
  ∃ L : List (Finset V),
    L.head? = some S ∧ L.getLast? = some T ∧ IsDiscoverySeq G m L ∧ L.length ≤ b + 1

/-- Definitional unfolding of `SimpleGraph.TokenReachableIn`. -/
theorem tokenReachableIn_def [DecidableEq V] (G : SimpleGraph V) (m : TokenModel) (b : ℕ) :
    TokenReachableIn G m b = fun S T ↦
      ∃ L : List (Finset V),
        L.head? = some S ∧ L.getLast? = some T ∧ IsDiscoverySeq G m L ∧ L.length ≤ b + 1 := by
  funext S T; rfl

/-- Characterization of `SimpleGraph.TokenReachableIn`. -/
theorem tokenReachableIn_iff [DecidableEq V] (G : SimpleGraph V) (m : TokenModel) (b : ℕ)
    (S T : Finset V) :
    TokenReachableIn G m b S T ↔
      ∃ L : List (Finset V),
        L.head? = some S ∧ L.getLast? = some T ∧
          IsDiscoverySeq G m L ∧ L.length ≤ b + 1 := Iff.rfl

/-- Reflexivity of bounded token reachability. -/
theorem TokenReachableIn.refl [DecidableEq V] (G : SimpleGraph V) (m : TokenModel) (b : ℕ)
    (S : Finset V) : TokenReachableIn G m b S S :=
  ⟨[S], rfl, rfl, List.isChain_singleton S, by simp⟩

/-- Zero-step reachability holds if and only if the two configurations are equal. -/
@[simp]
theorem tokenReachableIn_zero_iff [DecidableEq V] (G : SimpleGraph V) (m : TokenModel)
    (S T : Finset V) :
    TokenReachableIn G m 0 S T ↔ S = T := by
  constructor
  · rintro ⟨L, hhead, hlast, _, hlen⟩
    cases L with
    | nil => simp at hhead
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
        exact hhead.symm.trans hlast
      | cons _ _ => simp at hlen
  · rintro rfl; exact TokenReachableIn.refl G m 0 S

/-- Monotonicity of bounded token reachability in the step budget. -/
theorem TokenReachableIn.mono [DecidableEq V] {G : SimpleGraph V} {m : TokenModel} {b₁ b₂ : ℕ}
    {S T : Finset V} (hb : b₁ ≤ b₂) (h : TokenReachableIn G m b₁ S T) :
    TokenReachableIn G m b₂ S T := by
  obtain ⟨L, hhead, hlast, hchain, hlen⟩ := h
  exact ⟨L, hhead, hlast, hchain, by omega⟩

/-- Symmetry of bounded token reachability. -/
theorem TokenReachableIn.symm [DecidableEq V] {G : SimpleGraph V} {m : TokenModel} {b : ℕ}
    {S T : Finset V} (h : TokenReachableIn G m b S T) :
    TokenReachableIn G m b T S := by
  obtain ⟨L, hhead, hlast, hchain, hlen⟩ := h
  refine ⟨L.reverse, by rw [List.head?_reverse]; exact hlast,
    by rw [List.getLast?_reverse]; exact hhead, ?_, by simpa using hlen⟩
  rw [isDiscoverySeq_iff, List.isChain_reverse]
  exact hchain.imp fun _ _ hstep ↦ hstep.symm

/-- A single token step yields reachability in budget `1`. -/
theorem TokenReachableIn.of_step [DecidableEq V] {G : SimpleGraph V} {m : TokenModel}
    {S T : Finset V} (h : TokenStep G m S T) :
    TokenReachableIn G m 1 S T :=
  ⟨[S, T], rfl, rfl, by simp [isDiscoverySeq_iff, h], by simp⟩

/-- Transitivity of bounded token reachability, adding budgets. -/
theorem TokenReachableIn.trans [DecidableEq V] {G : SimpleGraph V} {m : TokenModel} {b₁ b₂ : ℕ}
    {S U T : Finset V} (h₁ : TokenReachableIn G m b₁ S U) (h₂ : TokenReachableIn G m b₂ U T) :
    TokenReachableIn G m (b₁ + b₂) S T := by
  obtain ⟨L₁, hhead₁, hlast₁, hchain₁, hlen₁⟩ := h₁
  obtain ⟨L₂, hhead₂, hlast₂, hchain₂, hlen₂⟩ := h₂
  cases L₂ with
  | nil => simp at hhead₂
  | cons a rest₂ =>
    simp only [List.head?_cons, Option.some.injEq] at hhead₂; subst hhead₂
    cases L₁ with
    | nil => simp at hhead₁
    | cons s rest₁ =>
      refine ⟨(s :: rest₁) ++ rest₂, by simpa using hhead₁, ?_, ?_, ?_⟩
      · cases rest₂ with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast₂
          simpa [← hlast₂] using hlast₁
        | cons _ _ =>
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simpa using hlast₂
      · rw [isDiscoverySeq_iff] at hchain₁ hchain₂ ⊢
        refine List.IsChain.append hchain₁ (List.IsChain.tail hchain₂) fun x hx y hy ↦ ?_
        rw [hlast₁, Option.mem_some_iff] at hx; subst hx
        cases rest₂ with
        | nil => simp at hy
        | cons b rest₂' =>
          simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
          exact (List.isChain_cons_cons.mp hchain₂).1
      · simp only [List.length_append, List.length_cons] at hlen₁ hlen₂ ⊢; omega

/-- One-step inductive characterization of bounded token reachability. -/
theorem tokenReachableIn_succ_iff [DecidableEq V] (G : SimpleGraph V) (m : TokenModel) (b : ℕ)
    (S T : Finset V) :
    TokenReachableIn G m (b + 1) S T ↔
      S = T ∨ ∃ U : Finset V, TokenStep G m S U ∧ TokenReachableIn G m b U T := by
  constructor
  · rintro ⟨L, hhead, hlast, hchain, hlen⟩
    cases L with
    | nil => simp at hhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases rest with
      | nil =>
        left; simp only [List.getLast?_singleton, Option.some.injEq] at hlast; exact hlast
      | cons U rest' =>
        right; rw [isDiscoverySeq_iff, List.isChain_cons_cons] at hchain
        refine ⟨U, hchain.1, U :: rest', rfl, by simpa using hlast, hchain.2, ?_⟩
        simp only [List.length_cons] at hlen ⊢; omega
  · rintro (rfl | ⟨U, hstep, hreach⟩)
    · exact TokenReachableIn.refl G m (b + 1) S
    · simpa [Nat.add_comm] using (TokenReachableIn.of_step hstep).trans hreach

/-- A solution satisfying predicate `P` is discoverable from `S` within budget `b` in model `m`
on `G` if some configuration `T` satisfies `P T` and is reachable from `S` in `≤ b` steps. -/
def SolutionDiscoverable [DecidableEq V] (G : SimpleGraph V) (m : TokenModel)
    (P : Finset V → Prop) (b : ℕ) (S : Finset V) : Prop :=
  ∃ T : Finset V, P T ∧ TokenReachableIn G m b S T

/-- Definitional unfolding of `SimpleGraph.SolutionDiscoverable`. -/
theorem solutionDiscoverable_def [DecidableEq V] (G : SimpleGraph V) (m : TokenModel)
    (P : Finset V → Prop) (b : ℕ) :
    SolutionDiscoverable G m P b = fun S ↦ ∃ T : Finset V, P T ∧ TokenReachableIn G m b S T := by
  funext S; rfl

/-- Characterization of `SimpleGraph.SolutionDiscoverable`. -/
@[simp, grind =]
theorem solutionDiscoverable_iff [DecidableEq V] (G : SimpleGraph V) (m : TokenModel)
    (P : Finset V → Prop) (b : ℕ) (S : Finset V) :
    SolutionDiscoverable G m P b S ↔ ∃ T : Finset V, P T ∧ TokenReachableIn G m b S T := Iff.rfl

/-- Monotonicity of solution discoverability in the step budget. -/
theorem SolutionDiscoverable.mono_budget [DecidableEq V] {G : SimpleGraph V} {m : TokenModel}
    {P : Finset V → Prop} {b₁ b₂ : ℕ} {S : Finset V} (hb : b₁ ≤ b₂)
    (h : SolutionDiscoverable G m P b₁ S) :
    SolutionDiscoverable G m P b₂ S := by
  obtain ⟨T, hP, hreach⟩ := h; exact ⟨T, hP, hreach.mono hb⟩

/-- Monotonicity of solution discoverability in the target predicate. -/
theorem SolutionDiscoverable.mono_pred [DecidableEq V] {G : SimpleGraph V} {m : TokenModel}
    {P₁ P₂ : Finset V → Prop} {b : ℕ} {S : Finset V} (himp : ∀ T, P₁ T → P₂ T)
    (h : SolutionDiscoverable G m P₁ b S) :
    SolutionDiscoverable G m P₂ b S := by
  obtain ⟨T, hP, hreach⟩ := h; exact ⟨T, himp T hP, hreach⟩

end Discovery

/-! ### 3. Exact Distance Characterizations and Budget Upper Bounds -/

section Distance

variable {V : Type*}

/-! #### 3.1 Unrestricted Token Addition/Removal -/

private lemma card_symmDiff_triangle [DecidableEq V] (A B C : Finset V) :
    (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := fun x hx ↦ by
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    by_cases hxB : x ∈ B <;> tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Exact characterization of reachability under unrestricted token addition/removal:
`T` is reachable from `S` in at most `b` steps if and only if `|S ∆ T| ≤ b`. -/
theorem tokenReachableIn_addRem_iff [DecidableEq V] (G : SimpleGraph V) (b : ℕ)
    (S T : Finset V) :
    TokenReachableIn G .addRem b S T ↔ (S ∆ T).card ≤ b := by
  constructor
  · intro h
    induction b generalizing S with
    | zero => obtain rfl := (tokenReachableIn_zero_iff G .addRem S T).mp h; simp
    | succ b ih =>
      rw [tokenReachableIn_succ_iff] at h
      rcases h with rfl | ⟨U, hstep, hreach⟩
      · simp
      · have h1 := (tokenAddRemStep_iff_card_symmDiff_eq_one S U).mp hstep
        have h2 := ih U hreach
        have htri := card_symmDiff_triangle S U T; omega
  · intro hcard
    induction b generalizing S with
    | zero =>
      have heq : S = T := symmDiff_eq_bot.mp
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
      subst heq; exact TokenReachableIn.refl G .addRem 0 S
    | succ b ih =>
      by_cases heq : S = T
      · subst heq; exact TokenReachableIn.refl G .addRem (b + 1) S
      · obtain ⟨x, hx⟩ :=
          Finset.nonempty_iff_ne_empty.mpr fun hbot ↦ heq (symmDiff_eq_bot.mp hbot)
        rcases Finset.mem_symmDiff.mp hx with ⟨hxS, hxT⟩ | ⟨hxT, hxS⟩
        · have hsd : S.erase x ∆ T = (S ∆ T).erase x := by
            ext y; by_cases hy : y = x <;> simp [Finset.mem_symmDiff, hy, hxT]
          exact (tokenReachableIn_succ_iff G .addRem b S T).mpr <|
            Or.inr ⟨S.erase x, Or.inr ⟨x, hxS, rfl⟩,
              ih _ (by rw [hsd, Finset.card_erase_of_mem hx]; omega)⟩
        · have hsd : insert x S ∆ T = (S ∆ T).erase x := by
            ext y; by_cases hy : y = x <;> simp [Finset.mem_symmDiff, hy, hxT]
          exact (tokenReachableIn_succ_iff G .addRem b S T).mpr <|
            Or.inr ⟨insert x S, Or.inl ⟨x, hxS, rfl⟩,
              ih _ (by rw [hsd, Finset.card_erase_of_mem hx]; omega)⟩

/-- On a finite vertex set `V`, any two configurations are reachable under unrestricted
addition/removal within `|V|` steps. -/
theorem tokenReachableIn_addRem_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S T : Finset V) :
    TokenReachableIn G .addRem (Fintype.card V) S T :=
  (tokenReachableIn_addRem_iff G _ S T).mpr (Finset.card_le_univ (S ∆ T))

/-! #### 3.2 Token Jumping -/

private lemma card_sdiff_eq_of_card_eq [DecidableEq V] {S T : Finset V}
    (hcard : S.card = T.card) :
    (S \ T).card = (T \ S).card := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at h2; omega

/-- Exact characterization of reachability under token jumping: `T` is reachable from `S` in at
most `b` steps if and only if `|S| = |T|` and `|T \ S| ≤ b`. -/
theorem tokenReachableIn_jumping_iff [DecidableEq V] (G : SimpleGraph V) (b : ℕ)
    (S T : Finset V) :
    TokenReachableIn G .jumping b S T ↔ S.card = T.card ∧ (T \ S).card ≤ b := by
  constructor
  · intro h
    induction b generalizing S with
    | zero => obtain rfl := (tokenReachableIn_zero_iff G .jumping S T).mp h; simp
    | succ b ih =>
      rw [tokenReachableIn_succ_iff] at h
      rcases h with rfl | ⟨U, hstep, hreach⟩
      · simp
      · obtain ⟨hcardU, hsdiffU⟩ := ih U hreach
        have hcardSU : S.card = U.card := TokenJumpStep.card_eq hstep
        obtain ⟨y, _, x, _, rfl⟩ := hstep
        have hsub : T \ S ⊆ insert x (T \ insert x (S.erase y)) := fun z hz ↦ by
          rw [Finset.mem_sdiff] at hz
          by_cases hzx : z = x
          · subst hzx; exact Finset.mem_insert_self z _
          · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hz.1, ?_⟩)
            simp only [Finset.mem_insert, Finset.mem_erase]
            rintro (rfl | ⟨_, hzS⟩); exacts [hzx rfl, hz.2 hzS]
        have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        exact ⟨hcardSU.trans hcardU, by omega⟩
  · rintro ⟨hcard, hsdiff⟩
    induction b generalizing S with
    | zero =>
      have hsub : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hsdiff))
      have heq : S = T := (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
      subst heq; exact TokenReachableIn.refl G .jumping 0 S
    | succ b ih =>
      by_cases hsub : T ⊆ S
      · have heq : S = T := (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
        subst heq; exact TokenReachableIn.refl G .jumping (b + 1) S
      · have hneTS : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr hsub
        have hneST : (S \ T).Nonempty := by
          rw [← Finset.card_pos, card_sdiff_eq_of_card_eq hcard, Finset.card_pos]; exact hneTS
        obtain ⟨x, hx⟩ := hneTS; obtain ⟨y, hy⟩ := hneST
        rw [Finset.mem_sdiff] at hx hy
        let U := insert x (S.erase y)
        have hstep : TokenStep G .jumping S U := ⟨y, hy.1, x, hx.2, rfl⟩
        have hUcard : U.card = T.card := (TokenJumpStep.card_eq hstep).symm.trans hcard
        have hUsdiff : T \ U = (T \ S).erase x := by
          ext z; by_cases hzx : z = x
          · subst hzx; simp [U]
          · by_cases hzy : z = y <;> simp [U, hzx, hzy, hy.2]
        have hUle : (T \ U).card ≤ b := by
          rw [hUsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx)]; omega
        exact (tokenReachableIn_succ_iff G .jumping b S T).mpr
          (Or.inr ⟨U, hstep, ih U hUcard hUle⟩)

/-- Symmetric form of `SimpleGraph.tokenReachableIn_jumping_iff` using `S \ T`. -/
theorem tokenReachableIn_jumping_iff_sdiff_left [DecidableEq V] (G : SimpleGraph V) (b : ℕ)
    (S T : Finset V) :
    TokenReachableIn G .jumping b S T ↔ S.card = T.card ∧ (S \ T).card ≤ b := by
  rw [tokenReachableIn_jumping_iff]
  exact ⟨fun ⟨hc, hle⟩ ↦ ⟨hc, by rw [card_sdiff_eq_of_card_eq hc]; exact hle⟩,
    fun ⟨hc, hle⟩ ↦ ⟨hc, by rw [← card_sdiff_eq_of_card_eq hc]; exact hle⟩⟩

/-- Any two configurations of equal cardinality `k` are reachable by at most `k` token jumps. -/
theorem tokenReachableIn_jumping_card [DecidableEq V] (G : SimpleGraph V) {S T : Finset V}
    (hcard : S.card = T.card) :
    TokenReachableIn G .jumping S.card S T :=
  (tokenReachableIn_jumping_iff_sdiff_left G S.card S T).mpr
    ⟨hcard, Finset.card_le_card Finset.sdiff_subset⟩

/-- For configurations of equal cardinality, addition/removal reachability with budget `b` is
equivalent to token-jumping reachability with budget `b / 2`. -/
theorem tokenReachableIn_addRem_iff_jumping_div_two [DecidableEq V] (G : SimpleGraph V) (b : ℕ)
    {S T : Finset V} (hcard : S.card = T.card) :
    TokenReachableIn G .addRem b S T ↔ TokenReachableIn G .jumping (b / 2) S T := by
  rw [tokenReachableIn_addRem_iff, tokenReachableIn_jumping_iff]
  have hsd : (S ∆ T).card = 2 * (T \ S).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
      card_sdiff_eq_of_card_eq hcard, two_mul]
  rw [hsd]; simp only [hcard, true_and]; omega

/-! #### 3.3 Token Sliding: Exact Min-Cost Bijection Theorem and Budget Upper Bounds -/

private lemma edist_le_one_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.edist u v ≤ 1 :=
  edist_le_one_iff_adj_or_eq.mpr (Or.inl h)

private def slideEquiv [DecidableEq V] {S : Finset V} {u w : V} (hu : u ∈ S) (hw : w ∉ S) :
    S ≃ (insert w (S.erase u) : Finset V) where
  toFun z :=
    if h : z.1 = u then ⟨w, Finset.mem_insert_self w _⟩
    else ⟨z.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, z.2⟩)⟩
  invFun z :=
    if h : z.1 = w then ⟨u, hu⟩
    else ⟨z.1, Finset.mem_of_mem_erase ((Finset.mem_insert.mp z.2).resolve_left h)⟩
  left_inv z := by
    apply Subtype.ext; by_cases h : z.1 = u
    · simp [h]
    · have hzw : z.1 ≠ w := fun heq ↦ hw (heq ▸ z.2); simp [h, hzw]
  right_inv z := by
    apply Subtype.ext; by_cases h : z.1 = w
    · simp [h]
    · have hzu : z.1 ≠ u := (Finset.mem_erase.mp ((Finset.mem_insert.mp z.2).resolve_left h)).1
      simp [h, hzu]

private lemma slideEquiv_apply_self [DecidableEq V] {S : Finset V} {u w : V}
    (hu : u ∈ S) (hw : w ∉ S) :
    (slideEquiv hu hw ⟨u, hu⟩).1 = w := by simp [slideEquiv]

private lemma slideEquiv_apply_of_ne [DecidableEq V] {S : Finset V} {u w : V}
    (hu : u ∈ S) (hw : w ∉ S) {z : S} (hz : z ≠ ⟨u, hu⟩) :
    (slideEquiv hu hw z).1 = z.1 := by
  have hzu : z.1 ≠ u := fun h ↦ hz (Subtype.ext h); simp [slideEquiv, hzu]

private lemma exists_boundary_edge_of_shortest_walk {G : SimpleGraph V} {S : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), a ∈ S → b ∉ S → (p.length : ℕ∞) = G.edist a b →
      ∃ u ∈ S, ∃ w ∉ S, G.Adj u w ∧ G.edist a u + 1 + G.edist w b = G.edist a b
  | _, _, .nil, ha, hb, _ => absurd ha hb
  | a, b, .cons (v := c) hac q, ha, hb, hlen => by
    classical
    have hp : ((Walk.cons hac q).length : ℕ∞) = 1 + (q.length : ℕ∞) := by
      simp [Walk.length_cons, add_comm]
    have hq_edist : (q.length : ℕ∞) = G.edist c b := by
      have htri : G.edist a b ≤ 1 + G.edist c b :=
        G.edist_triangle.trans (add_le_add (edist_le_one_of_adj hac) le_rfl)
      have hge : (q.length : ℕ∞) ≤ G.edist c b :=
        (ENat.add_le_add_iff_left (k := (1 : ℕ∞)) (by simp)).mp (by rw [← hp, hlen]; exact htri)
      exact le_antisymm hge q.edist_le
    by_cases hc : c ∈ S
    · obtain ⟨u, hu, w, hw, hadj, heq⟩ :=
        exists_boundary_edge_of_shortest_walk q hc hb hq_edist
      refine ⟨u, hu, w, hw, hadj, le_antisymm ?_ ?_⟩
      · calc G.edist a u + 1 + G.edist w b
            ≤ (1 + G.edist c u) + 1 + G.edist w b :=
              add_le_add (add_le_add (G.edist_triangle.trans
                (add_le_add (edist_le_one_of_adj hac) le_rfl)) le_rfl) le_rfl
          _ = 1 + (G.edist c u + 1 + G.edist w b) := by abel
          _ = G.edist a b := by rw [heq, ← hq_edist, ← hp, hlen]
      · calc G.edist a b
            ≤ G.edist a u + (1 + G.edist w b) :=
              G.edist_triangle.trans (add_le_add le_rfl
                (G.edist_triangle.trans (add_le_add (edist_le_one_of_adj hadj) le_rfl)))
          _ = G.edist a u + 1 + G.edist w b := by abel
    · exact ⟨a, ha, c, hc, hac, by rw [G.edist_self, zero_add, ← hq_edist, ← hlen, hp]⟩

private lemma tokenReachableIn_sliding_of_sum_edist_le [DecidableEq V] (G : SimpleGraph V) :
    ∀ (M : ℕ) (S T : Finset V) (π : S ≃ T),
      ∑ v : S, G.edist v.1 (π v).1 ≤ (M : ℕ∞) → TokenReachableIn G .sliding M S T
  | 0, S, T, π, hsum => by
    have hzero : ∀ v : S, G.edist v.1 (π v).1 = 0 := fun v ↦
      le_antisymm ((Finset.single_le_sum (f := fun x : S ↦ G.edist x.1 (π x).1)
        (fun _ _ ↦ zero_le) (Finset.mem_univ v)).trans (by simpa using hsum)) zero_le
    have hsub : S ⊆ T := fun x hx ↦ by
      have hxeq : x = (π ⟨x, hx⟩).1 := G.edist_eq_zero_iff.mp (hzero ⟨x, hx⟩)
      rw [hxeq]; exact (π ⟨x, hx⟩).2
    have hcard : S.card = T.card := by simpa using Fintype.card_congr π
    have heq : S = T := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    subst heq; exact TokenReachableIn.refl G .sliding 0 S
  | M + 1, S, T, π, hsum => by
    by_cases heq : S = T
    · subst heq; exact TokenReachableIn.refl G .sliding (M + 1) S
    · have hcard : S.card = T.card := by simpa using Fintype.card_congr π
      obtain ⟨t, htT, htS⟩ := Finset.not_subset.mp fun hsub ↦
        heq (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
      let v : S := π.symm ⟨t, htT⟩
      have hπv : (π v).1 = t := by simp [v]
      have hne_top : G.edist v.1 t ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) <| hπv ▸
          (Finset.single_le_sum (f := fun x : S ↦ G.edist x.1 (π x).1)
            (fun _ _ ↦ zero_le) (Finset.mem_univ v)).trans hsum
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
      obtain ⟨u, huS, w, hwS, hadj, hsplit⟩ :=
        exists_boundary_edge_of_shortest_walk p v.2 htS hp
      let S' : Finset V := insert w (S.erase u)
      have hstep : TokenStep G .sliding S S' := ⟨u, huS, w, hwS, hadj, rfl⟩
      let e : S ≃ S' := slideEquiv huS hwS
      let uS : S := ⟨u, huS⟩
      let π' : S' ≃ T := e.symm.trans ((Equiv.swap v uS).trans π)
      have hdrop : (∑ z : S', G.edist z.1 (π' z).1) + 1 ≤ ∑ x : S, G.edist x.1 (π x).1 := by
        rw [Fintype.sum_equiv e.symm _ (fun x : S ↦ G.edist (e x).1 (π (Equiv.swap v uS x)).1)
          (fun z ↦ by simp [π'])]
        by_cases huv : uS = v
        · have hswap : Equiv.swap v uS = Equiv.refl S := by rw [← huv, Equiv.swap_self]
          simp only [hswap, Equiv.refl_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uS),
            ← Finset.add_sum_erase _ (fun x : S ↦ G.edist x.1 (π x).1) (Finset.mem_univ uS)]
          have hrest : ∑ x ∈ Finset.univ.erase uS, G.edist (e x).1 (π x).1 =
              ∑ x ∈ Finset.univ.erase uS, G.edist x.1 (π x).1 := Finset.sum_congr rfl fun x hx ↦
            by rw [slideEquiv_apply_of_ne huS hwS (Finset.ne_of_mem_erase hx)]
          rw [hrest, slideEquiv_apply_self huS hwS, huv, hπv]
          have huv_val : v.1 = u := (congrArg Subtype.val huv).symm
          have h1 : G.edist w t + 1 = G.edist v.1 t := by
            have h0 := hsplit; rw [huv_val, G.edist_self, zero_add] at h0
            simpa [huv_val, add_comm] using h0
          rw [add_right_comm, h1]
        · have hv_mem : v ∈ Finset.univ.erase uS :=
            Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uS), ← Finset.add_sum_erase _ _ hv_mem,
            ← Finset.add_sum_erase _ (fun x : S ↦ G.edist x.1 (π x).1) (Finset.mem_univ uS),
            ← Finset.add_sum_erase _ (fun x : S ↦ G.edist x.1 (π x).1) hv_mem]
          have hrest : ∑ x ∈ (Finset.univ.erase uS).erase v,
                G.edist (e x).1 (π (Equiv.swap v uS x)).1 =
              ∑ x ∈ (Finset.univ.erase uS).erase v, G.edist x.1 (π x).1 :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
              have hxu : x ≠ uS := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
              rw [slideEquiv_apply_of_ne huS hwS hxu, Equiv.swap_apply_of_ne_of_ne hxv hxu]
          rw [hrest, slideEquiv_apply_self huS hwS, slideEquiv_apply_of_ne huS hwS (Ne.symm huv),
            Equiv.swap_apply_right, Equiv.swap_apply_left, hπv]
          have hpair :
              G.edist w t + G.edist v.1 (π uS).1 + 1 ≤ G.edist uS.1 (π uS).1 + G.edist v.1 t := by
            calc G.edist w t + G.edist v.1 (π uS).1 + 1
                ≤ G.edist w t + (G.edist v.1 u + G.edist u (π uS).1) + 1 :=
                  add_le_add (add_le_add le_rfl G.edist_triangle) le_rfl
              _ = G.edist u (π uS).1 + (G.edist v.1 u + 1 + G.edist w t) := by abel
              _ = G.edist uS.1 (π uS).1 + G.edist v.1 t := by rw [hsplit]
          set rest := ∑ x ∈ (Finset.univ.erase uS).erase v, G.edist x.1 (π x).1
          calc G.edist w t + (G.edist v.1 (π uS).1 + rest) + 1
              = (G.edist w t + G.edist v.1 (π uS).1 + 1) + rest := by abel
            _ ≤ (G.edist uS.1 (π uS).1 + G.edist v.1 t) + rest := add_le_add hpair le_rfl
            _ = G.edist uS.1 (π uS).1 + (G.edist v.1 t + rest) := by abel
      have hsum' : ∑ z : S', G.edist z.1 (π' z).1 ≤ (M : ℕ∞) := by
        have hcast : ((M + 1 : ℕ) : ℕ∞) = (M : ℕ∞) + 1 := by push_cast; rfl
        exact (ENat.add_le_add_iff_right (by simp)).mp (hdrop.trans (hcast ▸ hsum))
      exact (tokenReachableIn_succ_iff G .sliding M S T).mpr
        (Or.inr ⟨S', hstep, tokenReachableIn_sliding_of_sum_edist_le G M S' T π' hsum'⟩)

/-- Exact minimum-cost bijection characterization of token sliding:
configuration `T` is reachable from `S` in at most `b` token slides on `G` if and only if there
exists a bijection `π : S ≃ T` whose total graph extended distance `∑ v : S, G.edist v.1 (π v).1`
is at most `b`. -/
theorem tokenReachableIn_sliding_iff_exists_equiv [DecidableEq V] (G : SimpleGraph V) (b : ℕ)
    (S T : Finset V) :
    TokenReachableIn G .sliding b S T ↔
      ∃ π : S ≃ T, ∑ v : S, G.edist v.1 (π v).1 ≤ (b : ℕ∞) := by
  constructor
  · intro h
    induction b generalizing S with
    | zero =>
      obtain rfl := (tokenReachableIn_zero_iff G .sliding S T).mp h
      exact ⟨Equiv.refl S, by simp⟩
    | succ b ih =>
      rw [tokenReachableIn_succ_iff] at h
      rcases h with rfl | ⟨U, hstep, hreach⟩
      · exact ⟨Equiv.refl S, by simp⟩
      · obtain ⟨π', hπ'⟩ := ih U hreach
        obtain ⟨u, hu, w, hw, hadj, rfl⟩ := hstep
        let e : S ≃ (insert w (S.erase u) : Finset V) := slideEquiv hu hw
        refine ⟨e.trans π', ?_⟩
        have he_sum : ∑ v : S, G.edist v.1 (e v).1 ≤ 1 := by
          let uS : S := ⟨u, hu⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uS)]
          have hrest : ∑ v ∈ Finset.univ.erase uS, G.edist v.1 (e v).1 = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              rw [slideEquiv_apply_of_ne hu hw (Finset.ne_of_mem_erase hv), G.edist_self]
          rw [hrest, add_zero, slideEquiv_apply_self hu hw]
          exact edist_le_one_of_adj hadj
        have hreindex := Fintype.sum_equiv e (fun v : S ↦ G.edist (e v).1 (π' (e v)).1)
          (fun z : (insert w (S.erase u) : Finset V) ↦ G.edist z.1 (π' z).1) (fun _ ↦ rfl)
        calc ∑ v : S, G.edist v.1 ((e.trans π') v).1
            ≤ ∑ v : S, (G.edist v.1 (e v).1 + G.edist (e v).1 (π' (e v)).1) :=
              Finset.sum_le_sum fun v _ ↦ G.edist_triangle
          _ = (∑ v : S, G.edist v.1 (e v).1) + ∑ v : S, G.edist (e v).1 (π' (e v)).1 :=
              Finset.sum_add_distrib
          _ ≤ 1 + (b : ℕ∞) := by rw [hreindex]; exact add_le_add he_sum hπ'
          _ = ((b + 1 : ℕ) : ℕ∞) := by push_cast; abel
  · rintro ⟨π, hsum⟩
    exact tokenReachableIn_sliding_of_sum_edist_le G b S T π hsum

private lemma tokenReachableIn_sliding_of_exists_bound {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) {c : ℕ} (hbound : ∀ x y : W, H.edist x y ≠ ⊤ → H.edist x y ≤ (c : ℕ∞))
    {S T : Finset W} (h : ∃ b, TokenReachableIn H .sliding b S T) :
    TokenReachableIn H .sliding (S.card * c) S T := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨π, hπ⟩ := (tokenReachableIn_sliding_iff_exists_equiv H b S T).mp hb
  rw [tokenReachableIn_sliding_iff_exists_equiv]
  refine ⟨π, ?_⟩
  have hterm : ∀ v : S, H.edist v.1 (π v).1 ≤ (c : ℕ∞) := fun v ↦
    hbound v.1 (π v).1 (ne_top_of_le_ne_top (ENat.natCast_ne_top b)
      ((Finset.single_le_sum (f := fun x : S ↦ H.edist x.1 (π x).1)
        (fun _ _ ↦ zero_le) (Finset.mem_univ v)).trans hπ))
  calc ∑ v : S, H.edist v.1 (π v).1
      ≤ ∑ _v : S, (c : ℕ∞) := Finset.sum_le_sum fun v _ ↦ hterm v
    _ = ((S.card * c : ℕ) : ℕ∞) := by simp

private lemma edist_le_card_sub_one_of_ne_top [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : G.edist u v ≠ ⊤) :
    G.edist u v ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  obtain ⟨p, _⟩ := G.exists_walk_of_edist_ne_top h
  classical
  let q := p.toPath
  have hlen : q.1.length + 1 ≤ Fintype.card V := by
    simpa [Walk.length_support] using q.2.support_nodup.length_le_card
  exact q.1.edist_le.trans (Nat.cast_le.mpr (by omega))

/-- On a finite graph `G`, if `T` is reachable from `S` by token sliding at all, then it is
reachable in at most `|S| * (|V| - 1)` slides. -/
theorem tokenReachableIn_sliding_of_exists [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S T : Finset V} (h : ∃ b, TokenReachableIn G .sliding b S T) :
    TokenReachableIn G .sliding (S.card * (Fintype.card V - 1)) S T :=
  tokenReachableIn_sliding_of_exists_bound G (fun _ _ ↦ edist_le_card_sub_one_of_ne_top) h

/-- On a finite graph `G`, if `T` is reachable from `S` by token sliding at all, then it is
reachable in at most `|S| * |V|` slides. -/
theorem tokenReachableIn_sliding_card_mul [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S T : Finset V} (h : ∃ b, TokenReachableIn G .sliding b S T) :
    TokenReachableIn G .sliding (S.card * Fintype.card V) S T :=
  (tokenReachableIn_sliding_of_exists G h).mono (Nat.mul_le_mul_left S.card (Nat.sub_le _ 1))

private lemma lineGraph_edist_le_card_sub_one_of_ne_top [Fintype V] {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (h : G.lineGraph.edist e₁ e₂ ≠ ⊤) :
    G.lineGraph.edist e₁ e₂ ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  classical
  by_cases heq : e₁ = e₂
  · subst heq; simp
  · rw [lineGraph_edist_eq_add_one heq] at h ⊢
    have hsets_ne : G.edistSets e₁.1 e₂.1 ≠ ⊤ := fun htop ↦ h (by simp [htop])
    obtain ⟨m, hm⟩ : ∃ m : ℕ, G.edistSets e₁.1 e₂.1 = (m : ℕ∞) :=
      ⟨(G.edistSets e₁.1 e₂.1).toNat, (ENat.natCast_toNat hsets_ne).symm⟩
    have hle_m1 : G.lineGraph.edist e₁ e₂ ≤ ((m + 1 : ℕ) : ℕ∞) := by
      rw [lineGraph_edist_eq_add_one heq, hm]; push_cast; rfl
    obtain ⟨u, hu, v, hv, huv⟩ := (lineGraph_edist_le_iff heq).mp hle_m1
    have huv_eq : G.edist u v = (m : ℕ∞) :=
      le_antisymm huv (hm ▸ le_edistSets_iff.mp le_rfl u hu v hv)
    obtain ⟨u', hu'e, hu'ne⟩ : ∃ u' : V, u' ∈ e₁.1 ∧ u' ≠ u := by
      rcases e₁ with ⟨e₁v, he₁G⟩
      induction e₁v using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := G.ne_of_adj he₁G
        rcases Sym2.mem_iff.mp hu with hua | hub
        · exact ⟨b, Sym2.mem_mk_right a b, hua ▸ hab.symm⟩
        · exact ⟨a, Sym2.mem_mk_left a b, hub ▸ hab⟩
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (huv_eq ▸ ENat.natCast_ne_top m)
    let q := p.toPath
    have hq_len : q.1.length = m := Nat.cast_injective <| le_antisymm
      ((Nat.cast_le.mpr p.length_bypass_le_length).trans_eq (hp.trans huv_eq))
      (huv_eq ▸ q.1.edist_le)
    have hu'_notMem : u' ∉ q.1.support := fun hmem ↦ by
      let suf := q.1.dropUntil u' hmem; let pre := q.1.takeUntil u' hmem
      have hlen_add : pre.length + suf.length = q.1.length := by
        rw [← Walk.length_append, Walk.take_spec q.1 hmem]
      have hpre_pos : 0 < pre.length := by
        cases hpre : pre with
        | nil => exact absurd rfl hu'ne.symm
        | cons _ _ => simp
      have hcontra : m ≤ suf.length := Nat.cast_le.mp <|
        calc (m : ℕ∞) = G.edistSets e₁.1 e₂.1 := hm.symm
          _ ≤ G.edist u' v := le_edistSets_iff.mp le_rfl u' hu'e v hv
          _ ≤ (suf.length : ℕ∞) := suf.edist_le
      omega
    have hcard_le : m + 2 ≤ Fintype.card V := by
      have hlen_list := (List.nodup_cons.mpr ⟨hu'_notMem, q.2.support_nodup⟩).length_le_card
      simp only [List.length_cons, Walk.length_support, hq_len] at hlen_list; omega
    have hcast : (m : ℕ∞) + 1 = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    rw [hm, hcast]; exact Nat.cast_le.mpr (by omega)

/-- On a finite graph `G`, if an edge-token configuration `T` is reachable from `S` by token
sliding on `G.lineGraph` at all, then it is reachable in at most `|S| * (|V| - 1)` slides. -/
theorem edgeTokenReachableIn_sliding_of_exists [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S T : Finset G.edgeSet} (h : ∃ b, TokenReachableIn G.lineGraph .sliding b S T) :
    TokenReachableIn G.lineGraph .sliding (S.card * (Fintype.card V - 1)) S T :=
  tokenReachableIn_sliding_of_exists_bound G.lineGraph
    (fun _ _ ↦ lineGraph_edist_le_card_sub_one_of_ne_top) h

/-- On a finite graph `G`, if an edge-token configuration `T` is reachable from `S` by token
sliding on `G.lineGraph` at all, then it is reachable in at most `|S| * |V|` slides. -/
theorem edgeTokenReachableIn_sliding_card_mul [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S T : Finset G.edgeSet} (h : ∃ b, TokenReachableIn G.lineGraph .sliding b S T) :
    TokenReachableIn G.lineGraph .sliding (S.card * Fintype.card V) S T :=
  (edgeTokenReachableIn_sliding_of_exists G h).mono (Nat.mul_le_mul_left S.card (Nat.sub_le _ 1))

end Distance

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma pathGraph_val_sub_le_walk_length {n : ℕ} :
    ∀ {u v : Fin n} (p : (pathGraph n).Walk u v), v.val - u.val ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons huw q => by
    have ih := pathGraph_val_sub_le_walk_length q
    rw [pathGraph_adj] at huw; simp only [Walk.length_cons]; omega

private lemma pathGraph_edist_ge_sub {n : ℕ} (u v : Fin n) :
    ((v.val - u.val : ℕ) : ℕ∞) ≤ (pathGraph n).edist u v := by
  rw [SimpleGraph.edist_eq_sInf]
  exact le_sInf fun _ ⟨p, hp⟩ ↦ hp ▸ Nat.cast_le.mpr (pathGraph_val_sub_le_walk_length p)

/-- Witness: `{2, 3}` is reachable from `{0, 1}` in `4` token slides on `pathGraph 4`. -/
theorem tokenReachableIn_sliding_pathGraph_four :
    TokenReachableIn (pathGraph 4) .sliding 4 ({0, 1} : Finset (Fin 4)) {2, 3} := by
  have h1 : TokenStep (pathGraph 4) .sliding ({0, 1} : Finset (Fin 4)) {0, 2} :=
    ⟨1, by decide, 2, by decide, by rw [pathGraph_adj]; decide, by decide⟩
  have h2 : TokenStep (pathGraph 4) .sliding ({0, 2} : Finset (Fin 4)) {0, 3} :=
    ⟨2, by decide, 3, by decide, by rw [pathGraph_adj]; decide, by decide⟩
  have h3 : TokenStep (pathGraph 4) .sliding ({0, 3} : Finset (Fin 4)) {1, 3} :=
    ⟨0, by decide, 1, by decide, by rw [pathGraph_adj]; decide, by decide⟩
  have h4 : TokenStep (pathGraph 4) .sliding ({1, 3} : Finset (Fin 4)) {2, 3} :=
    ⟨1, by decide, 2, by decide, by rw [pathGraph_adj]; decide, by decide⟩
  exact ⟨[{0, 1}, {0, 2}, {0, 3}, {1, 3}, {2, 3}], rfl, rfl,
    by simp [isDiscoverySeq_iff, h1, h2, h3, h4], by simp⟩

/-- Witness: `{2, 3}` is not reachable from `{0, 1}` in `3` token slides on `pathGraph 4`. -/
theorem not_tokenReachableIn_sliding_pathGraph_four :
    ¬ TokenReachableIn (pathGraph 4) .sliding 3 ({0, 1} : Finset (Fin 4)) {2, 3} := by
  rw [tokenReachableIn_sliding_iff_exists_equiv]
  rintro ⟨π, hsum⟩
  let s0 : ({0, 1} : Finset (Fin 4)) := ⟨0, by decide⟩
  let s1 : ({0, 1} : Finset (Fin 4)) := ⟨1, by decide⟩
  have hne : s0 ≠ s1 := by decide
  have huniv : (Finset.univ : Finset ({0, 1} : Finset (Fin 4))) = {s0, s1} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hx1))
  rw [huniv, Finset.sum_pair hne] at hsum
  have hmem : ∀ s : ({0, 1} : Finset (Fin 4)), (π s).1 = 2 ∨ (π s).1 = 3 := fun s ↦
    (Finset.mem_insert.mp (π s).2).imp id Finset.mem_singleton.mp
  have hpinj : (π s0).1 ≠ (π s1).1 := fun h ↦ hne (π.injective (Subtype.ext h))
  have hge4 : (4 : ℕ∞) ≤
      (pathGraph 4).edist s0.1 (π s0).1 + (pathGraph 4).edist s1.1 (π s1).1 := by
    rcases hmem s0 with h0 | h0 <;> rcases hmem s1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hpinj
    · calc (4 : ℕ∞) = 2 + 2 := by norm_num
        _ ≤ _ := add_le_add (by simpa [s0, h0] using pathGraph_edist_ge_sub (n := 4) 0 2)
            (by simpa [s1, h1] using pathGraph_edist_ge_sub (n := 4) 1 3)
    · calc (4 : ℕ∞) = 3 + 1 := by norm_num
        _ ≤ _ := add_le_add (by simpa [s0, h0] using pathGraph_edist_ge_sub (n := 4) 0 3)
            (by simpa [s1, h1] using pathGraph_edist_ge_sub (n := 4) 1 2)
    · exact absurd (h0.trans h1.symm) hpinj
  have hcontra : (4 : ℕ∞) ≤ (3 : ℕ∞) := hge4.trans (by simpa using hsum)
  exact absurd (Nat.cast_le.mp hcontra) (by decide)

/-- Witness: `{2, 3}` is reachable from `{0, 1}` in `2` token jumps on `pathGraph 4`. -/
theorem tokenReachableIn_jumping_pathGraph_four :
    TokenReachableIn (pathGraph 4) .jumping 2 ({0, 1} : Finset (Fin 4)) {2, 3} := by
  rw [tokenReachableIn_jumping_iff]; decide

/-- Witness: `{2, 3}` is not reachable from `{0, 1}` in `1` token jump on `pathGraph 4`. -/
theorem not_tokenReachableIn_jumping_pathGraph_four :
    ¬ TokenReachableIn (pathGraph 4) .jumping 1 ({0, 1} : Finset (Fin 4)) {2, 3} := by
  rw [tokenReachableIn_jumping_iff]; decide

/-- Witness: `{2, 3}` is reachable from `{0, 1}` in `4` addition/removal steps on
`pathGraph 4`. -/
theorem tokenReachableIn_addRem_pathGraph_four :
    TokenReachableIn (pathGraph 4) .addRem 4 ({0, 1} : Finset (Fin 4)) {2, 3} := by
  rw [tokenReachableIn_addRem_iff]; decide

/-- Witness: `{2, 3}` is not reachable from `{0, 1}` in `3` addition/removal steps on
`pathGraph 4`. -/
theorem not_tokenReachableIn_addRem_pathGraph_four :
    ¬ TokenReachableIn (pathGraph 4) .addRem 3 ({0, 1} : Finset (Fin 4)) {2, 3} := by
  rw [tokenReachableIn_addRem_iff]; decide

end Witnesses

end SimpleGraph
