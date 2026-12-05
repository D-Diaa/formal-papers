module

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Elser's Theorem on Alternating Sums of Infecting Edge and Vertex Subsets

This module develops Elser's alternating-sum identities for multigraphs (`Graph`) and simple
graphs (`SimpleGraph`), proved under standard Lean axioms via a unified sign-reversing involution
on non-infecting subsets:

- **Elser's theorem (`Graph.sum_neg_one_pow_edgeInfectsAll`)**: if `E(G)` is finite and nonempty,
  then the alternating sum of `(-1)^|F|` over all `F ⊆ E(G)` edge-infecting every `e ∈ E(G)` from
  a fixed root vertex `v` equals `0`.
- **Vertex-Elser theorem (`Graph.sum_neg_one_pow_vertexInfectsAll`)**: if `V(G)` is finite and
  contains at least one vertex other than `v`, then the alternating sum of `(-1)^|W|` over all
  `W ⊆ V(G) \ {v}` vertex-infecting every `w ∈ V(G) \ {v}` from `v` equals `0`.
- **Simple-graph specializations & 4-cycle witnesses**: `SimpleGraph.sum_neg_one_pow_edgeInfectsAll`
  and `SimpleGraph.sum_neg_one_pow_vertexInfectsAll`, non-vacuity witnesses on `cycleGraph 4`, and a
  sharpness counterexample showing that edge subsets reaching every vertex sum to `-3 ≠ 0`.
-/

public section

namespace Graph

universe u v

variable {V : Type u} {E : Type v}

/-! ### Abstract sign-reversing involution for shade-invariant predicates -/

private theorem neg_one_pow_card_symmDiff_singleton {α : Type*} [DecidableEq α]
    (F : Finset α) (x : α) : (-1 : ℤ) ^ (symmDiff F {x}).card + (-1 : ℤ) ^ F.card = 0 := by
  by_cases hx : x ∈ F
  · rw [show symmDiff F {x} = F.erase x by
      ext y; by_cases hy : y = x <;> simp [Finset.mem_symmDiff, hy, hx],
      ← Finset.card_erase_add_one hx, pow_succ]; ring
  · rw [show symmDiff F {x} = insert x F by
      ext y; by_cases hy : y = x <;> simp [Finset.mem_symmDiff, hy, hx],
      Finset.card_insert_of_notMem hx, pow_succ]; ring

private theorem forall_mem_symmDiff_singleton_iff {α : Type*} {A : Set α} {x₀ : α} {l : List α}
    (havoid : (∀ a ∈ l, a ∈ A ∪ {x₀}) → x₀ ∉ l) :
    (∀ a ∈ l, a ∈ symmDiff A {x₀}) ↔ ∀ a ∈ l, a ∈ A := by
  refine ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩
  · have hne := havoid fun a ha ↦ (hl a ha).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
    exact fun a ha ↦ (hl a ha).elim (·.1) fun h ↦ absurd (Set.mem_singleton_iff.mp h.1 ▸ ha) hne
  · have hne := havoid fun a ha ↦ Or.inl (hl a ha)
    exact fun a ha ↦ Or.inl ⟨hl a ha, fun h ↦ hne (Set.mem_singleton_iff.mp h ▸ ha)⟩

private theorem list_find?_congr {α : Type*} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.find?_cons, h a List.mem_cons_self]
    cases q a
    · exact list_find?_congr fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    · rfl

private theorem sum_neg_one_pow_eq_zero_of_shade {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (P : Finset α → α → Prop)
    [DecidablePred fun F : Finset α ↦ ∀ x ∈ S, P F x]
    (hshade : ∀ F ∈ S.powerset, ∀ x ∈ S, ¬ P F x →
      ∀ y ∈ S, P (symmDiff F {x}) y ↔ P F y) :
    ∑ F ∈ S.powerset.filter (fun F ↦ ∀ x ∈ S, P F x), (-1 : ℤ) ^ F.card = 0 := by
  classical
  have hsplit :
      (∑ F ∈ S.powerset.filter (fun F ↦ ∀ x ∈ S, P F x), (-1 : ℤ) ^ F.card) +
        (∑ F ∈ S.powerset.filter (fun F ↦ ¬ ∀ x ∈ S, P F x), (-1 : ℤ) ^ F.card) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact Finset.sum_powerset_neg_one_pow_card_of_nonempty hS
  set U := S.powerset.filter (fun F ↦ ¬ ∀ x ∈ S, P F x)
  set l := S.toList
  let τ : Finset α → Finset α := fun F ↦
    match l.find? (fun x ↦ decide (¬ P F x)) with | some x => symmDiff F {x} | none => F
  have hfind : ∀ F ∈ U, ∃ x ∈ S, l.find? (fun y ↦ decide (¬ P F y)) = some x ∧ ¬ P F x := by
    intro F hF
    have hnot : ¬ ∀ x ∈ S, P F x := (Finset.mem_filter.mp hF).2
    push Not at hnot; rcases hnot with ⟨x₀, hx₀S, hx₀P⟩
    cases hf : l.find? (fun y ↦ decide (¬ P F y)) with
    | none =>
      exact absurd (List.find?_eq_none.mp hf x₀ (Finset.mem_toList.mpr hx₀S)) (by simp [hx₀P])
    | some x =>
      exact ⟨x, Finset.mem_toList.mp (List.mem_of_find?_eq_some hf), rfl,
        of_decide_eq_true (List.find?_some (p := fun y ↦ decide (¬ P F y)) hf)⟩
  have hτ_mem : ∀ F ∈ U, τ F ∈ U := by
    intro F hF; rcases hfind F hF with ⟨x, hxS, hfx, hnotx⟩
    have hFpow := (Finset.mem_filter.mp hF).1
    rw [show τ F = symmDiff F {x} by dsimp only [τ]; rw [hfx], Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr fun y hy ↦ ?_, fun hall ↦
      hnotx ((hshade F hFpow x hxS hnotx x hxS).mp (hall x hxS))⟩
    exact (Finset.mem_symmDiff.mp hy).elim (fun h ↦ Finset.mem_powerset.mp hFpow h.1)
      (fun h ↦ by simpa [Finset.mem_singleton.mp h.1] using hxS)
  have hτ_inv : ∀ F ∈ U, τ (τ F) = F := by
    intro F hF; rcases hfind F hF with ⟨x, hxS, hfx, hnotx⟩
    have hFpow := (Finset.mem_filter.mp hF).1
    have hτF : τ F = symmDiff F {x} := by dsimp only [τ]; rw [hfx]
    have hcongr : l.find? (fun y ↦ decide (¬ P (τ F) y)) = some x := by
      rw [← hfx, hτF]
      exact list_find?_congr fun y hyl ↦
        decide_eq_decide.mpr (not_congr (hshade F hFpow x hxS hnotx y (Finset.mem_toList.mp hyl)))
    rw [show τ (τ F) = symmDiff (τ F) {x} by dsimp only [τ]; rw [hcongr], hτF,
      symmDiff_symmDiff_cancel_right]
  have hsum_eq : ∑ F ∈ U, (-1 : ℤ) ^ (τ F).card = ∑ F ∈ U, (-1 : ℤ) ^ F.card :=
    Finset.sum_nbij τ hτ_mem
      (fun F₁ hF₁ F₂ hF₂ hEq ↦ by rw [← hτ_inv F₁ hF₁, hEq, hτ_inv F₂ hF₂])
      (fun F hF ↦ ⟨τ F, hτ_mem F hF, hτ_inv F hF⟩) (fun _ _ ↦ rfl)
  have hdouble : (∑ F ∈ U, (-1 : ℤ) ^ F.card) + (∑ F ∈ U, (-1 : ℤ) ^ F.card) = 0 := by
    conv_lhs => arg 1; rw [← hsum_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun F hF ↦ ?_
    rcases hfind F hF with ⟨x, _, hfx, _⟩
    rw [show τ F = symmDiff F {x} by dsimp only [τ]; rw [hfx]]
    exact neg_one_pow_card_symmDiff_singleton F x
  linarith

/-! ### Edge-infection and Elser's theorem on multigraphs -/

/-- A walk `p` in `G` is an `F`-walk if every edge traversed by `p` belongs to `F`. -/
def IsEdgeSubsetWalk (G : Graph V E) (F : Set E) {u w : V} (p : G.Walk u w) : Prop :=
  ∀ e ∈ p.edges, e ∈ F

theorem isEdgeSubsetWalk_def (G : Graph V E) (F : Set E) {u w : V} (p : G.Walk u w) :
    G.IsEdgeSubsetWalk F p ↔ ∀ e ∈ p.edges, e ∈ F := Iff.rfl

@[simp] theorem isEdgeSubsetWalk_nil (G : Graph V E) (F : Set E) (u : V) :
    G.IsEdgeSubsetWalk F (Walk.nil : G.Walk u u) := by simp [isEdgeSubsetWalk_def]

@[simp] theorem isEdgeSubsetWalk_cons (G : Graph V E) (F : Set E) {u x w : V} {e : E}
    (h : G.IsLink e u x) (p : G.Walk x w) :
    G.IsEdgeSubsetWalk F (Walk.cons e h p) ↔ e ∈ F ∧ G.IsEdgeSubsetWalk F p := by
  simp [isEdgeSubsetWalk_def]

@[simp] theorem isEdgeSubsetWalk_append (G : Graph V E) (F : Set E) {u x w : V}
    (p : G.Walk u x) (q : G.Walk x w) :
    G.IsEdgeSubsetWalk F (p.append q) ↔ G.IsEdgeSubsetWalk F p ∧ G.IsEdgeSubsetWalk F q := by
  simp [isEdgeSubsetWalk_def, or_imp, forall_and]

/-- A path `p` in `G` is an `F`-path if `p` is a path whose edges all belong to `F`. -/
def IsEdgeSubsetPath (G : Graph V E) (F : Set E) {u w : V} (p : G.Walk u w) : Prop :=
  p.IsPath ∧ G.IsEdgeSubsetWalk F p

theorem isEdgeSubsetPath_def (G : Graph V E) (F : Set E) {u w : V} (p : G.Walk u w) :
    G.IsEdgeSubsetPath F p ↔ p.IsPath ∧ G.IsEdgeSubsetWalk F p := Iff.rfl

@[simp] theorem isEdgeSubsetPath_nil (G : Graph V E) (F : Set E) (u : V) :
    G.IsEdgeSubsetPath F (Walk.nil : G.Walk u u) := by simp [isEdgeSubsetPath_def]

/-- An edge subset `F` *edge-infects* `e` from `v` if `e ∈ E(G)` and there is an `F`-path from
`v` to some endpoint `u ∈ V(G)` of `e`. -/
def EdgeInfects (G : Graph V E) (v : V) (F : Set E) (e : E) : Prop :=
  e ∈ E(G) ∧ ∃ u ∈ V(G), G.Inc e u ∧ ∃ p : G.Walk v u, G.IsEdgeSubsetPath F p

theorem edgeInfects_def (G : Graph V E) (v : V) (F : Set E) (e : E) :
    G.EdgeInfects v F e ↔
      e ∈ E(G) ∧ ∃ u ∈ V(G), G.Inc e u ∧ ∃ p : G.Walk v u, G.IsEdgeSubsetPath F p := Iff.rfl

theorem edgeInfects_of_inc {G : Graph V E} {v : V} {F : Set E} {e : E} (h : G.Inc e v) :
    G.EdgeInfects v F e :=
  ⟨h.edge_mem, v, h.vertex_mem, h, Walk.nil, isEdgeSubsetPath_nil G F v⟩

private theorem start_mem_vertexSet_of_end_mem {G : Graph V E} {u w : V}
    (p : G.Walk u w) (hw : w ∈ V(G)) : u ∈ V(G) := by
  cases p with | nil => exact hw | cons _ h _ => exact h.left_mem

/-- Edge-infection of `e` by `F` from `v` is equivalent to reachability in `G.restrict F` from
`v` to an endpoint of `e`. -/
theorem edgeInfects_iff_exists_inc_reachable_restrict (G : Graph V E) (v : V) (F : Set E)
    (e : E) : G.EdgeInfects v F e ↔ ∃ u, G.Inc e u ∧ (G.restrict F).Reachable v u := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, u, hu, hinc, p, _, hpF⟩
    exact ⟨u, hinc, (p.transfer Graph.restrict_le fun a ha ↦
      ⟨p.edges_subset_edgeSet ha, hpF a ha⟩).reachable
      (by simpa using start_mem_vertexSet_of_end_mem p hu)⟩
  · rintro ⟨u, hinc, hreach⟩; rcases hreach.exists_isPath with ⟨q, hqpath⟩
    exact ⟨hinc.edge_mem, u, hinc.vertex_mem, hinc, q.mapLe Graph.restrict_le,
      (Walk.isPath_mapLe Graph.restrict_le q).mpr hqpath, fun a ha ↦
      (q.edges_subset_edgeSet (Walk.edges_mapLe_eq_edges Graph.restrict_le q ▸ ha)).2⟩

/-- An edge subset `F` *edge-infects all edges* of `G` from `v` if it edge-infects every
`e ∈ E(G)`. -/
def EdgeInfectsAll (G : Graph V E) (v : V) (F : Set E) : Prop :=
  ∀ e ∈ E(G), G.EdgeInfects v F e

theorem edgeInfectsAll_def (G : Graph V E) (v : V) (F : Set E) :
    G.EdgeInfectsAll v F ↔ ∀ e ∈ E(G), G.EdgeInfects v F e := Iff.rfl

private theorem exists_prefix_avoiding_edge {G : Graph V E} {v : V} {F : Set E} {e₀ : E} :
    ∀ n : ℕ, ∀ {u : V} (p : G.Walk v u), p.length ≤ n →
      G.IsEdgeSubsetWalk (F ∪ {e₀}) p → e₀ ∈ p.edges →
      ∃ w, G.Inc e₀ w ∧ ∃ q : G.Walk v w, G.IsEdgeSubsetWalk F q := by
  intro n; induction n with
  | zero =>
    intro u p hlen _ he₀
    simp [Walk.edges_eq_nil.mpr (Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen))] at he₀
  | succ n ih =>
    intro u p hlen hp he₀
    rcases Walk.mem_edges_iff_exists_append.mp he₀ with ⟨a, b, hab, q, r, hpq⟩
    have hqlen : q.length ≤ n := by
      rw [hpq, Walk.length_append, Walk.length_cons] at hlen; omega
    have hqF : G.IsEdgeSubsetWalk (F ∪ {e₀}) q := (hpq ▸ hp |> (isEdgeSubsetWalk_append ..).mp).1
    by_cases hqe₀ : e₀ ∈ q.edges
    · exact ih q hqlen hqF hqe₀
    · exact ⟨a, hab.inc_left, q, fun e he ↦
        (hqF e he).resolve_right fun h ↦ hqe₀ (Set.mem_singleton_iff.mp h ▸ he)⟩

private theorem edgeInfects_symmDiff_singleton_iff {G : Graph V E} {v : V} {F : Set E}
    {e₀ : E} (hnot : ¬ G.EdgeInfects v F e₀) (e : E) :
    G.EdgeInfects v (symmDiff F {e₀}) e ↔ G.EdgeInfects v F e := by
  classical
  have hwalk_iff : ∀ {u : V} (p : G.Walk v u),
      G.IsEdgeSubsetWalk (symmDiff F {e₀}) p ↔ G.IsEdgeSubsetWalk F p := fun p ↦
    forall_mem_symmDiff_singleton_iff fun hp he₀ ↦ by
      rcases exists_prefix_avoiding_edge p.length p le_rfl hp he₀ with ⟨w, hinc, q, hqF⟩
      exact hnot ⟨hinc.edge_mem, w, hinc.vertex_mem, hinc, q.bypass, Walk.bypass_isPath q,
        fun a ha ↦ hqF a (Walk.edges_bypass_subset_edges q ha)⟩
  simp only [edgeInfects_def, isEdgeSubsetPath_def, hwalk_iff]

/-- **Elser's theorem** for multigraphs: if `G` has a finite, nonempty edge set `E(G)` and `v` is
a vertex, then the alternating sum of `(-1)^|F|` over all edge subsets `F ⊆ E(G)` that edge-infect
every edge of `G` from `v` equals `0`. -/
theorem sum_neg_one_pow_edgeInfectsAll {V E : Type*} (G : Graph V E)
    [Fintype E(G)] (v : V) (hE : E(G).Nonempty)
    [DecidablePred fun F : Finset E ↦ G.EdgeInfectsAll v (F : Set E)] :
    ∑ F ∈ E(G).toFinset.powerset.filter (fun F : Finset E ↦ G.EdgeInfectsAll v (F : Set E)),
      (-1 : ℤ) ^ F.card = 0 := by
  classical
  rw [show E(G).toFinset.powerset.filter (fun F : Finset E ↦ G.EdgeInfectsAll v (F : Set E)) =
      E(G).toFinset.powerset.filter
        (fun F : Finset E ↦ ∀ e ∈ E(G).toFinset, G.EdgeInfects v (F : Set E) e) by
    ext F; simp [edgeInfectsAll_def]]
  refine sum_neg_one_pow_eq_zero_of_shade E(G).toFinset
    (let ⟨e, he⟩ := hE; ⟨e, Set.mem_toFinset.mpr he⟩)
    (fun F e ↦ G.EdgeInfects v (F : Set E) e) fun F _ e₀ _ hnot e _ ↦ ?_
  rw [show (↑(symmDiff F {e₀}) : Set E) = symmDiff (F : Set E) {e₀} by simp [Finset.coe_symmDiff]]
  exact edgeInfects_symmDiff_singleton_iff hnot e

/-! ### Vertex-infection and the vertex-Elser theorem on multigraphs -/

/-- A walk `p` in `G` is a `W`-vertex-walk if every intermediate vertex (`p.support.tail.dropLast`)
belongs to `W`. -/
def IsVertexSubsetWalk (G : Graph V E) (W : Set V) {u w : V} (p : G.Walk u w) : Prop :=
  ∀ x ∈ p.support.tail.dropLast, x ∈ W

theorem isVertexSubsetWalk_def (G : Graph V E) (W : Set V) {u w : V} (p : G.Walk u w) :
    G.IsVertexSubsetWalk W p ↔ ∀ x ∈ p.support.tail.dropLast, x ∈ W := Iff.rfl

@[simp] theorem isVertexSubsetWalk_nil (G : Graph V E) (W : Set V) (u : V) :
    G.IsVertexSubsetWalk W (Walk.nil : G.Walk u u) := by simp [isVertexSubsetWalk_def]

@[simp] theorem isVertexSubsetWalk_toWalk {G : Graph V E} (W : Set V) {u w : V} {e : E}
    (h : G.IsLink e u w) : G.IsVertexSubsetWalk W h.toWalk := by simp [isVertexSubsetWalk_def]

/-- A path `p` in `G` is a `W`-vertex-path if `p` is a path whose intermediate vertices all belong
to `W`. -/
def IsVertexSubsetPath (G : Graph V E) (W : Set V) {u w : V} (p : G.Walk u w) : Prop :=
  p.IsPath ∧ G.IsVertexSubsetWalk W p

theorem isVertexSubsetPath_def (G : Graph V E) (W : Set V) {u w : V} (p : G.Walk u w) :
    G.IsVertexSubsetPath W p ↔ p.IsPath ∧ G.IsVertexSubsetWalk W p := Iff.rfl

@[simp] theorem isVertexSubsetPath_nil (G : Graph V E) (W : Set V) (u : V) :
    G.IsVertexSubsetPath W (Walk.nil : G.Walk u u) := by simp [isVertexSubsetPath_def]

/-- A vertex subset `W` *vertex-infects* `w` from `v` if there is a `W`-vertex-path from `v` to
`w`. -/
def VertexInfects (G : Graph V E) (v : V) (W : Set V) (w : V) : Prop :=
  ∃ p : G.Walk v w, G.IsVertexSubsetPath W p

theorem vertexInfects_def (G : Graph V E) (v : V) (W : Set V) (w : V) :
    G.VertexInfects v W w ↔ ∃ p : G.Walk v w, G.IsVertexSubsetPath W p := Iff.rfl

@[simp] theorem vertexInfects_self (G : Graph V E) (v : V) (W : Set V) : G.VertexInfects v W v :=
  ⟨Walk.nil, isVertexSubsetPath_nil G W v⟩

theorem vertexInfects_of_adj {G : Graph V E} {v w : V} (W : Set V) (hadj : G.Adj v w)
    (hne : v ≠ w) : G.VertexInfects v W w :=
  let ⟨_, h⟩ := hadj; ⟨h.toWalk, h.isPath_toWalk_iff.mpr hne, isVertexSubsetWalk_toWalk W h⟩

/-- A vertex subset `W` *vertex-infects all vertices* of `G` other than `v` if every `w ∈ V(G)`
with `w ≠ v` is vertex-infected by `W` from `v`. -/
def VertexInfectsAll (G : Graph V E) (v : V) (W : Set V) : Prop :=
  ∀ w ∈ V(G), w ≠ v → G.VertexInfects v W w

theorem vertexInfectsAll_def (G : Graph V E) (v : V) (W : Set V) :
    G.VertexInfectsAll v W ↔ ∀ w ∈ V(G), w ≠ v → G.VertexInfects v W w := Iff.rfl

private theorem mem_tail_dropLast_iff_of_nodup {α : Type*} {l : List α} (hl : l ≠ [])
    (hnodup : l.Nodup) (x : α) :
    x ∈ l.tail.dropLast ↔ x ∈ l ∧ x ≠ l.head hl ∧ x ≠ l.getLast hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    simp only [List.tail_cons, List.head_cons, List.mem_cons]
    cases t with
    | nil =>
      simp only [List.dropLast_nil, List.not_mem_nil, false_iff, List.getLast_singleton]
      rintro ⟨rfl | hfalse, hne, _⟩; exacts [hne rfl, hfalse]
    | cons b t' =>
      have hne_t : b :: t' ≠ [] := List.cons_ne_nil b t'
      rw [List.getLast_cons hne_t]
      obtain ⟨ha_notMem, ht_nodup⟩ := List.nodup_cons.mp hnodup
      have hsplit := List.dropLast_append_getLast hne_t
      have hlast_notMem : (b :: t').getLast hne_t ∉ (b :: t').dropLast := fun hmem ↦
        (List.nodup_append.mp (hsplit.symm ▸ ht_nodup)).2.2 _ hmem _ (List.mem_singleton_self _) rfl
      refine ⟨fun hx ↦ let hxt := List.dropLast_subset _ hx;
        ⟨Or.inr hxt, fun h ↦ ha_notMem (h ▸ hxt), fun h ↦ hlast_notMem (h ▸ hx)⟩,
        fun ⟨hxa, hne_a, hne_last⟩ ↦ ?_⟩
      have hxt := hxa.resolve_left hne_a
      rw [← hsplit, List.mem_append, List.mem_singleton] at hxt
      exact hxt.resolve_right hne_last

private theorem mem_support_tail_dropLast_iff_of_isPath {G : Graph V E} {u w : V}
    {p : G.Walk u w} (hp : p.IsPath) (x : V) :
    x ∈ p.support.tail.dropLast ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ w := by
  rw [mem_tail_dropLast_iff_of_nodup p.support_ne_nil hp.support_nodup, Walk.head_support,
    Walk.getLast_support]

private theorem vertexInfects_symmDiff_singleton_iff {G : Graph V E} {v : V} {W : Set V}
    {w₀ : V} (hnot : ¬ G.VertexInfects v W w₀) (w : V) :
    G.VertexInfects v (symmDiff W {w₀}) w ↔ G.VertexInfects v W w := by
  classical
  have hpath_iff : ∀ {u : V} (p : G.Walk v u),
      G.IsVertexSubsetPath (symmDiff W {w₀}) p ↔ G.IsVertexSubsetPath W p := fun p ↦
    and_congr_right fun hp ↦ forall_mem_symmDiff_singleton_iff fun hpW hw₀ ↦ by
      have hw₀_supp := ((mem_support_tail_dropLast_iff_of_isPath hp w₀).mp hw₀).1
      let q := p.takeUntil w₀ hw₀_supp; have hqpath := hp.takeUntil hw₀_supp
      refine hnot ⟨q, hqpath, fun z hz ↦ ?_⟩
      have hzq := (mem_support_tail_dropLast_iff_of_isPath hqpath z).mp hz
      have hz_ne_u : z ≠ _ := fun hzu ↦ by
        have hsupp : p.support = q.support.dropLast ++ (p.dropUntil w₀ hw₀_supp).support := by
          conv_lhs => rw [← Walk.takeUntil_append_dropUntil p hw₀_supp]
          exact Walk.support_append_eq_support_dropLast_append q (p.dropUntil w₀ hw₀_supp)
        have hz_dl : z ∈ q.support.dropLast := by
          have hzq1 := hzq.1
          rw [← List.dropLast_append_getLast q.support_ne_nil, List.mem_append,
            List.mem_singleton, Walk.getLast_support] at hzq1
          exact hzq1.resolve_right hzq.2.2
        exact (List.nodup_append.mp (hsupp ▸ hp.support_nodup)).2.2 z hz_dl z
          (hzu ▸ Walk.end_mem_support (p.dropUntil w₀ hw₀_supp)) rfl
      have hz_int := (mem_support_tail_dropLast_iff_of_isPath hp z).mpr
        ⟨Walk.support_takeUntil_subset_support p hw₀_supp hzq.1, hzq.2.1, hz_ne_u⟩
      exact (hpW z hz_int).resolve_right fun h ↦ hzq.2.2 (Set.mem_singleton_iff.mp h)
  simp only [vertexInfects_def, hpath_iff]

/-- **Vertex-Elser theorem** for multigraphs: if `G` has a finite vertex set `V(G)` containing at
least one vertex other than `v`, then the alternating sum of `(-1)^|W|` over all subsets
`W ⊆ V(G) \ {v}` that vertex-infect every vertex in `V(G) \ {v}` from `v` equals `0`. -/
theorem sum_neg_one_pow_vertexInfectsAll {V E : Type*} [DecidableEq V] (G : Graph V E)
    [Fintype V(G)] (v : V) (hV : (V(G).toFinset.erase v).Nonempty)
    [DecidablePred fun W : Finset V ↦ G.VertexInfectsAll v (W : Set V)] :
    ∑ W ∈ (V(G).toFinset.erase v).powerset.filter
      (fun W : Finset V ↦ G.VertexInfectsAll v (W : Set V)), (-1 : ℤ) ^ W.card = 0 := by
  classical
  rw [show (V(G).toFinset.erase v).powerset.filter
      (fun W : Finset V ↦ G.VertexInfectsAll v (W : Set V)) =
      (V(G).toFinset.erase v).powerset.filter
        (fun W : Finset V ↦ ∀ w ∈ V(G).toFinset.erase v, G.VertexInfects v (W : Set V) w) by
    ext W; simp only [Finset.mem_filter, Finset.mem_erase, Set.mem_toFinset, vertexInfectsAll_def]
    exact and_congr_right fun _ ↦ ⟨fun h w hw ↦ h w hw.2 hw.1, fun h w hw hne ↦ h w ⟨hne, hw⟩⟩]
  refine sum_neg_one_pow_eq_zero_of_shade (V(G).toFinset.erase v) hV
    (fun W w ↦ G.VertexInfects v (W : Set V) w) fun W _ w₀ _ hnot w _ ↦ ?_
  rw [show (↑(symmDiff W {w₀}) : Set V) = symmDiff (W : Set V) {w₀} by simp [Finset.coe_symmDiff]]
  exact vertexInfects_symmDiff_singleton_iff hnot w

end Graph

/-! ### SimpleGraph specializations and concrete witnesses -/

namespace SimpleGraph

universe u
variable {V : Type u}

/-- A path `p` in a simple graph `G` is an `F`-path if `p` is a path whose edges lie in `F`. -/
def IsEdgeSubsetPath (G : SimpleGraph V) (F : Set (Sym2 V)) {u w : V} (p : G.Walk u w) : Prop :=
  p.IsPath ∧ ∀ e ∈ p.edges, e ∈ F

theorem isEdgeSubsetPath_def (G : SimpleGraph V) (F : Set (Sym2 V)) {u w : V} (p : G.Walk u w) :
    G.IsEdgeSubsetPath F p ↔ p.IsPath ∧ ∀ e ∈ p.edges, e ∈ F := Iff.rfl

@[simp] theorem isEdgeSubsetPath_nil (G : SimpleGraph V) (F : Set (Sym2 V)) (u : V) :
    G.IsEdgeSubsetPath F (Walk.nil : G.Walk u u) := by simp [isEdgeSubsetPath_def]

/-- An edge subset `F` *edge-infects* `e ∈ G.edgeSet` from `v` if there is an `F`-path from `v`
to an endpoint `u ∈ e`. -/
def EdgeInfects (G : SimpleGraph V) (v : V) (F : Set (Sym2 V)) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∃ u ∈ e, ∃ p : G.Walk v u, G.IsEdgeSubsetPath F p

theorem edgeInfects_def (G : SimpleGraph V) (v : V) (F : Set (Sym2 V)) (e : Sym2 V) :
    G.EdgeInfects v F e ↔ e ∈ G.edgeSet ∧ ∃ u ∈ e, ∃ p : G.Walk v u, G.IsEdgeSubsetPath F p :=
  Iff.rfl

/-- An edge subset `F` *edge-infects all edges* of `G` from `v` if it edge-infects every
`e ∈ G.edgeSet`. -/
def EdgeInfectsAll (G : SimpleGraph V) (v : V) (F : Set (Sym2 V)) : Prop :=
  ∀ e ∈ G.edgeSet, G.EdgeInfects v F e

theorem edgeInfectsAll_def (G : SimpleGraph V) (v : V) (F : Set (Sym2 V)) :
    G.EdgeInfectsAll v F ↔ ∀ e ∈ G.edgeSet, G.EdgeInfects v F e := Iff.rfl

theorem edgeInfects_ofSimpleGraph_iff (G : SimpleGraph V) (v : V) (F : Set (Sym2 V))
    (e : Sym2 V) : (Graph.ofSimpleGraph G).EdgeInfects v F e ↔ G.EdgeInfects v F e := by
  rw [Graph.edgeInfects_def, edgeInfects_def]; change (e ∈ G.edgeSet ∧ _) ↔ _
  refine and_congr_right fun he ↦ ⟨?_, ?_⟩
  · rintro ⟨u, _, ⟨y, hlink⟩, p, hpath, hpedges⟩; rw [Graph.ofSimpleGraph_isLink] at hlink
    exact ⟨u, hlink.1 ▸ Sym2.mem_mk_left u y, p.toSimpleGraph,
      (Graph.Walk.isPath_toSimpleGraph_iff p).mpr hpath,
      by rw [Graph.Walk.edges_toSimpleGraph]; exact hpedges⟩
  · rintro ⟨u, hu, p, hpath, hpedges⟩
    obtain ⟨y, hy⟩ : ∃ y, e = s(u, y) := by
      rcases e with ⟨a, b⟩
      exact (Sym2.mem_iff.mp hu).elim (fun h ↦ ⟨b, h ▸ rfl⟩) (fun h ↦ ⟨a, h ▸ Sym2.eq_swap⟩)
    exact ⟨u, Set.mem_univ u, ⟨y, (Graph.ofSimpleGraph_isLink G e u y).mpr ⟨hy, he⟩⟩, p.toGraph,
      (SimpleGraph.Walk.isPath_toGraph_iff p).mpr hpath,
      by rw [Graph.isEdgeSubsetWalk_def, SimpleGraph.Walk.edges_toGraph]; exact hpedges⟩

theorem edgeInfectsAll_ofSimpleGraph_iff (G : SimpleGraph V) (v : V) (F : Set (Sym2 V)) :
    (Graph.ofSimpleGraph G).EdgeInfectsAll v F ↔ G.EdgeInfectsAll v F := by
  simp only [Graph.edgeInfectsAll_def, edgeInfectsAll_def, edgeInfects_ofSimpleGraph_iff]; rfl

/-- **Elser's theorem** for simple graphs: if `G` has a finite, nonempty edge set and `v` is a
vertex, then the alternating sum of `(-1)^|F|` over all subsets `F ⊆ G.edgeFinset` that
edge-infect every edge of `G` from `v` equals `0`. -/
theorem sum_neg_one_pow_edgeInfectsAll {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (v : V) (hE : G.edgeSet.Nonempty)
    [DecidablePred fun F : Finset (Sym2 V) ↦ G.EdgeInfectsAll v (F : Set (Sym2 V))] :
    ∑ F ∈ G.edgeFinset.powerset.filter
      (fun F : Finset (Sym2 V) ↦ G.EdgeInfectsAll v (F : Set (Sym2 V))),
      (-1 : ℤ) ^ F.card = 0 := by
  classical
  let _ : Fintype (Graph.ofSimpleGraph G).edgeSet := ‹Fintype G.edgeSet›
  rw [show G.edgeFinset.powerset.filter
      (fun F : Finset (Sym2 V) ↦ G.EdgeInfectsAll v (F : Set (Sym2 V))) =
      (Graph.ofSimpleGraph G).edgeSet.toFinset.powerset.filter
        (fun F : Finset (Sym2 V) ↦ (Graph.ofSimpleGraph G).EdgeInfectsAll v (F : Set (Sym2 V))) by
    ext F; simp [edgeInfectsAll_ofSimpleGraph_iff, SimpleGraph.edgeFinset]]
  exact Graph.sum_neg_one_pow_edgeInfectsAll (Graph.ofSimpleGraph G) v hE

/-- A path `p` in a simple graph `G` is a `W`-vertex-path if `p` is a path whose intermediate
vertices all belong to `W`. -/
def IsVertexSubsetPath (G : SimpleGraph V) (W : Set V) {u w : V} (p : G.Walk u w) : Prop :=
  p.IsPath ∧ ∀ x ∈ p.support.tail.dropLast, x ∈ W

theorem isVertexSubsetPath_def (G : SimpleGraph V) (W : Set V) {u w : V} (p : G.Walk u w) :
    G.IsVertexSubsetPath W p ↔ p.IsPath ∧ ∀ x ∈ p.support.tail.dropLast, x ∈ W := Iff.rfl

@[simp] theorem isVertexSubsetPath_nil (G : SimpleGraph V) (W : Set V) (u : V) :
    G.IsVertexSubsetPath W (Walk.nil : G.Walk u u) := by simp [isVertexSubsetPath_def]

/-- A vertex subset `W` *vertex-infects* `w` from `v` in `G` if there is a `W`-vertex-path from
`v` to `w`. -/
def VertexInfects (G : SimpleGraph V) (v : V) (W : Set V) (w : V) : Prop :=
  ∃ p : G.Walk v w, G.IsVertexSubsetPath W p

theorem vertexInfects_def (G : SimpleGraph V) (v : V) (W : Set V) (w : V) :
    G.VertexInfects v W w ↔ ∃ p : G.Walk v w, G.IsVertexSubsetPath W p := Iff.rfl

@[simp] theorem vertexInfects_self (G : SimpleGraph V) (v : V) (W : Set V) :
    G.VertexInfects v W v := ⟨Walk.nil, isVertexSubsetPath_nil G W v⟩

/-- A vertex subset `W` *vertex-infects all vertices* of `G` other than `v` if every `w ≠ v` is
vertex-infected by `W` from `v`. -/
def VertexInfectsAll (G : SimpleGraph V) (v : V) (W : Set V) : Prop :=
  ∀ w : V, w ≠ v → G.VertexInfects v W w

theorem vertexInfectsAll_def (G : SimpleGraph V) (v : V) (W : Set V) :
    G.VertexInfectsAll v W ↔ ∀ w : V, w ≠ v → G.VertexInfects v W w := Iff.rfl

theorem vertexInfects_ofSimpleGraph_iff (G : SimpleGraph V) (v : V) (W : Set V) (w : V) :
    (Graph.ofSimpleGraph G).VertexInfects v W w ↔ G.VertexInfects v W w := by
  rw [Graph.vertexInfects_def, vertexInfects_def]; refine ⟨?_, ?_⟩
  · rintro ⟨p, hpath, hpW⟩
    exact ⟨p.toSimpleGraph, (Graph.Walk.isPath_toSimpleGraph_iff p).mpr hpath,
      by rw [Graph.Walk.support_toSimpleGraph]; exact hpW⟩
  · rintro ⟨p, hpath, hpW⟩
    exact ⟨p.toGraph, (SimpleGraph.Walk.isPath_toGraph_iff p).mpr hpath,
      by rw [Graph.isVertexSubsetWalk_def, SimpleGraph.Walk.support_toGraph]; exact hpW⟩

theorem vertexInfectsAll_ofSimpleGraph_iff (G : SimpleGraph V) (v : V) (W : Set V) :
    (Graph.ofSimpleGraph G).VertexInfectsAll v W ↔ G.VertexInfectsAll v W := by
  simp only [Graph.vertexInfectsAll_def, vertexInfectsAll_def, vertexInfects_ofSimpleGraph_iff]
  change (∀ w ∈ (Set.univ : Set V), _) ↔ _; simp

/-- **Vertex-Elser theorem** for simple graphs: if `V` is finite with `2 ≤ Fintype.card V` and
`v : V`, then the alternating sum of `(-1)^|W|` over all subsets `W ⊆ Finset.univ.erase v` that
vertex-infect every `w ≠ v` from `v` equals `0`. -/
theorem sum_neg_one_pow_vertexInfectsAll {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (hV : 2 ≤ Fintype.card V)
    [DecidablePred fun W : Finset V ↦ G.VertexInfectsAll v (W : Set V)] :
    ∑ W ∈ (Finset.univ.erase v).powerset.filter
      (fun W : Finset V ↦ G.VertexInfectsAll v (W : Set V)), (-1 : ℤ) ^ W.card = 0 := by
  classical
  let _ : Fintype (Graph.ofSimpleGraph G).vertexSet := Set.fintypeUniv
  have hVne : ((Graph.ofSimpleGraph G).vertexSet.toFinset.erase v).Nonempty := by
    rw [show (Graph.ofSimpleGraph G).vertexSet.toFinset = Finset.univ by ext x; simp]
    exact Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega)
  rw [show (Finset.univ.erase v).powerset.filter
      (fun W : Finset V ↦ G.VertexInfectsAll v (W : Set V)) =
      ((Graph.ofSimpleGraph G).vertexSet.toFinset.erase v).powerset.filter
        (fun W : Finset V ↦ (Graph.ofSimpleGraph G).VertexInfectsAll v (W : Set V)) by
    ext W; simp [vertexInfectsAll_ofSimpleGraph_iff]]
  exact Graph.sum_neg_one_pow_vertexInfectsAll (Graph.ofSimpleGraph G) v hVne

/-! ### Concrete witnesses and sharpness on the 4-cycle -/

/-- Non-vacuity witness: Elser's edge-infection alternating sum vanishes on the 4-cycle `C_4`. -/
theorem sum_neg_one_pow_edgeInfectsAll_cycleGraph_four :
    ∑ F ∈ @Finset.filter _ (fun F : Finset (Sym2 (Fin 4)) ↦
        (cycleGraph 4).EdgeInfectsAll (0 : Fin 4) (F : Set (Sym2 (Fin 4))))
        (Classical.decPred _) (cycleGraph 4).edgeFinset.powerset,
      (-1 : ℤ) ^ F.card = 0 :=
  @sum_neg_one_pow_edgeInfectsAll (Fin 4) (cycleGraph 4) _ 0 ⟨s(0, 1), by decide⟩
    (Classical.decPred _)

/-- Non-vacuity witness: the vertex-Elser alternating sum vanishes on the 4-cycle `C_4`. -/
theorem sum_neg_one_pow_vertexInfectsAll_cycleGraph_four :
    ∑ W ∈ @Finset.filter _
        (fun W : Finset (Fin 4) ↦ (cycleGraph 4).VertexInfectsAll (0 : Fin 4) (W : Set (Fin 4)))
        (Classical.decPred _) (Finset.univ.erase (0 : Fin 4)).powerset,
      (-1 : ℤ) ^ W.card = 0 :=
  @sum_neg_one_pow_vertexInfectsAll (Fin 4) _ _ (cycleGraph 4) 0 (by decide) (Classical.decPred _)

private theorem cycleGraph_four_edgeFinset_eq :
    (cycleGraph 4).edgeFinset =
      ({s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
  ext e; rcases e with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private theorem cycleGraph_four_not_reachesAll_of_cut {F : Finset (Sym2 (Fin 4))}
    (A : Finset (Fin 4)) (h0 : (0 : Fin 4) ∈ A) (w₀ : Fin 4) (hw₀ : w₀ ∉ A)
    {e₁ e₂ : Sym2 (Fin 4)} (he₁ : e₁ ∉ F) (he₂ : e₂ ∉ F)
    (hcut : ∀ x y : Fin 4, (cycleGraph 4).Adj x y → x ∈ A → y ∉ A →
      s(x, y) = e₁ ∨ s(x, y) = e₂) :
    ¬ (∀ w : Fin 4, ∃ p : (cycleGraph 4).Walk 0 w,
      (cycleGraph 4).IsEdgeSubsetPath (F : Set (Sym2 (Fin 4))) p) := by
  intro hreach; rcases hreach w₀ with ⟨p, _, hpF⟩
  have hwalk : ∀ {x y : Fin 4} (q : (cycleGraph 4).Walk x y),
      (∀ e ∈ q.edges, e ∈ F) → x ∈ A → y ∈ A := by
    intro x y q; induction q with
    | nil => exact fun _ hx ↦ hx
    | cons hadj r ih =>
      intro hq hx
      refine ih (fun e he ↦ hq e (List.mem_cons_of_mem _ he)) (by_contra fun hy ↦ ?_)
      have hmem := hq _ List.mem_cons_self
      exact (hcut _ _ hadj hx hy).elim (fun h ↦ he₁ (h ▸ hmem)) (fun h ↦ he₂ (h ▸ hmem))
  exact hw₀ (hwalk p hpF h0)

private theorem cycleGraph_four_reachesAll_iff (F : Finset (Sym2 (Fin 4)))
    (hF : F ⊆ (cycleGraph 4).edgeFinset) :
    (∀ w : Fin 4, ∃ p : (cycleGraph 4).Walk 0 w,
      (cycleGraph 4).IsEdgeSubsetPath (F : Set (Sym2 (Fin 4))) p) ↔ 3 ≤ F.card := by
  have ⟨h01, h12, h23, h03⟩ : (cycleGraph 4).Adj (0 : Fin 4) 1 ∧ (cycleGraph 4).Adj 1 2 ∧
      (cycleGraph 4).Adj 2 3 ∧ (cycleGraph 4).Adj 0 3 := by decide
  rw [cycleGraph_four_edgeFinset_eq] at hF
  have hcard : F.card =
      (if s((0 : Fin 4), 1) ∈ F then 1 else 0) + (if s(1, 2) ∈ F then 1 else 0) +
      (if s(2, 3) ∈ F then 1 else 0) + (if s(0, 3) ∈ F then 1 else 0) := by
    rw [show F.card = ∑ e ∈ ({s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(0, 3)} :
        Finset (Sym2 (Fin 4))), if e ∈ F then 1 else 0 by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hF, Finset.sum_const, smul_eq_mul, mul_one],
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  refine ⟨fun hreach ↦ by_contra fun hlt ↦ ?_, fun hge w ↦ ?_⟩
  · let cut := @cycleGraph_four_not_reachesAll_of_cut F
    by_cases h1 : s((0 : Fin 4), 1) ∈ F <;> by_cases h2 : s(1, 2) ∈ F <;>
    by_cases h3 : s(2, 3) ∈ F <;> by_cases h4 : s(0, 3) ∈ F <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] at hcard
    all_goals first
      | omega
      | exact cut {0} (by decide) 1 (by decide) h1 h4 (by decide) hreach
      | exact cut {0, 2, 3} (by decide) 1 (by decide) h1 h2 (by decide) hreach
      | exact cut {0, 1, 3} (by decide) 2 (by decide) h2 h3 (by decide) hreach
      | exact cut {0, 1, 2} (by decide) 3 (by decide) h3 h4 (by decide) hreach
      | exact cut {0, 3} (by decide) 1 (by decide) h1 h3 (by decide) hreach
      | exact cut {0, 1} (by decide) 2 (by decide) h2 h4 (by decide) hreach
  · by_cases h1 : s((0 : Fin 4), 1) ∈ F <;> by_cases h2 : s(1, 2) ∈ F <;>
    by_cases h3 : s(2, 3) ∈ F <;> by_cases h4 : s(0, 3) ∈ F <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] at hcard <;> try omega
    all_goals fin_cases w
    all_goals first
      | exact ⟨Walk.nil, isEdgeSubsetPath_nil _ _ _⟩
      | (refine ⟨.cons h01 .nil, ?_⟩; simp [isEdgeSubsetPath_def, Walk.isPath_def, h1]; done)
      | (refine ⟨.cons h01 (.cons h12 .nil), ?_⟩
         simp [isEdgeSubsetPath_def, Walk.isPath_def, h1, h2]; done)
      | (refine ⟨.cons h01 (.cons h12 (.cons h23 .nil)), ?_⟩
         simp [isEdgeSubsetPath_def, Walk.isPath_def, h1, h2, h3]; done)
      | (refine ⟨.cons h03 .nil, ?_⟩; simp [isEdgeSubsetPath_def, Walk.isPath_def, h4])
      | (refine ⟨.cons h03 (.cons h23.symm .nil), ?_⟩;
          simp [isEdgeSubsetPath_def, Walk.isPath_def, Sym2.eq_swap, h4, h3])
      | (refine ⟨.cons h03 (.cons h23.symm (.cons h12.symm .nil)), ?_⟩;
          simp [isEdgeSubsetPath_def, Walk.isPath_def, Sym2.eq_swap, h4, h3, h2])

/-- Sharpness counterexample on `C_4`: replacing edge-infection of all edges by reachability of all
vertices via `F`-paths yields a nonzero alternating sum `-3`. -/
theorem sum_neg_one_pow_edgeReachAll_cycleGraph_four :
    ∑ F ∈ @Finset.filter _
        (fun F : Finset (Sym2 (Fin 4)) ↦ ∀ w : Fin 4, ∃ p : (cycleGraph 4).Walk 0 w,
          (cycleGraph 4).IsEdgeSubsetPath (F : Set (Sym2 (Fin 4))) p)
        (Classical.decPred _) (cycleGraph 4).edgeFinset.powerset,
      (-1 : ℤ) ^ F.card = -3 := by
  rw [show @Finset.filter _
      (fun F : Finset (Sym2 (Fin 4)) ↦ ∀ w : Fin 4, ∃ p : (cycleGraph 4).Walk 0 w,
        (cycleGraph 4).IsEdgeSubsetPath (F : Set (Sym2 (Fin 4))) p)
      (Classical.decPred _) (cycleGraph 4).edgeFinset.powerset =
      (cycleGraph 4).edgeFinset.powerset.filter (fun F ↦ 3 ≤ F.card) by
    ext F; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact and_congr_right (cycleGraph_four_reachesAll_iff F),
    cycleGraph_four_edgeFinset_eq]; decide

end SimpleGraph

end
