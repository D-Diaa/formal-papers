/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian

/-!
# Cut-Edge Contraction and Three-Way Cut-Vertex Graft Transformations

This module develops two spectral grafting operations for
`SimpleGraph.distSignlessLapSpectralRadius` (`ρ_Q`):

1. **Cut-edge `C`-transformation** (`SimpleGraph.cutEdgeCTransform`): move every neighbor `w ≠ u` of
   `v` onto `u` while keeping `uv`. When `s(u, v)` is a bridge of a connected graph `G`, `v` becomes
   a leaf adjacent only to `u`, connectivity and tree structure are preserved, and
   `ρ_Q(G.cutEdgeCTransform u v) < ρ_Q(G)` when `v` is not a leaf and `u` has a leaf neighbor `z`.
2. **Three-way cut-vertex grafting** (`SimpleGraph.IsCutVertexDecomp`,
   `SimpleGraph.cutVertexGraft`):
   for `G` decomposed at `v₀` into nonempty pairwise disjoint branches `V₁, V₂, V₃` with no
   cross-edges, moving `V₃` from `v₀` to `u ∈ V₂` preserves connectivity and tree structure, and
   strictly increases `ρ_Q` whenever the Perron quadratic sum over `V₃ × insert v₀ V₁` dominates
   that over `V₃ × insert v₀ V₂` (hence for at least one of any `u₁ ∈ V₁`, `u₂ ∈ V₂`).

## Main declarations

- **Cut-edge `C`-transformation (`SimpleGraph`)**: `walk_mem_support_of_cut_boundary`,
  `cutEdgeCTransform`, `cutEdgeCTransform_def`,
  `cutEdgeCTransform_adj`, `cutEdgeCTransform_self`, `cutEdgeCTransform_adj_right_iff`,
  `isLeaf_cutEdgeCTransform`, `Connected.cutEdgeCTransform`, `IsTree.cutEdgeCTransform`,
  `Connected.dist_cutEdgeCTransform_of_mem_left`, `Connected.dist_cutEdgeCTransform_of_mem_right`,
  `Connected.dist_cutEdgeCTransform_left_right_add_one`,
  `Connected.dist_cutEdgeCTransform_right_self`, `Connected.dist_cutEdgeCTransform_left_self`,
  `Connected.distSignlessLapSpectralRadius_cutEdgeCTransform_lt`,
  `IsTree.distSignlessLapSpectralRadius_cutEdgeCTransform_lt`.
- **Three-way cut-vertex graft (`SimpleGraph`)**: `IsCutVertexDecomp`, `isCutVertexDecomp_def`,
  `isCutVertexDecomp_iff`, `IsCutVertexDecomp.symm`, `cutVertexGraft`, `cutVertexGraft_def`,
  `cutVertexGraft_adj`, `cutVertexGraft_self`, `IsCutVertexDecomp.connected_cutVertexGraft`,
  `IsTree.cutVertexGraft`, `IsCutVertexDecomp.dist_cutVertexGraft_of_notMem`,
  `IsCutVertexDecomp.dist_cutVertexGraft_of_mem_third`,
  `IsCutVertexDecomp.dist_cutVertexGraft_third_first`,
  `IsCutVertexDecomp.dist_cutVertexGraft_third_second_ge`,
  `IsCutVertexDecomp.distSignlessLapSpectralRadius_lt_cutVertexGraft`,
  `IsCutVertexDecomp.distSignlessLapSpectralRadius_lt_cutVertexGraft_or`.
- **Concrete `[Nontrivial]` witnesses**:
  `distSignlessLapSpectralRadius_cutEdgeCTransform_pathGraph_four_lt`,
  `not_distSignlessLapSpectralRadius_cutEdgeCTransform_pathGraph_three_lt`,
  `exists_isCutVertexDecomp_fin_four`, `not_isCutVertexDecomp_completeGraph_fin_four`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 0. General Walk-Contraction, Separation, and Rewiring Helpers -/

section Helpers

variable {V : Type*}

private lemma exists_walk_map_le {G H : SimpleGraph V} (f : V → V)
    (hstep : ∀ x y : V, G.Adj x y → H.Adj (f x) (f y) ∨ f x = f y)
    {a b : V} (p : G.Walk a b) :
    ∃ q : H.Walk (f a) (f b), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, le_rfl⟩
  | @cons x y z hxy _ ih =>
    obtain ⟨q, hq⟩ := ih
    rcases hstep x y hxy with h | h
    · exact ⟨Walk.cons h q, by simp [hq]⟩
    · rw [h]; exact ⟨q, Nat.le_succ_of_le hq⟩

private lemma dist_map_le_of_step {G H : SimpleGraph V} (f : V → V)
    (hstep : ∀ x y : V, G.Adj x y → H.Adj (f x) (f y) ∨ f x = f y)
    {a b : V} (hab : G.Reachable a b) :
    H.dist (f a) (f b) ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := hab.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := exists_walk_map_le f hstep p
  exact (H.dist_le q).trans (hq.trans hp.le)

/-- Any walk between a vertex in `S` and a vertex outside `S` must pass through the cut vertex `c`
whenever every edge crossing the boundary of `S` is incident to `c`. -/
theorem walk_mem_support_of_cut_boundary {G : SimpleGraph V} (S : Set V) (c : V)
    (hcut : ∀ x y : V, G.Adj x y → x ∈ S → y ∉ S → x = c ∨ y = c)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) (p : G.Walk a b) :
    c ∈ p.support := by
  induction p with
  | nil => exact absurd ha hb
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · exact List.mem_cons_of_mem x (ih hy hb)
    · rcases hcut x y hxy ha hy with rfl | rfl
      exacts [List.mem_cons_self, List.mem_cons_of_mem x (Walk.start_mem_support q)]

private lemma dist_eq_add_of_cut_boundary {G : SimpleGraph V} (hG : G.Connected)
    (S : Set V) (c : V) (hcut : ∀ x y : V, G.Adj x y → x ∈ S → y ∉ S → x = c ∨ y = c)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    G.dist a b = G.dist a c + G.dist c b := by
  classical
  refine le_antisymm hG.dist_triangle ?_
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  have hc : c ∈ p.support := walk_mem_support_of_cut_boundary S c hcut ha hb p
  have h1 : G.dist a c ≤ (p.takeUntil c hc).length := G.dist_le _
  have h2 : G.dist c b ≤ (p.dropUntil c hc).length := G.dist_le _
  have hlen : (p.takeUntil c hc).length + (p.dropUntil c hc).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec]
  omega

private lemma dist_of_unique_neighbor {G : SimpleGraph V} (hG : G.Connected) {u v b : V}
    (huniq : ∀ x, G.Adj v x ↔ x = u) (hbv : b ≠ v) :
    G.dist v b = 1 + G.dist u b := by
  have hcut : ∀ x y : V, G.Adj x y → x ∈ ({v} : Set V) → y ∉ ({v} : Set V) → x = u ∨ y = u :=
    fun _ y hxy hx _ ↦ Or.inr ((huniq y).mp (Set.mem_singleton_iff.mp hx ▸ hxy))
  rw [dist_eq_add_of_cut_boundary hG {v} u hcut (Set.mem_singleton v)
    (by simpa [Set.mem_singleton_iff] using hbv), dist_eq_one_iff_adj.mpr ((huniq u).mpr rfl)]

private lemma sum_univ_bipartition_symm [Fintype V] [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) (huniv : (Finset.univ : Finset V) = A ∪ B) {f : V → V → ℝ}
    (hsymm : ∀ p q, f p q = f q p) (hAA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ a₂ = 0)
    (hBB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, f b₁ b₂ = 0) :
    (∑ p : V, ∑ q : V, f p q) = 2 * ∑ a ∈ A, ∑ b ∈ B, f a b := by
  have hsplit : ∀ g : V → ℝ, ∑ w : V, g w = (∑ a ∈ A, g a) + ∑ b ∈ B, g b := fun g ↦ by
    rw [huniv, Finset.sum_union hdisj]
  have hrowA : ∀ a ∈ A, ∑ q : V, f a q = ∑ b ∈ B, f a b := fun a ha ↦ by
    rw [hsplit (f a), Finset.sum_eq_zero (hAA a ha), zero_add]
  have hrowB : ∀ b ∈ B, ∑ q : V, f b q = ∑ a ∈ A, f a b := fun b hb ↦ by
    rw [hsplit (f b), Finset.sum_eq_zero (hBB b hb), add_zero]
    exact Finset.sum_congr rfl fun a _ ↦ hsymm b a
  rw [hsplit (fun p ↦ ∑ q : V, f p q), Finset.sum_congr rfl hrowA,
    Finset.sum_congr rfl hrowB, Finset.sum_comm (s := B) (t := A), two_mul]

/-- The *cut-vertex graft* of a simple graph `G` moving a subset `S : Set V` from attachment vertex
`v₀` to target vertex `u`: edges `{v₀, w}` with `w ∈ S` are replaced by `{u, w}` while all other
edges are preserved. When `u = v₀`, this agrees with `G`. -/
def cutVertexGraft (G : SimpleGraph V) (v₀ u : V) (S : Set V) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((G.Adj a b ∧ ¬ (a = v₀ ∧ b ∈ S) ∧ ¬ (b = v₀ ∧ a ∈ S)) ∨
     (a = u ∧ b ∈ S ∧ G.Adj v₀ b) ∨ (b = u ∧ a ∈ S ∧ G.Adj v₀ a))
  symm := ⟨fun _ _ ⟨hab, h⟩ ↦ by
    rcases h with ⟨hG, h1, h2⟩ | h | h
    exacts [⟨hab.symm, Or.inl ⟨hG.symm, h2, h1⟩⟩, ⟨hab.symm, Or.inr (Or.inr h)⟩,
      ⟨hab.symm, Or.inr (Or.inl h)⟩]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem cutVertexGraft_def (G : SimpleGraph V) (v₀ u : V) (S : Set V) (a b : V) :
    (G.cutVertexGraft v₀ u S).Adj a b ↔ a ≠ b ∧
      ((G.Adj a b ∧ ¬ (a = v₀ ∧ b ∈ S) ∧ ¬ (b = v₀ ∧ a ∈ S)) ∨
       (a = u ∧ b ∈ S ∧ G.Adj v₀ b) ∨ (b = u ∧ a ∈ S ∧ G.Adj v₀ a)) := Iff.rfl

@[simp, grind =] theorem cutVertexGraft_adj (G : SimpleGraph V) (v₀ u : V) (S : Set V) (a b : V) :
    (G.cutVertexGraft v₀ u S).Adj a b ↔ a ≠ b ∧
      ((G.Adj a b ∧ ¬ (a = v₀ ∧ b ∈ S) ∧ ¬ (b = v₀ ∧ a ∈ S)) ∨
       (a = u ∧ b ∈ S ∧ G.Adj v₀ b) ∨ (b = u ∧ a ∈ S ∧ G.Adj v₀ a)) := Iff.rfl

/-- Grafting `S` from `v₀` to `v₀` leaves `G` unchanged. -/
@[simp] theorem cutVertexGraft_self (G : SimpleGraph V) (v₀ : V) (S : Set V) :
    G.cutVertexGraft v₀ v₀ S = G := by
  ext a b; rw [cutVertexGraft_adj]
  refine ⟨fun ⟨_, h⟩ ↦ by
    rcases h with ⟨h, _, _⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩; exacts [h, h, h.symm],
    fun hab ↦ ⟨G.ne_of_adj hab, ?_⟩⟩
  by_cases h1 : a = v₀ ∧ b ∈ S
  · exact Or.inr (Or.inl ⟨h1.1, h1.2, h1.1 ▸ hab⟩)
  · by_cases h2 : b = v₀ ∧ a ∈ S
    · exact Or.inr (Or.inr ⟨h2.1, h2.2, h2.1 ▸ hab.symm⟩)
    · exact Or.inl ⟨hab, h1, h2⟩

private lemma rewire_step_out {G : SimpleGraph V} {v₀ u : V} {S : Set V} [DecidablePred (· ∈ S)]
    (hcut : ∀ a ∉ S, a ≠ v₀ → ∀ b ∈ S, ¬ G.Adj a b) {x y : V} (hxy : G.Adj x y) :
    (G.cutVertexGraft v₀ u S).Adj (if x ∈ S then v₀ else x) (if y ∈ S then v₀ else y) ∨
      (if x ∈ S then v₀ else x) = (if y ∈ S then v₀ else y) := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp [hx, hy]
  · by_cases hyv : y = v₀
    · simp [hx, hyv]
    · exact absurd hxy.symm (hcut y hy hyv x hx)
  · by_cases hxv : x = v₀
    · simp [hy, hxv]
    · exact absurd hxy (hcut x hx hxv y hy)
  · simp only [hx, hy, ↓reduceIte]
    exact Or.inl ⟨G.ne_of_adj hxy, Or.inl ⟨hxy, fun h ↦ hy h.2, fun h ↦ hx h.2⟩⟩

private lemma rewire_step_out_back {G : SimpleGraph V} {v₀ u : V} {S : Set V}
    [DecidablePred (· ∈ S)] (hcut : ∀ a ∉ S, a ≠ v₀ → ∀ b ∈ S, ¬ G.Adj a b) {x y : V}
    (hxy : (G.cutVertexGraft v₀ u S).Adj x y) :
    G.Adj (if x ∈ S then u else x) (if y ∈ S then u else y) ∨
      (if x ∈ S then u else x) = (if y ∈ S then u else y) := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp [hx, hy]
  · rcases (cutVertexGraft_adj G v₀ u S x y).mp hxy with
        ⟨_, ⟨hG, _, h2⟩ | ⟨rfl, hy', _⟩ | ⟨rfl, _, _⟩⟩
    · by_cases hyv : y = v₀
      · exact absurd ⟨hyv, hx⟩ h2
      · exact absurd hG.symm (hcut y hy hyv x hx)
    · exact absurd hy' hy
    · simp [hx]
  · rcases (cutVertexGraft_adj G v₀ u S x y).mp hxy with
        ⟨_, ⟨hG, h1, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, hx', _⟩⟩
    · by_cases hxv : x = v₀
      · exact absurd ⟨hxv, hy⟩ h1
      · exact absurd hG (hcut x hx hxv y hy)
    · simp [hy]
    · exact absurd hx' hx
  · simp only [hx, hy, ↓reduceIte]
    rcases (cutVertexGraft_adj G v₀ u S x y).mp hxy with
        ⟨_, ⟨hG, _, _⟩ | ⟨_, hy', _⟩ | ⟨_, hx', _⟩⟩
    exacts [Or.inl hG, absurd hy' hy, absurd hx' hx]

private lemma rewire_step_in {G : SimpleGraph V} {v₀ u : V} {S : Set V} [DecidablePred (· ∈ S)]
    (hv₀ : v₀ ∉ S) (hu : u ∉ S) (hcut : ∀ a ∉ S, a ≠ v₀ → ∀ b ∈ S, ¬ G.Adj a b) {x y : V}
    (hxy : G.Adj x y) :
    (G.cutVertexGraft v₀ u S).Adj (if x ∈ S then x else u) (if y ∈ S then y else u) ∨
      (if x ∈ S then x else u) = (if y ∈ S then y else u) := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [hx, hy, ↓reduceIte]
    exact Or.inl ⟨G.ne_of_adj hxy, Or.inl ⟨hxy, fun h ↦ hv₀ (h.1 ▸ hx), fun h ↦ hv₀ (h.1 ▸ hy)⟩⟩
  · simp only [hx, hy, ↓reduceIte]
    by_cases hyv : y = v₀
    · rw [hyv] at hxy; exact Or.inl ⟨fun h ↦ hu (h ▸ hx), Or.inr (Or.inr ⟨rfl, hx, hxy.symm⟩)⟩
    · exact absurd hxy.symm (hcut y hy hyv x hx)
  · simp only [hx, hy, ↓reduceIte]
    by_cases hxv : x = v₀
    · rw [hxv] at hxy; exact Or.inl ⟨fun h ↦ hu (h ▸ hy), Or.inr (Or.inl ⟨rfl, hy, hxy⟩)⟩
    · exact absurd hxy (hcut x hx hxv y hy)
  · simp [hx, hy]

private lemma rewire_step_in_back {G : SimpleGraph V} {v₀ u : V} {S : Set V}
    [DecidablePred (· ∈ S)] (hu : u ∉ S) (hcut : ∀ a ∉ S, a ≠ v₀ → ∀ b ∈ S, ¬ G.Adj a b)
    {x y : V} (hxy : (G.cutVertexGraft v₀ u S).Adj x y) :
    G.Adj (if x ∈ S then x else v₀) (if y ∈ S then y else v₀) ∨
      (if x ∈ S then x else v₀) = (if y ∈ S then y else v₀) := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [hx, hy, ↓reduceIte]
    rcases (cutVertexGraft_adj G v₀ u S x y).mp hxy with ⟨_, ⟨hG, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩⟩
    exacts [Or.inl hG, absurd hx hu, absurd hy hu]
  · simp only [hx, hy, ↓reduceIte]
    rcases (cutVertexGraft_adj G v₀ u S x y).mp hxy with
        ⟨_, ⟨hG, _, h2⟩ | ⟨rfl, hy', _⟩ | ⟨rfl, _, hva⟩⟩
    · by_cases hyv : y = v₀
      · exact absurd ⟨hyv, hx⟩ h2
      · exact absurd hG.symm (hcut y hy hyv x hx)
    · exact absurd hy' hy
    · exact Or.inl hva.symm
  · simp only [hx, hy, ↓reduceIte]
    rcases (cutVertexGraft_adj G v₀ u S x y).mp hxy with
        ⟨_, ⟨hG, h1, _⟩ | ⟨rfl, _, hvb⟩ | ⟨rfl, hx', _⟩⟩
    · by_cases hxv : x = v₀
      · exact absurd ⟨hxv, hy⟩ h1
      · exact absurd hG (hcut x hx hxv y hy)
    · exact Or.inl hvb
    · exact absurd hx' hx
  · simp [hx, hy]

private lemma connected_cutVertexGraft_of_cut {G : SimpleGraph V} (hG : G.Connected) {v₀ u : V}
    {S : Set V} (hv₀ : v₀ ∉ S) (hu : u ∉ S) (hcut : ∀ a ∉ S, a ≠ v₀ → ∀ b ∈ S, ¬ G.Adj a b) :
    (G.cutVertexGraft v₀ u S).Connected := by
  classical
  have hreach_out : ∀ a b, a ∉ S → b ∉ S → (G.cutVertexGraft v₀ u S).Reachable a b :=
    fun a b ha hb ↦ by
      obtain ⟨p⟩ := hG.preconnected a b
      obtain ⟨q, _⟩ := exists_walk_map_le (fun z ↦ if z ∈ S then v₀ else z)
        (fun _ _ hxy ↦ rewire_step_out hcut hxy) p
      simpa only [ha, hb, ↓reduceIte] using q.reachable
  have hreach_in : ∀ a ∈ S, (G.cutVertexGraft v₀ u S).Reachable u a := fun a ha ↦ by
    obtain ⟨p⟩ := hG.preconnected v₀ a
    obtain ⟨q, _⟩ := exists_walk_map_le (fun z ↦ if z ∈ S then z else u)
      (fun _ _ hxy ↦ rewire_step_in hv₀ hu hcut hxy) p
    simpa only [hv₀, ha, ↓reduceIte] using q.reachable
  have : Nonempty V := hG.nonempty
  refine ⟨fun a b ↦ ?_⟩
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact (hreach_in a ha).symm.trans (hreach_in b hb)
  · exact (hreach_in a ha).symm.trans (hreach_out u b hu hb)
  · exact (hreach_out a u ha hu).trans (hreach_in b hb)
  · exact hreach_out a b ha hb

private lemma dist_cutVertexGraft_of_notMem_of_cut {G : SimpleGraph V} (hG : G.Connected)
    {v₀ u : V} {S : Set V} (hv₀ : v₀ ∉ S) (hu : u ∉ S)
    (hcut : ∀ a ∉ S, a ≠ v₀ → ∀ b ∈ S, ¬ G.Adj a b) {a b : V} (ha : a ∉ S) (hb : b ∉ S) :
    (G.cutVertexGraft v₀ u S).dist a b = G.dist a b := by
  classical
  have hle₁ := dist_map_le_of_step (H := G.cutVertexGraft v₀ u S)
    (fun z ↦ if z ∈ S then v₀ else z) (fun _ _ hxy ↦ rewire_step_out hcut hxy) (hG.preconnected a b)
  have hle₂ := dist_map_le_of_step (H := G)
    (fun z ↦ if z ∈ S then u else z) (fun _ _ hxy ↦ rewire_step_out_back hcut hxy)
    ((connected_cutVertexGraft_of_cut hG hv₀ hu hcut).preconnected a b)
  simp only [ha, hb, ↓reduceIte] at hle₁ hle₂
  exact le_antisymm hle₁ hle₂

private lemma dist_cutVertexGraft_in_of_cut {G : SimpleGraph V} (hG : G.Connected)
    {v₀ u : V} {S : Set V} [DecidablePred (· ∈ S)] (hv₀ : v₀ ∉ S) (hu : u ∉ S)
    (hcut : ∀ a ∉ S, a ≠ v₀ → ∀ b ∈ S, ¬ G.Adj a b)
    {x₁ x₂ : V} (hx₁ : x₁ = v₀ ∨ x₁ ∈ S) (hx₂ : x₂ = v₀ ∨ x₂ ∈ S) :
    (G.cutVertexGraft v₀ u S).dist (if x₁ ∈ S then x₁ else u) (if x₂ ∈ S then x₂ else u) =
      G.dist x₁ x₂ := by
  have hG' := connected_cutVertexGraft_of_cut hG hv₀ hu hcut
  have hle₁ : (G.cutVertexGraft v₀ u S).dist
      (if x₁ ∈ S then x₁ else u) (if x₂ ∈ S then x₂ else u) ≤ G.dist x₁ x₂ :=
    dist_map_le_of_step (fun z ↦ if z ∈ S then z else u)
      (fun _ _ hxy ↦ rewire_step_in hv₀ hu hcut hxy) (hG.preconnected x₁ x₂)
  have hback : ∀ x, (x = v₀ ∨ x ∈ S) →
      (if (if x ∈ S then x else u) ∈ S then (if x ∈ S then x else u) else v₀) = x :=
    fun x hx ↦ by
      rcases hx with rfl | hxS
      · simp [hv₀, hu]
      · simp [hxS]
  have hd := dist_map_le_of_step (fun z ↦ if z ∈ S then z else v₀)
    (fun _ _ hxy ↦ rewire_step_in_back hu hcut hxy)
    (hG'.preconnected (if x₁ ∈ S then x₁ else u) (if x₂ ∈ S then x₂ else u))
  rw [hback x₁ hx₁, hback x₂ hx₂] at hd
  exact le_antisymm hle₁ hd

private lemma card_edgeSet_cutVertexGraft {G : SimpleGraph V} {v₀ u : V} {S : Set V}
    (hv₀ : v₀ ∉ S) (hu : u ∉ S) (hno : ∀ w ∈ S, ¬ G.Adj u w) :
    Nat.card (G.cutVertexGraft v₀ u S).edgeSet = Nat.card G.edgeSet := by
  classical
  have symm_ite : ∀ (p q : V), p ∉ S → ∀ (a b : V),
      (if a = p ∧ b ∈ S then s(q, b) else if b = p ∧ a ∈ S then s(a, q) else s(a, b)) =
      (if b = p ∧ a ∈ S then s(q, a) else if a = p ∧ b ∈ S then s(b, q) else s(b, a)) := by
    intro p q hp a b
    by_cases h1 : a = p ∧ b ∈ S
    · rcases h1 with ⟨rfl, hb⟩; simp [hp, hb, Sym2.eq_swap]
    · by_cases h2 : b = p ∧ a ∈ S
      · rcases h2 with ⟨rfl, ha⟩; simp [hp, ha, Sym2.eq_swap]
      · simp [h1, h2, Sym2.eq_swap]
  let fwd : Sym2 V → Sym2 V := Sym2.lift ⟨fun a b ↦
    if a = v₀ ∧ b ∈ S then s(u, b) else if b = v₀ ∧ a ∈ S then s(a, u) else s(a, b),
    symm_ite v₀ u hv₀⟩
  let bwd : Sym2 V → Sym2 V := Sym2.lift ⟨fun a b ↦
    if a = u ∧ b ∈ S then s(v₀, b) else if b = u ∧ a ∈ S then s(a, v₀) else s(a, b),
    symm_ite u v₀ hu⟩
  have hfwd : ∀ e ∈ G.edgeSet, fwd e ∈ (G.cutVertexGraft v₀ u S).edgeSet := by
    intro e he; induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at he; simp only [fwd, Sym2.lift_mk]
      split_ifs with h1 h2
      · exact (cutVertexGraft_adj G v₀ u S u b).mpr
          ⟨fun h ↦ hu (h ▸ h1.2), Or.inr (Or.inl ⟨rfl, h1.2, h1.1 ▸ he⟩)⟩
      · exact (cutVertexGraft_adj G v₀ u S a u).mpr
          ⟨fun h ↦ hu (h ▸ h2.2), Or.inr (Or.inr ⟨rfl, h2.2, h2.1 ▸ he.symm⟩)⟩
      · exact (cutVertexGraft_adj G v₀ u S a b).mpr ⟨G.ne_of_adj he, Or.inl ⟨he, h1, h2⟩⟩
  have hbwd : ∀ e ∈ (G.cutVertexGraft v₀ u S).edgeSet, bwd e ∈ G.edgeSet := by
    intro e he; induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, cutVertexGraft_adj] at he; simp only [bwd, Sym2.lift_mk]
      rcases he with ⟨_, ⟨hG, _, _⟩ | ⟨hau, hb, hvb⟩ | ⟨hbu, ha, hva⟩⟩
      · have h1 : ¬ (a = u ∧ b ∈ S) := fun ⟨h, hb⟩ ↦ hno b hb (h ▸ hG)
        have h2 : ¬ (b = u ∧ a ∈ S) := fun ⟨h, ha⟩ ↦ hno a ha (h ▸ hG.symm)
        simp [h1, h2, hG]
      · rw [hau]; simp [hb, hvb]
      · rw [hbu]; simp [hu, ha, hva.symm]
  have hleft : ∀ e ∈ (G.cutVertexGraft v₀ u S).edgeSet, fwd (bwd e) = e := by
    intro e he; induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, cutVertexGraft_adj] at he
      rcases he with ⟨_, ⟨hG, h1, h2⟩ | ⟨hau, hb, _⟩ | ⟨hbu, ha, _⟩⟩
      · have h1' : ¬ (a = u ∧ b ∈ S) := fun ⟨h, hb⟩ ↦ hno b hb (h ▸ hG)
        have h2' : ¬ (b = u ∧ a ∈ S) := fun ⟨h, ha⟩ ↦ hno a ha (h ▸ hG.symm)
        simp [fwd, bwd, h1', h2', h1, h2]
      · rw [hau]; simp [fwd, bwd, hb]
      · rw [hbu]; simp [fwd, bwd, hu, hv₀, ha]
  have hright : ∀ e ∈ G.edgeSet, bwd (fwd e) = e := by
    intro e he; induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at he; simp only [fwd, bwd, Sym2.lift_mk]
      split_ifs with h1 h2
      · rcases h1 with ⟨rfl, hb⟩; simp [hb]
      · rcases h2 with ⟨rfl, ha⟩; simp [hu, ha]
      · have h1' : ¬ (a = u ∧ b ∈ S) := fun ⟨h, hb⟩ ↦ hno b hb (h ▸ he)
        have h2' : ¬ (b = u ∧ a ∈ S) := fun ⟨h, ha⟩ ↦ hno a ha (h ▸ he.symm)
        simp [h1', h2']
  exact Nat.card_congr
    { toFun := fun ⟨e, he⟩ ↦ ⟨bwd e, hbwd e he⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨fwd e, hfwd e he⟩
      left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (hleft e he)
      right_inv := fun ⟨e, he⟩ ↦ Subtype.ext (hright e he) }

end Helpers

/-! ### 1. Cut-Edge `C`-Transformation -/

section CutEdgeCTransform

variable {V : Type*}

/-- The *cut-edge `C`-transformation* `G_{uv}` of a simple graph `G` along vertices `u` and `v`,
obtained by moving all neighbors `w ≠ u` of `v` onto `u` while keeping the edge `uv` (when
`G.Adj u v`). When `u = v`, this agrees with `G`. -/
def cutEdgeCTransform (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((a ≠ v ∧ b ≠ v ∧ G.Adj a b) ∨
     (a = u ∧ b = v ∧ G.Adj u v) ∨ (a = v ∧ b = u ∧ G.Adj u v) ∨
     (a = u ∧ b ≠ v ∧ G.Adj v b) ∨ (b = u ∧ a ≠ v ∧ G.Adj v a))
  symm := ⟨fun _ _ ⟨hab, h⟩ ↦ by
    rcases h with h | h | h | h | h
    exacts [⟨hab.symm, Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩⟩,
      ⟨hab.symm, Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))⟩,
      ⟨hab.symm, Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)⟩,
      ⟨hab.symm, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩,
      ⟨hab.symm, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem cutEdgeCTransform_def (G : SimpleGraph V) (u v a b : V) :
    (G.cutEdgeCTransform u v).Adj a b ↔ a ≠ b ∧
      ((a ≠ v ∧ b ≠ v ∧ G.Adj a b) ∨
       (a = u ∧ b = v ∧ G.Adj u v) ∨ (a = v ∧ b = u ∧ G.Adj u v) ∨
       (a = u ∧ b ≠ v ∧ G.Adj v b) ∨ (b = u ∧ a ≠ v ∧ G.Adj v a)) := Iff.rfl

@[simp, grind =] theorem cutEdgeCTransform_adj (G : SimpleGraph V) (u v a b : V) :
    (G.cutEdgeCTransform u v).Adj a b ↔ a ≠ b ∧
      ((a ≠ v ∧ b ≠ v ∧ G.Adj a b) ∨
       (a = u ∧ b = v ∧ G.Adj u v) ∨ (a = v ∧ b = u ∧ G.Adj u v) ∨
       (a = u ∧ b ≠ v ∧ G.Adj v b) ∨ (b = u ∧ a ≠ v ∧ G.Adj v a)) := Iff.rfl

/-- Applying `cutEdgeCTransform` with `u = v` leaves `G` unchanged. -/
@[simp] theorem cutEdgeCTransform_self (G : SimpleGraph V) (u : V) :
    G.cutEdgeCTransform u u = G := by
  ext a b; rw [cutEdgeCTransform_adj]
  refine ⟨fun ⟨hab, h⟩ ↦ by
    rcases h with ⟨_, _, h⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩
    exacts [h, absurd rfl hab, absurd rfl hab, h, h.symm], fun hab ↦ ⟨G.ne_of_adj hab, ?_⟩⟩
  by_cases ha : a = u
  · subst ha; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, G.ne_of_adj hab.symm, hab⟩)))
  · by_cases hb : b = u
    · subst hb; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, hab.symm⟩)))
    · exact Or.inl ⟨ha, hb, hab⟩

/-- In `G.cutEdgeCTransform u v`, whenever `G.Adj u v`, the unique neighbor of `v` is `u`. -/
theorem cutEdgeCTransform_adj_right_iff {G : SimpleGraph V} {u v x : V} (huv : G.Adj u v) :
    (G.cutEdgeCTransform u v).Adj v x ↔ x = u := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  rw [cutEdgeCTransform_adj]
  refine ⟨fun ⟨_, h⟩ ↦ by
    rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩ | ⟨h, _, _⟩ | ⟨rfl, h, _⟩
    exacts [absurd rfl h, absurd h.symm huv_ne, rfl, absurd h.symm huv_ne, absurd rfl h],
    by rintro rfl; exact ⟨huv_ne.symm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, huv⟩))⟩⟩

/-- After a cut-edge `C`-transformation along an edge `uv`, the vertex `v` is a leaf. -/
theorem isLeaf_cutEdgeCTransform {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (G.cutEdgeCTransform u v).IsLeaf v :=
  ⟨u, (cutEdgeCTransform_adj_right_iff huv).mpr rfl,
    fun _ hx ↦ (cutEdgeCTransform_adj_right_iff huv).mp hx⟩

/-- Every connected graph remains connected after `cutEdgeCTransform` along any edge `uv`. -/
theorem Connected.cutEdgeCTransform {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (huv : G.Adj u v) : (G.cutEdgeCTransform u v).Connected := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun a b ↦ ?_⟩
  suffices hstep : ∀ x y : V, G.Adj x y → (G.cutEdgeCTransform u v).Reachable x y by
    obtain ⟨p⟩ := hG.preconnected a b
    induction p with
    | nil => exact Reachable.rfl
    | @cons x y z hxy _ ih => exact (hstep x y hxy).trans ih
  intro x y hxy
  have huv' : (G.cutEdgeCTransform u v).Adj u v :=
    ((cutEdgeCTransform_adj_right_iff huv).mpr rfl).symm
  by_cases hxv : x = v
  · subst hxv
    by_cases hyu : y = u
    · subst hyu; exact huv'.symm.reachable
    · exact huv'.symm.reachable.trans (Adj.reachable (G := G.cutEdgeCTransform u x)
        ⟨Ne.symm hyu, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, G.ne_of_adj hxy.symm, hxy⟩)))⟩)
  · by_cases hyv : y = v
    · subst hyv
      by_cases hxu : x = u
      · subst hxu; exact huv'.reachable
      · exact (Adj.reachable (G := G.cutEdgeCTransform u y)
          ⟨hxu, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hxv, hxy.symm⟩)))⟩).trans huv'.reachable
    · exact Adj.reachable (G := G.cutEdgeCTransform u v)
        ⟨G.ne_of_adj hxy, Or.inl ⟨hxv, hyv, hxy⟩⟩

/-! #### Bridge bipartition, bridge-rewire identification, and tree preservation -/

private lemma reachable_deleteEdges_singleton {G : SimpleGraph V} {u v x y : V}
    (hxy : G.Adj x y) (hne : s(x, y) ≠ s(u, v)) :
    (G.deleteEdges {s(u, v)}).Reachable x y :=
  Adj.reachable (deleteEdges_adj.mpr ⟨hxy, Set.notMem_singleton_iff.mpr hne⟩)

private lemma walk_mem_deleteEdges_or_crosses {G : SimpleGraph V} {u v a b : V}
    (p : G.Walk a b) :
    (G.deleteEdges {s(u, v)}).Reachable a b ∨
      ((G.deleteEdges {s(u, v)}).Reachable a u ∧ (G.deleteEdges {s(u, v)}).Reachable v b) ∨
      ((G.deleteEdges {s(u, v)}).Reachable a v ∧ (G.deleteEdges {s(u, v)}).Reachable u b) := by
  induction p with
  | nil => exact Or.inl Reachable.rfl
  | @cons x y z hxy _ ih =>
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
        exacts [Or.inr (Or.inl ⟨Reachable.rfl, h⟩), Or.inr (Or.inl ⟨Reachable.rfl, h2⟩), Or.inl h2]
      · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
        exacts [Or.inr (Or.inr ⟨Reachable.rfl, h⟩), Or.inl h2, Or.inr (Or.inr ⟨Reachable.rfl, h2⟩)]
    · have hxy' := reachable_deleteEdges_singleton (u := u) (v := v) hxy he
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inl (hxy'.trans h), Or.inr (Or.inl ⟨hxy'.trans h1, h2⟩),
        Or.inr (Or.inr ⟨hxy'.trans h1, h2⟩)]

private lemma bridge_partition {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hbr : G.IsBridge s(u, v)) (x : V) :
    (G.deleteEdges {s(u, v)}).Reachable u x ∨ (G.deleteEdges {s(u, v)}).Reachable v x := by
  obtain ⟨p⟩ := hG.preconnected u x
  rcases walk_mem_deleteEdges_or_crosses (u := u) (v := v) p with h | ⟨_, h2⟩ | ⟨h1, _⟩
  exacts [Or.inl h, Or.inr h2, absurd h1 (isBridge_iff.mp hbr)]

private lemma bridge_disjoint {G : SimpleGraph V} {u v : V} (hbr : G.IsBridge s(u, v)) {x : V}
    (hu : (G.deleteEdges {s(u, v)}).Reachable u x)
    (hv : (G.deleteEdges {s(u, v)}).Reachable v x) : False :=
  (isBridge_iff.mp hbr) (hu.trans hv.symm)

private lemma bridge_not_adj_across {G : SimpleGraph V} {u v : V} (hbr : G.IsBridge s(u, v))
    {a b : V} (ha : (G.deleteEdges {s(u, v)}).Reachable u a)
    (hb : (G.deleteEdges {s(u, v)}).Reachable v b) (hab : G.Adj a b) :
    a = u ∧ b = v := by
  by_cases he : s(a, b) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd ha (fun h ↦ bridge_disjoint hbr h Reachable.rfl)
  · exact absurd (ha.trans (reachable_deleteEdges_singleton hab he))
      (fun h ↦ bridge_disjoint hbr h hb)

private lemma cutEdgeCTransform_eq_cutVertexGraft {G : SimpleGraph V} {u v : V}
    (hbr : G.IsBridge s(u, v)) (huv : G.Adj u v) :
    G.cutEdgeCTransform u v =
      G.cutVertexGraft v u {w | (G.deleteEdges {s(u, v)}).Reachable v w ∧ w ≠ v} := by
  let B : Set V := {w | (G.deleteEdges {s(u, v)}).Reachable v w ∧ w ≠ v}
  have huB : u ∉ B := fun h ↦ bridge_disjoint hbr Reachable.rfl h.1
  have hvw_mem : ∀ w, G.Adj v w → w ≠ u → w ∈ B := fun w hvw hwu ↦ by
    refine ⟨reachable_deleteEdges_singleton hvw fun h ↦ ?_, G.ne_of_adj hvw.symm⟩
    rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hwu'⟩
    exacts [G.ne_of_adj huv hvu.symm, hwu hwu']
  ext a b; rw [cutEdgeCTransform_adj, cutVertexGraft_adj]
  refine and_congr_right fun hab ↦ ⟨?_, ?_⟩
  · rintro (⟨hav, hbv, hG⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, _, hvb⟩ | ⟨rfl, _, hva⟩)
    · exact Or.inl ⟨hG, fun h ↦ hav h.1, fun h ↦ hbv h.1⟩
    · exact Or.inl ⟨h, fun h' ↦ hab h'.1, fun h' ↦ huB h'.2⟩
    · exact Or.inl ⟨h.symm, fun h' ↦ huB h'.2, fun h' ↦ hab h'.1.symm⟩
    · exact Or.inr (Or.inl ⟨rfl, hvw_mem b hvb hab.symm, hvb⟩)
    · exact Or.inr (Or.inr ⟨rfl, hvw_mem a hva hab, hva⟩)
  · rintro (⟨hG, h1, h2⟩ | ⟨rfl, hb, hvb⟩ | ⟨rfl, ha, hva⟩)
    · by_cases hav : a = v
      · have hbu : b = u := by by_contra h; exact h1 ⟨hav, hvw_mem b (hav ▸ hG) h⟩
        exact Or.inr (Or.inr (Or.inl ⟨hav, hbu, huv⟩))
      · by_cases hbv : b = v
        · have hau : a = u := by by_contra h; exact h2 ⟨hbv, hvw_mem a (hbv ▸ hG.symm) h⟩
          exact Or.inr (Or.inl ⟨hau, hbv, huv⟩)
        · exact Or.inl ⟨hav, hbv, hG⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb.2, hvb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha.2, hva⟩)))

private lemma bridge_right_cut {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hbr : G.IsBridge s(u, v)) {a : V}
    (ha : a ∉ ({w | (G.deleteEdges {s(u, v)}).Reachable v w ∧ w ≠ v} : Set V)) (hav : a ≠ v)
    {b : V} (hb : b ∈ ({w | (G.deleteEdges {s(u, v)}).Reachable v w ∧ w ≠ v} : Set V)) :
    ¬ G.Adj a b := fun hab ↦
  hb.2 (bridge_not_adj_across hbr
    ((bridge_partition hG hbr a).resolve_right fun h ↦ ha ⟨h, hav⟩) hb.1 hab).2

/-- A finite tree remains a tree after a cut-edge `C`-transformation along any edge `uv`. -/
theorem IsTree.cutEdgeCTransform [Finite V] {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    (huv : G.Adj u v) : (G.cutEdgeCTransform u v).IsTree := by
  have hbr : G.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  rw [isTree_iff_connected_and_card]
  refine ⟨hT.connected.cutEdgeCTransform huv, ?_⟩
  rw [← (isTree_iff_connected_and_card.mp hT).2, cutEdgeCTransform_eq_cutVertexGraft hbr huv]
  congr 1
  exact card_edgeSet_cutVertexGraft (fun h ↦ h.2 rfl)
    (fun h ↦ bridge_disjoint hbr Reachable.rfl h.1)
    (fun _ hw huw ↦ hw.2 (bridge_not_adj_across hbr Reachable.rfl hw.1 huw).2)

/-! #### Exact shortest-path distance identities under `cutEdgeCTransform` -/

/-- Exact distance preservation on the `u`-component `A` of `G - uv` under `cutEdgeCTransform`. -/
theorem Connected.dist_cutEdgeCTransform_of_mem_left {G : SimpleGraph V} (hG : G.Connected)
    {u v a₁ a₂ : V} (hbr : G.IsBridge s(u, v))
    (ha₁ : (G.deleteEdges {s(u, v)}).Reachable u a₁)
    (ha₂ : (G.deleteEdges {s(u, v)}).Reachable u a₂) :
    (G.cutEdgeCTransform u v).dist a₁ a₂ = G.dist a₁ a₂ := by
  have huv : G.Adj u v := hbr.reachable_iff_adj.mp (hG.preconnected u v)
  rw [cutEdgeCTransform_eq_cutVertexGraft hbr huv]
  exact dist_cutVertexGraft_of_notMem_of_cut hG
    (S := {w | (G.deleteEdges {s(u, v)}).Reachable v w ∧ w ≠ v})
    (fun h ↦ h.2 rfl) (fun h ↦ bridge_disjoint hbr Reachable.rfl h.1)
    (fun _ ha hav _ hb ↦ bridge_right_cut hG hbr ha hav hb)
    (fun h ↦ bridge_disjoint hbr ha₁ h.1) (fun h ↦ bridge_disjoint hbr ha₂ h.1)

/-- Exact distance preservation on `B = V(G₂) \ {v}` under `cutEdgeCTransform`. -/
theorem Connected.dist_cutEdgeCTransform_of_mem_right {G : SimpleGraph V} (hG : G.Connected)
    {u v b₁ b₂ : V} (hbr : G.IsBridge s(u, v))
    (hb₁ : (G.deleteEdges {s(u, v)}).Reachable v b₁) (hb₁v : b₁ ≠ v)
    (hb₂ : (G.deleteEdges {s(u, v)}).Reachable v b₂) (hb₂v : b₂ ≠ v) :
    (G.cutEdgeCTransform u v).dist b₁ b₂ = G.dist b₁ b₂ := by
  classical
  have huv : G.Adj u v := hbr.reachable_iff_adj.mp (hG.preconnected u v)
  let B : Set V := {w | (G.deleteEdges {s(u, v)}).Reachable v w ∧ w ≠ v}
  have hb₁B : b₁ ∈ B := ⟨hb₁, hb₁v⟩
  have hb₂B : b₂ ∈ B := ⟨hb₂, hb₂v⟩
  rw [cutEdgeCTransform_eq_cutVertexGraft hbr huv]
  have hd := dist_cutVertexGraft_in_of_cut hG (v₀ := v) (u := u) (S := B)
    (fun h ↦ h.2 rfl) (fun h ↦ bridge_disjoint hbr Reachable.rfl h.1)
    (fun _ ha hav _ hb ↦ bridge_right_cut hG hbr ha hav hb) (Or.inr hb₁B) (Or.inr hb₂B)
  simpa only [hb₁B, hb₂B, ↓reduceIte] using hd

private lemma Connected.dist_cutEdgeCTransform_u_right {G : SimpleGraph V} (hG : G.Connected)
    {u v b : V} (hbr : G.IsBridge s(u, v))
    (hb : (G.deleteEdges {s(u, v)}).Reachable v b) (hbv : b ≠ v) :
    (G.cutEdgeCTransform u v).dist u b = G.dist v b := by
  classical
  have huv : G.Adj u v := hbr.reachable_iff_adj.mp (hG.preconnected u v)
  let B : Set V := {w | (G.deleteEdges {s(u, v)}).Reachable v w ∧ w ≠ v}
  have hvB : v ∉ B := fun h ↦ h.2 rfl
  have hbB : b ∈ B := ⟨hb, hbv⟩
  rw [cutEdgeCTransform_eq_cutVertexGraft hbr huv]
  have hd := dist_cutVertexGraft_in_of_cut hG (v₀ := v) (u := u) (S := B)
    hvB (fun h ↦ bridge_disjoint hbr Reachable.rfl h.1)
    (fun _ ha hav _ hb' ↦ bridge_right_cut hG hbr ha hav hb') (Or.inl rfl) (Or.inr hbB)
  simpa only [hvB, hbB, ↓reduceIte] using hd

/-- For every `a` on the `u`-side of a bridge `s(u, v)`, `G.cutEdgeCTransform u v` preserves the
distance `dist a v`. -/
theorem Connected.dist_cutEdgeCTransform_left_self {G : SimpleGraph V} (hG : G.Connected)
    {u v a : V} (hbr : G.IsBridge s(u, v))
    (ha : (G.deleteEdges {s(u, v)}).Reachable u a) :
    (G.cutEdgeCTransform u v).dist a v = G.dist a v := by
  have huv : G.Adj u v := hbr.reachable_iff_adj.mp (hG.preconnected u v)
  rw [cutEdgeCTransform_eq_cutVertexGraft hbr huv]
  exact dist_cutVertexGraft_of_notMem_of_cut hG
    (S := {w | (G.deleteEdges {s(u, v)}).Reachable v w ∧ w ≠ v})
    (fun h ↦ h.2 rfl) (fun h ↦ bridge_disjoint hbr Reachable.rfl h.1)
    (fun _ ha' hav _ hb ↦ bridge_right_cut hG hbr ha' hav hb)
    (fun h ↦ bridge_disjoint hbr ha h.1) (fun h ↦ h.2 rfl)

/-- For every `a` on the `u`-side and `b ≠ v` on the `v`-side of a bridge `s(u, v)`,
`G.dist a b = (G.cutEdgeCTransform u v).dist a b + 1`. -/
theorem Connected.dist_cutEdgeCTransform_left_right_add_one {G : SimpleGraph V} (hG : G.Connected)
    {u v a b : V} (hbr : G.IsBridge s(u, v))
    (ha : (G.deleteEdges {s(u, v)}).Reachable u a)
    (hb : (G.deleteEdges {s(u, v)}).Reachable v b) (hbv : b ≠ v) :
    G.dist a b = (G.cutEdgeCTransform u v).dist a b + 1 := by
  have huv : G.Adj u v := hbr.reachable_iff_adj.mp (hG.preconnected u v)
  have hb_not : ¬ (G.deleteEdges {s(u, v)}).Reachable u b := fun h ↦ bridge_disjoint hbr h hb
  have hdG : G.dist a b = G.dist a u + 1 + G.dist v b := by
    have h1 := dist_eq_add_of_cut_boundary hG {x | (G.deleteEdges {s(u, v)}).Reachable u x} u
      (fun x y hxy hx hy ↦ Or.inl
        (bridge_not_adj_across hbr hx ((bridge_partition hG hbr y).resolve_left hy) hxy).1)
      ha hb_not
    have h2 := dist_eq_add_of_cut_boundary hG {x | (G.deleteEdges {s(u, v)}).Reachable u x} v
      (fun x y hxy hx hy ↦ Or.inr
        (bridge_not_adj_across hbr hx ((bridge_partition hG hbr y).resolve_left hy) hxy).2)
      Reachable.rfl hb_not
    rw [h1, h2, dist_eq_one_iff_adj.mpr huv, add_assoc]
  have hcutG' : ∀ x y : V, (G.cutEdgeCTransform u v).Adj x y →
      (G.deleteEdges {s(u, v)}).Reachable u x → ¬ (G.deleteEdges {s(u, v)}).Reachable u y →
      x = u ∨ y = u := by
    intro x y hxy hx hy
    have hy_r := (bridge_partition hG hbr y).resolve_left hy
    by_cases hyv : y = v
    · rw [hyv] at hxy; exact Or.inl ((cutEdgeCTransform_adj_right_iff huv).mp hxy.symm)
    · rcases (cutEdgeCTransform_adj G u v x y).mp hxy with
          ⟨_, ⟨_, _, h⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩⟩
      exacts [Or.inl (bridge_not_adj_across hbr hx hy_r h).1, Or.inl rfl,
        absurd hx (fun h ↦ bridge_disjoint hbr h Reachable.rfl), Or.inl rfl,
        absurd hy_r (fun h ↦ bridge_disjoint hbr Reachable.rfl h)]
  have hdG' := dist_eq_add_of_cut_boundary (hG.cutEdgeCTransform huv)
    {x | (G.deleteEdges {s(u, v)}).Reachable u x} u hcutG' ha hb_not
  rw [hG.dist_cutEdgeCTransform_of_mem_left hbr ha Reachable.rfl,
    hG.dist_cutEdgeCTransform_u_right hbr hb hbv] at hdG'
  omega

/-- For every `b ≠ v` on the `v`-side of a bridge `s(u, v)`,
`(G.cutEdgeCTransform u v).dist v b = G.dist v b + 1`. -/
theorem Connected.dist_cutEdgeCTransform_right_self {G : SimpleGraph V} (hG : G.Connected)
    {u v b : V} (hbr : G.IsBridge s(u, v))
    (hb : (G.deleteEdges {s(u, v)}).Reachable v b) (hbv : b ≠ v) :
    (G.cutEdgeCTransform u v).dist v b = G.dist v b + 1 := by
  have huv : G.Adj u v := hbr.reachable_iff_adj.mp (hG.preconnected u v)
  have hd' := dist_of_unique_neighbor (hG.cutEdgeCTransform huv)
    (fun _ ↦ cutEdgeCTransform_adj_right_iff huv) hbv
  rw [hG.dist_cutEdgeCTransform_u_right hbr hb hbv] at hd'
  omega

/-! #### Main Theorem 1: Strict decrease of `ρ_Q` under cut-edge `C`-transformation -/

private def swapLeavesIso [DecidableEq V] {G : SimpleGraph V} {u v z : V}
    (hv : ∀ w, G.Adj v w ↔ w = u) (hz : ∀ w, G.Adj z w ↔ w = u)
    (huv : u ≠ v) (huz : u ≠ z) : G ≃g G where
  toEquiv := Equiv.swap v z
  map_rel_iff' := by
    have hdir : ∀ a b : V, G.Adj (Equiv.swap v z a) (Equiv.swap v z b) → G.Adj a b := by
      intro a b hab
      have hswap_u : ∀ w, Equiv.swap v z w = u → w = u := fun w hw ↦ by
        by_cases hwv : w = v
        · rw [hwv, Equiv.swap_apply_left] at hw; exact absurd hw.symm huz
        · by_cases hwz : w = z
          · rw [hwz, Equiv.swap_apply_right] at hw; exact absurd hw.symm huv
          · rwa [Equiv.swap_apply_of_ne_of_ne hwv hwz] at hw
      by_cases hav : a = v
      · rw [hav, Equiv.swap_apply_left, hz] at hab; rw [hav]; exact (hv b).mpr (hswap_u b hab)
      · by_cases haz : a = z
        · rw [haz, Equiv.swap_apply_right, hv] at hab; rw [haz]; exact (hz b).mpr (hswap_u b hab)
        · rw [Equiv.swap_apply_of_ne_of_ne hav haz] at hab
          by_cases hbv : b = v
          · rw [hbv, Equiv.swap_apply_left] at hab
            rw [(hz a).mp hab.symm, hbv]; exact ((hv u).mpr rfl).symm
          · by_cases hbz : b = z
            · rw [hbz, Equiv.swap_apply_right] at hab
              rw [(hv a).mp hab.symm, hbz]; exact ((hz u).mpr rfl).symm
            · rwa [Equiv.swap_apply_of_ne_of_ne hbv hbz] at hab
    intro a b
    exact ⟨hdir a b, fun hab ↦ hdir _ _ (by simpa only [Equiv.swap_apply_self] using hab)⟩

/-- **Strict decrease under cut-edge `C`-transformation**: let `G` be a connected finite simple
graph, `s(u, v)` a bridge of `G` with `v` not a leaf, and `z` a leaf of `G` adjacent to `u`. Then
`(G.cutEdgeCTransform u v).distSignlessLapSpectralRadius < G.distSignlessLapSpectralRadius`. -/
theorem Connected.distSignlessLapSpectralRadius_cutEdgeCTransform_lt [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {u v z : V}
    (hbr : G.IsBridge s(u, v)) (hv : ¬ G.IsLeaf v)
    (huz : G.Adj u z) (hz : G.IsLeaf z) :
    (G.cutEdgeCTransform u v).distSignlessLapSpectralRadius <
      G.distSignlessLapSpectralRadius := by
  classical
  have huv : G.Adj u v := hbr.reachable_iff_adj.mp (hG.preconnected u v)
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have huz_ne : u ≠ z := G.ne_of_adj huz
  have hzv : z ≠ v := fun h ↦ hv (h ▸ hz)
  have hG' : (G.cutEdgeCTransform u v).Connected := hG.cutEdgeCTransform huv
  have hz_A : (G.deleteEdges {s(u, v)}).Reachable u z :=
    reachable_deleteEdges_singleton huz fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, hzv'⟩ | ⟨huv', _⟩
      exacts [hzv hzv', huv_ne huv']
  have hz_adj' : ∀ w : V, (G.cutEdgeCTransform u v).Adj z w ↔ w = u := fun w ↦ by
    rw [cutEdgeCTransform_adj]
    refine ⟨?_, by rintro rfl; exact ⟨huz_ne.symm, Or.inl ⟨hzv, huv_ne, huz.symm⟩⟩⟩
    rintro ⟨_, ⟨_, _, h⟩ | ⟨hzu, _, _⟩ | ⟨hzv', _, _⟩ | ⟨hzu, _, _⟩ | ⟨_, _, hvz⟩⟩
    exacts [hz.eq_of_adj h huz.symm, absurd hzu.symm huz_ne, absurd hzv' hzv,
      absurd hzu.symm huz_ne, absurd (hz.eq_of_adj hvz.symm huz.symm) huv_ne.symm]
  let φ := swapLeavesIso (fun _ ↦ cutEdgeCTransform_adj_right_iff huv) hz_adj' huv_ne huz_ne
  let x : V → ℝ := hG'.distSignlessLapPerronVec
  have hxvz : x v = x z := by
    simpa only [x, φ, swapLeavesIso, RelIso.coe_fn_mk, Equiv.swap_apply_left] using
      (hG'.distSignlessLapPerronVec_comp_aut φ v).symm
  let A : Finset V := Finset.univ.filter fun w ↦ (G.deleteEdges {s(u, v)}).Reachable u w
  let B : Finset V := Finset.univ.filter fun w ↦ (G.deleteEdges {s(u, v)}).Reachable v w ∧ w ≠ v
  have hu_A : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.rfl⟩
  have hz_A' : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_A⟩
  have hB_nonempty : B.Nonempty := by
    by_contra hB_empty; rw [Finset.not_nonempty_iff_eq_empty] at hB_empty
    refine hv ⟨u, huv.symm, fun w hvw ↦ ?_⟩; by_contra hwu
    have hw_r := reachable_deleteEdges_singleton (u := u) (v := v) hvw fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hwu'⟩
      exacts [huv_ne hvu.symm, hwu hwu']
    exact Finset.notMem_empty w
      (hB_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_r, G.ne_of_adj hvw.symm⟩)
  refine distSignlessLapSpectralRadius_lt_of_dotProduct_sub_pos
    hG'.distSignlessLapPerronVec_dotProduct_self hG'.distSignlessLapMatrix_mulVec_perronVec ?_
  rw [dotProduct_sub_distSignlessLapMatrix_mulVec]
  let f : V → V → ℝ := fun p q ↦
    ((G.dist p q : ℝ) - ((G.cutEdgeCTransform u v).dist p q : ℝ)) * (x p + x q) ^ 2
  have hv_not_A : v ∉ A := fun hvA ↦ isBridge_iff.mp hbr (Finset.mem_filter.mp hvA).2
  have hdisj : Disjoint (insert v A) B := Finset.disjoint_insert_left.mpr
    ⟨fun hvB ↦ (Finset.mem_filter.mp hvB).2.2 rfl, Finset.disjoint_left.mpr fun _ hwA hwB ↦
      bridge_disjoint hbr (Finset.mem_filter.mp hwA).2 (Finset.mem_filter.mp hwB).2.1⟩
  have huniv : (Finset.univ : Finset V) = insert v A ∪ B := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, true_and,
      true_iff, A, B]
    by_cases hwv : w = v
    · exact Or.inl (Or.inl hwv)
    · exact (bridge_partition hG hbr w).elim (fun h ↦ Or.inl (Or.inr h))
        fun h ↦ Or.inr ⟨h, hwv⟩
  have hf_vA_diag : ∀ p ∈ insert v A, ∀ q ∈ insert v A, f p q = 0 := fun p hp q hq ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hpA <;> rcases Finset.mem_insert.mp hq with rfl | hqA
    · simp [f]
    · simp only [f, G.dist_comm (u := p) (v := q),
        (G.cutEdgeCTransform u p).dist_comm (u := p) (v := q),
        hG.dist_cutEdgeCTransform_left_self hbr (Finset.mem_filter.mp hqA).2, sub_self, zero_mul]
    · simp only [f, hG.dist_cutEdgeCTransform_left_self hbr (Finset.mem_filter.mp hpA).2,
        sub_self, zero_mul]
    · simp only [f, hG.dist_cutEdgeCTransform_of_mem_left hbr
        (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hqA).2, sub_self, zero_mul]
  have hf_BB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, f b₁ b₂ = 0 := fun b₁ h₁ b₂ h₂ ↦ by
    have h₁' := (Finset.mem_filter.mp h₁).2; have h₂' := (Finset.mem_filter.mp h₂).2
    simp only [f, hG.dist_cutEdgeCTransform_of_mem_right hbr h₁'.1 h₁'.2 h₂'.1 h₂'.2,
      sub_self, zero_mul]
  have hdouble := sum_univ_bipartition_symm hdisj huniv
    (fun p q ↦ by simp only [f, G.dist_comm, (G.cutEdgeCTransform u v).dist_comm, add_comm])
    hf_vA_diag hf_BB
  have hf_AB : ∀ a ∈ A, ∀ b ∈ B, f a b = (x a + x b) ^ 2 := fun a ha b hb ↦ by
    have hb' := (Finset.mem_filter.mp hb).2
    simp only [f, hG.dist_cutEdgeCTransform_left_right_add_one hbr
      (Finset.mem_filter.mp ha).2 hb'.1 hb'.2, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
      one_mul]
  have hf_vB : ∀ b ∈ B, f v b = -(x v + x b) ^ 2 := fun b hb ↦ by
    have hb' := (Finset.mem_filter.mp hb).2
    simp only [f, hG.dist_cutEdgeCTransform_right_self hbr hb'.1 hb'.2, Nat.cast_add, Nat.cast_one]
    ring
  have hsum_eq :
      (∑ p : V, ∑ q : V, f p q) = 2 * (∑ a ∈ A.erase z, ∑ b ∈ B, (x a + x b) ^ 2) := by
    rw [hdouble, Finset.sum_insert hv_not_A, Finset.sum_congr rfl hf_vB, Finset.sum_neg_distrib,
      Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl (hf_AB a ha),
      ← Finset.add_sum_erase _ _ hz_A', hxvz]
    ring
  change 0 < (∑ p : V, ∑ q : V, f p q) / 2
  rw [hsum_eq, mul_div_cancel_left₀ _ two_ne_zero]
  obtain ⟨b₀, hb₀⟩ := hB_nonempty
  have hinner_pos : 0 < ∑ b ∈ B, (x u + x b) ^ 2 :=
    lt_of_lt_of_le
      (sq_pos_of_pos (add_pos (hG'.distSignlessLapPerronVec_pos u)
        (hG'.distSignlessLapPerronVec_pos b₀)))
      (Finset.single_le_sum (f := fun b ↦ (x u + x b) ^ 2) (fun _ _ ↦ sq_nonneg _) hb₀)
  exact lt_of_lt_of_le hinner_pos <|
    Finset.single_le_sum (f := fun a ↦ ∑ b ∈ B, (x a + x b) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨huz_ne, hu_A⟩)

/-- Tree specialization of `Connected.distSignlessLapSpectralRadius_cutEdgeCTransform_lt`: in any
finite tree, every edge is a bridge, so `G.Adj u v` suffices. -/
theorem IsTree.distSignlessLapSpectralRadius_cutEdgeCTransform_lt [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) {u v z : V}
    (huv : G.Adj u v) (hv : ¬ G.IsLeaf v) (huz : G.Adj u z) (hz : G.IsLeaf z) :
    (G.cutEdgeCTransform u v).distSignlessLapSpectralRadius <
      G.distSignlessLapSpectralRadius :=
  hT.connected.distSignlessLapSpectralRadius_cutEdgeCTransform_lt
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv) hv huz hz

end CutEdgeCTransform

/-! ### 2. Three-Way Cut-Vertex Decomposition and Graft Transformation -/

section CutVertexGraft

variable {V : Type*}

/-- Predicate asserting that a simple graph `G` admits a three-way cut-vertex decomposition
at `v₀` with nonempty pairwise disjoint branch sets `V₁, V₂, V₃ : Finset V` (excluding `v₀`),
covering `V \ {v₀}`, with no edges of `G` joining distinct branches. -/
def IsCutVertexDecomp (G : SimpleGraph V) (v₀ : V) (V₁ V₂ V₃ : Finset V) : Prop :=
  G.Connected ∧
    v₀ ∉ V₁ ∧ v₀ ∉ V₂ ∧ v₀ ∉ V₃ ∧
    Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
    (∀ x : V, x = v₀ ∨ x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃) ∧
    V₁.Nonempty ∧ V₂.Nonempty ∧ V₃.Nonempty ∧
    (∀ a ∈ V₁, ∀ b ∈ V₂, ¬ G.Adj a b) ∧
    (∀ a ∈ V₁, ∀ b ∈ V₃, ¬ G.Adj a b) ∧
    (∀ a ∈ V₂, ∀ b ∈ V₃, ¬ G.Adj a b)

theorem isCutVertexDecomp_def (G : SimpleGraph V) (v₀ : V) (V₁ V₂ V₃ : Finset V) :
    G.IsCutVertexDecomp v₀ V₁ V₂ V₃ =
      (G.Connected ∧
        v₀ ∉ V₁ ∧ v₀ ∉ V₂ ∧ v₀ ∉ V₃ ∧
        Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
        (∀ x : V, x = v₀ ∨ x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃) ∧
        V₁.Nonempty ∧ V₂.Nonempty ∧ V₃.Nonempty ∧
        (∀ a ∈ V₁, ∀ b ∈ V₂, ¬ G.Adj a b) ∧
        (∀ a ∈ V₁, ∀ b ∈ V₃, ¬ G.Adj a b) ∧
        (∀ a ∈ V₂, ∀ b ∈ V₃, ¬ G.Adj a b)) := rfl

@[simp, grind =] theorem isCutVertexDecomp_iff {G : SimpleGraph V} {v₀ : V}
    {V₁ V₂ V₃ : Finset V} :
    G.IsCutVertexDecomp v₀ V₁ V₂ V₃ ↔
      G.Connected ∧
        v₀ ∉ V₁ ∧ v₀ ∉ V₂ ∧ v₀ ∉ V₃ ∧
        Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
        (∀ x : V, x = v₀ ∨ x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ V₃) ∧
        V₁.Nonempty ∧ V₂.Nonempty ∧ V₃.Nonempty ∧
        (∀ a ∈ V₁, ∀ b ∈ V₂, ¬ G.Adj a b) ∧
        (∀ a ∈ V₁, ∀ b ∈ V₃, ¬ G.Adj a b) ∧
        (∀ a ∈ V₂, ∀ b ∈ V₃, ¬ G.Adj a b) := Iff.rfl

/-- Symmetry of `IsCutVertexDecomp` in the first two branches `V₁` and `V₂`. -/
theorem IsCutVertexDecomp.symm {G : SimpleGraph V} {v₀ : V} {V₁ V₂ V₃ : Finset V}
    (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) :
    G.IsCutVertexDecomp v₀ V₂ V₁ V₃ := by
  rcases h with ⟨hG, hv₁, hv₂, hv₃, hd₁₂, hd₁₃, hd₂₃, hcov, hn₁, hn₂, hn₃, h₁₂, h₁₃, h₂₃⟩
  refine ⟨hG, hv₂, hv₁, hv₃, hd₁₂.symm, hd₂₃, hd₁₃, fun x ↦ ?_, hn₂, hn₁, hn₃,
    fun a ha b hb hab ↦ h₁₂ b hb a ha hab.symm, h₂₃, h₁₃⟩
  rcases hcov x with rfl | h1 | h2 | h3
  exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inl h2),
    Or.inr (Or.inr (Or.inr h3))]

private lemma IsCutVertexDecomp.no_edge_to_third {G : SimpleGraph V} {v₀ : V}
    {V₁ V₂ V₃ : Finset V} (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) {a : V}
    (ha : a ∉ (V₃ : Set V)) (hav : a ≠ v₀) {b : V} (hb : b ∈ (V₃ : Set V)) : ¬ G.Adj a b := by
  rcases h with ⟨_, _, _, _, _, _, _, hcov, _, _, _, _, h₁₃, h₂₃⟩
  rcases hcov a with rfl | h1 | h2 | h3
  exacts [absurd rfl hav, h₁₃ a h1 b hb, h₂₃ a h2 b hb, absurd h3 ha]

/-- Moving branch `V₃` from `v₀` to any vertex `u ∈ V₂` preserves connectivity. -/
theorem IsCutVertexDecomp.connected_cutVertexGraft {G : SimpleGraph V} {v₀ u : V}
    {V₁ V₂ V₃ : Finset V} (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) (hu : u ∈ V₂) :
    (G.cutVertexGraft v₀ u (V₃ : Set V)).Connected :=
  connected_cutVertexGraft_of_cut h.1 h.2.2.2.1 (Finset.disjoint_left.mp h.2.2.2.2.2.2.1 hu)
    (fun _ ha hav _ hb ↦ h.no_edge_to_third ha hav hb)

/-- A finite tree remains a tree after a three-way cut-vertex graft moving `V₃` to `u ∈ V₂`. -/
theorem IsTree.cutVertexGraft [Finite V] {G : SimpleGraph V} (hT : G.IsTree) {v₀ u : V}
    {V₁ V₂ V₃ : Finset V} (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) (hu : u ∈ V₂) :
    (G.cutVertexGraft v₀ u (V₃ : Set V)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨h.connected_cutVertexGraft hu, ?_⟩
  rw [← (isTree_iff_connected_and_card.mp hT).2]
  congr 1
  exact card_edgeSet_cutVertexGraft (S := (V₃ : Set V)) h.2.2.2.1
    (Finset.disjoint_left.mp h.2.2.2.2.2.2.1 hu)
    (fun w hw ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu w hw)

/-- Distances within `V \ V₃` (`{v₀} ∪ V₁ ∪ V₂`) are unchanged by `cutVertexGraft`. -/
theorem IsCutVertexDecomp.dist_cutVertexGraft_of_notMem {G : SimpleGraph V} {v₀ u : V}
    {V₁ V₂ V₃ : Finset V} (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) (hu : u ∈ V₂)
    {a b : V} (ha : a ∉ V₃) (hb : b ∉ V₃) :
    (G.cutVertexGraft v₀ u (V₃ : Set V)).dist a b = G.dist a b :=
  dist_cutVertexGraft_of_notMem_of_cut h.1 h.2.2.2.1
    (Finset.disjoint_left.mp h.2.2.2.2.2.2.1 hu)
    (fun _ hx hxv _ hy ↦ h.no_edge_to_third hx hxv hy) ha hb

/-- Distances within `V₃` are unchanged by `cutVertexGraft`. -/
theorem IsCutVertexDecomp.dist_cutVertexGraft_of_mem_third {G : SimpleGraph V}
    {v₀ u : V} {V₁ V₂ V₃ : Finset V} (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) (hu : u ∈ V₂)
    {a b : V} (ha : a ∈ V₃) (hb : b ∈ V₃) :
    (G.cutVertexGraft v₀ u (V₃ : Set V)).dist a b = G.dist a b := by
  classical
  have hd := dist_cutVertexGraft_in_of_cut h.1 (v₀ := v₀) (u := u) (S := (V₃ : Set V))
    h.2.2.2.1 (Finset.disjoint_left.mp h.2.2.2.2.2.2.1 hu)
    (fun _ hx hxv _ hy ↦ h.no_edge_to_third hx hxv hy) (Or.inr ha) (Or.inr hb)
  simpa only [Finset.mem_coe, ha, hb, ↓reduceIte] using hd

private lemma IsCutVertexDecomp.dist_cutVertexGraft_third_out {G : SimpleGraph V}
    {v₀ u : V} {V₁ V₂ V₃ : Finset V} (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) (hu : u ∈ V₂)
    {a b : V} (ha : a ∈ V₃) (hb : b ∉ V₃) :
    (G.cutVertexGraft v₀ u (V₃ : Set V)).dist a b = G.dist a v₀ + G.dist u b := by
  classical
  have hcut' : ∀ x y : V, (G.cutVertexGraft v₀ u (V₃ : Set V)).Adj x y →
      x ∈ (V₃ : Set V) → y ∉ (V₃ : Set V) → x = u ∨ y = u := by
    intro x y hxy hx hy
    rcases (cutVertexGraft_adj G v₀ u (V₃ : Set V) x y).mp hxy with
        ⟨_, ⟨hG_xy, _, h2⟩ | ⟨rfl, hy', _⟩ | ⟨rfl, _, _⟩⟩
    · by_cases hyv : y = v₀
      · exact absurd ⟨hyv, hx⟩ h2
      · exact absurd hG_xy.symm (h.no_edge_to_third hy hyv hx)
    · exact absurd hy' hy
    · exact Or.inr rfl
  have hd' := dist_eq_add_of_cut_boundary (h.connected_cutVertexGraft hu) (V₃ : Set V) u hcut' ha hb
  have hau : (G.cutVertexGraft v₀ u (V₃ : Set V)).dist a u = G.dist a v₀ := by
    have hd := dist_cutVertexGraft_in_of_cut h.1 (v₀ := v₀) (u := u) (S := (V₃ : Set V))
      h.2.2.2.1 (Finset.disjoint_left.mp h.2.2.2.2.2.2.1 hu)
      (fun _ hx hxv _ hy ↦ h.no_edge_to_third hx hxv hy) (Or.inr ha) (Or.inl rfl)
    simpa only [Finset.mem_coe, ha, h.2.2.2.1, ↓reduceIte] using hd
  rw [hd', hau, h.dist_cutVertexGraft_of_notMem hu (Finset.disjoint_left.mp h.2.2.2.2.2.2.1 hu) hb]

private lemma IsCutVertexDecomp.dist_third_out {G : SimpleGraph V}
    {v₀ : V} {V₁ V₂ V₃ : Finset V} (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃)
    {a b : V} (ha : a ∈ V₃) (hb : b ∉ V₃) :
    G.dist a b = G.dist a v₀ + G.dist v₀ b :=
  dist_eq_add_of_cut_boundary h.1 (V₃ : Set V) v₀
    (fun _ y hxy hx hy ↦ by
      by_cases hyv : y = v₀
      · exact Or.inr hyv
      · exact absurd hxy.symm (h.no_edge_to_third hy hyv hx))
    ha hb

/-- For `a ∈ V₃` and `b ∈ insert v₀ V₁`, grafting `V₃` onto `u ∈ V₂` increases `dist a b` by
exactly `G.dist u v₀`. -/
theorem IsCutVertexDecomp.dist_cutVertexGraft_third_first [DecidableEq V]
    {G : SimpleGraph V} {v₀ u : V} {V₁ V₂ V₃ : Finset V}
    (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) (hu : u ∈ V₂)
    {a b : V} (ha : a ∈ V₃) (hb : b ∈ insert v₀ V₁) :
    (G.cutVertexGraft v₀ u (V₃ : Set V)).dist a b = G.dist a b + G.dist u v₀ := by
  have hb_not_V₃ : b ∉ V₃ :=
    (Finset.mem_insert.mp hb).elim (fun e ↦ e ▸ h.2.2.2.1)
      (fun hb₁ ↦ Finset.disjoint_left.mp h.2.2.2.2.2.1 hb₁)
  rw [h.dist_cutVertexGraft_third_out hu ha hb_not_V₃, h.dist_third_out ha hb_not_V₃]
  have hb_not_V₂ : b ∉ V₂ :=
    (Finset.mem_insert.mp hb).elim (fun e ↦ e ▸ h.2.2.1)
      (fun hb₁ ↦ Finset.disjoint_left.mp h.2.2.2.2.1 hb₁)
  have hcut₂ : ∀ x y : V, G.Adj x y → x ∈ (V₂ : Set V) → y ∉ (V₂ : Set V) → x = v₀ ∨ y = v₀ := by
    intro x y hxy hx hy
    rcases h.2.2.2.2.2.2.2.1 y with rfl | hy₁ | hy₂ | hy₃
    exacts [Or.inr rfl, absurd hxy.symm (h.2.2.2.2.2.2.2.2.2.2.2.1 y hy₁ x hx),
      absurd hy₂ hy, absurd hxy (h.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx y hy₃)]
  have hub := dist_eq_add_of_cut_boundary h.1 (V₂ : Set V) v₀ hcut₂ hu hb_not_V₂
  omega

/-- For `a ∈ V₃` and `b ∈ V₂`, grafting `V₃` onto `u ∈ V₂` decreases `dist a b` by at most
`G.dist u v₀`. -/
theorem IsCutVertexDecomp.dist_cutVertexGraft_third_second_ge {G : SimpleGraph V}
    {v₀ u : V} {V₁ V₂ V₃ : Finset V} (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) (hu : u ∈ V₂)
    {a b : V} (ha : a ∈ V₃) (hb : b ∈ V₂) :
    -((G.dist u v₀ : ℝ)) ≤
      ((G.cutVertexGraft v₀ u (V₃ : Set V)).dist a b : ℝ) - (G.dist a b : ℝ) := by
  have hb_not_V₃ : b ∉ V₃ := Finset.disjoint_left.mp h.2.2.2.2.2.2.1 hb
  rw [h.dist_cutVertexGraft_third_out hu ha hb_not_V₃, h.dist_third_out ha hb_not_V₃]
  have htri : G.dist v₀ b ≤ G.dist u v₀ + G.dist u b := by
    rw [G.dist_comm (u := u) (v := v₀)]; exact h.1.dist_triangle
  have htriR : (G.dist v₀ b : ℝ) ≤ (G.dist u v₀ : ℝ) + (G.dist u b : ℝ) := by exact_mod_cast htri
  push_cast; linarith

/-! #### Main Theorem 2: Strict increase of `ρ_Q` under three-way cut-vertex grafting -/

/-- **Strict increase under three-way cut-vertex grafting**: let `G` admit a three-way cut-vertex
decomposition `G.IsCutVertexDecomp v₀ V₁ V₂ V₃`, let `u ∈ V₂`, and let
`x := h.1.distSignlessLapPerronVec` be the Perron vector of `Q_D(G)`. If
`∑ a ∈ V₃, ∑ b ∈ insert v₀ V₂, (x a + x b) ^ 2 ≤ ∑ a ∈ V₃, ∑ b ∈ insert v₀ V₁, (x a + x b) ^ 2`,
then `G.distSignlessLapSpectralRadius` is strictly less than
`(G.cutVertexGraft v₀ u (V₃ : Set V)).distSignlessLapSpectralRadius`. -/
theorem IsCutVertexDecomp.distSignlessLapSpectralRadius_lt_cutVertexGraft [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {v₀ u : V} {V₁ V₂ V₃ : Finset V}
    (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) (hu : u ∈ V₂)
    (hsum :
      ∑ a ∈ V₃, ∑ b ∈ insert v₀ V₂,
        (h.1.distSignlessLapPerronVec a + h.1.distSignlessLapPerronVec b) ^ 2 ≤
      ∑ a ∈ V₃, ∑ b ∈ insert v₀ V₁,
        (h.1.distSignlessLapPerronVec a + h.1.distSignlessLapPerronVec b) ^ 2) :
    G.distSignlessLapSpectralRadius <
      (G.cutVertexGraft v₀ u (V₃ : Set V)).distSignlessLapSpectralRadius := by
  have hG : G.Connected := h.1
  let x : V → ℝ := hG.distSignlessLapPerronVec
  have hv₂ : v₀ ∉ V₂ := h.2.2.1
  have hv₃ : v₀ ∉ V₃ := h.2.2.2.1
  have hd₁₂ : Disjoint V₁ V₂ := h.2.2.2.2.1
  have hd₁₃ : Disjoint V₁ V₃ := h.2.2.2.2.2.1
  have hd₂₃ : Disjoint V₂ V₃ := h.2.2.2.2.2.2.1
  have hd_pos : 0 < (G.dist u v₀ : ℝ) :=
    Nat.cast_pos.mpr (hG.pos_dist_of_ne fun h' ↦ hv₂ (h' ▸ hu))
  refine distSignlessLapSpectralRadius_lt_of_dotProduct_sub_pos
    hG.distSignlessLapPerronVec_dotProduct_self hG.distSignlessLapMatrix_mulVec_perronVec ?_
  rw [dotProduct_sub_distSignlessLapMatrix_mulVec]
  let f : V → V → ℝ := fun p q ↦
    (((G.cutVertexGraft v₀ u (V₃ : Set V)).dist p q : ℝ) - (G.dist p q : ℝ)) * (x p + x q) ^ 2
  have hdisj_W₁_V₂ : Disjoint (insert v₀ V₁) V₂ := Finset.disjoint_insert_left.mpr ⟨hv₂, hd₁₂⟩
  have hdisj_V₃ : Disjoint V₃ (insert v₀ V₁ ∪ V₂) :=
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_insert_left.mpr ⟨hv₃, hd₁₃⟩, hd₂₃⟩).symm
  have huniv : (Finset.univ : Finset V) = V₃ ∪ (insert v₀ V₁ ∪ V₂) := by
    ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, true_iff]
    rcases h.2.2.2.2.2.2.2.1 w with rfl | h1 | h2 | h3
    exacts [Or.inr (Or.inl (Or.inl rfl)), Or.inr (Or.inl (Or.inr h1)), Or.inr (Or.inr h2),
      Or.inl h3]
  have hdouble :
      (∑ p : V, ∑ q : V, f p q) =
        2 * ∑ a ∈ V₃, ((∑ b ∈ insert v₀ V₁, f a b) + ∑ b ∈ V₂, f a b) := by
    rw [sum_univ_bipartition_symm hdisj_V₃ huniv
      (fun p q ↦ by simp only [f, G.dist_comm, (G.cutVertexGraft v₀ u (V₃ : Set V)).dist_comm,
        add_comm])
      (fun a ha b hb ↦ by
        simp only [f, h.dist_cutVertexGraft_of_mem_third hu ha hb, sub_self, zero_mul])
      (fun p hp q hq ↦ by
        simp only [f, h.dist_cutVertexGraft_of_notMem hu (Finset.disjoint_right.mp hdisj_V₃ hp)
          (Finset.disjoint_right.mp hdisj_V₃ hq), sub_self, zero_mul])]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_union hdisj_W₁_V₂
  change 0 < (∑ p : V, ∑ q : V, f p q) / 2
  rw [hdouble, mul_div_cancel_left₀ _ two_ne_zero]
  have hterm_ge : ∀ a ∈ V₃,
      (G.dist u v₀ : ℝ) *
          ((∑ b ∈ insert v₀ V₁, (x a + x b) ^ 2) - ∑ b ∈ V₂, (x a + x b) ^ 2) ≤
        (∑ b ∈ insert v₀ V₁, f a b) + ∑ b ∈ V₂, f a b := fun a ha ↦ by
    have h1 : ∑ b ∈ insert v₀ V₁, f a b =
        (G.dist u v₀ : ℝ) * ∑ b ∈ insert v₀ V₁, (x a + x b) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ by
        simp only [f, h.dist_cutVertexGraft_third_first hu ha hb, Nat.cast_add, add_sub_cancel_left]
    have h2 : -((G.dist u v₀ : ℝ) * ∑ b ∈ V₂, (x a + x b) ^ 2) ≤ ∑ b ∈ V₂, f a b := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun b hb ↦ by
        simpa only [f, neg_mul] using
          mul_le_mul_of_nonneg_right (h.dist_cutVertexGraft_third_second_ge hu ha hb)
            (sq_nonneg (x a + x b))
    rw [h1, mul_sub]; linarith
  have hstep1 := Finset.sum_le_sum hterm_ge
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hstep1
  have hW₂_split :
      ∑ a ∈ V₃, ∑ b ∈ insert v₀ V₂, (x a + x b) ^ 2 =
        (∑ a ∈ V₃, (x a + x v₀) ^ 2) + ∑ a ∈ V₃, ∑ b ∈ V₂, (x a + x b) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_insert hv₂
  obtain ⟨a₀, ha₀⟩ := h.2.2.2.2.2.2.2.2.2.2.1
  have hdiag_pos : 0 < ∑ a ∈ V₃, (x a + x v₀) ^ 2 :=
    lt_of_lt_of_le
      (sq_pos_of_pos (add_pos (hG.distSignlessLapPerronVec_pos a₀)
        (hG.distSignlessLapPerronVec_pos v₀)))
      (Finset.single_le_sum (f := fun a ↦ (x a + x v₀) ^ 2) (fun _ _ ↦ sq_nonneg _) ha₀)
  have hsum' :
      ∑ a ∈ V₃, ∑ b ∈ insert v₀ V₂, (x a + x b) ^ 2 ≤
        ∑ a ∈ V₃, ∑ b ∈ insert v₀ V₁, (x a + x b) ^ 2 := hsum
  have hinner_pos :
      0 < (∑ a ∈ V₃, ∑ b ∈ insert v₀ V₁, (x a + x b) ^ 2) -
          ∑ a ∈ V₃, ∑ b ∈ V₂, (x a + x b) ^ 2 := by linarith
  exact lt_of_lt_of_le (mul_pos hd_pos hinner_pos) hstep1

/-- **Symmetric dichotomy corollary of three-way cut-vertex grafting**: for any three-way
decomposition `G.IsCutVertexDecomp v₀ V₁ V₂ V₃` and any target vertices `u₁ ∈ V₁` and `u₂ ∈ V₂`,
at least one of the two grafts (moving `V₃` from `v₀` to `u₂`, or moving `V₃` from `v₀` to `u₁`)
strictly increases `SimpleGraph.distSignlessLapSpectralRadius`. -/
theorem IsCutVertexDecomp.distSignlessLapSpectralRadius_lt_cutVertexGraft_or [Fintype V]
    {G : SimpleGraph V} {v₀ u₁ u₂ : V} {V₁ V₂ V₃ : Finset V}
    (h : G.IsCutVertexDecomp v₀ V₁ V₂ V₃) (hu₁ : u₁ ∈ V₁) (hu₂ : u₂ ∈ V₂) :
    G.distSignlessLapSpectralRadius <
        (G.cutVertexGraft v₀ u₂ (V₃ : Set V)).distSignlessLapSpectralRadius ∨
      G.distSignlessLapSpectralRadius <
        (G.cutVertexGraft v₀ u₁ (V₃ : Set V)).distSignlessLapSpectralRadius := by
  classical
  rcases le_total
    (∑ a ∈ V₃, ∑ b ∈ insert v₀ V₂,
      (h.1.distSignlessLapPerronVec a + h.1.distSignlessLapPerronVec b) ^ 2)
    (∑ a ∈ V₃, ∑ b ∈ insert v₀ V₁,
      (h.1.distSignlessLapPerronVec a + h.1.distSignlessLapPerronVec b) ^ 2) with hle | hle
  · exact Or.inl (h.distSignlessLapSpectralRadius_lt_cutVertexGraft hu₂ hle)
  · exact Or.inr (h.symm.distSignlessLapSpectralRadius_lt_cutVertexGraft hu₁ hle)

end CutVertexGraft

/-! ### 3. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for cut-edge `C`-transformation: on `pathGraph 4` (`P₄`),
contracting the middle bridge `(1, 2)` onto `1` (with pendant leaf `0` at `1`) strictly decreases
`distSignlessLapSpectralRadius` (producing a star `K_{1,3}`). -/
theorem distSignlessLapSpectralRadius_cutEdgeCTransform_pathGraph_four_lt :
    ((pathGraph 4).cutEdgeCTransform (1 : Fin 4) (2 : Fin 4)).distSignlessLapSpectralRadius <
      (pathGraph 4).distSignlessLapSpectralRadius := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have h0_leaf : (pathGraph 4).IsLeaf (0 : Fin 4) := by
    refine ⟨(1 : Fin 4), by decide, fun w hw ↦ ?_⟩
    fin_cases w <;> simp_all [pathGraph_adj]
  have h2_not_leaf : ¬ (pathGraph 4).IsLeaf (2 : Fin 4) := fun h ↦
    absurd (h.eq_of_adj (u := 1) (w := 3) (by decide) (by decide)) (by decide)
  exact hT.distSignlessLapSpectralRadius_cutEdgeCTransform_lt
    (by decide) h2_not_leaf (by decide) h0_leaf

/-- Sharpness witness for `¬ G.IsLeaf v` in `distSignlessLapSpectralRadius_cutEdgeCTransform_lt`:
on `pathGraph 3` (`P₃`), contracting the pendant edge `(1, 2)` leaves the graph unchanged, so
`ρ_Q` does not strictly decrease. -/
theorem not_distSignlessLapSpectralRadius_cutEdgeCTransform_pathGraph_three_lt :
    ¬ (((pathGraph 3).cutEdgeCTransform (1 : Fin 3) (2 : Fin 3)).distSignlessLapSpectralRadius <
      (pathGraph 3).distSignlessLapSpectralRadius) := by
  have heq : (pathGraph 3).cutEdgeCTransform (1 : Fin 3) (2 : Fin 3) = pathGraph 3 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [cutEdgeCTransform_adj, pathGraph_adj]
  rw [heq]; exact lt_irrefl _

/-- Concrete `[Nontrivial]` positive witness for `SimpleGraph.IsCutVertexDecomp`: the star `K_{1,3}`
on `Fin 4` centered at `0` decomposes into three singleton branches `{1}`, `{2}`, `{3}`. -/
theorem exists_isCutVertexDecomp_fin_four :
    ∃ (G : SimpleGraph (Fin 4)) (v₀ : Fin 4) (V₁ V₂ V₃ : Finset (Fin 4)),
      G.IsCutVertexDecomp v₀ V₁ V₂ V₃ := by
  let S : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b ↦ a = 0 ∧ b ≠ 0
  refine ⟨S, 0, {1}, {2}, {3}, ?_⟩
  rw [isCutVertexDecomp_iff]
  have hconn : S.Connected := ⟨fun a b ↦ by
    have h0 : ∀ x : Fin 4, S.Reachable 0 x := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact Reachable.rfl
      · exact Adj.reachable (by simp [S, hx, Ne.symm hx])
    exact (h0 a).symm.trans (h0 b)⟩
  refine ⟨hconn, by decide, by decide, by decide, by decide, by decide, by decide,
    fun x ↦ by fin_cases x <;> decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro a ha b hb; fin_cases a <;> fin_cases b <;> simp_all [S]
  · intro a ha b hb; fin_cases a <;> fin_cases b <;> simp_all [S]
  · intro a ha b hb; fin_cases a <;> fin_cases b <;> simp_all [S]

/-- Concrete `[Nontrivial]` negative witness for `SimpleGraph.IsCutVertexDecomp`: the complete graph
`⊤` (`K₄`) on `Fin 4` admits no three-way cut-vertex decomposition because every pair of distinct
vertices is adjacent. -/
theorem not_isCutVertexDecomp_completeGraph_fin_four :
    ¬ ∃ (v₀ : Fin 4) (V₁ V₂ V₃ : Finset (Fin 4)),
      (⊤ : SimpleGraph (Fin 4)).IsCutVertexDecomp v₀ V₁ V₂ V₃ := by
  rintro ⟨v₀, V₁, V₂, V₃, h⟩
  rcases h with ⟨_, _, _, _, hd₁₂, _, _, _, ⟨a, ha⟩, ⟨b, hb⟩, _, h₁₂, _, _⟩
  exact h₁₂ a ha b hb (Finset.disjoint_left.mp hd₁₂ ha |> fun hnb hab ↦ hnb (hab ▸ hb))

end Witnesses

end SimpleGraph
