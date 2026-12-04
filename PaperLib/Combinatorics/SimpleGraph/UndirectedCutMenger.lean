/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Basic
public import PaperLib.Combinatorics.Network.DirectedImmersion
public import TauCeti.Combinatorics.Network.Menger.Edge
public import TauCeti.Combinatorics.Network.SetFlow

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Undirected Cut-Size Menger Duality in Serre Graphs

This module develops undirected (geometric-edge-disjoint) path connectivity and unconditional
cut-size Menger duality for Serre graphs `Γ : SerreGraph.{u, v}`, allowing loops and parallel
edges.

* **Geometric edges of walks (`GeomWalks`)**: `revHom`, `geomEdges`, `nodup_geomEdges_of_isPath`,
  `reverseWalk`, `HasUndirectedEdgeDisjointPaths`, simple-path equivalence, and symmetry.
* **Geometric cut edges and undirected cut size (`CutSize`)**: `IsCutEdge`, `undirectedCutSize`,
  `cutSize_toQuiver_eq`, complement invariance, and submodularity.
* **Undirected cut-size Menger duality (`MengerDuality`)**: Cancelling antiparallel flow
  `min (f e) (f (rev e))` from a maximum integral `A`–`B` flow (`SetFlow.exists_val_eq_arrowSum`)
  preserves excesses and total value while eliminating opposing flow on every geometric edge.
  Applying `SetFlow.exists_paths_card_eq_val` yields `exists_undirected_paths_cutSize_eq`, weak
  duality, and both cut-size and geometric-separator equivalences under standard Lean axioms only.
* **Non-vacuity witnesses (`Witnesses`)**: Explicit witnesses on `SerreGraph.segment`, a 4-vertex
  diamond graph, and a 3-vertex parallel-edge bottleneck graph.
-/

public section

namespace TauCeti.SerreGraph

open Finset

universe u v

/-! ### 1. Geometric Edges of Walks and Undirected Edge-Disjoint Paths -/

section GeomWalks

/-- Reverse a directed arrow in `Γ.toQuiver.Hom` using the Serre dart involution `Γ.rev`. -/
def revHom (Γ : SerreGraph.{u, v}) {x y : Γ.V} (e : Γ.toQuiver.Hom x y) : Γ.toQuiver.Hom y x :=
  ⟨Γ.rev e.1, (Γ.src_rev e.1).trans e.2.2, (Γ.tgt_rev e.1).trans e.2.1⟩

theorem revHom_def (Γ : SerreGraph.{u, v}) {x y : Γ.V} (e : Γ.toQuiver.Hom x y) :
    Γ.revHom e = ⟨Γ.rev e.1, (Γ.src_rev e.1).trans e.2.2, (Γ.tgt_rev e.1).trans e.2.1⟩ :=
  (rfl)

@[simp]
theorem revHom_coe (Γ : SerreGraph.{u, v}) {x y : Γ.V} (e : Γ.toQuiver.Hom x y) :
    (Γ.revHom e).1 = Γ.rev e.1 := (rfl)

@[simp]
theorem revHom_revHom (Γ : SerreGraph.{u, v}) {x y : Γ.V} (e : Γ.toQuiver.Hom x y) :
    Γ.revHom (Γ.revHom e) = e := Subtype.ext (Γ.rev_rev e.1)

/-- The list of geometric edges traversed by a directed walk in a Serre graph. -/
def geomEdges (Γ : SerreGraph.{u, v}) {s t : Γ.V} (p : ArrowWalk Γ.toQuiver.Hom s t) :
    List Γ.GeomEdge :=
  p.arrows.map fun a ↦ Γ.toGeomEdge a.2.2.1

theorem geomEdges_def (Γ : SerreGraph.{u, v}) {s t : Γ.V} (p : ArrowWalk Γ.toQuiver.Hom s t) :
    Γ.geomEdges p = p.arrows.map fun a ↦ Γ.toGeomEdge a.2.2.1 := (rfl)

@[simp]
theorem geomEdges_nil (Γ : SerreGraph.{u, v}) (s : Γ.V) :
    Γ.geomEdges (ArrowWalk.nil s) = [] := by simp [geomEdges_def]

@[simp]
theorem geomEdges_cons (Γ : SerreGraph.{u, v}) {s t x : Γ.V} (p : ArrowWalk Γ.toQuiver.Hom s t)
    (e : Γ.toQuiver.Hom t x) :
    Γ.geomEdges (p.cons e) = Γ.geomEdges p ++ [Γ.toGeomEdge e.1] := by simp [geomEdges_def]

@[simp]
theorem geomEdges_comp (Γ : SerreGraph.{u, v}) {s t x : Γ.V} (p : ArrowWalk Γ.toQuiver.Hom s t)
    (q : ArrowWalk Γ.toQuiver.Hom t x) :
    Γ.geomEdges (p.comp q) = Γ.geomEdges p ++ Γ.geomEdges q := by simp [geomEdges_def]

@[simp]
theorem length_geomEdges (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    (p : ArrowWalk Γ.toQuiver.Hom s t) :
    (Γ.geomEdges p).length = p.length := by simp [geomEdges_def]

@[simp]
theorem geomEdges_eq_nil_iff (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    {p : ArrowWalk Γ.toQuiver.Hom s t} : Γ.geomEdges p = [] ↔ p.length = 0 := by
  simp [geomEdges_def]

theorem mem_geomEdges_iff (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    (p : ArrowWalk Γ.toQuiver.Hom s t) {g : Γ.GeomEdge} :
    g ∈ Γ.geomEdges p ↔ ∃ a ∈ p.arrows, Γ.toGeomEdge a.2.2.1 = g := by simp [geomEdges_def]

theorem geomEdges_subset_of_arrows_subset (Γ : SerreGraph.{u, v}) {s₁ t₁ s₂ t₂ : Γ.V}
    {p : ArrowWalk Γ.toQuiver.Hom s₁ t₁} {q : ArrowWalk Γ.toQuiver.Hom s₂ t₂}
    (h : p.arrows ⊆ q.arrows) : Γ.geomEdges p ⊆ Γ.geomEdges q := by
  simpa only [geomEdges_def] using List.map_subset _ h

/-- A walk that traverses no geometric edge twice is a directed trail. -/
theorem isTrail_of_nodup_geomEdges (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    {p : ArrowWalk Γ.toQuiver.Hom s t} (hp : (Γ.geomEdges p).Nodup) : p.IsTrail := by
  rw [ArrowWalk.isTrail_iff]
  exact List.Nodup.of_map _ (by simpa only [geomEdges_def] using hp)

private lemma arrow_eq_of_dart_eq (Γ : SerreGraph.{u, v})
    {a₁ a₂ : Σ x y : Γ.V, Γ.toQuiver.Hom x y} (h : a₁.2.2.1 = a₂.2.2.1) : a₁ = a₂ := by
  rcases a₁ with ⟨u₁, v₁, ⟨d₁, hs₁, ht₁⟩⟩
  rcases a₂ with ⟨u₂, v₂, ⟨d₂, hs₂, ht₂⟩⟩
  dsimp only at h hs₁ ht₁ hs₂ ht₂; subst h
  obtain rfl : u₁ = u₂ := hs₁.symm.trans hs₂
  obtain rfl : v₁ = v₂ := ht₁.symm.trans ht₂; rfl

private lemma not_arcLt_rev_of_isPath (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    {p : ArrowWalk Γ.toQuiver.Hom s t} (hp : p.IsPath)
    {a₁ a₂ : Σ x y : Γ.V, Γ.toQuiver.Hom x y}
    (ha₁ : a₁ ∈ p.arrows) (hlt : p.ArcLt a₁ a₂) (hrev : a₂.2.2.1 = Γ.rev a₁.2.2.1) : False := by
  have hsplit : p = (p.prefixBefore ha₁).comp
      (((ArrowWalk.nil a₁.1).cons a₁.2.2).comp (p.suffixAfter ha₁)) := by
    rw [← ArrowWalk.suffixFrom_def, ArrowWalk.prefixBefore_comp_suffixFrom]
  have hv : p.vertices =
      (p.prefixBefore ha₁).vertices.dropLast ++ a₁.1 :: (p.suffixAfter ha₁).vertices := by
    conv_lhs => rw [hsplit]
    rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
  have hnodup : (a₁.1 :: (p.suffixAfter ha₁).vertices).Nodup :=
    List.Nodup.of_append_right (hv ▸ (ArrowWalk.isPath_def p).1 hp)
  have ha₂_suf : a₂ ∈ (p.suffixAfter ha₁).arrows :=
    (hp.isTrail.mem_arrows_suffixAfter_iff ha₁).2 hlt
  have hsrc : a₂.2.1 = a₁.1 :=
    a₂.2.2.2.2.symm.trans ((congrArg Γ.tgt hrev).trans ((Γ.tgt_rev _).trans a₁.2.2.2.1))
  exact (List.nodup_cons.1 hnodup).1 (by
    simpa only [hsrc] using ArrowWalk.target_mem_vertices_of_mem_arrows (p.suffixAfter ha₁) ha₂_suf)

/-- Every directed simple path in a Serre graph traverses each geometric edge at most once. -/
theorem nodup_geomEdges_of_isPath (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    {p : ArrowWalk Γ.toQuiver.Hom s t} (hp : p.IsPath) : (Γ.geomEdges p).Nodup := by
  rw [geomEdges_def, List.nodup_map_iff_inj_on hp.nodup_arrows]
  intro a₁ ha₁ a₂ ha₂ heq
  rcases (Γ.toGeomEdge_eq_toGeomEdge_iff).1 heq with h | h
  · exact arrow_eq_of_dart_eq Γ h.symm
  · rcases ArrowWalk.arcLt_trichotomous p ha₁ ha₂ with hlt | rfl | hgt
    · exact (not_arcLt_rev_of_isPath Γ hp ha₁ hlt h).elim
    · rfl
    · have hrev : a₁.2.2.1 = Γ.rev a₂.2.2.1 := by
        simpa only [Γ.rev_rev] using congrArg Γ.rev h.symm
      exact (not_arcLt_rev_of_isPath Γ hp ha₂ hgt hrev).elim

/-- Reverse a directed walk in a Serre graph by reversing every dart. -/
def reverseWalk (Γ : SerreGraph.{u, v}) {s : Γ.V} :
    ∀ {t : Γ.V}, ArrowWalk Γ.toQuiver.Hom s t → ArrowWalk Γ.toQuiver.Hom t s
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    ((ArrowWalk.nil _).cons (Γ.revHom e)).comp (Γ.reverseWalk p)

@[simp]
theorem reverseWalk_nil (Γ : SerreGraph.{u, v}) (s : Γ.V) :
    Γ.reverseWalk (ArrowWalk.nil s) = ArrowWalk.nil s := (rfl)

@[simp]
theorem reverseWalk_cons (Γ : SerreGraph.{u, v}) {s t x : Γ.V}
    (p : ArrowWalk Γ.toQuiver.Hom s t) (e : Γ.toQuiver.Hom t x) :
    Γ.reverseWalk (p.cons e) = ((ArrowWalk.nil x).cons (Γ.revHom e)).comp (Γ.reverseWalk p) :=
  (rfl)

@[simp]
theorem reverseWalk_comp (Γ : SerreGraph.{u, v}) {s t x : Γ.V}
    (p : ArrowWalk Γ.toQuiver.Hom s t) (q : ArrowWalk Γ.toQuiver.Hom t x) :
    Γ.reverseWalk (p.comp q) = (Γ.reverseWalk q).comp (Γ.reverseWalk p) := by
  induction q with
  | nil => rw [reverseWalk_nil]; exact (@Quiver.Path.nil_comp Γ.V ⟨Γ.toQuiver.Hom⟩ _ _ _).symm
  | cons q e ih =>
    change Γ.reverseWalk ((p.comp q).cons e) = _
    rw [reverseWalk_cons, ih, reverseWalk_cons]
    exact (@Quiver.Path.comp_assoc Γ.V ⟨Γ.toQuiver.Hom⟩ _ _ _ _ _ _ _).symm

@[simp]
theorem reverseWalk_reverseWalk (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    (p : ArrowWalk Γ.toQuiver.Hom s t) : Γ.reverseWalk (Γ.reverseWalk p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [reverseWalk_cons, reverseWalk_comp, ih, reverseWalk_cons, reverseWalk_nil, revHom_revHom]
    rfl

@[simp]
theorem geomEdges_reverseWalk (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    (p : ArrowWalk Γ.toQuiver.Hom s t) :
    Γ.geomEdges (Γ.reverseWalk p) = (Γ.geomEdges p).reverse := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [reverseWalk_cons, geomEdges_comp, geomEdges_cons, geomEdges_nil, List.nil_append,
      ih, geomEdges_cons, List.reverse_append, List.reverse_singleton, revHom_coe, Γ.toGeomEdge_rev]

theorem nodup_geomEdges_reverseWalk_iff (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    (p : ArrowWalk Γ.toQuiver.Hom s t) :
    (Γ.geomEdges (Γ.reverseWalk p)).Nodup ↔ (Γ.geomEdges p).Nodup := by
  rw [geomEdges_reverseWalk, List.nodup_reverse]

@[simp]
theorem vertices_reverseWalk (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    (p : ArrowWalk Γ.toQuiver.Hom s t) :
    (Γ.reverseWalk p).vertices = p.vertices.reverse := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [reverseWalk_cons, ArrowWalk.vertices_nil_cons_comp, ih, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

@[simp]
theorem isPath_reverseWalk_iff (Γ : SerreGraph.{u, v}) {s t : Γ.V}
    (p : ArrowWalk Γ.toQuiver.Hom s t) : (Γ.reverseWalk p).IsPath ↔ p.IsPath := by
  rw [ArrowWalk.isPath_def, ArrowWalk.isPath_def, vertices_reverseWalk, List.nodup_reverse]

/-- There exist `k` geometric-edge-disjoint trails in `Γ` from `A` to `B`. -/
def HasUndirectedEdgeDisjointPaths (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) (k : ℕ) : Prop :=
  ∃ (a b : Fin k → Γ.V) (P : ∀ i, ArrowWalk Γ.toQuiver.Hom (a i) (b i)),
    (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (Γ.geomEdges (P i)).Nodup) ∧
    Pairwise fun i j ↦ (Γ.geomEdges (P i)).Disjoint (Γ.geomEdges (P j))

theorem hasUndirectedEdgeDisjointPaths_def (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) (k : ℕ) :
    Γ.HasUndirectedEdgeDisjointPaths A B k =
      (∃ (a b : Fin k → Γ.V) (P : ∀ i, ArrowWalk Γ.toQuiver.Hom (a i) (b i)),
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (Γ.geomEdges (P i)).Nodup) ∧
        Pairwise fun i j ↦ (Γ.geomEdges (P i)).Disjoint (Γ.geomEdges (P j))) := (rfl)

@[grind =]
theorem hasUndirectedEdgeDisjointPaths_iff (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) (k : ℕ) :
    Γ.HasUndirectedEdgeDisjointPaths A B k ↔
      ∃ (a b : Fin k → Γ.V) (P : ∀ i, ArrowWalk Γ.toQuiver.Hom (a i) (b i)),
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (Γ.geomEdges (P i)).Nodup) ∧
        Pairwise fun i j ↦ (Γ.geomEdges (P i)).Disjoint (Γ.geomEdges (P j)) := Iff.rfl

@[simp]
theorem hasUndirectedEdgeDisjointPaths_zero (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) :
    Γ.HasUndirectedEdgeDisjointPaths A B 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0, fun i ↦ i.elim0⟩

theorem HasUndirectedEdgeDisjointPaths.anti {Γ : SerreGraph.{u, v}} {A B : Set Γ.V} {k l : ℕ}
    (hkl : k ≤ l) (h : Γ.HasUndirectedEdgeDisjointPaths A B l) :
    Γ.HasUndirectedEdgeDisjointPaths A B k := by
  obtain ⟨a, b, P, ha, hb, hnd, hdisj⟩ := h
  exact ⟨fun i ↦ a (Fin.castLE hkl i), fun i ↦ b (Fin.castLE hkl i),
    fun i ↦ P (Fin.castLE hkl i), fun i ↦ ha _, fun i ↦ hb _, fun i ↦ hnd _,
    hdisj.comp_of_injective (Fin.castLE_injective hkl)⟩

theorem HasUndirectedEdgeDisjointPaths.mono {Γ : SerreGraph.{u, v}} {A A' B B' : Set Γ.V}
    {k : ℕ} (hA : A ⊆ A') (hB : B ⊆ B') (h : Γ.HasUndirectedEdgeDisjointPaths A B k) :
    Γ.HasUndirectedEdgeDisjointPaths A' B' k := by
  obtain ⟨a, b, P, ha, hb, hnd, hdisj⟩ := h
  exact ⟨a, b, P, fun i ↦ hA (ha i), fun i ↦ hB (hb i), hnd, hdisj⟩

theorem hasUndirectedEdgeDisjointPaths_of_mem_inter (Γ : SerreGraph.{u, v}) {A B : Set Γ.V}
    {v : Γ.V} (hvA : v ∈ A) (hvB : v ∈ B) (k : ℕ) :
    Γ.HasUndirectedEdgeDisjointPaths A B k :=
  ⟨fun _ ↦ v, fun _ ↦ v, fun _ ↦ ArrowWalk.nil v, fun _ ↦ hvA, fun _ ↦ hvB,
    fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- `HasUndirectedEdgeDisjointPaths` is equivalently witnessed by arbitrary walks with pairwise
disjoint geometric-edge lists. -/
theorem hasUndirectedEdgeDisjointPaths_iff_exists_arrowWalk (Γ : SerreGraph.{u, v})
    (A B : Set Γ.V) (k : ℕ) :
    Γ.HasUndirectedEdgeDisjointPaths A B k ↔
      ∃ (a b : Fin k → Γ.V) (P : ∀ i, ArrowWalk Γ.toQuiver.Hom (a i) (b i)),
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
        Pairwise fun i j ↦ (Γ.geomEdges (P i)).Disjoint (Γ.geomEdges (P j)) := by
  refine ⟨fun ⟨a, b, P, ha, hb, _, hdisj⟩ ↦ ⟨a, b, P, ha, hb, hdisj⟩,
    fun ⟨a, b, P, ha, hb, hdisj⟩ ↦ ?_⟩
  have hpath (i : Fin k) := (P i).exists_isPath_arrows_subset
  exact ⟨a, b, fun i ↦ (hpath i).choose, ha, hb,
    fun i ↦ Γ.nodup_geomEdges_of_isPath (hpath i).choose_spec.1, fun i j hij g hg₁ hg₂ ↦
      hdisj hij (Γ.geomEdges_subset_of_arrows_subset (hpath i).choose_spec.2 hg₁)
        (Γ.geomEdges_subset_of_arrows_subset (hpath j).choose_spec.2 hg₂)⟩

/-- `HasUndirectedEdgeDisjointPaths` is equivalently witnessed by simple paths whose internal
vertices avoid `A ∪ B`. -/
theorem hasUndirectedEdgeDisjointPaths_iff_exists_isPath (Γ : SerreGraph.{u, v})
    (A B : Set Γ.V) (k : ℕ) :
    Γ.HasUndirectedEdgeDisjointPaths A B k ↔
      ∃ (a b : Fin k → Γ.V) (P : ∀ i, ArrowWalk Γ.toQuiver.Hom (a i) (b i)),
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
        Pairwise fun i j ↦ (Γ.geomEdges (P i)).Disjoint (Γ.geomEdges (P j)) := by
  refine ⟨fun ⟨a, b, P, ha, hb, _, hdisj⟩ ↦ ?_,
    fun ⟨a, b, P, ha, hb, hP, _, hdisj⟩ ↦
      ⟨a, b, P, ha, hb, fun i ↦ Γ.nodup_geomEdges_of_isPath (hP i), hdisj⟩⟩
  choose a' ha' b' hb' Q hQ _ hsub hint using
    fun i : Fin k ↦ ArrowWalk.exists_isPath_interior_notMem (P i) (ha i) (hb i)
  exact ⟨a', b', Q, ha', hb', hQ, hint, fun i j hij g hg₁ hg₂ ↦
    hdisj hij (Γ.geomEdges_subset_of_arrows_subset (hsub i) hg₁)
      (Γ.geomEdges_subset_of_arrows_subset (hsub j) hg₂)⟩

/-- Undirected edge-disjoint path connectivity is symmetric in the two terminal sets. -/
theorem hasUndirectedEdgeDisjointPaths_comm (Γ : SerreGraph.{u, v}) (A B : Set Γ.V) (k : ℕ) :
    Γ.HasUndirectedEdgeDisjointPaths A B k ↔ Γ.HasUndirectedEdgeDisjointPaths B A k := by
  have hdir : ∀ {S T : Set Γ.V},
      Γ.HasUndirectedEdgeDisjointPaths S T k → Γ.HasUndirectedEdgeDisjointPaths T S k := by
    rintro S T ⟨a, b, P, ha, hb, hnd, hdisj⟩
    refine ⟨b, a, fun i ↦ Γ.reverseWalk (P i), hb, ha,
      fun i ↦ (Γ.nodup_geomEdges_reverseWalk_iff (P i)).2 (hnd i), fun i j hij g hg₁ hg₂ ↦ ?_⟩
    rw [geomEdges_reverseWalk, List.mem_reverse] at hg₁ hg₂
    exact hdisj hij hg₁ hg₂
  exact ⟨hdir, hdir⟩

end GeomWalks

/-! ### 2. Geometric Cut Edges and Undirected Cut Size -/

section CutSize

/-- A geometric edge crosses `X` when a representing dart has source in `X` and target outside
`X`. -/
def IsCutEdge (Γ : SerreGraph.{u, v}) (X : Set Γ.V) (g : Γ.GeomEdge) : Prop :=
  ∃ d : Γ.E, Γ.toGeomEdge d = g ∧ Γ.src d ∈ X ∧ Γ.tgt d ∉ X

theorem isCutEdge_def (Γ : SerreGraph.{u, v}) (X : Set Γ.V) (g : Γ.GeomEdge) :
    Γ.IsCutEdge X g = (∃ d : Γ.E, Γ.toGeomEdge d = g ∧ Γ.src d ∈ X ∧ Γ.tgt d ∉ X) := (rfl)

theorem isCutEdge_toGeomEdge_iff (Γ : SerreGraph.{u, v}) (X : Set Γ.V) (d : Γ.E) :
    Γ.IsCutEdge X (Γ.toGeomEdge d) ↔
      (Γ.src d ∈ X ∧ Γ.tgt d ∉ X) ∨ (Γ.tgt d ∈ X ∧ Γ.src d ∉ X) := by
  constructor
  · rintro ⟨d', hd', hs, ht⟩
    rcases (Γ.toGeomEdge_eq_toGeomEdge_iff).1 hd'.symm with rfl | rfl
    · exact Or.inl ⟨hs, ht⟩
    · exact Or.inr ⟨by simpa only [src_rev] using hs, by simpa only [tgt_rev] using ht⟩
  · rintro (⟨hs, ht⟩ | ⟨ht, hs⟩)
    · exact ⟨d, rfl, hs, ht⟩
    · exact ⟨Γ.rev d, Γ.toGeomEdge_rev d, by simpa using ht, by simpa using hs⟩

@[simp]
theorem isCutEdge_compl (Γ : SerreGraph.{u, v}) (X : Set Γ.V) (g : Γ.GeomEdge) :
    Γ.IsCutEdge Xᶜ g ↔ Γ.IsCutEdge X g := by
  constructor <;> rintro ⟨d, rfl, hs, ht⟩ <;>
    exact ⟨Γ.rev d, Γ.toGeomEdge_rev d, by simpa using ht, by simpa using hs⟩

@[simp]
theorem isCutEdge_empty (Γ : SerreGraph.{u, v}) (g : Γ.GeomEdge) : ¬ Γ.IsCutEdge ∅ g :=
  fun ⟨_, _, hs, _⟩ ↦ hs

@[simp]
theorem isCutEdge_univ (Γ : SerreGraph.{u, v}) (g : Γ.GeomEdge) : ¬ Γ.IsCutEdge Set.univ g :=
  fun ⟨_, _, _, ht⟩ ↦ ht (Set.mem_univ _)

/-- The undirected cut size of a finite vertex set `X` in a finite Serre graph: the number of
geometric edges crossing `X`, realized via `TauCeti.cutSize Γ.toQuiver.Hom X`. -/
noncomputable def undirectedCutSize (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    (X : Finset Γ.V) : ℕ :=
  @cutSize Γ.V Γ.toQuiver.Hom _ (fun _ _ ↦ Subtype.finite) X

theorem undirectedCutSize_def (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    (X : Finset Γ.V) :
    Γ.undirectedCutSize X = @cutSize Γ.V Γ.toQuiver.Hom _ (fun _ _ ↦ Subtype.finite) X := (rfl)

private def cutArrowEquivDart (Γ : SerreGraph.{u, v}) (X : Finset Γ.V) :
    {a : Σ x y : Γ.V, Γ.toQuiver.Hom x y // a.1 ∈ X ∧ a.2.1 ∉ X} ≃
      {d : Γ.E // Γ.src d ∈ X ∧ Γ.tgt d ∉ X} where
  toFun a := ⟨a.1.2.2.1, a.1.2.2.2.1.symm ▸ a.2.1, a.1.2.2.2.2.symm ▸ a.2.2⟩
  invFun d := ⟨⟨Γ.src d.1, Γ.tgt d.1, ⟨d.1, rfl, rfl⟩⟩, d.2.1, d.2.2⟩
  left_inv a := by rcases a with ⟨⟨u, v, ⟨d, hs, ht⟩⟩, hu, hv⟩; subst hs ht; rfl
  right_inv _ := rfl

private noncomputable def cutDartEquivGeomEdge (Γ : SerreGraph.{u, v}) (X : Finset Γ.V) :
    {d : Γ.E // Γ.src d ∈ X ∧ Γ.tgt d ∉ X} ≃
      {g : Γ.GeomEdge // Γ.IsCutEdge (X : Set Γ.V) g} :=
  Equiv.ofBijective (fun d ↦ ⟨Γ.toGeomEdge d.1, ⟨d.1, rfl, d.2⟩⟩)
    ⟨by
      rintro ⟨d₁, hs₁, ht₁⟩ ⟨d₂, hs₂, ht₂⟩ h
      rcases (Γ.toGeomEdge_eq_toGeomEdge_iff).1 (congrArg Subtype.val h) with rfl | hrev
      · rfl
      · dsimp only at hrev
        exact False.elim (ht₁ (((congrArg Γ.src hrev).trans (Γ.src_rev d₁)) ▸ hs₂)),
    fun ⟨_, ⟨d, rfl, hs, ht⟩⟩ ↦ ⟨⟨d, hs, ht⟩, rfl⟩⟩

/-- The directed quiver cut size `cutSize Γ.toQuiver.Hom X` equals the number of darts leaving
`X`. -/
theorem cutSize_toQuiver_eq_dart (Γ : SerreGraph.{u, v}) [Finite Γ.V]
    [∀ u w : Γ.V, Finite (Γ.toQuiver.Hom u w)] (X : Finset Γ.V) :
    cutSize Γ.toQuiver.Hom X = Nat.card {d : Γ.E // Γ.src d ∈ X ∧ Γ.tgt d ∉ X} :=
  (cutSize_def Γ.toQuiver.Hom X).trans (Nat.card_congr (cutArrowEquivDart Γ X))

/-- The directed quiver cut size `cutSize Γ.toQuiver.Hom X` equals the number of geometric edges
of `Γ` having one endpoint in `X` and the other outside `X`. -/
theorem cutSize_toQuiver_eq (Γ : SerreGraph.{u, v}) [Finite Γ.V]
    [∀ u w : Γ.V, Finite (Γ.toQuiver.Hom u w)] (X : Finset Γ.V) :
    cutSize Γ.toQuiver.Hom X = Nat.card {g : Γ.GeomEdge // Γ.IsCutEdge (X : Set Γ.V) g} :=
  (cutSize_toQuiver_eq_dart Γ X).trans (Nat.card_congr (cutDartEquivGeomEdge Γ X))

theorem undirectedCutSize_eq_natCard_dart (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    (X : Finset Γ.V) :
    Γ.undirectedCutSize X = Nat.card {d : Γ.E // Γ.src d ∈ X ∧ Γ.tgt d ∉ X} :=
  (undirectedCutSize_def Γ X).trans (@cutSize_toQuiver_eq_dart Γ _ (fun _ _ ↦ Subtype.finite) X)

theorem undirectedCutSize_eq_natCard_geomEdge (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    (X : Finset Γ.V) :
    Γ.undirectedCutSize X = Nat.card {g : Γ.GeomEdge // Γ.IsCutEdge (X : Set Γ.V) g} :=
  (undirectedCutSize_def Γ X).trans (@cutSize_toQuiver_eq Γ _ (fun _ _ ↦ Subtype.finite) X)

theorem undirectedCutSize_eq_card_filter_dart (Γ : SerreGraph.{u, v}) [Finite Γ.V]
    [Fintype Γ.E] [DecidableEq Γ.V] (X : Finset Γ.V) :
    Γ.undirectedCutSize X = #{d : Γ.E | Γ.src d ∈ X ∧ Γ.tgt d ∉ X} := by
  rw [undirectedCutSize_eq_natCard_dart, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem undirectedCutSize_eq_card_filter_geomEdge (Γ : SerreGraph.{u, v}) [Finite Γ.V]
    [Finite Γ.E] [Fintype Γ.GeomEdge] (X : Finset Γ.V)
    [DecidablePred (Γ.IsCutEdge (X : Set Γ.V))] :
    Γ.undirectedCutSize X = #{g : Γ.GeomEdge | Γ.IsCutEdge (X : Set Γ.V) g} := by
  rw [undirectedCutSize_eq_natCard_geomEdge, Nat.card_eq_fintype_card, Fintype.card_subtype]

@[simp]
theorem undirectedCutSize_empty (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E] :
    Γ.undirectedCutSize ∅ = 0 :=
  (undirectedCutSize_def Γ ∅).trans (@cutSize_empty Γ.V Γ.toQuiver.Hom _ (fun _ _ ↦ Subtype.finite))

@[simp]
theorem undirectedCutSize_univ (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Finite Γ.E] :
    Γ.undirectedCutSize Finset.univ = 0 :=
  (undirectedCutSize_def Γ Finset.univ).trans
    (@cutSize_univ Γ.V Γ.toQuiver.Hom _ (fun _ _ ↦ Subtype.finite))

/-- Undirected cut size is symmetric under vertex-set complement. -/
@[simp]
theorem undirectedCutSize_compl (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [DecidableEq Γ.V]
    [Finite Γ.E] (X : Finset Γ.V) :
    Γ.undirectedCutSize Xᶜ = Γ.undirectedCutSize X := by
  rw [undirectedCutSize_eq_natCard_geomEdge, undirectedCutSize_eq_natCard_geomEdge]
  have hcoe : ((Xᶜ : Finset Γ.V) : Set Γ.V) = (X : Set Γ.V)ᶜ := by ext v; simp
  simp only [hcoe, isCutEdge_compl]

/-- Undirected cut size is submodular on `Finset Γ.V`. -/
theorem undirectedCutSize_union_add_inter_le (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    [DecidableEq Γ.V] (X Y : Finset Γ.V) :
    Γ.undirectedCutSize (X ∪ Y) + Γ.undirectedCutSize (X ∩ Y) ≤
      Γ.undirectedCutSize X + Γ.undirectedCutSize Y := by
  simp only [undirectedCutSize_def]
  exact @cutSize_union_add_cutSize_inter_le Γ.V Γ.toQuiver.Hom _ (fun _ _ ↦ Subtype.finite) _ X Y

end CutSize

/-! ### 3. Anti-Parallel Flow Cancellation and Undirected Cut-Size Menger Duality -/

section MengerDuality

private def cancelPart (Γ : SerreGraph.{u, v}) (f : Assignment Γ.toQuiver.Hom ℤ) :
    Assignment Γ.toQuiver.Hom ℤ :=
  fun _ _ e ↦ min (f e) (f (Γ.revHom e))

private lemma cancelPart_reverse (Γ : SerreGraph.{u, v}) (f : Assignment Γ.toQuiver.Hom ℤ)
    {x y : Γ.V} (e : Γ.toQuiver.Hom x y) :
    cancelPart Γ f (Γ.revHom e) = cancelPart Γ f e := by
  simp only [cancelPart, revHom_revHom, min_comm]

private lemma excessAt_cancelPart (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [∀ x y, Fintype (Γ.toQuiver.Hom x y)] (f : Assignment Γ.toQuiver.Hom ℤ) (v : Γ.V) :
    excessAt (cancelPart Γ f) v = 0 := by
  rw [excessAt_def]
  have hsum (w : Γ.V) : (∑ e : Γ.toQuiver.Hom w v, cancelPart Γ f e) =
      ∑ e : Γ.toQuiver.Hom v w, cancelPart Γ f e :=
    Fintype.sum_equiv ⟨Γ.revHom, Γ.revHom, Γ.revHom_revHom, Γ.revHom_revHom⟩ _ _
      fun e ↦ (cancelPart_reverse Γ f e).symm
  simp only [hsum, sub_self]

private def cancelAntiparallel (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [∀ x y, Fintype (Γ.toQuiver.Hom x y)] {A B : Finset Γ.V}
    (f : SetFlow (1 : Assignment Γ.toQuiver.Hom ℤ) A B) :
    SetFlow (1 : Assignment Γ.toQuiver.Hom ℤ) A B where
  toFun := f.toFun - cancelPart Γ f.toFun
  mem_Icc := ⟨
    fun _ _ e ↦ by
      have := min_le_left (f.toFun e) (f.toFun (Γ.revHom e))
      change 0 ≤ f.toFun e - min (f.toFun e) (f.toFun (Γ.revHom e)); omega,
    fun _ _ e ↦ by
      have h0e : 0 ≤ f.toFun e := f.nonneg e
      have h0r : 0 ≤ f.toFun (Γ.revHom e) := f.nonneg _
      have h1 : f.toFun e ≤ 1 := f.le_cap e
      change f.toFun e - min (f.toFun e) (f.toFun (Γ.revHom e)) ≤ (1 : ℤ); omega⟩
  conserve v hvA hvB := by
    rw [excessAt_sub, excessAt_cancelPart, sub_zero]; exact f.conserve v hvA hvB
  excessAt_nonpos a ha := by
    rw [excessAt_sub, excessAt_cancelPart, sub_zero]; exact f.excessAt_nonpos a ha
  excessAt_nonneg b hb := by
    rw [excessAt_sub, excessAt_cancelPart, sub_zero]; exact f.excessAt_nonneg b hb

private lemma cancelAntiparallel_val (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [∀ x y, Fintype (Γ.toQuiver.Hom x y)] {A B : Finset Γ.V}
    (f : SetFlow (1 : Assignment Γ.toQuiver.Hom ℤ) A B) :
    (cancelAntiparallel Γ f).val = f.val := by
  simp only [SetFlow.val_def, cancelAntiparallel, excessAt_sub, excessAt_cancelPart, sub_zero]

private lemma cancelAntiparallel_not_both_pos (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [∀ x y, Fintype (Γ.toQuiver.Hom x y)] {A B : Finset Γ.V}
    (f : SetFlow (1 : Assignment Γ.toQuiver.Hom ℤ) A B) {x y : Γ.V}
    (e : Γ.toQuiver.Hom x y) :
    ¬ (0 < (cancelAntiparallel Γ f).toFun e ∧
      0 < (cancelAntiparallel Γ f).toFun (Γ.revHom e)) := by
  simp only [cancelAntiparallel, Pi.sub_apply, cancelPart, revHom_revHom, min_comm]; omega

/-- Weak duality against any geometric-edge separator: a family of `k` pairwise
geometric-edge-disjoint walks from `A` to `B` cannot avoid a separator smaller than `k`. -/
theorem hasUndirectedEdgeDisjointPaths_le_card_geomSeparator (Γ : SerreGraph.{u, v})
    {A B : Set Γ.V} {k : ℕ} (hk : Γ.HasUndirectedEdgeDisjointPaths A B k)
    {F : Finset Γ.GeomEdge}
    (hF : ∀ a ∈ A, ∀ b ∈ B, ∀ p : ArrowWalk Γ.toQuiver.Hom a b, ∃ g ∈ Γ.geomEdges p, g ∈ F) :
    k ≤ #F := by
  obtain ⟨a, b, P, ha, hb, _, hdisj⟩ := hk
  choose g hgP hgF using fun i : Fin k ↦ hF _ (ha i) _ (hb i) (P i)
  rw [← Finset.card_fin k]
  refine Finset.card_le_card_of_injOn g (fun i _ ↦ hgF i) fun i _ j _ hij ↦ ?_
  by_contra hne; exact hdisj hne (hgP i) (hij ▸ hgP j)

/-- Weak duality for undirected cut size: any `k` pairwise geometric-edge-disjoint paths from `A`
to `B` satisfy `k ≤ Γ.undirectedCutSize X` whenever `A ⊆ X` and `Disjoint X B`. -/
theorem hasUndirectedEdgeDisjointPaths_le_undirectedCutSize (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] {A B : Set Γ.V} {X : Finset Γ.V}
    (hAX : A ⊆ (X : Set Γ.V)) (hXB : Disjoint (X : Set Γ.V) B) {k : ℕ}
    (hk : Γ.HasUndirectedEdgeDisjointPaths A B k) :
    k ≤ Γ.undirectedCutSize X := by
  classical
  let _ := Fintype.ofFinite Γ.V; let _ := Fintype.ofFinite Γ.E
  let _ : Finite Γ.GeomEdge := Finite.of_surjective Γ.toGeomEdge Γ.toGeomEdge_surjective
  let _ := Fintype.ofFinite Γ.GeomEdge
  let F : Finset Γ.GeomEdge := {g : Γ.GeomEdge | Γ.IsCutEdge (X : Set Γ.V) g}
  have hsep : ∀ a ∈ A, ∀ b ∈ B, ∀ p : ArrowWalk Γ.toQuiver.Hom a b,
      ∃ g ∈ Γ.geomEdges p, g ∈ F := by
    intro a ha b hb p
    obtain ⟨x, y, e, he, hx, hy⟩ :=
      p.exists_mem_arrows_source_mem_target_notMem (hAX ha) (Set.disjoint_left.1 hXB.symm hb)
    exact ⟨Γ.toGeomEdge e.1, (Γ.mem_geomEdges_iff p).2 ⟨⟨x, y, e⟩, he, rfl⟩,
      by simpa only [F, mem_filter, mem_univ, true_and]
        using ⟨e.1, rfl, e.2.1.symm ▸ hx, e.2.2.symm ▸ hy⟩⟩
  calc k ≤ #F := Γ.hasUndirectedEdgeDisjointPaths_le_card_geomSeparator hk hsep
    _ = Γ.undirectedCutSize X := (Γ.undirectedCutSize_eq_card_filter_geomEdge X).symm

/-- **Unconditional Undirected Edge-Cut Menger Theorem (witness form).** For disjoint finite
vertex sets `A` and `B` in a finite Serre graph, there exist `k`, `k` pairwise
geometric-edge-disjoint simple paths from `A` to `B` with interior outside `A ∪ B`, and a vertex
cut `X` separating `B` from `A` with `Γ.undirectedCutSize X = k`. -/
theorem exists_undirected_paths_cutSize_eq (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    {A B : Finset Γ.V} (hAB : Disjoint A B) :
    ∃ (k : ℕ) (a b : Fin k → Γ.V) (P : ∀ i, ArrowWalk Γ.toQuiver.Hom (a i) (b i))
      (X : Finset Γ.V),
      A ⊆ X ∧ Disjoint X B ∧ Γ.undirectedCutSize X = k ∧
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      (∀ i, (Γ.geomEdges (P i)).Nodup) ∧
      Pairwise fun i j ↦ (Γ.geomEdges (P i)).Disjoint (Γ.geomEdges (P j)) := by
  classical
  let _ := Fintype.ofFinite Γ.V; let _ := Fintype.ofFinite Γ.E
  let _ : ∀ x y : Γ.V, Fintype (Γ.toQuiver.Hom x y) := fun _ _ ↦ Subtype.fintype _
  obtain ⟨f, X, hX, hval⟩ := SetFlow.exists_val_eq_arrowSum (Q := Γ.toQuiver.Hom) hAB
    (cap := (1 : Assignment Γ.toQuiver.Hom ℤ)) fun _ _ _ ↦ zero_le_one
  let f' := cancelAntiparallel Γ f
  obtain ⟨k, a, b, P, hk, ha, hb, hP, hint, hflow, hdisj⟩ :=
    f'.exists_paths_card_eq_val fun _ _ e ↦ f'.le_cap e
  have hcut : Γ.undirectedCutSize X = k := by
    have hZ : (Γ.undirectedCutSize X : ℤ) = (k : ℤ) := by
      rw [undirectedCutSize_def, cutSize_eq_arrowSum, ← hval, ← cancelAntiparallel_val Γ f, hk]
    exact_mod_cast hZ
  refine ⟨k, a, b, P, X, hX.subset, hX.disjoint, hcut, ha, hb, hP, hint,
    fun i ↦ Γ.nodup_geomEdges_of_isPath (hP i), ?_⟩
  intro i j hij g hg₁ hg₂
  obtain ⟨⟨u₁, v₁, e₁⟩, he₁, rfl⟩ := (Γ.mem_geomEdges_iff (P i)).1 hg₁
  obtain ⟨⟨u₂, v₂, e₂⟩, he₂, hge⟩ := (Γ.mem_geomEdges_iff (P j)).1 hg₂
  rcases (Γ.toGeomEdge_eq_toGeomEdge_iff).1 hge with h | h
  · exact hdisj hij he₁ ((arrow_eq_of_dart_eq Γ h) ▸ he₂)
  · dsimp only at h
    have hrevd : e₂.1 = Γ.rev e₁.1 := by simpa only [Γ.rev_rev] using (congrArg Γ.rev h).symm
    obtain rfl : v₁ = u₂ :=
      (e₂.2.1.symm.trans ((congrArg Γ.src hrevd).trans ((Γ.src_rev e₁.1).trans e₁.2.2))).symm
    obtain rfl : u₁ = v₂ :=
      (e₂.2.2.symm.trans ((congrArg Γ.tgt hrevd).trans ((Γ.tgt_rev e₁.1).trans e₁.2.1))).symm
    have hrev : e₂ = Γ.revHom e₁ := Subtype.ext hrevd
    have h1 : f'.toFun e₁ = 1 := hflow i ⟨u₁, v₁, e₁⟩ he₁
    have h2 : f'.toFun (Γ.revHom e₁) = 1 := by
      simpa only [← hrev] using hflow j ⟨v₁, u₁, e₂⟩ he₂
    exact cancelAntiparallel_not_both_pos Γ f e₁ ⟨h1.symm ▸ zero_lt_one, h2.symm ▸ zero_lt_one⟩

/-- **Undirected cut-size Menger theorem (predicate form).** For finite vertex sets `A` and `B`
in a finite Serre graph, there exist `k` pairwise geometric-edge-disjoint paths from `A` to `B`
iff every vertex cut separating `B` from `A` has undirected cut size at least `k`. -/
theorem forall_cutSize_ge_iff_hasUndirectedEdgeDisjointPaths (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] (A B : Finset Γ.V) (k : ℕ) :
    (∀ X : Finset Γ.V, A ⊆ X → Disjoint X B → k ≤ Γ.undirectedCutSize X) ↔
      Γ.HasUndirectedEdgeDisjointPaths (A : Set Γ.V) (B : Set Γ.V) k := by
  refine ⟨fun hcut ↦ ?_, fun hk X hAX hXB ↦ ?_⟩
  · rcases em' (Disjoint A B) with hAB | hAB
    · obtain ⟨v, hvA, hvB⟩ := Finset.not_disjoint_iff.1 hAB
      exact Γ.hasUndirectedEdgeDisjointPaths_of_mem_inter hvA hvB k
    obtain ⟨m, a, b, P, X, hAX, hXB, hcutX, ha, hb, _, _, hnd, hdisj⟩ :=
      Γ.exists_undirected_paths_cutSize_eq hAB
    exact HasUndirectedEdgeDisjointPaths.anti (hcutX ▸ hcut X hAX hXB)
      ⟨a, b, P, ha, hb, hnd, hdisj⟩
  · exact Γ.hasUndirectedEdgeDisjointPaths_le_undirectedCutSize
      (Finset.coe_subset.2 hAX) (Finset.disjoint_coe.2 hXB) hk

/-- **Geometric-edge separator Menger characterization.** There exist `k` pairwise
geometric-edge-disjoint paths from `A` to `B` iff after deleting fewer than `k` geometric edges
some vertex of `B` remains reachable from some vertex of `A`. -/
theorem forall_geomSeparator_iff_hasUndirectedEdgeDisjointPaths (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] (A B : Finset Γ.V) (k : ℕ) :
    (∀ F : Finset Γ.GeomEdge, #F < k →
        ∃ a ∈ A, ∃ b ∈ B, ∃ p : ArrowWalk Γ.toQuiver.Hom a b, ∀ g ∈ Γ.geomEdges p, g ∉ F) ↔
      Γ.HasUndirectedEdgeDisjointPaths (A : Set Γ.V) (B : Set Γ.V) k := by
  refine ⟨fun hsep ↦ ?_, fun hk F hF ↦ ?_⟩
  · rw [← Γ.forall_cutSize_ge_iff_hasUndirectedEdgeDisjointPaths A B k]
    intro X hAX hXB
    classical
    let _ := Fintype.ofFinite Γ.V; let _ := Fintype.ofFinite Γ.E
    let _ : Finite Γ.GeomEdge := Finite.of_surjective Γ.toGeomEdge Γ.toGeomEdge_surjective
    let _ := Fintype.ofFinite Γ.GeomEdge
    let F : Finset Γ.GeomEdge := {g : Γ.GeomEdge | Γ.IsCutEdge (X : Set Γ.V) g}
    by_contra hlt
    rw [not_le, Γ.undirectedCutSize_eq_card_filter_geomEdge X] at hlt
    obtain ⟨a, ha, b, hb, p, hp⟩ := hsep F hlt
    obtain ⟨x, y, e, he, hx, hy⟩ := p.exists_mem_arrows_source_mem_target_notMem
      (hAX ha) (Set.disjoint_left.1 (Finset.disjoint_coe.2 hXB).symm hb)
    exact hp (Γ.toGeomEdge e.1) ((Γ.mem_geomEdges_iff p).2 ⟨⟨x, y, e⟩, he, rfl⟩)
      (by simpa only [F, mem_filter, mem_univ, true_and]
        using ⟨e.1, rfl, e.2.1.symm ▸ hx, e.2.2.symm ▸ hy⟩)
  · by_contra h; push Not at h
    exact hF.not_ge (Γ.hasUndirectedEdgeDisjointPaths_le_card_geomSeparator hk h)

/-- Single-terminal witness form of undirected edge-cut Menger duality for `s ≠ t`. -/
theorem exists_undirected_paths_cutSize_eq_singleton (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] {s t : Γ.V} (hst : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk Γ.toQuiver.Hom s t) (X : Finset Γ.V),
      s ∈ X ∧ t ∉ X ∧ Γ.undirectedCutSize X = k ∧
      (∀ i, (P i).IsPath) ∧ (∀ i, (Γ.geomEdges (P i)).Nodup) ∧
      Pairwise fun i j ↦ (Γ.geomEdges (P i)).Disjoint (Γ.geomEdges (P j)) := by
  classical
  obtain ⟨k, a, b, P, X, hAX, hXB, hcut, ha, hb, hP, _, hnd, hdisj⟩ :=
    Γ.exists_undirected_paths_cutSize_eq (Finset.disjoint_singleton.2 hst)
  have ha_eq (i : Fin k) : a i = s := Finset.mem_singleton.1 (ha i)
  have hb_eq (i : Fin k) : b i = t := Finset.mem_singleton.1 (hb i)
  let Q (i : Fin k) : ArrowWalk Γ.toQuiver.Hom s t := (ha_eq i) ▸ (hb_eq i) ▸ (P i)
  have hQ_geom (i : Fin k) : Γ.geomEdges (Q i) = Γ.geomEdges (P i) := by
    have ha' := ha_eq i; have hb' := hb_eq i; dsimp only [Q]; subst ha' hb'; rfl
  refine ⟨k, Q, X, hAX (mem_singleton_self s),
    Finset.disjoint_left.1 hXB.symm (mem_singleton_self t),
    hcut, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have ha' := ha_eq i; have hb' := hb_eq i; dsimp only [Q]; subst ha' hb'; exact hP i
  · rw [hQ_geom]; exact hnd i
  · dsimp only; rw [hQ_geom, hQ_geom]; exact hdisj hij

/-- Single-terminal predicate form of undirected edge-cut Menger duality. -/
theorem forall_cutSize_ge_iff_hasUndirectedEdgeDisjointPaths_singleton (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] (s t : Γ.V) (k : ℕ) :
    (∀ X : Finset Γ.V, s ∈ X → t ∉ X → k ≤ Γ.undirectedCutSize X) ↔
      Γ.HasUndirectedEdgeDisjointPaths {s} {t} k := by
  simpa only [Finset.coe_singleton, Finset.singleton_subset_iff, Finset.disjoint_singleton_right]
    using Γ.forall_cutSize_ge_iff_hasUndirectedEdgeDisjointPaths {s} {t} k

end MengerDuality

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Witness on `SerreGraph.segment`: cut size `1` gives `1` geometric-edge-disjoint path
between `{false}` and `{true}`, and `2` do not exist. -/
theorem segment_undirectedMenger_witness :
    let _ : Fintype segment.V := inferInstanceAs (Fintype Bool)
    let _ : Fintype segment.E := inferInstanceAs (Fintype Bool)
    segment.undirectedCutSize {(false : segment.V)} = 1 ∧
      segment.HasUndirectedEdgeDisjointPaths {(false : segment.V)} {(true : segment.V)} 1 ∧
      ¬ segment.HasUndirectedEdgeDisjointPaths {(false : segment.V)} {(true : segment.V)} 2 := by
  let _ : Fintype segment.V := inferInstanceAs (Fintype Bool)
  let _ : DecidableEq segment.V := inferInstanceAs (DecidableEq Bool)
  let _ : Fintype segment.E := inferInstanceAs (Fintype Bool)
  have hcut : segment.undirectedCutSize {(false : segment.V)} = 1 := by
    rw [undirectedCutSize_eq_card_filter_dart]; decide
  refine ⟨hcut, ?_, ?_⟩
  · let e : segment.toQuiver.Hom (false : segment.V) (true : segment.V) := ⟨false, rfl, rfl⟩
    let p : ArrowWalk segment.toQuiver.Hom (false : segment.V) (true : segment.V) :=
      (ArrowWalk.nil (false : segment.V)).cons e
    refine ⟨fun _ ↦ false, fun _ ↦ true, fun _ ↦ p, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ ?_,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    have heq : segment.geomEdges p = [segment.toGeomEdge e.1] :=
      (segment.geomEdges_cons (ArrowWalk.nil _) e).trans
        (congrArg (· ++ [segment.toGeomEdge e.1]) (segment.geomEdges_nil _))
    rw [heq]; exact List.nodup_singleton _
  · intro h
    have hsub : ({(false : segment.V)} : Set segment.V) ⊆
        (({(false : segment.V)} : Finset segment.V) : Set segment.V) :=
      fun _ hx ↦ Finset.mem_coe.2 (Finset.mem_singleton.2 hx)
    have hdisj : Disjoint (({(false : segment.V)} : Finset segment.V) : Set segment.V)
        ({(true : segment.V)} : Set segment.V) :=
      Set.disjoint_left.2 fun _ hx₁ hx₂ ↦
        Bool.false_ne_true ((Finset.mem_singleton.1 (Finset.mem_coe.1 hx₁)).symm.trans hx₂)
    have hle := segment.hasUndirectedEdgeDisjointPaths_le_undirectedCutSize hsub hdisj h
    omega

/-- Witness on a 4-vertex diamond Serre graph: `{0}` has cut size `2`, `2` geometric-edge-disjoint
paths exist from `{0}` to `{3}`, and `3` do not exist. -/
theorem exists_diamond_undirectedMenger_witness :
    ∃ (Γ : SerreGraph.{0, 0}) (_ : Finite Γ.V) (_ : Finite Γ.E) (A B : Finset Γ.V),
      Disjoint A B ∧
      (∃ X : Finset Γ.V, A ⊆ X ∧ Disjoint X B ∧ Γ.undirectedCutSize X = 2) ∧
      Γ.HasUndirectedEdgeDisjointPaths (A : Set Γ.V) (B : Set Γ.V) 2 ∧
      ¬ Γ.HasUndirectedEdgeDisjointPaths (A : Set Γ.V) (B : Set Γ.V) 3 := by
  let Γ : SerreGraph.{0, 0} :=
    { V := Fin 4, E := Fin 4 × Bool
      src := fun e ↦ match e with
        | (0, false) => 0 | (0, true) => 1 | (1, false) => 0 | (1, true) => 2
        | (2, false) => 1 | (2, true) => 3 | (3, false) => 2 | (3, true) => 3
      rev := fun e ↦ (e.1, !e.2)
      rev_rev := by rintro ⟨i, b⟩; cases b <;> rfl
      rev_ne := by rintro ⟨i, b⟩; cases b <;> simp }
  let _ : Fintype Γ.V := inferInstanceAs (Fintype (Fin 4))
  let _ : DecidableEq Γ.V := inferInstanceAs (DecidableEq (Fin 4))
  let _ : Fintype Γ.E := inferInstanceAs (Fintype (Fin 4 × Bool))
  refine ⟨Γ, inferInstance, inferInstance, {(0 : Fin 4)}, {(3 : Fin 4)}, by decide,
    ⟨{(0 : Fin 4)}, Subset.rfl, by decide,
      by rw [undirectedCutSize_eq_card_filter_dart]; decide⟩, ?_, ?_⟩
  · let e01 : Γ.toQuiver.Hom (0 : Fin 4) (1 : Fin 4) := ⟨(0, false), rfl, rfl⟩
    let e13 : Γ.toQuiver.Hom (1 : Fin 4) (3 : Fin 4) := ⟨(2, false), rfl, rfl⟩
    let e02 : Γ.toQuiver.Hom (0 : Fin 4) (2 : Fin 4) := ⟨(1, false), rfl, rfl⟩
    let e23 : Γ.toQuiver.Hom (2 : Fin 4) (3 : Fin 4) := ⟨(3, false), rfl, rfl⟩
    let p₁ : ArrowWalk Γ.toQuiver.Hom (0 : Fin 4) (3 : Fin 4) :=
      ((ArrowWalk.nil (0 : Fin 4)).cons e01).cons e13
    let p₂ : ArrowWalk Γ.toQuiver.Hom (0 : Fin 4) (3 : Fin 4) :=
      ((ArrowWalk.nil (0 : Fin 4)).cons e02).cons e23
    have hnd₁ : (Γ.geomEdges p₁).Nodup := Γ.nodup_geomEdges_of_isPath (by
      rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
        ArrowWalk.vertices_nil]; decide)
    have hnd₂ : (Γ.geomEdges p₂).Nodup := Γ.nodup_geomEdges_of_isPath (by
      rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
        ArrowWalk.vertices_nil]; decide)
    have hdisj : (Γ.geomEdges p₁).Disjoint (Γ.geomEdges p₂) := by
      intro g hg₁ hg₂
      dsimp only [p₁] at hg₁; dsimp only [p₂] at hg₂
      rw [geomEdges_cons, geomEdges_cons, geomEdges_nil, List.nil_append] at hg₁ hg₂
      simp only [List.mem_append, List.mem_singleton] at hg₁ hg₂
      rcases hg₁ with rfl | rfl <;> rcases hg₂ with h | h <;>
        rw [Γ.toGeomEdge_eq_toGeomEdge_iff] at h <;> simp_all [Γ, e01, e13, e02, e23]
    refine ⟨fun _ ↦ (0 : Fin 4), fun _ ↦ (3 : Fin 4), fun i ↦ if i = 0 then p₁ else p₂,
      fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ Finset.mem_singleton_self _,
      fun i ↦ by fin_cases i <;> [exact hnd₁; exact hnd₂],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hdisj | exact hdisj.symm⟩
  · intro h
    have hcut : Γ.undirectedCutSize {(0 : Fin 4)} = 2 := by
      rw [undirectedCutSize_eq_card_filter_dart]; decide
    have hle := Γ.hasUndirectedEdgeDisjointPaths_le_undirectedCutSize
      (X := {(0 : Fin 4)}) (Finset.coe_subset.2 Subset.rfl) (Finset.disjoint_coe.2 (by decide)) h
    omega

/-- Witness on a 3-vertex parallel-edge bottleneck graph (`0 == 1 -- 2`): `{0}` has cut size
`2` (`2` paths to `{1}`), while the bridge `{0, 1}` restricts `{0}`–`{2}` to cut size `1`. -/
theorem exists_parallelBridge_undirectedMenger_witness :
    ∃ (Γ : SerreGraph.{0, 0}) (_ : Finite Γ.V) (_ : Finite Γ.E) (u v w : Γ.V),
      u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      Γ.undirectedCutSize {u} = 2 ∧
      (∀ _ : DecidableEq Γ.V, Γ.undirectedCutSize {u, v} = 1) ∧
      Γ.HasUndirectedEdgeDisjointPaths {u} {v} 2 ∧
      Γ.HasUndirectedEdgeDisjointPaths {u} {w} 1 ∧
      ¬ Γ.HasUndirectedEdgeDisjointPaths {u} {w} 2 := by
  let Γ : SerreGraph.{0, 0} :=
    { V := Fin 3, E := Fin 3 × Bool
      src := fun e ↦ match e with
        | (0, false) => 0 | (0, true) => 1
        | (1, false) => 0 | (1, true) => 1 | (2, false) => 1 | (2, true) => 2
      rev := fun e ↦ (e.1, !e.2)
      rev_rev := by rintro ⟨i, b⟩; cases b <;> rfl
      rev_ne := by rintro ⟨i, b⟩; cases b <;> simp }
  let _ : Fintype Γ.V := inferInstanceAs (Fintype (Fin 3))
  let _ : DecidableEq Γ.V := inferInstanceAs (DecidableEq (Fin 3))
  let _ : Fintype Γ.E := inferInstanceAs (Fintype (Fin 3 × Bool))
  refine ⟨Γ, inferInstance, inferInstance, (0 : Fin 3), (1 : Fin 3), (2 : Fin 3),
    by decide, by decide, by decide,
    by rw [undirectedCutSize_eq_card_filter_dart]; decide, ?_, ?_, ?_, ?_⟩
  · intro dec; obtain rfl := Subsingleton.elim dec (instDecidableEqFin 3)
    rw [undirectedCutSize_eq_card_filter_dart]; decide
  · let e₀ : Γ.toQuiver.Hom (0 : Fin 3) (1 : Fin 3) := ⟨(0, false), rfl, rfl⟩
    let e₁ : Γ.toQuiver.Hom (0 : Fin 3) (1 : Fin 3) := ⟨(1, false), rfl, rfl⟩
    let q₀ : ArrowWalk Γ.toQuiver.Hom (0 : Fin 3) (1 : Fin 3) := (ArrowWalk.nil (0 : Fin 3)).cons e₀
    let q₁ : ArrowWalk Γ.toQuiver.Hom (0 : Fin 3) (1 : Fin 3) := (ArrowWalk.nil (0 : Fin 3)).cons e₁
    have hnd₀ : (Γ.geomEdges q₀).Nodup := by
      dsimp only [q₀]; rw [geomEdges_cons, geomEdges_nil, List.nil_append]
      exact List.nodup_singleton _
    have hnd₁ : (Γ.geomEdges q₁).Nodup := by
      dsimp only [q₁]; rw [geomEdges_cons, geomEdges_nil, List.nil_append]
      exact List.nodup_singleton _
    have hdisj : (Γ.geomEdges q₀).Disjoint (Γ.geomEdges q₁) := by
      intro g hg₀ hg₁; dsimp only [q₀] at hg₀; dsimp only [q₁] at hg₁
      rw [geomEdges_cons, geomEdges_nil, List.nil_append, List.mem_singleton] at hg₀ hg₁
      have h := hg₀.symm.trans hg₁; rw [Γ.toGeomEdge_eq_toGeomEdge_iff] at h; simp [Γ, e₀, e₁] at h
    refine ⟨fun _ ↦ (0 : Fin 3), fun _ ↦ (1 : Fin 3), fun i ↦ if i = 0 then q₀ else q₁,
      fun _ ↦ rfl, fun _ ↦ rfl,
      fun i ↦ by fin_cases i <;> [exact hnd₀; exact hnd₁],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hdisj | exact hdisj.symm⟩
  · let e₀ : Γ.toQuiver.Hom (0 : Fin 3) (1 : Fin 3) := ⟨(0, false), rfl, rfl⟩
    let e₂ : Γ.toQuiver.Hom (1 : Fin 3) (2 : Fin 3) := ⟨(2, false), rfl, rfl⟩
    let p : ArrowWalk Γ.toQuiver.Hom (0 : Fin 3) (2 : Fin 3) :=
      ((ArrowWalk.nil (0 : Fin 3)).cons e₀).cons e₂
    have hnd : (Γ.geomEdges p).Nodup := Γ.nodup_geomEdges_of_isPath (by
      rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
        ArrowWalk.vertices_nil]; decide)
    exact ⟨fun _ ↦ (0 : Fin 3), fun _ ↦ (2 : Fin 3), fun _ ↦ p, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ ↦ hnd, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  · intro h
    have hcut : Γ.undirectedCutSize {(0 : Fin 3), (1 : Fin 3)} = 1 := by
      rw [undirectedCutSize_eq_card_filter_dart]; decide
    have hle := Γ.hasUndirectedEdgeDisjointPaths_le_undirectedCutSize
      (X := {(0 : Fin 3), (1 : Fin 3)}) (by simp)
      (by
        simp only [Fin.isValue, coe_insert, coe_singleton, Set.disjoint_singleton_right,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; decide) h
    omega

end Witnesses

end TauCeti.SerreGraph
