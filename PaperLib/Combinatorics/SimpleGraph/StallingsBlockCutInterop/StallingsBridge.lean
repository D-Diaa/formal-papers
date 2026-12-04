/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.Graph.Serre.CyclicallyReduced
public import TauCeti.Combinatorics.Graph.Stallings.Core
public import TauCeti.Combinatorics.Graph.Stallings.Flower
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Degree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Set
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Stallings Two-Core and Block-Cut Forest Bridge

This module bridges Stallings subgroup graphs, the cyclically reduced Stallings `2`-core on
`TauCeti.SerreGraph`, and the block-cut forest decomposition on `SimpleGraph`, proved entirely
under standard Lean axioms:

1. **Serre `2`-core and degree-`2` maximality**:
   defines `serreTwoCore` and `serreTwoCoreInclusion` from `SerreGraph.cyclicVertices` and
   `SerreGraph.cyclicDarts`, proves `two_le_degree_serreTwoCore` without finiteness, establishes
   maximality on finite-vertex Serre graphs (`serreTwoCore_isGreatest`,
   `twoCore_eq_univ_of_two_le_degree`), and proves path lifting for reduced and cyclically reduced
   closed paths (`reduced_closed_path_mem_twoCore`, `cyclicallyReduced_closed_path_mem_twoCore`).
2. **Stallings `2`-core and word/subgroup invariance**:
   defines `stallingsTwoCore` and `stallingsTwoCoreInclusion`, constructs the canonical isomorphism
   `stallingsTwoCoreIsoCore` to `S.core` when `S.graph.Preconnected`, proves
   `stallingsRead_invariant_on_twoCore`, and proves `flowerGraph_twoCore_eq_self` and
   `flowerGraph_twoCore_reducedWords` on Stallings flower graphs.
3. **Block-cut forest degrees, leaf bound, Euler count, and cycle-rank additivity**:
   establishes `cutVertex_degree_eq_deletedComponents`, derives `two_le_leafCount_of_isTree` via
   Euler's handshaking identity `∑ deg = 2|E| = 2(|V| - 1)`, proves
   `blockCutGraph_leaf_is_block` and `blockCutTree_leafCount_lowerBound`, proves the exact
   block-cut Euler formulas `blockCutGraph_euler_count` without connectedness assumptions, and
   defines `simpleCycleRank` to prove cycle-rank additivity across blocks
   (`sum_simpleCycleRank_blocks_eq`) and across `2`-vertex-connected blocks
   (`sum_simpleCycleRank_twoConnected_blocks_eq`).
4. **Non-degenerate positive and negative witnesses**:
   explicit witnesses on a two-petal flower graph, a strict-pruning lollipop `StallingsGraph`,
   the five-vertex bow-tie `bowtieFin5`, and sharpness of the leaf bound on the triangle `K_3`.
-/

public section

open Set

universe u v w

namespace Combinatorics.StallingsBlockCutInterop

section SerreTwoCore

open TauCeti

/-- The Stallings `2`-core of a `SerreGraph` `Γ`, realized as the induced Serre subgraph on
`Γ.cyclicVertices` and `Γ.cyclicDarts`. -/
@[expose] def serreTwoCore (Γ : SerreGraph.{u, v}) : SerreGraph.{u, v} :=
  Γ.subgraph Γ.cyclicVertices Γ.cyclicDarts
    (fun _ he ↦ Γ.src_mem_cyclicVertices he)
    (fun e he ↦ (Γ.rev_mem_cyclicDarts_iff e).mpr he)

/-- Canonical inclusion homomorphism from `serreTwoCore Γ` into `Γ`. -/
@[expose] def serreTwoCoreInclusion (Γ : SerreGraph.{u, v}) : (serreTwoCore Γ).Hom Γ :=
  Γ.subgraphInclusion Γ.cyclicVertices Γ.cyclicDarts
    (fun _ he ↦ Γ.src_mem_cyclicVertices he)
    (fun e he ↦ (Γ.rev_mem_cyclicDarts_iff e).mpr he)

@[simp] theorem serreTwoCore_src_val (Γ : SerreGraph.{u, v}) (e : (serreTwoCore Γ).E) :
    ((serreTwoCore Γ).src e).1 = Γ.src e.1 := rfl

@[simp] theorem serreTwoCore_rev_val (Γ : SerreGraph.{u, v}) (e : (serreTwoCore Γ).E) :
    ((serreTwoCore Γ).rev e).1 = Γ.rev e.1 := rfl

@[simp] theorem serreTwoCore_tgt_val (Γ : SerreGraph.{u, v}) (e : (serreTwoCore Γ).E) :
    ((serreTwoCore Γ).tgt e).1 = Γ.tgt e.1 :=
  Γ.subgraph_tgt_val Γ.cyclicVertices Γ.cyclicDarts _ _ e

@[simp] theorem serreTwoCoreInclusion_mapV (Γ : SerreGraph.{u, v}) (v : (serreTwoCore Γ).V) :
    (serreTwoCoreInclusion Γ).mapV v = v.1 := rfl

@[simp] theorem serreTwoCoreInclusion_mapE (Γ : SerreGraph.{u, v}) (e : (serreTwoCore Γ).E) :
    (serreTwoCoreInclusion Γ).mapE e = e.1 := rfl

theorem serreTwoCoreInclusion_mapV_injective (Γ : SerreGraph.{u, v}) :
    Function.Injective (serreTwoCoreInclusion Γ).mapV := Subtype.val_injective

theorem serreTwoCoreInclusion_mapE_injective (Γ : SerreGraph.{u, v}) :
    Function.Injective (serreTwoCoreInclusion Γ).mapE := Subtype.val_injective

/-- Every vertex of `serreTwoCore Γ` has dart degree at least `2` inside `serreTwoCore Γ`. -/
theorem two_le_degree_serreTwoCore (Γ : SerreGraph.{u, v}) (v : (serreTwoCore Γ).V) :
    2 ≤ (serreTwoCore Γ).degree v := by
  obtain ⟨x, y, hx, hy, hsx, hsy, hne⟩ := Γ.exists_cyclicDarts_ne v.2
  rw [SerreGraph.two_le_degree_iff]
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext hsx, Subtype.ext hsy, fun h ↦ hne (congrArg Subtype.val h)⟩

private theorem exists_first_dart_of_pos_length {Δ : SerreGraph.{u, v}} :
    ∀ {a b : Δ.V} (c : Δ.Path a b), 0 < c.length →
      ∃ (z : Δ.V) (d : Quiver.Hom a z) (c' : Δ.Path z b), c = d.toPath.comp c'
  | _, _, .nil, hpos => by simp at hpos
  | _, b, .cons p' f, _ => by
    cases p' with
    | nil => exact ⟨b, f, .nil, rfl⟩
    | cons p'' g =>
      obtain ⟨z, d, c', hdec⟩ := exists_first_dart_of_pos_length (p''.cons g) (by simp)
      exact ⟨z, d, c'.cons f, hdec ▸ rfl⟩

private theorem isCyclicallyReduced_of_nodup_cons {Δ : SerreGraph.{u, v}} {w y : Δ.V}
    (c : Δ.Path w y) (f : Quiver.Hom y w) (hcnodup : c.vertices.Nodup)
    (hcf_red : SerreGraph.Path.IsReduced Δ (c.cons f)) :
    SerreGraph.Path.IsCyclicallyReduced Δ (c.cons f) := by
  rw [SerreGraph.Path.isCyclicallyReduced_iff_isChain]
  have hchain : (SerreGraph.Path.darts Δ (c.cons f)).IsChain fun e g ↦ g ≠ Δ.rev e :=
    (SerreGraph.Path.isReduced_iff_isChain Δ (c.cons f)).mp hcf_red
  have hlink : ∀ a ∈ (SerreGraph.Path.darts Δ (c.cons f)).getLast?,
      ∀ b ∈ (SerreGraph.Path.darts Δ (c.cons f)).head?, b ≠ Δ.rev a := by
    intro a ha b hb
    rw [SerreGraph.Path.darts_cons] at ha hb
    have ha_eq : a = f.1 := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at ha
      exact (Option.some.inj ha).symm
    subst ha_eq
    cases c with
    | nil =>
      simp only [SerreGraph.Path.darts_nil, List.nil_append, List.head?_cons] at hb
      exact (Option.some.inj hb).symm ▸ (Δ.rev_ne f.1).symm
    | @cons y' _ p' g =>
      obtain ⟨z, d, c', hc_eq⟩ := exists_first_dart_of_pos_length (p'.cons g) (by simp)
      rw [hc_eq] at hb hcnodup hcf_red
      have hb_eq : b = d.1 := by
        have hne : SerreGraph.Path.darts Δ (d.toPath.comp c') ≠ [] := by
          rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath]; simp
        rw [List.head?_append_of_ne_nil _ hne, SerreGraph.Path.darts_comp,
          SerreGraph.Path.darts_toPath] at hb
        simpa using hb.symm
      subst hb_eq
      cases c' with
      | nil =>
        have hcf_pair : (d.toPath.comp .nil).cons f = d.toPath.cons f := rfl
        rw [hcf_pair] at hcf_red
        have hne := ((SerreGraph.Path.isReduced_cons_cons Δ .nil d f).mp hcf_red).2
        exact fun heq ↦ hne (by rw [heq, Δ.rev_rev])
      | @cons z' _ c'' h =>
        have hc'nodup : (c''.vertices ++ [y]).Nodup := by
          rw [Quiver.Path.vertices_comp] at hcnodup
          simpa [Quiver.Path.vertices_cons, List.concat_eq_append] using
            List.Nodup.of_append_right hcnodup
        intro hrev
        have hzy : z = y := by rw [← d.2.2, hrev, Δ.tgt_rev, f.2.1]
        exact List.disjoint_of_nodup_append hc'nodup
          (hzy ▸ Quiver.Path.start_mem_vertices c'') (List.mem_singleton_self y)
  cases hds : SerreGraph.Path.darts Δ (c.cons f) with
  | nil => simp [SerreGraph.Path.darts_cons] at hds
  | cons x xs =>
    rw [List.isChain_append]
    exact ⟨hds ▸ hchain, hds ▸ hchain, fun a ha b hb ↦ hlink a (hds ▸ ha) b (hds ▸ hb)⟩

private theorem exists_reduced_path_length {Δ : SerreGraph.{u, v}}
    (hdeg : ∀ w : Δ.V, 2 ≤ Δ.degree w) :
    ∀ (n : ℕ) (v : Δ.V) (d₀ : Δ.E) (_ : Δ.src d₀ = v),
      ∃ (w : Δ.V) (q : Δ.Path v w), q.length = n + 1 ∧
        SerreGraph.Path.IsReduced Δ q ∧ (SerreGraph.Path.darts Δ q).head? = some d₀
  | 0, v, d₀, hd₀ => by
    let hom : Quiver.Hom v (Δ.tgt d₀) := ⟨d₀, hd₀, rfl⟩
    refine ⟨Δ.tgt d₀, hom.toPath, rfl, SerreGraph.Path.isReduced_toPath Δ hom, ?_⟩
    simp [SerreGraph.Path.darts_toPath, hom]
  | n + 1, v, d₀, hd₀ => by
    obtain ⟨w, q, hlen, hred, hhead⟩ := exists_reduced_path_length hdeg n v d₀ hd₀
    have hq_ne : SerreGraph.Path.darts Δ q ≠ [] := SerreGraph.Path.darts_ne_nil Δ (by omega)
    obtain ⟨dlast, hdlast⟩ := Option.ne_none_iff_exists'.mp
      (List.getLast?_eq_none_iff.not.mpr hq_ne)
    obtain ⟨f₁, f₂, hf₁, hf₂, hne⟩ := (Δ.two_le_degree_iff).mp (hdeg w)
    obtain ⟨f, hfs, hfn⟩ : ∃ f : Δ.E, Δ.src f = w ∧ f ≠ Δ.rev dlast := by
      by_cases h1 : f₁ = Δ.rev dlast
      · exact ⟨f₂, hf₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
      · exact ⟨f₁, hf₁, h1⟩
    refine ⟨Δ.tgt f, q.cons ⟨f, hfs, rfl⟩, by simp [hlen], ?_, ?_⟩
    · rw [SerreGraph.Path.isReduced_iff_isChain, SerreGraph.Path.darts_cons, List.isChain_append]
      refine ⟨(SerreGraph.Path.isReduced_iff_isChain Δ q).mp hred, List.isChain_singleton f, ?_⟩
      intro x hx y hy
      have hx' : x = dlast := Option.some.inj ((Option.mem_def.mp hx).symm.trans hdlast)
      have hy' : y = f := Option.some.inj (Option.mem_def.mp hy).symm
      exact hx' ▸ hy' ▸ hfn
    · rw [SerreGraph.Path.darts_cons, List.head?_append_of_ne_nil _ hq_ne, hhead]

private theorem exists_cyclicVertex_prefix_of_not_nodup {Δ : SerreGraph.{u, v}} :
    ∀ {v w : Δ.V} (p : Δ.Path v w), SerreGraph.Path.IsReduced Δ p → ¬ p.vertices.Nodup →
      ∃ (u : Δ.V) (r : Δ.Path v u), u ∈ Δ.cyclicVertices ∧
        SerreGraph.Path.IsReduced Δ r ∧
        (r.length = 0 ∨ (SerreGraph.Path.darts Δ r).head? = (SerreGraph.Path.darts Δ p).head?)
  | v, _, .nil, _, hnodup => by simp [Quiver.Path.vertices_nil] at hnodup
  | v, w, .cons p' f, hred, hnodup => by
    by_cases hp'nodup : p'.vertices.Nodup
    · have hw_mem : w ∈ p'.vertices := by
        rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hnodup
        by_contra hnot; apply hnodup
        exact ⟨hp'nodup, List.nodup_singleton w, fun a ha b hb h ↦
          hnot (List.mem_singleton.mp hb ▸ h ▸ ha)⟩
      obtain ⟨r, c, rfl⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices p' hw_mem
      have hpc : (r.comp c).cons f = r.comp (c.cons f) := rfl
      have hcf_red : SerreGraph.Path.IsReduced Δ (c.cons f) := by
        rw [hpc] at hred; exact hred.of_comp_right
      have hr_red : SerreGraph.Path.IsReduced Δ r := by
        rw [hpc] at hred; exact hred.of_comp_left
      have hc_nodup : c.vertices.Nodup := by
        rw [Quiver.Path.vertices_comp] at hp'nodup
        exact List.Nodup.of_append_right hp'nodup
      have hcr := isCyclicallyReduced_of_nodup_cons c f hc_nodup hcf_red
      have hw_cyc : w ∈ Δ.cyclicVertices :=
        (Δ.mem_cyclicVertices_iff w).mpr ⟨c.cons f, by simp, hcr⟩
      refine ⟨w, r, hw_cyc, hr_red, ?_⟩
      cases hr : r.length with
      | zero => exact Or.inl rfl
      | succ k =>
        right
        have hr_ne : SerreGraph.Path.darts Δ r ≠ [] := SerreGraph.Path.darts_ne_nil Δ (by omega)
        rw [SerreGraph.Path.darts_cons, SerreGraph.Path.darts_comp, List.append_assoc,
          List.head?_append_of_ne_nil _ hr_ne]
    · obtain ⟨u, r, hu, hr_red, hhead⟩ :=
        exists_cyclicVertex_prefix_of_not_nodup p' hred.of_cons hp'nodup
      refine ⟨u, r, hu, hr_red, ?_⟩
      rcases hhead with hzero | hhead
      · exact Or.inl hzero
      · right
        have hp'_pos : 0 < p'.length := by
          cases p' with
          | nil => exact absurd (by simp) hp'nodup
          | cons _ _ => simp
        have hp'_ne : SerreGraph.Path.darts Δ p' ≠ [] := SerreGraph.Path.darts_ne_nil Δ hp'_pos
        rw [SerreGraph.Path.darts_cons, List.head?_append_of_ne_nil _ hp'_ne, hhead]

/-- On any finite-vertex `SerreGraph` `Δ` with minimum dart degree at least `2`, every vertex is
cyclic and every dart is cyclic. -/
theorem twoCore_eq_univ_of_two_le_degree (Δ : SerreGraph.{u, v}) [Finite Δ.V]
    (hdeg : ∀ v : Δ.V, 2 ≤ Δ.degree v) :
    Δ.cyclicVertices = Set.univ ∧ Δ.cyclicDarts = Set.univ := by
  let _ : Fintype Δ.V := Fintype.ofFinite Δ.V
  have hverts : Δ.cyclicVertices = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    obtain ⟨d₁, d₂, hs₁, hs₂, hne⟩ := (Δ.two_le_degree_iff).mp (hdeg v)
    let build : ∀ (d : Δ.E), Δ.src d = v →
        ∃ (u : Δ.V) (r : Δ.Path v u), u ∈ Δ.cyclicVertices ∧
          SerreGraph.Path.IsReduced Δ r ∧
          (r.length = 0 ∨ (SerreGraph.Path.darts Δ r).head? = some d) := fun d hd ↦ by
      obtain ⟨w, q, hlen, hqred, hqhead⟩ := exists_reduced_path_length hdeg (Nat.card Δ.V) v d hd
      have hnodup : ¬ q.vertices.Nodup := by
        intro hn
        have hle := List.Nodup.length_le_card hn
        rw [Quiver.Path.vertices_length, hlen, ← Nat.card_eq_fintype_card] at hle
        omega
      obtain ⟨u, r, hu, hr_red, hhead⟩ := exists_cyclicVertex_prefix_of_not_nodup q hqred hnodup
      refine ⟨u, r, hu, hr_red, ?_⟩
      rcases hhead with hzero | hhead
      · exact Or.inl hzero
      · exact Or.inr (hhead.trans hqhead)
    obtain ⟨u₁, r₁, hu₁, hr₁, hhead₁⟩ := build d₁ hs₁
    rcases hhead₁ with hzero₁ | hhead₁
    · have hnil : SerreGraph.Path.darts Δ r₁ = [] :=
        List.eq_nil_iff_length_eq_zero.mpr (by rw [SerreGraph.Path.length_darts, hzero₁])
      exact SerreGraph.Path.eq_of_darts_eq_nil Δ r₁ hnil ▸ hu₁
    obtain ⟨u₂, r₂, hu₂, hr₂, hhead₂⟩ := build d₂ hs₂
    rcases hhead₂ with hzero₂ | hhead₂
    · have hnil : SerreGraph.Path.darts Δ r₂ = [] :=
        List.eq_nil_iff_length_eq_zero.mpr (by rw [SerreGraph.Path.length_darts, hzero₂])
      exact SerreGraph.Path.eq_of_darts_eq_nil Δ r₂ hnil ▸ hu₂
    have hr_join : SerreGraph.Path.IsReduced Δ (r₁.reverse.comp r₂) := by
      rw [SerreGraph.Path.isReduced_comp_iff]
      refine ⟨(SerreGraph.Path.isReduced_reverse Δ r₁).mpr hr₁, hr₂, fun e he f hf ↦ ?_⟩
      have hlast : (SerreGraph.Path.darts Δ r₁.reverse).getLast? =
          (SerreGraph.Path.darts Δ r₁).head?.map Δ.rev := by
        rw [SerreGraph.Path.darts_reverse, List.getLast?_map, List.getLast?_reverse]
      rw [hlast, hhead₁] at he
      rw [hhead₂] at hf
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at he hf
      subst he hf
      rw [Δ.rev_rev]
      exact hne.symm
    have hd₂_mem : d₂ ∈ SerreGraph.Path.darts Δ (r₁.reverse.comp r₂) := by
      rw [SerreGraph.Path.darts_comp]
      exact List.mem_append_right _ (List.mem_of_head? hhead₂)
    rw [← hs₂]
    exact Δ.src_mem_cyclicVertices (Δ.mem_cyclicDarts_of_isReduced hu₁ hu₂ hr_join hd₂_mem)
  refine ⟨hverts, ?_⟩
  ext e
  simp only [Set.mem_univ, iff_true]
  exact Δ.mem_cyclicDarts_of_isReduced (hverts ▸ Set.mem_univ _) (hverts ▸ Set.mem_univ _)
    (SerreGraph.Path.isReduced_toPath Δ (Δ.dart e)) (by simp [SerreGraph.Path.darts_toPath])

/-- **2-core maximality on finite Serre graphs**: among all morphisms `f : Δ.Hom Γ` that are
injective on stars of darts from a finite-vertex Serre graph `Δ` with minimum degree at least
`2`, the image of `f` lands inside `serreTwoCore Γ` and factors uniquely through
`serreTwoCoreInclusion Γ`. -/
theorem serreTwoCore_isGreatest {Γ Δ : SerreGraph.{u, v}} [Finite Δ.V]
    (f : Δ.Hom Γ) (hf : ∀ e e' : Δ.E, Δ.src e = Δ.src e' → f.mapE e = f.mapE e' → e = e')
    (hdeg : ∀ v : Δ.V, 2 ≤ Δ.degree v) :
    (∀ v : Δ.V, f.mapV v ∈ Γ.cyclicVertices) ∧
      (∀ e : Δ.E, f.mapE e ∈ Γ.cyclicDarts) ∧
      ∃! g : Δ.Hom (serreTwoCore Γ), (serreTwoCoreInclusion Γ).comp g = f := by
  obtain ⟨hv_univ, hd_univ⟩ := twoCore_eq_univ_of_two_le_degree Δ hdeg
  have hv : ∀ v : Δ.V, f.mapV v ∈ Γ.cyclicVertices := fun v ↦
    SerreGraph.Hom.map_mem_cyclicVertices Δ f hf (hv_univ ▸ Set.mem_univ v)
  have he : ∀ e : Δ.E, f.mapE e ∈ Γ.cyclicDarts := fun e ↦
    SerreGraph.Hom.map_mem_cyclicDarts Δ f hf (hd_univ ▸ Set.mem_univ e)
  refine ⟨hv, he, ⟨⟨fun v ↦ ⟨f.mapV v, hv v⟩, fun e ↦ ⟨f.mapE e, he e⟩,
    fun e ↦ Subtype.ext (f.map_src e), fun e ↦ Subtype.ext (f.map_rev e)⟩, ?_, fun g' hg' ↦ ?_⟩⟩
  · refine SerreGraph.Hom.ext Δ ?_ ?_
    · rw [SerreGraph.Hom.comp_mapV]; rfl
    · rw [SerreGraph.Hom.comp_mapE]; rfl
  · refine SerreGraph.Hom.ext Δ (funext fun v ↦ Subtype.ext ?_) (funext fun e ↦ Subtype.ext ?_)
    · simpa [SerreGraph.Hom.comp_mapV] using congrFun (congrArg SerreGraph.Hom.mapV hg') v
    · simpa [SerreGraph.Hom.comp_mapE] using congrFun (congrArg SerreGraph.Hom.mapE hg') e

/-- Subgraph specialization of `serreTwoCore_isGreatest`: any finite-vertex Serre subgraph of `Γ`
with minimum degree at least `2` is contained in `serreTwoCore Γ`. -/
theorem subgraph_subset_serreTwoCore_of_two_le_degree {Γ : SerreGraph.{u, v}}
    (A : Set Γ.V) (D : Set Γ.E) (hsrc : ∀ e ∈ D, Γ.src e ∈ A) (hrev : ∀ e ∈ D, Γ.rev e ∈ D)
    [Finite A] (hdeg : ∀ a : (Γ.subgraph A D hsrc hrev).V, 2 ≤
      (Γ.subgraph A D hsrc hrev).degree a) :
    A ⊆ Γ.cyclicVertices ∧ D ⊆ Γ.cyclicDarts := by
  obtain ⟨hv, he, _⟩ := serreTwoCore_isGreatest (Γ.subgraphInclusion A D hsrc hrev)
    (fun _ _ _ h ↦ Subtype.ext h) hdeg
  exact ⟨fun a ha ↦ hv ⟨a, ha⟩, fun d hd ↦ he ⟨d, hd⟩⟩

/-- Every reduced closed path based at a vertex of `Γ.cyclicVertices` lies entirely inside
`serreTwoCore Γ` and lifts uniquely to a reduced closed path in `serreTwoCore Γ`. -/
theorem reduced_closed_path_mem_twoCore {Γ : SerreGraph.{u, v}} {a : Γ.V}
    (ha : a ∈ Γ.cyclicVertices) {p : Γ.Path a a} (hp : SerreGraph.Path.IsReduced Γ p) :
    (∀ e ∈ SerreGraph.Path.darts Γ p, e ∈ Γ.cyclicDarts) ∧
      (∀ v ∈ p.vertices, v ∈ Γ.cyclicVertices) ∧
      ∃! q : (serreTwoCore Γ).Path ⟨a, ha⟩ ⟨a, ha⟩,
        (serreTwoCoreInclusion Γ).toPrefunctor.mapPath q = p ∧
          SerreGraph.Path.IsReduced (serreTwoCore Γ) q := by
  have hdarts : ∀ e ∈ SerreGraph.Path.darts Γ p, e ∈ Γ.cyclicDarts := fun e he ↦
    Γ.mem_cyclicDarts_of_isReduced ha ha hp he
  have hverts : ∀ v ∈ p.vertices, v ∈ Γ.cyclicVertices := by
    intro v hv
    obtain ⟨q, q₂, rfl⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices p hv
    cases q with
    | nil => exact ha
    | @cons b _ q' f =>
      have hq_ne : SerreGraph.Path.darts Γ (q'.cons f) ≠ [] := by simp [SerreGraph.Path.darts_cons]
      obtain ⟨e, he_last⟩ := Option.ne_none_iff_exists'.mp
        (List.getLast?_eq_none_iff.not.mpr hq_ne)
      have he_mem : e ∈ SerreGraph.Path.darts Γ ((q'.cons f).comp q₂) := by
        rw [SerreGraph.Path.darts_comp]
        exact List.mem_append_left _ (List.mem_of_getLast? he_last)
      rw [← SerreGraph.Path.tgt_eq_of_mem_getLast?_darts Γ (q'.cons f) he_last]
      exact Γ.tgt_mem_cyclicVertices (hdarts e he_mem)
  refine ⟨hdarts, hverts, ?_⟩
  obtain ⟨q0, hqp0⟩ := Γ.exists_subgraph_path Γ.cyclicVertices Γ.cyclicDarts
    (fun _ he ↦ Γ.src_mem_cyclicVertices he) (fun e he ↦ (Γ.rev_mem_cyclicDarts_iff e).mpr he)
    p hdarts ha ha
  let q : (serreTwoCore Γ).Path ⟨a, ha⟩ ⟨a, ha⟩ := q0
  have hqp : (serreTwoCoreInclusion Γ).toPrefunctor.mapPath q = p := hqp0
  have hqred : SerreGraph.Path.IsReduced (serreTwoCore Γ) q := by
    change SerreGraph.Path.IsReduced (Γ.subgraph Γ.cyclicVertices Γ.cyclicDarts _ _) q0
    rwa [← Γ.isReduced_subgraphInclusion_mapPath_iff Γ.cyclicVertices Γ.cyclicDarts _ _ q0, hqp0]
  refine ⟨q, ⟨hqp, hqred⟩, fun q' ⟨hq'p, _⟩ ↦ ?_⟩
  apply SerreGraph.Path.darts_injective
  apply List.map_injective_iff.mpr (serreTwoCoreInclusion_mapE_injective Γ)
  have hd1 := SerreGraph.Hom.darts_mapPath (serreTwoCore Γ) (serreTwoCoreInclusion Γ) q'
  have hd2 := SerreGraph.Hom.darts_mapPath (serreTwoCore Γ) (serreTwoCoreInclusion Γ) q
  change (SerreGraph.Path.darts (serreTwoCore Γ) q').map (serreTwoCoreInclusion Γ).mapE =
    (SerreGraph.Path.darts (serreTwoCore Γ) q).map (serreTwoCoreInclusion Γ).mapE
  rw [← hd1, ← hd2, hq'p, hqp]

/-- Any nontrivial cyclically reduced closed path `p : Γ.Path a a` has basepoint in
`Γ.cyclicVertices` and lifts uniquely to a cyclically reduced closed path in `serreTwoCore Γ`. -/
theorem cyclicallyReduced_closed_path_mem_twoCore {Γ : SerreGraph.{u, v}} {a : Γ.V}
    {p : Γ.Path a a} (hpos : 0 < p.length) (hp : SerreGraph.Path.IsCyclicallyReduced Γ p) :
    ∃ ha : a ∈ Γ.cyclicVertices,
      (∀ e ∈ SerreGraph.Path.darts Γ p, e ∈ Γ.cyclicDarts) ∧
        (∀ v ∈ p.vertices, v ∈ Γ.cyclicVertices) ∧
        ∃! q : (serreTwoCore Γ).Path ⟨a, ha⟩ ⟨a, ha⟩,
          (serreTwoCoreInclusion Γ).toPrefunctor.mapPath q = p ∧
            SerreGraph.Path.IsCyclicallyReduced (serreTwoCore Γ) q := by
  have ha : a ∈ Γ.cyclicVertices := (Γ.mem_cyclicVertices_iff a).mpr ⟨p, hpos, hp⟩
  obtain ⟨hdarts, hverts, q, ⟨hqp, _⟩, huniq⟩ := reduced_closed_path_mem_twoCore ha hp.isReduced
  have hqcr : SerreGraph.Path.IsCyclicallyReduced (serreTwoCore Γ) q := by
    rw [← SerreGraph.Hom.isCyclicallyReduced_mapPath_iff (serreTwoCore Γ) (serreTwoCoreInclusion Γ)
      (fun _ _ _ heq ↦ serreTwoCoreInclusion_mapE_injective Γ heq) q, hqp]
    exact hp
  exact ⟨ha, hdarts, hverts, q, ⟨hqp, hqcr⟩, fun q' ⟨hq'p, hq'cr⟩ ↦ huniq q' ⟨hq'p,
    hq'cr.isReduced⟩⟩

end SerreTwoCore

section StallingsTwoCore

open TauCeti

/-- The Stallings `2`-core of a `StallingsGraph` `S` at a basepoint
`hbase : S.base ∈ S.graph.cyclicVertices`. -/
@[expose] def stallingsTwoCore {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hbase : S.base ∈ S.graph.cyclicVertices) : StallingsGraph.{u, v, w} α where
  graph := serreTwoCore S.graph
  base := ⟨S.base, hbase⟩
  label e := S.label e.1
  label_rev e := S.label_rev e.1

/-- Canonical inclusion of `stallingsTwoCore S hbase` into `S`. -/
@[expose] def stallingsTwoCoreInclusion {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hbase : S.base ∈ S.graph.cyclicVertices) : (stallingsTwoCore S hbase).Hom S where
  graphHom := serreTwoCoreInclusion S.graph
  map_base := rfl
  map_label _ := rfl

@[simp] theorem stallingsTwoCore_base {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hbase : S.base ∈ S.graph.cyclicVertices) :
    (stallingsTwoCore S hbase).base = ⟨S.base, hbase⟩ := rfl

@[simp] theorem stallingsTwoCore_label {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hbase : S.base ∈ S.graph.cyclicVertices) (e : (stallingsTwoCore S hbase).graph.E) :
    (stallingsTwoCore S hbase).label e = S.label e.1 := rfl

@[simp] theorem stallingsTwoCoreInclusion_graphHom {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hbase : S.base ∈ S.graph.cyclicVertices) :
    (stallingsTwoCoreInclusion S hbase).graphHom = serreTwoCoreInclusion S.graph := rfl

theorem stallingsTwoCoreInclusion_word_mapPath {α : Type u}
    (S : StallingsGraph.{u, v, w} α) (hbase : S.base ∈ S.graph.cyclicVertices)
    {a b : (stallingsTwoCore S hbase).graph.V} (q : (stallingsTwoCore S hbase).graph.Path a b) :
    S.word ((stallingsTwoCoreInclusion S hbase).graphHom.toPrefunctor.mapPath q) =
      (stallingsTwoCore S hbase).word q :=
  (stallingsTwoCoreInclusion S hbase).word_mapPath q

theorem stallingsTwoCoreInclusion_read_mapPath {α : Type u}
    (S : StallingsGraph.{u, v, w} α) (hbase : S.base ∈ S.graph.cyclicVertices)
    {a b : (stallingsTwoCore S hbase).graph.V} (q : (stallingsTwoCore S hbase).graph.Path a b) :
    S.read ((stallingsTwoCoreInclusion S hbase).graphHom.toPrefunctor.mapPath q) =
      (stallingsTwoCore S hbase).read q :=
  (stallingsTwoCoreInclusion S hbase).read_mapPath q

/-- When `S.graph` is preconnected and `S.base ∈ S.graph.cyclicVertices`, `stallingsTwoCore S hbase`
is canonically isomorphic to `S.core` (matching vertices, darts, basepoint, labels, and accepted
subgroups). -/
def stallingsTwoCoreIsoCore {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hpre : S.graph.Preconnected) (hbase : S.base ∈ S.graph.cyclicVertices) :
    (stallingsTwoCore S hbase).graph.Iso S.core.graph where
  equivV := ⟨fun v ↦ ⟨v.1, (hpre.coreVertices_eq_cyclicVertices hbase).symm ▸ v.2⟩,
    fun v ↦ ⟨v.1, (hpre.coreVertices_eq_cyclicVertices hbase) ▸ v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  equivE := ⟨fun e ↦ ⟨e.1, (hpre.coreDarts_eq_cyclicDarts hbase).symm ▸ e.2⟩,
    fun e ↦ ⟨e.1, (hpre.coreDarts_eq_cyclicDarts hbase) ▸ e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_src _ := rfl
  map_rev _ := rfl

theorem stallingsTwoCoreIsoCore_spec {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hpre : S.graph.Preconnected) (hbase : S.base ∈ S.graph.cyclicVertices) :
    (stallingsTwoCoreIsoCore S hpre hbase).equivV (stallingsTwoCore S hbase).base = S.core.base ∧
      (∀ e, S.core.label ((stallingsTwoCoreIsoCore S hpre hbase).equivE e) =
        (stallingsTwoCore S hbase).label e) ∧
      (stallingsTwoCore S hbase).subgroup (stallingsTwoCore S hbase).base =
        S.core.subgroup S.core.base :=
  ⟨Subtype.ext rfl, fun _ ↦ rfl, le_antisymm
    (StallingsGraph.Hom.subgroup_le ⟨(stallingsTwoCoreIsoCore S hpre hbase).toHom,
      Subtype.ext rfl, fun _ ↦ rfl⟩)
    (StallingsGraph.Hom.subgroup_le ⟨(stallingsTwoCoreIsoCore S hpre hbase).symm.toHom,
      Subtype.ext rfl, fun _ ↦ rfl⟩)⟩

/-- **Invariance of Stallings reads and accepted subgroups on the `2`-core**:
restricting `S` to `stallingsTwoCore S hbase` preserves the accepted subgroup at the basepoint,
preserves `word` and `read` along inclusion, and preserves the exact set of words and group
elements read by cyclically reduced closed paths at the basepoint. -/
theorem stallingsRead_invariant_on_twoCore {α : Type u} (S : StallingsGraph.{u, v, w} α)
    (hbase : S.base ∈ S.graph.cyclicVertices) :
    (stallingsTwoCore S hbase).subgroup (stallingsTwoCore S hbase).base = S.subgroup S.base ∧
      (∀ q : (stallingsTwoCore S hbase).graph.Path
          (stallingsTwoCore S hbase).base (stallingsTwoCore S hbase).base,
        S.word ((stallingsTwoCoreInclusion S hbase).graphHom.toPrefunctor.mapPath q) =
          (stallingsTwoCore S hbase).word q ∧
        S.read ((stallingsTwoCoreInclusion S hbase).graphHom.toPrefunctor.mapPath q) =
          (stallingsTwoCore S hbase).read q) ∧
      (∀ g : FreeGroup α,
        (∃ p : S.graph.Path S.base S.base,
          SerreGraph.Path.IsCyclicallyReduced S.graph p ∧ S.read p = g) ↔
        (∃ q : (stallingsTwoCore S hbase).graph.Path
            (stallingsTwoCore S hbase).base (stallingsTwoCore S hbase).base,
          SerreGraph.Path.IsCyclicallyReduced (stallingsTwoCore S hbase).graph q ∧
            (stallingsTwoCore S hbase).read q = g)) := by
  refine ⟨?_, fun q ↦ ⟨stallingsTwoCoreInclusion_word_mapPath S hbase q,
    stallingsTwoCoreInclusion_read_mapPath S hbase q⟩, fun g ↦ ⟨?_, ?_⟩⟩
  · refine le_antisymm (stallingsTwoCoreInclusion S hbase).subgroup_le fun g hg ↦ ?_
    obtain ⟨p, hp_red, hp_read⟩ := S.mem_subgroup_iff_exists_reduced_path.mp hg
    obtain ⟨_, _, q, ⟨hqp, _⟩, _⟩ := reduced_closed_path_mem_twoCore hbase hp_red
    let q' : (stallingsTwoCore S hbase).graph.Path
        (stallingsTwoCore S hbase).base (stallingsTwoCore S hbase).base := q
    have hqp' : (stallingsTwoCoreInclusion S hbase).graphHom.toPrefunctor.mapPath q' = p := hqp
    rw [StallingsGraph.mem_subgroup_iff]
    exact ⟨q', (stallingsTwoCoreInclusion_read_mapPath S hbase q').symm.trans
      ((congrArg S.read hqp').trans hp_read)⟩
  · rintro ⟨p, hp_cr, hp_read⟩
    obtain ⟨_, _, q, ⟨hqp, _⟩, _⟩ := reduced_closed_path_mem_twoCore hbase hp_cr.isReduced
    let q' : (stallingsTwoCore S hbase).graph.Path
        (stallingsTwoCore S hbase).base (stallingsTwoCore S hbase).base := q
    have hqp' : (stallingsTwoCoreInclusion S hbase).graphHom.toPrefunctor.mapPath q' = p := hqp
    have hq_cr' : SerreGraph.Path.IsCyclicallyReduced (stallingsTwoCore S hbase).graph q' := by
      change SerreGraph.Path.IsCyclicallyReduced (serreTwoCore S.graph) q
      rw [← SerreGraph.Hom.isCyclicallyReduced_mapPath_iff (serreTwoCore S.graph)
        (serreTwoCoreInclusion S.graph)
        (fun _ _ _ heq ↦ serreTwoCoreInclusion_mapE_injective S.graph heq) q, hqp]
      exact hp_cr
    exact ⟨q', hq_cr', (stallingsTwoCoreInclusion_read_mapPath S hbase q').symm.trans
      ((congrArg S.read hqp').trans hp_read)⟩
  · rintro ⟨q, hq_cr, hq_read⟩
    refine ⟨(stallingsTwoCoreInclusion S hbase).graphHom.toPrefunctor.mapPath q, ?_, ?_⟩
    · change SerreGraph.Path.IsCyclicallyReduced S.graph
        ((serreTwoCoreInclusion S.graph).toPrefunctor.mapPath q)
      exact (SerreGraph.Hom.isCyclicallyReduced_mapPath_iff (serreTwoCore S.graph)
        (serreTwoCoreInclusion S.graph)
        (fun _ _ _ heq ↦ serreTwoCoreInclusion_mapE_injective S.graph heq) q).mpr hq_cr
    · exact (stallingsTwoCoreInclusion_read_mapPath S hbase q).trans hq_read

/-- Every vertex of a Stallings flower graph with at least one nonempty petal word has dart degree
at least `2`, so its `2`-core coincides with the entire flower graph. -/
theorem flowerGraph_twoCore_eq_self {α : Type*} (ws : List (List (α × Bool)))
    (hws : ∃ w ∈ ws, w ≠ []) :
    (∀ v : StallingsGraph.FlowerVertex ws,
      2 ≤ (StallingsGraph.flower ws).graph.degree v) ∧
      (StallingsGraph.flower ws).graph.cyclicVertices = Set.univ ∧
      (StallingsGraph.flower ws).graph.cyclicDarts = Set.univ := by
  have hdeg : ∀ v : StallingsGraph.FlowerVertex ws,
      2 ≤ (StallingsGraph.flower ws).graph.degree v := by
    intro v
    refine (SerreGraph.two_le_degree_iff (Γ := (StallingsGraph.flower ws).graph) (a := v)).mpr ?_
    cases v with
    | none =>
      obtain ⟨w, hw_mem, hw_ne⟩ := hws
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hw_mem
      let idx : Fin ws.length := ⟨i, hi⟩
      have hpos : 0 < ws[idx].length := by simpa [idx, hi_eq] using List.length_pos_of_ne_nil hw_ne
      let j₀ : Fin ws[idx].length := ⟨0, hpos⟩
      let j₁ : Fin ws[idx].length := ⟨ws[idx].length - 1, by omega⟩
      refine ⟨StallingsGraph.flowerDart ws idx j₀ true,
        StallingsGraph.flowerDart ws idx j₁ false, ?_, ?_,
          by simp [StallingsGraph.flowerDart_eq_iff]⟩
      · rw [StallingsGraph.flower_src_forward]; exact StallingsGraph.flowerPos_zero ws idx
      · rw [StallingsGraph.flower_src_reverse]
        have hlen : j₁.val + 1 = ws[idx.val].length := by
          change ws[idx].length - 1 + 1 = ws[idx].length; omega
        rw [hlen, StallingsGraph.flowerPos_length ws idx]
    | some p =>
      rcases p with ⟨i, k⟩
      have hk1 : k.val + 1 < ws[i].length := by omega
      have hk0 : k.val < ws[i].length := by omega
      refine ⟨StallingsGraph.flowerDart ws i ⟨k.val + 1, hk1⟩ true,
        StallingsGraph.flowerDart ws i ⟨k.val, hk0⟩ false, ?_, ?_,
        by simp [StallingsGraph.flowerDart_eq_iff]⟩
      · rw [StallingsGraph.flower_src_forward,
          StallingsGraph.flowerPos_of_pos_of_lt ws i (k.val + 1) (by omega) hk1]; simp; rfl
      · rw [StallingsGraph.flower_src_reverse,
          StallingsGraph.flowerPos_of_pos_of_lt ws i (k.val + 1) (by omega) hk1]; simp; rfl
  obtain ⟨hv_univ, hd_univ⟩ :=
    twoCore_eq_univ_of_two_le_degree (StallingsGraph.flower ws).graph hdeg
  exact ⟨hdeg, hv_univ, hd_univ⟩

/-- The basepoint of any Stallings flower graph with at least one nonempty petal word lies in its
`2`-core (`cyclicVertices`). -/
theorem flowerGraph_base_mem_twoCore {α : Type*} (ws : List (List (α × Bool)))
    (hws : ∃ w ∈ ws, w ≠ []) :
    (StallingsGraph.flower ws).base ∈ (StallingsGraph.flower ws).graph.cyclicVertices := by
  rw [(flowerGraph_twoCore_eq_self ws hws).2.1]
  exact Set.mem_univ _

/-- **Flower graph `2`-core reduced-word characterization**: for any list of words `ws` with at
least one nonempty word, every `FlowerVertex ws` lies in `cyclicVertices`, every `FlowerDart ws`
lies in `cyclicDarts`, every vertex has degree at least `2`, and a free-group element `g` lies in
`Subgroup.closure {g | ∃ w ∈ ws, FreeGroup.mk w = g}` iff `g` is read by a reduced closed path
at the basepoint of `stallingsTwoCore (flower ws) hbase`. -/
theorem flowerGraph_twoCore_reducedWords {α : Type*} (ws : List (List (α × Bool)))
    (hws : ∃ w ∈ ws, w ≠ [])
    (hbase : (StallingsGraph.flower ws).base ∈ (StallingsGraph.flower ws).graph.cyclicVertices :=
      flowerGraph_base_mem_twoCore ws hws) :
    (∀ v : StallingsGraph.FlowerVertex ws,
      2 ≤ (StallingsGraph.flower ws).graph.degree v ∧
        v ∈ (StallingsGraph.flower ws).graph.cyclicVertices) ∧
      (∀ d : StallingsGraph.FlowerDart ws,
        d ∈ (StallingsGraph.flower ws).graph.cyclicDarts) ∧
      (∀ (i : Fin ws.length) (j : Fin ws[i].length) (s : Bool),
        StallingsGraph.flowerDart ws i j s ∈ (StallingsGraph.flower ws).graph.cyclicDarts) ∧
      ∀ g : FreeGroup α,
        (g ∈ Subgroup.closure {g : FreeGroup α | ∃ w ∈ ws, FreeGroup.mk w = g} ↔
          g ∈ (stallingsTwoCore (StallingsGraph.flower ws) hbase).subgroup
            (stallingsTwoCore (StallingsGraph.flower ws) hbase).base) ∧
        (g ∈ (stallingsTwoCore (StallingsGraph.flower ws) hbase).subgroup
            (stallingsTwoCore (StallingsGraph.flower ws) hbase).base ↔
          ∃ p : (stallingsTwoCore (StallingsGraph.flower ws) hbase).graph.Path
              (stallingsTwoCore (StallingsGraph.flower ws) hbase).base
              (stallingsTwoCore (StallingsGraph.flower ws) hbase).base,
            SerreGraph.Path.IsReduced
              (stallingsTwoCore (StallingsGraph.flower ws) hbase).graph p ∧
              (stallingsTwoCore (StallingsGraph.flower ws) hbase).read p = g) := by
  obtain ⟨hdeg, hv_univ, hd_univ⟩ := flowerGraph_twoCore_eq_self ws hws
  have hsub := (stallingsRead_invariant_on_twoCore (StallingsGraph.flower ws) hbase).1
  refine ⟨fun v ↦ ⟨hdeg v, hv_univ ▸ Set.mem_univ v⟩,
    fun d ↦ hd_univ ▸ Set.mem_univ d, fun i j s ↦ hd_univ ▸ Set.mem_univ _, fun g ↦ ?_⟩
  rw [← StallingsGraph.flower_subgroup ws, ← hsub]
  exact ⟨Iff.rfl,
    (stallingsTwoCore (StallingsGraph.flower ws) hbase).mem_subgroup_iff_exists_reduced_path⟩

end StallingsTwoCore

section BlockCutForest

open SimpleGraph

/-- Every cut vertex has degree at least `2` in the block-cut graph `G.blockCutGraph`. -/
theorem two_le_degree_blockCutGraph_cutVertex {V : Type u} (G : SimpleGraph V) (c : G.CutVertex)
    [Fintype ↑(G.blockCutGraph.neighborSet (.inr c))] :
    2 ≤ G.blockCutGraph.degree (.inr c) := by
  obtain ⟨B, C, hB, hC, hBC, hcB, hcC⟩ := c.2.exists_isBlock_ne
  let xB : G.BlockCutVertex := .inl ⟨B, hB⟩
  let xC : G.BlockCutVertex := .inl ⟨C, hC⟩
  have hne : xB ≠ xC := fun h ↦ hBC (congrArg Subtype.val (Sum.inl.inj h))
  rw [← G.blockCutGraph.ncard_neighborSet]
  exact (Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨xB, xC,
    (G.blockCutGraph_adj_cutVertex_block c ⟨B, hB⟩).mpr hcB,
    (G.blockCutGraph_adj_cutVertex_block c ⟨C, hC⟩).mpr hcC, hne⟩

/-- **Cut-vertex degree equals deletion components**: for any cut vertex `c` of a finite simple
graph `G`, its degree in `G.blockCutGraph` equals `Nat.card c.DeletedComponent`, is at least `2`,
and satisfies the component-jump identity. -/
theorem cutVertex_degree_eq_deletedComponents {V : Type u} (G : SimpleGraph V) [Finite V]
    (c : G.CutVertex) [Fintype ↑(G.blockCutGraph.neighborSet (.inr c))] :
    G.blockCutGraph.degree (.inr c) = Nat.card c.DeletedComponent ∧
      2 ≤ G.blockCutGraph.degree (.inr c) ∧
      Nat.card (G.induce ({(c : V)}ᶜ : Set V)).ConnectedComponent + 1 =
        Nat.card G.ConnectedComponent + G.blockCutGraph.degree (.inr c) :=
  ⟨c.degree_blockCutGraph_eq_natCard_deletedComponent,
    two_le_degree_blockCutGraph_cutVertex G c,
    c.natCard_connectedComponent_induce_compl_singleton_add_one_eq_add_degree⟩

/-- Every leaf (degree-`1` vertex) of `G.blockCutGraph` is a block vertex `.inl B`. -/
theorem blockCutGraph_leaf_is_block {V : Type u} (G : SimpleGraph V) (x : G.BlockCutVertex)
    [Fintype ↑(G.blockCutGraph.neighborSet x)] (hx : G.blockCutGraph.degree x = 1) :
    ∃ B : G.BlockVertex, x = .inl B := by
  rcases x with B | c
  · exact ⟨B, rfl⟩
  · exact absurd (two_le_degree_blockCutGraph_cutVertex G c) (by omega)

/-- **Handshaking two-leaf bound for finite trees**: every finite tree `T` with at least `2`
vertices (`2 ≤ Nat.card W`) has at least `2` leaves (`2 ≤ {v : W | T.degree v = 1}.ncard`). -/
theorem two_le_leafCount_of_isTree {W : Type u} (T : SimpleGraph W) [Finite W]
    [T.LocallyFinite] (hT : T.IsTree) (hcard : 2 ≤ Nat.card W) :
    2 ≤ {v : W | T.degree v = 1}.ncard := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  have hdeg_eq : ∀ v : W, @SimpleGraph.degree W T v (Subtype.fintype _) = T.degree v := fun v ↦ by
    simp only [← T.ncard_neighborSet]
  have hsum : ∑ v : W, T.degree v = 2 * T.edgeFinset.card := by
    simpa [hdeg_eq] using T.sum_degrees_eq_twice_card_edges
  have hedge : T.edgeFinset.card + 1 = Fintype.card W := hT.card_edgeFinset
  have hpos_deg : ∀ v : W, 1 ≤ T.degree v := fun v ↦ by
    have hW : 1 < Fintype.card W := by rw [← Nat.card_eq_fintype_card]; exact hcard
    obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card hW v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact (hvw rfl).elim
    | cons hadj _ =>
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset v _).mpr hadj⟩
  let L : Finset W := Finset.univ.filter fun v : W ↦ T.degree v = 1
  let NL : Finset W := Finset.univ.filter fun v : W ↦ ¬T.degree v = 1
  have hL_ncard : L.card = {v : W | T.degree v = 1}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [L]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : W ↦ T.degree v = 1) (fun v ↦ T.degree v)
  have hL_sum : ∑ v ∈ L, T.degree v = L.card := by
    simpa using (Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2 :
      ∑ v ∈ L, T.degree v = ∑ _v ∈ L, 1)
  have hnot_ge : 2 * NL.card ≤ ∑ v ∈ NL, T.degree v := by
    calc 2 * NL.card = ∑ _v ∈ NL, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ NL, T.degree v := Finset.sum_le_sum fun v hv ↦ by
          have hp := hpos_deg v; have hne : T.degree v ≠ 1 := (Finset.mem_filter.mp hv).2; omega
  have hcard_split : L.card + NL.card = Fintype.card W := by
    simpa [L, NL] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset W)) (p := fun v : W ↦ T.degree v = 1)
  have hcard_fintype : 2 ≤ Fintype.card W := by rw [← Nat.card_eq_fintype_card]; exact hcard
  rw [← hL_ncard]
  change ∑ v ∈ L, T.degree v + ∑ v ∈ NL, T.degree v = ∑ v : W, T.degree v at hsplit
  omega

/-- **Block-cut tree leaf lower bound**: for any finite connected simple graph `G` with at least
one cut vertex (`Nonempty G.CutVertex`), `G.blockCutGraph` is a finite tree with at least `2`
leaf vertices, every leaf is a block vertex `.inl B`, and hence at least `2` block vertices have
degree `1` in `G.blockCutGraph`. -/
theorem blockCutTree_leafCount_lowerBound {V : Type u} (G : SimpleGraph V) [Finite V]
    (hG : G.Connected) (hcut : Nonempty G.CutVertex) [G.blockCutGraph.LocallyFinite] :
    2 ≤ {B : G.BlockVertex | G.blockCutGraph.degree (.inl B) = 1}.ncard ∧
      2 ≤ {x : G.BlockCutVertex | G.blockCutGraph.degree x = 1}.ncard ∧
      {x : G.BlockCutVertex | G.blockCutGraph.degree x = 1}.ncard =
        {B : G.BlockVertex | G.blockCutGraph.degree (.inl B) = 1}.ncard := by
  have htree : G.blockCutGraph.IsTree := SimpleGraph.blockCutGraph_isTree_iff.mpr hG
  have hcard2 : 2 ≤ Nat.card G.BlockCutVertex := by
    obtain ⟨c⟩ := hcut
    obtain ⟨B, C, hB, hC, hBC, _, _⟩ := c.2.exists_isBlock_ne
    have hne : (Sum.inl ⟨B, hB⟩ : G.BlockCutVertex) ≠ .inl ⟨C, hC⟩ :=
      fun h ↦ hBC (congrArg Subtype.val (Sum.inl.inj h))
    rw [← Set.ncard_univ]
    exact (Set.one_lt_ncard_iff Set.finite_univ).mpr ⟨_, _, Set.mem_univ _, Set.mem_univ _, hne⟩
  have hleaf_bc := two_le_leafCount_of_isTree G.blockCutGraph htree hcard2
  have heq_ncard :
      {x : G.BlockCutVertex | G.blockCutGraph.degree x = 1}.ncard =
        {B : G.BlockVertex | G.blockCutGraph.degree (.inl B) = 1}.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective
      (fun B : {B : G.BlockVertex | G.blockCutGraph.degree (.inl B) = 1} ↦
        (⟨.inl B.1, B.2⟩ : {x : G.BlockCutVertex | G.blockCutGraph.degree x = 1}))
      ⟨fun _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)), fun x ↦ by
        obtain ⟨B, hB⟩ := blockCutGraph_leaf_is_block G x.1 x.2
        exact ⟨⟨B, by change G.blockCutGraph.degree (.inl B) = 1; rw [← hB]; exact x.2⟩,
          Subtype.ext hB.symm⟩⟩).symm
  exact ⟨heq_ncard ▸ hleaf_bc, hleaf_bc, heq_ncard⟩

/-- Variant of `blockCutTree_leafCount_lowerBound` assuming at least `2` blocks
(`2 ≤ Nat.card G.BlockVertex`). -/
theorem blockCutTree_leafCount_lowerBound_of_two_le_blockVertex {V : Type u} (G : SimpleGraph V)
    [Finite V] (hG : G.Connected) (hB : 2 ≤ Nat.card G.BlockVertex)
    [G.blockCutGraph.LocallyFinite] :
    2 ≤ {B : G.BlockVertex | G.blockCutGraph.degree (.inl B) = 1}.ncard ∧
      2 ≤ {x : G.BlockCutVertex | G.blockCutGraph.degree x = 1}.ncard := by
  have hcut : Nonempty G.CutVertex := by
    obtain ⟨B₁, B₂, -, -, hne⟩ := (Set.one_lt_ncard_iff (Set.finite_univ (α := G.BlockVertex))).mp
      (by rwa [Set.ncard_univ])
    obtain ⟨q⟩ := (SimpleGraph.blockCutGraph_isTree_iff.mpr hG).connected (.inl B₁) (.inl B₂)
    cases q with
    | nil => exact (hne rfl).elim
    | @cons _ y _ hadj _ =>
      rcases y with B' | c
      · exact (G.not_blockCutGraph_adj_block_block B₁ B' hadj).elim
      · exact ⟨c⟩
  have h := blockCutTree_leafCount_lowerBound G hG hcut
  exact ⟨h.1, h.2.1⟩

/-- **Exact block-cut Euler counts (general finite graphs, not necessarily connected)**:
1. `Nat.card G.BlockVertex + Nat.card G.CutVertex` equals
   `Nat.card G.blockCutGraph.edgeSet + Nat.card G.ConnectedComponent`.
2. `∑ B : G.BlockVertex, (B : Set V).ncard + Nat.card G.ConnectedComponent` equals
   `Nat.card V + Nat.card G.BlockVertex`. -/
theorem blockCutGraph_euler_count {V : Type u} (G : SimpleGraph V)
    [Finite V] [Fintype G.BlockVertex] :
    (Nat.card G.BlockVertex + Nat.card G.CutVertex =
        Nat.card G.blockCutGraph.edgeSet + Nat.card G.ConnectedComponent) ∧
      ((∑ B : G.BlockVertex, (B : Set V).ncard) + Nat.card G.ConnectedComponent =
        Nat.card V + Nat.card G.BlockVertex) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.CutVertex := Fintype.ofFinite _
  have hforest := G.blockCutGraph_isAcyclic.ncard_edgeSet_add_card_connectedComponent
  have hV_bc : Nat.card G.BlockCutVertex = Nat.card G.BlockVertex + Nat.card G.CutVertex := by
    change Nat.card (G.BlockVertex ⊕ G.CutVertex) = _; simp [Nat.card_eq_fintype_card]
  have hcomp_bc : Nat.card G.blockCutGraph.ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr G.blockCutComponentEquiv
  have hedge_bc : G.blockCutGraph.edgeSet.ncard = Nat.card G.blockCutGraph.edgeSet :=
    (Nat.card_coe_set_eq G.blockCutGraph.edgeSet).symm
  have heuler1 : Nat.card G.BlockVertex + Nat.card G.CutVertex =
      Nat.card G.blockCutGraph.edgeSet + Nat.card G.ConnectedComponent := by
    rw [← hV_bc, ← hforest, hcomp_bc, ← hedge_bc]
  let IncCut := Σ c : G.CutVertex, {B : G.BlockVertex // (c : V) ∈ (B : Set V)}
  have hbij_edge : Function.Bijective (fun p : IncCut ↦ (⟨s(.inr p.1, .inl p.2.1),
      (G.blockCutGraph_adj_cutVertex_block p.1 p.2.1).mpr p.2.2⟩ :
        G.blockCutGraph.edgeSet)) := by
    refine ⟨fun ⟨c₁, B₁, h₁⟩ ⟨c₂, B₂, h₂⟩ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hs := Subtype.mk.inj heq
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨hc, hB⟩ | ⟨hbad, -⟩
      · obtain rfl : c₁ = c₂ := Sum.inr.inj hc; obtain rfl : B₁ = B₂ := Sum.inl.inj hB; rfl
      · cases hbad
    · induction e using Sym2.ind with | _ x y => ?_
      rcases x with B | c <;> rcases y with C | d
      · exact (G.not_blockCutGraph_adj_block_block B C he).elim
      · exact ⟨⟨d, B, (G.blockCutGraph_adj_block_cutVertex B d).mp he⟩, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨⟨c, C, (G.blockCutGraph_adj_cutVertex_block c C).mp he⟩, rfl⟩
      · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c d he).elim
  have hcard_edge : Nat.card G.blockCutGraph.edgeSet = Fintype.card IncCut :=
    (Nat.card_congr (Equiv.ofBijective _ hbij_edge).symm).trans Nat.card_eq_fintype_card
  have hfubini : (∑ B : G.BlockVertex, (B : Set V).ncard) =
      ∑ v : V, (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card := by
    calc (∑ B : G.BlockVertex, (B : Set V).ncard)
        = ∑ B : G.BlockVertex, (Finset.univ.filter fun v : V ↦ v ∈ (B : Set V)).card :=
          Finset.sum_congr rfl fun B _ ↦ by
            rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp
      _ = ∑ B : G.BlockVertex, ∑ v : V, if v ∈ (B : Set V) then 1 else 0 := by
          simp only [Finset.card_filter]
      _ = ∑ v : V, ∑ B : G.BlockVertex, if v ∈ (B : Set V) then 1 else 0 := Finset.sum_comm
      _ = _ := by simp only [Finset.card_filter]
  have hnoncut_one : ∀ v : V, ¬G.IsCutVertex v →
      (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card = 1 := fun v hv ↦ by
    obtain ⟨B, ⟨hB, hvB⟩, huniq⟩ := SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem.mp hv
    rw [Finset.card_eq_one]
    refine ⟨⟨B, hB⟩, Finset.ext fun C ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hC ↦ Subtype.ext (huniq C.1 ⟨C.2, hC⟩), fun hEq ↦ hEq ▸ hvB⟩
  have hcut_sum : (∑ v ∈ Finset.univ.filter (fun v : V ↦ G.IsCutVertex v),
      (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card) =
      Fintype.card IncCut := by
    rw [Fintype.card_sigma]
    exact Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : G.CutVertex))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
      (fun c _ ↦ (Fintype.card_subtype _).symm)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
    (p := fun v : V ↦ G.IsCutVertex v)
    (f := fun v : V ↦ (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card)).symm
  have hnot_sum : (∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬G.IsCutVertex v),
      (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card) =
      Fintype.card V - Fintype.card G.CutVertex := by
    have h1 : (∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬G.IsCutVertex v),
        (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card) =
        (Finset.univ.filter (fun v : V ↦ ¬G.IsCutVertex v)).card := by
      simpa using Finset.sum_congr rfl fun v hv ↦ hnoncut_one v (Finset.mem_filter.mp hv).2
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
      (p := fun v : V ↦ G.IsCutVertex v) (f := fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hpart
    have hcut_card : (Finset.univ.filter fun v : V ↦ G.IsCutVertex v).card =
        Fintype.card G.CutVertex := (Fintype.card_subtype _).symm
    omega
  refine ⟨heuler1, ?_⟩
  have hc_le_v : Fintype.card G.CutVertex ≤ Fintype.card V := Fintype.card_subtype_le _
  rw [hfubini, hsplit, hcut_sum, hnot_sum, Nat.card_eq_fintype_card (α := V),
    Nat.card_eq_fintype_card (α := G.BlockVertex)]
  rw [Nat.card_eq_fintype_card (α := G.BlockVertex),
    Nat.card_eq_fintype_card (α := G.CutVertex), hcard_edge] at heuler1
  omega

/-- The cycle rank (cyclomatic / first Betti number) `|E(G)| + c(G) - |V(G)|` of a simple graph
`G`. -/
@[expose] noncomputable def simpleCycleRank {V : Type u} (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V

/-- Unfolding characterization of `simpleCycleRank`. -/
theorem simpleCycleRank_def {V : Type u} (G : SimpleGraph V) :
    simpleCycleRank G = G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V := rfl

/-- On any finite simple graph `G`,
`Nat.card V + simpleCycleRank G = G.edgeSet.ncard + Nat.card G.ConnectedComponent`
holds without truncation. -/
theorem card_add_simpleCycleRank {V : Type u} (G : SimpleGraph V) [Finite V] :
    Nat.card V + simpleCycleRank G = G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  obtain ⟨F, hFG, hFAcyc, hFReach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hcardE : F.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFG) (Set.toFinite _)
  have hcomp_eq : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent := by
    refine Nat.card_congr (Equiv.ofBijective
      (Quot.lift G.connectedComponentMk fun a b (hab : F.Reachable a b) ↦
        SimpleGraph.ConnectedComponent.sound (hFReach ▸ hab))
      ⟨fun C₁ C₂ h ↦ by
        revert h
        refine C₁.ind fun a ↦ C₂.ind fun b hab ↦ SimpleGraph.ConnectedComponent.sound ?_
        rw [hFReach]; exact SimpleGraph.ConnectedComponent.exact hab,
      fun C ↦ C.ind (fun a ↦ ⟨F.connectedComponentMk a, rfl⟩)⟩)
  have hF_euler := hFAcyc.ncard_edgeSet_add_card_connectedComponent
  rw [simpleCycleRank_def]
  omega

/-- Every finite acyclic simple graph has cycle rank `0`. -/
theorem simpleCycleRank_eq_zero_of_isAcyclic {V : Type u} (G : SimpleGraph V) [Finite V]
    (hG : G.IsAcyclic) : simpleCycleRank G = 0 := by
  have hcard := card_add_simpleCycleRank G
  have heuler := hG.ncard_edgeSet_add_card_connectedComponent
  omega

/-- Every block `B : G.BlockVertex` with at most `2` vertices has cycle rank `0`. -/
theorem simpleCycleRank_induce_block_eq_zero_of_ncard_le_two {V : Type u} (G : SimpleGraph V)
    [Finite V] (B : G.BlockVertex) (hcard : (B : Set V).ncard ≤ 2) :
    simpleCycleRank (G.induce (B : Set V)) = 0 := by
  have hENat : ENat.card (B : Set V) ≤ 2 := by
    rw [ENat.card_coe_set_eq, ← (Set.toFinite (B : Set V)).cast_ncard_eq]
    exact_mod_cast hcard
  exact simpleCycleRank_eq_zero_of_isAcyclic _ (SimpleGraph.IsAcyclic.of_card_le_two hENat)

private theorem sum_ncard_edgeSet_induce_blocks {V : Type u} (G : SimpleGraph V)
    [Finite V] [Fintype G.BlockVertex] :
    (∑ B : G.BlockVertex, (G.induce (B : Set V)).edgeSet.ncard) = G.edgeSet.ncard := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : ∀ B : G.BlockVertex, Fintype (G.induce (B : Set V)).edgeSet :=
    fun _ ↦ Fintype.ofFinite _
  let EBlock := Σ B : G.BlockVertex, (G.induce (B : Set V)).edgeSet
  let mapEdge : EBlock → G.edgeSet := fun ⟨_, e⟩ ↦
    ⟨e.1.map Subtype.val, by obtain ⟨ev, he⟩ := e; induction ev using Sym2.ind; exact he⟩
  have hbij : Function.Bijective mapEdge := by
    refine ⟨fun ⟨B₁, e₁⟩ ⟨B₂, e₂⟩ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · obtain ⟨e₁v, he₁⟩ := e₁; obtain ⟨e₂v, he₂⟩ := e₂
      induction e₁v using Sym2.ind with | _ u₁ v₁ =>
      induction e₂v using Sym2.ind with | _ u₂ v₂ =>
      have hs : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := Subtype.mk.inj heq
      have hmem₂ : u₁.1 ∈ (B₂ : Set V) ∧ v₁.1 ∈ (B₂ : Set V) := by
        rw [Sym2.eq_iff] at hs
        exact hs.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ u₂.2, h2 ▸ v₂.2⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ v₂.2, h2 ▸ u₂.2⟩)
      have hB_eq : B₁ = B₂ := Subtype.ext
        (B₁.2.eq_of_adj_mem B₂.2 he₁ u₁.2 v₁.2 hmem₂.1 hmem₂.2)
      subst hB_eq; congr 1; apply Subtype.ext; rw [Sym2.eq_iff] at hs ⊢
      exact hs.imp (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)
    · induction e using Sym2.ind with | _ u v =>
      obtain ⟨B, ⟨hB, hpair⟩, -⟩ := (he : G.Adj u v).existsUnique_isBlock_superset_pair
      refine ⟨⟨⟨B, hB⟩, ⟨s(⟨u, hpair (Set.mem_insert u {v})⟩,
        ⟨v, hpair (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩), he⟩⟩, rfl⟩
  calc ∑ B : G.BlockVertex, (G.induce (B : Set V)).edgeSet.ncard
      = ∑ B : G.BlockVertex, Fintype.card (G.induce (B : Set V)).edgeSet :=
        Finset.sum_congr rfl fun B _ ↦ by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    _ = Fintype.card EBlock := (Fintype.card_sigma).symm
    _ = Fintype.card G.edgeSet := Fintype.card_of_bijective hbij
    _ = G.edgeSet.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- **Cycle-rank additivity across blocks**: for any finite simple graph `G`, the cycle rank of
`G` equals the sum of the cycle ranks of its induced block subgraphs `G.induce (B : Set V)`. -/
theorem sum_simpleCycleRank_blocks_eq {V : Type u} (G : SimpleGraph V)
    [Finite V] [Fintype G.BlockVertex] :
    (∑ B : G.BlockVertex, simpleCycleRank (G.induce (B : Set V))) = simpleCycleRank G := by
  have heuler := (blockCutGraph_euler_count G).2
  have hedge := sum_ncard_edgeSet_induce_blocks G
  have hG := card_add_simpleCycleRank G
  have hB : ∀ B : G.BlockVertex,
      (B : Set V).ncard + simpleCycleRank (G.induce (B : Set V)) =
        (G.induce (B : Set V)).edgeSet.ncard + 1 := fun B ↦ by
    have hcard := card_add_simpleCycleRank (G.induce (B : Set V))
    have hconn : Nat.card (G.induce (B : Set V)).ConnectedComponent = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun C₁ C₂ ↦ C₁.ind fun a ↦ C₂.ind fun b ↦
        SimpleGraph.ConnectedComponent.sound (B.2.connected a b)⟩,
        ⟨(G.induce (B : Set V)).connectedComponentMk B.2.connected.nonempty.some⟩⟩
    rwa [Nat.card_coe_set_eq, hconn] at hcard
  have hsumB : (∑ B : G.BlockVertex, (B : Set V).ncard) +
      (∑ B : G.BlockVertex, simpleCycleRank (G.induce (B : Set V))) =
      (∑ B : G.BlockVertex, (G.induce (B : Set V)).edgeSet.ncard) +
        Fintype.card G.BlockVertex := by
    calc _ = ∑ B : G.BlockVertex, ((B : Set V).ncard + simpleCycleRank (G.induce (B : Set V))) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ B : G.BlockVertex, ((G.induce (B : Set V)).edgeSet.ncard + 1) :=
          Finset.sum_congr rfl fun B _ ↦ hB B
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [hedge, ← Nat.card_eq_fintype_card (α := G.BlockVertex)] at hsumB
  omega

/-- **Cycle-rank additivity restricted to `2`-vertex-connected blocks**: blocks of size at most `2`
have zero cycle rank, and blocks of size at least `3` are `2`-vertex-connected, so the sum of
cycle ranks restricts cleanly to `{B : G.BlockVertex | 3 ≤ (B : Set V).ncard}`. -/
theorem sum_simpleCycleRank_twoConnected_blocks_eq {V : Type u} (G : SimpleGraph V)
    [Finite V] [Fintype G.BlockVertex] [DecidablePred fun B : G.BlockVertex ↦ 3 ≤
      (B : Set V).ncard] :
    (∀ B : G.BlockVertex, 3 ≤ (B : Set V).ncard ↔ (G.induce (B : Set V)).IsVertexConnected 2) ∧
      (∑ B ∈ Finset.univ.filter (fun B : G.BlockVertex ↦ 3 ≤ (B : Set V).ncard),
        simpleCycleRank (G.induce (B : Set V))) = simpleCycleRank G := by
  have hiff : ∀ B : G.BlockVertex,
      3 ≤ (B : Set V).ncard ↔ (G.induce (B : Set V)).IsVertexConnected 2 := fun B ↦ by
    refine ⟨fun h3 ↦ B.2.isVertexConnected_two ?_, fun h2 ↦ ?_⟩
    · rw [← (Set.toFinite (B : Set V)).cast_ncard_eq]; exact_mod_cast h3
    · have hle := (SimpleGraph.isVertexConnected_two_iff.mp h2).1
      rw [ENat.card_coe_set_eq, ← (Set.toFinite (B : Set V)).cast_ncard_eq] at hle
      exact_mod_cast hle
  refine ⟨hiff, ?_⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G.BlockVertex))
    (p := fun B : G.BlockVertex ↦ 3 ≤ (B : Set V).ncard)
    (f := fun B : G.BlockVertex ↦ simpleCycleRank (G.induce (B : Set V)))).symm
  have hzero : ∑ B ∈ Finset.univ.filter (fun B : G.BlockVertex ↦ ¬3 ≤ (B : Set V).ncard),
      simpleCycleRank (G.induce (B : Set V)) = 0 :=
    Finset.sum_eq_zero fun B hB ↦ simpleCycleRank_induce_block_eq_zero_of_ncard_le_two G B
      (by have := (Finset.mem_filter.mp hB).2; omega)
  rw [hzero, add_zero] at hsplit
  exact hsplit.symm ▸ sum_simpleCycleRank_blocks_eq G

end BlockCutForest

section Witnesses

open TauCeti

/-- Positive flower witness on `ws = [[(0 : Fin 2, true), (1, true)], [(1, true)]]`:
every vertex has degree at least `2`, all `FlowerVertex` and `FlowerDart` elements lie in the
`2`-core, and `FreeGroup.of 0 * FreeGroup.of 1`, `FreeGroup.of 1`, and `FreeGroup.of 0` are
accepted by reduced closed paths in `stallingsTwoCore`. -/
theorem flowerWitness_twoCore_reducedWords :
    let ws : List (List (Fin 2 × Bool)) := [[(0, true), (1, true)], [(1, true)]]
    have hws : ∃ w ∈ ws, w ≠ [] := ⟨[(1, true)], by simp [ws], by simp⟩
    let hbase := flowerGraph_base_mem_twoCore ws hws
    (∀ v : StallingsGraph.FlowerVertex ws,
      2 ≤ (StallingsGraph.flower ws).graph.degree v ∧
        v ∈ (StallingsGraph.flower ws).graph.cyclicVertices) ∧
      (∀ d : StallingsGraph.FlowerDart ws,
        d ∈ (StallingsGraph.flower ws).graph.cyclicDarts) ∧
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ∈
        (stallingsTwoCore (StallingsGraph.flower ws) hbase).subgroup
          (stallingsTwoCore (StallingsGraph.flower ws) hbase).base) ∧
      (∃ p : (stallingsTwoCore (StallingsGraph.flower ws) hbase).graph.Path
          (stallingsTwoCore (StallingsGraph.flower ws) hbase).base
          (stallingsTwoCore (StallingsGraph.flower ws) hbase).base,
        SerreGraph.Path.IsReduced
          (stallingsTwoCore (StallingsGraph.flower ws) hbase).graph p ∧
          (stallingsTwoCore (StallingsGraph.flower ws) hbase).read p = FreeGroup.of 0) := by
  intro ws hws hbase
  obtain ⟨hv, hd, -, hwords⟩ := flowerGraph_twoCore_reducedWords ws hws hbase
  have hmem01 : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ∈
      Subgroup.closure {g : FreeGroup (Fin 2) | ∃ w ∈ ws, FreeGroup.mk w = g} :=
    Subgroup.subset_closure ⟨[(0, true), (1, true)], by simp [ws],
      (FreeGroup.mul_mk (L₁ := [(0, true)]) (L₂ := [(1, true)])).symm⟩
  have hmem1 : FreeGroup.of (1 : Fin 2) ∈
      Subgroup.closure {g : FreeGroup (Fin 2) | ∃ w ∈ ws, FreeGroup.mk w = g} :=
    Subgroup.subset_closure ⟨[(1, true)], by simp [ws], rfl⟩
  have hmem0 : FreeGroup.of (0 : Fin 2) ∈
      Subgroup.closure {g : FreeGroup (Fin 2) | ∃ w ∈ ws, FreeGroup.mk w = g} := by
    simpa [mul_assoc] using Subgroup.mul_mem _ hmem01 (Subgroup.inv_mem _ hmem1)
  exact ⟨hv, hd, (hwords _).1.mp hmem01, (hwords _).2.mp ((hwords _).1.mp hmem0)⟩

/-- A lollipop `StallingsGraph (Fin 2)` on two vertices `{false, true}` (`false` is the base with
a loop labelled by `0`,
  and `true` is a pendant vertex joined to `false` by an edge labelled `1`). -/
@[expose] def lollipopStallingsGraph : TauCeti.StallingsGraph (Fin 2) where
  graph :=
    { V := Bool
      E := Bool × Bool
      src := fun e ↦ if e.1 then e.2 else false
      rev := fun e ↦ (e.1, !e.2)
      rev_rev := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
      rev_ne := fun ⟨_, b⟩ h ↦ by have hb := congrArg Prod.snd h; cases b <;> simp at hb }
  base := false
  label := fun e ↦ (if e.1 then 1 else 0, e.2)
  label_rev := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Strict-pruning lollipop witness: the base vertex `false` lies in `cyclicVertices`, the
pendant vertex `true` and pendant darts `(true, true), (true, false)` are strictly pruned by
`stallingsTwoCore`, yet the accepted subgroup `Subgroup.closure {FreeGroup.of 0}` and cyclically
reduced closed-path reads are preserved. -/
theorem lollipopWitness_strict_pruning_and_invariance :
    let S := lollipopStallingsGraph
    let loopDart : S.graph.E := (false, true)
    let loopHom : @Quiver.Hom S.graph.V S.graph.toQuiver S.base S.base := ⟨loopDart, rfl, rfl⟩
    let loopPath : S.graph.Path S.base S.base := loopHom.toPath
    have hbase : S.base ∈ S.graph.cyclicVertices := by
      refine (S.graph.mem_cyclicVertices_iff S.base).mpr ⟨loopPath, by simp [loopPath], ?_⟩
      exact TauCeti.SerreGraph.Path.isCyclicallyReduced_of_nodup_map_toGeomEdge_darts S.graph
        (by rw [TauCeti.SerreGraph.Path.darts_toPath]; simp)
    (true : Bool) ∉ S.graph.cyclicVertices ∧
      (true, true) ∉ S.graph.cyclicDarts ∧
      (true, false) ∉ S.graph.cyclicDarts ∧
      (stallingsTwoCore S hbase).subgroup (stallingsTwoCore S hbase).base = S.subgroup S.base ∧
      FreeGroup.of (0 : Fin 2) ∈
        (stallingsTwoCore S hbase).subgroup (stallingsTwoCore S hbase).base ∧
      ∃ q : (stallingsTwoCore S hbase).graph.Path
          (stallingsTwoCore S hbase).base (stallingsTwoCore S hbase).base,
        TauCeti.SerreGraph.Path.IsCyclicallyReduced (stallingsTwoCore S hbase).graph q ∧
          (stallingsTwoCore S hbase).read q = FreeGroup.of 0 := by
  intro S loopDart loopHom loopPath hbase
  have hdeg_true : S.graph.degree (true : S.graph.V) = 1 :=
    (TauCeti.SerreGraph.degree_eq_one_iff (Γ := S.graph) (a := (true : S.graph.V))).mpr
      ⟨(true, true), rfl, fun ⟨a, b⟩ hf ↦ by cases a <;> cases b <;> simp_all [S,
        lollipopStallingsGraph]⟩
  have hnot_true : (true : Bool) ∉ S.graph.cyclicVertices := fun hmem ↦
    absurd (hdeg_true ▸ S.graph.two_le_degree_of_mem_cyclicVertices hmem) (by decide)
  have hinv := stallingsRead_invariant_on_twoCore S hbase
  have hloop_cr : TauCeti.SerreGraph.Path.IsCyclicallyReduced S.graph loopPath :=
    TauCeti.SerreGraph.Path.isCyclicallyReduced_of_nodup_map_toGeomEdge_darts S.graph
      (by rw [TauCeti.SerreGraph.Path.darts_toPath]; simp)
  have hloop_read : S.read loopPath = FreeGroup.of 0 := by
    rw [TauCeti.StallingsGraph.read_toPath]; rfl
  obtain ⟨q, hq_cr, hq_read⟩ := (hinv.2.2 (FreeGroup.of 0)).mp ⟨loopPath, hloop_cr, hloop_read⟩
  have h0_mem : FreeGroup.of (0 : Fin 2) ∈
      (stallingsTwoCore S hbase).subgroup (stallingsTwoCore S hbase).base := by
    rw [TauCeti.StallingsGraph.mem_subgroup_iff]; exact ⟨q, hq_read⟩
  exact ⟨hnot_true, fun h ↦ hnot_true (S.graph.src_mem_cyclicVertices h),
    fun h ↦ hnot_true (S.graph.tgt_mem_cyclicVertices h), hinv.1, h0_mem, q, hq_cr, hq_read⟩

/-- Five-vertex bow-tie graph consisting of two triangles `{0, 1, 2}` and `{2, 3, 4}` sharing
cut vertex `2`. -/
@[expose] def bowtieFin5 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelBowtieFin5Adj : DecidableRel bowtieFin5.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))))

private theorem connected_bowtieFin5 : bowtieFin5.Connected := by
  have hreach2 : ∀ v : Fin 5, bowtieFin5.Reachable v 2 := fun v ↦ by
    by_cases hv : v = 2
    · exact hv ▸ .rfl
    · exact SimpleGraph.Adj.reachable (by fin_cases v <;> simp_all [bowtieFin5])
  exact ⟨fun u v ↦ (hreach2 u).trans (hreach2 v).symm⟩

private theorem mem_support_two_bowtieFin5 {a b : Fin 5} (p : bowtieFin5.Walk a b) :
    a.1 ≤ 2 → 2 ≤ b.1 → (2 : Fin 5) ∈ p.support := by
  induction p with
  | @nil u =>
    intro ha hb; have hu : u = 2 := Fin.ext (by omega); subst hu
    exact SimpleGraph.Walk.start_mem_support _
  | @cons u v _ hadj _ ih =>
    intro _ hb
    by_cases hu : u = 2
    · simp [hu]
    · exact List.mem_cons_of_mem _ (ih (hadj.2.elim And.right fun h ↦ by omega) hb)

private theorem isBlock_bowtieFin5_aux (B : Set (Fin 5)) (x₀ : Fin 5) (hx₀ : x₀ ∈ B)
    (h2B : (2 : Fin 5) ∈ B) (hne02 : x₀ ≠ 2) (hcard : B.encard = 3)
    (htop : bowtieFin5.induce B = ⊤)
    (hwalk : ∀ {a b : Fin 5} (q : bowtieFin5.Walk a b),
      a = x₀ → b ∉ B → (2 : Fin 5) ∈ q.support) :
    bowtieFin5.IsBlock B := by
  have h2 : (bowtieFin5.induce B).IsVertexConnected 2 := by
    rw [htop, SimpleGraph.isVertexConnected_top_iff, ENat.card_coe_set_eq, hcard]; decide
  obtain ⟨-, hconn, hcut⟩ := SimpleGraph.isVertexConnected_two_iff.mp h2
  refine SimpleGraph.isBlock_iff.mpr ⟨hconn, hcut, fun C hCconn hCcut hBC ↦
    Set.Subset.antisymm hBC fun x hxC ↦ by_contra fun hxB ↦ ?_⟩
  apply hCcut ⟨2, hBC h2B⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨⟨x₀, hBC hx₀⟩, ⟨x, hxC⟩, fun h ↦ hne02 (Subtype.mk.inj h),
    fun h ↦ hxB (Subtype.mk.inj h ▸ h2B), hCconn.preconnected _ _, fun q ↦ ?_⟩
  have h2m := hwalk (q.map (SimpleGraph.Embedding.induce C).toHom) rfl hxB
  rw [SimpleGraph.Walk.support_map, List.mem_map] at h2m
  obtain ⟨z, hz, hz_eq⟩ := h2m
  have hz_val : z.1 = 2 := hz_eq
  exact (show z = ⟨2, hBC h2B⟩ from Subtype.ext hz_val) ▸ hz

private theorem induce_bowtieFin5_left : bowtieFin5.induce ({0, 1, 2} : Set (Fin 5)) = ⊤ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq, bowtieFin5]
  fin_cases u <;> fin_cases v <;> simp_all

private theorem induce_bowtieFin5_right : bowtieFin5.induce ({2, 3, 4} : Set (Fin 5)) = ⊤ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq, bowtieFin5]
  fin_cases u <;> fin_cases v <;> simp_all

private theorem isBlock_bowtieFin5_left : bowtieFin5.IsBlock ({0, 1, 2} : Set (Fin 5)) :=
  isBlock_bowtieFin5_aux {0, 1, 2} 0 (by simp) (by simp) (by decide)
    (Set.encard_eq_three.mpr ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩)
    induce_bowtieFin5_left fun {a b} q ha hb ↦
      mem_support_two_bowtieFin5 q (by simp [ha]) (by fin_cases b <;> simp_all)

private theorem isBlock_bowtieFin5_right : bowtieFin5.IsBlock ({2, 3, 4} : Set (Fin 5)) :=
  isBlock_bowtieFin5_aux {2, 3, 4} 4 (by simp) (by simp) (by decide)
    (Set.encard_eq_three.mpr ⟨2, 3, 4, by decide, by decide, by decide, rfl⟩)
    induce_bowtieFin5_right fun {a b} q ha hb ↦ by
      have hr := mem_support_two_bowtieFin5 q.reverse (by fin_cases b <;> simp_all) (by simp [ha])
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr

private theorem isBlock_bowtieFin5_iff {B : Set (Fin 5)} :
    bowtieFin5.IsBlock B ↔ B = {0, 1, 2} ∨ B = {2, 3, 4} := by
  refine ⟨fun hB ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ isBlock_bowtieFin5_left)
    (fun h ↦ h ▸ isBlock_bowtieFin5_right)⟩
  obtain ⟨v, hvB⟩ := hB.nonempty
  have hnot_iso : ¬bowtieFin5.IsIsolated v := by
    by_cases hv : v = 2
    · subst hv; exact fun hiso ↦ hiso 0 (by decide)
    · refine fun hiso ↦ hiso 2 ?_; fin_cases v <;> simp_all [bowtieFin5]
  obtain ⟨u, huB, huv⟩ := hB.exists_adj_of_not_isIsolated_mem hnot_iso hvB
  rcases huv.2 with ⟨hv2, hu2⟩ | ⟨hv2, hu2⟩
  · exact Or.inl (hB.eq_of_adj_mem isBlock_bowtieFin5_left huv hvB huB
      (by fin_cases v <;> simp_all) (by fin_cases u <;> simp_all))
  · exact Or.inr (hB.eq_of_adj_mem isBlock_bowtieFin5_right huv hvB huB
      (by fin_cases v <;> simp_all) (by fin_cases u <;> simp_all))

theorem isCutVertex_bowtieFin5_iff {v : Fin 5} : bowtieFin5.IsCutVertex v ↔ v = 2 := by
  rw [SimpleGraph.isCutVertex_iff_exists_isBlock_ne]
  constructor
  · rintro ⟨B₁, B₂, hB₁, hB₂, hne, hv₁, hv₂⟩
    rcases isBlock_bowtieFin5_iff.mp hB₁ with rfl | rfl <;>
      rcases isBlock_bowtieFin5_iff.mp hB₂ with rfl | rfl
    · exact (hne rfl).elim
    · fin_cases v <;> simp_all
    · fin_cases v <;> simp_all
    · exact (hne rfl).elim
  · rintro rfl
    refine ⟨{0, 1, 2}, {2, 3, 4}, isBlock_bowtieFin5_left, isBlock_bowtieFin5_right, ?_,
      by simp, by simp⟩
    intro h; have h0 : (0 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)) := by simp
    rw [h] at h0; simp at h0

/-- Bow-tie positive witness on `bowtieFin5`: cut vertex `2` has block-cut degree `2` equal to
`Nat.card c2.DeletedComponent`, both blocks are leaves of the block-cut tree (`leafCount = 2`),
the Euler counts hold (`2 + 1 = 2 + 1`), and each block has cycle rank `1` summing to `2`. -/
theorem bowtieFin5_blockCut_and_cycleRank_witness :
    let c2 : bowtieFin5.CutVertex := ⟨2, isCutVertex_bowtieFin5_iff.mpr rfl⟩
    (bowtieFin5.blockCutGraph.neighborSet (.inr c2)).ncard = 2 ∧
      Nat.card c2.DeletedComponent = 2 ∧
      {B : bowtieFin5.BlockVertex |
        (bowtieFin5.blockCutGraph.neighborSet (.inl B)).ncard = 1}.ncard = 2 ∧
      Nat.card bowtieFin5.BlockVertex + Nat.card bowtieFin5.CutVertex = 3 ∧
      Nat.card bowtieFin5.blockCutGraph.edgeSet + Nat.card bowtieFin5.ConnectedComponent = 3 ∧
      (∀ B : bowtieFin5.BlockVertex,
        simpleCycleRank (bowtieFin5.induce (B : Set (Fin 5))) = 1) ∧
      simpleCycleRank bowtieFin5 = 2 := by
  classical
  let _ : Fintype bowtieFin5.BlockVertex := Fintype.ofFinite _
  let _ : bowtieFin5.blockCutGraph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let BL : bowtieFin5.BlockVertex := ⟨{0, 1, 2}, isBlock_bowtieFin5_left⟩
  let BR : bowtieFin5.BlockVertex := ⟨{2, 3, 4}, isBlock_bowtieFin5_right⟩
  have hBLR : BL ≠ BR := fun h ↦ by
    have h0 : (0 : Fin 5) ∈ (BL : Set (Fin 5)) := by simp [BL]
    rw [congrArg Subtype.val h] at h0; simp [BR] at h0
  have hunivB : (Finset.univ : Finset bowtieFin5.BlockVertex) = {BL, BR} := by
    ext B; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (isBlock_bowtieFin5_iff.mp B.2).imp Subtype.ext Subtype.ext
  have hcardB : Nat.card bowtieFin5.BlockVertex = 2 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hunivB, Finset.card_pair hBLR]
  let c2 : bowtieFin5.CutVertex := ⟨2, isCutVertex_bowtieFin5_iff.mpr rfl⟩
  have hcardC : Nat.card bowtieFin5.CutVertex = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun c d ↦ Subtype.ext
      ((isCutVertex_bowtieFin5_iff.mp c.2).trans (isCutVertex_bowtieFin5_iff.mp d.2).symm)⟩, ⟨c2⟩⟩
  have hdeg_c2 : bowtieFin5.blockCutGraph.degree (.inr c2) = 2 := by
    rw [← bowtieFin5.blockCutGraph.card_neighborFinset_eq_degree]
    have hnf : bowtieFin5.blockCutGraph.neighborFinset (.inr c2) = {.inl BL, .inl BR} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases x with B | d
      · simp only [SimpleGraph.blockCutGraph_adj_cutVertex_block, Sum.inl.injEq]
        rcases isBlock_bowtieFin5_iff.mp B.2 with h | h
        · exact ⟨fun _ ↦ Or.inl (Subtype.ext h), fun _ ↦ by rw [h]; simp [c2]⟩
        · exact ⟨fun _ ↦ Or.inr (Subtype.ext h), fun _ ↦ by rw [h]; simp [c2]⟩
      · simp
    rw [hnf, Finset.card_pair (fun h ↦ hBLR (Sum.inl.inj h))]
  have hncard_c2 : (bowtieFin5.blockCutGraph.neighborSet (.inr c2)).ncard = 2 := by
    rw [bowtieFin5.blockCutGraph.ncard_neighborSet]; exact hdeg_c2
  have hdel_c2 : Nat.card c2.DeletedComponent = 2 := by
    have h1 := (cutVertex_degree_eq_deletedComponents bowtieFin5 c2).1; omega
  have hleaf_eq2 : {B : bowtieFin5.BlockVertex |
      (bowtieFin5.blockCutGraph.neighborSet (.inl B)).ncard = 1}.ncard = 2 := by
    have hge := (blockCutTree_leafCount_lowerBound bowtieFin5 connected_bowtieFin5 ⟨c2⟩).1
    have hset : {B : bowtieFin5.BlockVertex |
          (bowtieFin5.blockCutGraph.neighborSet (.inl B)).ncard = 1} =
        {B : bowtieFin5.BlockVertex | bowtieFin5.blockCutGraph.degree (.inl B) = 1} := by
      ext B; simp [bowtieFin5.blockCutGraph.ncard_neighborSet]
    have hle : {B : bowtieFin5.BlockVertex |
        bowtieFin5.blockCutGraph.degree (.inl B) = 1}.ncard ≤ 2 :=
      (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans
        (by rw [Set.ncard_univ, hcardB])
    rw [hset]; omega
  have heuler := (blockCutGraph_euler_count bowtieFin5).1
  have hblock_rank : ∀ B : bowtieFin5.BlockVertex,
      simpleCycleRank (bowtieFin5.induce (B : Set (Fin 5))) = 1 := fun B ↦ by
    have hcardV : (B : Set (Fin 5)).ncard = 3 := by
      rcases isBlock_bowtieFin5_iff.mp B.2 with h | h <;> rw [h]
      · exact Set.ncard_eq_three.mpr ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
      · exact Set.ncard_eq_three.mpr ⟨2, 3, 4, by decide, by decide, by decide, rfl⟩
    have htop : bowtieFin5.induce (B : Set (Fin 5)) = ⊤ := by
      rcases isBlock_bowtieFin5_iff.mp B.2 with h | h <;> rw [h]
      · exact induce_bowtieFin5_left
      · exact induce_bowtieFin5_right
    have hedgeB : (bowtieFin5.induce (B : Set (Fin 5))).edgeSet.ncard = 3 := by
      let _ : Fintype ↑(B : Set (Fin 5)) := Fintype.ofFinite _
      rw [htop]
      have hcoe : ((⊤ : SimpleGraph ↑(B : Set (Fin 5))).edgeFinset :
          Set (Sym2 ↑(B : Set (Fin 5)))) = (⊤ : SimpleGraph ↑(B : Set (Fin 5))).edgeSet := by
        ext e; simp
      rw [← hcoe, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcardV]; decide
    have hconnB : Nat.card (bowtieFin5.induce (B : Set (Fin 5))).ConnectedComponent = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y ↦ x.ind fun a ↦ y.ind fun b ↦
        SimpleGraph.ConnectedComponent.sound (B.2.connected a b)⟩,
        ⟨(bowtieFin5.induce (B : Set (Fin 5))).connectedComponentMk B.2.connected.nonempty.some⟩⟩
    rw [simpleCycleRank_def, hedgeB, hconnB, Nat.card_coe_set_eq, hcardV]
  have hsum_rank := sum_simpleCycleRank_blocks_eq bowtieFin5
  rw [hunivB, Finset.sum_pair hBLR, hblock_rank BL, hblock_rank BR] at hsum_rank
  exact ⟨hncard_c2, hdel_c2, hleaf_eq2, by omega, by omega, hblock_rank, hsum_rank.symm⟩

/-- Negative sharpness witness on `K_3` (`⊤ : SimpleGraph (Fin 3)`): `K_3` is connected, has
empty `CutVertex` (`IsEmpty`), has exactly `1` block (`Set.univ`), and has `0` leaves in
`blockCutGraph`, proving that the `Nonempty G.CutVertex` (or `2 ≤ Nat.card G.BlockVertex`)
hypothesis in `blockCutTree_leafCount_lowerBound` is sharp. -/
theorem completeFin3_negative_blockCut_leaf_witness :
    let K3 : SimpleGraph (Fin 3) := ⊤
    K3.Connected ∧ IsEmpty K3.CutVertex ∧ Nat.card K3.BlockVertex = 1 ∧
      {B : K3.BlockVertex | (K3.blockCutGraph.neighborSet (.inl B)).ncard = 1}.ncard = 0 ∧
      {x : K3.BlockCutVertex | (K3.blockCutGraph.neighborSet x).ncard = 1}.ncard = 0 := by
  classical
  let K3 : SimpleGraph (Fin 3) := ⊤
  have hconn : K3.Connected := SimpleGraph.connected_top
  have h2 : K3.IsVertexConnected 2 := by
    rw [SimpleGraph.isVertexConnected_top_iff, ENat.card_eq_coe_natCard,
      Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have hnocut : ∀ v : Fin 3, ¬K3.IsCutVertex v := (SimpleGraph.isVertexConnected_two_iff.mp h2).2.2
  have hempty_cut : IsEmpty K3.CutVertex := ⟨fun c ↦ hnocut c.1 c.2⟩
  have hblock_univ : K3.IsBlock Set.univ := by
    let e : K3.induce (Set.univ : Set (Fin 3)) ≃g K3 :=
      { toEquiv := Equiv.Set.univ (Fin 3), map_rel_iff' := Iff.rfl }
    rw [SimpleGraph.isBlock_iff]
    refine ⟨e.symm.connected_iff.mp hconn, fun v ↦ ?_,
      fun C _ _ hsub ↦ Set.Subset.antisymm hsub (Set.subset_univ C)⟩
    rw [← e.isCutVertex_iff]; exact hnocut (e v)
  let B0 : K3.BlockVertex := ⟨Set.univ, hblock_univ⟩
  have hcardB : Nat.card K3.BlockVertex = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun B₁ B₂ ↦ ?_⟩, ⟨B0⟩⟩
    obtain ⟨v₁, hv₁⟩ := B₁.2.nonempty
    obtain ⟨v₂, hv₂⟩ := B₂.2.nonempty
    obtain ⟨_, _, huniq₁⟩ :=
      SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem.mp (hnocut v₁)
    obtain ⟨_, _, huniq₂⟩ :=
      SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem.mp (hnocut v₂)
    exact Subtype.ext ((huniq₁ B₁.1 ⟨B₁.2, hv₁⟩).trans
      (huniq₁ Set.univ ⟨hblock_univ, Set.mem_univ v₁⟩).symm |>.trans
      ((huniq₂ B₂.1 ⟨B₂.2, hv₂⟩).trans
        (huniq₂ Set.univ ⟨hblock_univ, Set.mem_univ v₂⟩).symm).symm)
  have hdeg_ne_one : ∀ x : K3.BlockCutVertex, (K3.blockCutGraph.neighborSet x).ncard ≠ 1 := by
    intro x hx
    rcases x with B | c
    · obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hx]; decide)
      rw [K3.mem_neighborSet_blockCutGraph_block_iff] at hy
      obtain ⟨c, -, -⟩ := hy; exact hempty_cut.false c
    · exact hempty_cut.false c
  have hleafB : {B : K3.BlockVertex |
      (K3.blockCutGraph.neighborSet (.inl B)).ncard = 1}.ncard = 0 := by
    have hempty : {B : K3.BlockVertex |
        (K3.blockCutGraph.neighborSet (.inl B)).ncard = 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun B hB ↦ hdeg_ne_one (.inl B) hB
    simp only [hempty, Set.ncard_empty]
  have hleafX : {x : K3.BlockCutVertex |
      (K3.blockCutGraph.neighborSet x).ncard = 1}.ncard = 0 := by
    have hempty : {x : K3.BlockCutVertex | (K3.blockCutGraph.neighborSet x).ncard = 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hdeg_ne_one x hx
    simp only [hempty, Set.ncard_empty]
  exact ⟨hconn, hempty_cut, hcardB, hleafB, hleafX⟩

end Witnesses

end Combinatorics.StallingsBlockCutInterop
