/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Group

/-!
# Left-Coset Schreier Graphs

This module defines undirected simple left-coset Schreier graphs on quotient spaces `G ⧸ H`
with respect to a subset `S : Set G`, together with walk-word correspondences, connectivity,
shortest-word distance formulas, graph-isomorphism invariance of diameter, and a concrete
witness on `Equiv.Perm (Fin 3)` under standard Lean axioms:

1. **Left-coset Schreier graph (`SimpleGraph.leftCosetSchreier`)**: simple graph on `G ⧸ H` where
   distinct cosets `x` and `y` are adjacent when `y = s • x` or `x = s • y` for some `s ∈ S`,
   simplifying to `y = s • x` when `S` is closed under inversion.
2. **Connectivity (`SimpleGraph.connected_leftCosetSchreier`)**: subgroup-closure induction shows
   `x` is reachable from `g • x` for every `g ∈ Subgroup.closure S`, so `Subgroup.closure S = ⊤`
   implies connectivity of `SimpleGraph.leftCosetSchreier H S`.
3. **Walks and shortest-word distance (`SimpleGraph.dist_leftCosetSchreier_eq_sInf`)**: words in
   `S` upper-bound graph distance in `SimpleGraph.leftCosetSchreier H S`, and when `S` is a
   symmetric generating set of `G`, graph distance equals the minimum length of a word in `S`
   transporting one coset to the other.
4. **Diameter invariance and concrete witness**: `SimpleGraph.iso_diam_eq` shows graph
   isomorphisms preserve `SimpleGraph.diam`, and `SimpleGraph.leftCosetSchreier_perm_three_witness`
   exhibits connectivity and distance `1` on `Equiv.Perm (Fin 3)` modulo a cyclic reflection
   subgroup.

## Main declarations

* `SimpleGraph.leftCosetSchreier`, `SimpleGraph.leftCosetSchreier_def`,
  `SimpleGraph.leftCosetSchreier_adj`, `SimpleGraph.leftCosetSchreier_adj_of_symm`.
* `SimpleGraph.reachable_smul_leftCosetSchreier_of_mem_closure`,
  `SimpleGraph.connected_leftCosetSchreier`.
* `SimpleGraph.exists_walk_leftCosetSchreier_le_length`,
  `SimpleGraph.dist_leftCosetSchreier_le_length`,
  `SimpleGraph.exists_list_of_walk_leftCosetSchreier`,
  `SimpleGraph.exists_list_eq_dist_leftCosetSchreier`,
  `SimpleGraph.le_dist_leftCosetSchreier_iff`,
  `SimpleGraph.dist_leftCosetSchreier_eq_sInf`.
* `SimpleGraph.iso_diam_eq`, `SimpleGraph.leftCosetSchreier_perm_three_witness`.
-/

public section

namespace SimpleGraph

section LeftCosetSchreier

variable {G : Type*} [Group G]

/-- The undirected simple left-coset Schreier graph on `G ⧸ H` with connection set `S`, in which
two distinct left cosets `x` and `y` are adjacent when `y = s • x` or `x = s • y` for some
`s ∈ S`. -/
@[expose] def leftCosetSchreier (H : Subgroup G) (S : Set G) : SimpleGraph (G ⧸ H) where
  Adj x y := x ≠ y ∧ ∃ s ∈ S, y = s • x ∨ x = s • y
  symm := ⟨fun _ _ ⟨hne, s, hs, hor⟩ ↦ ⟨hne.symm, s, hs, hor.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Defining characterization of `SimpleGraph.leftCosetSchreier`. -/
theorem leftCosetSchreier_def (H : Subgroup G) (S : Set G) :
    leftCosetSchreier H S =
      { Adj := fun x y ↦ x ≠ y ∧ ∃ s ∈ S, y = s • x ∨ x = s • y
        symm := ⟨fun _ _ ⟨hne, s, hs, hor⟩ ↦ ⟨hne.symm, s, hs, hor.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency in `SimpleGraph.leftCosetSchreier H S`. -/
theorem leftCosetSchreier_adj {H : Subgroup G} {S : Set G} {x y : G ⧸ H} :
    (leftCosetSchreier H S).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, y = s • x ∨ x = s • y := Iff.rfl

/-- When `S` is closed under inversion, two cosets `x` and `y` are adjacent in
`SimpleGraph.leftCosetSchreier H S` if and only if `x ≠ y` and `y = s • x` for some `s ∈ S`. -/
theorem leftCosetSchreier_adj_of_symm {H : Subgroup G} {S : Set G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {x y : G ⧸ H} :
    (leftCosetSchreier H S).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, y = s • x := by
  rw [leftCosetSchreier_adj]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, Or.inl hy⟩⟩
  rintro ⟨s, hs, rfl | rfl⟩
  · exact ⟨s, hs, rfl⟩
  · exact ⟨s⁻¹, hsym s hs, (inv_smul_smul s y).symm⟩

/-- Every element in `Subgroup.closure S` connects any coset `x : G ⧸ H` to `g • x` in
`SimpleGraph.leftCosetSchreier H S`. -/
theorem reachable_smul_leftCosetSchreier_of_mem_closure {H : Subgroup G} {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) (x : G ⧸ H) :
    (leftCosetSchreier H S).Reachable x (g • x) := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem s hs =>
    by_cases h : x = s • x
    · exact h ▸ Reachable.refl x
    · exact Adj.reachable ⟨h, s, hs, Or.inl rfl⟩
  | one => rw [one_smul]
  | mul a b _ _ iha ihb => rw [mul_smul]; exact (ihb x).trans (iha (b • x))
  | inv a _ iha => have h := (iha (a⁻¹ • x)).symm; rwa [smul_inv_smul] at h

/-- When `Subgroup.closure S = ⊤`, the left-coset Schreier graph
`SimpleGraph.leftCosetSchreier H S` is connected. -/
theorem connected_leftCosetSchreier {H : Subgroup G} {S : Set G}
    (hgen : Subgroup.closure S = ⊤) :
    (leftCosetSchreier H S).Connected where
  preconnected x y := by
    induction x using QuotientGroup.induction_on with | H g₁ =>
    induction y using QuotientGroup.induction_on with | H g₂ =>
    have hmem : g₂ * g₁⁻¹ ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top _
    have hr := reachable_smul_leftCosetSchreier_of_mem_closure (H := H) hmem (QuotientGroup.mk g₁)
    rwa [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right] at hr
  nonempty := ⟨QuotientGroup.mk 1⟩

/-- Any word `L : List G` of elements of `S` yields a walk of length at most `L.length` from `x`
to `L.prod • x` in `SimpleGraph.leftCosetSchreier H S`. -/
theorem exists_walk_leftCosetSchreier_le_length {H : Subgroup G} {S : Set G}
    {L : List G} (hL : ∀ s ∈ L, s ∈ S) (x : G ⧸ H) :
    ∃ p : (leftCosetSchreier H S).Walk x (L.prod • x), p.length ≤ L.length := by
  induction L with
  | nil => rw [List.prod_nil, one_smul]; exact ⟨Walk.nil, le_rfl⟩
  | cons s L' ih =>
    obtain ⟨p, hp⟩ := ih (fun t ht ↦ hL t (List.mem_cons_of_mem s ht))
    have hs : s ∈ S := hL s List.mem_cons_self
    rw [List.prod_cons, mul_smul]
    by_cases heq : L'.prod • x = s • (L'.prod • x)
    · refine ⟨p.copy rfl heq, ?_⟩
      rw [Walk.length_copy]
      exact hp.trans (Nat.le_succ _)
    · have hadj : (leftCosetSchreier H S).Adj (L'.prod • x) (s • (L'.prod • x)) :=
        ⟨heq, s, hs, Or.inl rfl⟩
      refine ⟨p.append (Walk.cons hadj Walk.nil), ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, List.length_cons]
      exact Nat.add_le_add_right hp 1

/-- For any word `L : List G` with entries in `S`, the graph distance in
`SimpleGraph.leftCosetSchreier H S` from `x` to `L.prod • x` is at most `L.length`. -/
theorem dist_leftCosetSchreier_le_length {H : Subgroup G} {S : Set G}
    {L : List G} (hL : ∀ s ∈ L, s ∈ S) (x : G ⧸ H) :
    (leftCosetSchreier H S).dist x (L.prod • x) ≤ L.length := by
  obtain ⟨p, hp⟩ := exists_walk_leftCosetSchreier_le_length (H := H) hL x
  exact (dist_le p).trans hp

/-- When `S` is symmetric, every walk in `SimpleGraph.leftCosetSchreier H S` from `x` to `y` is
realized by a word `L : List G` in `S` of the exact same length with `y = L.prod • x`. -/
theorem exists_list_of_walk_leftCosetSchreier {H : Subgroup G} {S : Set G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {x y : G ⧸ H} (p : (leftCosetSchreier H S).Walk x y) :
    ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ y = L.prod • x ∧ L.length = p.length := by
  induction p with
  | nil => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), (one_smul G _).symm, rfl⟩
  | @cons u v w hadj p' ih =>
    obtain ⟨s, hs, rfl⟩ := ((leftCosetSchreier_adj_of_symm hsym).mp hadj).2
    obtain ⟨L', hL', rfl, hlen⟩ := ih
    refine ⟨L' ++ [s], fun t ht ↦ ?_, ?_, ?_⟩
    · rcases List.mem_append.mp ht with ht' | ht'
      · exact hL' t ht'
      · exact (List.mem_singleton.mp ht') ▸ hs
    · rw [List.prod_append, List.prod_singleton, mul_smul]
    · rw [List.length_append, List.length_singleton, hlen, Walk.length_cons]

/-- When `Subgroup.closure S = ⊤` and `S` is symmetric, the graph distance between any two left
cosets in `SimpleGraph.leftCosetSchreier H S` is achieved by a word in `S`. -/
theorem exists_list_eq_dist_leftCosetSchreier {H : Subgroup G} {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (x y : G ⧸ H) :
    ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ y = L.prod • x ∧
      L.length = (leftCosetSchreier H S).dist x y := by
  obtain ⟨p, hp⟩ := (connected_leftCosetSchreier (H := H) hgen).exists_walk_length_eq_dist x y
  obtain ⟨L, hL, hy, hlen⟩ := exists_list_of_walk_leftCosetSchreier hsym p
  exact ⟨L, hL, hy, hlen.trans hp⟩

/-- Lower-bound characterization of distances in `SimpleGraph.leftCosetSchreier H S` when `S` is a
symmetric generating set of `G`. -/
theorem le_dist_leftCosetSchreier_iff {H : Subgroup G} {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {x y : G ⧸ H} {k : ℕ} :
    k ≤ (leftCosetSchreier H S).dist x y ↔
      ∀ L : List G, (∀ s ∈ L, s ∈ S) → y = L.prod • x → k ≤ L.length := by
  refine ⟨fun hk L hL hy ↦ hk.trans (hy ▸ dist_leftCosetSchreier_le_length hL x), fun hall ↦ ?_⟩
  obtain ⟨L, hL, hy, hlen⟩ := exists_list_eq_dist_leftCosetSchreier hgen hsym x y
  exact hlen ▸ hall L hL hy

/-- Shortest-word formula for distances in `SimpleGraph.leftCosetSchreier H S` when `S` is a
symmetric generating set of `G`. -/
theorem dist_leftCosetSchreier_eq_sInf {H : Subgroup G} {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (x y : G ⧸ H) :
    (leftCosetSchreier H S).dist x y =
      sInf {k : ℕ | ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ y = L.prod • x ∧ L.length = k} := by
  obtain ⟨L₀, hL₀, hy₀, hlen₀⟩ := exists_list_eq_dist_leftCosetSchreier hgen hsym x y
  refine le_antisymm (le_csInf ⟨L₀.length, L₀, hL₀, hy₀, rfl⟩ ?_)
    (Nat.sInf_le ⟨L₀, hL₀, hy₀, hlen₀⟩)
  rintro _ ⟨L, hL, rfl, rfl⟩
  exact dist_leftCosetSchreier_le_length hL x

/-- Graph isomorphisms preserve `SimpleGraph.diam`. -/
theorem iso_diam_eq {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : G₁.diam = G₂.diam := by
  have hed : G₁.ediam = G₂.ediam := le_antisymm
    (ediam_le_of_edist_le fun u v ↦ e.edist_eq u v ▸ edist_le_ediam)
    (ediam_le_of_edist_le fun u v ↦ e.symm.edist_eq u v ▸ edist_le_ediam)
  rw [diam, diam, hed]

/-- Concrete witness on `Equiv.Perm (Fin 3)`: for the cyclic subgroup generated by the adjacent
transposition `Equiv.swap (0 : Fin 3) 1` and the symmetric generating set
`{Equiv.swap 0 1, Equiv.swap 1 2}`, `SimpleGraph.leftCosetSchreier` is connected and the
cosets of `1` and `Equiv.swap 1 2` are at graph distance `1`. -/
theorem leftCosetSchreier_perm_three_witness :
    let H : Subgroup (Equiv.Perm (Fin 3)) :=
      Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let S : Set (Equiv.Perm (Fin 3)) :=
      {Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2}
    (leftCosetSchreier H S).Connected ∧
      (leftCosetSchreier H S).dist
        (QuotientGroup.mk 1) (QuotientGroup.mk (Equiv.swap (1 : Fin 3) 2)) = 1 := by
  intro H S
  let s₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs₀ : s₀ ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S, s₀])
  have hs₁ : s₁ ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S, s₁])
  have hgen : Subgroup.closure S = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hall : ∀ x : Equiv.Perm (Fin 3),
        x ∈ ({1, Equiv.swap 0 1, Equiv.swap 1 2,
          Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
          Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by
      decide
    have hmem := hall g
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact hs₀
    · exact hs₁
    · exact mul_mem hs₀ hs₁
    · exact mul_mem hs₁ hs₀
    · exact mul_mem (mul_mem hs₀ hs₁) hs₀
  have hconn : (leftCosetSchreier H S).Connected := connected_leftCosetSchreier hgen
  refine ⟨hconn, le_antisymm ?_ ?_⟩
  · have hle := dist_leftCosetSchreier_le_length (H := H) (S := S) (L := [s₁])
      (fun t ht ↦ by
        rw [List.mem_singleton.mp ht]
        simp [S, s₁])
      (QuotientGroup.mk 1)
    simpa [MulAction.Quotient.smul_mk, s₁] using hle
  · have hne : (QuotientGroup.mk 1 : Equiv.Perm (Fin 3) ⧸ H) ≠ QuotientGroup.mk s₁ := by
      intro heq
      rw [QuotientGroup.eq, inv_one, one_mul] at heq
      dsimp only [H, s₀] at heq
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp heq
      have hs₀_sq : s₀ ^ (2 : ℤ) = 1 := by decide
      obtain ⟨q, hq⟩ : ∃ q : ℤ, k = 2 * q + k % 2 := ⟨k / 2, by omega⟩
      have hmod : s₀ ^ k = s₀ ^ (k % 2) := by
        conv_lhs => rw [hq]
        rw [zpow_add, zpow_mul, hs₀_sq, one_zpow, one_mul]
      dsimp only [s₀] at hmod
      rw [hmod] at hk
      have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hrem with h0 | h1
      · rw [h0, zpow_zero] at hk
        exact absurd hk (by decide)
      · rw [h1, zpow_one] at hk
        exact absurd hk (by decide)
    exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne ((hconn.preconnected _ _).dist_eq_zero_iff.mp h0)

end LeftCosetSchreier

end SimpleGraph
