/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Hamilton-Connected and Hamilton-Laceable Graphs: Bipartite and Degree Obstructions

This module defines Hamilton-connected and Hamilton-laceable simple graphs, establishes
isomorphism invariance, proves universal bipartite and minimum-degree obstructions under standard
Lean axioms, and records concrete small-order Cayley and cycle witnesses on $C_3$ and $C_6$.

## Main definitions

* `PaperLib.SimpleGraph.IsHamiltonConnected`: every pair of distinct vertices is joined by a
  Hamiltonian walk.
* `PaperLib.SimpleGraph.IsHamiltonLaceable`: `G` admits a proper `2`-coloring such that every
  pair of vertices in opposite color classes is joined by a Hamiltonian walk.

## Main results

* `PaperLib.SimpleGraph.Iso.isHamiltonConnected_iff`,
  `PaperLib.SimpleGraph.Iso.isHamiltonLaceable_iff`: graph-isomorphism invariance of
  Hamilton-connectedness and Hamilton-laceability.
* `PaperLib.SimpleGraph.IsHamiltonLaceable.isBipartite`: every Hamilton-laceable graph is
  bipartite.
* `PaperLib.SimpleGraph.IsHamiltonConnected.not_isBipartite_of_four_le_card`: no bipartite
  simple graph on at least `4` vertices is Hamilton-connected.
* `PaperLib.SimpleGraph.IsHamiltonConnected.three_le_degree_of_four_le_card`: every
  Hamilton-connected simple graph on at least `4` vertices has minimum degree at least `3`.
* `PaperLib.SimpleGraph.addCayley_zmod_three_isCycle_and_isHamiltonConnected`: boundary witness
  showing `addCayley ({1, 2} : Set (ZMod 3))` is connected, isomorphic to `cycleGraph 3`, and
  Hamilton-connected.
* `PaperLib.SimpleGraph.cycleGraph_six_bipartite_not_isHamiltonLaceable`: sharpness witness
  showing `cycleGraph 6` is connected and bipartite yet not Hamilton-laceable.

## References

* C. C. Chen and N. F. Quimpo, *On strongly hamiltonian abelian group graphs*, in Combinatorial
  Mathematics VIII, Lecture Notes in Math. **884**, Springer, 1981, pp. 23–34,
  `doi:10.1007/bfb0091805`.
* D. Witte and J. A. Gallian, *A survey: Hamiltonian cycles in Cayley graphs*, Discrete Math.
  **51** (1984), no. 3, 293–304, `doi:10.1016/0012-365x(84)90010-4`.
* R. Diestel, *Graph Theory*, 6th ed., Springer, 2025, `doi:10.1007/978-3-662-70107-2`.
-/

public section

open Finset Function

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Hamilton-Connected and Hamilton-Laceable Graphs, and Necessity Bounds -/

section DefinitionsAndNecessity

/-- A simple graph `G` is **Hamilton-connected** if every pair of distinct vertices `u ≠ v` is
joined by a Hamiltonian path. -/
def IsHamiltonConnected {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHamiltonConnected`. -/
theorem isHamiltonConnected_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    IsHamiltonConnected G = ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsHamiltonConnected`. -/
theorem isHamiltonConnected_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    IsHamiltonConnected G ↔ ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian := by rfl

/-- A simple graph `G` is **Hamilton-laceable** if `G` admits a proper `2`-coloring `c` such that
every pair of vertices `u, v` in opposite color classes (`c u ≠ c v`) is joined by a Hamiltonian
path. -/
def IsHamiltonLaceable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ c : G.Coloring (Fin 2), ∀ u v : V, c u ≠ c v → ∃ p : G.Walk u v, p.IsHamiltonian

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHamiltonLaceable`. -/
theorem isHamiltonLaceable_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    IsHamiltonLaceable G =
      ∃ c : G.Coloring (Fin 2), ∀ u v : V, c u ≠ c v → ∃ p : G.Walk u v, p.IsHamiltonian := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsHamiltonLaceable`. -/
theorem isHamiltonLaceable_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    IsHamiltonLaceable G ↔
      ∃ c : G.Coloring (Fin 2), ∀ u v : V, c u ≠ c v → ∃ p : G.Walk u v, p.IsHamiltonian := by rfl

/-- Every Hamilton-laceable simple graph is bipartite. -/
theorem IsHamiltonLaceable.isBipartite {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (h : IsHamiltonLaceable G) : G.IsBipartite :=
  let ⟨c, _⟩ := h; ⟨c⟩

/-- Hamilton-connectedness is invariant under graph isomorphism. -/
theorem Iso.isHamiltonConnected_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsHamiltonConnected G ↔ IsHamiltonConnected H := by
  refine ⟨fun hG u v huv ↦ ?_, fun hH u v huv ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hG (e.symm u) (e.symm v) (e.symm.injective.ne huv)
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v),
      (hp.map e.bijective).copy _ _⟩
  · obtain ⟨p, hp⟩ := hH (e u) (e v) (e.injective.ne huv)
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v),
      (hp.map e.symm.bijective).copy _ _⟩

/-- Hamilton-laceability is invariant under graph isomorphism. -/
theorem Iso.isHamiltonLaceable_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsHamiltonLaceable G ↔ IsHamiltonLaceable H := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · refine ⟨Coloring.mk (fun w ↦ c (e.symm w))
      (fun {a b} hab ↦ c.valid (e.symm.map_adj_iff.mpr hab)), fun u v huv ↦ ?_⟩
    obtain ⟨p, hp⟩ := hc (e.symm u) (e.symm v) huv
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v),
      (hp.map e.bijective).copy _ _⟩
  · refine ⟨Coloring.mk (fun v ↦ c (e v))
      (fun {a b} hab ↦ c.valid (e.map_adj_iff.mpr hab)), fun u v huv ↦ ?_⟩
    obtain ⟨p, hp⟩ := hc (e u) (e v) huv
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v),
      (hp.map e.symm.bijective).copy _ _⟩

/-- Along any walk `p : G.Walk u v` in a `2`-colored graph `c : G.Coloring (Fin 2)`, consecutive
colors alternate: `c v = c u + p.length` in `Fin 2` (`c u = c v ↔ Even p.length`). -/
private lemma coloring_fin_two_walk_parity {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    (c u = c v ↔ Even p.length) ∧
      2 * (p.support.filter (fun x ↦ c x = c u)).length =
        p.length + if c u = c v then 2 else 1 := by
  induction p with
  | nil =>
    simp
  | @cons a b w hab rest ih =>
    have hcab : c a ≠ c b := c.valid hab
    have hflip : ∀ z : Fin 2, z ≠ c a ↔ z = c b := by
      revert hcab; generalize c a = x, c b = y
      intro hxy z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    have hpar : c a = c w ↔ ¬ (c b = c w) := by
      revert hcab; generalize c a = x, c b = y, c w = z
      intro hxy; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    have hpar_iff : c a = c w ↔ Even (rest.length + 1) := by
      rw [hpar, ih.1, Nat.even_add_one]
    refine ⟨hpar_iff, ?_⟩
    have hpart_len : ∀ l : List V,
        (l.filter (fun x ↦ decide (c x = c a))).length +
          (l.filter (fun x ↦ decide (c x = c b))).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih_l =>
        have hxa : c x = c a ↔ c x ≠ c b :=
          ⟨fun h1 h2 ↦ hcab (h1.symm.trans h2),
            fun hnb ↦ Classical.byContradiction fun hna ↦ hnb ((hflip (c x)).mp hna)⟩
        by_cases hxb : c x = c b
        · simp [hxb, hcab.symm]; omega
        · have hxa' : c x = c a := hxa.mpr hxb
          simp [hxa', hcab]; omega
    have hsum := (hpart_len rest.support).trans rest.length_support
    have hhead :
        ((Walk.cons hab rest).support.filter (fun x ↦ decide (c x = c a))).length =
          (rest.support.filter (fun x ↦ decide (c x = c a))).length + 1 := by
      simp [Walk.support_cons]
    rw [hhead, Walk.length_cons]
    have h2 := ih.2
    by_cases hbw : c b = c w
    · have haw : c a ≠ c w := hpar.not.mpr (not_not.mpr hbw)
      have hif1 : (if c b = c w then 2 else 1) = 2 := by simp [hbw]
      have hif2 : (if c a = c w then 2 else 1) = 1 := by simp [haw]
      rw [hif1] at h2
      rw [hif2]
      omega
    · have haw : c a = c w := hpar.mpr hbw
      have hif1 : (if c b = c w then 2 else 1) = 1 := by simp [hbw]
      have hif2 : (if c a = c w then 2 else 1) = 2 := by simp [haw]
      rw [hif1] at h2
      rw [hif2]
      omega

/-- **Bipartite Non-Hamilton-Connectedness**: no bipartite simple graph on at least `4` vertices is
Hamilton-connected. -/
theorem IsHamiltonConnected.not_isBipartite_of_four_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hham : IsHamiltonConnected G) (hcard : 4 ≤ Fintype.card V) :
    ¬ G.IsBipartite := by
  rintro ⟨c⟩
  set c₀ := Finset.univ.filter fun x : V ↦ c x = 0
  set c₁ := Finset.univ.filter fun x : V ↦ c x = 1
  have hpart : c₀.card + c₁.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
        have h0 := (Finset.mem_filter.mp hx₀).2
        have h1 := (Finset.mem_filter.mp hx₁).2
        exact absurd (h0.symm.trans h1) (by decide))]
    congr 1; ext x
    simp only [c₀, c₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize c x = z; fin_cases z <;> simp
  -- Helper: for any `u ≠ v` with `c u = c v`, a Hamiltonian path `p : G.Walk u v` forces `Even
  -- (Fintype.card V - 1)` AND `2 * (univ.filter (c · = c u)).card = Fintype.card V + 1`.
  have hsame_col : ∀ {u v : V}, u ≠ v → c u = c v →
      Even (Fintype.card V - 1) ∧
        2 * (Finset.univ.filter (fun x ↦ c x = c u)).card = Fintype.card V + 1 := by
    intro u v huv hcuv
    obtain ⟨p, hp⟩ := hham u v huv
    obtain ⟨hpar, hcnt⟩ := coloring_fin_two_walk_parity c p
    have hlen : p.length = Fintype.card V - 1 := hp.length_eq
    have hev : Even (Fintype.card V - 1) := hlen ▸ hpar.mp hcuv
    have hfilt_eq :
        (p.support.filter (fun x ↦ decide (c x = c u))).length =
          (Finset.univ.filter (fun x ↦ c x = c u)).card := by
      rw [← List.toFinset_card_of_nodup (hp.isPath.support_nodup.filter _),
        List.toFinset_filter, hp.toFinset_support]
      simp only [decide_eq_true_eq]
    have hif : (if c u = c v then 2 else 1) = 2 := by simp [hcuv]
    rw [hfilt_eq, hlen, hif] at hcnt
    exact ⟨hev, by omega⟩
  by_cases hevenV : Even (Fintype.card V)
  · have h2 : 2 ≤ c₀.card ∨ 2 ≤ c₁.card := by omega
    rcases h2 with h2 | h2
    · obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < c₀.card)
      have hcuv : c u = c v :=
        (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      obtain ⟨hev1, _⟩ := hsame_col huv hcuv
      rw [Nat.even_iff] at hevenV hev1
      omega
    · obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < c₁.card)
      have hcuv : c u = c v :=
        (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      obtain ⟨hev1, _⟩ := hsame_col huv hcuv
      rw [Nat.even_iff] at hevenV hev1
      omega
  · by_cases hc0_ge : 2 ≤ c₀.card
    · obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < c₀.card)
      have hc₀_eq : 2 * c₀.card = Fintype.card V + 1 := by
        have h := (hsame_col huv₀
          ((Finset.mem_filter.mp hu₀).2.trans (Finset.mem_filter.mp hv₀).2.symm)).2
        rwa [(Finset.mem_filter.mp hu₀).2] at h
      obtain ⟨u₁, v₁, hu₁, hv₁, huv₁⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < c₁.card)
      have hc₁_eq : 2 * c₁.card = Fintype.card V + 1 := by
        have h := (hsame_col huv₁
          ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hv₁).2.symm)).2
        rwa [(Finset.mem_filter.mp hu₁).2] at h
      omega
    · obtain ⟨u₁, v₁, hu₁, hv₁, huv₁⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < c₁.card)
      have hc₁_eq : 2 * c₁.card = Fintype.card V + 1 := by
        have h := (hsame_col huv₁
          ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hv₁).2.symm)).2
        rwa [(Finset.mem_filter.mp hu₁).2] at h
      omega

/-- **Minimum-Degree Lower Bound for Hamilton-Connected Graphs**: every Hamilton-connected simple
graph on at least `4` vertices has minimum degree at least `3`. -/
theorem IsHamiltonConnected.three_le_degree_of_four_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hham : IsHamiltonConnected G)
    (hcard : 4 ≤ Fintype.card V) (u : V) : 3 ≤ G.degree u := by
  by_contra hlt3
  rcases (by omega : G.degree u = 0 ∨ G.degree u = 1 ∨ G.degree u = 2) with hd0 | hd1 | hd2
  · -- Degree `0`: pick `a ≠ b` outside `{u}`; no `a–b` walk can visit `u`.
    have hrem : 3 ≤ (Finset.univ.erase u).card := by simp; omega
    obtain ⟨a, b, ha, _, hab⟩ :=
      Finset.one_lt_card_iff.mp (by omega : 1 < (Finset.univ.erase u).card)
    obtain ⟨p, hp⟩ := hham a b hab
    have hu_mem : u ∈ p.support := hp.mem_support u
    have hau : a ≠ u := Finset.ne_of_mem_erase ha
    cases hpre : p.takeUntil u hu_mem with
    | nil => exact hau rfl
    | @cons _ _w _ _hadj _ =>
      cases hrev : (p.takeUntil u hu_mem).reverse with
      | nil =>
        have : (p.takeUntil u hu_mem).length = 0 := by
          simpa only [Walk.length_reverse, Walk.length_nil] using congrArg Walk.length hrev
        exact hau (Walk.eq_of_length_eq_zero this)
      | @cons _ z _ hadj_uz _ =>
        have hemp : G.neighborFinset u = ∅ :=
          Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree u).trans hd0)
        have hmem : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr hadj_uz
        rw [hemp] at hmem
        exact Finset.notMem_empty z hmem
  · -- Degree `1`: pick two distinct vertices `a ≠ b` in `univ.erase u`; `u` is internal on a
    -- Hamiltonian `a–b` path `p`, so `u` needs `2` distinct neighbors, contradicting `deg u = 1`!
    have hrem : 3 ≤ (Finset.univ.erase u).card := by simp; omega
    obtain ⟨a, b, ha, hb, hab⟩ :=
      Finset.one_lt_card_iff.mp (by omega : 1 < (Finset.univ.erase u).card)
    have hau : a ≠ u := Finset.ne_of_mem_erase ha
    have hub : u ≠ b := (Finset.ne_of_mem_erase hb).symm
    obtain ⟨p, hp⟩ := hham a b hab
    have hu_mem : u ∈ p.support := hp.mem_support u
    let p₁ := p.takeUntil u hu_mem
    let p₂ := p.dropUntil u hu_mem
    have hcat : p₁.append p₂ = p := p.take_spec hu_mem
    cases hrev₁ : p₁.reverse with
    | nil =>
      have : p₁.length = 0 := by simpa using congrArg Walk.length hrev₁
      exact hau (Walk.eq_of_length_eq_zero this)
    | @cons _ x _ hadj_ux _rest₁ =>
      cases hp₂_eq : p₂ with
      | nil => exact hub rfl
      | @cons _ y _ hadj_uy _rest₂ =>
        obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp
          ((G.card_neighborFinset_eq_degree u).trans hd1)
        have hx_z₀ : x = z₀ :=
          Finset.mem_singleton.mp (hz₀ ▸ (mem_neighborFinset G u x).mpr hadj_ux)
        have hy_z₀ : y = z₀ :=
          Finset.mem_singleton.mp (hz₀ ▸ (mem_neighborFinset G u y).mpr hadj_uy)
        have hxy : x = y := hx_z₀.trans hy_z₀.symm
        have hx_p₁ : x ∈ p₁.support := by
          have : x ∈ p₁.reverse.support := by rw [hrev₁]; simp
          simpa using this
        have hx_p₂_tail : x ∈ p₂.support.tail := by rw [hxy, hp₂_eq]; simp
        have hnd := hp.isPath.support_nodup
        rw [← hcat, Walk.support_append, List.nodup_append] at hnd
        exact hnd.2.2 x hx_p₁ x hx_p₂_tail rfl
  · -- Degree `2`: let `neighborFinset u = {a, b}` (`a ≠ b`), take Hamilton path `p : G.Walk a b`.
    obtain ⟨a, b, hab, hnb⟩ := Finset.card_eq_two.mp
      ((G.card_neighborFinset_eq_degree u).trans hd2)
    have hua : u ≠ a := fun h ↦ by
      have ha_mem : a ∈ G.neighborFinset u := by rw [hnb]; simp
      exact G.loopless.irrefl u (h ▸ (mem_neighborFinset G u a).mp ha_mem)
    have hub : u ≠ b := fun h ↦ by
      have hb_mem : b ∈ G.neighborFinset u := by rw [hnb]; simp
      exact G.loopless.irrefl u (h ▸ (mem_neighborFinset G u b).mp hb_mem)
    obtain ⟨p, hp⟩ := hham a b hab
    have hu_mem : u ∈ p.support := hp.mem_support u
    let p₁ := p.takeUntil u hu_mem
    let p₂ := p.dropUntil u hu_mem
    have hcat : p₁.append p₂ = p := p.take_spec hu_mem
    have hnd : (p₁.support ++ p₂.support.tail).Nodup := by
      rw [← Walk.support_append, hcat]
      exact hp.isPath.support_nodup
    obtain ⟨hnd₁, hnd₂, hdisj₁₂⟩ := List.nodup_append.mp hnd
    cases hrev₁ : p₁.reverse with
    | nil =>
      have : p₁.length = 0 := by simpa using congrArg Walk.length hrev₁
      exact hua.symm (Walk.eq_of_length_eq_zero this)
    | @cons _ x _ hadj_ux rest₁ =>
      cases hp₂_eq : p₂ with
      | nil => exact hub rfl
      | @cons _ y _ hadj_uy rest₂ =>
        have hx_ab : x = a ∨ x = b := by
          have hx_mem : x ∈ G.neighborFinset u := (mem_neighborFinset G u x).mpr hadj_ux
          rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hx_mem
          exact hx_mem
        have hy_ab : y = a ∨ y = b := by
          have hy_mem : y ∈ G.neighborFinset u := (mem_neighborFinset G u y).mpr hadj_uy
          rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hy_mem
          exact hy_mem
        have hx_p₁ : x ∈ p₁.support := by
          have : x ∈ p₁.reverse.support := by rw [hrev₁]; simp
          simpa using this
        have hb_p₂_tail : b ∈ p₂.support.tail := by
          rw [hp₂_eq]
          simp only [Walk.support_cons, List.tail_cons]
          exact rest₂.end_mem_support
        have hx_eq_a : x = a := hx_ab.resolve_right fun hxb ↦
          hdisj₁₂ x hx_p₁ b hb_p₂_tail hxb
        have ha_p₁ : a ∈ p₁.support := p₁.start_mem_support
        have hy_p₂_tail : y ∈ p₂.support.tail := by rw [hp₂_eq]; simp
        have hy_eq_b : y = b := hy_ab.resolve_left fun hya ↦
          hdisj₁₂ a ha_p₁ y hy_p₂_tail hya.symm
        subst hx_eq_a hy_eq_b
        have hrest₁_len : rest₁.length = 0 := by
          have hpath_rev : p₁.reverse.IsPath :=
            ((Walk.isPath_append p₁ p₂).mp (hcat ▸ hp.isPath)).1.reverse
          rw [hrev₁, Walk.cons_isPath_iff] at hpath_rev
          cases rest₁ with
          | nil => rfl
          | @cons _ _z _ _hadj_az tail' =>
            have h1 := hpath_rev.1
            rw [Walk.cons_isPath_iff] at h1
            exact False.elim (h1.2 tail'.end_mem_support)
        have hrest₂_len : rest₂.length = 0 := by
          have hpath_p₂ : p₂.IsPath := by
            have hnd_p₂ : p₂.support.Nodup := by
              rw [← Walk.cons_tail_support p₂]
              refine List.nodup_cons.mpr ⟨fun hu_tail ↦ ?_, hnd₂⟩
              exact hdisj₁₂ u p₁.end_mem_support u hu_tail rfl
            exact Walk.IsPath.mk' hnd_p₂
          rw [hp₂_eq, Walk.cons_isPath_iff] at hpath_p₂
          cases rest₂ with
          | nil => rfl
          | @cons _ _z _ _hadj_bz tail' =>
            have h1 := hpath_p₂.1
            rw [Walk.cons_isPath_iff] at h1
            exact False.elim (h1.2 tail'.end_mem_support)
        have hp₁_len : p₁.length = 1 := by
          have h := congrArg Walk.length hrev₁
          simpa [hrest₁_len] using h
        have hp₂_len : p₂.length = 1 := by simp [hp₂_eq, hrest₂_len]
        have hp_len : p.length = 2 := by
          have h := congrArg Walk.length hcat
          rw [Walk.length_append, hp₁_len, hp₂_len] at h
          exact h.symm
        have hp_card := hp.length_eq
        omega

end DefinitionsAndNecessity

/-! ### 2. Small-Order Cayley and Cycle Sharpness Witnesses -/

section SmallOrderWitnesses

/-- Boundary witness at $|A| = 3$: `addCayley ({1, 2} : Set (ZMod 3))` is connected, isomorphic to
`cycleGraph 3` ($2$-regular), and Hamilton-connected, showing that `4 ≤ Fintype.card A` (or
excluding `C_3` from cycles) is required in the bipartite and degree obstructions. -/
theorem addCayley_zmod_three_isCycle_and_isHamiltonConnected :
    (addCayley ({1, 2} : Set (ZMod 3))).Connected ∧
      Nonempty (addCayley ({1, 2} : Set (ZMod 3)) ≃g cycleGraph 3) ∧
      IsHamiltonConnected (addCayley ({1, 2} : Set (ZMod 3))) := by
  let eqv : ZMod 3 ≃ Fin 3 :=
    { toFun := fun x ↦ ⟨x.val, x.val_lt⟩
      invFun := fun i ↦ (i.1 : ZMod 3)
      left_inv := fun x ↦ ZMod.natCast_zmod_val x
      right_inv := fun i ↦ Fin.ext (ZMod.val_cast_of_lt i.2) }
  let iso : addCayley ({1, 2} : Set (ZMod 3)) ≃g cycleGraph 3 :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ by
        change (cycleGraph 3).Adj ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩ ↔
          (addCayley ({1, 2} : Set (ZMod 3))).Adj a b
        rw [cycleGraph_adj, addCayley_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        revert a b
        decide }
  have hconn : (addCayley ({1, 2} : Set (ZMod 3))).Connected :=
    iso.connected_iff.mpr ((Walk.IsHamiltonianCycle.cycleGraph_cycle 0).connected)
  refine ⟨hconn, ⟨iso⟩, (Iso.isHamiltonConnected_iff iso).mpr ?_⟩
  intro u v huv
  obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by decide +revert
  have huw : (cycleGraph 3).Adj u w := by decide +revert
  have hwv' : (cycleGraph 3).Adj w v := by decide +revert
  refine ⟨Walk.cons huw (Walk.cons hwv' .nil), fun x ↦ ?_⟩
  change [u, w, v].count x = 1
  decide +revert

/-- Sharpness witness on $C_6$: `cycleGraph 6` is connected, bipartite, and $2$-regular (a cycle),
and is **not** Hamilton-laceable (antipodal vertices $0$ and $3$ lie in opposite color classes yet
have no Hamiltonian path because deleting $\{0, 3\}$ disconnects $\{1, 2\}$ from $\{4, 5\}$). -/
theorem cycleGraph_six_bipartite_not_isHamiltonLaceable :
    (cycleGraph 6).Connected ∧ (cycleGraph 6).IsBipartite ∧
      ¬ IsHamiltonLaceable (cycleGraph 6) := by
  have hconn : (cycleGraph 6).Connected := (Walk.IsHamiltonianCycle.cycleGraph_cycle 3).connected
  let c₀ : (cycleGraph 6).Coloring (Fin 2) :=
    Coloring.mk (fun x : Fin 6 ↦ ⟨x.1 % 2, Nat.mod_lt _ (by decide)⟩) (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> revert hab <;> decide)
  refine ⟨hconn, ⟨c₀⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide : (cycleGraph 6).Adj 0 1)
  have h12 : c 1 ≠ c 2 := c.valid (by decide : (cycleGraph 6).Adj 1 2)
  have h23 : c 2 ≠ c 3 := c.valid (by decide : (cycleGraph 6).Adj 2 3)
  have h03 : c 0 ≠ c 3 := by
    generalize c 0 = z0, c 1 = z1, c 2 = z2, c 3 = z3 at h01 h12 h23 ⊢
    fin_cases z0 <;> fin_cases z1 <;> fin_cases z2 <;> fin_cases z3 <;> simp_all
  obtain ⟨p, hp⟩ := hc 0 3 h03
  have hlen : p.length = 5 := hp.length_eq
  have h0 : p.getVert 0 = 0 := p.getVert_zero
  have h5 : p.getVert 5 = 3 := (congrArg p.getVert hlen.symm).trans p.getVert_length
  have ha0 : (cycleGraph 6).Adj 0 (p.getVert 1) := by
    simpa [h0] using p.adj_getVert_succ (by omega : 0 < p.length)
  have ha1 : (cycleGraph 6).Adj (p.getVert 1) (p.getVert 2) :=
    p.adj_getVert_succ (by omega : 1 < p.length)
  have ha2 : (cycleGraph 6).Adj (p.getVert 2) (p.getVert 3) :=
    p.adj_getVert_succ (by omega : 2 < p.length)
  have ha3 : (cycleGraph 6).Adj (p.getVert 3) (p.getVert 4) :=
    p.adj_getVert_succ (by omega : 3 < p.length)
  have ha4 : (cycleGraph 6).Adj (p.getVert 4) 3 := by
    simpa [h5] using p.adj_getVert_succ (by omega : 4 < p.length)
  have hinj : Function.Injective (fun i : Fin 6 ↦ p.getVert i.1) := by
    intro i j hij
    have hsupp_len : p.support.length = 6 := hp.length_support
    have heq := hp.getVertEquiv.injective (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (Fin.mk.inj heq)
  have hd : ([0, p.getVert 1, p.getVert 2, p.getVert 3, p.getVert 4, (3 : Fin 6)]).Nodup := by
    have hmap : [0, p.getVert 1, p.getVert 2, p.getVert 3, p.getVert 4, (3 : Fin 6)] =
        ([(0 : Fin 6), 1, 2, 3, 4, 5]).map (fun i : Fin 6 ↦ p.getVert i.1) := by
      simp [h0, h5]
    rw [hmap]
    exact (by decide : ([(0 : Fin 6), 1, 2, 3, 4, 5]).Nodup).map hinj
  generalize p.getVert 1 = v1, p.getVert 2 = v2, p.getVert 3 = v3, p.getVert 4 = v4
    at ha0 ha1 ha2 ha3 ha4 hd
  clear! p c
  revert v1 v2 v3 v4 ha0 ha1 ha2 ha3 ha4 hd
  decide

end SmallOrderWitnesses

end PaperLib.SimpleGraph
