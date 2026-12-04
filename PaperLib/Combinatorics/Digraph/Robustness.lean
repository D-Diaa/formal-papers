/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Combinatorial `r`-Robustness of Directed Graphs and Resilient Rootedness

This module develops the combinatorial theory of `r`-robustness for directed graphs (`Digraph V`,
permitting self-loops unless excluded explicitly) in the sense of LeBlanc, Zhang, Koutsoukos, and
Sundaram, directly on the canonical in-neighborhood carrier `Digraph.inNeighborSet` and natural-
number cardinality `Set.ncard`, proved unconditionally under standard Lean axioms:

1. **Combinatorial `r`-reachability of vertex subsets**:
   `Digraph.IsReachableSet D r S` (`∃ v ∈ S, r ≤ (D.inNeighborSet v \ S).ncard`), with `r = 0`
   triviality, monotonicity in `D`, antitonicity in `r`, and self-loop invariance
   (`Digraph.isReachableSet_loopless_iff`).
2. **Combinatorial `r`-robustness and minimum loopless in-degree**:
   `Digraph.IsRobust D r` (for every pair of nonempty disjoint subsets `S₁, S₂ : Set V`, at least
   one is `r`-reachable in `D`), with `r = 0` triviality, monotonicity in `D`, antitonicity in `r`,
   subsingleton vacuity, self-loop invariance (`Digraph.isRobust_loopless_iff`), complete-digraph
   robustness threshold `2 * r ≤ Fintype.card V + 1` (`Digraph.isRobust_top`), and the minimum
   loopless in-degree lower bounds `r ≤ (D.inNeighborSet v \ {v}).ncard` and
   `r ≤ D.loopless.inDegree v` whenever `2 ≤ Fintype.card V` and `2 ≤ r`.
3. **LeBlanc–Zhang–Koutsoukos–Sundaram resilient rootedness theorem**:
   any digraph `D'` on a finite nonempty vertex type missing strictly fewer than `r` non-self
   incoming arcs of an `r`-robust digraph `D` at every vertex is quasi-strongly connected,
   together with unfiltered-deletion and unperturbed corollaries.
4. **Sharpness witnesses on `Fin 4`**:
   `(⊤ : Digraph (Fin 4)).IsRobust 2`, `¬ (⊤ : Digraph (Fin 4)).IsRobust 3`, and a spanning
   subdigraph of `⊤` on `Fin 4` missing `2` incoming arcs per vertex that is not quasi-strongly
   connected.

### Boundary regimes

Because `u ∈ D.inNeighborSet v \ S` with `v ∈ S` forces `u ≠ v`, self-loops never contribute to
`r`-reachability or `r`-robustness (`isReachableSet_loopless_iff`, `isRobust_loopless_iff`).
On a subsingleton vertex type (`Fintype.card V ≤ 1`), `IsRobust D r` holds vacuously for every
`r : ℕ`, whereas `IsQuasiStronglyConnected` requires `[Nonempty V]`. On infinite vertex types,
`Set.ncard` evaluates to `0` on infinite sets, so the finite-deletion rootedness theorem and
degree lower bound are stated under `[Finite V]` or `[Fintype V]`. For `r = 1`, a directed
out-star is `1`-robust while its root has in-degree `0`, so the minimum loopless in-degree bound
genuinely requires `2 ≤ r` alongside `2 ≤ Fintype.card V`.

## Main definitions

- `Digraph.IsReachableSet`: `r`-reachability of a vertex subset `S : Set V`.
- `Digraph.IsRobust`: combinatorial `r`-robustness of a directed graph `D : Digraph V`.

## Main results

- `Digraph.isReachableSet_zero`, `Digraph.IsReachableSet.mono`, `Digraph.IsReachableSet.anti_le`,
  `Digraph.isReachableSet_loopless_iff`: basic structural properties of `r`-reachability.
- `Digraph.isRobust_zero`, `Digraph.IsRobust.mono`, `Digraph.IsRobust.anti_le`,
  `Digraph.isRobust_of_subsingleton`, `Digraph.isRobust_loopless_iff`, `Digraph.isRobust_top`:
  basic structural properties of `r`-robustness and the complete-digraph threshold.
- `Digraph.IsRobust.le_ncard_inNeighborSet_sdiff_singleton`,
  `Digraph.IsRobust.le_inDegree_loopless`: minimum loopless in-degree lower bounds for `r ≥ 2`.
- `Digraph.IsRobust.isQuasiStronglyConnected_of_ncard_sdiff_lt`,
  `Digraph.IsRobust.isQuasiStronglyConnected_of_ncard_inNeighborSet_sdiff_lt`,
  `Digraph.IsRobust.isQuasiStronglyConnected_of_one_le`: LeBlanc–Zhang–Koutsoukos–Sundaram
  resilient rootedness theorem and its corollaries.
- `Digraph.isRobust_top_finFour`, `Digraph.not_isRobust_top_finFour_three`,
  `Digraph.exists_fin_four_edgeDeletion_not_isQuasiStronglyConnected`: sharpness witnesses on
  `Fin 4`.

## References

* H. J. LeBlanc, H. Zhang, X. Koutsoukos, and S. Sundaram, *Resilient asymptotic consensus in
  robust networks*, IEEE Journal on Selected Areas in Communications 31 (2013), no. 4, 766–781,
  doi:10.1109/JSAC.2013.130413.
* H. Zhang and S. Sundaram, *Robustness of complex networks with implications for consensus and
  contagion*, 2012 IEEE 51st IEEE Conference on Decision and Control (CDC), 3426–3432,
  doi:10.1109/CDC.2012.6425841.
* J. Bang-Jensen and G. Gutin, *Classes of Directed Graphs*, Springer, Cham, 2018,
  doi:10.1007/978-3-319-71840-8.
* M. Cao, A. S. Morse, and B. D. O. Anderson, *Reaching a consensus in a dynamically changing
  environment: a graphical approach*, SIAM Journal on Control and Optimization 47 (2008), no. 2,
  575–600, doi:10.1137/060657005.

## Tags

directed graph, r-robustness, r-reachability, quasi-strong connectivity, resilient consensus
-/

public section

open Finset Relation

namespace Digraph

section ReachableSet
variable {V : Type*}

/-- A subset `S : Set V` is `r`-reachable in `D` if some vertex `v ∈ S` has at least `r`
in-neighbors in `D` outside `S`. -/
@[expose] def IsReachableSet (D : Digraph V) (r : ℕ) (S : Set V) : Prop :=
  ∃ v ∈ S, r ≤ (D.inNeighborSet v \ S).ncard

/-- Definitional unfolding of `Digraph.IsReachableSet`. -/
lemma isReachableSet_def (D : Digraph V) (r : ℕ) (S : Set V) :
    D.IsReachableSet r S = ∃ v ∈ S, r ≤ (D.inNeighborSet v \ S).ncard := rfl

/-- Characterization of `Digraph.IsReachableSet`. -/
@[grind =] theorem isReachableSet_iff {D : Digraph V} {r : ℕ} {S : Set V} :
    D.IsReachableSet r S ↔ ∃ v ∈ S, r ≤ (D.inNeighborSet v \ S).ncard := .rfl

/-- A set `S : Set V` is `0`-reachable in `D` if and only if `S` is nonempty. -/
@[simp] theorem isReachableSet_zero {D : Digraph V} {S : Set V} :
    D.IsReachableSet 0 S ↔ S.Nonempty := by
  simp [isReachableSet_iff, Set.Nonempty]

/-- On a finite vertex type, `r`-reachability is monotone with respect to spanning subdigraph
inclusion. -/
theorem IsReachableSet.mono [Finite V] {D₁ D₂ : Digraph V} {r : ℕ} {S : Set V}
    (hle : D₁ ≤ D₂) (h : D₁.IsReachableSet r S) : D₂.IsReachableSet r S := by
  obtain ⟨v, hv, hcard⟩ := h
  refine ⟨v, hv, hcard.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))⟩
  intro u hu
  exact ⟨hle hu.1, hu.2⟩

/-- `r`-reachability is antitone in the threshold parameter `r`. -/
theorem IsReachableSet.anti_le {D : Digraph V} {r₁ r₂ : ℕ} {S : Set V}
    (hr : r₁ ≤ r₂) (h : D.IsReachableSet r₂ S) : D.IsReachableSet r₁ S := by
  obtain ⟨v, hv, hcard⟩ := h
  exact ⟨v, hv, hr.trans hcard⟩

/-- Deleting all self-loops does not change `r`-reachability of any subset `S : Set V`. -/
@[simp] theorem isReachableSet_loopless_iff {D : Digraph V} {r : ℕ} {S : Set V} :
    D.loopless.IsReachableSet r S ↔ D.IsReachableSet r S := by
  simp only [isReachableSet_iff]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  have hEq : D.loopless.inNeighborSet v \ S = D.inNeighborSet v \ S := by
    ext u
    simp only [Set.mem_sdiff, mem_inNeighborSet_iff, loopless_adj]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun huv ↦ h.2 (huv ▸ hv)⟩, h.2⟩⟩
  rw [hEq]

end ReachableSet

section Robustness
variable {V : Type*}

/-- A digraph `D` is `r`-robust (in the sense of LeBlanc, Zhang, Koutsoukos, and Sundaram) if for
every pair of nonempty disjoint subsets `S₁, S₂ : Set V`, at least one of `S₁` or `S₂` is
`r`-reachable in `D`. -/
@[expose] def IsRobust (D : Digraph V) (r : ℕ) : Prop :=
  ∀ S₁ S₂ : Set V, S₁.Nonempty → S₂.Nonempty → Disjoint S₁ S₂ →
    D.IsReachableSet r S₁ ∨ D.IsReachableSet r S₂

/-- Definitional unfolding of `Digraph.IsRobust`. -/
lemma isRobust_def (D : Digraph V) (r : ℕ) :
    D.IsRobust r =
      ∀ S₁ S₂ : Set V, S₁.Nonempty → S₂.Nonempty → Disjoint S₁ S₂ →
        D.IsReachableSet r S₁ ∨ D.IsReachableSet r S₂ := rfl

/-- Characterization of `Digraph.IsRobust`. -/
@[grind =] theorem isRobust_iff {D : Digraph V} {r : ℕ} :
    D.IsRobust r ↔
      ∀ S₁ S₂ : Set V, S₁.Nonempty → S₂.Nonempty → Disjoint S₁ S₂ →
        D.IsReachableSet r S₁ ∨ D.IsReachableSet r S₂ := .rfl

/-- Every digraph is `0`-robust. -/
@[simp] theorem isRobust_zero (D : Digraph V) : D.IsRobust 0 :=
  fun _ _ h₁ _ _ ↦ .inl (isReachableSet_zero.mpr h₁)

/-- On a finite vertex type, `r`-robustness is monotone with respect to spanning subdigraph
inclusion. -/
theorem IsRobust.mono [Finite V] {D₁ D₂ : Digraph V} {r : ℕ}
    (hle : D₁ ≤ D₂) (h : D₁.IsRobust r) : D₂.IsRobust r :=
  fun S₁ S₂ h₁ h₂ hdisj ↦ (h S₁ S₂ h₁ h₂ hdisj).imp (·.mono hle) (·.mono hle)

/-- `r`-robustness is antitone in the threshold parameter `r`. -/
theorem IsRobust.anti_le {D : Digraph V} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (h : D.IsRobust r₂) : D.IsRobust r₁ :=
  fun S₁ S₂ h₁ h₂ hdisj ↦ (h S₁ S₂ h₁ h₂ hdisj).imp (·.anti_le hr) (·.anti_le hr)

/-- Every digraph on a subsingleton vertex type is `r`-robust for every `r : ℕ`. -/
theorem isRobust_of_subsingleton [Subsingleton V] (D : Digraph V) (r : ℕ) : D.IsRobust r := by
  intro S₁ S₂ ⟨u, hu⟩ ⟨v, hv⟩ hdisj
  have huv : u = v := Subsingleton.elim u v
  exact (Set.disjoint_left.mp hdisj hu (huv ▸ hv)).elim

/-- Deleting all self-loops preserves and reflects `r`-robustness. -/
@[simp] theorem isRobust_loopless_iff {D : Digraph V} {r : ℕ} :
    D.loopless.IsRobust r ↔ D.IsRobust r := by
  simp only [isRobust_iff, isReachableSet_loopless_iff]

private lemma ncard_inNeighborSet_top_sdiff [Fintype V] (v : V) (S : Set V) :
    ((⊤ : Digraph V).inNeighborSet v \ S).ncard = Fintype.card V - S.ncard := by
  classical
  have hEq : (⊤ : Digraph V).inNeighborSet v \ S =
      ((Finset.univ \ S.toFinset : Finset V) : Set V) := by
    ext u
    simp
  rw [hEq, Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Set.ncard_eq_toFinset_card' S]

private lemma isReachableSet_top_of_le_card_sub [Fintype V] {r : ℕ} {S : Set V}
    (hS : S.Nonempty) (hr : r ≤ Fintype.card V - S.ncard) :
    (⊤ : Digraph V).IsReachableSet r S := by
  obtain ⟨v, hv⟩ := hS
  exact ⟨v, hv, by rwa [ncard_inNeighborSet_top_sdiff]⟩

/-- The complete digraph `⊤` on a finite vertex type `V` is `r`-robust whenever
`2 * r ≤ Fintype.card V + 1` (equivalently, `r ≤ ⌈|V| / 2⌉`). -/
theorem isRobust_top [Fintype V] {r : ℕ} (hr : 2 * r ≤ Fintype.card V + 1) :
    (⊤ : Digraph V).IsRobust r := by
  by_cases hcard : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    exact isRobust_of_subsingleton ⊤ r
  · intro S₁ S₂ h₁ h₂ hdisj
    have hsum : S₁.ncard + S₂.ncard ≤ Fintype.card V := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
        ((Set.ncard_univ V).trans Nat.card_eq_fintype_card)
    have hcases : r ≤ Fintype.card V - S₁.ncard ∨ r ≤ Fintype.card V - S₂.ncard := by omega
    exact hcases.imp (isReachableSet_top_of_le_card_sub h₁)
      (isReachableSet_top_of_le_card_sub h₂)

/-- In an `r`-robust digraph on a finite vertex type with `2 ≤ Fintype.card V` and `2 ≤ r`, every
vertex has at least `r` distinct non-self in-neighbors. -/
theorem IsRobust.le_ncard_inNeighborSet_sdiff_singleton [Fintype V] {D : Digraph V} {r : ℕ}
    (hV : 2 ≤ Fintype.card V) (hr : 2 ≤ r) (hrob : D.IsRobust r) (v : V) :
    r ≤ (D.inNeighborSet v \ {v}).ncard := by
  classical
  have hne : ({v}ᶜ : Set V).Nonempty := by
    have hlt : ({v} : Finset V).card < (Finset.univ : Finset V).card := by
      simp only [Finset.card_singleton, Finset.card_univ]
      omega
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨u, by simpa using hu⟩
  have hdisj : Disjoint ({v} : Set V) ({v}ᶜ : Set V) := disjoint_compl_right
  rcases hrob {v} {v}ᶜ (Set.singleton_nonempty v) hne hdisj with hS₁ | hS₂
  · obtain ⟨w, hw, hcard⟩ := hS₁
    rwa [Set.mem_singleton_iff.mp hw] at hcard
  · obtain ⟨w, _, hcard⟩ := hS₂
    have hsub : D.inNeighborSet w \ ({v}ᶜ : Set V) ⊆ {v} := fun _ hu ↦ Set.not_notMem.mp hu.2
    have hle1 : (D.inNeighborSet w \ ({v}ᶜ : Set V)).ncard ≤ 1 := by
      calc (D.inNeighborSet w \ ({v}ᶜ : Set V)).ncard
          ≤ ({v} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton v
    omega

/-- In an `r`-robust digraph on a finite vertex type with `2 ≤ Fintype.card V` and `2 ≤ r`, every
vertex has loopless in-degree at least `r`. -/
theorem IsRobust.le_inDegree_loopless [Fintype V] {D : Digraph V} {r : ℕ}
    (hV : 2 ≤ Fintype.card V) (hr : 2 ≤ r) (hrob : D.IsRobust r) (v : V) :
    r ≤ D.loopless.inDegree v := by
  rw [inDegree_eq_ncard]
  have hEq : D.loopless.inNeighborSet v = D.inNeighborSet v \ {v} := by
    ext u
    simp [loopless_adj]
  rw [hEq]
  exact hrob.le_ncard_inNeighborSet_sdiff_singleton hV hr v

end Robustness

section Rootedness
variable {V : Type*}

/-- **LeBlanc–Zhang–Koutsoukos–Sundaram Rootedness Theorem**: if `D` is an `r`-robust digraph on a
finite nonempty vertex type `V`, and `D'` is any digraph on `V` missing strictly fewer than `r`
non-self incoming arcs of `D` at every vertex (in particular, any spanning subdigraph `D' ≤ D`
obtained by deleting strictly fewer than `r` non-self incoming arcs at each vertex), then `D'` is
quasi-strongly connected (admits a globally reaching root). -/
theorem IsRobust.isQuasiStronglyConnected_of_ncard_sdiff_lt [Finite V] [Nonempty V]
    {D D' : Digraph V} {r : ℕ} (hrob : D.IsRobust r)
    (hdel : ∀ v : V, ((D.inNeighborSet v \ {v}) \ D'.inNeighborSet v).ncard < r) :
    D'.IsQuasiStronglyConnected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Step 1: Auxiliary lemma that any subset `S` closed under `D'`-in-neighbors cannot be
  -- `r`-reachable in `D`.
  have hnot_reach : ∀ {S : Set V},
      (∀ v ∈ S, ∀ u : V, D'.Adj u v → u ∈ S) → ¬ D.IsReachableSet r S := by
    intro S hclosed ⟨v, hvS, hcard⟩
    have hsub : D.inNeighborSet v \ S ⊆ (D.inNeighborSet v \ {v}) \ D'.inNeighborSet v := by
      intro u hu
      exact ⟨⟨hu.1, fun huv ↦ hu.2 (huv ▸ hvS)⟩, fun huD' ↦ hu.2 (hclosed v hvS u huD')⟩
    have hlt := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt (hdel v)
    omega
  -- Step 2: For each vertex `x`, define its backward reachability cone `B x := {u | u ⇝_{D'} x}`
  -- and observe that any two cones `B x` and `B y` must intersect.
  let B : V → Set V := fun x ↦ {u : V | ReflTransGen D'.Adj u x}
  have hB_closed : ∀ x : V, ∀ v ∈ B x, ∀ u : V, D'.Adj u v → u ∈ B x :=
    fun _ _ hv _ huv ↦ ReflTransGen.head huv hv
  have hB_inter : ∀ x y : V, (B x ∩ B y).Nonempty := by
    intro x y
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (B x) (B y) := Set.disjoint_iff_inter_eq_empty.mpr hempty
    rcases hrob (B x) (B y) ⟨x, .refl⟩ ⟨y, .refl⟩ hdisj with hx | hy
    · exact hnot_reach (hB_closed x) hx
    · exact hnot_reach (hB_closed y) hy
  -- Step 3: Choose a vertex `x` minimizing the cardinality of `B x`. Then `B x ⊆ B y` for every
  -- `y : V` (otherwise `B x ∩ B y` would contain a vertex `z` with `B z ⊆ B x ∩ B y ⊊ B x`),
  -- hence `x ∈ B y` for every `y : V`, so `x` is a global root of `D'`.
  obtain ⟨x, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun w : V ↦ (B w).toFinset.card) Finset.univ_nonempty
  refine ⟨x, fun y ↦ ?_⟩
  obtain ⟨z, hzx, hzy⟩ := hB_inter x y
  have hsub_zx : (B z).toFinset ⊆ (B x).toFinset := by
    intro u hu
    rw [Set.mem_toFinset] at hu ⊢
    exact hu.trans hzx
  have hcard_eq : (B z).toFinset.card = (B x).toFinset.card :=
    le_antisymm (Finset.card_le_card hsub_zx) (hmin z (Finset.mem_univ z))
  have hfin_eq : (B z).toFinset = (B x).toFinset :=
    Finset.eq_of_subset_of_card_le hsub_zx hcard_eq.ge
  have hx_mem_Bz : x ∈ B z := by
    have hx_Bx : x ∈ (B x).toFinset := (Set.mem_toFinset).mpr .refl
    rw [← hfin_eq, Set.mem_toFinset] at hx_Bx
    exact hx_Bx
  exact hx_mem_Bz.trans hzy

/-- Corollary of the LeBlanc–Zhang–Koutsoukos–Sundaram Rootedness Theorem using the unfiltered
in-neighborhood deletion count `(D.inNeighborSet v \ D'.inNeighborSet v).ncard < r`. -/
theorem IsRobust.isQuasiStronglyConnected_of_ncard_inNeighborSet_sdiff_lt
    [Finite V] [Nonempty V] {D D' : Digraph V} {r : ℕ}
    (hrob : D.IsRobust r)
    (hdel : ∀ v : V, (D.inNeighborSet v \ D'.inNeighborSet v).ncard < r) :
    D'.IsQuasiStronglyConnected := by
  refine hrob.isQuasiStronglyConnected_of_ncard_sdiff_lt fun v ↦ ?_
  have hsub :
      (D.inNeighborSet v \ {v}) \ D'.inNeighborSet v ⊆
        D.inNeighborSet v \ D'.inNeighborSet v :=
    Set.sdiff_subset_sdiff_left Set.sdiff_subset
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt (hdel v)

/-- Every `r`-robust digraph (`1 ≤ r`) on a finite nonempty vertex type is quasi-strongly
connected. -/
theorem IsRobust.isQuasiStronglyConnected_of_one_le [Finite V] [Nonempty V] {D : Digraph V}
    {r : ℕ} (hr : 1 ≤ r) (hrob : D.IsRobust r) : D.IsQuasiStronglyConnected := by
  refine hrob.isQuasiStronglyConnected_of_ncard_inNeighborSet_sdiff_lt fun v ↦ ?_
  rw [Set.sdiff_self, Set.ncard_empty]
  omega

end Rootedness

section Witnesses

/-- The complete digraph on `Fin 4` is `2`-robust. -/
theorem isRobust_top_finFour : (⊤ : Digraph (Fin 4)).IsRobust 2 :=
  isRobust_top (by simp)

/-- The complete digraph on `Fin 4` is not `3`-robust, witnessing sharpness of the threshold
`2 * r ≤ Fintype.card V + 1`. -/
theorem not_isRobust_top_finFour_three : ¬ (⊤ : Digraph (Fin 4)).IsRobust 3 := by
  intro hrob
  let S₁ : Finset (Fin 4) := {0, 1}
  let S₂ : Finset (Fin 4) := {2, 3}
  have h1 : (S₁ : Set (Fin 4)).Nonempty := ⟨0, by simp [S₁]⟩
  have h2 : (S₂ : Set (Fin 4)).Nonempty := ⟨2, by simp [S₂]⟩
  have hdisj : Disjoint (S₁ : Set (Fin 4)) (S₂ : Set (Fin 4)) := by
    rw [Finset.disjoint_coe]
    decide
  have hnot : ∀ A : Finset (Fin 4), A.card = 2 →
      ¬ (⊤ : Digraph (Fin 4)).IsReachableSet 3 (A : Set (Fin 4)) := by
    rintro A hA ⟨v, -, hcard⟩
    rw [ncard_inNeighborSet_top_sdiff, Set.ncard_coe_finset, hA] at hcard
    simp at hcard
  rcases hrob (S₁ : Set (Fin 4)) (S₂ : Set (Fin 4)) h1 h2 hdisj with hr₁ | hr₂
  · exact hnot S₁ rfl hr₁
  · exact hnot S₂ rfl hr₂

/-- Sharpness of the `< r` deletion budget in the LeBlanc–Zhang–Koutsoukos–Sundaram Rootedness
Theorem: on `Fin 4`, deleting `2` incoming arcs at every vertex of the `2`-robust complete digraph
`⊤` (splitting `{0, 1}` from `{2, 3}`) destroys quasi-strong connectivity. -/
theorem exists_fin_four_edgeDeletion_not_isQuasiStronglyConnected :
    ∃ D' ≤ (⊤ : Digraph (Fin 4)),
      (∀ v : Fin 4, ((⊤ : Digraph (Fin 4)).inNeighborSet v \ D'.inNeighborSet v).ncard ≤ 2) ∧
        ¬ D'.IsQuasiStronglyConnected := by
  let D' : Digraph (Fin 4) := ⟨fun u v ↦ (u.val < 2 ∧ v.val < 2) ∨ (2 ≤ u.val ∧ 2 ≤ v.val)⟩
  refine ⟨D', le_top, ?_, ?_⟩
  · intro v
    have hEq :
        (⊤ : Digraph (Fin 4)).inNeighborSet v \ D'.inNeighborSet v =
          ((Finset.univ.filter fun u : Fin 4 ↦ ¬ D'.Adj u v : Finset (Fin 4)) : Set (Fin 4)) := by
      ext u
      simp
    rw [hEq, Set.ncard_coe_finset]
    fin_cases v <;> decide
  · rintro ⟨r, hr⟩
    have hpres : ∀ {a b : Fin 4}, ReflTransGen D'.Adj a b → (a.val < 2 ↔ b.val < 2) := by
      intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hxy ih =>
        rw [ih]
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have h0 := hpres (hr 0)
    have h2 := hpres (hr 2)
    have h02 : (0 : Fin 4).val < 2 ↔ (2 : Fin 4).val < 2 := h0.symm.trans h2
    simp at h02

end Witnesses

end Digraph
