module

public import PaperLib.GroupTheory.PowerGraph.Commuting
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Torsion

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Semigroup Power Graphs and Total Non-Commuting Graphs

This module develops the positive-exponent semigroup power graph `PaperLib.Semigroup.powerGraph`
and the total non-commuting graph `PaperLib.Group.totalNoncommutingGraph` on the full vertex set
of a group `G`, establishing their connections to `_root_.Group.powerGraph`,
`_root_.Group.enhancedPowerGraph`, and `_root_.Group.totalCommutingGraph`, complement duality,
torsion vs. torsion-free behavior at the identity, subgroup induced embeddings, isomorphism
functoriality, and concrete separation witnesses, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Semigroup.powerGraph`: positive-exponent undirected power graph of a monoid `M`.
* `PaperLib.Group.totalNoncommutingGraph`: non-commuting graph on all vertices of a group `G`.
* `PaperLib.MulEquiv.semigroupPowerGraphIso`, `PaperLib.MulEquiv.totalNoncommutingGraphIso`:
  graph isomorphisms induced by `MulEquiv`.
* `PaperLib.Subgroup.semigroupPowerGraphInduceIso`,
  `PaperLib.Subgroup.totalNoncommutingGraphInduceIso`: induced subgraph embeddings for subgroups.

## Main results

* **Semigroup power graph**: `PaperLib.Semigroup.powerGraph_adj`,
  `PaperLib.Semigroup.Commute.of_powerGraph_adj`, `PaperLib.Semigroup.powerGraph_adj_one_right`,
  `PaperLib.Semigroup.powerGraph_adj_one_left`,
  `PaperLib.Semigroup.powerGraph_not_adj_one_of_isMulTorsionFree`,
  `PaperLib.Semigroup.neighborSet_powerGraph_one_of_isMulTorsionFree`,
  `PaperLib.Semigroup.powerGraph_le_groupPowerGraph`,
  `PaperLib.Semigroup.powerGraph_eq_groupPowerGraph_of_isMulTorsion`,
  `PaperLib.Semigroup.powerGraph_eq_groupPowerGraph_of_finite`.
* **Total non-commuting graph and hierarchy bridges**:
  `PaperLib.Group.totalNoncommutingGraph_adj`, `PaperLib.Group.compl_totalCommutingGraph`,
  `PaperLib.Group.compl_totalNoncommutingGraph`,
  `PaperLib.Group.semigroupPowerGraph_le_totalCommutingGraph`,
  `PaperLib.Group.isUniversal_totalCommutingGraph_iff_mem_center`,
  `PaperLib.Group.totalCommutingGraph_eq_top_iff_isMulCommutative`,
  `PaperLib.Group.totalNoncommutingGraph_eq_bot_iff`.
* **Functoriality and separation witnesses**:
  `PaperLib.MulEquiv.semigroupPowerGraphIso_apply`,
  `PaperLib.MulEquiv.totalNoncommutingGraphIso_apply`,
  `PaperLib.Group.semigroupPowerGraph_lt_powerGraph_multiplicative_int`,
  `PaperLib.Group.powerGraph_eq_totalCommutingGraph_quaternionGroup_two`,
  `PaperLib.Group.is3Clique_totalNoncommutingGraph_perm_fin_three`.

## References

* A. V. Kelarev, S. J. Quinn, and R. Smolíková, *Power graphs and semigroups of matrices*,
  Bull. Aust. Math. Soc. **63** (2001), no. 2, 341–344, `doi:10.1017/s0004972700019390`.
* S. Akbari, A. Mohammadian, H. Radjavi, and P. Raja, *On the diameters of commuting graphs*,
  Linear Algebra Appl. **418** (2006), no. 1, 161–176, `doi:10.1016/j.laa.2006.01.029`.
* P. J. Cameron and S. Ghosh, *The power graph of a finite group*, Discrete Math. **311**
  (2011), no. 13, 1220–1222, `doi:10.1016/j.disc.2010.02.011`.
* S. Bera and A. K. Bhuniya, *On enhanced power graphs of finite groups*, J. Algebra Appl.
  **17** (2018), no. 8, 1850146, `doi:10.1142/s0219498818501463`.
* X. Ma, A. Kelarev, Y. Lin, and K. Wang, *A survey on enhanced power graphs of finite groups*,
  Electron. J. Graph Theory Appl. **10** (2022), no. 1, 89, `doi:10.5614/ejgta.2022.10.1.6`.

## Tags

semigroup power graph, total commuting graph, non-commuting graph, power graph, enhanced power graph
-/

public section

namespace PaperLib

/-! ### 1. Positive-Exponent Semigroup Power Graph -/

namespace Semigroup

section Monoid

variable {M : Type*} [Monoid M]

variable (M) in
/-- The positive-exponent undirected power graph of a monoid `M`: distinct elements `u` and `v`
are adjacent if and only if there exists a positive integer `n > 0` such that `v ^ n = u` or
`u ^ n = v`. -/
@[expose] def powerGraph : SimpleGraph M where
  Adj u v := u ≠ v ∧ ((∃ n : ℕ, 0 < n ∧ v ^ n = u) ∨ (∃ n : ℕ, 0 < n ∧ u ^ n = v))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `PaperLib.Semigroup.powerGraph M`. -/
@[simp, grind =]
theorem powerGraph_adj {u v : M} :
    (powerGraph M).Adj u v ↔
      u ≠ v ∧ ((∃ n : ℕ, 0 < n ∧ v ^ n = u) ∨ (∃ n : ℕ, 0 < n ∧ u ^ n = v)) :=
  Iff.rfl

/-- Adjacent elements in `PaperLib.Semigroup.powerGraph M` commute with each other. -/
theorem Commute.of_powerGraph_adj {u v : M} (h : (powerGraph M).Adj u v) : Commute u v := by
  rcases h.2 with ⟨n, _, rfl⟩ | ⟨n, _, rfl⟩
  · exact (Commute.refl v).pow_left n
  · exact (Commute.refl u).pow_right n

/-- An element `u` is adjacent to `1` in `PaperLib.Semigroup.powerGraph M` if and only if `u ≠ 1`
and `u` has finite order (`IsOfFinOrder u`). -/
theorem powerGraph_adj_one_right {u : M} :
    (powerGraph M).Adj u 1 ↔ u ≠ 1 ∧ IsOfFinOrder u := by
  rw [powerGraph_adj, isOfFinOrder_iff_pow_eq_one]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, n, hn, hu⟩ ↦ ⟨hne, Or.inr ⟨n, hn, hu⟩⟩⟩
  rcases h with ⟨n, _, h1⟩ | ⟨n, hn, hu⟩
  · rw [one_pow] at h1; exact absurd h1.symm hne
  · exact ⟨n, hn, hu⟩

/-- The identity `1` is adjacent to `u` in `PaperLib.Semigroup.powerGraph M` if and only if
`u ≠ 1` and `u` has finite order (`IsOfFinOrder u`). -/
theorem powerGraph_adj_one_left {u : M} :
    (powerGraph M).Adj 1 u ↔ u ≠ 1 ∧ IsOfFinOrder u := by
  rw [SimpleGraph.adj_comm, powerGraph_adj_one_right]

/-- In a torsion-free monoid `M`, the identity `1` is an isolated vertex of
`PaperLib.Semigroup.powerGraph M`. -/
theorem powerGraph_not_adj_one_of_isMulTorsionFree [IsMulTorsionFree M] (u : M) :
    ¬ (powerGraph M).Adj 1 u := by
  rw [powerGraph_adj_one_left]
  rintro ⟨hu1, hfin⟩
  obtain ⟨n, hn, hu⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  exact hu1 (eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right u) (hu.trans (one_pow n).symm))

/-- In a torsion-free monoid `M`, the neighbor set of `1` in `PaperLib.Semigroup.powerGraph M` is
empty. -/
@[simp]
theorem neighborSet_powerGraph_one_of_isMulTorsionFree [IsMulTorsionFree M] :
    (powerGraph M).neighborSet 1 = ∅ := by
  ext u
  simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
  exact powerGraph_not_adj_one_of_isMulTorsionFree u

end Monoid

section Group

variable {G : Type*} [Group G]

variable (G) in
/-- For any group `G`, the positive-exponent semigroup power graph `PaperLib.Semigroup.powerGraph G`
is a spanning subgraph of `_root_.Group.powerGraph G`. -/
theorem powerGraph_le_groupPowerGraph : powerGraph G ≤ _root_.Group.powerGraph G := by
  intro u v ⟨hne, h⟩
  refine ⟨hne, ?_⟩
  rcases h with ⟨n, _, rfl⟩ | ⟨n, _, rfl⟩
  · exact Or.inl (Subgroup.npow_mem_zpowers v n)
  · exact Or.inr (Subgroup.npow_mem_zpowers u n)

/-- On any periodic (`IsMulTorsion`) group `G`, `PaperLib.Semigroup.powerGraph G` coincides with
`_root_.Group.powerGraph G`. -/
theorem powerGraph_eq_groupPowerGraph_of_isMulTorsion (hG : IsMulTorsion G) :
    powerGraph G = _root_.Group.powerGraph G := by
  ext u v
  refine ⟨fun h ↦ powerGraph_le_groupPowerGraph G h, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
  have mem_pos : ∀ {a b : G}, a ∈ Subgroup.zpowers b → ∃ n : ℕ, 0 < n ∧ b ^ n = a := by
    intro a b hab
    have hb : IsOfFinOrder b := hG b
    have hpos : 0 < orderOf b := hb.orderOf_pos
    obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, b ^ m = a := hb.mem_powers_iff_mem_zpowers.mpr hab
    subst hm_eq
    by_cases hm : m = 0
    · subst hm
      exact ⟨orderOf b, hpos, by rw [pow_zero, pow_orderOf_eq_one]⟩
    · exact ⟨m, Nat.pos_of_ne_zero hm, rfl⟩
  rcases h with hu | hv
  · exact Or.inl (mem_pos hu)
  · exact Or.inr (mem_pos hv)

variable (G) in
/-- On any finite group `G`, `PaperLib.Semigroup.powerGraph G` coincides with
`_root_.Group.powerGraph G`. -/
theorem powerGraph_eq_groupPowerGraph_of_finite [Finite G] :
    powerGraph G = _root_.Group.powerGraph G :=
  powerGraph_eq_groupPowerGraph_of_isMulTorsion fun g ↦ isOfFinOrder_of_finite g

end Group

end Semigroup

/-! ### 2. Total Non-Commuting Graph and Bridges to `_root_.Group.totalCommutingGraph` -/

namespace Group

section TotalNoncommutingGraph

variable {G : Type*} [Group G]

variable (G) in
/-- The total non-commuting graph of a group `G`: two elements `u` and `v` in `G` are adjacent
if and only if they do not commute (`¬ Commute u v`). -/
@[expose] def totalNoncommutingGraph : SimpleGraph G where
  Adj u v := ¬ Commute u v
  symm := ⟨fun _ _ h h' ↦ h h'.symm⟩
  loopless := ⟨fun u h ↦ h (Commute.refl u)⟩

/-- Adjacency characterization in `PaperLib.Group.totalNoncommutingGraph G`. -/
@[simp, grind =]
theorem totalNoncommutingGraph_adj {u v : G} :
    (totalNoncommutingGraph G).Adj u v ↔ ¬ Commute u v :=
  Iff.rfl

variable (G) in
/-- The complement of `_root_.Group.totalCommutingGraph G` is
`PaperLib.Group.totalNoncommutingGraph G`. -/
@[simp]
theorem compl_totalCommutingGraph :
    (_root_.Group.totalCommutingGraph G)ᶜ = totalNoncommutingGraph G := by
  ext u v
  simp only [SimpleGraph.compl_adj, _root_.Group.totalCommutingGraph_adj,
    totalNoncommutingGraph_adj, not_and]
  exact ⟨fun ⟨hne, h⟩ ↦ h hne, fun h ↦ ⟨fun heq ↦ h (heq ▸ Commute.refl u), fun _ ↦ h⟩⟩

variable (G) in
/-- The complement of `PaperLib.Group.totalNoncommutingGraph G` is
`_root_.Group.totalCommutingGraph G`. -/
@[simp]
theorem compl_totalNoncommutingGraph :
    (totalNoncommutingGraph G)ᶜ = _root_.Group.totalCommutingGraph G := by
  rw [← compl_totalCommutingGraph, compl_compl]

variable (G) in
/-- `PaperLib.Semigroup.powerGraph G` is a spanning subgraph of
`_root_.Group.totalCommutingGraph G`. -/
theorem semigroupPowerGraph_le_totalCommutingGraph :
    Semigroup.powerGraph G ≤ _root_.Group.totalCommutingGraph G :=
  (Semigroup.powerGraph_le_groupPowerGraph G).trans
    (_root_.Group.powerGraph_le_totalCommutingGraph G)

/-- A vertex `z : G` is adjacent to every other vertex in `_root_.Group.totalCommutingGraph G`
if and only if `z ∈ Subgroup.center G`. -/
theorem isUniversal_totalCommutingGraph_iff_mem_center {z : G} :
    (∀ x : G, x ≠ z → (_root_.Group.totalCommutingGraph G).Adj z x) ↔ z ∈ Subgroup.center G := by
  rw [← _root_.Group.neighborSet_totalCommutingGraph_eq_compl_singleton_iff_mem_center, Set.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [SimpleGraph.mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff, SimpleGraph.adj_comm]
  exact ⟨fun h ↦ ⟨fun hadj ↦ hadj.ne, fun hne ↦ h hne⟩, fun h hne ↦ h.mpr hne⟩

variable (G) in
/-- `_root_.Group.totalCommutingGraph G` is complete (`⊤`) if and only if `IsMulCommutative G`. -/
theorem totalCommutingGraph_eq_top_iff_isMulCommutative :
    _root_.Group.totalCommutingGraph G = ⊤ ↔ IsMulCommutative G := by
  rw [_root_.Group.totalCommutingGraph_eq_top_iff]
  exact ⟨fun h ↦ ⟨⟨fun a b ↦ (h a b).eq⟩⟩, fun h a b ↦ @mul_comm' G _ h a b⟩

variable (G) in
/-- `PaperLib.Group.totalNoncommutingGraph G` is edgeless (`⊥`) if and only if `G` is commutative.
-/
theorem totalNoncommutingGraph_eq_bot_iff :
    totalNoncommutingGraph G = ⊥ ↔ IsMulCommutative G := by
  rw [← compl_totalCommutingGraph, compl_eq_bot, totalCommutingGraph_eq_top_iff_isMulCommutative]

end TotalNoncommutingGraph

end Group

/-! ### 3. Subgroup Induced Subgraph Isomorphisms and `MulEquiv` Functoriality -/

namespace MulEquiv

section GraphIso

variable {M N G H : Type*} [Monoid M] [Monoid N] [Group G] [Group H]

/-- A monoid isomorphism `e : M ≃* N` induces an isomorphism of semigroup power graphs. -/
@[expose] def semigroupPowerGraphIso (e : M ≃* N) :
    Semigroup.powerGraph M ≃g Semigroup.powerGraph N where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    change (Semigroup.powerGraph N).Adj (e u) (e v) ↔ (Semigroup.powerGraph M).Adj u v
    simp only [Semigroup.powerGraph_adj, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ or_congr
      ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, e.injective (by simpa [map_pow] using h)⟩,
       fun ⟨n, hn, h⟩ ↦ ⟨n, hn, by rw [← h, map_pow]⟩⟩
      ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, e.injective (by simpa [map_pow] using h)⟩,
       fun ⟨n, hn, h⟩ ↦ ⟨n, hn, by rw [← h, map_pow]⟩⟩

/-- Underlying evaluation of `PaperLib.MulEquiv.semigroupPowerGraphIso`. -/
@[simp]
theorem semigroupPowerGraphIso_apply (e : M ≃* N) (x : M) :
    semigroupPowerGraphIso e x = e x := rfl

/-- A group isomorphism `e : G ≃* H` induces an isomorphism of total non-commuting graphs. -/
@[expose] def totalNoncommutingGraphIso (e : G ≃* H) :
    Group.totalNoncommutingGraph G ≃g Group.totalNoncommutingGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    change (Group.totalNoncommutingGraph H).Adj (e u) (e v) ↔
      (Group.totalNoncommutingGraph G).Adj u v
    simp only [Group.totalNoncommutingGraph_adj, commute_iff_eq, ← map_mul, e.injective.eq_iff]

/-- Underlying evaluation of `PaperLib.MulEquiv.totalNoncommutingGraphIso`. -/
@[simp]
theorem totalNoncommutingGraphIso_apply (e : G ≃* H) (x : G) :
    totalNoncommutingGraphIso e x = e x := rfl

end GraphIso

end MulEquiv

namespace Subgroup

section InduceIso

variable {G : Type*} [Group G] (H : _root_.Subgroup G)

/-- For any subgroup `H ≤ G`, `PaperLib.Semigroup.powerGraph H` is isomorphic to the subgraph of
`PaperLib.Semigroup.powerGraph G` induced on `(H : Set G)`. -/
@[expose] def semigroupPowerGraphInduceIso :
    Semigroup.powerGraph H ≃g (Semigroup.powerGraph G).induce (H : Set G) where
  toEquiv := Equiv.refl H
  map_rel_iff' {u v} := by
    change (Semigroup.powerGraph G).Adj (u : G) (v : G) ↔ (Semigroup.powerGraph H).Adj u v
    simp only [Semigroup.powerGraph_adj, ne_eq, Subtype.coe_inj, ← SubmonoidClass.coe_pow]

/-- For any subgroup `H ≤ G`, `PaperLib.Group.totalNoncommutingGraph H` is isomorphic to the
subgraph of `PaperLib.Group.totalNoncommutingGraph G` induced on `(H : Set G)`. -/
@[expose] def totalNoncommutingGraphInduceIso :
    Group.totalNoncommutingGraph H ≃g (Group.totalNoncommutingGraph G).induce (H : Set G) where
  toEquiv := Equiv.refl H
  map_rel_iff' {u v} := by
    change (Group.totalNoncommutingGraph G).Adj (u : G) (v : G) ↔
      (Group.totalNoncommutingGraph H).Adj u v
    simp only [Group.totalNoncommutingGraph_adj, commute_iff_eq, ← MulMemClass.coe_mul,
      Subtype.coe_inj]

end InduceIso

end Subgroup

/-! ### 4. Concrete Separation and Non-Vacuity Witnesses -/

namespace Group

section Witnesses

/-- On the infinite cyclic group `Multiplicative ℤ`, `PaperLib.Semigroup.powerGraph` is strictly
smaller than `_root_.Group.powerGraph` (witnessed by `1` and `ofAdd 1`). -/
theorem semigroupPowerGraph_lt_powerGraph_multiplicative_int :
    Semigroup.powerGraph (Multiplicative ℤ) < _root_.Group.powerGraph (Multiplicative ℤ) := by
  refine lt_of_le_of_ne (Semigroup.powerGraph_le_groupPowerGraph _) fun heq ↦ ?_
  have hne : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1 := by
    intro h
    have : (0 : ℤ) = 1 := Multiplicative.toAdd.injective h
    omega
  have hgrp : (_root_.Group.powerGraph (Multiplicative ℤ)).Adj 1 (Multiplicative.ofAdd 1) :=
    _root_.Group.powerGraph_adj_one_left.mpr hne.symm
  have hsem : (Semigroup.powerGraph (Multiplicative ℤ)).Adj 1 (Multiplicative.ofAdd 1) :=
    heq.symm ▸ hgrp
  obtain ⟨_, hfin⟩ := Semigroup.powerGraph_adj_one_left.mp hsem
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨n, hn, hpow⟩ := hfin
  have hz : (n : ℤ) = 0 := by
    have := congrArg Multiplicative.toAdd hpow
    simpa using this
  omega

/-- On the quaternion group `QuaternionGroup 2` ($Q_8$), `_root_.Group.powerGraph` coincides with
`_root_.Group.totalCommutingGraph`. -/
theorem powerGraph_eq_totalCommutingGraph_quaternionGroup_two :
    _root_.Group.powerGraph (QuaternionGroup 2) =
      _root_.Group.totalCommutingGraph (QuaternionGroup 2) := by
  ext u v
  refine ⟨fun h ↦ _root_.Group.powerGraph_le_totalCommutingGraph _ h, fun ⟨hne, hcomm⟩ ↦ ?_⟩
  rw [_root_.Group.powerGraph_adj]
  refine ⟨hne, ?_⟩
  have hdec : ∀ x y : QuaternionGroup 2,
      x * y = y * x → x ≠ y →
        (∃ k : Fin 4, y ^ (k : ℕ) = x) ∨ (∃ k : Fin 4, x ^ (k : ℕ) = y) := by
    decide
  rcases hdec u v hcomm hne with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl (Subgroup.npow_mem_zpowers v k)
  · exact Or.inr (Subgroup.npow_mem_zpowers u k)

/-- In `Equiv.Perm (Fin 3)` ($S_3$), the three transpositions form a `3`-clique in
`PaperLib.Group.totalNoncommutingGraph`. -/
theorem is3Clique_totalNoncommutingGraph_perm_fin_three :
    (totalNoncommutingGraph (Equiv.Perm (Fin 3))).IsNClique 3
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
  rw [SimpleGraph.is3Clique_triple_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [totalNoncommutingGraph_adj, commute_iff_eq] <;> decide

end Witnesses

end Group

end PaperLib
