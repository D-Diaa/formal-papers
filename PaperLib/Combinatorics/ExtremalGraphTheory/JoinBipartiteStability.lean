module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.SimpleGraph.TriangleBlowup
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Stability for Clique-Bipartite Joins and Single-Edge Extensions

Foundational constructions and exact counting formulas for single-edge additions, same-part
extensions of the balanced complete bipartite Turán graph `turanGraph m 2`, joins
`K_t + T(n - t)` and `K_t + (T(n - t) + e)`, single-edge augmentations, and quantitative
`δ`-closeness to clique-bipartite joins, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.SimpleGraph.addEdge`, `PaperLib.SimpleGraph.card_edgeFinset_addEdge`:
  single-edge addition `G + uv` and its exact edge count.
* `PaperLib.SimpleGraph.triangleCount_turanGraph_two`,
  `PaperLib.SimpleGraph.card_edgeFinset_addEdge_turanGraph_two`,
  `PaperLib.SimpleGraph.addEdgeTuranGraphTwoIso`,
  `PaperLib.SimpleGraph.triangleCount_addEdge_turanGraph_two`: edge count, isomorphism type, and
  exact parity-dependent triangle count of `turanGraph m 2 + uv`.
* `PaperLib.SimpleGraph.joinCompleteTuranTwo`,
  `PaperLib.SimpleGraph.triangleCount_joinCompleteTuranTwo`,
  `PaperLib.SimpleGraph.joinCompleteTuranTwoAddEdge`,
  `PaperLib.SimpleGraph.triangleCount_joinCompleteTuranTwoAddEdge`: joins `K_t + T(n - t)` and
  `K_t + (T(n - t) + e)` and their exact triangle counts.
* `PaperLib.SimpleGraph.IsSingleEdgeAugmentation`,
  `PaperLib.SimpleGraph.IsSingleEdgeAugmentation.card_edgeFinset`,
  `PaperLib.SimpleGraph.IsSingleEdgeAugmentation.isContained`: single-edge graph augmentations.
* `PaperLib.SimpleGraph.IsDeltaCloseToJoinBipartite`,
  `PaperLib.SimpleGraph.IsDeltaCloseToJoinBipartite.mono_delta`: quantitative `δ`-closeness to
  a `t`-clique-bipartite join.

## References

* Béla Bollobás, *Graph Theory: An Introductory Course*, Springer, 1979
  (DOI: `10.1007/978-1-4612-9967-7`).
* Béla Bollobás, *Modern Graph Theory*, Springer, 1998
  (DOI: `10.1007/978-1-4612-0619-4`).
* Hamed Hatami, Jan Hladký, Daniel Král’, Serguei Norine, and Alexander Razborov,
  "On the number of pentagons in triangle-free graphs",
  *Journal of Combinatorial Theory, Series A* 120(3), 2013, 722–732
  (DOI: `10.1016/j.jcta.2012.12.008`).
* James B. Shearer, "A note on the independence number of triangle-free graphs",
  *Discrete Mathematics* 46(1), 1983, 83–87
  (DOI: `10.1016/0012-365x(83)90273-x`).
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### General single-edge addition -/

section AddEdge

variable {V : Type*}

/-- The simple graph obtained from `G` by adding the single edge `{u, v}` (leaving `G` unchanged
when `u = v`). -/
@[expose]
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.addEdge`. -/
theorem addEdge_def (G : SimpleGraph V) (u v : V) :
    addEdge G u v = G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} :=
  rfl

/-- Characterization of adjacency in `addEdge G u v`. -/
@[simp, grind =]
theorem addEdge_adj {G : SimpleGraph V} {u v x y : V} :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ (u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := by
  rw [addEdge_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  constructor
  · rintro (h | ⟨⟨hxu, hyv⟩ | ⟨hxv, hyu⟩, hxy⟩)
    · exact Or.inl h
    · refine Or.inr ⟨?_, Or.inl ⟨hxu, hyv⟩⟩
      intro huv
      exact hxy (by rw [hxu, hyv, huv])
    · refine Or.inr ⟨?_, Or.inr ⟨hxv, hyu⟩⟩
      intro huv
      exact hxy (by rw [hxv, hyu, huv])
  · rintro (h | ⟨huv, ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩⟩)
    · exact Or.inl h
    · refine Or.inr ⟨Or.inl ⟨hxu, hyv⟩, ?_⟩
      intro hxy
      exact huv (by rw [← hxu, ← hyv, hxy])
    · refine Or.inr ⟨Or.inr ⟨hxv, hyu⟩, ?_⟩
      intro hxy
      exact huv (by rw [← hxv, ← hyu, hxy])

/-- `G` is a subgraph of `addEdge G u v`. -/
theorem le_addEdge (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v :=
  le_sup_left

/-- Decidability of adjacency in `addEdge G u v`. -/
instance instDecidableRelAddEdgeAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : DecidableRel (addEdge G u v).Adj :=
  fun _ _ ↦ decidable_of_iff' _ addEdge_adj

/-- Adding a non-edge `{u, v}` with `u ≠ v` increases the edge count by `1`. -/
theorem card_edgeFinset_addEdge [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    #(addEdge G u v).edgeFinset = #G.edgeFinset + 1 := by
  have hedge : (addEdge G u v).edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, addEdge_adj, huv, ne_eq, not_false_eq_true,
        true_and, Finset.mem_insert, Sym2.eq_iff]
      exact or_comm
  have hnot_mem : s(u, v) ∉ G.edgeFinset := by
    simpa [mem_edgeFinset, mem_edgeSet] using hnot
  rw [hedge, Finset.card_insert_of_notMem hnot_mem]

end AddEdge

/-! ### Balanced complete bipartite Turán graph and same-part edge addition -/

section TuranTwoAddEdge

/-- The balanced complete bipartite Turán graph `turanGraph m 2` has zero triangles. -/
theorem triangleCount_turanGraph_two (m : ℕ) : (turanGraph m 2).triangleCount = 0 :=
  (triangleCount_eq_zero_iff _).mpr (turanGraph_cliqueFree (n := m) (r := 2) zero_lt_two)

/-- Vertices of the same parity modulo `2` are non-adjacent in `turanGraph m 2`. -/
theorem turanGraph_two_not_adj_of_mod_eq {m : ℕ} {u v : Fin m} (hmod : u.1 % 2 = v.1 % 2) :
    ¬ (turanGraph m 2).Adj u v := by
  simp [turanGraph_adj, hmod]

/-- Adding a same-part edge `{u, v}` to `turanGraph m 2` yields `m ^ 2 / 4 + 1` edges. -/
theorem card_edgeFinset_addEdge_turanGraph_two {m : ℕ} {u v : Fin m} (huv : u ≠ v)
    (hmod : u.1 % 2 = v.1 % 2) :
    #(addEdge (turanGraph m 2) u v).edgeFinset = m ^ 2 / 4 + 1 := by
  rw [card_edgeFinset_addEdge huv (turanGraph_two_not_adj_of_mod_eq hmod)]
  have ht : #(turanGraph m 2).edgeFinset = m ^ 2 / 4 := by
    simpa using (turanNumber_two (n := m))
  rw [ht]

/-- Any two same-part single-edge additions to `turanGraph n 2` in the same parity class are
graph-isomorphic. -/
def addEdgeTuranGraphTwoIso {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    (hmod₁ : u₁.1 % 2 = v₁.1 % 2) (hmod₂ : u₂.1 % 2 = v₂.1 % 2)
    (hpart : u₁.1 % 2 = u₂.1 % 2) :
    addEdge (turanGraph n 2) u₁ v₁ ≃g addEdge (turanGraph n 2) u₂ v₂ := by
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap u₁ u₂
  let σ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ v₁) v₂ * σ₁
  have hσ₁_mod : ∀ x : Fin n, (σ₁ x).1 % 2 = x.1 % 2 := by
    intro x
    dsimp [σ₁]
    rw [Equiv.swap_apply_def]
    split_ifs with hx1 hx2
    · rw [hx1, hpart]
    · rw [hx2, hpart]
    · rfl
  have hσ_mod : ∀ x : Fin n, (σ x).1 % 2 = x.1 % 2 := by
    intro x
    change (Equiv.swap (σ₁ v₁) v₂ (σ₁ x)).1 % 2 = x.1 % 2
    rw [Equiv.swap_apply_def]
    split_ifs with hx1 hx2
    · have h1 := hσ₁_mod x
      rw [hx1, hσ₁_mod v₁] at h1
      rw [← h1, ← hmod₁, hpart, hmod₂]
    · have h1 := hσ₁_mod x
      rw [hx2] at h1
      rw [← h1, hσ₁_mod v₁, ← hmod₁, hpart, hmod₂]
    · exact hσ₁_mod x
  have hσ_u : σ u₁ = u₂ := by
    change Equiv.swap (σ₁ v₁) v₂ (σ₁ u₁) = u₂
    have h1 : σ₁ u₁ = u₂ := Equiv.swap_apply_left u₁ u₂
    have h2 : σ₁ v₁ ≠ u₂ := by
      rw [← h1]
      exact σ₁.injective.ne h₁.symm
    rw [h1, Equiv.swap_apply_of_ne_of_ne h2.symm h₂]
  have hσ_v : σ v₁ = v₂ := by
    change Equiv.swap (σ₁ v₁) v₂ (σ₁ v₁) = v₂
    exact Equiv.swap_apply_left (σ₁ v₁) v₂
  refine ⟨σ, fun {x y} ↦ ?_⟩
  simp only [addEdge_adj, turanGraph_adj, hσ_mod, h₁, h₂, ne_eq, not_false_eq_true, true_and]
  have hx_u : σ x = u₂ ↔ x = u₁ := by rw [← hσ_u, σ.injective.eq_iff]
  have hy_u : σ y = u₂ ↔ y = u₁ := by rw [← hσ_u, σ.injective.eq_iff]
  have hx_v : σ x = v₂ ↔ x = v₁ := by rw [← hσ_v, σ.injective.eq_iff]
  have hy_v : σ y = v₂ ↔ y = v₁ := by rw [← hσ_v, σ.injective.eq_iff]
  rw [hx_u, hy_v, hx_v, hy_u]

private lemma card_filter_mod_two_ne (m r : ℕ) :
    #(Finset.univ.filter fun w : Fin m ↦ w.1 % 2 ≠ r % 2) =
      if r % 2 = 0 then m / 2 else (m + 1) / 2 := by
  by_cases hr : r % 2 = 0
  · rw [ite_eq_left hr, ← Finset.card_fin (m / 2)]
    refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (m / 2))))
      (t := Finset.univ.filter fun w : Fin m ↦ w.1 % 2 ≠ r % 2)
      (fun i _ ↦ (⟨2 * i.1 + 1, by have := i.isLt; omega⟩ : Fin m)) ?_ ?_ ?_).symm
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i₁ _ i₂ _ h
      ext
      have := congrArg Fin.val h
      dsimp only at this
      omega
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨⟨w.1 / 2, by have := w.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp only
      omega
  · rw [ite_eq_right hr, ← Finset.card_fin ((m + 1) / 2)]
    refine (Finset.card_bij (s := (Finset.univ : Finset (Fin ((m + 1) / 2))))
      (t := Finset.univ.filter fun w : Fin m ↦ w.1 % 2 ≠ r % 2)
      (fun i _ ↦ (⟨2 * i.1, by have := i.isLt; omega⟩ : Fin m)) ?_ ?_ ?_).symm
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i₁ _ i₂ _ h
      ext
      have := congrArg Fin.val h
      dsimp only at this
      omega
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨⟨w.1 / 2, by have := w.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp only
      omega

/-- Exact triangle count of `addEdge (turanGraph m 2) u v` when `u ≠ v` share parity mod `2`. -/
theorem triangleCount_addEdge_turanGraph_two {m : ℕ} {u v : Fin m} (huv : u ≠ v)
    (hmod : u.1 % 2 = v.1 % 2) :
    (addEdge (turanGraph m 2) u v).triangleCount =
      if u.1 % 2 = 0 then m / 2 else (m + 1) / 2 := by
  rw [triangleCount_def, ← card_filter_mod_two_ne m u.1]
  refine (Finset.card_bij (s := Finset.univ.filter fun w : Fin m ↦ w.1 % 2 ≠ u.1 % 2)
    (t := (addEdge (turanGraph m 2) u v).cliqueFinset 3)
    (fun w _ ↦ ({u, v, w} : Finset (Fin m))) ?_ ?_ ?_).symm
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hwu : w ≠ u := fun h ↦ hw (by rw [h])
    have hwv : w ≠ v := fun h ↦ hw (by rw [h, hmod])
    have hcard : ({u, v, w} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hwv.symm]
      simp [huv, hwu.symm]
    rw [mem_cliqueFinset_iff, isNClique_iff]
    refine ⟨?_, hcard⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      try exact absurd rfl hab
    · exact (addEdge_adj).mpr (Or.inr ⟨huv, Or.inl ⟨rfl, rfl⟩⟩)
    · exact (addEdge_adj).mpr (Or.inl ((turanGraph_adj).mpr hw.symm))
    · exact (addEdge_adj).mpr (Or.inr ⟨huv, Or.inr ⟨rfl, rfl⟩⟩)
    · exact (addEdge_adj).mpr (Or.inl ((turanGraph_adj).mpr (by omega)))
    · exact (addEdge_adj).mpr (Or.inl ((turanGraph_adj).mpr hw))
    · exact (addEdge_adj).mpr (Or.inl ((turanGraph_adj).mpr (by omega)))
  · intro w₁ hw₁ w₂ hw₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    have hwu₁ : w₁ ≠ u := fun h' ↦ hw₁ (by rw [h'])
    have hwv₁ : w₁ ≠ v := fun h' ↦ hw₁ (by rw [h', hmod])
    have hmem : w₁ ∈ ({u, v, w₂} : Finset (Fin m)) := by rw [← h]; simp
    simpa [hwu₁, hwv₁] using hmem
  · intro s hs
    rw [mem_cliqueFinset_iff, isNClique_iff] at hs
    rcases hs with ⟨hs_clq, hs_card⟩
    have hu_mem : u ∈ s := by
      by_contra hu_nmem
      have hfree := turanGraph_cliqueFree (n := m) (r := 2) zero_lt_two s
      apply hfree
      refine ⟨fun a ha b hb hab ↦ ?_, hs_card⟩
      have hadj := hs_clq ha hb hab
      rw [addEdge_adj] at hadj
      rcases hadj with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h
      · exact absurd ha hu_nmem
      · exact absurd hb hu_nmem
    have hv_mem : v ∈ s := by
      by_contra hv_nmem
      have hfree := turanGraph_cliqueFree (n := m) (r := 2) zero_lt_two s
      apply hfree
      refine ⟨fun a ha b hb hab ↦ ?_, hs_card⟩
      have hadj := hs_clq ha hb hab
      rw [addEdge_adj] at hadj
      rcases hadj with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h
      · exact absurd hb hv_nmem
      · exact absurd ha hv_nmem
    have hpair_sub : ({u, v} : Finset (Fin m)) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hdiff_card : (s \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hpair_sub, hs_card, Finset.card_pair huv]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hw_mem_diff : w ∈ s \ {u, v} := by rw [hw_eq]; exact Finset.mem_singleton_self w
    have hw_mem : w ∈ s := (Finset.mem_sdiff.mp hw_mem_diff).1
    have hw_nmem : w ∉ ({u, v} : Finset (Fin m)) := (Finset.mem_sdiff.mp hw_mem_diff).2
    have hwu : w ≠ u := fun h ↦ hw_nmem (by simp [h])
    have hwv : w ≠ v := fun h ↦ hw_nmem (by simp [h])
    have huw : (turanGraph m 2).Adj u w := by
      have hadj := hs_clq hu_mem hw_mem hwu.symm
      rw [addEdge_adj] at hadj
      rcases hadj with h | ⟨_, ⟨_, hwv'⟩ | ⟨huv', _⟩⟩
      · exact h
      · exact absurd hwv' hwv
      · exact absurd huv' huv
    refine ⟨w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [turanGraph_adj] at huw
      exact huw.symm
    · ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> assumption
      · intro hx
        by_cases hxu : x = u
        · exact Or.inl hxu
        · by_cases hxv : x = v
          · exact Or.inr (Or.inl hxv)
          · have hx_diff : x ∈ s \ {u, v} := Finset.mem_sdiff.mpr ⟨hx, by simp [hxu, hxv]⟩
            rw [hw_eq, Finset.mem_singleton] at hx_diff
            exact Or.inr (Or.inr hx_diff)

/-- Triangle count of `addEdge (turanGraph m 2) u v` when `{u, v}` lies in the even part. -/
theorem triangleCount_addEdge_turanGraph_two_even {m : ℕ} {u v : Fin m} (huv : u ≠ v)
    (hmod : u.1 % 2 = v.1 % 2) (hu : u.1 % 2 = 0) :
    (addEdge (turanGraph m 2) u v).triangleCount = m / 2 := by
  rw [triangleCount_addEdge_turanGraph_two huv hmod, ite_eq_left hu]

/-- Triangle count of `addEdge (turanGraph m 2) u v` when `{u, v}` lies in the odd part. -/
theorem triangleCount_addEdge_turanGraph_two_odd {m : ℕ} {u v : Fin m} (huv : u ≠ v)
    (hmod : u.1 % 2 = v.1 % 2) (hu : u.1 % 2 = 1) :
    (addEdge (turanGraph m 2) u v).triangleCount = (m + 1) / 2 := by
  rw [triangleCount_addEdge_turanGraph_two huv hmod, ite_eq_right (by omega)]

end TuranTwoAddEdge

/-! ### Joins `K_t + T(n - t)` and `K_t + (T(n - t) + e)` -/

section JoinCompleteTuran

/-- The join `K_t + T(n - t)` of a `t`-clique and the balanced bipartite Turán graph on
`n - t` vertices. -/
@[expose]
def joinCompleteTuranTwo (n t : ℕ) : SimpleGraph (Fin t ⊕ Fin (n - t)) :=
  (⊤ : SimpleGraph (Fin t)).join (turanGraph (n - t) 2)

/-- Definitional unfolding of `PaperLib.SimpleGraph.joinCompleteTuranTwo`. -/
theorem joinCompleteTuranTwo_def (n t : ℕ) :
    joinCompleteTuranTwo n t = (⊤ : SimpleGraph (Fin t)).join (turanGraph (n - t) 2) :=
  rfl

/-- Decidability of adjacency in `joinCompleteTuranTwo n t`. -/
instance instDecidableRelJoinCompleteTuranTwoAdj (n t : ℕ) :
    DecidableRel (joinCompleteTuranTwo n t).Adj :=
  instDecidableRelJoinAdj _ _

private lemma triangleCount_top_fin (t : ℕ) :
    (⊤ : SimpleGraph (Fin t)).triangleCount = t.choose 3 := by
  rw [triangleCount_def]
  have hclq : (⊤ : SimpleGraph (Fin t)).cliqueFinset 3 = Finset.univ.powersetCard 3 := by
    ext s
    simp [mem_cliqueFinset_iff, isNClique_iff, isClique_iff, Set.Pairwise]
  rw [hclq, Finset.card_powersetCard, Finset.card_fin]

/-- Exact triangle count of `K_t + T(n - t)`. -/
theorem triangleCount_joinCompleteTuranTwo (n t : ℕ) :
    (joinCompleteTuranTwo n t).triangleCount =
      t * ((n - t) ^ 2 / 4) + t.choose 2 * (n - t) + t.choose 3 := by
  have hcongr :
      (joinCompleteTuranTwo n t).triangleCount =
        ((⊤ : SimpleGraph (Fin t)).join (turanGraph (n - t) 2)).triangleCount := by
    refine triangleCount_congr ⟨Equiv.refl _, fun {x y} ↦ Iff.rfl⟩
  have htur : #(turanGraph (n - t) 2).edgeFinset = (n - t) ^ 2 / 4 := by
    simpa using (turanNumber_two (n := n - t))
  rw [hcongr, PaperLib.SimpleGraph.triangleCount_join, triangleCount_top_fin,
    triangleCount_turanGraph_two, card_edgeFinset_top_eq_card_choose_two, htur,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- The join `K_t + (T(n - t) + uv)` with a single edge `{u, v}` added to `turanGraph (n - t) 2`. -/
@[expose]
def joinCompleteTuranTwoAddEdge (n t : ℕ) (u v : Fin (n - t)) :
    SimpleGraph (Fin t ⊕ Fin (n - t)) :=
  (⊤ : SimpleGraph (Fin t)).join (addEdge (turanGraph (n - t) 2) u v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.joinCompleteTuranTwoAddEdge`. -/
theorem joinCompleteTuranTwoAddEdge_def (n t : ℕ) (u v : Fin (n - t)) :
    joinCompleteTuranTwoAddEdge n t u v =
      (⊤ : SimpleGraph (Fin t)).join (addEdge (turanGraph (n - t) 2) u v) :=
  rfl

/-- Decidability of adjacency in `joinCompleteTuranTwoAddEdge n t u v`. -/
instance instDecidableRelJoinCompleteTuranTwoAddEdgeAdj (n t : ℕ) (u v : Fin (n - t)) :
    DecidableRel (joinCompleteTuranTwoAddEdge n t u v).Adj :=
  instDecidableRelJoinAdj _ _

/-- Exact triangle count of `K_t + (T(n - t) + uv)` when `u ≠ v` share parity mod `2`. -/
theorem triangleCount_joinCompleteTuranTwoAddEdge {n t : ℕ} {u v : Fin (n - t)} (huv : u ≠ v)
    (hmod : u.1 % 2 = v.1 % 2) :
    (joinCompleteTuranTwoAddEdge n t u v).triangleCount =
      t * ((n - t) ^ 2 / 4) + t.choose 2 * (n - t) + t.choose 3 +
        (if u.1 % 2 = 0 then (n - t) / 2 else (n - t + 1) / 2) + t := by
  have hcongr :
      (joinCompleteTuranTwoAddEdge n t u v).triangleCount =
        ((⊤ : SimpleGraph (Fin t)).join (addEdge (turanGraph (n - t) 2) u v)).triangleCount := by
    refine triangleCount_congr ⟨Equiv.refl _, fun {x y} ↦ Iff.rfl⟩
  rw [hcongr, PaperLib.SimpleGraph.triangleCount_join, triangleCount_top_fin,
    triangleCount_addEdge_turanGraph_two huv hmod, card_edgeFinset_top_eq_card_choose_two,
    card_edgeFinset_addEdge_turanGraph_two huv hmod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Odd-part specialization of `triangleCount_joinCompleteTuranTwoAddEdge`. -/
theorem triangleCount_joinCompleteTuranTwoAddEdge_odd {n t : ℕ} {u v : Fin (n - t)} (huv : u ≠ v)
    (hmod : u.1 % 2 = v.1 % 2) (hu : u.1 % 2 = 1) :
    (joinCompleteTuranTwoAddEdge n t u v).triangleCount =
      t * ((n - t) ^ 2 / 4) + t.choose 2 * (n - t) + t.choose 3 + (n - t + 1) / 2 + t := by
  rw [triangleCount_joinCompleteTuranTwoAddEdge huv hmod, ite_eq_right (by omega)]

end JoinCompleteTuran

/-! ### Single-edge augmentation -/

section SingleEdgeAugmentation

/-- `F` is a single-edge augmentation of `T` if `F` is isomorphic to `addEdge (T.map φ) u v` for an
injection `φ : U ↪ W` and distinct `u, v : W` non-adjacent in `T.map φ` covering all vertices
outside `Set.range φ`. -/
@[expose]
def IsSingleEdgeAugmentation {U W : Type*} (T : SimpleGraph U) (F : SimpleGraph W) : Prop :=
  ∃ (φ : U ↪ W) (u v : W),
    u ≠ v ∧ ¬ (T.map φ).Adj u v ∧ (∀ w : W, w ∉ Set.range φ → w = u ∨ w = v) ∧
      Nonempty (F ≃g addEdge (T.map φ) u v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsSingleEdgeAugmentation`. -/
theorem isSingleEdgeAugmentation_def {U W : Type*} (T : SimpleGraph U) (F : SimpleGraph W) :
    IsSingleEdgeAugmentation T F =
      (∃ (φ : U ↪ W) (u v : W),
        u ≠ v ∧ ¬ (T.map φ).Adj u v ∧ (∀ w : W, w ∉ Set.range φ → w = u ∨ w = v) ∧
          Nonempty (F ≃g addEdge (T.map φ) u v)) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsSingleEdgeAugmentation`. -/
theorem isSingleEdgeAugmentation_iff {U W : Type*} {T : SimpleGraph U} {F : SimpleGraph W} :
    IsSingleEdgeAugmentation T F ↔
      ∃ (φ : U ↪ W) (u v : W),
        u ≠ v ∧ ¬ (T.map φ).Adj u v ∧ (∀ w : W, w ∉ Set.range φ → w = u ∨ w = v) ∧
          Nonempty (F ≃g addEdge (T.map φ) u v) :=
  Iff.rfl

/-- A finite single-edge augmentation `F` of `T` has exactly `#T.edgeFinset + 1` edges. -/
theorem IsSingleEdgeAugmentation.card_edgeFinset {U W : Type*} [Fintype U] [Fintype W]
    {T : SimpleGraph U} [DecidableRel T.Adj] {F : SimpleGraph W} [DecidableRel F.Adj]
    (h : IsSingleEdgeAugmentation T F) :
    #F.edgeFinset = #T.edgeFinset + 1 := by
  classical
  rcases h with ⟨φ, u, v, huv, hnot, _, ⟨e⟩⟩
  have he_edge : #F.edgeFinset = #(addEdge (T.map φ) u v).edgeFinset := by
    simpa [Fintype.card_coe] using e.card_edgeFinset_eq
  have hmap_edge : #(T.map φ).edgeFinset = #T.edgeFinset := by
    let g : Sym2 U → Sym2 W := Sym2.map φ
    have hg_inj : Function.Injective g := Sym2.map.injective φ.injective
    have himg : (T.map φ).edgeFinset = T.edgeFinset.image g := by
      ext x
      induction x using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, map_adj, Finset.mem_image, g]
        constructor
        · rintro ⟨x₁, x₂, hx, rfl, rfl⟩
          exact ⟨s(x₁, x₂), hx, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          induction y using Sym2.ind with
          | _ x₁ x₂ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at hyx
            rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨x₁, x₂, hy, rfl, rfl⟩
            · exact ⟨x₂, x₁, hy.symm, rfl, rfl⟩
    rw [himg, Finset.card_image_of_injective _ hg_inj]
  rw [he_edge, card_edgeFinset_addEdge huv hnot, hmap_edge]

/-- If `F` is a single-edge augmentation of `T`, then `T` is contained in `F` as a subgraph. -/
theorem IsSingleEdgeAugmentation.isContained {U W : Type*} {T : SimpleGraph U}
    {F : SimpleGraph W} (h : IsSingleEdgeAugmentation T F) : T ⊑ F := by
  rcases h with ⟨φ, u, v, _, _, _, ⟨e⟩⟩
  have hmap : T ⊑ T.map φ :=
    ⟨⟨⟨φ, fun {a b} hab ↦ (map_adj φ T _ _).mpr ⟨a, b, hab, rfl, rfl⟩⟩, φ.injective⟩⟩
  exact (hmap.mono_right (le_addEdge (T.map φ) u v)).trans e.symm.isContained

end SingleEdgeAugmentation

/-! ### Quantitative `δ`-closeness to clique-bipartite joins -/

section DeltaCloseToJoinBipartite

/-- A finite graph `G` is `δ`-close to a `t`-clique-bipartite join if there exists `L : Finset V`
of size `t` whose vertices each have degree at least `(1 - δ) |V|`, while `G[V \ L]` has at most
`δ |V|^2` triangles, at least `|V|^2 / 4 - δ |V|^2` edges, and bipartite edit distance at most
`δ |V|^2`. -/
@[expose]
def IsDeltaCloseToJoinBipartite {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (δ : ℝ) : Prop :=
  ∃ L : Finset V,
    L.card = t ∧
      (∀ v ∈ L, (1 - δ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) ∧
      (((G.induce ((Lᶜ : Finset V) : Set V)).triangleCount : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2) ∧
      ((Fintype.card V : ℝ) ^ 2 / 4 - δ * (Fintype.card V : ℝ) ^ 2 ≤
        (#(G.induce ((Lᶜ : Finset V) : Set V)).edgeFinset : ℝ)) ∧
      (((G.induce ((Lᶜ : Finset V) : Set V)).bipartiteDist : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsDeltaCloseToJoinBipartite`. -/
theorem isDeltaCloseToJoinBipartite_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (δ : ℝ) :
    IsDeltaCloseToJoinBipartite G t δ =
      (∃ L : Finset V,
        L.card = t ∧
          (∀ v ∈ L, (1 - δ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) ∧
          (((G.induce ((Lᶜ : Finset V) : Set V)).triangleCount : ℝ) ≤
            δ * (Fintype.card V : ℝ) ^ 2) ∧
          ((Fintype.card V : ℝ) ^ 2 / 4 - δ * (Fintype.card V : ℝ) ^ 2 ≤
            (#(G.induce ((Lᶜ : Finset V) : Set V)).edgeFinset : ℝ)) ∧
          (((G.induce ((Lᶜ : Finset V) : Set V)).bipartiteDist : ℝ) ≤
            δ * (Fintype.card V : ℝ) ^ 2)) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsDeltaCloseToJoinBipartite`. -/
theorem isDeltaCloseToJoinBipartite_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {δ : ℝ} :
    IsDeltaCloseToJoinBipartite G t δ ↔
      ∃ L : Finset V,
        L.card = t ∧
          (∀ v ∈ L, (1 - δ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) ∧
          (((G.induce ((Lᶜ : Finset V) : Set V)).triangleCount : ℝ) ≤
            δ * (Fintype.card V : ℝ) ^ 2) ∧
          ((Fintype.card V : ℝ) ^ 2 / 4 - δ * (Fintype.card V : ℝ) ^ 2 ≤
            (#(G.induce ((Lᶜ : Finset V) : Set V)).edgeFinset : ℝ)) ∧
          (((G.induce ((Lᶜ : Finset V) : Set V)).bipartiteDist : ℝ) ≤
            δ * (Fintype.card V : ℝ) ^ 2) :=
  Iff.rfl

/-- Monotonicity of `IsDeltaCloseToJoinBipartite` in the closeness parameter `δ`. -/
theorem IsDeltaCloseToJoinBipartite.mono_delta {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {δ₁ δ₂ : ℝ}
    (h : IsDeltaCloseToJoinBipartite G t δ₁) (hle : δ₁ ≤ δ₂) :
    IsDeltaCloseToJoinBipartite G t δ₂ := by
  rcases h with ⟨L, hcard, hdeg, htri, hedge, hdist⟩
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
  refine ⟨L, hcard, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have h1 : (1 - δ₂) * (Fintype.card V : ℝ) ≤ (1 - δ₁) * (Fintype.card V : ℝ) := by nlinarith
    exact h1.trans (hdeg v hv)
  · exact htri.trans (by nlinarith)
  · have h3 : (Fintype.card V : ℝ) ^ 2 / 4 - δ₂ * (Fintype.card V : ℝ) ^ 2 ≤
        (Fintype.card V : ℝ) ^ 2 / 4 - δ₁ * (Fintype.card V : ℝ) ^ 2 := by nlinarith
    exact h3.trans hedge
  · exact hdist.trans (by nlinarith)

end DeltaCloseToJoinBipartite

/-! ### Private non-vacuity and sharpness witnesses -/

section Witnesses

private theorem triangleCount_joinCompleteTuranTwo_five_one :
    (joinCompleteTuranTwo 5 1).triangleCount = 4 := by
  rw [triangleCount_joinCompleteTuranTwo]
  simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
  norm_num

private theorem triangleCount_joinCompleteTuranTwoAddEdge_five_one :
    (joinCompleteTuranTwoAddEdge 5 1 ⟨1, by omega⟩ ⟨3, by omega⟩).triangleCount = 7 := by
  rw [triangleCount_joinCompleteTuranTwoAddEdge (by decide) (by decide)]
  simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
  norm_num

private theorem triangleCount_joinCompleteTuranTwoAddEdge_five_one_even :
    (joinCompleteTuranTwoAddEdge 5 1 ⟨0, by omega⟩ ⟨2, by omega⟩).triangleCount = 7 := by
  rw [triangleCount_joinCompleteTuranTwoAddEdge (by decide) (by decide)]
  simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
  norm_num

private theorem triangleCount_joinCompleteTuranTwoAddEdge_six_one_even :
    (joinCompleteTuranTwoAddEdge 6 1 ⟨0, by omega⟩ ⟨2, by omega⟩).triangleCount = 9 := by
  rw [triangleCount_joinCompleteTuranTwoAddEdge (by decide) (by decide)]
  simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
  norm_num

private theorem triangleCount_joinCompleteTuranTwoAddEdge_six_one_odd :
    (joinCompleteTuranTwoAddEdge 6 1 ⟨1, by omega⟩ ⟨3, by omega⟩).triangleCount = 10 := by
  rw [triangleCount_joinCompleteTuranTwoAddEdge_odd (by decide) (by decide) (by decide)]
  simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
  norm_num

private theorem isSingleEdgeAugmentation_pathGraph_three_cycleGraph_three :
    IsSingleEdgeAugmentation (pathGraph 3) (cycleGraph 3) := by
  refine ⟨Function.Embedding.refl (Fin 3), 0, 2, by decide, ?_, ?_, ?_⟩
  · intro h
    rw [map_adj] at h
    rcases h with ⟨a, b, hab, rfl, rfl⟩
    revert hab
    decide
  · intro w hw
    exact absurd ⟨w, rfl⟩ hw
  · refine ⟨⟨Equiv.refl (Fin 3), fun {x y} ↦ ?_⟩⟩
    fin_cases x <;> fin_cases y <;> decide

private theorem isSingleEdgeAugmentation_pathGraph_three_pathGraph_four :
    IsSingleEdgeAugmentation (pathGraph 3) (pathGraph 4) := by
  refine ⟨Fin.castSuccEmb, 2, 3, by decide, ?_, ?_, ?_⟩
  · intro h
    rw [map_adj] at h
    rcases h with ⟨a, b, _, _, hb⟩
    have := Fin.ext_iff.mp hb
    dsimp at this
    omega
  · intro w hw
    fin_cases w
    · exact absurd ⟨0, rfl⟩ hw
    · exact absurd ⟨1, rfl⟩ hw
    · exact absurd ⟨2, rfl⟩ hw
    · exact Or.inr rfl
  · refine ⟨⟨Equiv.refl (Fin 4), fun {x y} ↦ ?_⟩⟩
    fin_cases x <;> fin_cases y <;> decide

private theorem not_isSingleEdgeAugmentation_pathGraph_three_completeGraph_four :
    ¬ IsSingleEdgeAugmentation (pathGraph 3) (⊤ : SimpleGraph (Fin 4)) := by
  intro h
  have hcard := h.card_edgeFinset
  have htop : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
  have hpath : #(pathGraph 3).edgeFinset = 2 := by decide
  omega

private theorem isDeltaCloseToJoinBipartite_witness_pos :
    IsDeltaCloseToJoinBipartite (joinCompleteTuranTwo 5 1) 1 (1 / 5) := by
  let L : Finset (Fin 1 ⊕ Fin 4) := {Sum.inl 0}
  refine ⟨L, by decide, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : v = Sum.inl 0 := by simpa [L] using hv
    subst hv'
    have hdeg : (joinCompleteTuranTwo 5 1).degree (Sum.inl 0) = 4 := by decide
    have hcard : Fintype.card (Fin 1 ⊕ Fin 4) = 5 := by decide
    rw [hdeg, hcard]
    norm_num
  · have htri :
        ((joinCompleteTuranTwo 5 1).induce ((Lᶜ : Finset _) : Set _)).triangleCount = 0 := by
      decide
    have hcard : Fintype.card (Fin 1 ⊕ Fin 4) = 5 := by decide
    rw [htri, hcard]
    norm_num
  · have hedge :
        #((joinCompleteTuranTwo 5 1).induce ((Lᶜ : Finset _) : Set _)).edgeFinset = 4 := by
      decide
    have hcard : Fintype.card (Fin 1 ⊕ Fin 4) = 5 := by decide
    rw [hedge, hcard]
    norm_num
  · have hdist :
        ((joinCompleteTuranTwo 5 1).induce ((Lᶜ : Finset _) : Set _)).bipartiteDist = 0 := by
      decide
    have hcard : Fintype.card (Fin 1 ⊕ Fin 4) = 5 := by decide
    rw [hdist, hcard]
    norm_num

private theorem isDeltaCloseToJoinBipartite_witness_neg :
    ¬ IsDeltaCloseToJoinBipartite (⊥ : SimpleGraph (Fin 4)) 1 (1 / 2) := by
  rintro ⟨L, hcard, hdeg, -⟩
  have hne : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hne
  have hdv := hdeg v hv
  have hzero : (⊥ : SimpleGraph (Fin 4)).degree v = 0 := by simp
  have hcardV : Fintype.card (Fin 4) = 4 := by decide
  rw [hzero, hcardV] at hdv
  norm_num at hdv

end Witnesses

end PaperLib.SimpleGraph
