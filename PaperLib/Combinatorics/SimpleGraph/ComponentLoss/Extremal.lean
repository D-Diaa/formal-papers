module

public import PaperLib.Combinatorics.SimpleGraph.ComponentLoss.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.BranchComponents
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Rooted Subtree Sums and Sharp Aggregate Deletion-Loss Bounds

Establishes the sharp quadratic upper bound on rooted subtree orders in finite trees, centroid
decomposition, the tight upper bound
`PaperLib.SimpleGraph.maxTotalDeletionLoss m = (m + 1) ^ 2 / 4` on
`PaperLib.SimpleGraph.totalDeletionLoss` for all finite connected graphs on `m ≥ 3` vertices
together with its complete equality classification, and explicit evaluations on path, star, cycle,
and complete bipartite graphs.

## Main definitions

- `PaperLib.SimpleGraph.maxTotalDeletionLoss`,
  `PaperLib.SimpleGraph.IsTree.rootedSubtreeCard`.

## Main results

- **Extremal bound function**: `PaperLib.SimpleGraph.maxTotalDeletionLoss_def`,
  `PaperLib.SimpleGraph.maxTotalDeletionLoss_even`,
  `PaperLib.SimpleGraph.maxTotalDeletionLoss_odd`,
  `PaperLib.SimpleGraph.maxTotalDeletionLoss_lt_sq`.
- **Rooted subtree orders**: `PaperLib.SimpleGraph.IsTree.rootedSubtreeCard_def`,
  `PaperLib.SimpleGraph.IsTree.sum_rootedSubtreeCard_le`,
  `PaperLib.SimpleGraph.IsTree.sum_rootedSubtreeCard_eq_iff`,
  `PaperLib.SimpleGraph.IsTree.sum_rootedSubtreeCard_eq_iff_degree_le_one`.
- **Centroid decomposition and extremal deletion bound**:
  `PaperLib.SimpleGraph.IsTree.exists_centroid_largestComponentOrder_le`,
  `PaperLib.SimpleGraph.IsTree.totalDeletionLoss_le`,
  `PaperLib.SimpleGraph.IsTree.totalDeletionLoss_eq_max_iff`,
  `PaperLib.SimpleGraph.Connected.totalDeletionLoss_le`,
  `PaperLib.SimpleGraph.Connected.totalDeletionLoss_eq_max_iff`,
  `PaperLib.SimpleGraph.Connected.totalDeletionLoss_eq_max_cases`.
- **Concrete families**: `PaperLib.SimpleGraph.vertexDeletionLoss_pathGraph`,
  `PaperLib.SimpleGraph.totalDeletionLoss_pathGraph`,
  `PaperLib.SimpleGraph.vertexDeletionLoss_starGraph_center`,
  `PaperLib.SimpleGraph.vertexDeletionLoss_starGraph_leaf`,
  `PaperLib.SimpleGraph.totalDeletionLoss_starGraph`,
  `PaperLib.SimpleGraph.vertexDeletionLoss_cycleGraph`,
  `PaperLib.SimpleGraph.totalDeletionLoss_cycleGraph`,
  `PaperLib.SimpleGraph.totalDeletionLoss_completeBipartiteGraph`.

## References

- C. Jordan, *Sur les assemblages de lignes*, J. Reine Angew. Math. 70 (1869), 185–190,
  DOI `10.1515/crll.1869.70.185`.
- R. E. Jamison, *On the average number of nodes in a subtree of a tree*, J. Combin. Theory Ser. B
  35 (1983), 207–223, DOI `10.1016/0095-8956(83)90049-7`.
- L. A. Székely and H. Wang, *On subtrees of trees*, Adv. in Appl. Math. 34 (2005), 138–155,
  DOI `10.1016/j.aam.2004.07.002`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- X. Li and Y. Mao, *Generalized Connectivity of Graphs*, Springer, 2016,
  DOI `10.1007/978-3-319-33828-6`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

private def pathGraphCongr {m n : ℕ} (h : m = n) : pathGraph m ≃g pathGraph n where
  toEquiv := (Fin.castOrderIso h).toEquiv
  map_rel_iff' := by subst h; simp

@[simp] private lemma pathGraphCongr_val {m n : ℕ} (h : m = n) (x : Fin m) :
    (pathGraphCongr h x).val = x.val := by subst h; rfl

private lemma largestComponentOrder_le_of_map {V α : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → α) (hf : ∀ u v : V, G.Adj u v → f u = f v) {k : ℕ}
    (hk : ∀ a : α, {u : V | f u = a}.ncard ≤ k) : G.largestComponentOrder ≤ k := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [largestComponentOrder_def]
    obtain ⟨v₀⟩ := hV
    refine csSup_le ⟨_, G.connectedComponentMk v₀, rfl⟩ ?_
    rintro m ⟨c, rfl⟩
    induction c using ConnectedComponent.ind with | h v =>
    have hsub : (G.connectedComponentMk v).supp ⊆ {u : V | f u = f v} := by
      intro u hu
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hu
      obtain ⟨p⟩ := hu
      rw [Set.mem_ofPred_eq]
      exact Walk.rec (motive := fun x y _ ↦ f x = f y) rfl
        (fun hadj _ ih ↦ (hf _ _ hadj).trans ih) p
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hk (f v))

private lemma two_le_induceMaxComponentCard_pair {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : S.Finite) {a b : V} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (hadj : G.Adj a b) :
    2 ≤ induceMaxComponentCard G S := by
  have hsub : ({a, b} : Set V) ⊆ S := by rintro x (rfl | rfl) <;> assumption
  have hconn : (G.induce ({a, b} : Set V)).Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨⟨a, by simp⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    rcases hy with rfl | rfl <;> [exact Reachable.rfl; exact Adj.reachable hadj]
  have heq : induceMaxComponentCard G ({a, b} : Set V) = 2 := by
    rw [induceMaxComponentCard_def, largestComponentOrder_eq_natCard_of_connected _ hconn,
      Nat.card_coe_set_eq, Set.ncard_pair hab]
  exact heq ▸ induceMaxComponentCard_mono_set hsub hS

/-! ### 1. Extremal Bound Function and Concrete Families -/

section ExtremalFamilies

/-- The sharp upper bound `(m + 1) ^ 2 / 4` on the total vertex-deletion loss of a connected
graph on `m ≥ 3` vertices. -/
def maxTotalDeletionLoss (m : ℕ) : ℕ := (m + 1) ^ 2 / 4

theorem maxTotalDeletionLoss_def (m : ℕ) : maxTotalDeletionLoss m = (m + 1) ^ 2 / 4 := by rfl

/-- Closed form for `maxTotalDeletionLoss` on even orders `2 * h`. -/
theorem maxTotalDeletionLoss_even (h : ℕ) : maxTotalDeletionLoss (2 * h) = h * (h + 1) := by
  rw [maxTotalDeletionLoss_def, show (2 * h + 1) ^ 2 = 4 * (h * (h + 1)) + 1 by ring,
    Nat.mul_add_div (by decide)]
  norm_num

/-- Closed form for `maxTotalDeletionLoss` on odd orders `2 * h + 1`. -/
theorem maxTotalDeletionLoss_odd (h : ℕ) : maxTotalDeletionLoss (2 * h + 1) = (h + 1) ^ 2 := by
  rw [maxTotalDeletionLoss_def, show (2 * h + 1 + 1) ^ 2 = 4 * (h + 1) ^ 2 by ring,
    Nat.mul_div_cancel_left _ (by decide)]

/-- For `m ≥ 2`, `maxTotalDeletionLoss m < m ^ 2`. -/
theorem maxTotalDeletionLoss_lt_sq {m : ℕ} (hm : 2 ≤ m) : maxTotalDeletionLoss m < m ^ 2 := by
  rw [maxTotalDeletionLoss_def, Nat.div_lt_iff_lt_mul (by decide)]; nlinarith

private lemma reachable_pathGraph_induce_of_le {m : ℕ} {S : Set (Fin m)}
    (hconv : ∀ ⦃a b c : Fin m⦄, a ∈ S → c ∈ S → a.val ≤ b.val → b.val ≤ c.val → b ∈ S)
    {x y : S} (hxy : x.1.val ≤ y.1.val) : ((pathGraph m).induce S).Reachable x y := by
  obtain ⟨a, ha⟩ := x; obtain ⟨b, hb⟩ := y; change a.val ≤ b.val at hxy
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b.val - a.val = k := ⟨_, rfl⟩
  revert hk
  induction k generalizing a ha hxy with
  | zero => intro hk; have heq : a = b := Fin.ext (by omega); subst heq; exact Reachable.rfl
  | succ k ih =>
    intro hk; have hlt : a.val + 1 < m := lt_of_le_of_lt (by omega) b.isLt
    let z : Fin m := ⟨a.val + 1, hlt⟩
    have hzS : z ∈ S := hconv ha hb (by simp [z]) (by simp [z]; omega)
    have hadj : ((pathGraph m).induce S).Adj ⟨a, ha⟩ ⟨z, hzS⟩ := by simp [pathGraph_adj, z]
    exact hadj.reachable.trans (ih z hzS (by simp [z]; omega) (by simp [z]; omega))

private lemma preconnected_pathGraph_induce_of_convex {m : ℕ} {S : Set (Fin m)}
    (hconv : ∀ ⦃a b c : Fin m⦄, a ∈ S → c ∈ S → a.val ≤ b.val → b.val ≤ c.val → b ∈ S) :
    ((pathGraph m).induce S).Preconnected := fun x y ↦ by
  rcases le_total x.1.val y.1.val with h | h
  · exact reachable_pathGraph_induce_of_le hconv h
  · exact (reachable_pathGraph_induce_of_le hconv h).symm

/-- The vertex-deletion component loss of vertex `i` in `pathGraph m` equals
`min (i.val + 1) (m - i.val)`. -/
theorem vertexDeletionLoss_pathGraph (m : ℕ) (i : Fin m) :
    vertexDeletionLoss (pathGraph m) i = min (i.val + 1) (m - i.val) := by
  classical
  let S : Set (Fin m) := ({i}ᶜ : Set (Fin m)); let L : Set (Fin m) := {j : Fin m | j.val < i.val}
  let R : Set (Fin m) := {j : Fin m | i.val < j.val}
  have hLcard : L.ncard = i.val := by
    have hL_eq : L = ↑((Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.val < i.val)) := by
      ext j; simp [L]
    rw [hL_eq, Set.ncard_coe_finset]
    calc ((Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.val < i.val)).card
        = (Finset.univ : Finset (Fin i.val)).card :=
          Finset.card_bij (fun (j : Fin m) hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin i.val))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun ⟨k, hk⟩ _ ↦ ⟨⟨k, lt_trans hk i.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
      _ = i.val := Finset.card_fin i.val
  have hRcard : R.ncard = m - 1 - i.val := by
    have hR_eq : R = ↑((Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ i.val < j.val)) := by
      ext j; simp [R]
    rw [hR_eq, Set.ncard_coe_finset]
    calc ((Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ i.val < j.val)).card
        = (Finset.univ : Finset (Fin (m - 1 - i.val))).card :=
          Finset.card_bij (fun (j : Fin m) hj ↦ (⟨j.val - (i.val + 1), by
            have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (m - 1 - i.val)))
            (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ h ↦ by
              have h₁ := (Finset.mem_filter.mp hj₁).2; have h₂ := (Finset.mem_filter.mp hj₂).2
              exact Fin.ext (by have := Fin.mk.inj h; omega))
            (fun ⟨k, hk⟩ _ ↦ ⟨⟨i.val + 1 + k, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
      _ = m - 1 - i.val := Finset.card_fin (m - 1 - i.val)
  have hmax_le : induceMaxComponentCard (pathGraph m) S ≤ max i.val (m - 1 - i.val) := by
    rw [induceMaxComponentCard_def]
    refine largestComponentOrder_le_of_map ((pathGraph m).induce S)
      (fun x : S ↦ decide (x.1.val < i.val)) (fun ⟨x, hx⟩ ⟨y, hy⟩ hadj ↦ by
        have hx' : x.val ≠ i.val := Fin.val_ne_of_ne hx
        have hy' : y.val ≠ i.val := Fin.val_ne_of_ne hy
        simp only [comap_adj, Function.Embedding.coe_subtype, pathGraph_adj] at hadj
        simp only [decide_eq_decide]; omega) (fun b ↦ ?_)
    cases b
    · have himg : Subtype.val '' {x : S | decide (x.1.val < i.val) = false} ⊆ R := by
        rintro x ⟨⟨x, hx⟩, hxb, rfl⟩
        simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_lt] at hxb
        exact Nat.lt_of_le_of_ne hxb (Fin.val_ne_of_ne hx).symm
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact ((Set.ncard_le_ncard himg (Set.toFinite _)).trans_eq hRcard).trans (le_max_right _ _)
    · have himg : Subtype.val '' {x : S | decide (x.1.val < i.val) = true} ⊆ L := by
        rintro x ⟨⟨x, _⟩, hxb, rfl⟩
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hxb; exact hxb
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact ((Set.ncard_le_ncard himg (Set.toFinite _)).trans_eq hLcard).trans (le_max_left _ _)
  have hsub_max : ∀ (A : Set (Fin m)), A ⊆ S →
      (∀ a b c : Fin m, a ∈ A → c ∈ A → a.val ≤ b.val → b.val ≤ c.val → b ∈ A) →
      A.ncard ≤ induceMaxComponentCard (pathGraph m) S := fun A hAS hconv ↦ by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hconn : ((pathGraph m).induce A).Connected :=
        { preconnected := preconnected_pathGraph_induce_of_convex hconv
          nonempty := hne.to_subtype }
      exact ((induceMaxComponentCard_eq_ncard_iff (Set.toFinite _) hne).mpr hconn) ▸
        induceMaxComponentCard_mono_set hAS (Set.toFinite _)
  have hL_le : i.val ≤ induceMaxComponentCard (pathGraph m) S := hLcard ▸ hsub_max L
    (fun j hj hji ↦ by rw [hji] at hj; exact Nat.lt_irrefl _ hj)
    (fun _ _ _ _ hc _ hbc ↦ lt_of_le_of_lt hbc hc)
  have hR_le : m - 1 - i.val ≤ induceMaxComponentCard (pathGraph m) S := hRcard ▸ hsub_max R
    (fun j hj hji ↦ by rw [hji] at hj; exact Nat.lt_irrefl _ hj)
    (fun _ _ _ ha _ hab _ ↦ lt_of_lt_of_le ha hab)
  rw [vertexDeletionLoss_def, le_antisymm hmax_le (max_le hL_le hR_le), Nat.card_fin]; omega

/-- The total vertex-deletion loss of `pathGraph m` achieves `maxTotalDeletionLoss m`. -/
theorem totalDeletionLoss_pathGraph (m : ℕ) :
    totalDeletionLoss (pathGraph m) = maxTotalDeletionLoss m := by
  rw [totalDeletionLoss_def]; simp_rw [vertexDeletionLoss_pathGraph]
  have htri (n : ℕ) : 2 * (∑ i : Fin n, (i.val + 1)) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith [ih]
  have hrev (h : ℕ) : (∑ j : Fin h, (h - j.val)) = ∑ i : Fin h, (i.val + 1) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rcases Nat.even_or_odd' m with ⟨h, rfl | rfl⟩
  · rw [maxTotalDeletionLoss_even, Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv
        (fun i : Fin (2 * h) ↦ min (i.val + 1) (2 * h - i.val))
        (fun i : Fin (h + h) ↦ min (i.val + 1) (2 * h - i.val)) (fun i ↦ by simp),
      Fin.sum_univ_add,
      Finset.sum_congr rfl (fun i _ ↦ by simp only [Fin.val_castAdd]; omega :
        ∀ i ∈ Finset.univ, min ((Fin.castAdd h i).val + 1) (2 * h - (Fin.castAdd h i).val) =
          i.val + 1),
      Finset.sum_congr rfl (fun j _ ↦ by simp only [Fin.val_natAdd]; omega :
        ∀ j ∈ Finset.univ, min ((Fin.natAdd h j).val + 1) (2 * h - (Fin.natAdd h j).val) =
          h - j.val),
      hrev, ← two_mul, htri h]
  · rw [maxTotalDeletionLoss_odd, Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv
        (fun i : Fin (2 * h + 1) ↦ min (i.val + 1) (2 * h + 1 - i.val))
        (fun i : Fin (h + (1 + h)) ↦ min (i.val + 1) (2 * h + 1 - i.val)) (fun i ↦ by simp),
      Fin.sum_univ_add, Fin.sum_univ_add]
    conv_lhs => arg 2; arg 1; rw [Fin.sum_univ_one]
    rw [Finset.sum_congr rfl (fun i _ ↦ by simp only [Fin.val_castAdd]; omega :
        ∀ i ∈ Finset.univ, min ((Fin.castAdd (1 + h) i).val + 1)
          (2 * h + 1 - (Fin.castAdd (1 + h) i).val) = i.val + 1),
      (by simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero, add_zero]; omega :
        min ((Fin.natAdd h (Fin.castAdd h (0 : Fin 1))).val + 1)
          (2 * h + 1 - (Fin.natAdd h (Fin.castAdd h (0 : Fin 1))).val) = h + 1),
      Finset.sum_congr rfl (fun j _ ↦ by simp only [Fin.val_natAdd]; omega :
        ∀ j ∈ Finset.univ, min ((Fin.natAdd h (Fin.natAdd 1 j)).val + 1)
          (2 * h + 1 - (Fin.natAdd h (Fin.natAdd 1 j)).val) = h - j.val),
      hrev]
    linarith [htri h]

/-- Deleting the center vertex `0` of `starGraph (0 : Fin m)` (`m ≥ 2`) leaves an edgeless graph
and gives deletion loss `m - 1`. -/
theorem vertexDeletionLoss_starGraph_center {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    vertexDeletionLoss (starGraph (0 : Fin m)) 0 = m - 1 := by
  have hbot : (starGraph (0 : Fin m)).induce ({(0 : Fin m)}ᶜ : Set (Fin m)) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩; have hu0 : u ≠ 0 := hu; have hv0 : v ≠ 0 := hv; simp [hu0, hv0]
  have hne : Nonempty ({(0 : Fin m)}ᶜ : Set (Fin m)) :=
    ⟨⟨⟨1, by omega⟩, fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)⟩⟩
  rw [vertexDeletionLoss_eq_sub_largestComponentOrder, hbot, largestComponentOrder_bot,
    Nat.card_fin]

/-- Deleting any non-center vertex `v ≠ 0` of `starGraph (0 : Fin m)` leaves a connected graph
and gives deletion loss `1`. -/
theorem vertexDeletionLoss_starGraph_leaf {m : ℕ} [NeZero m] {v : Fin m} (hv : v ≠ 0) :
    vertexDeletionLoss (starGraph (0 : Fin m)) v = 1 := by
  have hm : 2 ≤ m := by
    rcases m with _ | _ | m
    · exact v.elim0
    · exact absurd (Fin.ext (by omega) : v = 0) hv
    · omega
  rw [vertexDeletionLoss_eq_one_iff (by simp [hm]) (starGraph (0 : Fin m)) v]
  refine Connected.of_isUniversal (v := ⟨0, hv.symm⟩) fun ⟨u, hu⟩ hu0 ↦ ?_
  have hu0' : (0 : Fin m) ≠ u := fun h ↦ hu0 (Subtype.ext h)
  simp [starGraph_adj, hu0']

/-- The total vertex-deletion loss of `starGraph (0 : Fin m)` (`m ≥ 3`) equals `2 * m - 2`. -/
theorem totalDeletionLoss_starGraph {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    totalDeletionLoss (starGraph (0 : Fin m)) = 2 * m - 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [totalDeletionLoss_def, Fin.sum_univ_succ, vertexDeletionLoss_starGraph_center (by omega)]
  have hleaf : ∀ i : Fin k, vertexDeletionLoss (starGraph (0 : Fin (k + 1))) i.succ = 1 :=
    fun i ↦ vertexDeletionLoss_starGraph_leaf (Fin.succ_ne_zero i)
  simp [hleaf]; omega

/-- Deleting any vertex `v` of `cycleGraph m` (`m ≥ 3`) leaves a connected graph and gives deletion
loss `1`. -/
theorem vertexDeletionLoss_cycleGraph {m : ℕ} (hm : 3 ≤ m) (v : Fin m) :
    vertexDeletionLoss (cycleGraph m) v = 1 := by
  rw [vertexDeletionLoss_eq_one_iff (by simp; omega) (cycleGraph m) v]
  have hm1 : m - 1 ≠ 0 := by omega
  let step : Fin m → Fin m := fun x ↦ ⟨(x.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hadj_step : ∀ x : Fin m, (cycleGraph m).Adj x (step x) := fun x ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    rw [show step x = x + 1 from Fin.ext (by simp [step, Fin.val_add])]
    exact TauCeti.cycleGraph_adj_add_one (by omega) x
  let f : pathGraph (m - 1) →g (cycleGraph m).induce ({v}ᶜ : Set (Fin m)) :=
    { toFun k := ⟨⟨(v.val + k.val + 1) % m, Nat.mod_lt _ (by omega)⟩, fun h ↦ by
        have h1 := congrArg Fin.val h; simp only at h1
        have hk : k.val < m - 1 := k.isLt; have hv : v.val < m := v.isLt
        rcases lt_or_ge (v.val + k.val + 1) m with hltm | hgem
        · rw [Nat.mod_eq_of_lt hltm] at h1; omega
        · rw [Nat.mod_eq_sub_mod hgem, Nat.mod_eq_of_lt (by omega)] at h1; omega⟩
      map_rel' {a b} hadj := by
        simp only [comap_adj, Function.Embedding.coe_subtype]; rw [pathGraph_adj] at hadj
        have hconn (x y : Fin (m - 1)) (hxy : x.val + 1 = y.val) :
            step ⟨(v.val + x.val + 1) % m, Nat.mod_lt _ (by omega)⟩ =
              ⟨(v.val + y.val + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by simp only [step, Nat.mod_add_mod, ← hxy]; ring_nf)
        rcases hadj with h | h <;> [rw [← hconn a b h]; rw [← hconn b a h]] <;>
          [exact hadj_step _; exact (hadj_step _).symm] }
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    have hvw : v.val ≠ w.val := fun h ↦ hw (Fin.ext h.symm)
    have hv_lt : v.val < m := v.isLt; have hw_lt : w.val < m := w.isLt
    rcases lt_or_gt_of_ne hvw with hvw_lt | hvw_gt
    · refine ⟨⟨w.val - (v.val + 1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      change (v.val + (w.val - (v.val + 1)) + 1) % m = w.val
      rw [show v.val + (w.val - (v.val + 1)) + 1 = w.val by omega, Nat.mod_eq_of_lt hw_lt]
    · refine ⟨⟨w.val + m - (v.val + 1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      change (v.val + (w.val + m - (v.val + 1)) + 1) % m = w.val
      rw [show v.val + (w.val + m - (v.val + 1)) + 1 = w.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hw_lt]
  exact { preconnected := (connected_pathGraph.mpr hm1).preconnected.map f hsurj
          nonempty := ⟨f ⟨0, by omega⟩⟩ }

/-- The total vertex-deletion loss of `cycleGraph m` (`m ≥ 3`) equals `m`. -/
theorem totalDeletionLoss_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    totalDeletionLoss (cycleGraph m) = m := by
  rw [totalDeletionLoss_def]; simp [vertexDeletionLoss_cycleGraph hm]

/-- The total vertex-deletion loss of `completeBipartiteGraph (Fin s) (Fin t)` (`s ≥ 2`, `t ≥ 2`)
equals `s + t`. -/
theorem totalDeletionLoss_completeBipartiteGraph {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    totalDeletionLoss (completeBipartiteGraph (Fin s) (Fin t)) = s + t := by
  have hcard : 2 ≤ Fintype.card (Fin s ⊕ Fin t) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  rw [← show Fintype.card (Fin s ⊕ Fin t) = s + t by simp, totalDeletionLoss_eq_card_iff hcard]
  let K := completeBipartiteGraph (Fin s) (Fin t)
  have hconn_of_pair : ∀ (v : Fin s ⊕ Fin t) (a b : ({v}ᶜ : Set (Fin s ⊕ Fin t))),
      K.Adj a.1 b.1 → (∀ x : ({v}ᶜ : Set (Fin s ⊕ Fin t)), K.Adj a.1 x.1 ∨ K.Adj x.1 b.1) →
      (K.induce ({v}ᶜ : Set (Fin s ⊕ Fin t))).Connected := fun v a b hab hcover ↦ by
    rw [connected_iff_exists_forall_reachable]; refine ⟨a, fun x ↦ ?_⟩
    rcases hcover x with hax | hxb
    · exact Adj.reachable (hax : (K.induce ({v}ᶜ : Set (Fin s ⊕ Fin t))).Adj a x)
    · have hab' : (K.induce ({v}ᶜ : Set (Fin s ⊕ Fin t))).Adj a b := hab
      have hxb' : (K.induce ({v}ᶜ : Set (Fin s ⊕ Fin t))).Adj x b := hxb
      exact hab'.reachable.trans hxb'.reachable.symm
  have hex_ne : ∀ (n : ℕ), 2 ≤ n → ∀ x₀ : Fin n, ∃ x₁ : Fin n, x₁ ≠ x₀ := fun n hn x₀ ↦
    if h : x₀ = ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ then
      ⟨⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩, by subst h; simp [Fin.ext_iff]⟩
    else ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩, fun heq ↦ h heq.symm⟩
  intro v; change (K.induce ({v}ᶜ : Set (Fin s ⊕ Fin t))).Connected
  rcases v with i₀ | j₀
  · obtain ⟨i₁, hi₁⟩ := hex_ne s hs i₀
    refine hconn_of_pair (Sum.inl i₀) ⟨Sum.inl i₁, fun h ↦ hi₁ (Sum.inl.inj h)⟩
      ⟨Sum.inr ⟨0, by omega⟩, fun h ↦ by simp at h⟩ (by simp [K]) fun ⟨x, _⟩ ↦ ?_
    rcases x with i | j <;> [exact Or.inr (by simp [K]); exact Or.inl (by simp [K])]
  · obtain ⟨j₁, hj₁⟩ := hex_ne t ht j₀
    refine hconn_of_pair (Sum.inr j₀) ⟨Sum.inr j₁, fun h ↦ hj₁ (Sum.inr.inj h)⟩
      ⟨Sum.inl ⟨0, by omega⟩, fun h ↦ by simp at h⟩ (by simp [K]) fun ⟨x, _⟩ ↦ ?_
    rcases x with i | j <;> [exact Or.inl (by simp [K]); exact Or.inr (by simp [K])]

private theorem totalDeletionLoss_pathGraph_eight : totalDeletionLoss (pathGraph 8) = 20 := by
  rw [totalDeletionLoss_pathGraph 8, maxTotalDeletionLoss_def]; norm_num

private theorem totalDeletionLoss_cycleGraph_eight : totalDeletionLoss (cycleGraph 8) = 8 :=
  totalDeletionLoss_cycleGraph (by decide)

private theorem totalDeletionLoss_pathGraph_five : totalDeletionLoss (pathGraph 5) = 9 := by
  rw [totalDeletionLoss_pathGraph 5, maxTotalDeletionLoss_def]; norm_num

private theorem totalDeletionLoss_cycleGraph_five : totalDeletionLoss (cycleGraph 5) = 5 :=
  totalDeletionLoss_cycleGraph (by decide)

end ExtremalFamilies

/-! ### 2. Rooted Tree Descendant Sets and Subtree Size Sum Bound -/

section RootedSubtree

/-- The number of vertices in the subtree of `(T, r)` rooted at `v` (the cardinality of
`hT.sector r v`). -/
noncomputable def IsTree.rootedSubtreeCard {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) : ℕ :=
  (hT.sector r v).ncard

theorem IsTree.rootedSubtreeCard_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    IsTree.rootedSubtreeCard hT r v = (hT.sector r v).ncard := by rfl

private lemma sum_rootedSubtreeCard_eq_sum_dist {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∑ v : V, IsTree.rootedSubtreeCard hT r v = ∑ w : V, (T.dist r w + 1) := by
  classical
  have h1 : ∑ v : V, IsTree.rootedSubtreeCard hT r v =
      Fintype.card (Σ v : V, hT.sector r v) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [IsTree.rootedSubtreeCard_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h2 : Fintype.card (Σ v : V, hT.sector r v) =
      Fintype.card (Σ w : V, {v : V // hT.IsAncestor r v w}) :=
    Fintype.card_congr (hT.sigmaSectorEquivSigmaAncestor r)
  have h3 : Fintype.card (Σ w : V, {v : V // hT.IsAncestor r v w}) =
      ∑ w : V, (T.dist r w + 1) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcard : Fintype.card {v : V // hT.IsAncestor r v w} =
        (hT.ancestorFinset r w).card := by
      have heqv : {v : V // hT.IsAncestor r v w} ≃ ↥(hT.ancestorFinset r w) :=
        { toFun v := ⟨v.1, hT.mem_ancestorFinset_iff.mpr v.2⟩
          invFun v := ⟨v.1, hT.mem_ancestorFinset_iff.mp v.2⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      exact (Fintype.card_congr heqv).trans (Fintype.card_coe (hT.ancestorFinset r w))
    rw [hcard, hT.card_ancestorFinset r w, vertexLength_def]
  exact h1.trans (h2.trans h3)

private lemma exists_dist_eq_of_le {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r w : V)
    {k : ℕ} (hk : k ≤ T.dist r w) : ∃ z : V, T.dist r z = k := by
  classical
  let p := hT.uniquePath r w
  have hlen : p.length = T.dist r w := hT.uniquePath_length_eq_dist r w
  refine ⟨p.getVert k, ?_⟩
  have hsub := length_eq_dist_of_subwalk hlen (p.isSubwalk_takeUntil (p.getVert_mem_support k))
  rw [← hsub, Walk.length_takeUntil]
  have hlt : k < p.support.length := by rw [Walk.length_support]; omega
  rw [← p.support_getElem_eq_getVert hlt]
  exact (hT.uniquePath_isPath r w).support_nodup.idxOf_getElem k hlt

private lemma dist_layers_summary {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) : let n := Fintype.card V
    let k := (Finset.univ.image (T.dist r)).card
    (1 ≤ k ∧ k ≤ n) ∧ (∀ w : V, T.dist r w < k) ∧
    (∃ wOf : Fin k → V, Function.Injective wOf ∧ ∀ j : Fin k, T.dist r (wOf j) = j.val) := by
  classical
  intro n k; let S : Finset ℕ := Finset.univ.image (T.dist r)
  have hk_pos : 1 ≤ k :=
    Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, T.dist_self⟩⟩
  have hk_le_n : k ≤ n := Finset.card_image_le.trans_eq Finset.card_univ
  have hlt_S : ∀ d ∈ S, d < k := fun d hd ↦ by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hd
    have hcard : (Finset.range (T.dist r w + 1)).card ≤ k := Finset.card_le_card fun j hj ↦ by
      obtain ⟨z, hz⟩ := exists_dist_eq_of_le hT r w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩
    rw [Finset.card_range] at hcard; exact Nat.lt_of_succ_le hcard
  have hw_lt : ∀ w : V, T.dist r w < k :=
    fun w ↦ hlt_S (T.dist r w) (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have hS_eq : S = Finset.range k :=
    Finset.eq_of_subset_of_card_le (fun d hd ↦ Finset.mem_range.mpr (hlt_S d hd))
      (by rw [Finset.card_range])
  have hex : ∀ j : Fin k, ∃ w : V, T.dist r w = j.val := fun j ↦ by
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (hS_eq ▸ Finset.mem_range.mpr j.isLt)
    exact ⟨w, hw⟩
  refine ⟨⟨hk_pos, hk_le_n⟩, hw_lt, fun j ↦ (hex j).choose, ?_, fun j ↦ (hex j).choose_spec⟩
  intro j₁ j₂ h; exact Fin.ext ((hex j₁).choose_spec.symm.trans
    ((congrArg (T.dist r) h).trans (hex j₂).choose_spec))

private lemma sum_dist_add_one_le_and_eq_iff {V : Type*} [Fintype V] {T : SimpleGraph V} (hT :
    T.IsTree) (r : V) : (∑ w : V, (T.dist r w + 1) ≤ Fintype.card V * (Fintype.card V + 1) / 2) ∧ (∑
    w : V, (T.dist r w + 1) = Fintype.card V * (Fintype.card V + 1) / 2 ↔
    (Finset.univ.image (T.dist r)).card = Fintype.card V) := by
  classical
  let n := Fintype.card V; let k := (Finset.univ.image (T.dist r)).card
  obtain ⟨⟨hk_pos, hk_le_n⟩, hw_lt, wOf, hwOf_inj, hwOf_dist⟩ := dist_layers_summary hT r
  let A : Finset V := Finset.univ.image wOf
  have hAcard : A.card = k :=
    (Finset.card_image_of_injective Finset.univ hwOf_inj).trans (Fintype.card_fin k)
  have hAc_card : (Aᶜ).card = n - k := by rw [Finset.card_compl, hAcard]
  have hsumA : ∑ w ∈ A, T.dist r w = ∑ j ∈ Finset.range k, j := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hwOf_inj h)]; simp_rw [hwOf_dist]
    rw [← Fin.sum_univ_eq_sum_range]
  have hsumAc : ∑ w ∈ Aᶜ, T.dist r w ≤ (n - k) * (k - 1) := by
    simpa [hAc_card] using Finset.sum_le_sum (s := Aᶜ) (f := T.dist r) (g := fun _ ↦ k - 1)
      (fun w _ ↦ Nat.le_sub_one_of_lt (hw_lt w))
  have hsumIco : (n - k) * k ≤ ∑ j ∈ Finset.Ico k n, j := by
    simpa [Nat.card_Ico] using Finset.sum_le_sum (s := Finset.Ico k n) (f := fun _ ↦ k) (g := id)
      (fun j hj ↦ (Finset.mem_Ico.mp hj).1)
  have hsplit_V : ∑ w : V, T.dist r w = (∑ w ∈ A, T.dist r w) + ∑ w ∈ Aᶜ, T.dist r w :=
    (Finset.sum_add_sum_compl A (T.dist r)).symm
  have hsplit_N : ∑ j ∈ Finset.range n, j =
      (∑ j ∈ Finset.range k, j) + ∑ j ∈ Finset.Ico k n, j := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 k n),
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k) hk_le_n]
  have hmul_le : (n - k) * (k - 1) ≤ (n - k) * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)
  have hdist_le : ∑ w : V, T.dist r w ≤ ∑ j ∈ Finset.range n, j := by omega
  have hrange_sum : (∑ j ∈ Finset.range n, j) + n = n * (n + 1) / 2 := by
    have htri : 2 * ((∑ j ∈ Finset.range n, j) + n) = n * (n + 1) := by
      induction n with | zero => simp | succ m ihm => rw [Finset.sum_range_succ]; linarith
    exact (Nat.mul_div_cancel_left _ (by decide) :
      2 * ((∑ j ∈ Finset.range n, j) + n) / 2 = _).symm.trans (congrArg (· / 2) htri)
  have hadd_n : ∑ w : V, (T.dist r w + 1) = (∑ w : V, T.dist r w) + n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hle_sum : ∑ w : V, (T.dist r w + 1) ≤ (∑ j ∈ Finset.range n, j) + n := by
    rw [hadd_n]; exact Nat.add_le_add_right hdist_le n
  have hiff_n : (∑ w : V, T.dist r w) + n = (∑ j ∈ Finset.range n, j) + n ↔ k = n := by
    refine ⟨fun heq ↦ ?_, fun hkeq ↦ ?_⟩
    · by_contra hkne; have hlt_kn : k < n := Nat.lt_of_le_of_ne hk_le_n hkne
      have hmul_lt : (n - k) * (k - 1) < (n - k) * k :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hstrict_sum : ∑ w : V, T.dist r w < ∑ j ∈ Finset.range n, j :=
        calc ∑ w : V, T.dist r w
            = (∑ w ∈ A, T.dist r w) + ∑ w ∈ Aᶜ, T.dist r w := hsplit_V
          _ ≤ (∑ j ∈ Finset.range k, j) + (n - k) * (k - 1) := Nat.add_le_add hsumA.le hsumAc
          _ < (∑ j ∈ Finset.range k, j) + (n - k) * k := Nat.add_lt_add_left hmul_lt _
          _ ≤ (∑ j ∈ Finset.range k, j) + ∑ j ∈ Finset.Ico k n, j := Nat.add_le_add_left hsumIco _
          _ = ∑ j ∈ Finset.range n, j := hsplit_N.symm
      omega
    · have hnk : n - k = 0 := by omega
      rw [hnk, zero_mul, Nat.le_zero] at hsumAc
      rw [show Finset.Ico k n = ∅ from Finset.Ico_eq_empty (by omega), Finset.sum_empty] at hsplit_N
      omega
  rw [← hadd_n, hrange_sum] at hiff_n; exact ⟨hrange_sum ▸ hle_sum, hiff_n⟩

/-- The sum of rooted subtree orders over all vertices of a finite tree on `n` vertices is at most
`n * (n + 1) / 2`. -/
theorem IsTree.sum_rootedSubtreeCard_le {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) :
    ∑ v : V, IsTree.rootedSubtreeCard hT r v ≤ Fintype.card V * (Fintype.card V + 1) / 2 := by
  rw [sum_rootedSubtreeCard_eq_sum_dist]; exact (sum_dist_add_one_le_and_eq_iff hT r).1

private lemma dist_eq_val_of_pathGraph {n : ℕ} (i : Fin n) :
    (pathGraph n).dist ⟨0, Nat.zero_lt_of_lt i.isLt⟩ i = i.val := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, i.val = k := ⟨_, rfl⟩
  induction k generalizing i with
  | zero => rw [show i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ from Fin.ext hk, dist_self]
  | succ k ih =>
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    let prev : Fin n := ⟨k, by omega⟩
    have hprev : (pathGraph n).dist ⟨0, hn⟩ prev = k := ih prev rfl
    have hadj : (pathGraph n).Adj prev i := by simp [pathGraph_adj, prev, hk]
    have htri := (connected_pathGraph.mpr (by omega : n ≠ 0)).dist_triangle
      (u := ⟨0, hn⟩) (v := prev) (w := i)
    rw [hprev, dist_eq_one_iff_adj.mpr hadj] at htri
    obtain ⟨p, hp⟩ := (connected_pathGraph.mpr (by omega : n ≠ 0)).exists_walk_length_eq_dist
      ⟨0, hn⟩ i
    rw [← hp]
    obtain ⟨p₁, p₂, hp_eq⟩ := p.mem_support_iff_exists_append.mp
      (Walk.mem_support_hasse_of_ge_of_le (α := Fin n) p (by simp [Fin.le_def])
        (by simp [Fin.le_def, prev, hk] : prev ≤ i))
    have hlen1 : k ≤ p₁.length := hprev ▸ dist_le p₁
    have hlen2 : 1 ≤ p₂.length := Walk.not_nil_iff_lt_length.mp
      (fun h ↦ (fun heq ↦ by have hv := congrArg Fin.val heq; simp [prev, hk] at hv) h.eq)
    have hplen : p.length = p₁.length + p₂.length := by rw [← Walk.length_append p₁ p₂, ← hp_eq]
    omega

/-- Equality in `sum_rootedSubtreeCard_le` holds if and only if `(T, r)` is isomorphic to
`pathGraph (Fintype.card V)` sending the root `r` to `0`. -/
theorem IsTree.sum_rootedSubtreeCard_eq_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    (∑ v : V, IsTree.rootedSubtreeCard hT r v = Fintype.card V * (Fintype.card V + 1) / 2) ↔
      ∃ e : T ≃g pathGraph (Fintype.card V),
        e r = ⟨0, Fintype.card_pos_iff.mpr hT.connected.nonempty⟩ := by
  classical
  let n := Fintype.card V
  constructor
  · intro hsum; rw [sum_rootedSubtreeCard_eq_sum_dist] at hsum
    have hcard_eq : (Finset.univ.image (T.dist r)).card = n :=
      (sum_dist_add_one_le_and_eq_iff hT r).2.mp hsum
    obtain ⟨_, _, wOf, hwOf_inj, hwOf_dist⟩ := dist_layers_summary hT r
    let wOf' : Fin n → V := fun j ↦ wOf ⟨j.val, by omega⟩
    have hwOf'_bij : Function.Bijective wOf' :=
      (Fintype.bijective_iff_injective_and_card wOf').mpr
        ⟨fun _ _ h ↦ Fin.ext (Fin.mk.inj (hwOf_inj h)), Fintype.card_fin n⟩
    let eEquiv : V ≃ Fin n := (Equiv.ofBijective wOf' hwOf'_bij).symm
    have he_dist : ∀ w : V, (eEquiv w).val = T.dist r w := fun w ↦ by
      have hsymm : wOf' (eEquiv w) = w := (Equiv.ofBijective wOf' hwOf'_bij).apply_symm_apply w
      have h1 : T.dist r (wOf' (eEquiv w)) = (eEquiv w).val := hwOf_dist ⟨(eEquiv w).val, _⟩
      rw [← h1, hsymm]
    have hadj_iff : ∀ x y : V, T.Adj x y ↔ (pathGraph n).Adj (eEquiv x) (eEquiv y) := by
      intro x y; constructor
      · intro hadj; rw [pathGraph_adj]
        let px := hT.uniquePath r x
        by_cases hy : y ∈ px.support
        · have hlen := congrArg Walk.length (hT.isAcyclic.path_concat
            (hT.uniquePath_isPath r y) (hT.uniquePath_isPath r x) hadj.symm hy)
          rw [Walk.length_concat, hT.uniquePath_length_eq_dist,
            hT.uniquePath_length_eq_dist] at hlen
          rw [he_dist x, he_dist y]; exact Or.inr hlen.symm
        · have hlen := congrArg Walk.length
            ((hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath r x).concat hy hadj)).symm)
          rw [Walk.length_concat, hT.uniquePath_length_eq_dist,
            hT.uniquePath_length_eq_dist] at hlen
          rw [he_dist x, he_dist y]; exact Or.inl hlen.symm
      · intro hadj; rw [pathGraph_adj] at hadj
        have hstep : ∀ a b : V, (eEquiv a).val + 1 = (eEquiv b).val → T.Adj a b := fun a b hab ↦ by
          rw [he_dist a, he_dist b] at hab; let pb := hT.uniquePath r b
          have hpb_len : pb.length = T.dist r a + 1 := by rw [hT.uniquePath_length_eq_dist, hab]
          have hpb_nil : ¬pb.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
          let z := pb.penultimate; have hadj_zb : T.Adj z b := pb.adj_penultimate hpb_nil
          have hlen_drop : pb.dropLast.length = T.dist r z := by
            rw [hT.uniquePath_eq_of_isPath (hT.uniquePath_isPath r b).dropLast,
              hT.uniquePath_length_eq_dist]
          have hlen_concat := congrArg Walk.length (pb.concat_dropLast hadj_zb).symm
          rw [Walk.length_concat, hlen_drop, hpb_len] at hlen_concat
          have hza : z = a := eEquiv.injective (Fin.ext (by rw [he_dist z, he_dist a]; omega))
          exact hza ▸ hadj_zb
        rcases hadj with h | h <;> [exact hstep x y h; exact (hstep y x h).symm]
    refine ⟨{ toEquiv := eEquiv, map_rel_iff' := (hadj_iff _ _).symm }, Fin.ext ?_⟩
    change (eEquiv r).val = 0; rw [he_dist r, T.dist_self]
  · rintro ⟨e, hr0⟩; rw [sum_rootedSubtreeCard_eq_sum_dist]
    have hdist_eq : ∀ w : V, T.dist r w = (e w).val := fun w ↦ by
      rw [← e.dist_eq r w, hr0]; exact dist_eq_val_of_pathGraph (e w)
    simp_rw [hdist_eq]
    rw [Fintype.sum_equiv e.toEquiv (fun x ↦ (e x).val + 1) (fun i : Fin n ↦ i.val + 1)
      (fun _ ↦ rfl)]
    have htri : 2 * (∑ i : Fin n, (i.val + 1)) = n * (n + 1) := by
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith [ihm]
    exact (Nat.mul_div_cancel_left _ (by decide) :
      2 * (∑ i : Fin n, (i.val + 1)) / 2 = _).symm.trans (congrArg (· / 2) htri)

/-- Equality in `sum_rootedSubtreeCard_le` holds if and only if `T` is isomorphic to
`pathGraph (Fintype.card V)` and `T.degree r ≤ 1`. -/
theorem IsTree.sum_rootedSubtreeCard_eq_iff_degree_le_one {V : Type*} {T : SimpleGraph V}
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    (∑ v : V, IsTree.rootedSubtreeCard hT r v = Fintype.card V * (Fintype.card V + 1) / 2) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) ∧ T.degree r ≤ 1 := by
  classical
  have hnpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rw [IsTree.sum_rootedSubtreeCard_eq_iff hT r]
  constructor
  · rintro ⟨e, hr0⟩; refine ⟨⟨e⟩, ?_⟩
    rw [← e.degree_eq r, hr0, ← card_neighborFinset_eq_degree]
    have hsub : (pathGraph (Fintype.card V)).neighborFinset ⟨0, hnpos⟩ ⊆
        (Finset.univ : Finset (Fin (Fintype.card V))).filter (fun j ↦ j.val = 1) := fun j hj ↦ by
      rw [mem_neighborFinset, pathGraph_adj] at hj
      change (0 : ℕ) + 1 = j.val ∨ j.val + 1 = 0 at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcard1 :
        ((Finset.univ : Finset (Fin (Fintype.card V))).filter (fun j ↦ j.val = 1)).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (ha.trans hb.symm)
    exact (Finset.card_le_card hsub).trans hcard1
  · rintro ⟨⟨e⟩, hdeg⟩
    let i := e r
    by_cases hi0 : i.val = 0
    · exact ⟨e, Fin.ext hi0⟩
    · have hi_last : i.val + 1 = Fintype.card V := by
        by_contra hne; have hi_lt := i.isLt; have hlt : i.val + 1 < Fintype.card V := by omega
        have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
        let a : Fin (Fintype.card V) := ⟨i.val - 1, by omega⟩
        let b : Fin (Fintype.card V) := ⟨i.val + 1, hlt⟩
        have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; simp [a, b] at hv
        have ha : a ∈ (pathGraph (Fintype.card V)).neighborFinset i := by
          rw [mem_neighborFinset, pathGraph_adj]; exact Or.inr (by simp [a]; omega)
        have hb : b ∈ (pathGraph (Fintype.card V)).neighborFinset i := by
          rw [mem_neighborFinset, pathGraph_adj]; exact Or.inl (by simp [b])
        have h2 : 2 ≤ (pathGraph (Fintype.card V)).degree i := by
          rw [← card_neighborFinset_eq_degree]; exact Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
        have hdeg_r : (pathGraph (Fintype.card V)).degree i = T.degree r := e.degree_eq r
        omega
      refine ⟨e.trans (TauCeti.pathGraphRevIso (Fintype.card V)), Fin.ext ?_⟩
      simp only [RelIso.trans_apply, TauCeti.pathGraphRevIso_apply, Fin.val_rev]
      change Fintype.card V - (i.val + 1) = 0; omega

end RootedSubtree

/-! ### 3. Centroid Decomposition and Sharp Aggregate Deletion-Loss Bound -/

section CentroidAndBound

/-- Every finite tree `T` possesses a centroid vertex `r` whose deletion leaves every connected
component of order at most `Nat.card V / 2`. -/
theorem IsTree.exists_centroid_largestComponentOrder_le {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ r : V, (T.induce ({r}ᶜ : Set V)).largestComponentOrder ≤ Nat.card V / 2 := by
  have := Fintype.ofFinite V
  obtain ⟨r, hr⟩ := hT.exists_centroid_branch_le_half
  refine ⟨r, ?_⟩
  rw [Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty ({r}ᶜ : Set V) with _ | ⟨⟨v₀, hv₀⟩⟩
  · simp
  · rw [largestComponentOrder_def]
    refine csSup_le ⟨_, (T.induce ({r}ᶜ : Set V)).connectedComponentMk ⟨v₀, hv₀⟩, rfl⟩ ?_
    rintro m ⟨c, rfl⟩
    exact hr c

private lemma notMem_sector_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v x y : V} (hadj : T.Adj x y) (hx : x ∉ hT.sector r v) (hyv : y ≠ v) :
    y ∉ hT.sector r v := by
  intro hy
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hxy | hyx
  · have hpar : hT.treeParent r y = x := hT.isAncestor_treeParent_of_isChild hxy
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxy.ne_root).mp hy with rfl | hanc
    · exact hyv rfl
    · exact hx (hpar ▸ hanc)
  · exact hx (hT.isAncestor_trans hy hyx.isAncestor)

private lemma vertexDeletionLoss_eq_rootedSubtreeCard_of_ne {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {r v : V} (hvr : v ≠ r)
    (hle : 2 * IsTree.rootedSubtreeCard hT r v ≤ Nat.card V) :
    vertexDeletionLoss T v = IsTree.rootedSubtreeCard hT r v := by
  classical
  let S := hT.sector r v
  have hrS : r ∈ Sᶜ := fun hr ↦ hvr (hT.isAncestor_root_iff.mp hr)
  have hcompl_conn : (T.induce Sᶜ).Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨⟨r, hrS⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    exact ((hT.uniquePath r w).induce Sᶜ fun z hz hzS ↦
      hw (hT.isAncestor_trans hzS hz)).reachable
  have hcompl_card : Sᶜ.ncard = Nat.card V - IsTree.rootedSubtreeCard hT r v := by
    rw [Set.ncard_compl _ (Set.toFinite _), IsTree.rootedSubtreeCard_def]
  have hge :
      Nat.card V - IsTree.rootedSubtreeCard hT r v ≤ induceMaxComponentCard T ({v}ᶜ : Set V) :=
    hcompl_card ▸
      ((induceMaxComponentCard_eq_ncard_iff (Set.toFinite _) ⟨r, hrS⟩).mpr hcompl_conn) ▸
      induceMaxComponentCard_mono_set (fun w hw hwv ↦ hw (hwv ▸ hT.self_mem_sector r v))
        (Set.toFinite _)
  have hle_max :
      induceMaxComponentCard T ({v}ᶜ : Set V) ≤ Nat.card V - IsTree.rootedSubtreeCard hT r v := by
    let g : ({v}ᶜ : Set V) → Bool := fun x ↦ decide (x.1 ∈ S)
    rw [induceMaxComponentCard_def]
    refine largestComponentOrder_le_of_map (T.induce ({v}ᶜ : Set V)) g ?_ ?_
    · rintro ⟨x, hxv⟩ ⟨y, hyv⟩ hadj; rw [comap_adj, Function.Embedding.coe_subtype] at hadj
      have hx' : x ≠ v := hxv; have hy' : y ≠ v := hyv; simp only [g, decide_eq_decide]
      exact ⟨fun hx ↦ by_contra fun hy ↦ notMem_sector_of_adj hT hadj.symm hy hx' hx,
        fun hy ↦ by_contra fun hx ↦ notMem_sector_of_adj hT hadj hx hy' hy⟩
    · intro b; cases b
      · have himg : Subtype.val '' {x : ({v}ᶜ : Set V) | g x = false} ⊆ Sᶜ := by
          rintro w ⟨⟨x, _⟩, hxg, rfl⟩; simpa [g] using hxg
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans_eq hcompl_card
      · have himg : Subtype.val '' {x : ({v}ᶜ : Set V) | g x = true} ⊆ S \ {v} := by
          rintro w ⟨⟨x, hxv⟩, hxg, rfl⟩
          simp only [Set.mem_ofPred_eq, g, decide_eq_true_eq] at hxg; exact ⟨hxg, hxv⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        have hcard_le := (Set.ncard_le_ncard himg (Set.toFinite _)).trans_eq (by
          rw [Set.ncard_sdiff_singleton_of_mem (hT.self_mem_sector r v),
            IsTree.rootedSubtreeCard_def] :
              (S \ {v}).ncard = IsTree.rootedSubtreeCard hT r v - 1)
        omega
  have hle' : IsTree.rootedSubtreeCard hT r v ≤ Nat.card V := by omega
  rw [vertexDeletionLoss_def, le_antisymm hle_max hge, Nat.sub_sub_self hle']

private noncomputable def branchRoot {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (C : (T.induce ({r}ᶜ : Set V)).ConnectedComponent) : C.supp :=
  let uSub := (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT r).symm C
  ⟨⟨uSub.1, Set.mem_compl_singleton_iff.mpr (T.ne_of_adj uSub.2).symm⟩, by
    have happly := (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT r).apply_symm_apply C
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply] at happly
    exact (ConnectedComponent.mem_supp_iff C _).mpr happly⟩

private lemma adj_root_branchRoot {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (C : (T.induce ({r}ᶜ : Set V)).ConnectedComponent) : T.Adj r (branchRoot hT r C).1.1 :=
  ((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT r).symm C).2

private lemma eq_branchRoot_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (C : (T.induce ({r}ᶜ : Set V)).ConnectedComponent) (y : C.supp) (hry : T.Adj r y.1.1) :
    y = branchRoot hT r C := by
  let eqv := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT r
  have hy_eq : eqv ⟨y.1.1, hry⟩ = eqv (eqv.symm C) := by
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply, eqv.apply_symm_apply C]
    exact (ConnectedComponent.mem_supp_iff C y.1).mp y.2
  exact Subtype.ext (Subtype.ext (congrArg (fun z : T.neighborSet r ↦ z.1) (eqv.injective hy_eq)))

private lemma mem_branch_supp_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (C : (T.induce ({r}ᶜ : Set V)).ConnectedComponent) (w : ({r}ᶜ : Set V)) :
    w ∈ C.supp ↔ w.1 ∈ hT.sector r (branchRoot hT r C).1.1 := by
  let eqv := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT r
  let uSub := eqv.symm C
  have hC_eq : eqv uSub = C := eqv.apply_symm_apply C
  have himg : Subtype.val '' C.supp = hT.sector r (branchRoot hT r C).1.1 := by
    rw [← hC_eq, hT.image_val_supp_neighborSetEquivConnectedComponentCompl r uSub,
      hT.bridgeReachSet_eq_sector uSub.2]
    exact congrArg (fun z : T.neighborSet r ↦ hT.sector r z.1) (eqv.symm_apply_apply uSub).symm
  rw [← himg, Subtype.val_injective.mem_set_image]

private lemma branch_rootedSubtreeCard_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (C : (T.induce ({r}ᶜ : Set V)).ConnectedComponent) (x : C.supp) :
    let emb := Embedding.induce (G := T) ({r}ᶜ : Set V)
    IsTree.rootedSubtreeCard
      ((hT.isAcyclic.comap emb.toHom emb.injective).isTree_connectedComponent C)
      (branchRoot hT r C) x = IsTree.rootedSubtreeCard hT r x.1.1 := by
  classical
  intro emb
  let hC := (hT.isAcyclic.comap emb.toHom emb.injective).isTree_connectedComponent C
  let uC := branchRoot hT r C; have hru : T.Adj r uC.1.1 := adj_root_branchRoot hT r C
  let f : C.toSimpleGraph →g T := { toFun z := z.1.1, map_rel' h := h }
  have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hcons_eq : ∀ y : C.supp, Walk.cons hru ((hC.uniquePath uC y).map f) =
    hT.uniquePath r y.1.1 :=
    fun y ↦ hT.uniquePath_eq_of_isPath ((Walk.cons_isPath_iff hru _).mpr
      ⟨(hC.uniquePath_isPath uC y).map hinj, fun hr ↦ by
        rw [Walk.support_map] at hr; obtain ⟨z, -, hz⟩ := List.mem_map.mp hr; exact z.1.2 hz⟩)
  have himg : f '' (hC.sector uC x) = hT.sector r x.1.1 := by
    ext w; simp only [Set.mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hC.mem_sector_iff, hC.isAncestor_def] at hy
      change f x ∈ (hT.uniquePath r (f y)).support
      have hfy : f y = y.1.1 := rfl
      rw [hfy, ← hcons_eq y, Walk.support_cons, List.mem_cons]
      exact Or.inr (Walk.support_map f _ ▸ List.mem_map.mpr ⟨x, hy, rfl⟩)
    · intro hw
      have hw_u : w ∈ hT.sector r uC.1.1 :=
        hT.isAncestor_trans ((mem_branch_supp_iff hT r C x.1).mp x.2) hw
      have hwr : w ≠ r := fun h ↦ uC.1.2 (hT.isAncestor_root_iff.mp (h ▸ hw_u))
      let y : C.supp := ⟨⟨w, hwr⟩, (mem_branch_supp_iff hT r C ⟨w, hwr⟩).mpr hw_u⟩
      refine ⟨y, ?_, rfl⟩
      rw [hT.mem_sector_iff, hT.isAncestor_def, ← hcons_eq y, Walk.support_cons,
        List.mem_cons] at hw
      have hx_qT : x.1.1 ∈ ((hC.uniquePath uC y).map f).support := hw.resolve_left x.1.2
      rw [Walk.support_map] at hx_qT; obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hx_qT
      rw [hC.mem_sector_iff, hC.isAncestor_def]; exact (hinj hzx) ▸ hz
  rw [IsTree.rootedSubtreeCard_def, IsTree.rootedSubtreeCard_def, ← himg,
    Set.ncard_image_of_injective _ hinj]

private lemma even_branch_lt_ineq {q d M B S2 : ℕ} (hd : M + d = q + 1) (hS2 : S2 ≤ M * (2 * q + 3))
    (h2B : 2 * B + 2 * M = 4 * q + 8 + S2 + (2 * q + 3)) :
    B ≤ (q + 2) * (q + 3) ∧ (B = (q + 2) * (q + 3) → q = 0 ∧ d = 0) := by
  have hM : M * (2 * q + 3) = M * (2 * q + 1) + 2 * M := by ring
  have hMd : M * (2 * q + 1) + d * (2 * q + 1) = (q + 1) * (2 * q + 1) := by nlinarith
  have hpoly : (4 * q + 8) + (2 * q + 3) + (q + 1) * (2 * q + 1) + q = 2 * ((q + 2) * (q + 3)) := by
    ring
  have hbound : 2 * B + q + d * (2 * q + 1) ≤ 2 * ((q + 2) * (q + 3)) := by omega
  refine ⟨by omega, fun hBeq ↦ ?_⟩
  have hq0 : q = 0 := by omega
  subst hq0; exact ⟨rfl, by omega⟩

private lemma even_branch_eq_ineq {q B R2 : ℕ} (hR2 : R2 ≤ (q + 1) * (q + 1))
    (h2B : 2 * B = (2 * q + 4) + (q + 2) ^ 2 + R2 + (2 * q + 3)) :
    B ≤ (q + 2) * (q + 3) ∧ (B = (q + 2) * (q + 3) ↔ R2 = (q + 1) * (q + 1)) := by
  have hpoly : (2 * q + 4) + (q + 2) ^ 2 + (q + 1) * (q + 1) + (2 * q + 3) =
      2 * ((q + 2) * (q + 3)) := by ring
  omega

private lemma odd_branch_lt_ineq {q' d M B S2 : ℕ} (hd : M + d = q' + 1) (hS2 : S2 ≤ M *
    (2 * q' + 4)) (h2B : 2 * B + 2 * M = 4 * q' + 10 + S2 + (2 * q' + 4)) : B < (q' + 3) ^ 2 := by
  have hM : M * (2 * q' + 4) = M * (2 * q' + 2) + 2 * M := by ring
  have hMd : M * (2 * q' + 2) + d * (2 * q' + 2) = (q' + 1) * (2 * q' + 2) := by nlinarith
  have hpoly : (4 * q' + 10) + (2 * q' + 4) + (q' + 1) * (2 * q' + 2) + (2 * q' + 2) =
      2 * ((q' + 3) ^ 2) := by ring
  omega

private lemma odd_branch_eq_ineq {q B R2 : ℕ} (hR2 : R2 ≤ (q + 1) * (q + 1))
    (h2B : 2 * B = (2 * q + 4) + (q + 1) ^ 2 + R2 + (2 * q + 2)) :
    B ≤ (q + 2) ^ 2 ∧ (B = (q + 2) ^ 2 ↔ R2 = (q + 1) * (q + 1)) := by
  have hpoly : (2 * q + 4) + (q + 1) ^ 2 + (q + 1) * (q + 1) + (2 * q + 2) =
      2 * ((q + 2) ^ 2) := by ring
  omega

private lemma branchBound_le_and_eq_iff {ι : Type*} [Fintype ι] (a : ι → ℕ) {M m : ℕ}
    (hm : 3 ≤ m) (hpos : ∀ i, 1 ≤ a i) (hle : ∀ i, a i ≤ M) (hM_mem : ∃ i, a i = M)
    (hM_half : M ≤ m / 2) (hsum : ∑ i : ι, a i = m - 1) :
    (m - M + ∑ i : ι, a i * (a i + 1) / 2 ≤ maxTotalDeletionLoss m) ∧
    (m - M + ∑ i : ι, a i * (a i + 1) / 2 = maxTotalDeletionLoss m ↔
      Fintype.card ι = 2 ∨ (m = 4 ∧ Fintype.card ι = 3 ∧ ∀ i, a i = 1)) := by
  classical
  let k := Fintype.card ι; obtain ⟨i₀, hi₀⟩ := hM_mem
  have hM_pos : 1 ≤ M := hi₀ ▸ hpos i₀
  have hM_le_sub : M ≤ m - 1 := by
    have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i)) (Finset.mem_univ i₀); omega
  have htri_mul : 2 * (∑ i : ι, a i * (a i + 1) / 2) = (∑ i : ι, a i ^ 2) + (m - 1) := by
    rw [Finset.mul_sum, ← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (a i)
    have hdiv : a i * (a i + 1) / 2 = t := by omega
    rw [hdiv]; nlinarith [ht]
  let B := m - M + ∑ i : ι, a i * (a i + 1) / 2
  change B ≤ maxTotalDeletionLoss m ∧
    (B = maxTotalDeletionLoss m ↔ k = 2 ∨ (m = 4 ∧ k = 3 ∧ ∀ i, a i = 1))
  have hsq_le : ∀ (S : Finset ι) (c : ℕ), (∀ i ∈ S, a i ≤ c) →
      ∑ i ∈ S, a i ^ 2 ≤ c * ∑ i ∈ S, a i := fun S c hc ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_; have := hc i hi; nlinarith
  have hpair_le : ∀ {S : Finset ι} {x y : ι}, x ∈ S → y ∈ S → x ≠ y →
      a x + a y ≤ ∑ i ∈ S, a i := fun {S x y} hx hy hxy ↦ by
    rw [← Finset.add_sum_erase S a hx]
    exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)) _
  have hsq_strict : ∀ (S : Finset ι) (c : ℕ), (∀ i ∈ S, a i ≤ c) → 2 ≤ S.card →
      ∑ i ∈ S, a i = c → ∑ i ∈ S, a i ^ 2 < c * c := fun S c hc hS2 hSc ↦ by
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hS2
    have h1 := hpos i₁; have h2 := hpos i₂; have hsum12 := hpair_le hi₁ hi₂ hne
    have hrest := hsq_le (S.erase i₁) c (fun i hi ↦ hc i (Finset.erase_subset _ _ hi))
    have hsplit : ∑ i ∈ S, a i ^ 2 = a i₁ ^ 2 + ∑ i ∈ S.erase i₁, a i ^ 2 :=
      (Finset.add_sum_erase S (fun i ↦ a i ^ 2) hi₁).symm
    have hsplit_sum : ∑ i ∈ S, a i = a i₁ + ∑ i ∈ S.erase i₁, a i :=
      (Finset.add_sum_erase S a hi₁).symm
    nlinarith
  have hsum_le2 : k = 2 → ∑ i : ι, a i ≤ 2 * M := fun hk2 ↦ by
    simpa [k, hk2, mul_comm] using
      Finset.sum_le_sum (s := Finset.univ) (f := a) (g := fun _ ↦ M) (fun i _ ↦ hle i)
  have hcompl_split : ∀ c : ℕ, M + (c + 1) = m - 1 →
      (∑ i ∈ ({i₀}ᶜ : Finset ι), a i ^ 2 ≤ (c + 1) * (c + 1)) ∧
      ((∑ i ∈ ({i₀}ᶜ : Finset ι), a i ^ 2 = (c + 1) * (c + 1)) ↔ k = 2) := fun c hMc ↦ by
    have hrest_le : ∀ i ∈ ({i₀}ᶜ : Finset ι), a i ≤ c + 1 := fun i hi ↦ by
      have hpair := hpair_le (Finset.mem_univ i₀) (Finset.mem_univ i)
        (Finset.mem_compl.mp hi |> Finset.notMem_singleton.mp).symm
      omega
    have hrest_sum : ∑ i ∈ ({i₀}ᶜ : Finset ι), a i = c + 1 := by
      have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
      rw [Finset.compl_singleton]; omega
    have hcard_compl : ({i₀}ᶜ : Finset ι).card = k - 1 :=
      (Finset.card_compl _).trans (by rw [Finset.card_singleton])
    refine ⟨by simpa [hrest_sum] using hsq_le ({i₀}ᶜ : Finset ι) (c + 1) hrest_le,
      ⟨fun hsq ↦ ?_, fun hk2 ↦ ?_⟩⟩
    · by_contra hk2
      have hne_compl : ({i₀}ᶜ : Finset ι).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
        rw [h, Finset.sum_empty] at hrest_sum; omega
      have hc_pos := Finset.Nonempty.card_pos hne_compl
      exact absurd hsq (hsq_strict ({i₀}ᶜ : Finset ι) (c + 1) hrest_le (by omega) hrest_sum).ne
    · obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp (by omega : ({i₀}ᶜ : Finset ι).card = 1)
      rw [hi₁_eq, Finset.sum_singleton] at hrest_sum ⊢; rw [hrest_sum, sq]
  have hsplit_sq : ∑ i : ι, a i ^ 2 = M ^ 2 + ∑ i ∈ ({i₀}ᶜ : Finset ι), a i ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ a i ^ 2) (Finset.mem_univ i₀),
      Finset.compl_singleton, hi₀]
  rcases Nat.even_or_odd' m with ⟨h, hm_eq | hm_eq⟩
  · subst hm_eq; obtain ⟨q, rfl⟩ : ∃ q, h = q + 2 := ⟨h - 2, by omega⟩
    rw [maxTotalDeletionLoss_even]; have hhalf : M ≤ q + 2 := by omega
    have hm1 : 2 * (q + 2) - 1 = 2 * q + 3 := by omega
    rw [hm1] at hsum htri_mul
    rcases lt_or_eq_of_le hhalf with hM_lt | hM_eq
    · obtain ⟨d, hd⟩ : ∃ d, M + d = q + 1 := ⟨q + 1 - M, by omega⟩
      have hsq_all : ∑ i : ι, a i ^ 2 ≤ M * (2 * q + 3) := by
        simpa [hsum] using hsq_le Finset.univ M (fun i _ ↦ hle i)
      have h2B : 2 * B + 2 * M = 4 * q + 8 + (∑ i : ι, a i ^ 2) + (2 * q + 3) := by
        dsimp only [B]; omega
      obtain ⟨hle_B, hBeq_imp⟩ := even_branch_lt_ineq hd hsq_all h2B
      refine ⟨hle_B, ⟨fun hBeq ↦ ?_, ?_⟩⟩
      · obtain ⟨rfl, _⟩ := hBeq_imp hBeq; have hM1 : M = 1 := by omega
        have ha1 : ∀ i, a i = 1 := fun i ↦ le_antisymm (hM1 ▸ hle i) (hpos i)
        exact Or.inr ⟨rfl, by simpa [k, ha1] using hsum, ha1⟩
      · rintro (hk2 | ⟨_, hk3, ha1⟩)
        · have := hsum_le2 hk2; omega
        · have hM1 : M = 1 := by rw [← hi₀, ha1 i₀]
          subst hM1; have hq0 : q = 0 := by omega
          have htri1 : ∑ i : ι, a i * (a i + 1) / 2 = 3 := by
            simp [fun i ↦ show a i * (a i + 1) / 2 = 1 by rw [ha1 i], k, hk3]
          have hB6 : B = 6 := by dsimp only [B]; omega
          rw [hB6, hq0]
    · subst hM_eq; obtain ⟨hrest_sq, hmax_iff⟩ := hcompl_split q (by omega)
      have h2B : 2 * B = (2 * q + 4) + (q + 2) ^ 2 + (∑ i ∈ ({i₀}ᶜ : Finset ι), a i ^ 2) +
          (2 * q + 3) := by dsimp only [B]; omega
      obtain ⟨hle_B, hBeq_iff⟩ := even_branch_eq_ineq hrest_sq h2B
      have hiff := hBeq_iff.trans hmax_iff
      refine ⟨hle_B, ⟨fun hBeq ↦ Or.inl (hiff.mp hBeq), ?_⟩⟩
      rintro (hk2 | ⟨_, _, ha1⟩); · exact hiff.mpr hk2
      · have := ha1 i₀; omega
  · subst hm_eq; obtain ⟨q, rfl⟩ : ∃ q, h = q + 1 := ⟨h - 1, by omega⟩
    rw [maxTotalDeletionLoss_odd]; have hhalf : M ≤ q + 1 := by omega
    rcases lt_or_eq_of_le hhalf with hM_lt | hM_eq
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, M + d = q' + 1 := ⟨q' + 1 - M, by omega⟩
      have hm1 : 2 * (q' + 1 + 1) + 1 - 1 = 2 * q' + 4 := by omega
      rw [hm1] at hsum htri_mul
      have hsq_all : ∑ i : ι, a i ^ 2 ≤ M * (2 * q' + 4) := by
        simpa [hsum] using hsq_le Finset.univ M (fun i _ ↦ hle i)
      have h2B : 2 * B + 2 * M = 4 * q' + 10 + (∑ i : ι, a i ^ 2) + (2 * q' + 4) := by
        dsimp only [B]; omega
      have hlt_B : B < (q' + 3) ^ 2 := odd_branch_lt_ineq hd hsq_all h2B
      rw [show q' + 1 + 1 + 1 = q' + 3 by omega]
      refine ⟨hlt_B.le, ⟨fun hBeq ↦ by omega, ?_⟩⟩
      rintro (hk2 | ⟨_, _, _⟩); · have := hsum_le2 hk2; omega
      · omega
    · subst hM_eq; have hm1 : 2 * (q + 1) + 1 - 1 = 2 * q + 2 := by omega
      rw [hm1] at hsum htri_mul
      obtain ⟨hrest_sq, hmax_iff⟩ := hcompl_split q (by omega)
      have h2B : 2 * B = (2 * q + 4) + (q + 1) ^ 2 + (∑ i ∈ ({i₀}ᶜ : Finset ι), a i ^ 2) +
          (2 * q + 2) := by dsimp only [B]; omega
      obtain ⟨hle_B, hBeq_iff⟩ := odd_branch_eq_ineq hrest_sq h2B
      have hiff := hBeq_iff.trans hmax_iff
      refine ⟨hle_B, ⟨fun hBeq ↦ Or.inl (hiff.mp hBeq), ?_⟩⟩
      rintro (hk2 | ⟨_, _, _⟩); · exact hiff.mpr hk2
      · omega

private lemma iso_pathGraph_of_two_branches {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) [Fintype (T.induce ({r}ᶜ : Set V)).ConnectedComponent]
    (hcard2 : Fintype.card (T.induce ({r}ᶜ : Set V)).ConnectedComponent = 2)
    (hbranches : ∀ C : (T.induce ({r}ᶜ : Set V)).ConnectedComponent,
      ∃ eC : C.toSimpleGraph ≃g pathGraph C.supp.ncard,
        eC (branchRoot hT r C) = ⟨0, (Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp⟩) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  classical
  let H := T.induce ({r}ᶜ : Set V)
  let eC : Fin 2 ≃ H.ConnectedComponent := (Fintype.equivFinOfCardEq hcard2).symm
  let C₀ := eC 0; let C₁ := eC 1
  have hC₀₁ : C₀ ≠ C₁ := fun h ↦ absurd (eC.injective h) (by decide)
  have hdisj : ∀ (x : C₀.supp) (y : C₁.supp), x.1.1 ≠ y.1.1 := fun x y h ↦ by
    have hcomp := congrArg H.connectedComponentMk (Subtype.ext h)
    rw [(ConnectedComponent.mem_supp_iff C₀ x.1).mp x.2,
      (ConnectedComponent.mem_supp_iff C₁ y.1).mp y.2] at hcomp
    exact hC₀₁ hcomp
  let a₀ := C₀.supp.ncard; let a₁ := C₁.supp.ncard
  have ha₀_pos : 0 < a₀ := (Set.ncard_pos (Set.toFinite _)).mpr C₀.nonempty_supp
  obtain ⟨φ₀, hφ₀⟩ := hbranches C₀; obtain ⟨φ₁, hφ₁⟩ := hbranches C₁
  have hroot_val : ∀ (C : H.ConnectedComponent) (φ : C.toSimpleGraph ≃g pathGraph C.supp.ncard),
      φ (branchRoot hT r C) = ⟨0, (Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp⟩ →
      ∀ u : C.supp, T.Adj r u.1.1 → (φ u).val = 0 := fun C φ hφ u hru ↦ by
    have h := congrArg (fun z ↦ (φ z).val) (eq_branchRoot_of_adj hT r C u hru)
    rwa [hφ] at h
  have hcard_sum : a₀ + a₁ = Fintype.card V - 1 := by
    have hsum2 : ∑ C : H.ConnectedComponent, C.supp.ncard = a₀ + a₁ := by
      rw [← (Finset.eq_univ_of_forall fun C ↦ Finset.mem_image.mpr
          ⟨eC.symm C, Finset.mem_univ _, eC.apply_symm_apply C⟩ :
          (Finset.univ : Finset (Fin 2)).image eC = Finset.univ),
        Finset.sum_image (fun _ _ _ _ h ↦ eC.injective h), Fin.sum_univ_two]
    rw [H.sum_connectedComponent_ncard_supp, Nat.card_coe_set_eq,
      Set.ncard_compl _ (Set.toFinite _), Set.ncard_singleton, Nat.card_eq_fintype_card] at hsum2
    omega
  have hm_eq : a₀ + 1 + a₁ = Fintype.card V := by omega
  let leftV (k : ℕ) (hk : k < a₀) : C₀.supp := φ₀.symm ⟨a₀ - 1 - k, by omega⟩
  let rightV (k : ℕ) (hk1 : a₀ < k) (hk2 : k < Fintype.card V) : C₁.supp :=
    φ₁.symm ⟨k - (a₀ + 1), by omega⟩
  let invFun : Fin (Fintype.card V) → V := fun i ↦
    if h1 : i.val < a₀ then (leftV i.val h1).1.1
    else if h2 : i.val = a₀ then r
    else (rightV i.val (by omega) i.isLt).1.1
  have hinv_eq_r : ∀ q : Fin (Fintype.card V), q.val = a₀ → invFun q = r := fun q hq ↦ by
    simp [invFun, hq]
  have hinv_inj : Function.Injective invFun := by
    intro i j hij; dsimp only [invFun] at hij; split_ifs at hij
    · rename_i hi1 hj1
      have h := congrArg (fun x ↦ (φ₀ x).val) (Subtype.ext (Subtype.ext hij))
      simp only [leftV, φ₀.apply_symm_apply, Fin.val_mk] at h; exact Fin.ext (by omega)
    · rename_i hi1 _ _; exact absurd hij (leftV i.val hi1).1.2
    · rename_i hi1 _ _; exact absurd hij (hdisj (leftV i.val hi1) (rightV j.val (by omega) j.isLt))
    · rename_i _ _ hj1; exact absurd hij.symm (leftV j.val hj1).1.2
    · exact Fin.ext (by omega)
    · exact absurd hij.symm (rightV j.val (by omega) j.isLt).1.2
    · rename_i _ _ hj1
      exact absurd hij.symm (hdisj (leftV j.val hj1) (rightV i.val (by omega) i.isLt))
    · exact absurd hij (rightV i.val (by omega) i.isLt).1.2
    · have h := congrArg (fun x ↦ (φ₁ x).val) (Subtype.ext (Subtype.ext hij))
      simp only [rightV, φ₁.apply_symm_apply, Fin.val_mk] at h; exact Fin.ext (by omega)
  have hinv_bij : Function.Bijective invFun :=
    (Fintype.bijective_iff_injective_and_card invFun).mpr ⟨hinv_inj, Fintype.card_fin _⟩
  let e : V ≃ Fin (Fintype.card V) := (Equiv.ofBijective invFun hinv_bij).symm
  have hadj_inv : ∀ i j : Fin (Fintype.card V),
      (pathGraph (Fintype.card V)).Adj i j ↔ T.Adj (invFun i) (invFun j) := by
    intro i j; constructor
    · intro hadj; rw [pathGraph_adj] at hadj
      have hstep : ∀ p q : Fin (Fintype.card V), p.val + 1 = q.val →
          T.Adj (invFun p) (invFun q) := fun p q hpq ↦ by
        rcases lt_trichotomy (p.val + 1) a₀ with hp_lt | hp_eq | hp_gt
        · have hp1 : p.val < a₀ := by omega
          have hq1 : q.val < a₀ := by omega
          simp only [invFun, hp1, ↓reduceDIte, hq1]
          have hadjP :
              (pathGraph a₀).Adj ⟨a₀ - 1 - p.val, by omega⟩ ⟨a₀ - 1 - q.val, by omega⟩ :=
            pathGraph_adj.mpr (Or.inr (by dsimp only; omega))
          exact (C₀.toSimpleGraph_hom.map_adj (φ₀.symm.toHom.map_adj hadjP) : T.Adj _ _)
        · have hp1 : p.val < a₀ := by omega
          rw [hinv_eq_r q (by omega)]; simp only [invFun, hp1, ↓reduceDIte]
          have hroot : leftV p.val hp1 = branchRoot hT r C₀ :=
            φ₀.injective (Fin.ext (by simp only [leftV, φ₀.apply_symm_apply, hφ₀]; omega))
          rw [hroot]; exact (adj_root_branchRoot hT r C₀).symm
        · by_cases hp2 : p.val = a₀
          · have hq1 : ¬(q.val < a₀) := by omega
            have hq2 : q.val ≠ a₀ := by omega
            rw [hinv_eq_r p hp2]; simp only [invFun, hq1, ↓reduceDIte, hq2]
            have hroot : rightV q.val (by omega) q.isLt = branchRoot hT r C₁ :=
              φ₁.injective (Fin.ext (by simp only [rightV, φ₁.apply_symm_apply, hφ₁]; omega))
            rw [hroot]; exact adj_root_branchRoot hT r C₁
          · have hp1 : ¬(p.val < a₀) := by omega
            have hq1 : ¬(q.val < a₀) := by omega
            have hq2 : q.val ≠ a₀ := by omega
            simp only [invFun, hp1, ↓reduceDIte, hp2, hq1, hq2]
            have hadjP :
                (pathGraph a₁).Adj ⟨p.val - (a₀ + 1), by omega⟩ ⟨q.val - (a₀ + 1), by omega⟩ :=
              pathGraph_adj.mpr (Or.inl (by dsimp only; omega))
            exact (C₁.toSimpleGraph_hom.map_adj (φ₁.symm.toHom.map_adj hadjP) : T.Adj _ _)
      rcases hadj with h | h <;> [exact hstep i j h; exact (hstep j i h).symm]
    · intro hadj
      have haux : ∀ p q : Fin (Fintype.card V), p.val ≤ q.val →
          T.Adj (invFun p) (invFun q) → (pathGraph (Fintype.card V)).Adj p q := by
        intro p q hpq hadj_pq; rw [pathGraph_adj]
        by_cases hp1 : p.val < a₀
        · by_cases hq1 : q.val < a₀
          · simp only [invFun, hp1, ↓reduceDIte, hq1] at hadj_pq
            have hadjP := φ₀.symm.map_rel_iff.mp (hadj_pq : C₀.toSimpleGraph.Adj _ _)
            rw [pathGraph_adj] at hadjP; dsimp only [leftV] at hadjP; omega
          · by_cases hq2 : q.val = a₀
            · rw [hinv_eq_r q hq2] at hadj_pq; simp only [invFun, hp1, ↓reduceDIte] at hadj_pq
              have hip0 := hroot_val C₀ φ₀ hφ₀ (leftV p.val hp1) hadj_pq.symm
              simp only [leftV, φ₀.apply_symm_apply] at hip0; omega
            · exfalso; simp only [invFun, hp1, ↓reduceDIte, hq1, hq2] at hadj_pq
              have hadjH : H.Adj (leftV p.val hp1).1 (rightV q.val (by omega) q.isLt).1 := hadj_pq
              exact absurd hadjH.reachable (fun hreach ↦ hC₀₁ (by
                have hcomp := ConnectedComponent.sound hreach
                rwa [(ConnectedComponent.mem_supp_iff C₀ _).mp (leftV p.val hp1).2,
                  (ConnectedComponent.mem_supp_iff C₁ _).mp (rightV q.val (by omega) q.isLt).2]
                  at hcomp))
        · by_cases hp2 : p.val = a₀
          · rw [hinv_eq_r p hp2] at hadj_pq
            by_cases hq2 : q.val = a₀
            · rw [hinv_eq_r q hq2] at hadj_pq; exact absurd hadj_pq (T.loopless.irrefl r)
            · have hq1 : ¬(q.val < a₀) := by omega
              simp only [invFun, hq1, ↓reduceDIte, hq2] at hadj_pq
              have hiq0 := hroot_val C₁ φ₁ hφ₁ (rightV q.val (by omega) q.isLt) hadj_pq
              simp only [rightV, φ₁.apply_symm_apply] at hiq0; omega
          · have hq1 : ¬(q.val < a₀) := by omega
            have hq2 : q.val ≠ a₀ := by omega
            simp only [invFun, hp1, ↓reduceDIte, hp2, hq1, hq2] at hadj_pq
            have hadjP := φ₁.symm.map_rel_iff.mp (hadj_pq : C₁.toSimpleGraph.Adj _ _)
            rw [pathGraph_adj] at hadjP; dsimp only [rightV] at hadjP; omega
      rcases le_total i.val j.val with hij | hij
      · exact haux i j hij hadj
      · exact (haux j i hij hadj.symm).symm
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  have ha : invFun (e a) = a := (Equiv.ofBijective invFun hinv_bij).apply_symm_apply a
  have hb : invFun (e b) = b := (Equiv.ofBijective invFun hinv_bij).apply_symm_apply b
  constructor
  · intro hadj; have h := (hadj_inv (e a) (e b)).mp hadj; rwa [ha, hb] at h
  · intro hadj; rw [← ha, ← hb] at hadj; exact (hadj_inv (e a) (e b)).mpr hadj

private lemma iso_starGraph_four_of_three_branches {V : Type*} [Fintype V] {T : SimpleGraph V} (hT :
    T.IsTree) (r : V) (hm4 : Fintype.card V = 4) [Fintype
    (T.induce ({r}ᶜ : Set V)).ConnectedComponent] (hcard3 : Fintype.card
    (T.induce ({r}ᶜ : Set V)).ConnectedComponent = 3) : Nonempty (T ≃g starGraph (0 : Fin 4)) := by
  classical
  have hnbr_card : (T.neighborSet r).ncard = 3 := by
    rw [Set.ncard_eq_toFinset_card']
    simpa using (Fintype.card_congr
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT r)).trans hcard3
  have hcompl_card : ({r}ᶜ : Set V).ncard = 3 := by
    rw [Set.ncard_compl _ (Set.toFinite _), Set.ncard_singleton, Nat.card_eq_fintype_card, hm4]
  have hnbr_eq : T.neighborSet r = ({r}ᶜ : Set V) := Set.eq_of_subset_of_ncard_le
    (fun x hx hxr ↦ T.loopless.irrefl r (hxr ▸ hx)) (by omega) (Set.toFinite _)
  have huniv : T.IsUniversal r := fun x hxr ↦ by
    have hmem : x ∈ ({r}ᶜ : Set V) := hxr.symm; rwa [← hnbr_eq] at hmem
  have hedge_star : (starGraph r).edgeSet.ncard = 3 := by
    have := (isTree_starGraph r).ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, hm4] at this; omega
  have hedge_T : T.edgeSet.ncard = 3 := by
    have := hT.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card, hm4] at this; omega
  have hT_eq : T = starGraph r :=
    (edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le (edgeSet_mono (starGraph_le_iff.mpr huniv))
      (by omega) (Set.toFinite _))).symm
  let e₀ : V ≃ Fin 4 := Fintype.equivFinOfCardEq hm4
  let e : V ≃ Fin 4 := e₀.trans (Equiv.swap (e₀ r) 0)
  have her : e r = 0 := by simp [e]
  rw [hT_eq]
  exact ⟨{ toEquiv := e, map_rel_iff' := by simp [starGraph_adj, ← her, e.injective.eq_iff] }⟩

private lemma tree_centroid_branch_decomp {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    totalDeletionLoss T ≤ maxTotalDeletionLoss (Fintype.card V) ∧
    (totalDeletionLoss T = maxTotalDeletionLoss (Fintype.card V) →
      Nonempty (T ≃g pathGraph (Fintype.card V)) ∨
        (Fintype.card V = 4 ∧ Nonempty (T ≃g starGraph (0 : Fin 4)))) := by
  classical
  let m := Fintype.card V
  obtain ⟨r, hr_cent⟩ := IsTree.exists_centroid_largestComponentOrder_le hT
  let H := T.induce ({r}ᶜ : Set V); let ι := H.ConnectedComponent
  have : Fintype ι := Fintype.ofFinite _
  let embR := Embedding.induce (G := T) ({r}ᶜ : Set V)
  have hC_tree : ∀ C : ι, C.toSimpleGraph.IsTree := fun C ↦
    (hT.isAcyclic.comap embR.toHom embR.injective).isTree_connectedComponent C
  have hcompl_ncard : ({r}ᶜ : Set V).ncard = m - 1 := by
    rw [Set.ncard_compl _ (Set.toFinite _), Set.ncard_singleton, Nat.card_eq_fintype_card]
  have hne_compl : Nonempty ({r}ᶜ : Set V) :=
    Set.nonempty_coe_sort.mpr (Set.nonempty_of_ncard_ne_zero (by omega))
  have : Nonempty ι := ⟨H.connectedComponentMk hne_compl.some⟩
  have hr_cent' : H.largestComponentOrder ≤ m / 2 := by
    simpa [m, H, Nat.card_eq_fintype_card] using hr_cent
  have hloss_v : ∀ v : V, v ≠ r → vertexDeletionLoss T v = IsTree.rootedSubtreeCard hT r v :=
    fun v hvr ↦ by
      let v' : ({r}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hvr⟩
      let C := H.connectedComponentMk v'
      have hvu : v ∈ hT.sector r (branchRoot hT r C).1.1 :=
        (mem_branch_supp_iff hT r C v').mp ConnectedComponent.connectedComponentMk_mem
      have hsub : hT.sector r v ⊆ Subtype.val '' C.supp := fun w hw ↦ by
        have hw' := hT.isAncestor_trans hvu hw
        have hwr : w ≠ r := fun hwr_eq ↦
          (branchRoot hT r C).1.2 (hT.isAncestor_root_iff.mp (hwr_eq ▸ hw'))
        exact ⟨⟨w, hwr⟩, (mem_branch_supp_iff hT r C ⟨w, hwr⟩).mpr hw', rfl⟩
      have hcard_le : IsTree.rootedSubtreeCard hT r v ≤ m / 2 :=
        ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
          (Set.ncard_image_of_injective C.supp Subtype.val_injective)).trans
          ((ncard_supp_le_largestComponentOrder H C).trans hr_cent')
      exact vertexDeletionLoss_eq_rootedSubtreeCard_of_ne hT hvr
        (by rw [Nat.card_eq_fintype_card]; omega)
  have hsum_compl : ∑ v ∈ ({r} : Finset V)ᶜ, vertexDeletionLoss T v =
      ∑ C : ι, ∑ x : ↥C, IsTree.rootedSubtreeCard (hC_tree C) (branchRoot hT r C) x := by
    let memC : ∀ {v : V}, v ∈ ({r} : Finset V)ᶜ → v ∈ ({r}ᶜ : Set V) :=
      fun hv ↦ Finset.notMem_singleton.mp (Finset.mem_compl.mp hv)
    rw [Finset.sum_congr rfl fun v hv ↦ hloss_v v (memC hv)]
    let eCompl : ↑({r} : Finset V)ᶜ ≃ (Σ C : ι, ↥C) :=
      { toFun v := ⟨H.connectedComponentMk ⟨v.1, memC v.2⟩,
          ⟨⟨v.1, memC v.2⟩, ConnectedComponent.connectedComponentMk_mem⟩⟩
        invFun p := ⟨p.2.1.1, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr p.2.1.2)⟩
        left_inv _ := rfl
        right_inv := fun ⟨C, ⟨x, hv'⟩⟩ ↦ by
          rcases (ConnectedComponent.mem_supp_iff C x).mp hv' with rfl; rfl }
    rw [← Finset.sum_coe_sort ({r} : Finset V)ᶜ, Fintype.sum_equiv eCompl
        (fun x : ↑({r} : Finset V)ᶜ ↦ IsTree.rootedSubtreeCard hT r x.1) (fun p : Σ C : ι, ↥C ↦
          IsTree.rootedSubtreeCard (hC_tree p.1) (branchRoot hT r p.1) p.2)
        (fun ⟨v, hv⟩ ↦ (branch_rootedSubtreeCard_eq hT r (H.connectedComponentMk ⟨v, memC hv⟩)
          ⟨⟨v, memC hv⟩, ConnectedComponent.connectedComponentMk_mem⟩).symm),
      Fintype.sum_sigma]
  let a : ι → ℕ := fun C ↦ C.supp.ncard
  have hC_card : ∀ C : ι, Fintype.card ↥C = a C := fun C ↦
    Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq C.supp)
  have hbranch_each_le : ∀ C : ι,
      (∑ x : ↥C, IsTree.rootedSubtreeCard (hC_tree C) (branchRoot hT r C) x) ≤
        a C * (a C + 1) / 2 := fun C ↦
    hC_card C ▸ IsTree.sum_rootedSubtreeCard_le (hC_tree C) (branchRoot hT r C)
  obtain ⟨Cmax, hCmax⟩ := exists_connectedComponent_ncard_eq_largestComponentOrder H
  have ha_sum : ∑ C : ι, a C = m - 1 := by
    rw [show (∑ C : ι, a C) = ({r}ᶜ : Set V).ncard from
      H.sum_connectedComponent_ncard_supp.trans (Nat.card_coe_set_eq _), hcompl_ncard]
  obtain ⟨hbound_le, hbound_eq_iff⟩ := branchBound_le_and_eq_iff a hcard
    (fun C ↦ (Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp)
    (fun C ↦ ncard_supp_le_largestComponentOrder H C) ⟨Cmax, hCmax⟩ hr_cent' ha_sum
  set S_loss := ∑ v ∈ ({r} : Finset V)ᶜ, vertexDeletionLoss T v
  set S_br := ∑ C : ι, ∑ x : ↥C, IsTree.rootedSubtreeCard (hC_tree C) (branchRoot hT r C) x
  set S_a := ∑ C : ι, a C * (a C + 1) / 2
  have hbranches_le : S_br ≤ S_a := Finset.sum_le_sum (s := Finset.univ) fun C _ ↦ hbranch_each_le C
  have htotal : totalDeletionLoss T = (m - H.largestComponentOrder) + S_loss := by
    rw [totalDeletionLoss_def,
      ← Finset.add_sum_erase Finset.univ (vertexDeletionLoss T) (Finset.mem_univ r),
      ← Finset.compl_singleton r, vertexDeletionLoss_eq_sub_largestComponentOrder,
      Nat.card_eq_fintype_card]
  refine ⟨by omega, fun hEq ↦ ?_⟩
  have hbranch_each_eq : ∀ C : ι,
      (∑ x : ↥C, IsTree.rootedSubtreeCard (hC_tree C) (branchRoot hT r C) x) =
        Fintype.card ↥C * (Fintype.card ↥C + 1) / 2 := fun C ↦
    (hC_card C).symm ▸ (Finset.sum_eq_sum_iff_of_le (fun C _ ↦ hbranch_each_le C)).mp
      (by omega : S_br = S_a) C (Finset.mem_univ C)
  rcases hbound_eq_iff.mp (by omega) with hk2 | ⟨hm4, hk3, _⟩
  · refine Or.inl (iso_pathGraph_of_two_branches hT r hk2 fun C ↦ ?_)
    obtain ⟨eC, heC⟩ :=
      (IsTree.sum_rootedSubtreeCard_eq_iff (hC_tree C) (branchRoot hT r C)).mp (hbranch_each_eq C)
    refine ⟨eC.trans (pathGraphCongr (hC_card C)), Fin.ext ?_⟩
    rw [RelIso.trans_apply, pathGraphCongr_val]; exact congrArg Fin.val heC
  · exact Or.inr ⟨hm4, iso_starGraph_four_of_three_branches hT r hm4 hk3⟩

/-- The total vertex-deletion loss of a finite tree on `m ≥ 3` vertices is at most
`maxTotalDeletionLoss m`. -/
theorem IsTree.totalDeletionLoss_le {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : 3 ≤ Fintype.card V) :
    totalDeletionLoss T ≤ maxTotalDeletionLoss (Fintype.card V) :=
  (tree_centroid_branch_decomp hT hcard).1

/-- A finite tree on `m ≥ 3` vertices achieves `totalDeletionLoss T = maxTotalDeletionLoss m`
if and only if `T` is isomorphic to `pathGraph m` or (`m = 4` and `T` is isomorphic to
`starGraph (0 : Fin 4)`). -/
theorem IsTree.totalDeletionLoss_eq_max_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    totalDeletionLoss T = maxTotalDeletionLoss (Fintype.card V) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) ∨
        (Fintype.card V = 4 ∧ Nonempty (T ≃g starGraph (0 : Fin 4))) := by
  refine ⟨(tree_centroid_branch_decomp hT hcard).2, ?_⟩
  rintro (hpath | ⟨hm4, hstar⟩)
  · obtain ⟨e⟩ := hpath
    rw [Iso.totalDeletionLoss_eq e]; exact totalDeletionLoss_pathGraph (Fintype.card V)
  · obtain ⟨e⟩ := hstar
    rw [Iso.totalDeletionLoss_eq e, hm4]; exact totalDeletionLoss_starGraph (by omega)

private lemma exists_strict_decrease_of_not_adj {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) {a b : V} (hab : a ≠ b) (hnot : ¬T.Adj a b)
    (hext : Nonempty (T ≃g pathGraph (Fintype.card V)) ∨
      (Fintype.card V = 4 ∧ Nonempty (T ≃g starGraph (0 : Fin 4)))) :
    ∃ w : V, vertexDeletionLoss (T ⊔ edge a b) w < vertexDeletionLoss T w := by
  classical
  let m := Fintype.card V
  rcases hext with hpath | ⟨hm4, hstar⟩
  · obtain ⟨e⟩ := hpath
    let i := (e a).val; let j := (e b).val
    have hij : i ≠ j := fun h ↦ hab (e.injective (Fin.ext h))
    have hadj_path : ¬(pathGraph m).Adj (e a) (e b) := fun h ↦
      hnot (e.map_rel_iff.mp (by simpa [m] using h))
    rw [pathGraph_adj, not_or] at hadj_path
    let p := min i j; let q := max i j
    have hpq : p + 1 < q := by omega
    have hq_lt : q < m := max_lt (e a).isLt (e b).isLt
    let k := p + 1; let w := e.symm ⟨k, by omega⟩
    have hew : (e w).val = k := by simp [w]
    have hloss_T : 2 ≤ vertexDeletionLoss T w := by
      rw [Iso.vertexDeletionLoss_eq e w, vertexDeletionLoss_pathGraph, hew]; omega
    have hne_w : ∀ x : V, (e x).val ≠ k → x ≠ w := fun x hx hxw ↦ hx (by rw [hxw, hew])
    have ha_ne : a ≠ w := hne_w a (by dsimp only [k, p, i, j]; omega)
    have hb_ne : b ≠ w := hne_w b (by dsimp only [k, p, i, j]; omega)
    have hab_sup : ((T ⊔ edge a b).induce ({w}ᶜ : Set V)).Adj ⟨a, ha_ne⟩ ⟨b, hb_ne⟩ := by
      rw [comap_adj, Function.Embedding.coe_subtype, sup_adj]; exact Or.inr (by simp [edge, hab])
    have hreach_P : ∀ (P : ℕ → Prop), (∀ u v z, P u → P z → u ≤ v → v ≤ z → P v) → ¬P k →
        ∀ (x y : V) (hxw : x ≠ w) (hyw : y ≠ w), P (e x).val → P (e y).val →
        ((T ⊔ edge a b).induce ({w}ᶜ : Set V)).Reachable ⟨x, hxw⟩ ⟨y, hyw⟩ := by
      intro P hconv hnP x y hxw hyw hxP hyP
      let S_fin : Set (Fin m) := {z : Fin m | P z.val}
      have hconn_fin : ((pathGraph m).induce S_fin).Preconnected :=
        preconnected_pathGraph_induce_of_convex
          (fun u v z hu hz huv hvz ↦ hconv u.val v.val z.val hu hz huv hvz)
      obtain ⟨walk⟩ := hconn_fin ⟨e x, hxP⟩ ⟨e y, hyP⟩
      let emb : ((pathGraph m).induce S_fin) →g ((T ⊔ edge a b).induce ({w}ᶜ : Set V)) :=
        { toFun z := ⟨e.symm z.1, hne_w (e.symm z.1)
            (by rw [e.apply_symm_apply]; exact fun h ↦ hnP (h ▸ z.2))⟩
          map_rel' {u v} huv := by
            rw [comap_adj, Function.Embedding.coe_subtype, sup_adj]
            exact Or.inl (e.symm.map_rel_iff.mpr (by simpa [m] using comap_adj.mp huv)) }
      simpa [emb, e.symm_apply_apply] using (walk.map emb).reachable
    have hreach_lt :=
      hreach_P (· < k) (fun _ _ _ _ hz _ hvz ↦ lt_of_le_of_lt hvz hz) (Nat.lt_irrefl k)
    have hreach_gt :=
      hreach_P (k < ·) (fun _ _ _ hu _ huv _ ↦ lt_of_lt_of_le hu huv) (Nat.lt_irrefl k)
    have hconn_sup : ((T ⊔ edge a b).induce ({w}ᶜ : Set V)).Connected := by
      rw [connected_iff_exists_forall_reachable]; refine ⟨⟨a, ha_ne⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      have hxk : (e x).val ≠ k := fun h ↦ hx (e.injective (Fin.ext (h.trans hew.symm)))
      rcases lt_or_gt_of_ne hij with hij_lt | hij_gt <;> rcases lt_or_gt_of_ne hxk with h | h
      · exact hreach_lt a x ha_ne hx (by dsimp only [k, p, i, j]; omega) h
      · exact hab_sup.reachable.trans
          (hreach_gt b x hb_ne hx (by dsimp only [k, p, i, j]; omega) h)
      · exact hab_sup.reachable.trans
          (hreach_lt b x hb_ne hx (by dsimp only [k, p, i, j]; omega) h)
      · exact hreach_gt a x ha_ne hx (by dsimp only [k, p, i, j]; omega) h
    have hloss_sup : vertexDeletionLoss (T ⊔ edge a b) w = 1 :=
      (vertexDeletionLoss_eq_one_iff (by rw [Nat.card_eq_fintype_card]; omega)
        (T ⊔ edge a b) w).mpr hconn_sup
    exact ⟨w, by omega⟩
  · obtain ⟨e⟩ := hstar
    let w := e.symm 0; have hew : e w = 0 := e.apply_symm_apply 0
    have hloss_T : vertexDeletionLoss T w = 3 := by
      rw [Iso.vertexDeletionLoss_eq e w, hew]; exact vertexDeletionLoss_starGraph_center (by decide)
    have hne_w : ∀ x y : V, x ≠ y → ¬T.Adj x y → x ≠ w := fun x y hxy hadj hxw ↦ by
      have hex0 : e x = 0 := hxw ▸ hew
      have hey0 : e y ≠ 0 := fun h ↦ hxy (e.injective (hex0.trans h.symm))
      exact hadj (e.map_rel_iff.mp
        (by rw [hex0, starGraph_adj]; exact ⟨fun h ↦ hey0 h.symm, Or.inl rfl⟩))
    have hadj_sup : (T ⊔ edge a b).Adj a b := by rw [sup_adj]; exact Or.inr (by simp [edge, hab])
    have h2 : 2 ≤ induceMaxComponentCard (T ⊔ edge a b) ({w}ᶜ : Set V) :=
      two_le_induceMaxComponentCard_pair (Set.toFinite _) hab
        (hne_w a b hab hnot) (hne_w b a hab.symm (fun h ↦ hnot h.symm)) hadj_sup
    have hloss_sup : vertexDeletionLoss (T ⊔ edge a b) w ≤ 2 := by
      rw [vertexDeletionLoss_def, Nat.card_eq_fintype_card, hm4]; omega
    exact ⟨w, by omega⟩

/-- The total vertex-deletion loss of any finite connected graph on `m ≥ 3` vertices is at most
`maxTotalDeletionLoss m`. -/
theorem Connected.totalDeletionLoss_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    totalDeletionLoss G ≤ maxTotalDeletionLoss (Fintype.card V) := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact (totalDeletionLoss_anti_of_le hTG).trans (IsTree.totalDeletionLoss_le hT hcard)

/-- A finite connected graph on `m ≥ 3` vertices achieves
`totalDeletionLoss G = maxTotalDeletionLoss m` if and only if `G` is isomorphic to `pathGraph m`
or (`m = 4` and `G` is isomorphic to `starGraph (0 : Fin 4)`). -/
theorem Connected.totalDeletionLoss_eq_max_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    totalDeletionLoss G = maxTotalDeletionLoss (Fintype.card V) ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        (Fintype.card V = 4 ∧ Nonempty (G ≃g starGraph (0 : Fin 4))) := by
  constructor
  · intro hEq
    have hacyc : G.IsAcyclic := by
      by_contra hnot; rw [not_isAcyclic_iff_exists_isCycle] at hnot
      obtain ⟨v₀, c, hc⟩ := hnot; have hnil : ¬c.Nil := hc.not_nil
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil c.edges (by simp [hnil])
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeSet.mp (c.edges_subset_edgeSet he₀)
        have hab : a ≠ b := hadj.ne
        let G' := G.deleteEdges {s(a, b)}
        have hG' : G'.Connected := hG.preconnected.connected_deleteEdges_of_not_isBridge
          (fun hbr ↦ hbr.notMem_edges_of_isCycle hc he₀)
        obtain ⟨T, hTG', hT⟩ := hG'.exists_isTree_le
        have hnot_adj : ¬T.Adj a b := fun h ↦ (hTG' h).2 (by simp [hab])
        have hedge_le : edge a b ≤ G := fun x y h ↦ by
          rw [edge, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
          rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]
        have h1 := totalDeletionLoss_anti_of_le (sup_le (hTG'.trans (G.deleteEdges_le _)) hedge_le)
        have h2 := totalDeletionLoss_anti_of_le (le_sup_left : T ≤ T ⊔ edge a b)
        have h3 := IsTree.totalDeletionLoss_le hT hcard
        obtain ⟨w, hw⟩ := exists_strict_decrease_of_not_adj hcard hab hnot_adj
          ((IsTree.totalDeletionLoss_eq_max_iff hT hcard).mp (by omega))
        have hlt_sum : totalDeletionLoss (T ⊔ edge a b) < totalDeletionLoss T := by
          rw [totalDeletionLoss_def, totalDeletionLoss_def]
          exact Finset.sum_lt_sum (fun x _ ↦ vertexDeletionLoss_anti_of_le le_sup_left x)
            ⟨w, Finset.mem_univ w, hw⟩
        omega
    exact (IsTree.totalDeletionLoss_eq_max_iff ⟨hG, hacyc⟩ hcard).mp hEq
  · rintro (hpath | ⟨hm4, hstar⟩)
    · obtain ⟨e⟩ := hpath
      rw [Iso.totalDeletionLoss_eq e]; exact totalDeletionLoss_pathGraph (Fintype.card V)
    · obtain ⟨e⟩ := hstar
      rw [Iso.totalDeletionLoss_eq e, hm4]; exact totalDeletionLoss_starGraph (by omega)

/-- Case-by-case equality classification for `Connected.totalDeletionLoss_eq_max_iff`:
`pathGraph 3` for order `3`, `pathGraph 4` or `starGraph (0 : Fin 4)` for order `4`, and
`pathGraph (Fintype.card V)` for orders `≥ 5`. -/
theorem Connected.totalDeletionLoss_eq_max_cases {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    totalDeletionLoss G = maxTotalDeletionLoss (Fintype.card V) ↔
      (Fintype.card V = 3 → Nonempty (G ≃g pathGraph 3)) ∧
      (Fintype.card V = 4 → Nonempty (G ≃g pathGraph 4) ∨ Nonempty (G ≃g starGraph (0 : Fin 4))) ∧
      (5 ≤ Fintype.card V → Nonempty (G ≃g pathGraph (Fintype.card V))) := by
  rw [Connected.totalDeletionLoss_eq_max_iff hG hcard]
  constructor
  · rintro (hpath | ⟨h4, hstar⟩)
    · obtain ⟨e⟩ := hpath; exact ⟨fun h3 ↦ ⟨e.trans (pathGraphCongr h3)⟩,
        fun h4 ↦ Or.inl ⟨e.trans (pathGraphCongr h4)⟩, fun _ ↦ ⟨e⟩⟩
    · exact ⟨fun h3 ↦ by omega, fun _ ↦ Or.inr hstar, fun h5 ↦ by omega⟩
  · rintro ⟨h3, h4, h5⟩; obtain h | h3_eq := lt_or_eq_of_le hcard
    · obtain h4' | h4_eq := lt_or_eq_of_le (Nat.succ_le_of_lt h)
      · exact Or.inl (h5 h4')
      · rcases h4 h4_eq.symm with h | hs
        · obtain ⟨e⟩ := h; exact Or.inl ⟨e.trans (pathGraphCongr h4_eq)⟩
        · exact Or.inr ⟨h4_eq.symm, hs⟩
    · obtain ⟨e⟩ := h3 h3_eq.symm; exact Or.inl ⟨e.trans (pathGraphCongr h3_eq)⟩
end CentroidAndBound
end PaperLib.SimpleGraph
