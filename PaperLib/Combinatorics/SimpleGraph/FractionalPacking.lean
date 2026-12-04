module

public import PaperLib.Combinatorics.FractionalColoring.Duality
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import PaperLib.Combinatorics.SimpleGraph.Kneser

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Set-Intersection Graphs, Fractional Packing, and Clique-Cover Additivity

This module develops set-intersection graphs, clique-feasible vertex weightings, the fractional
packing number $\alpha^*(G)$ of finite simple graphs, linear-programming duality against the
fractional chromatic number of the complement $\chi_f(\overline{G})$, sandwich bounds against
$\alpha(G)$ and $\theta(G)$, triangle-free lower bounds, additivity across disjoint sums and
indexed disjoint unions for both $\alpha^*(G)$ and the clique cover number $\theta(G)$, and
domain-authentic witnesses:

1. **Set-intersection graphs**: `SimpleGraph.setIntersectionGraph`, `_def`, `@[simp, grind =]`
   `_adj`, decidability, monotonicity, closed-interval identification
   `SimpleGraph.setIntersectionGraph_Icc_eq_closedIntervalGraph`, functorial isomorphism
   `SimpleGraph.setIntersectionGraphIso`, Kneser-complement identification, and characterizations of
   cliques and independent sets (`SimpleGraph.isClique_setIntersectionGraph_iff_pairwise` and
   `SimpleGraph.isIndepSet_setIntersectionGraph_iff_pairwiseDisjoint`).
2. **Clique feasibility and fractional packing number**: `SimpleGraph.IsCliqueFeasible`,
   `SimpleGraph.fractionalPackingNumber`, complement LP duality
   `SimpleGraph.fractionalPackingNumber_eq_compl_fractionalCliqueNumber` and
   `SimpleGraph.fractionalPackingNumber_eq_compl_fractionalChromaticNumber`, attainment,
   rationality, sandwich bounds (`α(G) ≤ α*(G) ≤ θ(G)`), triangle-free lower bounds
   `SimpleGraph.half_card_le_fractionalPackingNumber_of_cliqueFree_three` and
   `SimpleGraph.card_le_two_mul_cliqueCoverNumber_of_cliqueFree_three`, functoriality, boundary
   values, and additivity of both `SimpleGraph.fractionalPackingNumber` and
   `SimpleGraph.cliqueCoverNumber` across `⊕g` and `SimpleGraph.disjointUnion`.
3. **Domain-authentic witnesses**: `SimpleGraph.fractionalPackingNumber_top_fin_three`,
   `SimpleGraph.fractionalPackingNumber_cycleGraph_five`,
   `SimpleGraph.exists_isCliqueFeasible_and_not_cycleGraph_five`, strict sandwich separation on
   `cycleGraph 5`, and a concrete set-intersection presentation of `cycleGraph 5`.

## Main declarations

- `SimpleGraph.setIntersectionGraph`, `SimpleGraph.setIntersectionGraph_Icc_eq_closedIntervalGraph`,
  `SimpleGraph.setIntersectionGraphIso`, `SimpleGraph.isClique_setIntersectionGraph_iff_pairwise`,
  `SimpleGraph.isIndepSet_setIntersectionGraph_iff_pairwiseDisjoint`
- `SimpleGraph.IsCliqueFeasible`, `SimpleGraph.isCliqueFeasible_iff_compl_isFractionalClique`,
  `SimpleGraph.fractionalPackingNumber`,
  `SimpleGraph.fractionalPackingNumber_eq_compl_fractionalCliqueNumber`,
  `SimpleGraph.fractionalPackingNumber_eq_compl_fractionalChromaticNumber`,
  `SimpleGraph.exists_isCliqueFeasible_eq_fractionalPackingNumber`,
  `SimpleGraph.fractionalPackingNumber_mem_range_ratCast`
- `SimpleGraph.indepNum_le_fractionalPackingNumber`,
  `SimpleGraph.fractionalPackingNumber_le_of_isCliqueCoverable`,
  `SimpleGraph.fractionalPackingNumber_le_cliqueCoverNumber`,
  `SimpleGraph.half_card_le_fractionalPackingNumber_of_cliqueFree_three`,
  `SimpleGraph.card_le_two_mul_cliqueCoverNumber_of_cliqueFree_three`
- `SimpleGraph.Iso.fractionalPackingNumber_eq`, `SimpleGraph.fractionalPackingNumber_induce_le`,
  `SimpleGraph.fractionalPackingNumber_anti`, `SimpleGraph.fractionalPackingNumber_sum_eq_add`,
  `SimpleGraph.fractionalPackingNumber_disjointUnion`, `SimpleGraph.cliqueCoverNumber_sum_eq_add`,
  `SimpleGraph.toNat_cliqueCoverNumber_sum_eq_add`,
  `SimpleGraph.toNat_cliqueCoverNumber_disjointUnion`
- `SimpleGraph.fractionalPackingNumber_top_fin_three`,
  `SimpleGraph.fractionalPackingNumber_cycleGraph_five`,
  `SimpleGraph.exists_isCliqueFeasible_and_not_cycleGraph_five`
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.Combinatorics.IntervalGraph (closedIntervalGraph)
open PaperLib.SimpleGraph (IsCliqueCoverable cliqueCoverNumber cliqueCoverNumber_def
  cliqueCoverNumber_ne_top_of_finite isCliqueCoverable_toNat_cliqueCoverNumber
  fractionalStableSetPolytope chromaticNumber_eq_add_of_isCompleteBetween)

/-! ### 1. Set-Intersection Graphs -/

section SetIntersectionGraphs

variable {α α₁ α₂ β β₁ β₂ : Type*}

/-- The **set-intersection graph** of a family `F : α → Set β`: distinct vertices `u ≠ v` are
adjacent if and only if `(F u ∩ F v).Nonempty`. -/
def setIntersectionGraph (F : α → Set β) : SimpleGraph α where
  Adj u v := u ≠ v ∧ (F u ∩ F v).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.setIntersectionGraph`. -/
theorem setIntersectionGraph_def (F : α → Set β) :
    setIntersectionGraph F =
      { Adj := fun u v ↦ u ≠ v ∧ (F u ∩ F v).Nonempty
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Set.inter_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Adjacency characterization for `SimpleGraph.setIntersectionGraph`. -/
@[simp, grind =]
theorem setIntersectionGraph_adj {F : α → Set β} {u v : α} :
    (setIntersectionGraph F).Adj u v ↔ u ≠ v ∧ (F u ∩ F v).Nonempty :=
  Iff.rfl

/-- Edge-set membership characterization for `SimpleGraph.setIntersectionGraph`. -/
theorem mem_edgeSet_setIntersectionGraph_iff {F : α → Set β} {u v : α} :
    s(u, v) ∈ (setIntersectionGraph F).edgeSet ↔ u ≠ v ∧ (F u ∩ F v).Nonempty := by
  simp [mem_edgeSet]

/-- Decidable adjacency instance for `SimpleGraph.setIntersectionGraph`. -/
instance instDecidableRelSetIntersectionGraphAdj [DecidableEq α] (F : α → Set β)
    [∀ u v : α, Decidable (∃ b : β, b ∈ F u ∩ F v)] :
    DecidableRel (setIntersectionGraph F).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ ∃ b : β, b ∈ F u ∩ F v)
    (by simp [setIntersectionGraph_adj, Set.Nonempty])

/-- Enlarging every representing set yields a supergraph of set-intersection graphs. -/
theorem setIntersectionGraph_mono {F₁ F₂ : α → Set β} (h : ∀ u : α, F₁ u ⊆ F₂ u) :
    setIntersectionGraph F₁ ≤ setIntersectionGraph F₂ := fun u v ⟨hne, b, hbu, hbv⟩ ↦
  ⟨hne, b, h u hbu, h v hbv⟩

/-- Closed-interval graphs coincide with set-intersection graphs of closed intervals `Set.Icc`. -/
theorem setIntersectionGraph_Icc_eq_closedIntervalGraph {V γ : Type*} [LinearOrder γ]
    (l r : V → γ) :
    setIntersectionGraph (fun v ↦ Set.Icc (l v) (r v)) = closedIntervalGraph l r := by
  ext u v
  simp

/-- A bijection `e : α₁ ≃ α₂` preserving nonemptiness of pairwise intersections induces a graph
isomorphism between set-intersection graphs. -/
def setIntersectionGraphIso (F₁ : α₁ → Set β₁) (F₂ : α₂ → Set β₂) (e : α₁ ≃ α₂)
    (he : ∀ u v : α₁, u ≠ v →
      ((F₁ u ∩ F₁ v).Nonempty ↔ (F₂ (e u) ∩ F₂ (e v)).Nonempty)) :
    setIntersectionGraph F₁ ≃g setIntersectionGraph F₂ where
  toEquiv := e
  map_rel_iff' {u v} := by
    change (e u ≠ e v ∧ (F₂ (e u) ∩ F₂ (e v)).Nonempty) ↔ u ≠ v ∧ (F₁ u ∩ F₁ v).Nonempty
    rw [e.injective.ne_iff]
    exact and_congr_right fun huv ↦ (he u v huv).symm

@[simp]
theorem setIntersectionGraphIso_apply (F₁ : α₁ → Set β₁) (F₂ : α₂ → Set β₂) (e : α₁ ≃ α₂)
    (he : ∀ u v : α₁, u ≠ v →
      ((F₁ u ∩ F₁ v).Nonempty ↔ (F₂ (e u) ∩ F₂ (e v)).Nonempty)) (u : α₁) :
    setIntersectionGraphIso F₁ F₂ e he u = e u :=
  rfl

@[simp]
theorem setIntersectionGraphIso_symm_apply (F₁ : α₁ → Set β₁) (F₂ : α₂ → Set β₂) (e : α₁ ≃ α₂)
    (he : ∀ u v : α₁, u ≠ v →
      ((F₁ u ∩ F₁ v).Nonempty ↔ (F₂ (e u) ∩ F₂ (e v)).Nonempty)) (v : α₂) :
    (setIntersectionGraphIso F₁ F₂ e he).symm v = e.symm v :=
  rfl

/-- Reindexing a set family along an equivalence `e : α₁ ≃ α₂` yields an isomorphic
set-intersection graph. -/
def setIntersectionGraphMapEquiv (F : α₂ → Set β) (e : α₁ ≃ α₂) :
    setIntersectionGraph (F ∘ e) ≃g setIntersectionGraph F :=
  setIntersectionGraphIso (F ∘ e) F e fun _ _ _ ↦ Iff.rfl

/-- Cliques in `setIntersectionGraph F` are precisely vertex subsets whose representing sets
pairwise intersect. -/
theorem isClique_setIntersectionGraph_iff_pairwise {F : α → Set β} {s : Set α} :
    (setIntersectionGraph F).IsClique s ↔ s.Pairwise fun u v ↦ (F u ∩ F v).Nonempty := by
  simp only [isClique_iff, Set.Pairwise, setIntersectionGraph_adj]
  exact ⟨fun h u hu v hv huv ↦ (h hu hv huv).2, fun h u hu v hv huv ↦ ⟨huv, h hu hv huv⟩⟩

/-- Independent sets in `setIntersectionGraph F` are precisely vertex subsets on which `F` is
pairwise disjoint. -/
theorem isIndepSet_setIntersectionGraph_iff_pairwiseDisjoint {F : α → Set β} {s : Set α} :
    (setIntersectionGraph F).IsIndepSet s ↔ s.PairwiseDisjoint F := by
  simp only [isIndepSet_iff, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun,
    setIntersectionGraph_adj, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  exact ⟨fun h u hu v hv huv hne ↦ h hu hv huv ⟨huv, hne⟩,
    fun h u hu v hv huv ⟨_, hne⟩ ↦ h hu hv huv hne⟩

/-- Independent sets in `closedIntervalGraph l r` are precisely vertex subsets with pairwise
disjoint closed intervals. -/
theorem isIndepSet_closedIntervalGraph_iff_pairwiseDisjoint {V γ : Type*} [LinearOrder γ]
    {l r : V → γ} {s : Set V} :
    (closedIntervalGraph l r).IsIndepSet s ↔ s.PairwiseDisjoint fun v ↦ Set.Icc (l v) (r v) := by
  rw [← setIntersectionGraph_Icc_eq_closedIntervalGraph,
    isIndepSet_setIntersectionGraph_iff_pairwiseDisjoint]

/-- Any family of sets having a common point forms a clique in `setIntersectionGraph F`. -/
theorem isClique_setIntersectionGraph_of_biInter_nonempty {F : α → Set β} {s : Set α}
    (h : (⋂ u ∈ s, F u).Nonempty) : (setIntersectionGraph F).IsClique s := by
  rw [isClique_setIntersectionGraph_iff_pairwise]
  obtain ⟨b, hb⟩ := h
  rw [Set.mem_iInter₂] at hb
  exact fun u hu v hv _ ↦ ⟨b, hb u hu, hb v hv⟩

/-- For every `r : ℕ`, the Kneser graph `kneserGraph V r` is the complement of the set-intersection
graph of the `r`-element subsets of `V`. -/
theorem kneserGraph_eq_compl_setIntersectionGraph (V : Type*) (r : ℕ) :
    kneserGraph V r =
      (setIntersectionGraph fun s : {s : Finset V // s.card = r} ↦ (s.1 : Set V))ᶜ := by
  ext s t
  simp only [kneserGraph_adj, compl_adj, setIntersectionGraph_adj, ne_eq]
  have hiff : Disjoint s.1 t.1 ↔ ¬ ((s.1 : Set V) ∩ (t.1 : Set V)).Nonempty := by
    simp [Finset.disjoint_left, Set.Nonempty]
  exact ⟨fun ⟨hne, hdisj⟩ ↦ ⟨hne, fun h ↦ hiff.mp hdisj h.2⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, hiff.mpr fun hc ↦ h ⟨hne, hc⟩⟩⟩

end SetIntersectionGraphs

/-! ### 2. Clique Feasibility and the Fractional Packing Number -/

section CliqueFeasible

variable {V W : Type*}

/-- A vertex weight function `w : V → ℝ` is **clique-feasible** on `G` if it is nonnegative at every
vertex and sums to at most `1` on every finite clique of `G`. -/
def IsCliqueFeasible (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ w v) ∧ ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, w v ≤ 1

/-- Definitional characterization of `SimpleGraph.IsCliqueFeasible`. -/
theorem isCliqueFeasible_def (G : SimpleGraph V) (w : V → ℝ) :
    G.IsCliqueFeasible w ↔
      (∀ v : V, 0 ≤ w v) ∧ ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, w v ≤ 1 :=
  Iff.rfl

/-- Clique-feasible weightings are precisely the points of the fractional stable-set polytope
`G.fractionalStableSetPolytope`. -/
theorem isCliqueFeasible_iff_mem_fractionalStableSetPolytope (G : SimpleGraph V) (w : V → ℝ) :
    G.IsCliqueFeasible w ↔ w ∈ fractionalStableSetPolytope G :=
  Iff.rfl

/-- Every vertex weight in a clique-feasible weighting is nonnegative. -/
theorem IsCliqueFeasible.nonneg {G : SimpleGraph V} {w : V → ℝ}
    (hw : G.IsCliqueFeasible w) (v : V) : 0 ≤ w v :=
  hw.1 v

/-- In a clique-feasible weighting, the sum of weights over any finite clique is at most `1`. -/
theorem IsCliqueFeasible.sum_le_one {G : SimpleGraph V} {w : V → ℝ}
    (hw : G.IsCliqueFeasible w) {K : Finset V} (hK : G.IsClique (K : Set V)) :
    ∑ v ∈ K, w v ≤ 1 :=
  hw.2 K hK

/-- Every vertex weight in a clique-feasible weighting is at most `1`. -/
theorem IsCliqueFeasible.apply_le_one {G : SimpleGraph V} {w : V → ℝ}
    (hw : G.IsCliqueFeasible w) (v : V) : w v ≤ 1 := by
  simpa using hw.sum_le_one (by simp : G.IsClique (({v} : Finset V) : Set V))

/-- The identically zero weighting is clique-feasible for every simple graph. -/
theorem zero_isCliqueFeasible (G : SimpleGraph V) : G.IsCliqueFeasible 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩

/-- Scaling a clique-feasible weighting by `c ∈ [0, 1]` preserves clique feasibility. -/
theorem IsCliqueFeasible.smul {G : SimpleGraph V} {w : V → ℝ}
    (hw : G.IsCliqueFeasible w) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    G.IsCliqueFeasible (c • w) := by
  refine ⟨fun v ↦ mul_nonneg hc0 (hw.nonneg v), fun K hK ↦ ?_⟩
  calc
    ∑ v ∈ K, (c • w) v = c * ∑ v ∈ K, w v := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (hw.sum_le_one hK) hc0
    _ = c := mul_one c
    _ ≤ 1 := hc1

/-- Deleting edges preserves clique feasibility: if `G₁ ≤ G₂`, every `G₂`-clique-feasible
weighting is also `G₁`-clique-feasible. -/
theorem IsCliqueFeasible.anti {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) {w : V → ℝ}
    (hw : G₂.IsCliqueFeasible w) : G₁.IsCliqueFeasible w :=
  ⟨hw.nonneg, fun _ hK ↦ hw.sum_le_one fun _ hu _ hv huv ↦ h (hK hu hv huv)⟩

/-- Pulling back a clique-feasible weighting along a graph embedding preserves feasibility. -/
theorem Embedding.isCliqueFeasible {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {w : W → ℝ} (hw : H.IsCliqueFeasible w) : G.IsCliqueFeasible (w ∘ f) := by
  refine ⟨fun v ↦ hw.nonneg (f v), fun K hK ↦ ?_⟩
  have hmap : H.IsClique ((K.map f.toEmbedding : Finset W) : Set W) := by
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, RelEmbedding.coe_toEmbedding]
      at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact f.map_adj_iff.mpr (hK hu hv fun huv ↦ hxy (congrArg f huv))
  simpa [Finset.sum_map] using hw.sum_le_one hmap

/-- Graph isomorphisms preserve clique feasibility under pullback. -/
theorem Iso.isCliqueFeasible_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {w : W → ℝ} : G₂.IsCliqueFeasible w ↔ G₁.IsCliqueFeasible (w ∘ e) := by
  refine ⟨fun hw ↦ e.toEmbedding.isCliqueFeasible hw, fun hw ↦ ?_⟩
  have hcomp : (w ∘ e) ∘ e.symm = w := by ext x; simp
  simpa [hcomp] using e.symm.toEmbedding.isCliqueFeasible hw

/-- The indicator function of any finite independent set is clique-feasible. -/
theorem isCliqueFeasible_indicator_of_isIndepSet [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.IsCliqueFeasible (fun v ↦ if v ∈ S then 1 else 0) := by
  classical
  refine ⟨fun v ↦ by dsimp only; split_ifs <;> norm_num, fun K hK ↦ ?_⟩
  have hcard : (K ∩ S).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
    by_contra hxy
    rw [Finset.mem_inter] at hx hy
    exact hS hx.2 hy.2 hxy (hK hx.1 hy.1 hxy)
  have hsum : (∑ v ∈ K, if v ∈ S then (1 : ℝ) else 0) = ((K ∩ S).card : ℝ) := by
    simp [Finset.sum_ite_mem]
  rw [hsum]
  exact_mod_cast hcard

/-- On a finite vertex type, a weighting `w` is clique-feasible on `G` if and only if it is a
fractional clique of the complement graph `Gᶜ`. -/
theorem isCliqueFeasible_iff_compl_isFractionalClique [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) : G.IsCliqueFeasible w ↔ Gᶜ.IsFractionalClique w := by
  simp only [isCliqueFeasible_def, isFractionalClique_def, mem_indepSets_iff, isIndepSet_compl]

end CliqueFeasible

section FractionalPackingDuality

variable {V : Type*} [Fintype V]

/-- The **fractional packing number** $\alpha^*(G)$ of a finite simple graph `G`: the supremum of
total vertex weights over all clique-feasible weightings of `G`. -/
noncomputable def fractionalPackingNumber (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ w : V → ℝ, G.IsCliqueFeasible w ∧ ∑ v : V, w v = t}

/-- Definitional expansion of `SimpleGraph.fractionalPackingNumber`. -/
theorem fractionalPackingNumber_def (G : SimpleGraph V) :
    G.fractionalPackingNumber =
      sSup {t : ℝ | ∃ w : V → ℝ, G.IsCliqueFeasible w ∧ ∑ v : V, w v = t} :=
  rfl

/-- The fractional packing number of `G` equals the fractional clique number of `Gᶜ`. -/
theorem fractionalPackingNumber_eq_compl_fractionalCliqueNumber (G : SimpleGraph V) :
    G.fractionalPackingNumber = Gᶜ.fractionalCliqueNumber := by
  simp only [fractionalPackingNumber_def, fractionalCliqueNumber_def,
    isCliqueFeasible_iff_compl_isFractionalClique]

/-- **LP duality for fractional packing**: the fractional packing number $\alpha^*(G)$ equals the
fractional chromatic number $\chi_f(\overline{G})$ of the complement graph. -/
theorem fractionalPackingNumber_eq_compl_fractionalChromaticNumber (G : SimpleGraph V) :
    G.fractionalPackingNumber = Gᶜ.fractionalChromaticNumber := by
  rw [fractionalPackingNumber_eq_compl_fractionalCliqueNumber,
    fractionalCliqueNumber_eq_fractionalChromaticNumber]

/-- The fractional packing number of every finite simple graph is nonnegative. -/
theorem fractionalPackingNumber_nonneg (G : SimpleGraph V) : 0 ≤ G.fractionalPackingNumber := by
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber]
  exact Gᶜ.fractionalChromaticNumber_nonneg

/-- Every clique-feasible weighting gives a lower bound on `G.fractionalPackingNumber`. -/
theorem le_fractionalPackingNumber_of_isCliqueFeasible {G : SimpleGraph V} {w : V → ℝ}
    (hw : G.IsCliqueFeasible w) : ∑ v : V, w v ≤ G.fractionalPackingNumber := by
  rw [fractionalPackingNumber_eq_compl_fractionalCliqueNumber]
  exact le_fractionalCliqueNumber_of_isFractionalClique
    ((isCliqueFeasible_iff_compl_isFractionalClique G w).mp hw)

/-- General upper-bound principle: if every clique-feasible weighting of `G` has total weight at
most `c`, then `G.fractionalPackingNumber ≤ c`. -/
theorem fractionalPackingNumber_le_of_forall {G : SimpleGraph V} {c : ℝ}
    (h : ∀ w : V → ℝ, G.IsCliqueFeasible w → ∑ v : V, w v ≤ c) :
    G.fractionalPackingNumber ≤ c := by
  rw [fractionalPackingNumber_eq_compl_fractionalCliqueNumber]
  exact fractionalCliqueNumber_le_of_forall fun w hw ↦
    h w ((isCliqueFeasible_iff_compl_isFractionalClique G w).mpr hw)

/-- The fractional packing number is bounded above by the number of vertices. -/
theorem fractionalPackingNumber_le_card (G : SimpleGraph V) :
    G.fractionalPackingNumber ≤ (Fintype.card V : ℝ) := by
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber]
  exact Gᶜ.fractionalChromaticNumber_le_card

/-- Every finite simple graph admits an optimal clique-feasible weighting attaining
`G.fractionalPackingNumber`. -/
theorem exists_isCliqueFeasible_eq_fractionalPackingNumber (G : SimpleGraph V) :
    ∃ w : V → ℝ, G.IsCliqueFeasible w ∧ ∑ v : V, w v = G.fractionalPackingNumber := by
  obtain ⟨w, hw, hsum⟩ := Gᶜ.exists_isFractionalClique_eq_fractionalChromaticNumber
  exact ⟨w, (isCliqueFeasible_iff_compl_isFractionalClique G w).mpr hw,
    hsum.trans G.fractionalPackingNumber_eq_compl_fractionalChromaticNumber.symm⟩

/-- The fractional packing number of any finite simple graph is a rational number. -/
theorem fractionalPackingNumber_mem_range_ratCast (G : SimpleGraph V) :
    ∃ q : ℚ, (q : ℝ) = G.fractionalPackingNumber := by
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber]
  exact Gᶜ.fractionalChromaticNumber_mem_range_ratCast

/-- Lower sandwich bound: the independence number $\alpha(G)$ is at most $\alpha^*(G)$. -/
theorem indepNum_le_fractionalPackingNumber (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ G.fractionalPackingNumber := by
  classical
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  let w : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  have htot : ∑ v : V, w v = (G.indepNum : ℝ) := by
    simp [w, Finset.sum_ite_mem, hS.card_eq]
  exact htot ▸ le_fractionalPackingNumber_of_isCliqueFeasible
    (isCliqueFeasible_indicator_of_isIndepSet hS.isIndepSet)

/-- Every `k`-clique covering yields the upper bound `G.fractionalPackingNumber ≤ k`. -/
theorem fractionalPackingNumber_le_of_isCliqueCoverable {G : SimpleGraph V} {k : ℕ}
    (h : IsCliqueCoverable G k) : G.fractionalPackingNumber ≤ k := by
  obtain ⟨C⟩ := h
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber]
  simpa using C.fractionalChromaticNumber_le

/-- Upper sandwich bound: $\alpha^*(G) \le \theta(G)$ for every finite simple graph `G`. -/
theorem fractionalPackingNumber_le_cliqueCoverNumber (G : SimpleGraph V) :
    G.fractionalPackingNumber ≤ ((cliqueCoverNumber G).toNat : ℝ) :=
  fractionalPackingNumber_le_of_isCliqueCoverable (isCliqueCoverable_toNat_cliqueCoverNumber G)

/-- In any finite triangle-free graph `G`, assigning weight `1 / 2` to every vertex is
clique-feasible, giving $|V| / 2 \le \alpha^*(G)$. -/
theorem half_card_le_fractionalPackingNumber_of_cliqueFree_three {G : SimpleGraph V}
    (h : G.CliqueFree 3) : (Fintype.card V : ℝ) / 2 ≤ G.fractionalPackingNumber := by
  let w : V → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hw : G.IsCliqueFeasible w := by
    refine ⟨fun _ ↦ by norm_num, fun K hK ↦ ?_⟩
    have hcard : K.card ≤ 2 := by
      by_contra! hgt
      obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ K.card)
      exact h K' ⟨fun _ hx _ hy hxy ↦ hK (hK'sub hx) (hK'sub hy) hxy, hK'card⟩
    have hcardR : (K.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    calc
      ∑ _v ∈ K, (1 / 2 : ℝ) = (K.card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1 / 2) := by linarith
      _ = 1 := by norm_num
  have hle := le_fractionalPackingNumber_of_isCliqueFeasible hw
  have hsum : ∑ _v : V, w _v = (Fintype.card V : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

/-- Every finite triangle-free graph satisfies $|V| \le 2 \theta(G)$. -/
theorem card_le_two_mul_cliqueCoverNumber_of_cliqueFree_three {G : SimpleGraph V}
    (h : G.CliqueFree 3) : Fintype.card V ≤ 2 * (cliqueCoverNumber G).toNat := by
  have h1 := half_card_le_fractionalPackingNumber_of_cliqueFree_three h
  have h2 := fractionalPackingNumber_le_cliqueCoverNumber G
  have hR : (Fintype.card V : ℝ) ≤ ((2 * (cliqueCoverNumber G).toNat : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hR

end FractionalPackingDuality

section FunctorialityAndAdditivity

/-- Graph isomorphisms preserve the fractional packing number. -/
theorem Iso.fractionalPackingNumber_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.fractionalPackingNumber = G₂.fractionalPackingNumber := by
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber,
    fractionalPackingNumber_eq_compl_fractionalChromaticNumber]
  exact e.compl.fractionalChromaticNumber_eq

/-- Induced subgraph monotonicity:
`(G.induce s).fractionalPackingNumber ≤ G.fractionalPackingNumber` for any subset `s : Set V`. -/
theorem fractionalPackingNumber_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) [Fintype s] :
    (G.induce s).fractionalPackingNumber ≤ G.fractionalPackingNumber := by
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber,
    fractionalPackingNumber_eq_compl_fractionalChromaticNumber,
    show (G.induce s)ᶜ = Gᶜ.induce s by ext u v; simp [compl_adj]]
  exact Gᶜ.fractionalChromaticNumber_induce_le s

/-- Antitonicity under edge addition: if `G₁ ≤ G₂`, then
`G₂.fractionalPackingNumber ≤ G₁.fractionalPackingNumber`. -/
theorem fractionalPackingNumber_anti {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) : G₂.fractionalPackingNumber ≤ G₁.fractionalPackingNumber :=
  fractionalPackingNumber_le_of_forall fun _ hw ↦
    le_fractionalPackingNumber_of_isCliqueFeasible (hw.anti h)

/-- Any finite graph on an empty vertex type has fractional packing number `0`. -/
theorem fractionalPackingNumber_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : G.fractionalPackingNumber = 0 := by
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber,
    fractionalChromaticNumber_of_isEmpty]

/-- The edgeless graph on `V` has fractional packing number `Fintype.card V`. -/
theorem fractionalPackingNumber_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).fractionalPackingNumber = (Fintype.card V : ℝ) := by
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber, compl_bot,
    fractionalChromaticNumber_top]

/-- The complete graph on a nonempty finite vertex type `V` has fractional packing number `1`. -/
theorem fractionalPackingNumber_top_of_nonempty {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).fractionalPackingNumber = 1 := by
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber, compl_top,
    fractionalChromaticNumber_bot_of_nonempty]

/-- A weighting on `V ⊕ W` is clique-feasible on `G ⊕g H` if and only if its left and right
restrictions are clique-feasible on `G` and `H` respectively. -/
theorem isCliqueFeasible_sum_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (w : V ⊕ W → ℝ) :
    (G ⊕g H).IsCliqueFeasible w ↔
      G.IsCliqueFeasible (w ∘ Sum.inl) ∧ H.IsCliqueFeasible (w ∘ Sum.inr) := by
  refine ⟨fun hw ↦
      ⟨Embedding.sumInl.isCliqueFeasible hw, Embedding.sumInr.isCliqueFeasible hw⟩,
    fun ⟨hwG, hwH⟩ ↦ ⟨?_, fun K hK ↦ ?_⟩⟩
  · rintro (v | u)
    · exact hwG.nonneg v
    · exact hwH.nonneg u
  · by_cases hL : ∃ v : V, Sum.inl v ∈ K
    · obtain ⟨v₀, hv₀⟩ := hL
      let K₁ : Finset V := K.preimage Sum.inl fun _ _ _ _ h ↦ Sum.inl.inj h
      have hmap : K₁.map ⟨Sum.inl, Sum.inl_injective⟩ = K := by
        ext (v | u)
        · simp [K₁]
        · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
            exists_false, false_iff]
          intro hu
          exact not_adj_sum_inl_inr v₀ u (hK hv₀ hu (by simp))
      have hK₁ : G.IsClique (K₁ : Set V) := fun u hu v hv huv ↦
        sum_adj_inl.mp (hK (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)
          (fun h ↦ huv (Sum.inl.inj h)))
      rw [← hmap, Finset.sum_map]
      exact hwG.sum_le_one hK₁
    · let K₂ : Finset W := K.preimage Sum.inr fun _ _ _ _ h ↦ Sum.inr.inj h
      have hmap : K₂.map ⟨Sum.inr, Sum.inr_injective⟩ = K := by
        ext (v | u)
        · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
            exists_false, false_iff]
          exact fun hv ↦ hL ⟨v, hv⟩
        · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq,
            exists_eq_right]
          exact Finset.mem_preimage
      have hK₂ : H.IsClique (K₂ : Set W) := fun u hu v hv huv ↦
        sum_adj_inr.mp (hK (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)
          (fun h ↦ huv (Sum.inr.inj h)))
      rw [← hmap, Finset.sum_map]
      exact hwH.sum_le_one hK₂

/-- Characterization of clique feasibility of `Sum.elim w₁ w₂` on the disjoint sum `G ⊕g H`. -/
theorem isCliqueFeasible_sum_elim_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (w₁ : V → ℝ) (w₂ : W → ℝ) :
    (G ⊕g H).IsCliqueFeasible (Sum.elim w₁ w₂) ↔
      G.IsCliqueFeasible w₁ ∧ H.IsCliqueFeasible w₂ := by
  simpa [Function.comp_def] using isCliqueFeasible_sum_iff G H (Sum.elim w₁ w₂)

/-- Additivity of the fractional packing number across a binary disjoint sum `G ⊕g H`. -/
theorem fractionalPackingNumber_sum_eq_add {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).fractionalPackingNumber = G.fractionalPackingNumber + H.fractionalPackingNumber := by
  refine le_antisymm ?_ ?_
  · refine fractionalPackingNumber_le_of_forall fun w hw ↦ ?_
    obtain ⟨hwG, hwH⟩ := (isCliqueFeasible_sum_iff G H w).mp hw
    rw [Fintype.sum_sum_type]
    exact add_le_add (le_fractionalPackingNumber_of_isCliqueFeasible hwG)
      (le_fractionalPackingNumber_of_isCliqueFeasible hwH)
  · obtain ⟨wG, hwG, hsumG⟩ := G.exists_isCliqueFeasible_eq_fractionalPackingNumber
    obtain ⟨wH, hwH, hsumH⟩ := H.exists_isCliqueFeasible_eq_fractionalPackingNumber
    have hw : (G ⊕g H).IsCliqueFeasible (Sum.elim wG wH) :=
      (isCliqueFeasible_sum_elim_iff G H wG wH).mpr ⟨hwG, hwH⟩
    have htot : ∑ x : V ⊕ W, Sum.elim wG wH x =
        G.fractionalPackingNumber + H.fractionalPackingNumber := by
      rw [Fintype.sum_sum_type]
      simp [hsumG, hsumH]
    exact htot ▸ le_fractionalPackingNumber_of_isCliqueFeasible hw

/-- A weighting on `Σ i, W i` is clique-feasible on `disjointUnion G` if and only if every fiber
restriction `u ↦ w ⟨i, u⟩` is clique-feasible on `G i`. -/
theorem isCliqueFeasible_disjointUnion_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (w : (Σ i, W i) → ℝ) :
    (disjointUnion G).IsCliqueFeasible w ↔
      ∀ i : ι, (G i).IsCliqueFeasible (fun u ↦ w ⟨i, u⟩) := by
  refine ⟨fun hw i ↦ ⟨fun u ↦ hw.nonneg ⟨i, u⟩, fun K hK ↦ ?_⟩, fun hw ↦
      ⟨fun x ↦ (hw x.1).nonneg x.2, fun K hK ↦ ?_⟩⟩
  · have hmap : (disjointUnion G).IsClique
        ((K.map ⟨Sigma.mk i, sigma_mk_injective⟩ : Finset (Σ i, W i)) : Set (Σ i, W i)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk]
        at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact (disjointUnion_adj_mk_mk G i u v).mpr (hK hu hv fun huv ↦ hxy (by rw [huv]))
    simpa [Finset.sum_map] using hw.sum_le_one hmap
  · rcases K.eq_empty_or_nonempty with rfl | ⟨⟨i, u₀⟩, hi⟩
    · simp
    · let Ki : Finset (W i) := K.preimage (Sigma.mk i) fun _ _ _ _ h ↦ by cases h; rfl
      have hmap : Ki.map ⟨Sigma.mk i, sigma_mk_injective⟩ = K := by
        ext ⟨j, v⟩
        by_cases hji : j = i
        · subst hji
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sigma.mk.inj_iff,
            heq_eq_eq, true_and, exists_eq_right]
          exact Finset.mem_preimage
        · simp only [Ki, Finset.mem_map, Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨u, _, hEq⟩ ↦ (hji (congrArg Sigma.fst hEq).symm).elim, fun hjv ↦ ?_⟩
          exact False.elim (not_disjointUnion_adj_of_ne G (Ne.symm hji)
            (hK hi hjv (fun h ↦ hji (congrArg Sigma.fst h).symm)))
      have hKi : (G i).IsClique (Ki : Set (W i)) := fun u hu v hv huv ↦
        (disjointUnion_adj_mk_mk G i u v).mp (hK (Finset.mem_preimage.mp hu)
          (Finset.mem_preimage.mp hv) (fun h ↦ huv (by cases h; rfl)))
      rw [← hmap, Finset.sum_map]
      exact (hw i).sum_le_one hKi

/-- Additivity of the fractional packing number across a finite indexed disjoint union. -/
theorem fractionalPackingNumber_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (disjointUnion G).fractionalPackingNumber = ∑ i : ι, (G i).fractionalPackingNumber := by
  classical
  refine le_antisymm ?_ ?_
  · refine fractionalPackingNumber_le_of_forall fun w hw ↦ ?_
    have hfib := (isCliqueFeasible_disjointUnion_iff G w).mp hw
    rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun i _ ↦ le_fractionalPackingNumber_of_isCliqueFeasible (hfib i)
  · choose w hw_feas hw_sum using fun i : ι ↦
      (G i).exists_isCliqueFeasible_eq_fractionalPackingNumber
    let Wfn : (Σ i, W i) → ℝ := fun x ↦ w x.1 x.2
    have hW : (disjointUnion G).IsCliqueFeasible Wfn :=
      (isCliqueFeasible_disjointUnion_iff G Wfn).mpr hw_feas
    have htot : ∑ x : Σ i, W i, Wfn x = ∑ i : ι, (G i).fractionalPackingNumber := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ hw_sum i
    exact htot ▸ le_fractionalPackingNumber_of_isCliqueFeasible hW

/-- Additivity of the clique cover number across a binary disjoint sum `G ⊕g H` (on arbitrary,
possibly infinite vertex types), via complete-join chromatic additivity on `(G ⊕g H)ᶜ`. -/
theorem cliqueCoverNumber_sum_eq_add {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    cliqueCoverNumber (G ⊕g H) = cliqueCoverNumber G + cliqueCoverNumber H := by
  let A : Set (V ⊕ W) := Set.range Sum.inl
  let B : Set (V ⊕ W) := Set.range Sum.inr
  have huniv : A ∪ B = Set.univ := by ext (v | u) <;> simp [A, B]
  have hcomp : (G ⊕g H)ᶜ.IsCompleteBetween A B := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [compl_sum_eq_completeJoin_compl]
    exact completeJoin_adj_inl_inr Gᶜ Hᶜ u v
  let isoA : Gᶜ ≃g (G ⊕g H)ᶜ.induce A :=
    { toFun := fun u ↦ ⟨.inl u, u, rfl⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl u => u
        | .inr _ => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ match x with
        | .inl _ => rfl
        | .inr _ => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
      map_rel_iff' := fun {u v} ↦ by simp [compl_adj] }
  let isoB : Hᶜ ≃g (G ⊕g H)ᶜ.induce B :=
    { toFun := fun u ↦ ⟨.inr u, u, rfl⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl _ => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
        | .inr u => u
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ match x with
        | .inl _ => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
        | .inr _ => rfl
      map_rel_iff' := fun {u v} ↦ by simp [compl_adj] }
  rw [cliqueCoverNumber_def, cliqueCoverNumber_def, cliqueCoverNumber_def,
    chromaticNumber_eq_add_of_isCompleteBetween huniv hcomp,
    ← chromaticNumber_congr isoA, ← chromaticNumber_congr isoB]

/-- Finite `toNat` additivity of the clique cover number across a binary disjoint sum `G ⊕g H`. -/
theorem toNat_cliqueCoverNumber_sum_eq_add {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (cliqueCoverNumber (G ⊕g H)).toNat =
      (cliqueCoverNumber G).toNat + (cliqueCoverNumber H).toNat := by
  rw [cliqueCoverNumber_sum_eq_add,
    ENat.toNat_add (cliqueCoverNumber_ne_top_of_finite G) (cliqueCoverNumber_ne_top_of_finite H)]

private lemma cliqueCoverNumber_disjointUnion_finset {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (s : Finset ι) :
    cliqueCoverNumber (disjointUnion fun i : s ↦ G i.1) = ∑ i ∈ s, cliqueCoverNumber (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, cliqueCoverNumber_def]
    have : IsEmpty (Σ i : (∅ : Finset ι), W i) := ⟨fun x ↦ Finset.notMem_empty x.1.1 x.1.2⟩
    exact chromaticNumber_eq_zero_of_isEmpty
  | insert a s ha ih =>
    have hiso :
        G a ⊕g disjointUnion (fun i : s ↦ G i.1) ≃g
          disjointUnion (fun i : ↥(insert a s) ↦ G i.1) :=
      { toFun := fun
          | .inl u => ⟨⟨a, Finset.mem_insert_self a s⟩, u⟩
          | .inr ⟨⟨i, hi⟩, u⟩ => ⟨⟨i, Finset.mem_insert_of_mem hi⟩, u⟩
        invFun := fun ⟨⟨i, hi⟩, u⟩ ↦
          if h : i = a then .inl (h ▸ u)
          else .inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩, u⟩
        left_inv := by
          rintro (u | ⟨⟨i, hi⟩, u⟩)
          · simp
          · have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
            simp [hne]
        right_inv := by
          rintro ⟨⟨i, hi⟩, u⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        map_rel_iff' := by
          rintro (u | ⟨⟨i, hi⟩, u⟩) (v | ⟨⟨j, hj⟩, v⟩)
          · simp
          · refine ⟨fun ⟨h, _⟩ ↦ ?_, fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h)⟩
            have hval : a = j := congrArg Subtype.val h
            exact False.elim (ha (hval ▸ hj))
          · refine ⟨fun ⟨h, _⟩ ↦ ?_, fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm)⟩
            have hval : i = a := congrArg Subtype.val h
            exact False.elim (ha (hval ▸ hi))
          · by_cases hij : i = j
            · subst hij; simp
            · simp [hij] }
    rw [← PaperLib.SimpleGraph.Iso.cliqueCoverNumber_eq hiso, cliqueCoverNumber_sum_eq_add, ih,
      Finset.sum_insert ha]

/-- Additivity of the clique cover number across a finite indexed disjoint union. -/
theorem cliqueCoverNumber_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) :
    cliqueCoverNumber (disjointUnion G) = ∑ i : ι, cliqueCoverNumber (G i) := by
  classical
  have hiso : disjointUnion G ≃g disjointUnion (fun i : (Finset.univ : Finset ι) ↦ G i.1) :=
    { toFun := fun ⟨i, u⟩ ↦ ⟨⟨i, Finset.mem_univ i⟩, u⟩
      invFun := fun ⟨⟨i, _⟩, u⟩ ↦ ⟨i, u⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨i, u⟩ ⟨j, v⟩
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij] }
  rw [PaperLib.SimpleGraph.Iso.cliqueCoverNumber_eq hiso, cliqueCoverNumber_disjointUnion_finset]

/-- Finite `toNat` additivity of the clique cover number across an indexed disjoint union. -/
theorem toNat_cliqueCoverNumber_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (cliqueCoverNumber (disjointUnion G)).toNat = ∑ i : ι, (cliqueCoverNumber (G i)).toNat := by
  rw [cliqueCoverNumber_disjointUnion,
    ENat.toNat_sum fun i _ ↦ cliqueCoverNumber_ne_top_of_finite (G i)]

end FunctorialityAndAdditivity

/-! ### 3. Domain-Authentic Witnesses -/

section Witnesses

private def cycleGraphFiveComplIso : (cycleGraph 5)ᶜ ≃g cycleGraph 5 where
  toFun x := 2 * x
  invFun x := 3 * x
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide
  map_rel_iff' {u v} := by
    simp only [compl_adj]
    revert u v
    decide

/-- The complete graph `K_3` on `Fin 3` has fractional packing number `1`. -/
theorem fractionalPackingNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).fractionalPackingNumber = 1 :=
  fractionalPackingNumber_top_of_nonempty

/-- The `5`-cycle `cycleGraph 5` has fractional packing number `5 / 2`, computed from its
self-complementarity isomorphism `(cycleGraph 5)ᶜ ≃g cycleGraph 5`. -/
theorem fractionalPackingNumber_cycleGraph_five :
    (cycleGraph 5).fractionalPackingNumber = 5 / 2 := by
  rw [fractionalPackingNumber_eq_compl_fractionalChromaticNumber,
    cycleGraphFiveComplIso.fractionalChromaticNumber_eq,
    fractionalChromaticNumber_cycleGraph_five]

/-- Explicit positive and negative clique-feasibility witnesses on `cycleGraph 5`: the uniform
`1 / 2` weighting is clique-feasible, whereas the constant `1` weighting fails on the edge
`{0, 1}`. -/
theorem exists_isCliqueFeasible_and_not_cycleGraph_five :
    (∃ w : Fin 5 → ℝ, (cycleGraph 5).IsCliqueFeasible w) ∧
    (∃ w : Fin 5 → ℝ, ¬ (cycleGraph 5).IsCliqueFeasible w) := by
  refine ⟨⟨fun _ ↦ (1 / 2 : ℝ), ⟨fun _ ↦ by norm_num, fun K hK ↦ ?_⟩⟩,
    ⟨fun _ ↦ (1 : ℝ), fun h ↦ ?_⟩⟩
  · have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj a c ∧ (cycleGraph 5).Adj b c) := by
      decide
    have hcard : K.card ≤ 2 := by
      by_contra! hgt
      obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ K.card)
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hK'card
      have hK'cl : (cycleGraph 5).IsClique (({a, b, c} : Finset (Fin 5)) : Set (Fin 5)) :=
        fun _ hx _ hy hxy ↦ hK (hK'sub hx) (hK'sub hy) hxy
      exact htri a b c hab hac hbc
        ⟨hK'cl (by simp) (by simp) hab, hK'cl (by simp) (by simp) hac,
          hK'cl (by simp) (by simp) hbc⟩
    have hcardR : (K.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    calc
      ∑ _v ∈ K, (1 / 2 : ℝ) = (K.card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1 / 2) := by linarith
      _ = 1 := by norm_num
  · have hcl : (cycleGraph 5).IsClique (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
      rw [isClique_iff]
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · decide
      · decide
      · exact (hab rfl).elim
    have hle := h.sum_le_one hcl
    have hsum : ∑ _v ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) = 2 := by
      rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
      norm_num
    linarith

/-- Concrete separation of the sandwich chain `α(C_5) < α*(C_5) < θ(C_5)` on `cycleGraph 5`:
`α(C_5) = 2`, `α*(C_5) = 5 / 2`, and `θ(C_5) = 3`. -/
theorem indepNum_lt_fractionalPackingNumber_lt_cliqueCoverNumber_cycleGraph_five :
    (cycleGraph 5).indepNum = 2 ∧
    (cycleGraph 5).fractionalPackingNumber = 5 / 2 ∧
    cliqueCoverNumber (cycleGraph 5) = 3 := by
  refine ⟨?_, fractionalPackingNumber_cycleGraph_five, ?_⟩
  · refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
      have hle : ∀ S : Finset (Fin 5),
          (∀ a ∈ S, ∀ b ∈ S, ¬ (cycleGraph 5).Adj a b) → S.card ≤ 2 := by
        decide
      rw [← hS.card_eq]
      exact hle S fun a ha b hb hadj ↦ hS.isIndepSet ha hb hadj.ne hadj
    · have hind : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        revert a b ha hb hab hadj
        decide
      simpa using hind.card_le_indepNum
  · rw [cliqueCoverNumber_def, chromaticNumber_congr cycleGraphFiveComplIso]
    have hle : (cycleGraph 5).chromaticNumber ≤ 3 := by
      let f : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]
      have hf : ∀ u v : Fin 5, (cycleGraph 5).Adj u v → f u ≠ f v := by decide
      exact (Coloring.mk f fun {u v} ↦ hf u v).colorable.chromaticNumber_le
    have hnot2 : ¬ (cycleGraph 5).Colorable 2 := by
      rintro ⟨c⟩
      have hbad : ∀ f : Fin 5 → Fin 2, ∃ u v : Fin 5, (cycleGraph 5).Adj u v ∧ f u = f v := by
        decide
      obtain ⟨u, v, hadj, heq⟩ := hbad c
      exact c.valid hadj heq
    have hgt2 : (2 : ℕ∞) < (cycleGraph 5).chromaticNumber := by
      by_contra! hle2
      exact hnot2 (chromaticNumber_le_iff_colorable.mp hle2)
    have hge3 : (3 : ℕ∞) ≤ (cycleGraph 5).chromaticNumber := Order.add_one_le_of_lt hgt2
    exact le_antisymm hle hge3

/-- Concrete set-intersection presentation of `cycleGraph 5` using the five `2`-element arcs
`{i, i + 1}` in `Fin 5`. -/
theorem setIntersectionGraph_arcs_eq_cycleGraph_five :
    setIntersectionGraph (fun i : Fin 5 ↦ ({i, i + 1} : Set (Fin 5))) = cycleGraph 5 := by
  ext u v
  simp only [setIntersectionGraph_adj, Set.Nonempty, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert u v
  decide

end Witnesses

end SimpleGraph
