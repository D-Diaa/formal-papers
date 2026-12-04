module

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring

/-!
# Edge-Set Perfect Matchings, Cut-Parity Invariance, and Shortcut Tree Matchings

This module formalizes edge-set perfect matchings on simple graphs
(`PaperLib.SimpleGraph.IsEdgePerfectMatching`), minimum-weight perfect matchings
(`PaperLib.SimpleGraph.IsMinWeightEdgePerfectMatching`), equivalence with Mathlib's subgraph
matching API (`PaperLib.SimpleGraph.isPerfectMatching_toMatchingSubgraph_iff`), the cut-parity
invariance law (`PaperLib.SimpleGraph.card_filter_crosses_mod_two_eq`) showing that every perfect
matching crosses any vertex cut with the same parity as the cut size, uniqueness of tree perfect
matchings (`PaperLib.SimpleGraph.mem_isEdgePerfectMatching_of_isTree_iff`), and the constructive
shortcut tree matching theorem (`PaperLib.SimpleGraph.exists_shortcutMatching_of_tree`) showing
that every spanning tree on an even vertex set yields a complete-graph perfect matching of weight
at most the tree weight under any triangle-inequality weight function.

## Main definitions

- `PaperLib.SimpleGraph.IsEdgePerfectMatching`: edge-set perfect matchings on `SimpleGraph V`.
- `PaperLib.SimpleGraph.matchingWeight`: total edge weight of a matching `M : Finset (Sym2 V)`.
- `PaperLib.SimpleGraph.IsMinWeightEdgePerfectMatching`: minimum-weight edge-set perfect
  matchings.
- `PaperLib.SimpleGraph.toMatchingSubgraph`: spanning subgraph induced by an edge subset.

## Main results

- `PaperLib.SimpleGraph.isPerfectMatching_toMatchingSubgraph_iff`: equivalence with
  `SimpleGraph.Subgraph.IsPerfectMatching`.
- `PaperLib.SimpleGraph.IsEdgePerfectMatching.even_card`,
  `PaperLib.SimpleGraph.IsEdgePerfectMatching.two_mul_card`: vertex-count identities on finite
  graphs.
- `PaperLib.SimpleGraph.card_filter_crosses_mod_two_eq`,
  `PaperLib.SimpleGraph.card_filter_crosses_mod_two_eq_of_isEdgePerfectMatching`,
  `PaperLib.SimpleGraph.odd_card_filter_crosses_iff`: cut-parity invariance across all perfect
  matchings.
- `PaperLib.SimpleGraph.mem_isEdgePerfectMatching_of_isTree_iff`,
  `PaperLib.SimpleGraph.IsSpanningTree.subsingleton_isEdgePerfectMatching`: fundamental cut
  characterization and uniqueness of tree matchings.
- `PaperLib.SimpleGraph.exists_shortcutMatching_of_tree`: shortcut matching bound on any
  even-order spanning tree under triangle-inequality weights.

## References

- L. Lovász and M. D. Plummer (2009), *Matching Theory*, AMS Chelsea Publishing, Providence, RI,
  doi:10.1090/chel/367.
- B. Korte and J. Vygen (2012), *Combinatorial Optimization: Theory and Algorithms*, 5th ed.,
  Algorithms and Combinatorics **21**, Springer, doi:10.1007/978-3-642-24488-9.
- J. Edmonds (1965), *Paths, trees, and flowers*, Canadian Journal of Mathematics **17**,
  449–467, doi:10.4153/cjm-1965-045-4.
-/

public section

namespace PaperLib.SimpleGraph

open scoped BigOperators
open _root_.SimpleGraph

section MatchingDefs

variable {V : Type*}

/-- An edge subset `M : Finset (Sym2 V)` is a perfect matching of `G : SimpleGraph V` if every
edge of `M` belongs to `G` and every vertex of `V` is incident to a unique edge in `M`. -/
def IsEdgePerfectMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (M : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ v : V, ∃! e ∈ M, v ∈ e

/-- Characterization of `PaperLib.SimpleGraph.IsEdgePerfectMatching`. -/
@[grind =]
lemma isEdgePerfectMatching_iff (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsEdgePerfectMatching G M ↔ (M : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ v : V, ∃! e ∈ M, v ∈ e := by
  exact Iff.rfl

/-- Total weight $\sum_{e \in M} w(e)$ of an edge set `M` with respect to `w : Sym2 V → ℕ`. -/
@[expose]
def matchingWeight (w : Sym2 V → ℕ) (M : Finset (Sym2 V)) : ℕ :=
  ∑ e ∈ M, w e

@[simp]
lemma matchingWeight_empty (w : Sym2 V → ℕ) : matchingWeight w ∅ = 0 :=
  Finset.sum_empty

@[simp]
lemma matchingWeight_insert [DecidableEq V] {w : Sym2 V → ℕ} {e : Sym2 V}
    {M : Finset (Sym2 V)} (he : e ∉ M) :
    matchingWeight w (insert e M) = w e + matchingWeight w M :=
  Finset.sum_insert he

/-- `M` is a minimum-weight edge perfect matching of `(G, w)` if it is an edge perfect matching of
`G` minimizing `matchingWeight w`. -/
def IsMinWeightEdgePerfectMatching (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (M : Finset (Sym2 V)) : Prop :=
  IsEdgePerfectMatching G M ∧
    ∀ M' : Finset (Sym2 V), IsEdgePerfectMatching G M' →
      matchingWeight w M ≤ matchingWeight w M'

/-- Characterization of `PaperLib.SimpleGraph.IsMinWeightEdgePerfectMatching`. -/
@[grind =]
lemma isMinWeightEdgePerfectMatching_iff (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (M : Finset (Sym2 V)) :
    IsMinWeightEdgePerfectMatching G w M ↔
      IsEdgePerfectMatching G M ∧
        ∀ M' : Finset (Sym2 V), IsEdgePerfectMatching G M' →
          matchingWeight w M ≤ matchingWeight w M' := by
  exact Iff.rfl

lemma IsEdgePerfectMatching.not_isDiag {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgePerfectMatching G M) {e : Sym2 V} (he : e ∈ M) : ¬e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (hM.1 he)

lemma IsEdgePerfectMatching.eq_of_mem_of_mem {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgePerfectMatching G M) {e₁ e₂ : Sym2 V} {v : V}
    (h₁ : e₁ ∈ M) (hv₁ : v ∈ e₁) (h₂ : e₂ ∈ M) (hv₂ : v ∈ e₂) : e₁ = e₂ :=
  (hM.2 v).unique ⟨h₁, hv₁⟩ ⟨h₂, hv₂⟩

/-- View an edge subset `M ⊆ G.edgeSet` as a spanning subgraph of `G`. -/
def toMatchingSubgraph (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : (M : Set (Sym2 V)) ⊆ G.edgeSet) : G.Subgraph where
  verts := Set.univ
  Adj u v := s(u, v) ∈ M
  adj_sub h := G.mem_edgeSet.mp (hM h)
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

@[simp]
lemma toMatchingSubgraph_verts (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : (M : Set (Sym2 V)) ⊆ G.edgeSet) :
    (toMatchingSubgraph G M hM).verts = Set.univ := by
  rfl

@[simp]
lemma toMatchingSubgraph_adj (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : (M : Set (Sym2 V)) ⊆ G.edgeSet) (u v : V) :
    (toMatchingSubgraph G M hM).Adj u v ↔ s(u, v) ∈ M := by
  exact Iff.rfl

/-- Exact equivalence between edge-set perfect matchings and Mathlib's
`SimpleGraph.Subgraph.IsPerfectMatching`. -/
theorem isPerfectMatching_toMatchingSubgraph_iff (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : (M : Set (Sym2 V)) ⊆ G.edgeSet) :
    (toMatchingSubgraph G M hM).IsPerfectMatching ↔ IsEdgePerfectMatching G M := by
  rw [Subgraph.isPerfectMatching_iff, isEdgePerfectMatching_iff]
  refine ⟨fun h ↦ ⟨hM, fun v ↦ ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩
  · obtain ⟨u, huv, hu⟩ := h v
    rw [toMatchingSubgraph_adj] at huv
    refine ⟨s(v, u), ⟨huv, Sym2.mem_mk_left v u⟩, fun e ⟨heM, hve⟩ ↦ ?_⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · rw [hu y ((toMatchingSubgraph_adj G M hM v y).mpr heM)]
      · rw [Sym2.eq_swap] at heM
        rw [Sym2.eq_swap, hu x ((toMatchingSubgraph_adj G M hM v x).mpr heM)]
  · obtain ⟨e, ⟨heM, hve⟩, heuniq⟩ := h v
    have hndiag : ¬e.IsDiag := G.not_isDiag_of_mem_edgeSet (hM heM)
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff] at hndiag
      cases Sym2.mem_iff.mp hve with
      | inl hvx =>
        subst hvx
        refine ⟨y, (toMatchingSubgraph_adj G M hM v y).mpr heM, fun z hz ↦ ?_⟩
        dsimp only [toMatchingSubgraph_adj] at hz
        have heq : s(v, z) = s(v, y) := heuniq s(v, z) ⟨hz, Sym2.mem_mk_left v z⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hvy, _⟩
        · rfl
        · exact absurd hvy hndiag
      | inr hvy =>
        subst hvy
        rw [Sym2.eq_swap] at heM
        refine ⟨x, (toMatchingSubgraph_adj G M hM v x).mpr heM, fun z hz ↦ ?_⟩
        dsimp only [toMatchingSubgraph_adj] at hz
        have heq : s(v, z) = s(x, v) := heuniq s(v, z) ⟨hz, Sym2.mem_mk_left v z⟩
        rw [Sym2.eq_swap (a := x) (b := v)] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hvx, _⟩
        · rfl
        · exact absurd hvx.symm hndiag

/-- Any finite graph admitting an edge-set perfect matching has an even number of vertices. -/
theorem IsEdgePerfectMatching.even_card [Fintype V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgePerfectMatching G M) : Even (Fintype.card V) :=
  ((isPerfectMatching_toMatchingSubgraph_iff G M hM.1).mpr hM).even_card

/-- Every edge-set perfect matching `M` on `[Fintype V]` satisfies `2 * M.card = Fintype.card V`. -/
theorem IsEdgePerfectMatching.two_mul_card [Fintype V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgePerfectMatching G M) : 2 * M.card = Fintype.card V := by
  classical
  have h1 : (∑ _e ∈ M, 2) = 2 * M.card := by simp [mul_comm]
  have h2 : (∑ e ∈ M, ∑ _v ∈ (Finset.univ.filter fun v : V ↦ v ∈ e), 1) = ∑ _e ∈ M, 2 := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hndiag : ¬e.IsDiag := hM.not_isDiag he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff] at hndiag
      have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ s(x, y)) = {x, y} := by
        ext v
        simp [Sym2.mem_iff]
      rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair hndiag]
  have h3 : (∑ e ∈ M, ∑ v ∈ (Finset.univ.filter fun v : V ↦ v ∈ e), 1) =
      ∑ e ∈ M, ∑ v : V, (if v ∈ e then 1 else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_filter]
  have h4 : (∑ v : V, ∑ e ∈ M, (if v ∈ e then 1 else 0)) = Fintype.card V := by
    have hv1 : ∀ v : V, (∑ e ∈ M, (if v ∈ e then 1 else 0)) = 1 := fun v ↦ by
      obtain ⟨e₀, ⟨he₀M, hve₀⟩, huniq⟩ := hM.2 v
      rw [Finset.sum_eq_single e₀]
      · simp [hve₀]
      · intro e heM hene
        have hnot : v ∉ e := fun hve ↦ hene (huniq e ⟨heM, hve⟩)
        simp [hnot]
      · intro hnot
        exact absurd he₀M hnot
    simp [hv1]
  rw [← h1, ← h2, h3, Finset.sum_comm, h4]

end MatchingDefs

section CutParity

variable {V : Type*}

private lemma sum_filter_crosses_eq
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsEdgePerfectMatching G M)
    (S : Finset V)
    [DecidablePred fun e : Sym2 V ↦ e.Crosses (S : Set V)]
    [DecidablePred fun e : Sym2 V ↦ ∃ x y : V, e = s(x, y) ∧ x ∈ S ∧ y ∈ S] :
    2 * (M.filter fun e : Sym2 V ↦ ∃ x y : V, e = s(x, y) ∧ x ∈ S ∧ y ∈ S).card +
        (M.filter fun e : Sym2 V ↦ e.Crosses (S : Set V)).card =
      S.card := by
  classical
  have hdouble :
      (∑ e ∈ M, ∑ v ∈ S, (if v ∈ e then 1 else 0)) = S.card := by
    rw [Finset.sum_comm]
    have hv1 : ∀ v ∈ S, (∑ e ∈ M, (if v ∈ e then 1 else 0)) = 1 := fun v _ ↦ by
      obtain ⟨e₀, ⟨he₀M, hve₀⟩, huniq⟩ := hM.2 v
      rw [Finset.sum_eq_single e₀]
      · simp [hve₀]
      · intro e heM hene
        have hnot : v ∉ e := fun hve ↦ hene (huniq e ⟨heM, hve⟩)
        simp [hnot]
      · intro hnot
        exact absurd he₀M hnot
    rw [Finset.sum_congr rfl hv1, Finset.sum_const, smul_eq_mul, mul_one]
  have hedge : ∀ e ∈ M,
      (∑ v ∈ S, (if v ∈ e then 1 else 0)) =
        2 * (if (∃ x y : V, e = s(x, y) ∧ x ∈ S ∧ y ∈ S) then 1 else 0) +
          (if e.Crosses (S : Set V) then 1 else 0) := by
    intro e heM
    have hndiag : ¬e.IsDiag := hM.not_isDiag heM
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff] at hndiag
      have hsplit : (∑ v ∈ S, (if v ∈ s(x, y) then 1 else 0)) =
          (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
        have hpt : ∀ v ∈ S, (if v ∈ s(x, y) then 1 else 0) =
            (if v = x then 1 else 0) + (if v = y then 1 else 0) := fun v _ ↦ by
          by_cases hvx : v = x <;> by_cases hvy : v = y
          · exact absurd (hvx.symm.trans hvy) hndiag
          · simp [Sym2.mem_iff, hvx, hvx ▸ hvy]
          · simp [Sym2.mem_iff, hvy, hvy ▸ hvx]
          · simp [Sym2.mem_iff, hvx, hvy]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
      rw [hsplit]
      have hboth : (∃ a b : V, s(x, y) = s(a, b) ∧ a ∈ S ∧ b ∈ S) ↔ (x ∈ S ∧ y ∈ S) := by
        refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨x, y, rfl, hx, hy⟩⟩
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, hb⟩
        · exact ⟨hb, ha⟩
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · have h1 : ∃ a b : V, s(x, y) = s(a, b) ∧ a ∈ S ∧ b ∈ S := hboth.mpr ⟨hx, hy⟩
        have h2 : ¬s(x, y).Crosses (S : Set V) := by simp [Sym2.crosses_mk_iff, hx, hy]
        simp only [hx, hy, h1, h2, ↓reduceIte]
      · have h1 : ¬∃ a b : V, s(x, y) = s(a, b) ∧ a ∈ S ∧ b ∈ S := by
          rw [hboth]; exact fun h ↦ hy h.2
        have h2 : s(x, y).Crosses (S : Set V) := by simp [Sym2.crosses_mk_iff, hx, hy]
        simp only [hx, hy, h1, h2, ↓reduceIte]
      · have h1 : ¬∃ a b : V, s(x, y) = s(a, b) ∧ a ∈ S ∧ b ∈ S := by
          rw [hboth]; exact fun h ↦ hx h.1
        have h2 : s(x, y).Crosses (S : Set V) := by simp [Sym2.crosses_mk_iff, hx, hy]
        simp only [hx, hy, h1, h2, ↓reduceIte]
      · have h1 : ¬∃ a b : V, s(x, y) = s(a, b) ∧ a ∈ S ∧ b ∈ S := by
          rw [hboth]; exact fun h ↦ hx h.1
        have h2 : ¬s(x, y).Crosses (S : Set V) := by simp [Sym2.crosses_mk_iff, hx, hy]
        simp only [hx, hy, h1, h2, ↓reduceIte]
  rw [Finset.sum_congr rfl hedge, Finset.sum_add_distrib, ← Finset.mul_sum] at hdouble
  simpa [Finset.sum_boole] using hdouble

/-- **Matching Cut-Parity Invariance Theorem**: for any edge-set perfect matching `M` of `G` and
any vertex subset `S : Finset V`, the number of matching edges crossing `S` has the same parity as
`S.card`. -/
theorem card_filter_crosses_mod_two_eq {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgePerfectMatching G M) (S : Finset V)
    [DecidablePred fun e : Sym2 V ↦ e.Crosses (S : Set V)] :
    (M.filter fun e ↦ e.Crosses (S : Set V)).card % 2 = S.card % 2 := by
  classical
  have h := sum_filter_crosses_eq hM S
  rw [Finset.filter_congr_decidable] at h
  omega

/-- Every two perfect matchings on the same vertex set `V` cross every cut `S : Finset V` the
same number of times modulo $2$. -/
theorem card_filter_crosses_mod_two_eq_of_isEdgePerfectMatching
    {G₁ G₂ : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : IsEdgePerfectMatching G₁ M₁) (hM₂ : IsEdgePerfectMatching G₂ M₂)
    (S : Finset V) [DecidablePred fun e : Sym2 V ↦ e.Crosses (S : Set V)] :
    (M₁.filter fun e ↦ e.Crosses (S : Set V)).card % 2 =
      (M₂.filter fun e ↦ e.Crosses (S : Set V)).card % 2 := by
  rw [card_filter_crosses_mod_two_eq hM₁ S, card_filter_crosses_mod_two_eq hM₂ S]

/-- Oddness equivalence for matching cut crossings: `M` crosses `S` an odd number of times iff
`S.card` is odd. -/
theorem odd_card_filter_crosses_iff {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgePerfectMatching G M) (S : Finset V)
    [DecidablePred fun e : Sym2 V ↦ e.Crosses (S : Set V)] :
    Odd (M.filter fun e ↦ e.Crosses (S : Set V)).card ↔ Odd S.card := by
  rw [Nat.odd_iff, Nat.odd_iff, card_filter_crosses_mod_two_eq hM S]

/-- **Fundamental Cut Characterization of Tree Matchings**: in any spanning tree `T` of
`(⊤ : SimpleGraph V)` admitting an edge-set perfect matching `M`, an edge `s(u, v) ∈ T` belongs to
`M` if and only if the side `edgeSide u v` has odd cardinality. -/
theorem mem_isEdgePerfectMatching_of_isTree_iff [Fintype V] {T M : Finset (Sym2 V)}
    (hT : (⊤ : SimpleGraph V).IsSpanningTree (T : Set (Sym2 V)))
    (hM : IsEdgePerfectMatching (fromEdgeSet (T : Set (Sym2 V))) M)
    {u v : V} (huv : s(u, v) ∈ T) :
    s(u, v) ∈ M ↔ Odd ((fromEdgeSet (T : Set (Sym2 V))).edgeSide u v).card := by
  classical
  let H := fromEdgeSet (T : Set (Sym2 V))
  have hedge : H.edgeSet = (T : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
    exact Set.disjoint_left.mpr fun _ he ↦ (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (hT.1 he)
  have hadj : H.Adj u v := by
    rw [← mem_edgeSet, hedge]
    exact huv
  rw [← odd_card_filter_crosses_iff hM (H.edgeSide u v)]
  by_cases hmem : s(u, v) ∈ M
  · have hfilt : (M.filter fun e ↦ e.Crosses (H.edgeSide u v : Set V)) = {s(u, v)} := by
      ext e
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨heM, hcr⟩ ↦ ?_, ?_⟩
      · have heH : e ∈ H.edgeSet := hM.1 heM
        exact (hT.2.mem_and_crosses_edgeSide_iff_eq hadj heH).mp hcr
      · rintro rfl
        have huvH : s(u, v) ∈ H.edgeSet := by rw [hedge]; exact huv
        exact ⟨hmem, (hT.2.mem_and_crosses_edgeSide_iff_eq hadj huvH).mpr rfl⟩
    simp [hmem, hfilt]
  · have hfilt : (M.filter fun e ↦ e.Crosses (H.edgeSide u v : Set V)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e heM hcr
      have heH : e ∈ H.edgeSet := hM.1 heM
      have heq := (hT.2.mem_and_crosses_edgeSide_iff_eq hadj heH).mp hcr
      exact hmem (heq ▸ heM)
    simp [hmem, hfilt]

/-- Any spanning tree `T` of `(⊤ : SimpleGraph V)` has at most one edge-set perfect matching. -/
theorem IsSpanningTree.subsingleton_isEdgePerfectMatching [Finite V] {T M₁ M₂ : Finset (Sym2 V)}
    (hT : (⊤ : SimpleGraph V).IsSpanningTree (T : Set (Sym2 V)))
    (hM₁ : IsEdgePerfectMatching (fromEdgeSet (T : Set (Sym2 V))) M₁)
    (hM₂ : IsEdgePerfectMatching (fromEdgeSet (T : Set (Sym2 V))) M₂) :
    M₁ = M₂ := by
  cases nonempty_fintype V
  have hedge : (fromEdgeSet (T : Set (Sym2 V))).edgeSet = (T : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
    exact Set.disjoint_left.mpr fun _ he ↦ (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (hT.1 he)
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have hu : s(u, v) ∈ T := by rw [← Finset.mem_coe, ← hedge]; exact hM₁.1 h1
      exact (mem_isEdgePerfectMatching_of_isTree_iff hT hM₂ hu).mpr
        ((mem_isEdgePerfectMatching_of_isTree_iff hT hM₁ hu).mp h1)
    · have hu : s(u, v) ∈ T := by rw [← Finset.mem_coe, ← hedge]; exact hM₂.1 h2
      exact (mem_isEdgePerfectMatching_of_isTree_iff hT hM₁ hu).mpr
        ((mem_isEdgePerfectMatching_of_isTree_iff hT hM₂ hu).mp h2)

end CutParity

section ShortcutTreeMatching

variable {V : Type*} [Fintype V] [DecidableEq V]

private def IsSubtreeOn (T : Finset (Sym2 V)) (S : Finset V) : Prop :=
  (∀ e ∈ T, ∀ x ∈ e, x ∈ S) ∧
    (∀ e ∈ T, ¬e.IsDiag) ∧
    ((fromEdgeSet (T : Set (Sym2 V))).induce (S : Set V)).IsTree

omit [DecidableEq V] in
private lemma isSubtreeOn_univ {T : Finset (Sym2 V)}
    (hT : (⊤ : SimpleGraph V).IsSpanningTree (T : Set (Sym2 V))) :
    IsSubtreeOn T Finset.univ := by
  refine ⟨fun _ _ x _ ↦ Finset.mem_univ x,
    fun _ he ↦ (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (hT.1 he), ?_⟩
  let eIso : ((fromEdgeSet (T : Set (Sym2 V))).induce ((Finset.univ : Finset V) : Set V)) ≃g
      fromEdgeSet (T : Set (Sym2 V)) :=
    { toFun := Subtype.val
      invFun := fun (x : V) ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact eIso.isTree_iff.mpr hT.2

omit [Fintype V] [DecidableEq V] in
private lemma isAcyclic_induce_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    (U : Set V) : (G.induce U).IsAcyclic := by
  intro _ c hc
  exact hG (c.map (Embedding.induce U : G.induce U ↪g G).toHom)
    (hc.map (Embedding.induce U : G.induce U ↪g G).injective)

omit [Fintype V] [DecidableEq V] in
private lemma exists_adj_of_walk_ne {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : x ≠ y → ∃ w : V, G.Adj y w ∧ G.Reachable x w := by
  induction p with
  | nil => intro h; exact absurd rfl h
  | @cons u v z huv _ ih =>
    intro _
    by_cases hvz : v = z
    · subst hvz
      exact ⟨u, huv.symm, .refl u⟩
    · obtain ⟨w, hzw, hvw⟩ := ih hvz
      exact ⟨w, hzw, huv.reachable.trans hvw⟩

private lemma isSubtreeOn_edgeSide {T : Finset (Sym2 V)} {S : Finset V}
    (hTS : IsSubtreeOn T S) {u r : V} {huS : u ∈ S} {hrS : r ∈ S}
    (_hur : ((fromEdgeSet (T : Set (Sym2 V))).induce (S : Set V)).Adj ⟨u, huS⟩ ⟨r, hrS⟩) :
    let G := (fromEdgeSet (T : Set (Sym2 V))).induce (S : Set V)
    let C : Finset V := (G.edgeSide ⟨u, huS⟩ ⟨r, hrS⟩).map ⟨Subtype.val, Subtype.val_injective⟩
    IsSubtreeOn (T.filter fun e ↦ ∀ x ∈ e, x ∈ C) C := by
  intro G C
  have hsub : ∀ x ∈ C, x ∈ S := by
    intro x hx
    obtain ⟨⟨y, hyS⟩, _, rfl⟩ := Finset.mem_map.mp hx
    exact hyS
  refine ⟨fun e he x hx ↦ (Finset.mem_filter.mp he).2 x hx,
    fun e he ↦ hTS.2.1 e (Finset.mem_filter.mp he).1, ?_⟩
  let T' := T.filter fun e ↦ ∀ x ∈ e, x ∈ C
  let H' := (fromEdgeSet (T' : Set (Sym2 V))).induce (C : Set V)
  have hadj_iff : ∀ x y : C, H'.Adj x y ↔ G.Adj ⟨x.1, hsub x.1 x.2⟩ ⟨y.1, hsub y.1 y.2⟩ := by
    intro x y
    simp only [H', G, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
      T', Finset.mem_filter]
    refine ⟨fun ⟨⟨heT, _⟩, hne⟩ ↦ ⟨heT, hne⟩, fun ⟨heT, hne⟩ ↦ ⟨⟨heT, fun z hz ↦ ?_⟩, hne⟩⟩
    rcases Sym2.mem_iff.mp hz with hzx | hzy
    · exact hzx ▸ x.2
    · exact hzy ▸ y.2
  let equivSide : H' ≃g G.induce (G.edgeSide ⟨u, huS⟩ ⟨r, hrS⟩ : Set S) :=
    { toFun := fun x ↦ ⟨⟨x.1, hsub x.1 x.2⟩, by
        rcases x with ⟨x, hxC⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxC
        exact hy⟩
      invFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := fun {x y} ↦ (hadj_iff x y).symm }
  rw [equivSide.isTree_iff]
  let _ : Nonempty (G.edgeSide ⟨u, huS⟩ ⟨r, hrS⟩ : Set S) :=
    ⟨⟨⟨u, huS⟩, G.self_mem_edgeSide ⟨u, huS⟩ ⟨r, hrS⟩⟩⟩
  refine ⟨Connected.mk fun x y ↦ ?_, isAcyclic_induce_of_isAcyclic hTS.2.2.isAcyclic _⟩
  have hx' : (G.deleteEdges {s(⟨u, huS⟩, ⟨r, hrS⟩)}).Reachable ⟨u, huS⟩ x.1 :=
    G.mem_edgeSide.mp x.2
  have hy' : (G.deleteEdges {s(⟨u, huS⟩, ⟨r, hrS⟩)}).Reachable ⟨u, huS⟩ y.1 :=
    G.mem_edgeSide.mp y.2
  obtain ⟨p⟩ := hx'.symm.trans hy'
  refine ⟨Walk.induce (G.edgeSide ⟨u, huS⟩ ⟨r, hrS⟩ : Set S)
    (p.mapLe (G.deleteEdges_le _)) fun z hz ↦ ?_⟩
  rw [SetLike.mem_coe, G.mem_edgeSide]
  have hz' : z ∈ p.support := by simpa using hz
  exact hx'.trans ⟨p.takeUntil z hz'⟩

omit [Fintype V] [DecidableEq V] in
private lemma walk_mem_of_disjoint {T_all TA TB : Finset (Sym2 V)} {A B : Finset V}
    (hT_all : ∀ e ∈ T_all, e ∈ TA ∨ e ∈ TB)
    (hTA : ∀ e ∈ TA, ∀ x ∈ e, x ∈ A) (hTB : ∀ e ∈ TB, ∀ x ∈ e, x ∈ B)
    (hAB : Disjoint A B) {x y : V}
    (q : (fromEdgeSet (T_all : Set (Sym2 V))).Walk x y) (hx : x ∈ A) : y ∈ A := by
  induction q with
  | nil => exact hx
  | cons hab _ ih =>
    simp only [fromEdgeSet_adj, Finset.mem_coe] at hab
    rcases hT_all _ hab.1 with h1 | h2
    · exact ih (hTA _ h1 _ (Sym2.mem_mk_right _ _))
    · exact absurd (hTB _ h2 _ (Sym2.mem_mk_left _ _)) (Finset.disjoint_left.mp hAB hx)

omit [Fintype V] [DecidableEq V] in
private lemma no_cycle_in_part {T_all TA TB : Finset (Sym2 V)} {A B : Finset V}
    (hT_all : ∀ e ∈ T_all, e ∈ TA ∨ e ∈ TB)
    (hTA : IsSubtreeOn TA A) (hTB : ∀ e ∈ TB, ∀ x ∈ e, x ∈ B)
    (hAB : Disjoint A B) {w : V} (hw : w ∈ A)
    (c : (fromEdgeSet (T_all : Set (Sym2 V))).Walk w w) (hc : c.IsCycle) : False := by
  classical
  have hc_sub : ∀ z ∈ c.support, z ∈ A := fun z hz ↦
    walk_mem_of_disjoint hT_all hTA.1 hTB hAB (c.takeUntil z hz) hw
  let ψ : (fromEdgeSet (T_all : Set (Sym2 V))).induce (A : Set V) →g
      (fromEdgeSet (TA : Set (Sym2 V))).induce (A : Set V) :=
    { toFun := id
      map_rel' := fun {a b} hab ↦ by
        simp only [induce_adj, fromEdgeSet_adj, Finset.mem_coe] at hab ⊢
        rcases hT_all _ hab.1 with h1 | h2
        · exact ⟨h1, hab.2⟩
        · exact absurd (hTB _ h2 a.1 (Sym2.mem_mk_left _ _)) (Finset.disjoint_left.mp hAB a.2) }
  let c₁ := (c.induce (A : Set V) hc_sub).map ψ
  have hc₁_edges : c₁.edges.map (Sym2.map Subtype.val) = c.edges := by
    have haux : ∀ {u v : V} (q : (fromEdgeSet (T_all : Set (Sym2 V))).Walk u v)
        (hq : ∀ z ∈ q.support, z ∈ A),
        ((q.induce (A : Set V) hq).map ψ).edges.map (Sym2.map Subtype.val) = q.edges := by
      intro u v q hq
      induction q with
      | nil => rfl
      | cons _ _ ih =>
        simp only [Walk.induce_cons, Walk.map_cons, Walk.edges_cons, List.map_cons]
        congr 1
        exact ih fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)
    exact haux c hc_sub
  have hsupp : c₁.support.map Subtype.val = c.support := by
    have haux : ∀ {u v : V} (q : (fromEdgeSet (T_all : Set (Sym2 V))).Walk u v)
        (hq : ∀ z ∈ q.support, z ∈ A),
        ((q.induce (A : Set V) hq).map ψ).support.map Subtype.val = q.support := by
      intro u v q hq
      induction q with
      | nil => rfl
      | cons _ _ ih =>
        simp only [Walk.induce_cons, Walk.map_cons, Walk.support_cons, List.map_cons]
        congr 1
        exact ih fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)
    exact haux c hc_sub
  have htail : c₁.support.tail.map Subtype.val = c.support.tail := by
    simpa [List.map_tail] using congrArg List.tail hsupp
  have hc₁ : c₁.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      exact List.Nodup.of_map (Sym2.map Subtype.val) (hc₁_edges ▸ hc.isTrail.edges_nodup)
    · rcases c with _ | ⟨_, _⟩
      · exact absurd Walk.Nil.nil hc.not_nil
      · simp [c₁]
    · exact List.Nodup.of_map Subtype.val (htail ▸ hc.support_nodup)
  exact hTA.2.2.isAcyclic c₁ hc₁

omit [Fintype V] in
private lemma isSubtreeOn_union_pair {T₁ T₂ : Finset (Sym2 V)} {S₁ S₂ : Finset V}
    (hT₁ : IsSubtreeOn T₁ S₁) (hT₂ : IsSubtreeOn T₂ S₂) (hdisj : Disjoint S₁ S₂)
    {u v : V} (hu : u ∈ S₁) (hv : v ∈ S₂) :
    IsSubtreeOn (T₁ ∪ T₂ ∪ {s(u, v)}) (S₁ ∪ S₂) := by
  have huv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj hu (heq ▸ hv)
  let T' : Finset (Sym2 V) := T₁ ∪ T₂ ∪ {s(u, v)}
  let S' : Finset V := S₁ ∪ S₂
  have hsub : ∀ e ∈ T', ∀ x ∈ e, x ∈ S' := by
    intro e he x hx
    simp only [T', Finset.mem_union, Finset.mem_singleton] at he
    rcases he with (h1 | h2) | rfl
    · exact Finset.mem_union_left S₂ (hT₁.1 e h1 x hx)
    · exact Finset.mem_union_right S₁ (hT₂.1 e h2 x hx)
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.mem_union_left S₂ hu
      · exact Finset.mem_union_right S₁ hv
  have hndiag : ∀ e ∈ T', ¬e.IsDiag := by
    intro e he
    simp only [T', Finset.mem_union, Finset.mem_singleton] at he
    rcases he with (h1 | h2) | rfl
    · exact hT₁.2.1 e h1
    · exact hT₂.2.1 e h2
    · exact mt Sym2.mk_isDiag_iff.mp huv
  let H := (fromEdgeSet (T' : Set (Sym2 V))).induce (S' : Set V)
  let _ : Nonempty (S' : Set V) := ⟨⟨u, Finset.mem_union_left S₂ hu⟩⟩
  refine ⟨hsub, hndiag, ⟨Connected.mk fun x y ↦ ?_, ?_⟩⟩
  · have hconn1 : ∀ a b : V, (ha : a ∈ S₁) → (hb : b ∈ S₁) →
        H.Reachable ⟨a, Finset.mem_union_left S₂ ha⟩ ⟨b, Finset.mem_union_left S₂ hb⟩ := by
      intro a b ha hb
      obtain ⟨p⟩ := hT₁.2.2.connected ⟨a, ha⟩ ⟨b, hb⟩
      let φ₁ : (fromEdgeSet (T₁ : Set (Sym2 V))).induce (S₁ : Set V) →g H :=
        { toFun := fun z ↦ ⟨z.1, Finset.mem_union_left S₂ z.2⟩
          map_rel' := fun {z w} hzw ↦ by
            simp only [H, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
              T', Finset.mem_union] at hzw ⊢
            exact ⟨Or.inl (Or.inl hzw.1), hzw.2⟩ }
      exact ⟨p.map φ₁⟩
    have hconn2 : ∀ a b : V, (ha : a ∈ S₂) → (hb : b ∈ S₂) →
        H.Reachable ⟨a, Finset.mem_union_right S₁ ha⟩ ⟨b, Finset.mem_union_right S₁ hb⟩ := by
      intro a b ha hb
      obtain ⟨p⟩ := hT₂.2.2.connected ⟨a, ha⟩ ⟨b, hb⟩
      let φ₂ : (fromEdgeSet (T₂ : Set (Sym2 V))).induce (S₂ : Set V) →g H :=
        { toFun := fun z ↦ ⟨z.1, Finset.mem_union_right S₁ z.2⟩
          map_rel' := fun {z w} hzw ↦ by
            simp only [H, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
              T', Finset.mem_union] at hzw ⊢
            exact ⟨Or.inl (Or.inr hzw.1), hzw.2⟩ }
      exact ⟨p.map φ₂⟩
    have hadj_uv : H.Adj ⟨u, Finset.mem_union_left S₂ hu⟩ ⟨v, Finset.mem_union_right S₁ hv⟩ := by
      simp only [H, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
        T', Finset.mem_union, Finset.mem_singleton]
      exact ⟨Or.inr trivial, huv⟩
    rcases Finset.mem_union.mp x.2 with hx1 | hx2 <;>
      rcases Finset.mem_union.mp y.2 with hy1 | hy2
    · exact hconn1 x.1 y.1 hx1 hy1
    · exact (hconn1 x.1 u hx1 hu).trans (hadj_uv.reachable.trans (hconn2 v y.1 hv hy2))
    · exact (hconn2 x.1 v hx2 hv).trans (hadj_uv.symm.reachable.trans (hconn1 u y.1 hu hy1))
    · exact hconn2 x.1 y.1 hx2 hy2
  · refine isAcyclic_induce_of_isAcyclic ?_ (S' : Set V)
    have heq : (T' : Set (Sym2 V)) =
        insert s(u, v) ((T₁ ∪ T₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e; simp [T', Or.comm]
    rw [heq, Set.insert_eq, fromEdgeSet_union, sup_comm]
    have hT12 : ∀ e ∈ T₁ ∪ T₂, e ∈ T₁ ∨ e ∈ T₂ := fun _ he ↦ Finset.mem_union.mp he
    have hT21 : ∀ e ∈ T₁ ∪ T₂, e ∈ T₂ ∨ e ∈ T₁ := fun _ he ↦ (Finset.mem_union.mp he).symm
    have hacyc12 : (fromEdgeSet ((T₁ ∪ T₂ : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
      intro w c hc
      by_cases hw1 : w ∈ S₁
      · exact no_cycle_in_part hT12 hT₁ hT₂.1 hdisj hw1 c hc
      · have hw2 : w ∈ S₂ := by
          have hadj := c.adj_snd hc.not_nil
          simp only [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_union] at hadj
          rcases hadj.1 with h1 | h2
          · exact absurd (hT₁.1 s(w, c.snd) h1 w (Sym2.mem_mk_left w c.snd)) hw1
          · exact hT₂.1 s(w, c.snd) h2 w (Sym2.mem_mk_left w c.snd)
        exact no_cycle_in_part hT21 hT₂ hT₁.1 hdisj.symm hw2 c hc
    refine hacyc12.sup_edge_of_not_reachable ?_
    rintro ⟨p⟩
    exact Finset.disjoint_left.mp hdisj (walk_mem_of_disjoint hT12 hT₁.1 hT₂.1 hdisj p hu) hv

private def CoversSubMatching (M : Finset (Sym2 V)) (S : Finset V) : Prop :=
  (∀ e ∈ M, ¬e.IsDiag ∧ ∀ x ∈ e, x ∈ S) ∧
    (∀ x ∈ S, ∃! e ∈ M, x ∈ e)

omit [Fintype V] [DecidableEq V] in
private lemma coversSubMatching_disjoint_of_mem {M₁ M₂ : Finset (Sym2 V)} {S₁ S₂ : Finset V}
    (h1 : CoversSubMatching M₁ S₁) (h2 : CoversSubMatching M₂ S₂) (hdisj : Disjoint S₁ S₂) :
    Disjoint M₁ M₂ := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact Finset.disjoint_left.mp hdisj
      ((h1.1 s(x, y) he1).2 x (Sym2.mem_mk_left x y))
      ((h2.1 s(x, y) he2).2 x (Sym2.mem_mk_left x y))

omit [Fintype V] in
private lemma coversSubMatching_union {M₁ M₂ : Finset (Sym2 V)} {S₁ S₂ : Finset V}
    (h1 : CoversSubMatching M₁ S₁) (h2 : CoversSubMatching M₂ S₂) (hdisj : Disjoint S₁ S₂) :
    CoversSubMatching (M₁ ∪ M₂) (S₁ ∪ S₂) := by
  refine ⟨fun e he ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_union.mp he with he1 | he2
    · exact ⟨(h1.1 e he1).1, fun z hz ↦ Finset.mem_union_left S₂ ((h1.1 e he1).2 z hz)⟩
    · exact ⟨(h2.1 e he2).1, fun z hz ↦ Finset.mem_union_right S₁ ((h2.1 e he2).2 z hz)⟩
  · rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨e₀, ⟨he₀, hxe₀⟩, huniq⟩ := h1.2 x hx1
      refine ⟨e₀, ⟨Finset.mem_union_left M₂ he₀, hxe₀⟩, fun e ⟨heU, hxe⟩ ↦ ?_⟩
      rcases Finset.mem_union.mp heU with he1 | he2
      · exact huniq e ⟨he1, hxe⟩
      · exact absurd ((h2.1 e he2).2 x hxe) (Finset.disjoint_left.mp hdisj hx1)
    · obtain ⟨e₀, ⟨he₀, hxe₀⟩, huniq⟩ := h2.2 x hx2
      refine ⟨e₀, ⟨Finset.mem_union_right M₁ he₀, hxe₀⟩, fun e ⟨heU, hxe⟩ ↦ ?_⟩
      rcases Finset.mem_union.mp heU with he1 | he2
      · exact absurd ((h1.1 e he1).2 x hxe) (Finset.disjoint_right.mp hdisj hx2)
      · exact huniq e ⟨he2, hxe⟩

private lemma edgeSide_filter_eq_map {T : Finset (Sym2 V)} {S : Finset V}
    (hTS : IsSubtreeOn T S) {v a : V} (hvS : v ∈ S) (haS : a ∈ S) :
    let H := fromEdgeSet (T : Set (Sym2 V))
    let G := H.induce (S : Set V)
    (H.edgeSide v a).filter (· ∈ S) =
      (G.edgeSide ⟨v, hvS⟩ ⟨a, haS⟩).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  intro H G
  ext x
  simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
    Subtype.exists, H.mem_edgeSide, G.mem_edgeSide]
  refine ⟨fun ⟨hr, hxS⟩ ↦ ⟨x, hxS, ?_, rfl⟩, fun ⟨y, hyS, hr, hyx⟩ ↦ ?_⟩
  · obtain ⟨p⟩ := hr
    have hstay : ∀ {u1 u2 : V}, (H.deleteEdges {s(v, a)}).Walk u1 u2 → u1 ∈ S → u2 ∈ S := by
      intro u1 u2 q
      induction q with
      | nil => exact id
      | @cons x1 x2 _ hx12 _ ihq =>
        intro _
        rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hx12
        exact ihq (hTS.1 _ hx12.1.1 _ (Sym2.mem_mk_right _ _))
    let φ : (H.deleteEdges {s(v, a)}).induce (S : Set V) →g
        G.deleteEdges {s(⟨v, hvS⟩, ⟨a, haS⟩)} :=
      { toFun := id
        map_rel' := fun {p1 p2} hp ↦ by
          have hne : p1.1 ≠ p2.1 := hp.1.ne
          simp only [SimpleGraph.deleteEdges_adj] at hp ⊢
          refine ⟨hp.1, fun hsym ↦ hp.2 ?_⟩
          change (fromEdgeSet {s(v, a)}).Adj p1.1 p2.1
          rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
          refine ⟨?_, hne⟩
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1 h2; rfl
          · subst h1 h2; exact Sym2.eq_swap }
    exact ⟨(p.induce (S : Set V) fun z hz ↦ hstay (Walk.takeUntil p z hz) hvS).map φ⟩
  · subst hyx
    refine ⟨?_, hyS⟩
    obtain ⟨p⟩ := hr
    let ψ : G.deleteEdges {s(⟨v, hvS⟩, ⟨a, haS⟩)} →g H.deleteEdges {s(v, a)} :=
      { toFun := Subtype.val
        map_rel' := fun {p1 p2} hp ↦ by
          simp only [SimpleGraph.deleteEdges_adj] at hp ⊢
          refine ⟨hp.1, fun hsym ↦ hp.2 ?_⟩
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩) }
    exact ⟨p.map ψ⟩

private lemma subtree_leaf_part1 {T : Finset (Sym2 V)} {S : Finset V}
    (hTS : IsSubtreeOn T S) (hScard2 : 2 ≤ S.card) :
    ∃ (b a : V) (N : Finset V) (C : V → Finset V) (hbS : b ∈ S) (haS : a ∈ S),
      b ≠ a ∧ s(b, a) ∈ T ∧
      (∀ y : S, ((fromEdgeSet (T : Set (Sym2 V))).induce (S : Set V)).Adj ⟨b, hbS⟩ y →
        y = ⟨a, haS⟩) ∧
      (∀ v ∈ N, (fromEdgeSet (T : Set (Sym2 V))).Adj a v ∧ v ≠ b ∧ v ∈ S) ∧
      (∀ v : V, (fromEdgeSet (T : Set (Sym2 V))).Adj a v → v ≠ b → v ∈ S → v ∈ N) ∧
      (∀ v : V, C v ⊆ S) ∧ (∀ v ∈ N, v ∈ C v) ∧
      (∀ (v : V) (hvS : v ∈ S),
        C v = (((fromEdgeSet (T : Set (Sym2 V))).induce (S : Set V)).edgeSide
          ⟨v, hvS⟩ ⟨a, haS⟩).map ⟨Subtype.val, Subtype.val_injective⟩) ∧
      (∀ v ∈ N, a ∉ C v) ∧ (∀ v ∈ N, b ∉ C v) ∧
      Set.PairwiseDisjoint (N : Set V) C ∧
      insert a (insert b (N.biUnion C)) = S ∧
      (a ∉ N.biUnion C ∧ b ∉ N.biUnion C) ∧
      S.card = 2 + ∑ v ∈ N, (C v).card ∧
      (∀ v ∈ N, IsSubtreeOn (T.filter fun e ↦ ∀ x ∈ e, x ∈ C v) (C v)) := by
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := Finset.one_lt_card_iff.mp hScard2
  have hNontriv : Nontrivial S := ⟨⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, fun h ↦ hxy₀ (Subtype.ext_iff.mp h)⟩⟩
  let H := fromEdgeSet (T : Set (Sym2 V))
  let G := H.induce (S : Set V)
  obtain ⟨⟨b, hbS⟩, hdegb⟩ := hTS.2.2.exists_vert_degree_one_of_nontrivial
  obtain ⟨⟨a, haS⟩, hadj_ba, huniq_b⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdegb
  have hab : b ≠ a := fun h ↦ G.ne_of_adj hadj_ba (Subtype.ext h)
  have hsba_T : s(b, a) ∈ T := by
    have h' := hadj_ba
    rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at h'
    exact h'.1
  let N : Finset V := ((H.neighborFinset a).filter (· ∈ S)).erase b
  let C : V → Finset V := fun v ↦ (H.edgeSide v a).filter (· ∈ S)
  have hN_adj : ∀ v ∈ N, H.Adj a v ∧ v ≠ b ∧ v ∈ S := fun v hvN ↦ by
    obtain ⟨hvb, hmem⟩ := Finset.mem_erase.mp hvN
    obtain ⟨hnbr, hvS⟩ := Finset.mem_filter.mp hmem
    exact ⟨(H.mem_neighborFinset a v).mp hnbr, hvb, hvS⟩
  have hN_mem : ∀ v : V, H.Adj a v → v ≠ b → v ∈ S → v ∈ N := fun v hav hvb hvS ↦
    Finset.mem_erase.mpr ⟨hvb, Finset.mem_filter.mpr ⟨(H.mem_neighborFinset a v).mpr hav, hvS⟩⟩
  have hC_sub : ∀ v : V, C v ⊆ S := fun _ _ hx ↦ (Finset.mem_filter.mp hx).2
  have hC_eq_G : ∀ (v : V) (hvS : v ∈ S),
      C v = (G.edgeSide ⟨v, hvS⟩ ⟨a, haS⟩).map ⟨Subtype.val, Subtype.val_injective⟩ :=
    fun v hvS ↦ edgeSide_filter_eq_map hTS hvS haS
  have ha_not_C : ∀ v ∈ N, a ∉ C v := by
    intro v hvN haC
    obtain ⟨hav, _, hvS⟩ := hN_adj v hvN
    have hGav : G.Adj ⟨v, hvS⟩ ⟨a, haS⟩ := by rw [SimpleGraph.induce_adj]; exact hav.symm
    have hbr : G.IsBridge s(⟨v, hvS⟩, ⟨a, haS⟩) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTS.2.2.isAcyclic hGav
    rw [hC_eq_G v hvS, Finset.mem_map] at haC
    obtain ⟨⟨y, hyS⟩, hySide, hy_eq⟩ := haC
    exact hbr.notMem_edgeSide ((Subtype.ext hy_eq : (⟨y, hyS⟩ : S) = ⟨a, haS⟩) ▸ hySide)
  have hb_not_C : ∀ v ∈ N, b ∉ C v := by
    intro v hvN hbC
    obtain ⟨hav, hvb, hvS⟩ := hN_adj v hvN
    have hGav : G.Adj ⟨v, hvS⟩ ⟨a, haS⟩ := by rw [SimpleGraph.induce_adj]; exact hav.symm
    have hbr_va : G.IsBridge s(⟨v, hvS⟩, ⟨a, haS⟩) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTS.2.2.isAcyclic hGav
    rw [hC_eq_G v hvS, Finset.mem_map] at hbC
    obtain ⟨⟨y, hyS⟩, hySide, hy_eq⟩ := hbC
    have hyb : (⟨y, hyS⟩ : S) = ⟨b, hbS⟩ := Subtype.ext hy_eq
    rw [hyb] at hySide
    obtain ⟨p⟩ := G.mem_edgeSide.mp hySide
    have hvne : (⟨v, hvS⟩ : S) ≠ ⟨b, hbS⟩ := fun h ↦ hvb (congrArg Subtype.val h)
    obtain ⟨w, hbw, hvw⟩ := exists_adj_of_walk_ne p hvne
    have hwa : w = ⟨a, haS⟩ := huniq_b w hbw.1
    exact hbr_va.notMem_edgeSide (G.mem_edgeSide.mpr (hwa ▸ hvw))
  have hC_disj : Set.PairwiseDisjoint (N : Set V) C := by
    intro u huN v hvN huv
    change Disjoint (C u) (C v)
    rw [Finset.disjoint_left]
    intro x hxu hxv
    obtain ⟨hau, _, huS⟩ := hN_adj u huN
    obtain ⟨hav, _, hvS⟩ := hN_adj v hvN
    have hGau : G.Adj ⟨u, huS⟩ ⟨a, haS⟩ := by rw [SimpleGraph.induce_adj]; exact hau.symm
    have hGav : G.Adj ⟨v, hvS⟩ ⟨a, haS⟩ := by rw [SimpleGraph.induce_adj]; exact hav.symm
    have hbr_ua : G.IsBridge s(⟨u, huS⟩, ⟨a, haS⟩) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTS.2.2.isAcyclic hGau
    have hbr_va : G.IsBridge s(⟨v, hvS⟩, ⟨a, haS⟩) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTS.2.2.isAcyclic hGav
    have huvS : (⟨u, huS⟩ : S) ≠ ⟨v, hvS⟩ := fun h ↦ huv (congrArg Subtype.val h)
    rw [hC_eq_G u huS, Finset.mem_map] at hxu
    rw [hC_eq_G v hvS, Finset.mem_map] at hxv
    obtain ⟨⟨y₁, hy₁S⟩, hy₁, hy₁x⟩ := hxu
    obtain ⟨⟨y₂, hy₂S⟩, hy₂, hy₂x⟩ := hxv
    have hy12 : (⟨y₁, hy₁S⟩ : S) = ⟨y₂, hy₂S⟩ := Subtype.ext (hy₁x.trans hy₂x.symm)
    have hcross : (G.edgeSide ⟨u, huS⟩ ⟨a, haS⟩).Crosses (G.edgeSide ⟨v, hvS⟩ ⟨a, haS⟩) := by
      rw [Finset.crosses_def]
      exact ⟨⟨⟨y₁, hy₁S⟩, hy₁, hy12 ▸ hy₂⟩,
        ⟨⟨u, huS⟩, G.self_mem_edgeSide _ _, hbr_va.notMem_edgeSide_of_adj hGau.symm huvS⟩,
        ⟨⟨v, hvS⟩, G.self_mem_edgeSide _ _, hbr_ua.notMem_edgeSide_of_adj hGav.symm huvS.symm⟩,
        ⟨⟨a, haS⟩, hbr_ua.notMem_edgeSide, hbr_va.notMem_edgeSide⟩⟩
    exact hTS.2.2.not_crosses_edgeSide hGau hGav hcross
  have hS_part : insert a (insert b (N.biUnion C)) = S := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion]
    refine ⟨?_, fun hxS ↦ ?_⟩
    · rintro (rfl | rfl | ⟨v, _, hxC⟩)
      · exact haS
      · exact hbS
      · exact hC_sub v hxC
    · by_cases hxa : x = a
      · exact Or.inl hxa
      · right
        have hxG_ne : (⟨x, hxS⟩ : S) ≠ ⟨a, haS⟩ := fun h ↦ hxa (congrArg Subtype.val h)
        obtain ⟨⟨y, hyS⟩, hay, hxSide⟩ :=
          (hTS.2.2.connected ⟨a, haS⟩ ⟨x, hxS⟩).exists_adj_mem_edgeSide hxG_ne
        cases eq_or_ne y b with
        | inl hyb =>
          subst y
          have hSide_b : G.edgeSide ⟨b, hbS⟩ ⟨a, haS⟩ = {⟨b, hbS⟩} :=
            SimpleGraph.edgeSide_eq_singleton fun z hz ↦ huniq_b z hz
          rw [hSide_b, Finset.mem_singleton] at hxSide
          exact Or.inl (congrArg Subtype.val hxSide)
        | inr hyb =>
          right
          have hyH : H.Adj a y := SimpleGraph.induce_adj.mp hay
          refine ⟨y, hN_mem y hyH hyb hyS, ?_⟩
          rw [hC_eq_G y hyS, Finset.mem_map]
          exact ⟨⟨x, hxS⟩, hxSide, rfl⟩
  have hab_not_biUnion : a ∉ N.biUnion C ∧ b ∉ N.biUnion C := by
    rw [Finset.mem_biUnion, Finset.mem_biUnion]
    exact ⟨fun ⟨v, hvN, haC⟩ ↦ ha_not_C v hvN haC, fun ⟨v, hvN, hbC⟩ ↦ hb_not_C v hvN hbC⟩
  have hScard_sum : S.card = 2 + ∑ v ∈ N, (C v).card := by
    have h1 : S.card = (insert a (insert b (N.biUnion C))).card := by rw [hS_part]
    rw [Finset.card_insert_of_notMem (by simp [hab.symm, hab_not_biUnion.1]),
      Finset.card_insert_of_notMem hab_not_biUnion.2, Finset.card_biUnion hC_disj] at h1
    omega
  refine ⟨b, a, N, C, hbS, haS, hab, hsba_T, huniq_b, hN_adj, hN_mem, hC_sub,
    fun v hvN ↦ Finset.mem_filter.mpr ⟨H.self_mem_edgeSide v a, (hN_adj v hvN).2.2⟩,
    hC_eq_G, ha_not_C, hb_not_C, hC_disj, hS_part, hab_not_biUnion, hScard_sum, fun v hvN ↦ ?_⟩
  obtain ⟨hav, _, hvS⟩ := hN_adj v hvN
  have hGva : G.Adj ⟨v, hvS⟩ ⟨a, haS⟩ := by rw [SimpleGraph.induce_adj]; exact hav.symm
  have hraw := isSubtreeOn_edgeSide hTS hGva
  dsimp only at hraw
  rwa [← hC_eq_G v hvS] at hraw

private lemma subtree_leaf_weight_eq {T : Finset (Sym2 V)} {S : Finset V}
    (hTS : IsSubtreeOn T S) {b a : V} {N : Finset V} {C : V → Finset V}
    {hbS : b ∈ S} {haS : a ∈ S} (hab : b ≠ a) (hsba_T : s(b, a) ∈ T)
    (huniq_b : ∀ y : S, ((fromEdgeSet (T : Set (Sym2 V))).induce (S : Set V)).Adj ⟨b, hbS⟩ y →
      y = ⟨a, haS⟩)
    (hN_adj : ∀ v ∈ N, (fromEdgeSet (T : Set (Sym2 V))).Adj a v ∧ v ≠ b ∧ v ∈ S)
    (hN_mem : ∀ v : V, (fromEdgeSet (T : Set (Sym2 V))).Adj a v → v ≠ b → v ∈ S → v ∈ N)
    (hC_eq_G : ∀ (v : V) (hvS : v ∈ S),
      C v = (((fromEdgeSet (T : Set (Sym2 V))).induce (S : Set V)).edgeSide
        ⟨v, hvS⟩ ⟨a, haS⟩).map ⟨Subtype.val, Subtype.val_injective⟩)
    (ha_not_C : ∀ v ∈ N, a ∉ C v) (hb_not_C : ∀ v ∈ N, b ∉ C v)
    (hC_disj : Set.PairwiseDisjoint (N : Set V) C)
    (hS_part : insert a (insert b (N.biUnion C)) = S)
    (w : Sym2 V → ℕ) :
    ∑ e ∈ T, w e =
      w s(b, a) + (∑ v ∈ N, w s(a, v)) +
        (∑ v ∈ N, ∑ e ∈ (T.filter fun e ↦ ∀ x ∈ e, x ∈ C v), w e) := by
  let Tsub : V → Finset (Sym2 V) := fun v ↦ T.filter fun e ↦ ∀ x ∈ e, x ∈ C v
  let H := fromEdgeSet (T : Set (Sym2 V))
  let G := H.induce (S : Set V)
  have hT_part : T = insert s(b, a) ((N.image fun v ↦ s(a, v)) ∪ (N.biUnion Tsub)) := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Tsub, Finset.mem_filter]
    refine ⟨fun heT ↦ ?_, ?_⟩
    · by_cases hbe : b ∈ e
      · left
        induction e using Sym2.inductionOn with
        | _ x y =>
          have hxS := hTS.1 s(x, y) heT x (Sym2.mem_mk_left x y)
          have hyS := hTS.1 s(x, y) heT y (Sym2.mem_mk_right x y)
          have hxyG : G.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := by
            rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
            exact ⟨heT, mt Sym2.mk_isDiag_iff.mp (hTS.2.1 s(x, y) heT)⟩
          rcases Sym2.mem_iff.mp hbe with hbx | hby
          · subst hbx
            have hya : y = a := Subtype.ext_iff.mp (huniq_b ⟨y, hyS⟩ hxyG)
            rw [hya]
          · subst hby
            have hxa : x = a := Subtype.ext_iff.mp (huniq_b ⟨x, hxS⟩ hxyG.symm)
            rw [hxa, Sym2.eq_swap]
      · right
        by_cases hae : a ∈ e
        · left
          induction e using Sym2.inductionOn with
          | _ x y =>
            have hxyH : H.Adj x y := by
              rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
              exact ⟨heT, mt Sym2.mk_isDiag_iff.mp (hTS.2.1 s(x, y) heT)⟩
            rcases Sym2.mem_iff.mp hae with hax | hay
            · subst hax
              have hyS := hTS.1 s(a, y) heT y (Sym2.mem_mk_right a y)
              have hyb : y ≠ b := fun hy ↦ hbe (hy ▸ Sym2.mem_mk_right a y)
              exact ⟨y, hN_mem y hxyH hyb hyS, rfl⟩
            · subst hay
              have hxS := hTS.1 s(x, a) heT x (Sym2.mem_mk_left x a)
              have hxb : x ≠ b := fun hx ↦ hbe (hx ▸ Sym2.mem_mk_left x a)
              exact ⟨x, hN_mem x hxyH.symm hxb hxS, Sym2.eq_swap⟩
        · right
          induction e using Sym2.inductionOn with
          | _ x y =>
            have hxS := hTS.1 s(x, y) heT x (Sym2.mem_mk_left x y)
            have hyS := hTS.1 s(x, y) heT y (Sym2.mem_mk_right x y)
            have hx_part : x ∈ insert a (insert b (N.biUnion C)) := hS_part ▸ hxS
            have hxa : x ≠ a := fun hx ↦ hae (hx ▸ Sym2.mem_mk_left x y)
            have hxb : x ≠ b := fun hx ↦ hbe (hx ▸ Sym2.mem_mk_left x y)
            simp only [Finset.mem_insert, Finset.mem_biUnion, hxa, hxb, false_or] at hx_part
            obtain ⟨v, hvN, hxC⟩ := hx_part
            refine ⟨v, hvN, heT, fun z hz ↦ ?_⟩
            rcases Sym2.mem_iff.mp hz with hzx | hzy
            · exact hzx ▸ hxC
            · obtain ⟨hav, _, hvS⟩ := hN_adj v hvN
              have hGva : G.Adj ⟨v, hvS⟩ ⟨a, haS⟩ := by rw [SimpleGraph.induce_adj]; exact hav.symm
              have hGxy : G.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := by
                rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
                exact ⟨heT, mt Sym2.mk_isDiag_iff.mp (hTS.2.1 s(x, y) heT)⟩
              have hne_va : s((⟨x, hxS⟩ : S), ⟨y, hyS⟩) ≠ s((⟨v, hvS⟩ : S), ⟨a, haS⟩) := by
                intro hsym
                rcases Sym2.eq_iff.mp hsym with ⟨_, hya⟩ | ⟨hxa', _⟩
                · have hya' : y = a := Subtype.ext_iff.mp hya
                  exact hae (hya' ▸ Sym2.mem_mk_right x y)
                · exact hxa (Subtype.ext_iff.mp hxa')
              rw [hC_eq_G v hvS, Finset.mem_map] at hxC ⊢
              obtain ⟨⟨x', hx'S⟩, hx'Side, hx'eq⟩ := hxC
              have hxx' : (⟨x, hxS⟩ : S) = ⟨x', hx'S⟩ := Subtype.ext hx'eq.symm
              rw [hzy]
              exact ⟨⟨y, hyS⟩, (hGxy.mem_edgeSide_iff hne_va).mp (hxx' ▸ hx'Side), rfl⟩
    · rintro (rfl | ⟨v, hvN, rfl⟩ | ⟨v, _, heT, _⟩)
      · exact hsba_T
      · obtain ⟨hav, _, _⟩ := hN_adj v hvN
        have hedgeH : H.edgeSet = (T : Set (Sym2 V)) := by
          rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
          exact Set.disjoint_left.mpr fun _ he ↦ hTS.2.1 _ he
        rw [← H.mem_edgeSet, hedgeH] at hav
        exact hav
      · exact heT
  have hdisj_img_sub : Disjoint (N.image fun v ↦ s(a, v)) (N.biUnion Tsub) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨u, huN, heTu⟩ := Finset.mem_biUnion.mp he2
    exact ha_not_C u huN ((Finset.mem_filter.mp heTu).2 a (Sym2.mem_mk_left a v))
  have hnot_sba : s(b, a) ∉ (N.image fun v ↦ s(a, v)) ∪ (N.biUnion Tsub) := by
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    rintro (⟨v, hvN, hveq⟩ | ⟨v, hvN, heTv⟩)
    · rcases Sym2.eq_iff.mp hveq with ⟨hba, _⟩ | ⟨_, hbv⟩
      · exact hab hba.symm
      · exact (hN_adj v hvN).2.1 hbv
    · exact hb_not_C v hvN ((Finset.mem_filter.mp heTv).2 b (Sym2.mem_mk_left b a))
  have hinj_img : Set.InjOn (fun v ↦ s(a, v)) (N : Set V) := by
    intro u huN v hvN huv
    have hau_ne : a ≠ u := H.ne_of_adj (hN_adj u huN).1
    rcases Sym2.eq_iff.mp huv with ⟨_, rfl⟩ | ⟨_, hau⟩
    · rfl
    · exact absurd hau.symm hau_ne
  have hdisj_Tsub : Set.PairwiseDisjoint (N : Set V) Tsub := by
    intro u huN v hvN huv
    change Disjoint (Tsub u) (Tsub v)
    rw [Finset.disjoint_left]
    intro e heu hev
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact Finset.disjoint_left.mp (hC_disj huN hvN huv)
        ((Finset.mem_filter.mp heu).2 x (Sym2.mem_mk_left x y))
        ((Finset.mem_filter.mp hev).2 x (Sym2.mem_mk_left x y))
  conv_lhs =>
    rw [hT_part, Finset.sum_insert hnot_sba, Finset.sum_union hdisj_img_sub,
      Finset.sum_image hinj_img, Finset.sum_biUnion hdisj_Tsub]
  dsimp only [Tsub]
  ring

omit [Fintype V] in
private lemma oddBranch_pairing (w : Sym2 V → ℕ)
    (hw_tri : ∀ x y z : V, w s(x, z) ≤ w s(x, y) + w s(y, z))
    {m : ℕ}
    (ih : ∀ m₁ < m + 1, ∀ (S' : Finset V) (T' : Finset (Sym2 V)),
      S'.card = 2 * m₁ → IsSubtreeOn T' S' →
      ∃ M : Finset (Sym2 V), CoversSubMatching M S' ∧ ∑ e ∈ M, w e ≤ ∑ e ∈ T', w e)
    (a : V) (N : Finset V) (C : V → Finset V) (Tsub : V → Finset (Sym2 V))
    (hTsub : ∀ v e, e ∈ Tsub v → ∀ x ∈ e, x ∈ C v)
    (hC_self : ∀ v ∈ N, v ∈ C v) (hC_disj : Set.PairwiseDisjoint (N : Set V) C)
    (hC_sub_tree : ∀ v ∈ N, IsSubtreeOn (Tsub v) (C v))
    (hC_sum_le : ∑ u ∈ N, (C u).card ≤ 2 * m) :
    let N_odd := N.filter fun v ↦ Odd (C v).card
    ∀ (k : ℕ) (Q : Finset V), Q ⊆ N_odd → Q.card = 2 * k →
      ∃ M_Q : Finset (Sym2 V), CoversSubMatching M_Q (Q.biUnion C) ∧
        ∑ e ∈ M_Q, w e ≤ (∑ v ∈ Q, ∑ e ∈ Tsub v, w e) + ∑ v ∈ Q, w s(a, v) := by
  intro N_odd k
  induction k with
  | zero =>
    intro Q _ hQ0
    have hQe : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hQe
    exact ⟨∅, ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, Nat.zero_le _⟩
  | succ k' ihk =>
    intro Q hQN hQcard
    obtain ⟨u, huQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    have hQ_erase_pos : 0 < (Q.erase u).card := by rw [Finset.card_erase_of_mem huQ]; omega
    obtain ⟨v, hvQ'⟩ := Finset.card_pos.mp hQ_erase_pos
    obtain ⟨hvu, hvQ⟩ := Finset.mem_erase.mp hvQ'
    let Q' := (Q.erase u).erase v
    have hQ'N : Q' ⊆ N_odd := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hQN)
    have hQ'card : Q'.card = 2 * k' := by
      rw [Finset.card_erase_of_mem hvQ', Finset.card_erase_of_mem huQ]; omega
    obtain ⟨M_Q', hMQ'_cov, hMQ'_wt⟩ := ihk Q' hQ'N hQ'card
    have huOdd := Finset.mem_filter.mp (hQN huQ)
    have hvOdd := Finset.mem_filter.mp (hQN hvQ)
    have hCuv_even : Even (C u ∪ C v).card := by
      rw [Finset.card_union_of_disjoint (hC_disj huOdd.1 hvOdd.1 hvu.symm)]
      exact Odd.add_odd huOdd.2 hvOdd.2
    obtain ⟨k_uv, hk_uv⟩ := hCuv_even
    have hCuv_le : (C u ∪ C v).card ≤ 2 * m := by
      have h1 := Finset.add_le_sum (f := fun x ↦ (C x).card)
        (fun _ _ ↦ Nat.zero_le _) huOdd.1 hvOdd.1 hvu.symm
      rw [Finset.card_union_of_disjoint (hC_disj huOdd.1 hvOdd.1 hvu.symm)]
      omega
    have huCu : u ∈ C u := hC_self u huOdd.1
    have hvCv : v ∈ C v := hC_self v hvOdd.1
    have hTuv_tree := isSubtreeOn_union_pair (hC_sub_tree u huOdd.1) (hC_sub_tree v hvOdd.1)
      (hC_disj huOdd.1 hvOdd.1 hvu.symm) huCu hvCv
    obtain ⟨M_uv, hMuv_cov, hMuv_wt⟩ :=
      ih k_uv (by omega) (C u ∪ C v) (Tsub u ∪ Tsub v ∪ {s(u, v)}) (by omega) hTuv_tree
    have hTuv_wt : ∑ e ∈ Tsub u ∪ Tsub v ∪ {s(u, v)}, w e ≤
        (∑ e ∈ Tsub u, w e) + (∑ e ∈ Tsub v, w e) + w s(a, u) + w s(a, v) := by
      have hdisj12 : Disjoint (Tsub u) (Tsub v) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        induction e using Sym2.inductionOn with
        | _ x y =>
          exact Finset.disjoint_left.mp (hC_disj huOdd.1 hvOdd.1 hvu.symm)
            (hTsub u s(x, y) he1 x (Sym2.mem_mk_left x y))
            (hTsub v s(x, y) he2 x (Sym2.mem_mk_left x y))
      have hnot_uv : s(u, v) ∉ Tsub u ∪ Tsub v := by
        rw [Finset.mem_union]
        rintro (he1 | he2)
        · exact Finset.disjoint_left.mp (hC_disj huOdd.1 hvOdd.1 hvu.symm)
            (hTsub u s(u, v) he1 v (Sym2.mem_mk_right u v)) hvCv
        · exact Finset.disjoint_left.mp (hC_disj huOdd.1 hvOdd.1 hvu.symm)
            huCu (hTsub v s(u, v) he2 u (Sym2.mem_mk_left u v))
      rw [Finset.union_comm (Tsub u ∪ Tsub v) {s(u, v)}, Finset.singleton_union,
        Finset.sum_insert hnot_uv, Finset.sum_union hdisj12]
      have htri := hw_tri u a v
      rw [Sym2.eq_swap (a := u) (b := a)] at htri
      omega
    have hQ_eq : Q = insert u (insert v Q') := by
      ext z
      simp only [Q', Finset.mem_insert, Finset.mem_erase]
      by_cases hzu : z = u <;> by_cases hzv : z = v <;> simp [huQ, hvQ, hzu, hzv]
    have hu_not_Q' : u ∉ insert v Q' := by simp [Q', hvu.symm]
    have hv_not_Q' : v ∉ Q' := by simp [Q']
    have hbi_eq : Q.biUnion C = (C u ∪ C v) ∪ Q'.biUnion C := by
      rw [hQ_eq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
    have hdisj_bi : Disjoint (C u ∪ C v) (Q'.biUnion C) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_right, Finset.disjoint_biUnion_right]
      refine ⟨fun z hzQ' ↦ ?_, fun z hzQ' ↦ ?_⟩
      · have hzOdd := Finset.mem_filter.mp
          (hQN (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzQ')))
        exact hC_disj huOdd.1 hzOdd.1 fun h ↦ hu_not_Q' (h ▸ Finset.mem_insert_of_mem hzQ')
      · have hzOdd := Finset.mem_filter.mp
          (hQN (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzQ')))
        exact hC_disj hvOdd.1 hzOdd.1 fun h ↦ hv_not_Q' (h ▸ hzQ')
    refine ⟨M_uv ∪ M_Q', hbi_eq ▸ coversSubMatching_union hMuv_cov hMQ'_cov hdisj_bi, ?_⟩
    rw [Finset.sum_union (coversSubMatching_disjoint_of_mem hMuv_cov hMQ'_cov hdisj_bi)]
    have hsum_T : (∑ z ∈ Q, ∑ e ∈ Tsub z, w e) =
        (∑ e ∈ Tsub u, w e) + (∑ e ∈ Tsub v, w e) + ∑ z ∈ Q', ∑ e ∈ Tsub z, w e := by
      rw [hQ_eq, Finset.sum_insert hu_not_Q', Finset.sum_insert hv_not_Q']; ring
    have hsum_a : (∑ z ∈ Q, w s(a, z)) = w s(a, u) + w s(a, v) + ∑ z ∈ Q', w s(a, z) := by
      rw [hQ_eq, Finset.sum_insert hu_not_Q', Finset.sum_insert hv_not_Q']; ring
    omega

omit [Fintype V] [DecidableEq V] in
private lemma exists_shortcutSubtreeMatching [Finite V] (w : Sym2 V → ℕ)
    (hw_tri : ∀ x y z : V, w s(x, z) ≤ w s(x, y) + w s(y, z)) :
    ∀ (n : ℕ) (S : Finset V) (T : Finset (Sym2 V)),
      S.card = 2 * n → IsSubtreeOn T S →
      ∃ M : Finset (Sym2 V), CoversSubMatching M S ∧ ∑ e ∈ M, w e ≤ ∑ e ∈ T, w e := by
  cases nonempty_fintype V
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S T hScard hTS
    rcases n with _ | m
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      exact ⟨∅, ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, Nat.zero_le _⟩
    · obtain ⟨b, a, N, C, hbS, haS, hab, hsba_T, huniq_b, hN_adj, hN_mem, _, hC_self,
        hC_eq_G, ha_not_C, hb_not_C, hC_disj, hS_part, hab_not_biUnion,
        hScard_sum, hC_sub_tree⟩ := subtree_leaf_part1 hTS (by omega)
      let Tsub : V → Finset (Sym2 V) := fun v ↦ T.filter fun e ↦ ∀ x ∈ e, x ∈ C v
      have hTsub_mem : ∀ v e, e ∈ Tsub v → ∀ x ∈ e, x ∈ C v := fun _ _ he x hx ↦
        (Finset.mem_filter.mp he).2 x hx
      have hT_weight : ∑ e ∈ T, w e =
          w s(b, a) + (∑ v ∈ N, w s(a, v)) + (∑ v ∈ N, ∑ e ∈ Tsub v, w e) :=
        subtree_leaf_weight_eq hTS hab hsba_T huniq_b hN_adj hN_mem hC_eq_G
          ha_not_C hb_not_C hC_disj hS_part w
      let N_even := N.filter fun v ↦ Even (C v).card
      let N_odd := N.filter fun v ↦ Odd (C v).card
      have hN_split : N = N_even ∪ N_odd := by
        ext v
        simp only [N_even, N_odd, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        rcases Nat.even_or_odd (C v).card with hev | hod
        · exact Or.inl ⟨hv, hev⟩
        · exact Or.inr ⟨hv, hod⟩
      have hN_disj : Disjoint N_even N_odd := by
        rw [Finset.disjoint_left]
        intro v hev hod
        exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hod).2 (Finset.mem_filter.mp hev).2
      have hC_sum_le : ∑ u ∈ N, (C u).card ≤ 2 * m := by omega
      have hEven_sub : ∀ v ∈ N_even,
          ∃ M_v : Finset (Sym2 V), CoversSubMatching M_v (C v) ∧
            ∑ e ∈ M_v, w e ≤ ∑ e ∈ Tsub v, w e := by
        intro v hvEven
        have hvN : v ∈ N := (Finset.mem_filter.mp hvEven).1
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hvEven).2
        have hle : (C v).card ≤ ∑ u ∈ N, (C u).card :=
          Finset.single_le_sum (f := fun u ↦ (C u).card) (fun _ _ ↦ Nat.zero_le _) hvN
        exact ih k (by omega) (C v) (Tsub v) (by omega) (hC_sub_tree v hvN)
      choose M_even hM_even_cov hM_even_wt using hEven_sub
      have hOdd_even_card : Even N_odd.card := by
        have hpar : ∀ v ∈ N, (C v).card % 2 = if v ∈ N_odd then 1 else 0 := fun v hvN ↦ by
          by_cases hv : v ∈ N_odd
          · simp [hv, Nat.odd_iff.mp (Finset.mem_filter.mp hv).2]
          · have hev : Even (C v).card := by
              by_contra hnot
              exact hv (Finset.mem_filter.mpr ⟨hvN, Nat.not_even_iff_odd.mp hnot⟩)
            simp [hv, Nat.even_iff.mp hev]
        have hsum_mod : (∑ v ∈ N, (C v).card % 2) % 2 = 0 := by
          rw [← Finset.sum_nat_mod]; omega
        rw [Finset.sum_congr rfl hpar] at hsum_mod
        have hfilt : (∑ v ∈ N, (if v ∈ N_odd then 1 else 0)) = N_odd.card := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
            Finset.sum_const, smul_eq_mul, mul_one]
        rw [hfilt, ← Nat.even_iff] at hsum_mod
        exact hsum_mod
      obtain ⟨k_odd, hk_odd⟩ := hOdd_even_card
      obtain ⟨M_odd, hModd_cov, hModd_wt⟩ :=
        oddBranch_pairing w hw_tri ih a N C Tsub hTsub_mem hC_self hC_disj hC_sub_tree hC_sum_le
          k_odd N_odd Finset.Subset.rfl (by omega)
      have hEven_bi : CoversSubMatching (N_even.attach.biUnion fun v ↦ M_even v.1 v.2)
          (N_even.biUnion C) := by
        refine ⟨fun e he ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨⟨v, hv⟩, _, hev⟩ := Finset.mem_biUnion.mp he
          exact ⟨((hM_even_cov v hv).1 e hev).1,
            fun z hz ↦ Finset.mem_biUnion.mpr ⟨v, hv, ((hM_even_cov v hv).1 e hev).2 z hz⟩⟩
        · obtain ⟨v, hv, hxCv⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨e₀, ⟨he₀, hxe₀⟩, huniq⟩ := (hM_even_cov v hv).2 x hxCv
          refine ⟨e₀, ⟨Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, he₀⟩, hxe₀⟩,
            fun e ⟨heU, hxe⟩ ↦ ?_⟩
          obtain ⟨⟨u, hu⟩, _, heu⟩ := Finset.mem_biUnion.mp heU
          by_cases huv : u = v
          · subst huv; exact huniq e ⟨heu, hxe⟩
          · exact absurd (((hM_even_cov u hu).1 e heu).2 x hxe)
              (Finset.disjoint_left.mp (hC_disj (Finset.mem_filter.mp hv).1
                (Finset.mem_filter.mp hu).1 (Ne.symm huv)) hxCv)
      have hdisj_even_odd_bi : Disjoint (N_even.biUnion C) (N_odd.biUnion C) := by
        rw [Finset.disjoint_biUnion_left]
        intro u hu
        rw [Finset.disjoint_biUnion_right]
        intro v hv
        exact hC_disj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1
          (fun h ↦ Finset.disjoint_left.mp hN_disj hu (h ▸ hv))
      let M_rest := (N_even.attach.biUnion fun v ↦ M_even v.1 v.2) ∪ M_odd
      have hM_rest_cov : CoversSubMatching M_rest (N.biUnion C) := by
        have hbi_eq : N.biUnion C = N_even.biUnion C ∪ N_odd.biUnion C := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_union, hN_split]
          exact ⟨fun ⟨v, hv, hx⟩ ↦ hv.elim (fun h ↦ Or.inl ⟨v, h, hx⟩) (fun h ↦ Or.inr ⟨v, h, hx⟩),
            fun h ↦ h.elim
              (fun ⟨v, h, hx⟩ ↦ ⟨v, Or.inl h, hx⟩)
              (fun ⟨v, h, hx⟩ ↦ ⟨v, Or.inr h, hx⟩)⟩
        exact hbi_eq ▸ coversSubMatching_union hEven_bi hModd_cov hdisj_even_odd_bi
      have hpair_ba_cov : CoversSubMatching {s(b, a)} {a, b} := by
        refine ⟨fun e he ↦ ?_, fun x hx ↦ ?_⟩
        · rw [Finset.mem_singleton.mp he]
          refine ⟨mt Sym2.mk_isDiag_iff.mp hab, fun z hz ↦ ?_⟩
          rcases Sym2.mem_iff.mp hz with hzb | hza
          · rw [hzb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          · rw [hza]; exact Finset.mem_insert_self a {b}
        · refine ⟨s(b, a), ⟨Finset.mem_singleton_self _, ?_⟩,
            fun e ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩
          rcases Finset.mem_insert.mp hx with hxa | hxb
          · rw [hxa]; exact Sym2.mem_mk_right b a
          · rw [Finset.mem_singleton.mp hxb]
            exact Sym2.mem_mk_left b a
      have hdisj_ab_bi : Disjoint ({a, b} : Finset V) (N.biUnion C) := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
        exact hab_not_biUnion
      have hS_eq_union : S = {a, b} ∪ N.biUnion C := by
        rw [← hS_part]
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        tauto
      refine ⟨{s(b, a)} ∪ M_rest,
        hS_eq_union ▸ coversSubMatching_union hpair_ba_cov hM_rest_cov hdisj_ab_bi, ?_⟩
      have hdisj_M_even : Set.PairwiseDisjoint (N_even.attach : Set {x // x ∈ N_even})
          fun v ↦ M_even v.1 v.2 := by
        rintro ⟨u, hu⟩ _ ⟨v, hv⟩ _ huv
        exact coversSubMatching_disjoint_of_mem (hM_even_cov u hu) (hM_even_cov v hv)
          (hC_disj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1
            (fun h ↦ huv (Subtype.ext h)))
      have hM_even_sum :
          (∑ e ∈ N_even.attach.biUnion (fun v ↦ M_even v.1 v.2), w e) ≤
            ∑ v ∈ N_even, ∑ e ∈ Tsub v, w e := by
        rw [Finset.sum_biUnion hdisj_M_even]
        calc
          ∑ v ∈ N_even.attach, ∑ e ∈ M_even v.1 v.2, w e
            ≤ ∑ v ∈ N_even.attach, ∑ e ∈ Tsub v.1, w e :=
              Finset.sum_le_sum fun ⟨v, hv⟩ _ ↦ hM_even_wt v hv
          _ = ∑ v ∈ N_even, ∑ e ∈ Tsub v, w e :=
              Finset.sum_attach N_even (fun v ↦ ∑ e ∈ Tsub v, w e)
      have hT_split : (∑ v ∈ N, ∑ e ∈ Tsub v, w e) =
          (∑ v ∈ N_even, ∑ e ∈ Tsub v, w e) + ∑ v ∈ N_odd, ∑ e ∈ Tsub v, w e := by
        rw [hN_split, Finset.sum_union hN_disj]
      have ha_split : (∑ v ∈ N, w s(a, v)) =
          (∑ v ∈ N_even, w s(a, v)) + ∑ v ∈ N_odd, w s(a, v) := by
        rw [hN_split, Finset.sum_union hN_disj]
      rw [Finset.sum_union (coversSubMatching_disjoint_of_mem hpair_ba_cov hM_rest_cov hdisj_ab_bi),
        Finset.sum_singleton,
        Finset.sum_union (coversSubMatching_disjoint_of_mem hEven_bi hModd_cov hdisj_even_odd_bi),
        hT_weight, hT_split, ha_split]
      omega

omit [DecidableEq V] in
/-- **Constructive Shortcut Tree Matching Theorem**: for every spanning tree `T` of the complete
graph `(⊤ : SimpleGraph V)` on an even-order finite vertex set `V` and every edge weight
`w : Sym2 V → ℕ` satisfying the triangle inequality `w s(x, z) ≤ w s(x, y) + w s(y, z)`, there
exists an edge-set perfect matching `M` of `(⊤ : SimpleGraph V)` with total weight at most
`∑ e ∈ T, w e`. -/
theorem exists_shortcutMatching_of_tree
    (hEven : Even (Fintype.card V)) {T : Finset (Sym2 V)}
    (hT : (⊤ : SimpleGraph V).IsSpanningTree (T : Set (Sym2 V)))
    (w : Sym2 V → ℕ)
    (hw_tri : ∀ x y z : V, w s(x, z) ≤ w s(x, y) + w s(y, z)) :
    ∃ M : Finset (Sym2 V), IsEdgePerfectMatching (⊤ : SimpleGraph V) M ∧
      matchingWeight w M ≤ ∑ e ∈ T, w e := by
  classical
  obtain ⟨n, hn⟩ := hEven
  have huniv : (Finset.univ : Finset V).card = 2 * n := by
    rw [Finset.card_univ, hn, two_mul]
  obtain ⟨M, hMcov, hMwt⟩ :=
    exists_shortcutSubtreeMatching w hw_tri n Finset.univ T huniv (isSubtreeOn_univ hT)
  refine ⟨M, ⟨fun e he ↦ ?_, fun v ↦ hMcov.2 v (Finset.mem_univ v)⟩,
    by simpa [matchingWeight] using hMwt⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact (⊤ : SimpleGraph V).mem_edgeSet.mpr (mt Sym2.mk_isDiag_iff.mp (hMcov.1 s(x, y) he).1)

end ShortcutTreeMatching

end PaperLib.SimpleGraph

