module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Gilmore–Hoffman Characterization of Interval Graphs

This module proves the interval ordering characterization of finite interval graphs and the
classical Gilmore–Hoffman theorem characterizing finite interval graphs as chordal graphs whose
complements are comparability graphs, strictly under standard Lean axioms.

1. **Interval orderings (`def:gh_interval_ordering`, `prop:gh_interval_ordering_api`,
   `thm:gh_interval_ordering_iff`)**: `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrdering`,
   hereditary and isomorphism transport, complement comparability
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrdering.compl_isComparabilityGraph`,
   extraction from closed interval representations
   `PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr.exists_isIntervalOrdering`, and the
   equivalence `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_iff_exists_isIntervalOrdering`
   on finite vertex types.
2. **Gilmore–Hoffman theorem (`thm:gh_compl_comparability`, `thm:gh_gilmore_hoffman`)**:
   unconditional complement comparability
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr.compl_isComparabilityGraph` and
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.compl_isComparabilityGraph` (for arbitrary
   graphs), the sufficiency direction
   `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_of_isChordal_of_compl_isComparabilityGraph`
   via linear ordering of maximal cliques, and the full characterization
`PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_iff_isChordal_and_compl_isComparabilityGraph`
   on finite vertex types.
3. **Concrete examples and sharpness witnesses (`prop:gh_examples`)**: interval ordering and
   complement comparability for `SimpleGraph.pathGraph`, complement comparability of
   `cycleGraph 4` (showing complement comparability alone does not imply intervality), and
   non-comparability of `PaperLib.Combinatorics.IntervalGraph.netGraphᶜ` (showing chordality alone
   does not imply intervality).

## Main declarations

- `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrdering`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalOrdering_def`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalOrdering_iff`,
  `PaperLib.Combinatorics.IntervalGraph.Embedding.isIntervalOrdering`,
  `PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalOrdering_iff`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrdering.compl_isComparabilityGraph`
- `PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr.exists_isIntervalOrdering`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_iff_exists_isIntervalOrdering`
- `PaperLib.Combinatorics.IntervalGraph.IsIntervalRepr.compl_isComparabilityGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.compl_isComparabilityGraph`
- `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_of_isChordal_of_compl_isComparabilityGraph`,
`PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_iff_isChordal_and_compl_isComparabilityGraph`
- `PaperLib.Combinatorics.IntervalGraph.isIntervalOrdering_pathGraph`,
  `PaperLib.Combinatorics.IntervalGraph.compl_isComparabilityGraph_pathGraph`,
  `PaperLib.Combinatorics.IntervalGraph.compl_isComparabilityGraph_cycleGraph_four`,
  `PaperLib.Combinatorics.IntervalGraph.not_compl_isComparabilityGraph_netGraph`
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open SimpleGraph

section IntervalOrdering

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An interval ordering of a simple graph `G` is a strict total order `r` on the vertex set
such that whenever `x < y < z` in `r` and `x` is adjacent to `z`, `x` is also adjacent to `y`. -/
@[expose]
def IsIntervalOrdering (G : SimpleGraph V) (r : V → V → Prop) : Prop :=
  IsStrictTotalOrder V r ∧ ∀ ⦃x y z : V⦄, r x y → r y z → G.Adj x z → G.Adj x y

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrdering`. -/
lemma isIntervalOrdering_def (G : SimpleGraph V) (r : V → V → Prop) :
    IsIntervalOrdering G r =
      (IsStrictTotalOrder V r ∧ ∀ ⦃x y z : V⦄, r x y → r y z → G.Adj x z → G.Adj x y) := by
  rfl

/-- Characterization of `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrdering` as a strict
total order satisfying the left-umbrella adjacency property. -/
theorem isIntervalOrdering_iff {r : V → V → Prop} :
    IsIntervalOrdering G r ↔
      IsStrictTotalOrder V r ∧ ∀ ⦃x y z : V⦄, r x y → r y z → G.Adj x z → G.Adj x y := by
  rfl

/-- Every interval ordering is a strict total order on the vertex type. -/
theorem IsIntervalOrdering.isStrictTotalOrder {r : V → V → Prop}
    (hr : IsIntervalOrdering G r) : IsStrictTotalOrder V r := hr.1

/-- The defining umbrella property of an interval ordering: if `r x y`, `r y z`, and `G.Adj x z`,
then `G.Adj x y`. -/
theorem IsIntervalOrdering.adj_of_lt_of_lt_of_adj {r : V → V → Prop}
    (hr : IsIntervalOrdering G r) {x y z : V} (hxy : r x y) (hyz : r y z)
    (hxz : G.Adj x z) : G.Adj x y := hr.2 hxy hyz hxz

/-- Pulling back an interval ordering along a graph embedding yields an interval ordering. -/
theorem Embedding.isIntervalOrdering (f : G ↪g H) {r : W → W → Prop}
    (hr : IsIntervalOrdering H r) :
    IsIntervalOrdering G (fun u v ↦ r (f u) (f v)) := by
  have : IsStrictTotalOrder W r := hr.1
  refine ⟨{
    irrefl := fun u h ↦ irrefl_of r (f u) h
    trans := fun _ _ _ h₁ h₂ ↦ trans_of r h₁ h₂
    trichotomous := fun u v huv hvu ↦
      f.injective (Std.Trichotomous.trichotomous (r := r) (f u) (f v) huv hvu) },
    fun x y z hxy hyz hxz ↦ f.map_rel_iff.mp (hr.2 hxy hyz (f.map_rel_iff.mpr hxz))⟩

/-- Graph isomorphisms preserve and reflect interval orderings. -/
theorem Iso.isIntervalOrdering_iff (e : G ≃g H) {r : W → W → Prop} :
    IsIntervalOrdering G (fun u v ↦ r (e u) (e v)) ↔ IsIntervalOrdering H r := by
  refine ⟨fun h ↦ ?_, fun h ↦ Embedding.isIntervalOrdering e.toEmbedding h⟩
  have h' := Embedding.isIntervalOrdering e.symm.toEmbedding h
  have hrel : (fun u v : W ↦ r (e (e.symm u)) (e (e.symm v))) = r := by
    funext u v; simp
  simpa [hrel] using h'

/-- If `G` admits an interval ordering, then its complement `Gᶜ` is a comparability graph. -/
theorem IsIntervalOrdering.compl_isComparabilityGraph {r : V → V → Prop}
    (hr : IsIntervalOrdering G r) : Gᶜ.IsComparabilityGraph := by
  have : IsStrictTotalOrder V r := hr.1
  rw [isComparabilityGraph_iff]
  refine ⟨⟨fun u v ↦ r u v ∧ ¬ G.Adj u v⟩, ?_⟩
  rw [Digraph.isTransitiveOrientationOf_iff, Digraph.isOrientationOf_iff, Digraph.isOriented_iff,
    Digraph.isTransitive_iff]
  refine ⟨⟨fun u v huv hvu ↦ asymm_of r huv.1 hvu.1, ?_⟩,
    fun x y z hxy hyz ↦ ⟨trans_of r hxy.1 hyz.1, fun hxz ↦ hxy.2 (hr.2 hxy.1 hyz.1 hxz)⟩⟩
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, compl_adj]
  constructor
  · rintro ⟨hne, ⟨huv, hna⟩ | ⟨hvu, hna⟩⟩
    · exact ⟨hne, hna⟩
    · exact ⟨hne, fun h ↦ hna h.symm⟩
  · rintro ⟨hne, hna⟩
    refine ⟨hne, ?_⟩
    rcases trichotomous_of r u v with huv | rfl | hvu
    · exact .inl ⟨huv, hna⟩
    · exact (hne rfl).elim
    · exact .inr ⟨hvu, fun h ↦ hna h.symm⟩

/-- Every closed interval representation of `G` in a linear order induces an interval ordering by
sorting vertices by nondecreasing left endpoint and breaking ties via a well-ordering of `V`. -/
theorem IsClosedIntervalRepr.exists_isIntervalOrdering {α : Type*} [LinearOrder α]
    {l r : V → α} (hlr : IsClosedIntervalRepr G l r) :
    ∃ ord : V → V → Prop, IsIntervalOrdering G ord := by
  let ord : V → V → Prop := fun x y ↦ l x < l y ∨ (l x = l y ∧ WellOrderingRel x y)
  refine ⟨ord, {
    irrefl := fun x hx ↦ by
      rcases hx with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact irrefl_of WellOrderingRel x h
    trans := fun x y z hxy hyz ↦ by
      rcases hxy with hxy | ⟨hxy, hxy'⟩ <;> rcases hyz with hyz | ⟨hyz, hyz'⟩
      · exact .inl (lt_trans hxy hyz)
      · exact .inl (hyz ▸ hxy)
      · exact .inl (hxy.symm ▸ hyz)
      · exact .inr ⟨hxy.trans hyz, trans_of WellOrderingRel hxy' hyz'⟩
    trichotomous := fun x y hxy hyx ↦ by
      have hle : l x = l y := le_antisymm
        (le_of_not_gt fun h ↦ hyx (.inl h)) (le_of_not_gt fun h ↦ hxy (.inl h))
      exact Std.Trichotomous.trichotomous (r := WellOrderingRel) x y
        (fun h ↦ hxy (.inr ⟨hle, h⟩)) (fun h ↦ hyx (.inr ⟨hle.symm, h⟩)) },
    fun x y z hxy hyz hxz ↦ ?_⟩
  have hne : x ≠ y := by
    rintro rfl
    rcases hxy with h | ⟨_, h⟩
    · exact lt_irrefl _ h
    · exact irrefl_of WellOrderingRel x h
  have hxy_le : l x ≤ l y := hxy.elim le_of_lt (fun h ↦ h.1.le)
  have hyz_le : l y ≤ l z := hyz.elim le_of_lt (fun h ↦ h.1.le)
  have hxz_le : l z ≤ r x := ((hlr.adj_iff_le hxz.ne).mp hxz).2
  exact (hlr.adj_iff_le hne).mpr ⟨hxy_le.trans (hlr.le y), hyz_le.trans hxz_le⟩

private lemma exists_orderIso_fin_of_isStrictTotalOrder [Fintype V] {r : V → V → Prop}
    (hr : IsStrictTotalOrder V r) :
    ∃ φ : V ≃ Fin (Fintype.card V), ∀ x y : V, r x y ↔ φ x < φ y := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO r
  let e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  exact ⟨e.toEquiv, fun x y ↦ e.lt_iff_lt.symm⟩

/-- A finite simple graph is an interval graph if and only if it admits an interval ordering. -/
theorem isIntervalGraph_iff_exists_isIntervalOrdering [Finite V] {G : SimpleGraph V} :
    IsIntervalGraph G ↔ ∃ r : V → V → Prop, IsIntervalOrdering G r := by
  constructor
  · intro hG
    rcases (isIntervalGraph_iff_exists_isClosedIntervalRepr (G := G)).mp hG with ⟨l, r, hlr⟩
    exact hlr.exists_isIntervalOrdering
  · rintro ⟨r, hr⟩
    classical
    have : Fintype V := Fintype.ofFinite V
    rcases exists_orderIso_fin_of_isStrictTotalOrder hr.1 with ⟨φ, hφ⟩
    let S : V → Finset V := fun u ↦
      Finset.univ.filter fun w ↦ φ u ≤ φ w ∧ (u = w ∨ G.Adj u w)
    have hS : ∀ u : V, (S u).Nonempty := fun u ↦
      ⟨u, by simp [S]⟩
    let uMax : V → Fin (Fintype.card V) := fun u ↦ (S u).sup' (hS u) φ
    let l : V → ℝ := fun u ↦ ((φ u : ℕ) : ℝ)
    let uR : V → ℝ := fun u ↦ ((uMax u : ℕ) : ℝ)
    refine IsClosedIntervalRepr.isIntervalGraph (l := l) (r := uR) ?_
    rw [isClosedIntervalRepr_iff_max_le_min]
    have hle : ∀ v : V, l v ≤ uR v := fun v ↦ by
      have hv : v ∈ S v := by simp [S]
      have hfin : φ v ≤ uMax v := Finset.le_sup' φ hv
      exact Nat.cast_le.mpr hfin
    refine ⟨hle, fun x y hne ↦ ?_⟩
    suffices haux : ∀ {a b : V}, φ a < φ b → (G.Adj a b ↔ l a ≤ uR b ∧ l b ≤ uR a) by
      have hne' : φ x ≠ φ y := fun h ↦ hne (φ.injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [max_le_iff, le_min_iff, le_min_iff]
        exact (haux hlt).trans ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨hle x, h₁⟩, ⟨h₂, hle y⟩⟩,
          fun ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩ ↦ ⟨h₁, h₂⟩⟩
      · rw [adj_comm, max_le_iff, le_min_iff, le_min_iff]
        exact (haux hgt).trans ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨hle x, h₂⟩, ⟨h₁, hle y⟩⟩,
          fun ⟨⟨_, h₂⟩, ⟨h₁, _⟩⟩ ↦ ⟨h₁, h₂⟩⟩
    intro a b hab
    constructor
    · intro hadj
      have hb : b ∈ S a := by
        simp [S, le_of_lt hab, hadj]
      have hfin : φ b ≤ uMax a := Finset.le_sup' φ hb
      exact ⟨(Nat.cast_le.mpr (le_of_lt hab)).trans (hle b), Nat.cast_le.mpr hfin⟩
    · rintro ⟨_, hba⟩
      have hfin : φ b ≤ uMax a := Fin.le_def.mpr (Nat.cast_le.mp hba)
      rcases Finset.exists_mem_eq_sup' (hS a) φ with ⟨z, hz, hzeq⟩
      have hbz : φ b ≤ φ z := hzeq ▸ hfin
      have hz' : φ a ≤ φ z ∧ (a = z ∨ G.Adj a z) := (Finset.mem_filter.mp hz).2
      have haz_lt : φ a < φ z := lt_of_lt_of_le hab hbz
      have haz_ne : a ≠ z := fun h ↦ (ne_of_lt haz_lt) (congrArg φ h)
      have haz : G.Adj a z := hz'.2.resolve_left haz_ne
      rcases eq_or_lt_of_le hbz with hbeq | hblt
      · rwa [φ.injective hbeq]
      · exact hr.2 ((hφ a b).mpr hab) ((hφ b z).mpr hblt) haz

end IntervalOrdering

section GilmoreHoffman

variable {V α : Type*} [LinearOrder α] {G : SimpleGraph V}

/-- The complement of any graph admitting an order-connected interval representation in a linear
order is a comparability graph (via the strict left-to-right order on disjoint intervals). -/
theorem IsIntervalRepr.compl_isComparabilityGraph {I : V → Set α}
    (hI : IsIntervalRepr G I) : Gᶜ.IsComparabilityGraph := by
  rw [isComparabilityGraph_iff]
  refine ⟨⟨fun u v ↦ ∀ a ∈ I u, ∀ b ∈ I v, a < b⟩, ?_⟩
  rw [Digraph.isTransitiveOrientationOf_iff, Digraph.isOrientationOf_iff, Digraph.isOriented_iff,
    Digraph.isTransitive_iff]
  refine ⟨⟨fun u v huv hvu ↦ ?_, ?_⟩, fun u v w huv hvw a ha c hc ↦ ?_⟩
  · rcases hI.nonempty u with ⟨a, ha⟩
    rcases hI.nonempty v with ⟨b, hb⟩
    exact lt_asymm (huv a ha b hb) (hvu b hb a ha)
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, compl_adj]
    constructor
    · rintro ⟨hne, huv | hvu⟩
      · refine ⟨hne, fun hadj ↦ ?_⟩
        rcases hI.inter_nonempty_of_adj hadj with ⟨c, hcu, hcv⟩
        exact lt_irrefl c (huv c hcu c hcv)
      · refine ⟨hne, fun hadj ↦ ?_⟩
        rcases hI.inter_nonempty_of_adj hadj with ⟨c, hcu, hcv⟩
        exact lt_irrefl c (hvu c hcv c hcu)
    · rintro ⟨hne, hna⟩
      refine ⟨hne, ?_⟩
      have hdisj : ∀ x, x ∈ I u → x ∉ I v := fun x hxu hxv ↦
        hna ((hI.adj_iff hne).mpr ⟨x, hxu, hxv⟩)
      rcases hI.nonempty u with ⟨a₀, ha₀⟩
      rcases hI.nonempty v with ⟨b₀, hb₀⟩
      have hab_ne : a₀ ≠ b₀ := fun h ↦ hdisj a₀ ha₀ (h ▸ hb₀)
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · refine .inl fun a ha b hb ↦ lt_of_not_ge fun hba ↦ ?_
        rcases le_or_gt a₀ b with ha₀b | hba₀
        · exact hdisj b ((hI.ordConnected u).out ha₀ ha ⟨ha₀b, hba⟩) hb
        · exact hdisj a₀ ha₀ ((hI.ordConnected v).out hb hb₀ ⟨le_of_lt hba₀, le_of_lt hlt⟩)
      · refine .inr fun b hb a ha ↦ lt_of_not_ge fun hab ↦ ?_
        rcases le_or_gt b₀ a with hb₀a | hab₀
        · exact hdisj a ha ((hI.ordConnected v).out hb₀ hb ⟨hb₀a, hab⟩)
        · exact hdisj b₀ ((hI.ordConnected u).out ha ha₀ ⟨le_of_lt hab₀, le_of_lt hgt⟩) hb₀
  · rcases hI.nonempty v with ⟨b, hb⟩
    exact lt_trans (huv a ha b hb) (hvw b hb c hc)

/-- The complement of any interval graph is a comparability graph. -/
theorem IsIntervalGraph.compl_isComparabilityGraph (hG : IsIntervalGraph G) :
    Gᶜ.IsComparabilityGraph := by
  rcases hG with ⟨I, hI⟩
  exact hI.compl_isComparabilityGraph

private lemma not_induced_four_cycle (hchord : G.IsChordal) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac_ne : a ≠ c) (hac : ¬ G.Adj a c) (hbd_ne : b ≠ d) (hbd : ¬ G.Adj b d) : False := by
  have hempty : IsEmpty (cycleGraph 4 ↪g G) :=
    (isChordal_iff_forall_isEmpty_cycleGraph_embedding (G := G)).mp hchord 4 (by omega)
  let f : Fin 4 → V
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    all_goals first
      | rfl
      | exact (hab.ne hij).elim
      | exact (hab.ne hij.symm).elim
      | exact (hbc.ne hij).elim
      | exact (hbc.ne hij.symm).elim
      | exact (hcd.ne hij).elim
      | exact (hcd.ne hij.symm).elim
      | exact (hda.ne hij).elim
      | exact (hda.ne hij.symm).elim
      | exact (hac_ne hij).elim
      | exact (hac_ne hij.symm).elim
      | exact (hbd_ne hij).elim
      | exact (hbd_ne hij.symm).elim
  have hca : ¬ G.Adj c a := fun h ↦ hac h.symm
  have hdb : ¬ G.Adj d b := fun h ↦ hbd h.symm
  have hmap : ∀ {i j : Fin 4}, G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [f]
    all_goals first
      | exact iff_of_true hab (by decide)
      | exact iff_of_true hab.symm (by decide)
      | exact iff_of_true hbc (by decide)
      | exact iff_of_true hbc.symm (by decide)
      | exact iff_of_true hcd (by decide)
      | exact iff_of_true hcd.symm (by decide)
      | exact iff_of_true hda (by decide)
      | exact iff_of_true hda.symm (by decide)
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_false hac (by decide)
      | exact iff_of_false hca (by decide)
      | exact iff_of_false hbd (by decide)
      | exact iff_of_false hdb (by decide)
  exact hempty.false ⟨⟨f, hinj⟩, hmap⟩

private lemma cliqueRel_asymm [Fintype V] {D : Digraph V}
    (hchord : G.IsChordal) (hD : D.IsTransitiveOrientationOf Gᶜ)
    {C₁ C₂ : {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (h12 : ∃ x ∈ C₁.1, ∃ y ∈ C₂.1, D.Adj x y)
    (h21 : ∃ y' ∈ C₂.1, ∃ x' ∈ C₁.1, D.Adj y' x') : False := by
  have hcl₁ : G.IsClique (C₁.1 : Set V) := isClique_of_mem_maximalCliquesFinset C₁.2
  have hcl₂ : G.IsClique (C₂.1 : Set V) := isClique_of_mem_maximalCliquesFinset C₂.2
  have hnot_in_clique : ∀ {C : Finset V}, G.IsClique (C : Set V) →
      ∀ {u v : V}, u ∈ C → v ∈ C → ¬ D.Adj u v := fun {_} hcl {_ _} hu hv huv ↦ by
    have hcomp : Gᶜ.Adj _ _ := hD.adj_of_adj huv
    exact hcomp.2 (hcl hu hv hcomp.1)
  rcases h12 with ⟨x, hx₁, y, hy₂, hxy⟩
  rcases h21 with ⟨y', hy'₂, x', hx'₁, hy'x'⟩
  have hxy_c : x ≠ y ∧ ¬ G.Adj x y := hD.adj_of_adj hxy
  have hy'x'_c : y' ≠ x' ∧ ¬ G.Adj y' x' := hD.adj_of_adj hy'x'
  have hxx' : x ≠ x' := fun h ↦
    hnot_in_clique hcl₂ hy'₂ hy₂ (hD.isTransitive.trans (h ▸ hy'x') hxy)
  have hyy' : y ≠ y' := fun h ↦
    hnot_in_clique hcl₁ hx₁ hx'₁ (hD.isTransitive.trans hxy (h ▸ hy'x'))
  have hxy'_ne : x ≠ y' := fun h ↦
    hnot_in_clique hcl₁ hx₁ hx'₁ (h ▸ hy'x')
  have hx'y_ne : x' ≠ y := fun h ↦
    hnot_in_clique hcl₂ hy'₂ hy₂ (h ▸ hy'x')
  have hG_xx' : G.Adj x x' := hcl₁ hx₁ hx'₁ hxx'
  have hG_yy' : G.Adj y y' := hcl₂ hy₂ hy'₂ hyy'
  have hG_xy' : G.Adj x y' := by
    by_contra hna
    rcases hD.adj_or_adj_of_adj (u := x) (v := y') ⟨hxy'_ne, hna⟩ with h | h
    · exact hnot_in_clique hcl₁ hx₁ hx'₁ (hD.isTransitive.trans h hy'x')
    · exact hnot_in_clique hcl₂ hy'₂ hy₂ (hD.isTransitive.trans h hxy)
  have hG_x'y : G.Adj x' y := by
    by_contra hna
    rcases hD.adj_or_adj_of_adj (u := x') (v := y) ⟨hx'y_ne, hna⟩ with h | h
    · exact hnot_in_clique hcl₂ hy'₂ hy₂ (hD.isTransitive.trans hy'x' h)
    · exact hnot_in_clique hcl₁ hx₁ hx'₁ (hD.isTransitive.trans hxy h)
  exact not_induced_four_cycle hchord hG_xx' hG_x'y hG_yy' hG_xy'.symm
    hxy_c.1 hxy_c.2 hy'x'_c.1.symm (fun h ↦ hy'x'_c.2 h.symm)

private lemma cliqueRel_trans [Fintype V] {D : Digraph V}
    (hchord : G.IsChordal) (hD : D.IsTransitiveOrientationOf Gᶜ)
    {C₁ C₂ C₃ : {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (h12 : ∃ x ∈ C₁.1, ∃ y ∈ C₂.1, D.Adj x y)
    (h23 : ∃ x ∈ C₂.1, ∃ y ∈ C₃.1, D.Adj x y) :
    ∃ x ∈ C₁.1, ∃ y ∈ C₃.1, D.Adj x y := by
  by_contra h13
  have h21 : ¬ ∃ x ∈ C₂.1, ∃ y ∈ C₁.1, D.Adj x y := fun h ↦ cliqueRel_asymm hchord hD h12 h
  have h32 : ¬ ∃ x ∈ C₃.1, ∃ y ∈ C₂.1, D.Adj x y := fun h ↦ cliqueRel_asymm hchord hD h23 h
  have hcl₂ : G.IsClique (C₂.1 : Set V) := isClique_of_mem_maximalCliquesFinset C₂.2
  rcases h12 with ⟨a₁, ha₁, b₂, hb₂, ha₁b₂⟩
  rcases h23 with ⟨a₂, ha₂, b₃, hb₃, ha₂b₃⟩
  have ha₁b₂_c : a₁ ≠ b₂ ∧ ¬ G.Adj a₁ b₂ := hD.adj_of_adj ha₁b₂
  have ha₂b₃_c : a₂ ≠ b₃ ∧ ¬ G.Adj a₂ b₃ := hD.adj_of_adj ha₂b₃
  have ha₂b₂_ne : a₂ ≠ b₂ := fun h ↦
    h13 ⟨a₁, ha₁, b₃, hb₃, hD.isTransitive.trans ha₁b₂ (h ▸ ha₂b₃)⟩
  have hG_a₂b₂ : G.Adj a₂ b₂ := hcl₂ ha₂ hb₂ ha₂b₂_ne
  have ha₁b₃_ne : a₁ ≠ b₃ := fun h ↦ h21 ⟨a₂, ha₂, a₁, ha₁, h ▸ ha₂b₃⟩
  have hG_a₁b₃ : G.Adj a₁ b₃ := by
    by_contra hna
    rcases hD.adj_or_adj_of_adj (u := a₁) (v := b₃) ⟨ha₁b₃_ne, hna⟩ with h | h
    · exact h13 ⟨a₁, ha₁, b₃, hb₃, h⟩
    · exact h21 ⟨a₂, ha₂, a₁, ha₁, hD.isTransitive.trans ha₂b₃ h⟩
  have ha₁a₂_ne : a₁ ≠ a₂ := fun h ↦ h13 ⟨a₁, ha₁, b₃, hb₃, h ▸ ha₂b₃⟩
  have hG_a₁a₂ : G.Adj a₁ a₂ := by
    by_contra hna
    rcases hD.adj_or_adj_of_adj (u := a₁) (v := a₂) ⟨ha₁a₂_ne, hna⟩ with h | h
    · exact h13 ⟨a₁, ha₁, b₃, hb₃, hD.isTransitive.trans h ha₂b₃⟩
    · exact h21 ⟨a₂, ha₂, a₁, ha₁, h⟩
  have hb₂b₃_ne : b₂ ≠ b₃ := fun h ↦ h13 ⟨a₁, ha₁, b₃, hb₃, h ▸ ha₁b₂⟩
  have hG_b₂b₃ : G.Adj b₂ b₃ := by
    by_contra hna
    rcases hD.adj_or_adj_of_adj (u := b₂) (v := b₃) ⟨hb₂b₃_ne, hna⟩ with h | h
    · exact h13 ⟨a₁, ha₁, b₃, hb₃, hD.isTransitive.trans ha₁b₂ h⟩
    · exact h32 ⟨b₃, hb₃, b₂, hb₂, h⟩
  exact not_induced_four_cycle hchord hG_a₁a₂ hG_a₂b₂ hG_b₂b₃ hG_a₁b₃.symm
    ha₁b₂_c.1 ha₁b₂_c.2 ha₂b₃_c.1 ha₂b₃_c.2

/-- **Gilmore–Hoffman theorem (sufficiency)**: every finite chordal graph whose complement is a
comparability graph is an interval graph. -/
theorem isIntervalGraph_of_isChordal_of_compl_isComparabilityGraph [Finite V]
    {G : SimpleGraph V} (hchord : G.IsChordal) (hcomp : Gᶜ.IsComparabilityGraph) :
    IsIntervalGraph G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases isComparabilityGraph_iff.mp hcomp with ⟨D, hD⟩
  let K := {C : Finset V // C ∈ G.maximalCliquesFinset}
  let rel : K → K → Prop := fun C₁ C₂ ↦ ∃ x ∈ C₁.1, ∃ y ∈ C₂.1, D.Adj x y
  have hsto : IsStrictTotalOrder K rel := {
    irrefl := fun C ⟨x, hx, y, hy, hxy⟩ ↦ by
      have hcl : G.IsClique (C.1 : Set V) := isClique_of_mem_maximalCliquesFinset C.2
      have hxy_c : x ≠ y ∧ ¬ G.Adj x y := hD.adj_of_adj hxy
      exact hxy_c.2 (hcl hx hy hxy_c.1)
    trans := fun _ _ _ h12 h23 ↦ cliqueRel_trans hchord hD h12 h23
    trichotomous := fun C₁ C₂ h12 h21 ↦ by
      by_contra heq
      have hnsub : ¬ (C₁.1 ⊆ C₂.1) := fun hsub ↦ by
        have hmax₁ := maximal_isClique_of_mem_maximalCliquesFinset C₁.2
        have hcl₂ := isClique_of_mem_maximalCliquesFinset C₂.2
        have hset : (C₁.1 : Set V) = (C₂.1 : Set V) :=
          le_antisymm (Finset.coe_subset.mpr hsub) (hmax₁.2 hcl₂ (Finset.coe_subset.mpr hsub))
        exact heq (Subtype.ext (Finset.coe_injective hset))
      rcases Finset.not_subset.mp hnsub with ⟨x, hx₁, hx₂⟩
      have hmax₂ :=
        maximal_isClique_iff_forall_notMem_exists_not_adj.mp
          (maximal_isClique_of_mem_maximalCliquesFinset C₂.2)
      rcases hmax₂.2 x (by simpa using hx₂) with ⟨y, hy₂, hna⟩
      have hxy_ne : x ≠ y := fun h ↦ hx₂ (h ▸ hy₂)
      rcases hD.adj_or_adj_of_adj (u := x) (v := y) ⟨hxy_ne, hna⟩ with h | h
      · exact h12 ⟨x, hx₁, y, hy₂, h⟩
      · exact h21 ⟨y, hy₂, x, hx₁, h⟩ }
  have hconsec : ∀ {C₁ C₂ C₃ : K} {v : V}, rel C₁ C₂ → rel C₂ C₃ →
      v ∈ C₁.1 → v ∈ C₃.1 → v ∈ C₂.1 := by
    intro C₁ C₂ C₃ v h12 h23 hv₁ hv₃
    by_contra hv₂
    have hmax₂ :=
      maximal_isClique_iff_forall_notMem_exists_not_adj.mp
        (maximal_isClique_of_mem_maximalCliquesFinset C₂.2)
    rcases hmax₂.2 v (by simpa using hv₂) with ⟨y, hy₂, hna⟩
    have hvy_ne : v ≠ y := fun h ↦ hv₂ (h ▸ hy₂)
    rcases hD.adj_or_adj_of_adj (u := v) (v := y) ⟨hvy_ne, hna⟩ with h | h
    · exact cliqueRel_asymm hchord hD h23 ⟨v, hv₃, y, hy₂, h⟩
    · exact cliqueRel_asymm hchord hD h12 ⟨y, hy₂, v, hv₁, h⟩
  rcases exists_orderIso_fin_of_isStrictTotalOrder hsto with ⟨φ, hφ⟩
  let M : V → Finset K := fun v ↦ Finset.univ.filter fun C : K ↦ v ∈ C.1
  have hM : ∀ v : V, (M v).Nonempty := fun v ↦ by
    have hcl : G.IsClique (({v} : Finset V) : Set V) := by simp
    rcases exists_mem_maximalCliquesFinset_of_isClique hcl with ⟨C, hC, hvC⟩
    exact ⟨⟨C, hC⟩, by simp [M, Finset.singleton_subset_iff.mp hvC]⟩
  let iMin : V → Fin (Fintype.card K) := fun v ↦ (M v).inf' (hM v) φ
  let iMax : V → Fin (Fintype.card K) := fun v ↦ (M v).sup' (hM v) φ
  let l : V → ℝ := fun v ↦ ((iMin v : ℕ) : ℝ)
  let r : V → ℝ := fun v ↦ ((iMax v : ℕ) : ℝ)
  have hmem_of_between : ∀ (v : V) (k : Fin (Fintype.card K)),
      iMin v ≤ k → k ≤ iMax v → v ∈ (φ.symm k).1 := by
    intro v k hlo hhi
    rcases Finset.exists_mem_eq_inf' (hM v) φ with ⟨C₁, hC₁, h₁⟩
    rcases Finset.exists_mem_eq_sup' (hM v) φ with ⟨C₃, hC₃, h₃⟩
    have hv₁ : v ∈ C₁.1 := (Finset.mem_filter.mp hC₁).2
    have hv₃ : v ∈ C₃.1 := (Finset.mem_filter.mp hC₃).2
    have hlo' : φ C₁ ≤ φ (φ.symm k) := by
      rw [φ.apply_symm_apply, ← h₁]; exact hlo
    have hhi' : φ (φ.symm k) ≤ φ C₃ := by
      rw [φ.apply_symm_apply, ← h₃]; exact hhi
    rcases eq_or_lt_of_le hlo' with hlt₁ | hlt₁
    · rwa [← φ.injective hlt₁]
    · rcases eq_or_lt_of_le hhi' with hlt₃ | hlt₃
      · rwa [φ.injective hlt₃]
      · exact hconsec ((hφ _ _).mpr hlt₁) ((hφ _ _).mpr hlt₃) hv₁ hv₃
  refine IsClosedIntervalRepr.isIntervalGraph (l := l) (r := r) ?_
  rw [isClosedIntervalRepr_iff_max_le_min]
  have hle : ∀ v : V, l v ≤ r v := fun v ↦ by
    rcases hM v with ⟨C, hC⟩
    exact Nat.cast_le.mpr ((Finset.inf'_le φ hC).trans (Finset.le_sup' φ hC))
  refine ⟨hle, fun u v hne ↦ ?_⟩
  constructor
  · intro huv
    have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
      simp [isClique_iff, Set.Pairwise, huv, huv.symm]
    rcases exists_mem_maximalCliquesFinset_of_isClique hcl with ⟨C, hC, hsub⟩
    have huC : (⟨C, hC⟩ : K) ∈ M u := by
      simp [M, hsub (by simp : u ∈ ({u, v} : Finset V))]
    have hvC : (⟨C, hC⟩ : K) ∈ M v := by
      simp [M, hsub (by simp : v ∈ ({u, v} : Finset V))]
    have hu_lo : l u ≤ ((φ ⟨C, hC⟩ : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.inf'_le φ huC)
    have hu_hi : ((φ ⟨C, hC⟩ : ℕ) : ℝ) ≤ r u := Nat.cast_le.mpr (Finset.le_sup' φ huC)
    have hv_lo : l v ≤ ((φ ⟨C, hC⟩ : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.inf'_le φ hvC)
    have hv_hi : ((φ ⟨C, hC⟩ : ℕ) : ℝ) ≤ r v := Nat.cast_le.mpr (Finset.le_sup' φ hvC)
    exact (max_le hu_lo hv_lo).trans (le_min hu_hi hv_hi)
  · intro hle'
    have h1 : iMin u ≤ iMax v :=
      Fin.le_def.mpr (Nat.cast_le.mp ((le_max_left _ _).trans (hle'.trans (min_le_right _ _))))
    have h2 : iMin v ≤ iMax u :=
      Fin.le_def.mpr (Nat.cast_le.mp ((le_max_right _ _).trans (hle'.trans (min_le_left _ _))))
    have h3 : iMin u ≤ iMax u := Fin.le_def.mpr (Nat.cast_le.mp (hle u))
    have h4 : iMin v ≤ iMax v := Fin.le_def.mpr (Nat.cast_le.mp (hle v))
    let k := max (iMin u) (iMin v)
    have hu : u ∈ (φ.symm k).1 := hmem_of_between u k (le_max_left _ _) (max_le h3 h2)
    have hv : v ∈ (φ.symm k).1 := hmem_of_between v k (le_max_right _ _) (max_le h1 h4)
    exact isClique_of_mem_maximalCliquesFinset (φ.symm k).2 hu hv hne

/-- **Gilmore–Hoffman theorem (1962)**: a finite simple graph is an interval graph if and only if
it is chordal and its complement is a comparability graph. -/
theorem isIntervalGraph_iff_isChordal_and_compl_isComparabilityGraph [Finite V]
    {G : SimpleGraph V} :
    IsIntervalGraph G ↔ G.IsChordal ∧ Gᶜ.IsComparabilityGraph :=
  ⟨fun hG ↦ ⟨hG.isChordal, hG.compl_isComparabilityGraph⟩,
    fun ⟨hchord, hcomp⟩ ↦ isIntervalGraph_of_isChordal_of_compl_isComparabilityGraph hchord hcomp⟩

end GilmoreHoffman

section Examples

/-- The standard linear order on `Fin n` is an interval ordering of `pathGraph n`. -/
theorem isIntervalOrdering_pathGraph (n : ℕ) :
    IsIntervalOrdering (pathGraph n) (· < ·) := by
  refine ⟨inferInstance, fun x y z hxy hyz hxz ↦ ?_⟩
  rw [pathGraph_adj] at hxz ⊢
  omega

/-- The complement of every finite path graph is a comparability graph. -/
theorem compl_isComparabilityGraph_pathGraph (n : ℕ) :
    (pathGraph n)ᶜ.IsComparabilityGraph :=
  (isIntervalOrdering_pathGraph n).compl_isComparabilityGraph

/-- The complement of `cycleGraph 4` is a comparability graph (witnessing that complement
comparability alone does not imply intervality in the Gilmore–Hoffman theorem). -/
theorem compl_isComparabilityGraph_cycleGraph_four :
    (cycleGraph 4)ᶜ.IsComparabilityGraph := by
  rw [isComparabilityGraph_iff]
  refine ⟨⟨fun u v : Fin 4 ↦ u < v ∧ (cycleGraph 4)ᶜ.Adj u v⟩, ?_⟩
  rw [Digraph.isTransitiveOrientationOf_iff, Digraph.isOrientationOf_iff, Digraph.isOriented_iff,
    Digraph.isTransitive_iff]
  refine ⟨⟨fun u v huv hvu ↦ lt_asymm huv.1 hvu.1, ?_⟩, fun x y z hxy hyz ↦ ?_⟩
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, compl_adj]
    constructor
    · rintro ⟨hne, ⟨_, _, hna⟩ | ⟨_, _, hna⟩⟩
      · exact ⟨hne, hna⟩
      · exact ⟨hne, fun h ↦ hna h.symm⟩
    · rintro ⟨hne, hna⟩
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact .inl ⟨hlt, hne, hna⟩
      · exact .inr ⟨hgt, hne.symm, fun h ↦ hna h.symm⟩
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [cycleGraph_adj]

/-- The complement of the `6`-vertex net graph is not a comparability graph (witnessing that
chordality alone does not imply intervality in the Gilmore–Hoffman theorem). -/
theorem not_compl_isComparabilityGraph_netGraph : ¬ netGraphᶜ.IsComparabilityGraph :=
  fun hcomp ↦ not_isIntervalGraph_netGraph
    (isIntervalGraph_of_isChordal_of_compl_isComparabilityGraph isChordal_netGraph hcomp)

end Examples

end PaperLib.Combinatorics.IntervalGraph
