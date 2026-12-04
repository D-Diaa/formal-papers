module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Whitney's Line Graph Isomorphism Theorem

This module proves Whitney's line graph isomorphism theorem and its induced-subgraph containment
consequence for finite connected simple graphs under standard Lean axioms:

1. **Connectedness and the claw--triangle exception**:
   - `SimpleGraph.Connected.lineGraph_of_nonempty`: the line graph of any connected simple graph
     with a nonempty edge set is connected.
   - `SimpleGraph.lineGraphCycleThreeIsoStarFour` and
     `SimpleGraph.not_nonempty_cycleGraph_three_iso_starGraph_four`: the triangle `cycleGraph 3`
     and the claw `starGraph (0 : Fin 4)` have isomorphic line graphs while not being isomorphic
     themselves.
2. **Whitney's theorem (`whitney_lineGraph_iso`)**: if `G` and `H` are finite connected simple
   graphs with isomorphic line graphs `G.lineGraph ≃g H.lineGraph`, then either `G` and `H` are
   isomorphic, or `{G, H}` is `{cycleGraph 3, starGraph (0 : Fin 4)}` up to isomorphism. Whenever
   `H.lineGraph` is not isomorphic to `(cycleGraph 3).lineGraph`, line-graph isomorphism implies
   graph isomorphism (`SimpleGraph.nonempty_iso_of_lineGraph_iso`).
3. **Subgraph containment from induced line-graph containment
   (`isContained_of_isIndContained_lineGraph`)**: if `G` and `H` are finite connected simple
   graphs, `H.lineGraph` is not isomorphic to `(cycleGraph 3).lineGraph`, and
   `H.lineGraph ⊴ G.lineGraph`, then `H ⊑ G`.

## Main declarations

- **Connectedness and exception witnesses**: `SimpleGraph.Connected.lineGraph_of_nonempty`,
  `SimpleGraph.lineGraphCycleThreeIsoStarFour`,
  `SimpleGraph.not_nonempty_cycleGraph_three_iso_starGraph_four`.
- **Whitney's theorem**: `SimpleGraph.whitney_lineGraph_iso`,
  `SimpleGraph.nonempty_iso_of_lineGraph_iso`.
- **Induced line-graph containment**: `SimpleGraph.isContained_of_isIndContained_lineGraph`.
-/

public section

namespace SimpleGraph

/-! ### Section 1: Connectedness of Line Graphs and the Claw--Triangle Exception -/

private lemma reachable_lineGraph_of_mem {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {x : V} (hx₁ : x ∈ (e₁.1 : Sym2 V)) (hx₂ : x ∈ (e₂.1 : Sym2 V)) :
    G.lineGraph.Reachable e₁ e₂ := by
  by_cases h : e₁ = e₂
  · exact h ▸ Reachable.refl e₁
  · exact (lineGraph_adj_iff_exists.mpr ⟨h, x, hx₁, hx₂⟩).reachable

private lemma reachable_lineGraph_of_walk {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) :
    ∀ {e₁ e₂ : G.edgeSet}, x ∈ (e₁.1 : Sym2 V) → y ∈ (e₂.1 : Sym2 V) →
      G.lineGraph.Reachable e₁ e₂ := by
  induction p with
  | nil => exact fun hx₁ hx₂ ↦ reachable_lineGraph_of_mem hx₁ hx₂
  | @cons u v w huv q ih =>
    intro e₁ e₂ hu₁ hw₂
    let emid : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    exact (reachable_lineGraph_of_mem hu₁ (Sym2.mem_mk_left u v : u ∈ (emid.1 : Sym2 V))).trans
      (@ih emid e₂ (Sym2.mem_mk_right u v) hw₂)

/-- The line graph of a connected simple graph with at least one edge is connected. -/
theorem Connected.lineGraph_of_nonempty {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (he : G.edgeSet.Nonempty) :
    G.lineGraph.Connected := by
  refine G.lineGraph.connected_iff.mpr ⟨fun e₁ e₂ ↦ ?_, he.to_subtype⟩
  rcases e₁ with ⟨q₁, _⟩
  rcases e₂ with ⟨q₂, _⟩
  induction q₁ using Sym2.ind with | _ u₁ v₁ =>
  induction q₂ using Sym2.ind with | _ u₂ v₂ =>
  obtain ⟨p⟩ := hG u₁ u₂
  exact reachable_lineGraph_of_walk p (Sym2.mem_mk_left u₁ v₁) (Sym2.mem_mk_left u₂ v₂)

private lemma lineGraph_cycleGraph_three_eq_top :
    (cycleGraph 3).lineGraph = ⊤ := by
  ext ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
  simp only [top_adj, lineGraph_adj_iff_exists, ne_eq, Subtype.mk.injEq]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  induction q₁ using Sym2.ind with | _ a b =>
  induction q₂ using Sym2.ind with | _ c d =>
  rw [mem_edgeSet] at hq₁ hq₂
  have hab : a ≠ b := hq₁.ne
  have hcd : c ≠ d := hq₂.ne
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma lineGraph_starGraph_four_eq_top :
    (starGraph (0 : Fin 4)).lineGraph = ⊤ := by
  ext ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
  simp only [top_adj, lineGraph_adj_iff_exists, ne_eq, Subtype.mk.injEq]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, 0, ?_, ?_⟩⟩
  · induction q₁ using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, starGraph_adj] at hq₁
    rcases hq₁.2 with rfl | rfl <;> simp
  · induction q₂ using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, starGraph_adj] at hq₂
    rcases hq₂.2 with rfl | rfl <;> simp

private def cycleThreeEdgeEquivFin : (cycleGraph 3).edgeSet ≃ Fin 3 where
  toFun e :=
    if (0 : Fin 3) ∉ (e.1 : Sym2 (Fin 3)) then 0
    else if (1 : Fin 3) ∉ (e.1 : Sym2 (Fin 3)) then 1
    else 2
  invFun i := ⟨s(i + 1, i + 2), by fin_cases i <;> decide⟩
  left_inv := by
    rintro ⟨q, hq⟩
    induction q using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at hq
    have hab : a ≠ b := hq.ne
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
  right_inv i := by fin_cases i <;> decide

private def starFourEdgeEquivFin : (starGraph (0 : Fin 4)).edgeSet ≃ Fin 3 where
  toFun e :=
    if s((0 : Fin 4), 1) = e.1 then 0
    else if s((0 : Fin 4), 2) = e.1 then 1
    else 2
  invFun i := ⟨s(0, i.succ), by fin_cases i <;> decide⟩
  left_inv := by
    rintro ⟨q, hq⟩
    induction q using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, starGraph_adj] at hq
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
  right_inv i := by fin_cases i <;> decide

/-- Explicit graph isomorphism between the line graph of the triangle `cycleGraph 3` and the line
graph of the claw `starGraph (0 : Fin 4)`. -/
private def lineGraphCycleThreeIsoStarFour :
    (cycleGraph 3).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph where
  toEquiv := cycleThreeEdgeEquivFin.trans starFourEdgeEquivFin.symm
  map_rel_iff' := by
    rw [lineGraph_cycleGraph_three_eq_top, lineGraph_starGraph_four_eq_top]
    simp

/-- The triangle `cycleGraph 3` and the claw `starGraph (0 : Fin 4)` are not isomorphic,
witnessing the sharpness of the exceptional pair in Whitney's theorem. -/
theorem not_nonempty_cycleGraph_three_iso_starGraph_four :
    ¬ Nonempty (cycleGraph 3 ≃g starGraph (0 : Fin 4)) := by
  rintro ⟨f⟩
  have h := Fintype.card_congr f.toEquiv
  simp at h

/-! ### Section 2: Incident-Edge Stars and Cliques in Line Graphs -/

private def incEdges {V : Type*} (G : SimpleGraph V) (v : V) : Set G.edgeSet :=
  {e | v ∈ (e.1 : Sym2 V)}

private lemma sym2_eq_of_mem_of_mem {α : Type*} {q : Sym2 α} {x y : α}
    (hxy : x ≠ y) (hx : x ∈ q) (hy : y ∈ q) : q = s(x, y) := by
  induction q using Sym2.ind with | _ u v =>
  simp only [Sym2.mem_iff] at hx hy
  rw [Sym2.eq_iff]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hxy

private lemma image_val_incEdges {V : Type*} (G : SimpleGraph V) (v : V) :
    Subtype.val '' incEdges G v = G.incidenceSet v := by
  ext q
  simp only [Set.mem_image, incEdges, Set.mem_ofPred_eq, incidenceSet]
  exact ⟨fun ⟨⟨_, hq'⟩, hv, hq⟩ ↦ hq ▸ ⟨hq', hv⟩, fun ⟨hq, hv⟩ ↦ ⟨⟨q, hq⟩, hv, rfl⟩⟩

private lemma ncard_incEdges_eq_neighborSet {V : Type*} (G : SimpleGraph V) (v : V) :
    (incEdges G v).ncard = (G.neighborSet v).ncard := by
  classical
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, image_val_incEdges,
    Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (G.incidenceSetEquivNeighborSet v)

private lemma pairwise_adj_incEdges {V : Type*} (G : SimpleGraph V) (v : V) :
    (incEdges G v).Pairwise G.lineGraph.Adj :=
  fun _ he₁ _ he₂ hne ↦ lineGraph_adj_iff_exists.mpr ⟨hne, v, he₁, he₂⟩

private lemma eq_of_two_mem_incEdges {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {v₁ v₂ : V} (hne : e₁ ≠ e₂)
    (h₁ : e₁ ∈ incEdges G v₁ ∧ e₁ ∈ incEdges G v₂)
    (h₂ : e₂ ∈ incEdges G v₁ ∧ e₂ ∈ incEdges G v₂) :
    v₁ = v₂ := by
  by_contra hv
  have hsub := G.incidenceSet_inter_incidenceSet_subset hv
  have heq₁ : e₁.1 = s(v₁, v₂) := hsub ⟨⟨e₁.2, h₁.1⟩, ⟨e₁.2, h₁.2⟩⟩
  have heq₂ : e₂.1 = s(v₁, v₂) := hsub ⟨⟨e₂.2, h₂.1⟩, ⟨e₂.2, h₂.2⟩⟩
  exact hne (Subtype.ext (heq₁.trans heq₂.symm))

private lemma lineGraph_clique_star_or_triangle {W : Type*}
    {H : SimpleGraph W} {C : Set H.edgeSet}
    (hclique : C.Pairwise H.lineGraph.Adj) (hcard : 2 ≤ C.ncard) :
    (∃ w : W, C ⊆ incEdges H w) ∨
      ∃ (a b c : W) (hab : s(a, b) ∈ H.edgeSet)
        (hbc : s(b, c) ∈ H.edgeSet) (hac : s(a, c) ∈ H.edgeSet),
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        C = {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} := by
  obtain ⟨⟨e₁, he₁, e₂, he₂, hne₁₂⟩, _⟩ := Set.one_lt_ncard_iff_nontrivial_and_finite.mp hcard
  obtain ⟨_, a, ha₁, ha₂⟩ := lineGraph_adj_iff_exists.mp (hclique he₁ he₂ hne₁₂)
  set b := Sym2.Mem.other ha₁
  set c := Sym2.Mem.other ha₂
  have he₁_eq : e₁.1 = s(a, b) := (Sym2.other_spec ha₁).symm
  have he₂_eq : e₂.1 = s(a, c) := (Sym2.other_spec ha₂).symm
  have hab : s(a, b) ∈ H.edgeSet := he₁_eq ▸ e₁.2
  have hac : s(a, c) ∈ H.edgeSet := he₂_eq ▸ e₂.2
  have hab_ne : a ≠ b := (H.mem_edgeSet.mp hab).ne
  have hac_ne : a ≠ c := (H.mem_edgeSet.mp hac).ne
  have hbc_ne : b ≠ c := fun h ↦ hne₁₂ (Subtype.ext (he₁_eq.trans (h ▸ he₂_eq.symm)))
  by_cases hall : ∀ e ∈ C, a ∈ (e.1 : Sym2 W)
  · exact Or.inl ⟨a, hall⟩
  · push Not at hall
    obtain ⟨e₃, he₃, ha₃⟩ := hall
    have mem_bc_of_not_a : ∀ {e : H.edgeSet}, e ∈ C → a ∉ (e.1 : Sym2 W) → e.1 = s(b, c) := by
      intro e he hae
      obtain ⟨_, x, hx₁, hxe₁⟩ :=
        lineGraph_adj_iff_exists.mp (hclique he₁ he (fun h ↦ hae (h ▸ ha₁)))
      obtain ⟨_, y, hy₂, hye₂⟩ :=
        lineGraph_adj_iff_exists.mp (hclique he₂ he (fun h ↦ hae (h ▸ ha₂)))
      rw [he₁_eq, Sym2.mem_iff] at hx₁
      rw [he₂_eq, Sym2.mem_iff] at hy₂
      have hbe : b ∈ (e.1 : Sym2 W) := hx₁.elim (fun h ↦ absurd (h ▸ hxe₁) hae) (fun h ↦ h ▸ hxe₁)
      have hce : c ∈ (e.1 : Sym2 W) := hy₂.elim (fun h ↦ absurd (h ▸ hye₂) hae) (fun h ↦ h ▸ hye₂)
      exact sym2_eq_of_mem_of_mem hbc_ne hbe hce
    have he₃_eq : e₃.1 = s(b, c) := mem_bc_of_not_a he₃ ha₃
    have hbc : s(b, c) ∈ H.edgeSet := he₃_eq ▸ e₃.2
    refine Or.inr ⟨a, b, c, hab, hbc, hac, hab_ne, hbc_ne, hac_ne, ?_⟩
    have he₁_mk : e₁ = ⟨s(a, b), hab⟩ := Subtype.ext he₁_eq
    have he₂_mk : e₂ = ⟨s(a, c), hac⟩ := Subtype.ext he₂_eq
    have he₃_mk : e₃ = ⟨s(b, c), hbc⟩ := Subtype.ext he₃_eq
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun heC ↦ ?_, ?_⟩
    · by_cases hae : a ∈ (e.1 : Sym2 W)
      · by_cases he₃' : e = e₃
        · exact Or.inr (Or.inl (he₃' ▸ he₃_mk))
        obtain ⟨_, z, hze, hz₃⟩ := lineGraph_adj_iff_exists.mp (hclique heC he₃ he₃')
        rw [he₃_eq, Sym2.mem_iff] at hz₃
        rcases hz₃ with rfl | rfl
        · exact Or.inl (Subtype.ext (sym2_eq_of_mem_of_mem hab_ne hae hze))
        · exact Or.inr (Or.inr (Subtype.ext (sym2_eq_of_mem_of_mem hac_ne hae hze)))
      · exact Or.inr (Or.inl (Subtype.ext (mem_bc_of_not_a heC hae)))
    · rintro (rfl | rfl | rfl)
      · exact he₁_mk ▸ he₁
      · exact he₃_mk ▸ he₃
      · exact he₂_mk ▸ he₂

private lemma eq_univ_of_connected_of_adj_closed {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {S : Set V} {v₀ : V} (hv₀ : v₀ ∈ S)
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) :
    S = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨p⟩ := hG v₀ y
  induction p with
  | nil => exact hv₀
  | cons hadj _ ih => exact ih (hclosed _ hv₀ _ hadj)

/-! ### Section 3: General Regime (`5 ≤ Nat.card V`) -/

private lemma triangle_two_adj_of_notMem {W : Type*} {H : SimpleGraph W}
    {a b c : W} (hab : s(a, b) ∈ H.edgeSet) (hbc : s(b, c) ∈ H.edgeSet)
    (hac : s(a, c) ∈ H.edgeSet) (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hac_ne : a ≠ c)
    {f t₁ : H.edgeSet}
    (hf : f ∉ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet))
    (ht₁ : t₁ ∈ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet))
    (hadj : H.lineGraph.Adj f t₁) :
    ∃ t₂ ∈ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set H.edgeSet),
      t₂ ≠ t₁ ∧ H.lineGraph.Adj f t₂ := by
  classical
  let e_ab : H.edgeSet := ⟨s(a, b), hab⟩
  let e_bc : H.edgeSet := ⟨s(b, c), hbc⟩
  let e_ac : H.edgeSet := ⟨s(a, c), hac⟩
  have he_ab_T : e_ab ∈ ({e_ab, e_bc, e_ac} : Set H.edgeSet) := by simp
  have he_bc_T : e_bc ∈ ({e_ab, e_bc, e_ac} : Set H.edgeSet) := by simp
  have he_ac_T : e_ac ∈ ({e_ab, e_bc, e_ac} : Set H.edgeSet) := by simp
  have hne_ab_ac : e_ab ≠ e_ac := fun h ↦ by
    have hs : s(a, b) = s(a, c) := congrArg Subtype.val h
    have hb : b ∈ s(a, c) := hs ▸ Sym2.mem_mk_right a b
    exact (Sym2.mem_iff.mp hb).elim hab_ne.symm hbc_ne
  have hne_ab_bc : e_ab ≠ e_bc := fun h ↦ by
    have hs : s(a, b) = s(b, c) := congrArg Subtype.val h
    have ha : a ∈ s(b, c) := hs ▸ Sym2.mem_mk_left a b
    exact (Sym2.mem_iff.mp ha).elim hab_ne hac_ne
  have hne_bc_ac : e_bc ≠ e_ac := fun h ↦ by
    have hs : s(b, c) = s(a, c) := congrArg Subtype.val h
    have hb : b ∈ s(a, c) := hs ▸ Sym2.mem_mk_left b c
    exact (Sym2.mem_iff.mp hb).elim hab_ne.symm hbc_ne
  obtain ⟨_, x, hxf, hxt₁⟩ := lineGraph_adj_iff_exists.mp hadj
  have hx_abc : x = a ∨ x = b ∨ x = c := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht₁
    rcases ht₁ with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hxt₁ <;> tauto
  rcases hx_abc with rfl | rfl | rfl
  · have h1 : H.lineGraph.Adj f e_ab :=
      lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hf (h ▸ he_ab_T), x, hxf, Sym2.mem_mk_left x b⟩
    have h2 : H.lineGraph.Adj f e_ac :=
      lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hf (h ▸ he_ac_T), x, hxf, Sym2.mem_mk_left x c⟩
    exact if h : e_ab = t₁ then ⟨e_ac, he_ac_T, h ▸ hne_ab_ac.symm, h2⟩
      else ⟨e_ab, he_ab_T, h, h1⟩
  · have h1 : H.lineGraph.Adj f e_ab :=
      lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hf (h ▸ he_ab_T), x, hxf, Sym2.mem_mk_right a x⟩
    have h2 : H.lineGraph.Adj f e_bc :=
      lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hf (h ▸ he_bc_T), x, hxf, Sym2.mem_mk_left x c⟩
    exact if h : e_ab = t₁ then ⟨e_bc, he_bc_T, h ▸ hne_ab_bc.symm, h2⟩
      else ⟨e_ab, he_ab_T, h, h1⟩
  · have h1 : H.lineGraph.Adj f e_bc :=
      lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hf (h ▸ he_bc_T), x, hxf, Sym2.mem_mk_right b x⟩
    have h2 : H.lineGraph.Adj f e_ac :=
      lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hf (h ▸ he_ac_T), x, hxf, Sym2.mem_mk_right a x⟩
    exact if h : e_bc = t₁ then ⟨e_ac, he_ac_T, h ▸ hne_bc_ac.symm, h2⟩
      else ⟨e_bc, he_bc_T, h, h1⟩

private lemma exists_star_of_deg_ge_two {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hV5 : 5 ≤ Nat.card V)
    (φ : G.lineGraph ≃g H.lineGraph) {v : V} (hdeg : 2 ≤ (incEdges G v).ncard) :
    ∃ w : W, φ '' incEdges G v ⊆ incEdges H w := by
  have hcard : 2 ≤ (φ '' incEdges G v).ncard := by
    rw [Set.ncard_image_of_injective _ φ.injective]; exact hdeg
  have hclique : (φ '' incEdges G v).Pairwise H.lineGraph.Adj := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    exact φ.map_rel_iff.mpr (pairwise_adj_incEdges G v he₁ he₂ (fun h ↦ hne (congrArg φ h)))
  rcases lineGraph_clique_star_or_triangle hclique hcard with hstar |
    ⟨a, b, c, hab, hbc, hac, hab_ne, hbc_ne, hac_ne, hT⟩
  · exact hstar
  · exfalso
    have hdeg_le : (incEdges G v).ncard ≤ 3 := by
      rw [← Set.ncard_image_of_injective _ φ.injective, hT]
      exact (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    have hS_univ : insert v (G.neighborSet v) = Set.univ := by
      refine eq_univ_of_connected_of_adj_closed hG (Set.mem_insert v _) ?_
      rintro x (rfl | hvx) z hxz
      · exact Or.inr hxz
      · by_cases hzv : z = v
        · exact Or.inl hzv
        · refine Or.inr ?_
          let e_uz : G.edgeSet := ⟨s(x, z), G.mem_edgeSet.mpr hxz⟩
          let e_vu : G.edgeSet := ⟨s(v, x), G.mem_edgeSet.mpr hvx⟩
          have hv_not_uz : v ∉ (e_uz.1 : Sym2 V) := by
            simp only [e_uz, Sym2.mem_iff, not_or]; exact ⟨hvx.ne, Ne.symm hzv⟩
          have he_uz_not : φ e_uz ∉ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set _) := by
            rw [← hT, Set.mem_image]
            rintro ⟨e', he', heq⟩
            exact hv_not_uz (φ.injective heq ▸ he')
          have he_vu_in : φ e_vu ∈ ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(a, c), hac⟩} : Set _) := by
            rw [← hT]; exact ⟨e_vu, Sym2.mem_mk_left v x, rfl⟩
          have hadj_uz_vu : G.lineGraph.Adj e_uz e_vu :=
            lineGraph_adj_iff_exists.mpr
              ⟨fun h ↦ hv_not_uz (h ▸ Sym2.mem_mk_left v x),
                x, Sym2.mem_mk_left x z, Sym2.mem_mk_right v x⟩
          obtain ⟨t₂, ht₂, ht₂_ne, hadj₂⟩ :=
            triangle_two_adj_of_notMem hab hbc hac hab_ne hbc_ne hac_ne he_uz_not he_vu_in
              (φ.map_rel_iff.mpr hadj_uz_vu)
          rw [← hT, Set.mem_image] at ht₂
          obtain ⟨e₂, he₂, rfl⟩ := ht₂
          have he₂_ne : e₂ ≠ e_vu := fun h ↦ ht₂_ne (congrArg φ h)
          obtain ⟨_, y, hy_uz, hy_e₂⟩ := lineGraph_adj_iff_exists.mp (φ.map_rel_iff.mp hadj₂)
          have hw_eq : e₂.1 = s(v, Sym2.Mem.other he₂) := (Sym2.other_spec he₂).symm
          have hvw : G.Adj v (Sym2.Mem.other he₂) := G.mem_edgeSet.mp (hw_eq ▸ e₂.2)
          rw [hw_eq, Sym2.mem_iff] at hy_e₂
          rcases hy_e₂ with rfl | rfl
          · exact absurd hy_uz hv_not_uz
          · simp only [e_uz, Sym2.mem_iff] at hy_uz
            rcases hy_uz with hwx | hwz
            · exact absurd (Subtype.ext (hw_eq.trans (hwx ▸ rfl))) he₂_ne
            · exact hwz ▸ hvw
    have hcard_le : Nat.card V ≤ 4 := by
      rw [← Set.ncard_univ, ← hS_univ]
      exact (Set.ncard_insert_le _ _).trans (by rw [← ncard_incEdges_eq_neighborSet]; omega)
    omega

private lemma image_incEdges_eq_of_deg_ge_two {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hV5 : 5 ≤ Nat.card V)
    (φ : G.lineGraph ≃g H.lineGraph) {v : V} (hdeg : 2 ≤ (incEdges G v).ncard)
    {w : W} (hw : φ '' incEdges G v ⊆ incEdges H w) :
    φ '' incEdges G v = incEdges H w := by
  refine Set.Subset.antisymm hw ?_
  intro f hf
  by_contra hnot
  set e₀ := φ.symm f
  have hfe₀ : φ e₀ = f := φ.apply_symm_apply f
  have hv_not_e₀ : v ∉ (e₀.1 : Sym2 V) := fun hv ↦ hnot ⟨e₀, hv, hfe₀⟩
  rcases he₀_mk : e₀ with ⟨q₀, hq₀⟩
  rw [he₀_mk] at hfe₀ hv_not_e₀
  induction q₀ using Sym2.ind with | _ u₁ u₂ =>
  let e₀' : G.edgeSet := ⟨s(u₁, u₂), hq₀⟩
  have hu₁₂ : G.Adj u₁ u₂ := G.mem_edgeSet.mp hq₀
  have hN_sub : G.neighborSet v ⊆ {u₁, u₂} := by
    intro u hvu
    let e_vu : G.edgeSet := ⟨s(v, u), G.mem_edgeSet.mpr hvu⟩
    have he_vu_ne : e₀' ≠ e_vu := fun h ↦
      hv_not_e₀ ((congrArg Subtype.val h).symm ▸ Sym2.mem_mk_left v u)
    have hφ_vu : φ e_vu ∈ incEdges H w := hw ⟨e_vu, Sym2.mem_mk_left v u, rfl⟩
    have hadj_H : H.lineGraph.Adj f (φ e_vu) :=
      lineGraph_adj_iff_exists.mpr
        ⟨fun h ↦ he_vu_ne (φ.injective (hfe₀.trans h)), w, hf, hφ_vu⟩
    rw [← hfe₀] at hadj_H
    obtain ⟨_, y, hy₀, hyv⟩ := lineGraph_adj_iff_exists.mp (φ.map_rel_iff.mp hadj_H)
    simp only [e_vu, Sym2.mem_iff] at hyv
    rcases hyv with rfl | rfl
    · exact absurd hy₀ hv_not_e₀
    · simpa [Sym2.mem_iff] using hy₀
  have hvu₁ : G.Adj v u₁ := by
    by_contra hnot₁
    have hsub₁ : G.neighborSet v ⊆ {u₂} := fun u hu ↦
      (hN_sub hu).resolve_left (fun h ↦ hnot₁ (h ▸ hu))
    have hle₁ : (incEdges G v).ncard ≤ 1 := by
      rw [ncard_incEdges_eq_neighborSet]
      exact (Set.ncard_le_ncard hsub₁).trans (by simp)
    omega
  have hvu₂ : G.Adj v u₂ := by
    by_contra hnot₂
    have hsub₂ : G.neighborSet v ⊆ {u₁} := fun u hu ↦
      (hN_sub hu).resolve_right (fun h ↦ hnot₂ (h ▸ hu))
    have hle₂ : (incEdges G v).ncard ≤ 1 := by
      rw [ncard_incEdges_eq_neighborSet]
      exact (Set.ncard_le_ncard hsub₂).trans (by simp)
    omega
  have hnot_closed : ¬ ∀ x ∈ ({v, u₁, u₂} : Set V), ∀ z, G.Adj x z → z ∈ ({v, u₁, u₂} : Set V) := by
    intro hcl
    have huniv := eq_univ_of_connected_of_adj_closed hG (by simp : v ∈ ({v, u₁, u₂} : Set V)) hcl
    have hcard_le : Nat.card V ≤ 3 := by
      rw [← Set.ncard_univ, ← huniv]
      exact (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    omega
  push Not at hnot_closed
  obtain ⟨x, hx_mem, z, hxz, hz_not⟩ := hnot_closed
  have hbranch : ∀ (a b : V) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b),
      s(a, b) = s(u₁, u₂) → G.Adj a z → z ∉ ({v, a, b} : Set V) → False := by
    intro a b hva hvb hab hs_eq haz hz_nab
    have he₀_ab : e₀' = ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ := Subtype.ext hs_eq.symm
    have hdeg_a : 2 ≤ (incEdges G a).ncard := by
      have hsub_a : ({v, b} : Set V) ⊆ G.neighborSet a := by
        rintro t (rfl | rfl); exacts [hva.symm, hab]
      have hvb_ne : v ≠ b := by
        intro h
        have hm : v ∈ s(u₁, u₂) := hs_eq ▸ h ▸ Sym2.mem_mk_right a v
        exact hv_not_e₀ hm
      rw [ncard_incEdges_eq_neighborSet, ← Set.ncard_pair hvb_ne]
      exact Set.ncard_le_ncard hsub_a
    obtain ⟨w', hw'⟩ := exists_star_of_deg_ge_two hG hV5 φ hdeg_a
    let e_va : G.edgeSet := ⟨s(v, a), G.mem_edgeSet.mpr hva⟩
    let e_vb : G.edgeSet := ⟨s(v, b), G.mem_edgeSet.mpr hvb⟩
    let e_az : G.edgeSet := ⟨s(a, z), G.mem_edgeSet.mpr haz⟩
    have he_va_ne_e₀ : e_va ≠ e₀' := fun h ↦
      hv_not_e₀ (congrArg Subtype.val h ▸ Sym2.mem_mk_left v a)
    have hφ_va_w : φ e_va ∈ incEdges H w := hw ⟨e_va, Sym2.mem_mk_left v a, rfl⟩
    have hφ_va_w' : φ e_va ∈ incEdges H w' := hw' ⟨e_va, Sym2.mem_mk_right v a, rfl⟩
    have hφ_e₀_w : φ e₀' ∈ incEdges H w := hfe₀.symm ▸ hf
    have hφ_e₀_w' : φ e₀' ∈ incEdges H w' :=
      hw' ⟨e₀', by rw [he₀_ab]; exact Sym2.mem_mk_left a b, rfl⟩
    have hw_eq : w = w' :=
      eq_of_two_mem_incEdges (fun h ↦ he_va_ne_e₀ (φ.injective h))
        ⟨hφ_va_w, hφ_va_w'⟩ ⟨hφ_e₀_w, hφ_e₀_w'⟩
    have hφ_az_w : φ e_az ∈ incEdges H w := hw_eq ▸ hw' ⟨e_az, Sym2.mem_mk_left a z, rfl⟩
    have hφ_vb_w : φ e_vb ∈ incEdges H w := hw ⟨e_vb, Sym2.mem_mk_left v b, rfl⟩
    have hv_not_az : v ∉ (e_az.1 : Sym2 V) := by
      simp only [e_az, Sym2.mem_iff, not_or]
      exact ⟨hva.ne, fun h ↦ hz_nab (by simp [h])⟩
    have he_az_ne_vb : e_az ≠ e_vb := fun h ↦
      hv_not_az ((congrArg Subtype.val h).symm ▸ Sym2.mem_mk_left v b)
    have hadj_H : H.lineGraph.Adj (φ e_az) (φ e_vb) :=
      lineGraph_adj_iff_exists.mpr
        ⟨fun h ↦ he_az_ne_vb (φ.injective h), w, hφ_az_w, hφ_vb_w⟩
    obtain ⟨_, y, hy_az, hy_vb⟩ := lineGraph_adj_iff_exists.mp (φ.map_rel_iff.mp hadj_H)
    simp only [e_az, e_vb, Sym2.mem_iff] at hy_az hy_vb
    rcases hy_vb with rfl | rfl
    · exact hv_not_az (by simpa [e_az] using hy_az)
    · rcases hy_az with rfl | rfl
      · exact hab.ne rfl
      · exact hz_nab (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem
  rcases hx_mem with hx | hx | hx
  · rw [hx] at hxz; exact hz_not (Or.inr (hN_sub hxz))
  · rw [hx] at hxz; exact hbranch u₁ u₂ hvu₁ hvu₂ hu₁₂ rfl hxz hz_not
  · rw [hx] at hxz
    refine hbranch u₂ u₁ hvu₂ hvu₁ hu₁₂.symm Sym2.eq_swap hxz (fun hz' ↦ hz_not ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz' ⊢
    tauto

private lemma ncard_incEdges_pos_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Nat.card V) (v : V) :
    1 ≤ (incEdges G v).ncard := by
  rw [ncard_incEdges_eq_neighborSet]
  by_contra h0
  have hempty : G.neighborSet v = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  have huniv : ({v} : Set V) = Set.univ := by
    refine eq_univ_of_connected_of_adj_closed hG (Set.mem_singleton v) ?_
    rintro x rfl y hxy
    have hy : y ∈ G.neighborSet x := hxy
    rw [hempty] at hy
    exact hy.elim
  have h1 : Nat.card V = 1 := by rw [← Set.ncard_univ, ← huniv, Set.ncard_singleton]
  omega

private lemma existsUnique_adj_of_ncard_incEdges_eq_one {V : Type*}
    {G : SimpleGraph V} {x : V} (hx : (incEdges G x).ncard = 1) :
    ∃! v : V, G.Adj x v := by
  rw [ncard_incEdges_eq_neighborSet] at hx
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hx
  refine ⟨v, ?_, fun w hw ↦ ?_⟩
  · change v ∈ G.neighborSet x; rw [hv]; exact Set.mem_singleton v
  · have hw' : w ∈ G.neighborSet x := hw; rw [hv] at hw'; exact hw'

private lemma neighbor_deg_ge_two_of_deg_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Nat.card V)
    {x v : V} (hx : (incEdges G x).ncard = 1) (hxv : G.Adj x v) :
    2 ≤ (incEdges G v).ncard := by
  by_contra hlt
  have hv1 : (incEdges G v).ncard = 1 := by
    have := ncard_incEdges_pos_of_connected hG (by omega) v; omega
  obtain ⟨_, _, hx_u⟩ := existsUnique_adj_of_ncard_incEdges_eq_one hx
  obtain ⟨_, _, hv_u⟩ := existsUnique_adj_of_ncard_incEdges_eq_one hv1
  have huniv : ({x, v} : Set V) = Set.univ := by
    refine eq_univ_of_connected_of_adj_closed hG (by simp : x ∈ ({x, v} : Set V)) ?_
    rintro u (rfl | rfl) y huy
    · exact Or.inr ((hx_u y huy).trans (hx_u v hxv).symm)
    · exact Or.inl ((hv_u y huy).trans (hv_u x hxv.symm).symm)
  have hle : Nat.card V ≤ 2 := by
    rw [← Set.ncard_univ, ← huniv]
    exact (Set.ncard_insert_le _ _).trans (by simp)
  omega

private lemma nonempty_iso_of_five_le_card {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (hV5 : 5 ≤ Nat.card V)
    (φ : G.lineGraph ≃g H.lineGraph) :
    Nonempty (G ≃g H) := by
  classical
  have hstar_eq : ∀ v : V, 2 ≤ (incEdges G v).ncard →
      ∃! w : W, φ '' incEdges G v = incEdges H w := by
    intro v hdeg
    obtain ⟨w, hw⟩ := exists_star_of_deg_ge_two hG hV5 φ hdeg
    have heq := image_incEdges_eq_of_deg_ge_two hG hV5 φ hdeg hw
    refine ⟨w, heq, fun w' hw' ↦ ?_⟩
    have hcard : 2 ≤ (φ '' incEdges G v).ncard := by
      rw [Set.ncard_image_of_injective _ φ.injective]; exact hdeg
    obtain ⟨⟨f₁, hf₁, f₂, hf₂, hne⟩, _⟩ := Set.one_lt_ncard_iff_nontrivial_and_finite.mp hcard
    exact eq_of_two_mem_incEdges hne ⟨hw' ▸ hf₁, heq ▸ hf₁⟩ ⟨hw' ▸ hf₂, heq ▸ hf₂⟩
  have hdeg_ge_one : ∀ x : V, 1 ≤ (incEdges G x).ncard :=
    ncard_incEdges_pos_of_connected hG (by omega)
  let Φ₂ : {v : V // 2 ≤ (incEdges G v).ncard} → W := fun v ↦ (hstar_eq v.1 v.2).choose
  have hΦ₂_spec : ∀ (v : V) (hv : 2 ≤ (incEdges G v).ncard),
      φ '' incEdges G v = incEdges H (Φ₂ ⟨v, hv⟩) :=
    fun v hv ↦ (hstar_eq v hv).choose_spec.1
  have hleaf_info : ∀ (x : V), (incEdges G x).ncard = 1 →
      ∃ (v : V) (hxv : G.Adj x v) (hv : 2 ≤ (incEdges G v).ncard) (wx : W),
        (∀ z, G.Adj x z → z = v) ∧
        (φ ⟨s(x, v), G.mem_edgeSet.mpr hxv⟩).1 = s(Φ₂ ⟨v, hv⟩, wx) ∧
        incEdges H wx = {φ ⟨s(x, v), G.mem_edgeSet.mpr hxv⟩} := by
    intro x hx1
    obtain ⟨v, hxv, hv_uniq⟩ := existsUnique_adj_of_ncard_incEdges_eq_one hx1
    have hv2 : 2 ≤ (incEdges G v).ncard :=
      neighbor_deg_ge_two_of_deg_one hG (by omega) hx1 hxv
    let e : G.edgeSet := ⟨s(x, v), G.mem_edgeSet.mpr hxv⟩
    have hφe_mem : φ e ∈ incEdges H (Φ₂ ⟨v, hv2⟩) := by
      rw [← hΦ₂_spec v hv2]; exact ⟨e, Sym2.mem_mk_right x v, rfl⟩
    let wx : W := Sym2.Mem.other hφe_mem
    have hφe_eq : (φ e).1 = s(Φ₂ ⟨v, hv2⟩, wx) := (Sym2.other_spec hφe_mem).symm
    have hwx_ne : Φ₂ ⟨v, hv2⟩ ≠ wx := (H.mem_edgeSet.mp (hφe_eq ▸ (φ e).2)).ne
    refine ⟨v, hxv, hv2, wx, hv_uniq, hφe_eq, ?_⟩
    ext f
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hf ↦ ?_, ?_⟩
    · by_contra hne
      have hadj_H : H.lineGraph.Adj f (φ e) :=
        lineGraph_adj_iff_exists.mpr ⟨hne, wx, hf, by rw [hφe_eq]; exact Sym2.mem_mk_right _ wx⟩
      have hadj_G : G.lineGraph.Adj (φ.symm f) e := by
        have h := φ.symm.map_rel_iff.mpr hadj_H; simpa using h
      obtain ⟨h_ne_G, y, hy_f, hy_e⟩ := lineGraph_adj_iff_exists.mp hadj_G
      simp only [e, Sym2.mem_iff] at hy_e
      rcases hy_e with rfl | rfl
      · let z := Sym2.Mem.other hy_f
        have hf_eq : (φ.symm f).1 = s(y, z) := (Sym2.other_spec hy_f).symm
        have hzv : z = v := hv_uniq z (G.mem_edgeSet.mp (hf_eq ▸ (φ.symm f).2))
        exact h_ne_G (Subtype.ext (hf_eq.trans (hzv ▸ rfl)))
      · have hf_in_v : f ∈ incEdges H (Φ₂ ⟨y, hv2⟩) := by
          rw [← hΦ₂_spec y hv2]; exact ⟨φ.symm f, hy_f, φ.apply_symm_apply f⟩
        exact hne (Subtype.ext ((sym2_eq_of_mem_of_mem hwx_ne hf_in_v hf).trans hφe_eq.symm))
    · rintro rfl
      change wx ∈ ((φ e).1 : Sym2 W)
      rw [hφe_eq]
      exact Sym2.mem_mk_right _ wx
  let Φ : V → W := fun x ↦
    if hx2 : 2 ≤ (incEdges G x).ncard then Φ₂ ⟨x, hx2⟩
    else (hleaf_info x (by have := hdeg_ge_one x; omega)).choose_spec.choose_spec.choose_spec.choose
  have hΦ_ge_two : ∀ (x : V) (hx2 : 2 ≤ (incEdges G x).ncard), Φ x = Φ₂ ⟨x, hx2⟩ := by
    intro x hx2; simp [Φ, hx2]
  have hΦ_one : ∀ (x : V) (hx1 : (incEdges G x).ncard = 1),
      Φ x = (hleaf_info x hx1).choose_spec.choose_spec.choose_spec.choose := by
    intro x hx1
    have hx2 : ¬ 2 ≤ (incEdges G x).ncard := by omega
    simp [Φ, hx2]
  have hΦ_deg_ge_two_inj : ∀ {x y : V}
      (hx2 : 2 ≤ (incEdges G x).ncard) (hy2 : 2 ≤ (incEdges G y).ncard),
      Φ x = Φ y → x = y := by
    intro x y hx2 hy2 heq
    rw [hΦ_ge_two x hx2, hΦ_ge_two y hy2] at heq
    have himg : φ '' incEdges G x = φ '' incEdges G y := by
      rw [hΦ₂_spec x hx2, hΦ₂_spec y hy2, heq]
    have hinc : incEdges G x = incEdges G y := φ.injective.image_injective himg
    obtain ⟨⟨e₁, he₁, e₂, he₂, hne⟩, _⟩ := Set.one_lt_ncard_iff_nontrivial_and_finite.mp hx2
    exact eq_of_two_mem_incEdges hne ⟨he₁, hinc ▸ he₁⟩ ⟨he₂, hinc ▸ he₂⟩
  have hΦ_edge : ∀ {x y : V} (h : G.Adj x y),
      (φ ⟨s(x, y), G.mem_edgeSet.mpr h⟩).1 = s(Φ x, Φ y) := by
    intro x y hxy
    by_cases hx2 : 2 ≤ (incEdges G x).ncard
    · by_cases hy2 : 2 ≤ (incEdges G y).ncard
      · have hΦ_ne : Φ x ≠ Φ y := fun heq ↦ hxy.ne (hΦ_deg_ge_two_inj hx2 hy2 heq)
        have hmem_x : Φ x ∈ ((φ ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩).1 : Sym2 W) := by
          rw [hΦ_ge_two x hx2]
          change φ ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ ∈ incEdges H (Φ₂ ⟨x, hx2⟩)
          rw [← hΦ₂_spec x hx2]
          exact ⟨⟨s(x, y), G.mem_edgeSet.mpr hxy⟩, Sym2.mem_mk_left x y, rfl⟩
        have hmem_y : Φ y ∈ ((φ ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩).1 : Sym2 W) := by
          rw [hΦ_ge_two y hy2]
          change φ ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ ∈ incEdges H (Φ₂ ⟨y, hy2⟩)
          rw [← hΦ₂_spec y hy2]
          exact ⟨⟨s(x, y), G.mem_edgeSet.mpr hxy⟩, Sym2.mem_mk_right x y, rfl⟩
        exact sym2_eq_of_mem_of_mem hΦ_ne hmem_x hmem_y
      · have hy1 : (incEdges G y).ncard = 1 := by have := hdeg_ge_one y; omega
        let v := (hleaf_info y hy1).choose
        let hyv := (hleaf_info y hy1).choose_spec.choose
        let hv2 := (hleaf_info y hy1).choose_spec.choose_spec.choose
        obtain ⟨hv_uniq, hφ_eq, _⟩ :=
          (hleaf_info y hy1).choose_spec.choose_spec.choose_spec.choose_spec
        have hxv : x = v := hv_uniq x hxy.symm
        have he_eq : (⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ : G.edgeSet) =
            ⟨s(y, v), G.mem_edgeSet.mpr hyv⟩ :=
          Subtype.ext (show s(x, y) = s(y, v) by rw [hxv, Sym2.eq_swap])
        have hΦx : Φ x = Φ₂ ⟨v, hv2⟩ :=
          (hΦ_ge_two x hx2).trans (congrArg Φ₂ (Subtype.ext hxv))
        rw [he_eq, hφ_eq, hΦx, hΦ_one y hy1]
    · have hx1 : (incEdges G x).ncard = 1 := by have := hdeg_ge_one x; omega
      have hy2 : 2 ≤ (incEdges G y).ncard :=
        neighbor_deg_ge_two_of_deg_one hG (by omega) hx1 hxy
      let v := (hleaf_info x hx1).choose
      let hxv := (hleaf_info x hx1).choose_spec.choose
      let hv2 := (hleaf_info x hx1).choose_spec.choose_spec.choose
      obtain ⟨hv_uniq, hφ_eq, _⟩ :=
        (hleaf_info x hx1).choose_spec.choose_spec.choose_spec.choose_spec
      have hyv : y = v := hv_uniq y hxy
      have he_eq : (⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ : G.edgeSet) =
          ⟨s(x, v), G.mem_edgeSet.mpr hxv⟩ :=
        Subtype.ext (show s(x, y) = s(x, v) by rw [hyv])
      have hΦy : Φ y = Φ₂ ⟨v, hv2⟩ :=
        (hΦ_ge_two y hy2).trans (congrArg Φ₂ (Subtype.ext hyv))
      rw [he_eq, hφ_eq, hΦy, hΦ_one x hx1, Sym2.eq_swap]
  have hΦ_deg : ∀ x : V, (incEdges H (Φ x)).ncard = (incEdges G x).ncard := by
    intro x
    by_cases hx2 : 2 ≤ (incEdges G x).ncard
    · rw [hΦ_ge_two x hx2, ← hΦ₂_spec x hx2, Set.ncard_image_of_injective _ φ.injective]
    · have hx1 : (incEdges G x).ncard = 1 := by have := hdeg_ge_one x; omega
      obtain ⟨_, _, hinc_wx⟩ :=
        (hleaf_info x hx1).choose_spec.choose_spec.choose_spec.choose_spec
      rw [hΦ_one x hx1, hinc_wx, Set.ncard_singleton, hx1]
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy_eq
    have hdeg_eq : (incEdges G x).ncard = (incEdges G y).ncard := by
      rw [← hΦ_deg x, ← hΦ_deg y, hxy_eq]
    by_cases hx2 : 2 ≤ (incEdges G x).ncard
    · exact hΦ_deg_ge_two_inj hx2 (hdeg_eq ▸ hx2) hxy_eq
    · have hx1 : (incEdges G x).ncard = 1 := by have := hdeg_ge_one x; omega
      have hy1 : (incEdges G y).ncard = 1 := hdeg_eq ▸ hx1
      let vx := (hleaf_info x hx1).choose
      let hxvx := (hleaf_info x hx1).choose_spec.choose
      let vy := (hleaf_info y hy1).choose
      let hyvy := (hleaf_info y hy1).choose_spec.choose
      have hvy2 : 2 ≤ (incEdges G vy).ncard :=
        (hleaf_info y hy1).choose_spec.choose_spec.choose
      obtain ⟨_, _, hinc_x⟩ :=
        (hleaf_info x hx1).choose_spec.choose_spec.choose_spec.choose_spec
      obtain ⟨_, _, hinc_y⟩ :=
        (hleaf_info y hy1).choose_spec.choose_spec.choose_spec.choose_spec
      have hsing : ({φ ⟨s(x, vx), G.mem_edgeSet.mpr hxvx⟩} : Set H.edgeSet) =
          {φ ⟨s(y, vy), G.mem_edgeSet.mpr hyvy⟩} := by
        rw [← hinc_x, ← hΦ_one x hx1, hxy_eq, hΦ_one y hy1, hinc_y]
      have he_eq := φ.injective (Set.singleton_eq_singleton_iff.mp hsing)
      have hs_eq : s(x, vx) = s(y, vy) := congrArg Subtype.val he_eq
      rw [Sym2.eq_iff] at hs_eq
      rcases hs_eq with ⟨rfl, _⟩ | ⟨hx_vy, _⟩
      · rfl
      · exfalso; rw [hx_vy] at hx1; omega
  have hW2 : 2 ≤ Nat.card W := by
    obtain ⟨v₀⟩ := hG.nonempty
    have hpos₀ : 0 < (G.neighborSet v₀).ncard := by
      rw [← ncard_incEdges_eq_neighborSet]; have := hdeg_ge_one v₀; omega
    obtain ⟨u₀, hvu₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos₀
    rcases φ ⟨s(v₀, u₀), G.mem_edgeSet.mpr hvu₀⟩ with ⟨q₀, hq₀⟩
    induction q₀ using Sym2.ind with | _ w₁ w₂ =>
    have hw₁₂ : w₁ ≠ w₂ := (H.mem_edgeSet.mp hq₀).ne
    rw [← Set.ncard_univ, ← Set.ncard_pair hw₁₂]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hΦ_surj : Function.Surjective Φ := by
    intro w
    have hw_pos : 0 < (H.neighborSet w).ncard := by
      rw [← ncard_incEdges_eq_neighborSet]
      have := ncard_incEdges_pos_of_connected hH hW2 w; omega
    obtain ⟨w', hww'⟩ := (Set.ncard_pos (Set.toFinite _)).mp hw_pos
    let f : H.edgeSet := ⟨s(w, w'), H.mem_edgeSet.mpr hww'⟩
    rcases he_mk : φ.symm f with ⟨q, hq⟩
    have hfe : φ ⟨q, hq⟩ = f := he_mk ▸ φ.apply_symm_apply f
    induction q using Sym2.ind with | _ x y =>
    have hs : s(Φ x, Φ y) = s(w, w') :=
      (hΦ_edge (G.mem_edgeSet.mp hq)).symm.trans (congrArg Subtype.val hfe)
    have hw_mem : w ∈ s(Φ x, Φ y) := hs ▸ Sym2.mem_mk_left w w'
    exact (Sym2.mem_iff.mp hw_mem).elim (fun h ↦ ⟨x, h.symm⟩) (fun h ↦ ⟨y, h.symm⟩)
  let eΦ : V ≃ W := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  refine ⟨{
    toEquiv := eΦ
    map_rel_iff' := fun {x y} ↦ ?_ }⟩
  change H.Adj (Φ x) (Φ y) ↔ G.Adj x y
  refine ⟨fun hH_xy ↦ ?_, fun hG_xy ↦ ?_⟩
  · let f : H.edgeSet := ⟨s(Φ x, Φ y), H.mem_edgeSet.mpr hH_xy⟩
    rcases he_mk : φ.symm f with ⟨q, hq⟩
    have hfe : φ ⟨q, hq⟩ = f := he_mk ▸ φ.apply_symm_apply f
    induction q using Sym2.ind with | _ a b =>
    have hadj_ab : G.Adj a b := G.mem_edgeSet.mp hq
    have hs : s(Φ a, Φ b) = s(Φ x, Φ y) :=
      (hΦ_edge hadj_ab).symm.trans (congrArg Subtype.val hfe)
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · cases hΦ_inj ha; cases hΦ_inj hb; exact hadj_ab
    · cases hΦ_inj ha; cases hΦ_inj hb; exact hadj_ab.symm
  · exact H.mem_edgeSet.mp (hΦ_edge hG_xy ▸ (φ ⟨s(x, y), G.mem_edgeSet.mpr hG_xy⟩).2)

/-! ### Section 4: Small-Order Regime (`Nat.card V ≤ 4 ∧ Nat.card W ≤ 4`) -/

private local instance instDecidableRelLineGraph {α : Type*} [Fintype α] [DecidableEq α]
    (K : SimpleGraph α) : DecidableRel K.lineGraph.Adj :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁ ≠ e₂ ∧ ∃ v : α, v ∈ (e₁.1 : Sym2 α) ∧ v ∈ (e₂.1 : Sym2 α))
    lineGraph_adj_iff_exists.symm

private def isoComapEquiv {α β : Type*} (K : SimpleGraph α) (e : β ≃ α) :
    K.comap e ≃g K where
  toEquiv := e
  map_rel_iff' := Iff.rfl

private def isoOfEq {α : Type*} {K₁ K₂ : SimpleGraph α} (h : K₁ = K₂) : K₁ ≃g K₂ where
  toEquiv := Equiv.refl α
  map_rel_iff' := by subst h; rfl

private def eqGraph3 (G₁ G₂ : SimpleGraph (Fin 3))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : Bool :=
  (decide (G₁.Adj 0 1) == decide (G₂.Adj 0 1)) &&
  (decide (G₁.Adj 0 2) == decide (G₂.Adj 0 2)) &&
  (decide (G₁.Adj 1 2) == decide (G₂.Adj 1 2))

private lemma eq_of_eqGraph3 {G₁ G₂ : SimpleGraph (Fin 3)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : eqGraph3 G₁ G₂ = true) :
    G₁ = G₂ := by
  simp only [eqGraph3, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h
  obtain ⟨⟨h01, h02⟩, h12⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | (simp [h01, h02, h12]; done)
    | (rw [G₁.adj_comm, G₂.adj_comm]; simp [h01, h02, h12])

private def eqGraph4 (G₁ G₂ : SimpleGraph (Fin 4))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : Bool :=
  (decide (G₁.Adj 0 1) == decide (G₂.Adj 0 1)) &&
  (decide (G₁.Adj 0 2) == decide (G₂.Adj 0 2)) &&
  (decide (G₁.Adj 0 3) == decide (G₂.Adj 0 3)) &&
  (decide (G₁.Adj 1 2) == decide (G₂.Adj 1 2)) &&
  (decide (G₁.Adj 1 3) == decide (G₂.Adj 1 3)) &&
  (decide (G₁.Adj 2 3) == decide (G₂.Adj 2 3))

private lemma eq_of_eqGraph4 {G₁ G₂ : SimpleGraph (Fin 4)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : eqGraph4 G₁ G₂ = true) :
    G₁ = G₂ := by
  simp only [eqGraph4, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | (simp [h01, h02, h03, h12, h13, h23]; done)
    | (rw [G₁.adj_comm, G₂.adj_comm]; simp [h01, h02, h03, h12, h13, h23])

private def graphOfBool3 (b0 b1 b2 : Bool) : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1 ∧ b0) ∨ (i = 0 ∧ j = 2 ∧ b1) ∨ (i = 1 ∧ j = 2 ∧ b2)

private local instance instDecidableAdjBool3 (b0 b1 b2 : Bool) :
    DecidableRel (graphOfBool3 b0 b1 b2).Adj := by
  intro i j; unfold graphOfBool3; infer_instance

private def canon3 (b1 b2 : Bool) : Equiv.Perm (Fin 3) :=
  if !b2 then 1 else if !b1 then Equiv.swap 0 1 else Equiv.swap 0 2

private lemma classify_fin3 (b0 b1 b2 : Bool)
    (hreach : ∀ j : Fin 3, j = 0 ∨ (graphOfBool3 b0 b1 b2).Adj 0 j ∨
      ∃ k : Fin 3, (graphOfBool3 b0 b1 b2).Adj 0 k ∧ (graphOfBool3 b0 b1 b2).Adj k j) :
    let G := graphOfBool3 b0 b1 b2
    eqGraph3 (G.comap (canon3 b1 b2)) (starGraph 0) = true ∨
    eqGraph3 G (cycleGraph 3) = true := by
  revert b0 b1 b2; decide

private def graphOfBool4 (b0 b1 b2 b3 b4 b5 : Bool) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1 ∧ b0) ∨ (i = 0 ∧ j = 2 ∧ b1) ∨ (i = 0 ∧ j = 3 ∧ b2) ∨
    (i = 1 ∧ j = 2 ∧ b3) ∨ (i = 1 ∧ j = 3 ∧ b4) ∨ (i = 2 ∧ j = 3 ∧ b5)

private local instance instDecidableAdjBool4 (b0 b1 b2 b3 b4 b5 : Bool) :
    DecidableRel (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj := by
  intro i j; unfold graphOfBool4; infer_instance

private def path4Rep : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3)

private def paw4Rep : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)

private def diamond4Rep : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3)

private local instance instDecidableAdjPath4 : DecidableRel path4Rep.Adj := by
  intro i j; unfold path4Rep; infer_instance

private local instance instDecidableAdjPaw4 : DecidableRel paw4Rep.Adj := by
  intro i j; unfold paw4Rep; infer_instance

private local instance instDecidableAdjDiamond4 : DecidableRel diamond4Rep.Adj := by
  intro i j; unfold diamond4Rep; infer_instance

private def deg4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (v : Fin 4) : ℕ :=
  (if G.Adj v 0 then 1 else 0) +
  (if G.Adj v 1 then 1 else 0) +
  (if G.Adj v 2 then 1 else 0) +
  (if G.Adj v 3 then 1 else 0)

private def cswap4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (i j : Fin 4)
    (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
  if deg4 G (σ i) < deg4 G (σ j) then (Equiv.swap i j).trans σ else σ

private def canon4 (b0 b1 b2 b3 b4 b5 : Bool) : Equiv.Perm (Fin 4) :=
  let G := graphOfBool4 b0 b1 b2 b3 b4 b5
  if deg4 G 0 = 2 ∧ deg4 G 1 = 2 ∧ deg4 G 2 = 2 ∧ deg4 G 3 = 2 then
    if !G.Adj 0 1 then Equiv.swap 1 2
    else if !G.Adj 0 3 then Equiv.swap 3 2
    else 1
  else
    let σ₀ := cswap4 G 1 2 (cswap4 G 1 3 (cswap4 G 0 2 (cswap4 G 2 3 (cswap4 G 0 1 1))))
    if deg4 G (σ₀ 0) = 2 ∧ deg4 G (σ₀ 2) = 1 ∧ !G.Adj (σ₀ 0) (σ₀ 2) then
      (Equiv.swap 2 3).trans σ₀
    else σ₀

private lemma classify_fin4 (b0 b1 b2 b3 b4 b5 : Bool)
    (hreach : ∀ j : Fin 4, j = 0 ∨ (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj 0 j ∨
      (∃ k : Fin 4, (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj 0 k ∧
        (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj k j) ∨
      (∃ k l : Fin 4, (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj 0 k ∧
        (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj k l ∧
        (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj l j)) :
    let G := graphOfBool4 b0 b1 b2 b3 b4 b5
    let σ := canon4 b0 b1 b2 b3 b4 b5
    eqGraph4 (G.comap σ) path4Rep = true ∨
    eqGraph4 (G.comap σ) (starGraph 0) = true ∨
    eqGraph4 (G.comap σ) (cycleGraph 4) = true ∨
    eqGraph4 (G.comap σ) paw4Rep = true ∨
    eqGraph4 (G.comap σ) diamond4Rep = true ∨
    eqGraph4 (G.comap σ) ⊤ = true := by
  revert b0 b1 b2 b3 b4 b5; decide

private lemma classify_connected_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : Fintype.card V ≤ 4) :
    Nonempty (G ≃g (⊥ : SimpleGraph (Fin 1))) ∨
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) ∨
    Nonempty (G ≃g starGraph (0 : Fin 3)) ∨
    Nonempty (G ≃g path4Rep) ∨
    Nonempty (G ≃g cycleGraph 3) ∨
    Nonempty (G ≃g starGraph (0 : Fin 4)) ∨
    Nonempty (G ≃g cycleGraph 4) ∨
    Nonempty (G ≃g paw4Rep) ∨
    Nonempty (G ≃g diamond4Rep) ∨
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  classical
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hn_cases : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨
      Fintype.card V = 3 ∨ Fintype.card V = 4 := by omega
  rcases hn_cases with hn | hn | hn | hn
  · let eqv : Fin 1 ≃ V := (Fintype.equivOfCardEq (by simp [hn])).symm
    let G' : SimpleGraph (Fin 1) := G.comap eqv
    have isoG' : G' ≃g G := isoComapEquiv G eqv
    have hbot : G' = ⊥ := by ext i j; fin_cases i; fin_cases j; simp
    exact Or.inl ⟨isoG'.symm.trans (isoOfEq hbot)⟩
  · let eqv : Fin 2 ≃ V := (Fintype.equivOfCardEq (by simp [hn])).symm
    let G' : SimpleGraph (Fin 2) := G.comap eqv
    have isoG' : G' ≃g G := isoComapEquiv G eqv
    have hG' : G'.Connected := isoG'.connected_iff.mpr hG
    have h01 : G'.Adj 0 1 := by
      obtain ⟨p⟩ := hG' 0 1
      cases p with
      | @cons _ w _ hadj _ => fin_cases w <;> simp_all
    have htop : G' = ⊤ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h01.symm]
    exact Or.inr (Or.inl ⟨isoG'.symm.trans (isoOfEq htop)⟩)
  · let eqv : Fin 3 ≃ V := (Fintype.equivOfCardEq (by simp [hn])).symm
    let G' : SimpleGraph (Fin 3) := G.comap eqv
    have isoG' : G' ≃g G := isoComapEquiv G eqv
    have hG' : G'.Connected := isoG'.connected_iff.mpr hG
    let b0 := decide (G'.Adj 0 1)
    let b1 := decide (G'.Adj 0 2)
    let b2 := decide (G'.Adj 1 2)
    have hGb : G' = graphOfBool3 b0 b1 b2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        first
        | (simp [b0, b1, b2, graphOfBool3, fromRel_adj]; done)
        | (rw [G'.adj_comm]; simp [b0, b1, b2, graphOfBool3, fromRel_adj])
    have hreach : ∀ j : Fin 3, j = 0 ∨ (graphOfBool3 b0 b1 b2).Adj 0 j ∨
        ∃ k : Fin 3, (graphOfBool3 b0 b1 b2).Adj 0 k ∧ (graphOfBool3 b0 b1 b2).Adj k j := by
      rw [← hGb]
      intro j
      obtain ⟨p, hp⟩ := hG'.exists_isPath 0 j
      have hlen : p.length < 3 := by simpa using hp.length_lt
      rcases p with _ | ⟨h1, _ | ⟨h2, _ | ⟨_, _⟩⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨_, h1, h2⟩)
      · simp at hlen; omega
    rcases classify_fin3 b0 b1 b2 hreach with hstar | hcyc
    · refine Or.inr (Or.inr (Or.inl ⟨?_⟩))
      exact isoG'.symm.trans ((isoOfEq hGb).trans
        ((isoComapEquiv (graphOfBool3 b0 b1 b2) (canon3 b1 b2)).symm.trans
          (isoOfEq (eq_of_eqGraph3 hstar))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨isoG'.symm.trans (isoOfEq (hGb.trans (eq_of_eqGraph3 hcyc)))⟩))))
  · let eqv : Fin 4 ≃ V := (Fintype.equivOfCardEq (by simp [hn])).symm
    let G' : SimpleGraph (Fin 4) := G.comap eqv
    have isoG' : G' ≃g G := isoComapEquiv G eqv
    have hG' : G'.Connected := isoG'.connected_iff.mpr hG
    let b0 := decide (G'.Adj 0 1)
    let b1 := decide (G'.Adj 0 2)
    let b2 := decide (G'.Adj 0 3)
    let b3 := decide (G'.Adj 1 2)
    let b4 := decide (G'.Adj 1 3)
    let b5 := decide (G'.Adj 2 3)
    have hGb : G' = graphOfBool4 b0 b1 b2 b3 b4 b5 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        first
        | (simp [b0, b1, b2, b3, b4, b5, graphOfBool4, fromRel_adj]; done)
        | (rw [G'.adj_comm]; simp [b0, b1, b2, b3, b4, b5, graphOfBool4, fromRel_adj])
    have hreach : ∀ j : Fin 4, j = 0 ∨ (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj 0 j ∨
        (∃ k : Fin 4, (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj 0 k ∧
          (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj k j) ∨
        (∃ k l : Fin 4, (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj 0 k ∧
          (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj k l ∧
          (graphOfBool4 b0 b1 b2 b3 b4 b5).Adj l j) := by
      rw [← hGb]
      intro j
      obtain ⟨p, hp⟩ := hG'.exists_isPath 0 j
      have hlen : p.length < 4 := by simpa using hp.length_lt
      rcases p with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨_, _⟩⟩⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl ⟨_, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, _, h1, h2, h3⟩))
      · simp at hlen; omega
    have mkIso : ∀ {R : SimpleGraph (Fin 4)} [DecidableRel R.Adj],
        eqGraph4 ((graphOfBool4 b0 b1 b2 b3 b4 b5).comap (canon4 b0 b1 b2 b3 b4 b5)) R = true →
        G ≃g R := fun hR ↦
      isoG'.symm.trans ((isoOfEq hGb).trans
        ((isoComapEquiv (graphOfBool4 b0 b1 b2 b3 b4 b5) (canon4 b0 b1 b2 b3 b4 b5)).symm.trans
          (isoOfEq (eq_of_eqGraph4 hR))))
    rcases classify_fin4 b0 b1 b2 b3 b4 b5 hreach with hR | hR | hR | hR | hR | hR
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mkIso hR⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mkIso hR⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mkIso hR⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mkIso hR⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨mkIso hR⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨mkIso hR⟩))))))))

private def lineGraphPairInv {n : ℕ} (R : SimpleGraph (Fin n)) [DecidableRel R.Adj] : ℕ × ℕ :=
  (R.edgeFinset.card, R.lineGraph.edgeFinset.card)

private lemma lineGraphPairInv_eq_of_iso {m n : ℕ}
    {R₁ : SimpleGraph (Fin m)} {R₂ : SimpleGraph (Fin n)}
    [DecidableRel R₁.Adj] [DecidableRel R₂.Adj]
    (ψ : R₁.lineGraph ≃g R₂.lineGraph) :
    lineGraphPairInv R₁ = lineGraphPairInv R₂ := by
  simp only [lineGraphPairInv, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [← card_edgeSet, ← card_edgeSet]
    exact Fintype.card_congr ψ.toEquiv
  · rw [← card_edgeSet, ← card_edgeSet]
    exact Fintype.card_congr ψ.mapEdgeSet

private lemma lineGraphPairInv_bot1 :
    lineGraphPairInv (⊥ : SimpleGraph (Fin 1)) = (0, 0) := by decide

private lemma lineGraphPairInv_top2 :
    lineGraphPairInv (⊤ : SimpleGraph (Fin 2)) = (1, 0) := by decide

private lemma lineGraphPairInv_star3 :
    lineGraphPairInv (starGraph (0 : Fin 3)) = (2, 1) := by decide

private lemma lineGraphPairInv_path4 :
    lineGraphPairInv path4Rep = (3, 2) := by decide

private lemma lineGraphPairInv_cycle3 :
    lineGraphPairInv (cycleGraph 3) = (3, 3) := by decide

private lemma lineGraphPairInv_star4 :
    lineGraphPairInv (starGraph (0 : Fin 4)) = (3, 3) := by decide

private lemma lineGraphPairInv_cycle4 :
    lineGraphPairInv (cycleGraph 4) = (4, 4) := by decide

private lemma lineGraphPairInv_paw4 :
    lineGraphPairInv paw4Rep = (4, 5) := by decide

private lemma lineGraphPairInv_diamond4 :
    lineGraphPairInv diamond4Rep = (5, 8) := by decide

private lemma lineGraphPairInv_top4 :
    lineGraphPairInv (⊤ : SimpleGraph (Fin 4)) = (6, 12) := by decide

private lemma whitney_small_order {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected)
    (hV4 : Fintype.card V ≤ 4) (hW4 : Fintype.card W ≤ 4)
    (φ : G.lineGraph ≃g H.lineGraph) :
    Nonempty (G ≃g H) ∨
      (Nonempty (G ≃g cycleGraph 3) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
      (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g cycleGraph 3)) := by
  rcases classify_connected_le_four hG hV4 with
      iG | iG | iG | iG | iG | iG | iG | iG | iG | iG <;>
    rcases classify_connected_le_four hH hW4 with
      iH | iH | iH | iH | iH | iH | iH | iH | iH | iH <;>
    rcases iG with ⟨iG⟩ <;>
    rcases iH with ⟨iH⟩ <;>
    first
    | exact Or.inl ⟨iG.trans iH.symm⟩
    | exact Or.inr (Or.inl ⟨⟨iG⟩, ⟨iH⟩⟩)
    | exact Or.inr (Or.inr ⟨⟨iG⟩, ⟨iH⟩⟩)
    | (exfalso
       have hinv := lineGraphPairInv_eq_of_iso (iG.symm.lineGraph.trans (φ.trans iH.lineGraph))
       simp [lineGraphPairInv_bot1, lineGraphPairInv_top2, lineGraphPairInv_star3,
         lineGraphPairInv_path4, lineGraphPairInv_cycle3, lineGraphPairInv_star4,
         lineGraphPairInv_cycle4, lineGraphPairInv_paw4, lineGraphPairInv_diamond4,
         lineGraphPairInv_top4] at hinv)

/-! ### Section 5: Main Theorems -/

/-- **Whitney's Line Graph Isomorphism Theorem**: if `G` and `H` are finite connected simple
graphs with isomorphic line graphs, then either `G` and `H` are isomorphic, or `{G, H}` equals
`{cycleGraph 3, starGraph (0 : Fin 4)}` up to isomorphism. -/
theorem whitney_lineGraph_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected)
    (hiso : Nonempty (G.lineGraph ≃g H.lineGraph)) :
    Nonempty (G ≃g H) ∨
      (Nonempty (G ≃g cycleGraph 3) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
      (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g cycleGraph 3)) := by
  obtain ⟨φ⟩ := hiso
  by_cases hV5 : 5 ≤ Nat.card V
  · exact Or.inl (nonempty_iso_of_five_le_card hG hH hV5 φ)
  by_cases hW5 : 5 ≤ Nat.card W
  · obtain ⟨ψ⟩ := nonempty_iso_of_five_le_card hH hG hW5 φ.symm
    exact Or.inl ⟨ψ.symm⟩
  cases nonempty_fintype V
  cases nonempty_fintype W
  rw [Nat.card_eq_fintype_card] at hV5 hW5
  exact whitney_small_order hG hH (by omega) (by omega) φ

/-- If `G` and `H` are finite connected simple graphs whose line graphs are isomorphic and
`H.lineGraph` is not isomorphic to `(cycleGraph 3).lineGraph`, then `G` and `H` are isomorphic. -/
theorem nonempty_iso_of_lineGraph_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected)
    (hnot3 : ¬ Nonempty (H.lineGraph ≃g (cycleGraph 3).lineGraph))
    (hiso : Nonempty (G.lineGraph ≃g H.lineGraph)) :
    Nonempty (G ≃g H) := by
  rcases whitney_lineGraph_iso hG hH hiso with hGH | ⟨_, ⟨isoH⟩⟩ | ⟨_, ⟨isoH⟩⟩
  · exact hGH
  · exact absurd ⟨isoH.lineGraph.trans lineGraphCycleThreeIsoStarFour.symm⟩ hnot3
  · exact absurd ⟨isoH.lineGraph⟩ hnot3

private lemma reachable_of_mem_same_edge {U : Type*} {K : SimpleGraph U}
    {e : K.edgeSet} {x y : U} (hx : x ∈ (e.1 : Sym2 U)) (hy : y ∈ (e.1 : Sym2 U)) :
    K.Reachable x y := by
  rcases e with ⟨q, hq⟩
  induction q using Sym2.ind with | _ a b =>
  have hab : K.Adj a b := K.mem_edgeSet.mp hq
  simp only [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Reachable.refl _
  · exact hab.reachable
  · exact hab.symm.reachable
  · exact Reachable.refl _

private lemma reachable_of_lineGraph_walk {U : Type*} {K : SimpleGraph U}
    {e₁ e₂ : K.edgeSet} (P : K.lineGraph.Walk e₁ e₂) :
    ∀ {x y : U}, x ∈ (e₁.1 : Sym2 U) → y ∈ (e₂.1 : Sym2 U) → K.Reachable x y := by
  induction P with
  | nil => exact fun hx hy ↦ reachable_of_mem_same_edge hx hy
  | cons hd _ ih =>
    intro x y hx hy
    obtain ⟨_, z, hz₁, hz₂⟩ := lineGraph_adj_iff_exists.mp hd
    exact (reachable_of_mem_same_edge hx hz₁).trans (ih hz₂ hy)

private lemma connected_of_lineGraph_connected {U : Type*} {K : SimpleGraph U}
    (hcov : ∀ u : U, ∃ e : K.edgeSet, u ∈ (e.1 : Sym2 U))
    (hL : K.lineGraph.Connected) :
    K.Connected := by
  obtain ⟨⟨q₀, _⟩⟩ := hL.nonempty
  have hne_U : Nonempty U := by induction q₀ using Sym2.ind with | _ a _ => exact ⟨a⟩
  refine K.connected_iff.mpr ⟨fun x y ↦ ?_, hne_U⟩
  obtain ⟨e₁, hx₁⟩ := hcov x
  obtain ⟨e₂, hy₂⟩ := hcov y
  obtain ⟨P⟩ := hL e₁ e₂
  exact reachable_of_lineGraph_walk P hx₁ hy₂

/-- **Subgraph Containment from Induced Line-Graph Containment**: if `G` and `H` are finite
connected simple graphs, `H.lineGraph` is not isomorphic to `(cycleGraph 3).lineGraph`, and
`H.lineGraph` embeds as an induced subgraph into `G.lineGraph`, then `H` is contained as a
subgraph in `G`. -/
theorem isContained_of_isIndContained_lineGraph {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected)
    (hnotH : ¬ Nonempty (H.lineGraph ≃g (cycleGraph 3).lineGraph))
    (hind : H.lineGraph ⊴ G.lineGraph) :
    H ⊑ G := by
  obtain ⟨emb⟩ := hind
  by_cases heH : H.edgeSet.Nonempty
  · let P : V → Prop := fun v ↦ ∃ d : H.edgeSet, v ∈ ((emb d).1 : Sym2 V)
    let U := {v : V // P v}
    let G₀ : SimpleGraph U := {
      Adj := fun u₁ u₂ ↦ ∃ d : H.edgeSet, (emb d).1 = s(u₁.1, u₂.1)
      symm := ⟨fun _ _ ⟨d, hd⟩ ↦ ⟨d, hd.trans Sym2.eq_swap⟩⟩
      loopless := ⟨fun u ⟨d, hd⟩ ↦ G.not_isDiag_of_mem_edgeSet (emb d).2
        (hd ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩ }
    let c₀ : Copy G₀ G := {
      toHom := {
        toFun := Subtype.val
        map_rel' := fun {_ _} ⟨d, hd⟩ ↦ G.mem_edgeSet.mp (hd ▸ (emb d).2) }
      injective' := Subtype.val_injective }
    have hmem_G₀ : ∀ q : Sym2 U,
        q ∈ G₀.edgeSet ↔ ∃ d : H.edgeSet, (emb d).1 = q.map Subtype.val := by
      intro q
      induction q using Sym2.ind with | _ u₁ u₂ =>
      simp [mem_edgeSet, G₀]
    let ψ_fun : H.edgeSet → G₀.edgeSet := fun d ↦
      ⟨(emb d).1.attachWith (fun v hv ↦ ⟨d, hv⟩),
        (hmem_G₀ _).mpr ⟨d, (Sym2.attachWith_map_subtypeVal _).symm⟩⟩
    have hψ_map : ∀ d : H.edgeSet, ((ψ_fun d).1).map Subtype.val = (emb d).1 :=
      fun _ ↦ Sym2.attachWith_map_subtypeVal _
    have hψ_inj : Function.Injective ψ_fun := by
      intro d₁ d₂ h
      apply emb.injective
      ext1
      rw [← hψ_map d₁, ← hψ_map d₂, congrArg Subtype.val h]
    have hψ_surj : Function.Surjective ψ_fun := by
      rintro ⟨q, hq⟩
      obtain ⟨d, hd⟩ := (hmem_G₀ q).mp hq
      exact ⟨d, Subtype.ext (Sym2.map.injective Subtype.val_injective ((hψ_map d).trans hd))⟩
    let eψ : H.edgeSet ≃ G₀.edgeSet := Equiv.ofBijective ψ_fun ⟨hψ_inj, hψ_surj⟩
    let ψ : H.lineGraph ≃g G₀.lineGraph := {
      toEquiv := eψ
      map_rel_iff' := fun {d₁ d₂} ↦ by
        change G₀.lineGraph.Adj (ψ_fun d₁) (ψ_fun d₂) ↔ H.lineGraph.Adj d₁ d₂
        rw [← emb.map_rel_iff, lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
        refine ⟨fun ⟨hne, u, hu₁, hu₂⟩ ↦
            ⟨fun h ↦ hne (congrArg ψ_fun (emb.injective h)), u.1, ?_, ?_⟩,
          fun ⟨hne, v, hv₁, hv₂⟩ ↦
            ⟨fun h ↦ hne (congrArg emb (hψ_inj h)), ⟨v, d₁, hv₁⟩, ?_, ?_⟩⟩
        · rw [← hψ_map d₁]; exact Sym2.mem_map.mpr ⟨_, hu₁, rfl⟩
        · rw [← hψ_map d₂]; exact Sym2.mem_map.mpr ⟨_, hu₂, rfl⟩
        · obtain ⟨u, hu, hval⟩ := Sym2.mem_map.mp ((hψ_map d₁).symm ▸ hv₁)
          have hueq : u = ⟨v, d₁, hv₁⟩ := Subtype.ext hval
          exact hueq ▸ hu
        · obtain ⟨u, hu, hval⟩ := Sym2.mem_map.mp ((hψ_map d₂).symm ▸ hv₂)
          have hueq : u = ⟨v, d₁, hv₁⟩ := Subtype.ext hval
          exact hueq ▸ hu }
    have hL_G₀ : G₀.lineGraph.Connected := ψ.connected_iff.mp (hH.lineGraph_of_nonempty heH)
    have hcov_U : ∀ u : U, ∃ e : G₀.edgeSet, u ∈ (e.1 : Sym2 U) := by
      rintro ⟨v, d, hv⟩
      obtain ⟨u, hu, hval⟩ := Sym2.mem_map.mp ((hψ_map d).symm ▸ hv)
      have hueq : u = ⟨v, d, hv⟩ := Subtype.ext hval
      exact ⟨ψ_fun d, hueq ▸ hu⟩
    have hG₀_conn : G₀.Connected := connected_of_lineGraph_connected hcov_U hL_G₀
    obtain ⟨α⟩ := nonempty_iso_of_lineGraph_iso hG₀_conn hH hnotH ⟨ψ.symm⟩
    exact ⟨c₀.comp α.symm.toCopy⟩
  · rw [Set.not_nonempty_iff_eq_empty] at heH
    have hsub : Subsingleton W := ⟨fun w₁ w₂ ↦ by
      by_contra hne
      obtain ⟨p⟩ := hH w₁ w₂
      cases p with
      | nil => exact hne rfl
      | @cons _ u _ hadj _ =>
        have hmem : s(w₁, u) ∈ H.edgeSet := H.mem_edgeSet.mpr hadj
        rw [heH] at hmem
        exact hmem⟩
    obtain ⟨v₀⟩ := hG.nonempty
    refine ⟨{
      toHom := {
        toFun := fun _ ↦ v₀
        map_rel' := fun {a b} hadj ↦ by
          have hmem : s(a, b) ∈ H.edgeSet := H.mem_edgeSet.mpr hadj
          rw [heH] at hmem
          exact hmem.elim }
      injective' := fun a b _ ↦ Subsingleton.elim a b }⟩

end SimpleGraph
