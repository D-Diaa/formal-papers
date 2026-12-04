module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import PaperLib.Combinatorics.Ramsey.GallaiRamsey

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Rainbow Saturation of Simple Graphs

This module develops the general theory of **rainbow saturation** for edge-colored simple graphs
on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.EdgeLabeling`,
`SimpleGraph.EdgeLabeling.HasRainbowCopy`, `SimpleGraph.IsProperEdgeColoring`):

1. **Single-edge extensions (`SimpleGraph.EdgeLabeling.extendEdge`)**: adding a non-edge `{u, v}`
   in color `k` to an edge-labeled graph `(G, c)` yields an edge labeling of `G ⊔ edge u v`,
   together with its `@[simp]` evaluation, pullback, palette-map, and proper-coloring APIs.
2. **Rainbow saturation and rainbow saturation numbers**: `SimpleGraph.IsRainbowSaturated` for
   arbitrary color palettes `κ` (covering both unlimited palettes `ℕ` and bounded palettes `Fin t`),
   isomorphism invariance across patterns, hosts, and palettes, unconditional nonemptiness of
   `SimpleGraph.rainbowSatSet` and `SimpleGraph.tRainbowSatSet` for nonempty pattern graphs
   `H ≠ ⊥`, attainment, upper/lower bound principles, and basic small-order properties of
   `SimpleGraph.rainbowSat` ($\mathrm{rsat}(n, H)$) and `SimpleGraph.tRainbowSat`
   ($\mathrm{rsat}_t(n, H)$).
3. **BJR proper rainbow saturation and Kászonyi–Tuza linearity**:
   `SimpleGraph.IsBJRProperlyRainbowSaturated` and `SimpleGraph.bjrProperRainbowSat` (proper
   colorings avoiding a rainbow copy of `H` where every non-edge addition forces a rainbow copy of
   `H` under every proper coloring), unconditional nonemptiness for `H ≠ ⊥`, and the linear upper
   bound `bjrProperRainbowSat n H = O(n)` deduced from Kászonyi–Tuza (`GraphSaturation`).
4. **Concrete witnesses**: exact evaluations and non-saturation witnesses for `K₂`
   (`rainbowSat n K₂ = 0`) and `K₃` on `Fin 3` (`rainbowSat 3 K₃ = 3`, with `⊥` and `starGraph 0`
   not `K₃`-rainbow saturated).

## Main declarations

- `SimpleGraph.EdgeLabeling.extendEdge`, `SimpleGraph.EdgeLabeling.extendEdge_def`,
  `SimpleGraph.EdgeLabeling.extendEdge_of_mem`, `SimpleGraph.EdgeLabeling.extendEdge_self_left`,
  `SimpleGraph.EdgeLabeling.extendEdge_self_right`, `SimpleGraph.EdgeLabeling.get_extendEdge`,
  `SimpleGraph.EdgeLabeling.pullback_extendEdge`,
  `SimpleGraph.EdgeLabeling.extendEdge_compRight`,
  `SimpleGraph.EdgeLabeling.HasRainbowCopy.extendEdge`,
  `SimpleGraph.EdgeLabeling.isProperEdgeColoring_extendEdge_iff`
- `SimpleGraph.IsRainbowSaturated`, `SimpleGraph.isRainbowSaturated_def`,
  `SimpleGraph.isRainbowSaturated_iff`, `SimpleGraph.IsRainbowSaturated.not_hasRainbowCopy`,
  `SimpleGraph.IsRainbowSaturated.hasRainbowCopy_extendEdge`,
  `SimpleGraph.Iso.isRainbowSaturated_iff_left`,
  `SimpleGraph.isRainbowSaturated_pullback_iso_iff`,
  `SimpleGraph.isRainbowSaturated_compRight_equiv_iff`
- `SimpleGraph.rainbowSatSet`, `SimpleGraph.rainbowSatSet_def`, `SimpleGraph.mem_rainbowSatSet_iff`,
  `SimpleGraph.rainbowSat`, `SimpleGraph.rainbowSat_def`,
  `SimpleGraph.rainbowSatSet_nonempty_of_ne_bot`,
  `SimpleGraph.exists_isRainbowSaturated_ncard_eq`,
  `SimpleGraph.rainbowSat_le_of_isRainbowSaturated`, `SimpleGraph.rainbowSat_le_of_card_eq`,
  `SimpleGraph.le_rainbowSat_of_forall_isRainbowSaturated`, `SimpleGraph.Iso.rainbowSat_eq`,
  `SimpleGraph.rainbowSat_le_choose_two`, `SimpleGraph.rainbowSat_zero`,
  `SimpleGraph.rainbowSat_one`
- `SimpleGraph.tRainbowSatSet`, `SimpleGraph.tRainbowSatSet_def`,
  `SimpleGraph.mem_tRainbowSatSet_iff`, `SimpleGraph.tRainbowSat`, `SimpleGraph.tRainbowSat_def`,
  `SimpleGraph.tRainbowSatSet_nonempty_of_ne_bot`,
  `SimpleGraph.exists_isTRainbowSaturated_ncard_eq`,
  `SimpleGraph.tRainbowSat_le_of_isRainbowSaturated`, `SimpleGraph.Iso.tRainbowSat_eq`,
  `SimpleGraph.tRainbowSat_le_choose_two`
- `SimpleGraph.IsBJRProperlyRainbowSaturated`, `SimpleGraph.isBJRProperlyRainbowSaturated_def`,
  `SimpleGraph.isBJRProperlyRainbowSaturated_iff`,
  `SimpleGraph.Iso.isBJRProperlyRainbowSaturated_iff_left`,
  `SimpleGraph.Iso.isBJRProperlyRainbowSaturated_iff_right`,
  `SimpleGraph.bjrProperRainbowSatSet`, `SimpleGraph.bjrProperRainbowSat`,
  `SimpleGraph.bjrProperRainbowSatSet_nonempty_of_ne_bot`,
  `SimpleGraph.bjrProperRainbowSat_le_of_isBJR`, `SimpleGraph.exists_bjrProperRainbowSat_le_mul`,
  `SimpleGraph.isBigO_bjrProperRainbowSat`
- `SimpleGraph.isRainbowSaturated_completeGraph_two_bot`,
  `SimpleGraph.rainbowSat_completeGraph_two`,
  `SimpleGraph.isRainbowSaturated_completeGraph_three_top_mono`,
  `SimpleGraph.not_isRainbowSaturated_completeGraph_three_bot`,
  `SimpleGraph.not_isRainbowSaturated_completeGraph_three_starGraph`,
  `SimpleGraph.rainbowSat_three_completeGraph_three`

## References

- D. Hanson and B. Toft, *Edge-colored saturated graphs*, J. Graph Theory **11** (1987), no. 2,
  191–196.
- M. D. Barrus, M. Ferrara, J. Vandenbussche, and P. S. Wenger, *Colored saturation parameters for
  rainbow subgraphs*, J. Graph Theory **86** (2017), no. 4, 375–386.
- A. Girão, D. Lewis, and K. Popielarz, *Rainbow saturation of graphs*, J. Graph Theory **94**
  (2020), no. 3, 421–444.
- N. Bushaw, D. Johnston, and P. Rombach, *Rainbow saturation*, Graphs Combin. **38** (2022),
  no. 5, Paper No. 166.
-/

public section

open Filter Finset Function

namespace SimpleGraph

/-! ### 1. Extending Edge Labelings by a Single Missing Edge -/

namespace EdgeLabeling

section ExtendEdge

variable {V V' κ κ' : Type*} {G : SimpleGraph V}

/-- Extend an edge labeling `c : G.EdgeLabeling κ` by assigning color `k` to the added non-edge
`s(u, v)` in `G ⊔ SimpleGraph.edge u v`. -/
noncomputable def extendEdge (c : G.EdgeLabeling κ) {u v : V} (_hne : u ≠ v)
    (_hnadj : ¬ G.Adj u v) (k : κ) : (G ⊔ SimpleGraph.edge u v).EdgeLabeling κ :=
  fun e ↦ @dite κ (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
    (fun h ↦ c ⟨e.1, h⟩) (fun _ ↦ k)

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.extendEdge`. -/
theorem extendEdge_def (c : G.EdgeLabeling κ) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (k : κ) (e : (G ⊔ SimpleGraph.edge u v).edgeSet) :
    c.extendEdge hne hnadj k e =
      @dite κ (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
        (fun h ↦ c ⟨e.1, h⟩) (fun _ ↦ k) := by
  rfl

/-- Extending an edge labeling preserves the color of every existing edge of `G`. -/
@[simp]
theorem extendEdge_of_mem (c : G.EdgeLabeling κ) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (k : κ) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    c.extendEdge hne hnadj k ⟨e, edgeSet_mono le_sup_left he⟩ = c ⟨e, he⟩ := by
  rw [extendEdge_def]
  exact dite_eq_left he

private theorem adj_sup_edge_self {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    (G ⊔ SimpleGraph.edge u v).Adj u v :=
  Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)

/-- The newly added edge `s(u, v)` receives color `k` under `c.extendEdge`. -/
@[simp]
theorem extendEdge_self_left (c : G.EdgeLabeling κ) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (k : κ) :
    c.extendEdge hne hnadj k
      ⟨s(u, v), Or.inr ((edge_adj (s := u) (t := v) u v).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)⟩ = k := by
  rw [extendEdge_def]
  exact dite_eq_right hnadj

/-- The newly added edge `s(v, u)` receives color `k` under `c.extendEdge`. -/
@[simp]
theorem extendEdge_self_right (c : G.EdgeLabeling κ) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (k : κ) :
    c.extendEdge hne hnadj k
      ⟨s(v, u), Or.inr ((edge_adj (s := u) (t := v) v u).mpr
        ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩)⟩ = k := by
  rw [extendEdge_def]
  exact dite_eq_right (fun (h : G.Adj v u) ↦ hnadj h.symm)

/-- Evaluation of `c.extendEdge` on an arbitrary edge of `G ⊔ edge u v` via `get`. -/
theorem get_extendEdge (c : G.EdgeLabeling κ) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (k : κ) {x y : V} (h : (G ⊔ SimpleGraph.edge u v).Adj x y) :
    (c.extendEdge hne hnadj k).get x y h =
      @dite κ (G.Adj x y) (Classical.propDecidable _) (fun hG ↦ c.get x y hG) (fun _ ↦ k) := by
  rw [get_eq, extendEdge_def]
  dsimp only
  by_cases hG : G.Adj x y
  · have hG' : s(x, y) ∈ G.edgeSet := hG
    rw [dite_eq_left hG', dite_eq_left hG]
    rfl
  · have hnG' : s(x, y) ∉ G.edgeSet := hG
    rw [dite_eq_right hnG', dite_eq_right hG]

/-- Pulling back `c.extendEdge` along `Hom.ofLE le_sup_left` recovers `c`. -/
@[simp]
theorem pullback_extendEdge (c : G.EdgeLabeling κ) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (k : κ) :
    (c.extendEdge hne hnadj k).pullback (Hom.ofLE le_sup_left) = c := by
  ext x y hxy
  change (c.extendEdge hne hnadj k).get x y ((Hom.ofLE le_sup_left).map_adj hxy) = c.get x y hxy
  rw [get_extendEdge, dite_eq_left hxy]

/-- Postcomposing `c.extendEdge` with a palette map `f` commutes with extension. -/
@[simp]
theorem extendEdge_compRight (c : G.EdgeLabeling κ) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (k : κ) (f : κ → κ') :
    (c.extendEdge hne hnadj k).compRight f = (c.compRight f).extendEdge hne hnadj (f k) := by
  ext x y hxy
  change f ((c.extendEdge hne hnadj k).get x y hxy) =
    ((c.compRight f).extendEdge hne hnadj (f k)).get x y hxy
  rw [get_extendEdge, get_extendEdge]
  by_cases hG : G.Adj x y
  · rw [dite_eq_left hG, dite_eq_left hG]
    rfl
  · rw [dite_eq_right hG, dite_eq_right hG]

/-- Adding an edge preserves existing rainbow subgraphs. -/
theorem HasRainbowCopy.extendEdge {W : Type*} {H : SimpleGraph W} {c : G.EdgeLabeling κ}
    (h : c.HasRainbowCopy H) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (k : κ) :
    (c.extendEdge hne hnadj k).HasRainbowCopy H := by
  refine HasRainbowCopy.of_pullback (Copy.ofLE _ _ le_sup_left) ?_
  rwa [show (Copy.ofLE G (G ⊔ SimpleGraph.edge u v) le_sup_left).toHom =
    Hom.ofLE le_sup_left from rfl, pullback_extendEdge]

/-- Characterization of when extending a coloring by a single missing edge remains proper. -/
theorem isProperEdgeColoring_extendEdge_iff {c : G.EdgeLabeling κ} {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (k : κ) :
    (G ⊔ SimpleGraph.edge u v).IsProperEdgeColoring (c.extendEdge hne hnadj k) ↔
      G.IsProperEdgeColoring c ∧
        (∀ w (hw : G.Adj u w), c.get u w hw ≠ k) ∧
        (∀ w (hw : G.Adj v w), c.get v w hw ≠ k) := by
  rw [isProperEdgeColoring_iff_forall_adj, isProperEdgeColoring_iff_forall_adj]
  have hmem : ∀ {x y : V} (hG : G.Adj x y) (hsup : (G ⊔ SimpleGraph.edge u v).Adj x y),
      c.extendEdge hne hnadj k ⟨s(x, y), hsup⟩ = c.get x y hG := by
    intro x y hG hsup
    rw [← (c.extendEdge hne hnadj k).get_eq, get_extendEdge, dite_eq_left hG]
  have huv_eq : ∀ (hsup : (G ⊔ SimpleGraph.edge u v).Adj u v),
      c.extendEdge hne hnadj k ⟨s(u, v), hsup⟩ = k := by
    intro hsup
    rw [← (c.extendEdge hne hnadj k).get_eq, get_extendEdge, dite_eq_right hnadj]
  have hvu_eq : ∀ (hsup : (G ⊔ SimpleGraph.edge u v).Adj v u),
      c.extendEdge hne hnadj k ⟨s(v, u), hsup⟩ = k := by
    intro hsup
    rw [← (c.extendEdge hne hnadj k).get_eq, get_extendEdge,
      dite_eq_right (fun (h : G.Adj v u) ↦ hnadj h.symm)]
  constructor
  · intro h
    refine ⟨fun x w₁ w₂ h₁ h₂ hcol ↦ ?_, fun w hw hcol ↦ ?_, fun w hw hcol ↦ ?_⟩
    · apply h x w₁ w₂ (.inl h₁) (.inl h₂)
      rw [hmem h₁ (.inl h₁), hmem h₂ (.inl h₂)]
      exact hcol
    · have hne_vw : v = w := by
        apply h u v w (adj_sup_edge_self hne) (.inl hw)
        rw [huv_eq (adj_sup_edge_self hne), hmem hw (.inl hw)]
        exact hcol.symm
      exact hnadj (hne_vw ▸ hw)
    · have hne_uw : u = w := by
        apply h v u w (adj_sup_edge_self hne).symm (.inl hw)
        rw [hvu_eq (adj_sup_edge_self hne).symm, hmem hw (.inl hw)]
        exact hcol.symm
      exact hnadj (hne_uw ▸ hw.symm)
  · rintro ⟨hc, hu, hv⟩ x w₁ w₂ h₁ h₂ hcol
    rcases h₁ with hG₁ | he₁ <;> rcases h₂ with hG₂ | he₂
    · apply hc x w₁ w₂ hG₁ hG₂
      rw [hmem hG₁ (.inl hG₁), hmem hG₂ (.inl hG₂)] at hcol
      exact hcol
    · have he₂' := ((edge_adj (s := u) (t := v) x w₂).mp he₂).1
      rcases he₂' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hne_k : c.get x w₁ hG₁ ≠ k := hu w₁ hG₁
        rw [hmem hG₁ (.inl hG₁), huv_eq (.inr he₂)] at hcol
        exact (hne_k hcol).elim
      · have hne_k : c.get x w₁ hG₁ ≠ k := hv w₁ hG₁
        rw [hmem hG₁ (.inl hG₁), hvu_eq (.inr he₂)] at hcol
        exact (hne_k hcol).elim
    · have he₁' := ((edge_adj (s := u) (t := v) x w₁).mp he₁).1
      rcases he₁' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hne_k : c.get x w₂ hG₂ ≠ k := hu w₂ hG₂
        rw [huv_eq (.inr he₁), hmem hG₂ (.inl hG₂)] at hcol
        exact (hne_k hcol.symm).elim
      · have hne_k : c.get x w₂ hG₂ ≠ k := hv w₂ hG₂
        rw [hvu_eq (.inr he₁), hmem hG₂ (.inl hG₂)] at hcol
        exact (hne_k hcol.symm).elim
    · rw [edge_adj] at he₁ he₂
      rcases he₁.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases he₂.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2.symm
      · exact (he₁.2 h1).elim
      · exact (he₁.2 h1).elim
      · exact h2.symm

/-- Transporting `G ⊔ edge u v` along a graph isomorphism `e : G ≃g G'`. -/
private def isoSupEdge {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (u v : V) :
    (G ⊔ SimpleGraph.edge u v) ≃g (G' ⊔ SimpleGraph.edge (e u) (e v)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp [sup_adj, edge_adj, e.map_rel_iff, e.injective.eq_iff]

end ExtendEdge

end EdgeLabeling

/-! ### 2. Rainbow Saturation Predicate and Rainbow Saturation Numbers -/

section RainbowSaturationPred

variable {W W' V V' κ κ' : Type*}

/-- An edge-labeled simple graph `(G, c)` with color palette `κ` is **`H`-rainbow saturated** if
`(G, c)` contains no rainbow copy of `H`, and adding any non-edge `{u, v}` of `G` in any color
`k : κ` creates a rainbow copy of `H`. -/
def IsRainbowSaturated (H : SimpleGraph W) (G : SimpleGraph V) (c : G.EdgeLabeling κ) : Prop :=
  ¬ c.HasRainbowCopy H ∧
    ∀ ⦃u v : V⦄ (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (k : κ),
      (c.extendEdge hne hnadj k).HasRainbowCopy H

/-- Definitional unfolding of `SimpleGraph.IsRainbowSaturated`. -/
theorem isRainbowSaturated_def (H : SimpleGraph W) (G : SimpleGraph V) (c : G.EdgeLabeling κ) :
    IsRainbowSaturated H G c =
      (¬ c.HasRainbowCopy H ∧
        ∀ ⦃u v : V⦄ (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (k : κ),
          (c.extendEdge hne hnadj k).HasRainbowCopy H) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsRainbowSaturated`. -/
theorem isRainbowSaturated_iff {H : SimpleGraph W} {G : SimpleGraph V} {c : G.EdgeLabeling κ} :
    IsRainbowSaturated H G c ↔
      ¬ c.HasRainbowCopy H ∧
        ∀ ⦃u v : V⦄ (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (k : κ),
          (c.extendEdge hne hnadj k).HasRainbowCopy H := by
  rfl

/-- An `H`-rainbow saturated graph contains no rainbow copy of `H`. -/
theorem IsRainbowSaturated.not_hasRainbowCopy {H : SimpleGraph W} {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (h : IsRainbowSaturated H G c) : ¬ c.HasRainbowCopy H := h.1

/-- Adding any non-edge in any color to an `H`-rainbow saturated graph creates a rainbow copy of
`H`. -/
theorem IsRainbowSaturated.hasRainbowCopy_extendEdge {H : SimpleGraph W} {G : SimpleGraph V}
    {c : G.EdgeLabeling κ} (h : IsRainbowSaturated H G c) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (k : κ) : (c.extendEdge hne hnadj k).HasRainbowCopy H :=
  h.2 hne hnadj k

/-- Replacing the pattern graph by an isomorphic graph preserves `IsRainbowSaturated`. -/
theorem Iso.isRainbowSaturated_iff_left {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : SimpleGraph V} {c : G.EdgeLabeling κ} (e : H ≃g H') :
    IsRainbowSaturated H G c ↔ IsRainbowSaturated H' G c := by
  simp only [isRainbowSaturated_iff, EdgeLabeling.hasRainbowCopy_iff_of_target_iso e]

private theorem isRainbowSaturated_of_pullback_iso {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {c : G'.EdgeLabeling κ} (e : G ≃g G')
    (h : IsRainbowSaturated H G' c) : IsRainbowSaturated H G (c.pullback e.toHom) := by
  refine ⟨fun hcopy ↦ h.1 ((EdgeLabeling.hasRainbowCopy_pullback_iso_iff c e).mp hcopy), ?_⟩
  intro u v hne hnadj k
  have hne' : e u ≠ e v := e.injective.ne hne
  have hnadj' : ¬ G'.Adj (e u) (e v) := fun h' ↦ hnadj (e.map_rel_iff.mp h')
  have hcopy := h.2 hne' hnadj' k
  let iso : (G ⊔ SimpleGraph.edge u v) ≃g (G' ⊔ SimpleGraph.edge (e u) (e v)) :=
    EdgeLabeling.isoSupEdge e u v
  have hpb :
      (c.extendEdge hne' hnadj' k).pullback iso.toHom =
        (c.pullback e.toHom).extendEdge hne hnadj k := by
    ext a b hx
    have hx' : (G' ⊔ SimpleGraph.edge (e u) (e v)).Adj (e a) (e b) := iso.map_rel_iff.mpr hx
    change (c.extendEdge hne' hnadj' k).get (e a) (e b) hx' =
      ((c.pullback e.toHom).extendEdge hne hnadj k).get a b hx
    rw [EdgeLabeling.get_extendEdge, EdgeLabeling.get_extendEdge]
    by_cases hab : G.Adj a b
    · have hab' : G'.Adj (e a) (e b) := e.map_rel_iff.mpr hab
      rw [dite_eq_left hab', dite_eq_left hab]
      rfl
    · have hab' : ¬ G'.Adj (e a) (e b) := fun h' ↦ hab (e.map_rel_iff.mp h')
      rw [dite_eq_right hab', dite_eq_right hab]
  rw [← hpb]
  exact (EdgeLabeling.hasRainbowCopy_pullback_iso_iff _ iso).mpr hcopy

/-- Transporting an edge labeling across a host graph isomorphism preserves `IsRainbowSaturated`.
-/
theorem isRainbowSaturated_pullback_iso_iff {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (c : G'.EdgeLabeling κ) (e : G ≃g G') :
    IsRainbowSaturated H G (c.pullback e.toHom) ↔ IsRainbowSaturated H G' c := by
  refine ⟨fun h ↦ ?_, isRainbowSaturated_of_pullback_iso e⟩
  rw [← EdgeLabeling.pullback_symm_pullback_iso c e]
  exact isRainbowSaturated_of_pullback_iso e.symm h

/-- Equivalent color palettes have the same `IsRainbowSaturated` edge labelings. -/
theorem isRainbowSaturated_compRight_equiv_iff {H : SimpleGraph W} {G : SimpleGraph V}
    (c : G.EdgeLabeling κ) (e : κ ≃ κ') :
    IsRainbowSaturated H G (c.compRight e) ↔ IsRainbowSaturated H G c := by
  simp only [isRainbowSaturated_iff, EdgeLabeling.hasRainbowCopy_compRight_equiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v hne hnadj k ↦ ?_, fun h u v hne hnadj k' ↦ ?_⟩
  · have hcopy := h hne hnadj (e k)
    rw [← EdgeLabeling.extendEdge_compRight] at hcopy
    exact (EdgeLabeling.hasRainbowCopy_compRight_equiv_iff _ e).mp hcopy
  · have hcopy := h hne hnadj (e.symm k')
    have hk : (c.extendEdge hne hnadj (e.symm k')).compRight e =
        (c.compRight e).extendEdge hne hnadj k' := by
      rw [EdgeLabeling.extendEdge_compRight, e.apply_symm_apply]
    rw [← hk]
    exact (EdgeLabeling.hasRainbowCopy_compRight_equiv_iff _ e).mpr hcopy

/-- When `W` does not embed into `V`, the complete graph `⊤` is vacuously `H`-rainbow saturated
under every edge labeling. -/
theorem isRainbowSaturated_top_of_isEmpty_embedding [IsEmpty (W ↪ V)] {H : SimpleGraph W}
    (c : (⊤ : SimpleGraph V).EdgeLabeling κ) : IsRainbowSaturated H ⊤ c := by
  refine ⟨?_, fun u v hne hnadj _ ↦ (hnadj ((top_adj u v).mpr hne)).elim⟩
  rintro ⟨f, _⟩
  exact IsEmpty.false f.toEmbedding

/-- If `H` has at least two edges and `c : (⊤ : SimpleGraph V).EdgeLabeling κ` is constant, then
`(⊤, c)` is `H`-rainbow saturated. -/
theorem isRainbowSaturated_top_const {H : SimpleGraph W} (h2 : 2 ≤ H.edgeSet.ncard)
    {V κ : Type*} (k₀ : κ) :
    IsRainbowSaturated H (⊤ : SimpleGraph V) (fun _ ↦ k₀) := by
  refine ⟨?_, fun u v hne hnadj _ ↦ (hnadj ((top_adj u v).mpr hne)).elim⟩
  rintro ⟨_, hf⟩
  have hsub : H.edgeSet.Subsingleton := fun e₁ he₁ e₂ he₂ ↦
    congrArg Subtype.val (@hf ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ rfl)
  rcases H.edgeSet.eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · simp [hemp] at h2
  · have hsub' : H.edgeSet ⊆ {e₀} := fun e he ↦ Set.mem_singleton_iff.mpr (hsub he he₀)
    have hle := Set.ncard_le_ncard hsub' (Set.finite_singleton e₀)
    rw [Set.ncard_singleton] at hle
    omega

/-- If `H` has exactly one edge and `W` embeds into `V`, then the edgeless graph `⊥` is
`H`-rainbow saturated under every edge labeling. -/
theorem isRainbowSaturated_bot_of_ncard_edgeSet_eq_one {H : SimpleGraph W}
    (h1 : H.edgeSet.ncard = 1) (hEmb : Nonempty (W ↪ V))
    (c : (⊥ : SimpleGraph V).EdgeLabeling κ) :
    IsRainbowSaturated H ⊥ c := by
  classical
  have hfin : H.edgeSet.Finite := Set.finite_of_ncard_pos (by omega)
  have hsub : H.edgeSet.Subsingleton := by
    rw [← Set.encard_le_one_iff_subsingleton, ← hfin.cast_ncard_eq, h1]
    simp
  have hne : H.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e₀, he₀⟩ := hne
  induction e₀ using Sym2.ind with
  | _ x₀ y₀ =>
    have hxy₀ : H.Adj x₀ y₀ := he₀
    have hne_xy : x₀ ≠ y₀ := H.ne_of_adj hxy₀
    refine ⟨?_, fun u v hne _ k ↦ ?_⟩
    · rintro ⟨f, _⟩
      exact f.toHom.map_adj hxy₀
    · obtain ⟨ι⟩ := hEmb
      let σ₁ : V ≃ V := Equiv.swap (ι x₀) u
      let σ₂ : V ≃ V := Equiv.swap (σ₁ (ι y₀)) v
      let f : W ↪ V := (ι.trans σ₁.toEmbedding).trans σ₂.toEmbedding
      have hne_sy : σ₁ (ι y₀) ≠ u := by
        have : σ₁ (ι x₀) = u := Equiv.swap_apply_left _ _
        rw [← this]
        exact σ₁.injective.ne (ι.injective.ne hne_xy.symm)
      have hfx : f x₀ = u := by
        change σ₂ (σ₁ (ι x₀)) = u
        rw [Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hne_sy.symm hne
      have hfy : f y₀ = v := Equiv.swap_apply_left _ _
      refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, f.injective⟩, ?_⟩
      · have heq : s(a, b) = s(x₀, y₀) := hsub hab he₀
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hfx, hfy]
          exact Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
        · rw [hfx, hfy]
          exact Or.inr ((edge_adj (s := u) (t := v) v u).mpr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩)
      · intro e₁ e₂ _
        exact Subtype.ext (hsub e₁.2 e₂.2)

end RainbowSaturationPred

/-! ### 3. Rainbow Saturation Numbers (`rainbowSat` and `tRainbowSat`) -/

section RainbowSatNumbers

variable {W W' V : Type*}

/-- The set of edge counts of `H`-rainbow saturated graphs on `Fin n` with color palette `ℕ`. -/
def rainbowSatSet (n : ℕ) (H : SimpleGraph W) : Set ℕ :=
  {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling ℕ),
    IsRainbowSaturated H G c ∧ G.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.rainbowSatSet`. -/
theorem rainbowSatSet_def (n : ℕ) (H : SimpleGraph W) :
    rainbowSatSet n H =
      {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling ℕ),
        IsRainbowSaturated H G c ∧ G.edgeSet.ncard = m} := by
  rfl

/-- Membership characterization for `SimpleGraph.rainbowSatSet`. -/
theorem mem_rainbowSatSet_iff {n m : ℕ} {H : SimpleGraph W} :
    m ∈ rainbowSatSet n H ↔
      ∃ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling ℕ),
        IsRainbowSaturated H G c ∧ G.edgeSet.ncard = m := by
  rfl

/-- The rainbow saturation number $\mathrm{rsat}(n, H)$: the minimum number of edges in an
`H`-rainbow saturated graph on `n` vertices (taking the default value `0` if empty). -/
noncomputable def rainbowSat (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sInf (rainbowSatSet n H)

/-- Definitional unfolding of `SimpleGraph.rainbowSat`. -/
theorem rainbowSat_def (n : ℕ) (H : SimpleGraph W) :
    rainbowSat n H = sInf (rainbowSatSet n H) := by
  rfl

/-- The set of edge counts of `(H, t)`-rainbow saturated graphs on `Fin n` with color palette
`Fin t`. -/
def tRainbowSatSet (n t : ℕ) (H : SimpleGraph W) : Set ℕ :=
  {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling (Fin t)),
    IsRainbowSaturated H G c ∧ G.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.tRainbowSatSet`. -/
theorem tRainbowSatSet_def (n t : ℕ) (H : SimpleGraph W) :
    tRainbowSatSet n t H =
      {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling (Fin t)),
        IsRainbowSaturated H G c ∧ G.edgeSet.ncard = m} := by
  rfl

/-- Membership characterization for `SimpleGraph.tRainbowSatSet`. -/
theorem mem_tRainbowSatSet_iff {n t m : ℕ} {H : SimpleGraph W} :
    m ∈ tRainbowSatSet n t H ↔
      ∃ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling (Fin t)),
        IsRainbowSaturated H G c ∧ G.edgeSet.ncard = m := by
  rfl

/-- The `t`-rainbow saturation number $\mathrm{rsat}_t(n, H)$: the minimum number of edges in an
`(H, t)`-rainbow saturated graph on `n` vertices (taking the default value `0` if empty). -/
noncomputable def tRainbowSat (n t : ℕ) (H : SimpleGraph W) : ℕ :=
  sInf (tRainbowSatSet n t H)

/-- Definitional unfolding of `SimpleGraph.tRainbowSat`. -/
theorem tRainbowSat_def (n t : ℕ) (H : SimpleGraph W) :
    tRainbowSat n t H = sInf (tRainbowSatSet n t H) := by
  rfl

private theorem isRainbowSaturated_exists_of_ne_bot_aux {W V κ : Type*} (k₀ : κ)
    {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ∃ (G : SimpleGraph V) (c : G.EdgeLabeling κ), IsRainbowSaturated H G c := by
  by_cases h2 : 2 ≤ H.edgeSet.encard
  · refine ⟨⊤, fun _ ↦ k₀, ?_⟩
    refine ⟨?_, fun u v hne hnadj _ ↦ (hnadj ((top_adj u v).mpr hne)).elim⟩
    rintro ⟨_, hf⟩
    have hsub : H.edgeSet.Subsingleton := fun e₁ he₁ e₂ he₂ ↦
      congrArg Subtype.val (@hf ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ rfl)
    have hle : H.edgeSet.encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr hsub
    exact (not_lt_of_ge h2) (lt_of_le_of_lt hle (by decide : (1 : ℕ∞) < 2))
  · push Not at h2
    have hne : H.edgeSet.Nonempty := edgeSet_nonempty.mpr hH
    have h1_enc : H.edgeSet.encard = 1 :=
      le_antisymm (ENat.lt_natCast_add_one_iff.mp h2) (Set.one_le_encard_iff_nonempty.mpr hne)
    have hfin : H.edgeSet.Finite := Set.finite_of_encard_eq_coe h1_enc
    have h1 : H.edgeSet.ncard = 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, h1_enc, Nat.cast_one]
    by_cases hEmb : Nonempty (W ↪ V)
    · exact ⟨⊥, fun e ↦ False.elim (by simpa using e.2),
        isRainbowSaturated_bot_of_ncard_edgeSet_eq_one h1 hEmb _⟩
    · have : IsEmpty (W ↪ V) := not_nonempty_iff.mp hEmb
      exact ⟨⊤, fun _ ↦ k₀, isRainbowSaturated_top_of_isEmpty_embedding _⟩

/-- For every nonempty pattern graph `H ≠ ⊥` and every `n : ℕ`, `rainbowSatSet n H` is
unconditionally nonempty. -/
theorem rainbowSatSet_nonempty_of_ne_bot (n : ℕ) {H : SimpleGraph W} (hH : H ≠ ⊥) :
    (rainbowSatSet n H).Nonempty := by
  obtain ⟨G, c, hsat⟩ := isRainbowSaturated_exists_of_ne_bot_aux (V := Fin n) (0 : ℕ) hH
  exact ⟨G.edgeSet.ncard, G, c, hsat, rfl⟩

/-- Whenever `rainbowSatSet n H` is nonempty, `rainbowSat n H` is attained by an `H`-rainbow
saturated graph on `Fin n`. -/
theorem exists_isRainbowSaturated_ncard_eq {n : ℕ} {H : SimpleGraph W}
    (hne : (rainbowSatSet n H).Nonempty) :
    ∃ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling ℕ),
      IsRainbowSaturated H G c ∧ G.edgeSet.ncard = rainbowSat n H :=
  Nat.sInf_mem hne

/-- Any `H`-rainbow saturated graph `(G, c)` on `Fin n` gives `rainbowSat n H ≤ G.edgeSet.ncard`.
-/
theorem rainbowSat_le_of_isRainbowSaturated {n : ℕ} {H : SimpleGraph W} {G : SimpleGraph (Fin n)}
    {c : G.EdgeLabeling ℕ} (hsat : IsRainbowSaturated H G c) :
    rainbowSat n H ≤ G.edgeSet.ncard :=
  Nat.sInf_le ⟨G, c, hsat, rfl⟩

/-- Any `H`-rainbow saturated graph `(G, c)` on a finite vertex type `V` with `Nat.card V = n`
gives `rainbowSat n H ≤ G.edgeSet.ncard`. -/
theorem rainbowSat_le_of_card_eq [Finite V] {n : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    {c : G.EdgeLabeling ℕ} (hcard : Nat.card V = n) (hsat : IsRainbowSaturated H G c) :
    rainbowSat n H ≤ G.edgeSet.ncard := by
  have : Fintype V := Fintype.ofFinite V
  have hc : Fintype.card V = n := Nat.card_eq_fintype_card.symm.trans hcard
  let e : (G.overFin hc) ≃g G := (G.overFinIso hc).symm
  have hsat' : IsRainbowSaturated H (G.overFin hc) (c.pullback e.toHom) :=
    (isRainbowSaturated_pullback_iso_iff c e).mpr hsat
  have hncard : (G.overFin hc).edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e.mapEdgeSet
  simpa [hncard] using rainbowSat_le_of_isRainbowSaturated hsat'

/-- Any `H`-rainbow saturated graph `(G, c)` with palette `κ` equivalent to `ℕ` on a finite
vertex type `V` with `Nat.card V = n` gives `rainbowSat n H ≤ G.edgeSet.ncard`. -/
theorem rainbowSat_le_of_card_eq_of_equiv [Finite V] {n : ℕ} {H : SimpleGraph W}
    {G : SimpleGraph V} {κ : Type*} (eκ : κ ≃ ℕ) {c : G.EdgeLabeling κ}
    (hcard : Nat.card V = n) (hsat : IsRainbowSaturated H G c) :
    rainbowSat n H ≤ G.edgeSet.ncard :=
  rainbowSat_le_of_card_eq hcard ((isRainbowSaturated_compRight_equiv_iff c eκ).mpr hsat)

/-- Universal lower-bound characterization for `rainbowSat n H`. -/
theorem le_rainbowSat_of_forall_isRainbowSaturated {n m : ℕ} {H : SimpleGraph W}
    (hne : (rainbowSatSet n H).Nonempty)
    (hm : ∀ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling ℕ),
      IsRainbowSaturated H G c → m ≤ G.edgeSet.ncard) :
    m ≤ rainbowSat n H :=
  le_csInf hne fun _ ⟨G, c, hsat, hEq⟩ ↦ hEq ▸ hm G c hsat

/-- Isomorphic pattern graphs have equal rainbow saturation numbers. -/
theorem Iso.rainbowSat_eq {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') (n : ℕ) :
    rainbowSat n H = rainbowSat n H' := by
  have hset : rainbowSatSet n H = rainbowSatSet n H' := by
    ext m
    simp only [mem_rainbowSatSet_iff, e.isRainbowSaturated_iff_left]
  rw [rainbowSat_def, rainbowSat_def, hset]

private theorem ncard_edgeSet_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  have hsub : G.edgeSet ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet := edgeSet_mono le_top
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← G.coe_edgeFinset, ← (⊤ : SimpleGraph (Fin n)).coe_edgeFinset,
    Set.ncard_coe_finset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin] at hle
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hle

/-- Whenever `H ≠ ⊥`, `rainbowSat n H ≤ n.choose 2`. -/
theorem rainbowSat_le_choose_two {n : ℕ} {H : SimpleGraph W} (hH : H ≠ ⊥) :
    rainbowSat n H ≤ n.choose 2 := by
  obtain ⟨G, _, _, hEq⟩ :=
    exists_isRainbowSaturated_ncard_eq (rainbowSatSet_nonempty_of_ne_bot n hH)
  exact hEq ▸ ncard_edgeSet_le_choose_two G

/-- On `0` vertices, the rainbow saturation number `rainbowSat 0 H` is `0`. -/
@[simp]
theorem rainbowSat_zero (H : SimpleGraph W) : rainbowSat 0 H = 0 := by
  by_cases hne : (rainbowSatSet 0 H).Nonempty
  · obtain ⟨G, _, _, hEq⟩ := exists_isRainbowSaturated_ncard_eq hne
    have hle := hEq ▸ ncard_edgeSet_le_choose_two G
    exact Nat.eq_zero_of_le_zero (by simpa using hle)
  · rw [rainbowSat_def, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]

/-- On `1` vertex, the rainbow saturation number `rainbowSat 1 H` is `0`. -/
@[simp]
theorem rainbowSat_one (H : SimpleGraph W) : rainbowSat 1 H = 0 := by
  by_cases hne : (rainbowSatSet 1 H).Nonempty
  · obtain ⟨G, _, _, hEq⟩ := exists_isRainbowSaturated_ncard_eq hne
    have hle := hEq ▸ ncard_edgeSet_le_choose_two G
    exact Nat.eq_zero_of_le_zero (by simpa using hle)
  · rw [rainbowSat_def, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]

/-- For every nonempty pattern `H ≠ ⊥`, `t ≥ 1`, and `n : ℕ`, `tRainbowSatSet n t H` is
nonempty. -/
theorem tRainbowSatSet_nonempty_of_ne_bot (n : ℕ) {t : ℕ} (ht : 1 ≤ t) {H : SimpleGraph W}
    (hH : H ≠ ⊥) : (tRainbowSatSet n t H).Nonempty := by
  obtain ⟨G, c, hsat⟩ :=
    isRainbowSaturated_exists_of_ne_bot_aux (V := Fin n) (⟨0, ht⟩ : Fin t) hH
  exact ⟨G.edgeSet.ncard, G, c, hsat, rfl⟩

/-- Whenever `tRainbowSatSet n t H` is nonempty, `tRainbowSat n t H` is attained on `Fin n`. -/
theorem exists_isTRainbowSaturated_ncard_eq {n t : ℕ} {H : SimpleGraph W}
    (hne : (tRainbowSatSet n t H).Nonempty) :
    ∃ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling (Fin t)),
      IsRainbowSaturated H G c ∧ G.edgeSet.ncard = tRainbowSat n t H :=
  Nat.sInf_mem hne

/-- Any `(H, t)`-rainbow saturated graph on `Fin n` upper-bounds `tRainbowSat n t H`. -/
theorem tRainbowSat_le_of_isRainbowSaturated {n t : ℕ} {H : SimpleGraph W}
    {G : SimpleGraph (Fin n)} {c : G.EdgeLabeling (Fin t)} (hsat : IsRainbowSaturated H G c) :
    tRainbowSat n t H ≤ G.edgeSet.ncard :=
  Nat.sInf_le ⟨G, c, hsat, rfl⟩

/-- Isomorphic pattern graphs have equal `t`-rainbow saturation numbers. -/
theorem Iso.tRainbowSat_eq {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') (n t : ℕ) :
    tRainbowSat n t H = tRainbowSat n t H' := by
  have hset : tRainbowSatSet n t H = tRainbowSatSet n t H' := by
    ext m
    simp only [mem_tRainbowSatSet_iff, e.isRainbowSaturated_iff_left]
  rw [tRainbowSat_def, tRainbowSat_def, hset]

/-- Whenever `t ≥ 1` and `H ≠ ⊥`, `tRainbowSat n t H ≤ n.choose 2`. -/
theorem tRainbowSat_le_choose_two {n t : ℕ} (ht : 1 ≤ t) {H : SimpleGraph W} (hH : H ≠ ⊥) :
    tRainbowSat n t H ≤ n.choose 2 := by
  obtain ⟨G, _, _, hEq⟩ :=
    exists_isTRainbowSaturated_ncard_eq (tRainbowSatSet_nonempty_of_ne_bot n ht hH)
  exact hEq ▸ ncard_edgeSet_le_choose_two G

end RainbowSatNumbers

/-! ### 4. BJR Proper Rainbow Saturation and Kászonyi–Tuza Linearity -/

section BJRProperRainbowSat

variable {W W' V V' : Type*}

/-- A graph `G` is **BJR properly `H`-rainbow saturated** (Bushaw–Johnston–Rombach, 2022) if `G`
admits a proper edge coloring with palette `ℕ` containing no rainbow copy of `H`, and for every
non-edge `{u, v}` of `G`, every proper edge coloring of `G ⊔ edge u v` with palette `ℕ` contains a
rainbow copy of `H`. -/
def IsBJRProperlyRainbowSaturated (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  (∃ c : G.EdgeLabeling ℕ, G.IsProperEdgeColoring c ∧ ¬ c.HasRainbowCopy H) ∧
    ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      ∀ c' : (G ⊔ SimpleGraph.edge u v).EdgeLabeling ℕ,
        (G ⊔ SimpleGraph.edge u v).IsProperEdgeColoring c' → c'.HasRainbowCopy H

/-- Definitional unfolding of `SimpleGraph.IsBJRProperlyRainbowSaturated`. -/
theorem isBJRProperlyRainbowSaturated_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsBJRProperlyRainbowSaturated H G =
      ((∃ c : G.EdgeLabeling ℕ, G.IsProperEdgeColoring c ∧ ¬ c.HasRainbowCopy H) ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
          ∀ c' : (G ⊔ SimpleGraph.edge u v).EdgeLabeling ℕ,
            (G ⊔ SimpleGraph.edge u v).IsProperEdgeColoring c' → c'.HasRainbowCopy H) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsBJRProperlyRainbowSaturated`. -/
theorem isBJRProperlyRainbowSaturated_iff {H : SimpleGraph W} {G : SimpleGraph V} :
    IsBJRProperlyRainbowSaturated H G ↔
      (∃ c : G.EdgeLabeling ℕ, G.IsProperEdgeColoring c ∧ ¬ c.HasRainbowCopy H) ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
          ∀ c' : (G ⊔ SimpleGraph.edge u v).EdgeLabeling ℕ,
            (G ⊔ SimpleGraph.edge u v).IsProperEdgeColoring c' → c'.HasRainbowCopy H := by
  rfl

/-- Replacing the pattern graph by an isomorphic graph preserves BJR proper rainbow saturation. -/
theorem Iso.isBJRProperlyRainbowSaturated_iff_left {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : SimpleGraph V} (e : H ≃g H') :
    IsBJRProperlyRainbowSaturated H G ↔ IsBJRProperlyRainbowSaturated H' G := by
  simp only [isBJRProperlyRainbowSaturated_iff, EdgeLabeling.hasRainbowCopy_iff_of_target_iso e]

private theorem isBJR_of_iso {H : SimpleGraph W} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (h : IsBJRProperlyRainbowSaturated H G') :
    IsBJRProperlyRainbowSaturated H G := by
  obtain ⟨⟨c, hc_prop, hc_free⟩, hadd⟩ := h
  refine ⟨⟨c.pullback e.toHom, hc_prop.pullback_of_injective e.toHom e.injective, ?_⟩, ?_⟩
  · rwa [EdgeLabeling.hasRainbowCopy_pullback_iso_iff]
  · intro u v hne hnadj c' hc'_prop
    let iso : (G ⊔ SimpleGraph.edge u v) ≃g (G' ⊔ SimpleGraph.edge (e u) (e v)) :=
      EdgeLabeling.isoSupEdge e u v
    have hne' : e u ≠ e v := e.injective.ne hne
    have hnadj' : ¬ G'.Adj (e u) (e v) := fun h' ↦ hnadj (e.map_rel_iff.mp h')
    have hcopy := hadd hne' hnadj' (c'.pullback iso.symm.toHom)
      (hc'_prop.pullback_of_injective iso.symm.toHom iso.symm.injective)
    exact (EdgeLabeling.hasRainbowCopy_pullback_iso_iff c' iso.symm).mp hcopy

/-- Host graph isomorphisms preserve `IsBJRProperlyRainbowSaturated`. -/
theorem Iso.isBJRProperlyRainbowSaturated_iff_right {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') :
    IsBJRProperlyRainbowSaturated H G ↔ IsBJRProperlyRainbowSaturated H G' :=
  ⟨isBJR_of_iso e.symm, isBJR_of_iso e⟩

/-- The set of edge counts of BJR properly `H`-rainbow saturated graphs on `Fin n`. -/
def bjrProperRainbowSatSet (n : ℕ) (H : SimpleGraph W) : Set ℕ :=
  {m : ℕ | ∃ G : SimpleGraph (Fin n), IsBJRProperlyRainbowSaturated H G ∧ G.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.bjrProperRainbowSatSet`. -/
theorem bjrProperRainbowSatSet_def (n : ℕ) (H : SimpleGraph W) :
    bjrProperRainbowSatSet n H =
      {m : ℕ | ∃ G : SimpleGraph (Fin n),
        IsBJRProperlyRainbowSaturated H G ∧ G.edgeSet.ncard = m} := by
  rfl

/-- Membership characterization for `SimpleGraph.bjrProperRainbowSatSet`. -/
theorem mem_bjrProperRainbowSatSet_iff {n m : ℕ} {H : SimpleGraph W} :
    m ∈ bjrProperRainbowSatSet n H ↔
      ∃ G : SimpleGraph (Fin n),
        IsBJRProperlyRainbowSaturated H G ∧ G.edgeSet.ncard = m := by
  rfl

/-- The BJR proper rainbow saturation number $\mathrm{prsat}'(n, H)$ (Bushaw–Johnston–Rombach,
2022). -/
noncomputable def bjrProperRainbowSat (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sInf (bjrProperRainbowSatSet n H)

/-- Definitional unfolding of `SimpleGraph.bjrProperRainbowSat`. -/
theorem bjrProperRainbowSat_def (n : ℕ) (H : SimpleGraph W) :
    bjrProperRainbowSat n H = sInf (bjrProperRainbowSatSet n H) := by
  rfl

/-- Every BJR properly `H`-rainbow saturated graph on `Fin n` upper-bounds
`bjrProperRainbowSat n H`. -/
theorem bjrProperRainbowSat_le_of_isBJR {n : ℕ} {H : SimpleGraph W} {G : SimpleGraph (Fin n)}
    (hsat : IsBJRProperlyRainbowSaturated H G) :
    bjrProperRainbowSat n H ≤ G.edgeSet.ncard :=
  Nat.sInf_le ⟨G, hsat, rfl⟩

/-- Any BJR properly `H`-rainbow saturated graph on a finite vertex type `V` with `Nat.card V = n`
upper-bounds `bjrProperRainbowSat n H`. -/
theorem bjrProperRainbowSat_le_of_card_eq [Finite V] {n : ℕ} {H : SimpleGraph W}
    {G : SimpleGraph V} (hcard : Nat.card V = n) (hsat : IsBJRProperlyRainbowSaturated H G) :
    bjrProperRainbowSat n H ≤ G.edgeSet.ncard := by
  have : Fintype V := Fintype.ofFinite V
  have hc : Fintype.card V = n := Nat.card_eq_fintype_card.symm.trans hcard
  let e : (G.overFin hc) ≃g G := (G.overFinIso hc).symm
  have hsat' : IsBJRProperlyRainbowSaturated H (G.overFin hc) :=
    (e.isBJRProperlyRainbowSaturated_iff_right).mpr hsat
  have hncard : (G.overFin hc).edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e.mapEdgeSet
  simpa [hncard] using bjrProperRainbowSat_le_of_isBJR hsat'

/-- For every nonempty pattern `H ≠ ⊥` and `n : ℕ`, `bjrProperRainbowSatSet n H` is nonempty. -/
theorem bjrProperRainbowSatSet_nonempty_of_ne_bot (n : ℕ) {H : SimpleGraph W} (hH : H ≠ ⊥) :
    (bjrProperRainbowSatSet n H).Nonempty := by
  classical
  let S : Set (SimpleGraph (Fin n)) :=
    {G | ∃ c : G.EdgeLabeling ℕ, G.IsProperEdgeColoring c ∧ ¬ c.HasRainbowCopy H}
  have hbot : (⊥ : SimpleGraph (Fin n)) ∈ S := by
    refine ⟨fun e ↦ False.elim (by simpa using e.2), isProperEdgeColoring_bot _, ?_⟩
    rintro ⟨f, _⟩
    obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hH
    induction e using Sym2.ind with
    | _ x y => exact f.toHom.map_adj he
  obtain ⟨G, hG, hmax⟩ := (Set.toFinite S).exists_maximal ⟨⊥, hbot⟩
  refine ⟨G.edgeSet.ncard, G, ⟨hG, fun u v hne hnadj c' hc' ↦ ?_⟩, rfl⟩
  by_contra hnot
  have hle : G ⊔ SimpleGraph.edge u v ≤ G := hmax ⟨c', hc', hnot⟩ le_sup_left
  exact hnadj (hle (EdgeLabeling.adj_sup_edge_self hne))

private theorem exists_rainbow_clique_of_isProperEdgeColoring {v : ℕ}
    (N : ℕ) (hN : v ^ 3 + v ≤ N) (c : (⊤ : SimpleGraph (Fin N)).EdgeLabeling ℕ)
    (hc : (⊤ : SimpleGraph (Fin N)).IsProperEdgeColoring c) :
    c.HasRainbowCopy (⊤ : SimpleGraph (Fin v)) := by
  classical
  have aux : ∀ k ≤ v, ∃ f : Fin k ↪ Fin N,
      (c.pullback (⟨f, fun {a b} hab ↦ (top_adj _ _).mpr (f.injective.ne hab.ne)⟩ :
        (⊤ : SimpleGraph (Fin k)) →g (⊤ : SimpleGraph (Fin N)))).IsRainbow := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun e₁ _ ↦ Fin.elim0 e₁.1.out.1⟩
    | succ k ih =>
      obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hk)
      let usedVerts : Finset (Fin N) := Finset.univ.image f
      let usedColors : Finset ℕ :=
        Finset.univ.image fun p : {p : Fin k × Fin k // p.1 < p.2} ↦
          c.get (f p.1.1) (f p.1.2) ((top_adj _ _).mpr (f.injective.ne p.2.ne))
      let badNbrs : Finset (Fin N) :=
        Finset.univ.biUnion fun i : Fin k ↦
          Finset.univ.filter fun w : Fin N ↦
            ∃ h : w ≠ f i, c.get (f i) w ((top_adj _ _).mpr h.symm) ∈ usedColors
      have hbad_le : (usedVerts ∪ badNbrs).card < N := by
        have h1 : usedVerts.card ≤ k := Finset.card_image_le.trans (by simp)
        have huc : usedColors.card ≤ k * k := by
          refine Finset.card_image_le.trans ?_
          have hsub : Fintype.card {p : Fin k × Fin k // p.1 < p.2} ≤ k * k := by
            simpa [Fintype.card_prod, Fintype.card_fin] using
              Fintype.card_subtype_le (fun p : Fin k × Fin k ↦ p.1 < p.2)
          exact hsub
        have h2 : badNbrs.card ≤ k * usedColors.card := by
          refine (Finset.card_biUnion_le).trans ?_
          calc ∑ i : Fin k, (Finset.univ.filter fun w : Fin N ↦
                ∃ h : w ≠ f i, c.get (f i) w ((top_adj _ _).mpr h.symm) ∈ usedColors).card
              ≤ ∑ _i : Fin k, usedColors.card := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                let S_i := Finset.univ.filter fun w : Fin N ↦
                  ∃ h : w ≠ f i, c.get (f i) w ((top_adj _ _).mpr h.symm) ∈ usedColors
                let g : S_i → usedColors := fun ⟨w, hw⟩ ↦ by
                  have hw' := (Finset.mem_filter.mp hw).2
                  exact ⟨c.get (f i) w ((top_adj _ _).mpr hw'.choose.symm), hw'.choose_spec⟩
                have hg_inj : Function.Injective g := by
                  intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hEq
                  have h1' := (Finset.mem_filter.mp hw₁).2
                  have h2' := (Finset.mem_filter.mp hw₂).2
                  have hcol : c.get (f i) w₁ ((top_adj _ _).mpr h1'.choose.symm) =
                      c.get (f i) w₂ ((top_adj _ _).mpr h2'.choose.symm) :=
                    congrArg Subtype.val hEq
                  rw [isProperEdgeColoring_iff_forall_adj] at hc
                  exact Subtype.ext (hc (f i) w₁ w₂ _ _ hcol)
                simpa using Fintype.card_le_of_injective g hg_inj
            _ = k * usedColors.card := by simp
        have hk3 : k + k * (k * k) < v ^ 3 + v := by
          have hklt : k < v := hk
          have hpow : k * (k * k) ≤ v * (v * v) :=
            Nat.mul_le_mul hklt.le (Nat.mul_le_mul hklt.le hklt.le)
          have : v ^ 3 = v * (v * v) := by ring
          omega
        have hcard_un : (usedVerts ∪ badNbrs).card ≤ k + k * (k * k) := by
          calc (usedVerts ∪ badNbrs).card ≤ usedVerts.card + badNbrs.card :=
              Finset.card_union_le _ _
            _ ≤ k + k * usedColors.card := Nat.add_le_add h1 h2
            _ ≤ k + k * (k * k) := Nat.add_le_add_left (Nat.mul_le_mul_left k huc) k
        omega
      have hex : ((usedVerts ∪ badNbrs)ᶜ : Finset (Fin N)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hfull : usedVerts ∪ badNbrs = Finset.univ := by
          rw [← compl_compl (usedVerts ∪ badNbrs), hemp, Finset.compl_empty]
        rw [hfull, Finset.card_univ, Fintype.card_fin] at hbad_le
        exact lt_irrefl N hbad_le
      obtain ⟨w₀, hw₀⟩ := hex
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hw₀
      have hw₀_fresh : ∀ i : Fin k, f i ≠ w₀ := fun i hi ↦
        hw₀.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      have hw₀_col : ∀ i : Fin k, ∀ p : {p : Fin k × Fin k // p.1 < p.2},
          c.get (f i) w₀ ((top_adj _ _).mpr (hw₀_fresh i)) ≠
            c.get (f p.1.1) (f p.1.2) ((top_adj _ _).mpr (f.injective.ne p.2.ne)) := by
        intro i p hcol
        apply hw₀.2
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hw₀_fresh i).symm, ?_⟩⟩
        rw [hcol]
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
      let f' : Fin (k + 1) → Fin N := Fin.snoc f w₀
      have hf'_inj : Function.Injective f' := by
        intro a b hab
        cases a using Fin.lastCases with
        | last =>
          cases b using Fin.lastCases with
          | last => rfl
          | cast j => exact ((hw₀_fresh j).symm (by simpa [f'] using hab)).elim
        | cast i =>
          cases b using Fin.lastCases with
          | last => exact ((hw₀_fresh i) (by simpa [f'] using hab)).elim
          | cast j => exact congrArg Fin.castSucc (f.injective (by simpa [f'] using hab))
      refine ⟨⟨f', hf'_inj⟩, ?_⟩
      have get_swap : ∀ (x y : Fin N) (h : (⊤ : SimpleGraph (Fin N)).Adj x y),
          c.get x y h = c.get y x h.symm := fun x y h ↦ by
        rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
        congr 1
        exact Subtype.ext Sym2.eq_swap
      have key : ∀ {x₁ y₁ x₂ y₂ : Fin (k + 1)} (hx₁ : x₁ < y₁) (hx₂ : x₂ < y₂),
          c.get (f' x₁) (f' y₁) ((top_adj _ _).mpr (hf'_inj.ne hx₁.ne)) =
            c.get (f' x₂) (f' y₂) ((top_adj _ _).mpr (hf'_inj.ne hx₂.ne)) →
          s(x₁, y₁) = s(x₂, y₂) := by
        intro x₁ y₁ x₂ y₂ hx₁ hx₂ hget
        cases y₁ using Fin.lastCases with
        | last =>
          cases y₂ using Fin.lastCases with
          | last =>
            obtain ⟨i₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hx₁.ne
            obtain ⟨i₂, rfl⟩ := Fin.exists_castSucc_eq.mpr hx₂.ne
            rw [isProperEdgeColoring_iff_forall_adj] at hc
            have hget' :
                c ⟨s(w₀, f i₁), (top_adj _ _).mpr (hw₀_fresh i₁).symm⟩ =
                  c ⟨s(w₀, f i₂), (top_adj _ _).mpr (hw₀_fresh i₂).symm⟩ := by
              rw [get_swap (f' i₁.castSucc), get_swap (f' i₂.castSucc)] at hget
              rw [← c.get_eq, ← c.get_eq]
              simpa [f'] using hget
            have hi_eq := hc w₀ (f i₁) (f i₂) ((top_adj _ _).mpr (hw₀_fresh i₁).symm)
              ((top_adj _ _).mpr (hw₀_fresh i₂).symm) hget'
            have hi : i₁ = i₂ := f.injective hi_eq
            subst hi
            rfl
          | cast j₂ =>
            obtain ⟨i₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hx₁.ne
            obtain ⟨i₂, rfl⟩ :=
              Fin.exists_castSucc_eq.mpr (lt_of_lt_of_le hx₂ (Fin.le_last _)).ne
            have hi₂_lt : i₂ < j₂ := by simpa using hx₂
            exfalso
            apply hw₀_col i₁ ⟨(i₂, j₂), hi₂_lt⟩
            simpa [f'] using hget
        | cast j₁ =>
          cases y₂ using Fin.lastCases with
          | last =>
            obtain ⟨i₂, rfl⟩ := Fin.exists_castSucc_eq.mpr hx₂.ne
            obtain ⟨i₁, rfl⟩ :=
              Fin.exists_castSucc_eq.mpr (lt_of_lt_of_le hx₁ (Fin.le_last _)).ne
            have hi₁_lt : i₁ < j₁ := by simpa using hx₁
            exfalso
            apply hw₀_col i₂ ⟨(i₁, j₁), hi₁_lt⟩
            simpa [f'] using hget.symm
          | cast j₂ =>
            obtain ⟨i₁, rfl⟩ :=
              Fin.exists_castSucc_eq.mpr (lt_of_lt_of_le hx₁ (Fin.le_last _)).ne
            obtain ⟨i₂, rfl⟩ :=
              Fin.exists_castSucc_eq.mpr (lt_of_lt_of_le hx₂ (Fin.le_last _)).ne
            have hi₁_lt : i₁ < j₁ := by simpa using hx₁
            have hi₂_lt : i₂ < j₂ := by simpa using hx₂
            let g : (⊤ : SimpleGraph (Fin k)) →g (⊤ : SimpleGraph (Fin N)) :=
              ⟨f, fun {a b} hab ↦ (top_adj _ _).mpr (f.injective.ne hab.ne)⟩
            have hcol' :
                (c.pullback g) ⟨s(i₁, j₁), (top_adj _ _).mpr hi₁_lt.ne⟩ =
                  (c.pullback g) ⟨s(i₂, j₂), (top_adj _ _).mpr hi₂_lt.ne⟩ := by
              rw [← (c.pullback g).get_eq, ← (c.pullback g).get_eq]
              change c.get (f i₁) (f j₁) _ = c.get (f i₂) (f j₂) _
              simpa [f'] using hget
            have hsym : s(i₁, j₁) = s(i₂, j₂) := congrArg Subtype.val (@hf _ _ hcol')
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact absurd (lt_trans hi₁_lt hi₂_lt) (lt_irrefl _)
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have hab₁ : a₁ ≠ b₁ := (top_adj _ _).mp he₁
      have hab₂ : a₂ ≠ b₂ := (top_adj _ _).mp he₂
      have hget : c.get (f' a₁) (f' b₁) ((top_adj _ _).mpr (hf'_inj.ne hab₁)) =
          c.get (f' a₂) (f' b₂) ((top_adj _ _).mpr (hf'_inj.ne hab₂)) := hcol
      apply Subtype.ext
      dsimp only
      rcases lt_or_gt_of_ne hab₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne hab₂ with h₂ | h₂
      · exact key h₁ h₂ hget
      · rw [Sym2.eq_swap (a := a₂) (b := b₂)]
        rw [get_swap (f' a₂)] at hget
        exact key h₁ h₂ hget
      · rw [Sym2.eq_swap (a := a₁) (b := b₁)]
        rw [get_swap (f' a₁)] at hget
        exact key h₁ h₂ hget
      · rw [Sym2.eq_swap (a := a₁) (b := b₁), Sym2.eq_swap (a := a₂) (b := b₂)]
        rw [get_swap (f' a₁), get_swap (f' a₂)] at hget
        exact key h₁ h₂ hget
  obtain ⟨f, hf⟩ := aux v le_rfl
  exact ⟨⟨⟨f, fun {a b} hab ↦ (top_adj _ _).mpr (f.injective.ne hab.ne)⟩, f.injective⟩, hf⟩

/-- **Linear Upper Bound for BJR Proper Rainbow Saturation**: for every nonempty finite graph `H`
(`H ≠ ⊥`), there exists a constant `C : ℕ` such that `bjrProperRainbowSat n H ≤ C * n` for all
`n : ℕ`. Proved via the Kászonyi–Tuza theorem (`GraphSaturation.exists_familySat_le_mul`). -/
theorem exists_bjrProperRainbowSat_le_mul [Finite W] {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ∃ C : ℕ, ∀ n : ℕ, bjrProperRainbowSat n H ≤ C * n := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
    {F | ∀ c : F.2.EdgeLabeling ℕ, F.2.IsProperEdgeColoring c → c.HasRainbowCopy H}
  let v : ℕ := Fintype.card W
  have hF_nonempty : ℱ.Nonempty := by
    refine ⟨⟨v ^ 3 + v, ⊤⟩, fun c hc ↦ ?_⟩
    obtain ⟨f, hf⟩ := exists_rainbow_clique_of_isProperEdgeColoring (v ^ 3 + v) le_rfl c hc
    let φ : W ≃ Fin v := Fintype.equivFin W
    let emb : H.Copy (⊤ : SimpleGraph (Fin v)) :=
      ⟨⟨φ, fun hab ↦ (top_adj _ _).mpr (φ.injective.ne (H.ne_of_adj hab))⟩, φ.injective⟩
    exact ⟨f.comp emb, Copy.isRainbow_comp_iff.mpr (fun _ _ h ↦ emb.mapEdgeSet.injective (hf h))⟩
  have hF_pos : ∀ F ∈ ℱ, F.2 ≠ ⊥ := by
    rintro ⟨m, G₀⟩ hF hbot
    dsimp at hbot
    subst hbot
    have hcopy := hF (fun e ↦ False.elim (by simpa using e.2)) (isProperEdgeColoring_bot _)
    obtain ⟨f, _⟩ := hcopy
    obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hH
    induction e using Sym2.ind with | _ x y =>
    exact f.toHom.map_adj he
  obtain ⟨C, hC⟩ := exists_familySat_le_mul ℱ hF_nonempty hF_pos
  refine ⟨C, fun n ↦ ?_⟩
  obtain ⟨G, hGsat, hGcard⟩ := exists_isFamilySaturated_ncard_edgeSet_eq
    (familySatSet_nonempty_of_forall_ne_bot n hF_pos)
  have hG_BJR : IsBJRProperlyRainbowSaturated H G := by
    refine ⟨?_, fun u v hne hnadj c' hc' ↦ ?_⟩
    · by_contra hno
      push Not at hno
      have hmem : (⟨n, G⟩ : Σ m, SimpleGraph (Fin m)) ∈ ℱ := fun c hc ↦ hno c hc
      exact hGsat.familyFree ⟨n, G⟩ hmem (IsContained.refl G)
    · have hnotfree := hGsat.not_familyFree_sup_edge hne hnadj
      simp only [familyFree_iff, not_forall, not_not] at hnotfree
      obtain ⟨F, hFmem, ⟨g⟩⟩ := hnotfree
      have hcopy := hFmem (c'.pullback g.toHom) (hc'.pullback_of_injective g.toHom g.injective)
      exact hcopy.of_pullback g
  calc bjrProperRainbowSat n H ≤ G.edgeSet.ncard := bjrProperRainbowSat_le_of_isBJR hG_BJR
    _ = familySat n ℱ := hGcard
    _ ≤ C * n := hC n

/-- Asymptotic form of `exists_bjrProperRainbowSat_le_mul`: `bjrProperRainbowSat n H = O(n)` as
`n → ∞` for every nonempty finite graph `H ≠ ⊥`. -/
theorem isBigO_bjrProperRainbowSat [Finite W] {H : SimpleGraph W} (hH : H ≠ ⊥) :
    (fun n : ℕ ↦ (bjrProperRainbowSat n H : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_bjrProperRainbowSat_le_mul hH
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hC n

end BJRProperRainbowSat

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Every edgeless graph on a type with at least `2` elements is `K₂`-rainbow saturated. -/
theorem isRainbowSaturated_completeGraph_two_bot {V κ : Type*} (h2 : Nonempty (Fin 2 ↪ V))
    (c : (⊥ : SimpleGraph V).EdgeLabeling κ) :
    IsRainbowSaturated (⊤ : SimpleGraph (Fin 2)) ⊥ c :=
  isRainbowSaturated_bot_of_ncard_edgeSet_eq_one (by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    decide) h2 c

/-- For every `n : ℕ`, `rainbowSat n K₂ = 0`. -/
theorem rainbowSat_completeGraph_two (n : ℕ) :
    rainbowSat n (⊤ : SimpleGraph (Fin 2)) = 0 := by
  by_cases hn : 2 ≤ n
  · have hEmb : Nonempty (Fin 2 ↪ Fin n) := ⟨Fin.castLEEmb hn⟩
    have hsat := isRainbowSaturated_completeGraph_two_bot hEmb
      (fun e ↦ False.elim (by simpa using e.2) : (⊥ : SimpleGraph (Fin n)).EdgeLabeling ℕ)
    have hle := rainbowSat_le_of_isRainbowSaturated hsat
    rw [edgeSet_bot, Set.ncard_empty] at hle
    exact Nat.eq_zero_of_le_zero hle
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;> simp

/-- Monochromatic `⊤` on `V` is `K₃`-rainbow saturated (since `K₃` has three edges). -/
theorem isRainbowSaturated_completeGraph_three_top_mono {V κ : Type*} (k₀ : κ) :
    IsRainbowSaturated (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph V) (fun _ ↦ k₀) :=
  isRainbowSaturated_top_const (by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    decide) k₀

private lemma exists_mapEdgeSet_eq_of_copy_fin_three {G : SimpleGraph (Fin 3)}
    (f : (⊤ : SimpleGraph (Fin 3)).Copy G) {e : Sym2 (Fin 3)} (he : e ∈ G.edgeSet) :
    ∃ e' : (⊤ : SimpleGraph (Fin 3)).edgeSet, f.mapEdgeSet e' = ⟨e, he⟩ := by
  induction e using Sym2.ind with | _ a b =>
  have hsurj : Function.Surjective f := Finite.surjective_of_injective f.injective
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  have hab : a' ≠ b' := fun h ↦ G.loopless.irrefl (f a') (h ▸ he)
  refine ⟨⟨s(a', b'), (top_adj a' b').mpr hab⟩, Subtype.ext ?_⟩
  simp [Copy.mapEdgeSet]

private lemma not_isRainbowSaturated_completeGraph_three_of_edgeSet_nonempty
    {κ : Type*} {G : SimpleGraph (Fin 3)} (c : G.EdgeLabeling κ)
    (hne_top : G ≠ ⊤) (hedge : G.edgeSet.Nonempty) :
    ¬ IsRainbowSaturated (⊤ : SimpleGraph (Fin 3)) G c := by
  intro hsat
  obtain ⟨e₀, he₀⟩ := hedge
  have hmiss : ∃ u v : Fin 3, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hall
    push Not at hall
    apply hne_top
    ext u v
    exact ⟨fun h ↦ h.ne, fun h ↦ hall u v h⟩
  obtain ⟨u, v, hne, hnadj⟩ := hmiss
  let k : κ := c ⟨e₀, he₀⟩
  obtain ⟨f, hf⟩ := hsat.hasRainbowCopy_extendEdge hne hnadj k
  have he₀' : e₀ ∈ (G ⊔ SimpleGraph.edge u v).edgeSet := edgeSet_mono le_sup_left he₀
  have huv_mem : s(u, v) ∈ (G ⊔ SimpleGraph.edge u v).edgeSet :=
    EdgeLabeling.adj_sup_edge_self hne
  obtain ⟨e₁', he₁'⟩ := exists_mapEdgeSet_eq_of_copy_fin_three f he₀'
  obtain ⟨e₂', he₂'⟩ := exists_mapEdgeSet_eq_of_copy_fin_three f huv_mem
  have hne_sym : e₀ ≠ s(u, v) := fun h ↦ hnadj (by simpa [h] using he₀)
  have hne_e : e₁' ≠ e₂' := fun h ↦ hne_sym (by
    have := congrArg (fun x ↦ (f.mapEdgeSet x).1) h
    rw [he₁', he₂'] at this
    exact this)
  have hcol : (c.extendEdge hne hnadj k).pullback f.toHom e₁' =
      (c.extendEdge hne hnadj k).pullback f.toHom e₂' := by
    change (c.extendEdge hne hnadj k) (f.mapEdgeSet e₁') =
      (c.extendEdge hne hnadj k) (f.mapEdgeSet e₂')
    rw [he₁', he₂', EdgeLabeling.extendEdge_of_mem _ _ _ _ he₀,
      EdgeLabeling.extendEdge_self_left]
  exact hne_e (hf hcol)

/-- Negative witness: the edgeless graph on `Fin 3` is not `K₃`-rainbow saturated. -/
theorem not_isRainbowSaturated_completeGraph_three_bot :
    ¬ IsRainbowSaturated (⊤ : SimpleGraph (Fin 3)) (⊥ : SimpleGraph (Fin 3))
      (fun e ↦ False.elim (by simpa using e.2) : (⊥ : SimpleGraph (Fin 3)).EdgeLabeling ℕ) := by
  intro hsat
  obtain ⟨f, _⟩ := hsat.hasRainbowCopy_extendEdge (by decide : (0 : Fin 3) ≠ 1) (by simp) (0 : ℕ)
  classical
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet ≤
      Fintype.card ((⊥ : SimpleGraph (Fin 3)) ⊔ SimpleGraph.edge (0 : Fin 3) 1).edgeSet :=
    Fintype.card_le_of_embedding f.mapEdgeSet
  have htop : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
    rw [← Set.toFinset_card]
    simpa [edgeFinset] using (by decide : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3)
  have hbot :
      Fintype.card ((⊥ : SimpleGraph (Fin 3)) ⊔ SimpleGraph.edge (0 : Fin 3) 1).edgeSet = 1 := by
    have hsup := (⊥ : SimpleGraph (Fin 3)).card_edgeFinset_sup_edge
      (by simp : ¬ (⊥ : SimpleGraph (Fin 3)).Adj 0 1) (by decide : (0 : Fin 3) ≠ 1)
    rw [← Set.toFinset_card]
    simpa [edgeFinset, edgeFinset_bot] using hsup
  omega

/-- Negative witness: for any edge coloring, `starGraph (0 : Fin 3)` is not `K₃`-rainbow
saturated (adding `{1, 2}` in the color of `{0, 1}` yields no rainbow triangle). -/
theorem not_isRainbowSaturated_completeGraph_three_starGraph {κ : Type*}
    (c : (starGraph (0 : Fin 3)).EdgeLabeling κ) :
    ¬ IsRainbowSaturated (⊤ : SimpleGraph (Fin 3)) (starGraph (0 : Fin 3)) c := by
  refine not_isRainbowSaturated_completeGraph_three_of_edgeSet_nonempty c ?_ ?_
  · intro htop
    have hadj : (starGraph (0 : Fin 3)).Adj 1 2 :=
      htop ▸ (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
    simp [starGraph_adj] at hadj
  · exact ⟨s(0, 1), starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1)⟩

/-- Exact witness value: `rainbowSat 3 K₃ = 3`. -/
theorem rainbowSat_three_completeGraph_three :
    rainbowSat 3 (⊤ : SimpleGraph (Fin 3)) = 3 := by
  classical
  have hK3_ne_bot : (⊤ : SimpleGraph (Fin 3)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  have hupper : rainbowSat 3 (⊤ : SimpleGraph (Fin 3)) ≤ 3 := by
    have hle := rainbowSat_le_of_isRainbowSaturated
      (isRainbowSaturated_completeGraph_three_top_mono (V := Fin 3) (0 : ℕ))
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin] at hle
    exact hle
  have hlower : 3 ≤ rainbowSat 3 (⊤ : SimpleGraph (Fin 3)) := by
    refine le_rainbowSat_of_forall_isRainbowSaturated
      (rainbowSatSet_nonempty_of_ne_bot 3 hK3_ne_bot) fun G c hsat ↦ ?_
    by_contra hlt
    push Not at hlt
    have hne_top : G ≠ ⊤ := by
      intro htop
      rw [htop, ← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin] at hlt
      norm_num at hlt
    by_cases hedge : G.edgeSet.Nonempty
    · exact not_isRainbowSaturated_completeGraph_three_of_edgeSet_nonempty c hne_top hedge hsat
    · rw [Set.not_nonempty_iff_eq_empty, edgeSet_eq_empty] at hedge
      subst hedge
      have hc_eq : c = fun e ↦ False.elim (by simpa using e.2) :=
        funext fun e ↦ False.elim (by simpa using e.2)
      rw [hc_eq] at hsat
      exact not_isRainbowSaturated_completeGraph_three_bot hsat
  omega

end Witnesses

end SimpleGraph
