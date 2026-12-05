module

public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin

/-!
# Star Colorings and Compressed Symmetric Matrix Recovery

Reusable theory of distance-$2$ vertex colorings, star colorings, the star chromatic number
$\chi_{\mathrm{s}}(G) \in \mathbb{N}_\infty$, block-stencil fiber lifts, exact star colorings of
fundamental graph families, and Gebremedhin–Manne–Pothen compressed symmetric matrix recovery via
binary color-seed matrix-vector products on canonical `SimpleGraph` and `Matrix` carriers.

## Main declarations

- **Core coloring predicates & star chromatic number**:
  `SimpleGraph.IsProperColoring` (re-exported via `DegenerateMixing`),
  `SimpleGraph.IsDistanceTwoColoring`, `SimpleGraph.IsStarColoring`,
  `SimpleGraph.StarColorable`, `SimpleGraph.starChromaticNumber`,
  `SimpleGraph.starChromaticNumber_eq_top_iff`, `SimpleGraph.starChromaticNumber_le_iff`.
- **Characterizations**:
  `SimpleGraph.IsStarColoring.three_le_card`,
  `SimpleGraph.isStarColoring_iff_card_ge_three`,
  `SimpleGraph.isStarColoring_iff_edge_unique_color`.
- **Hierarchy, functoriality & block-stencil lifts**:
  `SimpleGraph.isDistanceTwoColoring_of_injective`,
  `SimpleGraph.IsDistanceTwoColoring.isStarColoring`, `SimpleGraph.IsStarColoring.isProperColoring`,
  `SimpleGraph.IsStarColoring.mono`, `SimpleGraph.Iso.isStarColoring_iff`,
  `SimpleGraph.Iso.starColorable_iff`, `SimpleGraph.Iso.starChromaticNumber_eq`,
  `SimpleGraph.chromaticNumber_le_starChromaticNumber`, `SimpleGraph.IsStarColoring.prodMap_id`.
- **Graph families**:
  `SimpleGraph.isStarColoring_bot`, `SimpleGraph.isStarColoring_top_iff_injective`,
  `SimpleGraph.starChromaticNumber_top`,
  `SimpleGraph.isStarColoring_starGraph_iff_isProperColoring`,
  `SimpleGraph.starChromaticNumber_starGraph`, `SimpleGraph.pathGraphModThreeColoring`,
  `SimpleGraph.isDistanceTwoColoring_pathGraph_mod_three`,
  `SimpleGraph.isStarColoring_pathGraph_mod_three`, `SimpleGraph.starColorable_pathGraph_three`,
  `SimpleGraph.not_starColorable_pathGraph_two_of_four_le`,
  `SimpleGraph.starChromaticNumber_pathGraph_four`.
- **Compressed symmetric matrix recovery & sharpness**:
  `SimpleGraph.IsSupportedOn`, `SimpleGraph.colorSeedVec`,
  `SimpleGraph.mulVec_colorSeedVec_diag`,
  `SimpleGraph.mulVec_colorSeedVec_of_unique_color_neighbor`,
  `SimpleGraph.mulVec_colorSeedVec_edge_or`, `SimpleGraph.reconstructSymmMatrix`,
  `SimpleGraph.reconstructSymmMatrix_mulVec_colorSeedVec`,
  `SimpleGraph.eq_of_isStarColoring_mulVec_colorSeedVec`, plus non-degenerate recovery and
  sharpness separations on $P_4$, $K_{1, 2}$, and $C_4$.
-/

@[expose] public section

open scoped Finset Matrix

namespace SimpleGraph

/-! ### 1. Distance-Two Colorings, Star Colorings, and Equivalent Characterizations -/

section CoreDefs

variable {V W C : Type*}

/-- A *distance-$2$ coloring* of `G` is a proper coloring in which any two distinct vertices sharing
a common neighbor receive distinct colors. -/
def IsDistanceTwoColoring (G : SimpleGraph V) (c : V → C) : Prop :=
  G.IsProperColoring c ∧ ∀ ⦃u v w : V⦄, u ≠ w → G.Adj u v → G.Adj v w → c u ≠ c w

theorem isDistanceTwoColoring_def (G : SimpleGraph V) (c : V → C) :
    G.IsDistanceTwoColoring c =
      (G.IsProperColoring c ∧ ∀ ⦃u v w : V⦄, u ≠ w → G.Adj u v → G.Adj v w → c u ≠ c w) := rfl

@[simp, grind =] theorem isDistanceTwoColoring_iff {G : SimpleGraph V} {c : V → C} :
    G.IsDistanceTwoColoring c ↔
      G.IsProperColoring c ∧ ∀ ⦃u v w : V⦄, u ≠ w → G.Adj u v → G.Adj v w → c u ≠ c w := Iff.rfl

/-- Every distance-$2$ coloring is a proper coloring. -/
theorem IsDistanceTwoColoring.isProperColoring {G : SimpleGraph V} {c : V → C}
    (hc : G.IsDistanceTwoColoring c) : G.IsProperColoring c := hc.1

/-- Distinct vertices with a common neighbor receive distinct colors under a distance-$2$
coloring. -/
theorem IsDistanceTwoColoring.ne_of_adj_adj {G : SimpleGraph V} {c : V → C}
    (hc : G.IsDistanceTwoColoring c) {u v w : V} (huw : u ≠ w) (huv : G.Adj u v)
    (hvw : G.Adj v w) : c u ≠ c w := hc.2 huw huv hvw

/-- A *star coloring* of `G` is a proper coloring with no bicolored $4$-vertex path (equivalently,
every two color classes induce a star forest). -/
def IsStarColoring (G : SimpleGraph V) (c : V → C) : Prop :=
  G.IsProperColoring c ∧
    ∀ ⦃u v w x : V⦄, u ≠ w → v ≠ x → G.Adj u v → G.Adj v w → G.Adj w x →
      ¬ (c u = c w ∧ c v = c x)

theorem isStarColoring_def (G : SimpleGraph V) (c : V → C) :
    G.IsStarColoring c =
      (G.IsProperColoring c ∧
        ∀ ⦃u v w x : V⦄, u ≠ w → v ≠ x → G.Adj u v → G.Adj v w → G.Adj w x →
          ¬ (c u = c w ∧ c v = c x)) := rfl

@[simp, grind =] theorem isStarColoring_iff {G : SimpleGraph V} {c : V → C} :
    G.IsStarColoring c ↔
      G.IsProperColoring c ∧
        ∀ ⦃u v w x : V⦄, u ≠ w → v ≠ x → G.Adj u v → G.Adj v w → G.Adj w x →
          ¬ (c u = c w ∧ c v = c x) := Iff.rfl

/-- Every star coloring is a proper coloring. -/
theorem IsStarColoring.isProperColoring {G : SimpleGraph V} {c : V → C}
    (hc : G.IsStarColoring c) : G.IsProperColoring c := hc.1

/-- A star coloring forbids alternating two-colorings along any $3$-edge walk with distinct
alternate vertices. -/
theorem IsStarColoring.not_and_eq_of_path4 {G : SimpleGraph V} {c : V → C}
    (hc : G.IsStarColoring c) {u v w x : V} (huw : u ≠ w) (hvx : v ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) :
    ¬ (c u = c w ∧ c v = c x) := hc.2 huw hvx huv hvw hwx

/-- A simple graph `G` is *star `n`-colorable* if it admits a star coloring with palette `Fin n`. -/
def StarColorable (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, G.IsStarColoring c

theorem starColorable_def (G : SimpleGraph V) (n : ℕ) :
    G.StarColorable n = ∃ c : V → Fin n, G.IsStarColoring c := rfl

@[simp, grind =] theorem starColorable_iff {G : SimpleGraph V} {n : ℕ} :
    G.StarColorable n ↔ ∃ c : V → Fin n, G.IsStarColoring c := Iff.rfl

/-- The *star chromatic number* $\chi_{\mathrm{s}}(G) \in \mathbb{N}_\infty$: the infimum of all
`n : ℕ` for which `G` is star `n`-colorable, taking the value `⊤` if no finite star coloring
exists. -/
noncomputable def starChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | G.StarColorable n}, (n : ℕ∞)

theorem starChromaticNumber_def (G : SimpleGraph V) :
    G.starChromaticNumber = ⨅ n ∈ {n : ℕ | G.StarColorable n}, (n : ℕ∞) := rfl

/-- Under a star coloring, every $3$-edge walk `u ~ v ~ w ~ x` with `u ≠ w` and `v ≠ x` uses at
least three distinct colors. -/
theorem IsStarColoring.three_le_card [DecidableEq C] {G : SimpleGraph V} {c : V → C}
    (hc : G.IsStarColoring c) {u v w x : V} (huw : u ≠ w) (hvx : v ≠ x)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwx : G.Adj w x) :
    3 ≤ ({c u, c v, c w, c x} : Finset C).card := by
  have hcuv : c u ≠ c v := hc.1 huv
  have hcvw : c v ≠ c w := hc.1 hvw
  have hcwx : c w ≠ c x := hc.1 hwx
  set S : Finset C := {c u, c v, c w, c x}
  have hsub : ({c u, c v} : Finset C) ⊆ S := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [S]
  by_contra hlt
  have hle : S.card ≤ 2 := by omega
  have heq : ({c u, c v} : Finset C) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rwa [Finset.card_pair hcuv])
  have hcw : c w ∈ ({c u, c v} : Finset C) := heq ▸ by simp [S]
  have hcx : c x ∈ ({c u, c v} : Finset C) := heq ▸ by simp [S]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcw hcx
  have hcuw : c u = c w := (hcw.resolve_right hcvw.symm).symm
  have hcvx : c v = c x := (hcx.resolve_left (hcuw ▸ hcwx.symm)).symm
  exact hc.2 huw hvx huv hvw hwx ⟨hcuw, hcvx⟩

/-- A vertex map `c` is a star coloring of `G` if and only if `c` is proper and every $4$-vertex
path on pairwise distinct vertices uses at least `3` distinct colors. -/
theorem isStarColoring_iff_card_ge_three [DecidableEq C] {G : SimpleGraph V} {c : V → C} :
    G.IsStarColoring c ↔
      G.IsProperColoring c ∧
        ∀ ⦃u v w x : V⦄, u ≠ v → u ≠ w → u ≠ x → v ≠ w → v ≠ x → w ≠ x →
          G.Adj u v → G.Adj v w → G.Adj w x → 3 ≤ ({c u, c v, c w, c x} : Finset C).card := by
  refine ⟨fun hc ↦ ⟨hc.1, fun u v w x _ huw _ _ hvx _ huv hvw hwx ↦
    hc.three_le_card huw hvx huv hvw hwx⟩, fun ⟨hprop, hcard⟩ ↦ ⟨hprop, ?_⟩⟩
  rintro u v w x huw hvx huv hvw hwx ⟨hcuw, hcvx⟩
  have hux : u ≠ x := fun h ↦ hprop (h ▸ hwx) hcuw.symm
  have hge := hcard huv.ne huw hux hvw.ne hvx hwx.ne huv hvw hwx
  have heq : ({c u, c v, c w, c x} : Finset C) = {c u, c v} := by
    ext y; simp only [Finset.mem_insert, Finset.mem_singleton, ← hcuw, ← hcvx]
    tauto
  have hle : ({c u, c v} : Finset C).card ≤ 2 := Finset.card_le_two
  rw [heq] at hge
  omega

/-- **Gebremedhin–Manne–Pothen hub-spoke characterization**: `c` is a star coloring of `G` if and
only if `c` is proper and on every edge `G.Adj i j`, either `j` is the unique neighbor of `i` of
color `c j` or `i` is the unique neighbor of `j` of color `c i`. -/
theorem isStarColoring_iff_edge_unique_color {G : SimpleGraph V} {c : V → C} :
    G.IsStarColoring c ↔
      G.IsProperColoring c ∧
        ∀ ⦃i j : V⦄, G.Adj i j →
          (∀ j', G.Adj i j' → c j' = c j → j' = j) ∨
            (∀ i', G.Adj j i' → c i' = c i → i' = i) := by
  refine ⟨fun hc ↦ ⟨hc.1, fun i j hij ↦ ?_⟩, fun ⟨hprop, hhub⟩ ↦ ⟨hprop, ?_⟩⟩
  · by_cases hleft : ∀ j', G.Adj i j' → c j' = c j → j' = j
    · exact Or.inl hleft
    · push Not at hleft
      obtain ⟨j', hij', hcj', hj'ne⟩ := hleft
      refine Or.inr fun i' hji' hci' ↦ by_contra fun hi'ne ↦ ?_
      exact hc.2 hj'ne (Ne.symm hi'ne) hij'.symm hij hji' ⟨hcj', hci'.symm⟩
  · rintro u v w x huw hvx huv hvw hwx ⟨hcuw, hcvx⟩
    rcases hhub hvw with hv_uniq | hw_uniq
    · exact huw (hv_uniq u huv.symm hcuw)
    · exact hvx (hw_uniq x hwx hcvx.symm).symm

end CoreDefs

/-! ### 2. Coloring Hierarchy, Functoriality, Chromatic Bounds, and Block-Stencil Lifts -/

section HierarchyAndFunctoriality

variable {V W C : Type*}

/-- Every injective vertex map is a distance-$2$ coloring. -/
theorem isDistanceTwoColoring_of_injective {G : SimpleGraph V} {c : V → C}
    (hc : Function.Injective c) : G.IsDistanceTwoColoring c :=
  ⟨fun _ _ huv h ↦ huv.ne (hc h), fun _ _ _ huw _ _ h ↦ huw (hc h)⟩

/-- Every distance-$2$ coloring is a star coloring. -/
theorem IsDistanceTwoColoring.isStarColoring {G : SimpleGraph V} {c : V → C}
    (hc : G.IsDistanceTwoColoring c) : G.IsStarColoring c :=
  ⟨hc.1, fun _ _ _ _ huw _ huv hvw _ h ↦ hc.2 huw huv hvw h.1⟩

/-- Every injective vertex map is a star coloring. -/
theorem isStarColoring_of_injective {G : SimpleGraph V} {c : V → C}
    (hc : Function.Injective c) : G.IsStarColoring c :=
  (isDistanceTwoColoring_of_injective hc).isStarColoring

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsDistanceTwoColoring`. -/
theorem IsDistanceTwoColoring.mono {G G' : SimpleGraph V} {c : V → C}
    (hc : G.IsDistanceTwoColoring c) (hle : G' ≤ G) : G'.IsDistanceTwoColoring c :=
  ⟨hc.1.mono_graph hle, fun _ _ _ huw huv hvw ↦ hc.2 huw (hle huv) (hle hvw)⟩

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsStarColoring`. -/
theorem IsStarColoring.mono {G G' : SimpleGraph V} {c : V → C}
    (hc : G.IsStarColoring c) (hle : G' ≤ G) : G'.IsStarColoring c :=
  ⟨hc.1.mono_graph hle, fun _ _ _ _ huw hvx huv hvw hwx ↦
    hc.2 huw hvx (hle huv) (hle hvw) (hle hwx)⟩

/-- Enlarging the palette preserves `SimpleGraph.StarColorable`. -/
theorem StarColorable.mono_colors {G : SimpleGraph V} {m n : ℕ}
    (hm : G.StarColorable m) (hmn : m ≤ n) : G.StarColorable n := by
  obtain ⟨c, hc⟩ := hm
  refine ⟨Fin.castLE hmn ∘ c, fun _ _ huv h ↦ hc.1 huv (Fin.castLE_injective hmn h), ?_⟩
  rintro u v w x huw hvx huv hvw hwx ⟨h₁, h₂⟩
  exact hc.2 huw hvx huv hvw hwx ⟨Fin.castLE_injective hmn h₁, Fin.castLE_injective hmn h₂⟩

/-- Passing to a spanning subgraph preserves `SimpleGraph.StarColorable`. -/
theorem StarColorable.mono_graph {G G' : SimpleGraph V} {n : ℕ}
    (hc : G.StarColorable n) (hle : G' ≤ G) : G'.StarColorable n :=
  let ⟨c, hc⟩ := hc; ⟨c, hc.mono hle⟩

/-- Every star `n`-colorable graph is properly `n`-colorable. -/
theorem StarColorable.colorable {G : SimpleGraph V} {n : ℕ} (hc : G.StarColorable n) :
    G.Colorable n :=
  let ⟨_, hc⟩ := hc; ⟨hc.isProperColoring.toColoring⟩

/-- If `G` is star `n`-colorable, then `G.starChromaticNumber ≤ n`. -/
theorem StarColorable.starChromaticNumber_le {G : SimpleGraph V} {n : ℕ}
    (hc : G.StarColorable n) : G.starChromaticNumber ≤ n :=
  biInf_le _ hc

/-- `G.starChromaticNumber = ⊤` if and only if `G` admits no finite star coloring. -/
theorem starChromaticNumber_eq_top_iff {G : SimpleGraph V} :
    G.starChromaticNumber = ⊤ ↔ ¬ ∃ n, G.StarColorable n := by
  rw [starChromaticNumber_def, iInf_eq_top]; simp

/-- `G.starChromaticNumber ≠ ⊤` if and only if `G` is star `n`-colorable for some `n : ℕ`. -/
theorem starChromaticNumber_ne_top_iff {G : SimpleGraph V} :
    G.starChromaticNumber ≠ ⊤ ↔ ∃ n, G.StarColorable n := by
  rw [ne_eq, starChromaticNumber_eq_top_iff, not_not]

/-- Lower-bound characterization of `SimpleGraph.starChromaticNumber`. -/
theorem le_starChromaticNumber_iff {G : SimpleGraph V} {n : ℕ} :
    (n : ℕ∞) ≤ G.starChromaticNumber ↔ ∀ m, G.StarColorable m → n ≤ m := by
  simp [starChromaticNumber_def]

/-- For every `n : ℕ`, `G.starChromaticNumber ≤ n` if and only if `G` is star `n`-colorable. -/
theorem starChromaticNumber_le_iff {G : SimpleGraph V} {n : ℕ} :
    G.starChromaticNumber ≤ n ↔ G.StarColorable n := by
  refine ⟨fun hle ↦ ?_, StarColorable.starChromaticNumber_le⟩
  have hne : G.starChromaticNumber ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨m, hm⟩ := starChromaticNumber_ne_top_iff.mp hne
  have hmin : G.StarColorable (sInf {k : ℕ | G.StarColorable k}) :=
    Nat.sInf_mem (s := {k : ℕ | G.StarColorable k}) ⟨m, hm⟩
  have heq : G.starChromaticNumber = (sInf {k : ℕ | G.StarColorable k} : ℕ) := by
    rw [starChromaticNumber_def, ← ENat.natCast_sInf ⟨m, hm⟩]
  rw [heq, Nat.cast_le] at hle
  exact hmin.mono_colors hle

/-- Monotonicity of `SimpleGraph.starChromaticNumber` under spanning subgraphs. -/
theorem starChromaticNumber_mono {G G' : SimpleGraph V} (hle : G' ≤ G) :
    G'.starChromaticNumber ≤ G.starChromaticNumber :=
  biInf_mono fun _ hn ↦ hn.mono_graph hle

/-- Every finite simple graph on `V` is star `Fintype.card V`-colorable. -/
theorem starColorable_card [Fintype V] (G : SimpleGraph V) : G.StarColorable (Fintype.card V) :=
  ⟨Fintype.equivFin V, isStarColoring_of_injective (Fintype.equivFin V).injective⟩

/-- The star chromatic number of a finite simple graph never exceeds `Fintype.card V`. -/
theorem starChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.starChromaticNumber ≤ Fintype.card V :=
  (G.starColorable_card).starChromaticNumber_le

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDistanceTwoColoring`. -/
theorem Iso.isDistanceTwoColoring_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W → C) : G.IsDistanceTwoColoring (c ∘ e) ↔ H.IsDistanceTwoColoring c := by
  refine ⟨fun hc ↦ ⟨fun u v huv ↦ by simpa using hc.1 (e.symm.map_adj_iff.mpr huv),
    fun u v w huw huv hvw ↦ by
      simpa using hc.2 (e.symm.injective.ne huw)
        (e.symm.map_adj_iff.mpr huv) (e.symm.map_adj_iff.mpr hvw)⟩,
    fun hc ↦ ⟨fun _ _ huv ↦ hc.1 (e.map_adj_iff.mpr huv),
      fun _ _ _ huw huv hvw ↦ hc.2 (e.injective.ne huw)
        (e.map_adj_iff.mpr huv) (e.map_adj_iff.mpr hvw)⟩⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsStarColoring`. -/
theorem Iso.isStarColoring_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W → C) : G.IsStarColoring (c ∘ e) ↔ H.IsStarColoring c := by
  refine ⟨fun hc ↦ ⟨fun u v huv ↦ by simpa using hc.1 (e.symm.map_adj_iff.mpr huv),
    fun u v w x huw hvx huv hvw hwx ↦ by
      simpa using hc.2 (e.symm.injective.ne huw) (e.symm.injective.ne hvx)
        (e.symm.map_adj_iff.mpr huv) (e.symm.map_adj_iff.mpr hvw) (e.symm.map_adj_iff.mpr hwx)⟩,
    fun hc ↦ ⟨fun _ _ huv ↦ hc.1 (e.map_adj_iff.mpr huv),
      fun _ _ _ _ huw hvx huv hvw hwx ↦ hc.2 (e.injective.ne huw) (e.injective.ne hvx)
        (e.map_adj_iff.mpr huv) (e.map_adj_iff.mpr hvw) (e.map_adj_iff.mpr hwx)⟩⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.StarColorable`. -/
theorem Iso.starColorable_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} : G.StarColorable n ↔ H.StarColorable n := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (e.isStarColoring_iff (c ∘ e.symm)).mp ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, (e.isStarColoring_iff c).mpr hc⟩⟩
  convert hc using 1; ext v; simp

/-- Graph isomorphisms preserve `SimpleGraph.starChromaticNumber`. -/
theorem Iso.starChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.starChromaticNumber = H.starChromaticNumber := by
  simp_rw [starChromaticNumber_def, Set.mem_ofPred_eq, e.starColorable_iff]

/-- The ordinary chromatic number never exceeds the star chromatic number. -/
theorem chromaticNumber_le_starChromaticNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.starChromaticNumber :=
  biInf_mono fun _ hn ↦ hn.colorable

/-- **Block-stencil fiber lift**: if `c` is a star coloring of `G` and every edge of a simple graph
`H` on `V × B` either lies within a single `V`-fiber (`p.1 = q.1`) or projects to an edge of `G`,
then `p ↦ (c p.1, p.2)` is a star coloring of `H`. -/
theorem IsStarColoring.prodMap_id {B : Type*} {G : SimpleGraph V} {c : V → C}
    {H : SimpleGraph (V × B)} (hc : G.IsStarColoring c)
    (hH : ∀ ⦃p q : V × B⦄, H.Adj p q → p.1 = q.1 ∨ G.Adj p.1 q.1) :
    H.IsStarColoring (fun p ↦ (c p.1, p.2)) := by
  refine ⟨fun p q hpq heq ↦ ?_, fun p₁ p₂ p₃ p₄ hp13 hp24 h12 h23 h34 ⟨heq13, heq24⟩ ↦ ?_⟩
  · injection heq with hc1 hb
    rcases hH hpq with hv | hadj
    · exact hpq.ne (Prod.ext hv hb)
    · exact hc.1 hadj hc1
  · injection heq13 with hc13 hb13
    injection heq24 with hc24 hb24
    have hv13 : p₁.1 ≠ p₃.1 := fun hv ↦ hp13 (Prod.ext hv hb13)
    have hv24 : p₂.1 ≠ p₄.1 := fun hv ↦ hp24 (Prod.ext hv hb24)
    have hc12 : c p₁.1 ≠ c p₂.1 := fun h12c ↦ by
      have hv12 : p₁.1 = p₂.1 := (hH h12).resolve_right fun hadj ↦ hc.1 hadj h12c
      have hv23 : p₂.1 = p₃.1 :=
        (hH h23).resolve_right fun hadj ↦ hc.1 hadj (h12c.symm.trans hc13)
      exact hv13 (hv12.trans hv23)
    have hadj12 : G.Adj p₁.1 p₂.1 := (hH h12).resolve_left fun hv ↦ hc12 (congrArg c hv)
    have hadj23 : G.Adj p₂.1 p₃.1 :=
      (hH h23).resolve_left fun hv ↦ hc12 (hc13.trans (congrArg c hv.symm))
    have hadj34 : G.Adj p₃.1 p₄.1 :=
      (hH h34).resolve_left fun hv ↦ hc12 (hc13.trans ((congrArg c hv).trans hc24.symm))
    exact hc.2 hv13 hv24 hadj12 hadj23 hadj34 ⟨hc13, hc24⟩

end HierarchyAndFunctoriality

/-! ### 3. Exact Star Colorings of Fundamental Graph Families -/

section GraphFamilies

variable {V C : Type*}

/-- Every map is a distance-$2$ coloring of the edgeless graph `⊥`. -/
theorem isDistanceTwoColoring_bot (c : V → C) : (⊥ : SimpleGraph V).IsDistanceTwoColoring c :=
  ⟨isProperColoring_bot c, fun _ _ _ _ h ↦ h.elim⟩

/-- Every map is a star coloring of the edgeless graph `⊥`. -/
theorem isStarColoring_bot (c : V → C) : (⊥ : SimpleGraph V).IsStarColoring c :=
  (isDistanceTwoColoring_bot c).isStarColoring

/-- A vertex map is a distance-$2$ coloring of the complete graph `⊤` if and only if it is
injective. -/
theorem isDistanceTwoColoring_top_iff_injective {c : V → C} :
    (⊤ : SimpleGraph V).IsDistanceTwoColoring c ↔ Function.Injective c :=
  ⟨fun hc _ _ h ↦ by_contra fun hne ↦ hc.1 hne h, isDistanceTwoColoring_of_injective⟩

/-- A vertex map is a star coloring of the complete graph `⊤` if and only if it is injective. -/
theorem isStarColoring_top_iff_injective {c : V → C} :
    (⊤ : SimpleGraph V).IsStarColoring c ↔ Function.Injective c :=
  ⟨fun hc _ _ h ↦ by_contra fun hne ↦ hc.1 hne h, isStarColoring_of_injective⟩

/-- The star chromatic number of the complete graph on a finite type `V` equals `Fintype.card V`. -/
theorem starChromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).starChromaticNumber = Fintype.card V := by
  refine le_antisymm (starChromaticNumber_le_card ⊤) (le_starChromaticNumber_iff.mpr fun m hm ↦ ?_)
  obtain ⟨c, hc⟩ := hm
  simpa using Fintype.card_le_of_injective c (isStarColoring_top_iff_injective.mp hc)

/-- Every proper coloring of a star graph `starGraph r` is a star coloring. -/
theorem IsProperColoring.isStarColoring_starGraph {r : V} {c : V → C}
    (hc : (starGraph r).IsProperColoring c) : (starGraph r).IsStarColoring c := by
  refine ⟨hc, fun u v w x huw hvx huv hvw hwx _ ↦ ?_⟩
  rw [starGraph_adj] at huv hvw hwx
  by_cases hvr : v = r
  · have hwr : w ≠ r := hvr ▸ hvw.1.symm
    have hxr : x = r := hwx.2.resolve_left hwr
    exact hvx (hvr.trans hxr.symm)
  · have hur : u = r := huv.2.resolve_right hvr
    have hwr : w = r := hvw.2.resolve_left hvr
    exact huw (hur.trans hwr.symm)

/-- On `starGraph r`, star colorings coincide with proper colorings. -/
theorem isStarColoring_starGraph_iff_isProperColoring {r : V} {c : V → C} :
    (starGraph r).IsStarColoring c ↔ (starGraph r).IsProperColoring c :=
  ⟨IsStarColoring.isProperColoring, IsProperColoring.isStarColoring_starGraph⟩

/-- Every star graph `starGraph r` is star `2`-colorable. -/
theorem starColorable_starGraph_two (r : V) : (starGraph r).StarColorable 2 := by
  classical
  refine ⟨fun v ↦ if v = r then 0 else 1, IsProperColoring.isStarColoring_starGraph ?_⟩
  intro u v huv
  rw [starGraph_adj] at huv
  rcases huv.2 with rfl | rfl
  · simp [huv.1.symm]
  · simp [huv.1]

/-- For any nontrivial vertex type `V`, `starGraph r` has star chromatic number `2`. -/
theorem starChromaticNumber_starGraph [Nontrivial V] (r : V) :
    (starGraph r).starChromaticNumber = 2 := by
  refine le_antisymm (starColorable_starGraph_two r).starChromaticNumber_le
    (le_iInf₂ fun m ⟨c, hc⟩ ↦ ?_)
  obtain ⟨v, hvr⟩ := exists_ne r
  have hadj : (starGraph r).Adj r v := starGraph_center_adj hvr.symm
  have hval : (c r).1 ≠ (c v).1 := fun h ↦ hc.1 hadj (Fin.ext h)
  have hr := (c r).isLt; have hv := (c v).isLt
  have hm : 2 ≤ m := by omega
  exact_mod_cast hm

/-- The periodic residue-modulo-`3` coloring `i ↦ i mod 3` of `pathGraph n`. -/
def pathGraphModThreeColoring (n : ℕ) (i : Fin n) : Fin 3 :=
  ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩

theorem pathGraphModThreeColoring_def (n : ℕ) (i : Fin n) :
    pathGraphModThreeColoring n i = ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩ := rfl

@[simp, grind =] theorem val_pathGraphModThreeColoring (n : ℕ) (i : Fin n) :
    (pathGraphModThreeColoring n i).1 = i.1 % 3 := rfl

/-- For every `n : ℕ`, `i ↦ i mod 3` is a distance-$2$ coloring of `pathGraph n`. -/
theorem isDistanceTwoColoring_pathGraph_mod_three (n : ℕ) :
    (pathGraph n).IsDistanceTwoColoring (pathGraphModThreeColoring n) := by
  refine ⟨fun u v huv heq ↦ ?_, fun u v w huw huv hvw heq ↦ ?_⟩
  · rw [pathGraph_adj] at huv
    have hval := congrArg Fin.val heq
    simp only [val_pathGraphModThreeColoring] at hval; omega
  · rw [pathGraph_adj] at huv hvw
    have hne : u.1 ≠ w.1 := fun h ↦ huw (Fin.ext h)
    have hval := congrArg Fin.val heq
    simp only [val_pathGraphModThreeColoring] at hval; omega

/-- For every `n : ℕ`, `i ↦ i mod 3` is a star coloring of `pathGraph n`. -/
theorem isStarColoring_pathGraph_mod_three (n : ℕ) :
    (pathGraph n).IsStarColoring (pathGraphModThreeColoring n) :=
  (isDistanceTwoColoring_pathGraph_mod_three n).isStarColoring

/-- Every path graph `pathGraph n` is star `3`-colorable. -/
theorem starColorable_pathGraph_three (n : ℕ) : (pathGraph n).StarColorable 3 :=
  ⟨pathGraphModThreeColoring n, isStarColoring_pathGraph_mod_three n⟩

/-- No path graph `pathGraph n` on `n ≥ 4` vertices is star `2`-colorable. -/
theorem not_starColorable_pathGraph_two_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ (pathGraph n).StarColorable 2 := by
  rintro ⟨c, hc⟩
  let u₀ : Fin n := ⟨0, by omega⟩; let u₁ : Fin n := ⟨1, by omega⟩
  let u₂ : Fin n := ⟨2, by omega⟩; let u₃ : Fin n := ⟨3, by omega⟩
  have h01 : (pathGraph n).Adj u₀ u₁ := by simp [pathGraph_adj, u₀, u₁]
  have h12 : (pathGraph n).Adj u₁ u₂ := by simp [pathGraph_adj, u₁, u₂]
  have h23 : (pathGraph n).Adj u₂ u₃ := by simp [pathGraph_adj, u₂, u₃]
  have hc01 : (c u₀).1 ≠ (c u₁).1 := fun h ↦ hc.1 h01 (Fin.ext h)
  have hc12 : (c u₁).1 ≠ (c u₂).1 := fun h ↦ hc.1 h12 (Fin.ext h)
  have hc23 : (c u₂).1 ≠ (c u₃).1 := fun h ↦ hc.1 h23 (Fin.ext h)
  have h0 := (c u₀).isLt; have h1 := (c u₁).isLt
  have h2 := (c u₂).isLt; have h3 := (c u₃).isLt
  have hu02 : u₀ ≠ u₂ := by intro h; exact absurd (congrArg Fin.val h) (by simp [u₀, u₂])
  have hu13 : u₁ ≠ u₃ := by intro h; exact absurd (congrArg Fin.val h) (by simp [u₁, u₃])
  exact hc.2 hu02 hu13 h01 h12 h23 ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- For every `n ≥ 4`, the path graph `pathGraph n` has star chromatic number `3`. -/
theorem starChromaticNumber_pathGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph n).starChromaticNumber = 3 := by
  refine le_antisymm (starColorable_pathGraph_three n).starChromaticNumber_le
    (le_iInf₂ fun m hm ↦ ?_)
  have hm3 : 3 ≤ m := by
    by_contra hlt
    exact not_starColorable_pathGraph_two_of_four_le hn (hm.mono_colors (by omega))
  exact_mod_cast hm3

/-- The $4$-vertex path graph $P_4$ has star chromatic number `3`. -/
theorem starChromaticNumber_pathGraph_four : (pathGraph 4).starChromaticNumber = 3 :=
  starChromaticNumber_pathGraph_of_four_le (le_refl 4)

end GraphFamilies

/-! ### 4. Gebremedhin–Manne–Pothen Compressed Symmetric Matrix Recovery -/

section MatrixSupport

variable {V R : Type*}

/-- A matrix `H : Matrix V V R` is *supported on* a simple graph `G` if every off-diagonal entry at
a non-edge of `G` vanishes. -/
def IsSupportedOn [Zero R] (G : SimpleGraph V) (H : Matrix V V R) : Prop :=
  ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → H i j = 0

theorem isSupportedOn_def [Zero R] (G : SimpleGraph V) (H : Matrix V V R) :
    G.IsSupportedOn H = ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → H i j = 0 := rfl

@[simp, grind =] theorem isSupportedOn_iff [Zero R] {G : SimpleGraph V} {H : Matrix V V R} :
    G.IsSupportedOn H ↔ ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → H i j = 0 := Iff.rfl

/-- The zero matrix is supported on every simple graph. -/
theorem IsSupportedOn.zero [Zero R] (G : SimpleGraph V) :
    G.IsSupportedOn (0 : Matrix V V R) := fun _ _ _ _ ↦ rfl

/-- Matrices supported on `G` are closed under addition. -/
theorem IsSupportedOn.add [AddZeroClass R] {G : SimpleGraph V} {H₁ H₂ : Matrix V V R}
    (h₁ : G.IsSupportedOn H₁) (h₂ : G.IsSupportedOn H₂) : G.IsSupportedOn (H₁ + H₂) :=
  fun _ _ hij hnadj ↦ by simp [h₁ hij hnadj, h₂ hij hnadj]

/-- Matrices supported on `G` are closed under negation. -/
theorem IsSupportedOn.neg [NegZeroClass R] {G : SimpleGraph V} {H : Matrix V V R}
    (h : G.IsSupportedOn H) : G.IsSupportedOn (-H) :=
  fun _ _ hij hnadj ↦ by simp [h hij hnadj]

/-- Matrices supported on `G` are closed under subtraction. -/
theorem IsSupportedOn.sub [SubNegZeroMonoid R] {G : SimpleGraph V} {H₁ H₂ : Matrix V V R}
    (h₁ : G.IsSupportedOn H₁) (h₂ : G.IsSupportedOn H₂) : G.IsSupportedOn (H₁ - H₂) :=
  fun _ _ hij hnadj ↦ by simp [h₁ hij hnadj, h₂ hij hnadj]

/-- Enlarging the graph preserves `SimpleGraph.IsSupportedOn`. -/
theorem IsSupportedOn.mono [Zero R] {G₁ G₂ : SimpleGraph V} {H : Matrix V V R}
    (hH : G₁.IsSupportedOn H) (hle : G₁ ≤ G₂) : G₂.IsSupportedOn H :=
  fun _ _ hij hnadj ↦ hH hij fun hadj ↦ hnadj (hle hadj)

/-- Every diagonal matrix is supported on every simple graph. -/
theorem isSupportedOn_diagonal [DecidableEq V] [Zero R] (G : SimpleGraph V) (d : V → R) :
    G.IsSupportedOn (Matrix.diagonal d) :=
  fun _ _ hij _ ↦ Matrix.diagonal_apply_ne _ hij

end MatrixSupport

section CompressedRecovery

variable {V C R : Type*}

/-- Binary indicator seed vector of color class `α` under `c : V → C`. -/
def colorSeedVec [Zero R] [One R] [DecidableEq C] (c : V → C) (α : C) : V → R :=
  fun j ↦ if c j = α then 1 else 0

theorem colorSeedVec_def [Zero R] [One R] [DecidableEq C] (c : V → C) (α : C) :
    colorSeedVec (R := R) c α = fun j ↦ if c j = α then 1 else 0 := rfl

@[simp, grind =] theorem colorSeedVec_apply [Zero R] [One R] [DecidableEq C]
    (c : V → C) (α : C) (j : V) :
    colorSeedVec (R := R) c α j = if c j = α then 1 else 0 := rfl

/-- **Diagonal read-off**: under any proper coloring `c` of `G` and any `G`-supported matrix `H`,
the `i`-th entry of `H *ᵥ colorSeedVec c (c i)` equals `H i i`. -/
theorem mulVec_colorSeedVec_diag [Fintype V] [DecidableEq C] [NonAssocSemiring R]
    {G : SimpleGraph V} {c : V → C} {H : Matrix V V R}
    (hc : G.IsProperColoring c) (hSupp : G.IsSupportedOn H) (i : V) :
    (H *ᵥ colorSeedVec c (c i)) i = H i i := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans
    (by simp)
  by_cases hik : G.Adj i k
  · simp [(hc hik).symm]
  · simp [hSupp hki.symm hik]

/-- **Directed spoke read-off**: if `c` is proper, `H` is supported on `G`, `G.Adj i j`, and `j` is
the unique neighbor of `i` of color `c j`, then `(H *ᵥ colorSeedVec c (c j)) i = H i j`. -/
theorem mulVec_colorSeedVec_of_unique_color_neighbor [Fintype V] [DecidableEq C]
    [NonAssocSemiring R] {G : SimpleGraph V} {c : V → C} {H : Matrix V V R} {i j : V}
    (hc : G.IsProperColoring c) (hSupp : G.IsSupportedOn H) (hij : G.Adj i j)
    (huniq : ∀ j', G.Adj i j' → c j' = c j → j' = j) :
    (H *ᵥ colorSeedVec c (c j)) i = H i j := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj ↦ (hj (Finset.mem_univ j)).elim)).trans
    (by simp)
  by_cases hki : k = i
  · subst hki; simp [hc hij]
  · by_cases hik : G.Adj i k
    · have hck : c k ≠ c j := fun heq ↦ hkj (huniq k hik heq)
      simp [hck]
    · simp [hSupp (Ne.symm hki) hik]

/-- **Symmetric edge read-off under star colorings**: for every symmetric `G`-supported matrix `H`
and every edge `G.Adj i j`, at least one of `(H *ᵥ colorSeedVec c (c j)) i` or
`(H *ᵥ colorSeedVec c (c i)) j` equals `H i j`. -/
theorem mulVec_colorSeedVec_edge_or [Fintype V] [DecidableEq C] [NonAssocSemiring R]
    {G : SimpleGraph V} {c : V → C} {H : Matrix V V R} {i j : V}
    (hc : G.IsStarColoring c) (hSymm : H.IsSymm) (hSupp : G.IsSupportedOn H) (hij : G.Adj i j) :
    (H *ᵥ colorSeedVec c (c j)) i = H i j ∨ (H *ᵥ colorSeedVec c (c i)) j = H i j := by
  rcases (isStarColoring_iff_edge_unique_color.mp hc).2 hij with h_ij | h_ji
  · exact Or.inl (mulVec_colorSeedVec_of_unique_color_neighbor hc.1 hSupp hij h_ij)
  · refine Or.inr ((mulVec_colorSeedVec_of_unique_color_neighbor hc.1 hSupp hij.symm h_ji).trans ?_)
    exact hSymm.apply i j

/-- Explicit direct hub-spoke reconstruction of a symmetric `G`-supported matrix from color-seed
product observations `y : C → V → R`. -/
def reconstructSymmMatrix [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) (y : C → V → R) : Matrix V V R :=
  Matrix.of fun i j ↦
    if i = j then y (c i) i
    else if G.Adj i j then
      if ∀ j' : V, G.Adj i j' → c j' = c j → j' = j then y (c j) i else y (c i) j
    else 0

theorem reconstructSymmMatrix_def [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) (y : C → V → R) :
    reconstructSymmMatrix G c y =
      Matrix.of fun i j ↦
        if i = j then y (c i) i
        else if G.Adj i j then
          if ∀ j' : V, G.Adj i j' → c j' = c j → j' = j then y (c j) i else y (c i) j
        else 0 := rfl

@[simp]
theorem reconstructSymmMatrix_apply_diag [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) (y : C → V → R) (i : V) :
    reconstructSymmMatrix G c y i i = y (c i) i := by
  simp [reconstructSymmMatrix]

theorem reconstructSymmMatrix_apply_of_not_adj [Fintype V] [DecidableEq V] [DecidableEq C]
    [Zero R] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) (y : C → V → R) {i j : V}
    (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    reconstructSymmMatrix G c y i j = 0 := by
  simp [reconstructSymmMatrix, hij, hnadj]

theorem reconstructSymmMatrix_apply_of_adj [Fintype V] [DecidableEq V] [DecidableEq C] [Zero R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) (y : C → V → R) {i j : V}
    (hij : G.Adj i j) :
    reconstructSymmMatrix G c y i j =
      if ∀ j' : V, G.Adj i j' → c j' = c j → j' = j then y (c j) i else y (c i) j := by
  simp [reconstructSymmMatrix, hij.ne, hij]

/-- **Gebremedhin–Manne–Pothen exact compressed recovery**: for any star coloring `c` of `G` and
any symmetric `G`-supported matrix `H`, `reconstructSymmMatrix` recovers `H` directly from the
color-seed matrix-vector products `α ↦ H *ᵥ colorSeedVec c α`. -/
theorem reconstructSymmMatrix_mulVec_colorSeedVec [Fintype V] [DecidableEq V] [DecidableEq C]
    [NonAssocSemiring R] {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → C}
    {H : Matrix V V R} (hc : G.IsStarColoring c) (hSymm : H.IsSymm) (hSupp : G.IsSupportedOn H) :
    reconstructSymmMatrix G c (fun α ↦ H *ᵥ colorSeedVec c α) = H := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [reconstructSymmMatrix_apply_diag, mulVec_colorSeedVec_diag hc.1 hSupp]
  · by_cases hadj : G.Adj i j
    · rw [reconstructSymmMatrix_apply_of_adj G c _ hadj]
      split_ifs with huniq
      · exact mulVec_colorSeedVec_of_unique_color_neighbor hc.1 hSupp hadj huniq
      · have huniq' : ∀ i', G.Adj j i' → c i' = c i → i' = i :=
          ((isStarColoring_iff_edge_unique_color.mp hc).2 hadj).resolve_left huniq
        exact (mulVec_colorSeedVec_of_unique_color_neighbor hc.1 hSupp hadj.symm huniq').trans
          (hSymm.apply i j)
    · rw [reconstructSymmMatrix_apply_of_not_adj G c _ hij hadj, hSupp hij hadj]

/-- **Uniqueness of compressed symmetric matrix recovery**: if `c` is a star coloring of `G` and
two symmetric `G`-supported matrices `H₁, H₂` agree on `colorSeedVec c α` for every active color
`α ∈ Finset.univ.image c`, then `H₁ = H₂`. -/
theorem eq_of_isStarColoring_mulVec_colorSeedVec [Fintype V] [DecidableEq C] [NonAssocSemiring R]
    {G : SimpleGraph V} {c : V → C} {H₁ H₂ : Matrix V V R}
    (hc : G.IsStarColoring c) (hSymm₁ : H₁.IsSymm) (hSymm₂ : H₂.IsSymm)
    (hSupp₁ : G.IsSupportedOn H₁) (hSupp₂ : G.IsSupportedOn H₂)
    (heq : ∀ α ∈ Finset.univ.image c, H₁ *ᵥ colorSeedVec c α = H₂ *ᵥ colorSeedVec c α) :
    H₁ = H₂ := by
  have hmem : ∀ v : V, c v ∈ Finset.univ.image c := fun v ↦
    Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [← mulVec_colorSeedVec_diag hc.1 hSupp₁ i, ← mulVec_colorSeedVec_diag hc.1 hSupp₂ i,
      heq (c i) (hmem i)]
  · by_cases hadj : G.Adj i j
    · rcases (isStarColoring_iff_edge_unique_color.mp hc).2 hadj with h_ij | h_ji
      · rw [← mulVec_colorSeedVec_of_unique_color_neighbor hc.1 hSupp₁ hadj h_ij,
          ← mulVec_colorSeedVec_of_unique_color_neighbor hc.1 hSupp₂ hadj h_ij,
          heq (c j) (hmem j)]
      · rw [← hSymm₁.apply i j, ← hSymm₂.apply i j,
          ← mulVec_colorSeedVec_of_unique_color_neighbor hc.1 hSupp₁ hadj.symm h_ji,
          ← mulVec_colorSeedVec_of_unique_color_neighbor hc.1 hSupp₂ hadj.symm h_ji,
          heq (c i) (hmem i)]
    · rw [hSupp₁ hij hadj, hSupp₂ hij hadj]

end CompressedRecovery

/-! ### 5. Non-Degenerate Recovery Witness and Sharpness Counterexamples -/

section WitnessesAndSharpness

private def p4TridiagMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 2
    | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => -3
    | 2, 1 => -3 | 2, 2 => 2 | 2, 3 => 5
    | 3, 2 => 5 | 3, 3 => 7
    | _, _ => 0

/-- **Non-degenerate compressed recovery witness on $P_4$**: there exists a non-diagonal symmetric
`ℝ`-matrix supported on `pathGraph 4` that is recovered identically from the `3 < 4` seed products
of `pathGraphModThreeColoring 4`. -/
theorem exists_pathGraph_four_tridiagonal_recovery :
    ∃ H : Matrix (Fin 4) (Fin 4) ℝ,
      H.IsSymm ∧ (pathGraph 4).IsSupportedOn H ∧ H 0 1 ≠ 0 ∧ H 2 3 ≠ 0 ∧
        reconstructSymmMatrix (pathGraph 4) (pathGraphModThreeColoring 4)
          (fun α ↦ H *ᵥ colorSeedVec (pathGraphModThreeColoring 4) α) = H := by
  have hSymm : p4TridiagMatrix.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p4TridiagMatrix]
  have hSupp : (pathGraph 4).IsSupportedOn p4TridiagMatrix := by
    intro i j hij hnadj
    fin_cases i <;> fin_cases j <;> simp_all [p4TridiagMatrix, pathGraph_adj]
  refine ⟨p4TridiagMatrix, hSymm, hSupp, by simp [p4TridiagMatrix], by simp [p4TridiagMatrix],
    reconstructSymmMatrix_mulVec_colorSeedVec (isStarColoring_pathGraph_mod_three 4) hSymm hSupp⟩

/-- **$K_{1, 2}$ separates star coloring from distance-$2$ coloring**: `starGraph (0 : Fin 3)`
admits an explicit `Fin 2` star coloring `c` that is not a distance-$2$ coloring, and in fact admits
no `Fin 2` distance-$2$ coloring at all. -/
theorem starGraph_three_isStarColoring_not_isDistanceTwoColoring :
    ∃ c : Fin 3 → Fin 2,
      (starGraph (0 : Fin 3)).IsStarColoring c ∧
      ¬ (starGraph (0 : Fin 3)).IsDistanceTwoColoring c ∧
      ∀ c' : Fin 3 → Fin 2, ¬ (starGraph (0 : Fin 3)).IsDistanceTwoColoring c' := by
  let c : Fin 3 → Fin 2 := fun v ↦ if v = 0 then 0 else 1
  have hc_prop : (starGraph (0 : Fin 3)).IsProperColoring c := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [c]
  have hno_d2 : ∀ c' : Fin 3 → Fin 2, ¬ (starGraph (0 : Fin 3)).IsDistanceTwoColoring c' := by
    intro c' hc'
    have h01 : (c' 0).1 ≠ (c' 1).1 := fun h ↦ hc'.1 (by decide) (Fin.ext h)
    have h02 : (c' 0).1 ≠ (c' 2).1 := fun h ↦ hc'.1 (by decide) (Fin.ext h)
    have h12 : (c' 1).1 ≠ (c' 2).1 := fun h ↦
      hc'.2 (by decide) (by decide : (starGraph (0 : Fin 3)).Adj 1 0) (by decide) (Fin.ext h)
    have b0 := (c' 0).isLt; have b1 := (c' 1).isLt; have b2 := (c' 2).isLt
    omega
  exact ⟨c, hc_prop.isStarColoring_starGraph, hno_d2 c, hno_d2⟩

private def p4AdjRealMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (pathGraph 4).Adj i j then 1 else 0

/-- **$P_4$ separates proper coloring from star coloring and breaks direct read-off**: under the
alternating proper `Fin 2` coloring of `pathGraph 4`, there is a symmetric `(pathGraph 4)`-supported
`ℝ`-matrix `H` for which both direct read-off formulas fail at edge `{1, 2}` and
`reconstructSymmMatrix` fails to recover `H`. -/
theorem pathGraph_four_isProperColoring_not_direct_readoff :
    ∃ (c : Fin 4 → Fin 2) (H : Matrix (Fin 4) (Fin 4) ℝ),
      (pathGraph 4).IsProperColoring c ∧
      ¬ (pathGraph 4).IsStarColoring c ∧
      H.IsSymm ∧ (pathGraph 4).IsSupportedOn H ∧ (pathGraph 4).Adj 1 2 ∧
      (H *ᵥ colorSeedVec c (c 2)) 1 ≠ H 1 2 ∧
      (H *ᵥ colorSeedVec c (c 1)) 2 ≠ H 1 2 ∧
      reconstructSymmMatrix (pathGraph 4) c (fun α ↦ H *ᵥ colorSeedVec c α) ≠ H := by
  let c : Fin 4 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
  have hc_prop : (pathGraph 4).IsProperColoring c := by
    intro u v huv
    rw [pathGraph_adj] at huv
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [c] at hval
    omega
  have hc_not_star : ¬ (pathGraph 4).IsStarColoring c :=
    fun hs ↦ not_starColorable_pathGraph_two_of_four_le (le_refl 4) ⟨c, hs⟩
  have hSymm : p4AdjRealMatrix.IsSymm := by
    ext i j; simp [p4AdjRealMatrix, adj_comm]
  have hSupp : (pathGraph 4).IsSupportedOn p4AdjRealMatrix :=
    fun i j _ hnadj ↦ by simp [p4AdjRealMatrix, hnadj]
  have hadj12 : (pathGraph 4).Adj 1 2 := by decide
  have hread1 : (p4AdjRealMatrix *ᵥ colorSeedVec c (c 2)) 1 ≠ p4AdjRealMatrix 1 2 := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]
    simp [p4AdjRealMatrix, c, pathGraph_adj]
  have hread2 : (p4AdjRealMatrix *ᵥ colorSeedVec c (c 1)) 2 ≠ p4AdjRealMatrix 1 2 := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]
    simp [p4AdjRealMatrix, c, pathGraph_adj]
  have hrec_ne : reconstructSymmMatrix (pathGraph 4) c
      (fun α ↦ p4AdjRealMatrix *ᵥ colorSeedVec c α) ≠ p4AdjRealMatrix := by
    intro heq
    have h12 := congrArg (fun M ↦ M 1 2) heq
    rw [reconstructSymmMatrix_apply_of_adj (pathGraph 4) c _ hadj12] at h12
    split_ifs at h12
    · exact hread1 h12
    · exact hread2 h12
  exact ⟨c, p4AdjRealMatrix, hc_prop, hc_not_star, hSymm, hSupp, hadj12, hread1, hread2, hrec_ne⟩

private def c4AlternatingNullMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 1  | 1, 0 => 1
    | 1, 2 => -1 | 2, 1 => -1
    | 2, 3 => 1  | 3, 2 => 1
    | 3, 0 => -1 | 0, 3 => -1
    | _, _ => 0

/-- **$C_4$ breaks algebraic matrix-vector-product injectivity under a proper `2`-coloring**: on
`cycleGraph 4`, the alternating proper `Fin 2` coloring admits two distinct symmetric
`(cycleGraph 4)`-supported `ℝ`-matrices `H₁ ≠ H₂` with identical color-seed matrix-vector products
for every color `α : Fin 2`. -/
theorem cycleGraph_four_isProperColoring_exists_ne_mulVec_colorSeedVec_eq :
    ∃ (c : Fin 4 → Fin 2) (H₁ H₂ : Matrix (Fin 4) (Fin 4) ℝ),
      (cycleGraph 4).IsProperColoring c ∧
      ¬ (cycleGraph 4).IsStarColoring c ∧
      H₁ ≠ H₂ ∧ H₁.IsSymm ∧ H₂.IsSymm ∧
      (cycleGraph 4).IsSupportedOn H₁ ∧ (cycleGraph 4).IsSupportedOn H₂ ∧
      ∀ α : Fin 2, H₁ *ᵥ colorSeedVec c α = H₂ *ᵥ colorSeedVec c α := by
  let c : Fin 4 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
  have hc_prop : (cycleGraph 4).IsProperColoring c := by
    intro u v huv; fin_cases u <;> fin_cases v <;> revert huv <;> decide
  have hc_not_star : ¬ (cycleGraph 4).IsStarColoring c := fun hs ↦
    not_starColorable_pathGraph_two_of_four_le (le_refl 4) ⟨c, hs.mono pathGraph_le_cycleGraph⟩
  have hne : (0 : Matrix (Fin 4) (Fin 4) ℝ) ≠ c4AlternatingNullMatrix := by
    intro h
    have h01 := congrArg (fun M ↦ M 0 1) h
    simp [c4AlternatingNullMatrix] at h01
  have hSymm₂ : c4AlternatingNullMatrix.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c4AlternatingNullMatrix]
  have hSupp₂ : (cycleGraph 4).IsSupportedOn c4AlternatingNullMatrix := by
    intro i j hij hnadj
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (hnadj (by decide)).elim
      | simp [c4AlternatingNullMatrix]
  have hmul : ∀ α : Fin 2,
      (0 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ colorSeedVec c α =
        c4AlternatingNullMatrix *ᵥ colorSeedVec c α := by
    intro α; ext i
    rw [Matrix.zero_mulVec, Pi.zero_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]
    fin_cases α <;> fin_cases i <;> simp [c4AlternatingNullMatrix, c]
  exact ⟨c, 0, c4AlternatingNullMatrix, hc_prop, hc_not_star, hne, Matrix.isSymm_zero, hSymm₂,
    IsSupportedOn.zero (cycleGraph 4), hSupp₂, hmul⟩

end WitnessesAndSharpness

end SimpleGraph
