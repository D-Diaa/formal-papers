module

public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Harmonious Vertex Colorings of Simple Graphs

This module develops *harmonious vertex colorings* and the *harmonious chromatic number* of simple
graphs, introduced by Hopcroft and Krishnamoorthy (1983) and systematically studied by Miller and
Pritikin (*Discrete Mathematics* **93** (1991), 211–228), under standard Lean axioms.

Given a simple graph `G : SimpleGraph V` and a proper vertex coloring `c : G.Coloring α`, `c` is
*harmonious* (`G.IsHarmoniousColoring c`) if distinct edges of `G` receive distinct unordered color
pairs, i.e., the induced edge-color map `e ↦ e.1.map c` on `G.edgeSet` is injective. Every
harmonious coloring is injective on every closed neighborhood and induces a canonical proper
coloring of the graph square `G.square` (`IsHarmoniousColoring.toSquareColoring`), though the
converse fails in general.

We define harmonious `k`-colorability (`G.HarmoniousColorable k`) and the extended-natural
harmonious chromatic number (`G.harmoniousChromaticNumber : ℕ∞`), establish palette and subgraph
functoriality, prove the lower bounds `χ(G) ≤ χ(G²) ≤ h(G)`, `deg(v) + 1 ≤ h(G)`, and
`|E(G)| ≤ k.choose 2`, prove the Miller–Pritikin theorem that every graph of extended diameter at
most `2` (and every graph with complete square, including complete graphs and star graphs) satisfies
`h(G) = |V(G)|`, and exhibit sharpness and separation witnesses on `pathGraph 4` and `pathGraph 5`.

## Main declarations

- **Harmonious colorings**: `SimpleGraph.IsHarmoniousColoring`, `isHarmoniousColoring_def`,
  `isHarmoniousColoring_iff`, `isHarmoniousColoring_iff_injective`,
  `isHarmoniousColoring_iff_injOn_edgeSet`, `isHarmoniousColoring_iff_forall_adj`,
  `IsHarmoniousColoring.ne_of_adj_adj`, `IsHarmoniousColoring.ne_of_square_adj`,
  `IsHarmoniousColoring.toSquareColoring`, `IsHarmoniousColoring.injOn_closedNeighborSet`,
  `isHarmoniousColoring_of_injective`, `isHarmoniousColoring_selfColoring`,
  `isHarmoniousColoring_bot`, `isHarmoniousColoring_recolorOfEmbedding_iff`,
  `IsHarmoniousColoring.comap_of_injOn_edgeSet`, `IsHarmoniousColoring.comap_of_injective`,
  `IsHarmoniousColoring.mono`, `Iso.isHarmoniousColoring_comap_iff`.
- **Harmonious colorability**: `SimpleGraph.HarmoniousColorable`, `harmoniousColorable_def`,
  `harmoniousColorable_iff`, `HarmoniousColorable.colorable`,
  `HarmoniousColorable.colorable_square`, `HarmoniousColorable.mono`,
  `HarmoniousColorable.anti_graph`, `HarmoniousColorable.of_embedding`,
  `Iso.harmoniousColorable_iff`, `harmoniousColorable_zero_iff`, `harmoniousColorable_one_iff`,
  `harmoniousColorable_two_iff`, `harmoniousColorable_natCard`, `harmoniousColorable_card`,
  `HarmoniousColorable.natCard_edgeSet_le_choose_two`,
  `edgeFinset_card_le_choose_two_of_harmoniousColorable`.
- **Harmonious chromatic number & Miller–Pritikin bounds**:
  `SimpleGraph.harmoniousChromaticNumber`, `harmoniousChromaticNumber_def`,
  `le_harmoniousChromaticNumber_iff`, `harmoniousChromaticNumber_le_iff_harmoniousColorable`,
  `harmoniousChromaticNumber_eq_iff`, `harmoniousChromaticNumber_bot`,
  `chromaticNumber_le_chromaticNumber_square`,
  `chromaticNumber_square_le_harmoniousChromaticNumber`,
  `degree_add_one_le_harmoniousChromaticNumber`, `harmoniousChromaticNumber_le_enatCard`,
  `harmoniousChromaticNumber_le_natCard`, `harmoniousChromaticNumber_eq_enatCard_of_square_eq_top`,
  `harmoniousChromaticNumber_eq_enatCard_of_ediam_le_two`,
  `harmoniousChromaticNumber_eq_natCard_of_ediam_le_two`, `harmoniousChromaticNumber_top`,
  `harmoniousChromaticNumber_starGraph`.
- **Sharpness & separation witnesses**: `ediam_pathGraph_four_eq_three`,
  `harmoniousChromaticNumber_pathGraph_four`, `chromaticNumber_square_pathGraph_four`,
  `exists_square_coloring_not_isHarmoniousColoring_pathGraph_five`,
  `chromaticNumber_square_pathGraph_five`, `harmoniousChromaticNumber_pathGraph_five`,
  `strict_chromatic_chain_pathGraph_five`.
-/

public section

namespace SimpleGraph

/-! ### 1. Harmonious Vertex Colorings and the Graph Square -/

section HarmoniousColoring

variable {V W α β : Type*}

/-- A proper vertex coloring `c : G.Coloring α` is *harmonious* if distinct edges of `G` receive
distinct unordered pairs of colors, i.e., `e ↦ e.1.map c` is injective on `G.edgeSet`. -/
def IsHarmoniousColoring (G : SimpleGraph V) (c : G.Coloring α) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁.1.map c = e₂.1.map c → e₁ = e₂

lemma isHarmoniousColoring_def (G : SimpleGraph V) (c : G.Coloring α) :
    G.IsHarmoniousColoring c =
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁.1.map c = e₂.1.map c → e₁ = e₂ := by rfl

@[simp, grind =]
theorem isHarmoniousColoring_iff {G : SimpleGraph V} {c : G.Coloring α} :
    G.IsHarmoniousColoring c ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁.1.map c = e₂.1.map c → e₁ = e₂ := by rfl

/-- `G.IsHarmoniousColoring c` is equivalent to injectivity of `e ↦ e.1.map c` on `G.edgeSet`. -/
theorem isHarmoniousColoring_iff_injective {G : SimpleGraph V} {c : G.Coloring α} :
    G.IsHarmoniousColoring c ↔ Function.Injective (fun e : G.edgeSet ↦ e.1.map c) := by rfl

/-- `G.IsHarmoniousColoring c` is equivalent to `Set.InjOn (Sym2.map c) G.edgeSet`. -/
theorem isHarmoniousColoring_iff_injOn_edgeSet {G : SimpleGraph V} {c : G.Coloring α} :
    G.IsHarmoniousColoring c ↔ Set.InjOn (Sym2.map c) G.edgeSet :=
  ⟨fun hc _ he₁ _ he₂ h ↦ congrArg Subtype.val (hc (e₁ := ⟨_, he₁⟩) (e₂ := ⟨_, he₂⟩) h),
    fun hinj e₁ e₂ h ↦ Subtype.ext (hinj e₁.2 e₂.2 h)⟩

/-- Endpoint characterization of harmonious vertex colorings via unordered color pairs. -/
theorem isHarmoniousColoring_iff_forall_adj {G : SimpleGraph V} {c : G.Coloring α} :
    G.IsHarmoniousColoring c ↔ ∀ ⦃u₁ v₁ u₂ v₂ : V⦄,
      G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(c u₁, c v₁) = s(c u₂, c v₂) → s(u₁, v₁) = s(u₂, v₂) := by
  rw [isHarmoniousColoring_iff_injOn_edgeSet]
  refine ⟨fun hinj u₁ v₁ u₂ v₂ h₁ h₂ heq ↦
    hinj (G.mem_edgeSet.mpr h₁) (G.mem_edgeSet.mpr h₂) (by simpa only [Sym2.map_mk] using heq),
    fun h e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  exact h (G.mem_edgeSet.mp he₁) (G.mem_edgeSet.mp he₂) (by simpa only [Sym2.map_mk] using heq)

/-- Two edges receiving the same unordered color pair under a harmonious coloring are equal. -/
theorem IsHarmoniousColoring.eq_of_adj_of_sym2_eq {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (heq : s(c u₁, c v₁) = s(c u₂, c v₂)) : s(u₁, v₁) = s(u₂, v₂) :=
  isHarmoniousColoring_iff_forall_adj.mp hc h₁ h₂ heq

/-- Distinct vertices sharing a common neighbor receive distinct colors in any harmonious
coloring. -/
theorem IsHarmoniousColoring.ne_of_adj_adj {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) {u w v : V} (huw : G.Adj u w) (hwv : G.Adj w v)
    (huv : u ≠ v) : c u ≠ c v := fun hcu ↦ by
  rcases Sym2.eq_iff.mp (hc.eq_of_adj_of_sym2_eq huw hwv.symm (by rw [hcu])) with
    ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact huv rfl
  · exact huw.ne rfl

/-- Adjacent vertices in `G.square` receive distinct colors in any harmonious coloring of `G`. -/
theorem IsHarmoniousColoring.ne_of_square_adj {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) {u v : V} (h : G.square.Adj u v) : c u ≠ c v := by
  rcases (G.square_adj_iff u v).mp h with ⟨huv, hadj | ⟨w, huw, hwv⟩⟩
  · exact c.valid hadj
  · exact hc.ne_of_adj_adj huw hwv huv

/-- Every harmonious coloring `c : G.Coloring α` induces a proper coloring of `G.square`. -/
def IsHarmoniousColoring.toSquareColoring {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) : G.square.Coloring α :=
  Coloring.mk c fun h ↦ hc.ne_of_square_adj h

lemma IsHarmoniousColoring.toSquareColoring_def {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) :
    hc.toSquareColoring = Coloring.mk c fun h ↦ hc.ne_of_square_adj h := by rfl

@[simp, grind =]
theorem IsHarmoniousColoring.toSquareColoring_apply {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) (v : V) : hc.toSquareColoring v = c v := by rfl

theorem IsHarmoniousColoring.coe_toSquareColoring {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) : (hc.toSquareColoring : V → α) = c := by rfl

/-- Closed neighborhoods of `G` are cliques in `G.square`. -/
theorem isClique_closedNeighborSet_square (G : SimpleGraph V) (v : V) :
    G.square.IsClique (G.closedNeighborSet v) := fun x hx y hy hxy ↦ by
  rw [G.square_adj_iff]
  refine ⟨hxy, ?_⟩
  rcases (G.mem_closedNeighborSet v x).mp hx with hx' | hvx <;>
    rcases (G.mem_closedNeighborSet v y).mp hy with hy' | hvy
  · exact (hxy (hx'.trans hy'.symm)).elim
  · exact Or.inl (hx' ▸ hvy)
  · exact Or.inl (hy' ▸ hvx.symm)
  · exact Or.inr ⟨v, hvx.symm, hvy⟩

/-- Every harmonious coloring is injective on each closed neighborhood `G.closedNeighborSet v`. -/
theorem IsHarmoniousColoring.injOn_closedNeighborSet {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) (v : V) : Set.InjOn c (G.closedNeighborSet v) :=
  fun _ hx _ hy heq ↦ by_contra fun hne ↦
    hc.ne_of_square_adj (G.isClique_closedNeighborSet_square v hx hy hne) heq

/-- Every vertex-injective proper coloring is harmonious. -/
theorem isHarmoniousColoring_of_injective {G : SimpleGraph V} {c : G.Coloring α}
    (hinj : Function.Injective c) : G.IsHarmoniousColoring c :=
  fun _ _ h ↦ Subtype.ext (Sym2.map.injective hinj h)

/-- The canonical identity vertex coloring `G.selfColoring` is harmonious. -/
theorem isHarmoniousColoring_selfColoring (G : SimpleGraph V) :
    G.IsHarmoniousColoring G.selfColoring :=
  isHarmoniousColoring_of_injective Function.injective_id

/-- Every proper coloring of the edgeless graph is harmonious. -/
theorem isHarmoniousColoring_bot (c : (⊥ : SimpleGraph V).Coloring α) :
    (⊥ : SimpleGraph V).IsHarmoniousColoring c :=
  isHarmoniousColoring_iff_forall_adj.mpr fun _ _ _ _ h₁ ↦ False.elim (by simp at h₁)

/-- Every proper coloring on a subsingleton vertex type is harmonious. -/
theorem isHarmoniousColoring_of_subsingleton [Subsingleton V] {G : SimpleGraph V}
    (c : G.Coloring α) : G.IsHarmoniousColoring c :=
  isHarmoniousColoring_of_injective (Function.injective_of_subsingleton c)

/-- Recoloring along a palette embedding preserves and reflects `IsHarmoniousColoring`. -/
theorem isHarmoniousColoring_recolorOfEmbedding_iff {G : SimpleGraph V} {c : G.Coloring α}
    (f : α ↪ β) :
    G.IsHarmoniousColoring (G.recolorOfEmbedding f c) ↔ G.IsHarmoniousColoring c := by
  have hcoe : (G.recolorOfEmbedding f c : V → β) = f ∘ c := by
    ext v; simp [coe_recolorOfEmbedding]
  simp only [isHarmoniousColoring_iff, hcoe, ← Sym2.map_map]
  exact forall₂_congr fun _ _ ↦
    ⟨fun h ↦ by rwa [(Sym2.map.injective f.injective).eq_iff] at h,
      fun h ↦ by rw [(Sym2.map.injective f.injective).eq_iff]; exact fun h' ↦ h h'⟩

/-- Post-composing a harmonious coloring with a palette embedding yields a harmonious coloring. -/
theorem IsHarmoniousColoring.recolorOfEmbedding {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) (f : α ↪ β) :
    G.IsHarmoniousColoring (G.recolorOfEmbedding f c) :=
  (isHarmoniousColoring_recolorOfEmbedding_iff f).mpr hc

/-- Recoloring along a palette equivalence preserves and reflects `IsHarmoniousColoring`. -/
theorem isHarmoniousColoring_recolorOfEquiv_iff {G : SimpleGraph V} {c : G.Coloring α}
    (f : α ≃ β) : G.IsHarmoniousColoring (G.recolorOfEquiv f c) ↔ G.IsHarmoniousColoring c :=
  isHarmoniousColoring_recolorOfEmbedding_iff f.toEmbedding

/-- Post-composing a harmonious coloring with a palette equivalence yields a harmonious coloring. -/
theorem IsHarmoniousColoring.recolorOfEquiv {G : SimpleGraph V} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) (f : α ≃ β) :
    G.IsHarmoniousColoring (G.recolorOfEquiv f c) :=
  (isHarmoniousColoring_recolorOfEquiv_iff f).mpr hc

private lemma hom_map_mem_edgeSet {H : SimpleGraph V} {G : SimpleGraph W} (f : H →g G)
    {e : Sym2 V} (he : e ∈ H.edgeSet) : e.map f ∈ G.edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  simpa only [Sym2.map_mk, mem_edgeSet] using f.map_adj (H.mem_edgeSet.mp he)

/-- Pulling back a harmonious coloring along an edge-injective graph homomorphism yields a
harmonious coloring. -/
theorem IsHarmoniousColoring.comap_of_injOn_edgeSet {H : SimpleGraph V} {G : SimpleGraph W}
    {f : H →g G} {c : G.Coloring α} (hc : G.IsHarmoniousColoring c)
    (hf : Set.InjOn (Sym2.map f) H.edgeSet) : H.IsHarmoniousColoring (c.comap f) := by
  rw [isHarmoniousColoring_iff]
  intro e₁ e₂ heq
  have hcoe : (c.comap f : V → α) = c ∘ f := rfl
  rw [hcoe, ← Sym2.map_map, ← Sym2.map_map] at heq
  have hedge := congrArg Subtype.val
    (isHarmoniousColoring_iff.mp hc
      (e₁ := ⟨_, hom_map_mem_edgeSet f e₁.2⟩) (e₂ := ⟨_, hom_map_mem_edgeSet f e₂.2⟩) heq)
  exact Subtype.ext (hf e₁.2 e₂.2 hedge)

/-- Pulling back a harmonious coloring along a vertex-injective graph homomorphism yields a
harmonious coloring. -/
theorem IsHarmoniousColoring.comap_of_injective {H : SimpleGraph V} {G : SimpleGraph W}
    {f : H →g G} {c : G.Coloring α} (hc : G.IsHarmoniousColoring c)
    (hf : Function.Injective f) : H.IsHarmoniousColoring (c.comap f) :=
  hc.comap_of_injOn_edgeSet (Sym2.map.injective hf).injOn

/-- Restricting a harmonious coloring of `G` to a spanning subgraph `H ≤ G` yields a harmonious
coloring of `H`. -/
theorem IsHarmoniousColoring.mono {H G : SimpleGraph V} (h : H ≤ G) {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) : H.IsHarmoniousColoring (c.comap (Hom.ofLE h)) :=
  hc.comap_of_injective Function.injective_id

/-- Pulling back a harmonious coloring along a graph embedding `H ↪g G` yields a harmonious
coloring. -/
theorem IsHarmoniousColoring.comap_embedding {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) {c : G.Coloring α} (hc : G.IsHarmoniousColoring c) :
    H.IsHarmoniousColoring (c.comap f.toHom) :=
  hc.comap_of_injective f.injective

/-- Graph isomorphisms preserve and reflect `IsHarmoniousColoring` under pullback. -/
theorem Iso.isHarmoniousColoring_comap_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {c : H.Coloring α} :
    G.IsHarmoniousColoring (c.comap e.toHom) ↔ H.IsHarmoniousColoring c := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.comap_of_injective e.injective⟩
  have hcomp : (c.comap e.toHom).comap e.symm.toHom = c := by ext w; simp
  exact hcomp ▸ hc.comap_of_injective e.symm.injective

end HarmoniousColoring

/-! ### 2. Harmonious Colorability and Edge-Count Bounds -/

section HarmoniousColorable

variable {V W α : Type*}

/-- A graph `G` is *harmoniously `k`-colorable* if it admits a harmonious proper coloring with
palette `Fin k`. -/
def HarmoniousColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.Coloring (Fin k), G.IsHarmoniousColoring c

lemma harmoniousColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.HarmoniousColorable k = ∃ c : G.Coloring (Fin k), G.IsHarmoniousColoring c := by rfl

@[simp, grind =]
theorem harmoniousColorable_iff {G : SimpleGraph V} {k : ℕ} :
    G.HarmoniousColorable k ↔ ∃ c : G.Coloring (Fin k), G.IsHarmoniousColoring c := by rfl

/-- Every harmoniously `k`-colorable graph is properly `k`-colorable. -/
theorem HarmoniousColorable.colorable {G : SimpleGraph V} {k : ℕ} (h : G.HarmoniousColorable k) :
    G.Colorable k := by
  obtain ⟨c, _⟩ := h; exact ⟨c⟩

/-- Every harmoniously `k`-colorable graph has a `k`-colorable square `G.square`. -/
theorem HarmoniousColorable.colorable_square {G : SimpleGraph V} {k : ℕ}
    (h : G.HarmoniousColorable k) : G.square.Colorable k := by
  obtain ⟨_, hc⟩ := h; exact ⟨hc.toSquareColoring⟩

/-- Monotonicity of `HarmoniousColorable` in the palette size `k`. -/
theorem HarmoniousColorable.mono {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (h : G.HarmoniousColorable k) : G.HarmoniousColorable m := by
  obtain ⟨c, hc⟩ := h
  exact ⟨G.recolorOfEmbedding (Fin.castLEEmb hkm) c, hc.recolorOfEmbedding _⟩

/-- Antitonicity of `HarmoniousColorable` with respect to spanning subgraphs `H ≤ G`. -/
theorem HarmoniousColorable.anti_graph {H G : SimpleGraph V} (h : H ≤ G) {k : ℕ}
    (hc : G.HarmoniousColorable k) : H.HarmoniousColorable k := by
  obtain ⟨c, hc⟩ := hc; exact ⟨c.comap (Hom.ofLE h), hc.mono h⟩

/-- Pullback of `HarmoniousColorable` along a vertex-injective graph homomorphism. -/
theorem HarmoniousColorable.of_injective_hom {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) {k : ℕ} (hc : G.HarmoniousColorable k) :
    H.HarmoniousColorable k := by
  obtain ⟨c, hc⟩ := hc; exact ⟨c.comap f, hc.comap_of_injective hf⟩

/-- Pullback of `HarmoniousColorable` along a graph embedding `H ↪g G`. -/
theorem HarmoniousColorable.of_embedding {H : SimpleGraph V} {G : SimpleGraph W} (f : H ↪g G)
    {k : ℕ} (hc : G.HarmoniousColorable k) : H.HarmoniousColorable k :=
  hc.of_injective_hom f.toHom f.injective

/-- Graph isomorphisms preserve and reflect `HarmoniousColorable`. -/
theorem Iso.harmoniousColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HarmoniousColorable k ↔ H.HarmoniousColorable k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Any graph on an empty vertex type is harmoniously `k`-colorable for all `k : ℕ`. -/
theorem HarmoniousColorable.of_isEmpty (G : SimpleGraph V) [IsEmpty V] (k : ℕ) :
    G.HarmoniousColorable k :=
  ⟨Coloring.ofIsEmpty, isHarmoniousColoring_of_subsingleton _⟩

theorem harmoniousColorable_zero_iff {G : SimpleGraph V} :
    G.HarmoniousColorable 0 ↔ IsEmpty V :=
  ⟨fun h ↦ colorable_zero_iff.mp h.colorable, fun _ ↦ HarmoniousColorable.of_isEmpty G 0⟩

theorem harmoniousColorable_one_iff {G : SimpleGraph V} :
    G.HarmoniousColorable 1 ↔ G = ⊥ := by
  refine ⟨fun h ↦ colorable_one_iff.mp h.colorable, fun h ↦ ?_⟩
  subst h
  obtain ⟨c⟩ := colorable_one_iff.mpr (rfl : (⊥ : SimpleGraph V) = ⊥)
  exact ⟨c, isHarmoniousColoring_bot c⟩

private lemma sym2_eq_of_fin_two_ne {a b : Fin 2} (h : a ≠ b) : s(a, b) = s(0, 1) := by
  fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- A simple graph is harmoniously `2`-colorable if and only if it has at most one edge. -/
theorem harmoniousColorable_two_iff {G : SimpleGraph V} :
    G.HarmoniousColorable 2 ↔ G.edgeSet.Subsingleton := by
  refine ⟨fun ⟨c, hc⟩ e₁ he₁ e₂ he₂ ↦ ?_, fun hsub ↦ ?_⟩
  · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have h₁ := G.mem_edgeSet.mp he₁
    have h₂ := G.mem_edgeSet.mp he₂
    exact hc.eq_of_adj_of_sym2_eq h₁ h₂
      ((sym2_eq_of_fin_two_ne (c.valid h₁)).trans (sym2_eq_of_fin_two_ne (c.valid h₂)).symm)
  · by_cases hemp : G.edgeSet = ∅
    · have hbot : G = ⊥ := by ext u v; simp [← G.mem_edgeSet, hemp]
      exact (harmoniousColorable_one_iff.mpr hbot).mono (by decide)
    · obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      induction e₀ using Sym2.ind with | _ u₀ v₀ =>
      have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeSet.mp he₀
      classical
      refine ⟨Coloring.mk (fun x ↦ if x = u₀ then 0 else 1) fun {u v} huv ↦ ?_,
        fun e₁ e₂ _ ↦ Subtype.ext (hsub e₁.2 e₂.2)⟩
      rcases Sym2.eq_iff.mp (hsub (G.mem_edgeSet.mpr huv) he₀) with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp [hu, hv, hadj₀.ne.symm]
      · simp [hu, hv, hadj₀.ne.symm]

/-- Transport `G.HarmoniousColorable k` to any finite palette `α` with `k ≤ Fintype.card α`. -/
theorem HarmoniousColorable.exists_coloring_le_card [Fintype α] {G : SimpleGraph V} {k : ℕ}
    (h : G.HarmoniousColorable k) (hk : k ≤ Fintype.card α) :
    ∃ c : G.Coloring α, G.IsHarmoniousColoring c := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hk : Fintype.card (Fin k) ≤ Fintype.card α)
  exact ⟨G.recolorOfEmbedding f c, hc.recolorOfEmbedding f⟩

/-- Transport `G.HarmoniousColorable k` to any finite palette `α` with `Fintype.card α = k`. -/
theorem HarmoniousColorable.exists_coloring_card_eq [Fintype α] {G : SimpleGraph V} {k : ℕ}
    (h : G.HarmoniousColorable k) (hk : Fintype.card α = k) :
    ∃ c : G.Coloring α, G.IsHarmoniousColoring c :=
  h.exists_coloring_le_card hk.symm.le

/-- Any harmonious coloring over `[Fintype α]` gives `G.HarmoniousColorable (Fintype.card α)`. -/
theorem IsHarmoniousColoring.harmoniousColorable [Fintype α] {G : SimpleGraph V}
    {c : G.Coloring α} (hc : G.IsHarmoniousColoring c) :
    G.HarmoniousColorable (Fintype.card α) :=
  ⟨G.recolorOfEquiv (Fintype.equivFin α) c, hc.recolorOfEquiv _⟩

/-- Any harmonious coloring over `[Finite α]` gives `G.HarmoniousColorable (Nat.card α)`. -/
theorem IsHarmoniousColoring.harmoniousColorable_natCard [Finite α] {G : SimpleGraph V}
    {c : G.Coloring α} (hc : G.IsHarmoniousColoring c) :
    G.HarmoniousColorable (Nat.card α) := by
  cases nonempty_fintype α
  rw [Nat.card_eq_fintype_card]
  exact hc.harmoniousColorable

/-- Every graph on `[Finite V]` is harmoniously `(Nat.card V)`-colorable. -/
theorem harmoniousColorable_natCard [Finite V] (G : SimpleGraph V) :
    G.HarmoniousColorable (Nat.card V) :=
  (isHarmoniousColoring_selfColoring G).harmoniousColorable_natCard

/-- Every graph on `[Fintype V]` is harmoniously `(Fintype.card V)`-colorable. -/
theorem harmoniousColorable_card [Fintype V] (G : SimpleGraph V) :
    G.HarmoniousColorable (Fintype.card V) :=
  (isHarmoniousColoring_selfColoring G).harmoniousColorable

private def edgeMapTop {G : SimpleGraph V} {α : Type*} (c : G.Coloring α)
    (e : G.edgeSet) : (⊤ : SimpleGraph α).edgeSet :=
  ⟨e.1.map c, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    simpa only [Sym2.map_mk, mem_edgeSet, top_adj] using c.valid (G.mem_edgeSet.mp he)⟩

private lemma edgeMapTop_injective {G : SimpleGraph V} {α : Type*} {c : G.Coloring α}
    (hc : G.IsHarmoniousColoring c) : Function.Injective (edgeMapTop c) :=
  fun _ _ h ↦ hc (congrArg Subtype.val h)

/-- Every harmoniously `k`-colorable graph has a finite edge set. -/
theorem HarmoniousColorable.finite_edgeSet {G : SimpleGraph V} {k : ℕ}
    (h : G.HarmoniousColorable k) : Finite G.edgeSet := by
  obtain ⟨c, hc⟩ := h
  exact Finite.of_injective (edgeMapTop c) (edgeMapTop_injective hc)

/-- Binomial edge-count upper bound `Nat.card G.edgeSet ≤ k.choose 2` for harmoniously
`k`-colorable graphs. -/
theorem HarmoniousColorable.natCard_edgeSet_le_choose_two {G : SimpleGraph V} {k : ℕ}
    (h : G.HarmoniousColorable k) : Nat.card G.edgeSet ≤ k.choose 2 := by
  obtain ⟨c, hc⟩ := h
  calc Nat.card G.edgeSet
      ≤ Nat.card (⊤ : SimpleGraph (Fin k)).edgeSet :=
        Nat.card_le_card_of_injective (edgeMapTop c) (edgeMapTop_injective hc)
    _ = (⊤ : SimpleGraph (Fin k)).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, edgeFinset_card]
    _ = k.choose 2 := by
        rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Binomial edge-count lower bound `G.edgeFinset.card ≤ k.choose 2` under `HarmoniousColorable`. -/
theorem edgeFinset_card_le_choose_two_of_harmoniousColorable {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (h : G.HarmoniousColorable k) :
    G.edgeFinset.card ≤ k.choose 2 := by
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card]
  exact h.natCard_edgeSet_le_choose_two

end HarmoniousColorable

/-! ### 3. Harmonious Chromatic Number and Miller–Pritikin Diameter-2 Theorem -/

section HarmoniousChromaticNumber

variable {V W : Type*}

/-- The *harmonious chromatic number* `G.harmoniousChromaticNumber` in `ℕ∞`, defined as the
infimum of `n : ℕ` for which `G.HarmoniousColorable n`. -/
noncomputable def harmoniousChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.HarmoniousColorable, (n : ℕ∞)

lemma harmoniousChromaticNumber_def (G : SimpleGraph V) :
    G.harmoniousChromaticNumber = ⨅ n ∈ Set.ofPred G.HarmoniousColorable, (n : ℕ∞) := by rfl

theorem le_harmoniousChromaticNumber_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ G.harmoniousChromaticNumber ↔ ∀ m, G.HarmoniousColorable m → k ≤ m := by
  simp only [harmoniousChromaticNumber_def, Set.mem_ofPred_eq, le_iInf_iff, Nat.cast_le]

/-- When `G` is harmoniously `k`-colorable, `G.harmoniousChromaticNumber` equals the `ℕ`-infimum. -/
theorem HarmoniousColorable.harmoniousChromaticNumber_eq_sInf {G : SimpleGraph V} {k : ℕ}
    (h : G.HarmoniousColorable k) :
    G.harmoniousChromaticNumber = sInf {n' : ℕ | G.HarmoniousColorable n'} := by
  rw [ENat.natCast_sInf, harmoniousChromaticNumber_def]; exact ⟨_, h⟩

/-- Harmonious `k`-colorability gives `G.harmoniousChromaticNumber ≤ k`. -/
theorem HarmoniousColorable.harmoniousChromaticNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : G.HarmoniousColorable k) : G.harmoniousChromaticNumber ≤ k := by
  rw [h.harmoniousChromaticNumber_eq_sInf]; norm_cast; exact Nat.sInf_le h

/-- Exact Galois-style threshold characterization: `G.harmoniousChromaticNumber ≤ k` iff
`G.HarmoniousColorable k`. -/
theorem harmoniousChromaticNumber_le_iff_harmoniousColorable {G : SimpleGraph V} {k : ℕ} :
    G.harmoniousChromaticNumber ≤ k ↔ G.HarmoniousColorable k := by
  refine ⟨fun h ↦ ?_, HarmoniousColorable.harmoniousChromaticNumber_le⟩
  have hne : G.harmoniousChromaticNumber ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ : ∃ n, G.HarmoniousColorable n := by
    by_contra! hall
    exact hne (by simp only [harmoniousChromaticNumber_def, Set.mem_ofPred_eq, hall,
      iInf_false, iInf_top])
  rw [hm.harmoniousChromaticNumber_eq_sInf, Nat.cast_le] at h
  have hmem := Nat.sInf_mem (⟨m, hm⟩ : {n' | G.HarmoniousColorable n'}.Nonempty)
  rw [Set.mem_ofPred_eq] at hmem; exact hmem.mono h

theorem harmoniousChromaticNumber_ne_top_iff {G : SimpleGraph V} :
    G.harmoniousChromaticNumber ≠ ⊤ ↔ ∃ k, G.HarmoniousColorable k := by
  refine ⟨fun hne ↦ ?_, fun ⟨k, hk⟩ ↦
    (lt_of_le_of_lt hk.harmoniousChromaticNumber_le (ENat.natCast_lt_top k)).ne⟩
  by_contra! hall
  exact hne (by simp only [harmoniousChromaticNumber_def, Set.mem_ofPred_eq, hall,
    iInf_false, iInf_top])

/-- Every finite graph has finite harmonious chromatic number. -/
theorem harmoniousChromaticNumber_ne_top [Finite V] (G : SimpleGraph V) :
    G.harmoniousChromaticNumber ≠ ⊤ :=
  harmoniousChromaticNumber_ne_top_iff.mpr ⟨Nat.card V, G.harmoniousColorable_natCard⟩

/-- Attainment of `G.harmoniousChromaticNumber` whenever it is finite. -/
theorem harmoniousColorable_toNat_harmoniousChromaticNumber {G : SimpleGraph V}
    (h : G.harmoniousChromaticNumber ≠ ⊤) :
    G.HarmoniousColorable G.harmoniousChromaticNumber.toNat :=
  harmoniousChromaticNumber_le_iff_harmoniousColorable.mp (ENat.natCast_toNat_eq_self.mpr h).ge

theorem harmoniousChromaticNumber_eq_iff {G : SimpleGraph V} {k : ℕ} :
    G.harmoniousChromaticNumber = k + 1 ↔
      G.HarmoniousColorable (k + 1) ∧ ¬ G.HarmoniousColorable k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    harmoniousChromaticNumber_le_iff_harmoniousColorable, ← Nat.cast_add_one,
    harmoniousChromaticNumber_le_iff_harmoniousColorable]

@[simp]
theorem harmoniousChromaticNumber_eq_zero_iff {G : SimpleGraph V} :
    G.harmoniousChromaticNumber = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, harmoniousChromaticNumber_le_iff_harmoniousColorable,
    harmoniousColorable_zero_iff]

theorem harmoniousChromaticNumber_eq_one_iff {G : SimpleGraph V} :
    G.harmoniousChromaticNumber = 1 ↔ G = ⊥ ∧ Nonempty V := by
  rw [show (1 : ℕ∞) = (0 : ℕ) + 1 from rfl, harmoniousChromaticNumber_eq_iff, zero_add,
    harmoniousColorable_one_iff, harmoniousColorable_zero_iff, not_isEmpty_iff]

@[simp]
theorem harmoniousChromaticNumber_bot [Nonempty V] :
    (⊥ : SimpleGraph V).harmoniousChromaticNumber = 1 :=
  harmoniousChromaticNumber_eq_one_iff.mpr ⟨rfl, ‹_›⟩

/-- `G.harmoniousChromaticNumber = 2` if and only if `G` has a unique edge. -/
theorem harmoniousChromaticNumber_eq_two_iff {G : SimpleGraph V} :
    G.harmoniousChromaticNumber = 2 ↔ G.edgeSet.Subsingleton ∧ G ≠ ⊥ := by
  rw [show (2 : ℕ∞) = (1 : ℕ) + 1 from rfl, harmoniousChromaticNumber_eq_iff,
    harmoniousColorable_two_iff, harmoniousColorable_one_iff]

/-- Graphs with infinitely many edges have infinite harmonious chromatic number. -/
theorem harmoniousChromaticNumber_eq_top_of_infinite_edgeSet (G : SimpleGraph V)
    [Infinite G.edgeSet] : G.harmoniousChromaticNumber = ⊤ := by
  by_contra hne
  have := (harmoniousColorable_toNat_harmoniousChromaticNumber hne).finite_edgeSet
  exact not_finite G.edgeSet

/-- Monotonicity of `harmoniousChromaticNumber` with respect to spanning subgraphs `H ≤ G`. -/
theorem harmoniousChromaticNumber_mono {H G : SimpleGraph V} (h : H ≤ G) :
    H.harmoniousChromaticNumber ≤ G.harmoniousChromaticNumber := by
  rw [harmoniousChromaticNumber_def]
  exact le_iInf₂ fun _ hn ↦ (hn.anti_graph h).harmoniousChromaticNumber_le

/-- Monotonicity of `harmoniousChromaticNumber` along vertex-injective graph homomorphisms. -/
theorem harmoniousChromaticNumber_le_of_injective_hom {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) :
    H.harmoniousChromaticNumber ≤ G.harmoniousChromaticNumber := by
  rw [harmoniousChromaticNumber_def]
  exact le_iInf₂ fun _ hn ↦ (hn.of_injective_hom f hf).harmoniousChromaticNumber_le

/-- Monotonicity of `harmoniousChromaticNumber` along graph embeddings `H ↪g G`. -/
theorem Embedding.harmoniousChromaticNumber_le {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) : H.harmoniousChromaticNumber ≤ G.harmoniousChromaticNumber :=
  harmoniousChromaticNumber_le_of_injective_hom f.toHom f.injective

/-- Isomorphic graphs have equal harmonious chromatic numbers. -/
theorem Iso.harmoniousChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.harmoniousChromaticNumber = H.harmoniousChromaticNumber :=
  le_antisymm e.toEmbedding.harmoniousChromaticNumber_le
    e.symm.toEmbedding.harmoniousChromaticNumber_le

/-- The chromatic number of `G` is at most the chromatic number of its square `G.square`. -/
theorem chromaticNumber_le_chromaticNumber_square (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.square.chromaticNumber :=
  G.chromaticNumber_mono G.square G.le_square

/-- The chromatic number of `G.square` is at most the harmonious chromatic number of `G`. -/
theorem chromaticNumber_square_le_harmoniousChromaticNumber (G : SimpleGraph V) :
    G.square.chromaticNumber ≤ G.harmoniousChromaticNumber := by
  rw [harmoniousChromaticNumber_def]
  exact le_iInf₂ fun _ hn ↦ hn.colorable_square.chromaticNumber_le

/-- The chromatic number of `G` is at most the harmonious chromatic number of `G`. -/
theorem chromaticNumber_le_harmoniousChromaticNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.harmoniousChromaticNumber :=
  G.chromaticNumber_le_chromaticNumber_square.trans
    G.chromaticNumber_square_le_harmoniousChromaticNumber

/-- At any locally finite vertex `v`, `(G.degree v : ℕ∞) + 1 ≤ G.square.chromaticNumber`. -/
theorem degree_add_one_le_chromaticNumber_square (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.degree v : ℕ∞) + 1 ≤ G.square.chromaticNumber := by
  have hfin : (G.neighborSet v).Finite := Set.toFinite _
  have hnotMem : v ∉ G.neighborSet v := G.loopless.irrefl v
  have hcard : G.degree v + 1 ≤ Nat.card (G.closedNeighborSet v) := by
    rw [Nat.card_coe_set_eq, G.closedNeighborSet_def, Set.ncard_insert_of_notMem hnotMem hfin,
      G.ncard_neighborSet]
  exact mod_cast G.square.le_chromaticNumber_of_pairwise_adj hcard Subtype.val
    fun i j hij ↦ G.isClique_closedNeighborSet_square v i.2 j.2 (Subtype.coe_ne_coe.mpr hij)

/-- At any locally finite vertex `v`, `(G.degree v : ℕ∞) + 1 ≤ G.harmoniousChromaticNumber`. -/
theorem degree_add_one_le_harmoniousChromaticNumber (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.degree v : ℕ∞) + 1 ≤ G.harmoniousChromaticNumber :=
  (G.degree_add_one_le_chromaticNumber_square v).trans
    G.chromaticNumber_square_le_harmoniousChromaticNumber

/-- On a nonempty finite graph, `Δ(G) + 1 ≤ h(G)`. -/
theorem maxDegree_add_one_le_harmoniousChromaticNumber (G : SimpleGraph V) [Fintype V]
    [Nonempty V] [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) + 1 ≤ G.harmoniousChromaticNumber := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact hv ▸ G.degree_add_one_le_harmoniousChromaticNumber v

/-- Universal vertex-cardinality upper bound `G.harmoniousChromaticNumber ≤ ENat.card V`. -/
theorem harmoniousChromaticNumber_le_enatCard (G : SimpleGraph V) :
    G.harmoniousChromaticNumber ≤ ENat.card V := by
  by_cases hfin : Finite V
  · rw [ENat.card_eq_coe_natCard]
    exact G.harmoniousColorable_natCard.harmoniousChromaticNumber_le
  · have : Infinite V := not_finite_iff_infinite.mp hfin
    simp

/-- On `[Finite V]`, `G.harmoniousChromaticNumber ≤ Nat.card V`. -/
theorem harmoniousChromaticNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.harmoniousChromaticNumber ≤ Nat.card V :=
  G.harmoniousColorable_natCard.harmoniousChromaticNumber_le

/-- On `[Fintype V]`, `G.harmoniousChromaticNumber ≤ Fintype.card V`. -/
theorem harmoniousChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.harmoniousChromaticNumber ≤ Fintype.card V :=
  G.harmoniousColorable_card.harmoniousChromaticNumber_le

/-- Whenever `G.square = ⊤`, every distinct pair of vertices has distance `1` or `2`, forcing
`G.harmoniousChromaticNumber = ENat.card V`. -/
theorem harmoniousChromaticNumber_eq_enatCard_of_square_eq_top {G : SimpleGraph V}
    (hsq : G.square = ⊤) : G.harmoniousChromaticNumber = ENat.card V := by
  refine le_antisymm G.harmoniousChromaticNumber_le_enatCard ?_
  calc ENat.card V = (⊤ : SimpleGraph V).chromaticNumber := chromaticNumber_top_eq_enat_card.symm
    _ = G.square.chromaticNumber := by rw [hsq]
    _ ≤ G.harmoniousChromaticNumber := G.chromaticNumber_square_le_harmoniousChromaticNumber

/-- **Miller–Pritikin theorem** (1991): any graph `G` with extended diameter `G.ediam ≤ 2`
satisfies `G.harmoniousChromaticNumber = ENat.card V`. -/
theorem harmoniousChromaticNumber_eq_enatCard_of_ediam_le_two {G : SimpleGraph V}
    (hd : G.ediam ≤ 2) : G.harmoniousChromaticNumber = ENat.card V :=
  harmoniousChromaticNumber_eq_enatCard_of_square_eq_top (G.square_eq_top_of_ediam_le_two hd)

/-- **Miller–Pritikin theorem** on `[Finite V]`: if `G.ediam ≤ 2`, then
`G.harmoniousChromaticNumber = Nat.card V`. -/
theorem harmoniousChromaticNumber_eq_natCard_of_ediam_le_two [Finite V] {G : SimpleGraph V}
    (hd : G.ediam ≤ 2) : G.harmoniousChromaticNumber = Nat.card V := by
  rw [harmoniousChromaticNumber_eq_enatCard_of_ediam_le_two hd, ENat.card_eq_coe_natCard]

/-- **Miller–Pritikin theorem** on `[Fintype V]`: if `G.ediam ≤ 2`, then
`G.harmoniousChromaticNumber = Fintype.card V`. -/
theorem harmoniousChromaticNumber_eq_card_of_ediam_le_two [Fintype V] {G : SimpleGraph V}
    (hd : G.ediam ≤ 2) : G.harmoniousChromaticNumber = Fintype.card V := by
  rw [harmoniousChromaticNumber_eq_natCard_of_ediam_le_two hd, Nat.card_eq_fintype_card]

/-- Guarded natural-diameter form of the Miller–Pritikin theorem: if `G.ediam ≠ ⊤` and
`G.diam ≤ 2`, then `G.harmoniousChromaticNumber = ENat.card V`. -/
theorem harmoniousChromaticNumber_eq_enatCard_of_diam_le_two {G : SimpleGraph V}
    (hne : G.ediam ≠ ⊤) (hd : G.diam ≤ 2) :
    G.harmoniousChromaticNumber = ENat.card V := by
  refine harmoniousChromaticNumber_eq_enatCard_of_ediam_le_two ?_
  rw [← G.natCast_diam_eq_ediam_iff.mpr hne]
  exact mod_cast hd

theorem harmoniousChromaticNumber_top_eq_enatCard :
    (⊤ : SimpleGraph V).harmoniousChromaticNumber = ENat.card V :=
  harmoniousChromaticNumber_eq_enatCard_of_square_eq_top
    ((⊤ : SimpleGraph V).square_eq_top_iff.mpr fun _ _ huv ↦ Or.inl huv)

theorem harmoniousChromaticNumber_top_eq_natCard [Finite V] :
    (⊤ : SimpleGraph V).harmoniousChromaticNumber = Nat.card V := by
  rw [harmoniousChromaticNumber_top_eq_enatCard, ENat.card_eq_coe_natCard]

@[simp]
theorem harmoniousChromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).harmoniousChromaticNumber = Fintype.card V := by
  rw [harmoniousChromaticNumber_top_eq_natCard, Nat.card_eq_fintype_card]

/-- Every star graph `starGraph r` has complete square `(starGraph r).square = ⊤`. -/
theorem square_starGraph (r : V) : (starGraph r).square = ⊤ := by
  rw [square_eq_top_iff]
  intro u v huv
  by_cases hur : u = r
  · exact Or.inl (hur ▸ starGraph_center_adj huv)
  · by_cases hvr : v = r
    · exact Or.inl (hvr ▸ starGraph_center_adj' huv.symm)
    · exact Or.inr ⟨r, starGraph_center_adj' (Ne.symm hur), starGraph_center_adj (Ne.symm hvr)⟩

/-- Every star graph `starGraph r` has `harmoniousChromaticNumber = ENat.card V`, showing that
bipartite trees of diameter `2` attain the full vertex-count bound. -/
theorem harmoniousChromaticNumber_starGraph_eq_enatCard (r : V) :
    (starGraph r).harmoniousChromaticNumber = ENat.card V :=
  harmoniousChromaticNumber_eq_enatCard_of_square_eq_top (square_starGraph r)

@[simp]
theorem harmoniousChromaticNumber_starGraph [Fintype V] (r : V) :
    (starGraph r).harmoniousChromaticNumber = Fintype.card V := by
  rw [harmoniousChromaticNumber_starGraph_eq_enatCard, ENat.card_eq_coe_natCard,
    Nat.card_eq_fintype_card]

end HarmoniousChromaticNumber

/-! ### 4. Concrete Sharpness and Separation Witnesses on Path Graphs -/

section Witnesses

private lemma mem_edgeSet_pathGraph_four (e : Sym2 (Fin 4)) :
    e ∈ (pathGraph 4).edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  induction e using Sym2.ind with | _ u v =>
  fin_cases u <;> fin_cases v <;> decide

private lemma mem_edgeSet_pathGraph_five (e : Sym2 (Fin 5)) :
    e ∈ (pathGraph 5).edgeSet ↔
      e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 4) := by
  induction e using Sym2.ind with | _ u v =>
  fin_cases u <;> fin_cases v <;> decide

/-- The 4-vertex path `pathGraph 4` has extended diameter `3`. -/
theorem ediam_pathGraph_four_eq_three : (pathGraph 4).ediam = 3 := by
  refine le_antisymm (α := ℕ∞) (ediam_le_iff.mpr fun u v ↦ ?_) ?_
  · have h01 : (pathGraph 4).edist 0 1 ≤ 1 := (edist_eq_one_iff_adj.mpr (by decide)).le
    have h12 : (pathGraph 4).edist 1 2 ≤ 1 := (edist_eq_one_iff_adj.mpr (by decide)).le
    have h23 : (pathGraph 4).edist 2 3 ≤ 1 := (edist_eq_one_iff_adj.mpr (by decide)).le
    have h02 : (pathGraph 4).edist 0 2 ≤ 2 :=
      (pathGraph 4).edist_triangle.trans (add_le_add h01 h12)
    have h13 : (pathGraph 4).edist 1 3 ≤ 2 :=
      (pathGraph 4).edist_triangle.trans (add_le_add h12 h23)
    have h03 : (pathGraph 4).edist 0 3 ≤ 3 :=
      (pathGraph 4).edist_triangle.trans (add_le_add h02 h23)
    fin_cases u <;> fin_cases v <;>
      first
      | (simp; done)
      | exact h01.trans (by decide)
      | exact edist_comm.le.trans (h01.trans (by decide))
      | exact h12.trans (by decide)
      | exact edist_comm.le.trans (h12.trans (by decide))
      | exact h23.trans (by decide)
      | exact edist_comm.le.trans (h23.trans (by decide))
      | exact h02.trans (by decide)
      | exact edist_comm.le.trans (h02.trans (by decide))
      | exact h13.trans (by decide)
      | exact edist_comm.le.trans (h13.trans (by decide))
      | exact h03
      | exact edist_comm.le.trans h03
  · have hgt : 2 < (pathGraph 4).edist 0 3 := by
      rw [two_lt_edist_iff]
      refine ⟨by decide, by decide, Set.eq_empty_of_forall_notMem fun w hw ↦ ?_⟩
      rcases hw with ⟨h0w, h3w⟩
      fin_cases w <;> simp_all [pathGraph_adj]
    exact ((ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤)).mpr hgt).trans edist_le_ediam

/-- `pathGraph 4` is harmoniously `3`-colorable via `![0, 1, 2, 0]`, giving distinct edge color
pairs `{0, 1}`, `{1, 2}`, and `{2, 0}`. -/
theorem harmoniousColorable_pathGraph_four_three : (pathGraph 4).HarmoniousColorable 3 := by
  refine ⟨Coloring.mk ![0, 1, 2, 0] fun {u v} huv ↦ ?_,
    isHarmoniousColoring_iff.mpr fun e₁ e₂ heq ↦ Subtype.ext ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
  · rcases (mem_edgeSet_pathGraph_four e₁.1).mp e₁.2 with h₁ | h₁ | h₁ <;>
      rcases (mem_edgeSet_pathGraph_four e₂.1).mp e₂.2 with h₂ | h₂ | h₂ <;>
      rw [h₁, h₂] at heq ⊢ <;> revert heq <;> decide

/-- Sharpness of the `ediam ≤ 2` hypothesis in Miller–Pritikin: `pathGraph 4` has `ediam = 3`
and `harmoniousChromaticNumber = 3 < 4 = Fintype.card (Fin 4)`. -/
theorem harmoniousChromaticNumber_pathGraph_four :
    (pathGraph 4).harmoniousChromaticNumber = 3 := by
  refine (harmoniousChromaticNumber_eq_iff (k := 2)).mpr ⟨harmoniousColorable_pathGraph_four_three,
    fun h2 ↦ ?_⟩
  have hsub := harmoniousColorable_two_iff.mp h2
  have h01 : s((0 : Fin 4), 1) ∈ (pathGraph 4).edgeSet :=
    (mem_edgeSet_pathGraph_four _).mpr (Or.inl rfl)
  have h12 : s((1 : Fin 4), 2) ∈ (pathGraph 4).edgeSet :=
    (mem_edgeSet_pathGraph_four _).mpr (Or.inr (Or.inl rfl))
  exact absurd (hsub h01 h12) (by decide)

/-- The square of `pathGraph 4` also has chromatic number `3`. -/
theorem chromaticNumber_square_pathGraph_four :
    (pathGraph 4).square.chromaticNumber = 3 := by
  refine le_antisymm (α := ℕ∞) ?_ ?_
  · exact (chromaticNumber_square_le_harmoniousChromaticNumber (pathGraph 4)).trans_eq
      harmoniousChromaticNumber_pathGraph_four
  · have hdeg : (pathGraph 4).degree (1 : Fin 4) = 2 := by decide
    have hle := (pathGraph 4).degree_add_one_le_chromaticNumber_square (1 : Fin 4)
    rw [hdeg] at hle
    exact hle

private def pathGraphFiveSquareColoring : (pathGraph 5).square.Coloring (Fin 3) :=
  Coloring.mk ![0, 1, 2, 0, 1] fun {u v} huv ↦ by
    rcases ((pathGraph 5).square_adj_iff u v).mp huv with ⟨hne, hadj | ⟨w, huw, hwv⟩⟩
    · fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
    · fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [pathGraph_adj]

/-- Negative converse witness: `![0, 1, 2, 0, 1]` is a proper `3`-coloring of `(pathGraph 5).square`
whose underlying proper coloring of `pathGraph 5` is *not* harmonious, since edges `{0, 1}` and
`{3, 4}` both receive color pair `{0, 1}`. -/
theorem exists_square_coloring_not_isHarmoniousColoring_pathGraph_five :
    ∃ c : (pathGraph 5).square.Coloring (Fin 3),
      ¬ (pathGraph 5).IsHarmoniousColoring
        (c.comap (Hom.ofLE (pathGraph 5).le_square)) := by
  refine ⟨pathGraphFiveSquareColoring, fun hc ↦ ?_⟩
  have h01 : (pathGraph 5).Adj 0 1 := by decide
  have h34 : (pathGraph 5).Adj 3 4 := by decide
  have heq := hc.eq_of_adj_of_sym2_eq h01 h34 rfl
  exact absurd heq (by decide)

/-- The square of `pathGraph 5` has chromatic number `3`. -/
theorem chromaticNumber_square_pathGraph_five :
    (pathGraph 5).square.chromaticNumber = 3 := by
  refine le_antisymm (α := ℕ∞) (Colorable.chromaticNumber_le ⟨pathGraphFiveSquareColoring⟩) ?_
  have hdeg : (pathGraph 5).degree (1 : Fin 5) = 2 := by decide
  have hle := (pathGraph 5).degree_add_one_le_chromaticNumber_square (1 : Fin 5)
  rw [hdeg] at hle
  exact hle

/-- `pathGraph 5` is harmoniously `4`-colorable via `![0, 1, 2, 3, 0]`, giving distinct edge color
pairs `{0, 1}`, `{1, 2}`, `{2, 3}`, and `{3, 0}`. -/
theorem harmoniousColorable_pathGraph_five_four : (pathGraph 5).HarmoniousColorable 4 := by
  refine ⟨Coloring.mk ![0, 1, 2, 3, 0] fun {u v} huv ↦ ?_,
    isHarmoniousColoring_iff.mpr fun e₁ e₂ heq ↦ Subtype.ext ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
  · rcases (mem_edgeSet_pathGraph_five e₁.1).mp e₁.2 with h₁ | h₁ | h₁ | h₁ <;>
      rcases (mem_edgeSet_pathGraph_five e₂.1).mp e₂.2 with h₂ | h₂ | h₂ | h₂ <;>
      rw [h₁, h₂] at heq ⊢ <;> revert heq <;> decide

/-- `pathGraph 5` has harmonious chromatic number `4` (since it has `4 > 3.choose 2` edges). -/
theorem harmoniousChromaticNumber_pathGraph_five :
    (pathGraph 5).harmoniousChromaticNumber = 4 := by
  refine (harmoniousChromaticNumber_eq_iff (k := 3)).mpr ⟨harmoniousColorable_pathGraph_five_four,
    fun h3 ↦ ?_⟩
  have hcard : 4 ≤ (pathGraph 5).edgeFinset.card := by
    let S : Finset (Sym2 (Fin 5)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 4)}
    have hsub : S ⊆ (pathGraph 5).edgeFinset := by
      intro e he
      rw [mem_edgeFinset, mem_edgeSet_pathGraph_five]
      simpa [S] using he
    exact (by decide : 4 ≤ S.card).trans (Finset.card_le_card hsub)
  have hle := edgeFinset_card_le_choose_two_of_harmoniousColorable h3
  have hchoose : Nat.choose 3 2 = 3 := by decide
  omega

/-- Strict separation of all four invariants `χ(G) < χ(G²) < h(G) < |V(G)|` on `pathGraph 5`. -/
theorem strict_chromatic_chain_pathGraph_five :
    (pathGraph 5).chromaticNumber < (pathGraph 5).square.chromaticNumber ∧
      (pathGraph 5).square.chromaticNumber < (pathGraph 5).harmoniousChromaticNumber ∧
      (pathGraph 5).harmoniousChromaticNumber < Fintype.card (Fin 5) := by
  rw [chromaticNumber_pathGraph 5 (by decide), chromaticNumber_square_pathGraph_five,
    harmoniousChromaticNumber_pathGraph_five, Fintype.card_fin]
  decide

end Witnesses

end SimpleGraph
