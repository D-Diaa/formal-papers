module

public import PaperLib.Combinatorics.EdgeColoring.ListTotalColoring
public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import PaperLib.Combinatorics.Graph.CompleteMultigraph
public import PaperLib.Combinatorics.SimpleGraph.HarmoniousColoring

import Mathlib.Tactic.FinCases

/-!
# Harmonious Total Colorings of Simple Graphs and Multigraphs

Develops *harmonious total colorings*, *harmonious total `k`-colorability*, and the
extended-natural *harmonious total chromatic number* $h_t(G) \in \mathbb{N}_\infty$ for simple
graphs (`SimpleGraph V`) and multigraphs (`Graph α β`), under standard Lean axioms.

A proper total coloring $c$ of $G$ is *harmonious* if distinct incident vertex–edge pairs $(v, e)$
receive distinct unordered color pairs $\{c(v), c(e)\}$. Via the subdivision graph $S(G)$ (whose
square equals $T(G)$), harmonious total colorings of $G$ correspond bijectively to harmonious
vertex colorings (`SimpleGraph.IsHarmoniousColoring`) of $S(G)$, yielding $h_t(G) = h(S(G))$.

## Main definitions

- `PaperLib.SimpleGraph`: `IsHarmoniousTotalColoring`, `.toSubdivisionColoring`,
  `IsHarmoniousColoring.toTotalColoringOfSubdivision`, `Hom.{subdivisionGraph,totalGraph}`,
  `HarmoniousTotalColorable`, `harmoniousTotalChromaticNumber`.
- `PaperLib.Graph`: `subdivisionGraph`, `Iso.subdivisionGraph`, `subdivisionGraphOfSimpleGraphIso`,
  `Hom.{subdivisionGraph,totalGraph}`, `totalGraphHomOfLE`, `IsHarmoniousTotalColoring`,
  `subdivisionColoringToTotalColoring`, `HarmoniousTotalColorable`,
  `harmoniousTotalChromaticNumber`.

## Main results

- `PaperLib.SimpleGraph`: `isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision`,
  `harmoniousTotalChromaticNumber_eq_subdivisionGraph`,
  `chromaticNumber_totalGraph_le_harmoniousTotalChromaticNumber`, and witnesses on $K_1$, $K_2$, and
  $P_3$ (`harmoniousTotalChromaticNumber_{top_fin_one,top_fin_two,pathGraph_three}`).
- `PaperLib.Graph`: `square_subdivisionGraph`, `harmoniousTotalChromaticNumber_eq_subdivisionGraph`,
  `harmoniousTotalChromaticNumber_ofSimpleGraph`,
  `harmoniousTotalChromaticNumber_completeMultigraph_one`,
  `harmoniousTotalChromaticNumber_le_completeMultigraph_{of_edgeMultiplicity_le,fin}`, and
  `harmoniousTotalChromaticNumber_completeMultigraph_fin_two_two` ($h_t(2 K_2) = 4$).

## References

- H.-P. Yap (1996), *Total Colourings of Graphs*, Lecture Notes in Math. **1623**, Springer,
  doi:10.1007/bfb0092895.
- G. Chartrand and P. Zhang (2008), *Chromatic Graph Theory*, Chapman & Hall/CRC,
  doi:10.1201/9780429438868.
- J. E. Hopcroft and M. S. Krishnamoorthy (1983), *On the Harmonious Coloring of Graphs*,
  SIAM J. Algebraic Discrete Methods **4**, 306–311, doi:10.1137/0604032.
- Z. Miller and D. Pritikin (1991), *The harmonious coloring number of a graph*, Discrete Math.
  **93**, 211–228, doi:10.1016/0012-365x(91)90257-3.
- K. Edwards and C. McDiarmid (1994), *New upper bounds on harmonious colorings*, J. Graph Theory
  **18**, 257–267, doi:10.1002/jgt.3190180305.
-/

public section

namespace PaperLib

private lemma eq_inl_inr_of_sym2 {A B : Type*} {x u : A} {y v : B}
    (h : s((Sum.inl x : A ⊕ B), Sum.inr y) = s(Sum.inl u, Sum.inr v)) : x = u ∧ y = v := by
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · exact ⟨Sum.inl.inj h₁, Sum.inr.inj h₂⟩
  · cases h₁

private lemma isHarmoniousColoring_bipartite_iff {A B α : Type*}
    {S : _root_.SimpleGraph (A ⊕ B)} {R : A → B → Prop}
    (hAA : ∀ a₁ a₂ : A, ¬ S.Adj (Sum.inl a₁) (Sum.inl a₂))
    (hBB : ∀ b₁ b₂ : B, ¬ S.Adj (Sum.inr b₁) (Sum.inr b₂))
    (hAB : ∀ (a : A) (b : B), S.Adj (Sum.inl a) (Sum.inr b) ↔ R a b)
    {c : S.Coloring α} : S.IsHarmoniousColoring c ↔ ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, R a₁ b₁ → R a₂ b₂ →
      s(c (Sum.inl a₁), c (Sum.inr b₁)) = s(c (Sum.inl a₂), c (Sum.inr b₂)) →
        a₁ = a₂ ∧ b₁ = b₂ := by
  have hadj : ∀ {x y}, S.Adj x y → ∃ a b, R a b ∧ s(x, y) = s(Sum.inl a, Sum.inr b) := by
    rintro (a | b) (a' | b') h
    exacts [(hAA a a' h).elim, ⟨a, b', (hAB a b').mp h, rfl⟩,
      ⟨a', b, (hAB a' b).mp h.symm, Sym2.eq_swap⟩, (hBB b b' h).elim]
  rw [_root_.SimpleGraph.isHarmoniousColoring_iff_forall_adj]
  refine ⟨fun hc a₁ a₂ b₁ b₂ hr₁ hr₂ heq ↦ eq_inl_inr_of_sym2
      (hc ((hAB a₁ b₁).mpr hr₁) ((hAB a₂ b₂).mpr hr₂) heq),
    fun hc x₁ y₁ x₂ y₂ hx₁ hx₂ heq ↦ ?_⟩
  obtain ⟨a₁, b₁, hr₁, hs₁⟩ := hadj hx₁; obtain ⟨a₂, b₂, hr₂, hs₂⟩ := hadj hx₂
  have hmap : s(c (Sum.inl a₁), c (Sum.inr b₁)) = s(c (Sum.inl a₂), c (Sum.inr b₂)) := by
    rw [← Sym2.map_mk c, ← hs₁, Sym2.map_mk, heq, ← Sym2.map_mk c, hs₂, Sym2.map_mk]
  obtain ⟨rfl, rfl⟩ := hc hr₁ hr₂ hmap; exact hs₁.trans hs₂.symm

private lemma fin_two_triangle_false {a b c : Fin 2} (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    False := by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Harmonious Total Colorings of Simple Graphs -/

section HarmoniousTotalColoring

variable {V W α β : Type*}

/-- A proper total coloring `c : G.totalGraph.Coloring α` is *harmonious* if distinct incident
vertex–edge pairs `(v, e)` (`v ∈ (e : Sym2 V)`) receive distinct unordered color pairs
`s(c (Sum.inl v), c (Sum.inr e))`. -/
def IsHarmoniousTotalColoring (G : SimpleGraph V) (c : G.totalGraph.Coloring α) : Prop :=
  ∀ ⦃v₁ v₂ : V⦄ ⦃e₁ e₂ : G.edgeSet⦄, v₁ ∈ (e₁ : Sym2 V) → v₂ ∈ (e₂ : Sym2 V) →
    s(c (Sum.inl v₁), c (Sum.inr e₁)) = s(c (Sum.inl v₂), c (Sum.inr e₂)) →
      v₁ = v₂ ∧ e₁ = e₂

lemma isHarmoniousTotalColoring_def (G : SimpleGraph V) (c : G.totalGraph.Coloring α) :
    IsHarmoniousTotalColoring G c = ∀ ⦃v₁ v₂ : V⦄ ⦃e₁ e₂ : G.edgeSet⦄,
      v₁ ∈ (e₁ : Sym2 V) → v₂ ∈ (e₂ : Sym2 V) →
        s(c (Sum.inl v₁), c (Sum.inr e₁)) = s(c (Sum.inl v₂), c (Sum.inr e₂)) →
          v₁ = v₂ ∧ e₁ = e₂ := by rfl

@[grind =] theorem isHarmoniousTotalColoring_iff {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} : IsHarmoniousTotalColoring G c ↔
      ∀ ⦃v₁ v₂ : V⦄ ⦃e₁ e₂ : G.edgeSet⦄, v₁ ∈ (e₁ : Sym2 V) → v₂ ∈ (e₂ : Sym2 V) →
        s(c (Sum.inl v₁), c (Sum.inr e₁)) = s(c (Sum.inl v₂), c (Sum.inr e₂)) →
          v₁ = v₂ ∧ e₁ = e₂ := by rfl

/-- Equality of incident vertex–edge pairs having equal color pairs under a harmonious total
coloring. -/
theorem IsHarmoniousTotalColoring.eq_of_mem_of_sym2_eq {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c)
    {v₁ v₂ : V} {e₁ e₂ : G.edgeSet} (hv₁ : v₁ ∈ (e₁ : Sym2 V)) (hv₂ : v₂ ∈ (e₂ : Sym2 V))
    (heq : s(c (Sum.inl v₁), c (Sum.inr e₁)) = s(c (Sum.inl v₂), c (Sum.inr e₂))) :
    v₁ = v₂ ∧ e₁ = e₂ := hc hv₁ hv₂ heq

/-- The subdivision graph `G.subdivisionGraph` is a spanning subgraph of `G.totalGraph`. -/
theorem subdivisionGraph_le_totalGraph (G : SimpleGraph V) : G.subdivisionGraph ≤ G.totalGraph :=
  G.square_subdivisionGraph ▸ G.subdivisionGraph.le_square

/-- Restrict a harmonious total coloring of `G` to a proper coloring of `G.subdivisionGraph`. -/
def IsHarmoniousTotalColoring.toSubdivisionColoring {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (_hc : IsHarmoniousTotalColoring G c) :
    G.subdivisionGraph.Coloring α :=
  c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G))

lemma IsHarmoniousTotalColoring.toSubdivisionColoring_def {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c) :
    hc.toSubdivisionColoring =
      c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G)) := by rfl

@[simp, grind =] theorem IsHarmoniousTotalColoring.toSubdivisionColoring_apply
    {G : SimpleGraph V} {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c)
    (x : V ⊕ G.edgeSet) : hc.toSubdivisionColoring x = c x := by rfl

theorem IsHarmoniousTotalColoring.coe_toSubdivisionColoring {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c) :
    (hc.toSubdivisionColoring : V ⊕ G.edgeSet → α) = c := by rfl

/-- A total coloring `c : G.totalGraph.Coloring α` is harmonious iff its restriction to
`G.subdivisionGraph` is harmonious. -/
theorem isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} : IsHarmoniousTotalColoring G c ↔
      G.subdivisionGraph.IsHarmoniousColoring
        (c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G))) :=
  isHarmoniousTotalColoring_iff.trans (isHarmoniousColoring_bipartite_iff
    (R := fun (v : V) (e : G.edgeSet) ↦ v ∈ (e : Sym2 V)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ _root_.SimpleGraph.subdivisionGraph_adj_inl_inr)
    (c := c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G)))).symm

/-- The subdivision-graph restriction of a harmonious total coloring is harmoniously vertex-colored.
-/
theorem IsHarmoniousTotalColoring.isHarmoniousColoring_subdivision {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c) :
    G.subdivisionGraph.IsHarmoniousColoring hc.toSubdivisionColoring :=
  isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision.mp hc

/-- Upgrade a harmonious vertex coloring of `G.subdivisionGraph` to a total coloring of
`G.totalGraph` via `G.subdivisionGraph.square = G.totalGraph`. -/
def IsHarmoniousColoring.toTotalColoringOfSubdivision {G : SimpleGraph V}
    {c : G.subdivisionGraph.Coloring α} (hc : G.subdivisionGraph.IsHarmoniousColoring c) :
    G.totalGraph.Coloring α :=
  Coloring.mk c fun h ↦ hc.ne_of_square_adj (G.square_subdivisionGraph.symm ▸ h)

lemma IsHarmoniousColoring.toTotalColoringOfSubdivision_def {G : SimpleGraph V}
    {c : G.subdivisionGraph.Coloring α} (hc : G.subdivisionGraph.IsHarmoniousColoring c) :
    IsHarmoniousColoring.toTotalColoringOfSubdivision hc =
      Coloring.mk c fun h ↦ hc.ne_of_square_adj (G.square_subdivisionGraph.symm ▸ h) := by rfl

@[simp, grind =] theorem IsHarmoniousColoring.toTotalColoringOfSubdivision_apply
    {G : SimpleGraph V} {c : G.subdivisionGraph.Coloring α}
    (hc : G.subdivisionGraph.IsHarmoniousColoring c) (x : V ⊕ G.edgeSet) :
    IsHarmoniousColoring.toTotalColoringOfSubdivision hc x = c x := by rfl

theorem IsHarmoniousColoring.coe_toTotalColoringOfSubdivision {G : SimpleGraph V}
    {c : G.subdivisionGraph.Coloring α} (hc : G.subdivisionGraph.IsHarmoniousColoring c) :
    (IsHarmoniousColoring.toTotalColoringOfSubdivision hc : V ⊕ G.edgeSet → α) = c := by rfl

/-- Upgrading a harmonious coloring of `G.subdivisionGraph` produces a harmonious total coloring
of `G`. -/
theorem IsHarmoniousColoring.isHarmoniousTotalColoring_toTotalColoringOfSubdivision
    {G : SimpleGraph V} {c : G.subdivisionGraph.Coloring α}
    (hc : G.subdivisionGraph.IsHarmoniousColoring c) :
    IsHarmoniousTotalColoring G (IsHarmoniousColoring.toTotalColoringOfSubdivision hc) :=
  isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision.mpr (by
    rwa [show (IsHarmoniousColoring.toTotalColoringOfSubdivision hc).comap
      (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G)) = c from by ext x; rfl])

/-- Lift a homomorphism `f : H →g G` to `H.subdivisionGraph →g G.subdivisionGraph`. -/
def Hom.subdivisionGraph {H : SimpleGraph V} {G : SimpleGraph W} (f : H →g G) :
    H.subdivisionGraph →g G.subdivisionGraph where
  toFun | Sum.inl v => Sum.inl (f v) | Sum.inr e => Sum.inr (f.mapEdgeSet e)
  map_rel' := by
    rintro (u | e₁) (v | e₂) hadj
    · simp at hadj
    · simpa only [subdivisionGraph_adj_inl_inr, _root_.SimpleGraph.Hom.mapEdgeSet_coe,
        Sym2.mem_map] using ⟨u, subdivisionGraph_adj_inl_inr.mp hadj, rfl⟩
    · simpa only [subdivisionGraph_adj_inr_inl, _root_.SimpleGraph.Hom.mapEdgeSet_coe,
        Sym2.mem_map] using ⟨v, subdivisionGraph_adj_inr_inl.mp hadj, rfl⟩
    · simp at hadj

@[simp, grind =] theorem Hom.subdivisionGraph_apply_inl {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (v : V) : Hom.subdivisionGraph f (Sum.inl v) = Sum.inl (f v) := by rfl

@[simp, grind =] theorem Hom.subdivisionGraph_apply_inr {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (e : H.edgeSet) :
    Hom.subdivisionGraph f (Sum.inr e) = Sum.inr (f.mapEdgeSet e) := by rfl

theorem Hom.subdivisionGraph_injective {H : SimpleGraph V} {G : SimpleGraph W} {f : H →g G}
    (hf : Function.Injective f) : Function.Injective (Hom.subdivisionGraph f) := by
  rintro (u | e₁) (v | e₂) h <;> first
    | exact congrArg Sum.inl (hf (Sum.inl.inj h)) | cases h
    | exact congrArg Sum.inr
        (Subtype.ext (Sym2.map.injective hf (congrArg Subtype.val (Sum.inr.inj h))))

/-- Lift a vertex-injective homomorphism `f : H →g G` to `H.totalGraph →g G.totalGraph`. -/
def Hom.totalGraph {H : SimpleGraph V} {G : SimpleGraph W} (f : H →g G)
    (hf : Function.Injective f) : H.totalGraph →g G.totalGraph where
  toFun | Sum.inl v => Sum.inl (f v) | Sum.inr e => Sum.inr (f.mapEdgeSet e)
  map_rel' := by
    rintro (u | e₁) (v | e₂) hadj
    · exact f.map_adj hadj
    · simpa only [totalGraph_adj_inl_inr, _root_.SimpleGraph.Hom.mapEdgeSet_coe,
        Sym2.mem_map] using ⟨u, totalGraph_adj_inl_inr.mp hadj, rfl⟩
    · simpa only [totalGraph_adj_inr_inl, _root_.SimpleGraph.Hom.mapEdgeSet_coe,
        Sym2.mem_map] using ⟨v, totalGraph_adj_inr_inl.mp hadj, rfl⟩
    · obtain ⟨hne, v, hv₁, hv₂⟩ := totalGraph_adj_inr_inr.mp hadj
      refine totalGraph_adj_inr_inr.mpr ⟨fun heq ↦
        hne (Subtype.ext (Sym2.map.injective hf (congrArg Subtype.val heq))), f v, ?_, ?_⟩
      · simpa only [_root_.SimpleGraph.Hom.mapEdgeSet_coe, Sym2.mem_map] using ⟨v, hv₁, rfl⟩
      · simpa only [_root_.SimpleGraph.Hom.mapEdgeSet_coe, Sym2.mem_map] using ⟨v, hv₂, rfl⟩

@[simp, grind =] theorem Hom.totalGraph_apply_inl {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (v : V) :
    Hom.totalGraph f hf (Sum.inl v) = Sum.inl (f v) := by rfl

@[simp, grind =] theorem Hom.totalGraph_apply_inr {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (e : H.edgeSet) :
    Hom.totalGraph f hf (Sum.inr e) = Sum.inr (f.mapEdgeSet e) := by rfl

theorem Hom.totalGraph_injective {H : SimpleGraph V} {G : SimpleGraph W} (f : H →g G)
    (hf : Function.Injective f) : Function.Injective (Hom.totalGraph f hf) :=
  Hom.subdivisionGraph_injective hf

/-- Recoloring along a palette embedding preserves and reflects `IsHarmoniousTotalColoring`. -/
theorem isHarmoniousTotalColoring_recolorOfEmbedding_iff {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (f : α ↪ β) :
    IsHarmoniousTotalColoring G (G.totalGraph.recolorOfEmbedding f c) ↔
      IsHarmoniousTotalColoring G c := by
  have happ : ∀ x, G.totalGraph.recolorOfEmbedding f c x = f (c x) := fun _ ↦ rfl
  simp only [isHarmoniousTotalColoring_iff, happ, ← Sym2.map_mk f,
    (Sym2.map.injective f.injective).eq_iff]

theorem IsHarmoniousTotalColoring.recolorOfEmbedding {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c) (f : α ↪ β) :
    IsHarmoniousTotalColoring G (G.totalGraph.recolorOfEmbedding f c) :=
  (isHarmoniousTotalColoring_recolorOfEmbedding_iff f).mpr hc

theorem isHarmoniousTotalColoring_recolorOfEquiv_iff {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (f : α ≃ β) :
    IsHarmoniousTotalColoring G (G.totalGraph.recolorOfEquiv f c) ↔
      IsHarmoniousTotalColoring G c :=
  isHarmoniousTotalColoring_recolorOfEmbedding_iff f.toEmbedding

theorem IsHarmoniousTotalColoring.recolorOfEquiv {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c) (f : α ≃ β) :
    IsHarmoniousTotalColoring G (G.totalGraph.recolorOfEquiv f c) :=
  (isHarmoniousTotalColoring_recolorOfEquiv_iff f).mpr hc

/-- Pullback of a harmonious total coloring along a vertex-injective homomorphism. -/
theorem IsHarmoniousTotalColoring.comap_of_injective {H : SimpleGraph V} {G : SimpleGraph W}
    {f : H →g G} {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c)
    (hf : Function.Injective f) :
    IsHarmoniousTotalColoring H (c.comap (Hom.totalGraph f hf)) := by
  rw [isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision]
  exact (show (c.comap (Hom.totalGraph f hf)).comap
      (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph H)) =
    (c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G))).comap
      (Hom.subdivisionGraph f) from by ext (v | e) <;> rfl) ▸
    hc.isHarmoniousColoring_subdivision.comap_of_injective (Hom.subdivisionGraph_injective hf)

/-- Restriction of a harmonious total coloring to a spanning subgraph `H ≤ G`. -/
theorem IsHarmoniousTotalColoring.mono {H G : SimpleGraph V} (h : H ≤ G)
    {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c) :
    IsHarmoniousTotalColoring H (c.comap (totalGraphHomOfLE h)) := by
  intro v₁ v₂ e₁ e₂ hv₁ hv₂ heq
  obtain ⟨hv, he⟩ := hc hv₁ hv₂ (by simpa using heq)
  exact ⟨hv, Subtype.ext (congrArg (fun e : G.edgeSet ↦ e.1) he)⟩

/-- Pullback of a harmonious total coloring along a graph embedding `H ↪g G`. -/
theorem IsHarmoniousTotalColoring.comap_embedding {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c) :
    IsHarmoniousTotalColoring H (c.comap f.totalGraph.toHom) := by
  rw [show f.totalGraph.toHom = Hom.totalGraph f.toHom f.injective from
    by ext (v | e) <;> simp [_root_.SimpleGraph.Hom.mapEdgeSet]]
  exact hc.comap_of_injective f.injective

private lemma mem_lineGraph_coe {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v : V} {f : G.edgeSet} (hv : v ∈ (f : Sym2 V)) :
    e v ∈ ((e.lineGraph f : H.edgeSet) : Sym2 W) :=
  Sym2.mem_map.mpr ⟨_, hv, rfl⟩

/-- Graph isomorphisms preserve and reflect `IsHarmoniousTotalColoring`. -/
theorem Iso.isHarmoniousTotalColoring_comap_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {c : H.totalGraph.Coloring α} :
    IsHarmoniousTotalColoring G (c.comap e.totalGraph.toHom) ↔ IsHarmoniousTotalColoring H c := by
  refine ⟨fun hc v₁ v₂ f₁ f₂ hv₁ hv₂ heq ↦ ?_, fun hc v₁ v₂ f₁ f₂ hv₁ hv₂ heq ↦ ?_⟩
  · have hl : ∀ f : H.edgeSet, e.lineGraph (e.symm.lineGraph f) = f := e.lineGraph.apply_symm_apply
    obtain ⟨hv, hf⟩ := hc (mem_lineGraph_coe e.symm hv₁) (mem_lineGraph_coe e.symm hv₂)
      (by simpa [e.totalGraph_apply_inl, e.totalGraph_apply_inr, hl] using heq)
    exact ⟨e.symm.injective hv, e.symm.lineGraph.injective hf⟩
  · obtain ⟨hv, hf⟩ := hc (mem_lineGraph_coe e hv₁) (mem_lineGraph_coe e hv₂)
      (by simpa [e.totalGraph_apply_inl, e.totalGraph_apply_inr] using heq)
    exact ⟨e.injective hv, e.lineGraph.injective hf⟩

theorem IsHarmoniousTotalColoring.inl_ne_of_adj {G : SimpleGraph V} {c : G.totalGraph.Coloring α}
    (_hc : IsHarmoniousTotalColoring G c) {u v : V} (h : G.Adj u v) :
    c (Sum.inl u) ≠ c (Sum.inl v) := c.valid (totalGraph_adj_inl_inl.mpr h)

theorem IsHarmoniousTotalColoring.ne_of_mem {G : SimpleGraph V} {c : G.totalGraph.Coloring α}
    (_hc : IsHarmoniousTotalColoring G c) {v : V} {e : G.edgeSet} (hv : v ∈ (e : Sym2 V)) :
    c (Sum.inl v) ≠ c (Sum.inr e) := c.valid (totalGraph_adj_inl_inr.mpr hv)

theorem IsHarmoniousTotalColoring.inr_ne_of_lineGraph_adj {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (_hc : IsHarmoniousTotalColoring G c) {e₁ e₂ : G.edgeSet}
    (h : G.lineGraph.Adj e₁ e₂) : c (Sum.inr e₁) ≠ c (Sum.inr e₂) :=
  c.valid (totalGraph_adj_inr_inr_iff_lineGraph.mpr h)

theorem isHarmoniousTotalColoring_of_injective {G : SimpleGraph V} {c : G.totalGraph.Coloring α}
    (hinj : Function.Injective c) : IsHarmoniousTotalColoring G c :=
  isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision.mpr
    (isHarmoniousColoring_of_injective hinj)

theorem isHarmoniousTotalColoring_selfColoring (G : SimpleGraph V) :
    IsHarmoniousTotalColoring G G.totalGraph.selfColoring :=
  isHarmoniousTotalColoring_of_injective Function.injective_id

theorem isHarmoniousTotalColoring_bot (c : (⊥ : SimpleGraph V).totalGraph.Coloring α) :
    IsHarmoniousTotalColoring (⊥ : SimpleGraph V) c := fun _ _ e₁ _ _ _ ↦
  False.elim (by simpa using e₁.2)

end HarmoniousTotalColoring

/-! ### 2. Harmonious Total Colorability and Chromatic Number of Simple Graphs -/

section HarmoniousTotalColorable

variable {V W α : Type*}

/-- A simple graph `G` is *harmoniously total `k`-colorable* if it admits a harmonious proper
total coloring with palette `Fin k`. -/
def HarmoniousTotalColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.totalGraph.Coloring (Fin k), IsHarmoniousTotalColoring G c

lemma harmoniousTotalColorable_def (G : SimpleGraph V) (k : ℕ) : HarmoniousTotalColorable G k =
    ∃ c : G.totalGraph.Coloring (Fin k), IsHarmoniousTotalColoring G c := by rfl

@[grind =] theorem harmoniousTotalColorable_iff {G : SimpleGraph V} {k : ℕ} :
    HarmoniousTotalColorable G k ↔
      ∃ c : G.totalGraph.Coloring (Fin k), IsHarmoniousTotalColoring G c := by rfl

/-- A simple graph `G` is harmoniously total `k`-colorable iff `G.subdivisionGraph` is
harmoniously `k`-colorable. -/
theorem harmoniousTotalColorable_iff_subdivisionGraph {G : SimpleGraph V} {k : ℕ} :
    HarmoniousTotalColorable G k ↔ G.subdivisionGraph.HarmoniousColorable k := by
  rw [harmoniousTotalColorable_iff, harmoniousColorable_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ ⟨hc.toSubdivisionColoring, hc.isHarmoniousColoring_subdivision⟩,
    fun ⟨_, hc⟩ ↦ ⟨IsHarmoniousColoring.toTotalColoringOfSubdivision hc,
      IsHarmoniousColoring.isHarmoniousTotalColoring_toTotalColoringOfSubdivision hc⟩⟩

theorem HarmoniousTotalColorable.colorable_totalGraph {G : SimpleGraph V} {k : ℕ}
    (h : HarmoniousTotalColorable G k) : G.totalGraph.Colorable k := let ⟨c, _⟩ := h; ⟨c⟩

theorem HarmoniousTotalColorable.mono {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (h : HarmoniousTotalColorable G k) : HarmoniousTotalColorable G m :=
  harmoniousTotalColorable_iff_subdivisionGraph.mpr
    ((harmoniousTotalColorable_iff_subdivisionGraph.mp h).mono hkm)

theorem HarmoniousTotalColorable.anti_graph {H G : SimpleGraph V} (h : H ≤ G) {k : ℕ}
    (hc : HarmoniousTotalColorable G k) : HarmoniousTotalColorable H k :=
  let ⟨_, hc⟩ := hc; ⟨_, hc.mono h⟩

theorem HarmoniousTotalColorable.of_injective_hom {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) {k : ℕ} (hc : HarmoniousTotalColorable G k) :
    HarmoniousTotalColorable H k := let ⟨_, hc⟩ := hc; ⟨_, hc.comap_of_injective hf⟩

theorem HarmoniousTotalColorable.of_embedding {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) {k : ℕ} (hc : HarmoniousTotalColorable G k) : HarmoniousTotalColorable H k :=
  hc.of_injective_hom f.toHom f.injective

theorem Iso.harmoniousTotalColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : HarmoniousTotalColorable G k ↔ HarmoniousTotalColorable H k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

private lemma isEmpty_edgeSet_of_isEmpty {G : SimpleGraph V} [IsEmpty V] : IsEmpty G.edgeSet :=
  ⟨fun e ↦ Sym2.ind (fun x _ ↦ isEmptyElim x) e.1⟩

private lemma subdivisionGraph_eq_bot_iff {G : SimpleGraph V} :
    G.subdivisionGraph = ⊥ ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u v; simp only [bot_adj, iff_false]; intro hadj
    have hsub : G.subdivisionGraph.Adj (Sum.inl u) (Sum.inr ⟨s(u, v), hadj⟩) := Sym2.mem_mk_left u v
    rwa [h] at hsub
  · subst h; ext (u | e₁) (v | e₂) <;> first
      | (simp; done) | exact False.elim (by simpa using e₂.2)
      | exact False.elim (by simpa using e₁.2)

theorem HarmoniousTotalColorable.of_isEmpty (G : SimpleGraph V) [IsEmpty V] (k : ℕ) :
    HarmoniousTotalColorable G k :=
  let _ : IsEmpty G.edgeSet := isEmpty_edgeSet_of_isEmpty
  harmoniousTotalColorable_iff_subdivisionGraph.mpr
    (HarmoniousColorable.of_isEmpty G.subdivisionGraph k)

theorem harmoniousTotalColorable_zero_iff {G : SimpleGraph V} :
    HarmoniousTotalColorable G 0 ↔ IsEmpty V := by
  rw [harmoniousTotalColorable_iff_subdivisionGraph, harmoniousColorable_zero_iff]
  exact ⟨fun h ↦ ⟨fun v ↦ h.false (Sum.inl v)⟩,
    fun _ ↦ let _ : IsEmpty G.edgeSet := isEmpty_edgeSet_of_isEmpty; inferInstance⟩

theorem harmoniousTotalColorable_one_iff {G : SimpleGraph V} :
    HarmoniousTotalColorable G 1 ↔ G = ⊥ := by
  rw [harmoniousTotalColorable_iff_subdivisionGraph, harmoniousColorable_one_iff,
    subdivisionGraph_eq_bot_iff]

/-- A simple graph is harmoniously total `2`-colorable iff it is edgeless (`G = ⊥`). -/
theorem harmoniousTotalColorable_two_iff {G : SimpleGraph V} :
    HarmoniousTotalColorable G 2 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (harmoniousTotalColorable_one_iff.mpr h).mono (by decide)⟩
  obtain ⟨c⟩ := h.colorable_totalGraph
  ext u v; simp only [bot_adj, iff_false]; intro huv
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  exact fin_two_triangle_false (c.valid (totalGraph_adj_inl_inl.mpr huv))
    (c.valid (totalGraph_adj_inl_inr.mpr (show u ∈ (e : Sym2 V) from Sym2.mem_mk_left u v)))
    (c.valid (totalGraph_adj_inl_inr.mpr (show v ∈ (e : Sym2 V) from Sym2.mem_mk_right u v)))

theorem HarmoniousTotalColorable.exists_coloring_le_card [Fintype α] {G : SimpleGraph V} {k : ℕ}
    (h : HarmoniousTotalColorable G k) (hk : k ≤ Fintype.card α) :
    ∃ c : G.totalGraph.Coloring α, IsHarmoniousTotalColoring G c :=
  let ⟨_, hc⟩ := (harmoniousTotalColorable_iff_subdivisionGraph.mp h).exists_coloring_le_card hk
  ⟨IsHarmoniousColoring.toTotalColoringOfSubdivision hc,
    IsHarmoniousColoring.isHarmoniousTotalColoring_toTotalColoringOfSubdivision hc⟩

theorem HarmoniousTotalColorable.exists_coloring_card_eq [Fintype α] {G : SimpleGraph V} {k : ℕ}
    (h : HarmoniousTotalColorable G k) (hk : Fintype.card α = k) :
    ∃ c : G.totalGraph.Coloring α, IsHarmoniousTotalColoring G c :=
  h.exists_coloring_le_card hk.symm.le

theorem IsHarmoniousTotalColoring.harmoniousTotalColorable [Fintype α] {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c) :
    HarmoniousTotalColorable G (Fintype.card α) :=
  harmoniousTotalColorable_iff_subdivisionGraph.mpr
    hc.isHarmoniousColoring_subdivision.harmoniousColorable

theorem IsHarmoniousTotalColoring.harmoniousTotalColorable_natCard [Finite α]
    {G : SimpleGraph V} {c : G.totalGraph.Coloring α} (hc : IsHarmoniousTotalColoring G c) :
    HarmoniousTotalColorable G (Nat.card α) :=
  harmoniousTotalColorable_iff_subdivisionGraph.mpr
    hc.isHarmoniousColoring_subdivision.harmoniousColorable_natCard

theorem harmoniousTotalColorable_natCard [Finite V] (G : SimpleGraph V) :
    HarmoniousTotalColorable G (Nat.card V + Nat.card G.edgeSet) := by
  have : Finite (V ⊕ G.edgeSet) := inferInstance
  rw [← Nat.card_sum, harmoniousTotalColorable_iff_subdivisionGraph]
  exact G.subdivisionGraph.harmoniousColorable_natCard

theorem harmoniousTotalColorable_sub_add_card [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : HarmoniousTotalColorable G (Fintype.card V + Fintype.card G.edgeSet) :=
  by simpa only [← Nat.card_eq_fintype_card] using harmoniousTotalColorable_natCard G

end HarmoniousTotalColorable

section HarmoniousTotalChromaticNumber

variable {V W : Type*}

/-- The *harmonious total chromatic number* `harmoniousTotalChromaticNumber G` in `ℕ∞`, defined
as the infimum of `n : ℕ` for which `HarmoniousTotalColorable G n`. -/
noncomputable def harmoniousTotalChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (HarmoniousTotalColorable G), (n : ℕ∞)

lemma harmoniousTotalChromaticNumber_def (G : SimpleGraph V) : harmoniousTotalChromaticNumber G =
    ⨅ n ∈ Set.ofPred (HarmoniousTotalColorable G), (n : ℕ∞) := by rfl

/-- The harmonious total chromatic number of `G` equals the harmonious chromatic number of its
subdivision graph `G.subdivisionGraph`. -/
theorem harmoniousTotalChromaticNumber_eq_subdivisionGraph (G : SimpleGraph V) :
    harmoniousTotalChromaticNumber G = G.subdivisionGraph.harmoniousChromaticNumber := by
  rw [harmoniousTotalChromaticNumber_def, harmoniousChromaticNumber_def]
  exact iInf_congr fun _ ↦ by simp only [Set.mem_ofPred_eq,
    harmoniousTotalColorable_iff_subdivisionGraph]

theorem le_harmoniousTotalChromaticNumber_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ harmoniousTotalChromaticNumber G ↔ ∀ m, HarmoniousTotalColorable G m → k ≤ m := by
  simp only [harmoniousTotalChromaticNumber_eq_subdivisionGraph, le_harmoniousChromaticNumber_iff,
    harmoniousTotalColorable_iff_subdivisionGraph]

theorem HarmoniousTotalColorable.harmoniousTotalChromaticNumber_eq_sInf {G : SimpleGraph V}
    {k : ℕ} (h : HarmoniousTotalColorable G k) :
    harmoniousTotalChromaticNumber G = sInf {n' : ℕ | HarmoniousTotalColorable G n'} := by
  rw [ENat.natCast_sInf, harmoniousTotalChromaticNumber_def]; exact ⟨_, h⟩

theorem HarmoniousTotalColorable.harmoniousTotalChromaticNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : HarmoniousTotalColorable G k) : harmoniousTotalChromaticNumber G ≤ k := by
  rw [harmoniousTotalChromaticNumber_eq_subdivisionGraph]
  exact (harmoniousTotalColorable_iff_subdivisionGraph.mp h).harmoniousChromaticNumber_le

theorem harmoniousTotalChromaticNumber_le_iff_harmoniousTotalColorable {G : SimpleGraph V}
    {k : ℕ} : harmoniousTotalChromaticNumber G ≤ k ↔ HarmoniousTotalColorable G k := by
  rw [harmoniousTotalChromaticNumber_eq_subdivisionGraph,
    harmoniousChromaticNumber_le_iff_harmoniousColorable,
    harmoniousTotalColorable_iff_subdivisionGraph]

theorem harmoniousTotalChromaticNumber_ne_top_iff {G : SimpleGraph V} :
    harmoniousTotalChromaticNumber G ≠ ⊤ ↔ ∃ k, HarmoniousTotalColorable G k := by
  simp only [harmoniousTotalChromaticNumber_eq_subdivisionGraph,
    harmoniousChromaticNumber_ne_top_iff, harmoniousTotalColorable_iff_subdivisionGraph]

theorem harmoniousTotalChromaticNumber_ne_top [Finite V] (G : SimpleGraph V) :
    harmoniousTotalChromaticNumber G ≠ ⊤ :=
  harmoniousTotalChromaticNumber_ne_top_iff.mpr ⟨_, harmoniousTotalColorable_natCard G⟩

theorem harmoniousTotalColorable_toNat_harmoniousTotalChromaticNumber {G : SimpleGraph V}
    (h : harmoniousTotalChromaticNumber G ≠ ⊤) :
    HarmoniousTotalColorable G (harmoniousTotalChromaticNumber G).toNat :=
  harmoniousTotalChromaticNumber_le_iff_harmoniousTotalColorable.mp
    (ENat.natCast_toNat_eq_self.mpr h).ge

theorem harmoniousTotalChromaticNumber_eq_iff {G : SimpleGraph V} {k : ℕ} :
    harmoniousTotalChromaticNumber G = k + 1 ↔
      HarmoniousTotalColorable G (k + 1) ∧ ¬ HarmoniousTotalColorable G k := by
  simp only [harmoniousTotalChromaticNumber_eq_subdivisionGraph,
    harmoniousChromaticNumber_eq_iff, harmoniousTotalColorable_iff_subdivisionGraph]

@[simp] theorem harmoniousTotalChromaticNumber_eq_zero_iff {G : SimpleGraph V} :
    harmoniousTotalChromaticNumber G = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero,
    harmoniousTotalChromaticNumber_le_iff_harmoniousTotalColorable,
    harmoniousTotalColorable_zero_iff]

theorem harmoniousTotalChromaticNumber_eq_one_iff {G : SimpleGraph V} :
    harmoniousTotalChromaticNumber G = 1 ↔ G = ⊥ ∧ Nonempty V := by
  rw [show (1 : ℕ∞) = (0 : ℕ) + 1 from rfl, harmoniousTotalChromaticNumber_eq_iff, zero_add,
    harmoniousTotalColorable_one_iff, harmoniousTotalColorable_zero_iff, not_isEmpty_iff]

@[simp] theorem harmoniousTotalChromaticNumber_bot [Nonempty V] :
    harmoniousTotalChromaticNumber (⊥ : SimpleGraph V) = 1 :=
  harmoniousTotalChromaticNumber_eq_one_iff.mpr ⟨rfl, ‹_›⟩

theorem harmoniousTotalChromaticNumber_ne_two (G : SimpleGraph V) :
    harmoniousTotalChromaticNumber G ≠ 2 := by
  rw [show (2 : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 from rfl, ne_eq, harmoniousTotalChromaticNumber_eq_iff,
    harmoniousTotalColorable_two_iff, harmoniousTotalColorable_one_iff]
  rintro ⟨h, hne⟩; exact hne h

/-- Spanning-subgraph monotonicity: `H ≤ G → h_t(H) ≤ h_t(G)`. -/
theorem harmoniousTotalChromaticNumber_mono {H G : SimpleGraph V} (h : H ≤ G) :
    harmoniousTotalChromaticNumber H ≤ harmoniousTotalChromaticNumber G := by
  rw [harmoniousTotalChromaticNumber_def]; exact le_iInf₂ fun _ hn ↦
    (hn.anti_graph h).harmoniousTotalChromaticNumber_le

/-- Monotonicity along vertex-injective graph homomorphisms. -/
theorem harmoniousTotalChromaticNumber_le_of_injective_hom {H : SimpleGraph V}
    {G : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) :
    harmoniousTotalChromaticNumber H ≤ harmoniousTotalChromaticNumber G := by
  rw [harmoniousTotalChromaticNumber_def]; exact le_iInf₂ fun _ hn ↦
    (hn.of_injective_hom f hf).harmoniousTotalChromaticNumber_le

/-- Monotonicity along graph embeddings `H ↪g G`. -/
theorem Embedding.harmoniousTotalChromaticNumber_le {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H ↪g G) : harmoniousTotalChromaticNumber H ≤ harmoniousTotalChromaticNumber G :=
  harmoniousTotalChromaticNumber_le_of_injective_hom f.toHom f.injective

/-- Graph isomorphisms preserve the harmonious total chromatic number. -/
theorem Iso.harmoniousTotalChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : harmoniousTotalChromaticNumber G = harmoniousTotalChromaticNumber H :=
  le_antisymm (Embedding.harmoniousTotalChromaticNumber_le e.toEmbedding)
    (Embedding.harmoniousTotalChromaticNumber_le e.symm.toEmbedding)

theorem chromaticNumber_totalGraph_le_harmoniousTotalChromaticNumber (G : SimpleGraph V) :
    G.totalGraph.chromaticNumber ≤ harmoniousTotalChromaticNumber G := by
  rw [harmoniousTotalChromaticNumber_eq_subdivisionGraph, ← G.square_subdivisionGraph]
  exact G.subdivisionGraph.chromaticNumber_square_le_harmoniousChromaticNumber

theorem chromaticNumber_le_harmoniousTotalChromaticNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ harmoniousTotalChromaticNumber G :=
  G.chromaticNumber_le_chromaticNumber_totalGraph.trans
    (chromaticNumber_totalGraph_le_harmoniousTotalChromaticNumber G)

theorem chromaticNumber_lineGraph_le_harmoniousTotalChromaticNumber (G : SimpleGraph V) :
    G.lineGraph.chromaticNumber ≤ harmoniousTotalChromaticNumber G :=
  G.chromaticNumber_lineGraph_le_chromaticNumber_totalGraph.trans
    (chromaticNumber_totalGraph_le_harmoniousTotalChromaticNumber G)

theorem degree_add_one_le_harmoniousTotalChromaticNumber (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.degree v : ℕ∞) + 1 ≤ harmoniousTotalChromaticNumber G :=
  (G.degree_add_one_le_chromaticNumber_totalGraph v).trans
    (chromaticNumber_totalGraph_le_harmoniousTotalChromaticNumber G)

theorem maxDegree_add_one_le_harmoniousTotalChromaticNumber (G : SimpleGraph V) [Fintype V]
    [Nonempty V] [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) + 1 ≤ harmoniousTotalChromaticNumber G :=
  G.maxDegree_add_one_le_chromaticNumber_totalGraph.trans
    (chromaticNumber_totalGraph_le_harmoniousTotalChromaticNumber G)

theorem harmoniousTotalChromaticNumber_le_enatCard_sum (G : SimpleGraph V) :
    harmoniousTotalChromaticNumber G ≤ ENat.card (V ⊕ G.edgeSet) := by
  rw [harmoniousTotalChromaticNumber_eq_subdivisionGraph]
  exact G.subdivisionGraph.harmoniousChromaticNumber_le_enatCard

theorem harmoniousTotalChromaticNumber_le_natCard_sum [Finite V] (G : SimpleGraph V) :
    harmoniousTotalChromaticNumber G ≤ Nat.card V + Nat.card G.edgeSet := by
  simpa only [Nat.cast_add] using
    (harmoniousTotalColorable_natCard G).harmoniousTotalChromaticNumber_le

theorem enatCard_le_harmoniousTotalChromaticNumber_top :
    ENat.card V ≤ harmoniousTotalChromaticNumber (⊤ : SimpleGraph V) :=
  chromaticNumber_top_eq_enat_card.symm.le.trans
    ((chromaticNumber_le_chromaticNumber_totalGraph _).trans
      (chromaticNumber_totalGraph_le_harmoniousTotalChromaticNumber _))

theorem card_le_harmoniousTotalChromaticNumber_top [Fintype V] :
    (Fintype.card V : ℕ∞) ≤ harmoniousTotalChromaticNumber (⊤ : SimpleGraph V) := by
  rw [← ENat.card_eq_coe_fintype_card]; exact enatCard_le_harmoniousTotalChromaticNumber_top

end HarmoniousTotalChromaticNumber

/-! ### 3. Concrete Witnesses and Separation for Simple Graphs -/

section Witnesses

/-- The `1`-vertex complete graph `K_1` has harmonious total chromatic number `1`. -/
theorem harmoniousTotalChromaticNumber_top_fin_one :
    harmoniousTotalChromaticNumber (⊤ : SimpleGraph (Fin 1)) = 1 := by
  rw [show (⊤ : SimpleGraph (Fin 1)) = ⊥ from Subsingleton.elim _ _,
    harmoniousTotalChromaticNumber_bot]

/-- `K_2` (`⊤ : SimpleGraph (Fin 2)`) is not harmoniously total `2`-colorable. -/
theorem not_harmoniousTotalColorable_top_fin_two_two :
    ¬ HarmoniousTotalColorable (⊤ : SimpleGraph (Fin 2)) 2 := by
  intro h; have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  rw [harmoniousTotalColorable_two_iff.mp h] at hadj; exact hadj

/-- The `2`-vertex complete graph `K_2` has harmonious total chromatic number `3`. -/
theorem harmoniousTotalChromaticNumber_top_fin_two :
    harmoniousTotalChromaticNumber (⊤ : SimpleGraph (Fin 2)) = 3 := by
  refine (harmoniousTotalChromaticNumber_eq_iff (k := 2)).mpr
    ⟨?_, not_harmoniousTotalColorable_top_fin_two_two⟩
  have hedge : ∀ e : (⊤ : SimpleGraph (Fin 2)).edgeSet, e = ⟨s(0, 1), by decide⟩ := fun ⟨e, he⟩ ↦
    by induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> first | rfl | exact Subtype.ext Sym2.eq_swap | simp at he
  let col : Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet → Fin 3 := Sum.elim Fin.castSucc fun _ ↦ 2
  have hinj : Function.Injective col := by
    rintro (u | e₁) (v | e₂) h
    · exact congrArg Sum.inl (Fin.ext (by simpa [col] using congrArg Fin.val h))
    · fin_cases u <;> simp [col] at h
    · fin_cases v <;> simp [col] at h
    · rw [hedge e₁, hedge e₂]
  exact ⟨Coloring.mk col fun h ↦ hinj.ne h.ne, isHarmoniousTotalColoring_of_injective hinj⟩

/-- The proper `3`-total-coloring `pathGraphTotalColoring 3` of `P_3` is *not* harmonious. -/
theorem not_isHarmoniousTotalColoring_pathGraphTotalColoring_three :
    ¬ IsHarmoniousTotalColoring (pathGraph 3) (pathGraphTotalColoring 3) := by
  intro hc
  let e₀₁ : (pathGraph 3).edgeSet := ⟨s(0, 1), by decide⟩
  let e₁₂ : (pathGraph 3).edgeSet := ⟨s(1, 2), by decide⟩
  have hpair : s(pathGraphTotalColoring 3 (Sum.inl 0), pathGraphTotalColoring 3 (Sum.inr e₀₁)) =
      s(pathGraphTotalColoring 3 (Sum.inl 2), pathGraphTotalColoring 3 (Sum.inr e₁₂)) := by decide
  exact absurd
    (hc.eq_of_mem_of_sym2_eq (Sym2.mem_mk_left 0 1) (Sym2.mem_mk_right 1 2) hpair).1 (by decide)

/-- The `3`-vertex path `P_3` has `h_t(P_3) = 4`, separating `h_t` from `χ''(P_3) = 3`. -/
theorem harmoniousTotalChromaticNumber_pathGraph_three :
    harmoniousTotalChromaticNumber (pathGraph 3) = 4 := by
  let e₀₁ : (pathGraph 3).edgeSet := ⟨s(0, 1), by decide⟩
  let e₁₂ : (pathGraph 3).edgeSet := ⟨s(1, 2), by decide⟩
  refine (harmoniousTotalChromaticNumber_eq_iff (k := 3)).mpr ⟨?_, fun h3 ↦ ?_⟩
  · have hedge : ∀ e : (pathGraph 3).edgeSet, e = e₀₁ ∨ e = e₁₂ := fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> first
        | exact Or.inl rfl | exact Or.inl (Subtype.ext Sym2.eq_swap)
        | exact Or.inr rfl | exact Or.inr (Subtype.ext Sym2.eq_swap) | simp [pathGraph_adj] at he
    let col : Fin 3 ⊕ (pathGraph 3).edgeSet → Fin 4 := Sum.elim ![0, 2, 0] fun e ↦
      if (0 : Fin 3) ∈ (e : Sym2 (Fin 3)) then 1 else 3
    refine ⟨Coloring.mk col ?_, fun v₁ v₂ e₁ e₂ hv₁ hv₂ heq ↦ ?_⟩
    · rintro (u | e₁) (v | e₂) hadj
      · fin_cases u <;> fin_cases v <;> simp_all [col, pathGraph_adj]
      · rcases hedge e₂ with rfl | rfl <;> fin_cases u <;>
          simp_all [col, totalGraph_adj_inl_inr, e₀₁, e₁₂]
      · rcases hedge e₁ with rfl | rfl <;> fin_cases v <;>
          simp_all [col, totalGraph_adj_inr_inl, e₀₁, e₁₂]
      · rcases hedge e₁ with rfl | rfl <;> rcases hedge e₂ with rfl | rfl <;>
          simp_all [col, totalGraph_adj_inr_inr, e₀₁, e₁₂]
    · change s(col (Sum.inl v₁), col (Sum.inr e₁)) = s(col (Sum.inl v₂), col (Sum.inr e₂)) at heq
      rcases hedge e₁ with rfl | rfl <;> rcases hedge e₂ with rfl | rfl <;>
        (fin_cases v₁ <;> fin_cases v₂ <;> simp_all [col, e₀₁, e₁₂])
  · obtain ⟨_, hc⟩ := h3
    have hsub :=
      hc.isHarmoniousColoring_subdivision.harmoniousColorable.natCard_edgeSet_le_choose_two
    let f : Fin 4 → (pathGraph 3).subdivisionGraph.edgeSet
      | 0 => ⟨s(Sum.inl 0, Sum.inr e₀₁), Sym2.mem_mk_left 0 1⟩
      | 1 => ⟨s(Sum.inl 1, Sum.inr e₀₁), Sym2.mem_mk_right 0 1⟩
      | 2 => ⟨s(Sum.inl 1, Sum.inr e₁₂), Sym2.mem_mk_left 1 2⟩
      | 3 => ⟨s(Sum.inl 2, Sum.inr e₁₂), Sym2.mem_mk_right 1 2⟩
    have hcard := Nat.card_le_card_of_injective f fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
        dsimp only [f, e₀₁, e₁₂] at hij; rw [Subtype.ext_iff, Sym2.eq_iff] at hij; simp at hij)
    rw [Nat.card_fin] at hcard; rw [Fintype.card_fin] at hsub
    change Nat.card ↑(pathGraph 3).subdivisionGraph.edgeSet ≤ 3 at hsub; omega

end Witnesses

end SimpleGraph

namespace Graph

open _root_.Graph
open scoped _root_.Graph

/-! ### 4. Multigraph Subdivision Graphs -/

section SubdivisionGraph

variable {α β α' β' : Type*}

/-- The *subdivision graph* $S(G)$ of a multigraph `G : Graph α β` on `V(G) ⊕ E(G)`:
`V(G)` and `E(G)` are independent sets, and `Sum.inl v` is adjacent to `Sum.inr e` iff
`G.Inc e.1 v.1`. -/
def subdivisionGraph (G : Graph α β) : _root_.SimpleGraph (V(G) ⊕ E(G)) where
  Adj | Sum.inl _, Sum.inl _ => False | Sum.inl v, Sum.inr e => G.Inc e.1 v.1
      | Sum.inr e, Sum.inl v => G.Inc e.1 v.1 | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | e₁) (v | e₂) h <;> exact h⟩
  loopless := ⟨by rintro (v | e) h <;> exact h⟩

theorem subdivisionGraph_adj_def (G : Graph α β) (x y : V(G) ⊕ E(G)) :
    (subdivisionGraph G).Adj x y ↔ match x, y with
      | Sum.inl _, Sum.inl _ => False | Sum.inl v, Sum.inr e => G.Inc e.1 v.1
      | Sum.inr e, Sum.inl v => G.Inc e.1 v.1 | Sum.inr _, Sum.inr _ => False := by rfl

@[simp, grind =] theorem subdivisionGraph_adj_inl_inl {G : Graph α β} {u v : V(G)} :
    (subdivisionGraph G).Adj (Sum.inl u) (Sum.inl v) ↔ False := by rfl

@[simp, grind =] theorem subdivisionGraph_adj_inl_inr {G : Graph α β} {v : V(G)} {e : E(G)} :
    (subdivisionGraph G).Adj (Sum.inl v) (Sum.inr e) ↔ G.Inc e.1 v.1 := by rfl

@[simp, grind =] theorem subdivisionGraph_adj_inr_inl {G : Graph α β} {e : E(G)} {v : V(G)} :
    (subdivisionGraph G).Adj (Sum.inr e) (Sum.inl v) ↔ G.Inc e.1 v.1 := by rfl

@[simp, grind =] theorem subdivisionGraph_adj_inr_inr {G : Graph α β} {e₁ e₂ : E(G)} :
    (subdivisionGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) ↔ False := by rfl

theorem isBipartite_subdivisionGraph (G : Graph α β) : (subdivisionGraph G).IsBipartite :=
  ⟨_root_.SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1))
    (by rintro (u | e₁) (v | e₂) h <;> simp at h ⊢)⟩

/-- The square of `subdivisionGraph G` equals the multigraph total graph `G.totalGraph`. -/
@[simp] theorem square_subdivisionGraph (G : Graph α β) :
    (subdivisionGraph G).square = G.totalGraph := by
  ext (u | e₁) (v | e₂)
  · simp only [_root_.SimpleGraph.square_adj_iff, subdivisionGraph_adj_inl_inl, false_or,
      totalGraph_adj_inl_inl]
    refine ⟨fun ⟨hne, w, hw₁, hw₂⟩ ↦ ⟨fun h ↦ hne (congrArg Sum.inl h), ?_⟩,
      fun ⟨hne, e, he⟩ ↦ ⟨fun h ↦ hne (Sum.inl.inj h), Sum.inr ⟨e, he.edge_mem⟩,
        he.inc_left, he.inc_right⟩⟩
    rcases w with _ | e; · simp at hw₁
    obtain ⟨z, hz⟩ := (hw₁ : G.Inc e.1 u.1)
    rcases (hw₂ : G.Inc e.1 v.1).eq_or_eq_of_isLink hz with hvu | rfl
    exacts [(hne (congrArg Sum.inl (Subtype.ext hvu.symm))).elim, hz.adj]
  · simp only [_root_.SimpleGraph.square_adj_iff, subdivisionGraph_adj_inl_inr,
      totalGraph_adj_inl_inr]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun ⟨w, hw₁, hw₂⟩ ↦ by rcases w with _ | _ <;> simp at hw₁ hw₂,
      fun h ↦ ⟨by simp, Or.inl h⟩⟩
  · simp only [_root_.SimpleGraph.square_adj_iff, subdivisionGraph_adj_inr_inl,
      totalGraph_adj_inr_inl]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun ⟨w, hw₁, hw₂⟩ ↦ by rcases w with _ | _ <;> simp at hw₁ hw₂,
      fun h ↦ ⟨by simp, Or.inl h⟩⟩
  · simp only [_root_.SimpleGraph.square_adj_iff, subdivisionGraph_adj_inr_inr, false_or,
      totalGraph_adj_inr_inr, lineGraph_adj]
    exact ⟨fun ⟨hne, w, hw₁, hw₂⟩ ↦ ⟨fun h ↦ hne (congrArg Sum.inr h),
        by rcases w with v | _; exacts [⟨v.1, hw₁, hw₂⟩, absurd hw₁ (by simp)]⟩,
      fun ⟨hne, x, hx₁, hx₂⟩ ↦ ⟨fun h ↦ hne (Sum.inr.inj h), Sum.inl ⟨x, hx₁.vertex_mem⟩,
        hx₁, hx₂⟩⟩

theorem subdivisionGraph_le_totalGraph (G : Graph α β) : subdivisionGraph G ≤ G.totalGraph :=
  square_subdivisionGraph G ▸ (subdivisionGraph G).le_square

/-- Lift a multigraph isomorphism `G.Iso G'` to an isomorphism between subdivision graphs. -/
def Iso.subdivisionGraph {G : Graph α β} {G' : Graph α' β'} (f : G.Iso G') :
    subdivisionGraph G ≃g subdivisionGraph G' where
  toEquiv := Equiv.sumCongr f.vertexEquiv f.edgeEquiv
  map_rel_iff' := by
    rintro (u | e₁) (v | e₂) <;> simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      subdivisionGraph_adj_inl_inl, subdivisionGraph_adj_inl_inr, subdivisionGraph_adj_inr_inl,
      subdivisionGraph_adj_inr_inr]
    exacts [f.map_inc_iff e₂ u, f.map_inc_iff e₁ v]

@[simp, grind =] theorem Iso.subdivisionGraph_apply_inl {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') (v : V(G)) :
    Iso.subdivisionGraph f (Sum.inl v) = Sum.inl (f.vertexEquiv v) := by rfl

@[simp, grind =] theorem Iso.subdivisionGraph_apply_inr {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') (e : E(G)) :
    Iso.subdivisionGraph f (Sum.inr e) = Sum.inr (f.edgeEquiv e) := by rfl

@[simp, grind =] theorem Iso.subdivisionGraph_symm_apply_inl {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') (v : V(G')) :
    (Iso.subdivisionGraph f).symm (Sum.inl v) = Sum.inl (f.vertexEquiv.symm v) := by rfl

@[simp, grind =] theorem Iso.subdivisionGraph_symm_apply_inr {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') (e : E(G')) :
    (Iso.subdivisionGraph f).symm (Sum.inr e) = Sum.inr (f.edgeEquiv.symm e) := by rfl

private lemma ofSimpleGraph_inc_iff' {H : _root_.SimpleGraph α} {e : E(ofSimpleGraph H)}
    {x : α} : (ofSimpleGraph H).Inc e.1 x ↔ x ∈ e.1 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨u, v, huv⟩ := (ofSimpleGraph H).exists_isLink_of_mem_edgeSet e.2
    rw [(ofSimpleGraph_isLink _ _ _ _).mp huv |>.1]
    rcases h.eq_or_eq_of_isLink huv with rfl | rfl
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
  · obtain ⟨y, heq⟩ := Sym2.mem_iff_exists.mp hx
    exact ((ofSimpleGraph_isLink H e.1 x y).mpr
      ⟨heq, by simpa only [edgeSet_ofSimpleGraph] using e.2⟩).inc_left

/-- Canonical isomorphism `(Graph.ofSimpleGraph H).subdivisionGraph ≃g H.subdivisionGraph`. -/
def subdivisionGraphOfSimpleGraphIso (H : _root_.SimpleGraph α) :
    subdivisionGraph (ofSimpleGraph H) ≃g H.subdivisionGraph where
  toEquiv := Equiv.sumCongr
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, by simp⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    (lineGraphOfSimpleGraphIso H).toEquiv
  map_rel_iff' := by
    rintro (u | e₁) (v | e₂)
    · simp
    · change u.1 ∈ ((lineGraphOfSimpleGraphIso H e₂) : Sym2 α) ↔ (ofSimpleGraph H).Inc e₂.1 u.1
      rw [coe_lineGraphOfSimpleGraphIso_apply, ofSimpleGraph_inc_iff']
    · change v.1 ∈ ((lineGraphOfSimpleGraphIso H e₁) : Sym2 α) ↔ (ofSimpleGraph H).Inc e₁.1 v.1
      rw [coe_lineGraphOfSimpleGraphIso_apply, ofSimpleGraph_inc_iff']
    · simp

@[simp, grind =] theorem subdivisionGraphOfSimpleGraphIso_apply_inl (H : _root_.SimpleGraph α)
    (v : V(ofSimpleGraph H)) :
    subdivisionGraphOfSimpleGraphIso H (Sum.inl v) = Sum.inl v.1 := by rfl

@[simp, grind =] theorem subdivisionGraphOfSimpleGraphIso_apply_inr (H : _root_.SimpleGraph α)
    (e : E(ofSimpleGraph H)) : subdivisionGraphOfSimpleGraphIso H (Sum.inr e) =
      Sum.inr (lineGraphOfSimpleGraphIso H e) := by rfl

@[simp, grind =] theorem subdivisionGraphOfSimpleGraphIso_symm_apply_inl
    (H : _root_.SimpleGraph α) (v : α) :
    (subdivisionGraphOfSimpleGraphIso H).symm (Sum.inl v) = Sum.inl ⟨v, by simp⟩ := by rfl

@[simp, grind =] theorem subdivisionGraphOfSimpleGraphIso_symm_apply_inr
    (H : _root_.SimpleGraph α) (e : H.edgeSet) :
    (subdivisionGraphOfSimpleGraphIso H).symm (Sum.inr e) =
      Sum.inr ((lineGraphOfSimpleGraphIso H).symm e) := by rfl

/-- Lift a homomorphism `φ : G.Hom G'` to `subdivisionGraph G →g subdivisionGraph G'`. -/
def Hom.subdivisionGraph {G : Graph α β} {G' : Graph α' β'} (φ : G.Hom G') :
    subdivisionGraph G →g subdivisionGraph G' where
  toFun := Sum.map φ.vertexFun φ.edgeFun
  map_rel' := by
    rintro (u | e₁) (v | e₂) hadj
    · simp at hadj
    · simpa only [Sum.map_inl, Sum.map_inr, subdivisionGraph_adj_inl_inr] using φ.map_inc_coe hadj
    · simpa only [Sum.map_inr, Sum.map_inl, subdivisionGraph_adj_inr_inl] using φ.map_inc_coe hadj
    · simp at hadj

@[simp, grind =] theorem Hom.subdivisionGraph_apply_inl {G : Graph α β} {G' : Graph α' β'}
    (φ : G.Hom G') (v : V(G)) :
    Hom.subdivisionGraph φ (Sum.inl v) = Sum.inl (φ.vertexFun v) := by rfl

@[simp, grind =] theorem Hom.subdivisionGraph_apply_inr {G : Graph α β} {G' : Graph α' β'}
    (φ : G.Hom G') (e : E(G)) :
    Hom.subdivisionGraph φ (Sum.inr e) = Sum.inr (φ.edgeFun e) := by rfl

theorem Hom.subdivisionGraph_injective {G : Graph α β} {G' : Graph α' β'} {φ : G.Hom G'}
    (hv : Function.Injective φ.vertexFun) (he : Function.Injective φ.edgeFun) :
    Function.Injective (Hom.subdivisionGraph φ) := hv.sumMap he

/-- Lift a vertex- and edge-injective multigraph homomorphism `φ : G.Hom G'` to
`G.totalGraph →g G'.totalGraph`. -/
def Hom.totalGraph {G : Graph α β} {G' : Graph α' β'} (φ : G.Hom G')
    (hv : Function.Injective φ.vertexFun) (he : Function.Injective φ.edgeFun) :
    G.totalGraph →g G'.totalGraph where
  toFun := Sum.map φ.vertexFun φ.edgeFun
  map_rel' := by
    rintro (u | e₁) (v | e₂) hadj
    · obtain ⟨hne, hadj'⟩ := totalGraph_adj_inl_inl.mp hadj
      exact totalGraph_adj_inl_inl.mpr ⟨fun h ↦ hne (hv h), φ.map_adj_coe hadj'⟩
    · exact totalGraph_adj_inl_inr.mpr (φ.map_inc_coe (totalGraph_adj_inl_inr.mp hadj))
    · exact totalGraph_adj_inr_inl.mpr (φ.map_inc_coe (totalGraph_adj_inr_inl.mp hadj))
    · obtain ⟨hne, x, hx₁, hx₂⟩ := lineGraph_adj.mp (totalGraph_adj_inr_inr.mp hadj)
      exact totalGraph_adj_inr_inr.mpr (lineGraph_adj.mpr ⟨fun h ↦ hne (he h),
        (φ.vertexFun ⟨x, hx₁.vertex_mem⟩).1, φ.map_inc hx₁, φ.map_inc hx₂⟩)

@[simp, grind =] theorem Hom.totalGraph_apply_inl {G : Graph α β} {G' : Graph α' β'}
    (φ : G.Hom G') (hv : Function.Injective φ.vertexFun) (he : Function.Injective φ.edgeFun)
    (v : V(G)) : Hom.totalGraph φ hv he (Sum.inl v) = Sum.inl (φ.vertexFun v) := by rfl

@[simp, grind =] theorem Hom.totalGraph_apply_inr {G : Graph α β} {G' : Graph α' β'}
    (φ : G.Hom G') (hv : Function.Injective φ.vertexFun) (he : Function.Injective φ.edgeFun)
    (e : E(G)) : Hom.totalGraph φ hv he (Sum.inr e) = Sum.inr (φ.edgeFun e) := by rfl

theorem Hom.totalGraph_injective {G : Graph α β} {G' : Graph α' β'} (φ : G.Hom G')
    (hv : Function.Injective φ.vertexFun) (he : Function.Injective φ.edgeFun) :
    Function.Injective (Hom.totalGraph φ hv he) := hv.sumMap he

private lemma hom_ofLE_vertexFun_injective {H G : Graph α β} (h : H ≤ G) :
    Function.Injective (_root_.Graph.Hom.ofLE h).vertexFun := fun _ _ heq ↦
  Subtype.ext (by simpa only [_root_.Graph.Hom.ofLE_vertexFun] using congrArg Subtype.val heq)

private lemma hom_ofLE_edgeFun_injective {H G : Graph α β} (h : H ≤ G) :
    Function.Injective (_root_.Graph.Hom.ofLE h).edgeFun := fun _ _ heq ↦
  Subtype.ext (by simpa only [_root_.Graph.Hom.ofLE_edgeFun] using congrArg Subtype.val heq)

/-- Inclusion homomorphism `H.totalGraph →g G.totalGraph` induced by a subgraph `H ≤ G`. -/
def totalGraphHomOfLE {H G : Graph α β} (h : H ≤ G) : H.totalGraph →g G.totalGraph :=
  Hom.totalGraph (_root_.Graph.Hom.ofLE h)
    (hom_ofLE_vertexFun_injective h) (hom_ofLE_edgeFun_injective h)

@[simp, grind =] theorem totalGraphHomOfLE_apply_inl {H G : Graph α β} (h : H ≤ G) (v : V(H)) :
    totalGraphHomOfLE h (Sum.inl v) = Sum.inl ⟨v.1, h.vertexSet_mono v.2⟩ :=
  congrArg Sum.inl (Subtype.ext (by simp))

@[simp, grind =] theorem totalGraphHomOfLE_apply_inr {H G : Graph α β} (h : H ≤ G) (e : E(H)) :
    totalGraphHomOfLE h (Sum.inr e) = Sum.inr ⟨e.1, h.edgeSet_mono e.2⟩ :=
  congrArg Sum.inr (Subtype.ext (by simp))

end SubdivisionGraph

/-! ### 5. Multigraph Harmonious Total Colorings -/

section HarmoniousTotalColoring

variable {α β α' β' γ δ : Type*}

/-- A proper total coloring `c : G.totalGraph.Coloring γ` of a multigraph `G` is *harmonious* if
distinct incident vertex–edge pairs `(v, e)` (`G.Inc e.1 v.1`) receive distinct unordered pairs of
colors `s(c (Sum.inl v), c (Sum.inr e))`. -/
def IsHarmoniousTotalColoring (G : Graph α β) (c : G.totalGraph.Coloring γ) : Prop :=
  ∀ ⦃v₁ v₂ : V(G)⦄ ⦃e₁ e₂ : E(G)⦄, G.Inc e₁.1 v₁.1 → G.Inc e₂.1 v₂.1 →
    s(c (Sum.inl v₁), c (Sum.inr e₁)) = s(c (Sum.inl v₂), c (Sum.inr e₂)) →
      v₁ = v₂ ∧ e₁ = e₂

lemma isHarmoniousTotalColoring_def (G : Graph α β) (c : G.totalGraph.Coloring γ) :
    IsHarmoniousTotalColoring G c = ∀ ⦃v₁ v₂ : V(G)⦄ ⦃e₁ e₂ : E(G)⦄,
      G.Inc e₁.1 v₁.1 → G.Inc e₂.1 v₂.1 →
        s(c (Sum.inl v₁), c (Sum.inr e₁)) = s(c (Sum.inl v₂), c (Sum.inr e₂)) →
          v₁ = v₂ ∧ e₁ = e₂ := by rfl

@[grind =] theorem isHarmoniousTotalColoring_iff {G : Graph α β} {c : G.totalGraph.Coloring γ} :
    IsHarmoniousTotalColoring G c ↔
      ∀ ⦃v₁ v₂ : V(G)⦄ ⦃e₁ e₂ : E(G)⦄, G.Inc e₁.1 v₁.1 → G.Inc e₂.1 v₂.1 →
        s(c (Sum.inl v₁), c (Sum.inr e₁)) = s(c (Sum.inl v₂), c (Sum.inr e₂)) →
          v₁ = v₂ ∧ e₁ = e₂ := by rfl

theorem IsHarmoniousTotalColoring.eq_of_inc_of_sym2_eq {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c)
    {v₁ v₂ : V(G)} {e₁ e₂ : E(G)} (hv₁ : G.Inc e₁.1 v₁.1) (hv₂ : G.Inc e₂.1 v₂.1)
    (heq : s(c (Sum.inl v₁), c (Sum.inr e₁)) = s(c (Sum.inl v₂), c (Sum.inr e₂))) :
    v₁ = v₂ ∧ e₁ = e₂ := hc hv₁ hv₂ heq

/-- Restrict a harmonious total coloring of `G` to a proper coloring of `subdivisionGraph G`. -/
def IsHarmoniousTotalColoring.toSubdivisionColoring {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (_hc : IsHarmoniousTotalColoring G c) :
    (subdivisionGraph G).Coloring γ :=
  c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G))

lemma IsHarmoniousTotalColoring.toSubdivisionColoring_def {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c) :
    hc.toSubdivisionColoring =
      c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G)) := by rfl

@[simp, grind =] theorem IsHarmoniousTotalColoring.toSubdivisionColoring_apply {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c) (x : V(G) ⊕ E(G)) :
    hc.toSubdivisionColoring x = c x := by rfl

theorem IsHarmoniousTotalColoring.coe_toSubdivisionColoring {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c) :
    (hc.toSubdivisionColoring : V(G) ⊕ E(G) → γ) = c := by rfl

/-- A total coloring of a multigraph `G` is harmonious iff its restriction to `subdivisionGraph G`
is harmoniously vertex-colored. -/
theorem isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision {G : Graph α β}
    {c : G.totalGraph.Coloring γ} : IsHarmoniousTotalColoring G c ↔
      (subdivisionGraph G).IsHarmoniousColoring
        (c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G))) :=
  isHarmoniousTotalColoring_iff.trans (isHarmoniousColoring_bipartite_iff
    (R := fun (v : V(G)) (e : E(G)) ↦ G.Inc e.1 v.1) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ subdivisionGraph_adj_inl_inr)
    (c := c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G)))).symm

theorem IsHarmoniousTotalColoring.isHarmoniousColoring_subdivision {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c) :
    (subdivisionGraph G).IsHarmoniousColoring hc.toSubdivisionColoring :=
  isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision.mp hc

/-- Upgrade a harmonious coloring of `subdivisionGraph G` to `G.totalGraph`. -/
def subdivisionColoringToTotalColoring (G : Graph α β) {c : (subdivisionGraph G).Coloring γ}
    (hc : (subdivisionGraph G).IsHarmoniousColoring c) : G.totalGraph.Coloring γ :=
  _root_.SimpleGraph.Coloring.mk c
    fun h ↦ hc.ne_of_square_adj ((square_subdivisionGraph G).symm ▸ h)

lemma subdivisionColoringToTotalColoring_def (G : Graph α β) {c : (subdivisionGraph G).Coloring γ}
    (hc : (subdivisionGraph G).IsHarmoniousColoring c) :
    subdivisionColoringToTotalColoring G hc = _root_.SimpleGraph.Coloring.mk c
      fun h ↦ hc.ne_of_square_adj ((square_subdivisionGraph G).symm ▸ h) := by rfl

@[simp, grind =] theorem subdivisionColoringToTotalColoring_apply (G : Graph α β)
    {c : (subdivisionGraph G).Coloring γ} (hc : (subdivisionGraph G).IsHarmoniousColoring c)
    (x : V(G) ⊕ E(G)) : subdivisionColoringToTotalColoring G hc x = c x := by rfl

theorem coe_subdivisionColoringToTotalColoring (G : Graph α β)
    {c : (subdivisionGraph G).Coloring γ} (hc : (subdivisionGraph G).IsHarmoniousColoring c) :
    (subdivisionColoringToTotalColoring G hc : V(G) ⊕ E(G) → γ) = c := by rfl

theorem isHarmoniousTotalColoring_subdivisionColoringToTotalColoring (G : Graph α β)
    {c : (subdivisionGraph G).Coloring γ} (hc : (subdivisionGraph G).IsHarmoniousColoring c) :
    IsHarmoniousTotalColoring G (subdivisionColoringToTotalColoring G hc) :=
  isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision.mpr (by
    rwa [show (subdivisionColoringToTotalColoring G hc).comap
      (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G)) = c from by ext x; rfl])

theorem isHarmoniousTotalColoring_recolorOfEmbedding_iff {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (f : γ ↪ δ) :
    IsHarmoniousTotalColoring G (G.totalGraph.recolorOfEmbedding f c) ↔
      IsHarmoniousTotalColoring G c := by
  have happ : ∀ x, G.totalGraph.recolorOfEmbedding f c x = f (c x) := fun _ ↦ rfl
  simp only [isHarmoniousTotalColoring_iff, happ, ← Sym2.map_mk f,
    (Sym2.map.injective f.injective).eq_iff]

theorem IsHarmoniousTotalColoring.recolorOfEmbedding {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c) (f : γ ↪ δ) :
    IsHarmoniousTotalColoring G (G.totalGraph.recolorOfEmbedding f c) :=
  (isHarmoniousTotalColoring_recolorOfEmbedding_iff f).mpr hc

theorem isHarmoniousTotalColoring_recolorOfEquiv_iff {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (f : γ ≃ δ) :
    IsHarmoniousTotalColoring G (G.totalGraph.recolorOfEquiv f c) ↔
      IsHarmoniousTotalColoring G c :=
  isHarmoniousTotalColoring_recolorOfEmbedding_iff f.toEmbedding

theorem IsHarmoniousTotalColoring.recolorOfEquiv {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c) (f : γ ≃ δ) :
    IsHarmoniousTotalColoring G (G.totalGraph.recolorOfEquiv f c) :=
  (isHarmoniousTotalColoring_recolorOfEquiv_iff f).mpr hc

/-- Pullback of a harmonious total coloring along a vertex- and edge-injective multigraph
homomorphism. -/
theorem IsHarmoniousTotalColoring.comap_of_injective {H : Graph α' β'} {G : Graph α β}
    {φ : H.Hom G} {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c)
    (hv : Function.Injective φ.vertexFun) (he : Function.Injective φ.edgeFun) :
    IsHarmoniousTotalColoring H (c.comap (Hom.totalGraph φ hv he)) := by
  rw [isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision]
  exact (show (c.comap (Hom.totalGraph φ hv he)).comap
      (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph H)) =
    (c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G))).comap
      (Hom.subdivisionGraph φ) from by ext (v | e) <;> rfl) ▸
    hc.isHarmoniousColoring_subdivision.comap_of_injective (Hom.subdivisionGraph_injective hv he)

theorem IsHarmoniousTotalColoring.mono {H G : Graph α β} (h : H ≤ G)
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c) :
    IsHarmoniousTotalColoring H (c.comap (totalGraphHomOfLE h)) :=
  hc.comap_of_injective (hom_ofLE_vertexFun_injective h) (hom_ofLE_edgeFun_injective h)

theorem Iso.isHarmoniousTotalColoring_comap_iff {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') {c : G'.totalGraph.Coloring γ} :
    IsHarmoniousTotalColoring G (c.comap f.totalGraph.toHom) ↔ IsHarmoniousTotalColoring G' c := by
  rw [isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision,
    isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision,
    show (c.comap f.totalGraph.toHom).comap
        (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G)) =
      (c.comap (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph G'))).comap
        (Iso.subdivisionGraph f).toHom from by
      ext (v | e) <;> simp [_root_.Graph.Iso.totalGraph_apply_inl,
        _root_.Graph.Iso.totalGraph_apply_inr],
    _root_.SimpleGraph.Iso.isHarmoniousColoring_comap_iff]

theorem isHarmoniousTotalColoring_ofSimpleGraph_iff (H : _root_.SimpleGraph α)
    {c : H.totalGraph.Coloring γ} : IsHarmoniousTotalColoring (ofSimpleGraph H)
      (c.comap (totalGraphOfSimpleGraphIso H).toHom) ↔
        PaperLib.SimpleGraph.IsHarmoniousTotalColoring H c := by
  rw [isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision,
    PaperLib.SimpleGraph.isHarmoniousTotalColoring_iff_isHarmoniousColoring_subdivision,
    show (c.comap (totalGraphOfSimpleGraphIso H).toHom).comap
        (_root_.SimpleGraph.Hom.ofLE (subdivisionGraph_le_totalGraph (ofSimpleGraph H))) =
      (c.comap (_root_.SimpleGraph.Hom.ofLE
        (PaperLib.SimpleGraph.subdivisionGraph_le_totalGraph H))).comap
        (subdivisionGraphOfSimpleGraphIso H).toHom from by ext (v | e) <;> simp,
    _root_.SimpleGraph.Iso.isHarmoniousColoring_comap_iff]

theorem IsHarmoniousTotalColoring.inl_ne_of_adj {G : Graph α β} {c : G.totalGraph.Coloring γ}
    (_hc : IsHarmoniousTotalColoring G c) {u v : V(G)} (hne : u ≠ v) (h : G.Adj u.1 v.1) :
    c (Sum.inl u) ≠ c (Sum.inl v) := c.valid (totalGraph_adj_inl_inl.mpr ⟨hne, h⟩)

theorem IsHarmoniousTotalColoring.ne_of_inc {G : Graph α β} {c : G.totalGraph.Coloring γ}
    (_hc : IsHarmoniousTotalColoring G c) {v : V(G)} {e : E(G)} (hv : G.Inc e.1 v.1) :
    c (Sum.inl v) ≠ c (Sum.inr e) := c.valid (totalGraph_adj_inl_inr.mpr hv)

theorem IsHarmoniousTotalColoring.inr_ne_of_lineGraph_adj {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (_hc : IsHarmoniousTotalColoring G c) {e₁ e₂ : E(G)}
    (h : G.lineGraph.Adj e₁ e₂) : c (Sum.inr e₁) ≠ c (Sum.inr e₂) :=
  c.valid (totalGraph_adj_inr_inr.mpr h)

end HarmoniousTotalColoring

/-! ### 6. Multigraph Harmonious Total Colorability and Chromatic Number -/

section HarmoniousTotalColorable

variable {α β α' β' γ : Type*}

/-- A multigraph `G` is *harmoniously total `k`-colorable* if it admits a harmonious proper total
coloring with palette `Fin k`. -/
def HarmoniousTotalColorable (G : Graph α β) (k : ℕ) : Prop :=
  ∃ c : G.totalGraph.Coloring (Fin k), IsHarmoniousTotalColoring G c

lemma harmoniousTotalColorable_def (G : Graph α β) (k : ℕ) : HarmoniousTotalColorable G k =
    ∃ c : G.totalGraph.Coloring (Fin k), IsHarmoniousTotalColoring G c := by rfl

@[grind =] theorem harmoniousTotalColorable_iff {G : Graph α β} {k : ℕ} :
    HarmoniousTotalColorable G k ↔
      ∃ c : G.totalGraph.Coloring (Fin k), IsHarmoniousTotalColoring G c := by rfl

theorem harmoniousTotalColorable_iff_subdivisionGraph {G : Graph α β} {k : ℕ} :
    HarmoniousTotalColorable G k ↔ (subdivisionGraph G).HarmoniousColorable k := by
  rw [harmoniousTotalColorable_iff, _root_.SimpleGraph.harmoniousColorable_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ ⟨hc.toSubdivisionColoring, hc.isHarmoniousColoring_subdivision⟩,
    fun ⟨_, hc⟩ ↦ ⟨subdivisionColoringToTotalColoring G hc,
      isHarmoniousTotalColoring_subdivisionColoringToTotalColoring G hc⟩⟩

theorem HarmoniousTotalColorable.colorable_totalGraph {G : Graph α β} {k : ℕ}
    (h : HarmoniousTotalColorable G k) : G.totalGraph.Colorable k := let ⟨c, _⟩ := h; ⟨c⟩

theorem HarmoniousTotalColorable.mono {G : Graph α β} {k m : ℕ} (hkm : k ≤ m)
    (h : HarmoniousTotalColorable G k) : HarmoniousTotalColorable G m :=
  harmoniousTotalColorable_iff_subdivisionGraph.mpr
    ((harmoniousTotalColorable_iff_subdivisionGraph.mp h).mono hkm)

theorem HarmoniousTotalColorable.anti_graph {H G : Graph α β} (h : H ≤ G) {k : ℕ}
    (hc : HarmoniousTotalColorable G k) : HarmoniousTotalColorable H k :=
  let ⟨_, hc⟩ := hc; ⟨_, hc.mono h⟩

theorem HarmoniousTotalColorable.of_injective_hom {H : Graph α' β'} {G : Graph α β}
    (φ : H.Hom G) (hv : Function.Injective φ.vertexFun) (he : Function.Injective φ.edgeFun)
    {k : ℕ} (hc : HarmoniousTotalColorable G k) : HarmoniousTotalColorable H k :=
  let ⟨_, hc⟩ := hc; ⟨_, hc.comap_of_injective hv he⟩

theorem Iso.harmoniousTotalColorable_iff {G : Graph α β} {G' : Graph α' β'} (f : G.Iso G')
    {k : ℕ} : HarmoniousTotalColorable G k ↔ HarmoniousTotalColorable G' k := by
  rw [harmoniousTotalColorable_iff_subdivisionGraph,
    harmoniousTotalColorable_iff_subdivisionGraph]
  exact (Iso.subdivisionGraph f).harmoniousColorable_iff

theorem harmoniousTotalColorable_ofSimpleGraph_iff (H : _root_.SimpleGraph α) (k : ℕ) :
    HarmoniousTotalColorable (ofSimpleGraph H) k ↔
      PaperLib.SimpleGraph.HarmoniousTotalColorable H k := by
  rw [harmoniousTotalColorable_iff_subdivisionGraph,
    PaperLib.SimpleGraph.harmoniousTotalColorable_iff_subdivisionGraph]
  exact (subdivisionGraphOfSimpleGraphIso H).harmoniousColorable_iff

theorem HarmoniousTotalColorable.exists_coloring_le_card [Fintype γ] {G : Graph α β} {k : ℕ}
    (h : HarmoniousTotalColorable G k) (hk : k ≤ Fintype.card γ) :
    ∃ c : G.totalGraph.Coloring γ, IsHarmoniousTotalColoring G c :=
  let ⟨_, hc⟩ := (harmoniousTotalColorable_iff_subdivisionGraph.mp h).exists_coloring_le_card hk
  ⟨subdivisionColoringToTotalColoring G hc,
    isHarmoniousTotalColoring_subdivisionColoringToTotalColoring G hc⟩

theorem HarmoniousTotalColorable.exists_coloring_card_eq [Fintype γ] {G : Graph α β} {k : ℕ}
    (h : HarmoniousTotalColorable G k) (hk : Fintype.card γ = k) :
    ∃ c : G.totalGraph.Coloring γ, IsHarmoniousTotalColoring G c :=
  h.exists_coloring_le_card hk.symm.le

theorem IsHarmoniousTotalColoring.harmoniousTotalColorable [Fintype γ] {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c) :
    HarmoniousTotalColorable G (Fintype.card γ) :=
  harmoniousTotalColorable_iff_subdivisionGraph.mpr
    hc.isHarmoniousColoring_subdivision.harmoniousColorable

theorem IsHarmoniousTotalColoring.harmoniousTotalColorable_natCard [Finite γ] {G : Graph α β}
    {c : G.totalGraph.Coloring γ} (hc : IsHarmoniousTotalColoring G c) :
    HarmoniousTotalColorable G (Nat.card γ) :=
  harmoniousTotalColorable_iff_subdivisionGraph.mpr
    hc.isHarmoniousColoring_subdivision.harmoniousColorable_natCard

theorem harmoniousTotalColorable_natCard (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    HarmoniousTotalColorable G (Nat.card V(G) + Nat.card E(G)) := by
  have : Finite (V(G) ⊕ E(G)) := inferInstance
  rw [← Nat.card_sum, harmoniousTotalColorable_iff_subdivisionGraph]
  exact (subdivisionGraph G).harmoniousColorable_natCard

private lemma isEmpty_edgeSet_of_isEmpty_vertexSet {G : Graph α β} [IsEmpty V(G)] :
    IsEmpty E(G) :=
  ⟨fun e ↦ let ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    isEmptyElim (⟨x, hxy.left_mem⟩ : V(G))⟩

private lemma subdivisionGraph_eq_bot_iff {G : Graph α β} :
    subdivisionGraph G = ⊥ ↔ E(G) = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext e; simp only [Set.mem_empty_iff_false, iff_false]; intro he
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    have hsub : (subdivisionGraph G).Adj (Sum.inl ⟨x, hxy.left_mem⟩) (Sum.inr ⟨e, he⟩) :=
      hxy.inc_left
    rwa [h] at hsub
  · ext (u | e₁) (v | e₂) <;> simp_all [subdivisionGraph_adj_def]

theorem HarmoniousTotalColorable.of_isEmpty (G : Graph α β) [IsEmpty V(G)] (k : ℕ) :
    HarmoniousTotalColorable G k :=
  let _ : IsEmpty E(G) := isEmpty_edgeSet_of_isEmpty_vertexSet
  harmoniousTotalColorable_iff_subdivisionGraph.mpr
    (_root_.SimpleGraph.HarmoniousColorable.of_isEmpty (subdivisionGraph G) k)

theorem harmoniousTotalColorable_zero_iff {G : Graph α β} :
    HarmoniousTotalColorable G 0 ↔ IsEmpty V(G) := by
  rw [harmoniousTotalColorable_iff_subdivisionGraph,
    _root_.SimpleGraph.harmoniousColorable_zero_iff]
  exact ⟨fun h ↦ ⟨fun v ↦ h.false (Sum.inl v)⟩,
    fun _ ↦ let _ : IsEmpty E(G) := isEmpty_edgeSet_of_isEmpty_vertexSet; inferInstance⟩

theorem harmoniousTotalColorable_one_iff {G : Graph α β} :
    HarmoniousTotalColorable G 1 ↔ E(G) = ∅ := by
  rw [harmoniousTotalColorable_iff_subdivisionGraph,
    _root_.SimpleGraph.harmoniousColorable_one_iff, subdivisionGraph_eq_bot_iff]

/-- A loopless multigraph is harmoniously total `2`-colorable iff it has no edges. -/
theorem harmoniousTotalColorable_two_iff_of_loopless {G : Graph α β} [G.Loopless] :
    HarmoniousTotalColorable G 2 ↔ E(G) = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (harmoniousTotalColorable_one_iff.mpr h).mono (by decide)⟩
  obtain ⟨c⟩ := h.colorable_totalGraph
  ext e; simp only [Set.mem_empty_iff_false, iff_false]; intro he
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  let vx : V(G) := ⟨x, hxy.left_mem⟩; let vy : V(G) := ⟨y, hxy.right_mem⟩; let ee : E(G) := ⟨e, he⟩
  exact fin_two_triangle_false
    (c.valid (totalGraph_adj_inl_inl.mpr ⟨fun h ↦ hxy.ne (congrArg Subtype.val h), hxy.adj⟩))
    (c.valid (totalGraph_adj_inl_inr.mpr hxy.inc_left : G.totalGraph.Adj (Sum.inl vx) (Sum.inr ee)))
    (c.valid (totalGraph_adj_inl_inr.mpr hxy.inc_right :
      G.totalGraph.Adj (Sum.inl vy) (Sum.inr ee)))

end HarmoniousTotalColorable

section HarmoniousTotalChromaticNumber

variable {α β α' β' : Type*}

/-- The *harmonious total chromatic number* `harmoniousTotalChromaticNumber G` in `ℕ∞`, defined
as the infimum of `n : ℕ` for which `HarmoniousTotalColorable G n`. -/
noncomputable def harmoniousTotalChromaticNumber (G : Graph α β) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (HarmoniousTotalColorable G), (n : ℕ∞)

lemma harmoniousTotalChromaticNumber_def (G : Graph α β) : harmoniousTotalChromaticNumber G =
    ⨅ n ∈ Set.ofPred (HarmoniousTotalColorable G), (n : ℕ∞) := by rfl

/-- The harmonious total chromatic number of `G` equals the harmonious chromatic number of
`subdivisionGraph G`. -/
theorem harmoniousTotalChromaticNumber_eq_subdivisionGraph (G : Graph α β) :
    harmoniousTotalChromaticNumber G = (subdivisionGraph G).harmoniousChromaticNumber := by
  rw [harmoniousTotalChromaticNumber_def, _root_.SimpleGraph.harmoniousChromaticNumber_def]
  exact iInf_congr fun _ ↦ by
    simp only [Set.mem_ofPred_eq, harmoniousTotalColorable_iff_subdivisionGraph]

theorem le_harmoniousTotalChromaticNumber_iff {G : Graph α β} {k : ℕ} :
    (k : ℕ∞) ≤ harmoniousTotalChromaticNumber G ↔
      ∀ m, HarmoniousTotalColorable G m → k ≤ m := by
  simp only [harmoniousTotalChromaticNumber_eq_subdivisionGraph,
    _root_.SimpleGraph.le_harmoniousChromaticNumber_iff,
    harmoniousTotalColorable_iff_subdivisionGraph]

theorem HarmoniousTotalColorable.harmoniousTotalChromaticNumber_eq_sInf {G : Graph α β}
    {k : ℕ} (h : HarmoniousTotalColorable G k) :
    harmoniousTotalChromaticNumber G = sInf {n' : ℕ | HarmoniousTotalColorable G n'} := by
  rw [ENat.natCast_sInf, harmoniousTotalChromaticNumber_def]; exact ⟨_, h⟩

theorem HarmoniousTotalColorable.harmoniousTotalChromaticNumber_le {G : Graph α β} {k : ℕ}
    (h : HarmoniousTotalColorable G k) : harmoniousTotalChromaticNumber G ≤ k := by
  rw [harmoniousTotalChromaticNumber_eq_subdivisionGraph]
  exact (harmoniousTotalColorable_iff_subdivisionGraph.mp h).harmoniousChromaticNumber_le

theorem harmoniousTotalChromaticNumber_le_iff_harmoniousTotalColorable {G : Graph α β}
    {k : ℕ} : harmoniousTotalChromaticNumber G ≤ k ↔ HarmoniousTotalColorable G k := by
  rw [harmoniousTotalChromaticNumber_eq_subdivisionGraph,
    _root_.SimpleGraph.harmoniousChromaticNumber_le_iff_harmoniousColorable,
    harmoniousTotalColorable_iff_subdivisionGraph]

theorem harmoniousTotalChromaticNumber_ne_top_iff {G : Graph α β} :
    harmoniousTotalChromaticNumber G ≠ ⊤ ↔ ∃ k, HarmoniousTotalColorable G k := by
  simp only [harmoniousTotalChromaticNumber_eq_subdivisionGraph,
    _root_.SimpleGraph.harmoniousChromaticNumber_ne_top_iff,
    harmoniousTotalColorable_iff_subdivisionGraph]

theorem harmoniousTotalChromaticNumber_ne_top (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    harmoniousTotalChromaticNumber G ≠ ⊤ :=
  harmoniousTotalChromaticNumber_ne_top_iff.mpr ⟨_, harmoniousTotalColorable_natCard G⟩

theorem harmoniousTotalColorable_toNat_harmoniousTotalChromaticNumber {G : Graph α β}
    (h : harmoniousTotalChromaticNumber G ≠ ⊤) :
    HarmoniousTotalColorable G (harmoniousTotalChromaticNumber G).toNat :=
  harmoniousTotalChromaticNumber_le_iff_harmoniousTotalColorable.mp
    (ENat.natCast_toNat_eq_self.mpr h).ge

theorem harmoniousTotalChromaticNumber_eq_iff {G : Graph α β} {k : ℕ} :
    harmoniousTotalChromaticNumber G = k + 1 ↔
      HarmoniousTotalColorable G (k + 1) ∧ ¬ HarmoniousTotalColorable G k := by
  simp only [harmoniousTotalChromaticNumber_eq_subdivisionGraph,
    _root_.SimpleGraph.harmoniousChromaticNumber_eq_iff,
    harmoniousTotalColorable_iff_subdivisionGraph]

@[simp] theorem harmoniousTotalChromaticNumber_eq_zero_iff {G : Graph α β} :
    harmoniousTotalChromaticNumber G = 0 ↔ IsEmpty V(G) := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero,
    harmoniousTotalChromaticNumber_le_iff_harmoniousTotalColorable,
    harmoniousTotalColorable_zero_iff]

theorem harmoniousTotalChromaticNumber_eq_one_iff {G : Graph α β} :
    harmoniousTotalChromaticNumber G = 1 ↔ E(G) = ∅ ∧ V(G).Nonempty := by
  rw [show (1 : ℕ∞) = (0 : ℕ) + 1 from rfl, harmoniousTotalChromaticNumber_eq_iff, zero_add,
    harmoniousTotalColorable_one_iff, harmoniousTotalColorable_zero_iff, not_isEmpty_iff,
    Set.nonempty_coe_sort]

theorem harmoniousTotalChromaticNumber_mono {H G : Graph α β} (h : H ≤ G) :
    harmoniousTotalChromaticNumber H ≤ harmoniousTotalChromaticNumber G := by
  rw [harmoniousTotalChromaticNumber_def]; exact le_iInf₂ fun _ hn ↦
    (hn.anti_graph h).harmoniousTotalChromaticNumber_le

theorem harmoniousTotalChromaticNumber_le_of_injective_hom {H : Graph α' β'} {G : Graph α β}
    (φ : H.Hom G) (hv : Function.Injective φ.vertexFun) (he : Function.Injective φ.edgeFun) :
    harmoniousTotalChromaticNumber H ≤ harmoniousTotalChromaticNumber G := by
  rw [harmoniousTotalChromaticNumber_def]; exact le_iInf₂ fun _ hn ↦
    (hn.of_injective_hom φ hv he).harmoniousTotalChromaticNumber_le

theorem Iso.harmoniousTotalChromaticNumber_eq {G : Graph α β} {G' : Graph α' β'}
    (f : G.Iso G') : harmoniousTotalChromaticNumber G = harmoniousTotalChromaticNumber G' := by
  rw [harmoniousTotalChromaticNumber_eq_subdivisionGraph,
    harmoniousTotalChromaticNumber_eq_subdivisionGraph]
  exact (Iso.subdivisionGraph f).harmoniousChromaticNumber_eq

theorem harmoniousTotalChromaticNumber_ofSimpleGraph (H : _root_.SimpleGraph α) :
    harmoniousTotalChromaticNumber (ofSimpleGraph H) =
      PaperLib.SimpleGraph.harmoniousTotalChromaticNumber H := by
  rw [harmoniousTotalChromaticNumber_eq_subdivisionGraph,
    PaperLib.SimpleGraph.harmoniousTotalChromaticNumber_eq_subdivisionGraph]
  exact (subdivisionGraphOfSimpleGraphIso H).harmoniousChromaticNumber_eq

theorem chromaticNumber_totalGraph_le_harmoniousTotalChromaticNumber (G : Graph α β) :
    G.totalGraph.chromaticNumber ≤ harmoniousTotalChromaticNumber G := by
  rw [harmoniousTotalChromaticNumber_eq_subdivisionGraph, ← square_subdivisionGraph G]
  exact (subdivisionGraph G).chromaticNumber_square_le_harmoniousChromaticNumber

end HarmoniousTotalChromaticNumber

/-! ### 7. Complete Multigraph Reduction and Exact Witness -/

section CompleteMultigraphReduction

variable {α β V : Type*}

/-- The harmonious total chromatic number of `completeMultigraph V 1` equals that of the
complete simple graph `(⊤ : SimpleGraph V)`. -/
theorem harmoniousTotalChromaticNumber_completeMultigraph_one (V : Type*) :
    harmoniousTotalChromaticNumber (completeMultigraph V 1) =
      PaperLib.SimpleGraph.harmoniousTotalChromaticNumber (⊤ : _root_.SimpleGraph V) :=
  (Iso.harmoniousTotalChromaticNumber_eq (completeMultigraphOneIso V)).trans
    (harmoniousTotalChromaticNumber_ofSimpleGraph _)

/-- Every finite-edge loopless multigraph of edge multiplicity at most `m` has harmonious total
chromatic number at most that of `completeMultigraph V(G) m`. -/
theorem harmoniousTotalChromaticNumber_le_completeMultigraph_of_edgeMultiplicity_le
    {G : Graph α β} [G.Loopless] [Finite E(G)] {m : ℕ}
    (hm : ∀ x y : V(G), G.edgeMultiplicity x.1 y.1 ≤ m) :
    harmoniousTotalChromaticNumber G ≤ harmoniousTotalChromaticNumber (completeMultigraph V(G) m) :=
  let ⟨φ, hv, he⟩ := G.exists_injective_hom_completeMultigraph hm
  harmoniousTotalChromaticNumber_le_of_injective_hom φ hv he

/-- Reduction bound for finite loopless multigraphs of order `n` and maximum multiplicity `≤ m`:
`h_t(G) ≤ h_t(m K_n)`. -/
theorem harmoniousTotalChromaticNumber_le_completeMultigraph_fin {G : Graph α β} [G.Loopless]
    [Finite V(G)] [Finite E(G)] {m n : ℕ} (hm : G.maxMultiplicity ≤ m) (hn : Nat.card V(G) = n) :
    harmoniousTotalChromaticNumber G ≤
      harmoniousTotalChromaticNumber (completeMultigraph (Fin n) m) :=
  (harmoniousTotalChromaticNumber_le_completeMultigraph_of_edgeMultiplicity_le fun x y ↦
    (G.edgeMultiplicity_le_maxMultiplicity x.1 y.1).trans hm).trans_eq
    (Iso.harmoniousTotalChromaticNumber_eq (_root_.Graph.Iso.completeMultigraph
      (Finite.equivFinOfCardEq hn) m))

/-- `2 K_2` (`completeMultigraph (Fin 2) 2`) is not harmoniously total `3`-colorable. -/
theorem not_harmoniousTotalColorable_completeMultigraph_fin_two_two_three :
    ¬ HarmoniousTotalColorable (completeMultigraph (Fin 2) 2) 3 := by
  intro h; obtain ⟨c⟩ := h.colorable_totalGraph
  let k4 : Fin 4 → V(completeMultigraph (Fin 2) 2) ⊕ E(completeMultigraph (Fin 2) 2)
    | 0 => Sum.inl ⟨0, by simp⟩ | 1 => Sum.inl ⟨1, by simp⟩
    | 2 => Sum.inr ⟨(s(0, 1), 0), by simp⟩ | 3 => Sum.inr ⟨(s(0, 1), 1), by simp⟩
  have hpair : Pairwise fun i j : Fin 4 ↦
      (completeMultigraph (Fin 2) 2).totalGraph.Adj (k4 i) (k4 j) := by
    have h01 : (completeMultigraph (Fin 2) 2).totalGraph.Adj (k4 0) (k4 1) :=
      totalGraph_adj_inl_inl.mpr ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), by simp⟩
    have hve : ∀ (u i : Fin 2), (completeMultigraph (Fin 2) 2).totalGraph.Adj
        (Sum.inl ⟨u, by simp⟩) (Sum.inr ⟨(s(0, 1), i), by simp⟩) := fun u i ↦
      totalGraph_adj_inl_inr.mpr (by fin_cases u <;> simp [Sym2.mk_isDiag_iff])
    have h23 : (completeMultigraph (Fin 2) 2).totalGraph.Adj (k4 2) (k4 3) :=
      totalGraph_adj_inr_inr.mpr (lineGraph_adj.mpr ⟨fun h ↦
        absurd (congrArg (fun x : E(completeMultigraph (Fin 2) 2) ↦ x.1.2) h) (by decide),
        (0 : Fin 2), by simp [Sym2.mk_isDiag_iff]⟩)
    intro i j hij; fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim | exact h01 | exact h01.symm
      | exact hve 0 0 | exact hve 0 1 | exact hve 1 0 | exact hve 1 1
      | exact h23 | exact h23.symm
  have hcard := Fintype.card_le_of_injective (c ∘ k4) (c.injective_comp_of_pairwise_adj k4 hpair)
  simp at hcard

/-- `2 K_2` (`completeMultigraph (Fin 2) 2`) has harmonious total chromatic number `4`. -/
theorem harmoniousTotalChromaticNumber_completeMultigraph_fin_two_two :
    harmoniousTotalChromaticNumber (completeMultigraph (Fin 2) 2) = 4 := by
  refine (harmoniousTotalChromaticNumber_eq_iff (k := 3)).mpr
    ⟨?_, not_harmoniousTotalColorable_completeMultigraph_fin_two_two_three⟩
  have hV : Nat.card V(completeMultigraph (Fin 2) 2) = 2 := by
    rw [vertexSet_completeMultigraph, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hE : Nat.card E(completeMultigraph (Fin 2) 2) = 2 := by
    rw [card_edgeSet_completeMultigraph_fin]; decide
  have hcol := harmoniousTotalColorable_natCard (completeMultigraph (Fin 2) 2)
  rwa [hV, hE] at hcol

end CompleteMultigraphReduction

end Graph

end PaperLib
