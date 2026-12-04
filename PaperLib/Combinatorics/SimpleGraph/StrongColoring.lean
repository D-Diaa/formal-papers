module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.Combinatorics.SimpleGraph.StrongClique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Strong Edge Colorings and Regular-Graph Color-Class Bounds

This module develops *strong edge colorings* (`SimpleGraph.IsStrongEdgeColoring`) and connects them
to the *strong chromatic index* $\chi'_s(G)$ (`SimpleGraph.strongChromaticIndex` from
`PaperLib.Combinatorics.SimpleGraph.StrongClique`) on Mathlib's canonical `SimpleGraph`,
`SimpleGraph.EdgeLabeling`, and `SimpleGraph.lineGraph` types:

1. **Strong edge colorings and distance-`2` characterizations**: defines `G.IsStrongEdgeColoring c`
   as a proper vertex coloring of the distance-$2$ power $L(G)^{(2)}$
   (`G.lineGraph.graphPower 2`), and establishes equivalences with line-graph extended distance
   $\mathrm{edist}_{L(G)}(e_1, e_2) \le 2$, cross-edge adjacency between endpoints in $G$,
   endpoint extended distance $\mathrm{edist}_G(u, v) \le 1$, and induced-matching color subgraphs
   (`G.IsInducedMatching (c.labelGraph a).edgeSet`).
2. **Structural properties and line-graph coloring equivalence**: proves that every strong edge
   coloring is proper (`SimpleGraph.IsStrongEdgeColoring.isProperEdgeColoring`), handles the
   edgeless graph $\bot$, proves closure under injective color relabelings
   (`SimpleGraph.IsStrongEdgeColoring.compRight_of_injective`), injective graph-homomorphism
   pullbacks (`SimpleGraph.IsStrongEdgeColoring.pullback_of_injective`), and subgraph inclusions
   (`SimpleGraph.IsStrongEdgeColoring.mono`), and constructs
   `SimpleGraph.equivLineGraphPowerTwoColoring`.
3. **Strong chromatic index characterizations and functoriality**: establishes lower and upper
   threshold characterizations (`SimpleGraph.le_strongChromaticIndex_iff`,
   `SimpleGraph.strongChromaticIndex_le_iff`), isomorphism invariance
   (`SimpleGraph.Iso.strongChromaticIndex_eq`), subgraph monotonicity
   (`SimpleGraph.strongChromaticIndex_mono`), and edgeless evaluation
   (`SimpleGraph.strongChromaticIndex_bot`).
4. **Regular-graph color-class bounds and divisibility lower bound**: establishes handshaking
   identities (`SimpleGraph.IsRegularOfDegree.two_mul_card_edgeFinset_eq`,
   `SimpleGraph.IsRegularOfDegree.card_edgeFinset_eq_of_even_card`), the induced-matching
   closed-edge-neighborhood packing inequality
   $(2k - 1) |E(c.\mathrm{labelGraph}\ a)| \le |E(G)|$ for $k$-regular graphs with $k \ge 2$
   (`SimpleGraph.IsRegularOfDegree.mul_card_colorClass_le`, along with floor and rational division
   forms), and the divisibility lower bound
   $(2k - 1) \nmid |E(G)| \implies 2k \le \chi'_s(G)$
   (`SimpleGraph.IsRegularOfDegree.two_mul_le_strongChromaticIndex_of_not_dvd`).
5. **Exact evaluations and sharpness witnesses**: proves $\chi'_s(C_5) = 5$, $\chi'_s(C_6) = 3$, and
   $\chi'_s(C_8) = 4$ on `SimpleGraph.cycleGraph`.

## Main declarations

- `SimpleGraph.IsStrongEdgeColoring`, `SimpleGraph.isStrongEdgeColoring_def`,
  `SimpleGraph.isStrongEdgeColoring_iff`, `SimpleGraph.lineGraph_graphPower_two_adj`,
  `SimpleGraph.isStrongEdgeColoring_iff_edist`,
  `SimpleGraph.isStrongEdgeColoring_iff_exists_adj`,
  `SimpleGraph.isStrongEdgeColoring_iff_edist_le_one`,
  `SimpleGraph.isStrongEdgeColoring_iff_forall_isInducedMatching`.
- `SimpleGraph.IsStrongEdgeColoring.isProperEdgeColoring`,
  `SimpleGraph.isStrongEdgeColoring_bot`,
  `SimpleGraph.IsStrongEdgeColoring.compRight_of_injective`,
  `SimpleGraph.IsStrongEdgeColoring.pullback_of_injective`,
  `SimpleGraph.IsStrongEdgeColoring.mono`,
  `SimpleGraph.equivLineGraphPowerTwoColoring`,
  `SimpleGraph.equivLineGraphPowerTwoColoring_apply`,
  `SimpleGraph.equivLineGraphPowerTwoColoring_symm_apply`,
  `SimpleGraph.colorable_lineGraphPowerTwo_iff_exists_isStrongEdgeColoring`.
- `SimpleGraph.le_strongChromaticIndex_iff`, `SimpleGraph.strongChromaticIndex_le_iff`,
  `SimpleGraph.Iso.strongChromaticIndex_eq`, `SimpleGraph.strongChromaticIndex_mono`,
  `SimpleGraph.strongChromaticIndex_bot`.
- `SimpleGraph.IsRegularOfDegree.two_mul_card_edgeFinset_eq`,
  `SimpleGraph.IsRegularOfDegree.card_edgeFinset_eq_of_even_card`,
  `SimpleGraph.IsRegularOfDegree.mul_card_colorClass_le`,
  `SimpleGraph.IsRegularOfDegree.card_colorClass_le_div`,
  `SimpleGraph.IsRegularOfDegree.card_colorClass_le_div_rat`,
  `SimpleGraph.IsRegularOfDegree.two_mul_le_strongChromaticIndex_of_not_dvd`.
- `SimpleGraph.strongChromaticIndex_cycleGraph_five`,
  `SimpleGraph.strongChromaticIndex_cycleGraph_six`,
  `SimpleGraph.strongChromaticIndex_cycleGraph_eight`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Strong edge colorings and distance-2 characterizations -/

section StrongEdgeColoring

variable {V W α β : Type*}

/-- An edge labeling `c : G.EdgeLabeling α` is a *strong edge coloring* of `G` if every pair of
edges within distance `2` in the line graph `G.lineGraph` (equivalently, adjacent in
`G.lineGraph.graphPower 2`) receives distinct colors. -/
def IsStrongEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, (G.lineGraph.graphPower 2).Adj e₁ e₂ → c e₁ ≠ c e₂

/-- Definitional expansion of `SimpleGraph.IsStrongEdgeColoring`. -/
lemma isStrongEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsStrongEdgeColoring c ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, (G.lineGraph.graphPower 2).Adj e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsStrongEdgeColoring` via adjacency in
`G.lineGraph.graphPower 2`. -/
@[simp, grind =]
theorem isStrongEdgeColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsStrongEdgeColoring c ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, (G.lineGraph.graphPower 2).Adj e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- Extended-distance characterization of `SimpleGraph.IsStrongEdgeColoring` on `G.lineGraph`. -/
theorem isStrongEdgeColoring_iff_edist {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsStrongEdgeColoring c ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ → G.lineGraph.edist e₁ e₂ ≤ 2 → c e₁ ≠ c e₂ := by
  simp only [isStrongEdgeColoring_iff, graphPower_adj, Nat.cast_ofNat, and_imp]

private lemma exists_adj_of_lineGraph_adj {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : G.lineGraph.Adj e₁ e₂) :
    ∃ u ∈ (e₁ : Sym2 V), ∃ v ∈ (e₂ : Sym2 V), G.Adj u v := by
  obtain ⟨_, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.1 h
  rcases e₁ with ⟨e₁, he₁⟩
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hv₁
  change e₁ = s(v, u) at hu
  have he₁' : s(v, u) ∈ G.edgeSet := hu ▸ he₁
  have hvu : G.Adj v u := G.mem_edgeSet.1 he₁'
  have hu_mem : u ∈ (⟨e₁, he₁⟩ : G.edgeSet).1 := show u ∈ e₁ from hu ▸ Sym2.mem_mk_right v u
  exact ⟨u, hu_mem, v, hv₂, hvu.symm⟩

/-- Adjacency in `G.lineGraph.graphPower 2` holds if and only if `e₁ ≠ e₂` and some endpoint of
`e₁` is adjacent in `G` to some endpoint of `e₂`. -/
theorem lineGraph_graphPower_two_adj {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    (G.lineGraph.graphPower 2).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ u ∈ (e₁ : Sym2 V), ∃ v ∈ (e₂ : Sym2 V), G.Adj u v := by
  rw [graphPower_adj, Nat.cast_ofNat]
  refine and_congr_right fun hne ↦ ⟨fun hed ↦ ?_, ?_⟩
  · have hnt : G.lineGraph.edist e₁ e₂ ≠ ⊤ :=
      (hed.trans_lt (ENat.natCast_lt_top 2)).ne
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hnt
    have hlen : p.length ≤ 2 := Nat.cast_le.mp (hp ▸ hed)
    cases p with
    | nil => exact False.elim (hne rfl)
    | @cons _ e₃ _ h₁ q =>
      cases q with
      | nil => exact exists_adj_of_lineGraph_adj h₁
      | @cons _ _ _ h₂ r =>
        cases r with
        | nil =>
          obtain ⟨_, u, hu₁, hu₃⟩ := lineGraph_adj_iff_exists.1 h₁
          obtain ⟨_, v, hv₃, hv₂⟩ := lineGraph_adj_iff_exists.1 h₂
          by_cases huv : u = v
          · subst huv
            exact exists_adj_of_lineGraph_adj
              (lineGraph_adj_iff_exists.2 ⟨hne, u, hu₁, hv₂⟩)
          · have he₃ : (e₃ : Sym2 V) = s(u, v) :=
              (Sym2.mem_and_mem_iff huv).1 ⟨hu₃, hv₃⟩
            have he₃' : s(u, v) ∈ G.edgeSet := he₃ ▸ e₃.2
            exact ⟨u, hu₁, v, hv₂, G.mem_edgeSet.1 he₃'⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen
          omega
  · rintro ⟨u, hu, v, hv, hadj⟩
    let e₃ : G.edgeSet := ⟨s(u, v), hadj⟩
    have h13 : G.lineGraph.edist e₁ e₃ ≤ 1 := by
      by_cases h : e₁ = e₃
      · subst h
        simp
      · exact (edist_eq_one_iff_adj.mpr
          (lineGraph_adj_iff_exists.2 ⟨h, u, hu, Sym2.mem_mk_left u v⟩)).le
    have h32 : G.lineGraph.edist e₃ e₂ ≤ 1 := by
      by_cases h : e₃ = e₂
      · subst h
        simp
      · exact (edist_eq_one_iff_adj.mpr
          (lineGraph_adj_iff_exists.2 ⟨h, v, Sym2.mem_mk_right u v, hv⟩)).le
    exact G.lineGraph.edist_triangle.trans (add_le_add h13 h32)

/-- An edge labeling `c` is a strong edge coloring of `G` if and only if distinct edges with
adjacent endpoints receive distinct colors. -/
theorem isStrongEdgeColoring_iff_exists_adj {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsStrongEdgeColoring c ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄,
        e₁ ≠ e₂ → (∃ u ∈ (e₁ : Sym2 V), ∃ v ∈ (e₂ : Sym2 V), G.Adj u v) → c e₁ ≠ c e₂ := by
  simp only [isStrongEdgeColoring_iff, lineGraph_graphPower_two_adj, and_imp]

/-- Endpoint-distance characterization of `SimpleGraph.IsStrongEdgeColoring`: an edge labeling `c`
is a strong edge coloring of `G` if and only if distinct edges having endpoints at extended
distance at most `1` in `G` receive distinct colors. -/
theorem isStrongEdgeColoring_iff_edist_le_one {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsStrongEdgeColoring c ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄,
        e₁ ≠ e₂ → (∃ u ∈ (e₁ : Sym2 V), ∃ v ∈ (e₂ : Sym2 V), G.edist u v ≤ 1) → c e₁ ≠ c e₂ := by
  rw [isStrongEdgeColoring_iff_exists_adj]
  refine forall₂_congr fun e₁ e₂ ↦ imp_congr_right fun _ ↦ imp_congr_left ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, hadj⟩
    exact ⟨u, hu, v, hv, (edist_eq_one_iff_adj.mpr hadj).le⟩
  · rintro ⟨u, hu, v, hv, hed⟩
    rcases edist_le_one_iff_adj_or_eq.mp hed with hadj | rfl
    · exact ⟨u, hu, v, hv, hadj⟩
    · rcases e₁ with ⟨e₁, he₁⟩
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hu
      change e₁ = s(u, w) at hw
      have he₁' : s(u, w) ∈ G.edgeSet := hw ▸ he₁
      have huw : G.Adj u w := G.mem_edgeSet.1 he₁'
      have hw_mem : w ∈ (⟨e₁, he₁⟩ : G.edgeSet).1 := show w ∈ e₁ from hw ▸ Sym2.mem_mk_right u w
      exact ⟨w, hw_mem, u, hv, huw.symm⟩

private lemma labelGraph_edgeSet_eq {G : SimpleGraph V} (c : G.EdgeLabeling α) (a : α) :
    (c.labelGraph a).edgeSet = {e : Sym2 V | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = a} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨h, hc⟩ ↦ ⟨G.mem_edgeSet.mpr h, hc⟩,
      fun ⟨h, hc⟩ ↦ ⟨G.mem_edgeSet.mp h, hc⟩⟩

/-- An edge labeling `c` is a strong edge coloring of `G` if and only if every monochromatic
subgraph `c.labelGraph a` forms an induced matching of `G`. -/
theorem isStrongEdgeColoring_iff_forall_isInducedMatching {G : SimpleGraph V}
    {c : G.EdgeLabeling α} :
    G.IsStrongEdgeColoring c ↔
      ∀ a : α, G.IsInducedMatching (c.labelGraph a).edgeSet := by
  simp_rw [labelGraph_edgeSet_eq]
  rw [isStrongEdgeColoring_iff_exists_adj]
  constructor
  · intro hc a
    rw [isInducedMatching_iff]
    refine ⟨fun e ⟨h, _⟩ ↦ h, ?_⟩
    rintro e₁ ⟨h₁, hc₁⟩ e₂ ⟨h₂, hc₂⟩ hne u hu v hv
    have hedge : (⟨e₁, h₁⟩ : G.edgeSet) ≠ ⟨e₂, h₂⟩ := fun h ↦
      hne (congrArg Subtype.val h)
    have hcol : c ⟨e₁, h₁⟩ = c ⟨e₂, h₂⟩ := hc₁.trans hc₂.symm
    refine ⟨?_, fun hadj ↦ hc hedge ⟨u, hu, v, hv, hadj⟩ hcol⟩
    rintro rfl
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hu
    have h₁' : s(u, w) ∈ G.edgeSet := hw ▸ h₁
    have huw : G.Adj u w := G.mem_edgeSet.1 h₁'
    have hw_mem : w ∈ (⟨e₁, h₁⟩ : G.edgeSet).1 := show w ∈ e₁ from hw ▸ Sym2.mem_mk_right u w
    exact hc hedge ⟨w, hw_mem, u, hv, huw.symm⟩ hcol
  · intro hM e₁ e₂ hne ⟨u, hu, v, hv, hadj⟩ hcol
    have h1 : (e₁ : Sym2 V) ∈ {e : Sym2 V | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = c e₁} :=
      ⟨e₁.2, rfl⟩
    have h2 : (e₂ : Sym2 V) ∈ {e : Sym2 V | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = c e₁} :=
      ⟨e₂.2, hcol.symm⟩
    have hne' : (e₁ : Sym2 V) ≠ (e₂ : Sym2 V) := fun h ↦ hne (Subtype.ext h)
    exact (hM (c e₁)).not_adj h1 h2 hne' hu hv hadj

/-- Every strong edge coloring is a proper edge coloring. -/
theorem IsStrongEdgeColoring.isProperEdgeColoring {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsStrongEdgeColoring c) : G.IsProperEdgeColoring c := by
  rw [isProperEdgeColoring_iff]
  intro e₁ e₂ hadj
  have h1 : (G.lineGraph.graphPower 1).Adj e₁ e₂ := by rwa [graphPower_one]
  exact hc (graphPower_mono le_rfl (by decide : 1 ≤ 2) h1)

/-- On the edgeless graph `⊥`, every edge labeling is vacuously a strong edge coloring. -/
theorem isStrongEdgeColoring_bot (c : (⊥ : SimpleGraph V).EdgeLabeling α) :
    (⊥ : SimpleGraph V).IsStrongEdgeColoring c := by
  intro e₁ _ _
  exact False.elim (by simpa using e₁.2)

/-- Post-composing a strong edge coloring with an injective map on colors yields a strong edge
coloring. -/
theorem IsStrongEdgeColoring.compRight_of_injective {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsStrongEdgeColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsStrongEdgeColoring (c.compRight f) :=
  fun _ _ hadj hcol ↦ hc hadj (hf hcol)

/-- Pulling back a strong edge coloring along an injective graph homomorphism yields a strong
edge coloring. -/
theorem IsStrongEdgeColoring.pullback_of_injective {G : SimpleGraph V} {G' : SimpleGraph W}
    {c : G.EdgeLabeling α} (hc : G.IsStrongEdgeColoring c) (f : G' →g G)
    (hf : Function.Injective f) : G'.IsStrongEdgeColoring (c.pullback f) := by
  rw [isStrongEdgeColoring_iff_exists_adj] at hc ⊢
  rintro e₁ e₂ hne ⟨u, hu, v, hv, hadj⟩
  have hne' : f.mapEdgeSet e₁ ≠ f.mapEdgeSet e₂ :=
    (Hom.mapEdgeSet.injective f hf).ne hne
  exact hc hne' ⟨f u, Sym2.mem_map.2 ⟨u, hu, rfl⟩,
    f v, Sym2.mem_map.2 ⟨v, hv, rfl⟩, f.map_adj hadj⟩

/-- Restricting a strong edge coloring of `G` to a subgraph `H ≤ G` yields a strong edge
coloring of `H`. -/
theorem IsStrongEdgeColoring.mono {G H : SimpleGraph V} (h : H ≤ G) {c : G.EdgeLabeling α}
    (hc : G.IsStrongEdgeColoring c) : H.IsStrongEdgeColoring (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective (Hom.ofLE h) Function.injective_id

/-- The canonical equivalence between strong edge colorings of `G` with palette `α` and vertex
colorings of `G.lineGraph.graphPower 2` with palette `α`. -/
def equivLineGraphPowerTwoColoring (G : SimpleGraph V) (α : Type*) :
    {c : G.EdgeLabeling α // G.IsStrongEdgeColoring c} ≃
      (G.lineGraph.graphPower 2).Coloring α where
  toFun c := Coloring.mk c.1 fun h ↦ c.2 h
  invFun C := ⟨(fun e ↦ C e : G.EdgeLabeling α), fun _ _ h ↦ C.valid h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `SimpleGraph.equivLineGraphPowerTwoColoring`. -/
@[simp]
theorem equivLineGraphPowerTwoColoring_apply (G : SimpleGraph V) (α : Type*)
    (c : {c : G.EdgeLabeling α // G.IsStrongEdgeColoring c}) (e : G.edgeSet) :
    G.equivLineGraphPowerTwoColoring α c e = c.1 e := by
  rfl

/-- Inverse evaluation of `SimpleGraph.equivLineGraphPowerTwoColoring`. -/
@[simp]
theorem equivLineGraphPowerTwoColoring_symm_apply (G : SimpleGraph V) (α : Type*)
    (C : (G.lineGraph.graphPower 2).Coloring α) (e : G.edgeSet) :
    ((G.equivLineGraphPowerTwoColoring α).symm C).1 e = C e := by
  rfl

/-- `G.lineGraph.graphPower 2` is `k`-colorable if and only if `G` admits a strong edge coloring
with palette `Fin k`. -/
theorem colorable_lineGraphPowerTwo_iff_exists_isStrongEdgeColoring {G : SimpleGraph V} {k : ℕ} :
    (G.lineGraph.graphPower 2).Colorable k ↔
      ∃ c : G.EdgeLabeling (Fin k), G.IsStrongEdgeColoring c := by
  constructor
  · rintro ⟨C⟩
    exact ⟨((G.equivLineGraphPowerTwoColoring (Fin k)).symm C).1,
      ((G.equivLineGraphPowerTwoColoring (Fin k)).symm C).2⟩
  · rintro ⟨c, hc⟩
    exact ⟨G.equivLineGraphPowerTwoColoring (Fin k) ⟨c, hc⟩⟩

end StrongEdgeColoring

/-! ### Strong chromatic index characterizations and functoriality -/

section StrongChromaticIndex

variable {V W : Type*}

/-- Lower-bound characterization of `SimpleGraph.strongChromaticIndex`. -/
theorem le_strongChromaticIndex_iff {G : SimpleGraph V} {n : ℕ} :
    (n : ℕ∞) ≤ G.strongChromaticIndex ↔
      ∀ k : ℕ, (∃ c : G.EdgeLabeling (Fin k), G.IsStrongEdgeColoring c) → n ≤ k := by
  rw [strongChromaticIndex_def, le_chromaticNumber_iff_colorable]
  simp only [colorable_lineGraphPowerTwo_iff_exists_isStrongEdgeColoring]

/-- Upper-bound characterization of `SimpleGraph.strongChromaticIndex`. -/
theorem strongChromaticIndex_le_iff {G : SimpleGraph V} {n : ℕ} :
    G.strongChromaticIndex ≤ n ↔
      ∃ c : G.EdgeLabeling (Fin n), G.IsStrongEdgeColoring c := by
  rw [strongChromaticIndex_def, chromaticNumber_le_iff_colorable,
    colorable_lineGraphPowerTwo_iff_exists_isStrongEdgeColoring]

/-- Graph isomorphisms preserve the strong chromatic index. -/
theorem Iso.strongChromaticIndex_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.strongChromaticIndex = H.strongChromaticIndex := by
  rw [strongChromaticIndex_def, strongChromaticIndex_def]
  exact chromaticNumber_congr (e.lineGraph.graphPower 2)

/-- The strong chromatic index is monotone under spanning subgraphs `G ≤ H`. -/
theorem strongChromaticIndex_mono {G H : SimpleGraph V} (h : G ≤ H) :
    G.strongChromaticIndex ≤ H.strongChromaticIndex := by
  rw [strongChromaticIndex_def, strongChromaticIndex_def]
  refine chromaticNumber_le_of_forall_imp fun n hn ↦ ?_
  rw [colorable_lineGraphPowerTwo_iff_exists_isStrongEdgeColoring] at hn ⊢
  obtain ⟨c, hc⟩ := hn
  exact ⟨c.pullback (Hom.ofLE h), hc.mono h⟩

/-- The edgeless graph `⊥` has strong chromatic index `0`. -/
@[simp]
theorem strongChromaticIndex_bot : (⊥ : SimpleGraph V).strongChromaticIndex = 0 := by
  rw [strongChromaticIndex_def, chromaticNumber_eq_zero_iff]
  exact ⟨fun ⟨e, he⟩ ↦ by simp at he⟩

end StrongChromaticIndex

/-! ### Regular-graph color-class bounds and divisibility lower bound -/

section RegularBounds

variable {V α : Type*} {G : SimpleGraph V}

/-- Handshaking identity for `k`-regular graphs: `2 * |E(G)| = |V| * k`. -/
theorem IsRegularOfDegree.two_mul_card_edgeFinset_eq [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) : 2 * #G.edgeFinset = Fintype.card V * k := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simp [hreg.degree_eq]

/-- In a `k`-regular graph of even order `2 * n`, the number of edges equals `k * n`. -/
theorem IsRegularOfDegree.card_edgeFinset_eq_of_even_card [Fintype V] [DecidableRel G.Adj]
    {k n : ℕ} (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = 2 * n) :
    #G.edgeFinset = k * n := by
  have h := hreg.two_mul_card_edgeFinset_eq
  rw [hcard, mul_assoc, mul_comm n k] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide) h

private lemma card_filter_mem_edgeSet_eq_degree [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (x : V) :
    #(Finset.univ.filter fun f : G.edgeSet ↦ x ∈ (f : Sym2 V)) = G.degree x := by
  rw [← G.card_incidenceFinset_eq_degree]
  refine Finset.card_bij (fun f _ ↦ (f : Sym2 V))
    (fun f hf ↦ G.mem_incidenceFinset.mpr ⟨f.2, (Finset.mem_filter.mp hf).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun e' he' ↦ ?_)
  obtain ⟨he', hx⟩ := G.mem_incidenceFinset.mp he'
  exact ⟨⟨e', he'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

private lemma card_closedEdgeBall_eq [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree k) (e : G.edgeSet) :
    #(Finset.univ.filter fun f : G.edgeSet ↦ ∃ w ∈ (e : Sym2 V), w ∈ (f : Sym2 V)) =
      2 * k - 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    dsimp only
    have hadj : G.Adj u v := he
    have huv : u ≠ v := hadj.ne
    let Iu : Finset G.edgeSet := Finset.univ.filter fun f : G.edgeSet ↦ u ∈ (f : Sym2 V)
    let Iv : Finset G.edgeSet := Finset.univ.filter fun f : G.edgeSet ↦ v ∈ (f : Sym2 V)
    have hunion :
        (Finset.univ.filter fun f : G.edgeSet ↦ ∃ w ∈ s(u, v), w ∈ (f : Sym2 V)) = Iu ∪ Iv := by
      ext f
      simp only [Iu, Iv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
    have hinter : Iu ∩ Iv = ({⟨s(u, v), he⟩} : Finset G.edgeSet) := by
      ext f
      simp only [Iu, Iv, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hv⟩
        exact Subtype.ext ((Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩)
      · rintro rfl
        exact ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩
    have hcard := Finset.card_union_add_card_inter Iu Iv
    rw [← hunion, hinter, Finset.card_singleton, card_filter_mem_edgeSet_eq_degree u,
      card_filter_mem_edgeSet_eq_degree v, hreg.degree_eq u, hreg.degree_eq v] at hcard
    have h2k : (2 * k - 1) + 1 = k + k := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * k), two_mul]
    exact Nat.add_right_cancel (hcard.trans h2k.symm)

private lemma mul_card_filter_colorClass_le [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree k) (f : G.edgeSet → α)
    (hf : G.IsStrongEdgeColoring f) [DecidableEq α] (a : α) :
    (2 * k - 1) * #(Finset.univ.filter fun e : G.edgeSet ↦ f e = a) ≤ #G.edgeFinset := by
  classical
  let S : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ f e = a
  let B : G.edgeSet → Finset G.edgeSet :=
    fun e ↦ Finset.univ.filter fun g : G.edgeSet ↦ ∃ w ∈ (e : Sym2 V), w ∈ (g : Sym2 V)
  have hdisj : (S : Set G.edgeSet).PairwiseDisjoint B := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg₁ hg₂
    obtain ⟨u, hu₁, hug⟩ := (Finset.mem_filter.mp hg₁).2
    obtain ⟨v, hv₂, hvg⟩ := (Finset.mem_filter.mp hg₂).2
    have hcol : f e₁ = f e₂ :=
      (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
    by_cases huv : u = v
    · subst huv
      have hadj : G.lineGraph.Adj e₁ e₂ := lineGraph_adj_iff_exists.2 ⟨hne, u, hu₁, hv₂⟩
      exact hf.isProperEdgeColoring hadj hcol
    · have hg_eq : (g : Sym2 V) = s(u, v) := (Sym2.mem_and_mem_iff huv).1 ⟨hug, hvg⟩
      have hg' : s(u, v) ∈ G.edgeSet := hg_eq ▸ g.2
      exact (isStrongEdgeColoring_iff_exists_adj.mp hf) hne
        ⟨u, hu₁, v, hv₂, G.mem_edgeSet.1 hg'⟩ hcol
  have hB : ∀ e : G.edgeSet, #(B e) = 2 * k - 1 := fun e ↦ by
    convert card_closedEdgeBall_eq hk hreg e
  have hcard_bi : #(S.biUnion B) = (2 * k - 1) * #S := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun e _ ↦ hB e, Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [← hcard_bi, ← G.edgeSet_univ_card]
  exact Finset.card_le_univ _

private lemma card_edgeFinset_labelGraph [Fintype V] [DecidableRel G.Adj]
    (c : G.EdgeLabeling α) [DecidableEq α] (a : α) :
    #(c.labelGraph a).edgeFinset =
      #(Finset.univ.filter fun e : G.edgeSet ↦ @id (G.edgeSet → α) c e = a) := by
  refine (Finset.card_bij (fun (e : G.edgeSet) _ ↦ (e : Sym2 V)) ?_ ?_ ?_).symm
  · intro ⟨e, he⟩ hmem
    have hc : c ⟨e, he⟩ = a := (Finset.mem_filter.mp hmem).2
    rw [mem_edgeFinset, labelGraph_edgeSet_eq]
    exact ⟨he, hc⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    rw [mem_edgeFinset, labelGraph_edgeSet_eq] at he
    obtain ⟨heG, hc⟩ := he
    exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩

/-- In a `k`-regular graph (`k ≥ 2`), every color class `c.labelGraph a` of a strong edge coloring
has at most `|E(G)| / (2k - 1)` edges, expressed in multiplicative form
`(2k - 1) * #(c.labelGraph a).edgeFinset ≤ #G.edgeFinset`. -/
theorem IsRegularOfDegree.mul_card_colorClass_le [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree k) {c : G.EdgeLabeling α}
    (hc : G.IsStrongEdgeColoring c) [DecidableEq α] (a : α) :
    (2 * k - 1) * #(c.labelGraph a).edgeFinset ≤ #G.edgeFinset := by
  rw [card_edgeFinset_labelGraph]
  exact mul_card_filter_colorClass_le hk hreg (@id (G.edgeSet → α) c) hc a

/-- Floor-division upper bound on the size of each color class `c.labelGraph a` in a strong edge
coloring of a `k`-regular graph (`k ≥ 2`). -/
theorem IsRegularOfDegree.card_colorClass_le_div [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree k) {c : G.EdgeLabeling α}
    (hc : G.IsStrongEdgeColoring c) [DecidableEq α] (a : α) :
    #(c.labelGraph a).edgeFinset ≤ #G.edgeFinset / (2 * k - 1) := by
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  exact hreg.mul_card_colorClass_le hk hc a

/-- Rational upper bound `|E(c.labelGraph a)| ≤ |E(G)| / (2k - 1)` on the size of each color class
in a strong edge coloring of a `k`-regular graph (`k ≥ 2`). -/
theorem IsRegularOfDegree.card_colorClass_le_div_rat [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree k) {c : G.EdgeLabeling α}
    (hc : G.IsStrongEdgeColoring c) [DecidableEq α] (a : α) :
    (#(c.labelGraph a).edgeFinset : ℚ) ≤
      (#G.edgeFinset : ℚ) / (2 * k - 1) := by
  have hpos : (0 : ℚ) < 2 * (k : ℚ) - 1 := by
    have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hpos]
  have hnat := (Nat.cast_le (α := ℚ)).2
    (Nat.mul_comm (2 * k - 1) _ ▸ hreg.mul_card_colorClass_le hk hc a)
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)] at hnat
  exact hnat

/-- Divisibility lower bound: if `G` is `k`-regular (`k ≥ 2`) and `2k - 1` does not divide
`|E(G)|`, then `2k ≤ G.strongChromaticIndex`. -/
theorem IsRegularOfDegree.two_mul_le_strongChromaticIndex_of_not_dvd
    [Fintype V] [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hreg : G.IsRegularOfDegree k) (hdvd : ¬ (2 * k - 1) ∣ #G.edgeFinset) :
    (2 * k : ℕ∞) ≤ G.strongChromaticIndex := by
  classical
  have hcast : (2 * k : ℕ∞) = ((2 * k : ℕ) : ℕ∞) := by norm_num
  rw [hcast, le_strongChromaticIndex_iff]
  rintro m ⟨c, hc⟩
  by_contra! hm
  have hm_le : m ≤ 2 * k - 1 := by omega
  let f : G.edgeSet → Fin m := c
  have hf : G.IsStrongEdgeColoring f := hc
  have hle_each : ∀ a : Fin m,
      (2 * k - 1) * #(Finset.univ.filter fun e : G.edgeSet ↦ f e = a) ≤ #G.edgeFinset :=
    fun a ↦ mul_card_filter_colorClass_le hk hreg f hf a
  have hpart :
      #G.edgeFinset = ∑ a : Fin m, #(Finset.univ.filter fun e : G.edgeSet ↦ f e = a) := by
    rw [← G.edgeSet_univ_card]
    exact Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  have hpart_mul :
      (2 * k - 1) * #G.edgeFinset =
        ∑ a : Fin m, (2 * k - 1) * #(Finset.univ.filter fun e : G.edgeSet ↦ f e = a) := by
    rw [hpart, Finset.mul_sum]
  have hsum_le :
      (∑ a : Fin m, (2 * k - 1) * #(Finset.univ.filter fun e : G.edgeSet ↦ f e = a)) ≤
        ∑ _a : Fin m, #G.edgeFinset :=
    Finset.sum_le_sum fun a _ ↦ hle_each a
  have hsum_const : (∑ _a : Fin m, #G.edgeFinset) = m * #G.edgeFinset := by simp
  have hm_mul : m * #G.edgeFinset ≤ (2 * k - 1) * #G.edgeFinset :=
    Nat.mul_le_mul_right _ hm_le
  have heq_mul : (2 * k - 1) * #G.edgeFinset = m * #G.edgeFinset :=
    le_antisymm (hpart_mul ▸ hsum_le.trans_eq hsum_const) hm_mul
  have heq_sum :
      (∑ a : Fin m, (2 * k - 1) * #(Finset.univ.filter fun e : G.edgeSet ↦ f e = a)) =
        ∑ _a : Fin m, #G.edgeFinset :=
    hpart_mul.symm.trans (heq_mul.trans hsum_const.symm)
  have hall_eq :
      ∀ a ∈ (Finset.univ : Finset (Fin m)),
        (2 * k - 1) * #(Finset.univ.filter fun e : G.edgeSet ↦ f e = a) = #G.edgeFinset :=
    (Finset.sum_eq_sum_iff_of_le (fun a _ ↦ hle_each a)).1 heq_sum
  have hedge_pos : 0 < #G.edgeFinset := by
    by_contra! h0
    have hz : #G.edgeFinset = 0 := by omega
    rw [hz] at hdvd
    exact hdvd (dvd_zero _)
  have hm_pos : 0 < m := by
    by_contra! h0
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at heq_mul
    have h2k_pos : 0 < 2 * k - 1 := by omega
    have hprod_pos : 0 < (2 * k - 1) * #G.edgeFinset := Nat.mul_pos h2k_pos hedge_pos
    omega
  let a₀ : Fin m := ⟨0, hm_pos⟩
  have ha₀ := hall_eq a₀ (Finset.mem_univ a₀)
  exact hdvd ⟨#(Finset.univ.filter fun e : G.edgeSet ↦ f e = a₀), ha₀.symm⟩

end RegularBounds

/-! ### Concrete non-vacuity and sharpness witnesses on cycle graphs -/

section Witnesses

private lemma fin_add_one_sub_self (n : ℕ) (a : Fin (n + 3)) : (a + 1) - a = 1 :=
  add_sub_cancel_left a 1

private lemma fin_sub_add_sub_self (n : ℕ) (a b : Fin (n + 3)) : (b - a) + (a - b) = 0 := by
  rw [sub_add_sub_cancel, sub_self]

private lemma fin_one_add_one_ne_zero (n : ℕ) : (1 : Fin (n + 3)) + 1 ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one, Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at hval
  omega

private def cycleEdgeHeadSym (n : ℕ) (a b : Fin (n + 3)) : Fin (n + 3) :=
  if b - a = 1 then a
  else if a - b = 1 then b
  else ⟨min a.val b.val, lt_of_le_of_lt (min_le_left _ _) a.isLt⟩

private lemma cycleEdgeHeadSym_symm (n : ℕ) (a b : Fin (n + 3)) :
    cycleEdgeHeadSym n a b = cycleEdgeHeadSym n b a := by
  by_cases hba : b - a = 1
  · have hab : a - b ≠ 1 := by
      intro h
      have h2 : (b - a) + (a - b) = 0 := fin_sub_add_sub_self n a b
      rw [hba, h] at h2
      exact fin_one_add_one_ne_zero n h2
    simp [cycleEdgeHeadSym, hba, hab]
  · by_cases hab : a - b = 1
    · simp [cycleEdgeHeadSym, hba, hab]
    · simp [cycleEdgeHeadSym, hba, hab, min_comm]

private def cycleEdgeHead (n : ℕ) (e : (cycleGraph (n + 3)).edgeSet) : Fin (n + 3) :=
  Sym2.lift ⟨cycleEdgeHeadSym n, cycleEdgeHeadSym_symm n⟩ e.1

private lemma cycleEdgeHead_mk (n : ℕ) (i : Fin (n + 3))
    (h : (cycleGraph (n + 3)).Adj i (i + 1)) :
    cycleEdgeHead n ⟨s(i, i + 1), h⟩ = i := by
  simp [cycleEdgeHead, cycleEdgeHeadSym]

private lemma coe_edge_eq_cycleEdgeHead (n : ℕ) (e : (cycleGraph (n + 3)).edgeSet) :
    (e : Sym2 (Fin (n + 3))) = s(cycleEdgeHead n e, cycleEdgeHead n e + 1) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : a - b = 1 ∨ b - a = 1 := cycleGraph_adj.1 he
    rcases hadj with hab | hba
    · have ha : a = b + 1 := sub_eq_iff_eq_add'.mp hab
      subst ha
      have hsub : (b + 1) - b = 1 := fin_add_one_sub_self n b
      have hnot : b - (b + 1) ≠ 1 := by
        intro h
        have h2 : ((b + 1) - b) + (b - (b + 1)) = 0 := fin_sub_add_sub_self n b (b + 1)
        rw [hsub, h] at h2
        exact fin_one_add_one_ne_zero n h2
      simp only [cycleEdgeHead, Sym2.lift_mk, cycleEdgeHeadSym, hnot, ↓reduceIte, hsub]
      exact Sym2.eq_swap
    · have hb : b = a + 1 := sub_eq_iff_eq_add'.mp hba
      subst hb
      simp [cycleEdgeHead, cycleEdgeHeadSym]

private def cycleModColoring (n m : ℕ) (hm : 0 < m) :
    (cycleGraph (n + 3)).EdgeLabeling (Fin m) :=
  fun e ↦ ⟨(cycleEdgeHead n e).val % m, Nat.mod_lt _ hm⟩

private lemma isStrongEdgeColoring_cycleModColoring (n m : ℕ) (hm : 0 < m)
    (hcheck : ∀ i j : Fin (n + 3), i ≠ j →
      ((cycleGraph (n + 3)).Adj i j ∨ (cycleGraph (n + 3)).Adj i (j + 1) ∨
        (cycleGraph (n + 3)).Adj (i + 1) j ∨ (cycleGraph (n + 3)).Adj (i + 1) (j + 1)) →
      i.val % m ≠ j.val % m) :
    (cycleGraph (n + 3)).IsStrongEdgeColoring (cycleModColoring n m hm) := by
  rw [isStrongEdgeColoring_iff_exists_adj]
  rintro e₁ e₂ hne ⟨u, hu, v, hv, hadj⟩ hcol
  have he₁ := coe_edge_eq_cycleEdgeHead n e₁
  have he₂ := coe_edge_eq_cycleEdgeHead n e₂
  set i := cycleEdgeHead n e₁
  set j := cycleEdgeHead n e₂
  have hij : i ≠ j := fun h ↦ hne (Subtype.ext (by rw [he₁, he₂, h]))
  rw [he₁, Sym2.mem_iff] at hu
  rw [he₂, Sym2.mem_iff] at hv
  have hadj_or : (cycleGraph (n + 3)).Adj i j ∨ (cycleGraph (n + 3)).Adj i (j + 1) ∨
      (cycleGraph (n + 3)).Adj (i + 1) j ∨ (cycleGraph (n + 3)).Adj (i + 1) (j + 1) := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl hadj
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr (Or.inl hadj))
    · exact Or.inr (Or.inr (Or.inr hadj))
  exact hcheck i j hij hadj_or (congrArg Fin.val hcol)

/-- The `5`-cycle `cycleGraph 5` has strong chromatic index `5`. -/
theorem strongChromaticIndex_cycleGraph_five : (cycleGraph 5).strongChromaticIndex = 5 := by
  apply le_antisymm
  · refine strongChromaticIndex_le_iff.mpr ⟨cycleModColoring 2 5 (by decide),
      isStrongEdgeColoring_cycleModColoring 2 5 (by decide) fun i j hij _ ↦ ?_⟩
    simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using Fin.val_injective.ne hij
  · rw [strongChromaticIndex_def]
    let f : Fin 5 → (cycleGraph 5).edgeSet :=
      fun i ↦ ⟨s(i, i + 1), cycleGraph_adj.2 (Or.inr (fin_add_one_sub_self 2 i))⟩
    have hf : Pairwise fun i j : Fin 5 ↦
        ((cycleGraph 5).lineGraph.graphPower 2).Adj (f i) (f j) := by
      intro i j hij
      rw [lineGraph_graphPower_two_adj]
      refine ⟨fun h ↦ hij ?_, ?_⟩
      · have h1 := cycleEdgeHead_mk 2 i (cycleGraph_adj.2 (Or.inr (fin_add_one_sub_self 2 i)))
        have h2 := cycleEdgeHead_mk 2 j (cycleGraph_adj.2 (Or.inr (fin_add_one_sub_self 2 j)))
        exact h1.symm.trans ((congrArg (cycleEdgeHead 2) h).trans h2)
      · have hadj : (cycleGraph 5).Adj i j ∨ (cycleGraph 5).Adj i (j + 1) ∨
            (cycleGraph 5).Adj (i + 1) j ∨ (cycleGraph 5).Adj (i + 1) (j + 1) := by
          revert i j hij
          decide
        rcases hadj with h | h | h | h
        · exact ⟨i, Sym2.mem_mk_left _ _, j, Sym2.mem_mk_left _ _, h⟩
        · exact ⟨i, Sym2.mem_mk_left _ _, j + 1, Sym2.mem_mk_right _ _, h⟩
        · exact ⟨i + 1, Sym2.mem_mk_right _ _, j, Sym2.mem_mk_left _ _, h⟩
        · exact ⟨i + 1, Sym2.mem_mk_right _ _, j + 1, Sym2.mem_mk_right _ _, h⟩
    have hle := le_chromaticNumber_of_pairwise_adj (by simp : 5 ≤ Nat.card (Fin 5)) f hf
    exact hle

/-- The `6`-cycle `cycleGraph 6` has strong chromatic index `3`. -/
theorem strongChromaticIndex_cycleGraph_six : (cycleGraph 6).strongChromaticIndex = 3 := by
  apply le_antisymm
  · exact strongChromaticIndex_le_iff.mpr ⟨cycleModColoring 3 3 (by decide),
      isStrongEdgeColoring_cycleModColoring 3 3 (by decide) (by decide)⟩
  · rw [strongChromaticIndex_def]
    let f : Fin 3 → (cycleGraph 6).edgeSet :=
      fun i ↦ ⟨s(i.castAdd 3, i.castAdd 3 + 1),
        cycleGraph_adj.2 (Or.inr (fin_add_one_sub_self 3 (i.castAdd 3)))⟩
    have hf : Pairwise fun i j : Fin 3 ↦
        ((cycleGraph 6).lineGraph.graphPower 2).Adj (f i) (f j) := by
      intro i j hij
      rw [lineGraph_graphPower_two_adj]
      refine ⟨fun h ↦ hij ?_, ?_⟩
      · have h1 := cycleEdgeHead_mk 3 (i.castAdd 3)
          (cycleGraph_adj.2 (Or.inr (fin_add_one_sub_self 3 (i.castAdd 3))))
        have h2 := cycleEdgeHead_mk 3 (j.castAdd 3)
          (cycleGraph_adj.2 (Or.inr (fin_add_one_sub_self 3 (j.castAdd 3))))
        have h12 := h1.symm.trans ((congrArg (cycleEdgeHead 3) h).trans h2)
        exact Fin.ext (by simpa using congrArg Fin.val h12)
      · have hadj : (cycleGraph 6).Adj (i.castAdd 3) (j.castAdd 3) ∨
            (cycleGraph 6).Adj (i.castAdd 3) (j.castAdd 3 + 1) ∨
            (cycleGraph 6).Adj (i.castAdd 3 + 1) (j.castAdd 3) ∨
            (cycleGraph 6).Adj (i.castAdd 3 + 1) (j.castAdd 3 + 1) := by
          revert i j hij
          decide
        rcases hadj with h | h | h | h
        · exact ⟨i.castAdd 3, Sym2.mem_mk_left _ _, j.castAdd 3, Sym2.mem_mk_left _ _, h⟩
        · exact ⟨i.castAdd 3, Sym2.mem_mk_left _ _, j.castAdd 3 + 1, Sym2.mem_mk_right _ _, h⟩
        · exact ⟨i.castAdd 3 + 1, Sym2.mem_mk_right _ _, j.castAdd 3, Sym2.mem_mk_left _ _, h⟩
        · exact ⟨i.castAdd 3 + 1, Sym2.mem_mk_right _ _,
            j.castAdd 3 + 1, Sym2.mem_mk_right _ _, h⟩
    have hle := le_chromaticNumber_of_pairwise_adj (by simp : 3 ≤ Nat.card (Fin 3)) f hf
    exact hle

/-- The `8`-cycle `cycleGraph 8` has strong chromatic index `4`. -/
theorem strongChromaticIndex_cycleGraph_eight : (cycleGraph 8).strongChromaticIndex = 4 := by
  apply le_antisymm
  · exact strongChromaticIndex_le_iff.mpr ⟨cycleModColoring 5 4 (by decide),
      isStrongEdgeColoring_cycleModColoring 5 4 (by decide) (by decide)⟩
  · have hreg : (cycleGraph 8).IsRegularOfDegree 2 :=
      fun _ ↦ cycleGraph_degree_three_le
    have hedge : #(cycleGraph 8).edgeFinset = 8 := by
      have h2 := hreg.two_mul_card_edgeFinset_eq
      simp only [Fintype.card_fin] at h2
      omega
    have hdvd : ¬ (2 * 2 - 1) ∣ #(cycleGraph 8).edgeFinset := by
      rw [hedge]
      decide
    have hle := hreg.two_mul_le_strongChromaticIndex_of_not_dvd (by decide) hdvd
    exact hle

end Witnesses

end SimpleGraph
