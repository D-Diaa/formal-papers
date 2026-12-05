module

public import PaperLib.Combinatorics.Digraph.BipartiteCycle
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Rainbow Paths, Rainbow Cycles, and Aharoni's Rainbow Cycle Conjecture

This module develops the foundational theory of simple edge-colored graphs modeled as color-indexed
families `G : C → SimpleGraph V` (allowing parallel edges of distinct colors while forbidding
self-loops and parallel edges of the same color), rainbow paths and rainbow cycles, star color
classes, the pigeonhole rainbow cycle theorem, and Aharoni's rainbow cycle conjecture with its
unconditional `r = 1` base case and implication (under standard Lean axioms) to the
Caccetta–Häggkvist conjecture:

1. **Color-class families, defect, and star structure**: `SimpleGraph.activeColors`,
   `SimpleGraph.inducedColors`, `SimpleGraph.colorClassDefect`, `SimpleGraph.IsStarAt`,
   `SimpleGraph.HasStarCenter`, `SimpleGraph.IsStarVertex`, center uniqueness for stars with at
   least two edges, exact edge-to-neighbor cardinality identity, and the structural trichotomy
   `SimpleGraph.isStarAt_or_exists_matching_two_or_triangle`.
2. **Rainbow paths and rainbow cycles**: vertex- and color-simple `SimpleGraph.RainbowPath` with
   full path-manipulation API (`nil`, `single`, `reverse`, `cons`, `snoc`, `append`, `take`,
   `drop`, `ofLe`, `UsesColorsIn`, `InVertexSet`), vertex- and color-simple
   `SimpleGraph.RainbowCycle` of length `l ≥ 2` with `ofTwoColors`, `ofPathAndEdge`,
   `ofSimpleGraphCycle`, `ofLe`, `concatPaths`, bounded-length predicate
   `SimpleGraph.HasRainbowCycleOfLengthLe`, and the pigeonhole theorem
   `SimpleGraph.exists_rainbowCycle_of_card_le`.
3. **Aharoni's rainbow cycle conjecture (canonical open `Prop` under standard Lean axioms)**:
   `SimpleGraph.AharoniRainbowCycleConjectureAt`, `SimpleGraph.AharoniRainbowCycleConjecture`,
   equivalence with `Nat.ceil ((n : ℝ) / (r : ℝ))`, universe-polymorphic finite-carrier equivalence
   `SimpleGraph.aharoniRainbowCycleConjectureAt_iff_fintype`, the unconditional `r = 1` base case
   `SimpleGraph.aharoniRainbowCycleConjectureAt_one`, the canonical digraph-to-color-family
   reduction `Digraph.toColorFamily`, cycle extraction
   `Digraph.IsLoopless.nonempty_indexedCycle_of_rainbowCycle`, and the conditional implication
   `SimpleGraph.caccettaHaggkvistConjecture_of_aharoniRainbowCycleConjecture`.
4. **Non-vacuity and sharpness witnesses**: rainbow triangle and star/non-star separation on
   `Fin 3`, and rainbow digon and empty-family negative witnesses on `Fin 2`.

## Main declarations

- `SimpleGraph.activeColors`, `SimpleGraph.inducedColors`, `SimpleGraph.colorClassDefect`,
  `SimpleGraph.colorClassDefect_eq_sum_filter`, `SimpleGraph.colorClassDefect_eq_sum_of_nonempty`,
  `SimpleGraph.colorClassDefect_eq_zero_iff`
- `SimpleGraph.IsStarAt`, `SimpleGraph.IsStarAt.center_unique`,
  `SimpleGraph.IsStarAt.ncard_edgeSet_eq_ncard_neighborSet`,
  `SimpleGraph.isStarAt_or_exists_matching_two_or_triangle`,
  `SimpleGraph.HasStarCenter`, `SimpleGraph.IsStarVertex`
- `SimpleGraph.RainbowPath`, `SimpleGraph.RainbowPath.UsesColorsIn`,
  `SimpleGraph.RainbowPath.InVertexSet`, `SimpleGraph.RainbowPath.nil`,
  `SimpleGraph.RainbowPath.single`, `SimpleGraph.RainbowPath.reverse`,
  `SimpleGraph.RainbowPath.cons`, `SimpleGraph.RainbowPath.snoc`,
  `SimpleGraph.RainbowPath.append`, `SimpleGraph.RainbowPath.take`,
  `SimpleGraph.RainbowPath.drop`, `SimpleGraph.RainbowPath.ofLe`
- `SimpleGraph.RainbowCycle`, `SimpleGraph.HasRainbowCycleOfLengthLe`,
  `SimpleGraph.RainbowCycle.ofTwoColors`, `SimpleGraph.RainbowCycle.ofPathAndEdge`,
  `SimpleGraph.RainbowCycle.ofSimpleGraphCycle`, `SimpleGraph.RainbowCycle.ofLe`,
  `SimpleGraph.RainbowCycle.nonempty_concatPaths`, `SimpleGraph.RainbowCycle.concatPaths`,
  `SimpleGraph.exists_rainbowCycle_of_card_le`
- `SimpleGraph.AharoniRainbowCycleConjectureAt`, `SimpleGraph.AharoniRainbowCycleConjecture`,
  `SimpleGraph.aharoniRainbowCycleConjectureAt_iff_natCeil`,
  `SimpleGraph.aharoniRainbowCycleConjectureAt_iff_fintype`,
  `SimpleGraph.aharoniRainbowCycleConjectureAt_one`
- `Digraph.toColorFamily`, `Digraph.IsLoopless.ncard_edgeSet_toColorFamily`,
  `Digraph.IsLoopless.nonempty_indexedCycle_of_rainbowCycle`,
  `SimpleGraph.caccettaHaggkvistConjecture_of_aharoniRainbowCycleConjecture`
- `SimpleGraph.exists_rainbowCycle_fin_three`, `SimpleGraph.exists_rainbowCycle_fin_two`,
  `SimpleGraph.not_hasRainbowCycleOfLengthLe_bot`,
  `SimpleGraph.exists_fin_three_star_and_nonstar_separation`
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### Section 1: Color-Class Families, Defect, and Star Structure -/

section ColorClassHelpers
variable {V C : Type*}

/-- The set `C(G)` of active colors appearing in a color-indexed family `G : C → SimpleGraph V`,
consisting of all colors whose color class has at least one edge. -/
def activeColors (G : C → SimpleGraph V) : Set C := {c | (G c).edgeSet.Nonempty}

/-- Definitional unfolding of `SimpleGraph.activeColors`. -/
lemma activeColors_def (G : C → SimpleGraph V) :
    activeColors G = {c | (G c).edgeSet.Nonempty} := rfl

@[simp, grind =] theorem mem_activeColors_iff {G : C → SimpleGraph V} {c : C} :
    c ∈ activeColors G ↔ (G c).edgeSet.Nonempty := .rfl

/-- A color `c` is active in `G` if and only if some pair of vertices is adjacent in `G c`. -/
theorem mem_activeColors_iff_exists_adj {G : C → SimpleGraph V} {c : C} :
    c ∈ activeColors G ↔ ∃ u v, (G c).Adj u v := by
  simp only [mem_activeColors_iff, Set.Nonempty, Sym2.exists, mem_edgeSet]

/-- The set `C(X) = C(G[X])` of colors appearing on edges with both endpoints in `X`. -/
def inducedColors (G : C → SimpleGraph V) (X : Set V) : Set C :=
  {c | ∃ u ∈ X, ∃ v ∈ X, (G c).Adj u v}

/-- Definitional unfolding of `SimpleGraph.inducedColors`. -/
lemma inducedColors_def (G : C → SimpleGraph V) (X : Set V) :
    inducedColors G X = {c | ∃ u ∈ X, ∃ v ∈ X, (G c).Adj u v} := rfl

@[simp, grind =] theorem mem_inducedColors_iff {G : C → SimpleGraph V} {X : Set V} {c : C} :
    c ∈ inducedColors G X ↔ ∃ u ∈ X, ∃ v ∈ X, (G c).Adj u v := .rfl

/-- Every color appearing in `G[X]` is an active color of `G`. -/
theorem inducedColors_subset_activeColors (G : C → SimpleGraph V) (X : Set V) :
    inducedColors G X ⊆ activeColors G := by
  rintro c ⟨u, -, v, -, huv⟩; exact mem_activeColors_iff_exists_adj.mpr ⟨u, v, huv⟩

/-- `inducedColors G X` is monotone in the vertex subset `X`. -/
theorem inducedColors_mono (G : C → SimpleGraph V) {X Y : Set V} (hXY : X ⊆ Y) :
    inducedColors G X ⊆ inducedColors G Y := by
  rintro c ⟨u, hu, v, hv, huv⟩; exact ⟨u, hXY hu, v, hXY hv, huv⟩

@[simp] theorem inducedColors_univ (G : C → SimpleGraph V) :
    inducedColors G Set.univ = activeColors G := by
  ext c; rw [mem_inducedColors_iff, mem_activeColors_iff_exists_adj]; simp

/-- The `r`-defect of a finite color-class family `G : C → SimpleGraph V`, summing `r - |E(G c)|`
(truncated at `0` in `ℕ`) over all active color classes `c ∈ activeColors G`. -/
noncomputable def colorClassDefect [Finite V] (G : C → SimpleGraph V) [Fintype C] (r : ℕ) :
    ℕ := by
  classical
  exact ∑ c : C, if (G c).edgeSet.Nonempty then
    (r - (Set.toFinite (G c).edgeSet).toFinset.card) else 0

/-- Definitional unfolding of `SimpleGraph.colorClassDefect`. -/
lemma colorClassDefect_def [Finite V] (G : C → SimpleGraph V) [Fintype C] (r : ℕ) :
    colorClassDefect G r =
      ∑ c : C, @ite ℕ ((G c).edgeSet.Nonempty) (Classical.propDecidable _)
        (r - (G c).edgeSet.ncard) 0 := by
  classical
  simp only [colorClassDefect]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card (G c).edgeSet (Set.toFinite _)]

/-- `colorClassDefect G r` equals the sum of `r - (G c).edgeSet.ncard` over active colors. -/
theorem colorClassDefect_eq_sum_filter [Finite V] (G : C → SimpleGraph V) [Fintype C] (r : ℕ) :
    colorClassDefect G r =
      ∑ c ∈ @Finset.filter C (fun c ↦ (G c).edgeSet.Nonempty)
        (fun _ ↦ Classical.propDecidable _) Finset.univ, (r - (G c).edgeSet.ncard) := by
  classical rw [colorClassDefect_def, Finset.sum_filter]

/-- When every color class is nonempty, `colorClassDefect G r` sums `r - (G c).edgeSet.ncard`
over all `c : C`. -/
theorem colorClassDefect_eq_sum_of_nonempty [Finite V] (G : C → SimpleGraph V) [Fintype C]
    (r : ℕ) (h : ∀ c, (G c).edgeSet.Nonempty) :
    colorClassDefect G r = ∑ c : C, (r - (G c).edgeSet.ncard) := by
  classical
  rw [colorClassDefect_def]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [h c]

/-- `colorClassDefect G r = 0` if and only if every active color class has at least `r` edges. -/
theorem colorClassDefect_eq_zero_iff [Finite V] (G : C → SimpleGraph V) [Fintype C] (r : ℕ) :
    colorClassDefect G r = 0 ↔ ∀ c, (G c).edgeSet.Nonempty → r ≤ (G c).edgeSet.ncard := by
  classical
  rw [colorClassDefect_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h c hc ↦ ?_, fun h c _ ↦ ?_⟩
  · have h0 := h c (Finset.mem_univ c)
    simp only [hc, ↓reduceIte] at h0
    exact Nat.sub_eq_zero_iff_le.mp h0
  · by_cases hc : (G c).edgeSet.Nonempty
    · simp [hc, Nat.sub_eq_zero_iff_le.mpr (h c hc)]
    · simp [hc]

/-- A simple graph `H` is a *star graph* centered at `v` if it has at least one edge and every edge
of `H` is incident to `v`. -/
def IsStarAt (H : SimpleGraph V) (v : V) : Prop :=
  H.edgeSet.Nonempty ∧ ∀ x y, H.Adj x y → x = v ∨ y = v

/-- Definitional unfolding of `SimpleGraph.IsStarAt`. -/
lemma isStarAt_def (H : SimpleGraph V) (v : V) :
    H.IsStarAt v = (H.edgeSet.Nonempty ∧ ∀ x y, H.Adj x y → x = v ∨ y = v) := rfl

@[grind =] theorem isStarAt_iff {H : SimpleGraph V} {v : V} :
    H.IsStarAt v ↔ H.edgeSet.Nonempty ∧ ∀ x y, H.Adj x y → x = v ∨ y = v := .rfl

/-- In a star graph centered at `v`, two vertices are adjacent if and only if one is `v` and the
other lies in `H.neighborSet v`. -/
theorem IsStarAt.adj_iff {H : SimpleGraph V} {v : V} (h : H.IsStarAt v) (x y : V) :
    H.Adj x y ↔ (x = v ∧ y ∈ H.neighborSet v) ∨ (y = v ∧ x ∈ H.neighborSet v) := by
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · rcases h.2 x y hxy with rfl | rfl
    · exact .inl ⟨rfl, hxy⟩
    · exact .inr ⟨rfl, hxy.symm⟩
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · exact hy
    · exact hx.symm

/-- A star graph with at least two edges has a unique center. -/
theorem IsStarAt.center_unique {H : SimpleGraph V} {u v : V}
    (hu : H.IsStarAt u) (hv : H.IsStarAt v) (h2 : 2 ≤ H.edgeSet.ncard) : u = v := by
  by_contra hne
  have hsub : H.edgeSet ⊆ {s(u, v)} := fun e he ↦ by
    induction e with | h x y =>
      rw [mem_edgeSet] at he
      rcases hu.2 x y he with hxu | hyu
      · subst hxu
        rcases hv.2 x y he with hxv | hyv
        · exact (hne hxv).elim
        · subst hyv; exact Set.mem_singleton _
      · subst hyu
        rcases hv.2 x y he with hxv | hyv
        · subst hxv; exact Set.mem_singleton_iff.mpr Sym2.eq_swap
        · exact (hne hyv).elim
  have hle : H.edgeSet.ncard ≤ ({s(u, v)} : Set (Sym2 V)).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at hle; omega

/-- The edge set of a star graph centered at `v` has the same cardinality as `H.neighborSet v`. -/
theorem IsStarAt.ncard_edgeSet_eq_ncard_neighborSet {H : SimpleGraph V} {v : V}
    (h : H.IsStarAt v) : H.edgeSet.ncard = (H.neighborSet v).ncard := by
  have himg : H.edgeSet = (fun w : V ↦ s(v, w)) '' H.neighborSet v := by
    ext e
    induction e with | h x y =>
      simp only [mem_edgeSet, Set.mem_image, mem_neighborSet]
      refine ⟨fun hxy ↦ ?_, ?_⟩
      · rcases h.2 x y hxy with rfl | rfl
        · exact ⟨y, hxy, rfl⟩
        · exact ⟨x, hxy.symm, Sym2.eq_swap⟩
      · rintro ⟨w, hvw, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvw
        · exact hvw.symm
  have hinj : Injective (fun w : V ↦ s(v, w)) := fun w₁ w₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  rw [himg, Set.ncard_image_of_injective _ hinj]

/-- **Structural trichotomy for graphs with at least two edges**: any simple graph `H` with
`2 ≤ H.edgeSet.ncard` is either a star graph, contains a 2-edge matching (two vertex-disjoint
edges), or contains a triangle. -/
theorem isStarAt_or_exists_matching_two_or_triangle {H : SimpleGraph V}
    (h2 : 2 ≤ H.edgeSet.ncard) :
    (∃ v, H.IsStarAt v) ∨
      (∃ u₁ v₁ u₂ v₂, H.Adj u₁ v₁ ∧ H.Adj u₂ v₂ ∧ Disjoint ({u₁, v₁} : Set V) {u₂, v₂}) ∨
      (∃ u v w, H.Adj u v ∧ H.Adj v w ∧ H.Adj w u) := by
  have hne : H.edgeSet.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty] at h2; omega
  by_cases hmatch :
      ∃ u₁ v₁ u₂ v₂, H.Adj u₁ v₁ ∧ H.Adj u₂ v₂ ∧ Disjoint ({u₁, v₁} : Set V) {u₂, v₂}
  · exact .inr (.inl hmatch)
  by_cases htri : ∃ u v w, H.Adj u v ∧ H.Adj v w ∧ H.Adj w u
  · exact .inr (.inr htri)
  left
  have hnt : H.edgeSet.Nontrivial :=
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega)).1
  rcases hnt with ⟨e₁, he₁, e₂, he₂, hne12⟩
  induction e₁ with | h a b =>
  induction e₂ with | h c d =>
    rw [mem_edgeSet] at he₁ he₂
    have htouch : ¬ Disjoint ({a, b} : Set V) {c, d} := fun hd ↦ hmatch ⟨a, b, c, d, he₁, he₂, hd⟩
    rcases Set.not_disjoint_iff.mp htouch with ⟨v, hv1, hv2⟩
    have hcenter : ∃ w₁ w₂, w₁ ≠ w₂ ∧ H.Adj v w₁ ∧ H.Adj v w₂ := by
      rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
      · exact ⟨b, d, fun hbd ↦ hne12 (by rw [hbd]), he₁, he₂⟩
      · exact ⟨b, c, fun hbc ↦ hne12 (by rw [hbc, Sym2.eq_swap]), he₁, he₂.symm⟩
      · exact ⟨a, d, fun had ↦ hne12 (by rw [had, Sym2.eq_swap]), he₁.symm, he₂⟩
      · exact ⟨a, c, fun hac ↦ hne12 (by rw [hac]), he₁.symm, he₂.symm⟩
    rcases hcenter with ⟨w₁, w₂, hwne, hvw₁, hvw₂⟩
    refine ⟨v, hne, fun x y hxy ↦ ?_⟩
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hxv, hyv⟩
    rcases Set.not_disjoint_iff.mp (fun hd ↦ hmatch ⟨v, w₁, x, y, hvw₁, hxy, hd⟩) with ⟨p, hp1, hp2⟩
    rcases Set.not_disjoint_iff.mp (fun hd ↦ hmatch ⟨v, w₂, x, y, hvw₂, hxy, hd⟩) with ⟨q, hq1, hq2⟩
    have hpw₁ : p = w₁ := by
      rcases hp1 with rfl | rfl
      · rcases hp2 with rfl | rfl <;> first | exact (hxv rfl).elim | exact (hyv rfl).elim
      · rfl
    have hqw₂ : q = w₂ := by
      rcases hq1 with rfl | rfl
      · rcases hq2 with rfl | rfl <;> first | exact (hxv rfl).elim | exact (hyv rfl).elim
      · rfl
    subst hpw₁; subst hqw₂
    rcases hp2 with rfl | rfl <;> rcases hq2 with hq | hq
    · exact hwne hq.symm
    · subst hq; exact htri ⟨v, p, q, hvw₁, hxy, hvw₂.symm⟩
    · subst hq; exact htri ⟨v, q, p, hvw₂, hxy, hvw₁.symm⟩
    · exact hwne hq.symm

/-- A simple graph `H` has a star center if there exists `v : V` such that `H.IsStarAt v`. -/
def HasStarCenter (H : SimpleGraph V) : Prop := ∃ v, H.IsStarAt v

/-- Definitional unfolding of `SimpleGraph.HasStarCenter`. -/
lemma hasStarCenter_def (H : SimpleGraph V) : H.HasStarCenter = ∃ v, H.IsStarAt v := rfl

@[simp, grind =] theorem hasStarCenter_iff {H : SimpleGraph V} :
    H.HasStarCenter ↔ ∃ v, H.IsStarAt v := .rfl

/-- A vertex `v : V` is a *star vertex* of `G : C → SimpleGraph V` if some color class `G c` is
a star graph centered at `v`. -/
def IsStarVertex (G : C → SimpleGraph V) (v : V) : Prop := ∃ c, (G c).IsStarAt v

/-- Definitional unfolding of `SimpleGraph.IsStarVertex`. -/
lemma isStarVertex_def (G : C → SimpleGraph V) (v : V) :
    IsStarVertex G v = ∃ c, (G c).IsStarAt v := rfl

@[simp, grind =] theorem isStarVertex_iff {G : C → SimpleGraph V} {v : V} :
    IsStarVertex G v ↔ ∃ c, (G c).IsStarAt v := .rfl

end ColorClassHelpers

/-! ### Section 2: Rainbow Paths and Rainbow Cycles -/

section RainbowPathsAndCycles
variable {V C : Type*}

/-- A vertex-simple, color-simple (rainbow) path of length `l` from `u` to `v` in an edge-colored
graph `G : C → SimpleGraph V`. -/
@[ext]
structure RainbowPath (G : C → SimpleGraph V) (u v : V) (l : ℕ) where
  /-- The ordered sequence of `l + 1` vertices along the path. -/
  verts : Fin (l + 1) → V
  /-- The ordered sequence of `l` edge colors along the path. -/
  colors : Fin l → C
  /-- All vertices on the path are pairwise distinct. -/
  verts_injective : Injective verts
  /-- All edge colors on the path are pairwise distinct. -/
  colors_injective : Injective colors
  /-- The path starts at `u`. -/
  start_eq : verts 0 = u
  /-- The path ends at `v`. -/
  end_eq : verts (Fin.last l) = v
  /-- Each step `i` is an edge of color `colors i`. -/
  adj : ∀ i : Fin l, (G (colors i)).Adj (verts i.castSucc) (verts i.succ)

namespace RainbowPath

/-- A rainbow path uses colors in `S : Set C` if every edge color belongs to `S`. -/
def UsesColorsIn {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (S : Set C) : Prop := ∀ i : Fin l, p.colors i ∈ S

/-- Definitional unfolding of `RainbowPath.UsesColorsIn`. -/
lemma usesColorsIn_def {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (S : Set C) :
    p.UsesColorsIn S = ∀ i : Fin l, p.colors i ∈ S := rfl

@[simp, grind =] theorem usesColorsIn_iff {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    {p : RainbowPath G u v l} {S : Set C} :
    p.UsesColorsIn S ↔ ∀ i : Fin l, p.colors i ∈ S := .rfl

/-- `UsesColorsIn` is monotone in the color set `S`. -/
theorem UsesColorsIn.mono {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    {p : RainbowPath G u v l} {S T : Set C} (hST : S ⊆ T) (hp : p.UsesColorsIn S) :
    p.UsesColorsIn T := fun i ↦ hST (hp i)

/-- A rainbow path lies in vertex set `X : Set V` if every vertex of the path belongs to `X`. -/
def InVertexSet {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (X : Set V) : Prop := ∀ i : Fin (l + 1), p.verts i ∈ X

/-- Definitional unfolding of `RainbowPath.InVertexSet`. -/
lemma inVertexSet_def {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (X : Set V) :
    p.InVertexSet X = ∀ i : Fin (l + 1), p.verts i ∈ X := rfl

@[simp, grind =] theorem inVertexSet_iff {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    {p : RainbowPath G u v l} {X : Set V} :
    p.InVertexSet X ↔ ∀ i : Fin (l + 1), p.verts i ∈ X := .rfl

/-- `InVertexSet` is monotone in the vertex set `X`. -/
theorem InVertexSet.mono {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    {p : RainbowPath G u v l} {X Y : Set V} (hXY : X ⊆ Y) (hp : p.InVertexSet X) :
    p.InVertexSet Y := fun i ↦ hXY (hp i)

/-- If a rainbow path lies in `X`, then all of its colors lie in `inducedColors G X`. -/
theorem InVertexSet.usesColorsIn_inducedColors {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    {p : RainbowPath G u v l} {X : Set V} (hp : p.InVertexSet X) :
    p.UsesColorsIn (inducedColors G X) :=
  fun i ↦ ⟨p.verts i.castSucc, hp i.castSucc, p.verts i.succ, hp i.succ, p.adj i⟩

/-- The trivial rainbow path of length `0` at a vertex `u`. -/
def nil (G : C → SimpleGraph V) (u : V) : RainbowPath G u u 0 where
  verts _ := u
  colors := Fin.elim0
  verts_injective i j _ := Fin.ext (by omega)
  colors_injective i := i.elim0
  start_eq := rfl
  end_eq := rfl
  adj i := i.elim0

@[simp] theorem nil_verts (G : C → SimpleGraph V) (u : V) (i : Fin 1) :
    (nil G u).verts i = u := rfl

/-- A single edge `u --c-- v` as a rainbow path of length `1`. -/
def single {G : C → SimpleGraph V} {u v : V} {c : C} (h : (G c).Adj u v) :
    RainbowPath G u v 1 where
  verts i := if i.val = 0 then u else v
  colors _ := c
  verts_injective i j hij := by fin_cases i <;> fin_cases j <;> simp_all [h.ne, h.ne.symm]
  colors_injective i j _ := Fin.ext (by omega)
  start_eq := rfl
  end_eq := rfl
  adj i := by fin_cases i; simpa using h

@[simp] theorem single_verts_zero {G : C → SimpleGraph V} {u v : V} {c : C} (h : (G c).Adj u v) :
    (single h).verts 0 = u := rfl

@[simp] theorem single_verts_one {G : C → SimpleGraph V} {u v : V} {c : C} (h : (G c).Adj u v) :
    (single h).verts 1 = v := rfl

@[simp] theorem single_colors {G : C → SimpleGraph V} {u v : V} {c : C} (h : (G c).Adj u v)
    (i : Fin 1) : (single h).colors i = c := rfl

/-- Reversing a rainbow path from `u` to `v` produces a rainbow path from `v` to `u`. -/
def reverse {G : C → SimpleGraph V} {u v : V} {l : ℕ} (p : RainbowPath G u v l) :
    RainbowPath G v u l where
  verts i := p.verts i.rev
  colors i := p.colors i.rev
  verts_injective := p.verts_injective.comp Fin.rev_injective
  colors_injective := p.colors_injective.comp Fin.rev_injective
  start_eq := by simp [p.end_eq]
  end_eq := by simp [p.start_eq]
  adj i := by
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp
    rw [h1, h2]; exact (p.adj i.rev).symm

@[simp] theorem reverse_verts {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (i : Fin (l + 1)) : p.reverse.verts i = p.verts i.rev := rfl

@[simp] theorem reverse_colors {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (i : Fin l) : p.reverse.colors i = p.colors i.rev := rfl

@[simp] theorem reverse_reverse {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) : p.reverse.reverse = p := by
  ext i
  · exact congrArg p.verts (Fin.rev_rev i)
  · exact congrArg p.colors (Fin.rev_rev i)

/-- Prepending an edge `u --c-- v` to a rainbow path `p` from `v` to `w`, when `u` is not on `p`
and `c` is not used by `p`. -/
def cons {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (h : (G c).Adj u v) (p : RainbowPath G v w l)
    (hu : ∀ i, p.verts i ≠ u) (hc : ∀ i, p.colors i ≠ c) :
    RainbowPath G u w (l + 1) where
  verts := Fin.cons u p.verts
  colors := Fin.cons c p.colors
  verts_injective := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · rfl
    · simp only [Fin.cons_zero, Fin.cons_succ] at hij; exact (hu j' hij.symm).elim
    · simp only [Fin.cons_zero, Fin.cons_succ] at hij; exact (hu i' hij).elim
    · simp only [Fin.cons_succ] at hij; exact congrArg Fin.succ (p.verts_injective hij)
  colors_injective := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · rfl
    · simp only [Fin.cons_zero, Fin.cons_succ] at hij; exact (hc j' hij.symm).elim
    · simp only [Fin.cons_zero, Fin.cons_succ] at hij; exact (hc i' hij).elim
    · simp only [Fin.cons_succ] at hij; exact congrArg Fin.succ (p.colors_injective hij)
  start_eq := by simp
  end_eq := by rw [show Fin.last (l + 1) = (Fin.last l).succ from rfl, Fin.cons_succ, p.end_eq]
  adj i := Fin.cases (by simpa [p.start_eq] using h) (fun i' ↦ by simpa using p.adj i') i

@[simp] theorem cons_verts_zero {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (h : (G c).Adj u v) (p : RainbowPath G v w l) (hu : ∀ i, p.verts i ≠ u)
    (hc : ∀ i, p.colors i ≠ c) : (p.cons h hu hc).verts 0 = u := rfl

@[simp] theorem cons_verts_succ {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (h : (G c).Adj u v) (p : RainbowPath G v w l) (hu : ∀ i, p.verts i ≠ u)
    (hc : ∀ i, p.colors i ≠ c) (i : Fin (l + 1)) : (p.cons h hu hc).verts i.succ = p.verts i := rfl

@[simp] theorem cons_colors_zero {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (h : (G c).Adj u v) (p : RainbowPath G v w l) (hu : ∀ i, p.verts i ≠ u)
    (hc : ∀ i, p.colors i ≠ c) : (p.cons h hu hc).colors 0 = c := rfl

@[simp] theorem cons_colors_succ {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (h : (G c).Adj u v) (p : RainbowPath G v w l) (hu : ∀ i, p.verts i ≠ u)
    (hc : ∀ i, p.colors i ≠ c) (i : Fin l) : (p.cons h hu hc).colors i.succ = p.colors i := rfl

/-- Appending an edge `v --c-- w` to the end of a rainbow path `p` from `u` to `v`, when `w` is
not on `p` and `c` is not used by `p`. -/
def snoc {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (p : RainbowPath G u v l) (h : (G c).Adj v w)
    (hw : ∀ i, p.verts i ≠ w) (hc : ∀ i, p.colors i ≠ c) :
    RainbowPath G u w (l + 1) where
  verts := Fin.snoc p.verts w
  colors := Fin.snoc p.colors c
  verts_injective := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hw j' hij.symm).elim
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hw i' hij).elim
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (p.verts_injective hij)
  colors_injective := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hc j' hij.symm).elim
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hc i' hij).elim
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (p.colors_injective hij)
  start_eq := by
    rw [show (0 : Fin (l + 2)) = (0 : Fin (l + 1)).castSucc from rfl, Fin.snoc_castSucc, p.start_eq]
  end_eq := by simp
  adj i := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · rw [show (Fin.last l).succ = Fin.last (l + 1) from rfl, Fin.snoc_last, Fin.snoc_last,
        Fin.snoc_castSucc, p.end_eq]
      exact h
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact p.adj i'

@[simp] theorem snoc_verts_castSucc {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (p : RainbowPath G u v l) (h : (G c).Adj v w) (hw : ∀ i, p.verts i ≠ w)
    (hc : ∀ i, p.colors i ≠ c) (i : Fin (l + 1)) :
    (p.snoc h hw hc).verts i.castSucc = p.verts i := by simp [snoc]

@[simp] theorem snoc_verts_last {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (p : RainbowPath G u v l) (h : (G c).Adj v w) (hw : ∀ i, p.verts i ≠ w)
    (hc : ∀ i, p.colors i ≠ c) : (p.snoc h hw hc).verts (Fin.last (l + 1)) = w := by simp [snoc]

@[simp] theorem snoc_colors_castSucc {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (p : RainbowPath G u v l) (h : (G c).Adj v w) (hw : ∀ i, p.verts i ≠ w)
    (hc : ∀ i, p.colors i ≠ c) (i : Fin l) :
    (p.snoc h hw hc).colors i.castSucc = p.colors i := by simp [snoc]

@[simp] theorem snoc_colors_last {G : C → SimpleGraph V} {u v w : V} {c : C} {l : ℕ}
    (p : RainbowPath G u v l) (h : (G c).Adj v w) (hw : ∀ i, p.verts i ≠ w)
    (hc : ∀ i, p.colors i ≠ c) : (p.snoc h hw hc).colors (Fin.last l) = c := by simp [snoc]

/-- Concatenating two rainbow paths `p : RainbowPath G u v l₁` and `q : RainbowPath G v w l₂`
that meet only at the shared endpoint `v` and use disjoint sets of colors. -/
def append {G : C → SimpleGraph V} {u v w : V} {l₁ l₂ : ℕ}
    (p : RainbowPath G u v l₁) (q : RainbowPath G v w l₂)
    (hv : ∀ (i : Fin (l₁ + 1)) (j : Fin (l₂ + 1)),
      p.verts i = q.verts j → i = Fin.last l₁ ∧ j = 0)
    (hc : ∀ (i : Fin l₁) (j : Fin l₂), p.colors i ≠ q.colors j) :
    RainbowPath G u w (l₁ + l₂) where
  verts k := if h : k.val < l₁ then p.verts ⟨k.val, by omega⟩ else q.verts ⟨k.val - l₁, by omega⟩
  colors k := if h : k.val < l₁ then p.colors ⟨k.val, h⟩ else q.colors ⟨k.val - l₁, by omega⟩
  verts_injective i j hij := by
    dsimp only at hij
    split_ifs at hij with hi hj hj
    · have hval : (⟨i.val, by omega⟩ : Fin (l₁ + 1)).val = (⟨j.val, by omega⟩ : Fin (l₁ + 1)).val :=
        congrArg Fin.val (p.verts_injective hij)
      exact Fin.ext hval
    · have h1 := (hv ⟨i.val, by omega⟩ ⟨j.val - l₁, by omega⟩ hij).1
      have hval : i.val = l₁ := by simpa using congrArg Fin.val h1
      omega
    · have h1 := (hv ⟨j.val, by omega⟩ ⟨i.val - l₁, by omega⟩ hij.symm).1
      have hval : j.val = l₁ := by simpa using congrArg Fin.val h1
      omega
    · have hval : i.val - l₁ = j.val - l₁ := congrArg Fin.val (q.verts_injective hij)
      exact Fin.ext (by omega)
  colors_injective i j hij := by
    dsimp only at hij
    split_ifs at hij with hi hj hj
    · have hval : (⟨i.val, hi⟩ : Fin l₁).val = (⟨j.val, hj⟩ : Fin l₁).val :=
        congrArg Fin.val (p.colors_injective hij)
      exact Fin.ext hval
    · exact (hc ⟨i.val, hi⟩ ⟨j.val - l₁, by omega⟩ hij).elim
    · exact (hc ⟨j.val, hj⟩ ⟨i.val - l₁, by omega⟩ hij.symm).elim
    · have hval : i.val - l₁ = j.val - l₁ := congrArg Fin.val (q.colors_injective hij)
      exact Fin.ext (by omega)
  start_eq := by
    by_cases h : 0 < l₁
    · simp only [Fin.val_zero, h, ↓reduceDIte]; exact p.start_eq
    · simp only [Fin.val_zero, h, ↓reduceDIte]
      have hl1 : l₁ = 0 := by omega
      have hvu : v = u := p.end_eq.symm.trans (by
        rw [show Fin.last l₁ = 0 from Fin.ext (by simp [hl1]), p.start_eq])
      simpa [hl1, hvu] using q.start_eq
  end_eq := by
    simp only [Fin.val_last, show ¬ (l₁ + l₂ < l₁) by omega, ↓reduceDIte]
    rw [show (⟨l₁ + l₂ - l₁, by omega⟩ : Fin (l₂ + 1)) = Fin.last l₂ from Fin.ext (by simp)]
    exact q.end_eq
  adj k := by
    by_cases hk : k.val < l₁
    · simp only [Fin.val_castSucc, Fin.val_succ, hk, ↓reduceDIte]
      by_cases hk1 : k.val + 1 < l₁
      · simp only [hk1, ↓reduceDIte]; exact p.adj ⟨k.val, hk⟩
      · simp only [hk1, ↓reduceDIte]
        have hstep := p.adj ⟨k.val, hk⟩
        rw [show (⟨k.val, hk⟩ : Fin l₁).succ = Fin.last l₁ from Fin.ext (by simp; omega),
          p.end_eq] at hstep
        simpa [show k.val + 1 - l₁ = 0 by omega, q.start_eq] using hstep
    · simp only [Fin.val_castSucc, Fin.val_succ, hk, show ¬ (k.val + 1 < l₁) by omega, ↓reduceDIte]
      have hcast : (⟨k.val - l₁, by omega⟩ : Fin l₂).castSucc = ⟨k.val - l₁, by omega⟩ :=
        Fin.ext (by simp)
      have hsucc : (⟨k.val - l₁, by omega⟩ : Fin l₂).succ = ⟨k.val + 1 - l₁, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hstep := q.adj ⟨k.val - l₁, by omega⟩
      rw [hcast, hsucc] at hstep
      exact hstep

@[simp] theorem append_verts_of_lt {G : C → SimpleGraph V} {u v w : V} {l₁ l₂ : ℕ}
    (p : RainbowPath G u v l₁) (q : RainbowPath G v w l₂)
    (hv : ∀ (i : Fin (l₁ + 1)) (j : Fin (l₂ + 1)),
      p.verts i = q.verts j → i = Fin.last l₁ ∧ j = 0)
    (hc : ∀ (i : Fin l₁) (j : Fin l₂), p.colors i ≠ q.colors j)
    {k : Fin (l₁ + l₂ + 1)} (hk : k.val < l₁) :
    (p.append q hv hc).verts k = p.verts ⟨k.val, by omega⟩ := by simp [append, hk]

@[simp] theorem append_verts_of_le {G : C → SimpleGraph V} {u v w : V} {l₁ l₂ : ℕ}
    (p : RainbowPath G u v l₁) (q : RainbowPath G v w l₂)
    (hv : ∀ (i : Fin (l₁ + 1)) (j : Fin (l₂ + 1)),
      p.verts i = q.verts j → i = Fin.last l₁ ∧ j = 0)
    (hc : ∀ (i : Fin l₁) (j : Fin l₂), p.colors i ≠ q.colors j)
    {k : Fin (l₁ + l₂ + 1)} (hk : l₁ ≤ k.val) :
    (p.append q hv hc).verts k = q.verts ⟨k.val - l₁, by omega⟩ := by
  simp [append, Nat.not_lt.mpr hk]

@[simp] theorem append_colors_of_lt {G : C → SimpleGraph V} {u v w : V} {l₁ l₂ : ℕ}
    (p : RainbowPath G u v l₁) (q : RainbowPath G v w l₂)
    (hv : ∀ (i : Fin (l₁ + 1)) (j : Fin (l₂ + 1)),
      p.verts i = q.verts j → i = Fin.last l₁ ∧ j = 0)
    (hc : ∀ (i : Fin l₁) (j : Fin l₂), p.colors i ≠ q.colors j)
    {k : Fin (l₁ + l₂)} (hk : k.val < l₁) :
    (p.append q hv hc).colors k = p.colors ⟨k.val, hk⟩ := by simp [append, hk]

@[simp] theorem append_colors_of_le {G : C → SimpleGraph V} {u v w : V} {l₁ l₂ : ℕ}
    (p : RainbowPath G u v l₁) (q : RainbowPath G v w l₂)
    (hv : ∀ (i : Fin (l₁ + 1)) (j : Fin (l₂ + 1)),
      p.verts i = q.verts j → i = Fin.last l₁ ∧ j = 0)
    (hc : ∀ (i : Fin l₁) (j : Fin l₂), p.colors i ≠ q.colors j)
    {k : Fin (l₁ + l₂)} (hk : l₁ ≤ k.val) :
    (p.append q hv hc).colors k = q.colors ⟨k.val - l₁, by omega⟩ := by
  simp [append, Nat.not_lt.mpr hk]

/-- Taking the prefix of length `k ≤ l` of a rainbow path `p : RainbowPath G u v l`. -/
def take {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (k : ℕ) (hk : k ≤ l) :
    RainbowPath G u (p.verts ⟨k, by omega⟩) k where
  verts i := p.verts ⟨i.val, by omega⟩
  colors i := p.colors ⟨i.val, by omega⟩
  verts_injective i j hij :=
    Fin.ext (show (⟨i.val, by omega⟩ : Fin (l + 1)).val = (⟨j.val, by omega⟩ : Fin (l + 1)).val
      from congrArg Fin.val (p.verts_injective hij))
  colors_injective i j hij :=
    Fin.ext (show (⟨i.val, by omega⟩ : Fin l).val = (⟨j.val, by omega⟩ : Fin l).val
      from congrArg Fin.val (p.colors_injective hij))
  start_eq := p.start_eq
  end_eq := rfl
  adj i := p.adj ⟨i.val, by omega⟩

@[simp] theorem take_verts {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (k : ℕ) (hk : k ≤ l) (i : Fin (k + 1)) :
    (p.take k hk).verts i = p.verts ⟨i.val, by omega⟩ := rfl

@[simp] theorem take_colors {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (k : ℕ) (hk : k ≤ l) (i : Fin k) :
    (p.take k hk).colors i = p.colors ⟨i.val, by omega⟩ := rfl

/-- Taking the suffix starting at index `k ≤ l` of a rainbow path `p : RainbowPath G u v l`. -/
def drop {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (k : ℕ) (hk : k ≤ l) :
    RainbowPath G (p.verts ⟨k, by omega⟩) v (l - k) where
  verts i := p.verts ⟨k + i.val, by omega⟩
  colors i := p.colors ⟨k + i.val, by omega⟩
  verts_injective i j hij := by
    have hval : k + i.val = k + j.val := congrArg Fin.val (p.verts_injective hij)
    exact Fin.ext (by omega)
  colors_injective i j hij := by
    have hval : k + i.val = k + j.val := congrArg Fin.val (p.colors_injective hij)
    exact Fin.ext (by omega)
  start_eq := by simp
  end_eq := by
    rw [show (⟨k + (Fin.last (l - k)).val, by omega⟩ : Fin (l + 1)) = Fin.last l from
      Fin.ext (by simp; omega), p.end_eq]
  adj i := by
    have hcast : (⟨k + i.val, by omega⟩ : Fin l).castSucc = ⟨k + i.castSucc.val, by omega⟩ :=
      Fin.ext (by simp)
    have hsucc : (⟨k + i.val, by omega⟩ : Fin l).succ = ⟨k + i.succ.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    have hstep := p.adj ⟨k + i.val, by omega⟩
    rw [hcast, hsucc] at hstep
    exact hstep

@[simp] theorem drop_verts {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (k : ℕ) (hk : k ≤ l) (i : Fin (l - k + 1)) :
    (p.drop k hk).verts i = p.verts ⟨k + i.val, by omega⟩ := rfl

@[simp] theorem drop_colors {G : C → SimpleGraph V} {u v : V} {l : ℕ}
    (p : RainbowPath G u v l) (k : ℕ) (hk : k ≤ l) (i : Fin (l - k)) :
    (p.drop k hk).colors i = p.colors ⟨k + i.val, by omega⟩ := rfl

/-- Transporting a rainbow path to a supergraph family `G' : C → SimpleGraph V`. -/
def ofLe {G G' : C → SimpleGraph V} {u v : V} {l : ℕ}
    (hle : ∀ c, G c ≤ G' c) (p : RainbowPath G u v l) : RainbowPath G' u v l where
  verts := p.verts
  colors := p.colors
  verts_injective := p.verts_injective
  colors_injective := p.colors_injective
  start_eq := p.start_eq
  end_eq := p.end_eq
  adj i := hle (p.colors i) (p.adj i)

@[simp] theorem ofLe_verts {G G' : C → SimpleGraph V} {u v : V} {l : ℕ}
    (hle : ∀ c, G c ≤ G' c) (p : RainbowPath G u v l) : (p.ofLe hle).verts = p.verts := rfl

@[simp] theorem ofLe_colors {G G' : C → SimpleGraph V} {u v : V} {l : ℕ}
    (hle : ∀ c, G c ≤ G' c) (p : RainbowPath G u v l) : (p.ofLe hle).colors = p.colors := rfl

end RainbowPath

/-- A vertex-simple, color-simple (rainbow) cycle of length `l ≥ 2` in an edge-colored graph
`G : C → SimpleGraph V`. Length `l = 2` corresponds to two parallel edges of distinct colors
between two distinct vertices. -/
@[ext]
structure RainbowCycle (G : C → SimpleGraph V) (l : ℕ) where
  /-- Every rainbow cycle has length at least `2`. -/
  two_le : 2 ≤ l
  /-- The cyclic sequence of `l` distinct vertices. -/
  verts : Fin l → V
  /-- The cyclic sequence of `l` distinct edge colors. -/
  colors : Fin l → C
  /-- All `l` vertices on the cycle are pairwise distinct. -/
  verts_injective : Injective verts
  /-- All `l` colors on the cycle are pairwise distinct. -/
  colors_injective : Injective colors
  /-- Each cyclic step `i ↦ (i + 1) % l` is an edge of color `colors i`. -/
  adj : ∀ i : Fin l, (G (colors i)).Adj (verts i) (verts ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩)

/-- An edge-colored graph `G : C → SimpleGraph V` contains a rainbow cycle of length at most `b`
if there exists `l ≤ b` admitting a `RainbowCycle G l`. -/
def HasRainbowCycleOfLengthLe (G : C → SimpleGraph V) (b : ℕ) : Prop :=
  ∃ l ≤ b, Nonempty (RainbowCycle G l)

/-- Definitional unfolding of `SimpleGraph.HasRainbowCycleOfLengthLe`. -/
lemma hasRainbowCycleOfLengthLe_def (G : C → SimpleGraph V) (b : ℕ) :
    HasRainbowCycleOfLengthLe G b = ∃ l ≤ b, Nonempty (RainbowCycle G l) := rfl

@[grind =] theorem hasRainbowCycleOfLengthLe_iff {G : C → SimpleGraph V} {b : ℕ} :
    HasRainbowCycleOfLengthLe G b ↔ ∃ l ≤ b, Nonempty (RainbowCycle G l) := .rfl

namespace RainbowCycle

/-- Two distinct colors `c₁ ≠ c₂` sharing an edge `u -- v` form a rainbow 2-cycle (digon). -/
def ofTwoColors {G : C → SimpleGraph V} {u v : V} {c₁ c₂ : C}
    (hc : c₁ ≠ c₂) (h₁ : (G c₁).Adj u v) (h₂ : (G c₂).Adj u v) : RainbowCycle G 2 where
  two_le := le_rfl
  verts i := if i.val = 0 then u else v
  colors i := if i.val = 0 then c₁ else c₂
  verts_injective i j hij := by fin_cases i <;> fin_cases j <;> simp_all [h₁.ne, h₁.ne.symm]
  colors_injective i j hij := by fin_cases i <;> fin_cases j <;> simp_all [hc.symm]
  adj i := by
    fin_cases i
    · simpa using h₁
    · simpa using h₂.symm

/-- Closing a rainbow path `p` of length `l ≥ 1` from `u` to `v` with an edge `v --c-- u` of a
fresh color `c` produces a rainbow cycle of length `l + 1`. -/
def ofPathAndEdge {G : C → SimpleGraph V} {u v : V} {l : ℕ} (hl : 1 ≤ l)
    (p : RainbowPath G u v l) {c : C} (hc : ∀ i, p.colors i ≠ c) (hadj : (G c).Adj v u) :
    RainbowCycle G (l + 1) where
  two_le := by omega
  verts := p.verts
  colors := Fin.snoc p.colors c
  verts_injective := p.verts_injective
  colors_injective := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hc j' hij.symm).elim
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hc i' hij).elim
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (p.colors_injective hij)
  adj i := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hidx : (⟨((Fin.last l).val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩ : Fin (l + 1)) =
          0 := Fin.ext (by simp)
      rw [hidx, Fin.snoc_last, p.end_eq, p.start_eq]; exact hadj
    · have hidx : (⟨(i'.castSucc.val + 1) % (l + 1), Nat.mod_lt _ (by omega)⟩ : Fin (l + 1)) =
          i'.succ := Fin.ext (by simp [Nat.mod_eq_of_lt (show i'.val + 1 < l + 1 by omega)])
      rw [hidx, Fin.snoc_castSucc]; exact p.adj i'

/-- Lifting a cycle `w : H.Walk u u` in a simple graph `H` to a rainbow cycle in `G` via an
edge-coloring map `col : Sym2 V → C` that is injective on `H.edgeSet` and maps each edge of `H`
into its color class in `G`. -/
def ofSimpleGraphCycle {G : C → SimpleGraph V} {H : SimpleGraph V}
    {u : V} {w : H.Walk u u} (hw : w.IsCycle) (col : Sym2 V → C)
    (hcol_inj : Set.InjOn col H.edgeSet)
    (hcol_mem : ∀ {x y : V}, H.Adj x y → (G (col s(x, y))).Adj x y) :
    RainbowCycle G w.length where
  two_le := by have := hw.three_le_length; omega
  verts i := w.getVert i.val
  colors i := col s(w.getVert i.val, w.getVert (i.val + 1))
  verts_injective i j hij := by
    have hl := hw.three_le_length
    have hi : i.val ≤ w.length - 1 := by have := i.isLt; omega
    have hj : j.val ≤ w.length - 1 := by have := j.isLt; omega
    exact Fin.ext (hw.getVert_injOn' hi hj hij)
  colors_injective i j hij := by
    have hi_adj : H.Adj (w.getVert i.val) (w.getVert (i.val + 1)) := w.adj_getVert_succ i.isLt
    have hj_adj : H.Adj (w.getVert j.val) (w.getVert (j.val + 1)) := w.adj_getVert_succ j.isLt
    have hedge := hcol_inj (H.mem_edgeSet.mpr hi_adj) (H.mem_edgeSet.mpr hj_adj) hij
    have hl := hw.three_le_length
    have hwrap : ∀ k : Fin w.length, w.getVert (k.val + 1) =
        w.getVert ((k.val + 1) % w.length) := fun k ↦ by
      by_cases hk : k.val + 1 < w.length
      · rw [Nat.mod_eq_of_lt hk]
      · rw [show k.val + 1 = w.length by omega, Nat.mod_self, Walk.getVert_length,
          Walk.getVert_zero]
    rw [hwrap i, hwrap j] at hedge
    have hmod_le : ∀ k : Fin w.length, (k.val + 1) % w.length ≤ w.length - 1 := fun k ↦ by
      have := Nat.mod_lt (k.val + 1) (show 0 < w.length by omega); omega
    have hi_le : i.val ≤ w.length - 1 := by have := i.isLt; omega
    have hj_le : j.val ≤ w.length - 1 := by have := j.isLt; omega
    rcases Sym2.eq_iff.mp hedge with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (hw.getVert_injOn' hi_le hj_le h1)
    · have ha : i.val = (j.val + 1) % w.length := hw.getVert_injOn' hi_le (hmod_le j) h1
      have hb : (i.val + 1) % w.length = j.val := hw.getVert_injOn' (hmod_le i) hj_le h2
      have htwo : (i.val + 2) % w.length = i.val := by
        rw [show i.val + 2 = (i.val + 1) + 1 by omega, ← Nat.mod_add_mod, hb, ← ha]
      by_cases hlt2 : i.val + 2 < w.length
      · rw [Nat.mod_eq_of_lt hlt2] at htwo; omega
      · have := i.isLt
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at htwo; omega
  adj i := by
    have hadj := hcol_mem (w.adj_getVert_succ i.isLt)
    by_cases hk : i.val + 1 < w.length
    · simpa [Nat.mod_eq_of_lt hk] using hadj
    · have h0 : w.getVert ((i.val + 1) % w.length) = w.getVert (i.val + 1) := by
        rw [show i.val + 1 = w.length by omega, Nat.mod_self, Walk.getVert_zero,
          Walk.getVert_length]
      simpa [h0] using hadj

/-- Transporting a rainbow cycle to a supergraph family `G' : C → SimpleGraph V`. -/
def ofLe {G G' : C → SimpleGraph V} {l : ℕ}
    (hle : ∀ c, G c ≤ G' c) (c : RainbowCycle G l) : RainbowCycle G' l where
  two_le := c.two_le
  verts := c.verts
  colors := c.colors
  verts_injective := c.verts_injective
  colors_injective := c.colors_injective
  adj i := hle (c.colors i) (c.adj i)

@[simp] theorem ofLe_verts {G G' : C → SimpleGraph V} {l : ℕ}
    (hle : ∀ c, G c ≤ G' c) (c : RainbowCycle G l) : (c.ofLe hle).verts = c.verts := rfl

@[simp] theorem ofLe_colors {G G' : C → SimpleGraph V} {l : ℕ}
    (hle : ∀ c, G c ≤ G' c) (c : RainbowCycle G l) : (c.ofLe hle).colors = c.colors := rfl

end RainbowCycle

/-- `HasRainbowCycleOfLengthLe` is monotone in the length bound `b`. -/
theorem HasRainbowCycleOfLengthLe.mono {G : C → SimpleGraph V} {b₁ b₂ : ℕ}
    (hle : b₁ ≤ b₂) (h : HasRainbowCycleOfLengthLe G b₁) : HasRainbowCycleOfLengthLe G b₂ := by
  rcases h with ⟨l, hlb, hC⟩; exact ⟨l, hlb.trans hle, hC⟩

/-- `HasRainbowCycleOfLengthLe` is monotone under componentwise supergraph inclusion. -/
theorem HasRainbowCycleOfLengthLe.of_le {G G' : C → SimpleGraph V} {b : ℕ}
    (hle : ∀ c, G c ≤ G' c) (h : HasRainbowCycleOfLengthLe G b) :
    HasRainbowCycleOfLengthLe G' b := by
  rcases h with ⟨l, hlb, ⟨cyc⟩⟩; exact ⟨l, hlb, ⟨cyc.ofLe hle⟩⟩

private lemma concatPaths_exists_seg {t : ℕ} (seg : Fin t → ℕ) (k : ℕ)
    (hk : k < ∑ j : Fin t, seg j) :
    ∃ (i : Fin t) (r : ℕ), r < seg i ∧
      k = (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < i.val), seg j) + r := by
  have hrec : ∀ m : ℕ, m ≤ t →
      k < ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < m), seg j →
      ∃ (i : Fin t) (r : ℕ), i.val < m ∧ r < seg i ∧
        k = (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < i.val), seg j) + r := by
    intro m
    induction m with
    | zero => intro _ h0; simp at h0
    | succ m ih =>
      intro hmt hlt
      let im : Fin t := ⟨m, by omega⟩
      have hsplit : Finset.univ.filter (fun j : Fin t ↦ j.val < m + 1) =
          Finset.univ.filter (fun j : Fin t ↦ j.val < m) ∪ {im} := by
        ext j; simp [im, Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_union (by simp [im]), Finset.sum_singleton] at hlt
      by_cases hklt : k < ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < m), seg j
      · rcases ih (by omega) hklt with ⟨i, r, hi, hr, heq⟩; exact ⟨i, r, by omega, hr, heq⟩
      · refine ⟨im, k - ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < m), seg j,
          by simp [im], by omega, ?_⟩
        have him : im.val = m := rfl; rw [him]; omega
  have hfull : Finset.univ.filter (fun j : Fin t ↦ j.val < t) = Finset.univ := by ext j; simp
  rcases hrec t le_rfl (by simpa [hfull] using hk) with ⟨i, r, -, hr, heq⟩
  exact ⟨i, r, hr, heq⟩

private lemma concatPaths_seg_unique {t : ℕ} (seg : Fin t → ℕ)
    {i₁ i₂ : Fin t} {r₁ r₂ : ℕ} (h₁ : r₁ < seg i₁) (h₂ : r₂ < seg i₂)
    (heq : (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < i₁.val), seg j) + r₁ =
      (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < i₂.val), seg j) + r₂) :
    i₁ = i₂ ∧ r₁ = r₂ := by
  have hstep : ∀ a b : Fin t, a.val < b.val →
      (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < a.val), seg j) + seg a ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < b.val), seg j := fun a b hab ↦ by
    rw [← Finset.sum_singleton seg a, ← Finset.sum_union (by simp)]
    refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hj ⊢
    rcases hj with hj | rfl <;> omega
  rcases lt_trichotomy i₁.val i₂.val with hlt | heq_val | hgt
  · have := hstep i₁ i₂ hlt; omega
  · have hi : i₁ = i₂ := Fin.ext heq_val; subst hi; exact ⟨rfl, by omega⟩
  · have := hstep i₂ i₁ hgt; omega

private lemma concatPaths_succ_step {t : ℕ} (len : Fin t → ℕ) (ht : 2 ≤ t)
    (k : Fin (t + ∑ i : Fin t, len i))
    {i : Fin t} {r : ℕ} (hr : r < len i + 1)
    (hk : k.val = (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < i.val), (len j + 1)) + r) :
    let seg : Fin t → ℕ := fun j ↦ len j + 1
    let N := t + ∑ j : Fin t, len j
    if r < len i then
      (k.val + 1) % N = (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < i.val), seg j) + (r + 1)
    else
      (k.val + 1) % N =
        (∑ j ∈ Finset.univ.filter
          (fun j : Fin t ↦ j.val < (⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t).val),
          seg j) + 0 := by
  dsimp only
  let seg : Fin t → ℕ := fun j ↦ len j + 1
  have htot : ∑ j : Fin t, seg j = t + ∑ j : Fin t, len j := by
    simp [seg, Finset.sum_add_distrib, add_comm]
  have hsum_lt : ∀ (a : Fin t) (s : ℕ), s < seg a →
      (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < a.val), seg j) + s <
        t + ∑ j : Fin t, len j := fun a s hs ↦ by
    have hle : (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < a.val), seg j) + seg a ≤
        ∑ j : Fin t, seg j := by
      rw [← Finset.sum_singleton seg a, ← Finset.sum_union (by simp)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  split_ifs with hlt
  · have hk1 : k.val + 1 < t + ∑ j : Fin t, len j := by
      have h := hsum_lt i (r + 1) (by simp [seg]; omega)
      dsimp only [seg] at h; omega
    rw [Nat.mod_eq_of_lt hk1, hk]; omega
  · have hreq : r = len i := by omega
    let nxt : Fin t := ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩
    by_cases hlast : i.val + 1 < t
    · have hnv : nxt.val = i.val + 1 := Nat.mod_eq_of_lt hlast
      have hpref : (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < nxt.val), seg j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < i.val), seg j) + seg i := by
        have hset : Finset.univ.filter (fun j : Fin t ↦ j.val < nxt.val) =
            Finset.univ.filter (fun j : Fin t ↦ j.val < i.val) ∪ {i} := by
          ext j; simp [hnv, Fin.ext_iff]; omega
        rw [hset, Finset.sum_union (by simp), Finset.sum_singleton]
      have hk1 : k.val + 1 < t + ∑ j : Fin t, len j := by
        have h := hsum_lt nxt 0 (by simp [seg]); rw [add_zero, hpref] at h
        dsimp only [seg] at h ⊢; omega
      rw [Nat.mod_eq_of_lt hk1, add_zero, hpref, hk, hreq]; dsimp only [seg]; omega
    · have hil : i.val + 1 = t := by have := i.isLt; omega
      have hset : Finset.univ.filter (fun j : Fin t ↦ j.val < i.val) ∪ {i} = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true, Fin.ext_iff]; have := j.isLt; omega
      have hall : (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < i.val), seg j) + seg i =
          t + ∑ j : Fin t, len j := by
        rw [← Finset.sum_singleton seg i, ← Finset.sum_union (by simp), hset, htot]
      have hk1 : k.val + 1 = t + ∑ j : Fin t, len j := by
        rw [hk, hreq, ← hall]; dsimp only [seg]; omega
      rw [hk1, Nat.mod_self]
      simp [hil]

/-- Gluing a cyclic sequence of `t ≥ 2` external rainbow edges `x i --(extCol i)-- y ((i+1) % t)`
with internal rainbow paths `P i` from `y i` to `x i` inside pairwise disjoint vertex sets `T i`
and pairwise disjoint color sets `S i` (all disjoint from the external colors `extCol`) yields a
rainbow cycle of length `t + ∑ i, len i`. -/
theorem RainbowCycle.nonempty_concatPaths {G : C → SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    (T : Fin t → Set V) (S : Fin t → Set C)
    (hT_disj : Pairwise (fun i j ↦ Disjoint (T i) (T j)))
    (hS_disj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (x y : Fin t → V) (len : Fin t → ℕ)
    (P : ∀ i : Fin t, RainbowPath G (y i) (x i) (len i))
    (hP_verts : ∀ i, (P i).InVertexSet (T i))
    (hP_cols : ∀ i, (P i).UsesColorsIn (S i))
    (extCol : Fin t → C) (hext_inj : Injective extCol) (hext_disj : ∀ i j, extCol i ∉ S j)
    (hext_adj : ∀ i : Fin t,
      (G (extCol i)).Adj (x i) (y ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩)) :
    Nonempty (RainbowCycle G (t + ∑ i : Fin t, len i)) := by
  let seg : Fin t → ℕ := fun i ↦ len i + 1
  have htot : ∑ i : Fin t, seg i = t + ∑ i : Fin t, len i := by
    simp [seg, Finset.sum_add_distrib, add_comm]
  let idxOf : Fin (t + ∑ i : Fin t, len i) → Fin t := fun k ↦
    (concatPaths_exists_seg seg k.val (htot.symm ▸ k.isLt)).choose
  let remOf : Fin (t + ∑ i : Fin t, len i) → ℕ := fun k ↦
    (concatPaths_exists_seg seg k.val (htot.symm ▸ k.isLt)).choose_spec.choose
  have hrem_lt : ∀ k, remOf k < len (idxOf k) + 1 := fun k ↦
    (concatPaths_exists_seg seg k.val (htot.symm ▸ k.isLt)).choose_spec.choose_spec.1
  have hdecomp : ∀ k, k.val =
      (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.val < (idxOf k).val), seg j) + remOf k :=
    fun k ↦ (concatPaths_exists_seg seg k.val (htot.symm ▸ k.isLt)).choose_spec.choose_spec.2
  have hpair_eq : ∀ {k₁ k₂}, idxOf k₁ = idxOf k₂ → remOf k₁ = remOf k₂ → k₁ = k₂ :=
    fun hi hr ↦ Fin.ext (by rw [hdecomp _, hdecomp _, hi, hr])
  let verts : Fin (t + ∑ i : Fin t, len i) → V := fun k ↦ (P (idxOf k)).verts ⟨remOf k, hrem_lt k⟩
  let colors : Fin (t + ∑ i : Fin t, len i) → C := fun k ↦
    if h : remOf k < len (idxOf k) then (P (idxOf k)).colors ⟨remOf k, h⟩ else extCol (idxOf k)
  have hverts_eq : ∀ {i₁ i₂ : Fin t} {r₁ r₂ : ℕ} (h₁ : r₁ < len i₁ + 1) (h₂ : r₂ < len i₂ + 1),
      i₁ = i₂ → r₁ = r₂ → (P i₁).verts ⟨r₁, h₁⟩ = (P i₂).verts ⟨r₂, h₂⟩ := by
    intro i₁ i₂ r₁ r₂ h₁ h₂ hi hr; subst hi; subst hr; rfl
  have hverts_inj : ∀ {i₁ i₂ : Fin t} {r₁ r₂ : ℕ} (h₁ : r₁ < len i₁ + 1) (h₂ : r₂ < len i₂ + 1),
      i₁ = i₂ → (P i₁).verts ⟨r₁, h₁⟩ = (P i₂).verts ⟨r₂, h₂⟩ → r₁ = r₂ := by
    intro i₁ i₂ r₁ r₂ h₁ h₂ hi heq; subst hi; exact congrArg Fin.val ((P i₁).verts_injective heq)
  have hcols_inj : ∀ {i₁ i₂ : Fin t} {r₁ r₂ : ℕ} (h₁ : r₁ < len i₁) (h₂ : r₂ < len i₂),
      i₁ = i₂ → (P i₁).colors ⟨r₁, h₁⟩ = (P i₂).colors ⟨r₂, h₂⟩ → r₁ = r₂ := by
    intro i₁ i₂ r₁ r₂ h₁ h₂ hi heq; subst hi; exact congrArg Fin.val ((P i₁).colors_injective heq)
  refine ⟨⟨by omega, verts, colors, ?_, ?_, ?_⟩⟩
  · intro k₁ k₂ hveq
    have hi : idxOf k₁ = idxOf k₂ := by
      by_contra hne
      have h1 : verts k₁ ∈ T (idxOf k₁) := hP_verts (idxOf k₁) ⟨remOf k₁, hrem_lt k₁⟩
      have h2 : verts k₂ ∈ T (idxOf k₂) := hP_verts (idxOf k₂) ⟨remOf k₂, hrem_lt k₂⟩
      exact Set.disjoint_left.mp (hT_disj hne) h1 (hveq ▸ h2)
    exact hpair_eq hi (hverts_inj (hrem_lt k₁) (hrem_lt k₂) hi hveq)
  · intro k₁ k₂ hceq
    dsimp only [colors] at hceq
    by_cases h1 : remOf k₁ < len (idxOf k₁) <;> by_cases h2 : remOf k₂ < len (idxOf k₂)
    · simp only [h1, h2, ↓reduceDIte] at hceq
      have hi : idxOf k₁ = idxOf k₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hS_disj hne) (hP_cols (idxOf k₁) ⟨remOf k₁, h1⟩)
          (hceq ▸ hP_cols (idxOf k₂) ⟨remOf k₂, h2⟩)
      exact hpair_eq hi (hcols_inj h1 h2 hi hceq)
    · simp only [h1, h2, ↓reduceDIte] at hceq
      exact (hext_disj (idxOf k₂) (idxOf k₁) (hceq ▸ hP_cols (idxOf k₁) ⟨remOf k₁, h1⟩)).elim
    · simp only [h1, h2, ↓reduceDIte] at hceq
      exact (hext_disj (idxOf k₁) (idxOf k₂) (hceq.symm ▸ hP_cols (idxOf k₂) ⟨remOf k₂, h2⟩)).elim
    · simp only [h1, h2, ↓reduceDIte] at hceq
      have hi := hext_inj hceq; have h1lt := hrem_lt k₁; have h2lt := hrem_lt k₂
      exact hpair_eq hi (by rw [hi] at h1 h1lt; omega)
  · intro k
    let k' : Fin (t + ∑ i : Fin t, len i) :=
      ⟨(k.val + 1) % (t + ∑ i : Fin t, len i), Nat.mod_lt _ (by omega)⟩
    have hstep := concatPaths_succ_step len ht k (hrem_lt k) (hdecomp k)
    change (G (colors k)).Adj (verts k) (verts k'); dsimp only [colors, verts]
    by_cases hrem : remOf k < len (idxOf k)
    · simp only [hrem, ↓reduceDIte]
      simp only [hrem, ↓reduceIte] at hstep
      rcases concatPaths_seg_unique seg (hrem_lt k') (by simp [seg]; omega)
        ((hdecomp k').symm.trans hstep) with ⟨hi, hr⟩
      rw [hverts_eq (hrem_lt k') (show remOf k + 1 < len (idxOf k) + 1 by omega) hi hr]
      exact (P (idxOf k)).adj ⟨remOf k, hrem⟩
    · simp only [hrem, ↓reduceDIte]
      simp only [hrem, ↓reduceIte] at hstep
      have hrem_eq : remOf k = len (idxOf k) := by have := hrem_lt k; omega
      let nxt : Fin t := ⟨((idxOf k).val + 1) % t, Nat.mod_lt _ (by omega)⟩
      rcases concatPaths_seg_unique seg (hrem_lt k') (by simp [seg] : 0 < seg nxt)
        ((hdecomp k').symm.trans hstep) with ⟨hi, hr⟩
      rw [show (⟨remOf k, hrem_lt k⟩ : Fin (len (idxOf k) + 1)) = Fin.last (len (idxOf k)) from
          Fin.ext hrem_eq, (P (idxOf k)).end_eq,
        hverts_eq (hrem_lt k') (Nat.zero_lt_succ (len nxt)) hi hr]
      simpa [(P nxt).start_eq] using hext_adj (idxOf k)

/-- Gluing a cyclic sequence of `t ≥ 2` external rainbow edges `x i --(extCol i)-- y ((i+1) % t)`
with internal rainbow paths `P i` from `y i` to `x i` inside pairwise disjoint vertex sets `T i`
and pairwise disjoint color sets `S i` (all disjoint from the external colors `extCol`) produces a
rainbow cycle of length `t + ∑ i, len i`. -/
noncomputable def RainbowCycle.concatPaths {G : C → SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    (T : Fin t → Set V) (S : Fin t → Set C)
    (hT_disj : Pairwise (fun i j ↦ Disjoint (T i) (T j)))
    (hS_disj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (x y : Fin t → V) (len : Fin t → ℕ)
    (P : ∀ i : Fin t, RainbowPath G (y i) (x i) (len i))
    (hP_verts : ∀ i, (P i).InVertexSet (T i))
    (hP_cols : ∀ i, (P i).UsesColorsIn (S i))
    (extCol : Fin t → C) (hext_inj : Injective extCol) (hext_disj : ∀ i j, extCol i ∉ S j)
    (hext_adj : ∀ i : Fin t,
      (G (extCol i)).Adj (x i) (y ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩)) :
    RainbowCycle G (t + ∑ i : Fin t, len i) :=
  Classical.choice (RainbowCycle.nonempty_concatPaths ht T S hT_disj hS_disj x y len P hP_verts
    hP_cols extCol hext_inj hext_disj hext_adj)

/-- **Pigeonhole rainbow cycle theorem**: if `G : C → SimpleGraph V` is a finite color-class family
on a nonempty finite vertex set `V` with `Fintype.card V ≤ Fintype.card C` and every color class
nonempty, then `G` contains a rainbow cycle of length at most `Fintype.card V`. -/
theorem exists_rainbowCycle_of_card_le [Fintype V] [Nonempty V] [Fintype C]
    (G : C → SimpleGraph V) (hcard : Fintype.card V ≤ Fintype.card C)
    (hne : ∀ c, (G c).edgeSet.Nonempty) :
    HasRainbowCycleOfLengthLe G (Fintype.card V) := by
  classical
  choose e he using hne
  by_cases hinj : Injective e
  · let H : SimpleGraph V := SimpleGraph.fromEdgeSet (Set.range e)
    have hedgeSet : H.edgeSet = Set.range e := by
      rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨c, rfl⟩ hdiag; exact (G c).not_isDiag_of_mem_edgeSet (he c) hdiag
    have hHcard : Nat.card V ≤ H.edgeSet.ncard := by
      rw [hedgeSet, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]; exact hcard
    obtain ⟨u, w, hw⟩ := H.exists_isCycle_of_card_le hHcard
    have hneC : Nonempty C := Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hcard)
    let c₀ : C := Classical.arbitrary C
    let col : Sym2 V → C := fun x ↦ if hx : ∃ c, e c = x then hx.choose else c₀
    have hcol_e : ∀ c, col (e c) = c := fun c ↦ by
      have hx : ∃ c', e c' = e c := ⟨c, rfl⟩
      simp only [col, hx, ↓reduceDIte]; exact hinj hx.choose_spec
    have hcol_inj : Set.InjOn col H.edgeSet := by
      intro x hx y hy hxy
      rw [hedgeSet] at hx hy; rcases hx with ⟨c₁, rfl⟩; rcases hy with ⟨c₂, rfl⟩
      rw [hcol_e, hcol_e] at hxy; rw [hxy]
    have hcol_mem : ∀ {x y : V}, H.Adj x y → (G (col s(x, y))).Adj x y := fun hxy ↦ by
      have hmem : s(_, _) ∈ Set.range e := hedgeSet ▸ H.mem_edgeSet.mpr hxy
      rcases hmem with ⟨c, hc⟩
      rw [← hc, hcol_e]
      exact (G c).mem_edgeSet.mp (hc ▸ he c)
    have hlen : w.length ≤ Fintype.card V := by
      rw [← show w.support.tail.length = w.length by simp [Walk.length_support]]
      exact hw.support_nodup.length_le_card
    exact ⟨w.length, hlen, ⟨RainbowCycle.ofSimpleGraphCycle hw col hcol_inj hcol_mem⟩⟩
  · unfold Injective at hinj; push Not at hinj
    rcases hinj with ⟨c₁, c₂, heq, hne12⟩
    have he1 := he c₁; have he2 := heq ▸ he c₂
    generalize e c₁ = edge at he1 he2
    induction edge with | h u v =>
      rw [mem_edgeSet] at he1 he2
      have : Nontrivial V := ⟨⟨u, v, he1.ne⟩⟩
      exact ⟨2, Fintype.one_lt_card, ⟨RainbowCycle.ofTwoColors hne12 he1 he2⟩⟩

end RainbowPathsAndCycles

/-! ### Section 3: Aharoni's Rainbow Cycle Conjecture & Caccetta–Häggkvist Reduction -/

section AharoniConjecture

private lemma add_sub_one_div_le_iff {n r m : ℕ} (hr : 1 ≤ r) :
    (n + r - 1) / r ≤ m ↔ n ≤ m * r := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r), mul_comm r m]; omega

private lemma natCeil_div_eq (n r : ℕ) (hr : 1 ≤ r) :
    Nat.ceil ((n : ℝ) / (r : ℝ)) = (n + r - 1) / r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hrpos]
    exact_mod_cast (add_sub_one_div_le_iff hr).mp (le_refl ((n + r - 1) / r))
  · rw [add_sub_one_div_le_iff hr]
    have hle : (n : ℝ) / (r : ℝ) ≤ (Nat.ceil ((n : ℝ) / (r : ℝ)) : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hrpos] at hle; exact_mod_cast hle

/-- **Aharoni's rainbow cycle conjecture** at parameters `(n, r)`: for `1 ≤ n` and `1 ≤ r`,
every simple edge-colored graph `G : Fin n → SimpleGraph (Fin n)` with `n` color classes of size
at least `r` contains a rainbow cycle of length at most `(n + r - 1) / r = ⌈n / r⌉`. -/
def AharoniRainbowCycleConjectureAt (n r : ℕ) : Prop :=
  1 ≤ n → 1 ≤ r → ∀ (G : Fin n → SimpleGraph (Fin n)),
    (∀ c, r ≤ (G c).edgeSet.ncard) → HasRainbowCycleOfLengthLe G ((n + r - 1) / r)

/-- Definitional unfolding of `SimpleGraph.AharoniRainbowCycleConjectureAt`. -/
lemma aharoniRainbowCycleConjectureAt_def (n r : ℕ) :
    AharoniRainbowCycleConjectureAt n r =
      (1 ≤ n → 1 ≤ r → ∀ (G : Fin n → SimpleGraph (Fin n)),
        (∀ c, r ≤ (G c).edgeSet.ncard) → HasRainbowCycleOfLengthLe G ((n + r - 1) / r)) := rfl

theorem aharoniRainbowCycleConjectureAt_iff {n r : ℕ} :
    AharoniRainbowCycleConjectureAt n r ↔
      (1 ≤ n → 1 ≤ r → ∀ (G : Fin n → SimpleGraph (Fin n)),
        (∀ c, r ≤ (G c).edgeSet.ncard) → HasRainbowCycleOfLengthLe G ((n + r - 1) / r)) := .rfl

/-- Reformulation of `AharoniRainbowCycleConjectureAt n r` using `Nat.ceil ((n : ℝ) / (r : ℝ))`. -/
theorem aharoniRainbowCycleConjectureAt_iff_natCeil {n r : ℕ} :
    AharoniRainbowCycleConjectureAt n r ↔
      (1 ≤ n → 1 ≤ r → ∀ (G : Fin n → SimpleGraph (Fin n)),
        (∀ c, r ≤ (G c).edgeSet.ncard) →
          HasRainbowCycleOfLengthLe G (Nat.ceil ((n : ℝ) / (r : ℝ)))) := by
  constructor <;> intro h hn hr G hG
  · rw [natCeil_div_eq n r hr]; exact h hn hr G hG
  · rw [← natCeil_div_eq n r hr]; exact h hn hr G hG

/-- **Aharoni's rainbow cycle conjecture** (Aharoni–DeVos–Holzman 2019): for all `1 ≤ n` and
`1 ≤ r`, every simple `n`-vertex edge-colored graph with `n` color classes of size at least `r`
contains a rainbow cycle of length at most `⌈n / r⌉`. -/
def AharoniRainbowCycleConjecture : Prop := ∀ n r : ℕ, AharoniRainbowCycleConjectureAt n r

/-- Definitional unfolding of `SimpleGraph.AharoniRainbowCycleConjecture`. -/
lemma aharoniRainbowCycleConjecture_def :
    AharoniRainbowCycleConjecture = ∀ n r : ℕ, AharoniRainbowCycleConjectureAt n r := rfl

theorem aharoniRainbowCycleConjecture_iff :
    AharoniRainbowCycleConjecture ↔ ∀ n r : ℕ, AharoniRainbowCycleConjectureAt n r := .rfl

private def colorFamilyEquivTransport {V W C D : Type*} (eV : V ≃ W) (eC : C ≃ D)
    (G : C → SimpleGraph V) : D → SimpleGraph W :=
  fun d ↦
    { Adj := fun x y ↦ (G (eC.symm d)).Adj (eV.symm x) (eV.symm y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.ne rfl⟩ }

private lemma ncard_edgeSet_colorFamilyEquivTransport {V W C D : Type*} (eV : V ≃ W) (eC : C ≃ D)
    (G : C → SimpleGraph V) (d : D) :
    (colorFamilyEquivTransport eV eC G d).edgeSet.ncard = (G (eC.symm d)).edgeSet.ncard := by
  have himg : (colorFamilyEquivTransport eV eC G d).edgeSet =
      Sym2.map eV '' (G (eC.symm d)).edgeSet := by
    ext e
    induction e with | h x y =>
      simp only [colorFamilyEquivTransport, mem_edgeSet, Set.mem_image, Sym2.exists, Sym2.map_mk]
      refine ⟨fun hxy ↦ ⟨eV.symm x, eV.symm y, hxy, by simp⟩, ?_⟩
      rintro ⟨a, b, hab, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, eV.symm_apply_apply, eV.symm_apply_apply]; exact hab
      · rw [← h1, ← h2, eV.symm_apply_apply, eV.symm_apply_apply]; exact hab.symm
  rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective eV.injective)]

private lemma hasRainbowCycleOfLengthLe_colorFamilyEquivTransport_iff {V W C D : Type*}
    (eV : V ≃ W) (eC : C ≃ D) (G : C → SimpleGraph V) (b : ℕ) :
    HasRainbowCycleOfLengthLe (colorFamilyEquivTransport eV eC G) b ↔
      HasRainbowCycleOfLengthLe G b := by
  constructor
  · rintro ⟨l, hlb, ⟨cyc⟩⟩
    exact ⟨l, hlb, ⟨⟨cyc.two_le, eV.symm ∘ cyc.verts, eC.symm ∘ cyc.colors,
      eV.symm.injective.comp cyc.verts_injective, eC.symm.injective.comp cyc.colors_injective,
      fun i ↦ cyc.adj i⟩⟩⟩
  · rintro ⟨l, hlb, ⟨cyc⟩⟩
    exact ⟨l, hlb, ⟨⟨cyc.two_le, eV ∘ cyc.verts, eC ∘ cyc.colors,
      eV.injective.comp cyc.verts_injective, eC.injective.comp cyc.colors_injective, fun i ↦ by
        change (G (eC.symm (eC (cyc.colors i)))).Adj
          (eV.symm (eV (cyc.verts i)))
          (eV.symm (eV (cyc.verts ⟨(i.val + 1) % l, Nat.mod_lt _ (by have := cyc.two_le; omega)⟩)))
        simpa using cyc.adj i⟩⟩⟩

/-- `AharoniRainbowCycleConjectureAt n r` is equivalent to the same statement quantified over
arbitrary finite vertex and color types of cardinality `n` in any universes. -/
theorem aharoniRainbowCycleConjectureAt_iff_fintype.{u, v} {n r : ℕ} :
    AharoniRainbowCycleConjectureAt n r ↔
      (1 ≤ n → 1 ≤ r → ∀ (V : Type u) (C : Type v) [Fintype V] [Fintype C],
        Fintype.card V = n → Fintype.card C = n →
        ∀ (G : C → SimpleGraph V), (∀ c, r ≤ (G c).edgeSet.ncard) →
          HasRainbowCycleOfLengthLe G ((n + r - 1) / r)) := by
  constructor
  · intro h hn hr V C _ _ hV hC G hG
    let eV : V ≃ Fin n := Fintype.equivFinOfCardEq hV
    let eC : C ≃ Fin n := Fintype.equivFinOfCardEq hC
    exact (hasRainbowCycleOfLengthLe_colorFamilyEquivTransport_iff eV eC G _).mp
      (h hn hr (colorFamilyEquivTransport eV eC G) fun d ↦ by
        rw [ncard_edgeSet_colorFamilyEquivTransport]; exact hG (eC.symm d))
  · intro h hn hr G hG
    let eV : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let eC : Fin n ≃ ULift.{v} (Fin n) := Equiv.ulift.symm
    exact (hasRainbowCycleOfLengthLe_colorFamilyEquivTransport_iff eV eC G _).mp
      (h hn hr (ULift.{u} (Fin n)) (ULift.{v} (Fin n)) (by simp) (by simp)
        (colorFamilyEquivTransport eV eC G) fun d ↦ by
          rw [ncard_edgeSet_colorFamilyEquivTransport]; exact hG (eC.symm d))

/-- **Unconditional base case `r = 1`** of Aharoni's rainbow cycle conjecture: every simple
`n`-vertex edge-colored graph with `n` nonempty color classes contains a rainbow cycle of length
at most `n = (n + 1 - 1) / 1`. -/
theorem aharoniRainbowCycleConjectureAt_one (n : ℕ) :
    AharoniRainbowCycleConjectureAt n 1 := by
  intro hn _ G hG
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : ∀ c : Fin n, (G c).edgeSet.Nonempty := fun c ↦
    Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (hG c)))
  simpa using exists_rainbowCycle_of_card_le G le_rfl hne

end AharoniConjecture

end SimpleGraph

namespace Digraph

section ToColorFamily
variable {V : Type*}

/-- The canonical simple edge-colored graph `V → SimpleGraph V` associated to a digraph
`D : Digraph V`: color class `u` is the star graph centered at `u` whose edges are `{u, v}` for
every non-loop outgoing arc `(u, v)` of `D`. -/
def toColorFamily (D : Digraph V) : V → SimpleGraph V := fun u ↦
  { Adj := fun x y ↦ (x = u ∧ D.Adj u y ∧ x ≠ y) ∨ (y = u ∧ D.Adj u x ∧ x ≠ y)
    symm := ⟨by
      rintro x y (⟨rfl, h, hne⟩ | ⟨rfl, h, hne⟩)
      · exact .inr ⟨rfl, h, hne.symm⟩
      · exact .inl ⟨rfl, h, hne.symm⟩⟩
    loopless := ⟨by rintro x (⟨_, _, hne⟩ | ⟨_, _, hne⟩) <;> exact hne rfl⟩ }

/-- Definitional characterization of adjacency in `D.toColorFamily u`. -/
lemma toColorFamily_def (D : Digraph V) (u x y : V) :
    (D.toColorFamily u).Adj x y ↔
      (x = u ∧ D.Adj u y ∧ x ≠ y) ∨ (y = u ∧ D.Adj u x ∧ x ≠ y) := .rfl

@[simp, grind =] theorem toColorFamily_adj (D : Digraph V) (u x y : V) :
    (D.toColorFamily u).Adj x y ↔
      (x = u ∧ D.Adj u y ∧ x ≠ y) ∨ (y = u ∧ D.Adj u x ∧ x ≠ y) := .rfl

/-- In a loopless digraph `D`, two vertices are adjacent in `D.toColorFamily u` if and only if one
is `u` and the other is an out-neighbor of `u`. -/
theorem IsLoopless.toColorFamily_adj_iff {D : Digraph V} (hD : D.IsLoopless) (u x y : V) :
    (D.toColorFamily u).Adj x y ↔ (x = u ∧ D.Adj u y) ∨ (y = u ∧ D.Adj u x) := by
  rw [toColorFamily_adj]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> first | exact .inl ⟨h1, h2⟩ | exact .inr ⟨h1, h2⟩
  · rintro (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
    · exact .inl ⟨rfl, h2, hD.ne_of_adj h2⟩
    · exact .inr ⟨rfl, h2, (hD.ne_of_adj h2).symm⟩

/-- For a loopless digraph `D`, the neighbor set of `u` in `D.toColorFamily u` equals
`D.outNeighborSet u`. -/
theorem IsLoopless.neighborSet_toColorFamily {D : Digraph V} (hD : D.IsLoopless) (u : V) :
    (D.toColorFamily u).neighborSet u = D.outNeighborSet u := by
  ext w; rw [SimpleGraph.mem_neighborSet, hD.toColorFamily_adj_iff, mem_outNeighborSet_iff]
  refine ⟨?_, fun h ↦ .inl ⟨rfl, h⟩⟩
  rintro (⟨_, h⟩ | ⟨rfl, h⟩)
  · exact h
  · exact (hD _ h).elim

/-- For a finite loopless digraph `D`, color class `u` of `D.toColorFamily` has cardinality equal
to `D.outDegree u`. -/
theorem IsLoopless.ncard_edgeSet_toColorFamily [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (u : V) :
    (D.toColorFamily u).edgeSet.ncard = D.outDegree u := by
  by_cases hne : (D.toColorFamily u).edgeSet.Nonempty
  · have hstar : (D.toColorFamily u).IsStarAt u := ⟨hne, fun x y hxy ↦ by
      rcases (hD.toColorFamily_adj_iff u x y).mp hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inl rfl
      · exact .inr rfl⟩
    rw [hstar.ncard_edgeSet_eq_ncard_neighborSet, hD.neighborSet_toColorFamily, outDegree_eq_ncard]
  · have hemp : (D.toColorFamily u).edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hout : D.outNeighborSet u = ∅ := by
      ext w; simp only [mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hadj
      have hmem : s(u, w) ∈ (D.toColorFamily u).edgeSet :=
        (D.toColorFamily u).mem_edgeSet.mpr
          ((hD.toColorFamily_adj_iff u u w).mpr (.inl ⟨rfl, hadj⟩))
      rw [hemp] at hmem; exact hmem
    rw [hemp, Set.ncard_empty, outDegree_eq_ncard, hout, Set.ncard_empty]

private def cycSucc {l : ℕ} (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def cycRev {l : ℕ} (i : Fin l) : Fin l := ⟨l - 1 - i.val, by omega⟩

private lemma cycRev_involutive {l : ℕ} : Involutive (cycRev (l := l)) := fun i ↦ by
  ext; change l - 1 - (l - 1 - i.val) = i.val; have := i.isLt; omega

private lemma cycSucc_cycRev_cycSucc {l : ℕ} (i : Fin l) :
    cycSucc (cycRev (cycSucc i)) = cycRev i := by
  ext; change (l - 1 - (i.val + 1) % l + 1) % l = l - 1 - i.val; have hi := i.isLt
  by_cases hlast : i.val + 1 < l
  · rw [Nat.mod_eq_of_lt hlast, show l - 1 - (i.val + 1) + 1 = l - 1 - i.val by omega,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + 1 = l by omega, Nat.mod_self, show l - 1 - 0 + 1 = l by omega,
      Nat.mod_self]; omega

/-- Every rainbow cycle of length `l` in `D.toColorFamily` (for a loopless digraph `D`) induces a
directed cycle (`Digraph.IndexedCycle`) of length `l` in `D`. -/
theorem IsLoopless.nonempty_indexedCycle_of_rainbowCycle {D : Digraph V} (hD : D.IsLoopless)
    {l : ℕ} (C : SimpleGraph.RainbowCycle D.toColorFamily l) :
    Nonempty (D.IndexedCycle l) := by
  have hl : 0 < l := by have := C.two_le; omega
  have hstep : ∀ i : Fin l,
      (C.colors i = C.verts i ∧ D.Adj (C.verts i) (C.verts (cycSucc i))) ∨
      (C.colors i = C.verts (cycSucc i) ∧ D.Adj (C.verts (cycSucc i)) (C.verts i)) := fun i ↦ by
    rcases (hD.toColorFamily_adj_iff (C.colors i) (C.verts i) (C.verts (cycSucc i))).mp
        (C.adj i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1.symm, h1 ▸ h2⟩
    · exact .inr ⟨h1.symm, h1 ▸ h2⟩
  have hprop_bwd : ∀ {k : ℕ} (hk : k < l), C.colors ⟨k, hk⟩ = C.verts (cycSucc ⟨k, hk⟩) →
      ∀ j : ℕ, k ≤ j → (hjl : j < l) →
        C.colors ⟨j, hjl⟩ = C.verts (cycSucc ⟨j, hjl⟩) ∧
          D.Adj (C.verts (cycSucc ⟨j, hjl⟩)) (C.verts ⟨j, hjl⟩) := by
    intro k hk hcol j hkj
    induction j, hkj using Nat.le_induction with
    | base =>
      intro hjl
      rcases hstep ⟨k, hjl⟩ with ⟨hc, _⟩ | h2
      · have hne : (⟨k, hjl⟩ : Fin l) ≠ cycSucc ⟨k, hjl⟩ := fun h ↦ by
          have hval : k = (k + 1) % l := congrArg Fin.val h; have := C.two_le
          by_cases hkl : k + 1 < l
          · rw [Nat.mod_eq_of_lt hkl] at hval; omega
          · rw [show k + 1 = l by omega, Nat.mod_self] at hval; omega
        exact (hne (C.verts_injective (hc.symm.trans hcol))).elim
      · exact h2
    | succ r hr ihr =>
      intro hrlt
      have hr_col := (ihr (by omega)).1
      rcases hstep ⟨r + 1, hrlt⟩ with ⟨hcolr, _⟩ | h2
      · rw [show cycSucc ⟨r, by omega⟩ = ⟨r + 1, hrlt⟩ from Fin.ext (Nat.mod_eq_of_lt hrlt)]
          at hr_col
        have : r = r + 1 := congrArg Fin.val (C.colors_injective (hr_col.trans hcolr.symm)); omega
      · exact h2
  rcases hstep ⟨0, hl⟩ with ⟨hc0, _⟩ | ⟨hc0, _⟩
  · refine ⟨⟨C.verts, C.verts_injective, fun i ↦ ?_⟩⟩
    rcases hstep i with ⟨_, hadj⟩ | ⟨hcol, _⟩
    · exact hadj
    · have hlast := (hprop_bwd i.isLt hcol (l - 1) (by omega) (by omega)).1
      have hsucc : cycSucc ⟨l - 1, by omega⟩ = ⟨0, hl⟩ := by
        ext; change (l - 1 + 1) % l = 0; rw [show l - 1 + 1 = l by omega, Nat.mod_self]
      rw [hsucc] at hlast
      have : l - 1 = 0 := congrArg Fin.val (C.colors_injective (hlast.trans hc0.symm))
      have := C.two_le; omega
  · refine ⟨⟨C.verts ∘ cycRev, C.verts_injective.comp cycRev_involutive.injective, fun i ↦ ?_⟩⟩
    change D.Adj (C.verts (cycRev i)) (C.verts (cycRev (cycSucc i)))
    rw [← cycSucc_cycRev_cycSucc i]
    exact (hprop_bwd hl hc0 (cycRev (cycSucc i)).val (Nat.zero_le _) (cycRev (cycSucc i)).isLt).2

end ToColorFamily

end Digraph

namespace SimpleGraph

/-- **Aharoni's rainbow cycle conjecture implies the Caccetta–Häggkvist conjecture** (under
standard Lean axioms): given a loopless `n`-vertex digraph `D` with `n ≤ l * D.outDegree v` for all
`v`, applying `AharoniRainbowCycleConjecture` at `r = (n + l - 1) / l` to `D.toColorFamily` yields a
rainbow cycle of length at most `l`, which lifts to an indexed directed cycle of length at most
`l`. -/
theorem caccettaHaggkvistConjecture_of_aharoniRainbowCycleConjecture
    (hA : AharoniRainbowCycleConjecture) : Digraph.CaccettaHaggkvistConjecture := by
  intro n l hn hl D hloop hdeg
  let r : ℕ := (n + l - 1) / l
  have hr1 : 1 ≤ r := Nat.div_pos (by omega) (by omega)
  have hr_deg : ∀ v : Fin n, r ≤ (D.toColorFamily v).edgeSet.ncard := fun v ↦ by
    rw [hloop.ncard_edgeSet_toColorFamily v]
    have hdv := hdeg v; rw [Fintype.card_fin] at hdv
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < l)]; omega
  have hbound : (n + r - 1) / r ≤ l := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r)]
    have hdiv := Nat.div_add_mod (n + l - 1) l
    have hmod := Nat.mod_lt (n + l - 1) (by omega : 0 < l)
    have hcomm : l * r = r * l := Nat.mul_comm l r
    dsimp only [r] at hcomm ⊢; omega
  obtain ⟨t, ht_le, ⟨C⟩⟩ := hA n r hn hr1 D.toColorFamily hr_deg
  exact ⟨t, by have := C.two_le; omega, ht_le.trans hbound,
    hloop.nonempty_indexedCycle_of_rainbowCycle C⟩

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness on `Fin 3`**: the rainbow triangle on `Fin 3` with three distinct single-edge
color classes admits a `RainbowCycle` of length `3`. -/
theorem exists_rainbowCycle_fin_three :
    ∃ G : Fin 3 → SimpleGraph (Fin 3),
      (∀ c, (G c).edgeSet.ncard = 1) ∧ Nonempty (RainbowCycle G 3) := by
  let G : Fin 3 → SimpleGraph (Fin 3) := fun c ↦
    SimpleGraph.edge c ⟨(c.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  refine ⟨G, fun c ↦ ?_, ⟨⟨by omega, id, id, injective_id, injective_id, fun i ↦ by
    fin_cases i <;> simp [G, SimpleGraph.edge_adj]⟩⟩⟩
  have hne : c ≠ ⟨(c.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ := by fin_cases c <;> decide
  have hedge : (G c).edgeSet = {s(c, ⟨(c.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)} := by
    ext e
    induction e with | h x y =>
      simp only [G, mem_edgeSet, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, ?_⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
  rw [hedge, Set.ncard_singleton]

/-- **Positive witness on `Fin 2`**: two distinct colors both containing the unique edge of
`⊤ : SimpleGraph (Fin 2)` form a rainbow 2-cycle (digon). -/
theorem exists_rainbowCycle_fin_two :
    ∃ G : Fin 2 → SimpleGraph (Fin 2), Nonempty (RainbowCycle G 2) :=
  ⟨fun _ ↦ ⊤, ⟨RainbowCycle.ofTwoColors (u := (0 : Fin 2)) (v := 1) (c₁ := 0) (c₂ := 1)
    (by decide) (by decide) (by decide)⟩⟩

/-- **Negative witness**: the empty color-class family `fun _ ↦ ⊥` has no rainbow cycle of any
length `b` (in particular on the nontrivial carrier `Fin 2`). -/
theorem not_hasRainbowCycleOfLengthLe_bot {V C : Type*} (b : ℕ) :
    ¬ HasRainbowCycleOfLengthLe (fun _ : C ↦ (⊥ : SimpleGraph V)) b := by
  rintro ⟨l, -, ⟨C⟩⟩; exact C.adj ⟨0, by have := C.two_le; omega⟩

/-- **Star vs. non-star separation witness on `Fin 3`**: there exists a star graph with `2` edges
(having a unique star center) and a triangle `⊤ : SimpleGraph (Fin 3)` (having `3` edges and no
star center). -/
theorem exists_fin_three_star_and_nonstar_separation :
    (∃ H : SimpleGraph (Fin 3), H.edgeSet.ncard = 2 ∧ H.IsStarAt 0 ∧ H.HasStarCenter) ∧
      (¬ (⊤ : SimpleGraph (Fin 3)).HasStarCenter) := by
  let S : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 0 2
  have hS_star : S.IsStarAt 0 := by
    refine ⟨⟨s(0, 1), S.mem_edgeSet.mpr (.inl (by simp [SimpleGraph.edge_adj]))⟩, fun x y hxy ↦ ?_⟩
    simp only [S, sup_adj, SimpleGraph.edge_adj] at hxy
    rcases hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact .inl rfl
    · exact .inr rfl
    · exact .inl rfl
    · exact .inr rfl
  have hS_card : S.edgeSet.ncard = 2 := by
    rw [hS_star.ncard_edgeSet_eq_ncard_neighborSet,
      show S.neighborSet 0 = ({1, 2} : Set (Fin 3)) by
        ext w; fin_cases w <;> simp [S, SimpleGraph.edge_adj],
      Set.ncard_pair (by decide)]
  refine ⟨⟨S, hS_card, hS_star, ⟨0, hS_star⟩⟩, ?_⟩
  rintro ⟨v, -, hv⟩
  fin_cases v
  · rcases hv 1 2 (by decide) with h | h <;> cases h
  · rcases hv 0 2 (by decide) with h | h <;> cases h
  · rcases hv 0 1 (by decide) with h | h <;> cases h

end Witnesses

end SimpleGraph
