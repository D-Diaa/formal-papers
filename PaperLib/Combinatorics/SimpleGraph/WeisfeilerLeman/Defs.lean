/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Disjoint

/-!
# Pair Colorings, Color-Class Partitions, Rainbow Colorings, and Coherent Configurations

Foundational definitions and relational partition theory for the 2-dimensional Weisfeiler--Leman
algorithm (`2-WL`) on pair colorings `X : Matrix V V α` over a vertex type `V`:

1. **Color classes, union closures, and color refinement**
   (`PaperLib.WeisfeilerLeman.colorClassOf`, `PaperLib.WeisfeilerLeman.colorClasses`,
   `PaperLib.WeisfeilerLeman.colorClassUnions`, `PaperLib.WeisfeilerLeman.IsColorRefinement`,
   `PaperLib.WeisfeilerLeman.numColorClasses`):
   each pair coloring `X : Matrix V V α` induces its set `colorClasses X` ($S(\mathfrak{X})$) of
   nonempty color-class relations on `V × V` partitioning `Set.univ`, together with the union
   closure `colorClassUnions X` ($S^\cup(\mathfrak{X})$) characterized by color-saturation. A
   coloring `X` refines `X'` (`IsColorRefinement X X'`, i.e. $S^\cup(\mathfrak{X}') \subseteq
   S^\cup(\mathfrak{X})$) if and only if `X u₁ v₁ = X u₂ v₂ → X' u₁ v₁ = X' u₂ v₂` for all pairs.
   On a finite vertex type `V`, `numColorClasses X` is monotone under refinement and strictly
   increases under proper refinement.
2. **Relational transpose, rainbow colorings, walk counts, and coherent configurations**
   (`PaperLib.WeisfeilerLeman.relTranspose`, `PaperLib.WeisfeilerLeman.IsRainbow`,
   `PaperLib.WeisfeilerLeman.walkColorCount`, `PaperLib.WeisfeilerLeman.IsCoherentColoring`,
   `PaperLib.WeisfeilerLeman.IsCoherentClosure`):
   a pair coloring is *rainbow* if diagonal pairs never share a color with off-diagonal pairs and
   `colorClasses X` is closed under relational transpose `s^* = {(u, v) | (v, u) ∈ s}`. It is a
   *coherent coloring* (the coloring of a coherent configuration) if it is rainbow and for all
   colors `r, s`, the number of 2-step walks `walkColorCount X r s u v` of color type `(r, s)`
   from `u` to `v` depends only on the pair color `X u v`. Both properties depend only on the
   induced partition `colorClasses X`. The *coherent closure* (`IsCoherentClosure X Y`) is the
   coarsest coherent coloring refining `X` and is unique up to color-class partition equality.
3. **Rainbow preprocessing and pair refinement** (`PaperLib.WeisfeilerLeman.rainbowRefine`,
   `PaperLib.WeisfeilerLeman.rainbowRefineNat`, `PaperLib.WeisfeilerLeman.pairRefine`):
   `rainbowRefine X` is the coarsest rainbow coloring refining `X`, and `rainbowRefineNat X r`
   realizes the natural-number encoding `(X u u, r + 1)` on the diagonal when all entries of `X`
   are bounded by `r`. Given colorings `X` and `A`, `pairRefine X A` (`u, v ↦ (X u v, A u v)`) is
   their coarsest common refinement, with color classes given by the nonempty intersections
   `s ∩ t` for `s ∈ colorClasses X` and `t ∈ colorClasses A`.
4. **Benchmark witnesses** (`PaperLib.WeisfeilerLeman.discreteColoring`,
   `PaperLib.WeisfeilerLeman.pathThreeColoring`):
   the discrete pair coloring is coherent and refines every coloring on `V`, whereas the distance
   coloring `pathThreeColoring` of the 3-vertex path $P_3$ is rainbow but not coherent.

## Main declarations

* `PaperLib.WeisfeilerLeman.colorClassOf`, `PaperLib.WeisfeilerLeman.colorClasses`,
  `PaperLib.WeisfeilerLeman.sUnion_colorClasses_eq_univ`,
  `PaperLib.WeisfeilerLeman.pairwiseDisjoint_colorClasses`
* `PaperLib.WeisfeilerLeman.colorClassUnions`, `PaperLib.WeisfeilerLeman.mem_colorClassUnions_iff`
* `PaperLib.WeisfeilerLeman.IsColorRefinement`,
  `PaperLib.WeisfeilerLeman.isColorRefinement_iff_colorClasses_subset`,
  `PaperLib.WeisfeilerLeman.isColorRefinement_iff_forall_eq`,
  `PaperLib.WeisfeilerLeman.colorClasses_eq_iff_isColorRefinement_and`,
  `PaperLib.WeisfeilerLeman.colorClasses_eq_iff_forall_eq_iff`,
  `PaperLib.WeisfeilerLeman.colorClasses_eq_iff_colorClassUnions_eq`
* `PaperLib.WeisfeilerLeman.numColorClasses`,
  `PaperLib.WeisfeilerLeman.numColorClasses_le_of_isColorRefinement`,
  `PaperLib.WeisfeilerLeman.colorClasses_eq_of_isColorRefinement_of_numColorClasses_le`,
  `PaperLib.WeisfeilerLeman.numColorClasses_lt_of_isColorRefinement_of_ne`,
  `PaperLib.WeisfeilerLeman.numColorClasses_eq_of_colorClasses_eq`
* `PaperLib.WeisfeilerLeman.relTranspose`, `PaperLib.WeisfeilerLeman.IsRainbow`,
  `PaperLib.WeisfeilerLeman.isRainbow_iff_forall_eq`,
  `PaperLib.WeisfeilerLeman.IsRainbow.of_colorClasses_eq`
* `PaperLib.WeisfeilerLeman.walkColorCount`,
  `PaperLib.WeisfeilerLeman.sum_walkColorCount_eq_card`,
  `PaperLib.WeisfeilerLeman.IsCoherentColoring`,
  `PaperLib.WeisfeilerLeman.IsCoherentColoring.of_colorClasses_eq`
* `PaperLib.WeisfeilerLeman.IsCoherentClosure`,
  `PaperLib.WeisfeilerLeman.IsCoherentClosure.isColorRefinement_of_isCoherentColoring`,
  `PaperLib.WeisfeilerLeman.IsCoherentClosure.colorClasses_eq`
* `PaperLib.WeisfeilerLeman.rainbowRefine`,
  `PaperLib.WeisfeilerLeman.isRainbow_rainbowRefine`,
  `PaperLib.WeisfeilerLeman.isColorRefinement_rainbowRefine`,
  `PaperLib.WeisfeilerLeman.isColorRefinement_rainbowRefine_of_isRainbow`,
  `PaperLib.WeisfeilerLeman.isRainbow_iff_colorClasses_rainbowRefine_eq`,
  `PaperLib.WeisfeilerLeman.rainbowRefineNat`,
  `PaperLib.WeisfeilerLeman.colorClasses_rainbowRefineNat_eq_rainbowRefine`
* `PaperLib.WeisfeilerLeman.pairRefine`,
  `PaperLib.WeisfeilerLeman.isColorRefinement_pairRefine_iff`,
  `PaperLib.WeisfeilerLeman.colorClasses_pairRefine_eq_inter`
* `PaperLib.WeisfeilerLeman.discreteColoring`,
  `PaperLib.WeisfeilerLeman.isCoherentColoring_discreteColoring`,
  `PaperLib.WeisfeilerLeman.pathThreeColoring`,
  `PaperLib.WeisfeilerLeman.isRainbow_pathThreeColoring`,
  `PaperLib.WeisfeilerLeman.not_isCoherentColoring_pathThreeColoring`,
  `PaperLib.WeisfeilerLeman.exists_isRainbow_not_isCoherentColoring`

## References

* D. G. Higman, *Coherent configurations*, Geometriae Dedicata (1975),
  DOI `10.1007/bf00147398`.
* B. Weisfeiler, *On Construction and Identification of Graphs*, Lecture Notes in Mathematics,
  Springer (1976), DOI `10.1007/bfb0089374`.
* J.-Y. Cai, M. Fürer, and N. Immerman, *An optimal lower bound on the number of variables for
  graph identification*, Combinatorica (1992), DOI `10.1007/bf01305232`.
* P. J. Cameron, *Coherent configurations, association schemes and permutation groups*, in
  *Groups, Combinatorics and Geometry*, World Scientific (2003),
  DOI `10.1142/9789812564481_0004`.
* M. Grohe, *Descriptive Complexity, Canonisation, and Definable Graph Structure Theory*,
  Cambridge University Press (2017), DOI `10.1017/9781139028868`.
-/

public section

open Finset

namespace PaperLib.WeisfeilerLeman

/-! ### 1. Color classes, union closures, and refinement -/

section ColorClasses

variable {V α β γ : Type*}

/-- The color class of color `c : α` under a pair coloring `X : Matrix V V α`, consisting of all
vertex pairs `(u, v) : V × V` with `X u v = c`. -/
def colorClassOf (X : Matrix V V α) (c : α) : Set (V × V) :=
  {p : V × V | X p.1 p.2 = c}

lemma colorClassOf_def (X : Matrix V V α) (c : α) :
    colorClassOf X c = {p : V × V | X p.1 p.2 = c} := by rfl

@[simp, grind =]
lemma mem_colorClassOf_iff {X : Matrix V V α} {c : α} {p : V × V} :
    p ∈ colorClassOf X c ↔ X p.1 p.2 = c := Iff.rfl

/-- The set $S(\mathfrak{X})$ of nonempty color-class relations of a pair coloring
`X : Matrix V V α`. -/
def colorClasses (X : Matrix V V α) : Set (Set (V × V)) :=
  Set.range (fun p : V × V ↦ colorClassOf X (X p.1 p.2))

lemma colorClasses_def (X : Matrix V V α) :
    colorClasses X = Set.range (fun p : V × V ↦ colorClassOf X (X p.1 p.2)) := by rfl

@[grind =]
lemma mem_colorClasses_iff {X : Matrix V V α} {s : Set (V × V)} :
    s ∈ colorClasses X ↔ ∃ p : V × V, colorClassOf X (X p.1 p.2) = s := Set.mem_range

/-- The color class of `X u v` belongs to `colorClasses X`. -/
lemma colorClassOf_apply_mem_colorClasses (X : Matrix V V α) (u v : V) :
    colorClassOf X (X u v) ∈ colorClasses X := ⟨(u, v), rfl⟩

/-- Every color class in `colorClasses X` is nonempty. -/
theorem nonempty_of_mem_colorClasses {X : Matrix V V α} {s : Set (V × V)}
    (hs : s ∈ colorClasses X) : s.Nonempty := by
  rcases hs with ⟨p, rfl⟩
  exact ⟨p, rfl⟩

/-- If `s ∈ colorClasses X` contains `p`, then `s` is the color class of `X p.1 p.2`. -/
theorem eq_colorClassOf_of_mem_colorClasses {X : Matrix V V α} {s : Set (V × V)} {p : V × V}
    (hs : s ∈ colorClasses X) (hp : p ∈ s) :
    s = colorClassOf X (X p.1 p.2) := by
  rcases hs with ⟨q, rfl⟩
  rw [mem_colorClassOf_iff] at hp
  rw [hp]

/-- The color classes of `X` cover all of `V × V`. -/
@[simp, grind =]
theorem sUnion_colorClasses_eq_univ (X : Matrix V V α) :
    ⋃₀ colorClasses X = Set.univ := by
  ext p
  simp only [Set.mem_sUnion, mem_colorClasses_iff, Set.mem_univ, iff_true]
  exact ⟨colorClassOf X (X p.1 p.2), ⟨p, rfl⟩, rfl⟩

/-- Distinct color classes of `X` are pairwise disjoint. -/
theorem pairwiseDisjoint_colorClasses (X : Matrix V V α) :
    (colorClasses X).PairwiseDisjoint id := by
  intro s hs t ht hst
  rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
  intro p hps hpt
  apply hst
  rw [eq_colorClassOf_of_mem_colorClasses hs hps, eq_colorClassOf_of_mem_colorClasses ht hpt]

/-- The union closure $S^\cup(\mathfrak{X})$ of `colorClasses X`, consisting of all subsets of
`V × V` expressible as a union of color classes of `X`. -/
def colorClassUnions (X : Matrix V V α) : Set (Set (V × V)) :=
  {R : Set (V × V) | ∃ T ⊆ colorClasses X, R = ⋃₀ T}

lemma colorClassUnions_def (X : Matrix V V α) :
    colorClassUnions X = {R : Set (V × V) | ∃ T ⊆ colorClasses X, R = ⋃₀ T} := by rfl

/-- Every color class of `X` belongs to the union closure `colorClassUnions X`. -/
theorem colorClasses_subset_colorClassUnions (X : Matrix V V α) :
    colorClasses X ⊆ colorClassUnions X := by
  intro s hs
  exact ⟨{s}, Set.singleton_subset_iff.mpr hs, by ext p; simp⟩

@[simp]
lemma empty_mem_colorClassUnions (X : Matrix V V α) :
    ∅ ∈ colorClassUnions X :=
  ⟨∅, Set.empty_subset _, Set.sUnion_empty.symm⟩

@[simp]
lemma univ_mem_colorClassUnions (X : Matrix V V α) :
    Set.univ ∈ colorClassUnions X :=
  ⟨colorClasses X, Set.Subset.rfl, (sUnion_colorClasses_eq_univ X).symm⟩

/-- The union closure `colorClassUnions X` is closed under binary union. -/
theorem union_mem_colorClassUnions {X : Matrix V V α} {R₁ R₂ : Set (V × V)}
    (h₁ : R₁ ∈ colorClassUnions X) (h₂ : R₂ ∈ colorClassUnions X) :
    R₁ ∪ R₂ ∈ colorClassUnions X := by
  rcases h₁ with ⟨T₁, hT₁, rfl⟩
  rcases h₂ with ⟨T₂, hT₂, rfl⟩
  exact ⟨T₁ ∪ T₂, Set.union_subset hT₁ hT₂, (Set.sUnion_union T₁ T₂).symm⟩

/-- A relation `R ⊆ V × V` is a union of color classes of `X` if and only if it is saturated
with respect to `X` (any two pairs with the same `X`-color have identical membership in `R`). -/
theorem mem_colorClassUnions_iff {X : Matrix V V α} {R : Set (V × V)} :
    R ∈ colorClassUnions X ↔
      ∀ u₁ v₁ u₂ v₂ : V, X u₁ v₁ = X u₂ v₂ → ((u₁, v₁) ∈ R ↔ (u₂, v₂) ∈ R) := by
  constructor
  · rintro ⟨T, hT, rfl⟩ u₁ v₁ u₂ v₂ hX
    simp only [Set.mem_sUnion]
    refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
    rcases hT hs with ⟨p, rfl⟩
    simp only [mem_colorClassOf_iff, hX]
  · intro hR
    refine ⟨(fun p : V × V ↦ colorClassOf X (X p.1 p.2)) '' R, ?_, ?_⟩
    · rintro _ ⟨p, _, rfl⟩
      exact ⟨p, rfl⟩
    · ext ⟨u, v⟩
      simp only [Set.mem_sUnion, Set.mem_image, Prod.exists]
      constructor
      · intro huv
        exact ⟨colorClassOf X (X u v), ⟨u, v, huv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u', v', hu'v', rfl⟩, hX⟩
        exact (hR u v u' v' hX).mpr hu'v'

/-- A pair coloring `X` refines `X'` ($S^\cup(\mathfrak{X}') \subseteq S^\cup(\mathfrak{X})$) if
every union of color classes of `X'` is a union of color classes of `X`. -/
def IsColorRefinement (X : Matrix V V α) (X' : Matrix V V β) : Prop :=
  colorClassUnions X' ⊆ colorClassUnions X

lemma isColorRefinement_def (X : Matrix V V α) (X' : Matrix V V β) :
    IsColorRefinement X X' = (colorClassUnions X' ⊆ colorClassUnions X) := by rfl

/-- A pair coloring `X` refines `X'` if and only if every color class of `X'` is a union of color
classes of `X`. -/
theorem isColorRefinement_iff_colorClasses_subset {X : Matrix V V α} {X' : Matrix V V β} :
    IsColorRefinement X X' ↔ colorClasses X' ⊆ colorClassUnions X := by
  constructor
  · exact (colorClasses_subset_colorClassUnions X').trans
  · intro h R hR
    rcases hR with ⟨T, hT, rfl⟩
    rw [mem_colorClassUnions_iff]
    intro u₁ v₁ u₂ v₂ hX
    simp only [Set.mem_sUnion]
    refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
    exact (mem_colorClassUnions_iff.mp (h (hT hs))) u₁ v₁ u₂ v₂ hX

/-- A pair coloring `X` refines `X'` if and only if any two pairs with the same `X`-color also
have the same `X'`-color. -/
theorem isColorRefinement_iff_forall_eq {X : Matrix V V α} {X' : Matrix V V β} :
    IsColorRefinement X X' ↔
      ∀ u₁ v₁ u₂ v₂ : V, X u₁ v₁ = X u₂ v₂ → X' u₁ v₁ = X' u₂ v₂ := by
  rw [isColorRefinement_iff_colorClasses_subset]
  constructor
  · intro h u₁ v₁ u₂ v₂ hX
    have hs : colorClassOf X' (X' u₂ v₂) ∈ colorClassUnions X :=
      h (colorClassOf_apply_mem_colorClasses X' u₂ v₂)
    exact ((mem_colorClassUnions_iff.mp hs) u₁ v₁ u₂ v₂ hX).mpr rfl
  · rintro h _ ⟨⟨u, v⟩, rfl⟩
    rw [mem_colorClassUnions_iff]
    intro u₁ v₁ u₂ v₂ hX
    simp only [mem_colorClassOf_iff, h u₁ v₁ u₂ v₂ hX]

@[simp]
lemma isColorRefinement_refl (X : Matrix V V α) :
    IsColorRefinement X X := Set.Subset.rfl

/-- Color refinement is transitive. -/
theorem IsColorRefinement.trans {X : Matrix V V α} {X' : Matrix V V β} {X'' : Matrix V V γ}
    (h₁ : IsColorRefinement X X') (h₂ : IsColorRefinement X' X'') :
    IsColorRefinement X X'' :=
  Set.Subset.trans h₂ h₁

/-- Two pair colorings induce the same color-class partition if and only if they assign the same
color-equality relation to all vertex pairs. -/
theorem colorClasses_eq_iff_forall_eq_iff {X : Matrix V V α} {X' : Matrix V V β} :
    colorClasses X = colorClasses X' ↔
      ∀ u₁ v₁ u₂ v₂ : V, (X u₁ v₁ = X u₂ v₂ ↔ X' u₁ v₁ = X' u₂ v₂) := by
  constructor
  · intro h u₁ v₁ u₂ v₂
    have hmem : colorClassOf X (X u₂ v₂) ∈ colorClasses X' := by
      rw [← h]
      exact colorClassOf_apply_mem_colorClasses X u₂ v₂
    have hp : (u₂, v₂) ∈ colorClassOf X (X u₂ v₂) := rfl
    have heq : colorClassOf X (X u₂ v₂) = colorClassOf X' (X' u₂ v₂) :=
      eq_colorClassOf_of_mem_colorClasses hmem hp
    simpa only [mem_colorClassOf_iff] using Set.ext_iff.mp heq (u₁, v₁)
  · intro h
    have hclass : ∀ p : V × V, colorClassOf X (X p.1 p.2) = colorClassOf X' (X' p.1 p.2) := by
      intro p
      ext q
      exact h q.1 q.2 p.1 p.2
    ext s
    simp only [mem_colorClasses_iff, hclass]

/-- Two pair colorings induce the same color-class partition if and only if each refines the
other. -/
theorem colorClasses_eq_iff_isColorRefinement_and {X : Matrix V V α} {X' : Matrix V V β} :
    colorClasses X = colorClasses X' ↔ IsColorRefinement X X' ∧ IsColorRefinement X' X := by
  rw [colorClasses_eq_iff_forall_eq_iff, isColorRefinement_iff_forall_eq,
    isColorRefinement_iff_forall_eq]
  constructor
  · intro h
    exact ⟨fun u₁ v₁ u₂ v₂ ↦ (h u₁ v₁ u₂ v₂).mp, fun u₁ v₁ u₂ v₂ ↦ (h u₁ v₁ u₂ v₂).mpr⟩
  · rintro ⟨h₁, h₂⟩ u₁ v₁ u₂ v₂
    exact ⟨h₁ u₁ v₁ u₂ v₂, h₂ u₁ v₁ u₂ v₂⟩

/-- Two pair colorings induce the same color-class partition if and only if their union closures
coincide. -/
theorem colorClasses_eq_iff_colorClassUnions_eq {X : Matrix V V α} {X' : Matrix V V β} :
    colorClasses X = colorClasses X' ↔ colorClassUnions X = colorClassUnions X' := by
  rw [colorClasses_eq_iff_isColorRefinement_and, isColorRefinement_def, isColorRefinement_def,
    and_comm, ← Set.Subset.antisymm_iff]

/-- The number of nonempty color classes of a pair coloring `X : Matrix V V α` on a finite vertex
type `V`. -/
def numColorClasses [Fintype V] [DecidableEq α] (X : Matrix V V α) : ℕ :=
  (Finset.univ.image (fun p : V × V ↦ X p.1 p.2)).card

lemma numColorClasses_def [Fintype V] [DecidableEq α] (X : Matrix V V α) :
    numColorClasses X = (Finset.univ.image (fun p : V × V ↦ X p.1 p.2)).card := by rfl

/-- The number of color classes of `X` on a finite vertex type `V` is at most `|V|^2`. -/
theorem numColorClasses_le_card_sq [Fintype V] [DecidableEq α] (X : Matrix V V α) :
    numColorClasses X ≤ Fintype.card V ^ 2 := by
  refine Finset.card_image_le.trans ?_
  simp [sq]

/-- On a nonempty finite vertex type `V`, every pair coloring has at least one color class. -/
theorem numColorClasses_pos [Fintype V] [Nonempty V] [DecidableEq α] (X : Matrix V V α) :
    0 < numColorClasses X :=
  Finset.card_pos.mpr (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- If `X` refines `X'`, then `X'` has at most as many color classes as `X`. -/
theorem numColorClasses_le_of_isColorRefinement [Fintype V] [DecidableEq α] [DecidableEq β]
    {X : Matrix V V α} {X' : Matrix V V β} (h : IsColorRefinement X X') :
    numColorClasses X' ≤ numColorClasses X := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [numColorClasses, Finset.univ_eq_empty]
  · let f : α → β := fun c ↦
      if hc : ∃ p : V × V, X p.1 p.2 = c then
        X' (Classical.choose hc).1 (Classical.choose hc).2
      else X' v₀ v₀
    have hf : ∀ p : V × V, f (X p.1 p.2) = X' p.1 p.2 := by
      intro p
      have hc : ∃ q : V × V, X q.1 q.2 = X p.1 p.2 := ⟨p, rfl⟩
      have hpos : f (X p.1 p.2) = X' (Classical.choose hc).1 (Classical.choose hc).2 := by
        simp only [f, hc, ↓reduceDIte]
      rw [hpos]
      exact isColorRefinement_iff_forall_eq.mp h _ _ _ _ (Classical.choose_spec hc)
    have himg : Finset.univ.image (fun p : V × V ↦ X' p.1 p.2) =
        (Finset.univ.image (fun p : V × V ↦ X p.1 p.2)).image f := by
      ext b
      simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, hf]
    rw [numColorClasses_def, numColorClasses_def, himg]
    exact Finset.card_image_le

/-- If `X` refines `X'` and `numColorClasses X ≤ numColorClasses X'`, then `X` and `X'` induce the
exact same color-class partition. -/
theorem colorClasses_eq_of_isColorRefinement_of_numColorClasses_le [Fintype V] [DecidableEq α]
    [DecidableEq β] {X : Matrix V V α} {X' : Matrix V V β}
    (h : IsColorRefinement X X') (hle : numColorClasses X ≤ numColorClasses X') :
    colorClasses X = colorClasses X' := by
  classical
  rw [colorClasses_eq_iff_isColorRefinement_and]
  refine ⟨h, isColorRefinement_iff_forall_eq.mpr fun u₁ v₁ u₂ v₂ hX' ↦ ?_⟩
  let f : α → β := fun c ↦
    if hc : ∃ p : V × V, X p.1 p.2 = c then
      X' (Classical.choose hc).1 (Classical.choose hc).2
    else X' u₁ v₁
  have hf : ∀ p : V × V, f (X p.1 p.2) = X' p.1 p.2 := by
    intro p
    have hc : ∃ q : V × V, X q.1 q.2 = X p.1 p.2 := ⟨p, rfl⟩
    have hpos : f (X p.1 p.2) = X' (Classical.choose hc).1 (Classical.choose hc).2 := by
      simp only [f, hc, ↓reduceDIte]
    rw [hpos]
    exact isColorRefinement_iff_forall_eq.mp h _ _ _ _ (Classical.choose_spec hc)
  let S : Finset α := Finset.univ.image (fun p : V × V ↦ X p.1 p.2)
  have himg : Finset.univ.image (fun p : V × V ↦ X' p.1 p.2) = S.image f := by
    ext b
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, hf]
  have hcard : (S.image f).card = S.card :=
    le_antisymm Finset.card_image_le (by simpa only [numColorClasses_def, himg] using hle)
  have hinj : Set.InjOn f S := Finset.card_image_iff.mp hcard
  have hmem₁ : X u₁ v₁ ∈ (S : Set α) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (mem_univ (u₁, v₁)))
  have hmem₂ : X u₂ v₂ ∈ (S : Set α) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (mem_univ (u₂, v₂)))
  apply hinj hmem₁ hmem₂
  rw [hf (u₁, v₁), hf (u₂, v₂), hX']

/-- If `X` strictly refines `X'` (`colorClasses X ≠ colorClasses X'`), then `X` has strictly more
color classes than `X'`. -/
theorem numColorClasses_lt_of_isColorRefinement_of_ne [Fintype V] [DecidableEq α] [DecidableEq β]
    {X : Matrix V V α} {X' : Matrix V V β}
    (h : IsColorRefinement X X') (hne : colorClasses X ≠ colorClasses X') :
    numColorClasses X' < numColorClasses X := by
  refine lt_of_le_of_ne (numColorClasses_le_of_isColorRefinement h) fun heq ↦ hne ?_
  exact colorClasses_eq_of_isColorRefinement_of_numColorClasses_le h heq.ge

/-- Two pair colorings with the same color-class partition have the same number of color classes. -/
theorem numColorClasses_eq_of_colorClasses_eq [Fintype V] [DecidableEq α] [DecidableEq β]
    {X : Matrix V V α} {X' : Matrix V V β} (h : colorClasses X = colorClasses X') :
    numColorClasses X = numColorClasses X' := by
  rcases colorClasses_eq_iff_isColorRefinement_and.mp h with ⟨h₁, h₂⟩
  exact le_antisymm (numColorClasses_le_of_isColorRefinement h₂)
    (numColorClasses_le_of_isColorRefinement h₁)

end ColorClasses

/-! ### 2. Relational transpose, rainbow colorings, walk counts, and coherent configurations -/

section RainbowAndCoherent

variable {V α β γ : Type*}

/-- The relational transpose $s^* = \{(u, v) \in V \times V \mid (v, u) \in s\}$ of a binary
relation `s : Set (V × V)`. -/
def relTranspose (s : Set (V × V)) : Set (V × V) :=
  {p : V × V | p.swap ∈ s}

lemma relTranspose_def (s : Set (V × V)) :
    relTranspose s = {p : V × V | p.swap ∈ s} := by rfl

@[simp, grind =]
lemma mem_relTranspose_iff {s : Set (V × V)} {p : V × V} :
    p ∈ relTranspose s ↔ p.swap ∈ s := Iff.rfl

@[simp, grind =]
lemma relTranspose_relTranspose (s : Set (V × V)) :
    relTranspose (relTranspose s) = s := by
  ext ⟨u, v⟩
  rfl

/-- A pair coloring `X : Matrix V V α` is *rainbow* if diagonal pairs never share a color with
off-diagonal pairs and `colorClasses X` is closed under relational transpose. -/
def IsRainbow (X : Matrix V V α) : Prop :=
  (∀ u v w : V, v ≠ w → X u u ≠ X v w) ∧ ∀ s ∈ colorClasses X, relTranspose s ∈ colorClasses X

lemma isRainbow_def (X : Matrix V V α) :
    IsRainbow X =
      ((∀ u v w : V, v ≠ w → X u u ≠ X v w) ∧
        ∀ s ∈ colorClasses X, relTranspose s ∈ colorClasses X) := by rfl

/-- Pointwise characterization of rainbow colorings: `X` is rainbow if and only if diagonal colors
are disjoint from off-diagonal colors and the color of `(v, u)` is determined by the color of
`(u, v)`. -/
theorem isRainbow_iff_forall_eq {X : Matrix V V α} :
    IsRainbow X ↔
      (∀ u v w : V, v ≠ w → X u u ≠ X v w) ∧
        ∀ u₁ v₁ u₂ v₂ : V, X u₁ v₁ = X u₂ v₂ → X v₁ u₁ = X v₂ u₂ := by
  refine and_congr_right' ⟨fun h u₁ v₁ u₂ v₂ hX ↦ ?_, fun h s hs ↦ ?_⟩
  · have hmem : relTranspose (colorClassOf X (X u₂ v₂)) ∈ colorClasses X :=
      h (colorClassOf X (X u₂ v₂)) (colorClassOf_apply_mem_colorClasses X u₂ v₂)
    rw [mem_colorClasses_iff] at hmem
    rcases hmem with ⟨p, hp⟩
    have h₁ : (v₁, u₁) ∈ colorClassOf X (X p.1 p.2) := by
      rw [hp]
      exact hX
    have h₂ : (v₂, u₂) ∈ colorClassOf X (X p.1 p.2) := by
      rw [hp]
      rfl
    exact h₁.trans h₂.symm
  · rcases hs with ⟨⟨u, v⟩, rfl⟩
    refine ⟨(v, u), ?_⟩
    ext ⟨a, b⟩
    simp only [mem_colorClassOf_iff, mem_relTranspose_iff, Prod.swap_prod_mk]
    exact ⟨h a b v u, h b a u v⟩

/-- The rainbow property depends only on the induced color-class partition `colorClasses X`. -/
theorem IsRainbow.of_colorClasses_eq {X : Matrix V V α} {X' : Matrix V V β}
    (h : IsRainbow X) (heq : colorClasses X = colorClasses X') :
    IsRainbow X' := by
  refine ⟨fun u v w hvw hX' ↦ h.1 u v w hvw ?_, ?_⟩
  · exact (colorClasses_eq_iff_forall_eq_iff.mp heq u u v w).mpr hX'
  · rw [← heq]
    exact h.2

/-- The number of intermediate vertices `w : V` forming a 2-step walk `u → w → v` of color type
`(r, s)` in a pair coloring `X : Matrix V V α`. -/
def walkColorCount [Fintype V] [DecidableEq α] (X : Matrix V V α) (r s : α) (u v : V) : ℕ :=
  #{w : V | X u w = r ∧ X w v = s}

lemma walkColorCount_def [Fintype V] [DecidableEq α] (X : Matrix V V α) (r s : α) (u v : V) :
    walkColorCount X r s u v = #{w : V | X u w = r ∧ X w v = s} := by rfl

/-- For any fixed vertices `u, v : V`, summing `walkColorCount X r s u v` over all pairs of colors
`(r, s)` appearing in `X` yields `Fintype.card V`. -/
theorem sum_walkColorCount_eq_card [Fintype V] [DecidableEq α] (X : Matrix V V α) (u v : V) :
    ∑ r ∈ Finset.univ.image (fun q : V × V ↦ X q.1 q.2),
      ∑ s ∈ Finset.univ.image (fun q : V × V ↦ X q.1 q.2),
        walkColorCount X r s u v = Fintype.card V := by
  let S : Finset α := Finset.univ.image (fun q : V × V ↦ X q.1 q.2)
  change ∑ r ∈ S, ∑ s ∈ S, #{w : V | X u w = r ∧ X w v = s} = Fintype.card V
  have hinner : ∀ r ∈ S,
      ∑ s ∈ S, #{w : V | X u w = r ∧ X w v = s} = #{w : V | X u w = r} := by
    intro r _
    have hfib := @Finset.card_eq_sum_card_fiberwise V α _
      (fun w ↦ X w v) ({w : V | X u w = r}) S
      (fun w _ ↦ Finset.mem_image.mpr ⟨(w, v), Finset.mem_univ _, rfl⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ ↦ congr_arg Finset.card ?_
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_congr rfl hinner]
  have houter := @Finset.card_eq_sum_card_fiberwise V α _
    (fun w ↦ X u w) Finset.univ S
    (fun w _ ↦ Finset.mem_image.mpr ⟨(u, w), Finset.mem_univ _, rfl⟩)
  exact houter.symm

/-- A pair coloring `X : Matrix V V α` is a *coherent coloring* (the coloring of a coherent
configuration) if it is rainbow and for all colors `r, s : α`, the 2-step walk count
`walkColorCount X r s u v` depends only on the pair color `X u v`. -/
def IsCoherentColoring [Fintype V] [DecidableEq α] (X : Matrix V V α) : Prop :=
  IsRainbow X ∧
    ∀ u₁ v₁ u₂ v₂ : V, X u₁ v₁ = X u₂ v₂ →
      ∀ r s : α, walkColorCount X r s u₁ v₁ = walkColorCount X r s u₂ v₂

lemma isCoherentColoring_def [Fintype V] [DecidableEq α] (X : Matrix V V α) :
    IsCoherentColoring X =
      (IsRainbow X ∧
        ∀ u₁ v₁ u₂ v₂ : V, X u₁ v₁ = X u₂ v₂ →
          ∀ r s : α, walkColorCount X r s u₁ v₁ = walkColorCount X r s u₂ v₂) := by rfl

/-- Every coherent coloring is rainbow. -/
theorem IsCoherentColoring.isRainbow [Fintype V] [DecidableEq α] {X : Matrix V V α}
    (h : IsCoherentColoring X) : IsRainbow X :=
  h.1

/-- Coherence of a pair coloring depends only on its induced color-class partition
`colorClasses X`. -/
theorem IsCoherentColoring.of_colorClasses_eq [Fintype V] [DecidableEq α] [DecidableEq β]
    {X : Matrix V V α} {X' : Matrix V V β}
    (h : IsCoherentColoring X) (heq : colorClasses X = colorClasses X') :
    IsCoherentColoring X' := by
  have hiff := colorClasses_eq_iff_forall_eq_iff.mp heq
  refine ⟨h.1.of_colorClasses_eq heq, fun u₁ v₁ u₂ v₂ hX' r' s' ↦ ?_⟩
  by_cases hr' : ∃ a b : V, X' a b = r'
  · by_cases hs' : ∃ c d : V, X' c d = s'
    · rcases hr' with ⟨a, b, rfl⟩
      rcases hs' with ⟨c, d, rfl⟩
      have hset : ∀ u v : V,
          walkColorCount X' (X' a b) (X' c d) u v = walkColorCount X (X a b) (X c d) u v := by
        intro u v
        rw [walkColorCount_def, walkColorCount_def]
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff u w a b, hiff w v c d]
      rw [hset u₁ v₁, hset u₂ v₂]
      exact h.2 u₁ v₁ u₂ v₂ ((hiff u₁ v₁ u₂ v₂).mpr hX') (X a b) (X c d)
    · push Not at hs'
      have hemp : ∀ u v : V, ({w : V | X' u w = r' ∧ X' w v = s'} : Finset V) = ∅ := by
        intro u v
        ext w
        simp [hs' w v]
      rw [walkColorCount_def, walkColorCount_def, hemp u₁ v₁, hemp u₂ v₂]
  · push Not at hr'
    have hemp : ∀ u v : V, ({w : V | X' u w = r' ∧ X' w v = s'} : Finset V) = ∅ := by
      intro u v
      ext w
      simp [hr' u w]
    rw [walkColorCount_def, walkColorCount_def, hemp u₁ v₁, hemp u₂ v₂]

/-- A pair coloring `Y : Matrix V V β` is a *coherent closure* of `X : Matrix V V α` if `Y` is a
coherent coloring refining `X` and every coherent coloring `Z` refining `X` also refines `Y`. -/
def IsCoherentClosure [Fintype V] [DecidableEq V] [DecidableEq β]
    (X : Matrix V V α) (Y : Matrix V V β) : Prop :=
  IsCoherentColoring Y ∧ IsColorRefinement Y X ∧
    ∀ (Z : Matrix V V (V × V)), IsCoherentColoring Z → IsColorRefinement Z X →
      IsColorRefinement Z Y

lemma isCoherentClosure_def [Fintype V] [DecidableEq V] [DecidableEq β]
    (X : Matrix V V α) (Y : Matrix V V β) :
    IsCoherentClosure X Y =
      (IsCoherentColoring Y ∧ IsColorRefinement Y X ∧
        ∀ (Z : Matrix V V (V × V)), IsCoherentColoring Z → IsColorRefinement Z X →
          IsColorRefinement Z Y) := by rfl

/-- A coherent closure of `X` is a coherent coloring. -/
theorem IsCoherentClosure.isCoherentColoring [Fintype V] [DecidableEq V] [DecidableEq β]
    {X : Matrix V V α} {Y : Matrix V V β} (hY : IsCoherentClosure X Y) :
    IsCoherentColoring Y :=
  hY.1

/-- A coherent closure of `X` refines `X`. -/
theorem IsCoherentClosure.isColorRefinement [Fintype V] [DecidableEq V] [DecidableEq β]
    {X : Matrix V V α} {Y : Matrix V V β} (hY : IsCoherentClosure X Y) :
    IsColorRefinement Y X :=
  hY.2.1

/-- Universal property of the coherent closure for arbitrary color types `γ`: any coherent coloring
`Z : Matrix V V γ` refining `X` also refines `Y`. -/
theorem IsCoherentClosure.isColorRefinement_of_isCoherentColoring [Fintype V] [DecidableEq V]
    [DecidableEq β] [DecidableEq γ] {X : Matrix V V α} {Y : Matrix V V β}
    (hY : IsCoherentClosure X Y) (Z : Matrix V V γ)
    (hZ : IsCoherentColoring Z) (hZX : IsColorRefinement Z X) :
    IsColorRefinement Z Y := by
  let hrep : ∀ c : γ, (∃ p : V × V, Z p.1 p.2 = c) → V × V := fun c hc ↦ Classical.choose hc
  let Z₀ : Matrix V V (V × V) := fun u v ↦ hrep (Z u v) ⟨(u, v), rfl⟩
  have hZ₀_iff : ∀ u₁ v₁ u₂ v₂ : V, Z u₁ v₁ = Z u₂ v₂ ↔ Z₀ u₁ v₁ = Z₀ u₂ v₂ := by
    intro u₁ v₁ u₂ v₂
    constructor
    · intro hEq
      dsimp only [Z₀]
      congr 1
    · intro hEq
      have h₁ : Z (Z₀ u₁ v₁).1 (Z₀ u₁ v₁).2 = Z u₁ v₁ :=
        Classical.choose_spec (⟨(u₁, v₁), rfl⟩ : ∃ p : V × V, Z p.1 p.2 = Z u₁ v₁)
      have h₂ : Z (Z₀ u₂ v₂).1 (Z₀ u₂ v₂).2 = Z u₂ v₂ :=
        Classical.choose_spec (⟨(u₂, v₂), rfl⟩ : ∃ p : V × V, Z p.1 p.2 = Z u₂ v₂)
      rw [← h₁, ← h₂, hEq]
  have hclasses : colorClasses Z = colorClasses Z₀ :=
    colorClasses_eq_iff_forall_eq_iff.mpr hZ₀_iff
  have hZZ₀ : IsColorRefinement Z Z₀ ∧ IsColorRefinement Z₀ Z :=
    colorClasses_eq_iff_isColorRefinement_and.mp hclasses
  have hZ₀_coh : IsCoherentColoring Z₀ := hZ.of_colorClasses_eq hclasses
  have hZ₀_Y : IsColorRefinement Z₀ Y := hY.2.2 Z₀ hZ₀_coh (hZZ₀.2.trans hZX)
  exact hZZ₀.1.trans hZ₀_Y

/-- The coherent closure of `X` is unique up to color-class partition equality. -/
theorem IsCoherentClosure.colorClasses_eq [Fintype V] [DecidableEq V]
    [DecidableEq β] [DecidableEq γ] {X : Matrix V V α} {Y₁ : Matrix V V β} {Y₂ : Matrix V V γ}
    (hY₁ : IsCoherentClosure X Y₁) (hY₂ : IsCoherentClosure X Y₂) :
    colorClasses Y₁ = colorClasses Y₂ :=
  colorClasses_eq_iff_isColorRefinement_and.mpr
    ⟨hY₂.isColorRefinement_of_isCoherentColoring Y₁ hY₁.1 hY₁.2.1,
      hY₁.isColorRefinement_of_isCoherentColoring Y₂ hY₂.1 hY₂.2.1⟩

end RainbowAndCoherent

/-! ### 3. Rainbow preprocessing and pair refinement -/

section RainbowAndPairRefine

variable {V α β γ : Type*}

/-- Canonical rainbow preprocessing of a pair coloring `X : Matrix V V α`, assigning
`(X u u, none)` on diagonal pairs and `(X u v, some (X v u))` on off-diagonal pairs. -/
def rainbowRefine [DecidableEq V] (X : Matrix V V α) : Matrix V V (α × Option α) :=
  fun u v ↦ if u = v then (X u u, none) else (X u v, some (X v u))

lemma rainbowRefine_def [DecidableEq V] (X : Matrix V V α) :
    rainbowRefine X = fun u v ↦ if u = v then (X u u, none) else (X u v, some (X v u)) := by rfl

@[simp, grind =]
lemma rainbowRefine_apply_diag [DecidableEq V] (X : Matrix V V α) (u : V) :
    rainbowRefine X u u = (X u u, none) := by
  simp [rainbowRefine]

@[simp, grind =]
lemma rainbowRefine_apply_of_ne [DecidableEq V] (X : Matrix V V α) {u v : V} (h : u ≠ v) :
    rainbowRefine X u v = (X u v, some (X v u)) := by
  simp [rainbowRefine, h]

@[simp, grind =]
lemma fst_rainbowRefine_apply [DecidableEq V] (X : Matrix V V α) (u v : V) :
    (rainbowRefine X u v).1 = X u v := by
  by_cases h : u = v
  · subst h
    simp
  · simp [h]

/-- The preprocessed coloring `rainbowRefine X` is always a rainbow coloring. -/
theorem isRainbow_rainbowRefine [DecidableEq V] (X : Matrix V V α) :
    IsRainbow (rainbowRefine X) := by
  rw [isRainbow_iff_forall_eq]
  refine ⟨fun u v w hvw hEq ↦ ?_, fun u₁ v₁ u₂ v₂ hEq ↦ ?_⟩
  · simp [hvw] at hEq
  · by_cases h₁ : u₁ = v₁ <;> by_cases h₂ : u₂ = v₂
    · subst h₁ h₂
      exact hEq
    · subst h₁
      simp [h₂] at hEq
    · subst h₂
      simp [h₁] at hEq
    · simp only [rainbowRefine_apply_of_ne X h₁, rainbowRefine_apply_of_ne X h₂,
        Prod.mk.injEq, Option.some.injEq] at hEq
      rw [rainbowRefine_apply_of_ne X (Ne.symm h₁), rainbowRefine_apply_of_ne X (Ne.symm h₂),
        hEq.1, hEq.2]

/-- The rainbow preprocessing `rainbowRefine X` refines `X`. -/
theorem isColorRefinement_rainbowRefine [DecidableEq V] (X : Matrix V V α) :
    IsColorRefinement (rainbowRefine X) X := by
  rw [isColorRefinement_iff_forall_eq]
  intro u₁ v₁ u₂ v₂ h
  have hfst := congr_arg Prod.fst h
  simpa only [fst_rainbowRefine_apply] using hfst

/-- Coarsest rainbow refinement universal property: every rainbow coloring `Y` refining `X` also
refines `rainbowRefine X`. -/
theorem isColorRefinement_rainbowRefine_of_isRainbow [DecidableEq V]
    {X : Matrix V V α} {Y : Matrix V V β}
    (hY : IsRainbow Y) (hYX : IsColorRefinement Y X) :
    IsColorRefinement Y (rainbowRefine X) := by
  rw [isColorRefinement_iff_forall_eq]
  rcases isRainbow_iff_forall_eq.mp hY with ⟨hdiag, hswap⟩
  have href := isColorRefinement_iff_forall_eq.mp hYX
  intro u₁ v₁ u₂ v₂ hYeq
  have hX₁ : X u₁ v₁ = X u₂ v₂ := href u₁ v₁ u₂ v₂ hYeq
  have hX₂ : X v₁ u₁ = X v₂ u₂ := href v₁ u₁ v₂ u₂ (hswap u₁ v₁ u₂ v₂ hYeq)
  by_cases h₁ : u₁ = v₁ <;> by_cases h₂ : u₂ = v₂
  · subst h₁ h₂
    simp [hX₁]
  · subst h₁
    exact False.elim (hdiag u₁ u₂ v₂ h₂ hYeq)
  · subst h₂
    exact False.elim (hdiag u₂ u₁ v₁ h₁ hYeq.symm)
  · simp [h₁, h₂, hX₁, hX₂]

/-- A pair coloring `X` is rainbow if and only if `rainbowRefine X` has the same color classes
as `X`. -/
theorem isRainbow_iff_colorClasses_rainbowRefine_eq [DecidableEq V] {X : Matrix V V α} :
    IsRainbow X ↔ colorClasses (rainbowRefine X) = colorClasses X := by
  constructor
  · intro hX
    rw [colorClasses_eq_iff_isColorRefinement_and]
    exact ⟨isColorRefinement_rainbowRefine X,
      isColorRefinement_rainbowRefine_of_isRainbow hX (isColorRefinement_refl X)⟩
  · intro heq
    exact (isRainbow_rainbowRefine X).of_colorClasses_eq heq

/-- Natural-number rainbow preprocessing of `X : Matrix V V ℕ` with upper bound `r : ℕ`, assigning
`(X u u, r + 1)` on the diagonal and `(X u v, X v u)` off the diagonal. -/
def rainbowRefineNat [DecidableEq V] (X : Matrix V V ℕ) (r : ℕ) : Matrix V V (ℕ × ℕ) :=
  fun u v ↦ if u = v then (X u u, r + 1) else (X u v, X v u)

lemma rainbowRefineNat_def [DecidableEq V] (X : Matrix V V ℕ) (r : ℕ) :
    rainbowRefineNat X r = fun u v ↦ if u = v then (X u u, r + 1) else (X u v, X v u) := by rfl

@[simp, grind =]
lemma rainbowRefineNat_apply [DecidableEq V] (X : Matrix V V ℕ) (r : ℕ) (u v : V) :
    rainbowRefineNat X r u v = if u = v then (X u u, r + 1) else (X u v, X v u) := by rfl

/-- When all colors of `X : Matrix V V ℕ` are bounded by `r`, the natural-number encoding
`rainbowRefineNat X r` induces the exact same color-class partition as `rainbowRefine X`. -/
theorem colorClasses_rainbowRefineNat_eq_rainbowRefine [DecidableEq V]
    {X : Matrix V V ℕ} {r : ℕ} (hr : ∀ u v : V, X u v ≤ r) :
    colorClasses (rainbowRefineNat X r) = colorClasses (rainbowRefine X) := by
  rw [colorClasses_eq_iff_forall_eq_iff]
  intro u₁ v₁ u₂ v₂
  by_cases h₁ : u₁ = v₁ <;> by_cases h₂ : u₂ = v₂
  · subst h₁ h₂
    simp
  · subst h₁
    have hne : r + 1 ≠ X v₂ u₂ := Nat.ne_of_gt (Nat.lt_succ_of_le (hr v₂ u₂))
    simp [h₂, hne]
  · subst h₂
    have hne : X v₁ u₁ ≠ r + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le (hr v₁ u₁))
    simp [h₁, hne]
  · simp [h₁, h₂]

/-- Simultaneous pair refinement of `X : Matrix V V α` by an auxiliary pair coloring
`A : Matrix V V β`, assigning `(X u v, A u v)` to `(u, v)`. -/
def pairRefine (X : Matrix V V α) (A : Matrix V V β) : Matrix V V (α × β) :=
  fun u v ↦ (X u v, A u v)

lemma pairRefine_def (X : Matrix V V α) (A : Matrix V V β) :
    pairRefine X A = fun u v ↦ (X u v, A u v) := by rfl

@[simp, grind =]
lemma pairRefine_apply (X : Matrix V V α) (A : Matrix V V β) (u v : V) :
    pairRefine X A u v = (X u v, A u v) := by rfl

/-- The simultaneous pair refinement `pairRefine X A` refines `X`. -/
theorem isColorRefinement_pairRefine_left (X : Matrix V V α) (A : Matrix V V β) :
    IsColorRefinement (pairRefine X A) X := by
  rw [isColorRefinement_iff_forall_eq]
  intro u₁ v₁ u₂ v₂ h
  exact (Prod.mk.injEq _ _ _ _).mp h |>.1

/-- The simultaneous pair refinement `pairRefine X A` refines `A`. -/
theorem isColorRefinement_pairRefine_right (X : Matrix V V α) (A : Matrix V V β) :
    IsColorRefinement (pairRefine X A) A := by
  rw [isColorRefinement_iff_forall_eq]
  intro u₁ v₁ u₂ v₂ h
  exact (Prod.mk.injEq _ _ _ _).mp h |>.2

/-- A pair coloring `Z` refines `pairRefine X A` if and only if `Z` refines both `X` and `A`. -/
theorem isColorRefinement_pairRefine_iff
    {Z : Matrix V V γ} {X : Matrix V V α} {A : Matrix V V β} :
    IsColorRefinement Z (pairRefine X A) ↔ IsColorRefinement Z X ∧ IsColorRefinement Z A := by
  simp only [isColorRefinement_iff_forall_eq, pairRefine_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨fun u₁ v₁ u₂ v₂ hZ ↦ (h u₁ v₁ u₂ v₂ hZ).1,
      fun u₁ v₁ u₂ v₂ hZ ↦ (h u₁ v₁ u₂ v₂ hZ).2⟩,
    fun ⟨h₁, h₂⟩ u₁ v₁ u₂ v₂ hZ ↦ ⟨h₁ u₁ v₁ u₂ v₂ hZ, h₂ u₁ v₁ u₂ v₂ hZ⟩⟩

/-- The color classes of `pairRefine X A` are precisely the nonempty intersections `s ∩ t` of color
classes `s ∈ colorClasses X` and `t ∈ colorClasses A`. -/
theorem colorClasses_pairRefine_eq_inter (X : Matrix V V α) (A : Matrix V V β) :
    colorClasses (pairRefine X A) =
      {w : Set (V × V) |
        ∃ s ∈ colorClasses X, ∃ t ∈ colorClasses A, w = s ∩ t ∧ w.Nonempty} := by
  have hclass : ∀ p : V × V,
      colorClassOf (pairRefine X A) (pairRefine X A p.1 p.2) =
        colorClassOf X (X p.1 p.2) ∩ colorClassOf A (A p.1 p.2) := by
    intro p
    ext q
    simp [Prod.mk.injEq]
  ext w
  simp only [mem_colorClasses_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨colorClassOf X (X p.1 p.2), ⟨p, rfl⟩, colorClassOf A (A p.1 p.2), ⟨p, rfl⟩,
      hclass p, ⟨p, rfl⟩⟩
  · rintro ⟨s, hs, t, ht, rfl, ⟨p, hps, hpt⟩⟩
    refine ⟨p, ?_⟩
    rw [hclass p, ← eq_colorClassOf_of_mem_colorClasses hs hps,
      ← eq_colorClassOf_of_mem_colorClasses ht hpt]

end RainbowAndPairRefine

/-! ### 4. Benchmark witnesses -/

section Witnesses

variable {V α : Type*}

/-- The discrete pair coloring on `V`, assigning to each pair `(u, v)` its own identity
`(u, v) : V × V`. -/
def discreteColoring (V : Type*) : Matrix V V (V × V) :=
  fun u v ↦ (u, v)

lemma discreteColoring_def (V : Type*) :
    discreteColoring V = fun u v ↦ (u, v) := by rfl

@[simp, grind =]
lemma discreteColoring_apply (u v : V) :
    discreteColoring V u v = (u, v) := by rfl

/-- The discrete pair coloring refines every pair coloring on `V`. -/
theorem isColorRefinement_discreteColoring (X : Matrix V V α) :
    IsColorRefinement (discreteColoring V) X := by
  rw [isColorRefinement_iff_forall_eq]
  intro u₁ v₁ u₂ v₂ h
  rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩
  rfl

/-- The discrete pair coloring on `V` is always a rainbow coloring. -/
theorem isRainbow_discreteColoring :
    IsRainbow (discreteColoring V) := by
  rw [isRainbow_iff_forall_eq]
  refine ⟨fun u v w hvw h ↦ ?_, fun u₁ v₁ u₂ v₂ h ↦ ?_⟩
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩
    exact hvw rfl
  · rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩
    rfl

/-- The discrete pair coloring on a finite vertex type `V` is always a coherent coloring. -/
theorem isCoherentColoring_discreteColoring [Fintype V] [DecidableEq V] :
    IsCoherentColoring (discreteColoring V) := by
  refine ⟨isRainbow_discreteColoring, fun u₁ v₁ u₂ v₂ h r s ↦ ?_⟩
  rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩
  rfl

/-- Pair coloring of the 3-vertex path $P_3$ on `Fin 3`, assigning color `0` on the diagonal,
color `1` on adjacent vertices (`|u - v| = 1`), and color `2` on the non-adjacent endpoints
`{0, 2}`. -/
def pathThreeColoring : Matrix (Fin 3) (Fin 3) ℕ :=
  fun u v ↦ if u = v then 0 else if (u.val + 1 = v.val ∨ v.val + 1 = u.val) then 1 else 2

lemma pathThreeColoring_def :
    pathThreeColoring =
      fun u v ↦ if u = v then 0 else if (u.val + 1 = v.val ∨ v.val + 1 = u.val) then 1 else 2 := by
  rfl

@[simp, grind =]
lemma pathThreeColoring_apply (u v : Fin 3) :
    pathThreeColoring u v =
      if u = v then 0 else if (u.val + 1 = v.val ∨ v.val + 1 = u.val) then 1 else 2 := by
  rfl

/-- The distance pair coloring `pathThreeColoring` of the 3-vertex path $P_3$ is rainbow. -/
theorem isRainbow_pathThreeColoring :
    IsRainbow pathThreeColoring := by
  rw [isRainbow_iff_forall_eq]
  dsimp [pathThreeColoring]
  decide

/-- The distance pair coloring `pathThreeColoring` of the 3-vertex path $P_3$ is not coherent,
because `(0, 0)` and `(1, 1)` share diagonal color `0` while having different degree-1 walk counts
(`walkColorCount pathThreeColoring 1 1 0 0 = 1 ≠ 2 = walkColorCount pathThreeColoring 1 1 1 1`). -/
theorem not_isCoherentColoring_pathThreeColoring :
    ¬ IsCoherentColoring pathThreeColoring := by
  intro h
  have h01 : pathThreeColoring 0 0 = pathThreeColoring 1 1 := rfl
  have hw : walkColorCount pathThreeColoring 1 1 0 0 =
      walkColorCount pathThreeColoring 1 1 1 1 := h.2 0 0 1 1 h01 1 1
  revert hw
  decide

/-- There exists a rainbow pair coloring on `Fin 3` that is not a coherent coloring. -/
theorem exists_isRainbow_not_isCoherentColoring :
    ∃ X : Matrix (Fin 3) (Fin 3) ℕ, IsRainbow X ∧ ¬ IsCoherentColoring X :=
  ⟨pathThreeColoring, isRainbow_pathThreeColoring, not_isCoherentColoring_pathThreeColoring⟩

end Witnesses

end PaperLib.WeisfeilerLeman
