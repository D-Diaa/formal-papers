/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.InfiniteMatching.OrthogonalPair

/-!
# `M`-Alternating and `M`-Augmenting Paths, Rays, and Alternating Reachability

This module develops finite `M`-alternating and `M`-augmenting paths, infinite `M`-alternating and
`M`-augmenting rays, bottom-started `M`-alternating rays, symmetric-difference augmentation and
flipping, inductive alternating reachability, shortest-path extraction, and the exact
characterization that a matching in an arbitrary bipartite graph admits an orthogonal vertex cover
if and only if it admits no finite `M`-augmenting path, under standard Lean axioms.

## Main definitions

- `PaperLib.InfiniteMatching.IsAltPath`, `PaperLib.InfiniteMatching.IsAugPath`,
  `PaperLib.InfiniteMatching.altPathEdgeSet`, `PaperLib.InfiniteMatching.augmentAlongPath`:
  finite `M`-alternating and `M`-augmenting paths and symmetric-difference augmentation.
- `PaperLib.InfiniteMatching.IsAltRay`, `PaperLib.InfiniteMatching.IsAugRay`,
  `PaperLib.InfiniteMatching.IsBotAltRay`, `PaperLib.InfiniteMatching.altRayToSimpleRay`,
  `PaperLib.InfiniteMatching.altRayEdgeSet`, `PaperLib.InfiniteMatching.augmentAlongRay`,
  `PaperLib.InfiniteMatching.flipAlongBotAltRay`: infinite `M`-alternating and `M`-augmenting rays
  and ray augmentation/flipping.
- `PaperLib.InfiniteMatching.AltReachTop`, `PaperLib.InfiniteMatching.AltReachBot`: alternating
  reachability from a seed subset of top vertices.

## Main results

- `PaperLib.InfiniteMatching.augmentAlongPath_eq_diff_union`,
  `PaperLib.InfiniteMatching.IsAugPath.isMatching_augmentAlongPath`,
  `PaperLib.InfiniteMatching.IsAugPath.topCovered_augmentAlongPath`,
  `PaperLib.InfiniteMatching.IsAugPath.botCovered_augmentAlongPath`,
  `PaperLib.InfiniteMatching.IsAugPath.not_isOrthogonalPair`: path augmentation and obstruction to
  orthogonality.
- `PaperLib.InfiniteMatching.IsAltRay.toSimpleGraph_ray`,
  `PaperLib.InfiniteMatching.augmentAlongRay_eq_diff_union`,
  `PaperLib.InfiniteMatching.IsAugRay.isMatching_augmentAlongRay`,
  `PaperLib.InfiniteMatching.IsAugRay.topCovered_augmentAlongRay`,
  `PaperLib.InfiniteMatching.IsAugRay.botCovered_augmentAlongRay`,
  `PaperLib.InfiniteMatching.IsBotAltRay.isMatching_flip`,
  `PaperLib.InfiniteMatching.IsBotAltRay.topCovered_flip`,
  `PaperLib.InfiniteMatching.IsBotAltRay.botCovered_flip`: ray augmentation and bottom-started ray
  flipping.
- `PaperLib.InfiniteMatching.exists_isAltPath_of_mem_altReachBot`,
  `PaperLib.InfiniteMatching.isOrthogonalPair_of_not_exists_isAugPath`,
  `PaperLib.InfiniteMatching.exists_isOrthogonalPair_iff_not_exists_isAugPath`: shortest-path
  extraction and exact equivalence between admitting an orthogonal cover and having no finite
  `M`-augmenting path.

## References

- C. Berge, *Two theorems in graph theory*, Proc. Natl. Acad. Sci. USA 43 (1957), 842–844,
  doi:10.1073/pnas.43.9.842.
- R. Aharoni, *König's duality theorem for infinite bipartite graphs*, J. London Math. Soc. (2)
  29 (1984), no. 1, 1–12, doi:10.1112/jlms/s2-29.1.1.
- R. Aharoni, *Infinite matching theory*, Discrete Math. 95 (1991), 5–22,
  doi:10.1016/0012-365x(91)90327-x.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  doi:10.1090/chel/367.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Section 8.4, doi:10.1007/978-3-662-53622-3.
-/

public section

open Set

namespace PaperLib.InfiniteMatching

universe u v

/-! ### 1. `M`-Alternating and `M`-Augmenting Paths -/

section AlternatingPaths

variable {A : Type u} {B : Type v}

/-- A pair of injective sequences `(a, b)` of length `k + 1` is an *`M`-alternating path* of
half-length `k` in `G` if `(a i, b i)` is a non-matching edge of `G` for each `i : Fin (k + 1)` and
`(a i.succ, b i.castSucc)` is a matching edge in `M` for each `i : Fin k`. -/
def IsAltPath (G : BipartiteGraph A B) (M : Set (A × B)) (k : ℕ)
    (a : Fin (k + 1) → A) (b : Fin (k + 1) → B) : Prop :=
  Function.Injective a ∧ Function.Injective b ∧
    (∀ i : Fin (k + 1), G.Adj (a i) (b i) ∧ (a i, b i) ∉ M) ∧
    (∀ i : Fin k, (a i.succ, b i.castSucc) ∈ M)

@[grind =]
theorem isAltPath_def (G : BipartiteGraph A B) (M : Set (A × B)) (k : ℕ)
    (a : Fin (k + 1) → A) (b : Fin (k + 1) → B) :
    IsAltPath G M k a b ↔
      Function.Injective a ∧ Function.Injective b ∧
        (∀ i : Fin (k + 1), G.Adj (a i) (b i) ∧ (a i, b i) ∉ M) ∧
        (∀ i : Fin k, (a i.succ, b i.castSucc) ∈ M) := by rfl

/-- An *`M`-augmenting path* is an `M`-alternating path whose initial top vertex `a 0` and terminal
bottom vertex `b (Fin.last k)` are both uncovered by `M`. -/
def IsAugPath (G : BipartiteGraph A B) (M : Set (A × B)) (k : ℕ)
    (a : Fin (k + 1) → A) (b : Fin (k + 1) → B) : Prop :=
  IsAltPath G M k a b ∧ a 0 ∈ topUncovered M ∧ b (Fin.last k) ∈ botUncovered M

@[grind =]
theorem isAugPath_def (G : BipartiteGraph A B) (M : Set (A × B)) (k : ℕ)
    (a : Fin (k + 1) → A) (b : Fin (k + 1) → B) :
    IsAugPath G M k a b ↔
      IsAltPath G M k a b ∧ a 0 ∈ topUncovered M ∧ b (Fin.last k) ∈ botUncovered M := by rfl

/-- The set of edges traversed by an alternating path `(a, b)` of half-length `k`. -/
def altPathEdgeSet (k : ℕ) (a : Fin (k + 1) → A) (b : Fin (k + 1) → B) : Set (A × B) :=
  (Set.range fun i : Fin (k + 1) ↦ (a i, b i)) ∪
    (Set.range fun i : Fin k ↦ (a i.succ, b i.castSucc))

@[grind =]
theorem altPathEdgeSet_def (k : ℕ) (a : Fin (k + 1) → A) (b : Fin (k + 1) → B) :
    altPathEdgeSet k a b =
      (Set.range fun i : Fin (k + 1) ↦ (a i, b i)) ∪
        (Set.range fun i : Fin k ↦ (a i.succ, b i.castSucc)) := by rfl

@[grind =]
theorem mem_altPathEdgeSet_iff {k : ℕ} {a : Fin (k + 1) → A} {b : Fin (k + 1) → B} {p : A × B} :
    p ∈ altPathEdgeSet k a b ↔
      (∃ i : Fin (k + 1), (a i, b i) = p) ∨ (∃ i : Fin k, (a i.succ, b i.castSucc) = p) := by
  simp [altPathEdgeSet]

/-- Augmentation of `M` along an alternating path `(a, b)` via symmetric difference. -/
def augmentAlongPath (M : Set (A × B)) (k : ℕ)
    (a : Fin (k + 1) → A) (b : Fin (k + 1) → B) : Set (A × B) :=
  symmDiff M (altPathEdgeSet k a b)

@[grind =]
theorem augmentAlongPath_eq_symmDiff (M : Set (A × B)) (k : ℕ)
    (a : Fin (k + 1) → A) (b : Fin (k + 1) → B) :
    augmentAlongPath M k a b = symmDiff M (altPathEdgeSet k a b) := by rfl

/-- Explicit remove-and-insert formula for `augmentAlongPath` on an `M`-alternating path. -/
theorem augmentAlongPath_eq_diff_union {G : BipartiteGraph A B} {M : Set (A × B)} {k : ℕ}
    {a : Fin (k + 1) → A} {b : Fin (k + 1) → B} (hP : IsAltPath G M k a b) :
    augmentAlongPath M k a b =
      (M \ Set.range fun i : Fin k ↦ (a i.succ, b i.castSucc)) ∪
        Set.range fun i : Fin (k + 1) ↦ (a i, b i) := by
  ext ⟨x, y⟩
  simp only [augmentAlongPath, altPathEdgeSet, Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff,
    Set.mem_range]
  constructor
  · rintro (⟨hm, hnot⟩ | ⟨⟨i, hi⟩ | ⟨i, hi⟩, hnotm⟩)
    · exact Or.inl ⟨hm, fun h2 ↦ hnot (Or.inr h2)⟩
    · exact Or.inr ⟨i, hi⟩
    · exact False.elim (hnotm (hi ▸ hP.2.2.2 i))
  · rintro (⟨hm, hnot⟩ | ⟨i, hi⟩)
    · refine Or.inl ⟨hm, ?_⟩
      rintro (⟨i, hi⟩ | h2)
      · exact (hP.2.2.1 i).2 (hi ▸ hm)
      · exact hnot h2
    · exact Or.inr ⟨Or.inl ⟨i, hi⟩, hi ▸ (hP.2.2.1 i).2⟩

/-- Augmenting a matching `M` along an `M`-augmenting path produces a matching in `G`. -/
theorem IsAugPath.isMatching_augmentAlongPath {G : BipartiteGraph A B} {M : Set (A × B)} {k : ℕ}
    {a : Fin (k + 1) → A} {b : Fin (k + 1) → B} (hM : G.IsMatching M)
    (hP : IsAugPath G M k a b) : G.IsMatching (augmentAlongPath M k a b) := by
  rw [augmentAlongPath_eq_diff_union hP.1]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ (⟨hm, _⟩ | ⟨i, hi⟩)
    · exact hM.subset_edgeSet hm
    · simp only [Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩
      exact (BipartiteGraph.mem_edgeSet_iff G (a i) (b i)).mpr (hP.1.2.2.1 i).1
  · intro x y₁ y₂ h₁ h₂
    rcases h₁ with ⟨hm₁, hnot₁⟩ | ⟨i, hi⟩ <;> rcases h₂ with ⟨hm₂, hnot₂⟩ | ⟨j, hj⟩
    · exact hM.eq_of_left hm₁ hm₂
    · exfalso
      simp only [Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      cases j using Fin.cases with
      | zero => exact (mem_topUncovered_iff.mp hP.2.1) y₁ hm₁
      | succ j' =>
        have hmb : (a j'.succ, b j'.castSucc) ∈ M := hP.1.2.2.2 j'
        have hy : y₁ = b j'.castSucc := hM.eq_of_left hm₁ hmb
        exact hnot₁ ⟨j', Prod.ext rfl hy.symm⟩
    · exfalso
      simp only [Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩
      cases i using Fin.cases with
      | zero => exact (mem_topUncovered_iff.mp hP.2.1) y₂ hm₂
      | succ i' =>
        have hmb : (a i'.succ, b i'.castSucc) ∈ M := hP.1.2.2.2 i'
        have hy : y₂ = b i'.castSucc := hM.eq_of_left hm₂ hmb
        exact hnot₂ ⟨i', Prod.ext rfl hy.symm⟩
    · simp only [Prod.mk.injEq] at hi hj
      have hij : i = j := hP.1.1 (hi.1.trans hj.1.symm)
      subst hij
      exact hi.2.symm.trans hj.2
  · intro x₁ x₂ y h₁ h₂
    rcases h₁ with ⟨hm₁, hnot₁⟩ | ⟨i, hi⟩ <;> rcases h₂ with ⟨hm₂, hnot₂⟩ | ⟨j, hj⟩
    · exact hM.eq_of_right hm₁ hm₂
    · exfalso
      simp only [Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      cases j using Fin.lastCases with
      | last => exact (mem_botUncovered_iff.mp hP.2.2) x₁ hm₁
      | cast j' =>
        have hmb : (a j'.succ, b j'.castSucc) ∈ M := hP.1.2.2.2 j'
        have hx : x₁ = a j'.succ := hM.eq_of_right hm₁ hmb
        exact hnot₁ ⟨j', Prod.ext hx.symm rfl⟩
    · exfalso
      simp only [Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩
      cases i using Fin.lastCases with
      | last => exact (mem_botUncovered_iff.mp hP.2.2) x₂ hm₂
      | cast i' =>
        have hmb : (a i'.succ, b i'.castSucc) ∈ M := hP.1.2.2.2 i'
        have hx : x₂ = a i'.succ := hM.eq_of_right hm₂ hmb
        exact hnot₂ ⟨i', Prod.ext hx.symm rfl⟩
    · simp only [Prod.mk.injEq] at hi hj
      have hij : i = j := hP.1.2.1 (hi.2.trans hj.2.symm)
      subst hij
      exact hi.1.symm.trans hj.1

/-- Augmenting along an `M`-augmenting path adds precisely `a 0` to `topCovered M`. -/
theorem IsAugPath.topCovered_augmentAlongPath {G : BipartiteGraph A B} {M : Set (A × B)} {k : ℕ}
    {a : Fin (k + 1) → A} {b : Fin (k + 1) → B} (hP : IsAugPath G M k a b) :
    topCovered (augmentAlongPath M k a b) = insert (a 0) (topCovered M) := by
  rw [augmentAlongPath_eq_diff_union hP.1]
  ext x
  simp only [mem_topCovered_iff, Set.mem_union, Set.mem_sdiff, Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨y, ⟨hm, _⟩ | ⟨i, hi⟩⟩
    · exact Or.inr ⟨y, hm⟩
    · simp only [Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i' => exact Or.inr ⟨b i'.castSucc, hP.1.2.2.2 i'⟩
  · rintro (rfl | ⟨y, hm⟩)
    · exact ⟨b 0, Or.inr ⟨0, rfl⟩⟩
    · by_cases hex : ∃ i : Fin k, (a i.succ, b i.castSucc) = (x, y)
      · rcases hex with ⟨i, hi⟩
        simp only [Prod.mk.injEq] at hi
        exact ⟨b i.succ, Or.inr ⟨i.succ, Prod.ext hi.1 rfl⟩⟩
      · exact ⟨y, Or.inl ⟨hm, hex⟩⟩

/-- Augmenting along an `M`-augmenting path adds precisely `b (Fin.last k)` to `botCovered M`. -/
theorem IsAugPath.botCovered_augmentAlongPath {G : BipartiteGraph A B} {M : Set (A × B)} {k : ℕ}
    {a : Fin (k + 1) → A} {b : Fin (k + 1) → B} (hP : IsAugPath G M k a b) :
    botCovered (augmentAlongPath M k a b) = insert (b (Fin.last k)) (botCovered M) := by
  rw [augmentAlongPath_eq_diff_union hP.1]
  ext y
  simp only [mem_botCovered_iff, Set.mem_union, Set.mem_sdiff, Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨x, ⟨hm, _⟩ | ⟨i, hi⟩⟩
    · exact Or.inr ⟨x, hm⟩
    · simp only [Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩
      cases i using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast i' => exact Or.inr ⟨a i'.succ, hP.1.2.2.2 i'⟩
  · rintro (rfl | ⟨x, hm⟩)
    · exact ⟨a (Fin.last k), Or.inr ⟨Fin.last k, rfl⟩⟩
    · by_cases hex : ∃ i : Fin k, (a i.succ, b i.castSucc) = (x, y)
      · rcases hex with ⟨i, hi⟩
        simp only [Prod.mk.injEq] at hi
        exact ⟨a i.castSucc, Or.inr ⟨i.castSucc, Prod.ext rfl hi.2⟩⟩
      · exact ⟨x, Or.inl ⟨hm, hex⟩⟩

/-- A matching admitting an `M`-augmenting path cannot belong to any orthogonal matching–cover
pair. -/
theorem IsAugPath.not_isOrthogonalPair {G : BipartiteGraph A B} {M : Set (A × B)} {k : ℕ}
    {a : Fin (k + 1) → A} {b : Fin (k + 1) → B} (hP : IsAugPath G M k a b) :
    ¬ ∃ CA CB, IsOrthogonalPair G M CA CB := by
  rintro ⟨CA, CB, hO⟩
  have hstep : ∀ (i : ℕ) (hi : i < k + 1), a ⟨i, hi⟩ ∉ CA ∧ b ⟨i, hi⟩ ∈ CB := by
    intro i
    induction i with
    | zero =>
      intro h0
      have ha0 : a ⟨0, h0⟩ ∉ CA := fun hmem ↦ by
        obtain ⟨y, hy⟩ := mem_topCovered_iff.mp (hO.subset_topCovered hmem)
        exact (mem_topUncovered_iff.mp hP.2.1) y hy
      have hb0 : b ⟨0, h0⟩ ∈ CB :=
        ((isVertexCover_def G CA CB).mp hO.isVertexCover (hP.1.2.2.1 ⟨0, h0⟩).1).resolve_left ha0
      exact ⟨ha0, hb0⟩
    | succ i ih =>
      intro hsi
      have hi : i < k + 1 := Nat.lt_of_succ_lt hsi
      have hbi : b ⟨i, hi⟩ ∈ CB := (ih hi).2
      have hik : i < k := Nat.lt_of_succ_lt_succ hsi
      have hm : (a ⟨i + 1, hsi⟩, b ⟨i, hi⟩) ∈ M := hP.1.2.2.2 ⟨i, hik⟩
      have ha : a ⟨i + 1, hsi⟩ ∉ CA := fun hmem ↦ (hO.mem_left_iff_notMem_right hm).mp hmem hbi
      have hb : b ⟨i + 1, hsi⟩ ∈ CB :=
        ((isVertexCover_def G CA CB).mp hO.isVertexCover
          (hP.1.2.2.1 ⟨i + 1, hsi⟩).1).resolve_left ha
      exact ⟨ha, hb⟩
  have hblast : b (Fin.last k) ∈ CB := (hstep k (Nat.lt_succ_self k)).2
  obtain ⟨x, hx⟩ := mem_botCovered_iff.mp (hO.subset_botCovered hblast)
  exact (mem_botUncovered_iff.mp hP.2.2) x hx

end AlternatingPaths

/-! ### 2. `M`-Alternating Rays, `M`-Augmenting Rays, and Ray Flipping -/

section AlternatingRays

variable {A : Type u} {B : Type v}

/-- A pair of injective sequences `(a, b)` indexed by `ℕ` is an *`M`-alternating ray* in `G` if
`(a n, b n)` is a non-matching edge of `G` and `(a (n + 1), b n) ∈ M` for all `n : ℕ`. -/
def IsAltRay (G : BipartiteGraph A B) (M : Set (A × B)) (a : ℕ → A) (b : ℕ → B) : Prop :=
  Function.Injective a ∧ Function.Injective b ∧
    (∀ n : ℕ, G.Adj (a n) (b n) ∧ (a n, b n) ∉ M) ∧
    (∀ n : ℕ, (a (n + 1), b n) ∈ M)

@[grind =]
theorem isAltRay_def (G : BipartiteGraph A B) (M : Set (A × B)) (a : ℕ → A) (b : ℕ → B) :
    IsAltRay G M a b ↔
      Function.Injective a ∧ Function.Injective b ∧
        (∀ n : ℕ, G.Adj (a n) (b n) ∧ (a n, b n) ∉ M) ∧
        (∀ n : ℕ, (a (n + 1), b n) ∈ M) := by rfl

/-- An *`M`-augmenting ray* is an `M`-alternating ray starting at an unmatched top vertex `a 0`. -/
def IsAugRay (G : BipartiteGraph A B) (M : Set (A × B)) (a : ℕ → A) (b : ℕ → B) : Prop :=
  IsAltRay G M a b ∧ a 0 ∈ topUncovered M

@[grind =]
theorem isAugRay_def (G : BipartiteGraph A B) (M : Set (A × B)) (a : ℕ → A) (b : ℕ → B) :
    IsAugRay G M a b ↔ IsAltRay G M a b ∧ a 0 ∈ topUncovered M := by rfl

/-- A *bottom-started `M`-alternating ray* starts with a matching edge `(a 0, b 0) ∈ M` from `b 0`,
alternating `(a n, b n) ∈ M` and `(a n, b (n + 1)) ∈ E(G) \ M`. -/
def IsBotAltRay (G : BipartiteGraph A B) (M : Set (A × B)) (b : ℕ → B) (a : ℕ → A) : Prop :=
  Function.Injective b ∧ Function.Injective a ∧
    (∀ n : ℕ, (a n, b n) ∈ M) ∧
    (∀ n : ℕ, G.Adj (a n) (b (n + 1)) ∧ (a n, b (n + 1)) ∉ M)

@[grind =]
theorem isBotAltRay_def (G : BipartiteGraph A B) (M : Set (A × B)) (b : ℕ → B) (a : ℕ → A) :
    IsBotAltRay G M b a ↔
      Function.Injective b ∧ Function.Injective a ∧
        (∀ n : ℕ, (a n, b n) ∈ M) ∧
        (∀ n : ℕ, G.Adj (a n) (b (n + 1)) ∧ (a n, b (n + 1)) ∉ M) := by rfl

/-- Interleaving `(a, b)` into a vertex sequence `ℕ → A ⊕ B` in `G.toSimpleGraph`. -/
def altRayToSimpleRay (a : ℕ → A) (b : ℕ → B) (n : ℕ) : A ⊕ B :=
  if n % 2 = 0 then Sum.inl (a (n / 2)) else Sum.inr (b (n / 2))

@[simp, grind =]
theorem altRayToSimpleRay_two_mul (a : ℕ → A) (b : ℕ → B) (k : ℕ) :
    altRayToSimpleRay a b (2 * k) = Sum.inl (a k) := by
  simp [altRayToSimpleRay]

@[simp, grind =]
theorem altRayToSimpleRay_two_mul_add_one (a : ℕ → A) (b : ℕ → B) (k : ℕ) :
    altRayToSimpleRay a b (2 * k + 1) = Sum.inr (b k) := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [altRayToSimpleRay, hdiv]

/-- Every `M`-alternating ray induces an injective ray in `G.toSimpleGraph`. -/
theorem IsAltRay.toSimpleGraph_ray {G : BipartiteGraph A B} {M : Set (A × B)}
    {a : ℕ → A} {b : ℕ → B} (hM : G.IsMatching M) (hR : IsAltRay G M a b) :
    Function.Injective (altRayToSimpleRay a b) ∧
      ∀ n : ℕ, G.toSimpleGraph.Adj (altRayToSimpleRay a b n) (altRayToSimpleRay a b (n + 1)) := by
  constructor
  · intro m n hmn
    simp only [altRayToSimpleRay] at hmn
    by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0 <;> simp only [hm, hn, ↓reduceIte] at hmn
    · have ha := hR.1 (Sum.inl.inj hmn)
      omega
    · exact False.elim (Sum.inl_ne_inr hmn)
    · exact False.elim (Sum.inr_ne_inl hmn)
    · have hb := hR.2.1 (Sum.inr.inj hmn)
      omega
  · intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2 : k + k = 2 * k := by omega
      rw [h2, altRayToSimpleRay_two_mul, altRayToSimpleRay_two_mul_add_one]
      exact (hR.2.2.1 k).1
    · have hnext : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [altRayToSimpleRay_two_mul_add_one, hnext, altRayToSimpleRay_two_mul]
      exact hM.adj (hR.2.2.2 k)

/-- The set of edges traversed by an alternating ray `(a, b)`. -/
def altRayEdgeSet (a : ℕ → A) (b : ℕ → B) : Set (A × B) :=
  (Set.range fun n : ℕ ↦ (a n, b n)) ∪ (Set.range fun n : ℕ ↦ (a (n + 1), b n))

@[grind =]
theorem altRayEdgeSet_def (a : ℕ → A) (b : ℕ → B) :
    altRayEdgeSet a b =
      (Set.range fun n : ℕ ↦ (a n, b n)) ∪ (Set.range fun n : ℕ ↦ (a (n + 1), b n)) := by rfl

@[grind =]
theorem mem_altRayEdgeSet_iff {a : ℕ → A} {b : ℕ → B} {p : A × B} :
    p ∈ altRayEdgeSet a b ↔
      (∃ n : ℕ, (a n, b n) = p) ∨ (∃ n : ℕ, (a (n + 1), b n) = p) := by
  simp [altRayEdgeSet]

/-- Augmentation of `M` along an alternating ray `(a, b)` via symmetric difference. -/
def augmentAlongRay (M : Set (A × B)) (a : ℕ → A) (b : ℕ → B) : Set (A × B) :=
  symmDiff M (altRayEdgeSet a b)

@[grind =]
theorem augmentAlongRay_eq_symmDiff (M : Set (A × B)) (a : ℕ → A) (b : ℕ → B) :
    augmentAlongRay M a b = symmDiff M (altRayEdgeSet a b) := by rfl

/-- Explicit remove-and-insert formula for `augmentAlongRay` on an `M`-alternating ray. -/
theorem augmentAlongRay_eq_diff_union {G : BipartiteGraph A B} {M : Set (A × B)}
    {a : ℕ → A} {b : ℕ → B} (hR : IsAltRay G M a b) :
    augmentAlongRay M a b =
      (M \ Set.range fun n : ℕ ↦ (a (n + 1), b n)) ∪ Set.range fun n : ℕ ↦ (a n, b n) := by
  ext ⟨x, y⟩
  simp only [augmentAlongRay, altRayEdgeSet, Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff,
    Set.mem_range]
  constructor
  · rintro (⟨hm, hnot⟩ | ⟨⟨n, hn⟩ | ⟨n, hn⟩, hnotm⟩)
    · exact Or.inl ⟨hm, fun h2 ↦ hnot (Or.inr h2)⟩
    · exact Or.inr ⟨n, hn⟩
    · exact False.elim (hnotm (hn ▸ hR.2.2.2 n))
  · rintro (⟨hm, hnot⟩ | ⟨n, hn⟩)
    · refine Or.inl ⟨hm, ?_⟩
      rintro (⟨n, hn⟩ | h2)
      · exact (hR.2.2.1 n).2 (hn ▸ hm)
      · exact hnot h2
    · exact Or.inr ⟨Or.inl ⟨n, hn⟩, hn ▸ (hR.2.2.1 n).2⟩

/-- Augmenting a matching `M` along an `M`-augmenting ray produces a matching in `G`. -/
theorem IsAugRay.isMatching_augmentAlongRay {G : BipartiteGraph A B} {M : Set (A × B)}
    {a : ℕ → A} {b : ℕ → B} (hM : G.IsMatching M) (hR : IsAugRay G M a b) :
    G.IsMatching (augmentAlongRay M a b) := by
  rw [augmentAlongRay_eq_diff_union hR.1]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ (⟨hm, _⟩ | ⟨n, hn⟩)
    · exact hM.subset_edgeSet hm
    · simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      exact (BipartiteGraph.mem_edgeSet_iff G (a n) (b n)).mpr (hR.1.2.2.1 n).1
  · intro x y₁ y₂ h₁ h₂
    rcases h₁ with ⟨hm₁, hnot₁⟩ | ⟨n, hn⟩ <;> rcases h₂ with ⟨hm₂, hnot₂⟩ | ⟨m, hm⟩
    · exact hM.eq_of_left hm₁ hm₂
    · exfalso
      simp only [Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      cases m with
      | zero => exact (mem_topUncovered_iff.mp hR.2) y₁ hm₁
      | succ m' =>
        have hy : y₁ = b m' := hM.eq_of_left hm₁ (hR.1.2.2.2 m')
        exact hnot₁ ⟨m', Prod.ext rfl hy.symm⟩
    · exfalso
      simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      cases n with
      | zero => exact (mem_topUncovered_iff.mp hR.2) y₂ hm₂
      | succ n' =>
        have hy : y₂ = b n' := hM.eq_of_left hm₂ (hR.1.2.2.2 n')
        exact hnot₂ ⟨n', Prod.ext rfl hy.symm⟩
    · simp only [Prod.mk.injEq] at hn hm
      have hnm : n = m := hR.1.1 (hn.1.trans hm.1.symm)
      subst hnm
      exact hn.2.symm.trans hm.2
  · intro x₁ x₂ y h₁ h₂
    rcases h₁ with ⟨hm₁, hnot₁⟩ | ⟨n, hn⟩ <;> rcases h₂ with ⟨hm₂, hnot₂⟩ | ⟨m, hm⟩
    · exact hM.eq_of_right hm₁ hm₂
    · exfalso
      simp only [Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      have hx : x₁ = a (m + 1) := hM.eq_of_right hm₁ (hR.1.2.2.2 m)
      exact hnot₁ ⟨m, Prod.ext hx.symm rfl⟩
    · exfalso
      simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      have hx : x₂ = a (n + 1) := hM.eq_of_right hm₂ (hR.1.2.2.2 n)
      exact hnot₂ ⟨n, Prod.ext hx.symm rfl⟩
    · simp only [Prod.mk.injEq] at hn hm
      have hnm : n = m := hR.1.2.1 (hn.2.trans hm.2.symm)
      subst hnm
      exact hn.1.symm.trans hm.1

/-- Augmenting along an `M`-augmenting ray adds precisely `a 0` to `topCovered M`. -/
theorem IsAugRay.topCovered_augmentAlongRay {G : BipartiteGraph A B} {M : Set (A × B)}
    {a : ℕ → A} {b : ℕ → B} (hR : IsAugRay G M a b) :
    topCovered (augmentAlongRay M a b) = insert (a 0) (topCovered M) := by
  rw [augmentAlongRay_eq_diff_union hR.1]
  ext x
  simp only [mem_topCovered_iff, Set.mem_union, Set.mem_sdiff, Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨y, ⟨hm, _⟩ | ⟨n, hn⟩⟩
    · exact Or.inr ⟨y, hm⟩
    · simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      cases n with
      | zero => exact Or.inl rfl
      | succ n' => exact Or.inr ⟨b n', hR.1.2.2.2 n'⟩
  · rintro (rfl | ⟨y, hm⟩)
    · exact ⟨b 0, Or.inr ⟨0, rfl⟩⟩
    · by_cases hex : ∃ n : ℕ, (a (n + 1), b n) = (x, y)
      · rcases hex with ⟨n, hn⟩
        simp only [Prod.mk.injEq] at hn
        exact ⟨b (n + 1), Or.inr ⟨n + 1, Prod.ext hn.1 rfl⟩⟩
      · exact ⟨y, Or.inl ⟨hm, hex⟩⟩

/-- Augmenting along an `M`-augmenting ray leaves `botCovered M` unchanged. -/
theorem IsAugRay.botCovered_augmentAlongRay {G : BipartiteGraph A B} {M : Set (A × B)}
    {a : ℕ → A} {b : ℕ → B} (hR : IsAugRay G M a b) :
    botCovered (augmentAlongRay M a b) = botCovered M := by
  rw [augmentAlongRay_eq_diff_union hR.1]
  ext y
  simp only [mem_botCovered_iff, Set.mem_union, Set.mem_sdiff, Set.mem_range]
  constructor
  · rintro ⟨x, ⟨hm, _⟩ | ⟨n, hn⟩⟩
    · exact ⟨x, hm⟩
    · simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      exact ⟨a (n + 1), hR.1.2.2.2 n⟩
  · rintro ⟨x, hm⟩
    by_cases hex : ∃ n : ℕ, (a (n + 1), b n) = (x, y)
    · rcases hex with ⟨n, hn⟩
      simp only [Prod.mk.injEq] at hn
      exact ⟨a n, Or.inr ⟨n, Prod.ext rfl hn.2⟩⟩
    · exact ⟨x, Or.inl ⟨hm, hex⟩⟩

/-- Flipping `M` along a bottom-started `M`-alternating ray `(b, a)`. -/
def flipAlongBotAltRay (M : Set (A × B)) (b : ℕ → B) (a : ℕ → A) : Set (A × B) :=
  symmDiff M ((Set.range fun n : ℕ ↦ (a n, b n)) ∪ (Set.range fun n : ℕ ↦ (a n, b (n + 1))))

@[grind =]
theorem flipAlongBotAltRay_eq_symmDiff (M : Set (A × B)) (b : ℕ → B) (a : ℕ → A) :
    flipAlongBotAltRay M b a =
      symmDiff M ((Set.range fun n : ℕ ↦ (a n, b n)) ∪ (Set.range fun n : ℕ ↦ (a n, b (n + 1)))) :=
  by rfl

/-- Explicit remove-and-insert formula for `flipAlongBotAltRay`. -/
theorem flipAlongBotAltRay_eq_diff_union {G : BipartiteGraph A B} {M : Set (A × B)}
    {b : ℕ → B} {a : ℕ → A} (hR : IsBotAltRay G M b a) :
    flipAlongBotAltRay M b a =
      (M \ Set.range fun n : ℕ ↦ (a n, b n)) ∪ Set.range fun n : ℕ ↦ (a n, b (n + 1)) := by
  ext ⟨x, y⟩
  simp only [flipAlongBotAltRay, Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_range]
  constructor
  · rintro (⟨hm, hnot⟩ | ⟨⟨n, hn⟩ | ⟨n, hn⟩, hnotm⟩)
    · exact Or.inl ⟨hm, fun h1 ↦ hnot (Or.inl h1)⟩
    · exact False.elim (hnotm (hn ▸ hR.2.2.1 n))
    · exact Or.inr ⟨n, hn⟩
  · rintro (⟨hm, hnot⟩ | ⟨n, hn⟩)
    · refine Or.inl ⟨hm, ?_⟩
      rintro (h1 | ⟨n, hn⟩)
      · exact hnot h1
      · exact (hR.2.2.2 n).2 (hn ▸ hm)
    · exact Or.inr ⟨Or.inr ⟨n, hn⟩, hn ▸ (hR.2.2.2 n).2⟩

/-- Flipping a matching along a bottom-started `M`-alternating ray produces a matching in `G`. -/
theorem IsBotAltRay.isMatching_flip {G : BipartiteGraph A B} {M : Set (A × B)}
    {b : ℕ → B} {a : ℕ → A} (hM : G.IsMatching M) (hR : IsBotAltRay G M b a) :
    G.IsMatching (flipAlongBotAltRay M b a) := by
  rw [flipAlongBotAltRay_eq_diff_union hR]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ (⟨hm, _⟩ | ⟨n, hn⟩)
    · exact hM.subset_edgeSet hm
    · simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      exact (BipartiteGraph.mem_edgeSet_iff G (a n) (b (n + 1))).mpr (hR.2.2.2 n).1
  · intro x y₁ y₂ h₁ h₂
    rcases h₁ with ⟨hm₁, hnot₁⟩ | ⟨n, hn⟩ <;> rcases h₂ with ⟨hm₂, hnot₂⟩ | ⟨m, hm⟩
    · exact hM.eq_of_left hm₁ hm₂
    · exfalso
      simp only [Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      have hy : y₁ = b m := hM.eq_of_left hm₁ (hR.2.2.1 m)
      exact hnot₁ ⟨m, Prod.ext rfl hy.symm⟩
    · exfalso
      simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      have hy : y₂ = b n := hM.eq_of_left hm₂ (hR.2.2.1 n)
      exact hnot₂ ⟨n, Prod.ext rfl hy.symm⟩
    · simp only [Prod.mk.injEq] at hn hm
      have hnm : n = m := hR.2.1 (hn.1.trans hm.1.symm)
      subst hnm
      exact hn.2.symm.trans hm.2
  · intro x₁ x₂ y h₁ h₂
    rcases h₁ with ⟨hm₁, hnot₁⟩ | ⟨n, hn⟩ <;> rcases h₂ with ⟨hm₂, hnot₂⟩ | ⟨m, hm⟩
    · exact hM.eq_of_right hm₁ hm₂
    · exfalso
      simp only [Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      have hx : x₁ = a (m + 1) := hM.eq_of_right hm₁ (hR.2.2.1 (m + 1))
      exact hnot₁ ⟨m + 1, Prod.ext hx.symm rfl⟩
    · exfalso
      simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      have hx : x₂ = a (n + 1) := hM.eq_of_right hm₂ (hR.2.2.1 (n + 1))
      exact hnot₂ ⟨n + 1, Prod.ext hx.symm rfl⟩
    · simp only [Prod.mk.injEq] at hn hm
      have hnm : n + 1 = m + 1 := hR.1 (hn.2.trans hm.2.symm)
      have hnm' : n = m := Nat.succ.inj hnm
      subst hnm'
      exact hn.1.symm.trans hm.1

/-- Flipping along a bottom-started `M`-alternating ray preserves `topCovered M`. -/
theorem IsBotAltRay.topCovered_flip {G : BipartiteGraph A B} {M : Set (A × B)}
    {b : ℕ → B} {a : ℕ → A} (hR : IsBotAltRay G M b a) :
    topCovered (flipAlongBotAltRay M b a) = topCovered M := by
  rw [flipAlongBotAltRay_eq_diff_union hR]
  ext x
  simp only [mem_topCovered_iff, Set.mem_union, Set.mem_sdiff, Set.mem_range]
  constructor
  · rintro ⟨y, ⟨hm, _⟩ | ⟨n, hn⟩⟩
    · exact ⟨y, hm⟩
    · simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      exact ⟨b n, hR.2.2.1 n⟩
  · rintro ⟨y, hm⟩
    by_cases hex : ∃ n : ℕ, (a n, b n) = (x, y)
    · rcases hex with ⟨n, hn⟩
      simp only [Prod.mk.injEq] at hn
      exact ⟨b (n + 1), Or.inr ⟨n, Prod.ext hn.1 rfl⟩⟩
    · exact ⟨y, Or.inl ⟨hm, hex⟩⟩

/-- Flipping along a bottom-started `M`-alternating ray uncovers precisely `b 0`. -/
theorem IsBotAltRay.botCovered_flip {G : BipartiteGraph A B} {M : Set (A × B)}
    {b : ℕ → B} {a : ℕ → A} (hM : G.IsMatching M) (hR : IsBotAltRay G M b a) :
    botCovered (flipAlongBotAltRay M b a) = botCovered M \ {b 0} := by
  rw [flipAlongBotAltRay_eq_diff_union hR]
  ext y
  simp only [mem_botCovered_iff, Set.mem_union, Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨hm, hnot⟩ | ⟨n, hn⟩⟩
    · refine ⟨⟨x, hm⟩, fun hy ↦ ?_⟩
      subst hy
      have hx : x = a 0 := hM.eq_of_right hm (hR.2.2.1 0)
      exact hnot ⟨0, Prod.ext hx.symm rfl⟩
    · simp only [Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      refine ⟨⟨a (n + 1), hR.2.2.1 (n + 1)⟩, fun h0 ↦ ?_⟩
      exact Nat.succ_ne_zero n (hR.1 h0)
  · rintro ⟨⟨x, hm⟩, hne⟩
    by_cases hex : ∃ n : ℕ, (a n, b n) = (x, y)
    · rcases hex with ⟨n, hn⟩
      simp only [Prod.mk.injEq] at hn
      cases n with
      | zero => exact False.elim (hne hn.2.symm)
      | succ n' => exact ⟨a n', Or.inr ⟨n', Prod.ext rfl hn.2⟩⟩
    · exact ⟨x, Or.inl ⟨hm, hex⟩⟩

end AlternatingRays

/-! ### 3. Alternating Reachability and Characterization of Orthogonal Matchings -/

section AlternatingReachability

variable {A : Type u} {B : Type v}

/-- Inductive top-side `M`-alternating reachability from a seed set `U : Set A`. -/
inductive AltReachTop (G : BipartiteGraph A B) (M : Set (A × B)) (U : Set A) : A → Prop
  | base {a : A} : a ∈ U → AltReachTop G M U a
  | step {a₁ a₂ : A} {b : B} :
      AltReachTop G M U a₁ → G.Adj a₁ b → (a₁, b) ∉ M → (a₂, b) ∈ M → AltReachTop G M U a₂

/-- Bottom-side `M`-alternating reachability from a seed set `U : Set A`. -/
def AltReachBot (G : BipartiteGraph A B) (M : Set (A × B)) (U : Set A) : Set B :=
  {b : B | ∃ a : A, AltReachTop G M U a ∧ G.Adj a b ∧ (a, b) ∉ M}

@[grind =]
theorem mem_altReachBot_iff {G : BipartiteGraph A B} {M : Set (A × B)} {U : Set A} {b : B} :
    b ∈ AltReachBot G M U ↔ ∃ a : A, AltReachTop G M U a ∧ G.Adj a b ∧ (a, b) ∉ M := by rfl

theorem altReachTop_of_mem {G : BipartiteGraph A B} {M : Set (A × B)} {U : Set A} {a : A}
    (ha : a ∈ U) : AltReachTop G M U a := AltReachTop.base ha

theorem altReachTop_of_mem_altReachBot_of_mem {G : BipartiteGraph A B} {M : Set (A × B)}
    {U : Set A} {a : A} {b : B} (hb : b ∈ AltReachBot G M U) (hm : (a, b) ∈ M) :
    AltReachTop G M U a := by
  rcases hb with ⟨a₁, ha₁, hadj, hnot⟩
  exact AltReachTop.step ha₁ hadj hnot hm

theorem mem_altReachBot_of_altReachTop_of_mem {G : BipartiteGraph A B} {M : Set (A × B)}
    {U : Set A} (hM : G.IsMatching M) (hU : U ⊆ topUncovered M) {a : A} {b : B}
    (ha : AltReachTop G M U a) (hm : (a, b) ∈ M) : b ∈ AltReachBot G M U := by
  cases ha with
  | base hmem => exact False.elim ((mem_topUncovered_iff.mp (hU hmem)) b hm)
  | step ha₁ hadj hnot hm' =>
    have hb : b = _ := hM.eq_of_left hm hm'
    rw [hb]
    exact ⟨_, ha₁, hadj, hnot⟩

private def AltWalk (G : BipartiteGraph A B) (M : Set (A × B)) (U : Set A) (k : ℕ)
    (a : Fin (k + 1) → A) (b : Fin (k + 1) → B) : Prop :=
  a 0 ∈ U ∧
    (∀ i : Fin (k + 1), AltReachTop G M U (a i) ∧ G.Adj (a i) (b i) ∧ (a i, b i) ∉ M) ∧
    (∀ i : Fin k, (a i.succ, b i.castSucc) ∈ M)

private lemma exists_altWalk_of_altReachTop {G : BipartiteGraph A B} {M : Set (A × B)} {U : Set A}
    {a : A} (ha : AltReachTop G M U a) {b : B} (hadj : G.Adj a b) (hnot : (a, b) ∉ M) :
    ∃ (k : ℕ) (aseq : Fin (k + 1) → A) (bseq : Fin (k + 1) → B),
      AltWalk G M U k aseq bseq ∧ bseq (Fin.last k) = b := by
  induction ha generalizing b with
  | @base a₀ hU =>
    refine ⟨0, fun _ ↦ a₀, fun _ ↦ b, ⟨hU, fun i ↦ ?_, fun i ↦ Fin.elim0 i⟩, rfl⟩
    exact ⟨AltReachTop.base hU, hadj, hnot⟩
  | @step a₁ a₂ b₁ ha₁ hadj₁ hnot₁ hm₁ ih =>
    obtain ⟨k, aseq, bseq, hW, hlast⟩ := ih hadj₁ hnot₁
    let aseq' : Fin (k + 2) → A := Fin.snoc (α := fun _ ↦ A) aseq a₂
    let bseq' : Fin (k + 2) → B := Fin.snoc (α := fun _ ↦ B) bseq b
    refine ⟨k + 1, aseq', bseq', ⟨?_, ?_, ?_⟩, ?_⟩
    · have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0]
      simp only [aseq', Fin.snoc_castSucc]
      exact hW.1
    · intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [aseq', bseq', Fin.snoc_last]
        exact ⟨AltReachTop.step ha₁ hadj₁ hnot₁ hm₁, hadj, hnot⟩
      | cast j =>
        simp only [aseq', bseq', Fin.snoc_castSucc]
        exact hW.2.1 j
    · intro i
      cases i using Fin.lastCases with
      | last =>
        have h1 : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
        have h2 : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
        rw [h1, h2]
        simp only [aseq', bseq', Fin.snoc_last, Fin.snoc_castSucc, hlast]
        exact hm₁
      | cast j =>
        have h1 : j.castSucc.succ = j.succ.castSucc := rfl
        rw [h1]
        simp only [aseq', bseq', Fin.snoc_castSucc]
        exact hW.2.2 j
    · simp only [bseq', Fin.snoc_last]

/-- **Shortest-path extraction**: every vertex `b ∈ AltReachBot G M U` is the terminal vertex of a
simple (injective) `M`-alternating path starting in `U`, with all top vertices in
`AltReachTop G M U`. -/
theorem exists_isAltPath_of_mem_altReachBot {G : BipartiteGraph A B} {M : Set (A × B)}
    (hM : G.IsMatching M) {U : Set A} {b : B} (hb : b ∈ AltReachBot G M U) :
    ∃ (k : ℕ) (a : Fin (k + 1) → A) (bseq : Fin (k + 1) → B),
      IsAltPath G M k a bseq ∧ a 0 ∈ U ∧ bseq (Fin.last k) = b ∧
        ∀ i : Fin (k + 1), AltReachTop G M U (a i) := by
  classical
  rcases hb with ⟨a₀, ha₀, hadj, hnot⟩
  have hex : ∃ k : ℕ, ∃ (aseq : Fin (k + 1) → A) (bseq : Fin (k + 1) → B),
      AltWalk G M U k aseq bseq ∧ bseq (Fin.last k) = b :=
    exists_altWalk_of_altReachTop ha₀ hadj hnot
  let k := Nat.find hex
  obtain ⟨aseq, bseq, hW, hlast⟩ := Nat.find_spec hex
  have hmin : ∀ m < k, ¬ ∃ (a' : Fin (m + 1) → A) (b' : Fin (m + 1) → B),
      AltWalk G M U m a' b' ∧ b' (Fin.last m) = b :=
    fun m hm ↦ Nat.find_min hex hm
  have ha_ne_lt : ∀ i j : Fin (k + 1), i.val < j.val → aseq i ≠ aseq j := by
    intro i j hlt hij
    let d := j.val - i.val
    have hk'lt : k - d < k := by omega
    let k' := k - d
    let a' : Fin (k' + 1) → A := fun t ↦
      if ht : t.val ≤ i.val then aseq ⟨t.val, by omega⟩ else aseq ⟨t.val + d, by omega⟩
    let b' : Fin (k' + 1) → B := fun t ↦
      if ht : t.val < i.val then bseq ⟨t.val, by omega⟩ else bseq ⟨t.val + d, by omega⟩
    refine hmin k' hk'lt ⟨a', b', ⟨?_, ?_, ?_⟩, ?_⟩
    · change a' 0 ∈ U
      have h0le : (0 : Fin (k' + 1)).val ≤ i.val := Nat.zero_le _
      simp only [a', h0le, ↓reduceDIte]
      exact hW.1
    · intro t
      by_cases ht1 : t.val < i.val
      · have ht2 : t.val ≤ i.val := Nat.le_of_lt ht1
        simp only [a', b', ht1, ht2, ↓reduceDIte]
        exact hW.2.1 ⟨t.val, by omega⟩
      · by_cases ht2 : t.val = i.val
        · have ht_le : t.val ≤ i.val := le_of_eq ht2
          have htd : t.val + d = j.val := by omega
          simp only [a', b', ht1, ht_le, ↓reduceDIte]
          have hEqA : aseq ⟨t.val, by omega⟩ = aseq j := by
            have : (⟨t.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext ht2
            rw [this, hij]
          have hEqB : bseq ⟨t.val + d, by omega⟩ = bseq j := congrArg bseq (Fin.ext htd)
          rw [hEqA, hEqB]
          exact hW.2.1 j
        · have ht_nle : ¬ t.val ≤ i.val := by omega
          simp only [a', b', ht1, ht_nle, ↓reduceDIte]
          exact hW.2.1 ⟨t.val + d, by omega⟩
    · intro t
      by_cases ht1 : t.val < i.val
      · have ht2 : t.val + 1 ≤ i.val := by omega
        simp only [a', b', Fin.val_castSucc, Fin.val_succ, ht1, ht2, ↓reduceDIte]
        exact hW.2.2 ⟨t.val, by omega⟩
      · have ht2 : ¬ t.val + 1 ≤ i.val := by omega
        simp only [a', b', Fin.val_castSucc, Fin.val_succ, ht1, ht2, ↓reduceDIte]
        have hidx : t.val + 1 + d = t.val + d + 1 := by omega
        have hm := hW.2.2 ⟨t.val + d, by omega⟩
        have hEqA : aseq ⟨t.val + 1 + d, by omega⟩ = aseq (⟨t.val + d, by omega⟩ : Fin k).succ :=
          congrArg aseq (Fin.ext hidx)
        rw [hEqA]
        exact hm
    · have hnl : ¬ (Fin.last k').val < i.val := by simp [k', d]; omega
      have hval : (Fin.last k').val + d = k := by simp [k', d]; omega
      simp only [b', hnl, ↓reduceDIte]
      have hEq : (⟨(Fin.last k').val + d, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hval
      rw [hEq, hlast]
  have ha_inj : Function.Injective aseq := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ha_ne_lt i j hlt hij
    · exact ha_ne_lt j i hgt hij.symm
  have hb_ne_lt : ∀ i j : Fin (k + 1), i.val < j.val → bseq i ≠ bseq j := by
    intro i j hlt hij
    by_cases hjk : j.val = k
    · have hj_last : j = Fin.last k := Fin.ext hjk
      have hilt : i.val < k := by omega
      let a' : Fin (i.val + 1) → A := fun t ↦ aseq ⟨t.val, by omega⟩
      let b' : Fin (i.val + 1) → B := fun t ↦ bseq ⟨t.val, by omega⟩
      refine hmin i.val hilt ⟨a', b', ⟨hW.1, fun t ↦ hW.2.1 ⟨t.val, by omega⟩,
        fun t ↦ hW.2.2 ⟨t.val, by omega⟩⟩, ?_⟩
      change bseq ⟨i.val, by omega⟩ = b
      rw [show (⟨i.val, by omega⟩ : Fin (k + 1)) = i from Fin.ext rfl, hij, hj_last, hlast]
    · have hik : i.val < k := by omega
      have hjk' : j.val < k := by omega
      have hm₁ : (aseq (⟨i.val, hik⟩ : Fin k).succ, bseq i) ∈ M := hW.2.2 ⟨i.val, hik⟩
      have hm₂ : (aseq (⟨j.val, hjk'⟩ : Fin k).succ, bseq j) ∈ M := hW.2.2 ⟨j.val, hjk'⟩
      rw [← hij] at hm₂
      have ha_eq := ha_inj (hM.eq_of_right hm₁ hm₂)
      have hval : i.val + 1 = j.val + 1 := congrArg Fin.val ha_eq
      omega
  have hb_inj : Function.Injective bseq := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hb_ne_lt i j hlt hij
    · exact hb_ne_lt j i hgt hij.symm
  exact ⟨k, aseq, bseq, ⟨ha_inj, hb_inj, fun i ↦ (hW.2.1 i).2, hW.2.2⟩,
    hW.1, hlast, fun i ↦ (hW.2.1 i).1⟩

/-- Explicit orthogonal matching–cover pair constructed from alternating reachability whenever `M`
admits no `M`-augmenting path. -/
theorem isOrthogonalPair_of_not_exists_isAugPath {G : BipartiteGraph A B} {M : Set (A × B)}
    (hM : G.IsMatching M)
    (hno : ¬ ∃ (k : ℕ) (a : Fin (k + 1) → A) (b : Fin (k + 1) → B), IsAugPath G M k a b) :
    IsOrthogonalPair G M {a | ¬ AltReachTop G M (topUncovered M) a}
      (AltReachBot G M (topUncovered M)) := by
  rw [isOrthogonalPair_def, isVertexCover_def]
  refine ⟨hM, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : AltReachTop G M (topUncovered M) a
    · refine Or.inr ?_
      by_cases hm : (a, b) ∈ M
      · exact mem_altReachBot_of_altReachTop_of_mem hM Subset.rfl ha hm
      · exact ⟨a, ha, hab, hm⟩
    · exact Or.inl ha
  · intro a ha
    by_contra hnot
    have hunc : a ∈ topUncovered M :=
      mem_topUncovered_iff.mpr fun b hb ↦ hnot (mem_topCovered_iff.mpr ⟨b, hb⟩)
    exact ha (AltReachTop.base hunc)
  · intro b hb
    by_contra hnot
    have hunc : b ∈ botUncovered M :=
      mem_botUncovered_iff.mpr fun a ha ↦ hnot (mem_botCovered_iff.mpr ⟨a, ha⟩)
    obtain ⟨k, aseq, bseq, hP, ha0, hlast, _⟩ := exists_isAltPath_of_mem_altReachBot hM hb
    exact hno ⟨k, aseq, bseq, hP, ha0, hlast.symm ▸ hunc⟩
  · intro a b hm
    change ¬ AltReachTop G M (topUncovered M) a ↔ b ∉ AltReachBot G M (topUncovered M)
    refine not_iff_not.mpr ⟨fun ha ↦ mem_altReachBot_of_altReachTop_of_mem hM Subset.rfl ha hm,
      fun hb ↦ altReachTop_of_mem_altReachBot_of_mem hb hm⟩

/-- **Characterization of orthogonal matchings**: in an arbitrary bipartite graph `G` (of any
cardinality), a matching `M` admits an orthogonal vertex cover `(CA, CB)` if and only if `G`
contains no finite `M`-augmenting path. -/
theorem exists_isOrthogonalPair_iff_not_exists_isAugPath {G : BipartiteGraph A B} {M : Set (A × B)}
    (hM : G.IsMatching M) :
    (∃ CA CB, IsOrthogonalPair G M CA CB) ↔
      ¬ ∃ (k : ℕ) (a : Fin (k + 1) → A) (b : Fin (k + 1) → B), IsAugPath G M k a b :=
  ⟨fun hO ⟨_, _, _, hP⟩ ↦ hP.not_isOrthogonalPair hO,
    fun hno ↦ ⟨_, _, isOrthogonalPair_of_not_exists_isAugPath hM hno⟩⟩

end AlternatingReachability

/-! ### 4. Private Non-Vacuity Witness -/

section PrivateWitnesses

/-- Concrete `M`-augmenting ray on `natShiftBipartiteGraph` for `natShiftBackwardMatching`
starting at the uncovered top vertex `0`. -/
private example :
    IsAugRay BipartiteGraph.natShiftBipartiteGraph BipartiteGraph.natShiftBackwardMatching
      (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1) := by
  refine ⟨⟨fun m n h ↦ by dsimp only at h; omega, fun m n h ↦ by dsimp only at h; omega,
    fun n ↦ ⟨Or.inl rfl, ?_⟩, fun n ↦ ?_⟩, ?_⟩
  · rintro ⟨m, hm⟩
    simp only [Prod.mk.injEq] at hm
    omega
  · refine ⟨2 * n + 1, Prod.ext ?_ rfl⟩
    dsimp only
    omega
  · rw [mem_topUncovered_iff]
    rintro b ⟨m, hm⟩
    simp only [Prod.mk.injEq] at hm
    omega

end PrivateWitnesses

end PaperLib.InfiniteMatching
