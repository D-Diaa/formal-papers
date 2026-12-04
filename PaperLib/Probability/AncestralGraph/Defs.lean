module

public import PaperLib.Probability.AncestralGraph.Basic
public import PaperLib.Probability.GraphicalModel.MarkovRandomField

/-!
# Markov Equivalence, Ordered Stability, and Ancestral Independence Model Definitions

Foundational definitions and basic APIs for Markov equivalence, V-configurations, unshielded
colliders, minimal collider paths, discriminating paths, disjoint-subset graphoid calculi,
singleton-transitivity, ordered upward- and downward-stability, independence-model skeletons,
directed skeletons, compatible partial orders, and ancestral Markov / faithfulness predicates.

## Main declarations

- `ProbabilityTheory.DirectedMixedGraph.MarkovEquiv`,
  `ProbabilityTheory.DirectedMixedGraph.IsVConfig`,
  `ProbabilityTheory.DirectedMixedGraph.IsUnshieldedCollider`,
  `ProbabilityTheory.DirectedMixedGraph.interiorVerts`,
  `ProbabilityTheory.DirectedMixedGraph.IsMinimalColliderPath`,
  `ProbabilityTheory.DirectedMixedGraph.HasMinimalColliderSupport`,
  `ProbabilityTheory.DirectedMixedGraph.IsDiscriminatingPath`
- `ProbabilityTheory.IsDisjointSemiGraphoid`, `ProbabilityTheory.IsDisjointGraphoid`,
  `ProbabilityTheory.IsDisjointCompositionalGraphoid`, `ProbabilityTheory.sdiffIndep`,
  `ProbabilityTheory.isSemiGraphoid_sdiffIndep_iff`,
  `ProbabilityTheory.isGraphoid_sdiffIndep_iff`,
  `ProbabilityTheory.isCompositionalGraphoid_sdiffIndep_iff`
- `ProbabilityTheory.IsSingletonTransitive`, `ProbabilityTheory.IsOrderedUpwardStable`,
  `ProbabilityTheory.IsOrderedDownwardStable`, `ProbabilityTheory.IsOrderedStable`,
  `ProbabilityTheory.indepSkeleton`, `ProbabilityTheory.directedSkeleton`,
  `ProbabilityTheory.isAncestral_directedSkeleton`,
  `ProbabilityTheory.IsIndepCompatibleOrder`
- `ProbabilityTheory.DirectedMixedGraph.IsAncestralMarkov`,
  `ProbabilityTheory.DirectedMixedGraph.IsMinimallyMarkov`,
  `ProbabilityTheory.DirectedMixedGraph.IsConversePairwiseMarkov`,
  `ProbabilityTheory.DirectedMixedGraph.IsFaithful`,
  `ProbabilityTheory.IsGraphicalIndepModel`
-/

@[expose] public section

open Function Relation

namespace ProbabilityTheory

namespace DirectedMixedGraph

section MarkovEquivDefs

variable {V : Type*}

/-- Removing the conditioning set `C` from `A` and `B` leaves `MSeparated` unchanged. -/
theorem mSeparated_sdiff_iff (G : DirectedMixedGraph V) (A B C : Set V) :
    G.MSeparated (A \ C) (B \ C) C ↔ G.MSeparated A B C := by
  refine ⟨fun h a ha b hb p hp hconn ↦
    h ⟨ha, hconn.1⟩ ⟨hb, hconn.2.1⟩ p hp hconn,
    fun h ↦ (h.mono_left Set.sdiff_subset).mono_right Set.sdiff_subset⟩

/-- Overlapping subsets `(A \ C)` and `(B \ C)` are never $m$-separated given `C`. -/
theorem not_mSeparated_of_not_disjoint (G : DirectedMixedGraph V) {A B C : Set V}
    (hnd : ¬ Disjoint (A \ C) (B \ C)) : ¬ G.MSeparated A B C := by
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨v, ⟨hvA, hvC⟩, ⟨hvB, -⟩⟩ := hnd
  exact fun hsep ↦ hsep hvA hvB .nil SimpleGraph.Walk.IsPath.nil
    ⟨hvC, hvC, fun _ hk ↦ by simp at hk⟩

/-- Two directed mixed graphs `G` and `H` on `V` are *Markov equivalent* if they induce the same
$m$-separation statements `G.MSeparated A B C ↔ H.MSeparated A B C` on all subsets `A, B, C ⊆ V`. -/
def MarkovEquiv (G H : DirectedMixedGraph V) : Prop :=
  ∀ A B C : Set V, G.MSeparated A B C ↔ H.MSeparated A B C

lemma markovEquiv_def (G H : DirectedMixedGraph V) :
    G.MarkovEquiv H = ∀ A B C : Set V, G.MSeparated A B C ↔ H.MSeparated A B C := rfl

@[simp, grind =] theorem markovEquiv_iff {G H : DirectedMixedGraph V} :
    G.MarkovEquiv H ↔ ∀ A B C : Set V, G.MSeparated A B C ↔ H.MSeparated A B C := .rfl

/-- Markov equivalence of directed mixed graphs is reflexive. -/
@[refl] theorem MarkovEquiv.refl (G : DirectedMixedGraph V) : G.MarkovEquiv G :=
  fun _ _ _ ↦ .rfl

/-- Markov equivalence of directed mixed graphs is symmetric. -/
@[symm] theorem MarkovEquiv.symm {G H : DirectedMixedGraph V} (h : G.MarkovEquiv H) :
    H.MarkovEquiv G := fun A B C ↦ (h A B C).symm

/-- Markov equivalence of directed mixed graphs is transitive. -/
theorem MarkovEquiv.trans {G₁ G₂ G₃ : DirectedMixedGraph V} (h₁₂ : G₁.MarkovEquiv G₂)
    (h₂₃ : G₂.MarkovEquiv G₃) : G₁.MarkovEquiv G₃ :=
  fun A B C ↦ (h₁₂ A B C).trans (h₂₃ A B C)

/-- `G` and `H` are Markov equivalent if and only if they agree on $m$-separation for all pairwise
disjoint subsets `A, B, C ⊆ V`. -/
theorem markovEquiv_iff_disjoint {G H : DirectedMixedGraph V} :
    G.MarkovEquiv H ↔ ∀ ⦃A B C : Set V⦄,
      Disjoint A B → Disjoint A C → Disjoint B C → (G.MSeparated A B C ↔ H.MSeparated A B C) := by
  refine ⟨fun h _ _ _ _ _ _ ↦ h _ _ _, fun h A B C ↦ ?_⟩
  by_cases hAB : Disjoint (A \ C) (B \ C)
  · rw [← G.mSeparated_sdiff_iff, ← H.mSeparated_sdiff_iff]
    exact h hAB Set.disjoint_sdiff_left Set.disjoint_sdiff_left
  · exact iff_of_false (G.not_mSeparated_of_not_disjoint hAB)
      (H.not_mSeparated_of_not_disjoint hAB)

/-- A triple `(i, k, j)` is a *V-configuration* in `G` if `i ≠ j`, `i ~ k`, `k ~ j`, and
`i ≁ j` in `G.skeleton`. -/
def IsVConfig (G : DirectedMixedGraph V) (i k j : V) : Prop :=
  i ≠ j ∧ G.skeleton.Adj i k ∧ G.skeleton.Adj k j ∧ ¬ G.skeleton.Adj i j

lemma isVConfig_def (G : DirectedMixedGraph V) (i k j : V) :
    G.IsVConfig i k j =
      (i ≠ j ∧ G.skeleton.Adj i k ∧ G.skeleton.Adj k j ∧ ¬ G.skeleton.Adj i j) := rfl

@[simp, grind =] theorem isVConfig_iff {G : DirectedMixedGraph V} {i k j : V} :
    G.IsVConfig i k j ↔
      i ≠ j ∧ G.skeleton.Adj i k ∧ G.skeleton.Adj k j ∧ ¬ G.skeleton.Adj i j := .rfl

/-- Reversing the outer endpoints of a V-configuration preserves `IsVConfig`. -/
theorem IsVConfig.symm {G : DirectedMixedGraph V} {i k j : V} (h : G.IsVConfig i k j) :
    G.IsVConfig j k i :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, fun hadj ↦ h.2.2.2 hadj.symm⟩

/-- A triple `(i, k, j)` is an *unshielded collider* (collider V-configuration) in `G` if it is a
V-configuration in `G` and `k` is a collider between `i` and `j`. -/
def IsUnshieldedCollider (G : DirectedMixedGraph V) (i k j : V) : Prop :=
  G.IsVConfig i k j ∧ G.IsCollider i k j

lemma isUnshieldedCollider_def (G : DirectedMixedGraph V) (i k j : V) :
    G.IsUnshieldedCollider i k j = (G.IsVConfig i k j ∧ G.IsCollider i k j) := rfl

@[simp, grind =] theorem isUnshieldedCollider_iff {G : DirectedMixedGraph V} {i k j : V} :
    G.IsUnshieldedCollider i k j ↔ G.IsVConfig i k j ∧ G.IsCollider i k j := .rfl

/-- Reversing the outer endpoints of an unshielded collider preserves `IsUnshieldedCollider`. -/
theorem IsUnshieldedCollider.symm {G : DirectedMixedGraph V} {i k j : V}
    (h : G.IsUnshieldedCollider i k j) : G.IsUnshieldedCollider j k i :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩

/-- The set of interior vertices `{p.getVert (k + 1) | k + 1 < p.length}` of a skeleton walk `p`. -/
def interiorVerts {G : DirectedMixedGraph V} {i j : V} (p : G.skeleton.Walk i j) : Set V :=
  {v : V | ∃ k : ℕ, k + 1 < p.length ∧ p.getVert (k + 1) = v}

lemma interiorVerts_def {G : DirectedMixedGraph V} {i j : V} (p : G.skeleton.Walk i j) :
    interiorVerts p = {v : V | ∃ k : ℕ, k + 1 < p.length ∧ p.getVert (k + 1) = v} := rfl

@[simp, grind =] theorem mem_interiorVerts_iff {G : DirectedMixedGraph V} {i j v : V}
    {p : G.skeleton.Walk i j} :
    v ∈ interiorVerts p ↔ ∃ k : ℕ, k + 1 < p.length ∧ p.getVert (k + 1) = v := .rfl

/-- A walk `p` between `i` and `j` in `G.skeleton` is a *minimal collider path* if `i ≁ j`, `p` is
a collider path in `G`, and no collider path `q` between `i` and `j` in `G` has `interiorVerts q`
a strict subset of `interiorVerts p`. -/
def IsMinimalColliderPath (G : DirectedMixedGraph V) {i j : V} (p : G.skeleton.Walk i j) : Prop :=
  ¬ G.skeleton.Adj i j ∧ G.IsColliderPath p ∧
    ¬ ∃ q : G.skeleton.Walk i j, G.IsColliderPath q ∧ interiorVerts q ⊂ interiorVerts p

lemma isMinimalColliderPath_def (G : DirectedMixedGraph V) {i j : V} (p : G.skeleton.Walk i j) :
    G.IsMinimalColliderPath p = (¬ G.skeleton.Adj i j ∧ G.IsColliderPath p ∧
      ¬ ∃ q : G.skeleton.Walk i j, G.IsColliderPath q ∧ interiorVerts q ⊂ interiorVerts p) := rfl

@[simp, grind =] theorem isMinimalColliderPath_iff {G : DirectedMixedGraph V} {i j : V}
    {p : G.skeleton.Walk i j} :
    G.IsMinimalColliderPath p ↔ ¬ G.skeleton.Adj i j ∧ G.IsColliderPath p ∧
      ¬ ∃ q : G.skeleton.Walk i j, G.IsColliderPath q ∧ interiorVerts q ⊂ interiorVerts p := .rfl

/-- Vertex-list support predicate for minimal collider paths in `G`, enabling direct comparison
across graphs on the same vertex set `V`. -/
def HasMinimalColliderSupport (G : DirectedMixedGraph V) (L : List V) : Prop :=
  ∃ (i j : V) (p : G.skeleton.Walk i j), p.support = L ∧ G.IsMinimalColliderPath p

lemma hasMinimalColliderSupport_def (G : DirectedMixedGraph V) (L : List V) :
    G.HasMinimalColliderSupport L =
      ∃ (i j : V) (p : G.skeleton.Walk i j), p.support = L ∧ G.IsMinimalColliderPath p := rfl

@[simp, grind =] theorem hasMinimalColliderSupport_iff {G : DirectedMixedGraph V} {L : List V} :
    G.HasMinimalColliderSupport L ↔
      ∃ (i j : V) (p : G.skeleton.Walk i j), p.support = L ∧ G.IsMinimalColliderPath p := .rfl

/-- A simple path `p = ⟨i = v_0, v_1, ..., v_r, k, j⟩` (`r ≥ 1`, i.e. `3 ≤ p.length`) in `G` is a
*discriminating path* for `k` if `i ≁ j`, `k` immediately precedes `j` on `p`, and every vertex
`v_s` (`1 ≤ s ≤ r`) is a collider on `p` and a parent of `j` in `G`. -/
def IsDiscriminatingPath (G : DirectedMixedGraph V) {i j : V} (p : G.skeleton.Walk i j)
    (k : V) : Prop :=
  p.IsPath ∧ 3 ≤ p.length ∧ ¬ G.skeleton.Adj i j ∧ p.getVert (p.length - 1) = k ∧
    ∀ s : ℕ, 0 < s → s + 1 < p.length →
      G.IsCollider (p.getVert (s - 1)) (p.getVert s) (p.getVert (s + 1)) ∧
        G.arrow (p.getVert s) j

lemma isDiscriminatingPath_def (G : DirectedMixedGraph V) {i j : V} (p : G.skeleton.Walk i j)
    (k : V) :
    G.IsDiscriminatingPath p k = (p.IsPath ∧ 3 ≤ p.length ∧ ¬ G.skeleton.Adj i j ∧
      p.getVert (p.length - 1) = k ∧ ∀ s : ℕ, 0 < s → s + 1 < p.length →
        G.IsCollider (p.getVert (s - 1)) (p.getVert s) (p.getVert (s + 1)) ∧
          G.arrow (p.getVert s) j) := rfl

@[simp, grind =] theorem isDiscriminatingPath_iff {G : DirectedMixedGraph V} {i j : V}
    {p : G.skeleton.Walk i j} {k : V} :
    G.IsDiscriminatingPath p k ↔ p.IsPath ∧ 3 ≤ p.length ∧ ¬ G.skeleton.Adj i j ∧
      p.getVert (p.length - 1) = k ∧ ∀ s : ℕ, 0 < s → s + 1 < p.length →
        G.IsCollider (p.getVert (s - 1)) (p.getVert s) (p.getVert (s + 1)) ∧
          G.arrow (p.getVert s) j := .rfl

end MarkovEquivDefs

end DirectedMixedGraph

/-! ### Disjoint-Subset Graphoids, Ordered Stability, and Directed Skeletons -/

section IndepModels

variable {V : Type*}

/-- Disjoint-subset semi-graphoid axioms (triviality, symmetry, decomposition, weak union, and
contraction) for a ternary independence relation `J` over pairwise disjoint subsets of `V`. -/
def IsDisjointSemiGraphoid (J : Set V → Set V → Set V → Prop) : Prop :=
  (∀ ⦃A C : Set V⦄, Disjoint A C → J A ∅ C) ∧
    (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C → J A B C → J B A C) ∧
    (∀ ⦃A B D C : Set V⦄, Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C →
      J A (B ∪ D) C → J A B C) ∧
    (∀ ⦃A B D C : Set V⦄, Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C → Disjoint B D →
      J A (B ∪ D) C → J A B (C ∪ D)) ∧
    (∀ ⦃A B D C : Set V⦄, Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C → Disjoint B D →
      J A B C → J A D (B ∪ C) → J A (B ∪ D) C)

lemma isDisjointSemiGraphoid_def (J : Set V → Set V → Set V → Prop) :
    IsDisjointSemiGraphoid J = ((∀ ⦃A C : Set V⦄, Disjoint A C → J A ∅ C) ∧
      (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C → J A B C → J B A C) ∧
      (∀ ⦃A B D C : Set V⦄, Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C →
        J A (B ∪ D) C → J A B C) ∧
      (∀ ⦃A B D C : Set V⦄, Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C →
        Disjoint B D → J A (B ∪ D) C → J A B (C ∪ D)) ∧
      (∀ ⦃A B D C : Set V⦄, Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C →
        Disjoint B D → J A B C → J A D (B ∪ C) → J A (B ∪ D) C)) := rfl

@[simp, grind =] theorem isDisjointSemiGraphoid_iff {J : Set V → Set V → Set V → Prop} :
    IsDisjointSemiGraphoid J ↔ (∀ ⦃A C : Set V⦄, Disjoint A C → J A ∅ C) ∧
      (∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C → J A B C → J B A C) ∧
      (∀ ⦃A B D C : Set V⦄, Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C →
        J A (B ∪ D) C → J A B C) ∧
      (∀ ⦃A B D C : Set V⦄, Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C →
        Disjoint B D → J A (B ∪ D) C → J A B (C ∪ D)) ∧
      (∀ ⦃A B D C : Set V⦄, Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C →
        Disjoint B D → J A B C → J A D (B ∪ C) → J A (B ∪ D) C) := .rfl

/-- Disjoint-subset graphoid axioms: `IsDisjointSemiGraphoid J` plus intersection on pairwise
disjoint subsets `A, B, D, C ⊆ V`. -/
def IsDisjointGraphoid (J : Set V → Set V → Set V → Prop) : Prop :=
  IsDisjointSemiGraphoid J ∧ ∀ ⦃A B D C : Set V⦄,
    Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C → Disjoint B D →
      J A B (C ∪ D) → J A D (C ∪ B) → J A (B ∪ D) C

lemma isDisjointGraphoid_def (J : Set V → Set V → Set V → Prop) :
    IsDisjointGraphoid J = (IsDisjointSemiGraphoid J ∧ ∀ ⦃A B D C : Set V⦄,
      Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C → Disjoint B D →
        J A B (C ∪ D) → J A D (C ∪ B) → J A (B ∪ D) C) := rfl

@[simp, grind =] theorem isDisjointGraphoid_iff {J : Set V → Set V → Set V → Prop} :
    IsDisjointGraphoid J ↔ IsDisjointSemiGraphoid J ∧ ∀ ⦃A B D C : Set V⦄,
      Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C → Disjoint B D →
        J A B (C ∪ D) → J A D (C ∪ B) → J A (B ∪ D) C := .rfl

/-- Disjoint-subset compositional graphoid axioms: `IsDisjointGraphoid J` plus composition on
pairwise disjoint subsets `A, B, D, C ⊆ V`. -/
def IsDisjointCompositionalGraphoid (J : Set V → Set V → Set V → Prop) : Prop :=
  IsDisjointGraphoid J ∧ ∀ ⦃A B D C : Set V⦄,
    Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C → Disjoint B D →
      J A B C → J A D C → J A (B ∪ D) C

lemma isDisjointCompositionalGraphoid_def (J : Set V → Set V → Set V → Prop) :
    IsDisjointCompositionalGraphoid J = (IsDisjointGraphoid J ∧ ∀ ⦃A B D C : Set V⦄,
      Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C → Disjoint B D →
        J A B C → J A D C → J A (B ∪ D) C) := rfl

@[simp, grind =] theorem isDisjointCompositionalGraphoid_iff {J : Set V → Set V → Set V → Prop} :
    IsDisjointCompositionalGraphoid J ↔ IsDisjointGraphoid J ∧ ∀ ⦃A B D C : Set V⦄,
      Disjoint A (B ∪ D) → Disjoint A C → Disjoint (B ∪ D) C → Disjoint B D →
        J A B C → J A D C → J A (B ∪ D) C := .rfl

/-- Every unrestricted semi-graphoid satisfies `IsDisjointSemiGraphoid`. -/
theorem IsSemiGraphoid.isDisjointSemiGraphoid {J : Set V → Set V → Set V → Prop}
    (hJ : IsSemiGraphoid J) : IsDisjointSemiGraphoid J :=
  ⟨fun A C _ ↦ hJ.1 A C, fun _ _ _ _ _ _ h ↦ hJ.symm h, fun _ _ _ _ _ _ _ h ↦ hJ.decomp h,
    fun _ _ _ _ _ _ _ _ h ↦ hJ.weak_union h, fun _ _ _ _ _ _ _ _ h₁ h₂ ↦ hJ.contraction h₁ h₂⟩

/-- Every unrestricted graphoid satisfies `IsDisjointGraphoid`. -/
theorem IsGraphoid.isDisjointGraphoid {J : Set V → Set V → Set V → Prop} (hJ : IsGraphoid J) :
    IsDisjointGraphoid J :=
  ⟨hJ.1.isDisjointSemiGraphoid, fun _ _ _ _ _ _ _ hBD h₁ h₂ ↦ hJ.intersection hBD h₁ h₂⟩

/-- Every unrestricted compositional graphoid satisfies `IsDisjointCompositionalGraphoid`. -/
theorem IsCompositionalGraphoid.isDisjointCompositionalGraphoid
    {J : Set V → Set V → Set V → Prop} (hJ : IsCompositionalGraphoid J) :
    IsDisjointCompositionalGraphoid J :=
  ⟨hJ.1.isDisjointGraphoid, fun _ _ _ _ _ _ _ _ h₁ h₂ ↦ hJ.composition h₁ h₂⟩

/-- Canonical extension of a disjoint-subset independence relation `J` to arbitrary triples
`(A, B, C)` by conditioning subtraction `A \ C`, `B \ C` and disjointness guard. -/
def sdiffIndep (J : Set V → Set V → Set V → Prop) (A B C : Set V) : Prop :=
  Disjoint (A \ C) (B \ C) ∧ J (A \ C) (B \ C) C

lemma sdiffIndep_def (J : Set V → Set V → Set V → Prop) (A B C : Set V) :
    sdiffIndep J A B C = (Disjoint (A \ C) (B \ C) ∧ J (A \ C) (B \ C) C) := rfl

@[simp, grind =] theorem sdiffIndep_iff {J : Set V → Set V → Set V → Prop} {A B C : Set V} :
    sdiffIndep J A B C ↔ Disjoint (A \ C) (B \ C) ∧ J (A \ C) (B \ C) C := .rfl

/-- On pairwise disjoint `A, B, C`, `sdiffIndep J A B C` agrees with `J A B C`. -/
theorem sdiffIndep_of_disjoint (J : Set V → Set V → Set V → Prop) {A B C : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    sdiffIndep J A B C ↔ J A B C := by
  rw [sdiffIndep_iff, hAC.sdiff_eq_left, hBC.sdiff_eq_left, and_iff_right hAB]

/-- Equivalence between `IsSemiGraphoid (sdiffIndep J)` and `IsDisjointSemiGraphoid J`. -/
theorem isSemiGraphoid_sdiffIndep_iff {J : Set V → Set V → Set V → Prop} :
    IsSemiGraphoid (sdiffIndep J) ↔ IsDisjointSemiGraphoid J := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨fun A C hAC ↦ ?_, fun A B C hAB hAC hBC hJ ↦ ?_,
      fun A B D C hABD hAC hBDC hJ ↦ ?_, fun A B D C hABD hAC hBDC hBD hJ ↦ ?_,
      fun A B D C hABD hAC hBDC hBD hJB hJD ↦ ?_⟩
    · have := h.1 A C; rwa [sdiffIndep_iff, Set.empty_sdiff, hAC.sdiff_eq_left,
        and_iff_right (Set.disjoint_empty _)] at this
    · exact (sdiffIndep_of_disjoint J hAB.symm hBC hAC).mp
        (h.symm ((sdiffIndep_of_disjoint J hAB hAC hBC).mpr hJ))
    · have hB_C : Disjoint B C := hBDC.mono_left Set.subset_union_left
      have hAB : Disjoint A B := hABD.mono_right Set.subset_union_left
      exact (sdiffIndep_of_disjoint J hAB hAC hB_C).mp
        (h.decomp ((sdiffIndep_of_disjoint J hABD hAC hBDC).mpr hJ))
    · have hAB : Disjoint A B := hABD.mono_right Set.subset_union_left
      have hAD : Disjoint A D := hABD.mono_right Set.subset_union_right
      have hB_C : Disjoint B C := hBDC.mono_left Set.subset_union_left
      exact (sdiffIndep_of_disjoint J hAB (hAC.union_right hAD) (hB_C.union_right hBD)).mp
        (h.weak_union ((sdiffIndep_of_disjoint J hABD hAC hBDC).mpr hJ))
    · have hAB : Disjoint A B := hABD.mono_right Set.subset_union_left
      have hAD : Disjoint A D := hABD.mono_right Set.subset_union_right
      have hB_C : Disjoint B C := hBDC.mono_left Set.subset_union_left
      have hD_C : Disjoint D C := hBDC.mono_left Set.subset_union_right
      exact (sdiffIndep_of_disjoint J hABD hAC hBDC).mp
        (h.contraction ((sdiffIndep_of_disjoint J hAB hAC hB_C).mpr hJB)
          ((sdiffIndep_of_disjoint J hAD (hAB.union_right hAC) (hBD.symm.union_right hD_C)).mpr
            hJD))
  · refine ⟨fun A C ↦ ⟨by simp, by simpa using h.1 Set.disjoint_sdiff_left⟩,
      fun A B C ⟨hAB, hJ⟩ ↦ ⟨hAB.symm,
        h.2.1 hAB Set.disjoint_sdiff_left Set.disjoint_sdiff_left hJ⟩,
      fun A B D C ⟨hABD, hJ⟩ ↦ ?_, fun A B D C ⟨hABD, hJ⟩ ↦ ?_,
      fun A B D C ⟨hAB, hJB⟩ ⟨hAD, hJD⟩ ↦ ?_⟩
    · have hsub : B \ C ⊆ (B ∪ D) \ C := fun _ hx ↦ ⟨.inl hx.1, hx.2⟩
      refine ⟨hABD.mono_right hsub, ?_⟩
      have heq : (B ∪ D) \ C = (B \ C) ∪ (D \ C) := Set.union_sdiff_distrib
      rw [heq] at hABD hJ
      exact h.2.2.1 hABD Set.disjoint_sdiff_left
        (Set.disjoint_sdiff_left.union_left Set.disjoint_sdiff_left) hJ
    · have hA_eq : A \ (C ∪ D) = A \ C := by
        ext x; simp only [Set.mem_sdiff, Set.mem_union]
        exact ⟨fun ⟨hxA, hxCD⟩ ↦ ⟨hxA, fun hxC ↦ hxCD (.inl hxC)⟩,
          fun ⟨hxA, hxC⟩ ↦ ⟨hxA, fun hCD ↦ hCD.elim hxC fun hxD ↦
            Set.disjoint_left.mp hABD ⟨hxA, hxC⟩ ⟨.inr hxD, hxC⟩⟩⟩
      let B₁ := B \ (C ∪ D)
      let D₁ := D \ C
      have hpart : (B ∪ D) \ C = B₁ ∪ D₁ := by
        ext x; simp only [B₁, D₁, Set.mem_sdiff, Set.mem_union]; tauto
      have hBD₁ : Disjoint B₁ D₁ :=
        Set.disjoint_left.mpr fun _ hxB hxD ↦ hxB.2 (.inr hxD.1)
      have hBDC₁ : Disjoint (B₁ ∪ D₁) C :=
        Set.disjoint_left.mpr fun _ hx hxC ↦ hx.elim (fun hxB ↦ hxB.2 (.inl hxC))
          fun hxD ↦ hxD.2 hxC
      rw [hpart] at hABD hJ
      refine ⟨hA_eq ▸ hABD.mono_right Set.subset_union_left, ?_⟩
      rw [hA_eq]
      have hwu := h.2.2.2.1 hABD Set.disjoint_sdiff_left hBDC₁ hBD₁ hJ
      have hCD₁ : C ∪ D₁ = C ∪ D := by
        ext x; simp only [D₁, Set.mem_union, Set.mem_sdiff]; tauto
      rwa [hCD₁] at hwu
    · have hA_eq : A \ (B ∪ C) = A \ C := by
        ext x; simp only [Set.mem_sdiff, Set.mem_union]
        exact ⟨fun ⟨hxA, hxBC⟩ ↦ ⟨hxA, fun hxC ↦ hxBC (.inr hxC)⟩,
          fun ⟨hxA, hxC⟩ ↦ ⟨hxA, fun hBC ↦ hBC.elim
            (fun hxB ↦ Set.disjoint_left.mp hAB ⟨hxA, hxC⟩ ⟨hxB, hxC⟩) hxC⟩⟩
      let B₁ := B \ C
      let D₁ := D \ (B ∪ C)
      have hpart : (B ∪ D) \ C = B₁ ∪ D₁ := by
        ext x; simp only [B₁, D₁, Set.mem_sdiff, Set.mem_union]; tauto
      have hBD₁ : Disjoint B₁ D₁ :=
        Set.disjoint_left.mpr fun _ hxB hxD ↦ hxD.2 (.inl hxB.1)
      have hABD₁ : Disjoint (A \ C) (B₁ ∪ D₁) := hAB.union_right (hA_eq ▸ hAD)
      have hBDC₁ : Disjoint (B₁ ∪ D₁) C :=
        Set.disjoint_left.mpr fun _ hx hxC ↦ hx.elim (fun hxB ↦ hxB.2 hxC)
          fun hxD ↦ hxD.2 (.inr hxC)
      refine ⟨hpart ▸ hABD₁, ?_⟩
      rw [hpart]
      rw [hA_eq] at hJD
      have hBC_eq : B₁ ∪ C = B ∪ C := by
        ext x; simp only [B₁, Set.mem_union, Set.mem_sdiff]; tauto
      exact h.2.2.2.2 hABD₁ Set.disjoint_sdiff_left hBDC₁ hBD₁ hJB (hBC_eq.symm ▸ hJD)

/-- Equivalence between `IsGraphoid (sdiffIndep J)` and `IsDisjointGraphoid J`. -/
theorem isGraphoid_sdiffIndep_iff {J : Set V → Set V → Set V → Prop} :
    IsGraphoid (sdiffIndep J) ↔ IsDisjointGraphoid J := by
  rw [isGraphoid_iff, isDisjointGraphoid_iff, isSemiGraphoid_sdiffIndep_iff]
  refine and_congr_right fun hsemi ↦ ⟨fun hint A B D C hABD hAC hBDC hBD h1 h2 ↦ ?_,
    fun hint A B D C hBD ⟨hAB, h1⟩ ⟨hAD, h2⟩ ↦ ?_⟩
  · have hAB : Disjoint A B := hABD.mono_right Set.subset_union_left
    have hAD : Disjoint A D := hABD.mono_right Set.subset_union_right
    have hB_C : Disjoint B C := hBDC.mono_left Set.subset_union_left
    have hD_C : Disjoint D C := hBDC.mono_left Set.subset_union_right
    exact (sdiffIndep_of_disjoint J hABD hAC hBDC).mp
      (hint hBD ((sdiffIndep_of_disjoint J hAB (hAC.union_right hAD)
          (hB_C.union_right hBD)).mpr h1)
        ((sdiffIndep_of_disjoint J hAD (hAC.union_right hAB)
          (hD_C.union_right hBD.symm)).mpr h2))
  · let B₁ := B \ C
    let D₁ := D \ C
    have hBD₁ : Disjoint B₁ D₁ := hBD.mono Set.sdiff_subset Set.sdiff_subset
    have hB_eq : B \ (C ∪ D) = B₁ := by
      ext x; simp only [B₁, Set.mem_sdiff, Set.mem_union]
      exact ⟨fun ⟨hxB, hxCD⟩ ↦ ⟨hxB, fun hxC ↦ hxCD (.inl hxC)⟩,
        fun ⟨hxB, hxC⟩ ↦ ⟨hxB, fun hCD ↦ hCD.elim hxC (Set.disjoint_left.mp hBD hxB)⟩⟩
    have hD_eq : D \ (C ∪ B) = D₁ := by
      ext x; simp only [D₁, Set.mem_sdiff, Set.mem_union]
      exact ⟨fun ⟨hxD, hxCB⟩ ↦ ⟨hxD, fun hxC ↦ hxCB (.inl hxC)⟩,
        fun ⟨hxD, hxC⟩ ↦ ⟨hxD, fun hCB ↦ hCB.elim hxC (Set.disjoint_right.mp hBD hxD)⟩⟩
    have hA_CD : A \ (C ∪ D) = A \ C := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union]
      refine ⟨fun ⟨hxA, hxCD⟩ ↦ ⟨hxA, fun hxC ↦ hxCD (.inl hxC)⟩,
        fun ⟨hxA, hxC⟩ ↦ ⟨hxA, fun hCD ↦ hCD.elim hxC fun hxD ↦ ?_⟩⟩
      exact Set.disjoint_left.mp hAD ⟨hxA, fun hCB ↦ hCB.elim hxC
        (Set.disjoint_right.mp hBD hxD)⟩ (hD_eq ▸ ⟨hxD, hxC⟩)
    have hA_CB : A \ (C ∪ B) = A \ C := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union]
      refine ⟨fun ⟨hxA, hxCB⟩ ↦ ⟨hxA, fun hxC ↦ hxCB (.inl hxC)⟩,
        fun ⟨hxA, hxC⟩ ↦ ⟨hxA, fun hCB ↦ hCB.elim hxC fun hxB ↦ ?_⟩⟩
      exact Set.disjoint_left.mp hAB ⟨hxA, fun hCD ↦ hCD.elim hxC
        (Set.disjoint_left.mp hBD hxB)⟩ (hB_eq ▸ ⟨hxB, hxC⟩)
    have hpart : (B ∪ D) \ C = B₁ ∪ D₁ := Set.union_sdiff_distrib
    rw [hA_CD, hB_eq] at hAB h1
    rw [hA_CB, hD_eq] at hAD h2
    have hCD₁ : C ∪ D₁ = C ∪ D := by
      ext x; simp only [D₁, Set.mem_union, Set.mem_sdiff]; tauto
    have hCB₁ : C ∪ B₁ = C ∪ B := by
      ext x; simp only [B₁, Set.mem_union, Set.mem_sdiff]; tauto
    refine ⟨hpart ▸ hAB.union_right hAD, ?_⟩
    rw [hpart]
    exact hint (hAB.union_right hAD) Set.disjoint_sdiff_left
      (Set.disjoint_sdiff_left.union_left Set.disjoint_sdiff_left) hBD₁
      (hCD₁.symm ▸ h1) (hCB₁.symm ▸ h2)

/-- Equivalence between `IsCompositionalGraphoid (sdiffIndep J)` and
`IsDisjointCompositionalGraphoid J`. -/
theorem isCompositionalGraphoid_sdiffIndep_iff {J : Set V → Set V → Set V → Prop} :
    IsCompositionalGraphoid (sdiffIndep J) ↔ IsDisjointCompositionalGraphoid J := by
  rw [isCompositionalGraphoid_iff, isDisjointCompositionalGraphoid_iff, isGraphoid_sdiffIndep_iff]
  refine and_congr_right fun hgr ↦ ⟨fun hcomp A B D C hABD hAC hBDC hBD h1 h2 ↦ ?_,
    fun hcomp A B D C ⟨hAB, h1⟩ ⟨hAD, h2⟩ ↦ ?_⟩
  · have hAB : Disjoint A B := hABD.mono_right Set.subset_union_left
    have hAD : Disjoint A D := hABD.mono_right Set.subset_union_right
    have hB_C : Disjoint B C := hBDC.mono_left Set.subset_union_left
    have hD_C : Disjoint D C := hBDC.mono_left Set.subset_union_right
    exact (sdiffIndep_of_disjoint J hABD hAC hBDC).mp
      (hcomp ((sdiffIndep_of_disjoint J hAB hAC hB_C).mpr h1)
        ((sdiffIndep_of_disjoint J hAD hAC hD_C).mpr h2))
  · let B₁ := B \ C
    let D₁ := (D \ C) \ B₁
    have hpart : (B ∪ D) \ C = B₁ ∪ D₁ := by
      ext x; simp only [B₁, D₁, Set.mem_sdiff, Set.mem_union]; tauto
    have hD₁_sub : D₁ ⊆ D \ C := Set.sdiff_subset
    have hJ_D₁ : J (A \ C) D₁ C := by
      have heq : D \ C = D₁ ∪ (D \ C ∩ B₁) := by
        ext x; simp only [D₁, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]; tauto
      rw [heq] at hAD h2
      exact hgr.1.2.2.1 hAD Set.disjoint_sdiff_left
        ((Set.disjoint_sdiff_left.mono_left hD₁_sub).union_left
          (Set.disjoint_sdiff_left.mono_left Set.inter_subset_left)) h2
    have hBD₁ : Disjoint B₁ D₁ := Set.disjoint_sdiff_right
    have hABD₁ : Disjoint (A \ C) (B₁ ∪ D₁) := hAB.union_right (hAD.mono_right hD₁_sub)
    exact ⟨hpart ▸ hABD₁, hpart ▸ hcomp hABD₁ Set.disjoint_sdiff_left
      (Set.disjoint_sdiff_left.union_left (Set.disjoint_sdiff_left.mono_left hD₁_sub))
      hBD₁ h1 hJ_D₁⟩

/-- *Singleton-transitivity* (weak transitivity) for a ternary independence relation `J`. -/
def IsSingletonTransitive (J : Set V → Set V → Set V → Prop) : Prop :=
  ∀ ⦃i j k : V⦄ ⦃C : Set V⦄, i ≠ j → i ≠ k → j ≠ k → i ∉ C → j ∉ C → k ∉ C →
    J {i} {j} C → J {i} {j} (insert k C) → J {i} {k} C ∨ J {j} {k} C

lemma isSingletonTransitive_def (J : Set V → Set V → Set V → Prop) :
    IsSingletonTransitive J = ∀ ⦃i j k : V⦄ ⦃C : Set V⦄,
      i ≠ j → i ≠ k → j ≠ k → i ∉ C → j ∉ C → k ∉ C →
        J {i} {j} C → J {i} {j} (insert k C) → J {i} {k} C ∨ J {j} {k} C := rfl

@[simp, grind =] theorem isSingletonTransitive_iff {J : Set V → Set V → Set V → Prop} :
    IsSingletonTransitive J ↔ ∀ ⦃i j k : V⦄ ⦃C : Set V⦄,
      i ≠ j → i ≠ k → j ≠ k → i ∉ C → j ∉ C → k ∉ C →
        J {i} {j} C → J {i} {j} (insert k C) → J {i} {k} C ∨ J {j} {k} C := .rfl

/-- *Ordered upward-stability* of `J` with respect to a partial order `po` on `V`: conditioning on
an element `k ∉ {i, j}` strictly larger than `i` or `j` preserves `J {i} {j} C`. -/
def IsOrderedUpwardStable (po : PartialOrder V) (J : Set V → Set V → Set V → Prop) : Prop :=
  ∀ ⦃i j k : V⦄ ⦃C : Set V⦄, i ≠ j → i ∉ C → j ∉ C → k ≠ i → k ≠ j →
    (po.lt i k ∨ po.lt j k) → J {i} {j} C → J {i} {j} (insert k C)

lemma isOrderedUpwardStable_def (po : PartialOrder V) (J : Set V → Set V → Set V → Prop) :
    IsOrderedUpwardStable po J = ∀ ⦃i j k : V⦄ ⦃C : Set V⦄,
      i ≠ j → i ∉ C → j ∉ C → k ≠ i → k ≠ j →
        (po.lt i k ∨ po.lt j k) → J {i} {j} C → J {i} {j} (insert k C) := rfl

@[simp, grind =] theorem isOrderedUpwardStable_iff {po : PartialOrder V}
    {J : Set V → Set V → Set V → Prop} :
    IsOrderedUpwardStable po J ↔ ∀ ⦃i j k : V⦄ ⦃C : Set V⦄,
      i ≠ j → i ∉ C → j ∉ C → k ≠ i → k ≠ j →
        (po.lt i k ∨ po.lt j k) → J {i} {j} C → J {i} {j} (insert k C) := .rfl

/-- *Ordered downward-stability* of `J` with respect to a partial order `po` on `V`: removing a
conditioning node `k ∉ {i, j}` that is not strictly larger than `i`, `j`, or any element of
`C \ {k}` preserves `J {i} {j} C`. -/
def IsOrderedDownwardStable (po : PartialOrder V) (J : Set V → Set V → Set V → Prop) : Prop :=
  ∀ ⦃i j k : V⦄ ⦃C : Set V⦄, i ≠ j → i ∉ C → j ∉ C → k ≠ i → k ≠ j →
    ¬ po.lt i k → ¬ po.lt j k → (∀ l ∈ C \ {k}, ¬ po.lt l k) →
      J {i} {j} C → J {i} {j} (C \ {k})

lemma isOrderedDownwardStable_def (po : PartialOrder V) (J : Set V → Set V → Set V → Prop) :
    IsOrderedDownwardStable po J = ∀ ⦃i j k : V⦄ ⦃C : Set V⦄,
      i ≠ j → i ∉ C → j ∉ C → k ≠ i → k ≠ j →
        ¬ po.lt i k → ¬ po.lt j k → (∀ l ∈ C \ {k}, ¬ po.lt l k) →
          J {i} {j} C → J {i} {j} (C \ {k}) := rfl

@[simp, grind =] theorem isOrderedDownwardStable_iff {po : PartialOrder V}
    {J : Set V → Set V → Set V → Prop} :
    IsOrderedDownwardStable po J ↔ ∀ ⦃i j k : V⦄ ⦃C : Set V⦄,
      i ≠ j → i ∉ C → j ∉ C → k ≠ i → k ≠ j →
        ¬ po.lt i k → ¬ po.lt j k → (∀ l ∈ C \ {k}, ¬ po.lt l k) →
          J {i} {j} C → J {i} {j} (C \ {k}) := .rfl

/-- Combined *ordered stability* (ordered upward- and downward-stability) with respect to `po`. -/
def IsOrderedStable (po : PartialOrder V) (J : Set V → Set V → Set V → Prop) : Prop :=
  IsOrderedUpwardStable po J ∧ IsOrderedDownwardStable po J

lemma isOrderedStable_def (po : PartialOrder V) (J : Set V → Set V → Set V → Prop) :
    IsOrderedStable po J = (IsOrderedUpwardStable po J ∧ IsOrderedDownwardStable po J) := rfl

@[simp, grind =] theorem isOrderedStable_iff {po : PartialOrder V}
    {J : Set V → Set V → Set V → Prop} :
    IsOrderedStable po J ↔ IsOrderedUpwardStable po J ∧ IsOrderedDownwardStable po J := .rfl

/-- The *skeleton* `sk(J)` of an independence relation `J`: distinct vertices `i ≠ j` are adjacent
iff no subset `C ⊆ V \ {i, j}` satisfies `J {i} {j} C` or `J {j} {i} C`. -/
def indepSkeleton (J : Set V → Set V → Set V → Prop) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∀ C : Set V, i ∉ C → j ∉ C → ¬ J {i} {j} C ∧ ¬ J {j} {i} C
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun C hj hi ↦ ⟨(h.2 C hi hj).2, (h.2 C hi hj).1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma indepSkeleton_def (J : Set V → Set V → Set V → Prop) :
    (indepSkeleton J).Adj = fun i j ↦
      i ≠ j ∧ ∀ C : Set V, i ∉ C → j ∉ C → ¬ J {i} {j} C ∧ ¬ J {j} {i} C := rfl

@[simp, grind =] theorem indepSkeleton_adj {J : Set V → Set V → Set V → Prop} {i j : V} :
    (indepSkeleton J).Adj i j ↔
      i ≠ j ∧ ∀ C : Set V, i ∉ C → j ∉ C → ¬ J {i} {j} C ∧ ¬ J {j} {i} C := .rfl

/-- Under pairwise symmetry of `J`, `(indepSkeleton J).Adj i j` holds iff `i ≠ j` and no
`C ⊆ V \ {i, j}` satisfies `J {i} {j} C`. -/
theorem indepSkeleton_adj_of_symm {J : Set V → Set V → Set V → Prop}
    (hsym : ∀ ⦃i j : V⦄ ⦃C : Set V⦄, i ≠ j → i ∉ C → j ∉ C → J {i} {j} C → J {j} {i} C)
    {i j : V} :
    (indepSkeleton J).Adj i j ↔ i ≠ j ∧ ∀ C : Set V, i ∉ C → j ∉ C → ¬ J {i} {j} C := by
  rw [indepSkeleton_adj]
  exact and_congr_right fun hne ↦ forall_congr' fun C ↦ imp_congr_right fun hi ↦
    imp_congr_right fun hj ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hji ↦ h (hsym hne.symm hj hi hji)⟩⟩

/-- The *directed skeleton* `G(J, po)` orienting edges of `indepSkeleton J` via `po`: `u → v` when
`po.lt v u`, and `u ↔ v` when `u` and `v` are incomparable in `po`. -/
def directedSkeleton (J : Set V → Set V → Set V → Prop) (po : PartialOrder V) :
    DirectedMixedGraph V where
  toDigraph := ⟨fun u v ↦ (indepSkeleton J).Adj u v ∧ po.lt v u⟩
  arc :=
    { Adj u v := (indepSkeleton J).Adj u v ∧ ¬ po.le u v ∧ ¬ po.le v u
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ }
  loopless_arrow _ h := h.1.ne rfl
  antisymm_arrow _ _ h₁ h₂ := @lt_asymm V po.toPreorder _ _ h₁.2 h₂.2
  disjoint_arrow_arc _ _ h₁ h₂ := h₂.2.2 (@le_of_lt V po.toPreorder _ _ h₁.2)

lemma directedSkeleton_def (J : Set V → Set V → Set V → Prop) (po : PartialOrder V) :
    directedSkeleton J po =
      { toDigraph := ⟨fun u v ↦ (indepSkeleton J).Adj u v ∧ po.lt v u⟩
        arc := { Adj := fun u v ↦ (indepSkeleton J).Adj u v ∧ ¬ po.le u v ∧ ¬ po.le v u
                 symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
                 loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ }
        loopless_arrow := fun _ h ↦ h.1.ne rfl
        antisymm_arrow := fun _ _ h₁ h₂ ↦ @lt_asymm V po.toPreorder _ _ h₁.2 h₂.2
        disjoint_arrow_arc := fun _ _ h₁ h₂ ↦ h₂.2.2 (@le_of_lt V po.toPreorder _ _ h₁.2) } := rfl

@[simp, grind =] theorem directedSkeleton_arrow (J : Set V → Set V → Set V → Prop)
    (po : PartialOrder V) (u v : V) :
    (directedSkeleton J po).arrow u v ↔ (indepSkeleton J).Adj u v ∧ po.lt v u := .rfl

@[simp, grind =] theorem directedSkeleton_arc_adj (J : Set V → Set V → Set V → Prop)
    (po : PartialOrder V) (u v : V) :
    (directedSkeleton J po).arc.Adj u v ↔
      (indepSkeleton J).Adj u v ∧ ¬ po.le u v ∧ ¬ po.le v u := .rfl

/-- The skeleton of `directedSkeleton J po` is `indepSkeleton J`. -/
@[simp] theorem directedSkeleton_skeleton (J : Set V → Set V → Set V → Prop)
    (po : PartialOrder V) :
    (directedSkeleton J po).skeleton = indepSkeleton J := by
  ext u v
  simp only [DirectedMixedGraph.skeleton_adj, directedSkeleton_arrow, directedSkeleton_arc_adj]
  refine ⟨fun h ↦ h.elim (·.1) fun h1 ↦ h1.elim (·.1.symm) (·.1), fun hadj ↦ ?_⟩
  by_cases hvu : po.le v u
  · exact .inl ⟨hadj, @lt_of_le_of_ne V po _ _ hvu hadj.ne.symm⟩
  · by_cases huv : po.le u v
    · exact .inr (.inl ⟨hadj.symm, @lt_of_le_of_ne V po _ _ huv hadj.ne⟩)
    · exact .inr (.inr ⟨hadj, huv, hvu⟩)

/-- Every directed skeleton `directedSkeleton J po` is a directed ancestral graph. -/
theorem isAncestral_directedSkeleton (J : Set V → Set V → Set V → Prop) (po : PartialOrder V) :
    (directedSkeleton J po).IsAncestral := by
  have hlt : ∀ {u v : V}, TransGen (directedSkeleton J po).arrow u v → po.lt v u := by
    intro u v huv; induction huv with
    | single harr => exact harr.2
    | tail _ harr ih => exact @lt_trans V po.toPreorder _ _ _ harr.2 ih
  exact ⟨fun v hvv ↦ @lt_irrefl V po.toPreorder v (hlt hvv),
    fun _ _ harc huv ↦ harc.2.2 (@le_of_lt V po.toPreorder _ _ (hlt huv))⟩

/-- A partial order `po` on `V` is *`J`-compatible* if `po` coincides with the minimal partial
order of `directedSkeleton J po`. -/
def IsIndepCompatibleOrder (J : Set V → Set V → Set V → Prop) (po : PartialOrder V) : Prop :=
  po = (directedSkeleton J po).minimalOrder (isAncestral_directedSkeleton J po)

lemma isIndepCompatibleOrder_def (J : Set V → Set V → Set V → Prop) (po : PartialOrder V) :
    IsIndepCompatibleOrder J po =
      (po = (directedSkeleton J po).minimalOrder (isAncestral_directedSkeleton J po)) := rfl

@[simp, grind =] theorem isIndepCompatibleOrder_iff {J : Set V → Set V → Set V → Prop}
    {po : PartialOrder V} :
    IsIndepCompatibleOrder J po ↔
      po = (directedSkeleton J po).minimalOrder (isAncestral_directedSkeleton J po) := .rfl

end IndepModels

namespace DirectedMixedGraph

section MarkovAndFaithfulDefs

variable {V : Type*}

/-- An independence relation `J` is *Markovian* (satisfies the global Markov property) with respect
to `G` if `G.MSeparated A B C → J A B C` for all pairwise disjoint subsets `A, B, C ⊆ V`. -/
def IsAncestralMarkov (G : DirectedMixedGraph V) (J : Set V → Set V → Set V → Prop) : Prop :=
  ∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C → G.MSeparated A B C → J A B C

lemma isAncestralMarkov_def (G : DirectedMixedGraph V) (J : Set V → Set V → Set V → Prop) :
    G.IsAncestralMarkov J = ∀ ⦃A B C : Set V⦄,
      Disjoint A B → Disjoint A C → Disjoint B C → G.MSeparated A B C → J A B C := rfl

@[simp, grind =] theorem isAncestralMarkov_iff {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} :
    G.IsAncestralMarkov J ↔ ∀ ⦃A B C : Set V⦄,
      Disjoint A B → Disjoint A C → Disjoint B C → G.MSeparated A B C → J A B C := .rfl

/-- An independence relation `J` is *minimally Markovian* to `G` if `G.IsAncestralMarkov J` and
`indepSkeleton J = G.skeleton`. -/
def IsMinimallyMarkov (G : DirectedMixedGraph V) (J : Set V → Set V → Set V → Prop) : Prop :=
  G.IsAncestralMarkov J ∧ indepSkeleton J = G.skeleton

lemma isMinimallyMarkov_def (G : DirectedMixedGraph V) (J : Set V → Set V → Set V → Prop) :
    G.IsMinimallyMarkov J = (G.IsAncestralMarkov J ∧ indepSkeleton J = G.skeleton) := rfl

@[simp, grind =] theorem isMinimallyMarkov_iff {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} :
    G.IsMinimallyMarkov J ↔ G.IsAncestralMarkov J ∧ indepSkeleton J = G.skeleton := .rfl

/-- An independence relation `J` is *converse pairwise Markovian* to `G` if
`J {i} {j} (G.ancestorsPair i j)` implies `¬ G.skeleton.Adj i j` for all `i ≠ j`. -/
def IsConversePairwiseMarkov (G : DirectedMixedGraph V) (J : Set V → Set V → Set V → Prop) : Prop :=
  ∀ ⦃i j : V⦄, i ≠ j → J {i} {j} (G.ancestorsPair i j) → ¬ G.skeleton.Adj i j

lemma isConversePairwiseMarkov_def (G : DirectedMixedGraph V)
    (J : Set V → Set V → Set V → Prop) :
    G.IsConversePairwiseMarkov J =
      ∀ ⦃i j : V⦄, i ≠ j → J {i} {j} (G.ancestorsPair i j) → ¬ G.skeleton.Adj i j := rfl

@[simp, grind =] theorem isConversePairwiseMarkov_iff {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} :
    G.IsConversePairwiseMarkov J ↔
      ∀ ⦃i j : V⦄, i ≠ j → J {i} {j} (G.ancestorsPair i j) → ¬ G.skeleton.Adj i j := .rfl

/-- An independence relation `J` and a directed mixed graph `G` are *faithful* if
`J A B C ↔ G.MSeparated A B C` for all pairwise disjoint subsets `A, B, C ⊆ V`. -/
def IsFaithful (G : DirectedMixedGraph V) (J : Set V → Set V → Set V → Prop) : Prop :=
  ∀ ⦃A B C : Set V⦄, Disjoint A B → Disjoint A C → Disjoint B C →
    (J A B C ↔ G.MSeparated A B C)

lemma isFaithful_def (G : DirectedMixedGraph V) (J : Set V → Set V → Set V → Prop) :
    G.IsFaithful J = ∀ ⦃A B C : Set V⦄,
      Disjoint A B → Disjoint A C → Disjoint B C → (J A B C ↔ G.MSeparated A B C) := rfl

@[simp, grind =] theorem isFaithful_iff {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} :
    G.IsFaithful J ↔ ∀ ⦃A B C : Set V⦄,
      Disjoint A B → Disjoint A C → Disjoint B C → (J A B C ↔ G.MSeparated A B C) := .rfl

/-- Every faithful independence relation satisfies the ancestral Markov property. -/
theorem IsFaithful.isAncestralMarkov {G : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} (h : G.IsFaithful J) : G.IsAncestralMarkov J :=
  fun _ _ _ hAB hAC hBC hsep ↦ (h hAB hAC hBC).mpr hsep

/-- Faithfulness transfers across Markov-equivalent directed mixed graphs. -/
theorem IsFaithful.congr_markovEquiv {G H : DirectedMixedGraph V}
    {J : Set V → Set V → Set V → Prop} (hF : G.IsFaithful J) (heq : G.MarkovEquiv H) :
    H.IsFaithful J :=
  fun A B C hAB hAC hBC ↦ (hF hAB hAC hBC).trans (heq A B C)

end MarkovAndFaithfulDefs

end DirectedMixedGraph

/-- An independence relation `J` over `V` is *graphical* (with respect to maximal directed ancestral
graphs) if there exists a maximal directed ancestral graph `G` on `V` such that `G.IsFaithful J`. -/
def IsGraphicalIndepModel {V : Type*} (J : Set V → Set V → Set V → Prop) : Prop :=
  ∃ G : DirectedMixedGraph V, G.IsAncestral ∧ G.IsMaximal ∧ G.IsFaithful J

lemma isGraphicalIndepModel_def {V : Type*} (J : Set V → Set V → Set V → Prop) :
    IsGraphicalIndepModel J =
      ∃ G : DirectedMixedGraph V, G.IsAncestral ∧ G.IsMaximal ∧ G.IsFaithful J := rfl

@[simp, grind =] theorem isGraphicalIndepModel_iff {V : Type*}
    {J : Set V → Set V → Set V → Prop} :
    IsGraphicalIndepModel J ↔
      ∃ G : DirectedMixedGraph V, G.IsAncestral ∧ G.IsMaximal ∧ G.IsFaithful J := .rfl

end ProbabilityTheory
