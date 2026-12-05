module

public import PaperLib.Combinatorics.StructuralDecomposition.ConnectivitySystem.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.ConnectivitySystem.TernaryTree

/-!
# Branch Decompositions, Branch-Width, and Leaf-Atom Representations

This module develops branch decompositions of finite universes `U` over ternary trees
`T : SimpleGraph I`, isomorphism transport for decompositions and branch-width, and leaf-atom
and unique-path side-union formulas under standard Lean axioms:

1. **Decompositions and branch-width (`Connectivity`)**: `IsPreDecomposition`, `leafAtom`,
   `atomSet`, `IsExactAt`, `IsDecomposition`, `IsComplete`, `IsBranchDecomposition`, `IsOver`,
   `decompWidth`, and `branchWidth`, with full `_def`, `_iff`, projection, and width API.
2. **Isomorphism transport (`Connectivity.Iso.*`)**: invariance of all decomposition predicates
   and `decompWidth` under graph isomorphisms, finitary reduction
   (`IsBranchDecomposition.exists_fin_iso`), and upper/lower introduction rules for `branchWidth`.
3. **Leaf-atom partition and side-union formulas (`Connectivity`)**: edge-deletion reachability,
   `SimpleGraph.IsTree.splitSide`, and unique-path avoidance
   (`reachable_deleteEdges_iff_mem_splitSide`,
   `reachable_deleteEdges_iff_notMem_uniquePath_support`, `mem_splitSide_uniquePath_snd`,
   `mem_splitSide_of_leaf`), pairwise disjointness and covering of leaf atoms, and leaf-atom
   side-union decompositions (`IsDecomposition.eq_biUnion_leafAtom_side`,
   `IsDecomposition.eq_biUnion_leafAtom_uniquePath`).

## Main declarations

- `Connectivity.IsPreDecomposition`, `Connectivity.isPreDecomposition_iff_biUnion`,
  `Connectivity.leafAtom`, `Connectivity.leafAtom_eq_of_adj`, `Connectivity.atomSet`,
  `Connectivity.IsExactAt`, `Connectivity.IsDecomposition`, `Connectivity.IsComplete`,
  `Connectivity.IsBranchDecomposition`, `Connectivity.IsOver`, `Connectivity.decompWidth`,
  `Connectivity.branchWidth`.
- `Connectivity.Iso.*`, `Connectivity.IsBranchDecomposition.exists_fin_iso`,
  `Connectivity.branchWidth_le`, `Connectivity.le_branchWidth`,
  `Connectivity.le_branchWidth_of_forall`.
- `Connectivity.reachable_deleteEdges_iff_mem_splitSide`,
  `Connectivity.mem_splitSide_uniquePath_snd`, `Connectivity.mem_splitSide_of_leaf`,
  `Connectivity.IsDecomposition.*`,
  `Connectivity.reachable_deleteEdges_iff_notMem_uniquePath_support`.
-/

public section

namespace Connectivity

open SimpleGraph

/-! ### 1. Pre-Decompositions, Decompositions, Branch Decompositions, and Branch-Width -/

section Definitions

variable {U I : Type*}

/-- A *pre-decomposition* of a finite universe `U` is a ternary tree `T : SimpleGraph I` together
with `γ : I → I → Finset U` satisfying complementation on opposite orientations
(`γ t s = (γ s t)ᶜ`) and three-way covering at every internal vertex. -/
def IsPreDecomposition [Fintype U] [DecidableEq U]
    (T : SimpleGraph I) (γ : I → I → Finset U) : Prop :=
  T.IsTernaryTree ∧ (∀ ⦃s t : I⦄, T.Adj s t → γ t s = (γ s t)ᶜ) ∧
    (∀ s : I, (T.neighborSet s).ncard = 3 → ∀ u₁ u₂ u₃ : I,
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → T.Adj s u₁ → T.Adj s u₂ → T.Adj s u₃ →
      γ s u₁ ∪ γ s u₂ ∪ γ s u₃ = Finset.univ)

theorem isPreDecomposition_def [Fintype U] [DecidableEq U]
    (T : SimpleGraph I) (γ : I → I → Finset U) :
    IsPreDecomposition T γ =
      (T.IsTernaryTree ∧ (∀ ⦃s t : I⦄, T.Adj s t → γ t s = (γ s t)ᶜ) ∧
        (∀ s : I, (T.neighborSet s).ncard = 3 → ∀ u₁ u₂ u₃ : I,
          u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → T.Adj s u₁ → T.Adj s u₂ → T.Adj s u₃ →
          γ s u₁ ∪ γ s u₂ ∪ γ s u₃ = Finset.univ)) := propext Iff.rfl

@[grind =] theorem isPreDecomposition_iff [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} :
    IsPreDecomposition T γ ↔
      T.IsTernaryTree ∧ (∀ ⦃s t : I⦄, T.Adj s t → γ t s = (γ s t)ᶜ) ∧
        (∀ s : I, (T.neighborSet s).ncard = 3 → ∀ u₁ u₂ u₃ : I,
          u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → T.Adj s u₁ → T.Adj s u₂ → T.Adj s u₃ →
          γ s u₁ ∪ γ s u₂ ∪ γ s u₃ = Finset.univ) := Iff.rfl

theorem IsPreDecomposition.isTernaryTree [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsPreDecomposition T γ) : T.IsTernaryTree := h.1

theorem IsPreDecomposition.compl_adj [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsPreDecomposition T γ) {s t : I} (hadj : T.Adj s t) :
    γ t s = (γ s t)ᶜ := h.2.1 hadj

theorem IsPreDecomposition.union_eq_univ [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsPreDecomposition T γ) {s : I}
    (hs : (T.neighborSet s).ncard = 3) {u₁ u₂ u₃ : I} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃)
    (h23 : u₂ ≠ u₃) (ha1 : T.Adj s u₁) (ha2 : T.Adj s u₂) (ha3 : T.Adj s u₃) :
    γ s u₁ ∪ γ s u₂ ∪ γ s u₃ = Finset.univ := h.2.2 s hs u₁ u₂ u₃ h12 h13 h23 ha1 ha2 ha3

/-- Characterization of `IsPreDecomposition` using `Finset.biUnion` over `T.neighborFinset s`. -/
theorem isPreDecomposition_iff_biUnion [Fintype U] [DecidableEq U] [Fintype I]
    (T : SimpleGraph I) [DecidableRel T.Adj] (γ : I → I → Finset U) :
    IsPreDecomposition T γ ↔
      T.IsTernaryTree ∧ (∀ ⦃s t : I⦄, T.Adj s t → γ t s = (γ s t)ᶜ) ∧
        (∀ s : I, T.degree s = 3 → (T.neighborFinset s).biUnion (γ s) = Finset.univ) := by
  classical
  refine ⟨fun ⟨hT, hcompl, hcov⟩ ↦ ⟨hT, hcompl, fun s hs ↦ ?_⟩,
    fun ⟨hT, hcompl, hcov⟩ ↦ ⟨hT, hcompl, fun s hs u₁ u₂ u₃ h12 h13 h23 ha1 ha2 ha3 ↦ ?_⟩⟩
  · obtain ⟨u₁, u₂, u₃, h12, h13, h23, hset⟩ :=
      Finset.card_eq_three.mp (by rwa [T.card_neighborFinset_eq_degree])
    have ha : ∀ u ∈ ({u₁, u₂, u₃} : Finset I), T.Adj s u := fun u hu ↦
      (T.mem_neighborFinset s u).mp (hset ▸ hu)
    rw [hset]; simp only [Finset.biUnion_insert, Finset.singleton_biUnion, ← Finset.union_assoc]
    exact hcov s (by rwa [← Set.fintypeCard_eq_ncard, T.card_neighborSet_eq_degree])
      u₁ u₂ u₃ h12 h13 h23 (ha u₁ (by simp)) (ha u₂ (by simp)) (ha u₃ (by simp))
  · have hdeg3 : T.degree s = 3 := by
      rwa [← T.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    have hset : ({u₁, u₂, u₃} : Finset I) = T.neighborFinset s := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ (T.mem_neighborFinset s x).mpr ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [T.card_neighborFinset_eq_degree, hdeg3,
          Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have hres := hcov s hdeg3; rw [← hset] at hres
    simpa only [Finset.biUnion_insert, Finset.singleton_biUnion, ← Finset.union_assoc] using hres

/-- The atom `γ u ℓ` associated to a vertex `ℓ` (intended to be a leaf with unique neighbor `u`),
defined classically using an arbitrary neighbor `u` of `ℓ` when one exists and `∅` otherwise. -/
noncomputable def leafAtom (T : SimpleGraph I) (γ : I → I → Finset U) (ℓ : I) : Finset U :=
  let _ := Classical.propDecidable (∃ u : I, T.Adj ℓ u)
  if h : ∃ u : I, T.Adj ℓ u then γ (Classical.choose h) ℓ else ∅

theorem leafAtom_def (T : SimpleGraph I) (γ : I → I → Finset U) (ℓ : I) :
    leafAtom T γ ℓ =
      let _ := Classical.propDecidable (∃ u : I, T.Adj ℓ u)
      if h : ∃ u : I, T.Adj ℓ u then γ (Classical.choose h) ℓ else ∅ := Eq.symm rfl

@[simp] theorem leafAtom_eq_of_not_exists_adj {T : SimpleGraph I} {γ : I → I → Finset U} {ℓ : I}
    (h : ¬∃ u : I, T.Adj ℓ u) : leafAtom T γ ℓ = ∅ := by
  rw [leafAtom_def]; dsimp only; split_ifs; rfl

/-- When `ℓ` is a leaf of `T` (`(T.neighborSet ℓ).ncard = 1`) adjacent to `u`, its leaf atom is
`γ u ℓ`. -/
theorem leafAtom_eq_of_adj {T : SimpleGraph I} {γ : I → I → Finset U} {ℓ u : I}
    (hdeg : (T.neighborSet ℓ).ncard = 1) (hadj : T.Adj ℓ u) :
    leafAtom T γ ℓ = γ u ℓ := by
  have hex : ∃ w : I, T.Adj ℓ w := ⟨u, hadj⟩
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hdeg
  have hu_a : u = a := by
    have : u ∈ T.neighborSet ℓ := hadj; rwa [ha, Set.mem_singleton_iff] at this
  have hch_a : Classical.choose hex = a := by
    have : Classical.choose hex ∈ T.neighborSet ℓ := Classical.choose_spec hex
    rwa [ha, Set.mem_singleton_iff] at this
  rw [leafAtom_def]; dsimp only; split_ifs; rw [hch_a, hu_a]

/-- A leaf always has a neighbor `u` realizing `leafAtom T γ ℓ = γ u ℓ`. -/
theorem exists_adj_leafAtom_eq {T : SimpleGraph I} {γ : I → I → Finset U} {ℓ : I}
    (hdeg : (T.neighborSet ℓ).ncard = 1) :
    ∃ u : I, T.Adj ℓ u ∧ leafAtom T γ ℓ = γ u ℓ := by
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (T.neighborSet ℓ).ncard ≠ 0)
  exact ⟨u, hu, leafAtom_eq_of_adj hdeg hu⟩

/-- The set of leaf atoms of `(T, γ)`. -/
def atomSet (T : SimpleGraph I) (γ : I → I → Finset U) : Set (Finset U) :=
  {X : Finset U | ∃ ℓ : I, (T.neighborSet ℓ).ncard = 1 ∧ leafAtom T γ ℓ = X}

theorem atomSet_def (T : SimpleGraph I) (γ : I → I → Finset U) :
    atomSet T γ = {X : Finset U | ∃ ℓ : I, (T.neighborSet ℓ).ncard = 1 ∧ leafAtom T γ ℓ = X} :=
  Eq.symm rfl

@[simp, grind =] theorem mem_atomSet_iff {T : SimpleGraph I} {γ : I → I → Finset U}
    {X : Finset U} :
    X ∈ atomSet T γ ↔ ∃ ℓ : I, (T.neighborSet ℓ).ncard = 1 ∧ leafAtom T γ ℓ = X := Iff.rfl

theorem leafAtom_mem_atomSet {T : SimpleGraph I} {γ : I → I → Finset U} {ℓ : I}
    (hdeg : (T.neighborSet ℓ).ncard = 1) : leafAtom T γ ℓ ∈ atomSet T γ := ⟨ℓ, hdeg, rfl⟩

theorem mem_atomSet_iff_mem_leaves [Fintype I] {T : SimpleGraph I} [DecidableRel T.Adj]
    {γ : I → I → Finset U} {X : Finset U} :
    X ∈ atomSet T γ ↔ ∃ ℓ ∈ T.leaves, leafAtom T γ ℓ = X := by
  simp only [mem_atomSet_iff, mem_leaves_iff_ncard_eq_one]

/-- A map `γ : I → I → Finset U` is *exact at* `s : I` if its values on distinct neighbors of `s`
are pairwise disjoint. -/
def IsExactAt (T : SimpleGraph I) (γ : I → I → Finset U) (s : I) : Prop :=
  ∀ ⦃u₁ u₂ : I⦄, T.Adj s u₁ → T.Adj s u₂ → u₁ ≠ u₂ → Disjoint (γ s u₁) (γ s u₂)

theorem isExactAt_def (T : SimpleGraph I) (γ : I → I → Finset U) (s : I) :
    IsExactAt T γ s =
      (∀ ⦃u₁ u₂ : I⦄, T.Adj s u₁ → T.Adj s u₂ → u₁ ≠ u₂ → Disjoint (γ s u₁) (γ s u₂)) :=
  propext Iff.rfl

@[grind =] theorem isExactAt_iff {T : SimpleGraph I} {γ : I → I → Finset U} {s : I} :
    IsExactAt T γ s ↔
      ∀ ⦃u₁ u₂ : I⦄, T.Adj s u₁ → T.Adj s u₂ → u₁ ≠ u₂ → Disjoint (γ s u₁) (γ s u₂) := Iff.rfl

theorem IsExactAt.disjoint {T : SimpleGraph I} {γ : I → I → Finset U} {s : I}
    (h : IsExactAt T γ s) {u₁ u₂ : I} (h1 : T.Adj s u₁) (h2 : T.Adj s u₂) (hne : u₁ ≠ u₂) :
    Disjoint (γ s u₁) (γ s u₂) := h h1 h2 hne

/-- A *decomposition* of `U` is a pre-decomposition that is exact at every internal vertex. -/
def IsDecomposition [Fintype U] [DecidableEq U]
    (T : SimpleGraph I) (γ : I → I → Finset U) : Prop :=
  IsPreDecomposition T γ ∧ ∀ s : I, (T.neighborSet s).ncard = 3 → IsExactAt T γ s

theorem isDecomposition_def [Fintype U] [DecidableEq U]
    (T : SimpleGraph I) (γ : I → I → Finset U) :
    IsDecomposition T γ =
      (IsPreDecomposition T γ ∧ ∀ s : I, (T.neighborSet s).ncard = 3 → IsExactAt T γ s) :=
  propext Iff.rfl

@[grind =] theorem isDecomposition_iff [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} :
    IsDecomposition T γ ↔
      IsPreDecomposition T γ ∧ ∀ s : I, (T.neighborSet s).ncard = 3 → IsExactAt T γ s := Iff.rfl

theorem IsDecomposition.isPreDecomposition [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsDecomposition T γ) : IsPreDecomposition T γ := h.1

theorem IsDecomposition.isTernaryTree [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsDecomposition T γ) : T.IsTernaryTree := h.1.1

theorem IsDecomposition.compl_adj [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsDecomposition T γ) {s t : I} (hadj : T.Adj s t) :
    γ t s = (γ s t)ᶜ := h.1.2.1 hadj

theorem IsDecomposition.isExactAt [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsDecomposition T γ) {s : I}
    (hs : (T.neighborSet s).ncard = 3) : IsExactAt T γ s := h.2 s hs

/-- `(T, γ)` is *complete* if every leaf atom has cardinality `1`. -/
def IsComplete (T : SimpleGraph I) (γ : I → I → Finset U) : Prop :=
  ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → (leafAtom T γ ℓ).card = 1

theorem isComplete_def (T : SimpleGraph I) (γ : I → I → Finset U) :
    IsComplete T γ = (∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → (leafAtom T γ ℓ).card = 1) :=
  propext Iff.rfl

@[grind =] theorem isComplete_iff {T : SimpleGraph I} {γ : I → I → Finset U} :
    IsComplete T γ ↔ ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → (leafAtom T γ ℓ).card = 1 := Iff.rfl

theorem IsComplete.card_leafAtom_eq_one {T : SimpleGraph I} {γ : I → I → Finset U}
    (h : IsComplete T γ) {ℓ : I} (hℓ : (T.neighborSet ℓ).ncard = 1) :
    (leafAtom T γ ℓ).card = 1 := h ℓ hℓ

/-- A *branch decomposition* of `U` is a complete decomposition. -/
def IsBranchDecomposition [Fintype U] [DecidableEq U]
    (T : SimpleGraph I) (γ : I → I → Finset U) : Prop :=
  IsDecomposition T γ ∧ IsComplete T γ

theorem isBranchDecomposition_def [Fintype U] [DecidableEq U]
    (T : SimpleGraph I) (γ : I → I → Finset U) :
    IsBranchDecomposition T γ = (IsDecomposition T γ ∧ IsComplete T γ) := propext Iff.rfl

@[grind =] theorem isBranchDecomposition_iff [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} :
    IsBranchDecomposition T γ ↔ IsDecomposition T γ ∧ IsComplete T γ := Iff.rfl

theorem IsBranchDecomposition.isDecomposition [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsBranchDecomposition T γ) : IsDecomposition T γ := h.1

theorem IsBranchDecomposition.isComplete [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsBranchDecomposition T γ) : IsComplete T γ := h.2

theorem IsBranchDecomposition.isTernaryTree [Fintype U] [DecidableEq U] {T : SimpleGraph I}
    {γ : I → I → Finset U} (h : IsBranchDecomposition T γ) : T.IsTernaryTree := h.1.1.1

/-- `(T, γ)` is *over* a set family `𝒜` if every leaf atom of `(T, γ)` belongs to `𝒜`. -/
def IsOver (T : SimpleGraph I) (γ : I → I → Finset U) (𝒜 : Set (Finset U)) : Prop :=
  atomSet T γ ⊆ 𝒜

theorem isOver_def (T : SimpleGraph I) (γ : I → I → Finset U) (𝒜 : Set (Finset U)) :
    IsOver T γ 𝒜 = (atomSet T γ ⊆ 𝒜) := propext Iff.rfl

@[simp, grind =] theorem isOver_iff {T : SimpleGraph I} {γ : I → I → Finset U}
    {𝒜 : Set (Finset U)} :
    IsOver T γ 𝒜 ↔ ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ ℓ ∈ 𝒜 :=
  ⟨fun h ℓ hℓ ↦ h (leafAtom_mem_atomSet (ℓ := ℓ) hℓ), fun h _ ⟨ℓ, hℓ, hX⟩ ↦ hX ▸ h ℓ hℓ⟩

theorem IsOver.mono {T : SimpleGraph I} {γ : I → I → Finset U} {𝒜 ℬ : Set (Finset U)}
    (hsub : 𝒜 ⊆ ℬ) (h : IsOver T γ 𝒜) : IsOver T γ ℬ := h.trans hsub

theorem IsBranchDecomposition.isOver_singletons [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (h : IsBranchDecomposition T γ) :
    IsOver T γ {X : Finset U | ∃ x : U, X = {x}} :=
  isOver_iff.mpr fun ℓ hℓ ↦ Finset.card_eq_one.mp (h.isComplete ℓ hℓ)

/-- The *width* of `(T, γ)` relative to `κ : Finset U → ℝ`: the supremum of `κ (γ s t)` over all
oriented edges `(s, t)` with `T.Adj s t`. -/
noncomputable def decompWidth (κ : Finset U → ℝ)
    (T : SimpleGraph I) (γ : I → I → Finset U) : ℝ :=
  sSup {r : ℝ | ∃ s t : I, T.Adj s t ∧ κ (γ s t) = r}

theorem decompWidth_def (κ : Finset U → ℝ) (T : SimpleGraph I) (γ : I → I → Finset U) :
    decompWidth κ T γ = sSup {r : ℝ | ∃ s t : I, T.Adj s t ∧ κ (γ s t) = r} := Eq.symm rfl

private lemma finite_edgeValues [Finite I] (κ : Finset U → ℝ)
    (T : SimpleGraph I) (γ : I → I → Finset U) :
    {r : ℝ | ∃ s t : I, T.Adj s t ∧ κ (γ s t) = r}.Finite :=
  (Set.finite_range fun p : I × I ↦ κ (γ p.1 p.2)).subset fun _ ⟨s, t, _, hr⟩ ↦ ⟨(s, t), hr⟩

/-- On a finite index `I`, every edge weight `κ (γ s t)` is at most `decompWidth κ T γ`. -/
theorem apply_le_decompWidth [Finite I] {κ : Finset U → ℝ} {T : SimpleGraph I}
    {γ : I → I → Finset U} {s t : I} (hadj : T.Adj s t) :
    κ (γ s t) ≤ decompWidth κ T γ :=
  le_csSup (finite_edgeValues κ T γ).bddAbove ⟨s, t, hadj, rfl⟩

/-- On a finite index type `I` with at least one edge, `decompWidth κ T γ ≤ w` iff every oriented
edge `(s, t)` satisfies `κ (γ s t) ≤ w`. -/
theorem decompWidth_le_iff [Finite I] {κ : Finset U → ℝ} {T : SimpleGraph I}
    {γ : I → I → Finset U} (hne : ∃ s t : I, T.Adj s t) {w : ℝ} :
    decompWidth κ T γ ≤ w ↔ ∀ ⦃s t : I⦄, T.Adj s t → κ (γ s t) ≤ w := by
  refine ⟨fun hle s t hadj ↦ (apply_le_decompWidth hadj).trans hle, fun hle ↦ ?_⟩
  obtain ⟨s₀, t₀, hadj₀⟩ := hne
  exact csSup_le ⟨κ (γ s₀ t₀), s₀, t₀, hadj₀, rfl⟩ fun _ ⟨_, _, hadj, hr⟩ ↦ hr ▸ hle hadj

theorem apply_le_decompWidth_of_isTernaryTree {κ : Finset U → ℝ} {T : SimpleGraph I}
    {γ : I → I → Finset U} (hT : T.IsTernaryTree) {s t : I} (hadj : T.Adj s t) :
    κ (γ s t) ≤ decompWidth κ T γ := have := hT.finite; apply_le_decompWidth hadj

theorem decompWidth_le_iff_of_isTernaryTree {κ : Finset U → ℝ} {T : SimpleGraph I}
    {γ : I → I → Finset U} (hT : T.IsTernaryTree) {w : ℝ} :
    decompWidth κ T γ ≤ w ↔ ∀ ⦃s t : I⦄, T.Adj s t → κ (γ s t) ≤ w :=
  have := hT.finite; decompWidth_le_iff hT.exists_adj

/-- Every ternary tree decomposition attains its width at some oriented edge `(s, t)`. -/
theorem exists_adj_decompWidth_eq_of_isTernaryTree {κ : Finset U → ℝ} {T : SimpleGraph I}
    {γ : I → I → Finset U} (hT : T.IsTernaryTree) :
    ∃ s t : I, T.Adj s t ∧ κ (γ s t) = decompWidth κ T γ := by
  have : Finite I := hT.finite; obtain ⟨s₀, t₀, hadj₀⟩ := hT.exists_adj
  exact Set.Nonempty.csSup_mem (⟨κ (γ s₀ t₀), s₀, t₀, hadj₀, rfl⟩ :
    {r : ℝ | ∃ s t : I, T.Adj s t ∧ κ (γ s t) = r}.Nonempty) (finite_edgeValues κ T γ)

/-- When `κ` is symmetric under complementation, `decompWidth` equals the supremum of
`max (κ (γ s t)) (κ (γ t s))` over edges of a pre-decomposition. -/
theorem IsPreDecomposition.decompWidth_eq_of_symm [Fintype U] [DecidableEq U]
    {κ : Finset U → ℝ} (hκ : ∀ X : Finset U, κ Xᶜ = κ X)
    {T : SimpleGraph I} {γ : I → I → Finset U} (hP : IsPreDecomposition T γ) :
    decompWidth κ T γ =
      sSup {r : ℝ | ∃ s t : I, T.Adj s t ∧ max (κ (γ s t)) (κ (γ t s)) = r} := by
  have heq : {r : ℝ | ∃ s t : I, T.Adj s t ∧ κ (γ s t) = r} =
      {r : ℝ | ∃ s t : I, T.Adj s t ∧ max (κ (γ s t)) (κ (γ t s)) = r} := by
    ext r; constructor <;> rintro ⟨s, t, hadj, rfl⟩ <;>
      exact ⟨s, t, hadj, by rw [hP.compl_adj hadj, hκ, max_self]⟩
  rw [decompWidth_def, heq]

/-- The *branch-width* of `κ : Finset U → ℝ`: the infimum of `decompWidth κ T γ` in `WithTop ℝ`
over all branch decompositions `(T, γ)` on finite vertex types `Fin m` (evaluating to `⊤` when no
branch decomposition exists). -/
noncomputable def branchWidth [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) : WithTop ℝ :=
  sInf {w : WithTop ℝ | ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
    IsBranchDecomposition T γ ∧ (decompWidth κ T γ : WithTop ℝ) = w}

theorem branchWidth_def [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) :
    branchWidth κ =
      sInf {w : WithTop ℝ | ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
        IsBranchDecomposition T γ ∧ (decompWidth κ T γ : WithTop ℝ) = w} := Eq.symm rfl

end Definitions

/-! ### 2. Graph-Isomorphism Transport and Branch-Width Bounds -/

section IsoTransport

variable {U I J : Type*} {T₁ : SimpleGraph I} {T₂ : SimpleGraph J}

/-- Graph isomorphisms preserve `Connectivity.IsPreDecomposition`. -/
theorem Iso.isPreDecomposition_iff [Fintype U] [DecidableEq U]
    (e : T₁ ≃g T₂) (γ : I → I → Finset U) :
    IsPreDecomposition T₂ (fun x y ↦ γ (e.symm x) (e.symm y)) ↔ IsPreDecomposition T₁ γ := by
  simp only [Connectivity.isPreDecomposition_iff, e.isTernaryTree_iff]
  refine ⟨fun ⟨hT, hc, hv⟩ ↦ ⟨hT, fun s t h ↦ ?_, fun s hs u₁ u₂ u₃ h12 h13 h23 a1 a2 a3 ↦ ?_⟩,
    fun ⟨hT, hc, hv⟩ ↦ ⟨hT, fun s t h ↦ hc (e.symm.map_adj_iff.mpr h),
      fun s hs u₁ u₂ u₃ h12 h13 h23 a1 a2 a3 ↦ ?_⟩⟩
  · simpa [e.symm_apply_apply] using hc (e.map_adj_iff.mpr h)
  · simpa [e.symm_apply_apply] using hv (e s) (by rwa [e.ncard_neighborSet s]) (e u₁) (e u₂)
      (e u₃) (e.injective.ne h12) (e.injective.ne h13) (e.injective.ne h23)
      (e.map_adj_iff.mpr a1) (e.map_adj_iff.mpr a2) (e.map_adj_iff.mpr a3)
  · obtain ⟨s₀, rfl⟩ := e.surjective s; rw [e.ncard_neighborSet s₀] at hs
    simpa [e.symm_apply_apply] using hv s₀ hs (e.symm u₁) (e.symm u₂) (e.symm u₃)
      (e.symm.injective.ne h12) (e.symm.injective.ne h13) (e.symm.injective.ne h23)
      (by simpa using e.symm.map_adj_iff.mpr a1) (by simpa using e.symm.map_adj_iff.mpr a2)
      (by simpa using e.symm.map_adj_iff.mpr a3)

/-- Graph isomorphisms preserve leaf atoms. -/
theorem Iso.leafAtom_eq (e : T₁ ≃g T₂) (γ : I → I → Finset U) {ℓ : I}
    (hℓ : (T₁.neighborSet ℓ).ncard = 1) :
    leafAtom T₂ (fun x y ↦ γ (e.symm x) (e.symm y)) (e ℓ) = leafAtom T₁ γ ℓ := by
  obtain ⟨u, hu, hatom⟩ := exists_adj_leafAtom_eq (γ := γ) hℓ
  have hℓ₂ : (T₂.neighborSet (e ℓ)).ncard = 1 := by rwa [e.ncard_neighborSet ℓ]
  rw [leafAtom_eq_of_adj hℓ₂ (e.map_adj_iff.mpr hu), e.symm_apply_apply,
    e.symm_apply_apply, hatom]

/-- Graph isomorphisms preserve `Connectivity.atomSet`. -/
theorem Iso.atomSet_eq (e : T₁ ≃g T₂) (γ : I → I → Finset U) :
    atomSet T₂ (fun x y ↦ γ (e.symm x) (e.symm y)) = atomSet T₁ γ := by
  ext X; simp only [mem_atomSet_iff, e.surjective.exists, e.ncard_neighborSet]
  exact exists_congr fun ℓ ↦ and_congr_right fun hℓ ↦ by rw [Iso.leafAtom_eq e γ hℓ]

/-- Graph isomorphisms preserve `Connectivity.IsExactAt`. -/
theorem Iso.isExactAt_iff (e : T₁ ≃g T₂) (γ : I → I → Finset U) (s : I) :
    IsExactAt T₂ (fun x y ↦ γ (e.symm x) (e.symm y)) (e s) ↔ IsExactAt T₁ γ s := by
  simp only [Connectivity.isExactAt_iff]
  refine ⟨fun h u₁ u₂ a1 a2 hne ↦ ?_, fun h u₁ u₂ a1 a2 hne ↦ ?_⟩
  · simpa [e.symm_apply_apply] using h (e.map_adj_iff.mpr a1) (e.map_adj_iff.mpr a2)
      (e.injective.ne hne)
  · simpa [e.symm_apply_apply] using h (by simpa using e.symm.map_adj_iff.mpr a1)
      (by simpa using e.symm.map_adj_iff.mpr a2) (e.symm.injective.ne hne)

/-- Graph isomorphisms preserve `Connectivity.IsDecomposition`. -/
theorem Iso.isDecomposition_iff [Fintype U] [DecidableEq U]
    (e : T₁ ≃g T₂) (γ : I → I → Finset U) :
    IsDecomposition T₂ (fun x y ↦ γ (e.symm x) (e.symm y)) ↔ IsDecomposition T₁ γ := by
  simp only [Connectivity.isDecomposition_iff, Iso.isPreDecomposition_iff e γ,
    e.surjective.forall, e.ncard_neighborSet, Iso.isExactAt_iff e γ]

/-- Graph isomorphisms preserve `Connectivity.IsComplete`. -/
theorem Iso.isComplete_iff (e : T₁ ≃g T₂) (γ : I → I → Finset U) :
    IsComplete T₂ (fun x y ↦ γ (e.symm x) (e.symm y)) ↔ IsComplete T₁ γ := by
  simp only [Connectivity.isComplete_iff, e.surjective.forall, e.ncard_neighborSet]
  exact forall₂_congr fun ℓ hℓ ↦ by rw [Iso.leafAtom_eq e γ hℓ]

/-- Graph isomorphisms preserve `Connectivity.IsBranchDecomposition`. -/
theorem Iso.isBranchDecomposition_iff [Fintype U] [DecidableEq U]
    (e : T₁ ≃g T₂) (γ : I → I → Finset U) :
    IsBranchDecomposition T₂ (fun x y ↦ γ (e.symm x) (e.symm y)) ↔
      IsBranchDecomposition T₁ γ := by
  simp only [Connectivity.isBranchDecomposition_iff, Iso.isDecomposition_iff e γ,
    Iso.isComplete_iff e γ]

/-- Graph isomorphisms preserve `Connectivity.decompWidth`. -/
theorem Iso.decompWidth_eq (e : T₁ ≃g T₂) (κ : Finset U → ℝ) (γ : I → I → Finset U) :
    decompWidth κ T₂ (fun x y ↦ γ (e.symm x) (e.symm y)) = decompWidth κ T₁ γ := by
  rw [decompWidth_def, decompWidth_def]; congr 1; ext r; constructor
  · rintro ⟨s, t, hst, rfl⟩; exact ⟨e.symm s, e.symm t, e.symm.map_adj_iff.mpr hst, rfl⟩
  · rintro ⟨s, t, hst, rfl⟩; exact ⟨e s, e t, e.map_adj_iff.mpr hst, by simp⟩

/-- Any branch decomposition on an arbitrary index type `I` transfers along a graph isomorphism to
`Fin m` preserving exact decomposition width and leaf-atom set. -/
theorem IsBranchDecomposition.exists_fin_iso [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hB : IsBranchDecomposition T γ) :
    ∃ (m : ℕ) (T' : SimpleGraph (Fin m)) (γ' : Fin m → Fin m → Finset U) (e : T ≃g T'),
      IsBranchDecomposition T' γ' ∧ (∀ s t : I, γ' (e s) (e t) = γ s t) ∧
        atomSet T' γ' = atomSet T γ ∧
        ∀ κ : Finset U → ℝ, decompWidth κ T' γ' = decompWidth κ T γ := by
  classical
  have : Finite I := hB.isTernaryTree.finite; let _ : Fintype I := Fintype.ofFinite I
  let e : T ≃g T.map (Fintype.equivFin I).toEmbedding := Iso.map (Fintype.equivFin I) T
  refine ⟨Fintype.card I, T.map (Fintype.equivFin I).toEmbedding,
    fun x y ↦ γ (e.symm x) (e.symm y), e, (Iso.isBranchDecomposition_iff e γ).mpr hB,
    fun s t ↦ by simp, Iso.atomSet_eq e γ, fun κ ↦ Iso.decompWidth_eq e κ γ⟩

private lemma bddBelow_branchWidth_set [Fintype U] [DecidableEq U] (κ : Finset U → ℝ) :
    BddBelow {w : WithTop ℝ | ∃ (m : ℕ) (T : SimpleGraph (Fin m))
      (γ : Fin m → Fin m → Finset U),
      IsBranchDecomposition T γ ∧ (decompWidth κ T γ : WithTop ℝ) = w} := by
  obtain ⟨c, hc⟩ := (Set.finite_range κ).bddBelow; refine ⟨(c : WithTop ℝ), ?_⟩
  rintro _ ⟨m, T, γ, hB, rfl⟩; obtain ⟨s, t, hst⟩ := hB.isTernaryTree.exists_adj
  exact WithTop.coe_le_coe.mpr
    ((hc ⟨γ s t, rfl⟩).trans (apply_le_decompWidth_of_isTernaryTree hB.isTernaryTree hst))

/-- Any branch decomposition `(T, γ)` on an arbitrary index type `I` bounds `branchWidth κ`. -/
theorem branchWidth_le [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    {T : SimpleGraph I} {γ : I → I → Finset U} (hB : IsBranchDecomposition T γ) :
    branchWidth κ ≤ (decompWidth κ T γ : WithTop ℝ) := by
  obtain ⟨m, T', γ', _, hB', _, _, hwd⟩ := hB.exists_fin_iso
  rw [branchWidth_def, ← hwd κ]; exact csInf_le (bddBelow_branchWidth_set κ) ⟨m, T', γ', hB', rfl⟩

/-- Lower-bound introduction for `branchWidth κ`. -/
theorem le_branchWidth [Fintype U] [DecidableEq U] {κ : Finset U → ℝ} {w : WithTop ℝ}
    (hw : ∀ ⦃m : ℕ⦄ ⦃T : SimpleGraph (Fin m)⦄ ⦃γ : Fin m → Fin m → Finset U⦄,
      IsBranchDecomposition T γ → w ≤ (decompWidth κ T γ : WithTop ℝ)) :
    w ≤ branchWidth κ := by
  rw [branchWidth_def]
  rcases Set.eq_empty_or_nonempty {x : WithTop ℝ | ∃ (m : ℕ) (T : SimpleGraph (Fin m))
      (γ : Fin m → Fin m → Finset U),
      IsBranchDecomposition T γ ∧ (decompWidth κ T γ : WithTop ℝ) = x} with h | h
  · rw [h, WithTop.sInf_empty]; exact le_top
  · exact le_csInf h fun _ ⟨m, T, γ, hB, hr⟩ ↦ hr ▸ hw hB

/-- Lower-bound introduction for `branchWidth κ` over arbitrary index universes. -/
theorem le_branchWidth_of_forall [Fintype U] [DecidableEq U] {κ : Finset U → ℝ} {w : WithTop ℝ}
    (hw : ∀ ⦃I : Type*⦄ ⦃T : SimpleGraph I⦄ ⦃γ : I → I → Finset U⦄,
      IsBranchDecomposition T γ → w ≤ (decompWidth κ T γ : WithTop ℝ)) :
    w ≤ branchWidth κ :=
  le_branchWidth fun {m} T γ hB ↦ by
    let e : T ≃g T.map (Equiv.ulift.symm.toEmbedding) := Iso.map Equiv.ulift.symm T
    have hB' := (Iso.isBranchDecomposition_iff e γ).mpr hB
    rw [← Iso.decompWidth_eq e κ γ]; exact hw hB'

end IsoTransport

/-! ### 3. Leaf-Atom Side and Unique-Path Decomposition Formulas -/

section LeafAtomStructure

variable {U I : Type*}

private lemma mem_support_of_mem_edges_sym2 {V : Type*} {G : SimpleGraph V} {s t : V} :
    ∀ {a b : V} (p : G.Walk a b), s(s, t) ∈ p.edges → s ∈ p.support
  | _, _, .nil, h => by simp at h
  | _, _, .cons _ q, h => by
    rcases List.mem_cons.mp h with heq | hq
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ q.start_mem_support
    · exact List.mem_cons_of_mem _ (mem_support_of_mem_edges_sym2 q hq)

/-- Deleting an edge `s(s, t)` in a tree `T` leaves `v` reachable from `t` iff `v` lies in the
`t`-side split `hT.splitSide t s`. -/
theorem reachable_deleteEdges_iff_mem_splitSide {T : SimpleGraph I} (hT : T.IsTree)
    {s t v : I} (hadj : T.Adj s t) :
    (T.deleteEdges {s(s, t)}).Reachable t v ↔ v ∈ hT.splitSide t s := by
  constructor
  · rintro ⟨p⟩; by_contra hv
    have hmem : v ∈ hT.splitSide s t := by rwa [← hT.compl_splitSide hadj.symm]
    have aux : ∀ {a b : I} (q : (T.deleteEdges {s(s, t)}).Walk a b),
        a ∈ hT.splitSide t s → b ∈ hT.splitSide s t → False := by
      intro a b q; induction q with
      | nil => exact fun ha hb ↦ Set.disjoint_left.mp (hT.disjoint_splitSide hadj.symm) ha hb
      | @cons a x b hax q ih =>
        intro ha hb; obtain ⟨hadj_ax, hne⟩ := deleteEdges_adj.mp hax
        by_cases hx : x ∈ hT.splitSide t s
        · exact ih hx hb
        · have hx' : x ∈ hT.splitSide s t := by rwa [← hT.compl_splitSide hadj.symm]
          obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj.symm hadj_ax ha hx'
          exact hne (by simp [Sym2.eq_swap])
    exact aux p (hT.self_mem_splitSide t s) hmem
  · intro hv; refine reachable_deleteEdges_iff_exists_walk.mpr ⟨hT.uniquePath t v, fun he ↦ ?_⟩
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support (mem_support_of_mem_edges_sym2 _ he)
    have h3 : T.dist v t < T.dist v s := (hT.mem_splitSide_iff_dist_lt hadj.symm).mp hv
    have h4 : T.dist t s = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    rw [T.dist_comm (u := t) (v := v), T.dist_comm (u := s) (v := v)] at h2; omega

/-- In a tree `T`, any `v ≠ s` lies on the split side of `s` directed toward
`(hT.uniquePath s v).snd`. -/
theorem mem_splitSide_uniquePath_snd {T : SimpleGraph I} (hT : T.IsTree) {s v : I}
    (hne : s ≠ v) : v ∈ hT.splitSide (hT.uniquePath s v).snd s := by
  let p := hT.uniquePath s v; have hp : ¬p.Nil := Walk.not_nil_of_ne hne
  have hadj : T.Adj s p.snd := p.adj_snd hp
  have hle : T.dist p.snd v ≤ p.tail.length := dist_le p.tail
  have hlen_p : p.length = T.dist s v := hT.uniquePath_length_eq_dist s v
  have hlen_tail : p.tail.length + 1 = p.length := congrArg Walk.length (Walk.cons_tail_eq p hp)
  have hpos : 0 < T.dist s v := hT.connected.pos_dist_of_ne hne
  rw [hT.mem_splitSide_iff_dist_lt hadj.symm, T.dist_comm (u := v), T.dist_comm (u := v)]; omega

/-- The split side of a leaf `t` away from its neighbor `s` is the singleton `{t}`. -/
theorem mem_splitSide_of_leaf {T : SimpleGraph I} (hT : T.IsTree) {s t v : I}
    (hadj : T.Adj s t) (ht : (T.neighborSet t).ncard = 1) :
    v ∈ hT.splitSide t s ↔ v = t := by
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ hT.self_mem_splitSide t s⟩; by_contra hne
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp ht
  have hsa : s = a := by
    have : s ∈ T.neighborSet t := hadj.symm; rwa [ha, Set.mem_singleton_iff] at this
  have hsub := mem_splitSide_uniquePath_snd hT (Ne.symm hne)
  have hsnd : (hT.uniquePath t v).snd ∈ T.neighborSet t :=
    (hT.uniquePath t v).adj_snd (Walk.not_nil_of_ne (Ne.symm hne))
  rw [ha, Set.mem_singleton_iff, ← hsa] at hsnd; rw [hsnd] at hsub
  exact Set.disjoint_left.mp (hT.disjoint_splitSide hadj.symm) hv hsub

private lemma splitSide_subset_of_adj_ne {T : SimpleGraph I} (hT : T.IsTree) {s t u : I}
    (hst : T.Adj s t) (htu : T.Adj t u) (hus : u ≠ s) :
    hT.splitSide u t ⊆ hT.splitSide t s := by
  intro w hw; rw [← reachable_deleteEdges_iff_mem_splitSide hT hst]
  rw [← reachable_deleteEdges_iff_mem_splitSide hT htu] at hw; obtain ⟨p⟩ := hw
  have hadj_del : (T.deleteEdges {s(s, t)}).Adj t u := deleteEdges_adj.mpr ⟨htu, fun h ↦
    (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h)).elim
      (fun ⟨h1, _⟩ ↦ hst.ne h1.symm) (fun ⟨_, h2⟩ ↦ hus h2)⟩
  let pT : T.Walk u w := p.map (.ofLE (deleteEdges_le _))
  refine hadj_del.reachable.trans (reachable_deleteEdges_iff_exists_walk.mpr ⟨pT, fun he ↦ ?_⟩)
  have ht_supp : t ∈ pT.support := mem_support_of_mem_edges_sym2 pT (s := t) (t := s)
    (by rwa [Sym2.eq_swap])
  rw [Walk.support_map] at ht_supp; rcases List.mem_map.mp ht_supp with ⟨z, hz, hzt⟩
  rw [show z = t from hzt] at hz
  exact hT.notMem_splitSide_of_adj htu.symm ((reachable_deleteEdges_iff_mem_splitSide hT htu).mp
    (Walk.reachable_of_mem_support p.start_mem_support hz))

private lemma ncard_splitSide_lt [Finite I] {T : SimpleGraph I} (hT : T.IsTree)
    {s t u : I} (hst : T.Adj s t) (htu : T.Adj t u) (hus : u ≠ s) :
    (hT.splitSide u t).ncard < (hT.splitSide t s).ncard := by
  refine Set.ncard_lt_ncard ⟨splitSide_subset_of_adj_ne hT hst htu hus, fun heq ↦ ?_⟩
    (Set.toFinite _)
  exact hT.notMem_splitSide_of_adj htu.symm (heq (hT.self_mem_splitSide t s))

private lemma exists_two_other_adj {T : SimpleGraph I} (hT : T.IsTernaryTree) {s ℓ : I}
    (hs : (T.neighborSet s).ncard = 3) (hℓs : T.Adj s ℓ) :
    ∃ a b : I, a ≠ ℓ ∧ b ≠ ℓ ∧ a ≠ b ∧ T.Adj s a ∧ T.Adj s b ∧
      ∀ w : I, T.Adj s w → w = ℓ ∨ w = a ∨ w = b := by
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, ha1, ha2, ha3, hall⟩ := hT.exists_three_adj hs
  rcases hall ℓ hℓs with rfl | rfl | rfl
  · exact ⟨u₂, u₃, h12.symm, h13.symm, h23, ha2, ha3, hall⟩
  · exact ⟨u₁, u₃, h12, h23.symm, h13, ha1, ha3,
      fun w hw ↦ by rcases hall w hw with rfl | rfl | rfl <;> tauto⟩
  · exact ⟨u₁, u₂, h13, h23, h12, ha1, ha2,
      fun w hw ↦ by rcases hall w hw with rfl | rfl | rfl <;> tauto⟩

private lemma splitSide_internal_mem {T : SimpleGraph I} (hT : T.IsTree) {s t a b w : I}
    (hst : T.Adj s t) (hall : ∀ z : I, T.Adj t z → z = s ∨ z = a ∨ z = b)
    (hw : w ∈ hT.splitSide t s) (hne : w ≠ t) :
    w ∈ hT.splitSide a t ∨ w ∈ hT.splitSide b t := by
  have hsub := mem_splitSide_uniquePath_snd hT (Ne.symm hne)
  have hsnd := (hT.uniquePath t w).adj_snd (Walk.not_nil_of_ne (Ne.symm hne))
  rcases hall _ hsnd with hs_eq | ha_eq | hb_eq
  · exfalso; rw [hs_eq] at hsub
    exact Set.disjoint_left.mp (hT.disjoint_splitSide hst.symm) hw hsub
  · exact Or.inl (ha_eq ▸ hsub)
  · exact Or.inr (hb_eq ▸ hsub)

private lemma mem_iff_exists_leafAtom_splitSide [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hD : IsDecomposition T γ) :
    ∀ (n : ℕ) {s t : I}, T.Adj s t → (hD.isTernaryTree.isTree.splitSide t s).ncard ≤ n →
      ∀ x : U, x ∈ γ s t ↔ ∃ ℓ : I, (T.neighborSet ℓ).ncard = 1 ∧
        ℓ ∈ hD.isTernaryTree.isTree.splitSide t s ∧ x ∈ leafAtom T γ ℓ := by
  have : Finite I := hD.isTernaryTree.finite
  intro n; induction n with
  | zero =>
    intro s t _ hle _
    have hpos : 0 < (hD.isTernaryTree.isTree.splitSide t s).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨t, hD.isTernaryTree.isTree.self_mem_splitSide t s⟩
    omega
  | succ n ih =>
    intro s t hadj hle x; let hT := hD.isTernaryTree; let hTr := hT.isTree
    rcases hT.ncard_neighborSet t with ht1 | ht3
    · have hatom : leafAtom T γ t = γ s t := leafAtom_eq_of_adj ht1 hadj.symm
      exact ⟨fun hx ↦ ⟨t, ht1, hTr.self_mem_splitSide t s, hatom ▸ hx⟩, fun ⟨ℓ, _, hℓ, hx⟩ ↦ by
        rw [(mem_splitSide_of_leaf hTr hadj ht1).mp hℓ] at hx; rwa [← hatom]⟩
    · obtain ⟨a, b, has, hbs, hab, hta, htb, hall⟩ := exists_two_other_adj hT ht3 hadj.symm
      have hca := Nat.lt_succ_iff.mp ((ncard_splitSide_lt hTr hadj hta has).trans_le hle)
      have hcb := Nat.lt_succ_iff.mp ((ncard_splitSide_lt hTr hadj htb hbs).trans_le hle)
      have hsplit_γ : x ∈ γ s t ↔ x ∈ γ t a ∨ x ∈ γ t b := by
        have hcompl : γ t s = (γ s t)ᶜ := hD.compl_adj hadj
        have hcov := hD.isPreDecomposition.union_eq_univ ht3 has.symm hbs.symm hab
          hadj.symm hta htb
        have hex := hD.isExactAt ht3
        refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
        · have hnot : x ∉ γ t s := by rw [hcompl, Finset.mem_compl]; exact not_not.mpr hx
          rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x) with h1 | hb
          · rcases Finset.mem_union.mp h1 with hs_mem | ha
            · exact (hnot hs_mem).elim
            · exact Or.inl ha
          · exact Or.inr hb
        · have hnot : x ∉ γ t s := by
            rcases h with ha | hb
            · exact Finset.disjoint_left.mp (hex.disjoint hadj.symm hta has.symm).symm ha
            · exact Finset.disjoint_left.mp (hex.disjoint hadj.symm htb hbs.symm).symm hb
          rw [hcompl, Finset.mem_compl] at hnot; exact not_not.mp hnot
      rw [hsplit_γ, ih hta hca x, ih htb hcb x]
      refine ⟨?_, ?_⟩
      · rintro (⟨ℓ, hℓ, hℓa, hx⟩ | ⟨ℓ, hℓ, hℓb, hx⟩)
        · exact ⟨ℓ, hℓ, splitSide_subset_of_adj_ne hTr hadj hta has hℓa, hx⟩
        · exact ⟨ℓ, hℓ, splitSide_subset_of_adj_ne hTr hadj htb hbs hℓb, hx⟩
      · rintro ⟨ℓ, hℓ, hℓs, hx⟩; have hne : ℓ ≠ t := fun h ↦ by subst h; omega
        rcases splitSide_internal_mem hTr hadj hall hℓs hne with hℓa | hℓb
        · exact Or.inl ⟨ℓ, hℓ, hℓa, hx⟩
        · exact Or.inr ⟨ℓ, hℓ, hℓb, hx⟩

/-- For any edge `(s, t)` of a decomposition `(T, γ)`, `x ∈ γ s t` iff `x` belongs to
`leafAtom T γ ℓ` for some leaf `ℓ` on the `t`-side of `{s, t}`. -/
theorem IsDecomposition.mem_iff_exists_leafAtom_reachable [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hD : IsDecomposition T γ)
    {s t : I} (hadj : T.Adj s t) (x : U) :
    x ∈ γ s t ↔ ∃ ℓ : I, (T.neighborSet ℓ).ncard = 1 ∧
      (T.deleteEdges {s(s, t)}).Reachable t ℓ ∧ x ∈ leafAtom T γ ℓ := by
  have hmem := mem_iff_exists_leafAtom_splitSide hD
    (hD.isTernaryTree.isTree.splitSide t s).ncard hadj le_rfl x
  simpa only [reachable_deleteEdges_iff_mem_splitSide hD.isTernaryTree.isTree hadj] using hmem

/-- For any edge `(s, t)` of a decomposition `(T, γ)`, `γ s t` equals the union of
`leafAtom T γ ℓ` over all leaves `ℓ` on the `t`-side of `{s, t}`. -/
theorem IsDecomposition.eq_biUnion_leafAtom_side [Fintype U] [DecidableEq U] [Fintype I]
    {T : SimpleGraph I} [DecidableRel T.Adj] {γ : I → I → Finset U}
    (hD : IsDecomposition T γ) {s t : I} (hadj : T.Adj s t)
    [DecidablePred fun ℓ ↦ (T.deleteEdges {s(s, t)}).Reachable t ℓ] :
    γ s t =
      (T.leaves.filter fun ℓ ↦
        (T.deleteEdges {s(s, t)}).Reachable t ℓ).biUnion (leafAtom T γ) := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_leaves_iff_ncard_eq_one]
  rw [hD.mem_iff_exists_leafAtom_reachable hadj x]
  exact ⟨fun ⟨ℓ, hℓ, hr, hx⟩ ↦ ⟨ℓ, ⟨hℓ, hr⟩, hx⟩, fun ⟨ℓ, ⟨hℓ, hr⟩, hx⟩ ↦ ⟨ℓ, hℓ, hr, hx⟩⟩

/-- Distinct leaves of a decomposition have disjoint `leafAtom`s. -/
theorem IsDecomposition.disjoint_leafAtom_of_ne [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hD : IsDecomposition T γ)
    {ℓ₁ ℓ₂ : I} (h1 : (T.neighborSet ℓ₁).ncard = 1) (h2 : (T.neighborSet ℓ₂).ncard = 1)
    (hne : ℓ₁ ≠ ℓ₂) : Disjoint (leafAtom T γ ℓ₁) (leafAtom T γ ℓ₂) := by
  obtain ⟨u, hu, hatom1⟩ := exists_adj_leafAtom_eq (γ := γ) h1
  have hmem : ℓ₂ ∈ hD.isTernaryTree.isTree.splitSide u ℓ₁ := by
    rw [← hD.isTernaryTree.isTree.compl_splitSide hu, Set.mem_compl_iff,
      mem_splitSide_of_leaf hD.isTernaryTree.isTree hu.symm h1]
    exact hne.symm
  rw [Finset.disjoint_left]; intro x hx1 hx2
  have hx_edge : x ∈ γ ℓ₁ u := (hD.mem_iff_exists_leafAtom_reachable hu x).mpr
    ⟨ℓ₂, h2, (reachable_deleteEdges_iff_mem_splitSide hD.isTernaryTree.isTree hu).mpr hmem, hx2⟩
  rw [hatom1, hD.compl_adj hu, Finset.mem_compl] at hx1; exact hx1 hx_edge

/-- Distinct leaves of a decomposition have pairwise disjoint `leafAtom`s. -/
theorem IsDecomposition.pairwiseDisjoint_leafAtom [Fintype U] [DecidableEq U] [Fintype I]
    {T : SimpleGraph I} [DecidableRel T.Adj] {γ : I → I → Finset U}
    (hD : IsDecomposition T γ) :
    (T.leaves : Set I).PairwiseDisjoint (leafAtom T γ) := fun _ h1 _ h2 hne ↦
  hD.disjoint_leafAtom_of_ne (mem_leaves_iff_ncard_eq_one.mp h1)
    (mem_leaves_iff_ncard_eq_one.mp h2) hne

/-- Every element of `U` lies in `leafAtom T γ ℓ` for some leaf `ℓ` of a decomposition `(T, γ)`.
-/
theorem IsDecomposition.exists_leafAtom_mem [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hD : IsDecomposition T γ) (x : U) :
    ∃ ℓ : I, (T.neighborSet ℓ).ncard = 1 ∧ x ∈ leafAtom T γ ℓ := by
  obtain ⟨s, t, hst⟩ := hD.isTernaryTree.exists_adj
  by_cases hx : x ∈ γ s t
  · obtain ⟨ℓ, hℓ, _, hxm⟩ := (hD.mem_iff_exists_leafAtom_reachable hst x).mp hx
    exact ⟨ℓ, hℓ, hxm⟩
  · have hx' : x ∈ γ t s := by rw [hD.compl_adj hst, Finset.mem_compl]; exact hx
    obtain ⟨ℓ, hℓ, _, hxm⟩ := (hD.mem_iff_exists_leafAtom_reachable hst.symm x).mp hx'
    exact ⟨ℓ, hℓ, hxm⟩

/-- The union of `leafAtom T γ ℓ` over all leaves `ℓ` of a decomposition `(T, γ)` is
`Finset.univ`. -/
theorem IsDecomposition.biUnion_leafAtom_eq_univ [Fintype U] [DecidableEq U] [Fintype I]
    {T : SimpleGraph I} [DecidableRel T.Adj] {γ : I → I → Finset U}
    (hD : IsDecomposition T γ) :
    T.leaves.biUnion (leafAtom T γ) = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, mem_leaves_iff_ncard_eq_one, Finset.mem_univ, iff_true]
  exact hD.exists_leafAtom_mem x

/-- In a tree `T` with edge `T.Adj s t`, a vertex `ℓ` is reachable from `t` after deleting
`{s, t}` iff `s` does not lie on the unique path from `ℓ` to `t`. -/
theorem reachable_deleteEdges_iff_notMem_uniquePath_support {T : SimpleGraph I}
    (hT : T.IsTree) {s t : I} (hadj : T.Adj s t) (ℓ : I) :
    (T.deleteEdges {s(s, t)}).Reachable t ℓ ↔ s ∉ (hT.uniquePath ℓ t).support := by
  constructor
  · intro hreach hs
    rw [reachable_deleteEdges_iff_mem_splitSide hT hadj, hT.splitSide_def,
      hT.mem_sector_iff, hT.isAncestor_def] at hreach
    have hst : hT.uniquePath s t = Walk.cons hadj .nil :=
      (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons .nil (by simp [hadj.ne]))).symm
    have happ := hT.uniquePath_append_of_mem_support hreach
    rw [hst, Walk.cons_append, Walk.nil_append] at happ
    have hnodup := (hT.uniquePath_isPath s ℓ).support_nodup
    rw [← happ, Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.1 (by rwa [← hT.uniquePath_reverse ℓ t, Walk.support_reverse, List.mem_reverse])
  · intro hs
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨hT.uniquePath t ℓ, fun he ↦ hs ?_⟩
    have hs' : s ∈ (hT.uniquePath t ℓ).support := mem_support_of_mem_edges_sym2 _ he
    rwa [← hT.uniquePath_reverse ℓ t, Walk.support_reverse, List.mem_reverse] at hs'

/-- Unique-path leaf-atom representation of a decomposition edge: `γ s t` equals the union of
`leafAtom T γ ℓ` over all leaves `ℓ` whose unique path to `t` avoids `s`. -/
theorem IsDecomposition.eq_biUnion_leafAtom_uniquePath [Fintype U] [DecidableEq U] [Fintype I]
    [DecidableEq I] {T : SimpleGraph I} [DecidableRel T.Adj] {γ : I → I → Finset U}
    (hD : IsDecomposition T γ) {s t : I} (hadj : T.Adj s t) :
    γ s t =
      (T.leaves.filter fun ℓ ↦
        s ∉ (hD.isTernaryTree.isTree.uniquePath ℓ t).support).biUnion (leafAtom T γ) := by
  classical
  rw [hD.eq_biUnion_leafAtom_side hadj]; congr 1; ext ℓ
  simp only [Finset.mem_filter, and_congr_right_iff]
  exact fun _ ↦ reachable_deleteEdges_iff_notMem_uniquePath_support
    hD.isTernaryTree.isTree hadj ℓ

end LeafAtomStructure

end Connectivity
