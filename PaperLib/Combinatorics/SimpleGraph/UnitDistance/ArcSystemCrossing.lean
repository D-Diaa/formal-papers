module

public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card

import PaperLib.Topology.Path.Arc
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Crossing Bounds for Planar Arc Drawings and Multiplicity-Two Arc Systems

This module establishes two general combinatorial-topological bounds for finite systems of
continuous injective vertex-avoiding arcs in `ℂ`, without assuming that incident arcs are disjoint
or that arcs are straight segments or circular arcs:

1. **Greedy planarity reduction**: deleting one arc from each crossing pair of an arbitrary finite
   arc drawing `(ν, γ)` of a simple graph `H` yields a topologically planar spanning subgraph
   `H' ≤ H` with `|E(H)| ≤ |E(H')| + |C(H, ν, γ)|`. Combining this with Euler's planar edge bound
   gives `|E(H)| + 6 ≤ 3 |V| + |C(H, ν, γ)|` whenever `3 ≤ |V|`.
2. **Multiplicity-two planar arc averaging**: for any finite family of injective vertex-avoiding
   arcs `γ : ∀ a : A, Path (ν (u a)) (ν (v a))` between distinct vertices of a finite set `V` of
   size `v ≥ 3` in which every unordered vertex pair supports at most two arcs, averaging the
   simple-graph crossing bound over the finite Boolean cube `{0, 1}^U` yields the linear crossing
   inequality `2 |A| + 24 ≤ 12 v + X(A)`.

All results are proved purely under standard Lean axioms using `Nat` counting and Euler's planar
edge bound from `PaperLib.Combinatorics.StructuralDecomposition.EulerFormula`.

## Main definitions

* `PaperLib.SimpleGraph.arcCrossingPairs`: unordered pairs of distinct edges of a simple graph
  whose drawn open arc interiors intersect.

## Main results

* `PaperLib.SimpleGraph.exists_le_isTopologicallyPlanar_of_arcDrawing`: greedy planarity reduction
  extracting a topologically planar spanning subgraph `H' ≤ H` with
  `H.edgeSet.ncard ≤ H'.edgeSet.ncard + (arcCrossingPairs H ν γ).ncard`.
* `PaperLib.SimpleGraph.ncard_edgeSet_add_six_le_arcCrossingCount`: the Euler-based linear
  crossing bound `H.edgeSet.ncard + 6 ≤ 3 * Nat.card V + (arcCrossingPairs H ν γ).ncard` for
  `3 ≤ Nat.card V`.
* `PaperLib.SimpleGraph.two_mul_card_arcs_add_twentyFour_le`: the multiplicity-two planar arc
  crossing bound `2 * Fintype.card A + 24 ≤ 12 * Fintype.card V + X(A)` for `3 ≤ Fintype.card V`.

## References

* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*,
  Combin. Probab. Comput. **6** (1997), no. 3, 353–358.
* P. Ágoston and D. Pálvölgyi, *An improved constant factor for the unit distance problem*,
  Discrete Comput. Geom. **68** (2022), 277–295.
-/

public section

namespace PaperLib

namespace SimpleGraph

open Function Set

/-! ### 1. General arc drawings and greedy planarity reduction -/

/-- The set of unordered pairs of distinct edges of a simple graph `H` whose open arc interiors
`γ h '' Set.Ioo (0 : unitInterval) 1` intersect in `ℂ`. Pairs of edges sharing a vertex are
included whenever their open interiors meet. -/
def arcCrossingPairs {V : Type*} (H : _root_.SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)) : Set (Sym2 (Sym2 V)) :=
  {p | ∃ (u₁ v₁ u₂ v₂ : V) (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
    p = s(s(u₁, v₁), s(u₂, v₂)) ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
      ((γ h₁ '' Set.Ioo (0 : unitInterval) 1) ∩
        (γ h₂ '' Set.Ioo (0 : unitInterval) 1)).Nonempty}

/-- Characterization of membership in `arcCrossingPairs`. -/
theorem mem_arcCrossingPairs_iff {V : Type*} {H : _root_.SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} {p : Sym2 (Sym2 V)} :
    p ∈ arcCrossingPairs H ν γ ↔
      ∃ (u₁ v₁ u₂ v₂ : V) (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        p = s(s(u₁, v₁), s(u₂, v₂)) ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
          ((γ h₁ '' Set.Ioo (0 : unitInterval) 1) ∩
            (γ h₂ '' Set.Ioo (0 : unitInterval) 1)).Nonempty :=
  Iff.rfl

private theorem arcCrossingPairs_mono {V : Type*} {H₁ H₂ : _root_.SimpleGraph V}
    (hle : H₁ ≤ H₂) {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, H₂.Adj u v → _root_.Path (ν u) (ν v)} :
    arcCrossingPairs H₁ ν (fun _ _ h ↦ γ (hle h)) ⊆ arcCrossingPairs H₂ ν γ := by
  rintro p ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hinter⟩
  exact ⟨u₁, v₁, u₂, v₂, hle h₁, hle h₂, rfl, hne, hinter⟩

private theorem exists_le_isTopologicallyPlanar_aux {V : Type*} [Finite V] :
    ∀ (c : ℕ) {H : _root_.SimpleGraph V} {ν : V → ℂ}
      {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)},
      (arcCrossingPairs H ν γ).ncard = c →
      Injective ν →
      (∀ ⦃u v : V⦄ (h : H.Adj u v), Injective (γ h)) →
      (∀ ⦃u v : V⦄ (h : H.Adj u v), range (γ h.symm) = range (γ h)) →
      (∀ ⦃u v : V⦄ (h : H.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) →
      ∃ H' ≤ H, H'.IsTopologicallyPlanar ∧
        H.edgeSet.ncard ≤ H'.edgeSet.ncard + (arcCrossingPairs H ν γ).ncard := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro H ν γ hc hν hinj hsymm havoid
    by_cases hc0 : c = 0
    · refine ⟨H, le_rfl, ?_, Nat.le_add_right _ _⟩
      have hCempty : arcCrossingPairs H ν γ = ∅ := by
        have hfin : (arcCrossingPairs H ν γ).Finite := Set.toFinite _
        exact (Set.ncard_eq_zero (hs := hfin)).mp (hc.trans hc0)
      have hdraw : H.IsPlanarDrawing ν γ := by
        rw [_root_.SimpleGraph.isPlanarDrawing_iff]
        refine ⟨hν, hinj, hsymm, havoid, ?_⟩
        intro u₁ v₁ u₂ v₂ h₁ h₂ hne
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne_inter
        have hmem : s(s(u₁, v₁), s(u₂, v₂)) ∈ arcCrossingPairs H ν γ :=
          ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, Set.nonempty_iff_ne_empty.mpr hne_inter⟩
        rw [hCempty] at hmem
        exact hmem
      exact hdraw.isTopologicallyPlanar
    · have hCne : (arcCrossingPairs H ν γ).Nonempty := by
        have hpos : 0 < (arcCrossingPairs H ν γ).ncard := by omega
        exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
      obtain ⟨p, hp⟩ := hCne
      obtain ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hinter⟩ := hp
      let e₁ : Sym2 V := s(u₁, v₁)
      let H₁ : _root_.SimpleGraph V := H.deleteEdges {e₁}
      have hH₁_le : H₁ ≤ H := _root_.SimpleGraph.deleteEdges_le _
      let γ₁ : ∀ ⦃u v : V⦄, H₁.Adj u v → _root_.Path (ν u) (ν v) := fun _ _ h ↦ γ (hH₁_le h)
      have hsub : arcCrossingPairs H₁ ν γ₁ ⊆ arcCrossingPairs H ν γ :=
        arcCrossingPairs_mono hH₁_le
      have hnotMem : s(e₁, s(u₂, v₂)) ∉ arcCrossingPairs H₁ ν γ₁ := by
        rintro ⟨a₁, b₁, a₂, b₂, ha₁, ha₂, heq, _, _⟩
        have hmem_pair : e₁ ∈ s(s(a₁, b₁), s(a₂, b₂)) := by
          rw [← heq]
          exact Sym2.mem_mk_left e₁ s(u₂, v₂)
        have hnot : e₁ ∉ H₁.edgeSet := by
          rw [_root_.SimpleGraph.edgeSet_deleteEdges]
          simp
        rcases Sym2.mem_iff.mp hmem_pair with he₁ | he₁
        · exact hnot (he₁ ▸ ha₁)
        · exact hnot (he₁ ▸ ha₂)
      have hmem_orig : s(e₁, s(u₂, v₂)) ∈ arcCrossingPairs H ν γ :=
        ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hinter⟩
      have hlt : (arcCrossingPairs H₁ ν γ₁).ncard < c := by
        rw [← hc]
        exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun hEq ↦ hnotMem (hEq ▸ hmem_orig)⟩) (Set.toFinite _)
      have hrec := ih (arcCrossingPairs H₁ ν γ₁).ncard hlt rfl hν
        (fun _ _ h ↦ hinj (hH₁_le h))
        (fun _ _ h ↦ hsymm (hH₁_le h))
        (fun _ _ h w ↦ havoid (hH₁_le h) w)
      obtain ⟨H', hH'_le, hH'_planar, hH'_card⟩ := hrec
      refine ⟨H', hH'_le.trans hH₁_le, hH'_planar, ?_⟩
      have hedge : H.edgeSet.ncard = H₁.edgeSet.ncard + 1 := by
        have hdel : H₁.edgeSet = H.edgeSet \ {e₁} := _root_.SimpleGraph.edgeSet_deleteEdges {e₁}
        have he₁_mem : e₁ ∈ H.edgeSet := h₁
        rw [hdel, Set.ncard_sdiff_singleton_add_one he₁_mem (Set.toFinite _)]
      omega

/-- **Greedy Planarity Reduction for General Arc Drawings**: given a finite simple graph `H` drawn
in `ℂ` by injective, reversal-symmetric, vertex-avoiding paths `γ`, there exists a topologically
planar spanning subgraph `H' ≤ H` obtained by deleting at most `|C(H, ν, γ)|` edges. -/
theorem exists_le_isTopologicallyPlanar_of_arcDrawing {V : Type*} [Finite V]
    {H : _root_.SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hν : Injective ν)
    (hinj : ∀ ⦃u v : V⦄ (h : H.Adj u v), Injective (γ h))
    (hsymm : ∀ ⦃u v : V⦄ (h : H.Adj u v), range (γ h.symm) = range (γ h))
    (havoid : ∀ ⦃u v : V⦄ (h : H.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) :
    ∃ H' ≤ H, H'.IsTopologicallyPlanar ∧
      H.edgeSet.ncard ≤ H'.edgeSet.ncard + (arcCrossingPairs H ν γ).ncard :=
  exists_le_isTopologicallyPlanar_aux (arcCrossingPairs H ν γ).ncard rfl hν hinj hsymm havoid

/-- **Euler Linear Crossing Bound for General Arc Drawings**: any finite simple graph `H` on
`3 ≤ Nat.card V` vertices drawn in `ℂ` by injective, reversal-symmetric, vertex-avoiding paths `γ`
satisfies `|E(H)| + 6 ≤ 3 |V| + |C(H, ν, γ)|`. -/
theorem ncard_edgeSet_add_six_le_arcCrossingCount {V : Type*} [Finite V]
    {H : _root_.SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hν : Injective ν)
    (hinj : ∀ ⦃u v : V⦄ (h : H.Adj u v), Injective (γ h))
    (hsymm : ∀ ⦃u v : V⦄ (h : H.Adj u v), range (γ h.symm) = range (γ h))
    (havoid : ∀ ⦃u v : V⦄ (h : H.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1)
    (hV : 3 ≤ Nat.card V) :
    H.edgeSet.ncard + 6 ≤ 3 * Nat.card V + (arcCrossingPairs H ν γ).ncard := by
  obtain ⟨H', _, hH'_planar, hH'_card⟩ :=
    exists_le_isTopologicallyPlanar_of_arcDrawing hν hinj hsymm havoid
  have heuler : H'.edgeSet.ncard + 6 ≤ 3 * Nat.card V := hH'_planar.euler_edge_bounds.1 hV
  omega

/-! ### 2. Boolean-cube counting lemmas -/

private theorem two_mul_card_filter_coord_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (b : Bool) :
    2 * (Finset.univ.filter (fun ω : ι → Bool ↦ ω i = b)).card = Fintype.card (ι → Bool) := by
  let S := Finset.univ.filter (fun ω : ι → Bool ↦ ω i = b)
  let T := Finset.univ.filter (fun ω : ι → Bool ↦ ω i = !b)
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun ω _ ↦ Function.update ω i (!ω i)) ?_ ?_ ?_
    · intro ω hω
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      simp [hω]
    · intro ω₁ _ ω₂ _ hEq
      funext j
      by_cases hj : j = i
      · subst hj
        have h' := congrFun hEq j
        simp only [Function.update_self] at h'
        cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp_all
      · have h' := congrFun hEq j
        simpa [Function.update_of_ne hj] using h'
    · intro ω hω
      refine ⟨Function.update ω i (!ω i), ?_, ?_⟩
      · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        simp [hω]
      · funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro ω hS hT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
    rw [hS] at hT
    cases b <;> cases hT
  have hunion : S ∪ T = Finset.univ := by
    ext ω
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases h : ω i <;> cases b <;> simp
  have htot : S.card + T.card = Fintype.card (ι → Bool) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  change 2 * S.card = Fintype.card (ι → Bool)
  omega

private theorem card_filter_two_coords_eq_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (b₁ b₂ : Bool) :
    (Finset.univ.filter (fun ω : ι → Bool ↦ ω i = b₁ ∧ ω j = b₂)).card =
      (Finset.univ.filter (fun ω : ι → Bool ↦ ω i = !b₁ ∧ ω j = b₂)).card := by
  refine Finset.card_bij (fun ω _ ↦ Function.update ω i (!ω i)) ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact ⟨by simp [hω.1], by simp [Function.update_of_ne hij.symm, hω.2]⟩
  · intro ω₁ _ ω₂ _ hEq
    funext k
    by_cases hk : k = i
    · subst hk
      have h' := congrFun hEq k
      simp only [Function.update_self] at h'
      cases h1 : ω₁ k <;> cases h2 : ω₂ k <;> simp_all
    · have h' := congrFun hEq k
      simpa [Function.update_of_ne hk] using h'
  · intro ω hω
    refine ⟨Function.update ω i (!ω i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact ⟨by simp [hω.1], by simp [Function.update_of_ne hij.symm, hω.2]⟩
    · funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk]

private theorem four_mul_card_filter_two_coords_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (b₁ b₂ : Bool) :
    4 * (Finset.univ.filter (fun ω : ι → Bool ↦ ω i = b₁ ∧ ω j = b₂)).card =
      Fintype.card (ι → Bool) := by
  let S (c₁ c₂ : Bool) := Finset.univ.filter (fun ω : ι → Bool ↦ ω i = c₁ ∧ ω j = c₂)
  have h1 : (S b₁ b₂).card = (S (!b₁) b₂).card := card_filter_two_coords_eq_swap hij b₁ b₂
  have hunion_b₂ : S b₁ b₂ ∪ S (!b₁) b₂ = Finset.univ.filter (fun ω : ι → Bool ↦ ω j = b₂) := by
    ext ω
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hi : ω i = b₁
      · exact Or.inl ⟨hi, h⟩
      · refine Or.inr ⟨?_, h⟩
        cases h' : ω i <;> cases b₁ <;> simp_all
  have hdisj_b₂ : Disjoint (S b₁ b₂) (S (!b₁) b₂) := by
    rw [Finset.disjoint_left]
    intro ω hL hR
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hL hR
    rw [hL.1] at hR
    cases b₁ <;> exact Bool.noConfusion hR.1
  have hcard_j : (Finset.univ.filter (fun ω : ι → Bool ↦ ω j = b₂)).card =
      (S b₁ b₂).card + (S (!b₁) b₂).card := by
    rw [← hunion_b₂, Finset.card_union_of_disjoint hdisj_b₂]
  have htwo := two_mul_card_filter_coord_eq j b₂
  change 4 * (S b₁ b₂).card = Fintype.card (ι → Bool)
  omega

/-! ### 3. Multiplicity-two planar arc systems -/

private theorem exists_bit_assignment_of_mult_le_two {V A : Type*} [Finite A]
    (u v : A → V) (hmult : ∀ e : Sym2 V, ({a : A | s(u a, v a) = e}).ncard ≤ 2) :
    ∃ b : A → Bool, ∀ a₁ a₂ : A, a₁ ≠ a₂ → s(u a₁, v a₁) = s(u a₂, v a₂) → b a₁ ≠ b a₂ := by
  classical
  by_cases hA : Nonempty A
  · have hrep_exists : ∀ e : Sym2 V, ∃ a₀ : A, ∀ a₁ a₂ : A,
        s(u a₁, v a₁) = e → s(u a₂, v a₂) = e → a₁ ≠ a₂ → a₁ = a₀ ∨ a₂ = a₀ := by
      intro e
      by_cases hne : ({a : A | s(u a, v a) = e}).Nonempty
      · obtain ⟨a₀, ha₀⟩ := hne
        refine ⟨a₀, fun a₁ a₂ h₁ h₂ h12 ↦ ?_⟩
        by_contra hnor
        push Not at hnor
        have hsub : ({a₀, a₁, a₂} : Set A) ⊆ {a : A | s(u a, v a) = e} := by
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact ha₀
          · exact h₁
          · exact h₂
        have h3 : ({a₀, a₁, a₂} : Set A).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
          · exact h12
          · simp [Ne.symm hnor.1, Ne.symm hnor.2]
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hm := hmult e
        omega
      · obtain ⟨a₀⟩ := hA
        exact ⟨a₀, fun a₁ _ h₁ _ _ ↦ (hne ⟨a₁, h₁⟩).elim⟩
    choose rep hrep using hrep_exists
    refine ⟨fun a ↦ decide (a ≠ rep s(u a, v a)), fun a₁ a₂ h12 heq ↦ ?_⟩
    dsimp only
    have hor := hrep s(u a₁, v a₁) a₁ a₂ rfl heq.symm h12
    rcases hor with h₁ | h₂
    · rw [← heq, ← h₁]
      simp [h12.symm]
    · rw [← heq, ← h₂]
      simp [h12]
  · refine ⟨fun a ↦ (hA ⟨a⟩).elim, fun a₁ ↦ (hA ⟨a₁⟩).elim⟩

private noncomputable def orientArcPath {V : Type*} {ν : V → ℂ} {u v x y : V}
    (γ : _root_.Path (ν u) (ν v)) (hpair : s(u, v) = s(x, y)) : _root_.Path (ν x) (ν y) := by
  classical
  exact if h : x = u ∧ y = v then
    γ.cast (congrArg ν h.1) (congrArg ν h.2)
  else
    have hswap : x = v ∧ y = u := by
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (h ⟨rfl, rfl⟩).elim
      · exact ⟨rfl, rfl⟩
    γ.symm.cast (congrArg ν hswap.1) (congrArg ν hswap.2)

private theorem orientArcPath_injective {V : Type*} {ν : V → ℂ} {u v x y : V}
    {γ : _root_.Path (ν u) (ν v)} (hinj : Injective γ) (hpair : s(u, v) = s(x, y)) :
    Injective (orientArcPath γ hpair) := by
  classical
  unfold orientArcPath
  split_ifs with h
  · exact (Path.injective_cast_iff γ _ _).mpr hinj
  · exact (Path.injective_cast_iff γ.symm _ _).mpr ((Path.injective_symm_iff γ).mpr hinj)

private theorem orientArcPath_range {V : Type*} {ν : V → ℂ} {u v x y : V}
    (γ : _root_.Path (ν u) (ν v)) (hpair : s(u, v) = s(x, y)) :
    range (orientArcPath γ hpair) = range γ := by
  classical
  unfold orientArcPath
  split_ifs with h
  · ext z
    simp only [Set.mem_range, Path.cast_coe]
  · ext z
    simp only [Set.mem_range, Path.cast_coe, Path.symm_apply]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t, by simp⟩

private theorem orientArcPath_image_Ioo {V : Type*} {ν : V → ℂ} {u v x y : V}
    {γ : _root_.Path (ν u) (ν v)} (hinj : Injective γ) (hpair : s(u, v) = s(x, y)) :
    orientArcPath γ hpair '' Ioo (0 : unitInterval) 1 = γ '' Ioo (0 : unitInterval) 1 := by
  have h1 := orientArcPath_injective hinj hpair
  have h2 := orientArcPath_range γ hpair
  rw [← Path.range_sdiff_endpoints_eq_image_Ioo h1,
    ← Path.range_sdiff_endpoints_eq_image_Ioo hinj, h2]
  rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [Set.pair_comm]

/-- **Linear Crossing Bound for Multiplicity-2 Planar Arc Systems**: given a finite vertex set `V`
with `3 ≤ Fintype.card V`, an injective placement `ν : V → ℂ`, and a finite family `A` of
injective vertex-avoiding paths `γ a : Path (ν (u a)) (ν (v a))` between distinct vertices such
that every unordered vertex pair supports at most `2` arcs, the number of unordered pairs of
distinct arcs with intersecting open interiors satisfies
`2 * Fintype.card A + 24 ≤ 12 * Fintype.card V + X(A)`. -/
theorem two_mul_card_arcs_add_twentyFour_le
    {V : Type*} [Fintype V] {A : Type*} [Fintype A]
    (ν : V → ℂ) (hν : Injective ν)
    (u v : A → V) (huv : ∀ a, u a ≠ v a)
    (γ : ∀ a, _root_.Path (ν (u a)) (ν (v a)))
    (hinj : ∀ a, Injective (γ a))
    (havoid : ∀ a (w : V), ν w ∉ γ a '' Ioo (0 : unitInterval) 1)
    (hmult : ∀ e : Sym2 V, ({a : A | s(u a, v a) = e}).ncard ≤ 2)
    (hV : 3 ≤ Fintype.card V) :
    2 * Fintype.card A + 24 ≤
      12 * Fintype.card V +
        {p : Sym2 A | ∃ a₁ a₂ : A, p = s(a₁, a₂) ∧ a₁ ≠ a₂ ∧
          ((γ a₁ '' Ioo (0 : unitInterval) 1) ∩
            (γ a₂ '' Ioo (0 : unitInterval) 1)).Nonempty}.ncard := by
  classical
  -- Step 1: Assign distinct bits to parallel arcs sharing the same unordered endpoint pair.
  obtain ⟨b, hb⟩ := exists_bit_assignment_of_mult_le_two u v hmult
  let eOf : A → Sym2 V := fun a ↦ s(u a, v a)
  let U : Finset (Sym2 V) := Finset.univ.image eOf
  let ι := {e : Sym2 V // e ∈ U}
  let idx : A → ι := fun a ↦ ⟨eOf a, Finset.mem_image_of_mem eOf (Finset.mem_univ a)⟩
  let Ω := ι → Bool
  let selected (ω : Ω) (a : A) : Prop := ω (idx a) = b a
  have huniq : ∀ (ω : Ω) {a₁ a₂ : A},
      eOf a₁ = eOf a₂ → selected ω a₁ → selected ω a₂ → a₁ = a₂ := by
    intro ω a₁ a₂ he hs₁ hs₂
    by_contra hne
    have hidx : idx a₁ = idx a₂ := Subtype.ext he
    have hbne := hb a₁ a₂ hne he
    dsimp only [selected] at hs₁ hs₂
    rw [hidx] at hs₁
    exact hbne (hs₁.symm.trans hs₂)
  -- Step 2: For each ω ∈ Ω, build the simple graph H ω and its arc drawing γω ω.
  let H (ω : Ω) : _root_.SimpleGraph V :=
    { Adj := fun x y ↦ ∃ a : A, eOf a = s(x, y) ∧ selected ω a
      symm := ⟨by
        rintro x y ⟨a, ha, hs⟩
        exact ⟨a, by rw [ha, Sym2.eq_swap], hs⟩⟩
      loopless := ⟨by
        rintro x ⟨a, ha, _⟩
        have hx : u a = x ∧ v a = x := by
          rcases Sym2.eq_iff.mp ha with h | h <;> exact ⟨h.1, h.2⟩
        exact huv a (hx.1.trans hx.2.symm)⟩ }
  let arcOf (ω : Ω) {x y : V} (h : (H ω).Adj x y) : A := Classical.choose h
  have harcOf_spec (ω : Ω) {x y : V} (h : (H ω).Adj x y) :
      eOf (arcOf ω h) = s(x, y) ∧ selected ω (arcOf ω h) :=
    Classical.choose_spec h
  let γω (ω : Ω) : ∀ ⦃x y : V⦄, (H ω).Adj x y → _root_.Path (ν x) (ν y) :=
    fun _ _ h ↦ orientArcPath (γ (arcOf ω h)) (harcOf_spec ω h).1
  -- Step 3: Verify the four drawing hypotheses for every ω ∈ Ω and apply Euler's crossing bound.
  have hbound (ω : Ω) :
      (H ω).edgeSet.ncard + 6 ≤ 3 * Fintype.card V + (arcCrossingPairs (H ω) ν (γω ω)).ncard := by
    have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    rw [← hcardV]
    refine ncard_edgeSet_add_six_le_arcCrossingCount hν ?_ ?_ ?_ (hcardV.symm ▸ hV)
    · intro x y h
      exact orientArcPath_injective (hinj _) _
    · intro x y h
      have heq_arc : arcOf ω h.symm = arcOf ω h := by
        apply huniq ω _ (harcOf_spec ω h.symm).2 (harcOf_spec ω h).2
        rw [(harcOf_spec ω h.symm).1, (harcOf_spec ω h).1, Sym2.eq_swap]
      dsimp only [γω]
      rw [orientArcPath_range, orientArcPath_range, heq_arc]
    · intro x y h w
      dsimp only [γω]
      rw [orientArcPath_image_Ioo (hinj _)]
      exact havoid _ w
  -- Step 4: Sum over ω ∈ Ω.
  have hsum_raw :
      (∑ ω : Ω, (H ω).edgeSet.ncard) + 6 * Fintype.card Ω ≤
        3 * Fintype.card V * Fintype.card Ω +
          ∑ ω : Ω, (arcCrossingPairs (H ω) ν (γω ω)).ncard := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun ω _ ↦ hbound ω)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    rw [Nat.mul_comm (Fintype.card Ω) 6, Nat.mul_comm (Fintype.card Ω) (3 * Fintype.card V)] at h1
    exact h1
  -- Step 5: Compute 2 * ∑ ω, |(H ω).edgeSet| = |A| * |Ω|.
  have hedge_card (ω : Ω) :
      (H ω).edgeSet.ncard = (Finset.univ.filter (fun a : A ↦ selected ω a)).card := by
    rw [← Set.ncard_coe_finset]
    have hmem_edge : ∀ e ∈ (H ω).edgeSet, ∃ a : A, eOf a = e ∧ selected ω a := by
      intro e he
      induction e using Sym2.ind with
      | _ x y => exact he
    refine Set.ncard_congr (fun e he ↦ Classical.choose (hmem_edge e he)) ?_ ?_ ?_
    · intro e he
      have hspec := Classical.choose_spec (hmem_edge e he)
      simp [hspec.2]
    · intro e₁ e₂ h₁ h₂ hEq
      have hs₁ := Classical.choose_spec (hmem_edge e₁ h₁)
      have hs₂ := Classical.choose_spec (hmem_edge e₂ h₂)
      exact hs₁.1.symm.trans ((congrArg eOf hEq).trans hs₂.1)
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨eOf a, ?_, ?_⟩
      · change (H ω).Adj (u a) (v a)
        exact ⟨a, rfl, ha⟩
      · have hs := Classical.choose_spec (hmem_edge (eOf a) ⟨a, rfl, ha⟩)
        exact huniq ω hs.1 hs.2 ha
  have hedge_sum :
      2 * (∑ ω : Ω, (H ω).edgeSet.ncard) = Fintype.card A * Fintype.card Ω := by
    simp_rw [hedge_card]
    have hswap :
        ∑ ω : Ω, (Finset.univ.filter (fun a : A ↦ selected ω a)).card =
          ∑ a : A, (Finset.univ.filter (fun ω : Ω ↦ selected ω a)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ a : A,
        2 * (Finset.univ.filter (fun ω : Ω ↦ selected ω a)).card = Fintype.card Ω :=
      fun a ↦ two_mul_card_filter_coord_eq (idx a) (b a)
    simp_rw [hterm]
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Step 6: Bound 4 * ∑ ω, |arcCrossingPairs (H ω)| ≤ X(A) * |Ω|.
  let Xset : Set (Sym2 A) :=
    {p : Sym2 A | ∃ a₁ a₂ : A, p = s(a₁, a₂) ∧ a₁ ≠ a₂ ∧
      ((γ a₁ '' Ioo (0 : unitInterval) 1) ∩ (γ a₂ '' Ioo (0 : unitInterval) 1)).Nonempty}
  let Xfin : Finset (Sym2 A) := Finset.univ.filter (fun p : Sym2 A ↦ p ∈ Xset)
  have hXcard : Xset.ncard = Xfin.card := by
    have hcoe : (Xfin : Set (Sym2 A)) = Xset := by
      ext p
      simp [Xfin]
    rw [← hcoe, Set.ncard_coe_finset]
  let hit (ω : Ω) (p : Sym2 A) : Prop :=
    ∃ a₁ a₂ : A, p = s(a₁, a₂) ∧ eOf a₁ ≠ eOf a₂ ∧ selected ω a₁ ∧ selected ω a₂
  have hcross_le (ω : Ω) :
      (arcCrossingPairs (H ω) ν (γω ω)).ncard ≤ (Xfin.filter (fun p ↦ hit ω p)).card := by
    rw [← Set.ncard_coe_finset]
    have hex : ∀ p ∈ arcCrossingPairs (H ω) ν (γω ω),
        ∃ q : Sym2 A, q ∈ Xset ∧ hit ω q ∧
          ∃ a₁ a₂ : A, q = s(a₁, a₂) ∧ p = s(eOf a₁, eOf a₂) := by
      rintro p ⟨x₁, y₁, x₂, y₂, h₁, h₂, rfl, hne, hinter⟩
      let a₁ := arcOf ω h₁
      let a₂ := arcOf ω h₂
      have hs₁ := harcOf_spec ω h₁
      have hs₂ := harcOf_spec ω h₂
      have he_ne : eOf a₁ ≠ eOf a₂ := by
        rw [hs₁.1, hs₂.1]
        exact hne
      have ha_ne : a₁ ≠ a₂ := fun hEq ↦ he_ne (congrArg eOf hEq)
      have hinter' : ((γ a₁ '' Ioo (0 : unitInterval) 1) ∩
          (γ a₂ '' Ioo (0 : unitInterval) 1)).Nonempty := by
        dsimp only [γω] at hinter
        rw [orientArcPath_image_Ioo (hinj a₁), orientArcPath_image_Ioo (hinj a₂)] at hinter
        exact hinter
      refine ⟨s(a₁, a₂), ⟨a₁, a₂, rfl, ha_ne, hinter'⟩,
        ⟨a₁, a₂, rfl, he_ne, hs₁.2, hs₂.2⟩, a₁, a₂, rfl, ?_⟩
      rw [hs₁.1, hs₂.1]
    by_cases hCne : (arcCrossingPairs (H ω) ν (γω ω)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hCne
      let q₀ : Sym2 A := Classical.choose (hex p₀ hp₀)
      refine Set.ncard_le_ncard_of_injOn
        (fun p ↦ if hp : p ∈ arcCrossingPairs (H ω) ν (γω ω)
          then Classical.choose (hex p hp) else q₀)
        ?_ ?_ (Set.toFinite _)
      · intro p hp
        rw [dite_eq_left_of_eq_true (eq_true hp)]
        simp only [Finset.mem_coe, Finset.mem_filter, Xfin, Finset.mem_univ, true_and]
        have hspec := Classical.choose_spec (hex p hp)
        exact ⟨hspec.1, hspec.2.1⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        dsimp only at hEq
        rw [dite_eq_left_of_eq_true (eq_true hp₁), dite_eq_left_of_eq_true (eq_true hp₂)] at hEq
        obtain ⟨_, _, a₁, a₂, hq₁, hp₁_eq⟩ := Classical.choose_spec (hex p₁ hp₁)
        obtain ⟨_, _, b₁, b₂, hq₂, hp₂_eq⟩ := Classical.choose_spec (hex p₂ hp₂)
        have hs_eq : s(a₁, a₂) = s(b₁, b₂) := hq₁.symm.trans (hEq.trans hq₂)
        rw [hp₁_eq, hp₂_eq]
        rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hCne, Set.ncard_empty]
      exact Nat.zero_le _
  have hcross_sum :
      4 * (∑ ω : Ω, (arcCrossingPairs (H ω) ν (γω ω)).ncard) ≤ Xset.ncard * Fintype.card Ω := by
    have hle1 : ∑ ω : Ω, (arcCrossingPairs (H ω) ν (γω ω)).ncard ≤
        ∑ ω : Ω, (Xfin.filter (fun p ↦ hit ω p)).card :=
      Finset.sum_le_sum (fun ω _ ↦ hcross_le ω)
    have hswap :
        ∑ ω : Ω, (Xfin.filter (fun p ↦ hit ω p)).card =
          ∑ p ∈ Xfin, (Finset.univ.filter (fun ω : Ω ↦ hit ω p)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hterm : ∀ p ∈ Xfin,
        4 * (Finset.univ.filter (fun ω : Ω ↦ hit ω p)).card ≤ Fintype.card Ω := by
      intro p _
      induction p using Sym2.ind with
      | _ a₁ a₂ =>
        by_cases he : eOf a₁ = eOf a₂
        · have hempty : Finset.univ.filter (fun ω : Ω ↦ hit ω s(a₁, a₂)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            rintro ω _ ⟨c₁, c₂, hpair, hcne, _, _⟩
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcne he
            · exact hcne he.symm
          rw [hempty, Finset.card_empty, mul_zero]
          exact Nat.zero_le _
        · have hidx_ne : idx a₁ ≠ idx a₂ := fun hEq ↦ he (congrArg Subtype.val hEq)
          have hfilter_eq :
              Finset.univ.filter (fun ω : Ω ↦ hit ω s(a₁, a₂)) =
                Finset.univ.filter (fun ω : Ω ↦ ω (idx a₁) = b a₁ ∧ ω (idx a₂) = b a₂) := by
            ext ω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hit, selected]
            constructor
            · rintro ⟨c₁, c₂, hpair, _, hc₁, hc₂⟩
              rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hc₁, hc₂⟩
              · exact ⟨hc₂, hc₁⟩
            · rintro ⟨h1, h2⟩
              exact ⟨a₁, a₂, rfl, he, h1, h2⟩
          rw [hfilter_eq, four_mul_card_filter_two_coords_eq hidx_ne (b a₁) (b a₂)]
    calc
      4 * (∑ ω : Ω, (arcCrossingPairs (H ω) ν (γω ω)).ncard)
          ≤ 4 * (∑ ω : Ω, (Xfin.filter (fun p ↦ hit ω p)).card) := Nat.mul_le_mul_left 4 hle1
      _ = ∑ p ∈ Xfin, 4 * (Finset.univ.filter (fun ω : Ω ↦ hit ω p)).card := by
            rw [hswap, Finset.mul_sum]
      _ ≤ ∑ _p ∈ Xfin, Fintype.card Ω := Finset.sum_le_sum hterm
      _ = Xset.ncard * Fintype.card Ω := by
            rw [Finset.sum_const, smul_eq_mul, hXcard]
  -- Step 7: Combine and cancel |Ω| > 0.
  have hΩ_pos : 0 < Fintype.card Ω := by
    have : Nonempty Ω := ⟨fun _ ↦ false⟩
    exact Fintype.card_pos
  have hmul :
      (2 * Fintype.card A + 24) * Fintype.card Ω ≤
        (12 * Fintype.card V + Xset.ncard) * Fintype.card Ω := by
    have h4 :
        4 * (∑ ω : Ω, (H ω).edgeSet.ncard) + 24 * Fintype.card Ω ≤
          12 * Fintype.card V * Fintype.card Ω +
            4 * (∑ ω : Ω, (arcCrossingPairs (H ω) ν (γω ω)).ncard) := by
      have h4' := Nat.mul_le_mul_left 4 hsum_raw
      rw [Nat.mul_add, Nat.mul_add] at h4'
      have h24 : 4 * (6 * Fintype.card Ω) = 24 * Fintype.card Ω := by ring
      have h12 : 4 * (3 * Fintype.card V * Fintype.card Ω) =
          12 * Fintype.card V * Fintype.card Ω := by ring
      rw [h24, h12] at h4'
      exact h4'
    have h4edge : 4 * (∑ ω : Ω, (H ω).edgeSet.ncard) = 2 * Fintype.card A * Fintype.card Ω := by
      have h2 : 4 * (∑ ω : Ω, (H ω).edgeSet.ncard) = 2 * (2 * (∑ ω : Ω, (H ω).edgeSet.ncard)) :=
        by ring
      rw [h2, hedge_sum]
      ring
    calc
      (2 * Fintype.card A + 24) * Fintype.card Ω
          = 4 * (∑ ω : Ω, (H ω).edgeSet.ncard) + 24 * Fintype.card Ω := by
              rw [Nat.add_mul, h4edge]
      _ ≤ 12 * Fintype.card V * Fintype.card Ω +
            4 * (∑ ω : Ω, (arcCrossingPairs (H ω) ν (γω ω)).ncard) := h4
      _ ≤ 12 * Fintype.card V * Fintype.card Ω + Xset.ncard * Fintype.card Ω :=
            Nat.add_le_add_left hcross_sum _
      _ = (12 * Fintype.card V + Xset.ncard) * Fintype.card Ω := by
            rw [Nat.add_mul]
  exact Nat.le_of_mul_le_mul_right hmul hΩ_pos

end SimpleGraph

end PaperLib
