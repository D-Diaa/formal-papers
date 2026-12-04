module

public import PaperLib.Combinatorics.SlidingPuzzle.Holonomy

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Odd-Cycle Holonomy on Complete Graphs and Component Bipartiteness Characterizations

This module develops the non-bipartite counterpart to
`PaperLib.Combinatorics.SlidingPuzzle.Holonomy`: triangle odd-holonomy on `completeGraph V`
(with universal reachability, single-component cardinality, and concrete `Fin 3` witnesses) and
odd-cycle lollipop walks characterizing `G.returnBlankSubgroup u₀ ≤ alternatingGroup V` via
bipartiteness of the connected component `{v : V | G.Reachable u₀ v}`:

1. **Triangle odd-holonomy and complete-graph universal reachability
   (`prop:sp_triangle_odd_holonomy`)**:
   For pairwise distinct `u₀, u₁, u₂ : V`, `SimpleGraph.completeGraphTriangleWalk` has length `3`
   and sliding permutation `Equiv.swap u₁ u₂` of sign `-1`; on any finite `V`,
   `(completeGraph V).returnBlankSubgroup u₀ = MulAction.stabilizer (Equiv.Perm V) u₀`
   (`SimpleGraph.returnBlankSubgroup_completeGraph_eq_stabilizer`), with carrier
   `{1, Equiv.swap u₁ u₂}` when `Fintype.card V = 3`, and every pair `C₁, C₂ : V ≃ T` is mutually
   reachable (`SimpleGraph.slidingReachable_completeGraph`), forming a single reachability component
   (`SimpleGraph.card_quotient_slidingSetoid_completeGraph`) of cardinality `(Fintype.card V)!`
   (`SimpleGraph.natCard_slidingReachable_completeGraph`).
2. **Odd-cycle lollipop walks and component-bipartiteness characterization
   (`thm:sp_nonbipartite_component_holonomy`)**:
   Concatenating `p : G.Walk u₀ v` with an odd closed walk `q : G.Walk v v` and `p.reverse` yields
   the closed lollipop walk `p.lollipop q : G.Walk u₀ u₀` of odd length `2 * p.length + q.length`
   and odd holonomy sign `-1`; on any finite simple graph `G`,
   `G.returnBlankSubgroup u₀ ≤ alternatingGroup V` holds if and only if
   `(G.induce {v : V | G.Reachable u₀ v}).IsBipartite`
   (`SimpleGraph.returnBlankSubgroup_le_alternatingGroup_iff_isBipartite_induce_reachable`),
   accompanied by a disconnected `Fin 4` component-separation witness.

## Main declarations

- `SimpleGraph.completeGraphTriangleWalk`, `SimpleGraph.length_completeGraphTriangleWalk`,
  `SimpleGraph.slidePerm_completeGraphTriangleWalk`,
  `SimpleGraph.sign_slidePerm_completeGraphTriangleWalk`,
  `SimpleGraph.swap_mem_returnBlankSubgroup_completeGraph`,
  `SimpleGraph.not_returnBlankSubgroup_completeGraph_le_alternatingGroup`,
  `SimpleGraph.not_returnBlankSubgroup_completeGraph_le_alternatingGroup_of_card`,
  `SimpleGraph.slidingReachable_completeGraph_swap_trans`,
  `SimpleGraph.slidingReachable_completeGraph_trans_swap`,
  `SimpleGraph.returnBlankSubgroup_completeGraph_eq_stabilizer`,
  `SimpleGraph.coe_returnBlankSubgroup_completeGraph_of_card_three`,
  `SimpleGraph.slidingReachable_completeGraph`,
  `SimpleGraph.card_quotient_slidingSetoid_completeGraph`,
  `SimpleGraph.natCard_slidingReachable_completeGraph`
- `SimpleGraph.completeGraphFin3TriangleWalk`,
  `SimpleGraph.not_returnBlankSubgroup_completeGraph_fin3_le_alternatingGroup`,
  `SimpleGraph.slidingReachable_one_swap_completeGraph_fin3`,
  `SimpleGraph.slidingReachable_completeGraph_fin3`
- `SimpleGraph.Walk.lollipop`, `SimpleGraph.Walk.length_lollipop`,
  `SimpleGraph.Walk.odd_length_lollipop_iff`, `SimpleGraph.Walk.slidePerm_lollipop`,
  `SimpleGraph.Walk.sign_slidePerm_lollipop_eq_neg_one_of_odd`,
  `SimpleGraph.not_returnBlankSubgroup_le_alternatingGroup_of_reachable_odd_walk`,
  `SimpleGraph.isBipartite_induce_reachable_iff_forall_even_length`,
  `SimpleGraph.not_isBipartite_induce_reachable_iff_exists_odd_length`,
  `SimpleGraph.returnBlankSubgroup_le_alternatingGroup_iff_isBipartite_induce_reachable`,
  `SimpleGraph.isolatedZero_triangleFin4_component_bipartite_separation`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Triangle odd-holonomy and universal reachability on complete graphs -/

section CompleteGraphTriangle

/-- The closed triangle walk `u₀ → u₁ → u₂ → u₀` of odd length `3` based at `u₀` in
`completeGraph V` for any three pairwise distinct vertices `u₀, u₁, u₂ : V`. -/
def completeGraphTriangleWalk {V : Type*} {u₀ u₁ u₂ : V}
    (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) : (completeGraph V).Walk u₀ u₀ :=
  Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₀ Walk.nil))

/-- Definitional expansion of `SimpleGraph.completeGraphTriangleWalk`. -/
theorem completeGraphTriangleWalk_def {V : Type*} {u₀ u₁ u₂ : V}
    (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) :
    completeGraphTriangleWalk h₀₁ h₁₂ h₂₀ =
      Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₀ Walk.nil)) := rfl

/-- `SimpleGraph.completeGraphTriangleWalk` has odd length `3`. -/
@[simp, grind =]
theorem length_completeGraphTriangleWalk {V : Type*} {u₀ u₁ u₂ : V}
    (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) :
    (completeGraphTriangleWalk h₀₁ h₁₂ h₂₀).length = 3 := rfl

/-- Sliding the blank around `completeGraphTriangleWalk` (`u₀ → u₁ → u₂ → u₀`) induces the single
transposition `Equiv.swap u₁ u₂` fixing `u₀` and all vertices outside `{u₁, u₂}`. -/
@[simp, grind =]
theorem slidePerm_completeGraphTriangleWalk {V : Type*} [DecidableEq V] {u₀ u₁ u₂ : V}
    (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) :
    (completeGraphTriangleWalk h₀₁ h₁₂ h₂₀).slidePerm = Equiv.swap u₁ u₂ := by
  ext x
  simp only [completeGraphTriangleWalk_def, Walk.slidePerm_cons, Walk.slidePerm_nil, mul_one,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  grind

/-- On a finite vertex type `V`, the holonomy permutation of `completeGraphTriangleWalk` has odd
sign `-1`. -/
theorem sign_slidePerm_completeGraphTriangleWalk {V : Type*} [Fintype V] [DecidableEq V]
    {u₀ u₁ u₂ : V} (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) :
    Equiv.Perm.sign (completeGraphTriangleWalk h₀₁ h₁₂ h₂₀).slidePerm = -1 := by
  rw [slidePerm_completeGraphTriangleWalk, Equiv.Perm.sign_swap h₁₂]

/-- For any pairwise distinct `u₀, u₁, u₂ : V`, the transposition `Equiv.swap u₁ u₂` belongs to
`(completeGraph V).returnBlankSubgroup u₀`. -/
theorem swap_mem_returnBlankSubgroup_completeGraph {V : Type*} [DecidableEq V] {u₀ u₁ u₂ : V}
    (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) :
    Equiv.swap u₁ u₂ ∈ (completeGraph V).returnBlankSubgroup u₀ :=
  slidePerm_completeGraphTriangleWalk h₀₁ h₁₂ h₂₀ ▸
    (completeGraphTriangleWalk h₀₁ h₁₂ h₂₀).slidePerm_mem_returnBlankSubgroup

/-- Whenever `V` is finite and contains three pairwise distinct vertices `u₀, u₁, u₂`, the
return-blank holonomy subgroup `(completeGraph V).returnBlankSubgroup u₀` is not contained in
`alternatingGroup V`. -/
theorem not_returnBlankSubgroup_completeGraph_le_alternatingGroup {V : Type*} [Fintype V]
    [DecidableEq V] {u₀ u₁ u₂ : V} (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) :
    ¬ (completeGraph V).returnBlankSubgroup u₀ ≤ alternatingGroup V := by
  intro hle
  have hmem := hle (swap_mem_returnBlankSubgroup_completeGraph h₀₁ h₁₂ h₂₀)
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap h₁₂] at hmem
  exact absurd hmem (by decide)

/-- Whenever `3 ≤ Fintype.card V`, the return-blank holonomy subgroup
`(completeGraph V).returnBlankSubgroup u₀` is not contained in `alternatingGroup V`. -/
theorem not_returnBlankSubgroup_completeGraph_le_alternatingGroup_of_card {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : 3 ≤ Fintype.card V) (u₀ : V) :
    ¬ (completeGraph V).returnBlankSubgroup u₀ ≤ alternatingGroup V := by
  have hlt : 1 < (Finset.univ.erase u₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, h₁₂⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_erase] at hu₁ hu₂
  exact not_returnBlankSubgroup_completeGraph_le_alternatingGroup hu₁.1.symm h₁₂ hu₂.1

/-- Transporting any configuration `C₁ : V ≃ T` along `completeGraphTriangleWalk` yields the
position-swapped configuration `(Equiv.swap u₁ u₂).trans C₁`. -/
@[simp, grind =]
theorem slideEquiv_completeGraphTriangleWalk_eq_swap_trans {V T : Type*} [DecidableEq V]
    {u₀ u₁ u₂ : V} (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) (C₁ : V ≃ T) :
    (completeGraphTriangleWalk h₀₁ h₁₂ h₂₀).slideEquiv C₁ = (Equiv.swap u₁ u₂).trans C₁ := by
  rw [Walk.slideEquiv_def, slidePerm_completeGraphTriangleWalk]

/-- Transporting any configuration `C₁ : V ≃ T` along `completeGraphTriangleWalk` coincides with
the tile-swapped configuration `C₁.trans (Equiv.swap (C₁ u₁) (C₁ u₂))`. -/
theorem slideEquiv_completeGraphTriangleWalk_eq_trans_swap {V T : Type*} [DecidableEq V]
    [DecidableEq T] {u₀ u₁ u₂ : V} (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) (C₁ : V ≃ T) :
    (completeGraphTriangleWalk h₀₁ h₁₂ h₂₀).slideEquiv C₁ =
      C₁.trans (Equiv.swap (C₁ u₁) (C₁ u₂)) := by
  rw [slideEquiv_completeGraphTriangleWalk_eq_swap_trans]
  ext v
  simp only [Equiv.trans_apply, Equiv.swap_apply_def]
  by_cases hv₁ : v = u₁
  · subst hv₁; simp
  · by_cases hv₂ : v = u₂
    · subst hv₂; simp [hv₁]
    · simp [hv₁, hv₂]

/-- For any pairwise distinct `u₀, u₁, u₂ : V` and `C₁ : V ≃ T` with `C₁ u₀ = blank`, the
position-swapped configuration `(Equiv.swap u₁ u₂).trans C₁` is reachable from `C₁` on
`completeGraph V` (in three steps around `completeGraphTriangleWalk`). -/
theorem slidingReachable_completeGraph_swap_trans {V T : Type*} [DecidableEq V]
    {u₀ u₁ u₂ : V} (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) {blank : T}
    {C₁ : V ≃ T} (h₁ : C₁ u₀ = blank) :
    (completeGraph V).SlidingReachable blank C₁ ((Equiv.swap u₁ u₂).trans C₁) := by
  rw [← slideEquiv_completeGraphTriangleWalk_eq_swap_trans h₀₁ h₁₂ h₂₀ C₁]
  exact (completeGraphTriangleWalk h₀₁ h₁₂ h₂₀).slidingReachable_slideEquiv h₁

/-- Tile-swap form of `SimpleGraph.slidingReachable_completeGraph_swap_trans`: swapping the two
distinct non-blank tiles `C₁ u₁` and `C₁ u₂` is legally reachable on `completeGraph V`. -/
theorem slidingReachable_completeGraph_trans_swap {V T : Type*} [DecidableEq T]
    {u₀ u₁ u₂ : V} (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀) {blank : T}
    {C₁ : V ≃ T} (h₁ : C₁ u₀ = blank) :
    (completeGraph V).SlidingReachable blank C₁ (C₁.trans (Equiv.swap (C₁ u₁) (C₁ u₂))) := by
  classical
  rw [← slideEquiv_completeGraphTriangleWalk_eq_trans_swap h₀₁ h₁₂ h₂₀ C₁]
  exact (completeGraphTriangleWalk h₀₁ h₁₂ h₂₀).slidingReachable_slideEquiv h₁

/-- On any finite vertex type `V`, the return-blank holonomy subgroup of `completeGraph V` at `u₀`
equals the full point stabilizer `MulAction.stabilizer (Equiv.Perm V) u₀`. -/
theorem returnBlankSubgroup_completeGraph_eq_stabilizer {V : Type*} [Finite V] [DecidableEq V]
    (u₀ : V) :
    (completeGraph V).returnBlankSubgroup u₀ = MulAction.stabilizer (Equiv.Perm V) u₀ := by
  apply le_antisymm (returnBlankSubgroup_le_stabilizer _ u₀)
  intro σ hσ
  have hfix : σ u₀ = u₀ := MulAction.mem_stabilizer_iff.mp hσ
  have hpred : ∀ x : V, σ x ≠ u₀ ↔ x ≠ u₀ := fun x ↦
    not_congr ⟨fun h ↦ σ.injective (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩
  let τ : Equiv.Perm {v : V // v ≠ u₀} := σ.subtypePerm hpred
  have hsub : Equiv.Perm.ofSubtype τ = σ := by
    ext x
    by_cases hx : x ≠ u₀
    · lift x to {v : V // v ≠ u₀} using hx
      exact Equiv.Perm.ofSubtype_apply_coe τ x
    · push Not at hx
      rw [hx, Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp), hfix]
  let K : Subgroup (Equiv.Perm {v : V // v ≠ u₀}) :=
    ((completeGraph V).returnBlankSubgroup u₀).comap Equiv.Perm.ofSubtype
  have htop : K = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro _ ⟨x, y, hxy, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, Equiv.Perm.ofSubtype_swap_eq]
    exact swap_mem_returnBlankSubgroup_completeGraph x.2.symm (Subtype.coe_ne_coe.mpr hxy) y.2
  have hτK : τ ∈ K := htop ▸ Subgroup.mem_top τ
  exact hsub ▸ Subgroup.mem_comap.mp hτK

/-- On a `3`-element vertex type `V` (`Fintype.card V = 3`) with pairwise distinct vertices
`u₀, u₁, u₂ : V`, the carrier of `(completeGraph V).returnBlankSubgroup u₀` equals
`{1, Equiv.swap u₁ u₂}`. -/
theorem coe_returnBlankSubgroup_completeGraph_of_card_three {V : Type*} [Fintype V]
    [DecidableEq V] {u₀ u₁ u₂ : V} (h₀₁ : u₀ ≠ u₁) (h₁₂ : u₁ ≠ u₂) (h₂₀ : u₂ ≠ u₀)
    (hcard : Fintype.card V = 3) :
    ((completeGraph V).returnBlankSubgroup u₀ : Set (Equiv.Perm V)) = {1, Equiv.swap u₁ u₂} := by
  have huniv : ({u₀, u₁, u₂} : Finset V) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hnot₀ : u₀ ∉ ({u₁, u₂} : Finset V) := by simp [h₀₁, h₂₀.symm]
    have hnot₁ : u₁ ∉ ({u₂} : Finset V) := by simp [h₁₂]
    rw [Finset.card_insert_of_notMem hnot₀, Finset.card_insert_of_notMem hnot₁,
      Finset.card_singleton, hcard]
  have hcases : ∀ v : V, v = u₀ ∨ v = u₁ ∨ v = u₂ := by
    intro v
    have hv : v ∈ ({u₀, u₁, u₂} : Finset V) := huniv ▸ Finset.mem_univ v
    simpa using hv
  rw [returnBlankSubgroup_completeGraph_eq_stabilizer]
  ext σ
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · have hσ₁_ne₀ : σ u₁ ≠ u₀ := fun h ↦ h₀₁.symm (σ.injective (h.trans hfix.symm))
    have hσ₂_ne₀ : σ u₂ ≠ u₀ := fun h ↦ h₂₀ (σ.injective (h.trans hfix.symm))
    rcases hcases (σ u₁) with h | h | h
    · exact absurd h hσ₁_ne₀
    · left
      have hσ₂ : σ u₂ = u₂ := by
        rcases hcases (σ u₂) with h₂ | h₂ | h₂
        · exact absurd h₂ hσ₂_ne₀
        · exact absurd (σ.injective (h₂.trans h.symm)) h₁₂.symm
        · exact h₂
      ext v
      rcases hcases v with rfl | rfl | rfl <;> simp [hfix, h, hσ₂]
    · right
      have hσ₂ : σ u₂ = u₁ := by
        rcases hcases (σ u₂) with h₂ | h₂ | h₂
        · exact absurd h₂ hσ₂_ne₀
        · exact h₂
        · exact absurd (σ.injective (h₂.trans h.symm)) h₁₂.symm
      ext v
      rcases hcases v with rfl | rfl | rfl
      · simp [hfix, Equiv.swap_apply_of_ne_of_ne h₀₁ h₂₀.symm]
      · simp [h]
      · simp [hσ₂]
  · rintro (rfl | rfl)
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne h₀₁ h₂₀.symm

/-- Universal reachability on finite complete graphs: for any finite vertex type `V` and any pair
of configurations `C₁, C₂ : V ≃ T`, `C₂` is legally reachable from `C₁` on `completeGraph V`. -/
theorem slidingReachable_completeGraph {V T : Type*} [Finite V] {blank : T} (C₁ C₂ : V ≃ T) :
    (completeGraph V).SlidingReachable blank C₁ C₂ := by
  by_cases hne : Nonempty V
  · obtain ⟨u₀⟩ := hne
    classical
    have moveToBase : ∀ C : V ≃ T,
        ∃ D : V ≃ T, (completeGraph V).SlidingReachable blank C D ∧ D u₀ = blank := by
      intro C
      by_cases hu : C.symm blank = u₀
      · exact ⟨C, .refl C, (C.symm_apply_eq.mp hu).symm⟩
      · have hadj : (completeGraph V).Adj (C.symm blank) u₀ := hu
        let w : (completeGraph V).Walk (C.symm blank) u₀ := Walk.cons hadj Walk.nil
        exact ⟨w.slideEquiv C, w.slidingReachable_slideEquiv (C.apply_symm_apply blank),
          w.slideEquiv_blank_terminal (C.apply_symm_apply blank)⟩
    obtain ⟨D₁, hr₁, hD₁⟩ := moveToBase C₁
    obtain ⟨D₂, hr₂, hD₂⟩ := moveToBase C₂
    have hstab : D₂.trans D₁.symm ∈ MulAction.stabilizer (Equiv.Perm V) u₀ := by
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.trans_apply, hD₂]
      exact D₁.symm_apply_eq.mpr hD₁.symm
    rw [← returnBlankSubgroup_completeGraph_eq_stabilizer u₀] at hstab
    have hr₁₂ : (completeGraph V).SlidingReachable blank D₁ D₂ :=
      ((slidingReachable_and_eq_blank_iff_trans_symm_mem_returnBlankSubgroup hD₁).mpr hstab).1
    exact (hr₁.trans hr₁₂).trans hr₂.symm
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hne
    have hEq : C₁ = C₂ := Equiv.ext fun x ↦ hEmpty.elim x
    exact hEq ▸ .refl C₁

/-- On a finite vertex type `V`, whenever `V ≃ T` is nonempty, all configurations `V ≃ T` on
`completeGraph V` form a single sliding-reachability component (`Nat.card = 1`). -/
theorem card_quotient_slidingSetoid_completeGraph {V T : Type*} [Finite V] [Nonempty (V ≃ T)]
    (blank : T) :
    Nat.card (Quotient ((completeGraph V).slidingSetoid (T := T) blank)) = 1 := by
  have : Subsingleton (Quotient ((completeGraph V).slidingSetoid (T := T) blank)) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun C₁ C₂ ↦
      Quotient.sound (slidingReachable_completeGraph C₁ C₂)⟩
  have : Nonempty (Quotient ((completeGraph V).slidingSetoid (T := T) blank)) :=
    ⟨Quotient.mk _ (Classical.arbitrary (V ≃ T))⟩
  exact Nat.card_unique

/-- On a finite vertex type `V` with `[Fintype V]` and base configuration `C₀ : V ≃ T`, the single
reachability component `{C : V ≃ T // (completeGraph V).SlidingReachable blank C C₀}` has
cardinality `(Fintype.card V).factorial`. -/
theorem natCard_slidingReachable_completeGraph {V T : Type*} [Fintype V] {blank : T}
    (C₀ : V ≃ T) :
    Nat.card {C : V ≃ T // (completeGraph V).SlidingReachable blank C C₀} =
      (Fintype.card V).factorial := by
  classical
  have e₁ : {C : V ≃ T // (completeGraph V).SlidingReachable blank C C₀} ≃ (V ≃ T) :=
    Equiv.subtypeUnivEquiv fun C ↦ slidingReachable_completeGraph C C₀
  have e₂ : (V ≃ T) ≃ Equiv.Perm V :=
    ⟨fun C ↦ C.trans C₀.symm, fun σ ↦ σ.trans C₀,
      fun C ↦ by ext v; simp, fun σ ↦ by ext v; simp⟩
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card, Fintype.card_perm]

/-! ### Concrete `Fin 3` triangle specializations -/

/-- The closed triangle walk `0 → 1 → 2 → 0` of odd length `3` based at `0` in
`completeGraph (Fin 3)`. -/
def completeGraphFin3TriangleWalk : (completeGraph (Fin 3)).Walk 0 0 :=
  completeGraphTriangleWalk (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (2 : Fin 3) ≠ 0)

/-- Definitional expansion of `SimpleGraph.completeGraphFin3TriangleWalk`. -/
theorem completeGraphFin3TriangleWalk_def :
    completeGraphFin3TriangleWalk =
      Walk.cons (by decide : (completeGraph (Fin 3)).Adj 0 1)
        (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 1 2)
          (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 2 0) Walk.nil)) := rfl

/-- `completeGraphFin3TriangleWalk` has odd length `3`. -/
@[simp, grind =]
theorem length_completeGraphFin3TriangleWalk :
    completeGraphFin3TriangleWalk.length = 3 := rfl

/-- Sliding the blank around `completeGraphFin3TriangleWalk` (`0 → 1 → 2 → 0`) induces the odd
transposition `Equiv.swap 1 2` fixing `0`. -/
@[simp, grind =]
theorem slidePerm_completeGraphFin3TriangleWalk :
    completeGraphFin3TriangleWalk.slidePerm = Equiv.swap 1 2 :=
  slidePerm_completeGraphTriangleWalk (by decide) (by decide) (by decide)

/-- The holonomy permutation of `completeGraphFin3TriangleWalk` has odd sign `-1`. -/
theorem sign_slidePerm_completeGraphFin3TriangleWalk :
    Equiv.Perm.sign completeGraphFin3TriangleWalk.slidePerm = -1 :=
  sign_slidePerm_completeGraphTriangleWalk (by decide) (by decide) (by decide)

/-- The odd transposition `Equiv.swap 1 2` lies in `(completeGraph (Fin 3)).returnBlankSubgroup 0`.
-/
theorem swap_one_two_mem_returnBlankSubgroup_completeGraph_fin3 :
    Equiv.swap (1 : Fin 3) 2 ∈ (completeGraph (Fin 3)).returnBlankSubgroup 0 :=
  swap_mem_returnBlankSubgroup_completeGraph (by decide) (by decide) (by decide)

/-- On `completeGraph (Fin 3)`, the return-blank holonomy subgroup at `0` is the full stabilizer
`MulAction.stabilizer (Equiv.Perm (Fin 3)) 0`. -/
theorem returnBlankSubgroup_completeGraph_fin3_eq_stabilizer :
    (completeGraph (Fin 3)).returnBlankSubgroup 0 =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) :=
  returnBlankSubgroup_completeGraph_eq_stabilizer 0

/-- Sharpness witness for `SimpleGraph.IsBipartite.returnBlankSubgroup_le_alternatingGroup`: on the
non-bipartite graph `completeGraph (Fin 3)`, `returnBlankSubgroup 0` is not contained in
`alternatingGroup (Fin 3)`. -/
theorem not_returnBlankSubgroup_completeGraph_fin3_le_alternatingGroup :
    ¬ (completeGraph (Fin 3)).returnBlankSubgroup 0 ≤ alternatingGroup (Fin 3) :=
  not_returnBlankSubgroup_completeGraph_le_alternatingGroup (u₀ := (0 : Fin 3)) (u₁ := 1) (u₂ := 2)
    (by decide) (by decide) (by decide)

/-- Sharpness witness for `SimpleGraph.IsBipartite.not_slidingReachable_mul_swap`: on the
non-bipartite graph `completeGraph (Fin 3)` with blank tile `0`, the single non-blank swap
`Equiv.swap 1 2` is legally reachable from `1 : Equiv.Perm (Fin 3)`. -/
theorem slidingReachable_one_swap_completeGraph_fin3 :
    (completeGraph (Fin 3)).SlidingReachable 0 (1 : Equiv.Perm (Fin 3)) (Equiv.swap 1 2) :=
  slidingReachable_completeGraph 1 (Equiv.swap 1 2)

/-- Every pair of configurations `C₁, C₂ : Fin 3 ≃ T` on `completeGraph (Fin 3)` is mutually
reachable by legal sliding moves. -/
theorem slidingReachable_completeGraph_fin3 {T : Type*} {blank : T} (C₁ C₂ : Fin 3 ≃ T) :
    (completeGraph (Fin 3)).SlidingReachable blank C₁ C₂ :=
  slidingReachable_completeGraph C₁ C₂

end CompleteGraphTriangle

/-! ### Odd-cycle lollipop walks and component-bipartiteness holonomy characterization -/

section OddCycleLollipop

/-- The closed **lollipop walk** `(p.append q).append p.reverse : G.Walk u₀ u₀` based at `u₀`,
formed by traversing a stem `p : G.Walk u₀ v`, looping around `q : G.Walk v v`, and returning along
`p.reverse`. -/
def Walk.lollipop {V : Type*} {G : SimpleGraph V} {u₀ v : V}
    (p : G.Walk u₀ v) (q : G.Walk v v) : G.Walk u₀ u₀ :=
  (p.append q).append p.reverse

/-- Definitional expansion of `SimpleGraph.Walk.lollipop`. -/
theorem Walk.lollipop_def {V : Type*} {G : SimpleGraph V} {u₀ v : V}
    (p : G.Walk u₀ v) (q : G.Walk v v) :
    p.lollipop q = (p.append q).append p.reverse := rfl

/-- The length of `p.lollipop q` equals `2 * p.length + q.length`. -/
@[simp, grind =]
theorem Walk.length_lollipop {V : Type*} {G : SimpleGraph V} {u₀ v : V}
    (p : G.Walk u₀ v) (q : G.Walk v v) :
    (p.lollipop q).length = 2 * p.length + q.length := by
  rw [lollipop_def, length_append, length_append, length_reverse]
  omega

/-- The lollipop walk `p.lollipop q` has odd length if and only if `q` has odd length. -/
@[grind =]
theorem Walk.odd_length_lollipop_iff {V : Type*} {G : SimpleGraph V} {u₀ v : V}
    (p : G.Walk u₀ v) (q : G.Walk v v) :
    Odd (p.lollipop q).length ↔ Odd q.length := by
  rw [length_lollipop, Nat.odd_iff, Nat.odd_iff]
  omega

/-- The sliding permutation of `p.lollipop q` conjugates `q.slidePerm` by `p.slidePerm`. -/
@[simp, grind =]
theorem Walk.slidePerm_lollipop {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u₀ v : V}
    (p : G.Walk u₀ v) (q : G.Walk v v) :
    (p.lollipop q).slidePerm = p.slidePerm * q.slidePerm * p.slidePerm⁻¹ := by
  rw [lollipop_def, slidePerm_append, slidePerm_append, slidePerm_reverse]

/-- On a finite vertex type `V`, `(p.lollipop q).slidePerm` has the same permutation sign as
`q.slidePerm`, namely `(-1 : ℤˣ) ^ q.length`. -/
@[grind =]
theorem Walk.sign_slidePerm_lollipop {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u₀ v : V} (p : G.Walk u₀ v) (q : G.Walk v v) :
    Equiv.Perm.sign (p.lollipop q).slidePerm = (-1 : ℤˣ) ^ q.length := by
  rw [slidePerm_lollipop, map_mul, map_mul, Equiv.Perm.sign_inv, q.sign_slidePerm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p.slidePerm) with hp | hp <;> simp [hp]

/-- If `q : G.Walk v v` has odd length, then `(p.lollipop q).slidePerm ∈ G.returnBlankSubgroup u₀`
has odd sign `-1`. -/
theorem Walk.sign_slidePerm_lollipop_eq_neg_one_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u₀ v : V} (p : G.Walk u₀ v) {q : G.Walk v v} (hq : Odd q.length) :
    Equiv.Perm.sign (p.lollipop q).slidePerm = -1 := by
  rw [p.sign_slidePerm_lollipop, Odd.neg_one_pow hq]

/-- If the connected component of `u₀` in a finite simple graph `G` contains an odd closed walk
`q : G.Walk v v` at some `v` reachable from `u₀`, then `G.returnBlankSubgroup u₀` is not contained
in `alternatingGroup V`. -/
theorem not_returnBlankSubgroup_le_alternatingGroup_of_reachable_odd_walk {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {u₀ v : V} (hv : G.Reachable u₀ v)
    {q : G.Walk v v} (hq : Odd q.length) :
    ¬ G.returnBlankSubgroup u₀ ≤ alternatingGroup V := by
  obtain ⟨p⟩ := hv
  intro hle
  have hmem := hle (p.lollipop q).slidePerm_mem_returnBlankSubgroup
  rw [Equiv.Perm.mem_alternatingGroup, p.sign_slidePerm_lollipop_eq_neg_one_of_odd hq] at hmem
  exact absurd hmem (by decide)

private lemma reachable_of_mem_support {V : Type*} {G : SimpleGraph V} {u v x : V}
    (w : G.Walk u v) (hx : x ∈ w.support) : G.Reachable u x := by
  induction w with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ Reachable.refl _
  | cons hadj _ ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Reachable.refl _
    · exact hadj.reachable.trans (ih hx')

/-- **Component Bipartiteness vs. Even Closed-Walk Characterization**: for any simple graph `G` and
base vertex `u₀ : V`, the induced subgraph on `{v : V | G.Reachable u₀ v}` is bipartite if and only
if every closed walk based at any vertex `v` reachable from `u₀` has even length. -/
theorem isBipartite_induce_reachable_iff_forall_even_length {V : Type*} (G : SimpleGraph V)
    (u₀ : V) :
    (G.induce {v : V | G.Reachable u₀ v}).IsBipartite ↔
      ∀ (v : V), G.Reachable u₀ v → ∀ q : G.Walk v v, Even q.length := by
  constructor
  · intro hbip v hv q
    have hsupp : ∀ x ∈ q.support, x ∈ {w : V | G.Reachable u₀ w} :=
      fun x hx ↦ hv.trans (reachable_of_mem_support q hx)
    let qInd := q.induce {w : V | G.Reachable u₀ w} hsupp
    have hlen : qInd.length = q.length := by
      rw [← Walk.length_map (Embedding.induce _).toHom qInd]
      exact congrArg Walk.length (Walk.map_induce q hsupp)
    rw [← hlen]
    exact hbip.even_length_of_closed_walk qInd
  · intro heven
    let c : (G.induce {v : V | G.Reachable u₀ v}).Coloring (Fin 2) :=
      Coloring.mk (fun x ↦ ⟨x.2.some.length % 2, Nat.mod_lt _ (by decide)⟩) <| by
        intro x y hadj hcol
        have hmod : x.2.some.length % 2 = y.2.some.length % 2 := congrArg Fin.val hcol
        have hadjG : G.Adj x.1 y.1 := hadj
        let cyc : G.Walk u₀ u₀ :=
          (x.2.some.append (Walk.cons hadjG Walk.nil)).append y.2.some.reverse
        have hcyc_even : cyc.length % 2 = 0 :=
          Nat.even_iff.mp (heven u₀ (.refl u₀) cyc)
        have hcyc_len : cyc.length = x.2.some.length + 1 + y.2.some.length := by
          simp only [cyc, Walk.length_append, Walk.length_cons, Walk.length_nil,
            Walk.length_reverse]
        omega
    exact ⟨c⟩

/-- Contrapositive odd-walk form of
`SimpleGraph.isBipartite_induce_reachable_iff_forall_even_length`. -/
theorem not_isBipartite_induce_reachable_iff_exists_odd_length {V : Type*} (G : SimpleGraph V)
    (u₀ : V) :
    ¬ (G.induce {v : V | G.Reachable u₀ v}).IsBipartite ↔
      ∃ v : V, G.Reachable u₀ v ∧ ∃ q : G.Walk v v, Odd q.length := by
  rw [isBipartite_induce_reachable_iff_forall_even_length]
  push Not
  rfl

/-- **Component Bipartiteness Characterization of Alternating Return-Blank Holonomy**: on any
finite simple graph `G : SimpleGraph V` and vertex `u₀ : V`, `G.returnBlankSubgroup u₀ ≤
alternatingGroup V` holds if and only if `(G.induce {v : V | G.Reachable u₀ v}).IsBipartite`. -/
theorem returnBlankSubgroup_le_alternatingGroup_iff_isBipartite_induce_reachable {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u₀ : V} :
    G.returnBlankSubgroup u₀ ≤ alternatingGroup V ↔
      (G.induce {v : V | G.Reachable u₀ v}).IsBipartite := by
  refine ⟨fun hle ↦ ?_, fun hbip ↦ ?_⟩
  · by_contra hnot
    obtain ⟨v, hv, q, hq⟩ :=
      (not_isBipartite_induce_reachable_iff_exists_odd_length G u₀).mp hnot
    exact not_returnBlankSubgroup_le_alternatingGroup_of_reachable_odd_walk hv hq hle
  · rintro _ ⟨w, rfl⟩
    have hw_even : Even w.length :=
      (isBipartite_induce_reachable_iff_forall_even_length G u₀).mp hbip u₀ (.refl u₀) w
    rw [Equiv.Perm.mem_alternatingGroup, w.sign_slidePerm]
    exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mpr hw_even

/-- Disconnected separation witness on `Fin 4` (`0` isolated, `{1, 2, 3}` a triangle): `G` is not
globally bipartite, yet the component of `0` is bipartite so
`G.returnBlankSubgroup 0 ≤ alternatingGroup (Fin 4)`, while the component of `1` is non-bipartite
so `¬ G.returnBlankSubgroup 1 ≤ alternatingGroup (Fin 4)`. -/
theorem isolatedZero_triangleFin4_component_bipartite_separation :
    let G : SimpleGraph (Fin 4) :=
      SimpleGraph.fromEdgeSet {s((1 : Fin 4), 2), s(2, 3), s(3, 1)}
    ¬ G.IsBipartite ∧
      (G.induce {v : Fin 4 | G.Reachable 0 v}).IsBipartite ∧
      G.returnBlankSubgroup 0 ≤ alternatingGroup (Fin 4) ∧
      ¬ G.returnBlankSubgroup 1 ≤ alternatingGroup (Fin 4) := by
  intro G
  have hadj12 : G.Adj 1 2 := by simp [G, SimpleGraph.fromEdgeSet_adj]
  have hadj23 : G.Adj 2 3 := by simp [G, SimpleGraph.fromEdgeSet_adj]
  have hadj31 : G.Adj 3 1 := by simp [G, SimpleGraph.fromEdgeSet_adj]
  let tri : G.Walk 1 1 := Walk.cons hadj12 (Walk.cons hadj23 (Walk.cons hadj31 Walk.nil))
  have htri_odd : Odd tri.length := ⟨1, rfl⟩
  have hnot_alt1 : ¬ G.returnBlankSubgroup 1 ≤ alternatingGroup (Fin 4) :=
    not_returnBlankSubgroup_le_alternatingGroup_of_reachable_odd_walk (.refl 1) htri_odd
  have hnot_bipG : ¬ G.IsBipartite :=
    fun hbip ↦ hnot_alt1 hbip.returnBlankSubgroup_le_alternatingGroup
  have hdeg0 : G.neighborSet 0 = ∅ := by
    ext x
    simp [G, SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj]
  have hreach0 : ∀ v : Fin 4, G.Reachable 0 v → v = 0 := by
    intro v hv
    by_contra hne
    exact not_reachable_of_neighborSet_right_eq_empty hne hdeg0 hv.symm
  have hcomp0 : (G.induce {v : Fin 4 | G.Reachable 0 v}).IsBipartite := by
    refine ⟨Coloring.mk (fun _ ↦ 0) ?_⟩
    intro x y hadj
    have hx : x.1 = 0 := hreach0 x.1 x.2
    have hy : y.1 = 0 := hreach0 y.1 y.2
    exact absurd (Subtype.ext (hx.trans hy.symm)) hadj.ne
  exact ⟨hnot_bipG, hcomp0,
    returnBlankSubgroup_le_alternatingGroup_iff_isBipartite_induce_reachable.mpr hcomp0,
    hnot_alt1⟩

end OddCycleLollipop

end SimpleGraph
