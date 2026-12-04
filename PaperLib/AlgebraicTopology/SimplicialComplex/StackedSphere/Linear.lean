module

public import PaperLib.AlgebraicTopology.SimplicialComplex.StackedSphere.DualTree
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Linear Stackings: Path Duality, Reversal, Slicing, and Boundary Splits

Characterization of linear stacking sequences via equality with `SimpleGraph.pathGraph m`,
reversal invariance, re-indexing of path-tree stacked balls and spheres into consecutive linear
stacking sequences, contiguous sub-interval slicing, boundary facet decomposition across splits,
and concrete eight-vertex linear versus branched $2$-sphere models.

## Main declarations

- **Path-graph duality & reversal**:
  `PreAbstractSimplicialComplex.IsLinearStackingSeq.seqDualGraph_eq_pathGraph`,
  `PreAbstractSimplicialComplex.isLinearStackingSeq_iff_seqDualGraph_eq_pathGraph`,
  `PreAbstractSimplicialComplex.IsLinearStackingSeq.rev`,
  `PreAbstractSimplicialComplex.isLinearStackingSeq_comp_rev_iff`.
- **Consecutive linear stacking sequences**:
  `PreAbstractSimplicialComplex.IsLinearStackingSeq.isLinearStackedBall`,
  `PreAbstractSimplicialComplex.IsLinearStackingSeq.isLinearStackedSphere`,
  `PreAbstractSimplicialComplex.isLinearStackedBall_iff_exists_linearStackingSeq`,
  `PreAbstractSimplicialComplex.isLinearStackedSphere_iff_exists_linearStackingSeq`.
- **Contiguous slicing & boundary split decomposition**:
  `PreAbstractSimplicialComplex.IsLinearStackingSeq.slice`,
  `PreAbstractSimplicialComplex.IsLinearStackingSeq.vertices_ofFacets_left_inter_right`,
  `PreAbstractSimplicialComplex.IsLinearStackingSeq.facets_pseudomanifoldBoundary_split`,
  `PreAbstractSimplicialComplex.IsLinearStackingSeq.pseudomanifoldBoundary_eq_sup_deleteFacets`.
- **Eight-vertex linear versus branched $2$-sphere witnesses**:
  `PreAbstractSimplicialComplex.slidingWindow8`,
  `PreAbstractSimplicialComplex.isLinearStackedSphere_slidingWindow8`,
  `PreAbstractSimplicialComplex.starBranched8`,
  `PreAbstractSimplicialComplex.isStackedSphere_starBranched8`,
  `PreAbstractSimplicialComplex.not_isLinearStackedSphere_starBranched8`,
  `PreAbstractSimplicialComplex.midpointReordered8_not_isLinearStackingSeq`.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

/-! ### 1. Path-Graph Duality, Reversal, and Consecutive Linear Stackings -/

section PathDualityAndReversal

variable {ι : Type*}

private lemma IsLinearStackingSeq.step_adj {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsLinearStackingSeq d σ) {i : ℕ} (hi : i + 1 < m) :
    ((σ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (σ ⟨i + 1, hi⟩ : Set ι)).Nonempty ∧
      ((σ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (σ ⟨i + 1, hi⟩ : Set ι)).ncard = d :=
  (isLinearStackingSeq_iff.mp hσ).2 i hi

/-- For `1 ≤ d`, a linear stacking sequence `σ : Fin m → Finset ι` has sequence dual graph
literally equal to `SimpleGraph.pathGraph m`. -/
theorem IsLinearStackingSeq.seqDualGraph_eq_pathGraph {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsLinearStackingSeq d σ) (hd : 1 ≤ d) :
    seqDualGraph d σ = SimpleGraph.pathGraph m := by
  ext i j
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · intro hadj
    rcases lt_trichotomy i j with hij | rfl | hji
    · left
      obtain ⟨p, ⟨-, -⟩, hp_uniq⟩ := hσ.isStackingSeq.existsUnique_parent_of_pos hd
        (Nat.zero_lt_of_lt hij)
      have hpred : (⟨j.1 - 1, by omega⟩ : Fin m) < j := Fin.lt_def.mpr (by dsimp; omega)
      have hpred_adj : (seqDualGraph d σ).Adj ⟨j.1 - 1, by omega⟩ j := by
        obtain ⟨hne, hnc⟩ := hσ.step_adj (i := j.1 - 1) (by omega)
        have hsucc : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        rw [hsucc] at hne hnc
        exact seqDualGraph_adj.mpr ⟨Fin.ne_of_lt hpred, hne, hnc⟩
      have hip : i = p := hp_uniq i ⟨hij, hadj⟩
      have hpp : (⟨j.1 - 1, by omega⟩ : Fin m) = p := hp_uniq _ ⟨hpred, hpred_adj⟩
      have hipred : i = ⟨j.1 - 1, by omega⟩ := hip.trans hpp.symm
      have hval := congrArg Fin.val hipred
      dsimp at hval
      omega
    · exact False.elim ((seqDualGraph d σ).loopless.irrefl i hadj)
    · right
      obtain ⟨p, ⟨-, -⟩, hp_uniq⟩ := hσ.isStackingSeq.existsUnique_parent_of_pos hd
        (Nat.zero_lt_of_lt hji)
      have hpred : (⟨i.1 - 1, by omega⟩ : Fin m) < i := Fin.lt_def.mpr (by dsimp; omega)
      have hpred_adj : (seqDualGraph d σ).Adj ⟨i.1 - 1, by omega⟩ i := by
        obtain ⟨hne, hnc⟩ := hσ.step_adj (i := i.1 - 1) (by omega)
        have hsucc : (⟨(i.1 - 1) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        rw [hsucc] at hne hnc
        exact seqDualGraph_adj.mpr ⟨Fin.ne_of_lt hpred, hne, hnc⟩
      have hjp : j = p := hp_uniq j ⟨hji, hadj.symm⟩
      have hpp : (⟨i.1 - 1, by omega⟩ : Fin m) = p := hp_uniq _ ⟨hpred, hpred_adj⟩
      have hjpred : j = ⟨i.1 - 1, by omega⟩ := hjp.trans hpp.symm
      have hval := congrArg Fin.val hjpred
      dsimp at hval
      omega
  · rintro (h | h)
    · obtain ⟨hne, hnc⟩ := hσ.step_adj (i := i.1) (h ▸ j.2)
      have hj_eq : (⟨i.1 + 1, h ▸ j.2⟩ : Fin m) = j := Fin.ext h
      rw [hj_eq] at hne hnc
      exact seqDualGraph_adj.mpr ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by omega)), hne, hnc⟩
    · obtain ⟨hne, hnc⟩ := hσ.step_adj (i := j.1) (h ▸ i.2)
      have hi_eq : (⟨j.1 + 1, h ▸ i.2⟩ : Fin m) = i := Fin.ext h
      rw [hi_eq] at hne hnc
      exact (seqDualGraph_adj.mpr ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega)), hne, hnc⟩).symm

/-- For `1 ≤ d` and a stacking sequence `σ : Fin m → Finset ι` of dimension `d`, `σ` is a
linear stacking sequence if and only if `seqDualGraph d σ = SimpleGraph.pathGraph m`. -/
theorem isLinearStackingSeq_iff_seqDualGraph_eq_pathGraph {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsStackingSeq d σ) (hd : 1 ≤ d) :
    IsLinearStackingSeq d σ ↔ seqDualGraph d σ = SimpleGraph.pathGraph m := by
  refine ⟨fun h ↦ h.seqDualGraph_eq_pathGraph hd, fun hG ↦ ?_⟩
  refine isLinearStackingSeq_iff.mpr ⟨hσ, fun i hi ↦ ?_⟩
  have hadj : (seqDualGraph d σ).Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ := by
    rw [hG, SimpleGraph.pathGraph_adj]
    left
    rfl
  exact ⟨(seqDualGraph_adj.mp hadj).2.1, (seqDualGraph_adj.mp hadj).2.2⟩

private def finRevPerm (m : ℕ) : Fin m ≃ Fin m where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- Reversal invariance: if `σ : Fin m → Finset ι` is a linear stacking sequence of dimension `d`,
then `σ ∘ Fin.rev` is also a linear stacking sequence of dimension `d`. -/
theorem IsLinearStackingSeq.rev {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsLinearStackingSeq d σ) :
    IsLinearStackingSeq d (σ ∘ Fin.rev) := by
  by_cases hd0 : d = 0
  · subst hd0
    obtain rfl := hσ.isStackingSeq.eq_one_of_zero
    rw [isLinearStackingSeq_iff, isStackingSeq_iff]
    refine ⟨⟨by omega, fun i ↦ hσ.isStackingSeq.card_eq i.rev, fun j hj ↦ ?_⟩, fun i hi ↦ by omega⟩
    omega
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hG : seqDualGraph d σ = SimpleGraph.pathGraph m := hσ.seqDualGraph_eq_pathGraph hd
    have hgrow : (seqDualGraph d σ).IsTreeGrowing (finRevPerm m) := by
      rw [hG, SimpleGraph.isTreeGrowing_iff_exists_lt_adj]
      intro j hj
      refine ⟨⟨j.1 - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
      rw [SimpleGraph.pathGraph_adj]
      right
      simp only [finRevPerm, Equiv.coe_fn_mk, Fin.val_rev]
      omega
    have hstack : IsStackingSeq d (σ ∘ Fin.rev) :=
      hσ.isStackingSeq.isStackingSeq_comp_of_isTreeGrowing hgrow
    rw [isLinearStackingSeq_iff]
    refine ⟨hstack, fun i hi ↦ ?_⟩
    obtain ⟨hne, hnc⟩ := hσ.step_adj (i := m - 1 - (i + 1)) (by omega)
    have h1 : (⟨m - 1 - (i + 1), by omega⟩ : Fin m) = (⟨i + 1, hi⟩ : Fin m).rev :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    have h2 : (⟨m - 1 - (i + 1) + 1, by omega⟩ : Fin m) =
        (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m).rev :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    rw [h1, h2] at hne hnc
    exact ⟨Set.inter_comm _ _ ▸ hne, Set.inter_comm _ _ ▸ hnc⟩

/-- A tuple `σ : Fin m → Finset ι` is a linear stacking sequence of dimension `d` if and only
if its reversal `σ ∘ Fin.rev` is. -/
theorem isLinearStackingSeq_comp_rev_iff {d m : ℕ} {σ : Fin m → Finset ι} :
    IsLinearStackingSeq d (σ ∘ Fin.rev) ↔ IsLinearStackingSeq d σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rev⟩
  have hrev := h.rev
  have heq : (σ ∘ Fin.rev) ∘ Fin.rev = σ := by
    ext i : 1
    simp
  rwa [heq] at hrev

/-- A linear stacking sequence of dimension `d` generates a linear stacked `d`-ball. -/
theorem IsLinearStackingSeq.isLinearStackedBall {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsLinearStackingSeq d σ) :
    (ofFacets σ).IsLinearStackedBall d := by
  rw [isLinearStackedBall_iff]
  refine ⟨m, σ, hσ.isStackingSeq, rfl, ⟨?_⟩⟩
  by_cases hd0 : d = 0
  · subst hd0
    obtain rfl := hσ.isStackingSeq.eq_one_of_zero
    exact
      { toEquiv := Equiv.refl _
        map_rel_iff' := by
          intro a b
          fin_cases a; fin_cases b
          simp }
  · rw [hσ.seqDualGraph_eq_pathGraph (Nat.one_le_iff_ne_zero.mpr hd0)]

/-- The `(d + 1)`-boundary of `ofFacets σ` for a linear stacking sequence `σ` of dimension `d + 1`
is a linear stacked `d`-sphere. -/
theorem IsLinearStackingSeq.isLinearStackedSphere {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsLinearStackingSeq (d + 1) σ) :
    ((ofFacets σ).pseudomanifoldBoundary (d + 1)).IsLinearStackedSphere d :=
  hσ.isLinearStackedBall.isLinearStackedSphere

/-- A simplicial precomplex `B` is a linear stacked `d`-ball if and only if `B = ofFacets τ` for
some linear stacking sequence `τ` of dimension `d`. -/
theorem isLinearStackedBall_iff_exists_linearStackingSeq
    (B : PreAbstractSimplicialComplex ι) (d : ℕ) :
    B.IsLinearStackedBall d ↔
      ∃ (m : ℕ) (τ : Fin m → Finset ι), IsLinearStackingSeq d τ ∧ B = ofFacets τ := by
  rw [isLinearStackedBall_iff]
  constructor
  · rintro ⟨m, σ, hσ, rfl, ⟨φ⟩⟩
    have hgrow : (seqDualGraph d σ).IsTreeGrowing φ.symm.toEquiv := by
      rw [SimpleGraph.isTreeGrowing_iff_exists_lt_adj]
      intro j hj
      refine ⟨⟨j.1 - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
      change (seqDualGraph d σ).Adj (φ.symm ⟨j.1 - 1, by omega⟩) (φ.symm j)
      rw [φ.symm.map_rel_iff, SimpleGraph.pathGraph_adj]
      left
      dsimp
      omega
    have hτ_stack : IsStackingSeq d (σ ∘ φ.symm) :=
      hσ.isStackingSeq_comp_of_isTreeGrowing hgrow
    refine ⟨m, σ ∘ φ.symm, isLinearStackingSeq_iff.mpr ⟨hτ_stack, fun i hi ↦ ?_⟩,
      (ofFacets_comp_equiv σ φ.symm.toEquiv).symm⟩
    have hadj : (seqDualGraph d σ).Adj (φ.symm ⟨i, Nat.lt_of_succ_lt hi⟩) (φ.symm ⟨i + 1, hi⟩) := by
      rw [φ.symm.map_rel_iff, SimpleGraph.pathGraph_adj]
      left
      rfl
    exact ⟨(seqDualGraph_adj.mp hadj).2.1, (seqDualGraph_adj.mp hadj).2.2⟩
  · rintro ⟨m, τ, hτ, rfl⟩
    exact isLinearStackedBall_iff.mp hτ.isLinearStackedBall

/-- Witness extraction for a linear stacked `d`-ball. -/
theorem IsLinearStackedBall.exists_linearStackingSeq {B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hB : B.IsLinearStackedBall d) :
    ∃ (m : ℕ) (τ : Fin m → Finset ι), IsLinearStackingSeq d τ ∧ B = ofFacets τ :=
  (isLinearStackedBall_iff_exists_linearStackingSeq B d).mp hB

/-- A simplicial precomplex `S` is a linear stacked `d`-sphere if and only if
`S = (ofFacets τ).pseudomanifoldBoundary (d + 1)` for some linear stacking sequence `τ` of
dimension `d + 1`. -/
theorem isLinearStackedSphere_iff_exists_linearStackingSeq
    (S : PreAbstractSimplicialComplex ι) (d : ℕ) :
    S.IsLinearStackedSphere d ↔
      ∃ (m : ℕ) (τ : Fin m → Finset ι),
        IsLinearStackingSeq (d + 1) τ ∧ S = (ofFacets τ).pseudomanifoldBoundary (d + 1) := by
  rw [isLinearStackedSphere_iff]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨m, τ, hτ, rfl⟩ := hB.exists_linearStackingSeq
    exact ⟨m, τ, hτ, rfl⟩
  · rintro ⟨m, τ, hτ, rfl⟩
    exact isLinearStackedSphere_iff.mp hτ.isLinearStackedSphere

/-- Witness extraction for a linear stacked `d`-sphere. -/
theorem IsLinearStackedSphere.exists_linearStackingSeq
    {S : PreAbstractSimplicialComplex ι} {d : ℕ} (hS : S.IsLinearStackedSphere d) :
    ∃ (m : ℕ) (τ : Fin m → Finset ι),
      IsLinearStackingSeq (d + 1) τ ∧ S = (ofFacets τ).pseudomanifoldBoundary (d + 1) :=
  (isLinearStackedSphere_iff_exists_linearStackingSeq S d).mp hS

end PathDualityAndReversal

/-! ### 2. Contiguous Slicing and Boundary Split Decomposition -/

section SlicingAndSplitting

variable {ι : Type*}

/-- Contiguous sub-interval slicing: for `0 ≤ a ≤ b < m`, restricting a linear stacking sequence
`σ : Fin m → Finset ι` of dimension `d` to `{a, ..., b}` produces a linear stacking sequence
of dimension `d`. -/
theorem IsLinearStackingSeq.slice {d m : ℕ} {σ : Fin m → Finset ι}
    (hσ : IsLinearStackingSeq d σ) (a b : ℕ) (hab : a ≤ b) (hb : b < m) :
    IsLinearStackingSeq d (fun r : Fin (b - a + 1) ↦ σ ⟨a + r.1, by omega⟩) := by
  let τ : Fin (b - a + 1) → Finset ι := fun r ↦ σ ⟨a + r.1, by omega⟩
  have hlin : ∀ (i : ℕ) (hi : i + 1 < b - a + 1),
      ((τ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (τ ⟨i + 1, hi⟩ : Set ι)).Nonempty ∧
        ((τ ⟨i, Nat.lt_of_succ_lt hi⟩ : Set ι) ∩ (τ ⟨i + 1, hi⟩ : Set ι)).ncard = d := by
    intro i hi
    obtain ⟨hne, hnc⟩ := hσ.step_adj (i := a + i) (by omega)
    have hidx : (⟨a + i + 1, by omega⟩ : Fin m) = ⟨a + (i + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hne hnc
    exact ⟨hne, hnc⟩
  rw [isLinearStackingSeq_iff, isStackingSeq_iff]
  refine ⟨⟨by omega, fun r ↦ hσ.isStackingSeq.card_eq _, fun r hr ↦ ?_⟩, hlin⟩
  by_cases hd0 : d = 0
  · subst hd0
    obtain rfl := hσ.isStackingSeq.eq_one_of_zero
    omega
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    let j : Fin m := ⟨a + r.1, by omega⟩
    let jprev : Fin m := ⟨a + (r.1 - 1), by omega⟩
    have hj_pos : 0 < j.1 := by dsimp [j]; omega
    obtain ⟨η, hη_free, hη_card, hη_eq⟩ := hσ.isStackingSeq.exists_attachment hj_pos
    obtain ⟨hne_r, hnc_r⟩ := hlin (r.1 - 1) (by omega)
    have hsucc_r : (⟨r.1 - 1 + 1, by omega⟩ : Fin (b - a + 1)) = r :=
      Fin.ext (by dsimp; omega)
    rw [hsucc_r] at hne_r hnc_r
    have hsub_full : (τ ⟨r.1 - 1, by omega⟩ : Set ι) ∩ (τ r : Set ι) ⊆
        {x : ι | ∃ i : Fin m, i < j ∧ x ∈ σ i} ∩ (σ j : Set ι) := by
      intro x hx
      exact ⟨⟨jprev, Fin.lt_def.mpr (by dsimp [jprev, j]; omega), hx.1⟩, hx.2⟩
    have hfull_eq : {x : ι | ∃ i : Fin m, i < j ∧ x ∈ σ i} ∩ (σ j : Set ι) = (η : Set ι) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · rintro ⟨⟨i, hij, hxi⟩, hxσ⟩
        have hmem : ({x} : Finset ι) ∈ ofFacetsPrefix σ j ⊓ simplex (σ j) := by
          change ({x} : Finset ι) ∈ ofFacetsPrefix σ j ∧ ({x} : Finset ι) ∈ simplex (σ j)
          rw [mem_ofFacetsPrefix_iff, mem_simplex]
          exact ⟨⟨Finset.singleton_nonempty x, i, hij, Finset.singleton_subset_iff.mpr hxi⟩,
            ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxσ⟩⟩
        rw [hη_eq, mem_simplex] at hmem
        exact Finset.singleton_subset_iff.mp hmem.2
      · intro hxη
        have hmem : ({x} : Finset ι) ∈ simplex η :=
          mem_simplex.mpr ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxη⟩
        rw [← hη_eq] at hmem
        change ({x} : Finset ι) ∈ ofFacetsPrefix σ j ∧ ({x} : Finset ι) ∈ simplex (σ j) at hmem
        rw [mem_ofFacetsPrefix_iff, mem_simplex] at hmem
        obtain ⟨⟨_, i, hij, hxi⟩, ⟨_, hxσ⟩⟩ := hmem
        exact ⟨⟨i, hij, Finset.singleton_subset_iff.mp hxi⟩, Finset.singleton_subset_iff.mp hxσ⟩
    have hη_inter : (τ ⟨r.1 - 1, by omega⟩ : Set ι) ∩ (τ r : Set ι) = (η : Set ι) :=
      Set.eq_of_subset_of_ncard_le (hfull_eq ▸ hsub_full)
        (by rw [hnc_r, Set.ncard_coe_finset, hη_card])
        (Finset.finite_toSet η)
    have hη_sub_prev : η ⊆ τ ⟨r.1 - 1, by omega⟩ := by
      intro x hx
      have hx' : x ∈ (η : Set ι) := hx
      rw [← hη_inter] at hx'
      exact hx'.1
    have hpure_full : (ofFacetsPrefix σ j).IsPure d := by
      rw [isPure_iff]
      intro ω hω
      obtain ⟨_, k, hkj, hωk⟩ := mem_ofFacetsPrefix_iff.mp hω
      exact ⟨σ k, mem_ofFacetsPrefix_iff.mpr
        ⟨Finset.card_pos.mp (by rw [hσ.isStackingSeq.card_eq]; omega), k, hkj, Subset.rfl⟩,
        hωk, hσ.isStackingSeq.card_eq _⟩
    have hpure_τ : (ofFacetsPrefix τ r).IsPure d := by
      rw [isPure_iff]
      intro ω hω
      obtain ⟨_, k, hkj, hωk⟩ := mem_ofFacetsPrefix_iff.mp hω
      exact ⟨τ k, mem_ofFacetsPrefix_iff.mpr
        ⟨Finset.card_pos.mp (by rw [hσ.isStackingSeq.card_eq]; omega), k, hkj, Subset.rfl⟩,
        hωk, hσ.isStackingSeq.card_eq _⟩
    refine ⟨η, ?_, hη_card, ?_⟩
    · rw [isFreeFace_iff]
      refine ⟨mem_ofFacetsPrefix_iff.mpr
          ⟨Finset.card_pos.mp (by omega), ⟨r.1 - 1, by omega⟩,
            Fin.lt_def.mpr (by dsimp; omega), hη_sub_prev⟩,
        ⟨τ ⟨r.1 - 1, by omega⟩, ⟨?_, hη_sub_prev⟩, fun ω ⟨hω_fac, hηω⟩ ↦ ?_⟩⟩
      · rw [hpure_τ.facets_eq, Set.mem_ofPred_eq]
        exact ⟨mem_ofFacetsPrefix_iff.mpr
          ⟨Finset.card_pos.mp (by rw [hσ.isStackingSeq.card_eq]; omega),
            ⟨r.1 - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), Subset.rfl⟩,
          hσ.isStackingSeq.card_eq _⟩
      · have hfacets_sub : (ofFacetsPrefix τ r).facets ⊆ (ofFacetsPrefix σ j).facets := by
          intro ω' hω'
          rw [hpure_full.facets_eq, Set.mem_ofPred_eq]
          rw [hpure_τ.facets_eq, Set.mem_ofPred_eq] at hω'
          obtain ⟨hω_pref, hcard⟩ := hω'
          obtain ⟨hω_ne, k, hk, hωk⟩ := mem_ofFacetsPrefix_iff.mp hω_pref
          refine ⟨mem_ofFacetsPrefix_iff.mpr
            ⟨hω_ne, ⟨a + k.1, by omega⟩, Fin.lt_def.mpr (by dsimp [j]; omega), hωk⟩, hcard⟩
        obtain ⟨_, _, _, huniq_full⟩ := isFreeFace_iff.mp hη_free
        have hfac_prev : τ ⟨r.1 - 1, by omega⟩ ∈ (ofFacetsPrefix τ r).facets := by
          rw [hpure_τ.facets_eq, Set.mem_ofPred_eq]
          exact ⟨mem_ofFacetsPrefix_iff.mpr
            ⟨Finset.card_pos.mp (by rw [hσ.isStackingSeq.card_eq]; omega),
              ⟨r.1 - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), Subset.rfl⟩,
            hσ.isStackingSeq.card_eq _⟩
        exact (huniq_full ω ⟨hfacets_sub hω_fac, hηω⟩).trans
          (huniq_full _ ⟨hfacets_sub hfac_prev, hη_sub_prev⟩).symm
    · ext ω
      change ω ∈ ofFacetsPrefix τ r ∧ ω ∈ simplex (τ r) ↔ ω ∈ simplex η
      rw [mem_ofFacetsPrefix_iff, mem_simplex, mem_simplex]
      constructor
      · rintro ⟨⟨hω_ne, k, hk, hωk⟩, ⟨_, hω_τr⟩⟩
        have hω_full : ω ∈ ofFacetsPrefix σ j ⊓ simplex (σ j) := by
          change ω ∈ ofFacetsPrefix σ j ∧ ω ∈ simplex (σ j)
          rw [mem_ofFacetsPrefix_iff, mem_simplex]
          exact ⟨⟨hω_ne, ⟨a + k.1, by omega⟩, Fin.lt_def.mpr (by dsimp [j]; omega), hωk⟩,
            ⟨hω_ne, hω_τr⟩⟩
        rw [hη_eq, mem_simplex] at hω_full
        exact hω_full
      · rintro ⟨hω_ne, hωη⟩
        refine ⟨⟨hω_ne, ⟨r.1 - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega),
            hωη.trans hη_sub_prev⟩, ⟨hω_ne, fun x hx ↦ ?_⟩⟩
        have hx' : x ∈ (η : Set ι) := hωη hx
        rw [← hη_inter] at hx'
        exact hx'.2

/-- Across a split `1 ≤ k < m` of a linear stacking sequence `σ : Fin m → Finset ι` of dimension
`d + 1`, the active vertex sets of the left and right sub-balls intersect precisely in the
shared `(d + 1)`-element ridge `(σ ⟨k - 1, _⟩ : Set ι) ∩ (σ ⟨k, _⟩ : Set ι)`. -/
theorem IsLinearStackingSeq.vertices_ofFacets_left_inter_right
    {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsLinearStackingSeq (d + 1) σ)
    {k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m) :
    (ofFacets (fun i : Fin k ↦ σ ⟨i.1, by omega⟩)).vertices ∩
      (ofFacets (fun j : Fin (m - k) ↦ σ ⟨k + j.1, by omega⟩)).vertices =
      (σ ⟨k - 1, by omega⟩ : Set ι) ∩ (σ ⟨k, hkm⟩ : Set ι) := by
  have hG : seqDualGraph (d + 1) σ = SimpleGraph.pathGraph m :=
    hσ.seqDualGraph_eq_pathGraph (by omega)
  have hmem_v : ∀ {n : ℕ} (τ : Fin n → Finset ι) (x : ι),
      x ∈ (ofFacets τ).vertices ↔ ∃ i : Fin n, x ∈ τ i := by
    intro n τ x
    constructor
    · intro hxV
      rw [vertices_def, Set.mem_ofPred_eq, mem_ofFacets_iff] at hxV
      obtain ⟨_, i, hxi⟩ := hxV
      exact ⟨i, Finset.singleton_subset_iff.mp hxi⟩
    · rintro ⟨i, hxi⟩
      exact mem_vertices_of_mem
        (mem_ofFacets_iff.mpr ⟨Finset.singleton_nonempty x, i, Finset.singleton_subset_iff.mpr hxi⟩)
        (Finset.mem_singleton_self x)
  ext x
  simp only [Set.mem_inter_iff, hmem_v, Finset.mem_coe]
  constructor
  · rintro ⟨⟨i, hxi⟩, ⟨j, hxj⟩⟩
    have hpath : ∃ p : (seqDualGraph (d + 1) σ).Walk ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩,
        p.IsPath ∧ ⟨k - 1, by omega⟩ ∈ p.support ∧ ⟨k, hkm⟩ ∈ p.support := by
      obtain ⟨p, hp⟩ := (hσ.isStackingSeq.isTree_seqDualGraph).connected.exists_isPath
        ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩
      refine ⟨p, hp, ?_, ?_⟩
      · by_contra hnot
        have hwalk : ∀ {a b : Fin m} (q : (seqDualGraph (d + 1) σ).Walk a b),
            ⟨k - 1, by omega⟩ ∉ q.support → (a.1 < k - 1 ↔ b.1 < k - 1) := by
          intro a b q
          induction q with
          | nil => intro _; exact Iff.rfl
          | @cons a b c hadj q ih =>
            intro hq
            have ha_ne_fin : a ≠ ⟨k - 1, by omega⟩ := fun h ↦
              hq (h ▸ SimpleGraph.Walk.start_mem_support _)
            have hq' : ⟨k - 1, by omega⟩ ∉ q.support := fun h ↦
              hq (SimpleGraph.Walk.support_cons hadj q ▸ List.mem_cons_of_mem a h)
            have hb_ne_fin : b ≠ ⟨k - 1, by omega⟩ := fun h ↦
              hq' (h ▸ q.start_mem_support)
            have ha_ne : a.1 ≠ k - 1 := fun h ↦ ha_ne_fin (Fin.ext (by simp [h]))
            have hb_ne : b.1 ≠ k - 1 := fun h ↦ hb_ne_fin (Fin.ext (by simp [h]))
            rw [hG, SimpleGraph.pathGraph_adj] at hadj
            have hstep : a.1 < k - 1 ↔ b.1 < k - 1 := by
              rcases hadj with h | h <;> constructor <;> intro hlt <;> omega
            exact hstep.trans (ih hq')
        have hiff := hwalk p hnot
        by_cases hik : i.1 = k - 1
        · have hi_eq : (⟨k - 1, by omega⟩ : Fin m) = ⟨i.1, by omega⟩ := Fin.ext hik.symm
          rw [hi_eq] at hnot
          exact hnot p.start_mem_support
        · have hlt : i.1 < k - 1 := by omega
          have hrt : k + j.1 < k - 1 := hiff.mp hlt
          omega
      · by_contra hnot
        have hwalk : ∀ {a b : Fin m} (q : (seqDualGraph (d + 1) σ).Walk a b),
            ⟨k, hkm⟩ ∉ q.support → (a.1 < k ↔ b.1 < k) := by
          intro a b q
          induction q with
          | nil => intro _; exact Iff.rfl
          | @cons a b c hadj q ih =>
            intro hq
            have ha_ne_fin : a ≠ ⟨k, hkm⟩ := fun h ↦ hq (h ▸ SimpleGraph.Walk.start_mem_support _)
            have hq' : ⟨k, hkm⟩ ∉ q.support := fun h ↦
              hq (SimpleGraph.Walk.support_cons hadj q ▸ List.mem_cons_of_mem a h)
            have hb_ne_fin : b ≠ ⟨k, hkm⟩ := fun h ↦
              hq' (h ▸ q.start_mem_support)
            have ha_ne : a.1 ≠ k := fun h ↦ ha_ne_fin (Fin.ext (by simp [h]))
            have hb_ne : b.1 ≠ k := fun h ↦ hb_ne_fin (Fin.ext (by simp [h]))
            rw [hG, SimpleGraph.pathGraph_adj] at hadj
            have hstep : a.1 < k ↔ b.1 < k := by
              rcases hadj with h | h <;> constructor <;> intro hlt <;> omega
            exact hstep.trans (ih hq')
        have hiff := hwalk p hnot
        have hlt : i.1 < k := i.2
        have hrt : k + j.1 < k := hiff.mp hlt
        omega
    obtain ⟨p, hp, hk1_mem, hk_mem⟩ := hpath
    have hx_inter : x ∈ (σ ⟨i.1, by omega⟩ : Set ι) ∩ (σ ⟨k + j.1, by omega⟩ : Set ι) :=
      ⟨hxi, hxj⟩
    exact ⟨hσ.isStackingSeq.inter_subset_of_mem_support_path hp hk1_mem hx_inter,
      hσ.isStackingSeq.inter_subset_of_mem_support_path hp hk_mem hx_inter⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨⟨⟨k - 1, by omega⟩, hx1⟩, ⟨⟨0, by omega⟩, by simpa using hx2⟩⟩

/-- Boundary facet decomposition across a split `1 ≤ k < m` of a linear stacking sequence
`σ : Fin m → Finset ι` of dimension `d + 1`: writing `S₀` and `S₁` for the boundary spheres
of the left and right sub-balls and `η = σ ⟨k - 1, _⟩ ∩ σ ⟨k, _⟩` (as a `Finset ι`), `η` is a
common facet of `S₀` and `S₁`, `S₀.facets \ {η}` and `S₁.facets \ {η}` are disjoint, and
`((ofFacets σ).pseudomanifoldBoundary (d + 1)).facets` equals their union. -/
theorem IsLinearStackingSeq.facets_pseudomanifoldBoundary_split
    {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsLinearStackingSeq (d + 1) σ)
    {k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m) :
    let σL : Fin k → Finset ι := fun i ↦ σ ⟨i.1, by omega⟩
    let σR : Fin (m - k) → Finset ι := fun j ↦ σ ⟨k + j.1, by omega⟩
    let S₀ := (ofFacets σL).pseudomanifoldBoundary (d + 1)
    let S₁ := (ofFacets σR).pseudomanifoldBoundary (d + 1)
    ∃ η : Finset ι,
      (η : Set ι) = (σ ⟨k - 1, by omega⟩ : Set ι) ∩ (σ ⟨k, hkm⟩ : Set ι) ∧
      η ∈ S₀.facets ∧ η ∈ S₁.facets ∧
      Disjoint (S₀.facets \ {η}) (S₁.facets \ {η}) ∧
      ((ofFacets σ).pseudomanifoldBoundary (d + 1)).facets =
        (S₀.facets \ {η}) ∪ (S₁.facets \ {η}) := by
  classical
  intro σL σR S₀ S₁
  let η : Finset ι := σ ⟨k - 1, by omega⟩ ∩ σ ⟨k, hkm⟩
  have hη_coe : (η : Set ι) = (σ ⟨k - 1, by omega⟩ : Set ι) ∩ (σ ⟨k, hkm⟩ : Set ι) :=
    Finset.coe_inter _ _
  have hL : IsLinearStackingSeq (d + 1) σL := by
    have h0 := hσ.slice 0 (k - 1) (by omega) (by omega)
    rw [isLinearStackingSeq_iff] at h0 ⊢
    refine ⟨isStackingSeq_iff.mpr ⟨by omega, fun i ↦ hσ.isStackingSeq.card_eq _, fun j hj ↦ ?_⟩,
      fun i hi ↦ ?_⟩
    · obtain ⟨η', hfree', hcard', heq'⟩ :=
        h0.1.exists_attachment (j := ⟨j.1, by omega⟩) hj
      have hpref : ofFacetsPrefix (fun r : Fin (k - 1 - 0 + 1) ↦ σ ⟨0 + r.1, by omega⟩)
          ⟨j.1, by omega⟩ = ofFacetsPrefix σL j := by
        ext ω
        change ω ∈ ofFacetsPrefix _ _ ↔ ω ∈ ofFacetsPrefix _ _
        rw [mem_ofFacetsPrefix_iff, mem_ofFacetsPrefix_iff]
        refine and_congr_right' ⟨?_, ?_⟩
        · rintro ⟨r, hr, hsub⟩
          refine ⟨⟨r.1, by omega⟩, Fin.lt_def.mpr hr, ?_⟩
          simpa using hsub
        · rintro ⟨r, hr, hsub⟩
          refine ⟨⟨r.1, by omega⟩, Fin.lt_def.mpr hr, ?_⟩
          simpa using hsub
      rw [hpref] at hfree' heq'
      refine ⟨η', hfree', hcard', ?_⟩
      simpa [σL] using heq'
    · obtain ⟨hne, hnc⟩ := h0.2 i (by omega)
      simpa [σL] using And.intro hne hnc
  have hR : IsLinearStackingSeq (d + 1) σR := by
    have h0 := hσ.slice k (m - 1) (by omega) (by omega)
    rw [isLinearStackingSeq_iff] at h0 ⊢
    refine ⟨isStackingSeq_iff.mpr ⟨by omega, fun j ↦ hσ.isStackingSeq.card_eq _, fun j hj ↦ ?_⟩,
      fun i hi ↦ ?_⟩
    · obtain ⟨η', hfree', hcard', heq'⟩ :=
        h0.1.exists_attachment (j := ⟨j.1, by omega⟩) hj
      have hpref : ofFacetsPrefix (fun r : Fin (m - 1 - k + 1) ↦ σ ⟨k + r.1, by omega⟩)
          ⟨j.1, by omega⟩ = ofFacetsPrefix σR j := by
        ext ω
        change ω ∈ ofFacetsPrefix _ _ ↔ ω ∈ ofFacetsPrefix _ _
        rw [mem_ofFacetsPrefix_iff, mem_ofFacetsPrefix_iff]
        refine and_congr_right' ⟨?_, ?_⟩
        · rintro ⟨r, hr, hsub⟩
          exact ⟨⟨r.1, by omega⟩, Fin.lt_def.mpr hr, hsub⟩
        · rintro ⟨r, hr, hsub⟩
          exact ⟨⟨r.1, by omega⟩, Fin.lt_def.mpr hr, hsub⟩
      rw [hpref] at hfree' heq'
      exact ⟨η', hfree', hcard', heq'⟩
    · exact h0.2 i (by omega)
  have hG : seqDualGraph (d + 1) σ = SimpleGraph.pathGraph m :=
    hσ.seqDualGraph_eq_pathGraph (by omega)
  have hη_card : η.card = d + 1 := by
    obtain ⟨_, hnc⟩ := hσ.step_adj (i := k - 1) (by omega)
    have hsucc : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, hkm⟩ := Fin.ext (by dsimp; omega)
    rw [hsucc, ← Finset.coe_inter, Set.ncard_coe_finset] at hnc
    exact hnc
  have hinc_split : ∀ ρ : Finset ι,
      (ofFacets σ).incidentFacets (d + 1) ρ =
        (ofFacets σL).incidentFacets (d + 1) ρ ∪ (ofFacets σR).incidentFacets (d + 1) ρ := by
    intro ρ
    ext ω
    simp only [mem_incidentFacets_iff, Set.mem_union]
    constructor
    · rintro ⟨hωB, hρ, hωc⟩
      have hω_fac : ω ∈ (ofFacets σ).facets := by
        rw [facets_def, Set.mem_ofPred_eq]
        exact (hσ.isStackingSeq.isPure_ofFacets.isFacet_iff).mpr ⟨hωB, hωc⟩
      rw [hσ.isStackingSeq.facets_ofFacets] at hω_fac
      obtain ⟨idx, rfl⟩ := hω_fac
      by_cases hidx : idx.1 < k
      · left
        refine ⟨mem_ofFacets_iff.mpr
          ⟨Finset.card_pos.mp (by omega), ⟨idx.1, hidx⟩, Subset.rfl⟩, hρ, hωc⟩
      · right
        have hidx_eq : σ idx = σR ⟨idx.1 - k, by omega⟩ := by
          dsimp [σR]
          congr 1
          ext
          dsimp
          omega
        refine ⟨mem_ofFacets_iff.mpr ⟨Finset.card_pos.mp (by omega),
          ⟨idx.1 - k, by omega⟩, fun x hx ↦ hidx_eq ▸ hx⟩, hρ, hωc⟩
    · rintro (⟨hωL, hρ, hωc⟩ | ⟨hωR, hρ, hωc⟩)
      · obtain ⟨hne, i, hsub⟩ := mem_ofFacets_iff.mp hωL
        exact ⟨mem_ofFacets_iff.mpr ⟨hne, ⟨i.1, by omega⟩, hsub⟩, hρ, hωc⟩
      · obtain ⟨hne, j, hsub⟩ := mem_ofFacets_iff.mp hωR
        exact ⟨mem_ofFacets_iff.mpr ⟨hne, ⟨k + j.1, by omega⟩, hsub⟩, hρ, hωc⟩
  have hη_S₀ : η ∈ S₀.facets := by
    rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq, isBoundaryRidge_iff, isRidge_iff]
    refine ⟨⟨?_, hη_card⟩, ?_⟩
    · rw [mem_ofFacets_iff]
      exact ⟨Finset.card_pos.mp (by omega), ⟨k - 1, by omega⟩, Finset.inter_subset_left⟩
    · have heq : (ofFacets σL).incidentFacets (d + 1) η = {σL ⟨k - 1, by omega⟩} := by
        ext ω
        simp only [mem_incidentFacets_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hωL, hηω, hωc⟩
          have hω_fac : ω ∈ (ofFacets σL).facets := by
            rw [facets_def, Set.mem_ofPred_eq]
            exact (hL.isStackingSeq.isPure_ofFacets.isFacet_iff).mpr ⟨hωL, hωc⟩
          rw [hL.isStackingSeq.facets_ofFacets] at hω_fac
          obtain ⟨i, rfl⟩ := hω_fac
          by_contra hne
          have hlt : i.1 < k - 1 := by
            have hne_v : i.1 ≠ k - 1 := fun h ↦ hne (congrArg σL (Fin.ext h))
            omega
          have hi_lt_m : i.1 < m := by have := i.2; omega
          have hsub : (η : Set ι) ⊆ (σ ⟨i.1, hi_lt_m⟩ : Set ι) ∩ (σ ⟨k, hkm⟩ : Set ι) :=
            fun x hx ↦ ⟨hηω hx, (Finset.mem_inter.mp hx).2⟩
          have hnc_le : (d + 1 : ℕ) ≤
              ((σ ⟨i.1, hi_lt_m⟩ : Set ι) ∩ (σ ⟨k, hkm⟩ : Set ι)).ncard := by
            rw [← hη_card, ← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard hsub ((Finset.finite_toSet _).inter_of_left _)
          have hnc_lt :
              ((σ ⟨i.1, hi_lt_m⟩ : Set ι) ∩ (σ ⟨k, hkm⟩ : Set ι)).ncard < d + 2 := by
            by_contra hnot
            have heq_set : (σ ⟨i.1, hi_lt_m⟩ : Set ι) ∩ (σ ⟨k, hkm⟩ : Set ι) =
                (σ ⟨i.1, hi_lt_m⟩ : Set ι) :=
              Set.eq_of_subset_of_ncard_le Set.inter_subset_left
                (by rw [Set.ncard_coe_finset, hσ.isStackingSeq.card_eq]; omega)
                (Finset.finite_toSet _)
            have hsub_set : (σ ⟨i.1, hi_lt_m⟩ : Set ι) ⊆ (σ ⟨k, hkm⟩ : Set ι) := by
              rw [← heq_set]
              exact Set.inter_subset_right
            have heq_fin : σ ⟨i.1, hi_lt_m⟩ = σ ⟨k, hkm⟩ :=
              Finset.eq_of_subset_of_card_le hsub_set
                (by rw [hσ.isStackingSeq.card_eq, hσ.isStackingSeq.card_eq])
            have hidx := hσ.isStackingSeq.injective heq_fin
            have hval := congrArg Fin.val hidx
            dsimp at hval
            omega
          have hnc_eq : ((σ ⟨i.1, hi_lt_m⟩ : Set ι) ∩ (σ ⟨k, hkm⟩ : Set ι)).ncard = d + 1 :=
            Nat.le_antisymm (Nat.le_of_lt_succ hnc_lt) hnc_le
          have hadj : (seqDualGraph (d + 1) σ).Adj ⟨i.1, hi_lt_m⟩ ⟨k, hkm⟩ :=
            seqDualGraph_adj.mpr ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega)),
              ⟨_, hsub (Finset.card_pos.mp (by omega)).choose_spec⟩, hnc_eq⟩
          rw [hG, SimpleGraph.pathGraph_adj] at hadj
          dsimp at hadj
          omega
        · rintro rfl
          exact ⟨mem_ofFacets_iff.mpr
              ⟨Finset.card_pos.mp (by rw [hL.isStackingSeq.card_eq]; omega),
                ⟨k - 1, by omega⟩, Subset.rfl⟩,
            Finset.inter_subset_left, hL.isStackingSeq.card_eq _⟩
      rw [heq, Set.encard_singleton]
  have hη_S₁ : η ∈ S₁.facets := by
    rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq, isBoundaryRidge_iff, isRidge_iff]
    refine ⟨⟨?_, hη_card⟩, ?_⟩
    · rw [mem_ofFacets_iff]
      refine ⟨Finset.card_pos.mp (by omega), ⟨0, by omega⟩, ?_⟩
      simpa [σR] using Finset.inter_subset_right
    · have heq : (ofFacets σR).incidentFacets (d + 1) η = {σR ⟨0, by omega⟩} := by
        ext ω
        simp only [mem_incidentFacets_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hωR, hηω, hωc⟩
          have hω_fac : ω ∈ (ofFacets σR).facets := by
            rw [facets_def, Set.mem_ofPred_eq]
            exact (hR.isStackingSeq.isPure_ofFacets.isFacet_iff).mpr ⟨hωR, hωc⟩
          rw [hR.isStackingSeq.facets_ofFacets] at hω_fac
          obtain ⟨j, rfl⟩ := hω_fac
          by_contra hne
          have hgt : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hne (congrArg σR (Fin.ext h)))
          have hkj_lt_m : k + j.1 < m := by have := j.2; omega
          have hsub :
              (η : Set ι) ⊆ (σ ⟨k - 1, by omega⟩ : Set ι) ∩ (σ ⟨k + j.1, hkj_lt_m⟩ : Set ι) :=
            fun x hx ↦ ⟨(Finset.mem_inter.mp hx).1, hηω hx⟩
          have hnc_le : (d + 1 : ℕ) ≤
              ((σ ⟨k - 1, by omega⟩ : Set ι) ∩ (σ ⟨k + j.1, hkj_lt_m⟩ : Set ι)).ncard := by
            rw [← hη_card, ← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard hsub ((Finset.finite_toSet _).inter_of_left _)
          have hnc_lt :
              ((σ ⟨k - 1, by omega⟩ : Set ι) ∩ (σ ⟨k + j.1, hkj_lt_m⟩ : Set ι)).ncard < d + 2 := by
            by_contra hnot
            have heq_set : (σ ⟨k - 1, by omega⟩ : Set ι) ∩ (σ ⟨k + j.1, hkj_lt_m⟩ : Set ι) =
                (σ ⟨k - 1, by omega⟩ : Set ι) :=
              Set.eq_of_subset_of_ncard_le Set.inter_subset_left
                (by rw [Set.ncard_coe_finset, hσ.isStackingSeq.card_eq]; omega)
                (Finset.finite_toSet _)
            have hsub_set : (σ ⟨k - 1, by omega⟩ : Set ι) ⊆ (σ ⟨k + j.1, hkj_lt_m⟩ : Set ι) := by
              rw [← heq_set]
              exact Set.inter_subset_right
            have heq_fin : σ ⟨k - 1, by omega⟩ = σ ⟨k + j.1, hkj_lt_m⟩ :=
              Finset.eq_of_subset_of_card_le hsub_set
                (by rw [hσ.isStackingSeq.card_eq, hσ.isStackingSeq.card_eq])
            have hidx := hσ.isStackingSeq.injective heq_fin
            have hval := congrArg Fin.val hidx
            dsimp at hval
            omega
          have hnc_eq : ((σ ⟨k - 1, by omega⟩ : Set ι) ∩ (σ ⟨k + j.1, hkj_lt_m⟩ : Set ι)).ncard =
              d + 1 :=
            Nat.le_antisymm (Nat.le_of_lt_succ hnc_lt) hnc_le
          have hadj : (seqDualGraph (d + 1) σ).Adj ⟨k - 1, by omega⟩ ⟨k + j.1, hkj_lt_m⟩ :=
            seqDualGraph_adj.mpr ⟨Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp; omega)),
              ⟨_, hsub (Finset.card_pos.mp (by omega)).choose_spec⟩, hnc_eq⟩
          rw [hG, SimpleGraph.pathGraph_adj] at hadj
          dsimp at hadj
          have := j.2
          omega
        · rintro rfl
          refine ⟨mem_ofFacets_iff.mpr
              ⟨Finset.card_pos.mp (by rw [hR.isStackingSeq.card_eq]; omega),
                ⟨0, by omega⟩, Subset.rfl⟩,
            ?_, hR.isStackingSeq.card_eq _⟩
          simpa [σR] using Finset.inter_subset_right
      rw [heq, Set.encard_singleton]
  have hV_inter := hσ.vertices_ofFacets_left_inter_right hk0 hkm
  have hdisj : Disjoint (S₀.facets \ {η}) (S₁.facets \ {η}) := by
    rw [Set.disjoint_left]
    intro ρ hρ₀ hρ₁
    have hρ₀_vert : (ρ : Set ι) ⊆ (ofFacets σL).vertices := by
      intro x hx
      have hmem : ρ ∈ S₀.facets := hρ₀.1
      rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq] at hmem
      exact mem_vertices_of_mem (isRidge_iff.mp (isBoundaryRidge_iff.mp hmem).1).1 hx
    have hρ₁_vert : (ρ : Set ι) ⊆ (ofFacets σR).vertices := by
      intro x hx
      have hmem : ρ ∈ S₁.facets := hρ₁.1
      rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq] at hmem
      exact mem_vertices_of_mem (isRidge_iff.mp (isBoundaryRidge_iff.mp hmem).1).1 hx
    have hρ_sub_η : ρ ⊆ η := by
      intro x hx
      have hx' : x ∈ (ofFacets σL).vertices ∩ (ofFacets σR).vertices :=
        ⟨hρ₀_vert hx, hρ₁_vert hx⟩
      rw [hV_inter, ← hη_coe] at hx'
      exact hx'
    have hρ_card : ρ.card = d + 1 := by
      have hmem : ρ ∈ S₀.facets := hρ₀.1
      rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq] at hmem
      exact (isRidge_iff.mp (isBoundaryRidge_iff.mp hmem).1).2
    exact hρ₀.2 (Set.mem_singleton_iff.mpr (Finset.eq_of_subset_of_card_le hρ_sub_η (by omega)))
  refine ⟨η, hη_coe, hη_S₀, hη_S₁, hdisj, ?_⟩
  ext ρ
  simp only [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq, isBoundaryRidge_iff, isRidge_iff,
    Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hρB, hρcard⟩, hnc1⟩
    have hne_η : ρ ≠ η := by
      rintro rfl
      have hL_inc : (ofFacets σL).incidentFacets (d + 1) η = {σL ⟨k - 1, by omega⟩} := by
        have hmem_L : σL ⟨k - 1, by omega⟩ ∈ (ofFacets σL).incidentFacets (d + 1) η :=
          mem_incidentFacets_iff.mpr ⟨mem_ofFacets_iff.mpr
              ⟨Finset.card_pos.mp (by rw [hL.isStackingSeq.card_eq]; omega),
                ⟨k - 1, by omega⟩, Subset.rfl⟩,
            Finset.inter_subset_left, hL.isStackingSeq.card_eq _⟩
        have hη_br : (ofFacets σL).IsBoundaryRidge (d + 1) η := by
          have hmem := hη_S₀
          rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq] at hmem
          exact hmem
        obtain ⟨u, hu⟩ := Set.encard_eq_one.mp (isBoundaryRidge_iff.mp hη_br).2
        rw [hu] at hmem_L ⊢
        rw [Set.mem_singleton_iff.mp hmem_L]
      have hR_inc : (ofFacets σR).incidentFacets (d + 1) η = {σR ⟨0, by omega⟩} := by
        have hmem_R : σR ⟨0, by omega⟩ ∈ (ofFacets σR).incidentFacets (d + 1) η :=
          mem_incidentFacets_iff.mpr ⟨mem_ofFacets_iff.mpr
              ⟨Finset.card_pos.mp (by rw [hR.isStackingSeq.card_eq]; omega),
                ⟨0, by omega⟩, Subset.rfl⟩,
            by simpa [σR] using Finset.inter_subset_right, hR.isStackingSeq.card_eq _⟩
        have hη_br : (ofFacets σR).IsBoundaryRidge (d + 1) η := by
          have hmem := hη_S₁
          rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq] at hmem
          exact hmem
        obtain ⟨u, hu⟩ := Set.encard_eq_one.mp (isBoundaryRidge_iff.mp hη_br).2
        rw [hu] at hmem_R ⊢
        rw [Set.mem_singleton_iff.mp hmem_R]
      rw [hinc_split, hL_inc, hR_inc, Set.singleton_union, Set.encard_pair] at hnc1
      · norm_num at hnc1
      · intro heq_s
        have hinj := hσ.isStackingSeq.injective (show σ ⟨k - 1, by omega⟩ = σ ⟨k, hkm⟩ from heq_s)
        have hval := congrArg Fin.val hinj
        dsimp at hval
        omega
    have hdisj_inc : Disjoint ((ofFacets σL).incidentFacets (d + 1) ρ)
        ((ofFacets σR).incidentFacets (d + 1) ρ) := by
      rw [Set.disjoint_left]
      intro ω hωL hωR
      rw [mem_incidentFacets_iff] at hωL hωR
      have hω_facL : ω ∈ (ofFacets σL).facets := by
        rw [facets_def, Set.mem_ofPred_eq]
        exact (hL.isStackingSeq.isPure_ofFacets.isFacet_iff).mpr ⟨hωL.1, hωL.2.2⟩
      have hω_facR : ω ∈ (ofFacets σR).facets := by
        rw [facets_def, Set.mem_ofPred_eq]
        exact (hR.isStackingSeq.isPure_ofFacets.isFacet_iff).mpr ⟨hωR.1, hωR.2.2⟩
      rw [hL.isStackingSeq.facets_ofFacets] at hω_facL
      rw [hR.isStackingSeq.facets_ofFacets] at hω_facR
      obtain ⟨i, rfl⟩ := hω_facL
      obtain ⟨j, hj_eq⟩ := hω_facR
      have hinj := hσ.isStackingSeq.injective hj_eq
      have hval := congrArg Fin.val hinj
      dsimp [σL, σR] at hval
      omega
    rw [hinc_split, Set.encard_union_eq hdisj_inc] at hnc1
    have hL_le : ((ofFacets σL).incidentFacets (d + 1) ρ).encard ≤ 1 := by
      calc ((ofFacets σL).incidentFacets (d + 1) ρ).encard
          ≤ ((ofFacets σL).incidentFacets (d + 1) ρ).encard +
            ((ofFacets σR).incidentFacets (d + 1) ρ).encard := le_self_add
        _ = 1 := hnc1
    by_cases hL1 : ((ofFacets σL).incidentFacets (d + 1) ρ).encard = 1
    · left
      refine ⟨?_, hne_η⟩
      rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq, isBoundaryRidge_iff, isRidge_iff]
      refine ⟨⟨?_, hρcard⟩, hL1⟩
      obtain ⟨ω, hω⟩ := Set.nonempty_of_encard_ne_zero (by rw [hL1]; exact one_ne_zero)
      obtain ⟨_, i, hωi⟩ := mem_ofFacets_iff.mp (mem_incidentFacets_iff.mp hω).1
      exact mem_ofFacets_iff.mpr
        ⟨Finset.card_pos.mp (by omega), i, (mem_incidentFacets_iff.mp hω).2.1.trans hωi⟩
    · right
      have hL0 : ((ofFacets σL).incidentFacets (d + 1) ρ).encard = 0 :=
        Order.lt_one_iff.mp (lt_of_le_of_ne hL_le hL1)
      have hR1 : ((ofFacets σR).incidentFacets (d + 1) ρ).encard = 1 := by
        rwa [hL0, zero_add] at hnc1
      refine ⟨?_, hne_η⟩
      rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq, isBoundaryRidge_iff, isRidge_iff]
      refine ⟨⟨?_, hρcard⟩, hR1⟩
      obtain ⟨ω, hω⟩ := Set.nonempty_of_encard_ne_zero (by rw [hR1]; exact one_ne_zero)
      obtain ⟨_, j, hωj⟩ := mem_ofFacets_iff.mp (mem_incidentFacets_iff.mp hω).1
      exact mem_ofFacets_iff.mpr
        ⟨Finset.card_pos.mp (by omega), j, (mem_incidentFacets_iff.mp hω).2.1.trans hωj⟩
  · rintro (⟨hρL_fac, hne_η⟩ | ⟨hρR_fac, hne_η⟩)
    · rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq, isBoundaryRidge_iff, isRidge_iff]
        at hρL_fac
      obtain ⟨⟨hρL, hρcard⟩, hL1⟩ := hρL_fac
      have hR0 : (ofFacets σR).incidentFacets (d + 1) ρ = ∅ := by
        by_contra hne_empty
        obtain ⟨ω, hω⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
        obtain ⟨_, j, hωj⟩ := mem_ofFacets_iff.mp (mem_incidentFacets_iff.mp hω).1
        have hρR : ρ ∈ ofFacets σR := mem_ofFacets_iff.mpr
          ⟨Finset.card_pos.mp (by omega), j, (mem_incidentFacets_iff.mp hω).2.1.trans hωj⟩
        have hρ_sub_V : (ρ : Set ι) ⊆ (ofFacets σL).vertices ∩ (ofFacets σR).vertices :=
          fun x hx ↦ ⟨mem_vertices_of_mem hρL hx, mem_vertices_of_mem hρR hx⟩
        rw [hV_inter, ← hη_coe] at hρ_sub_V
        exact hne_η (Finset.eq_of_subset_of_card_le hρ_sub_V (by omega))
      refine ⟨⟨?_, hρcard⟩, ?_⟩
      · obtain ⟨hρ_ne, i, hρi⟩ := mem_ofFacets_iff.mp hρL
        exact mem_ofFacets_iff.mpr ⟨hρ_ne, ⟨i.1, by omega⟩, hρi⟩
      · rw [hinc_split, hR0, Set.union_empty, hL1]
    · rw [facets_pseudomanifoldBoundary, Set.mem_ofPred_eq, isBoundaryRidge_iff, isRidge_iff]
        at hρR_fac
      obtain ⟨⟨hρR, hρcard⟩, hR1⟩ := hρR_fac
      have hL0 : (ofFacets σL).incidentFacets (d + 1) ρ = ∅ := by
        by_contra hne_empty
        obtain ⟨ω, hω⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
        obtain ⟨_, i, hωi⟩ := mem_ofFacets_iff.mp (mem_incidentFacets_iff.mp hω).1
        have hρL : ρ ∈ ofFacets σL := mem_ofFacets_iff.mpr
          ⟨Finset.card_pos.mp (by omega), i, (mem_incidentFacets_iff.mp hω).2.1.trans hωi⟩
        have hρ_sub_V : (ρ : Set ι) ⊆ (ofFacets σL).vertices ∩ (ofFacets σR).vertices :=
          fun x hx ↦ ⟨mem_vertices_of_mem hρL hx, mem_vertices_of_mem hρR hx⟩
        rw [hV_inter, ← hη_coe] at hρ_sub_V
        exact hne_η (Finset.eq_of_subset_of_card_le hρ_sub_V (by omega))
      refine ⟨⟨?_, hρcard⟩, ?_⟩
      · obtain ⟨hρ_ne, j, hρj⟩ := mem_ofFacets_iff.mp hρR
        exact mem_ofFacets_iff.mpr ⟨hρ_ne, ⟨k + j.1, by omega⟩, hρj⟩
      · rw [hinc_split, hL0, Set.empty_union, hR1]

/-- Precomplex form of the boundary split decomposition across `1 ≤ k < m`:
`((ofFacets σ).pseudomanifoldBoundary (d + 1)) = S₀.deleteFacets {η} ⊔ S₁.deleteFacets {η}`. -/
theorem IsLinearStackingSeq.pseudomanifoldBoundary_eq_sup_deleteFacets
    {d m : ℕ} {σ : Fin m → Finset ι} (hσ : IsLinearStackingSeq (d + 1) σ)
    {k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m) :
    let σL : Fin k → Finset ι := fun i ↦ σ ⟨i.1, by omega⟩
    let σR : Fin (m - k) → Finset ι := fun j ↦ σ ⟨k + j.1, by omega⟩
    let S₀ := (ofFacets σL).pseudomanifoldBoundary (d + 1)
    let S₁ := (ofFacets σR).pseudomanifoldBoundary (d + 1)
    ∃ η : Finset ι,
      (η : Set ι) = (σ ⟨k - 1, by omega⟩ : Set ι) ∩ (σ ⟨k, hkm⟩ : Set ι) ∧
      η ∈ S₀.facets ∧ η ∈ S₁.facets ∧
      (ofFacets σ).pseudomanifoldBoundary (d + 1) =
        S₀.deleteFacets {η} ⊔ S₁.deleteFacets {η} := by
  intro σL σR S₀ S₁
  obtain ⟨η, hη_coe, hη_S₀, hη_S₁, _, hfacets⟩ :=
    hσ.facets_pseudomanifoldBoundary_split hk0 hkm
  refine ⟨η, hη_coe, hη_S₀, hη_S₁, ?_⟩
  ext τ
  have hfinB : ((ofFacets σ).pseudomanifoldBoundary (d + 1)).faces.Finite :=
    hσ.isStackingSeq.isStackedSphere.finite_faces
  have hS₀_eq :
      (ofFacets (fun r : Fin (k - 1 - 0 + 1) ↦ σ ⟨0 + r.1, by omega⟩)).pseudomanifoldBoundary
        (d + 1) = S₀ := by
    have hof : ofFacets (fun r : Fin (k - 1 - 0 + 1) ↦ σ ⟨0 + r.1, by omega⟩) = ofFacets σL := by
      ext ω
      change ω ∈ ofFacets (fun r : Fin (k - 1 - 0 + 1) ↦ σ ⟨0 + r.1, by omega⟩) ↔
        ω ∈ ofFacets σL
      rw [mem_ofFacets_iff, mem_ofFacets_iff]
      refine ⟨fun ⟨hne, r, hωr⟩ ↦ ⟨hne, ⟨r.1, by omega⟩, by simpa [σL] using hωr⟩,
        fun ⟨hne, i, hωi⟩ ↦ ⟨hne, ⟨i.1, by omega⟩, by simpa [σL] using hωi⟩⟩
    rw [hof]
  have hS₁_eq :
      (ofFacets (fun r : Fin (m - 1 - k + 1) ↦ σ ⟨k + r.1, by omega⟩)).pseudomanifoldBoundary
        (d + 1) = S₁ := by
    have hof : ofFacets (fun r : Fin (m - 1 - k + 1) ↦ σ ⟨k + r.1, by omega⟩) = ofFacets σR := by
      ext ω
      change ω ∈ ofFacets (fun r : Fin (m - 1 - k + 1) ↦ σ ⟨k + r.1, by omega⟩) ↔
        ω ∈ ofFacets σR
      rw [mem_ofFacets_iff, mem_ofFacets_iff]
      refine ⟨fun ⟨hne, r, hωr⟩ ↦ ⟨hne, ⟨r.1, by omega⟩, by simpa [σR] using hωr⟩,
        fun ⟨hne, j, hωj⟩ ↦ ⟨hne, ⟨j.1, by omega⟩, by simpa [σR] using hωj⟩⟩
    rw [hof]
  have hfinS₀ : S₀.faces.Finite := by
    rw [← hS₀_eq]
    exact (hσ.slice 0 (k - 1) (by omega)
      (by omega)).isLinearStackedSphere.isStackedSphere.finite_faces
  have hfinS₁ : S₁.faces.Finite := by
    rw [← hS₁_eq]
    exact (hσ.slice k (m - 1) (by omega)
      (by omega)).isLinearStackedSphere.isStackedSphere.finite_faces
  have hfinL : (S₀.deleteFacets {η}).faces.Finite :=
    hfinS₀.subset (deleteFacets_le_self S₀ {η})
  have hfinR : (S₁.deleteFacets {η}).faces.Finite :=
    hfinS₁.subset (deleteFacets_le_self S₁ {η})
  change τ ∈ (ofFacets σ).pseudomanifoldBoundary (d + 1) ↔
    τ ∈ S₀.deleteFacets {η} ⊔ S₁.deleteFacets {η}
  rw [mem_sup, mem_iff_exists_mem_facets_of_finite_faces hfinB, hfacets,
    mem_iff_exists_mem_facets_of_finite_faces hfinL,
    mem_iff_exists_mem_facets_of_finite_faces hfinR, facets_deleteFacets, facets_deleteFacets]
  simp only [Set.mem_union]
  constructor
  · rintro ⟨hτ_ne, ω, hω | hω, hτω⟩
    · left; exact ⟨hτ_ne, ω, hω, hτω⟩
    · right; exact ⟨hτ_ne, ω, hω, hτω⟩
  · rintro (⟨hτ_ne, ω, hω, hτω⟩ | ⟨hτ_ne, ω, hω, hτω⟩)
    · exact ⟨hτ_ne, ω, Or.inl hω, hτω⟩
    · exact ⟨hτ_ne, ω, Or.inr hω, hτω⟩

end SlicingAndSplitting

/-! ### 3. Eight-Vertex Linear versus Branched Stacked $2$-Sphere Models -/

section EightVertexModels

/-- Sliding-window $3$-dimensional stacking sequence `σ_i = {i, i + 1, i + 2, i + 3}` on `Fin 8`. -/
def slidingWindowSeq8 : Fin 5 → Finset (Fin 8)
  | 0 => {0, 1, 2, 3}
  | 1 => {1, 2, 3, 4}
  | 2 => {2, 3, 4, 5}
  | 3 => {3, 4, 5, 6}
  | 4 => {4, 5, 6, 7}

@[simp]
theorem slidingWindowSeq8_zero : slidingWindowSeq8 0 = {0, 1, 2, 3} := by rfl

@[simp]
theorem slidingWindowSeq8_one : slidingWindowSeq8 1 = {1, 2, 3, 4} := by rfl

@[simp]
theorem slidingWindowSeq8_two : slidingWindowSeq8 2 = {2, 3, 4, 5} := by rfl

@[simp]
theorem slidingWindowSeq8_three : slidingWindowSeq8 3 = {3, 4, 5, 6} := by rfl

@[simp]
theorem slidingWindowSeq8_four : slidingWindowSeq8 4 = {4, 5, 6, 7} := by rfl

/-- The sliding-window linear stacked $2$-sphere on `Fin 8` with `12` triangular facets. -/
def slidingWindow8 : PreAbstractSimplicialComplex (Fin 8) :=
  (ofFacets slidingWindowSeq8).pseudomanifoldBoundary 3

@[simp]
theorem slidingWindow8_def :
    slidingWindow8 = (ofFacets slidingWindowSeq8).pseudomanifoldBoundary 3 := by
  rfl

/-- Star-branched $3$-dimensional stacking sequence on `Fin 8` with central tetrahedron
`{0, 1, 2, 3}` and four leaf tetrahedra around apices `4, 5, 6, 7`. -/
def starBranchedSeq8 : Fin 5 → Finset (Fin 8)
  | 0 => {0, 1, 2, 3}
  | 1 => {1, 2, 3, 4}
  | 2 => {0, 2, 3, 5}
  | 3 => {0, 1, 3, 6}
  | 4 => {0, 1, 2, 7}

@[simp]
theorem starBranchedSeq8_zero : starBranchedSeq8 0 = {0, 1, 2, 3} := by rfl

@[simp]
theorem starBranchedSeq8_one : starBranchedSeq8 1 = {1, 2, 3, 4} := by rfl

@[simp]
theorem starBranchedSeq8_two : starBranchedSeq8 2 = {0, 2, 3, 5} := by rfl

@[simp]
theorem starBranchedSeq8_three : starBranchedSeq8 3 = {0, 1, 3, 6} := by rfl

@[simp]
theorem starBranchedSeq8_four : starBranchedSeq8 4 = {0, 1, 2, 7} := by rfl

/-- The star-branched ($K_{1,4}$-dual-tree) stacked $2$-sphere on `Fin 8` with `12` facets. -/
def starBranched8 : PreAbstractSimplicialComplex (Fin 8) :=
  (ofFacets starBranchedSeq8).pseudomanifoldBoundary 3

@[simp]
theorem starBranched8_def :
    starBranched8 = (ofFacets starBranchedSeq8).pseudomanifoldBoundary 3 := by
  rfl

private lemma isStackingSeq_of_fin5 {σ : Fin 5 → Finset (Fin 8)}
    (hcard : ∀ i : Fin 5, (σ i).card = 4)
    (hattach : ∀ j : Fin 5, 0 < j.1 → ∃ η : Finset (Fin 8),
      η.card = 3 ∧ η ⊆ σ j ∧ (∃ k : Fin 5, k < j ∧ η ⊆ σ k) ∧
      (∀ k : Fin 5, k < j → η ⊆ σ k → ∀ i : Fin 5, i < j → η ⊆ σ i → i = k) ∧
      (∀ k : Fin 5, k < j → σ k ∩ σ j ⊆ η)) :
    IsStackingSeq 3 σ := by
  rw [isStackingSeq_iff]
  refine ⟨by omega, hcard, fun j hj ↦ ?_⟩
  obtain ⟨η, hηc, hηj, ⟨k₀, hk₀j, hηk₀⟩, huniq, hinter⟩ := hattach j hj
  have hpure : (ofFacetsPrefix σ j).IsPure 3 := by
    rw [isPure_iff]
    intro ω hω
    obtain ⟨_, k, hkj, hωk⟩ := mem_ofFacetsPrefix_iff.mp hω
    exact ⟨σ k, mem_ofFacetsPrefix_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hcard k]; omega), k, hkj, Subset.rfl⟩, hωk, hcard k⟩
  refine ⟨η, ?_, hηc, ?_⟩
  · refine (hpure.isFreeFace_and_card_eq_iff_isBoundaryRidge.mpr ?_).1
    rw [isBoundaryRidge_iff, isRidge_iff]
    refine ⟨⟨mem_ofFacetsPrefix_iff.mpr
      ⟨Finset.card_pos.mp (by omega), k₀, hk₀j, hηk₀⟩, hηc⟩, ?_⟩
    have henc : (ofFacetsPrefix σ j).incidentFacets 3 η = {σ k₀} := by
      ext ω
      simp only [mem_incidentFacets_iff, mem_ofFacetsPrefix_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, k, hkj, hωk⟩, hηω, hωc⟩
        have hωeq : ω = σ k := Finset.eq_of_subset_of_card_le hωk (by rw [hcard, hωc])
        subst hωeq
        exact congrArg σ (huniq k₀ hk₀j hηk₀ k hkj hηω)
      · rintro rfl
        exact ⟨⟨Finset.card_pos.mp (by rw [hcard]; omega), k₀, hk₀j, Subset.rfl⟩, hηk₀, hcard k₀⟩
    rw [henc, Set.encard_singleton]
  · ext ω
    change ω ∈ ofFacetsPrefix σ j ∧ ω ∈ simplex (σ j) ↔ ω ∈ simplex η
    rw [mem_ofFacetsPrefix_iff, mem_simplex, mem_simplex]
    constructor
    · rintro ⟨⟨hω_ne, k, hkj, hωk⟩, ⟨_, hωj⟩⟩
      exact ⟨hω_ne, fun x hx ↦ hinter k hkj (Finset.mem_inter.mpr ⟨hωk hx, hωj hx⟩)⟩
    · rintro ⟨hω_ne, hωη⟩
      exact ⟨⟨hω_ne, k₀, hk₀j, hωη.trans hηk₀⟩, ⟨hω_ne, hωη.trans hηj⟩⟩

private lemma isLinearStackingSeq_slidingWindowSeq8 :
    IsLinearStackingSeq 3 slidingWindowSeq8 := by
  rw [isLinearStackingSeq_iff_finset]
  refine ⟨isStackingSeq_of_fin5 (fun i ↦ by fin_cases i <;> decide) (fun j hj ↦ ?_), fun i hi ↦ ?_⟩
  · fin_cases j
    · dsimp at hj; exact absurd hj (Nat.lt_irrefl 0)
    · exact ⟨{1, 2, 3}, by decide, by decide, ⟨0, by decide, by decide⟩,
        fun k hk h1 i hi h2 ↦ by fin_cases k <;> fin_cases i <;> revert hk h1 hi h2 <;> decide,
        fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
    · exact ⟨{2, 3, 4}, by decide, by decide, ⟨1, by decide, by decide⟩,
        fun k hk h1 i hi h2 ↦ by fin_cases k <;> fin_cases i <;> revert hk h1 hi h2 <;> decide,
        fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
    · exact ⟨{3, 4, 5}, by decide, by decide, ⟨2, by decide, by decide⟩,
        fun k hk h1 i hi h2 ↦ by fin_cases k <;> fin_cases i <;> revert hk h1 hi h2 <;> decide,
        fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
    · exact ⟨{4, 5, 6}, by decide, by decide, ⟨3, by decide, by decide⟩,
        fun k hk h1 i hi h2 ↦ by fin_cases k <;> fin_cases i <;> revert hk h1 hi h2 <;> decide,
        fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · have hi4 : i < 4 := by omega
    interval_cases i <;> clear hi4 <;> decide +revert

/-- `slidingWindow8` is a linear stacked $2$-sphere on `Fin 8`. -/
theorem isLinearStackedSphere_slidingWindow8 :
    slidingWindow8.IsLinearStackedSphere 2 :=
  isLinearStackingSeq_slidingWindowSeq8.isLinearStackedSphere

private lemma isStackingSeq_starBranchedSeq8 :
    IsStackingSeq 3 starBranchedSeq8 := by
  refine isStackingSeq_of_fin5 (fun i ↦ by fin_cases i <;> decide) (fun j hj ↦ ?_)
  fin_cases j
  · dsimp at hj; exact absurd hj (Nat.lt_irrefl 0)
  · exact ⟨{1, 2, 3}, by decide, by decide, ⟨0, by decide, by decide⟩,
      fun k hk h1 i hi h2 ↦ by fin_cases k <;> fin_cases i <;> revert hk h1 hi h2 <;> decide,
      fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨{0, 2, 3}, by decide, by decide, ⟨0, by decide, by decide⟩,
      fun k hk h1 i hi h2 ↦ by fin_cases k <;> fin_cases i <;> revert hk h1 hi h2 <;> decide,
      fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨{0, 1, 3}, by decide, by decide, ⟨0, by decide, by decide⟩,
      fun k hk h1 i hi h2 ↦ by fin_cases k <;> fin_cases i <;> revert hk h1 hi h2 <;> decide,
      fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨{0, 1, 2}, by decide, by decide, ⟨0, by decide, by decide⟩,
      fun k hk h1 i hi h2 ↦ by fin_cases k <;> fin_cases i <;> revert hk h1 hi h2 <;> decide,
      fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩

/-- `starBranched8` is a stacked $2$-sphere on `Fin 8`. -/
theorem isStackedSphere_starBranched8 :
    starBranched8.IsStackedSphere 2 :=
  isStackingSeq_starBranchedSeq8.isStackedSphere

/-- `starBranched8` is *not* a linear stacked $2$-sphere: its $1$-skeleton has four vertices of
degree `3` (`4, 5, 6, 7`), whereas any linear stacked $2$-sphere on `8` vertices has a $5$-vertex
path dual tree and hence at most two vertices of degree `3`. -/
theorem not_isLinearStackedSphere_starBranched8 :
    ¬ starBranched8.IsLinearStackedSphere 2 := by
  intro hlin
  obtain ⟨m, τ, hτ, hEq⟩ := hlin.exists_linearStackingSeq
  have hV_star : starBranched8.vertices.ncard = 8 := by
    rw [starBranched8, isStackingSeq_starBranchedSeq8.ncard_vertices_pseudomanifoldBoundary
      (by omega)]
  have hV_τ : starBranched8.vertices.ncard = 2 + m + 1 := by
    rw [hEq, hτ.isStackingSeq.ncard_vertices_pseudomanifoldBoundary (by omega)]
  have hm5 : m = 5 := by omega
  subst hm5
  have hGτ : seqDualGraph 3 τ = SimpleGraph.pathGraph 5 := hτ.seqDualGraph_eq_pathGraph (by omega)
  let deg3 := {x : Fin 8 | x ∈ starBranched8.vertices ∧
    (starBranched8.oneSkeleton.neighborSet x).ncard = 3}
  let leaves := {i : Fin 5 | ((seqDualGraph 3 τ).neighborSet i).ncard = 1}
  have hdeg3_eq : deg3 = {x : Fin 8 | x ∈ ((ofFacets τ).pseudomanifoldBoundary 3).vertices ∧
      (((ofFacets τ).pseudomanifoldBoundary 3).oneSkeleton.neighborSet x).ncard = 3} := by
    simp only [deg3, hEq]
  have hcard_deg3 : deg3.ncard = leaves.ncard := by
    rw [hdeg3_eq]
    refine (Set.ncard_congr
      (fun (i : Fin 5) (hi : i ∈ leaves) ↦
        (hτ.isStackingSeq.leafApexEquiv (by omega) (by omega) ⟨i, hi⟩).1)
      (fun (i : Fin 5) (hi : i ∈ leaves) ↦
        (hτ.isStackingSeq.leafApexEquiv (by omega) (by omega) ⟨i, hi⟩).2)
      ?_ ?_).symm
    · intro i j hi hj h
      have h' : hτ.isStackingSeq.leafApex hi = hτ.isStackingSeq.leafApex hj := by
        simpa only [IsStackingSeq.leafApexEquiv_apply] using h
      exact hτ.isStackingSeq.leafApex_injective hi hj h'
    · intro x hx
      refine ⟨((hτ.isStackingSeq.leafApexEquiv (by omega) (by omega)).symm ⟨x, hx⟩).1,
        ((hτ.isStackingSeq.leafApexEquiv (by omega) (by omega)).symm ⟨x, hx⟩).2, ?_⟩
      simpa only [IsStackingSeq.leafApexEquiv_apply] using
        hτ.isStackingSeq.leafApex_leafApexEquiv_symm (by omega) (by omega) ⟨x, hx⟩
  have hleaves_sub : leaves ⊆ ({0, 4} : Set (Fin 5)) := by
    intro i hi
    simp only [leaves, hGτ, Set.mem_ofPred_eq] at hi
    fin_cases i
    · simp
    · dsimp at hi
      have hsub : ({0, 2} : Set (Fin 5)) ⊆ (SimpleGraph.pathGraph 5).neighborSet 1 := by
        intro u hu
        rcases hu with rfl | rfl <;> simp [SimpleGraph.pathGraph_adj]
      have hge := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair (by decide), hi] at hge
      omega
    · dsimp at hi
      have hsub : ({1, 3} : Set (Fin 5)) ⊆ (SimpleGraph.pathGraph 5).neighborSet 2 := by
        intro u hu
        rcases hu with rfl | rfl <;> simp [SimpleGraph.pathGraph_adj]
      have hge := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair (by decide), hi] at hge
      omega
    · dsimp at hi
      have hsub : ({2, 4} : Set (Fin 5)) ⊆ (SimpleGraph.pathGraph 5).neighborSet 3 := by
        intro u hu
        rcases hu with rfl | rfl <;> simp [SimpleGraph.pathGraph_adj]
      have hge := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair (by decide), hi] at hge
      omega
    · simp
  have hleaves_le : leaves.ncard ≤ 2 := by
    calc leaves.ncard ≤ ({0, 4} : Set (Fin 5)).ncard :=
          Set.ncard_le_ncard hleaves_sub (Set.toFinite _)
      _ = 2 := Set.ncard_pair (by decide)
  have hfour_sub : ({4, 5, 6, 7} : Set (Fin 8)) ⊆ deg3 := by
    intro x hx
    simp only [deg3, starBranched8, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rw [isStackingSeq_starBranchedSeq8.vertices_pseudomanifoldBoundary_eq (by omega)]
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_vertices_of_mem
          (mem_ofFacets_iff.mpr ⟨Finset.singleton_nonempty 4, ⟨1, by decide⟩, by decide⟩)
          (Finset.mem_singleton_self 4)
      · exact mem_vertices_of_mem
          (mem_ofFacets_iff.mpr ⟨Finset.singleton_nonempty 5, ⟨2, by decide⟩, by decide⟩)
          (Finset.mem_singleton_self 5)
      · exact mem_vertices_of_mem
          (mem_ofFacets_iff.mpr ⟨Finset.singleton_nonempty 6, ⟨3, by decide⟩, by decide⟩)
          (Finset.mem_singleton_self 6)
      · exact mem_vertices_of_mem
          (mem_ofFacets_iff.mpr ⟨Finset.singleton_nonempty 7, ⟨4, by decide⟩, by decide⟩)
          (Finset.mem_singleton_self 7)
    · rcases hx with rfl | rfl | rfl | rfl
      · have hleaf1 : ((seqDualGraph 3 starBranchedSeq8).neighborSet 1).ncard = 1 := by
          have heq : (seqDualGraph 3 starBranchedSeq8).neighborSet 1 = {0} := by
            ext k
            rw [SimpleGraph.mem_neighborSet, seqDualGraph_adj_finset, Set.mem_singleton_iff]
            fin_cases k <;> decide
          rw [heq, Set.ncard_singleton]
        have hapex1 : isStackingSeq_starBranchedSeq8.leafApex hleaf1 = 4 := by
          rw [isStackingSeq_starBranchedSeq8.leafApex_eq_iff]
          refine ⟨by decide, fun j hadj ↦ ?_⟩
          rw [seqDualGraph_adj_finset] at hadj
          fin_cases j <;> revert hadj <;> decide
        simpa [hapex1] using
          isStackingSeq_starBranchedSeq8.ncard_neighborSet_oneSkeleton_leafApex (by omega) hleaf1
      · have hleaf2 : ((seqDualGraph 3 starBranchedSeq8).neighborSet 2).ncard = 1 := by
          have heq : (seqDualGraph 3 starBranchedSeq8).neighborSet 2 = {0} := by
            ext k
            rw [SimpleGraph.mem_neighborSet, seqDualGraph_adj_finset, Set.mem_singleton_iff]
            fin_cases k <;> decide
          rw [heq, Set.ncard_singleton]
        have hapex2 : isStackingSeq_starBranchedSeq8.leafApex hleaf2 = 5 := by
          rw [isStackingSeq_starBranchedSeq8.leafApex_eq_iff]
          refine ⟨by decide, fun j hadj ↦ ?_⟩
          rw [seqDualGraph_adj_finset] at hadj
          fin_cases j <;> revert hadj <;> decide
        simpa [hapex2] using
          isStackingSeq_starBranchedSeq8.ncard_neighborSet_oneSkeleton_leafApex (by omega) hleaf2
      · have hleaf3 : ((seqDualGraph 3 starBranchedSeq8).neighborSet 3).ncard = 1 := by
          have heq : (seqDualGraph 3 starBranchedSeq8).neighborSet 3 = {0} := by
            ext k
            rw [SimpleGraph.mem_neighborSet, seqDualGraph_adj_finset, Set.mem_singleton_iff]
            fin_cases k <;> decide
          rw [heq, Set.ncard_singleton]
        have hapex3 : isStackingSeq_starBranchedSeq8.leafApex hleaf3 = 6 := by
          rw [isStackingSeq_starBranchedSeq8.leafApex_eq_iff]
          refine ⟨by decide, fun j hadj ↦ ?_⟩
          rw [seqDualGraph_adj_finset] at hadj
          fin_cases j <;> revert hadj <;> decide
        simpa [hapex3] using
          isStackingSeq_starBranchedSeq8.ncard_neighborSet_oneSkeleton_leafApex (by omega) hleaf3
      · have hleaf4 : ((seqDualGraph 3 starBranchedSeq8).neighborSet 4).ncard = 1 := by
          have heq : (seqDualGraph 3 starBranchedSeq8).neighborSet 4 = {0} := by
            ext k
            rw [SimpleGraph.mem_neighborSet, seqDualGraph_adj_finset, Set.mem_singleton_iff]
            fin_cases k <;> decide
          rw [heq, Set.ncard_singleton]
        have hapex4 : isStackingSeq_starBranchedSeq8.leafApex hleaf4 = 7 := by
          rw [isStackingSeq_starBranchedSeq8.leafApex_eq_iff]
          refine ⟨by decide, fun j hadj ↦ ?_⟩
          rw [seqDualGraph_adj_finset] at hadj
          fin_cases j <;> revert hadj <;> decide
        simpa [hapex4] using
          isStackingSeq_starBranchedSeq8.ncard_neighborSet_oneSkeleton_leafApex (by omega) hleaf4
  have hdeg3_ge : 4 ≤ deg3.ncard := by
    calc 4 = ({4, 5, 6, 7} : Set (Fin 8)).ncard := by
          rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
            Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
            Set.ncard_pair (by decide)]
      _ ≤ deg3.ncard := Set.ncard_le_ncard hfour_sub (Set.toFinite _)
  omega

/-- Reordering `slidingWindowSeq8` from its interior midpoint `(2, 1, 3, 0, 4)` yields a valid
stacking sequence generating `slidingWindow8` that is *not* a linear stacking sequence. -/
theorem midpointReordered8_not_isLinearStackingSeq :
    let π : Fin 5 ≃ Fin 5 :=
      { toFun := ![2, 1, 3, 0, 4]
        invFun := ![3, 1, 0, 2, 4]
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun i ↦ by fin_cases i <;> decide }
    IsStackingSeq 3 (slidingWindowSeq8 ∘ π) ∧
      ((ofFacets (slidingWindowSeq8 ∘ π)).pseudomanifoldBoundary 3 = slidingWindow8) ∧
      ¬ IsLinearStackingSeq 3 (slidingWindowSeq8 ∘ π) := by
  intro π
  have hgrow : (seqDualGraph 3 slidingWindowSeq8).IsTreeGrowing π := by
    rw [isLinearStackingSeq_slidingWindowSeq8.seqDualGraph_eq_pathGraph (by omega),
      SimpleGraph.isTreeGrowing_iff_exists_lt_adj]
    intro j hj
    fin_cases j
    · dsimp at hj; exact absurd hj (Nat.lt_irrefl 0)
    · exact ⟨0, by decide, by simp [π, SimpleGraph.pathGraph_adj]⟩
    · exact ⟨0, by decide, by simp [π, SimpleGraph.pathGraph_adj]⟩
    · exact ⟨1, by decide, by simp [π, SimpleGraph.pathGraph_adj]⟩
    · exact ⟨2, by decide, by simp [π, SimpleGraph.pathGraph_adj]⟩
  refine ⟨isLinearStackingSeq_slidingWindowSeq8.isStackingSeq.isStackingSeq_comp_of_isTreeGrowing
    hgrow, ?_, ?_⟩
  · rw [ofFacets_comp_equiv, slidingWindow8]
  · intro hlin
    obtain ⟨_, hnc⟩ := hlin.step_adj (i := 1) (by omega)
    have hval : (slidingWindowSeq8 (π ⟨1, by omega⟩) ∩
        slidingWindowSeq8 (π ⟨2, by omega⟩)).card = 3 := by
      rw [← Set.ncard_coe_finset, Finset.coe_inter]
      exact hnc
    revert hval
    decide

end EightVertexModels

end PreAbstractSimplicialComplex

end
