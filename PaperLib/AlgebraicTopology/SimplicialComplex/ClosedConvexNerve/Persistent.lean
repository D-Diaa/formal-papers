/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ClosedConvexNerve.Homotopy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Homotopy.Equiv

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.Order.Chain
import TauCeti.Topology.Homotopy.HomotopyEquiv

/-!
# Persistent Closed Convex Nerve Theorem via Mayer-Vietoris Blowups

Constructs the ambient Euclidean simplicial realization `finsetSimplicialRealization`, the
canonical homeomorphism `finsetNerveRealizationHomeomorph` identifying
`Realization (finsetNerveComplex I U)` with `finsetNerveEuclideanRealization I U`, and the
Mayer-Vietoris / persistent nerve blowup space `closedConvexNerveBlowup I U` inside
`V × EuclideanSpace ℝ I`. Proves that both coordinate projections `closedConvexNerveBlowupFst`
and `closedConvexNerveBlowupSnd` are homotopy equivalences under closedness and convexity,
yielding the strictly natural persistent closed convex nerve span diagram
`persistent_closedConvexNerve_span`, together with non-vacuity and convexity-sharpness witnesses
under standard Lean axioms.

## Main declarations

- `AbstractSimplicialComplex.finsetSimplicialRealization`,
  `AbstractSimplicialComplex.finsetSimplicialRealization_def`,
  `AbstractSimplicialComplex.mem_finsetSimplicialRealization_iff`,
  `AbstractSimplicialComplex.finsetSimplicialRealization_mono`.
- `AbstractSimplicialComplex.finsetNerveEuclideanRealization`,
  `AbstractSimplicialComplex.finsetNerveEuclideanRealization_def`,
  `AbstractSimplicialComplex.mem_finsetNerveEuclideanRealization_iff`,
  `AbstractSimplicialComplex.finsetNerveEuclideanRealization_mono`,
  `AbstractSimplicialComplex.finsetNerveRealizationHomeomorph`,
  `AbstractSimplicialComplex.finsetNerveRealizationHomeomorph_apply_coord`,
  `AbstractSimplicialComplex.finsetNerveRealizationHomeomorph_apply_active`,
  `AbstractSimplicialComplex.finsetNerveRealizationHomeomorph_symm_apply_coord`.
- `AbstractSimplicialComplex.closedConvexNerveBlowup`,
  `AbstractSimplicialComplex.closedConvexNerveBlowup_def`,
  `AbstractSimplicialComplex.mem_closedConvexNerveBlowup_iff`,
  `AbstractSimplicialComplex.closedConvexNerveBlowup_mono`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupFst`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupFst_apply_val`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupSnd`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupSnd_apply_val`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupFst_naturality`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupSnd_naturality`.
- `AbstractSimplicialComplex.closedConvexNerveBlowupSndHomotopyEquiv`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupSndHomotopyEquiv_toFun`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupSnd_homotopic_comp_fst`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupFstHomotopyEquiv`,
  `AbstractSimplicialComplex.closedConvexNerveBlowupFstHomotopyEquiv_toFun`,
  `AbstractSimplicialComplex.persistent_closedConvexNerve_span`.
- `AbstractSimplicialComplex.closedConvexNerveBlowup_twoInterval_nonempty`,
  `AbstractSimplicialComplex.not_homotopyEquiv_biUnion_finsetNerveEuclideanRealization_twoPoint`.
-/

public section

noncomputable section

open ContinuousMap Set TauCeti TauCeti.SetLike
open scoped Topology

namespace AbstractSimplicialComplex

/-! ### 1. Ambient Euclidean Simplicial Realization for Finite Index Sets -/

section EuclideanRealization

variable {ι V : Type*}

/-- Ambient Euclidean realization of a simplicial complex `Q` on a finite index set `I : Finset ι`
inside `EuclideanSpace ℝ I`. -/
@[expose]
def finsetSimplicialRealization (I : Finset ι) (Q : PreAbstractSimplicialComplex ι) :
    Set (EuclideanSpace ℝ I) :=
  { w : EuclideanSpace ℝ I |
    (∀ j : I, 0 ≤ w j) ∧ (∑ j : I, w j = 1) ∧
      (@Finset.filter I (fun j : I ↦ w j ≠ 0) (Classical.decPred _) Finset.univ).map
        ⟨Subtype.val, Subtype.val_injective⟩ ∈ Q }

/-- Definitional characterization of `AbstractSimplicialComplex.finsetSimplicialRealization`. -/
theorem finsetSimplicialRealization_def (I : Finset ι) (Q : PreAbstractSimplicialComplex ι) :
    finsetSimplicialRealization I Q =
      { w : EuclideanSpace ℝ I |
        (∀ j : I, 0 ≤ w j) ∧ (∑ j : I, w j = 1) ∧
          (@Finset.filter I (fun j : I ↦ w j ≠ 0) (Classical.decPred _) Finset.univ).map
            ⟨Subtype.val, Subtype.val_injective⟩ ∈ Q } :=
  rfl

/-- Membership characterization for `AbstractSimplicialComplex.finsetSimplicialRealization`. -/
@[simp, grind =]
theorem mem_finsetSimplicialRealization_iff (I : Finset ι) (Q : PreAbstractSimplicialComplex ι)
    (w : EuclideanSpace ℝ I) :
    w ∈ finsetSimplicialRealization I Q ↔
      (∀ j : I, 0 ≤ w j) ∧ (∑ j : I, w j = 1) ∧
        (@Finset.filter I (fun j : I ↦ w j ≠ 0) (Classical.decPred _) Finset.univ).map
          ⟨Subtype.val, Subtype.val_injective⟩ ∈ Q :=
  Iff.rfl

/-- Monotonicity of `finsetSimplicialRealization` in the underlying simplicial complex. -/
theorem finsetSimplicialRealization_mono (I : Finset ι) {Q₁ Q₂ : PreAbstractSimplicialComplex ι}
    (hQ : Q₁ ≤ Q₂) :
    finsetSimplicialRealization I Q₁ ⊆ finsetSimplicialRealization I Q₂ :=
  fun _ hw ↦ ⟨hw.1, hw.2.1, hQ hw.2.2⟩

/-- Ambient Euclidean realization of the nerve `PreAbstractSimplicialComplex.finsetNerve I U`
inside `EuclideanSpace ℝ I`. -/
@[expose]
def finsetNerveEuclideanRealization (I : Finset ι) (U : ι → Set V) : Set (EuclideanSpace ℝ I) :=
  finsetSimplicialRealization I (PreAbstractSimplicialComplex.finsetNerve I U)

/-- Definitional identity for `AbstractSimplicialComplex.finsetNerveEuclideanRealization`. -/
theorem finsetNerveEuclideanRealization_def (I : Finset ι) (U : ι → Set V) :
    finsetNerveEuclideanRealization I U =
      finsetSimplicialRealization I (PreAbstractSimplicialComplex.finsetNerve I U) :=
  rfl

/-- Membership characterization for
`AbstractSimplicialComplex.finsetNerveEuclideanRealization`. -/
@[simp, grind =]
theorem mem_finsetNerveEuclideanRealization_iff (I : Finset ι) (U : ι → Set V)
    (w : EuclideanSpace ℝ I) :
    w ∈ finsetNerveEuclideanRealization I U ↔
      (∀ j : I, 0 ≤ w j) ∧ (∑ j : I, w j = 1) ∧
        (@Finset.filter I (fun j : I ↦ w j ≠ 0) (Classical.decPred _) Finset.univ).map
          ⟨Subtype.val, Subtype.val_injective⟩ ∈
          PreAbstractSimplicialComplex.finsetNerve I U :=
  Iff.rfl

/-- Monotonicity of `finsetNerveEuclideanRealization` under pointwise cover inclusions
`U i ⊆ W i` for `i ∈ I`. -/
theorem finsetNerveEuclideanRealization_mono (I : Finset ι) {U W : ι → Set V}
    (hUW : ∀ i ∈ I, U i ⊆ W i) :
    finsetNerveEuclideanRealization I U ⊆ finsetNerveEuclideanRealization I W := by
  refine finsetSimplicialRealization_mono I fun σ hσ ↦ ?_
  change σ ∈ PreAbstractSimplicialComplex.finsetNerve I U at hσ
  change σ ∈ PreAbstractSimplicialComplex.finsetNerve I W
  rw [PreAbstractSimplicialComplex.mem_finsetNerve_iff] at hσ ⊢
  rcases hσ with ⟨hne, hsub, x, hx⟩
  exact ⟨hne, hsub, x, Set.mem_iInter₂.mpr fun i hi ↦
    hUW i (hsub hi) (Set.mem_iInter₂.mp hx i hi)⟩

private lemma mem_supportFilter_iff {I : Finset ι} {w : EuclideanSpace ℝ I} {j : I} :
    j ∈ @Finset.filter I (fun k : I ↦ w k ≠ 0) (Classical.decPred _) Finset.univ ↔ w j ≠ 0 :=
  (@Finset.mem_filter I (fun k : I ↦ w k ≠ 0) (Classical.decPred _) Finset.univ j).trans
    (and_iff_right (Finset.mem_univ j))

private def nerveRealizationToEuclidean (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun j : I ↦
    @dite ℝ (U j.1).Nonempty (Classical.propDecidable _)
      (fun hj ↦ y.1 ⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hj⟩⟩)
      (fun _ ↦ 0)

private lemma nerveRealizationToEuclidean_apply (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) (j : I) :
    nerveRealizationToEuclidean I U y j =
      @dite ℝ (U j.1).Nonempty (Classical.propDecidable _)
        (fun hj ↦ y.1 ⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hj⟩⟩)
        (fun _ ↦ 0) :=
  rfl

private lemma nerveRealizationToEuclidean_mem (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) :
    nerveRealizationToEuclidean I U y ∈ finsetNerveEuclideanRealization I U := by
  classical
  have hfin_act : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  rw [mem_finsetNerveEuclideanRealization_iff]
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · rw [nerveRealizationToEuclidean_apply]
    split_ifs
    · exact Realization.nonneg _ y _
    · exact le_rfl
  · let eAct : { j : I // (U j.1).Nonempty } ≃
        (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
      { toFun := fun j ↦ ⟨j.1.1, mem_vertices_finsetNerve_iff.mpr ⟨j.1.2, j.2⟩⟩
        invFun := fun v ↦
          ⟨⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩,
            (mem_vertices_finsetNerve_iff.mp v.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsum_sub :
        (∑ j : I, nerveRealizationToEuclidean I U y j) =
          ∑ j : { j : I // (U j.1).Nonempty },
            y.1 ⟨j.1.1, mem_vertices_finsetNerve_iff.mpr ⟨j.1.2, j.2⟩⟩ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j : I ↦ (U j.1).Nonempty)
        (fun j : I ↦ nerveRealizationToEuclidean I U y j)]
      have hzero :
          (∑ j : { j : I // ¬ (U j.1).Nonempty },
            nerveRealizationToEuclidean I U y j.1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [nerveRealizationToEuclidean_apply]
          split_ifs with h
          · exact absurd h j.2
          · rfl
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [nerveRealizationToEuclidean_apply]
      split_ifs with h
      · rfl
      · exact absurd j.2 h
    rw [hsum_sub, Fintype.sum_equiv eAct
      (fun j ↦ y.1 ⟨j.1.1, mem_vertices_finsetNerve_iff.mpr ⟨j.1.2, j.2⟩⟩)
      (fun v ↦ y.1 v) (fun _ ↦ rfl)]
    simpa [Finsupp.sum_fintype] using Realization.sum_eq_one (finsetNerveComplex I U) y
  · obtain ⟨hne, x, hx⟩ := mem_finsetNerveComplex_iff.mp (support_mem (finsetNerveComplex I U) y)
    have hsupp_eq :
        (@Finset.filter I (fun j : I ↦ nerveRealizationToEuclidean I U y j ≠ 0)
          (Classical.decPred _) Finset.univ).map ⟨Subtype.val, Subtype.val_injective⟩ =
          y.1.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext i
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finsupp.mem_support_iff]
      constructor
      · rintro ⟨j, hjmem, rfl⟩
        have hjne : nerveRealizationToEuclidean I U y j ≠ 0 := (Finset.mem_filter.mp hjmem).2
        rw [nerveRealizationToEuclidean_apply] at hjne
        split_ifs at hjne with hj
        · exact ⟨⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hj⟩⟩, hjne, rfl⟩
        · exact absurd rfl hjne
      · rintro ⟨v, hvne, rfl⟩
        have hv := mem_vertices_finsetNerve_iff.mp v.2
        refine ⟨⟨v.1, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [nerveRealizationToEuclidean_apply]
        split_ifs with hj
        · exact hvne
        · exact absurd hv.2 hj
    rw [hsupp_eq, PreAbstractSimplicialComplex.mem_finsetNerve_iff]
    refine ⟨hne.map, ?_, x, ?_⟩
    · intro i hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hi
      exact (mem_vertices_finsetNerve_iff.mp v.2).1
    · refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
      exact Set.mem_iInter₂.mp hx v hv

private def euclideanToNerveFinsupp (I : Finset ι) (U : ι → Set V)
    (w : ↥(finsetNerveEuclideanRealization I U)) :
    (PreAbstractSimplicialComplex.finsetNerve I U).vertices →₀ ℝ := by
  classical
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  exact Finsupp.onFinset Finset.univ
    (fun v ↦ (w : EuclideanSpace ℝ I) ⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩)
    (fun _ _ ↦ Finset.mem_univ _)

private lemma euclideanToNerveFinsupp_apply (I : Finset ι) (U : ι → Set V)
    (w : ↥(finsetNerveEuclideanRealization I U))
    (v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    euclideanToNerveFinsupp I U w v =
      (w : EuclideanSpace ℝ I) ⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩ :=
  rfl

private lemma euclideanToNerveFinsupp_mem (I : Finset ι) (U : ι → Set V)
    (w : ↥(finsetNerveEuclideanRealization I U)) :
    euclideanToNerveFinsupp I U w ∈
      (standardGeometricComplex (finsetNerveComplex I U)).space := by
  classical
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  have hw := (mem_finsetNerveEuclideanRealization_iff I U w.1).mp w.2
  rcases hw with ⟨hnonneg, hsum_w, hnerve⟩
  rcases PreAbstractSimplicialComplex.mem_finsetNerve_iff.mp hnerve with ⟨hne_map, _, x, hx⟩
  have hzero_inactive : ∀ j : I, ¬ (U j.1).Nonempty → (w : EuclideanSpace ℝ I) j = 0 := by
    intro j hj
    by_contra hne
    have hj_mem : j.1 ∈ (@Finset.filter I (fun k : I ↦ (w : EuclideanSpace ℝ I) k ≠ 0)
        (Classical.decPred _) Finset.univ).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨j, mem_supportFilter_iff.mpr hne, rfl⟩
    exact hj ⟨x, Set.mem_iInter₂.mp hx j.1 hj_mem⟩
  let eAct : { j : I // (U j.1).Nonempty } ≃
      (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    { toFun := fun j ↦ ⟨j.1.1, mem_vertices_finsetNerve_iff.mpr ⟨j.1.2, j.2⟩⟩
      invFun := fun v ↦
        ⟨⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩,
          (mem_vertices_finsetNerve_iff.mp v.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_f : (euclideanToNerveFinsupp I U w).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp_rw [euclideanToNerveFinsupp_apply]
    rw [← Fintype.sum_equiv eAct
      (fun j : { j : I // (U j.1).Nonempty } ↦ (w : EuclideanSpace ℝ I) j.1)
      (fun v ↦ (w : EuclideanSpace ℝ I) ⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩)
      (fun _ ↦ rfl)]
    rw [← hsum_w, ← Fintype.sum_subtype_add_sum_subtype (fun j : I ↦ (U j.1).Nonempty)
      (fun j : I ↦ (w : EuclideanSpace ℝ I) j)]
    have h0 :
        (∑ j : { j : I // ¬ (U j.1).Nonempty }, (w : EuclideanSpace ℝ I) j.1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hzero_inactive j.1 j.2
    rw [h0, add_zero]
  have hsupp_map :
      (euclideanToNerveFinsupp I U w).support.map ⟨Subtype.val, Subtype.val_injective⟩ =
        (@Finset.filter I (fun j : I ↦ (w : EuclideanSpace ℝ I) j ≠ 0)
          (Classical.decPred _) Finset.univ).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext i
    simp only [Finset.mem_map, Finsupp.mem_support_iff, euclideanToNerveFinsupp_apply,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨v, hvne, rfl⟩
      exact ⟨⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvne⟩, rfl⟩
    · rintro ⟨j, hjmem, rfl⟩
      have hjne : (w : EuclideanSpace ℝ I) j ≠ 0 := (Finset.mem_filter.mp hjmem).2
      have hj_ne : (U j.1).Nonempty := by
        by_contra hempty
        exact hjne (hzero_inactive j hempty)
      exact ⟨⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hj_ne⟩⟩, hjne, rfl⟩
  have hsupp_ne : (euclideanToNerveFinsupp I U w).support.Nonempty := by
    rw [← Finset.map_nonempty (f := ⟨Subtype.val, Subtype.val_injective⟩), hsupp_map]
    exact hne_map
  have hsupp_mem : (euclideanToNerveFinsupp I U w).support ∈ finsetNerveComplex I U := by
    refine mem_finsetNerveComplex_iff.mpr ⟨hsupp_ne, x, Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    have hv_mem : v.1 ∈ (euclideanToNerveFinsupp I U w).support.map
        ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨v, hv, rfl⟩
    rw [hsupp_map] at hv_mem
    exact Set.mem_iInter₂.mp hx v.1 hv_mem
  refine mem_realization_iff.mpr ⟨(euclideanToNerveFinsupp I U w).support, hsupp_mem, ?_⟩
  have hsim := mem_standardSimplex_iff.mpr ⟨fun _ ↦ hnonneg _, hsum_f, Subset.rfl⟩
  convert hsim using 2
  convert Finset.coe_image

private def nerveRealizationEquiv (I : Finset ι) (U : ι → Set V) :
    Realization (finsetNerveComplex I U) ≃ ↥(finsetNerveEuclideanRealization I U) where
  toFun y := ⟨nerveRealizationToEuclidean I U y, nerveRealizationToEuclidean_mem I U y⟩
  invFun w := ⟨euclideanToNerveFinsupp I U w, euclideanToNerveFinsupp_mem I U w⟩
  left_inv y := by
    apply Subtype.ext
    ext v
    have hv := mem_vertices_finsetNerve_iff.mp v.2
    rw [euclideanToNerveFinsupp_apply]
    change nerveRealizationToEuclidean I U y ⟨v.1, hv.1⟩ = y.1 v
    rw [nerveRealizationToEuclidean_apply]
    split_ifs with h
    · rfl
    · exact absurd hv.2 h
  right_inv w := by
    apply Subtype.ext
    ext j
    change nerveRealizationToEuclidean I U
      ⟨euclideanToNerveFinsupp I U w, euclideanToNerveFinsupp_mem I U w⟩ j =
      (w : EuclideanSpace ℝ I) j
    rw [nerveRealizationToEuclidean_apply]
    split_ifs with hj
    · rfl
    · symm
      have hw := (mem_finsetNerveEuclideanRealization_iff I U w.1).mp w.2
      rcases hw with ⟨_, _, hnerve⟩
      rcases PreAbstractSimplicialComplex.mem_finsetNerve_iff.mp hnerve with ⟨_, _, x, hx⟩
      by_contra hne
      have hj_mem : j.1 ∈ (@Finset.filter I (fun k : I ↦ (w : EuclideanSpace ℝ I) k ≠ 0)
          (Classical.decPred _) Finset.univ).map ⟨Subtype.val, Subtype.val_injective⟩ :=
        Finset.mem_map.mpr ⟨j, mem_supportFilter_iff.mpr hne, rfl⟩
      exact hj ⟨x, Set.mem_iInter₂.mp hx j.1 hj_mem⟩

private lemma continuous_nerveRealizationEquiv (I : Finset ι) (U : ι → Set V) :
    Continuous (nerveRealizationEquiv I U) := by
  refine Continuous.subtype_mk ?_ _
  have hpi : Continuous fun y : Realization (finsetNerveComplex I U) ↦
      (nerveRealizationToEuclidean I U y).ofLp := by
    refine continuous_pi fun j ↦ ?_
    change Continuous fun y : Realization (finsetNerveComplex I U) ↦
      nerveRealizationToEuclidean I U y j
    by_cases hj : (U j.1).Nonempty
    · have heq : (fun y : Realization (finsetNerveComplex I U) ↦
          nerveRealizationToEuclidean I U y j) =
          fun y ↦ y.1 ⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hj⟩⟩ := by
        funext y
        rw [nerveRealizationToEuclidean_apply]
        split_ifs
        rfl
      rw [heq]
      exact (continuous_apply _).comp (continuous_realization_coe (finsetNerveComplex I U))
    · have heq : (fun y : Realization (finsetNerveComplex I U) ↦
          nerveRealizationToEuclidean I U y j) = fun _ ↦ (0 : ℝ) := by
        funext y
        rw [nerveRealizationToEuclidean_apply]
        split_ifs
        rfl
      rw [heq]
      exact continuous_const
  exact (PiLp.homeomorph 2 fun _ : I ↦ ℝ).symm.continuous.comp hpi

/-- Canonical homeomorphism identifying `Realization (finsetNerveComplex I U)` with the ambient
Euclidean realization `finsetNerveEuclideanRealization I U` in `EuclideanSpace ℝ I`. -/
def finsetNerveRealizationHomeomorph (I : Finset ι) (U : ι → Set V) :
    Realization (finsetNerveComplex I U) ≃ₜ ↥(finsetNerveEuclideanRealization I U) :=
  { nerveRealizationEquiv I U with
    continuous_toFun := continuous_nerveRealizationEquiv I U
    continuous_invFun := by
      have : CompactSpace (Realization (finsetNerveComplex I U)) :=
        (finsetNerveComplex I U).compactSpace_realization_of_finite_faces
          (finite_faces_finsetNerveComplex I U)
      exact (continuous_nerveRealizationEquiv I U).continuous_symm_of_equiv_compact_to_t2 }

/-- Coordinate formula for `finsetNerveRealizationHomeomorph`. -/
theorem finsetNerveRealizationHomeomorph_apply_coord (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) (j : I) :
    (finsetNerveRealizationHomeomorph I U y : EuclideanSpace ℝ I) j =
      @dite ℝ (U j.1).Nonempty (Classical.propDecidable _)
        (fun hj ↦ y.1 ⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hj⟩⟩)
        (fun _ ↦ 0) := by
  rfl

/-- Active-vertex coordinate formula for `finsetNerveRealizationHomeomorph`. -/
@[simp, grind =]
theorem finsetNerveRealizationHomeomorph_apply_active (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U))
    (v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    (finsetNerveRealizationHomeomorph I U y : EuclideanSpace ℝ I)
      ⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩ = y.1 v := by
  rw [finsetNerveRealizationHomeomorph_apply_coord]
  split_ifs with h
  · rfl
  · exact absurd (mem_vertices_finsetNerve_iff.mp v.2).2 h

/-- Inverse coordinate formula for `finsetNerveRealizationHomeomorph`. -/
@[simp, grind =]
theorem finsetNerveRealizationHomeomorph_symm_apply_coord (I : Finset ι) (U : ι → Set V)
    (w : ↥(finsetNerveEuclideanRealization I U))
    (v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    ((finsetNerveRealizationHomeomorph I U).symm w).1 v =
      (w : EuclideanSpace ℝ I) ⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩ := by
  rfl

end EuclideanRealization

/-! ### 2. Mayer-Vietoris / Persistent Nerve Blowup Space -/

section BlowupSpace

variable {ι V : Type*}

/-- The Mayer-Vietoris / persistent nerve blowup space of a finite cover `{U i}_{i ∈ I}` inside
`V × EuclideanSpace ℝ I`, consisting of pairs `(x, w)` with `x ∈ ⋃ i ∈ I, U i`,
`w ∈ finsetNerveEuclideanRealization I U`, and `x ∈ U j.1` whenever `w j ≠ 0`. -/
@[expose]
def closedConvexNerveBlowup (I : Finset ι) (U : ι → Set V) : Set (V × EuclideanSpace ℝ I) :=
  { p : V × EuclideanSpace ℝ I |
    p.1 ∈ ⋃ i ∈ I, U i ∧
      p.2 ∈ finsetNerveEuclideanRealization I U ∧
      ∀ j : I, p.2 j ≠ 0 → p.1 ∈ U j.1 }

/-- Definitional characterization of `AbstractSimplicialComplex.closedConvexNerveBlowup`. -/
theorem closedConvexNerveBlowup_def (I : Finset ι) (U : ι → Set V) :
    closedConvexNerveBlowup I U =
      { p : V × EuclideanSpace ℝ I |
        p.1 ∈ ⋃ i ∈ I, U i ∧
          p.2 ∈ finsetNerveEuclideanRealization I U ∧
          ∀ j : I, p.2 j ≠ 0 → p.1 ∈ U j.1 } :=
  rfl

/-- Membership characterization for `AbstractSimplicialComplex.closedConvexNerveBlowup`. -/
@[simp, grind =]
theorem mem_closedConvexNerveBlowup_iff (I : Finset ι) (U : ι → Set V)
    (p : V × EuclideanSpace ℝ I) :
    p ∈ closedConvexNerveBlowup I U ↔
      p.1 ∈ ⋃ i ∈ I, U i ∧
        p.2 ∈ finsetNerveEuclideanRealization I U ∧
        ∀ j : I, p.2 j ≠ 0 → p.1 ∈ U j.1 :=
  Iff.rfl

/-- Monotonicity of `closedConvexNerveBlowup` under pointwise cover inclusions `U i ⊆ W i` for
`i ∈ I`. -/
theorem closedConvexNerveBlowup_mono (I : Finset ι) {U W : ι → Set V}
    (hUW : ∀ i ∈ I, U i ⊆ W i) :
    closedConvexNerveBlowup I U ⊆ closedConvexNerveBlowup I W := by
  rintro p ⟨hp1, hp2, hp3⟩
  refine ⟨?_, finsetNerveEuclideanRealization_mono I hUW hp2,
    fun j hj ↦ hUW j.1 j.2 (hp3 j hj)⟩
  exact Set.iUnion₂_subset (fun i hi ↦ (hUW i hi).trans (Set.subset_biUnion_of_mem hi)) hp1

/-- First coordinate projection from `closedConvexNerveBlowup I U` onto `⋃ i ∈ I, U i`. -/
@[expose]
def closedConvexNerveBlowupFst [TopologicalSpace V] (I : Finset ι) (U : ι → Set V) :
    C(↥(closedConvexNerveBlowup I U), ↥(⋃ i ∈ I, U i)) where
  toFun p := ⟨p.1.1, p.2.1⟩
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- Value formula for `closedConvexNerveBlowupFst`. -/
@[simp, grind =]
theorem closedConvexNerveBlowupFst_apply_val [TopologicalSpace V] (I : Finset ι) (U : ι → Set V)
    (p : ↥(closedConvexNerveBlowup I U)) :
    (closedConvexNerveBlowupFst I U p : V) = p.1.1 :=
  rfl

/-- Second coordinate projection from `closedConvexNerveBlowup I U` onto
`finsetNerveEuclideanRealization I U`. -/
@[expose]
def closedConvexNerveBlowupSnd [TopologicalSpace V] (I : Finset ι) (U : ι → Set V) :
    C(↥(closedConvexNerveBlowup I U), ↥(finsetNerveEuclideanRealization I U)) where
  toFun p := ⟨p.1.2, p.2.2.1⟩
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _

/-- Value formula for `closedConvexNerveBlowupSnd`. -/
@[simp, grind =]
theorem closedConvexNerveBlowupSnd_apply_val [TopologicalSpace V] (I : Finset ι) (U : ι → Set V)
    (p : ↥(closedConvexNerveBlowup I U)) :
    (closedConvexNerveBlowupSnd I U p : EuclideanSpace ℝ I) = p.1.2 :=
  rfl

/-- Strict naturality of `closedConvexNerveBlowupFst` under pointwise cover inclusions. -/
theorem closedConvexNerveBlowupFst_naturality [TopologicalSpace V] (I : Finset ι)
    {U W : ι → Set V} (hUW : ∀ i ∈ I, U i ⊆ W i) :
    (ContinuousMap.inclusion
        (Set.iUnion₂_subset fun i hi ↦ (hUW i hi).trans (Set.subset_biUnion_of_mem hi))).comp
      (closedConvexNerveBlowupFst I U) =
      (closedConvexNerveBlowupFst I W).comp
        (ContinuousMap.inclusion (closedConvexNerveBlowup_mono I hUW)) :=
  rfl

/-- Strict naturality of `closedConvexNerveBlowupSnd` under pointwise cover inclusions. -/
theorem closedConvexNerveBlowupSnd_naturality [TopologicalSpace V] (I : Finset ι)
    {U W : ι → Set V} (hUW : ∀ i ∈ I, U i ⊆ W i) :
    (ContinuousMap.inclusion (finsetNerveEuclideanRealization_mono I hUW)).comp
      (closedConvexNerveBlowupSnd I U) =
      (closedConvexNerveBlowupSnd I W).comp
        (ContinuousMap.inclusion (closedConvexNerveBlowup_mono I hUW)) :=
  rfl

end BlowupSpace

/-! ### 3. Homotopy Equivalences for Both Blowup Projections -/

section HomotopySection

private lemma continuous_to_realization_of_finite_faces {P α : Type*} [TopologicalSpace P]
    {K : AbstractSimplicialComplex α} (hfin : K.faces.Finite) {g : P → Realization K}
    (hg : ∀ a : α, Continuous fun p ↦ (g p).1 a) : Continuous g :=
  (K.isClosedEmbedding_realization_coe hfin).isEmbedding.continuous_iff.mpr (continuous_pi hg)

private lemma continuous_lineMap_realization {P α : Type*} [TopologicalSpace P]
    {K : AbstractSimplicialComplex α} (hfin : K.faces.Finite) (a b : P → Realization K)
    (ha : Continuous a) (hb : Continuous b) (hmem : ∀ p : unitInterval × P,
      (1 - (p.1 : ℝ)) • (a p.2).1 + (p.1 : ℝ) • (b p.2).1 ∈ (standardGeometricComplex K).space) :
    Continuous fun p : unitInterval × P ↦
      (⟨(1 - (p.1 : ℝ)) • (a p.2).1 + (p.1 : ℝ) • (b p.2).1, hmem p⟩ : Realization K) := by
  refine continuous_to_realization_of_finite_faces hfin fun v ↦ ?_
  have ht : Continuous (fun p : unitInterval × P ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ha' : Continuous fun p : unitInterval × P ↦ (a p.2).1 v :=
    ((continuous_apply v).comp (continuous_realization_coe K)).comp (ha.comp continuous_snd)
  have hb' : Continuous fun p : unitInterval × P ↦ (b p.2).1 v :=
    ((continuous_apply v).comp (continuous_realization_coe K)).comp (hb.comp continuous_snd)
  exact ((((continuous_const (y := (1 : ℝ))).sub ht).mul ha').add (ht.mul hb')).congr fun _ ↦ by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; rfl

private lemma lineMap_realization_mem_of_subset {α : Type*} (K : AbstractSimplicialComplex α)
    {a b : Realization K} {σ : Finset α} (hσ : σ ∈ K)
    (ha : a.1.support ⊆ σ) (hb : b.1.support ⊆ σ) (t : unitInterval) :
    (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 ∈ (standardGeometricComplex K).space := by
  classical
  have ha' : a.1 ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (α →₀ ℝ)) := by
    simpa only [Finset.coe_image] using
      mem_standardSimplex_iff.mpr ⟨Realization.nonneg K a, Realization.sum_eq_one K a, ha⟩
  have hb' : b.1 ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (α →₀ ℝ)) := by
    simpa only [Finset.coe_image] using
      mem_standardSimplex_iff.mpr ⟨Realization.nonneg K b, Realization.sum_eq_one K b, hb⟩
  exact mem_realization_iff.mpr ⟨σ, hσ,
    (convex_convexHull ℝ _) ha' hb' (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩

private lemma sum_chain_diff_eq {γ : Type*} [PartialOrder γ]
    [DecidableRel (α := γ) (· ≤ ·)] [DecidableRel (α := γ) (· < ·)]
    (S : Finset γ) (hS : S.Nonempty) (hchain : IsChain (· ≤ ·) (S : Set γ))
    (w : γ → ℝ) (f : ℝ → ℝ) :
    ∑ σ ∈ S, (f (∑ τ ∈ S, if τ ≤ σ then w τ else 0) - f (∑ τ ∈ S, if τ < σ then w τ else 0)) =
      f (∑ τ ∈ S, w τ) - f 0 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    obtain ⟨M, hMS, hMmax⟩ := hchain.exists_isGreatest S.finite_toSet hS
    rw [← Finset.add_sum_erase S _ hMS]
    have hM_le : (∑ τ ∈ S, if τ ≤ M then w τ else 0) = ∑ τ ∈ S, w τ :=
      Finset.sum_congr rfl fun τ hτ ↦ by simp [hMmax hτ]
    have hM_lt : (∑ τ ∈ S, if τ < M then w τ else 0) = ∑ τ ∈ S.erase M, w τ := by
      rw [← Finset.sum_erase_add S _ hMS]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun τ hτ ↦ by
        have hlt : τ < M := (hMmax (Finset.mem_erase.mp hτ).2).lt_of_ne (Finset.mem_erase.mp hτ).1
        simp only [hlt, ↓reduceIte]
    have hrest :
        ∑ σ ∈ S.erase M, (f (∑ τ ∈ S, if τ ≤ σ then w τ else 0) -
            f (∑ τ ∈ S, if τ < σ then w τ else 0)) =
          ∑ σ ∈ S.erase M, (f (∑ τ ∈ S.erase M, if τ ≤ σ then w τ else 0) -
            f (∑ τ ∈ S.erase M, if τ < σ then w τ else 0)) := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hσlt : σ < M := (hMmax (Finset.mem_erase.mp hσ).2).lt_of_ne (Finset.mem_erase.mp hσ).1
      have hle : ¬ M ≤ σ := not_le_of_gt hσlt
      have hlt : ¬ M < σ := not_lt_of_gt hσlt
      rw [← Finset.sum_erase_add S (fun τ ↦ if τ ≤ σ then w τ else 0) hMS,
        ← Finset.sum_erase_add S (fun τ ↦ if τ < σ then w τ else 0) hMS]
      simp only [hle, hlt, ↓reduceIte, add_zero]
    rw [hM_le, hM_lt, hrest]
    rcases (S.erase M).eq_empty_or_nonempty with hempty | hS'
    · simp [hempty]
    · rw [ih (S.erase M).card (hn ▸ Finset.card_erase_lt_of_mem hMS) (S.erase M) hS'
        (hchain.mono (Finset.erase_subset M S)) rfl]
      ring

private abbrev SdReal {α : Type*} (K : AbstractSimplicialComplex α) :=
  Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex)

private def lowerMass {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K)
    (σ : Face K) : ℝ := by
  classical
  exact ∑ τ ∈ z'.1.support, if τ < σ then z'.1 τ else 0

private def leMass {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K)
    (σ : Face K) : ℝ := by
  classical
  exact ∑ τ ∈ z'.1.support, if τ ≤ σ then z'.1 τ else 0

private def dWeight {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K)
    (σ : Face K) : ℝ :=
  2 * (min (1 / 2 : ℝ) (leMass K z' σ) - min (1 / 2 : ℝ) (lowerMass K z' σ))

private def cWeight {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K)
    (σ : Face K) : ℝ :=
  2 * (max (1 / 2 : ℝ) (leMass K z' σ) - max (1 / 2 : ℝ) (lowerMass K z' σ))

private lemma continuous_mass_sum {α : Type*} (K : AbstractSimplicialComplex α) [Finite (Face K)]
    (r : Face K → Face K → Prop) [DecidableRel r] (σ : Face K) :
    Continuous fun z' : SdReal K ↦ ∑ τ ∈ z'.1.support, if r τ σ then z'.1 τ else 0 := by
  let : Fintype (Face K) := Fintype.ofFinite _
  have heq : (fun z' : SdReal K ↦ ∑ τ ∈ z'.1.support, if r τ σ then z'.1 τ else 0) =
      fun z' : SdReal K ↦ ∑ τ : Face K, if r τ σ then z'.1 τ else 0 := by
    funext z'
    exact Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ by
      simp [Finsupp.notMem_support_iff.mp hτ]
  rw [heq]
  refine continuous_finsetSum _ fun τ _ ↦ ?_
  by_cases h : r τ σ
  · have hc : Continuous fun z' : SdReal K ↦ z'.1 τ :=
      (continuous_apply τ).comp (continuous_realization_coe _)
    simpa only [h, ↓reduceIte] using hc
  · simp only [h, ↓reduceIte]
    exact continuous_const

private lemma continuous_cWeight {α : Type*} (K : AbstractSimplicialComplex α) [Finite (Face K)]
    (σ : Face K) : Continuous fun z' ↦ cWeight K z' σ := by
  classical
  unfold cWeight leMass lowerMass
  have h2 : Continuous fun _ : SdReal K ↦ (2 : ℝ) := continuous_const
  have hh : Continuous fun _ : SdReal K ↦ (1 / 2 : ℝ) := continuous_const
  exact Continuous.mul h2 (Continuous.sub
    (Continuous.max hh (continuous_mass_sum K (· ≤ ·) σ))
    (Continuous.max hh (continuous_mass_sum K (· < ·) σ)))

private lemma continuous_dWeight {α : Type*} (K : AbstractSimplicialComplex α) [Finite (Face K)]
    (σ : Face K) : Continuous fun z' ↦ dWeight K z' σ := by
  classical
  unfold dWeight leMass lowerMass
  have h2 : Continuous fun _ : SdReal K ↦ (2 : ℝ) := continuous_const
  have hh : Continuous fun _ : SdReal K ↦ (1 / 2 : ℝ) := continuous_const
  exact Continuous.mul h2 (Continuous.sub
    (Continuous.min hh (continuous_mass_sum K (· ≤ ·) σ))
    (Continuous.min hh (continuous_mass_sum K (· < ·) σ)))

private lemma lowerMass_le_leMass {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K)
    (σ : Face K) : lowerMass K z' σ ≤ leMass K z' σ := by
  classical
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 h1.le)
  · exact Realization.nonneg _ z' τ
  · exact le_rfl

private lemma dWeight_nonneg {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K)
    (σ : Face K) : 0 ≤ dWeight K z' σ := by
  have := min_le_min_left (1 / 2 : ℝ) (lowerMass_le_leMass K z' σ)
  unfold dWeight
  linarith

private lemma cWeight_nonneg {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K)
    (σ : Face K) : 0 ≤ cWeight K z' σ := by
  have := max_le_max_left (1 / 2 : ℝ) (lowerMass_le_leMass K z' σ)
  unfold cWeight
  linarith

private lemma dWeight_add_cWeight {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K)
    (σ : Face K) : dWeight K z' σ + cWeight K z' σ = 2 * z'.1 σ := by
  classical
  have hdiff : leMass K z' σ - lowerMass K z' σ = z'.1 σ := by
    rw [leMass, lowerMass, ← Finset.sum_sub_distrib]
    by_cases hσ : σ ∈ z'.1.support
    · refine (Finset.sum_eq_single σ (fun τ _ hτσ ↦ ?_) (fun h ↦ absurd hσ h)).trans
        (by simp only [le_refl, lt_irrefl, ↓reduceIte, sub_zero])
      by_cases hlt : τ < σ
      · simp [hlt, hlt.le]
      · have hle : ¬ τ ≤ σ := fun h ↦ hlt (h.lt_of_ne hτσ)
        simp [hlt, hle]
    · rw [Finsupp.notMem_support_iff.mp hσ]
      exact Finset.sum_eq_zero fun τ hτ ↦ by
        have hne : τ ≠ σ := fun h ↦ hσ (h ▸ hτ)
        by_cases hlt : τ < σ
        · simp [hlt, hlt.le]
        · have hle : ¬ τ ≤ σ := fun h ↦ hlt (h.lt_of_ne hne)
          simp [hlt, hle]
  have ha := min_add_max (1 / 2 : ℝ) (lowerMass K z' σ)
  have hb := min_add_max (1 / 2 : ℝ) (leMass K z' σ)
  unfold dWeight cWeight
  linarith

private lemma weights_eq_zero_of_notMem_support {α : Type*} (K : AbstractSimplicialComplex α)
    (z' : SdReal K) {σ : Face K} (hσ : σ ∉ z'.1.support) :
    dWeight K z' σ = 0 ∧ cWeight K z' σ = 0 := by
  have hle := dWeight_add_cWeight K z' σ
  rw [Finsupp.notMem_support_iff.mp hσ, mul_zero] at hle
  exact ⟨by linarith [dWeight_nonneg K z' σ, cWeight_nonneg K z' σ],
    by linarith [dWeight_nonneg K z' σ, cWeight_nonneg K z' σ]⟩

private lemma sum_dWeight_eq_one {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K) :
    ∑ σ ∈ z'.1.support, dWeight K z' σ = 1 := by
  classical
  obtain ⟨hne, hchain⟩ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')
  have hsum_one : ∑ τ ∈ z'.1.support, z'.1 τ = 1 := by
    simpa [Finsupp.sum] using Realization.sum_eq_one _ z'
  calc ∑ σ ∈ z'.1.support, dWeight K z' σ
      = 2 * ∑ σ ∈ z'.1.support,
          (min (1 / 2 : ℝ) (∑ τ ∈ z'.1.support, if τ ≤ σ then z'.1 τ else 0) -
            min (1 / 2 : ℝ) (∑ τ ∈ z'.1.support, if τ < σ then z'.1 τ else 0)) := by
        rw [Finset.mul_sum]
        rfl
    _ = 2 * (min (1 / 2 : ℝ) (∑ τ ∈ z'.1.support, z'.1 τ) - min (1 / 2 : ℝ) 0) := by
        rw [sum_chain_diff_eq z'.1.support hne hchain z'.1 (fun x ↦ min (1 / 2 : ℝ) x)]
    _ = 1 := by rw [hsum_one]; norm_num

private lemma sum_cWeight_eq_one {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K) :
    ∑ σ ∈ z'.1.support, cWeight K z' σ = 1 := by
  have htot : ∑ σ ∈ z'.1.support, (dWeight K z' σ + cWeight K z' σ) = 2 := by
    simp_rw [dWeight_add_cWeight, ← Finset.mul_sum]
    have h1 : ∑ σ ∈ z'.1.support, z'.1 σ = 1 := by
      simpa [Finsupp.sum] using Realization.sum_eq_one _ z'
    rw [h1, mul_one]
  rw [Finset.sum_add_distrib, sum_dWeight_eq_one] at htot
  linarith

private lemma le_of_dWeight_pos_of_cWeight_pos {α : Type*} (K : AbstractSimplicialComplex α)
    (z' : SdReal K) {τ σ : Face K} (hτ : 0 < dWeight K z' τ) (hσ : 0 < cWeight K z' σ) :
    τ ≤ σ := by
  classical
  have hτ_supp : τ ∈ z'.1.support := by
    by_contra hnot
    exact hτ.ne' (weights_eq_zero_of_notMem_support K z' hnot).1
  have hσ_supp : σ ∈ z'.1.support := by
    by_contra hnot
    exact hσ.ne' (weights_eq_zero_of_notMem_support K z' hnot).2
  have ha : lowerMass K z' τ < 1 / 2 := by
    by_contra hge
    push Not at hge
    have h0 : dWeight K z' τ = 0 := by
      rw [dWeight, min_eq_left hge, min_eq_left (hge.trans (lowerMass_le_leMass K z' τ)),
        sub_self, mul_zero]
    linarith
  have hb : 1 / 2 < leMass K z' σ := by
    by_contra hle
    push Not at hle
    have h0 : cWeight K z' σ = 0 := by
      rw [cWeight, max_eq_left ((lowerMass_le_leMass K z' σ).trans hle), max_eq_left hle,
        sub_self, mul_zero]
    linarith
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')).2
  rcases hchain.total hτ_supp hσ_supp with h | h
  · exact h
  · rcases h.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hle_lower : leMass K z' σ ≤ lowerMass K z' τ := by
        rw [leMass, lowerMass]
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (h1.trans_lt hlt))
        · exact Realization.nonneg _ z' ρ
        · exact le_rfl
      linarith

private lemma exists_dWeight_pos {α : Type*} (K : AbstractSimplicialComplex α) (z' : SdReal K) :
    ∃ τ : Face K, 0 < dWeight K z' τ := by
  by_contra hnone
  push Not at hnone
  linarith [sum_dWeight_eq_one K z', Finset.sum_eq_zero (s := z'.1.support)
    (f := fun τ ↦ dWeight K z' τ) fun τ _ ↦ le_antisymm (hnone τ) (dWeight_nonneg K z' τ)]

private def blowupFaceWitness {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (σ : Face (finsetNerveComplex I U)) : V :=
  Classical.choose (mem_finsetNerveComplex_iff.mp σ.2).2

private lemma blowupFaceWitness_mem {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (σ : Face (finsetNerveComplex I U))
    {v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices} (hv : v ∈ σ.1) :
    blowupFaceWitness I U σ ∈ U v.1 :=
  Set.mem_iInter₂.mp (Classical.choose_spec (mem_finsetNerveComplex_iff.mp σ.2).2) v hv

private def blowupAmbientMap {ι V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Finset ι) (U : ι → Set V) (y : Realization (finsetNerveComplex I U)) : V :=
  let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
  ∑ σ ∈ z'.1.support, cWeight _ z' σ • blowupFaceWitness I U σ

private lemma continuous_blowupAmbientMap {ι V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (I : Finset ι) (U : ι → Set V)
    [Finite (Face (finsetNerveComplex I U))] : Continuous (blowupAmbientMap I U) := by
  let : Fintype (Face (finsetNerveComplex I U)) := Fintype.ofFinite _
  have heq : blowupAmbientMap I U = fun y ↦ ∑ σ : Face (finsetNerveComplex I U),
      cWeight _ ((barycentricSubdivisionRealizationHomeomorph
        (finsetNerveComplex I U)).symm y) σ • blowupFaceWitness I U σ := by
    funext y
    exact Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ by
      rw [(weights_eq_zero_of_notMem_support _ _ hσ).2, zero_smul]
  rw [heq]
  exact continuous_finsetSum _ fun σ _ ↦ ((continuous_cWeight (finsetNerveComplex I U) σ).comp
    (barycentricSubdivisionRealizationHomeomorph
      (finsetNerveComplex I U)).symm.continuous).smul continuous_const

private lemma blowupAmbientMap_mem_iInter_of_dWeight_pos {ι V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (I : Finset ι) (U : ι → Set V)
    (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) (y : Realization (finsetNerveComplex I U))
    {τ : Face (finsetNerveComplex I U)} (hτ : 0 < dWeight _
      ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ)
    {v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices} (hv : v ∈ τ.1) :
    blowupAmbientMap I U y ∈ U v.1 := by
  classical
  let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
  let S : Finset (Face (finsetNerveComplex I U)) := z'.1.support.filter fun σ ↦ 0 < cWeight _ z' σ
  have hzero_c {σ} (hσ : σ ∉ S) (hsupp : σ ∈ z'.1.support) : cWeight _ z' σ = 0 :=
    le_antisymm (not_lt.mp (fun hc ↦ hσ (Finset.mem_filter.mpr ⟨hsupp, hc⟩)))
      (cWeight_nonneg _ z' σ)
  have hrewrite : blowupAmbientMap I U y = ∑ σ ∈ S, cWeight _ z' σ • blowupFaceWitness I U σ := by
    rw [blowupAmbientMap]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun σ hsupp hσ ↦ by
      rw [hzero_c hσ hsupp, zero_smul]).symm
  have hsum : ∑ σ ∈ S, cWeight _ z' σ = 1 := by
    rw [← sum_cWeight_eq_one (finsetNerveComplex I U) z']
    exact Finset.sum_subset (Finset.filter_subset _ _) fun σ hsupp hσ ↦ hzero_c hσ hsupp
  rw [hrewrite]
  exact (hU_conv v.1 (mem_vertices_finsetNerve_iff.mp v.2).1).sum_mem
    (fun σ _ ↦ cWeight_nonneg _ z' σ) hsum fun σ hσ ↦ blowupFaceWitness_mem I U σ
      (le_of_dWeight_pos_of_cWeight_pos _ z' hτ (Finset.mem_filter.mp hσ).2 hv)

private def blowupHalfWeightFinsupp {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) :
    (PreAbstractSimplicialComplex.finsetNerve I U).vertices →₀ ℝ :=
  let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
  ∑ τ ∈ z'.1.support, dWeight _ z' τ • faceBarycenter (finsetNerveComplex I U) τ

private lemma blowupHalfWeightFinsupp_apply {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U))
    (v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
    blowupHalfWeightFinsupp I U y v =
      ∑ τ ∈ z'.1.support, dWeight _ z' τ * faceBarycenter (finsetNerveComplex I U) τ v := by
  simp only [blowupHalfWeightFinsupp, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]

private lemma blowupHalfWeightFinsupp_mem_realization {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) :
    blowupHalfWeightFinsupp I U y ∈
      (standardGeometricComplex (finsetNerveComplex I U)).space := by
  classical
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  let K := finsetNerveComplex I U
  let z' := (barycentricSubdivisionRealizationHomeomorph K).symm y
  let D : Finset (Face K) := z'.1.support.filter fun τ ↦ 0 < dWeight K z' τ
  obtain ⟨τ₀, hτ₀⟩ := exists_dWeight_pos K z'
  have hτ₀_supp : τ₀ ∈ z'.1.support := by
    by_contra hnot
    exact hτ₀.ne' (weights_eq_zero_of_notMem_support K z' hnot).1
  have hDne : D.Nonempty := ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀_supp, hτ₀⟩⟩
  have hDsub : D ⊆ z'.1.support := Finset.filter_subset _ _
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')).2.mono (Finset.coe_subset.mpr hDsub)
  obtain ⟨τ_max, _, hτ_max⟩ := hchain.exists_isGreatest D.finite_toSet hDne
  have hnonneg : ∀ v, 0 ≤ blowupHalfWeightFinsupp I U y v := fun v ↦ by
    rw [blowupHalfWeightFinsupp_apply]
    refine Finset.sum_nonneg fun τ _ ↦ mul_nonneg (dWeight_nonneg K z' τ) ?_
    rw [faceBarycenter_apply]
    split_ifs <;> positivity
  have hsum : (blowupHalfWeightFinsupp I U y).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) (fun _ r ↦ r) (fun _ _ ↦ rfl)]
    simp_rw [blowupHalfWeightFinsupp_apply]
    rw [Finset.sum_comm]
    have hface (τ : Face K) : ∑ v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices,
        faceBarycenter K τ v = 1 := by
      simp_rw [faceBarycenter_apply]
      rw [@Finset.sum_ite_mem _ ℝ _ (Classical.decEq _) Finset.univ τ.1,
        @Finset.univ_inter _ _ (Classical.decEq _) _, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
        (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem τ.2)).ne')
    calc ∑ τ ∈ z'.1.support, ∑ v, dWeight K z' τ * faceBarycenter K τ v
        = ∑ τ ∈ z'.1.support, dWeight K z' τ * ∑ v, faceBarycenter K τ v :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ τ ∈ z'.1.support, dWeight K z' τ := by simp_rw [hface, mul_one]
      _ = 1 := sum_dWeight_eq_one K z'
  have hsupp_sub : (blowupHalfWeightFinsupp I U y).support ⊆ τ_max.1 := fun v hv ↦ by
    rw [Finsupp.mem_support_iff, blowupHalfWeightFinsupp_apply] at hv
    by_contra hvnot
    apply hv
    refine Finset.sum_eq_zero fun τ hτsupp ↦ ?_
    by_cases hτD : τ ∈ D
    · simp [faceBarycenter_apply, show v ∉ τ.1 from fun hm ↦ hvnot ((hτ_max hτD) hm)]
    · rw [le_antisymm (not_lt.mp fun hc ↦ hτD (Finset.mem_filter.mpr ⟨hτsupp, hc⟩))
        (dWeight_nonneg K z' τ), zero_mul]
  refine mem_realization_iff.mpr ⟨τ_max.1, τ_max.2, ?_⟩
  have hsim := mem_standardSimplex_iff.mpr ⟨hnonneg, hsum, hsupp_sub⟩
  convert hsim using 2
  convert Finset.coe_image

private def blowupHalfWeightMap {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    [Finite (Face (finsetNerveComplex I U))] :
    C(Realization (finsetNerveComplex I U), Realization (finsetNerveComplex I U)) where
  toFun y := ⟨blowupHalfWeightFinsupp I U y, blowupHalfWeightFinsupp_mem_realization I U y⟩
  continuous_toFun := by
    let : Fintype (Face (finsetNerveComplex I U)) := Fintype.ofFinite _
    refine continuous_to_realization_of_finite_faces (finite_faces_finsetNerveComplex I U)
      fun v ↦ ?_
    have heq : (fun y ↦ (blowupHalfWeightFinsupp I U y) v) = fun y ↦
        ∑ τ : Face (finsetNerveComplex I U), dWeight _
          ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ *
            faceBarycenter (finsetNerveComplex I U) τ v := by
      funext y
      rw [blowupHalfWeightFinsupp_apply]
      exact Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ by
        rw [(weights_eq_zero_of_notMem_support _ _ hτ).1, zero_mul]
    rw [heq]
    exact continuous_finsetSum _ fun τ _ ↦ ((continuous_dWeight (finsetNerveComplex I U) τ).comp
      (barycentricSubdivisionRealizationHomeomorph
        (finsetNerveComplex I U)).symm.continuous).mul continuous_const

private lemma support_blowupHalfWeightMap_subset_self {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    [Finite (Face (finsetNerveComplex I U))] (y : Realization (finsetNerveComplex I U)) :
    (blowupHalfWeightMap I U y).1.support ⊆ y.1.support := by
  classical
  let K := finsetNerveComplex I U
  let h := barycentricSubdivisionRealizationHomeomorph K
  let z' := h.symm y
  have hsupp := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')
  obtain ⟨σ_max, hσ_max_supp, hσ_max⟩ :=
    hsupp.2.exists_isGreatest z'.1.support.finite_toSet hsupp.1
  have hysupp : y.1.support = σ_max.1 := by
    have heq : barycentricSubdivisionRealizationMap K z' = y := by
      rw [← barycentricSubdivisionRealizationHomeomorph_apply, h.apply_symm_apply y]
    rw [← heq, barycentricSubdivisionRealizationMap_val]
    exact support_barycentricSubdivisionLinearMap_eq_greatest K (Realization.nonneg _ z')
      hσ_max_supp hσ_max
  rw [hysupp]
  intro v hv
  rw [Finsupp.mem_support_iff] at hv
  change blowupHalfWeightFinsupp I U y v ≠ 0 at hv
  rw [blowupHalfWeightFinsupp_apply] at hv
  by_contra hvnot
  apply hv
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  simp [faceBarycenter_apply, show v ∉ τ.1 from fun hm ↦ hvnot ((hσ_max hτ) hm)]

private lemma blowupAmbientMap_mem_of_coord_ne_zero {ι V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (I : Finset ι) (U : ι → Set V) [Finite (Face (finsetNerveComplex I U))]
    (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) (y : Realization (finsetNerveComplex I U)) {j : I}
    (hj : (finsetNerveRealizationHomeomorph I U (blowupHalfWeightMap I U y) :
      EuclideanSpace ℝ I) j ≠ 0) :
    blowupAmbientMap I U y ∈ U j.1 := by
  rw [finsetNerveRealizationHomeomorph_apply_coord] at hj
  split_ifs at hj with hne
  · let v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
      ⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hne⟩⟩
    have hv_supp : v ∈ (blowupHalfWeightMap I U y).1.support := Finsupp.mem_support_iff.mpr hj
    change blowupHalfWeightFinsupp I U y v ≠ 0 at hj
    rw [blowupHalfWeightFinsupp_apply] at hj
    have hex : ∃ τ : Face (finsetNerveComplex I U), 0 < dWeight _
        ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ ∧
          v ∈ τ.1 := by
      by_contra hnone
      push Not at hnone
      apply hj
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      by_cases hτ : 0 < dWeight _
          ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ
      · simp [faceBarycenter_apply, hnone τ hτ]
      · rw [le_antisymm (not_lt.mp hτ) (dWeight_nonneg _ _ τ), zero_mul]
    obtain ⟨τ, hτ, hvτ⟩ := hex
    exact blowupAmbientMap_mem_iInter_of_dWeight_pos I U hU_conv y hτ hvτ
  · exact absurd rfl hj

private def blowupSndSection {ι V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Finset ι) (U : ι → Set V) [Finite (Face (finsetNerveComplex I U))]
    (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    C(↥(finsetNerveEuclideanRealization I U), ↥(closedConvexNerveBlowup I U)) where
  toFun w :=
    let y := (finsetNerveRealizationHomeomorph I U).symm w
    ⟨(blowupAmbientMap I U y, (finsetNerveRealizationHomeomorph I U (blowupHalfWeightMap I U y) :
        EuclideanSpace ℝ I)), by
      refine ⟨?_, (finsetNerveRealizationHomeomorph I U (blowupHalfWeightMap I U y)).2,
        fun j hj ↦ blowupAmbientMap_mem_of_coord_ne_zero I U hU_conv y hj⟩
      obtain ⟨τ, hτ⟩ := exists_dWeight_pos (finsetNerveComplex I U)
        ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y)
      obtain ⟨v, hv⟩ := (mem_finsetNerveComplex_iff.mp τ.2).1
      exact Set.mem_biUnion (mem_vertices_finsetNerve_iff.mp v.2).1
        (blowupAmbientMap_mem_iInter_of_dWeight_pos I U hU_conv y hτ hv)⟩
  continuous_toFun := by
    let e := finsetNerveRealizationHomeomorph I U
    refine (((continuous_blowupAmbientMap I U).comp e.symm.continuous).prodMk
      ((continuous_subtype_val.comp e.continuous).comp
        ((blowupHalfWeightMap I U).continuous.comp e.symm.continuous))).subtype_mk _

private lemma blowupHalfWeightMap_homotopic_id {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    [Finite (Face (finsetNerveComplex I U))] :
    (blowupHalfWeightMap I U).Homotopic
      (ContinuousMap.id (Realization (finsetNerveComplex I U))) := by
  let K := finsetNerveComplex I U
  refine ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (blowupHalfWeightMap I U p.2).1 + (p.1 : ℝ) • p.2.1,
      lineMap_realization_mem_of_subset K (support_mem K p.2)
        (support_blowupHalfWeightMap_subset_self I U p.2) Subset.rfl p.1⟩
    continuous_toFun := continuous_lineMap_realization (finite_faces_finsetNerveComplex I U)
      (blowupHalfWeightMap I U) (ContinuousMap.id (Realization K))
      (blowupHalfWeightMap I U).continuous continuous_id _
    map_zero_left := fun _ ↦ Subtype.ext (by simp)
    map_one_left := fun _ ↦ Subtype.ext (by simp)
  }⟩

/-- **Homotopy Equivalence onto the Nerve Realization.** For any finite convex family
`{U i}_{i ∈ I}` in a real seminormed vector space `V`, the projection
`closedConvexNerveBlowupSnd I U` is a homotopy equivalence. -/
def closedConvexNerveBlowupSndHomotopyEquiv {ι V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (I : Finset ι) (U : ι → Set V) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    ContinuousMap.HomotopyEquiv ↥(closedConvexNerveBlowup I U)
      ↥(finsetNerveEuclideanRealization I U) := by
  have : Finite (Face (finsetNerveComplex I U)) :=
    (finite_faces_finsetNerveComplex I U).to_subtype
  let e := finsetNerveRealizationHomeomorph I U
  let snd := closedConvexNerveBlowupSnd I U
  let sec := blowupSndSection I U hU_conv
  refine
    { toFun := snd
      invFun := sec
      left_inv := ?_
      right_inv := ?_ }
  · let midMap : C(↥(closedConvexNerveBlowup I U), ↥(closedConvexNerveBlowup I U)) :=
      { toFun := fun p ↦
          ⟨(p.1.1, (e (blowupHalfWeightMap I U (e.symm (snd p))) : EuclideanSpace ℝ I)),
            ⟨p.2.1, (e (blowupHalfWeightMap I U (e.symm (snd p)))).2, fun j hj ↦ by
              rw [finsetNerveRealizationHomeomorph_apply_coord] at hj
              split_ifs at hj with hne
              · let v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
                  ⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hne⟩⟩
                have hv_self : v ∈ (e.symm (snd p)).1.support :=
                  support_blowupHalfWeightMap_subset_self I U (e.symm (snd p))
                    (Finsupp.mem_support_iff.mpr hj)
                have hwj : p.1.2 j ≠ 0 := by
                  simpa [e, snd] using Finsupp.mem_support_iff.mp hv_self
                exact p.2.2.2 j hwj
              · exact absurd rfl hj⟩⟩
        continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_subtype_val.comp e.continuous).comp
            ((blowupHalfWeightMap I U).continuous.comp
              (e.symm.continuous.comp snd.continuous)))).subtype_mk _ }
    have h1 : (sec.comp snd).Homotopic midMap := by
      refine ⟨{
        toFun := fun q ↦
          let y := e.symm (snd q.2)
          ⟨((1 - (q.1 : ℝ)) • blowupAmbientMap I U y + (q.1 : ℝ) • q.2.1.1,
              (e (blowupHalfWeightMap I U y) : EuclideanSpace ℝ I)), by
            refine ⟨?_, (e (blowupHalfWeightMap I U y)).2, fun j hj ↦ ?_⟩
            · obtain ⟨τ, hτ⟩ := exists_dWeight_pos (finsetNerveComplex I U)
                ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y)
              obtain ⟨v, hv⟩ := (mem_finsetNerveComplex_iff.mp τ.2).1
              have hmem1 : blowupAmbientMap I U y ∈ U v.1 :=
                blowupAmbientMap_mem_iInter_of_dWeight_pos I U hU_conv y hτ hv
              have hmem2 : q.2.1.1 ∈ U v.1 := by
                let sd := barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)
                have hτ_supp : τ ∈ (sd.symm y).1.support := by
                  by_contra hnot
                  exact hτ.ne' (weights_eq_zero_of_notMem_support _ _ hnot).1
                have hsupp :=
                  TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
                    (support_mem _ (sd.symm y))
                obtain ⟨σ_max, hσ_max_supp, hσ_max⟩ :=
                  hsupp.2.exists_isGreatest (sd.symm y).1.support.finite_toSet hsupp.1
                have hysupp : y.1.support = σ_max.1 := by
                  have heq : barycentricSubdivisionRealizationMap (finsetNerveComplex I U)
                      (sd.symm y) = y := by
                    rw [← barycentricSubdivisionRealizationHomeomorph_apply,
                      sd.apply_symm_apply y]
                  rw [← heq, barycentricSubdivisionRealizationMap_val]
                  exact support_barycentricSubdivisionLinearMap_eq_greatest _
                    (Realization.nonneg _ _) hσ_max_supp hσ_max
                have hv_y : v ∈ y.1.support := by
                  rw [hysupp]
                  exact (hσ_max hτ_supp) hv
                have hwv : q.2.1.2 ⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩ ≠ 0 := by
                  simpa [y, e, snd] using Finsupp.mem_support_iff.mp hv_y
                exact q.2.2.2.2 ⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩ hwv
              exact Set.mem_biUnion (mem_vertices_finsetNerve_iff.mp v.2).1
                (hU_conv v.1 (mem_vertices_finsetNerve_iff.mp v.2).1 hmem1 hmem2
                  (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring))
            · have hmem1 : blowupAmbientMap I U y ∈ U j.1 :=
                blowupAmbientMap_mem_of_coord_ne_zero I U hU_conv y hj
              have hmem2 : q.2.1.1 ∈ U j.1 := by
                rw [finsetNerveRealizationHomeomorph_apply_coord] at hj
                split_ifs at hj with hne
                · let v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
                    ⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hne⟩⟩
                  have hv_self : v ∈ y.1.support :=
                    support_blowupHalfWeightMap_subset_self I U y (Finsupp.mem_support_iff.mpr hj)
                  have hwj : q.2.1.2 j ≠ 0 := by
                    simpa [y, e, snd] using Finsupp.mem_support_iff.mp hv_self
                  exact q.2.2.2.2 j hwj
                · exact absurd rfl hj
              exact hU_conv j.1 j.2 hmem1 hmem2 (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)⟩
        continuous_toFun := by
          have ht : Continuous
              (fun q : unitInterval × ↥(closedConvexNerveBlowup I U) ↦ (q.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have ha : Continuous (fun q : unitInterval × ↥(closedConvexNerveBlowup I U) ↦
              blowupAmbientMap I U (e.symm (snd q.2))) :=
            (continuous_blowupAmbientMap I U).comp
              (e.symm.continuous.comp (snd.continuous.comp continuous_snd))
          have hb : Continuous
              (fun q : unitInterval × ↥(closedConvexNerveBlowup I U) ↦ q.2.1.1) :=
            continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
          have hc : Continuous (fun q : unitInterval × ↥(closedConvexNerveBlowup I U) ↦
              (e (blowupHalfWeightMap I U (e.symm (snd q.2))) : EuclideanSpace ℝ I)) :=
            (continuous_subtype_val.comp e.continuous).comp
              ((blowupHalfWeightMap I U).continuous.comp
                (e.symm.continuous.comp (snd.continuous.comp continuous_snd)))
          exact ((((continuous_const.sub ht).smul ha).add (ht.smul hb)).prodMk hc).subtype_mk _
        map_zero_left := fun _ ↦ Subtype.ext (Prod.ext
          (by dsimp [e, sec, snd, blowupSndSection, closedConvexNerveBlowupSnd]; simp) rfl)
        map_one_left := fun _ ↦ Subtype.ext (Prod.ext (by dsimp [midMap]; simp) rfl)
      }⟩
    have h2 : midMap.Homotopic (ContinuousMap.id ↥(closedConvexNerveBlowup I U)) := by
      let K := finsetNerveComplex I U
      let hfin := finite_faces_finsetNerveComplex I U
      let pathR : unitInterval × ↥(closedConvexNerveBlowup I U) → Realization K := fun q ↦
        let y := e.symm (snd q.2)
        ⟨(1 - (q.1 : ℝ)) • (blowupHalfWeightMap I U y).1 + (q.1 : ℝ) • y.1,
          lineMap_realization_mem_of_subset K (support_mem K y)
            (support_blowupHalfWeightMap_subset_self I U y) Subset.rfl q.1⟩
      have hpathR_cont : Continuous pathR :=
        continuous_lineMap_realization hfin
          (fun p : ↥(closedConvexNerveBlowup I U) ↦ blowupHalfWeightMap I U (e.symm (snd p)))
          (fun p : ↥(closedConvexNerveBlowup I U) ↦ e.symm (snd p))
          ((blowupHalfWeightMap I U).continuous.comp (e.symm.continuous.comp snd.continuous))
          (e.symm.continuous.comp snd.continuous) _
      refine ⟨{
        toFun := fun q ↦ ⟨(q.2.1.1, (e (pathR q) : EuclideanSpace ℝ I)),
          ⟨q.2.2.1, (e (pathR q)).2, fun j hj ↦ by
            rw [finsetNerveRealizationHomeomorph_apply_coord] at hj
            split_ifs at hj with hne
            · let v : (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
                ⟨j.1, mem_vertices_finsetNerve_iff.mpr ⟨j.2, hne⟩⟩
              have hv_y : v ∈ (e.symm (snd q.2)).1.support := by
                by_contra hnot
                have hnot1 : v ∉ (blowupHalfWeightMap I U (e.symm (snd q.2))).1.support :=
                  fun hm ↦
                    hnot (support_blowupHalfWeightMap_subset_self I U (e.symm (snd q.2)) hm)
                apply hj
                change ((1 - (q.1 : ℝ)) • (blowupHalfWeightMap I U (e.symm (snd q.2))).1 +
                  (q.1 : ℝ) • (e.symm (snd q.2)).1) v = 0
                simp [Finsupp.notMem_support_iff.mp hnot1, Finsupp.notMem_support_iff.mp hnot]
              have hwj : q.2.1.2 j ≠ 0 := by
                simpa [e, snd] using Finsupp.mem_support_iff.mp hv_y
              exact q.2.2.2.2 j hwj
            · exact absurd rfl hj⟩⟩
        continuous_toFun :=
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            ((continuous_subtype_val.comp e.continuous).comp hpathR_cont)).subtype_mk _
        map_zero_left := fun p ↦ Subtype.ext (Prod.ext rfl (by
          have h0 : pathR (0, p) = blowupHalfWeightMap I U (e.symm (snd p)) :=
            Subtype.ext (by simp [pathR])
          exact congrArg (fun r ↦ (e r : EuclideanSpace ℝ I)) h0))
        map_one_left := fun p ↦ Subtype.ext (Prod.ext rfl (by
          have h1 : pathR (1, p) = e.symm (snd p) :=
            Subtype.ext (by simp [pathR])
          exact (congrArg (fun r ↦ (e r : EuclideanSpace ℝ I)) h1).trans
            (congrArg Subtype.val (e.apply_symm_apply (snd p)))))
      }⟩
    exact h1.trans h2
  · let eMap : C(Realization (finsetNerveComplex I U),
        ↥(finsetNerveEuclideanRealization I U)) := ⟨e, e.continuous⟩
    let eSymmMap : C(↥(finsetNerveEuclideanRealization I U),
        Realization (finsetNerveComplex I U)) := ⟨e.symm, e.symm.continuous⟩
    have hcomp : snd.comp sec = eMap.comp ((blowupHalfWeightMap I U).comp eSymmMap) :=
      DFunLike.ext _ _ fun _ ↦ rfl
    have hid : (eMap.comp eSymmMap) = ContinuousMap.id ↥(finsetNerveEuclideanRealization I U) :=
      DFunLike.ext _ _ fun w ↦ e.apply_symm_apply w
    rw [hcomp]
    have hstep := (ContinuousMap.Homotopic.refl eMap).comp
      ((blowupHalfWeightMap_homotopic_id I U).comp (ContinuousMap.Homotopic.refl eSymmMap))
    simpa only [ContinuousMap.id_comp, hid] using hstep

/-- The forward map of `closedConvexNerveBlowupSndHomotopyEquiv` is
`closedConvexNerveBlowupSnd`. -/
@[simp, grind =]
theorem closedConvexNerveBlowupSndHomotopyEquiv_toFun {ι V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (I : Finset ι) (U : ι → Set V) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    (closedConvexNerveBlowupSndHomotopyEquiv I U hU_conv).toFun =
      closedConvexNerveBlowupSnd I U :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Compatibility up to homotopy between `closedConvexNerveBlowupSnd` and the composition of
`closedConvexNerveBlowupFst` with the realized nerve map. -/
theorem closedConvexNerveBlowupSnd_homotopic_comp_fst {ι V : Type*} [SeminormedAddCommGroup V]
    (I : Finset ι) (U : ι → Set V) (hU_closed : ∀ i ∈ I, IsClosed (U i)) :
    (closedConvexNerveBlowupSnd I U).Homotopic
      ((({ toFun := finsetNerveRealizationHomeomorph I U,
           continuous_toFun := (finsetNerveRealizationHomeomorph I U).continuous } :
          C(Realization (finsetNerveComplex I U), ↥(finsetNerveEuclideanRealization I U))).comp
        (closedConvexNerveMap I U hU_closed)).comp (closedConvexNerveBlowupFst I U)) := by
  let K := finsetNerveComplex I U
  let e := finsetNerveRealizationHomeomorph I U
  let snd := closedConvexNerveBlowupSnd I U
  let fst := closedConvexNerveBlowupFst I U
  let ρ := closedConvexNerveMap I U hU_closed
  let hfin := finite_faces_finsetNerveComplex I U
  have hsupp_sub (p : ↥(closedConvexNerveBlowup I U)) :
      (e.symm (snd p)).1.support ⊆ (ρ (fst p)).1.support := by
    intro v hv
    have hwv : p.1.2 ⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩ ≠ 0 := by
      simpa [e, snd] using Finsupp.mem_support_iff.mp hv
    exact mem_support_closedConvexNerveMap_of_mem I U hU_closed (fst p)
      (p.2.2.2 ⟨v.1, (mem_vertices_finsetNerve_iff.mp v.2).1⟩ hwv)
  let pathR : unitInterval × ↥(closedConvexNerveBlowup I U) → Realization K := fun q ↦
    ⟨(1 - (q.1 : ℝ)) • (e.symm (snd q.2)).1 + (q.1 : ℝ) • (ρ (fst q.2)).1,
      lineMap_realization_mem_of_subset K (support_mem K (ρ (fst q.2)))
        (hsupp_sub q.2) Subset.rfl q.1⟩
  have hpathR_cont : Continuous pathR :=
    continuous_lineMap_realization hfin
      (fun p ↦ e.symm (snd p)) (fun p ↦ ρ (fst p))
      (e.symm.continuous.comp snd.continuous) (ρ.continuous.comp fst.continuous) _
  refine ⟨{
    toFun := fun q ↦ e (pathR q)
    continuous_toFun := e.continuous.comp hpathR_cont
    map_zero_left := fun p ↦ by
      have h0 : pathR (0, p) = e.symm (snd p) := Subtype.ext (by simp [pathR])
      rw [h0, e.apply_symm_apply]
    map_one_left := fun p ↦ by
      have h1 : pathR (1, p) = ρ (fst p) := Subtype.ext (by simp [pathR])
      rw [h1]
      rfl
  }⟩

private def homotopyEquivOfCompHomotopic {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] (f : C(A, B)) (r : B ≃ₕ C) (s : A ≃ₕ C)
    (h : s.toFun.Homotopic (r.toFun.comp f)) : A ≃ₕ B where
  toFun := f
  invFun := s.symm.toFun.comp r.toFun
  left_inv := by
    have h1 : ((s.symm.toFun.comp r.toFun).comp f).Homotopic (s.symm.toFun.comp s.toFun) := by
      rw [ContinuousMap.comp_assoc]
      exact (ContinuousMap.Homotopic.refl s.symm.toFun).comp h.symm
    exact h1.trans s.left_inv
  right_inv := by
    let g := s.symm.toFun.comp r.toFun
    have hr_fg : (r.toFun.comp (f.comp g)).Homotopic r.toFun := by
      have h1 : (r.toFun.comp (f.comp g)).Homotopic (s.toFun.comp g) := by
        rw [← ContinuousMap.comp_assoc]
        exact h.symm.comp (ContinuousMap.Homotopic.refl g)
      have h2 : (s.toFun.comp g).Homotopic ((ContinuousMap.id C).comp r.toFun) := by
        change (s.toFun.comp (s.symm.toFun.comp r.toFun)).Homotopic _
        rw [← ContinuousMap.comp_assoc]
        exact s.right_inv.comp (ContinuousMap.Homotopic.refl r.toFun)
      simpa only [ContinuousMap.id_comp] using h1.trans h2
    have h1 : (f.comp g).Homotopic ((r.invFun.comp r.toFun).comp (f.comp g)) := by
      simpa only [ContinuousMap.id_comp] using
        r.left_inv.symm.comp (ContinuousMap.Homotopic.refl (f.comp g))
    have h2 : ((r.invFun.comp r.toFun).comp (f.comp g)).Homotopic
        (r.invFun.comp r.toFun) := by
      rw [ContinuousMap.comp_assoc]
      exact (ContinuousMap.Homotopic.refl r.invFun).comp hr_fg
    exact (h1.trans h2).trans r.left_inv

/-- **Homotopy Equivalence onto the Cover Union.** For any finite closed convex family
`{U i}_{i ∈ I}` in a real seminormed vector space `V`, the projection
`closedConvexNerveBlowupFst I U` is a homotopy equivalence. -/
def closedConvexNerveBlowupFstHomotopyEquiv {ι V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    ContinuousMap.HomotopyEquiv ↥(closedConvexNerveBlowup I U) ↥(⋃ i ∈ I, U i) :=
  homotopyEquivOfCompHomotopic
    (closedConvexNerveBlowupFst I U)
    ((closedConvexNerveHomotopyEquiv I U hU_closed hU_conv).trans
      (finsetNerveRealizationHomeomorph I U).toHomotopyEquiv)
    (closedConvexNerveBlowupSndHomotopyEquiv I U hU_conv)
    (by
      have h := closedConvexNerveBlowupSnd_homotopic_comp_fst I U hU_closed
      have heq1 : (closedConvexNerveBlowupSndHomotopyEquiv I U hU_conv).toFun =
          closedConvexNerveBlowupSnd I U := rfl
      have heq2 : ((closedConvexNerveHomotopyEquiv I U hU_closed hU_conv).trans
          (finsetNerveRealizationHomeomorph I U).toHomotopyEquiv).toFun =
          ({ toFun := finsetNerveRealizationHomeomorph I U,
             continuous_toFun := (finsetNerveRealizationHomeomorph I U).continuous } :
            C(Realization (finsetNerveComplex I U),
              ↥(finsetNerveEuclideanRealization I U))).comp
            (closedConvexNerveMap I U hU_closed) :=
        DFunLike.ext _ _ fun x ↦ by
          change (finsetNerveRealizationHomeomorph I U)
            ((closedConvexNerveHomotopyEquiv I U hU_closed hU_conv).toFun x) = _
          rw [closedConvexNerveHomotopyEquiv_toFun]
          rfl
      rw [heq1, heq2]
      exact h)

/-- The forward map of `closedConvexNerveBlowupFstHomotopyEquiv` is
`closedConvexNerveBlowupFst`. -/
@[simp, grind =]
theorem closedConvexNerveBlowupFstHomotopyEquiv_toFun {ι V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    (closedConvexNerveBlowupFstHomotopyEquiv I U hU_closed hU_conv).toFun =
      closedConvexNerveBlowupFst I U :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- **Persistent Closed Convex Nerve Theorem.** For any poset-indexed monotone family
`U : P → ι → Set V` of finite closed convex covers indexed by `I : Finset ι` in a real
seminormed vector space `V`, the Mayer-Vietoris blowup projections at every `p : P` are
homotopy equivalences and commute strictly on the nose with all inclusions `p ≤ q`. -/
theorem persistent_closedConvexNerve_span {P ι V : Type*} [Preorder P]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (I : Finset ι) (U : P → ι → Set V)
    (hU_mono : ∀ ⦃p q : P⦄, p ≤ q → ∀ i ∈ I, U p i ⊆ U q i)
    (hU_closed : ∀ p : P, ∀ i ∈ I, IsClosed (U p i))
    (hU_conv : ∀ p : P, ∀ i ∈ I, Convex ℝ (U p i)) :
    (∀ p : P,
      closedConvexNerveBlowupFst I (U p) =
        (closedConvexNerveBlowupFstHomotopyEquiv I (U p) (hU_closed p) (hU_conv p)).toFun ∧
      closedConvexNerveBlowupSnd I (U p) =
        (closedConvexNerveBlowupSndHomotopyEquiv I (U p) (hU_conv p)).toFun) ∧
    (∀ ⦃p q : P⦄ (hpq : p ≤ q),
      (ContinuousMap.inclusion (Set.iUnion₂_subset fun i hi ↦
          (hU_mono hpq i hi).trans (Set.subset_biUnion_of_mem hi))).comp
        (closedConvexNerveBlowupFst I (U p)) =
        (closedConvexNerveBlowupFst I (U q)).comp
          (ContinuousMap.inclusion (closedConvexNerveBlowup_mono I (hU_mono hpq))) ∧
      (ContinuousMap.inclusion (finsetNerveEuclideanRealization_mono I (hU_mono hpq))).comp
        (closedConvexNerveBlowupSnd I (U p)) =
        (closedConvexNerveBlowupSnd I (U q)).comp
          (ContinuousMap.inclusion (closedConvexNerveBlowup_mono I (hU_mono hpq)))) :=
  ⟨fun _ ↦ ⟨rfl, rfl⟩,
    fun _ _ hpq ↦ ⟨closedConvexNerveBlowupFst_naturality I (hU_mono hpq),
      closedConvexNerveBlowupSnd_naturality I (hU_mono hpq)⟩⟩

end HomotopySection

/-! ### 4. Non-Vacuity and Convexity Sharpness Witnesses -/

section Examples

/-- Non-vacuity witness: for the overlapping two-interval closed convex cover
`{[0, 2], [1, 3]}` of `[0, 3] ⊂ ℝ`, the Mayer-Vietoris blowup space is nonempty. -/
theorem closedConvexNerveBlowup_twoInterval_nonempty :
    (closedConvexNerveBlowup ({0, 1} : Finset (Fin 2))
      (![Set.Icc (0 : ℝ) 2, Set.Icc (1 : ℝ) 3] : Fin 2 → Set ℝ)).Nonempty := by
  classical
  let I : Finset (Fin 2) := {0, 1}
  let U : Fin 2 → Set ℝ := ![Set.Icc (0 : ℝ) 2, Set.Icc (1 : ℝ) 3]
  let w : EuclideanSpace ℝ I := WithLp.toLp 2 fun _ : I ↦ (1 / 2 : ℝ)
  refine ⟨((1 : ℝ), w), ?_, ?_, ?_⟩
  · exact Set.mem_biUnion (by decide : (0 : Fin 2) ∈ I) ⟨by norm_num, by norm_num⟩
  · rw [mem_finsetNerveEuclideanRealization_iff]
    refine ⟨fun _ ↦ by norm_num, ?_, ?_⟩
    · have hcard : Fintype.card ({0, 1} : Finset (Fin 2)) = 2 := by decide
      simp only [w, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      norm_num
    · rw [PreAbstractSimplicialComplex.mem_finsetNerve_iff]
      refine ⟨⟨(0 : Fin 2), Finset.mem_map.mpr ⟨⟨0, by decide⟩,
          @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mpr
            ⟨Finset.mem_univ _, by norm_num [w]⟩, rfl⟩⟩, ?_, (1 : ℝ), ?_⟩
      · intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact j.2
      · refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        fin_cases j <;> simp
  · intro j _
    fin_cases j <;> simp

/-- Convexity sharpness witness: dropping convexity allows a single closed disconnected set
`U 0 = {-1, 1} ⊂ ℝ` whose union is disconnected while its Euclidean nerve realization is a
single point (contractible), so no homotopy equivalence exists between them. -/
theorem not_homotopyEquiv_biUnion_finsetNerveEuclideanRealization_twoPoint :
    let I : Finset (Fin 1) := {0}
    let U : Fin 1 → Set ℝ := fun _ ↦ ({-1, 1} : Set ℝ)
    (∀ i ∈ I, IsClosed (U i)) ∧
      IsEmpty (↥(⋃ i ∈ I, U i) ≃ₕ ↥(finsetNerveEuclideanRealization I U)) := by
  classical
  intro I U
  refine ⟨fun _ _ ↦ (Set.toFinite ({-1, 1} : Set ℝ)).isClosed, ⟨fun h ↦ ?_⟩⟩
  have hcontract : ContractibleSpace ↥(finsetNerveEuclideanRealization I U) := by
    let w₀ : EuclideanSpace ℝ I := WithLp.toLp 2 fun _ : I ↦ (1 : ℝ)
    have heq : finsetNerveEuclideanRealization I U = {w₀} := by
      ext w
      rw [mem_finsetNerveEuclideanRealization_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hsum, _⟩
        ext j
        fin_cases j
        have hsum' : ∑ k : I, w k = 1 := hsum
        rw [Finset.sum_eq_single ⟨0, by decide⟩
          (fun k _ hk ↦ by fin_cases k; exact absurd rfl hk)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hsum'
        simpa [w₀] using hsum'
      · rintro rfl
        refine ⟨fun _ ↦ zero_le_one, by simp [w₀], ?_⟩
        rw [PreAbstractSimplicialComplex.mem_finsetNerve_iff]
        refine ⟨⟨0, Finset.mem_map.mpr ⟨⟨0, by decide⟩,
            @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mpr
              ⟨Finset.mem_univ _, by norm_num [w₀]⟩, rfl⟩⟩, ?_, (1 : ℝ), ?_⟩
        · intro i hi
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
          exact j.2
        · refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
          fin_cases j
          simp [U]
    rw [heq]
    exact (convex_singleton w₀).contractibleSpace (Set.singleton_nonempty w₀)
  have hpre : PreconnectedSpace ↥(⋃ i ∈ I, U i) :=
    have := h.contractibleSpace
    inferInstance
  have hconn := preconnectedSpace_iff_clopen.mp hpre
  let xNeg : ↥(⋃ i ∈ I, U i) :=
    ⟨-1, Set.mem_biUnion (by decide : (0 : Fin 1) ∈ I) (by simp [U])⟩
  let xPos : ↥(⋃ i ∈ I, U i) :=
    ⟨1, Set.mem_biUnion (by decide : (0 : Fin 1) ∈ I) (by simp [U])⟩
  have hclopen : IsClopen ({xNeg} : Set ↥(⋃ i ∈ I, U i)) := by
    refine ⟨isClosed_singleton, ?_⟩
    have hcomp : ({xNeg} : Set ↥(⋃ i ∈ I, U i))ᶜ = {xPos} := by
      ext z
      rcases z with ⟨val, hval⟩
      simp only [I, U, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hval
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.mk.injEq, xNeg, xPos]
      rcases hval with rfl | rfl <;> norm_num
    rw [← isClosed_compl_iff, hcomp]
    exact isClosed_singleton
  rcases hconn {xNeg} hclopen with hemp | huniv
  · exact Set.singleton_ne_empty xNeg hemp
  · have hmem : xPos ∈ (Set.univ : Set ↥(⋃ i ∈ I, U i)) := Set.mem_univ xPos
    rw [← huniv, Set.mem_singleton_iff, Subtype.ext_iff] at hmem
    norm_num [xPos, xNeg] at hmem

end Examples

end AbstractSimplicialComplex
