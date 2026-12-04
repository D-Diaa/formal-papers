/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.HigherConnectivity
public import PaperLib.Combinatorics.Matroid.Linkage
public import PaperLib.Combinatorics.Matroid.Simplification

import PaperLib.Combinatorics.StructuralDecomposition.WheelMatroid
import Mathlib.Tactic.TautoSet

/-!
# Dual Local Connectivity, Triangles, Triads, Quads, Cosimplification, and Detachable Pairs

Foundational tools for structural matroid theory and `3`-connectivity on `Matroid α`:

1. **Dual local connectivity (`PaperLib.Matroid.dualLocalConn`)**:
   `PaperLib.Matroid.localConn M✶ X Y` with symmetry, duality, monotonicity, Tutte-connectivity
   complement identity, and isomorphism invariance.
2. **Triangles, triads, and quads (`PaperLib.Matroid.isTriangle`, `PaperLib.Matroid.isTriad`,
   `PaperLib.Matroid.isQuad`)**: `3`-circuits, `3`-cocircuits, and `4`-element circuit-cocircuits,
   with duality, isomorphism invariance, `M.tutteConn Q = 2` for quads, and circuit–cocircuit
   orthogonality bounds.
3. **Cosimplification (`PaperLib.Matroid.cosimplification`)**: `(M✶.simplification)✶` with duality
   relations, finiteness, and contraction representation.
4. **Minor and insertion Tutte connectivity**: exact formulas for `(M ／ {e}).tutteConn X`,
   `(M ＼ {e}).tutteConn X`, and `M.tutteConn (insert e X)` when `X ⊆ M.E` and `e ∈ M.E \ X`.
5. **Pointed vertical and cyclic `k`-separations (`PaperLib.Matroid.isVerticalTripleSep`,
   `PaperLib.Matroid.isCyclicTripleSep`)**: pointed `k`-separations `(X, {e}, Y)` with duality,
   symmetry, and separation bridges.
6. **Detachable pairs (`PaperLib.Matroid.isDetachablePair`, `PaperLib.Matroid.hasDetachablePair`)**:
   pairs of distinct elements whose deletion or contraction preserves `3`-connectivity, with
   symmetry, duality, and isomorphism invariance.
7. **Non-degenerate witnesses**: zero-axiom witnesses on `fanoMatroid`, `fanoMatroid✶`, `unif 2 4`,
   `unif 2 6`, `unif 4 6`, `unif 3 6`, and a `5`-element binary matroid with pointed vertical and
   cyclic `2`-separations.

## References

- W. T. Tutte, *Connectivity in Matroids*, Canad. J. Math. (1966),
  `doi:10.4153/cjm-1966-129-2`.
- R. E. Bixby, *A simple theorem on 3-connectivity*, Linear Algebra Appl. (1982),
  `doi:10.1016/0024-3795(82)90214-2`.
- J. G. Oxley, C. Semple, and G. Whittle, *The structure of the 3-separations of 3-connected
  matroids*, J. Combin. Theory Ser. B (2004), `doi:10.1016/j.jctb.2004.03.006`.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
- K. Truemper, *Matroid Decomposition*, Academic Press, 1992,
  `doi:10.1016/c2013-0-11622-4`.
-/

public section

open Set

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Dual Local Connectivity -/

section DualLocalConn

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {X X₁ X₂ Y Y₁ Y₂ : Set α}

/-- The dual local connectivity `PaperLib.Matroid.localConn M✶ X Y` of two subsets `X` and `Y`
in `M`. -/
@[expose] noncomputable def dualLocalConn (M : Matroid α) (X Y : Set α) : ℕ :=
  localConn M✶ X Y

/-- Unfolded definition of `PaperLib.Matroid.dualLocalConn`. -/
theorem dualLocalConn_def (M : Matroid α) (X Y : Set α) :
    dualLocalConn M X Y = localConn M✶ X Y := rfl

/-- Intersecting the left argument with `M.E` does not change `PaperLib.Matroid.dualLocalConn`. -/
@[simp] lemma dualLocalConn_inter_ground_left (M : Matroid α) (X Y : Set α) :
    dualLocalConn M (X ∩ M.E) Y = dualLocalConn M X Y := by
  rw [dualLocalConn_def, ← dual_ground (M := M), localConn_inter_ground_left,
    dualLocalConn_def]

/-- Symmetry of `PaperLib.Matroid.dualLocalConn`. -/
theorem dualLocalConn_comm (M : Matroid α) (X Y : Set α) :
    dualLocalConn M X Y = dualLocalConn M Y X :=
  localConn_comm M✶ X Y

/-- Intersecting the right argument with `M.E` does not change `PaperLib.Matroid.dualLocalConn`. -/
@[simp] lemma dualLocalConn_inter_ground_right (M : Matroid α) (X Y : Set α) :
    dualLocalConn M X (Y ∩ M.E) = dualLocalConn M X Y := by
  rw [dualLocalConn_comm, dualLocalConn_inter_ground_left, dualLocalConn_comm]

/-- Dual local connectivity of `M✶` recovers primal local connectivity of `M`. -/
@[simp] theorem dualLocalConn_dual (M : Matroid α) (X Y : Set α) :
    dualLocalConn M✶ X Y = localConn M X Y := by
  rw [dualLocalConn_def, dual_dual]

/-- Dual local connectivity with `∅` on the left is `0`. -/
@[simp] lemma dualLocalConn_empty_left (M : Matroid α) (Y : Set α) :
    dualLocalConn M ∅ Y = 0 := localConn_empty_left M✶ Y

/-- Dual local connectivity with `∅` on the right is `0`. -/
@[simp] lemma dualLocalConn_empty_right (M : Matroid α) (X : Set α) :
    dualLocalConn M X ∅ = 0 := localConn_empty_right M✶ X

/-- Left monotonicity of `PaperLib.Matroid.dualLocalConn` when `M✶` has finite rank. -/
theorem dualLocalConn_mono_left [RankFinite M✶] (hX : X₁ ⊆ X₂) :
    dualLocalConn M X₁ Y ≤ dualLocalConn M X₂ Y := localConn_mono_left (M := M✶) hX

/-- Right monotonicity of `PaperLib.Matroid.dualLocalConn` when `M✶` has finite rank. -/
theorem dualLocalConn_mono_right [RankFinite M✶] (hY : Y₁ ⊆ Y₂) :
    dualLocalConn M X Y₁ ≤ dualLocalConn M X Y₂ := localConn_mono_right (M := M✶) hY

/-- Monotonicity of `PaperLib.Matroid.dualLocalConn` in both arguments when `M✶` has finite
rank. -/
theorem dualLocalConn_mono [RankFinite M✶] (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    dualLocalConn M X₁ Y₁ ≤ dualLocalConn M X₂ Y₂ := localConn_mono (M := M✶) hX hY

/-- On `X ⊆ M.E` in a finite matroid, `dualLocalConn M X (M.E \ X)` equals `M.tutteConn X`. -/
theorem dualLocalConn_compl_eq_tutteConn [M.Finite] (hX : X ⊆ M.E) :
    dualLocalConn M X (M.E \ X) = M.tutteConn X := by
  rw [dualLocalConn_def, ← dual_ground (M := M), localConn_compl_eq_tutteConn (M := M✶) hX,
    dual_tutteConn_eq]

/-- Bundled matroid isomorphisms preserve `PaperLib.Matroid.dualLocalConn` on ground-set subsets. -/
@[simp] lemma Iso.dualLocalConn_image (e : M.Iso N) (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    dualLocalConn N (e.image X) (e.image Y) = dualLocalConn M X Y :=
  Iso.localConn_image e.dual hX hY

end DualLocalConn

/-! ### 2. Triangles, Triads, and Quads -/

section TrianglesTriadsQuads

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {T Q C K : Set α}

/-- A *triangle* of `M` is a `3`-element circuit of `M`. -/
@[expose] def isTriangle (M : Matroid α) (T : Set α) : Prop := M.IsCircuit T ∧ T.ncard = 3

/-- Unfolding characterization of `PaperLib.Matroid.isTriangle`. -/
theorem isTriangle_def (M : Matroid α) (T : Set α) :
    isTriangle M T ↔ M.IsCircuit T ∧ T.ncard = 3 := Iff.rfl

/-- Characterization of `PaperLib.Matroid.isTriangle`. -/
theorem isTriangle_iff : isTriangle M T ↔ M.IsCircuit T ∧ T.ncard = 3 := Iff.rfl

/-- A *triad* of `M` is a `3`-element cocircuit of `M`. -/
@[expose] def isTriad (M : Matroid α) (T : Set α) : Prop := M.IsCocircuit T ∧ T.ncard = 3

/-- Unfolding characterization of `PaperLib.Matroid.isTriad`. -/
theorem isTriad_def (M : Matroid α) (T : Set α) :
    isTriad M T ↔ M.IsCocircuit T ∧ T.ncard = 3 := Iff.rfl

/-- Characterization of `PaperLib.Matroid.isTriad`. -/
theorem isTriad_iff : isTriad M T ↔ M.IsCocircuit T ∧ T.ncard = 3 := Iff.rfl

/-- A *quad* of `M` is a `4`-element subset that is both a circuit and a cocircuit of `M`. -/
@[expose] def isQuad (M : Matroid α) (Q : Set α) : Prop :=
  M.IsCircuit Q ∧ M.IsCocircuit Q ∧ Q.ncard = 4

/-- Unfolding characterization of `PaperLib.Matroid.isQuad`. -/
theorem isQuad_def (M : Matroid α) (Q : Set α) :
    isQuad M Q ↔ M.IsCircuit Q ∧ M.IsCocircuit Q ∧ Q.ncard = 4 := Iff.rfl

/-- Characterization of `PaperLib.Matroid.isQuad`. -/
theorem isQuad_iff : isQuad M Q ↔ M.IsCircuit Q ∧ M.IsCocircuit Q ∧ Q.ncard = 4 := Iff.rfl

/-- Triads of `M✶` are triangles of `M`. -/
@[simp] theorem isTriad_dual_iff (M : Matroid α) (T : Set α) :
    isTriad M✶ T ↔ isTriangle M T := by
  rw [isTriad_def, isTriangle_def, dual_isCocircuit_iff]

/-- Triangles of `M✶` are triads of `M`. -/
@[simp] theorem isTriangle_dual_iff (M : Matroid α) (T : Set α) :
    isTriangle M✶ T ↔ isTriad M T := by
  rw [isTriangle_def, isTriad_def, isCocircuit_def]

/-- Quads are invariant under Whitney duality. -/
@[simp] theorem isQuad_dual_iff (M : Matroid α) (Q : Set α) : isQuad M✶ Q ↔ isQuad M Q := by
  rw [isQuad_def, isQuad_def, dual_isCocircuit_iff, isCocircuit_def]; tauto

/-- Bundled matroid isomorphisms preserve cocircuits contained in the ground set. -/
theorem Iso.isCocircuit_image_iff (e : M.Iso N) (hK : K ⊆ M.E) :
    N.IsCocircuit (e.image K) ↔ M.IsCocircuit K := e.dual.isCircuit_image_iff hK

/-- Bundled matroid isomorphisms preserve triangles contained in the ground set. -/
@[simp] theorem Iso.isTriangle_image_iff (e : M.Iso N) (hT : T ⊆ M.E) :
    isTriangle N (e.image T) ↔ isTriangle M T := by
  rw [isTriangle_def, isTriangle_def, e.isCircuit_image_iff hT, e.ncard_image hT]

/-- Bundled matroid isomorphisms preserve triads contained in the ground set. -/
@[simp] theorem Iso.isTriad_image_iff (e : M.Iso N) (hT : T ⊆ M.E) :
    isTriad N (e.image T) ↔ isTriad M T := by
  rw [isTriad_def, isTriad_def, Iso.isCocircuit_image_iff e hT, e.ncard_image hT]

/-- Bundled matroid isomorphisms preserve quads contained in the ground set. -/
@[simp] theorem Iso.isQuad_image_iff (e : M.Iso N) (hQ : Q ⊆ M.E) :
    isQuad N (e.image Q) ↔ isQuad M Q := by
  rw [isQuad_def, isQuad_def, e.isCircuit_image_iff hQ, Iso.isCocircuit_image_iff e hQ,
    e.ncard_image hQ]

/-- Every triangle of `M` is a subset of `M.E`. -/
lemma isTriangle_subset_ground (h : isTriangle M T) : T ⊆ M.E := h.1.subset_ground

/-- Every triad of `M` is a subset of `M.E`. -/
lemma isTriad_subset_ground (h : isTriad M T) : T ⊆ M.E := h.1.subset_ground

/-- Every quad of `M` is a subset of `M.E`. -/
lemma isQuad_subset_ground (h : isQuad M Q) : Q ⊆ M.E := h.1.subset_ground

/-- Every triangle is finite. -/
lemma isTriangle_finite (h : isTriangle M T) : T.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [h.2]; decide)

/-- Every triad is finite. -/
lemma isTriad_finite (h : isTriad M T) : T.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [h.2]; decide)

/-- Every quad is finite. -/
lemma isQuad_finite (h : isQuad M Q) : Q.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [h.2.2]; decide)

/-- In a finite matroid `M`, every quad `Q` has Tutte connectivity `M.tutteConn Q = 2`. -/
theorem isQuad_tutteConn_eq [M.Finite] (hQ : isQuad M Q) : M.tutteConn Q = 2 := by
  rcases hQ with ⟨hC, hK, hcard⟩
  have hrkQ : M.rk Q + 1 = Q.ncard := isCircuit_rk_add_one hC
  have hrkQ_dual : M✶.rk Q + 1 = Q.ncard := isCircuit_rk_add_one hK
  have hdual := M.dual_rk_add_rank hC.subset_ground
  have htc := M.tutteConn_add_rank Q
  omega

/-- A triangle and a triad cannot intersect in a singleton `{e}`. -/
theorem isTriangle_inter_isTriad_ne_singleton (hT : isTriangle M T) (hK : isTriad M K) (e : α) :
    T ∩ K ≠ {e} := hT.1.inter_isCocircuit_ne_singleton hK.1

/-- In a finite matroid, if a circuit `C` and a cocircuit `K` intersect, `2 ≤ (C ∩ K).ncard`. -/
theorem two_le_ncard_inter_of_isCircuit_of_isCocircuit [M.Finite]
    (hC : M.IsCircuit C) (hK : M.IsCocircuit K) (hne : (C ∩ K).Nonempty) :
    2 ≤ (C ∩ K).ncard := by
  have hpos : 0 < (C ∩ K).ncard :=
    (Set.ncard_pos ((M.set_finite C hC.subset_ground).inter_of_left K)).mpr hne
  by_contra hlt
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp (by omega : (C ∩ K).ncard = 1)
  exact absurd he (hC.inter_isCocircuit_ne_singleton hK)

/-- If a triangle `T` and a triad `K` have nonempty intersection, then `2 ≤ (T ∩ K).ncard`. -/
theorem two_le_ncard_inter_of_isTriangle_of_isTriad
    (hT : isTriangle M T) (hK : isTriad M K) (hne : (T ∩ K).Nonempty) :
    2 ≤ (T ∩ K).ncard := by
  have hpos : 0 < (T ∩ K).ncard := (Set.ncard_pos ((isTriangle_finite hT).inter_of_left K)).mpr hne
  by_contra hlt
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp (by omega : (T ∩ K).ncard = 1)
  exact absurd he (isTriangle_inter_isTriad_ne_singleton hT hK e)

end TrianglesTriadsQuads

/-! ### 3. Cosimplification -/

section Cosimplification

variable {α : Type*} {M : Matroid α}

/-- The *cosimplification* of a matroid `M`, defined as the dual of the simplification of `M✶`. -/
@[expose] noncomputable def cosimplification (M : Matroid α) : Matroid α := M✶.simplification✶

/-- Unfolded definition of `PaperLib.Matroid.cosimplification`. -/
theorem cosimplification_def (M : Matroid α) :
    cosimplification M = M✶.simplification✶ := rfl

/-- The ground set of `cosimplification M` equals `M✶.simplificationGround`. -/
@[simp] theorem cosimplification_ground (M : Matroid α) :
    (cosimplification M).E = M✶.simplificationGround := rfl

/-- The ground set of `cosimplification M` is contained in `M.E`. -/
lemma cosimplification_ground_subset (M : Matroid α) : (cosimplification M).E ⊆ M.E :=
  M✶.simplificationGround_subset

/-- Cosimplification of the dual equals the dual of the simplification. -/
@[simp] theorem cosimplification_dual (M : Matroid α) :
    cosimplification M✶ = M.simplification✶ := by
  rw [cosimplification_def, dual_dual]

/-- Simplification of the dual equals the dual of the cosimplification. -/
theorem simplification_dual (M : Matroid α) : M✶.simplification = (cosimplification M)✶ := by
  rw [cosimplification_def, dual_dual]

/-- Cosimplification preserves finiteness of a matroid. -/
instance cosimplification_finite (M : Matroid α) [M.Finite] : (cosimplification M).Finite := by
  rw [cosimplification_def]; infer_instance

/-- Cosimplification is obtained by contracting `M.E \ M✶.simplificationGround` from `M`. -/
theorem cosimplification_eq_contract (M : Matroid α) :
    cosimplification M = M ／ (M.E \ M✶.simplificationGround) := by
  have hsub : M✶.simplificationGround ⊆ M.E := M✶.simplificationGround_subset
  have hdel : M✶.simplification = M✶ ＼ (M.E \ M✶.simplificationGround) := by
    rw [delete_eq_restrict, dual_ground, sdiff_sdiff_cancel_left hsub, simplification_def]
  rw [cosimplification_def, hdel, dual_delete_dual]

end Cosimplification

/-! ### 4. Tutte Connectivity under Contraction, Deletion, and Insertion -/

section MinorInsertionConnectivity

variable {α : Type*} {M : Matroid α} {X : Set α} {e : α}

private lemma rk_insert_eq_ite [RankFinite M] (he : e ∈ M.E) (A : Set α)
    [Decidable (e ∈ M.closure A)] :
    M.rk (insert e A) = if e ∈ M.closure A then M.rk A else M.rk A + 1 := by
  split_ifs with hcl
  · exact (mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) he).mp hcl
  · have hle := rk_insert_le (M.isRkFinite_set A) e
    have hge := M.rk_mono (subset_insert e A)
    have hne := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) he).not.mp hcl
    omega

private lemma mem_dual_closure_iff_notMem_closure_sdiff (he : e ∈ M.E \ X) :
    e ∈ M✶.closure X ↔ e ∉ M.closure ((M.E \ X) \ {e}) := by
  have hcore := M✶.cyclicCore_eq_compl_dual_closure (insert e X)
  have hsdiff : M✶.E \ insert e X = (M.E \ X) \ {e} := by
    rw [dual_ground]; ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
  rw [dual_dual, hsdiff] at hcore
  have he_core : e ∈ M✶.cyclicCore (insert e X) ↔ e ∉ M.closure ((M.E \ X) \ {e}) := by
    rw [hcore, mem_sdiff, mem_inter_iff, dual_ground]
    exact ⟨fun ⟨_, hnot⟩ ↦ hnot, fun hnot ↦ ⟨⟨mem_insert e X, he.1⟩, hnot⟩⟩
  rw [← he_core, mem_cyclicCore_iff]
  refine ⟨fun hcl ↦ ?_, fun ⟨C, hC, hCX, heC⟩ ↦ ?_⟩
  · obtain ⟨C, hCX, hC, heC⟩ := exists_isCircuit_of_mem_closure hcl he.2
    exact ⟨C, hC, hCX, heC⟩
  · have hsub : C \ {e} ⊆ X := fun z ⟨hzC, hze⟩ ↦ (hCX hzC).resolve_left hze
    exact M✶.closure_subset_closure hsub (hC.mem_closure_sdiff_singleton_of_mem heC)

private lemma insert_compl_sdiff_singleton (he : e ∈ M.E \ X) :
    insert e ((M.E \ X) \ {e}) = M.E \ X := by
  ext z; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  by_cases hze : z = e
  · subst hze; simp [he.1, he.2]
  · simp [hze]

/-- **Oxley Corollary 8.2.6 (Contraction)**: for `X ⊆ M.E` and `e ∈ M.E \ X` in a finite-rank
matroid `M`, `(M ／ {e}).tutteConn X` drops by `1` iff `e ∈ M.closure X` and `¬ M.IsLoop e`. -/
theorem tutteConn_contract_singleton_eq [RankFinite M]
    (hX : X ⊆ M.E) (he : e ∈ M.E \ X) :
    (M ／ {e}).tutteConn X =
      @ite _ (e ∈ M.closure X ∧ ¬ M.IsLoop e) (Classical.propDecidable _)
        (M.tutteConn X - 1) (M.tutteConn X) := by
  classical
  have hunion_ground : (M.E \ {e}) ∪ {e} = M.E := by
    ext z; simp only [mem_union, mem_sdiff, mem_singleton_iff]
    by_cases hze : z = e
    · subst hze; simp [he.1]
    · simp [hze]
  have heRank : (M ／ {e}).eRank < ⊤ := by
    have h := M.contract_eRk_add_eRk {e} (M.E \ {e})
    rw [hunion_ground, eRk_ground, ← contract_ground, eRk_ground] at h
    exact lt_of_le_of_lt (h ▸ le_self_add) (eRank_lt_top_iff.mpr inferInstance)
  have _ : RankFinite (M ／ {e}) := eRank_lt_top_iff.mp heRank
  have htc_con := (M ／ {e}).tutteConn_add_rank X
  have htc := M.tutteConn_add_rank X
  have hcompl : (M ／ {e}).E \ X = (M.E \ X) \ {e} := by rw [contract_ground]; tauto_set
  have hunion_compl : ((M.E \ X) \ {e}) ∪ {e} = M.E \ X := by
    rw [union_singleton]; exact insert_compl_sdiff_singleton he
  have hrkX : (M ／ {e}).rk X + M.rk {e} = M.rk (insert e X) := by
    have h := M.contract_rk_add_rk_eq {e} X; rwa [union_singleton] at h
  have hrkCompl : (M ／ {e}).rk ((M ／ {e}).E \ X) + M.rk {e} = M.rk (M.E \ X) := by
    have h := M.contract_rk_add_rk_eq {e} ((M.E \ X) \ {e})
    rwa [hunion_compl, ← hcompl] at h
  have hrkGround : (M ／ {e}).rank + M.rk {e} = M.rank := by
    have h := M.contract_rk_add_rk_eq {e} (M.E \ {e})
    rwa [hunion_ground, rk_ground, ← contract_ground, rk_ground] at h
  by_cases hloop : M.IsLoop e
  · have hrk0 : M.rk {e} = 0 := by rw [rk_def, hloop.eRk_eq, ENat.toNat_zero]
    have hins : M.rk (insert e X) = M.rk X :=
      (mem_closure_iff_rk_insert_eq (M.isRkFinite_set X) he.1).mp (hloop.mem_closure X)
    split_ifs with h
    · exact absurd hloop h.2
    · omega
  · have hrk1 : M.rk {e} = 1 := by
      rw [(M.isNonloop_of_not_isLoop he.1 hloop).indep.rk_eq_ncard, ncard_singleton]
    have hins := rk_insert_eq_ite he.1 X
    split_ifs at hins <;> split_ifs with h
    · omega
    · exact absurd ⟨‹_›, hloop⟩ h
    · exact absurd h.1 ‹_›
    · omega

/-- Specialization of `tutteConn_contract_singleton_eq` when `e ∈ M.closure X` and
`¬ M.IsLoop e`. -/
theorem tutteConn_contract_singleton_eq_sub_one [RankFinite M] (hX : X ⊆ M.E) (he : e ∈ M.E \ X)
    (hcl : e ∈ M.closure X) (hloop : ¬ M.IsLoop e) :
    (M ／ {e}).tutteConn X = M.tutteConn X - 1 := by
  classical
  rw [tutteConn_contract_singleton_eq hX he]
  simp [hcl, hloop]

/-- Specialization of `tutteConn_contract_singleton_eq` when `e ∉ M.closure X`. -/
theorem tutteConn_contract_singleton_eq_of_notMem_closure [RankFinite M]
    (hX : X ⊆ M.E) (he : e ∈ M.E \ X) (hcl : e ∉ M.closure X) :
    (M ／ {e}).tutteConn X = M.tutteConn X := by
  classical
  rw [tutteConn_contract_singleton_eq hX he]
  simp [hcl]

/-- Specialization of `tutteConn_contract_singleton_eq` when `M.IsLoop e`. -/
theorem tutteConn_contract_singleton_eq_of_isLoop [RankFinite M]
    (hX : X ⊆ M.E) (he : e ∈ M.E \ X) (hloop : M.IsLoop e) :
    (M ／ {e}).tutteConn X = M.tutteConn X := by
  classical
  rw [tutteConn_contract_singleton_eq hX he]
  simp [hloop]

/-- **Oxley Corollary 8.2.6 (Deletion)**: for `X ⊆ M.E` and `e ∈ M.E \ X` in a finite-rank
matroid `M`, `(M ＼ {e}).tutteConn X` drops by `1` iff `e ∈ M✶.closure X` and `¬ M.IsColoop e`. -/
theorem tutteConn_delete_singleton_eq [RankFinite M]
    (hX : X ⊆ M.E) (he : e ∈ M.E \ X) :
    (M ＼ {e}).tutteConn X =
      @ite _ (e ∈ M✶.closure X ∧ ¬ M.IsColoop e) (Classical.propDecidable _)
        (M.tutteConn X - 1) (M.tutteConn X) := by
  classical
  have _ : RankFinite (M ＼ {e}) := (delete_isRestriction M {e}).rankFinite
  have htc_del := (M ＼ {e}).tutteConn_add_rank X
  have htc := M.tutteConn_add_rank X
  have hrkX : (M ＼ {e}).rk X = M.rk X := by rw [delete_rk_eq, sdiff_singleton_eq_self he.2]
  have hcompl : (M ＼ {e}).E \ X = (M.E \ X) \ {e} := by rw [delete_ground]; tauto_set
  have hrkCompl : (M ＼ {e}).rk ((M ＼ {e}).E \ X) = M.rk ((M.E \ X) \ {e}) := by
    rw [hcompl, delete_rk_eq]; congr 1; tauto_set
  have hins := rk_insert_eq_ite he.1 ((M.E \ X) \ {e})
  rw [insert_compl_sdiff_singleton he] at hins
  have hdual_cl := mem_dual_closure_iff_notMem_closure_sdiff he
  by_cases hcol : M.IsColoop e
  · have hrank : (M ＼ {e}).rank + 1 = M.rank := hcol.deleteElem_rank_add_one_eq
    have hnot_cl : e ∉ M.closure ((M.E \ X) \ {e}) := hdual_cl.mp (hcol.dual_isLoop.mem_closure X)
    rw [ite_eq_right fun h ↦ absurd h hnot_cl] at hins
    split_ifs with h
    · exact absurd hcol h.2
    · omega
  · have hrank : (M ＼ {e}).rank = M.rank := deleteElem_rank_eq_of_not_isColoop hcol
    split_ifs at hins with hcl
    · split_ifs with h
      · exact absurd (hdual_cl.mp h.1) (not_not.mpr hcl)
      · omega
    · split_ifs with h
      · omega
      · exact absurd ⟨hdual_cl.mpr hcl, hcol⟩ h

/-- Specialization of `tutteConn_delete_singleton_eq` when `e ∈ M✶.closure X` and
`¬ M.IsColoop e`. -/
theorem tutteConn_delete_singleton_eq_sub_one [RankFinite M] (hX : X ⊆ M.E) (he : e ∈ M.E \ X)
    (hcl : e ∈ M✶.closure X) (hcol : ¬ M.IsColoop e) :
    (M ＼ {e}).tutteConn X = M.tutteConn X - 1 := by
  classical
  rw [tutteConn_delete_singleton_eq hX he]
  simp [hcl, hcol]

/-- Specialization of `tutteConn_delete_singleton_eq` when `e ∉ M✶.closure X`. -/
theorem tutteConn_delete_singleton_eq_of_notMem_dual_closure [RankFinite M]
    (hX : X ⊆ M.E) (he : e ∈ M.E \ X) (hcl : e ∉ M✶.closure X) :
    (M ＼ {e}).tutteConn X = M.tutteConn X := by
  classical
  rw [tutteConn_delete_singleton_eq hX he]
  simp [hcl]

/-- Specialization of `tutteConn_delete_singleton_eq` when `M.IsColoop e`. -/
theorem tutteConn_delete_singleton_eq_of_isColoop [RankFinite M]
    (hX : X ⊆ M.E) (he : e ∈ M.E \ X) (hcol : M.IsColoop e) :
    (M ＼ {e}).tutteConn X = M.tutteConn X := by
  classical
  rw [tutteConn_delete_singleton_eq hX he]
  simp [hcol]

/-- **Oxley Proposition 8.2.14 (Single-Element Insertion)**: for `X ⊆ M.E` and `e ∈ M.E \ X` in a
finite-rank matroid `M`, `M.tutteConn (insert e X)` equals `M.tutteConn X - 1` if `e` lies in
both `M.closure X` and `M✶.closure X`, `M.tutteConn X + 1` if `e` lies in neither, and
`M.tutteConn X` if `e` lies in exactly one. -/
theorem tutteConn_insert_eq [RankFinite M]
    (hX : X ⊆ M.E) (he : e ∈ M.E \ X) :
    M.tutteConn (insert e X) =
      @ite _ (e ∈ M.closure X) (Classical.propDecidable _)
        (@ite _ (e ∈ M✶.closure X) (Classical.propDecidable _) (M.tutteConn X - 1) (M.tutteConn X))
        (@ite _ (e ∈ M✶.closure X) (Classical.propDecidable _) (M.tutteConn X)
          (M.tutteConn X + 1)) := by
  classical
  have htc_ins := M.tutteConn_add_rank (insert e X)
  have htc := M.tutteConn_add_rank X
  have hcompl : M.E \ insert e X = (M.E \ X) \ {e} := by rw [← union_singleton]; tauto_set
  rw [hcompl] at htc_ins
  have h1 := rk_insert_eq_ite he.1 X
  have h2 := rk_insert_eq_ite he.1 ((M.E \ X) \ {e})
  rw [insert_compl_sdiff_singleton he] at h2
  have hdual_cl := mem_dual_closure_iff_notMem_closure_sdiff he
  split_ifs at h1 with hcl1 <;> split_ifs at h2 with hcl2
  · have hnot_dual : e ∉ M✶.closure X := fun h ↦ hdual_cl.mp h hcl2
    simp only [hcl1, hnot_dual, ↓reduceIte]
    omega
  · have hdual : e ∈ M✶.closure X := hdual_cl.mpr hcl2
    simp only [hcl1, hdual, ↓reduceIte]
    omega
  · have hnot_dual : e ∉ M✶.closure X := fun h ↦ hdual_cl.mp h hcl2
    simp only [hcl1, hnot_dual, ↓reduceIte]
    omega
  · have hdual : e ∈ M✶.closure X := hdual_cl.mpr hcl2
    simp only [hcl1, hdual, ↓reduceIte]
    omega

/-- Specialization of `tutteConn_insert_eq` when `e ∈ M.closure X` and `e ∈ M✶.closure X`. -/
theorem tutteConn_insert_eq_sub_one [RankFinite M] (hX : X ⊆ M.E) (he : e ∈ M.E \ X)
    (hcl : e ∈ M.closure X) (hdual : e ∈ M✶.closure X) :
    M.tutteConn (insert e X) = M.tutteConn X - 1 := by
  classical
  rw [tutteConn_insert_eq hX he]
  simp [hcl, hdual]

/-- Specialization of `tutteConn_insert_eq` when `e ∉ M.closure X` and `e ∉ M✶.closure X`. -/
theorem tutteConn_insert_eq_add_one [RankFinite M] (hX : X ⊆ M.E) (he : e ∈ M.E \ X)
    (hcl : e ∉ M.closure X) (hdual : e ∉ M✶.closure X) :
    M.tutteConn (insert e X) = M.tutteConn X + 1 := by
  classical
  rw [tutteConn_insert_eq hX he]
  simp [hcl, hdual]

/-- Specialization of `tutteConn_insert_eq` when `e ∈ M.closure X` and `e ∉ M✶.closure X`. -/
theorem tutteConn_insert_eq_of_mem_closure [RankFinite M] (hX : X ⊆ M.E) (he : e ∈ M.E \ X)
    (hcl : e ∈ M.closure X) (hdual : e ∉ M✶.closure X) :
    M.tutteConn (insert e X) = M.tutteConn X := by
  classical
  rw [tutteConn_insert_eq hX he]
  simp [hcl, hdual]

/-- Specialization of `tutteConn_insert_eq` when `e ∉ M.closure X` and `e ∈ M✶.closure X`. -/
theorem tutteConn_insert_eq_of_mem_dual_closure [RankFinite M] (hX : X ⊆ M.E) (he : e ∈ M.E \ X)
    (hcl : e ∉ M.closure X) (hdual : e ∈ M✶.closure X) :
    M.tutteConn (insert e X) = M.tutteConn X := by
  classical
  rw [tutteConn_insert_eq hX he]
  simp [hcl, hdual]

/-- Single-element removal: for `X ⊆ M.E` and `e ∈ X` in a finite-rank matroid `M`,
`M.tutteConn (X \ {e})` equals `M.tutteConn X + 1` if `e` lies in both `M.closure (X \ {e})` and
`M✶.closure (X \ {e})`, `M.tutteConn X - 1` if `e` lies in neither, and `M.tutteConn X` if `e`
lies in exactly one. -/
theorem tutteConn_sdiff_singleton_eq [RankFinite M]
    (hX : X ⊆ M.E) (he : e ∈ X) :
    M.tutteConn (X \ {e}) =
      @ite _ (e ∈ M.closure (X \ {e})) (Classical.propDecidable _)
        (@ite _ (e ∈ M✶.closure (X \ {e})) (Classical.propDecidable _)
          (M.tutteConn X + 1) (M.tutteConn X))
        (@ite _ (e ∈ M✶.closure (X \ {e})) (Classical.propDecidable _)
          (M.tutteConn X) (M.tutteConn X - 1)) := by
  classical
  have hsub : X \ {e} ⊆ M.E := sdiff_subset.trans hX
  have he' : e ∈ M.E \ (X \ {e}) := ⟨hX he, notMem_sdiff_of_mem rfl⟩
  have hins : insert e (X \ {e}) = X := insert_sdiff_self_of_mem he
  have htc_ins := tutteConn_insert_eq hsub he'
  rw [hins] at htc_ins
  by_cases hcl : e ∈ M.closure (X \ {e}) <;> by_cases hdual : e ∈ M✶.closure (X \ {e})
  · have htcX := M.tutteConn_add_rank X
    have htcX' := M.tutteConn_add_rank (X \ {e})
    have hcompl : M.E \ (X \ {e}) = insert e (M.E \ X) := by
      ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      by_cases hze : z = e
      · subst hze; simp [hX he, he]
      · simp [hze]
    have hrk1 : M.rk (X \ {e}) = M.rk X := by
      nth_rw 2 [← hins]
      exact ((mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) he'.1).mp hcl).symm
    have hnot_cl : e ∉ M.closure (M.E \ X) := by
      have h := (mem_dual_closure_iff_notMem_closure_sdiff he').mp hdual
      have hs : (M.E \ (X \ {e})) \ {e} = M.E \ X := by
        rw [hcompl]; exact insert_sdiff_self_of_notMem (notMem_sdiff_of_mem he)
      rwa [hs] at h
    have hrk2 : M.rk (M.E \ (X \ {e})) = M.rk (M.E \ X) + 1 := by
      rw [hcompl]
      have hle := rk_insert_le (M.isRkFinite_set (M.E \ X)) e
      have hge := M.rk_mono (subset_insert e (M.E \ X))
      have hne := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set (M.E \ X)) he'.1).not.mp hnot_cl
      omega
    simp only [hcl, hdual, ↓reduceIte] at htc_ins ⊢
    omega
  · simp [hcl, hdual] at htc_ins ⊢; omega
  · simp [hcl, hdual] at htc_ins ⊢; omega
  · simp [hcl, hdual] at htc_ins ⊢; omega

/-- Specialization of `tutteConn_sdiff_singleton_eq` when `e ∈ M.closure (X \ {e})` and
`e ∈ M✶.closure (X \ {e})`. -/
theorem tutteConn_sdiff_singleton_eq_add_one [RankFinite M] (hX : X ⊆ M.E) (he : e ∈ X)
    (hcl : e ∈ M.closure (X \ {e})) (hdual : e ∈ M✶.closure (X \ {e})) :
    M.tutteConn (X \ {e}) = M.tutteConn X + 1 := by
  classical
  rw [tutteConn_sdiff_singleton_eq hX he]
  simp [hcl, hdual]

/-- Specialization of `tutteConn_sdiff_singleton_eq` when `e ∉ M.closure (X \ {e})` and
`e ∉ M✶.closure (X \ {e})`. -/
theorem tutteConn_sdiff_singleton_eq_sub_one [RankFinite M] (hX : X ⊆ M.E) (he : e ∈ X)
    (hcl : e ∉ M.closure (X \ {e})) (hdual : e ∉ M✶.closure (X \ {e})) :
    M.tutteConn (X \ {e}) = M.tutteConn X - 1 := by
  classical
  rw [tutteConn_sdiff_singleton_eq hX he]
  simp [hcl, hdual]

/-- Specialization of `tutteConn_sdiff_singleton_eq` when `e ∈ M.closure (X \ {e})` and
`e ∉ M✶.closure (X \ {e})`. -/
theorem tutteConn_sdiff_singleton_eq_of_mem_closure [RankFinite M] (hX : X ⊆ M.E) (he : e ∈ X)
    (hcl : e ∈ M.closure (X \ {e})) (hdual : e ∉ M✶.closure (X \ {e})) :
    M.tutteConn (X \ {e}) = M.tutteConn X := by
  classical
  rw [tutteConn_sdiff_singleton_eq hX he]
  simp [hcl, hdual]

/-- Specialization of `tutteConn_sdiff_singleton_eq` when `e ∉ M.closure (X \ {e})` and
`e ∈ M✶.closure (X \ {e})`. -/
theorem tutteConn_sdiff_singleton_eq_of_mem_dual_closure [RankFinite M] (hX : X ⊆ M.E)
    (he : e ∈ X) (hcl : e ∉ M.closure (X \ {e})) (hdual : e ∈ M✶.closure (X \ {e})) :
    M.tutteConn (X \ {e}) = M.tutteConn X := by
  classical
  rw [tutteConn_sdiff_singleton_eq hX he]
  simp [hcl, hdual]

end MinorInsertionConnectivity

/-! ### 5. Pointed Vertical and Cyclic `k`-Separations -/

section TripleSeparations

variable {α : Type*} {M : Matroid α} {k : ℕ} {X Y : Set α} {e : α}

/-- A pointed triple `(X, {e}, Y)` is a *vertical `k`-separation* of `M` if `(X, {e}, Y)` partitions
`M.E` with `1 ≤ k`, `M.tutteConn X = M.tutteConn Y = k - 1`, `e ∈ M.closure X ∩ M.closure Y`, and
`k ≤ M.rk X`, `k ≤ M.rk Y`. -/
@[expose] def isVerticalTripleSep (M : Matroid α) (k : ℕ) (X : Set α) (e : α) (Y : Set α) : Prop :=
  1 ≤ k ∧ e ∈ M.E ∧ X ⊆ M.E ∧ Y ⊆ M.E ∧ Disjoint X Y ∧ e ∉ X ∧ e ∉ Y ∧
    X ∪ insert e Y = M.E ∧ M.tutteConn X = k - 1 ∧ M.tutteConn Y = k - 1 ∧
    e ∈ M.closure X ∧ e ∈ M.closure Y ∧ k ≤ M.rk X ∧ k ≤ M.rk Y

/-- Unfolding characterization of `PaperLib.Matroid.isVerticalTripleSep`. -/
theorem isVerticalTripleSep_def (M : Matroid α) (k : ℕ) (X : Set α) (e : α) (Y : Set α) :
    isVerticalTripleSep M k X e Y ↔
      1 ≤ k ∧ e ∈ M.E ∧ X ⊆ M.E ∧ Y ⊆ M.E ∧ Disjoint X Y ∧ e ∉ X ∧ e ∉ Y ∧
        X ∪ insert e Y = M.E ∧ M.tutteConn X = k - 1 ∧ M.tutteConn Y = k - 1 ∧
        e ∈ M.closure X ∧ e ∈ M.closure Y ∧ k ≤ M.rk X ∧ k ≤ M.rk Y := Iff.rfl

/-- Characterization of `PaperLib.Matroid.isVerticalTripleSep`. -/
theorem isVerticalTripleSep_iff :
    isVerticalTripleSep M k X e Y ↔
      1 ≤ k ∧ e ∈ M.E ∧ X ⊆ M.E ∧ Y ⊆ M.E ∧ Disjoint X Y ∧ e ∉ X ∧ e ∉ Y ∧
        X ∪ insert e Y = M.E ∧ M.tutteConn X = k - 1 ∧ M.tutteConn Y = k - 1 ∧
        e ∈ M.closure X ∧ e ∈ M.closure Y ∧ k ≤ M.rk X ∧ k ≤ M.rk Y := Iff.rfl

/-- A pointed triple `(X, {e}, Y)` is a *cyclic `k`-separation* of `M` if it is a vertical
`k`-separation of `M✶`. -/
@[expose] def isCyclicTripleSep (M : Matroid α) (k : ℕ) (X : Set α) (e : α) (Y : Set α) : Prop :=
  isVerticalTripleSep M✶ k X e Y

/-- Unfolding characterization of `PaperLib.Matroid.isCyclicTripleSep`. -/
theorem isCyclicTripleSep_def (M : Matroid α) (k : ℕ) (X : Set α) (e : α) (Y : Set α) :
    isCyclicTripleSep M k X e Y ↔ isVerticalTripleSep M✶ k X e Y := Iff.rfl

/-- Characterization of `PaperLib.Matroid.isCyclicTripleSep`. -/
theorem isCyclicTripleSep_iff :
    isCyclicTripleSep M k X e Y ↔ isVerticalTripleSep M✶ k X e Y := Iff.rfl

/-- Cyclic triple separations of `M✶` are vertical triple separations of `M`. -/
@[simp] theorem isCyclicTripleSep_dual_iff (M : Matroid α) (k : ℕ)
    (X : Set α) (e : α) (Y : Set α) :
    isCyclicTripleSep M✶ k X e Y ↔ isVerticalTripleSep M k X e Y := by
  rw [isCyclicTripleSep_def, dual_dual]

/-- Vertical triple separations of `M✶` are cyclic triple separations of `M`. -/
@[simp] theorem isVerticalTripleSep_dual_iff (M : Matroid α) (k : ℕ)
    (X : Set α) (e : α) (Y : Set α) :
    isVerticalTripleSep M✶ k X e Y ↔ isCyclicTripleSep M k X e Y := by
  rw [isCyclicTripleSep_def]

/-- Symmetry of `PaperLib.Matroid.isVerticalTripleSep` in `X` and `Y`. -/
theorem isVerticalTripleSep_symm (h : isVerticalTripleSep M k X e Y) :
    isVerticalTripleSep M k Y e X := by
  rcases h with ⟨hk, he, hXE, hYE, hdj, heX, heY, hun, htcX, htcY, hclX, hclY, hrkX, hrkY⟩
  have hun' : Y ∪ insert e X = M.E := by
    rw [← hun, ← singleton_union, ← singleton_union]; tauto_set
  exact ⟨hk, he, hYE, hXE, hdj.symm, heY, heX, hun', htcY, htcX, hclY, hclX, hrkY, hrkX⟩

/-- Symmetry of `PaperLib.Matroid.isCyclicTripleSep` in `X` and `Y`. -/
theorem isCyclicTripleSep_symm (h : isCyclicTripleSep M k X e Y) :
    isCyclicTripleSep M k Y e X := isVerticalTripleSep_symm h

/-- Every pointed vertical `k`-separation `(X, {e}, Y)` yields a vertical `k`-separation `X`. -/
theorem isVerticalSeparation_of_isVerticalTripleSep [RankFinite M]
    (h : isVerticalTripleSep M k X e Y) : M.IsVerticalSeparation k X := by
  rcases h with ⟨hk, _, hXE, _, hdj, heX, _, hun, htcX, _, _, _, hrkX, hrkY⟩
  have hcompl : M.E \ X = insert e Y := by
    rw [← hun]; ext z; simp only [mem_sdiff, mem_union, mem_insert_iff]
    refine ⟨fun ⟨hz, hzX⟩ ↦ hz.resolve_left hzX, fun hz ↦ ⟨Or.inr hz, ?_⟩⟩
    rcases hz with rfl | hzY
    · exact heX
    · exact disjoint_left.mp hdj.symm hzY
  refine ⟨hk, hXE, hrkX, ?_, by omega⟩
  rw [hcompl]; exact hrkY.trans (M.rk_mono (subset_insert e Y))

/-- Every pointed cyclic `k`-separation `(X, {e}, Y)` yields a cyclic `k`-separation `X`. -/
theorem isCyclicSeparation_of_isCyclicTripleSep [M.Finite]
    (h : isCyclicTripleSep M k X e Y) : M.IsCyclicSeparation k X :=
  isVerticalSeparation_of_isVerticalTripleSep h

/-- Adjoining the apex `e` to `X` in a pointed vertical `k`-separation `(X, {e}, Y)` preserves
Tutte connectivity `k - 1`. -/
theorem isVerticalTripleSep_tutteConn_insert [RankFinite M]
    (h : isVerticalTripleSep M k X e Y) : M.tutteConn (insert e X) = k - 1 := by
  rcases h with ⟨_, he, hXE, _, hdj, heX, heY, hun, htcX, _, hclX, hclY, _, _⟩
  have hsdiff : (M.E \ X) \ {e} = Y := by
    rw [← hun]
    ext z
    simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, fun hzY ↦ ⟨⟨Or.inr (Or.inr hzY), disjoint_left.mp hdj.symm hzY⟩,
      fun h ↦ heY (h ▸ hzY)⟩⟩
    rintro ⟨⟨hzX | rfl | hzY, hnotX⟩, hne⟩
    · exact absurd hzX hnotX
    · exact absurd rfl hne
    · exact hzY
  have hnot_dual : e ∉ M✶.closure X := by
    rw [mem_dual_closure_iff_notMem_closure_sdiff ⟨he, heX⟩, hsdiff, not_not]
    exact hclY
  rw [tutteConn_insert_eq_of_mem_closure hXE ⟨he, heX⟩ hclX hnot_dual, htcX]

/-- Adjoining the apex `e` to `X` in a pointed cyclic `k`-separation `(X, {e}, Y)` preserves
Tutte connectivity `k - 1`. -/
theorem isCyclicTripleSep_tutteConn_insert [M.Finite]
    (h : isCyclicTripleSep M k X e Y) : M.tutteConn (insert e X) = k - 1 := by
  rw [← dual_tutteConn_eq]
  exact isVerticalTripleSep_tutteConn_insert h

end TripleSeparations

/-! ### 6. Detachable Pairs in Matroids -/

section DetachablePairs

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {e f : α}

/-- Two elements `e` and `f` form a *detachable pair* in `M` if `e, f ∈ M.E`, `e ≠ f`, and at least
one of `M ＼ {e, f}` or `M ／ {e, f}` is Tutte `3`-connected. -/
@[expose] def isDetachablePair (M : Matroid α) (e f : α) : Prop :=
  e ∈ M.E ∧ f ∈ M.E ∧ e ≠ f ∧ ((M ＼ {e, f}).ThreeConnected ∨ (M ／ {e, f}).ThreeConnected)

/-- Unfolding characterization of `PaperLib.Matroid.isDetachablePair`. -/
theorem isDetachablePair_def (M : Matroid α) (e f : α) :
    isDetachablePair M e f ↔
      e ∈ M.E ∧ f ∈ M.E ∧ e ≠ f ∧
        ((M ＼ {e, f}).ThreeConnected ∨ (M ／ {e, f}).ThreeConnected) := Iff.rfl

/-- Characterization of `PaperLib.Matroid.isDetachablePair`. -/
theorem isDetachablePair_iff :
    isDetachablePair M e f ↔
      e ∈ M.E ∧ f ∈ M.E ∧ e ≠ f ∧
        ((M ＼ {e, f}).ThreeConnected ∨ (M ／ {e, f}).ThreeConnected) := Iff.rfl

/-- A matroid `M` *has a detachable pair* if there exist `e, f` forming a detachable pair in `M`. -/
@[expose] def hasDetachablePair (M : Matroid α) : Prop := ∃ e f, isDetachablePair M e f

/-- Unfolding characterization of `PaperLib.Matroid.hasDetachablePair`. -/
theorem hasDetachablePair_def (M : Matroid α) :
    hasDetachablePair M ↔ ∃ e f, isDetachablePair M e f := Iff.rfl

/-- Characterization of `PaperLib.Matroid.hasDetachablePair`. -/
theorem hasDetachablePair_iff :
    hasDetachablePair M ↔ ∃ e f, isDetachablePair M e f := Iff.rfl

/-- Symmetry of `PaperLib.Matroid.isDetachablePair` in `e` and `f`. -/
theorem isDetachablePair_comm : isDetachablePair M e f ↔ isDetachablePair M f e := by
  simp only [isDetachablePair_def, Set.pair_comm e f]; tauto

/-- Whitney duality invariance of `PaperLib.Matroid.isDetachablePair` on finite matroids. -/
@[simp] theorem isDetachablePair_dual_iff (M : Matroid α) [M.Finite] (e f : α) :
    isDetachablePair M✶ e f ↔ isDetachablePair M e f := by
  rw [isDetachablePair_def, isDetachablePair_def, dual_ground, ← dual_contract, ← dual_delete,
    threeConnected_dual_iff, threeConnected_dual_iff, or_comm]

/-- Whitney duality invariance of `PaperLib.Matroid.hasDetachablePair` on finite matroids. -/
@[simp] theorem hasDetachablePair_dual_iff (M : Matroid α) [M.Finite] :
    hasDetachablePair M✶ ↔ hasDetachablePair M := by
  simp only [hasDetachablePair_def, isDetachablePair_dual_iff]

private lemma iso_image_singleton (φ : M.Iso N) {x : α} (hx : x ∈ M.E) :
    φ.image {x} = {(φ.toEquiv ⟨x, hx⟩ : β)} := by
  ext y; simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congr_arg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (φ.toEquiv ⟨x, hx⟩).2, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

private lemma iso_image_pair (φ : M.Iso N) {x y : α} (hx : x ∈ M.E) (hy : y ∈ M.E) :
    φ.image {x, y} = {(φ.toEquiv ⟨x, hx⟩ : β), (φ.toEquiv ⟨y, hy⟩ : β)} := by
  rw [← singleton_union, φ.image_union, iso_image_singleton φ hx, iso_image_singleton φ hy,
    singleton_union]

private lemma Iso.hasDetachablePair_of_iso (φ : M.Iso N) (h : hasDetachablePair M) :
    hasDetachablePair N := by
  obtain ⟨e, f, he, hf, hef, hdc⟩ := h
  refine ⟨(φ.toEquiv ⟨e, he⟩ : β), (φ.toEquiv ⟨f, hf⟩ : β),
    (φ.toEquiv ⟨e, he⟩).2, (φ.toEquiv ⟨f, hf⟩).2,
    fun hEq ↦ hef (congr_arg Subtype.val (φ.toEquiv.injective (Subtype.ext hEq))), ?_⟩
  have hpair := iso_image_pair φ he hf
  have hsub : ({e, f} : Set α) ⊆ M.E := pair_subset he hf
  rcases hdc with hdel | hcon
  · left; have φdel := φ.delete hsub; rw [hpair] at φdel; exact φdel.threeConnected_iff.mp hdel
  · right; have φcon := φ.contract hsub; rw [hpair] at φcon; exact φcon.threeConnected_iff.mp hcon

/-- Bundled matroid isomorphisms preserve `PaperLib.Matroid.hasDetachablePair`. -/
theorem Iso.hasDetachablePair_iff (φ : M.Iso N) :
    hasDetachablePair M ↔ hasDetachablePair N :=
  ⟨Iso.hasDetachablePair_of_iso φ, Iso.hasDetachablePair_of_iso φ.symm⟩

/-- Matroid isomorphism preserves `PaperLib.Matroid.hasDetachablePair`. -/
theorem IsIso.hasDetachablePair_iff (h : M.IsIso N) :
    hasDetachablePair M ↔ hasDetachablePair N :=
  let ⟨φ⟩ := h; Iso.hasDetachablePair_iff φ

end DetachablePairs

/-! ### 7. Compiled Zero-Axiom Non-Degenerate Witnesses -/

section Witnesses

private lemma fanoMatroid_eq :
    fanoMatroid = vectorMatroid (ZMod 2) fanoVec Set.univ := rfl

private lemma fanoMatroid_indep_of_ncard_le_two_aux {I : Set (Fin 7)} (hI : I.ncard ≤ 2) :
    fanoMatroid.Indep I := by
  classical
  have hne0 : ∀ i : Fin 7, fanoVec i ≠ 0 := fun i h0 ↦
    let ⟨j, hj⟩ := (by decide : ∀ x : Fin 7, ∃ j : Fin 3, fanoVec x j ≠ 0) i
    hj (congr_fun h0 j)
  have hinj : Function.Injective fanoVec := fun a b hab ↦
    (by decide : ∀ x y : Fin 7, (∀ j : Fin 3, fanoVec x j = fanoVec y j) → x = y) a b
      (fun j ↦ congr_fun hab j)
  rw [fanoMatroid_eq, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  rcases le_or_gt I.ncard 1 with h1 | h2
  · rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact linearIndependent_empty_type
    · rw [Set.Subsingleton.eq_singleton_of_mem ((Set.ncard_le_one (Set.toFinite I)).mp h1) ha]
      exact LinearIndepOn.singleton (hne0 a)
  · obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp (by omega : I.ncard = 2)
    change LinearIndepOn (ZMod 2) fanoVec {a, b}
    rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hab)]
    refine ⟨LinearIndepOn.singleton (hne0 b), fun hmem ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (image_singleton ▸ hmem)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
    · exact hne0 a (by simpa using hc.symm)
    · exact hab (hinj (by simpa using hc.symm))

/-- `{0, 1, 3}` is a triangle of `fanoMatroid`. -/
theorem fanoMatroid_isTriangle_zero_one_three :
    isTriangle fanoMatroid ({0, 1, 3} : Set (Fin 7)) := by
  classical
  let C : Set (Fin 7) := {0, 1, 3}
  have hcard : C.ncard = 3 := by rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
  refine ⟨?_, hcard⟩
  change fanoMatroid.IsCircuit C
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨?_, fun e heC ↦ fanoMatroid_indep_of_ncard_le_two_aux (by
    have := ncard_insert_of_notMem (by simp : e ∉ C \ {e}) (Set.toFinite _)
    rw [insert_sdiff_singleton, insert_eq_of_mem heC, hcard] at this; omega)⟩
  rw [dep_iff, fanoMatroid_ground, and_iff_left (subset_univ C), fanoMatroid_eq,
    vectorMatroid_indep_iff, and_iff_right (subset_univ C)]
  intro hli
  let s : Finset C := {⟨0, by simp [C]⟩, ⟨1, by simp [C]⟩, ⟨3, by simp [C]⟩}
  have h0 : ∑ x ∈ s, (1 : ZMod 2) • fanoVec x.1 = 0 := by
    simp only [s, one_smul]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext i; fin_cases i <;> decide
  exact one_ne_zero
    (linearIndependent_iff'.mp hli s (fun _ ↦ 1) h0 ⟨0, by simp [C]⟩ (by simp [s]))

/-- The Fano matroid $F_7$ has at least one triangle. -/
theorem fanoMatroid_has_triangle : ∃ T : Set (Fin 7), isTriangle fanoMatroid T :=
  ⟨{0, 1, 3}, fanoMatroid_isTriangle_zero_one_three⟩

private lemma fanoVec_dep_eq_add {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hne0 : ∀ i : Fin 7, fanoVec i ≠ 0) (hinj : Function.Injective fanoVec)
    (hdep : ¬ fanoMatroid.Indep {a, b, c}) :
    fanoVec c = fanoVec a + fanoVec b := by
  classical
  have habInd : LinearIndepOn (ZMod 2) fanoVec {a, b} := by
    have h := fanoMatroid_indep_of_ncard_le_two_aux (I := {a, b}) (by rw [ncard_pair hab])
    rwa [fanoMatroid_eq, vectorMatroid_indep_iff, and_iff_right (subset_univ _)] at h
  have hnot : ¬ LinearIndepOn (ZMod 2) fanoVec (insert c {a, b}) := by
    have hset : insert c ({a, b} : Set (Fin 7)) = {a, b, c} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hset]
    rwa [fanoMatroid_eq, vectorMatroid_indep_iff, and_iff_right (subset_univ _)] at hdep
  have hmem : fanoVec c ∈ Submodule.span (ZMod 2) (fanoVec '' {a, b}) := by
    by_contra hnotmem
    exact hnot ((linearIndepOn_insert (by simp [hac.symm, hbc.symm])).mpr ⟨habInd, hnotmem⟩)
  obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp (image_pair fanoVec a b ▸ hmem)
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz2 c₀ with rfl | rfl <;> rcases hz2 c₁ with rfl | rfl
  · exact absurd (by simpa using hc.symm) (hne0 c)
  · exact absurd (hinj (by simpa using hc)) hbc
  · exact absurd (hinj (by simpa using hc)) hac
  · simpa using hc.symm

/-- The Fano matroid $F_7$ has no triads (`3`-element cocircuits). -/
theorem fanoMatroid_not_isTriad (T : Set (Fin 7)) : ¬ isTriad fanoMatroid T := by
  classical
  rintro ⟨hK, hcard⟩
  have hne0 : ∀ i : Fin 7, fanoVec i ≠ 0 := fun i h0 ↦
    let ⟨j, hj⟩ := (by decide : ∀ x : Fin 7, ∃ j : Fin 3, fanoVec x j ≠ 0) i
    hj (congr_fun h0 j)
  have hinj : Function.Injective fanoVec := fun a b hab ↦
    (by decide : ∀ x y : Fin 7, (∀ j : Fin 3, fanoVec x j = fanoVec y j) → x = y) a b
      (fun j ↦ congr_fun hab j)
  have hrk_dual : fanoMatroid✶.rk T + 1 = T.ncard := isCircuit_rk_add_one hK
  have hdual := fanoMatroid.dual_rk_add_rank (subset_univ T)
  rw [fanoMatroid_rank, fanoMatroid_ground] at hdual
  have hrkS : fanoMatroid.rk (Set.univ \ T) = 2 := by omega
  have hsum : T.ncard + (Set.univ \ T).ncard = 7 := by
    rw [← ncard_union_eq disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _),
      union_sdiff_cancel (subset_univ T), ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hScard : (Set.univ \ T).ncard = 4 := by omega
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (Set.univ \ T).ncard)
  have hdiffCard : ((Set.univ \ T) \ {a, b}).ncard = 2 := by
    rw [ncard_sdiff (pair_subset ha hb) (Set.toFinite _), hScard, ncard_pair hab]
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < ((Set.univ \ T) \ {a, b}).ncard)
  have hnotInd : ∀ c ∈ (Set.univ \ T) \ {a, b}, ¬ fanoMatroid.Indep {a, b, c} := by
    intro c ⟨hcS, hcab⟩ hind
    have hac : a ≠ c := fun h ↦ hcab (h ▸ mem_insert a _)
    have hbc : b ≠ c := fun h ↦ hcab (h ▸ mem_insert_of_mem a (mem_singleton b))
    have hsub : ({a, b, c} : Set (Fin 7)) ⊆ Set.univ \ T :=
      insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hcS))
    have hcard3 : ({a, b, c} : Set (Fin 7)).ncard = 3 := by
      rw [ncard_insert_of_notMem (by simp [hab, hac]), ncard_pair hbc]
    have hle : 3 ≤ fanoMatroid.rk (Set.univ \ T) := by
      rw [← hcard3, ← hind.rk_eq_ncard]; exact fanoMatroid.rk_mono hsub
    omega
  have heq1 : fanoVec c₁ = fanoVec a + fanoVec b :=
    fanoVec_dep_eq_add hab (fun h ↦ hc₁.2 (h ▸ mem_insert a _))
      (fun h ↦ hc₁.2 (h ▸ mem_insert_of_mem a (mem_singleton b))) hne0 hinj (hnotInd c₁ hc₁)
  have heq2 : fanoVec c₂ = fanoVec a + fanoVec b :=
    fanoVec_dep_eq_add hab (fun h ↦ hc₂.2 (h ▸ mem_insert a _))
      (fun h ↦ hc₂.2 (h ▸ mem_insert_of_mem a (mem_singleton b))) hne0 hinj (hnotInd c₂ hc₂)
  exact hc₁₂ (hinj (heq1.trans heq2.symm))

-- Positive triad witness on `fanoMatroid✶` and positive triangle–triad intersection on `unif 2 4`.
example :
    isTriad fanoMatroid✶ ({0, 1, 3} : Set (Fin 7)) ∧
      isTriangle (unif 2 4) ({0, 1, 2} : Set (Fin 4)) ∧
      isTriad (unif 2 4) ({1, 2, 3} : Set (Fin 4)) ∧
      2 ≤ (({0, 1, 2} : Set (Fin 4)) ∩ ({1, 2, 3} : Set (Fin 4))).ncard := by
  let T : Set (Fin 4) := {0, 1, 2}
  let K : Set (Fin 4) := {1, 2, 3}
  have hTcard : T.ncard = 3 := by rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
  have hTenc : T.encard = 3 := by rw [← (Set.toFinite T).cast_ncard_eq, hTcard]; rfl
  have hT : isTriangle (unif 2 4) T := ⟨unif_isCircuit_iff.mpr hTenc, hTcard⟩
  have hKcard : K.ncard = 3 := by rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
  have hKenc : K.encard = 3 := by rw [← (Set.toFinite K).cast_ncard_eq, hKcard]; rfl
  have hK : isTriad (unif 2 4) K :=
    ⟨by rw [isCocircuit_def, unif_dual_eq (by decide : 2 ≤ 4), unif_isCircuit_iff]; exact hKenc,
      hKcard⟩
  have hne : (T ∩ K).Nonempty := ⟨1, by simp [T, K]⟩
  exact ⟨(isTriad_dual_iff fanoMatroid {0, 1, 3}).mpr fanoMatroid_isTriangle_zero_one_three,
    hT, hK, two_le_ncard_inter_of_isTriangle_of_isTriad hT hK hne⟩

/-- `{0, 1, 2, 3}` is a quad of `unif 3 6`. -/
theorem unif_three_six_isQuad : isQuad (unif 3 6) ({0, 1, 2, 3} : Set (Fin 6)) := by
  let Q : Set (Fin 6) := {0, 1, 2, 3}
  have hcard : Q.ncard = 4 := by
    rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide),
      ncard_pair (by decide)]
  have henc : Q.encard = 4 := by rw [← (Set.toFinite Q).cast_ncard_eq, hcard]; rfl
  have hK : (unif 3 6).IsCocircuit Q := by
    rw [isCocircuit_def, unif_dual_eq (by decide : 3 ≤ 6), unif_isCircuit_iff]; exact henc
  exact ⟨unif_isCircuit_iff.mpr henc, hK, hcard⟩

private lemma unif_delete_pair_iso (k n : ℕ) {e f : Fin (n + 2)} (hef : e ≠ f) :
    ((unif k (n + 2)) ＼ ({e, f} : Set (Fin (n + 2)))).IsIso (unif k n) := by
  rw [show ({e, f} : Set (Fin (n + 2))) = {e} ∪ {f} from singleton_union.symm, ← delete_delete]
  let iso₁ := unifDeleteElemIso k (n + 1) e
  have hf_mem : f ∈ ((unif k (n + 2)) ＼ {e}).E := by
    rw [delete_ground]; exact ⟨mem_univ f, hef.symm⟩
  let y : Fin (n + 1) := (iso₁.toEquiv ⟨f, hf_mem⟩).1
  have himg : iso₁.image {f} = {y} := iso_image_singleton iso₁ hf_mem
  have iso₂ : (((unif k (n + 2)) ＼ {e}) ＼ {f}).Iso ((unif k (n + 1)) ＼ {y}) := by
    simpa only [himg] using iso₁.delete (singleton_subset_iff.mpr hf_mem)
  exact ⟨iso₂.trans (unifDeleteElemIso k n y)⟩

/-- `unif 2 6` admits a detachable pair (via deletion to `unif 2 4`). -/
theorem unif_two_six_hasDetachablePair : hasDetachablePair (unif 2 6) := by
  refine ⟨0, 1, mem_univ 0, mem_univ 1, by decide, Or.inl ?_⟩
  exact ((unif_delete_pair_iso 2 4 (by decide : (0 : Fin 6) ≠ 1)).threeConnected_iff).mpr
    unif_two_four_internallyFourConnected.threeConnected

/-- `unif 4 6` admits a detachable pair (via contraction to `unif 2 4`, dual to `unif 2 6`). -/
theorem unif_four_six_hasDetachablePair : hasDetachablePair (unif 4 6) := by
  have hdual : (unif 2 6)✶ = unif 4 6 := unif_dual_eq (by decide : 2 ≤ 6)
  rw [← hdual, hasDetachablePair_dual_iff]; exact unif_two_six_hasDetachablePair

/-- `unif 3 6` admits no detachable pair (`unif 3 4` and `unif 1 4` both have `2`-separations). -/
theorem not_unif_three_six_hasDetachablePair : ¬ hasDetachablePair (unif 3 6) := by
  rintro ⟨e, f, _, _, hef, hdc⟩
  have hdel : ((unif 3 6) ＼ ({e, f} : Set (Fin 6))).ThreeConnected := by
    rcases hdc with h | h
    · exact h
    · have hdual : (unif 3 6)✶ = unif 3 6 := unif_dual_eq (by decide : 3 ≤ 6)
      rw [← hdual, ← dual_delete, threeConnected_dual_iff] at h; exact h
  have h3 : (unif 3 4).ThreeConnected :=
    ((unif_delete_pair_iso 3 4 hef).threeConnected_iff).mp hdel
  let X : Set (Fin 4) := {0, 1}
  have hXcard : X.ncard = 2 := ncard_pair (by decide)
  have hcompl : (unif 3 4).E \ X = {2, 3} := by rw [unif_ground]; ext z; fin_cases z <;> decide
  have hcomplCard : ((unif 3 4).E \ X).ncard = 2 := by rw [hcompl]; exact ncard_pair (by decide)
  have htc : (unif 3 4).tutteConn X ≤ 1 := by
    rw [tutteConn_def, hcompl, unif_rk_eq, unif_rk_eq, unif_rank_eq, hXcard,
      ncard_pair (by decide)]
    decide
  exact (h3 X).2 ⟨by omega, subset_univ X, by omega, by omega, htc⟩

private def tripleSepVec : Fin 5 → (Fin 3 → ZMod 2)
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![1, 1, 0]
  | 3 => ![0, 0, 1]
  | 4 => ![1, 1, 1]

/-- Non-vacuity witness for pointed vertical and cyclic `2`-separations: a `5`-element rank-`3`
binary matroid admitting `({0, 1}, {2}, {3, 4})` as a vertical `2`-separation (and cyclic in
the dual). -/
theorem exists_isVerticalTripleSep_and_isCyclicTripleSep :
    ∃ M : Matroid (Fin 5), M.Finite ∧
      isVerticalTripleSep M 2 {0, 1} 2 {3, 4} ∧
      isCyclicTripleSep M✶ 2 {0, 1} 2 {3, 4} := by
  classical
  let M : Matroid (Fin 5) := vectorMatroid (ZMod 2) tripleSepVec Set.univ
  have hE : M.E = Set.univ := rfl
  have hXind : M.Indep ({0, 1} : Set (Fin 5)) := by
    rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _)]
    let e : Fin 2 ≃ ({0, 1} : Set (Fin 5)) :=
      { toFun := fun | 0 => ⟨0, by simp⟩ | 1 => ⟨1, by simp⟩
        invFun := fun ⟨x, _⟩ ↦ if x = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> decide }
    rw [← linearIndependent_equiv e]
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have h0 : c 0 = 0 := by simpa [e, tripleSepVec, Fin.sum_univ_two] using congr_fun hc 0
    have h1 : c 1 = 0 := by simpa [e, tripleSepVec, Fin.sum_univ_two] using congr_fun hc 1
    fin_cases i <;> [exact h0; exact h1]
  have hYind : M.Indep ({3, 4} : Set (Fin 5)) := by
    rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _)]
    let e : Fin 2 ≃ ({3, 4} : Set (Fin 5)) :=
      { toFun := fun | 0 => ⟨3, by simp⟩ | 1 => ⟨4, by simp⟩
        invFun := fun ⟨x, _⟩ ↦ if x = 3 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> decide }
    rw [← linearIndependent_equiv e]
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have h0 : c 1 = 0 := by simpa [e, tripleSepVec, Fin.sum_univ_two] using congr_fun hc 0
    have h2 : c 0 + c 1 = 0 := by simpa [e, tripleSepVec, Fin.sum_univ_two] using congr_fun hc 2
    fin_cases i
    · rw [h0, add_zero] at h2; exact h2
    · exact h0
  have hclX : (2 : Fin 5) ∈ M.closure ({0, 1} : Set (Fin 5)) := by
    change (2 : Fin 5) ∈ (vectorMatroid (ZMod 2) tripleSepVec Set.univ).closure {0, 1}
    rw [mem_vectorMatroid_closure_iff, inter_univ, image_pair]
    exact ⟨trivial, Submodule.mem_span_pair.mpr ⟨1, 1, by ext i; fin_cases i <;> decide⟩⟩
  have hclY : (2 : Fin 5) ∈ M.closure ({3, 4} : Set (Fin 5)) := by
    change (2 : Fin 5) ∈ (vectorMatroid (ZMod 2) tripleSepVec Set.univ).closure {3, 4}
    rw [mem_vectorMatroid_closure_iff, inter_univ, image_pair]
    exact ⟨trivial, Submodule.mem_span_pair.mpr ⟨1, 1, by ext i; fin_cases i <;> decide⟩⟩
  have hrkX : M.rk ({0, 1} : Set (Fin 5)) = 2 := by rw [hXind.rk_eq_ncard, ncard_pair (by decide)]
  have hrkY : M.rk ({3, 4} : Set (Fin 5)) = 2 := by rw [hYind.rk_eq_ncard, ncard_pair (by decide)]
  have hrank : M.rank = 3 := by
    have hspan : Submodule.span (ZMod 2) (tripleSepVec '' Set.univ) = ⊤ :=
      eq_top_iff.mpr fun v _ ↦ by
        rw [show v = v 0 • tripleSepVec 0 + v 1 • tripleSepVec 1 + v 2 • tripleSepVec 3 by
          ext i; fin_cases i <;> simp [tripleSepVec]]
        exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, trivial, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, trivial, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, trivial, rfl⟩))
    rw [vectorMatroid_rank_eq_finrank, hspan, finrank_top, Module.finrank_fin_fun]
  have hcomplX : M.E \ ({0, 1} : Set (Fin 5)) = insert 2 {3, 4} := by
    rw [hE]; ext z; fin_cases z <;> decide
  have hcomplY : M.E \ ({3, 4} : Set (Fin 5)) = insert 2 {0, 1} := by
    rw [hE]; ext z; fin_cases z <;> decide
  have hrk234 : M.rk (insert (2 : Fin 5) {3, 4}) = 2 := by
    rw [← rk_closure_eq, closure_insert_eq_of_mem_closure hclY, rk_closure_eq, hrkY]
  have hrk201 : M.rk (insert (2 : Fin 5) {0, 1}) = 2 := by
    rw [← rk_closure_eq, closure_insert_eq_of_mem_closure hclX, rk_closure_eq, hrkX]
  have htcX : M.tutteConn ({0, 1} : Set (Fin 5)) = 1 := by
    rw [tutteConn_def, hcomplX, hrkX, hrk234, hrank]
  have htcY : M.tutteConn ({3, 4} : Set (Fin 5)) = 1 := by
    rw [tutteConn_def, hcomplY, hrkY, hrk201, hrank]
  have hv : isVerticalTripleSep M 2 {0, 1} 2 {3, 4} := by
    refine ⟨by omega, mem_univ 2, subset_univ _, subset_univ _, ?_, by decide, by decide,
      ?_, htcX, htcY, hclX, hclY, by omega, by omega⟩
    · rw [disjoint_left]; intro z hz1 hz2; fin_cases z <;> simp_all
    · rw [hE]; ext z; fin_cases z <;> decide
  exact ⟨M, inferInstance, hv, (isCyclicTripleSep_dual_iff M 2 {0, 1} 2 {3, 4}).mpr hv⟩

end Witnesses

end PaperLib.Matroid
