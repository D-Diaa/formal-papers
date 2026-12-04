/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.AlgebraicTopology.Homotopy.Relative.Deformation
import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.HomotopyEquiv
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.CWComplex.Classical.CompactSupport
import TauCeti.Topology.CWComplex.Classical.Cylinder
import TauCeti.Topology.CWComplex.Classical.Extension
import TauCeti.Topology.CWComplex.Classical.OpenCells
import TauCeti.Topology.CWComplex.Classical.Quotient
import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.Covering.Convex

/-!
# Local connectivity, covering lifts, and extension for relative CW complexes

This file establishes three foundational groups of results for arbitrary-dimensional Hausdorff
relative CW complexes `(C, D)` in a topological space `X`:

1. **Local path-connectedness and semilocal simple connectivity** (Hatcher, Proposition A.4):
   * `PaperLib.Topology.RelCWComplex.locallyPathConnectedSpace_of_base`: if the base `D` is locally
     path-connected, then so is `C`, via the quotient presentation of `C` as a quotient of `D`
     disjoint union with the closed unit balls.
   * `PaperLib.Topology.RelCWComplex.semilocallySimplyConnectedSpace_of_base`: if the base `D` is
     semilocally simply connected, then so is `C`, with no dimension or local-finiteness
     assumption. Around each point `x ∈ C`, an open neighbourhood `U = ⋃ m, U_{k + m}` is built
     inductively across all skeleta using radial outer-shell collars compatible with
     `TauCeti.skeletonNeighborhoodHomotopy`; compact support of loops pulls any loop in `U` into a
     finite stage `U_{k + N}`, and finitely many radial pushes deform it into the initial stage
     `U_k` where it is null-homotopic in `C`.
   * Corollaries for absolute CW complexes (`PaperLib.Topology.CWComplex.locallyPathConnectedSpace`,
     `PaperLib.Topology.CWComplex.semilocallySimplyConnectedSpace`) and ambient spaces carrying a
     relative CW structure over a CW base
     (`PaperLib.Topology.RelCWComplex.locallyPathConnectedSpace_univ_of_cwComplex_base`,
     `PaperLib.Topology.RelCWComplex.semilocallySimplyConnectedSpace_univ_of_cwComplex_base`).

2. **Lifting a relative CW structure along a covering map**:
   * `PaperLib.Topology.RelCWComplex.relCWComplexPreimage`: for a covering map `p : E → B` over a
     Hausdorff space `B` and a relative CW complex `(C, D)` in `B`, `(p ⁻¹' C, p ⁻¹' D)` carries a
     lifted relative CW structure whose `n`-cells are pairs of an `n`-cell of `C` and a point of
     `E` over its centre (`PaperLib.Topology.RelCWComplex.cellPreimageEquiv`).

3. **Relative Whitehead, extension, contractibility, and pair-homotopy lemmas**:
   * `PaperLib.Topology.RelCWComplex.exists_homotopyEquiv_subtypeVal_of_isWeakHomotopyEquivalence`:
     if the inclusion `B ↪ X` of the base of a relative CW complex `(univ, B)` is a weak homotopy
     equivalence, then it is the forward map of a homotopy equivalence `B ≃ₕ X`.
   * `PaperLib.Topology.RelCWComplex.exists_extension_of_subsingleton_homotopyGroup`: every
     continuous map `D → Y` into a path-connected space `Y` with trivial positive homotopy groups
     extends over `C`.
   * `RelCWComplex.contractibleSpace_of_cwComplex_base_of_subsingleton_homotopyGroup` (in
     `PaperLib.Topology`): a weakly contractible space `X` carrying a relative CW structure over a
     CW base `B` is contractible.
   * `PaperLib.Topology.RelCWComplex.exists_pairHomotopy_of_contractible`: a homotopy on the base
     `B` between two maps of pairs `(X, B) → (Y, A)` into a contractible target `Y` extends to a
     homotopy of maps of pairs on all of `X`.

All proofs use standard Lean axioms.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1 (Theorem 4.5,
  Lemmas 4.6–4.7) and Appendix (Propositions A.1 and A.4).
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex unitInterval
open scoped Topology.Homotopy

universe u v

namespace PaperLib.Topology.RelCWComplex

/-! ### Local path-connectedness -/

section LocalPathConnected

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- **A Hausdorff relative CW complex over a locally path-connected base is locally
path-connected.** Every relative CW complex is a quotient of the disjoint union of its base and
the closed unit balls of its cells, each of which is convex and hence locally path-connected. -/
theorem locallyPathConnectedSpace_of_base {C D : Set X} [RelCWComplex C D]
    [LocallyPathConnectedSpace D] : LocallyPathConnectedSpace C := by
  have : ∀ m : Σ n, cell C n,
      LocallyPathConnectedSpace (closedBall (0 : Fin m.1 → ℝ) 1) :=
    fun m ↦ (convex_closedBall (0 : Fin m.1 → ℝ) 1).locallyPathConnectedSpace
  exact TauCeti.isQuotientMap_sumElim_base_map.locallyPathConnectedSpace

end LocalPathConnected

/-! ### Semilocal simple connectivity for arbitrary-dimensional relative CW complexes -/

section SemilocallySimplyConnected

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- A subset of a relative CW complex is open in the subspace topology if and only if its
intersection with the base is open in `D` and its preimage under every characteristic map is open
in the closed unit ball. -/
private theorem isOpen_preimage_val_complex_iff {U : Set X} :
    IsOpen (Subtype.val ⁻¹' U : Set C) ↔
      IsOpen (Subtype.val ⁻¹' U : Set D) ∧
        ∀ n (j : cell C n), IsOpen {y : closedBall (0 : Fin n → ℝ) 1 | map n j y ∈ U} := by
  have hq := (TauCeti.isQuotientMap_sumElim_base_map (C := C)).isOpen_preimage
    (s := (Subtype.val ⁻¹' U : Set C))
  rw [← hq, isOpen_sum_iff, isOpen_sigma_iff]
  simp [Sigma.forall, Set.preimage]

/-- Given a subset `U ⊆ skeletonLT C n`, the radial collar in the closed unit ball of an `n`-cell
`i` consisting of points with `2⁻¹ < ‖y‖` whose radial projection onto `S^{n-1}` maps into `U`. -/
private def cellCollar (U : Set X) {n : ℕ} (i : cell C n) : Set (Fin n → ℝ) :=
  {y | y ∈ closedBall 0 1 ∧ (2 : ℝ)⁻¹ < ‖y‖ ∧ map n i (TauCeti.radialPush 2⁻¹ 1 y) ∈ U}

/-- Extending `U ⊆ skeletonLT C n` across the `n`-cells by adding the interior parts of their
radial collars. -/
private def collarStep (n : ℕ) (U : Set X) : Set X :=
  U ∪ ⋃ i : cell C n, map n i '' (cellCollar (C := C) U i ∩ ball 0 1)

omit [T2Space X] in
private lemma subset_collarStep (n : ℕ) (U : Set X) : U ⊆ collarStep (C := C) n U :=
  subset_union_left

private lemma collarStep_subset_skeletonLT {n : ℕ} {U : Set X}
    (hU : U ⊆ (skeletonLT C (n : ℕ∞) : Set X)) :
    collarStep (C := C) n U ⊆ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) := by
  refine union_subset (hU.trans (skeletonLT_mono (by exact_mod_cast n.le_succ))) ?_
  refine iUnion_subset fun i ↦ ?_
  rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
  exact TauCeti.map_mem_skeletonLT_succ i (mem_ball_zero_iff.1 hy).le

private lemma collarStep_inter_skeletonLT {n : ℕ} {U : Set X}
    (hU : U ⊆ (skeletonLT C (n : ℕ∞) : Set X)) :
    collarStep (C := C) n U ∩ (skeletonLT C (n : ℕ∞) : Set X) = U := by
  refine subset_antisymm ?_ (subset_inter (subset_collarStep n U) hU)
  rintro x ⟨hxU | hxcell, hxs⟩
  · exact hxU
  · obtain ⟨i, y, ⟨-, hy⟩, rfl⟩ := by simpa only [mem_iUnion, mem_image] using hxcell
    exact absurd hxs (TauCeti.map_notMem_skeletonLT i (mem_ball_zero_iff.1 hy))

/-- On a closed `n`-cell, membership in `collarStep n U` is precisely membership in the collar
`cellCollar U i`. -/
private lemma map_mem_collarStep_iff {n : ℕ} {U : Set X}
    (hU : U ⊆ (skeletonLT C (n : ℕ∞) : Set X)) (i : cell C n) {y : Fin n → ℝ}
    (hy : y ∈ closedBall 0 1) :
    map n i y ∈ collarStep (C := C) n U ↔ y ∈ cellCollar (C := C) U i := by
  have hyn : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
  rcases hyn.lt_or_eq with hlt | heq
  · constructor
    · rintro (h | h)
      · exact absurd (hU h) (TauCeti.map_notMem_skeletonLT i hlt)
      · obtain ⟨j, z, ⟨hz, hzb⟩, hzy⟩ := by simpa only [mem_iUnion, mem_image] using h
        obtain ⟨rfl, rfl⟩ := (TauCeti.map_eq_map_iff (mem_ball_zero_iff.1 hzb) hlt).1 hzy
        exact hz
    · intro h
      exact Or.inr (mem_iUnion.2 ⟨i, y, ⟨h, mem_ball_zero_iff.2 hlt⟩, rfl⟩)
  · have hfr : map n i y ∈ (skeletonLT C (n : ℕ∞) : Set X) :=
      cellFrontier_subset_skeletonLT n i ⟨y, mem_sphere_zero_iff_norm.2 heq, rfl⟩
    have hpush : TauCeti.radialPush 2⁻¹ 1 y = y :=
      TauCeti.radialPush_of_norm_eq_one (by norm_num) (by norm_num) 1 heq
    constructor
    · intro h
      have h' : map n i y ∈ U := (collarStep_inter_skeletonLT hU).subset ⟨h, hfr⟩
      exact ⟨hy, by rw [heq]; norm_num, by rwa [hpush]⟩
    · rintro ⟨-, -, h'⟩
      rw [hpush] at h'
      exact Or.inl h'

/-- The radial collar `cellCollar U i` is open in the closed unit ball whenever `U` is open in
`skeletonLT C n`. -/
private lemma isOpen_cellCollar {n : ℕ} {U : Set X}
    (hUopen : IsOpen (Subtype.val ⁻¹' U : Set (skeletonLT C (n : ℕ∞) : Set X))) (i : cell C n) :
    IsOpen {y : closedBall (0 : Fin n → ℝ) 1 | (y : Fin n → ℝ) ∈ cellCollar (C := C) U i} := by
  let O : Set (closedBall (0 : Fin n → ℝ) 1) := {y | (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}
  have hOopen : IsOpen O :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  let g : O → (skeletonLT C (n : ℕ∞) : Set X) := fun y ↦
    ⟨map n i (TauCeti.radialPush 2⁻¹ 1 y.1),
      cellFrontier_subset_skeletonLT n i
        ⟨_, mem_sphere_zero_iff_norm.2 (TauCeti.norm_radialPush_one (by norm_num) y.2.le), rfl⟩⟩
  have hgcont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine (continuousOn n i).comp_continuous ?_ fun y ↦
      mem_closedBall_zero_iff.2 (TauCeti.norm_radialPush_le_one 1
        (mem_closedBall_zero_iff.1 y.1.2))
    exact (TauCeti.continuous_radialPush (by norm_num)).comp
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))
  have hpre : IsOpen (g ⁻¹' (Subtype.val ⁻¹' U)) := hUopen.preimage hgcont
  have himg : IsOpen (Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹' U)) :
      Set (closedBall (0 : Fin n → ℝ) 1)) :=
    hOopen.isOpenEmbedding_subtypeVal.isOpenMap _ hpre
  convert himg using 1
  ext y
  simp only [mem_ofPred_eq, cellCollar, y.2, true_and, mem_image, mem_preimage]
  constructor
  · rintro ⟨hy, hmem⟩
    exact ⟨⟨y, hy⟩, hmem, rfl⟩
  · rintro ⟨⟨z, hz⟩, hmem, rfl⟩
    exact ⟨hz, hmem⟩

/-- If `U` is open in `skeletonLT C n`, then `collarStep n U` is open in `skeletonLT C (n + 1)`. -/
private lemma isOpen_collarStep {n : ℕ} {U : Set X}
    (hU : U ⊆ (skeletonLT C (n : ℕ∞) : Set X))
    (hUopen : IsOpen (Subtype.val ⁻¹' U : Set (skeletonLT C (n : ℕ∞) : Set X))) :
    IsOpen (Subtype.val ⁻¹' collarStep (C := C) n U :
      Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) := by
  rw [isOpen_preimage_val_complex_iff]
  refine ⟨?_, fun m ⟨j, hj⟩ ↦ ?_⟩
  · have hD : (Subtype.val ⁻¹' collarStep (C := C) n U : Set D) =
        (Subtype.val ⁻¹' U : Set D) := by
      ext ⟨x, hxD⟩
      have hx : x ∈ (skeletonLT C (n : ℕ∞) : Set X) := (skeletonLT C (n : ℕ∞)).base_subset hxD
      simp only [mem_preimage]
      constructor
      · intro h; exact (collarStep_inter_skeletonLT hU).subset ⟨h, hx⟩
      · intro h; exact subset_collarStep n U h
    rw [hD]
    exact hUopen.preimage (continuous_inclusion (skeletonLT C (n : ℕ∞)).base_subset)
  · have hm : m ≤ n := Nat.lt_succ_iff.1 (by
      simpa only [RelCWComplex.skeletonLT_I, mem_ofPred_eq, Nat.cast_lt] using hj)
    change IsOpen {y : closedBall (0 : Fin m → ℝ) 1 | map m j y ∈ collarStep (C := C) n U}
    rcases hm.lt_or_eq with hlt | rfl
    · have hsub : closedCell (C := C) m j ⊆ (skeletonLT C (n : ℕ∞) : Set X) :=
        (closedCell_subset_skeletonLT m j).trans (skeletonLT_mono (by exact_mod_cast hlt))
      have heq : {y : closedBall (0 : Fin m → ℝ) 1 | map m j y ∈ collarStep (C := C) n U} =
          {y : closedBall (0 : Fin m → ℝ) 1 | map m j y ∈ U} := by
        ext y
        have hy : map m j y ∈ (skeletonLT C (n : ℕ∞) : Set X) := hsub ⟨y, y.2, rfl⟩
        simp only [mem_ofPred_eq]
        exact ⟨fun h ↦ (collarStep_inter_skeletonLT hU).subset ⟨h, hy⟩,
          fun h ↦ subset_collarStep n U h⟩
      rw [heq]
      exact hUopen.preimage ((TauCeti.continuous_map_closedBall (C := C) j).subtype_mk
        fun y ↦ hsub ⟨y, y.2, rfl⟩)
    · convert isOpen_cellCollar hUopen j using 1
      ext y
      exact map_mem_collarStep_iff hU j y.2

private lemma skeletonNeighborhoodEndpoint_mem_of_mem_collarStep {n : ℕ} {U : Set X}
    (hU : U ⊆ (skeletonLT C (n : ℕ∞) : Set X))
    {x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)}
    (hx : (x : X) ∈ collarStep (C := C) n U) :
    (TauCeti.skeletonNeighborhoodEndpoint C n x : X) ∈ U := by
  rcases hx with hxU | hxcell
  · rw [TauCeti.skeletonNeighborhoodEndpoint_apply_of_mem x (hU hxU)]
    exact hxU
  · obtain ⟨i, y, ⟨⟨hyc, -, hyU⟩, -⟩, hxy⟩ := by
      simpa only [mem_iUnion, mem_image] using hxcell
    rw [← (TauCeti.skeletonNeighborhoodHomotopy C n).apply_one,
      TauCeti.skeletonNeighborhoodHomotopy_map 1 i (mem_closedBall_zero_iff.1 hyc) x hxy.symm]
    exact hyU

/-- Iterated collar extension starting from a stage `k` and an open subset `U₀ ⊆ skeletonLT C k`. -/
private def collarSeq (k : ℕ) (U₀ : Set X) : ℕ → Set X
  | 0 => U₀
  | m + 1 => collarStep (C := C) (k + m) (collarSeq k U₀ m)

private lemma collarSeq_subset_skeletonLT {k : ℕ} {U₀ : Set X}
    (hU₀ : U₀ ⊆ (skeletonLT C (k : ℕ∞) : Set X)) :
    ∀ m : ℕ, collarSeq (C := C) k U₀ m ⊆ (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X)
  | 0 => hU₀
  | m + 1 => collarStep_subset_skeletonLT (collarSeq_subset_skeletonLT hU₀ m)

omit [T2Space X] in
private lemma collarSeq_mono {k : ℕ} {U₀ : Set X} :
    Monotone (collarSeq (C := C) k U₀) :=
  monotone_nat_of_le_succ fun m ↦ subset_collarStep (k + m) _

private lemma isOpen_collarSeq {k : ℕ} {U₀ : Set X}
    (hU₀ : U₀ ⊆ (skeletonLT C (k : ℕ∞) : Set X))
    (hU₀open : IsOpen (Subtype.val ⁻¹' U₀ : Set (skeletonLT C (k : ℕ∞) : Set X))) :
    ∀ m : ℕ, IsOpen (Subtype.val ⁻¹' collarSeq (C := C) k U₀ m :
      Set (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X))
  | 0 => hU₀open
  | m + 1 => isOpen_collarStep (collarSeq_subset_skeletonLT hU₀ m) (isOpen_collarSeq hU₀ hU₀open m)

private lemma collarSeq_add_inter_skeletonLT {k : ℕ} {U₀ : Set X}
    (hU₀ : U₀ ⊆ (skeletonLT C (k : ℕ∞) : Set X)) (m : ℕ) :
    ∀ r : ℕ, collarSeq (C := C) k U₀ (m + r) ∩ (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X) =
      collarSeq (C := C) k U₀ m
  | 0 => inter_eq_left.2 (collarSeq_subset_skeletonLT hU₀ m)
  | r + 1 => by
    have hsub : (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X) ⊆
        (skeletonLT C ((k + (m + r) : ℕ) : ℕ∞) : Set X) :=
      skeletonLT_mono (by exact_mod_cast Nat.add_le_add_left (Nat.le_add_right m r) k)
    calc collarSeq (C := C) k U₀ (m + (r + 1)) ∩ (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X)
        = (collarStep (C := C) (k + (m + r)) (collarSeq (C := C) k U₀ (m + r)) ∩
            (skeletonLT C ((k + (m + r) : ℕ) : ℕ∞) : Set X)) ∩
            (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X) := by
          rw [inter_assoc, inter_eq_right.2 hsub]; rfl
      _ = collarSeq (C := C) k U₀ (m + r) ∩ (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X) := by
          rw [collarStep_inter_skeletonLT (collarSeq_subset_skeletonLT hU₀ (m + r))]
      _ = collarSeq (C := C) k U₀ m := collarSeq_add_inter_skeletonLT hU₀ m r

/-- The union of all stages of `collarSeq` meets `skeletonLT C (k + m)` in `collarSeq k U₀ m`. -/
private lemma iUnion_collarSeq_inter_skeletonLT {k : ℕ} {U₀ : Set X}
    (hU₀ : U₀ ⊆ (skeletonLT C (k : ℕ∞) : Set X)) (m : ℕ) :
    (⋃ n : ℕ, collarSeq (C := C) k U₀ n) ∩ (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X) =
      collarSeq (C := C) k U₀ m := by
  refine subset_antisymm ?_
    (subset_inter (subset_iUnion _ m) (collarSeq_subset_skeletonLT hU₀ m))
  rintro x ⟨hx, hxs⟩
  obtain ⟨n, hxn⟩ := mem_iUnion.1 hx
  rcases le_total n m with hnm | hmn
  · exact collarSeq_mono hnm hxn
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (collarSeq_add_inter_skeletonLT hU₀ m r).subset ⟨hxn, hxs⟩

/-- The union `⋃ m, collarSeq k U₀ m` is open in `C`. -/
private lemma isOpen_iUnion_collarSeq {k : ℕ} {U₀ : Set X}
    (hU₀ : U₀ ⊆ (skeletonLT C (k : ℕ∞) : Set X))
    (hU₀open : IsOpen (Subtype.val ⁻¹' U₀ : Set (skeletonLT C (k : ℕ∞) : Set X))) :
    IsOpen (Subtype.val ⁻¹' (⋃ m : ℕ, collarSeq (C := C) k U₀ m) : Set C) := by
  rw [isOpen_preimage_val_complex_iff]
  refine ⟨?_, fun n j ↦ ?_⟩
  · have hD : (Subtype.val ⁻¹' (⋃ m : ℕ, collarSeq (C := C) k U₀ m) : Set D) =
        (Subtype.val ⁻¹' U₀ : Set D) := by
      ext ⟨x, hxD⟩
      have hx : x ∈ (skeletonLT C (k : ℕ∞) : Set X) := (skeletonLT C (k : ℕ∞)).base_subset hxD
      simp only [mem_preimage]
      constructor
      · intro h
        exact (iUnion_collarSeq_inter_skeletonLT hU₀ 0).subset ⟨h, by simpa using hx⟩
      · intro h
        exact mem_iUnion.2 ⟨0, h⟩
    rw [hD]
    exact hU₀open.preimage (continuous_inclusion (skeletonLT C (k : ℕ∞)).base_subset)
  · have hsub : closedCell (C := C) n j ⊆ (skeletonLT C ((k + (n + 1) : ℕ) : ℕ∞) : Set X) :=
      (closedCell_subset_skeletonLT n j).trans
        (skeletonLT_mono (by exact_mod_cast Nat.le_add_left (n + 1) k))
    have heq : {y : closedBall (0 : Fin n → ℝ) 1 |
          map n j y ∈ ⋃ m : ℕ, collarSeq (C := C) k U₀ m} =
        {y : closedBall (0 : Fin n → ℝ) 1 | map n j y ∈ collarSeq (C := C) k U₀ (n + 1)} := by
      ext y
      have hy : map n j y ∈ (skeletonLT C ((k + (n + 1) : ℕ) : ℕ∞) : Set X) := hsub ⟨y, y.2, rfl⟩
      simp only [mem_ofPred_eq]
      exact ⟨fun h ↦ (iUnion_collarSeq_inter_skeletonLT hU₀ (n + 1)).subset ⟨h, hy⟩,
        fun h ↦ mem_iUnion.2 ⟨n + 1, h⟩⟩
    rw [heq]
    exact (isOpen_collarSeq hU₀ hU₀open (n + 1)).preimage
      ((TauCeti.continuous_map_closedBall (C := C) j).subtype_mk fun y ↦ hsub ⟨y, y.2, rfl⟩)

/-- Every loop in `C` based at a point of `U₀` whose image lies in `collarSeq k U₀ m` is
homotopic (as a based loop in `C`) to a loop whose image lies in `U₀`. -/
private lemma exists_homotopic_loop_in_initial_collar {k : ℕ} {U₀ : Set X}
    (hU₀ : U₀ ⊆ (skeletonLT C (k : ℕ∞) : Set X))
    {x : C} (hx : (x : X) ∈ U₀) :
    ∀ m : ℕ, ∀ γ : Path x x, (∀ s : I, (γ s : X) ∈ collarSeq (C := C) k U₀ m) →
      ∃ γ' : Path x x, γ.Homotopic γ' ∧ ∀ s : I, (γ' s : X) ∈ U₀
  | 0, γ, hγ => ⟨γ, .refl γ, hγ⟩
  | m + 1, γ, hγ => by
    have hγsk (s : I) : (γ s : X) ∈ (skeletonLT C (((k + m) + 1 : ℕ) : ℕ∞) : Set X) :=
      collarSeq_subset_skeletonLT hU₀ (m + 1) (hγ s)
    let γsk : C(I, (skeletonLT C (((k + m) + 1 : ℕ) : ℕ∞) : Set X)) :=
      ⟨fun s ↦ ⟨(γ s : X), hγsk s⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk hγsk⟩
    let H : C(I × I, C) :=
      ⟨fun q ↦ ⟨(TauCeti.skeletonNeighborhoodHomotopy C (k + m) (q.1, γsk q.2) : X),
          (skeletonLT C _).subset_complex (TauCeti.skeletonNeighborhoodHomotopy C (k + m)
            (q.1, γsk q.2)).2⟩,
        (continuous_subtype_val.comp
          ((TauCeti.skeletonNeighborhoodHomotopy C (k + m)).continuous.comp
            (continuous_fst.prodMk (γsk.continuous.comp continuous_snd)))).subtype_mk _⟩
    have hxsk : (x : X) ∈ (skeletonLT C ((k + m : ℕ) : ℕ∞) : Set X) :=
      skeletonLT_mono (by exact_mod_cast Nat.le_add_right k m) (hU₀ hx)
    have hγ₀_mem : (γsk 0 : X) = (x : X) := congrArg Subtype.val γ.source
    have hγ₁_mem : (γsk 1 : X) = (x : X) := congrArg Subtype.val γ.target
    let γ₁ : Path x x :=
      { toFun := fun s ↦ H (1, s)
        continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
        source' := Subtype.ext <| by
          change (TauCeti.skeletonNeighborhoodHomotopy C (k + m) (1, γsk 0) : X) = (x : X)
          rw [TauCeti.skeletonNeighborhoodHomotopy_apply_of_mem 1 (γsk 0) (hγ₀_mem.symm ▸ hxsk)]
          exact hγ₀_mem
        target' := Subtype.ext <| by
          change (TauCeti.skeletonNeighborhoodHomotopy C (k + m) (1, γsk 1) : X) = (x : X)
          rw [TauCeti.skeletonNeighborhoodHomotopy_apply_of_mem 1 (γsk 1) (hγ₁_mem.symm ▸ hxsk)]
          exact hγ₁_mem }
    have hhom : γ.Homotopic γ₁ :=
      ⟨{ toContinuousMap := H
         map_zero_left := fun s ↦ Subtype.ext <| by
           change (TauCeti.skeletonNeighborhoodHomotopy C (k + m) (0, γsk s) : X) = (γ s : X)
           rw [(TauCeti.skeletonNeighborhoodHomotopy C (k + m)).apply_zero]
           rfl
         map_one_left := fun _ ↦ rfl
         prop' := fun t s hs ↦ by
           rcases hs with rfl | rfl
           · refine Subtype.ext ?_
             change (TauCeti.skeletonNeighborhoodHomotopy C (k + m) (t, γsk 0) : X) = (γ 0 : X)
             rw [TauCeti.skeletonNeighborhoodHomotopy_apply_of_mem t (γsk 0) (hγ₀_mem.symm ▸ hxsk)]
             rfl
           · refine Subtype.ext ?_
             change (TauCeti.skeletonNeighborhoodHomotopy C (k + m) (t, γsk 1) : X) = (γ 1 : X)
             rw [TauCeti.skeletonNeighborhoodHomotopy_apply_of_mem t (γsk 1) (hγ₁_mem.symm ▸ hxsk)]
             rfl }⟩
    have hγ₁ : ∀ s : I, (γ₁ s : X) ∈ collarSeq (C := C) k U₀ m := fun s ↦ by
      change (TauCeti.skeletonNeighborhoodHomotopy C (k + m) (1, γsk s) : X) ∈ _
      rw [(TauCeti.skeletonNeighborhoodHomotopy C (k + m)).apply_one]
      exact skeletonNeighborhoodEndpoint_mem_of_mem_collarStep
        (collarSeq_subset_skeletonLT hU₀ m) (hγ s)
    obtain ⟨γ', hγ'hom, hγ'⟩ := exists_homotopic_loop_in_initial_collar hU₀ hx m γ₁ hγ₁
    exact ⟨γ', hhom.trans hγ'hom, hγ'⟩

/-- **A Hausdorff relative CW complex over a semilocally simply connected base is semilocally
simply connected**, with no dimension or local-finiteness assumption (Hatcher, Proposition A.4). -/
theorem semilocallySimplyConnectedSpace_of_base [TauCeti.SemilocallySimplyConnectedSpace D] :
    TauCeti.SemilocallySimplyConnectedSpace C where
  semilocallySimplyConnectedAt x := by
    by_cases hxD : (x : X) ∈ D
    · obtain ⟨V₀, hV₀open, hxV₀, -, hV₀loop⟩ :=
        (TauCeti.SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt
          (X := D) ⟨x.1, hxD⟩).exists_isOpen_mem_nhds_subset_loops_nullhomotopic Filter.univ_mem
      let U₀ : Set X := Subtype.val '' V₀
      have hU₀sub : U₀ ⊆ (skeletonLT C (0 : ℕ∞) : Set X) := by
        rw [skeletonLT_zero_eq_base]
        rintro _ ⟨d, -, rfl⟩
        exact d.2
      have hU₀open : IsOpen (Subtype.val ⁻¹' U₀ : Set (skeletonLT C (0 : ℕ∞) : Set X)) := by
        let e : (skeletonLT C (0 : ℕ∞) : Set X) ≃ₜ D :=
          Homeomorph.setCongr skeletonLT_zero_eq_base
        have hpre : (Subtype.val ⁻¹' U₀ : Set (skeletonLT C (0 : ℕ∞) : Set X)) = e ⁻¹' V₀ := by
          ext y
          simp only [mem_preimage, U₀, mem_image, Subtype.exists]
          constructor
          · rintro ⟨d, hd, hdV, hdy⟩
            have heq : (⟨d, hd⟩ : D) = e y := Subtype.ext hdy
            exact heq ▸ hdV
          · intro hy
            exact ⟨y.1, (e y).2, hy, rfl⟩
        rw [hpre]
        exact hV₀open.preimage e.continuous
      let U : Set C := Subtype.val ⁻¹' (⋃ m : ℕ, collarSeq (C := C) 0 U₀ m)
      have hxU₀ : (x : X) ∈ U₀ := ⟨⟨x.1, hxD⟩, hxV₀, rfl⟩
      refine semilocallySimplyConnectedAt_def.mpr
        ⟨U, (isOpen_iUnion_collarSeq hU₀sub hU₀open).mem_nhds (mem_iUnion.2 ⟨0, hxU₀⟩),
          fun γ hγ ↦ ?_⟩
      have hK : IsCompact (range (Subtype.val ∘ γ)) :=
        isCompact_range (continuous_subtype_val.comp γ.continuous)
      obtain ⟨N, hN⟩ := TauCeti.exists_subset_skeletonLT_of_isCompact (C := C) hK
        (range_subset_iff.2 fun s ↦ (γ s).2)
      have hγN : ∀ s : I, (γ s : X) ∈ collarSeq (C := C) 0 U₀ N := fun s ↦ by
        have hs : (γ s : X) ∈ (skeletonLT C (N : ℕ∞) : Set X) := hN ⟨s, rfl⟩
        exact (iUnion_collarSeq_inter_skeletonLT hU₀sub N).subset
          ⟨hγ ⟨s, rfl⟩, by simpa only [zero_add] using hs⟩
      obtain ⟨γ', hγ'hom, hγ'U₀⟩ := exists_homotopic_loop_in_initial_collar hU₀sub hxU₀ N γ hγN
      have hγ'D : ∀ s : I, (γ' s : X) ∈ D := fun s ↦ by
        rw [← skeletonLT_zero_eq_base (C := C)]
        exact hU₀sub (hγ'U₀ s)
      let xD : D := ⟨x.1, hxD⟩
      let γD : Path xD xD :=
        { toFun := fun s ↦ ⟨(γ' s : X), hγ'D s⟩
          continuous_toFun := (continuous_subtype_val.comp γ'.continuous).subtype_mk hγ'D
          source' := Subtype.ext (congrArg (Subtype.val : C → X) γ'.source)
          target' := Subtype.ext (congrArg (Subtype.val : C → X) γ'.target) }
      have hγD_sub : range γD ⊆ V₀ := by
        rintro _ ⟨s, rfl⟩
        obtain ⟨d, hdV, hdeq⟩ := hγ'U₀ s
        have heq : d = γD s := Subtype.ext hdeq
        exact heq ▸ hdV
      have hnullD : γD.Homotopic (Path.refl xD) := hV₀loop γD hγD_sub
      let incl : C(D, C) := ⟨fun d ↦ ⟨d.1, base_subset_complex d.2⟩,
        continuous_subtype_val.subtype_mk _⟩
      have hmap : γD.map incl.continuous = γ' := by
        ext s; rfl
      have hrefl : (Path.refl xD).map incl.continuous = Path.refl x := by
        ext s; rfl
      exact hγ'hom.trans (hmap ▸ hrefl ▸ hnullD.map incl)
    · have hxC := (union_iUnion_openCell_eq_complex (C := C)).symm.subset x.2
      obtain ⟨k, j, hxj⟩ := by simpa only [mem_iUnion] using hxC.resolve_left hxD
      let U₀ : Set X := openCell (C := C) k j
      have hU₀sub : U₀ ⊆ (skeletonLT C ((k + 1 : ℕ) : ℕ∞) : Set X) :=
        (openCell_subset_closedCell k j).trans (closedCell_subset_skeletonLT k j)
      have hU₀open :
          IsOpen (Subtype.val ⁻¹' U₀ : Set (skeletonLT C ((k + 1 : ℕ) : ℕ∞) : Set X)) :=
        TauCeti.isOpen_preimage_val_openCell k subset_rfl j
      let U : Set C := Subtype.val ⁻¹' (⋃ m : ℕ, collarSeq (C := C) (k + 1) U₀ m)
      refine semilocallySimplyConnectedAt_def.mpr
        ⟨U, (isOpen_iUnion_collarSeq hU₀sub hU₀open).mem_nhds (mem_iUnion.2 ⟨0, hxj⟩),
          fun γ hγ ↦ ?_⟩
      have hK : IsCompact (range (Subtype.val ∘ γ)) :=
        isCompact_range (continuous_subtype_val.comp γ.continuous)
      obtain ⟨N, hN⟩ := TauCeti.exists_subset_skeletonLT_of_isCompact (C := C) hK
        (range_subset_iff.2 fun s ↦ (γ s).2)
      have hγN : ∀ s : I, (γ s : X) ∈ collarSeq (C := C) (k + 1) U₀ N := fun s ↦ by
        have hs : (γ s : X) ∈ (skeletonLT C (N : ℕ∞) : Set X) := hN ⟨s, rfl⟩
        exact (iUnion_collarSeq_inter_skeletonLT hU₀sub N).subset
          ⟨hγ ⟨s, rfl⟩, skeletonLT_mono (by exact_mod_cast Nat.le_add_left N (k + 1)) hs⟩
      obtain ⟨γ', hγ'hom, hγ'U₀⟩ := exists_homotopic_loop_in_initial_collar hU₀sub hxj N γ hγN
      let e := TauCeti.openCellHomeomorph (C := C) k j
      have hsc : SimplyConnectedSpace (ball (0 : Fin k → ℝ) 1) :=
        (convex_ball (0 : Fin k → ℝ) 1).isSimplyConnected (nonempty_ball.2 zero_lt_one)
      let y₀ : ball (0 : Fin k → ℝ) 1 := e.symm ⟨x.1, hxj⟩
      let γB : Path y₀ y₀ :=
        { toFun := fun s ↦ e.symm ⟨(γ' s : X), hγ'U₀ s⟩
          continuous_toFun :=
            e.symm.continuous.comp ((continuous_subtype_val.comp γ'.continuous).subtype_mk hγ'U₀)
          source' := congrArg e.symm (Subtype.ext (congrArg (Subtype.val : C → X) γ'.source))
          target' := congrArg e.symm (Subtype.ext (congrArg (Subtype.val : C → X) γ'.target)) }
      have hnullB : γB.Homotopic (Path.refl y₀) :=
        (simply_connected_iff_loops_nullhomotopic.1 hsc).2 y₀ γB
      let ι : C(ball (0 : Fin k → ℝ) 1, C) :=
        ⟨fun z ↦ ⟨(e z : X), openCell_subset_complex k j (e z).2⟩,
          (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
      have hxι : ι y₀ = x := Subtype.ext (by
        change ((e (e.symm ⟨x.1, hxj⟩) : openCell k j) : X) = (x : X)
        rw [e.apply_symm_apply])
      have hmap : (γB.map ι.continuous).cast hxι.symm hxι.symm = γ' := by
        ext s
        change ((e (e.symm ⟨(γ' s : X), hγ'U₀ s⟩) : openCell k j) : X) = (γ' s : X)
        rw [e.apply_symm_apply]
      have hrefl : ((Path.refl y₀).map ι.continuous).cast hxι.symm hxι.symm = Path.refl x := by
        ext s
        exact congrArg Subtype.val hxι
      obtain ⟨F⟩ := hnullB.map ι
      refine hγ'hom.trans ⟨{
        toFun := fun q ↦ F q
        continuous_toFun := F.continuous
        map_zero_left := fun s ↦ by
          have h0 := F.apply_zero s
          have hc := congrFun (congrArg DFunLike.coe hmap) s
          exact h0.trans hc
        map_one_left := fun s ↦ by
          have h1 := F.apply_one s
          have hr := congrFun (congrArg DFunLike.coe hrefl) s
          exact h1.trans hr
        prop' := fun t s hs ↦ by
          rcases hs with rfl | rfl
          · exact (F.prop' t 0 (Or.inl rfl)).trans (by simpa using hxι)
          · exact (F.prop' t 1 (Or.inr rfl)).trans (by simpa using hxι) }⟩

end SemilocallySimplyConnected

end PaperLib.Topology.RelCWComplex

namespace PaperLib.Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- **Every Hausdorff CW complex is locally path-connected**, with no dimension assumption. -/
theorem locallyPathConnectedSpace {C : Set X} [CWComplex C] : LocallyPathConnectedSpace C :=
  PaperLib.Topology.RelCWComplex.locallyPathConnectedSpace_of_base (D := (∅ : Set X))

/-- **Every Hausdorff CW complex is semilocally simply connected**, with no dimension or
local-finiteness assumption (Hatcher, Proposition A.4). -/
theorem semilocallySimplyConnectedSpace {C : Set X} [CWComplex C] :
    TauCeti.SemilocallySimplyConnectedSpace C :=
  PaperLib.Topology.RelCWComplex.semilocallySimplyConnectedSpace_of_base (D := (∅ : Set X))

end PaperLib.Topology.CWComplex

namespace PaperLib.Topology.RelCWComplex

section UnivOfCWBase

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- A Hausdorff space carrying a relative CW structure over a CW base is locally path-connected. -/
theorem locallyPathConnectedSpace_univ_of_cwComplex_base {B : Set X} [CWComplex B]
    [RelCWComplex (Set.univ : Set X) B] : LocallyPathConnectedSpace X := by
  have : LocallyPathConnectedSpace B := PaperLib.Topology.CWComplex.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (Set.univ : Set X) :=
    locallyPathConnectedSpace_of_base (C := (Set.univ : Set X)) (D := B)
  exact (Homeomorph.Set.univ X).locallyPathConnectedSpace

/-- A Hausdorff space carrying a relative CW structure over a CW base is semilocally simply
connected. -/
theorem semilocallySimplyConnectedSpace_univ_of_cwComplex_base {B : Set X} [CWComplex B]
    [RelCWComplex (Set.univ : Set X) B] : TauCeti.SemilocallySimplyConnectedSpace X := by
  have : TauCeti.SemilocallySimplyConnectedSpace B :=
    PaperLib.Topology.CWComplex.semilocallySimplyConnectedSpace
  have : TauCeti.SemilocallySimplyConnectedSpace (Set.univ : Set X) :=
    semilocallySimplyConnectedSpace_of_base (C := (Set.univ : Set X)) (D := B)
  exact (Homeomorph.Set.univ X).symm.toHomotopyEquiv.semilocallySimplyConnectedSpace

end UnivOfCWBase

/-! ### Lifting a relative CW structure along a covering map -/

section CoveringLift

variable {E B : Type u} [TopologicalSpace B] {p : E → B} {C D : Set B}

/-- The `n`-cells of the lifted relative CW structure: an `n`-cell of `(C, D)` together with a
point of `E` in the fibre over its centre. -/
private abbrev RelCoverCell (p : E → B) (C : Set B) {D : Set B} [RelCWComplex C D] (n : ℕ) :
    Type u :=
  Σ i : cell C n, p ⁻¹' {map n i 0}

section LiftProof

variable [RelCWComplex C D]

private def relCellBallMap {n : ℕ} (i : cell C n) : C(closedBall (0 : Fin n → ℝ) 1, B) :=
  ⟨(closedBall 0 1).domRestrict (map n i), (continuousOn n i).domRestrict⟩

private def relBallCentre (n : ℕ) : closedBall (0 : Fin n → ℝ) 1 :=
  ⟨0, mem_closedBall_self zero_le_one⟩

variable [TopologicalSpace E] (hp : IsCoveringMap p)

private def relCoverLift {n : ℕ} (c : RelCoverCell p C n) : C(closedBall (0 : Fin n → ℝ) 1, E) :=
  (hp.existsUnique_continuousMap_lifts_of_convex (convex_closedBall 0 1)
    (relCellBallMap c.1) (relBallCentre n) c.2 c.2.2).exists.choose

private theorem relCoverLift_ballCentre {n : ℕ} (c : RelCoverCell p C n) :
    relCoverLift hp c (relBallCentre n) = c.2 :=
  (hp.existsUnique_continuousMap_lifts_of_convex (convex_closedBall 0 1)
    (relCellBallMap c.1) (relBallCentre n) c.2 c.2.2).exists.choose_spec.1

private theorem comp_relCoverLift {n : ℕ} (c : RelCoverCell p C n) :
    p ∘ relCoverLift hp c = relCellBallMap c.1 :=
  (hp.existsUnique_continuousMap_lifts_of_convex (convex_closedBall 0 1)
    (relCellBallMap c.1) (relBallCentre n) c.2 c.2.2).exists.choose_spec.2

private theorem relCoverLift_apply {n : ℕ} (c : RelCoverCell p C n)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    p (relCoverLift hp c x) = map n c.1 x :=
  congr_fun (comp_relCoverLift hp c) x

private theorem exists_relCoverLift_eq {n : ℕ} (i : cell C n)
    (x : closedBall (0 : Fin n → ℝ) 1) {e : E} (he : p e = map n i x) :
    ∃ e₀ : p ⁻¹' {map n i 0}, relCoverLift hp ⟨i, e₀⟩ x = e := by
  obtain ⟨F, ⟨hFx, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_convex
    (convex_closedBall 0 1) (relCellBallMap i) x e he
  have hF₀ : F (relBallCentre n) ∈ p ⁻¹' {map n i 0} := congr_fun hF (relBallCentre n)
  refine ⟨⟨_, hF₀⟩, ?_⟩
  obtain ⟨G, -, hG⟩ := hp.existsUnique_continuousMap_lifts_of_convex (convex_closedBall 0 1)
    (relCellBallMap i) (relBallCentre n) _ hF₀
  rw [hG (relCoverLift hp ⟨i, ⟨_, hF₀⟩⟩) ⟨relCoverLift_ballCentre hp _, comp_relCoverLift hp _⟩,
    ← hG F ⟨rfl, hF⟩, hFx]

private theorem eq_of_relCoverLift_eq {n : ℕ} {i : cell C n} {e₀ e₁ : p ⁻¹' {map n i 0}}
    (x : closedBall (0 : Fin n → ℝ) 1)
    (h : relCoverLift hp ⟨i, e₀⟩ x = relCoverLift hp ⟨i, e₁⟩ x) :
    e₀ = e₁ := by
  obtain ⟨G, -, hG⟩ := hp.existsUnique_continuousMap_lifts_of_convex (convex_closedBall 0 1)
    (relCellBallMap i) x _ (relCoverLift_apply hp ⟨i, e₀⟩ x)
  have := (hG _ ⟨rfl, comp_relCoverLift hp _⟩).trans (hG _ ⟨h.symm, comp_relCoverLift hp _⟩).symm
  exact Subtype.ext (by
    rw [← relCoverLift_ballCentre hp ⟨i, e₀⟩, ← relCoverLift_ballCentre hp ⟨i, e₁⟩, this])

private def relCoverLiftFun {n : ℕ} (c : RelCoverCell p C n) (x : Fin n → ℝ) : E :=
  let := Classical.propDecidable
  if hx : x ∈ closedBall 0 1 then relCoverLift hp c ⟨x, hx⟩ else c.2

private theorem relCoverLiftFun_of_mem {n : ℕ} (c : RelCoverCell p C n) {x : Fin n → ℝ}
    (hx : x ∈ closedBall 0 1) : relCoverLiftFun hp c x = relCoverLift hp c ⟨x, hx⟩ := by
  classical
  exact dite_eq_left hx

private theorem relCoverLiftFun_apply {n : ℕ} (c : RelCoverCell p C n) {x : Fin n → ℝ}
    (hx : x ∈ closedBall 0 1) : p (relCoverLiftFun hp c x) = map n c.1 x := by
  rw [relCoverLiftFun_of_mem hp c hx, relCoverLift_apply hp c]

private def relCoverCellMap {n : ℕ} (c : RelCoverCell p C n) : PartialEquiv (Fin n → ℝ) E where
  toFun := relCoverLiftFun hp c
  invFun y := (map n c.1).symm (p y)
  source := ball 0 1
  target := relCoverLiftFun hp c '' ball 0 1
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [relCoverLiftFun_apply hp c (ball_subset_closedBall hx),
      (map n c.1).left_inv (by rwa [source_eq])]
    exact hx
  left_inv' x hx := by
    rw [relCoverLiftFun_apply hp c (ball_subset_closedBall hx),
      (map n c.1).left_inv (by rwa [source_eq])]
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [relCoverLiftFun_apply hp c (ball_subset_closedBall hx),
      (map n c.1).left_inv (by rwa [source_eq])]

private theorem relCoverCellMap_apply {n : ℕ} (c : RelCoverCell p C n) (x : Fin n → ℝ) :
    relCoverCellMap hp c x = relCoverLiftFun hp c x :=
  rfl

private theorem continuousOn_relCoverCellMap {n : ℕ} (c : RelCoverCell p C n) :
    ContinuousOn (relCoverCellMap hp c) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert (relCoverLift hp c).continuous using 1
  funext x
  exact relCoverLiftFun_of_mem hp c x.2

private theorem continuousOn_symm_relCoverCellMap {n : ℕ} (c : RelCoverCell p C n) :
    ContinuousOn (relCoverCellMap hp c).symm (relCoverCellMap hp c).target := by
  refine (continuousOn_symm n c.1).comp hp.continuous.continuousOn ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← (map n c.1).image_source_eq_target, source_eq]
  exact ⟨x, hx, (relCoverLiftFun_apply hp c (ball_subset_closedBall hx)).symm⟩

private theorem pairwiseDisjoint_relCoverCellMap :
    (univ : Set (Σ n, RelCoverCell p C n)).PairwiseDisjoint
      (fun c ↦ relCoverCellMap hp c.2 '' ball 0 1) := by
  rintro ⟨n, i, e⟩ - ⟨n', i', e'⟩ - hne
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
  have hb : map n' i' x' = map n i x := by
    rw [← relCoverLiftFun_apply hp ⟨i', e'⟩ (ball_subset_closedBall hx'),
      ← relCoverLiftFun_apply hp ⟨i, e⟩ (ball_subset_closedBall hx)]
    exact congrArg p h
  have hcell : (⟨n, i⟩ : Σ n, cell C n) = ⟨n', i'⟩ := by
    by_contra hni
    exact Set.disjoint_left.1 (disjoint_openCell_of_ne hni) (mem_image_of_mem _ hx)
      (hb ▸ mem_image_of_mem _ hx')
  obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hcell
  obtain rfl := eq_of_heq hi
  have hxx : x' = x := (map n i).injOn (by rwa [source_eq]) (by rwa [source_eq]) hb
  rw [hxx] at h
  obtain rfl := eq_of_relCoverLift_eq hp (e₀ := e) (e₁ := e') ⟨x, ball_subset_closedBall hx⟩ (by
    rw [← relCoverLiftFun_of_mem hp _ (ball_subset_closedBall hx),
      ← relCoverLiftFun_of_mem hp _ (ball_subset_closedBall hx)]
    exact h.symm)
  exact hne rfl

private theorem disjointBase_relCoverCellMap (n : ℕ) (c : RelCoverCell p C n) :
    Disjoint (relCoverCellMap hp c '' ball 0 1) (p ⁻¹' D) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ hD
  rw [mem_preimage, relCoverCellMap_apply, relCoverLiftFun_apply hp c (ball_subset_closedBall hx)]
    at hD
  exact Set.disjoint_left.1 (disjointBase n c.1) (mem_image_of_mem _ hx) hD

private theorem range_relCoverLift {n : ℕ} (c : RelCoverCell p C n) :
    range (relCoverLift hp c) = relCoverCellMap hp c '' closedBall 0 1 := by
  ext e
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.2, by rw [relCoverCellMap_apply, relCoverLiftFun_of_mem hp c x.2]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, by rw [relCoverCellMap_apply, relCoverLiftFun_of_mem hp c hx]⟩

private theorem eventually_relCoverLift_eq {n : ℕ} (c : RelCoverCell p C n)
    (y : closedBall (0 : Fin n → ℝ) 1) :
    ∀ᶠ q : E × closedBall (0 : Fin n → ℝ) 1 in 𝓝 (relCoverLift hp c y, y),
      p q.1 = map n c.1 q.2 → relCoverLift hp c q.2 = q.1 := by
  obtain ⟨h, hyh, hph⟩ := hp.isLocalHomeomorph (relCoverLift hp c y)
  have hV : h.source ∈ 𝓝 (relCoverLift hp c y) := h.open_source.mem_nhds hyh
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hV,
    ((relCoverLift hp c).continuous.comp continuous_snd).continuousAt.preimage_mem_nhds hV]
    with q hq₁ hq₂ hpq
  have hinj : InjOn p h.source := by rw [hph]; exact h.injOn
  exact hinj hq₂ hq₁ ((relCoverLift_apply hp c q.2).trans hpq.symm)

private theorem finite_setOf_relCoverLift_mem [T2Space B] {m : ℕ} (k : cell C m) {K : Set E}
    (hK : IsCompact K) :
    {e₀ : p ⁻¹' {map m k 0} | ∃ y, relCoverLift hp ⟨k, e₀⟩ y ∈ K}.Finite := by
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : Fin m → ℝ) 1)
  set S : Set (E × closedBall (0 : Fin m → ℝ) 1) :=
    K ×ˢ univ ∩ {q | p q.1 = relCellBallMap k q.2}
  have hS : IsCompact S := (hK.prod isCompact_univ).inter_right <|
    isClosed_eq (hp.continuous.comp continuous_fst)
      ((relCellBallMap k).continuous.comp continuous_snd)
  have hlift (q : S) : ∃ e₀ : p ⁻¹' {map m k 0}, relCoverLift hp ⟨k, e₀⟩ q.1.2 = q.1.1 :=
    exists_relCoverLift_eq hp k q.1.2 q.2.2
  choose e he using hlift
  obtain ⟨t, ht⟩ := hS.elim_nhds_subcover'
    (fun q hq ↦ {q' | p q'.1 = map m k q'.2 → relCoverLift hp ⟨k, e ⟨q, hq⟩⟩ q'.2 = q'.1})
    fun q hq ↦ by
      have := eventually_relCoverLift_eq hp ⟨k, e ⟨q, hq⟩⟩ q.2
      rwa [he ⟨q, hq⟩, Prod.mk.eta] at this
  refine (t.finite_toSet.image e).subset ?_
  rintro e₀ ⟨y, hy⟩
  have hq : (relCoverLift hp ⟨k, e₀⟩ y, y) ∈ S :=
    ⟨⟨hy, mem_univ _⟩, relCoverLift_apply hp _ y⟩
  obtain ⟨q', hq't, hq'⟩ := mem_iUnion₂.1 (ht hq)
  exact ⟨q', hq't, eq_of_relCoverLift_eq hp y (hq' (relCoverLift_apply hp _ y))⟩

private theorem mapsTo_relCoverCellMap [T2Space B] (n : ℕ) (c : RelCoverCell p C n) :
    ∃ K : Π m, Finset (RelCoverCell p C m), MapsTo (relCoverCellMap hp c) (sphere 0 1)
      (p ⁻¹' D ∪ ⋃ (m < n) (c' ∈ K m), relCoverCellMap hp c' '' closedBall 0 1) := by
  have hK : IsCompact (relCoverCellMap hp c '' sphere 0 1) :=
    (isCompact_sphere 0 1).image_of_continuousOn
      ((continuousOn_relCoverCellMap hp c).mono sphere_subset_closedBall)
  obtain ⟨J, hJ⟩ := RelCWComplex.cellFrontier_subset_base_union_finite_closedCell n c.1
  refine ⟨fun m ↦ (J m).sigma fun k ↦ (finite_setOf_relCoverLift_mem hp k hK).toFinset, ?_⟩
  intro x hx
  have hxc : x ∈ closedBall 0 1 := sphere_subset_closedBall hx
  have hxfr : map n c.1 x ∈ cellFrontier n c.1 := mem_image_of_mem _ hx
  rcases hJ hxfr with hxD | hxcell
  · exact Or.inl (by
      rw [mem_preimage, relCoverCellMap_apply, relCoverLiftFun_apply hp c hxc]
      exact hxD)
  · obtain ⟨m, hm, k, hk, y, hy, hyx⟩ := by simpa using hxcell
    obtain ⟨e₀, he₀⟩ := exists_relCoverLift_eq hp k ⟨y, hy⟩ (e := relCoverLiftFun hp c x)
      (by rw [relCoverLiftFun_apply hp c hxc, ← hyx])
    refine Or.inr (mem_iUnion₂.2 ⟨m, hm, mem_iUnion₂.2 ⟨⟨k, e₀⟩, ?_, y, hy, ?_⟩⟩)
    · exact Finset.mem_sigma.2
        ⟨hk, (Set.Finite.mem_toFinset _).2 ⟨⟨y, hy⟩, he₀ ▸ ⟨x, hx, rfl⟩⟩⟩
    · rw [relCoverCellMap_apply, relCoverLiftFun_of_mem hp _ hy, he₀, relCoverCellMap_apply]

private theorem isClosed_of_isClosed_inter_relCoverCellMap [T2Space B] {A : Set E}
    (hAC : A ⊆ p ⁻¹' C)
    (hA : ∀ n (c : RelCoverCell p C n), IsClosed (A ∩ relCoverCellMap hp c '' closedBall 0 1))
    (hAD : IsClosed (A ∩ p ⁻¹' D)) :
    IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨h, hxh, hph⟩ := hp.isLocalHomeomorph x
  have hpinj : InjOn p h.source := by rw [hph]; exact h.injOn
  have hpmap : MapsTo p h.source h.target := by rw [hph]; exact h.mapsTo
  set T : Set B := p '' (A ∩ h.source) ∪ h.targetᶜ
  have hTcell {n : ℕ} (j : cell C n) : IsClosed (relCellBallMap j ⁻¹' T) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    simp only [T, mem_compl_iff, mem_preimage, mem_union, not_or, not_not] at hy
    obtain ⟨hyA, hyt⟩ := hy
    have hsy : p (h.symm (relCellBallMap j y)) = relCellBallMap j y := by
      rw [hph]; exact h.right_inv hyt
    obtain ⟨e₀, he₀⟩ := exists_relCoverLift_eq hp j y hsy
    have hs : relCoverLift hp ⟨j, e₀⟩ y ∈ h.source := he₀ ▸ h.map_target hyt
    have hnA : relCoverLift hp ⟨j, e₀⟩ y ∉ A := fun hA' ↦ hyA ⟨_, ⟨hA', hs⟩, he₀ ▸ hsy⟩
    have hcl : IsClosed (relCoverLift hp ⟨j, e₀⟩ ⁻¹' A) := by
      rw [← preimage_inter_range, range_relCoverLift]
      exact (hA n ⟨j, e₀⟩).preimage (relCoverLift hp ⟨j, e₀⟩).continuous
    filter_upwards [(relCoverLift hp ⟨j, e₀⟩).continuous.continuousAt.preimage_mem_nhds
      (h.open_source.mem_nhds hs), hcl.isOpen_compl.mem_nhds hnA] with y' hy's hy'A
    simp only [mem_preimage, mem_compl_iff] at hy's hy'A
    have hpy' : p (relCoverLift hp ⟨j, e₀⟩ y') = relCellBallMap j y' := relCoverLift_apply hp _ y'
    rintro (⟨a, ⟨haA, has⟩, hay⟩ | hy't)
    · exact hy'A (hpinj has hy's (hay.trans hpy'.symm) ▸ haA)
    · exact hy't (hpy' ▸ hpmap hy's)
  have hTD : IsClosed (D ∩ T) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro b hb
    by_cases hbD : b ∈ D
    · have hbT : b ∉ T := fun hT' ↦ hb ⟨hbD, hT'⟩
      have hbt : b ∈ h.target := by
        by_contra hnt; exact hbT (Or.inr hnt)
      have hsb_not : h.symm b ∉ A ∩ p ⁻¹' D := by
        rintro ⟨hsA, -⟩
        exact hbT (Or.inl ⟨h.symm b, ⟨hsA, h.map_target hbt⟩, by rw [hph]; exact h.right_inv hbt⟩)
      refine ⟨h.target ∩ h.symm ⁻¹' (A ∩ p ⁻¹' D)ᶜ, ?_,
        h.continuousOn_symm.isOpen_inter_preimage h.open_target hAD.isOpen_compl, ⟨hbt, hsb_not⟩⟩
      rintro b' ⟨hb't, hb'n⟩ ⟨hb'D, ⟨a, ⟨haA, has⟩, hab'⟩ | hb'nt⟩
      · have haeq : a = h.symm b' :=
          hpinj has (h.map_target hb't) (hab'.trans (by rw [hph]; exact (h.right_inv hb't).symm))
        exact hb'n ⟨haeq ▸ haA, by rw [mem_preimage, hph, h.right_inv hb't]; exact hb'D⟩
      · exact hb'nt hb't
    · exact ⟨Dᶜ, fun b' hb' hmem ↦ hb' hmem.1, (isClosedBase C).isOpen_compl, hbD⟩
  have hF : IsClosed (C ∩ T) := by
    refine (RelCWComplex.closed C _ inter_subset_left).2 ⟨fun n j ↦ ?_, ?_⟩
    · have hr : closedCell n j = range (relCellBallMap j) := (range_domRestrict _ _).symm
      rw [inter_assoc, inter_comm T, ← inter_assoc,
        inter_eq_right.2 (closedCell_subset_complex n j), hr, ← image_preimage_eq_range_inter]
      exact ((hTcell j).isCompact.image (relCellBallMap j).continuous).isClosed
    · rw [inter_right_comm, inter_eq_right.2 (base_subset_complex (C := C))]
      exact hTD
  refine ⟨h.source ∩ p ⁻¹' (C ∩ T)ᶜ, ?_, h.open_source.inter
    (hF.isOpen_compl.preimage hp.continuous), hxh, ?_⟩
  · rintro a ⟨has, haT⟩ haA
    exact haT ⟨hAC haA, .inl ⟨a, ⟨haA, has⟩, rfl⟩⟩
  · rintro ⟨-, ⟨a, ⟨haA, has⟩, hax⟩ | hxt⟩
    · exact hx (hpinj has hxh hax ▸ haA)
    · exact hxt (hpmap hxh)

private theorem union_relCoverCellMap :
    p ⁻¹' D ∪ ⋃ (n : ℕ) (c : RelCoverCell p C n), relCoverCellMap hp c '' closedBall 0 1 =
      p ⁻¹' C := by
  ext e
  simp only [mem_union, mem_iUnion, mem_preimage]
  constructor
  · rintro (heD | ⟨n, c, x, hx, rfl⟩)
    · exact base_subset_complex heD
    · rw [relCoverCellMap_apply, relCoverLiftFun_apply hp c hx]
      exact closedCell_subset_complex n c.1 (mem_image_of_mem _ hx)
  · intro he
    rw [← RelCWComplex.union (C := C)] at he
    rcases he with heD | hecell
    · exact Or.inl heD
    · obtain ⟨n, i, x, hx, hxe⟩ := by simpa using hecell
      obtain ⟨e₀, h⟩ := exists_relCoverLift_eq hp i ⟨x, hx⟩ hxe.symm
      exact Or.inr ⟨n, ⟨i, e₀⟩, x, hx, by
        rw [relCoverCellMap_apply, relCoverLiftFun_of_mem hp _ hx, h]⟩

variable [T2Space B]

/-- **A relative CW structure lifts along a covering map.** If `(C, D)` is a relative CW complex
in a Hausdorff space `B` and `p : E → B` is a covering map, then `(p ⁻¹' C, p ⁻¹' D)` carries a
relative CW structure whose `n`-cells are pairs of an `n`-cell of `(C, D)` and a point of `E` over
its centre (`Topology.RelCWComplex.cellPreimageEquiv`). -/
@[instance_reducible]
def relCWComplexPreimage : RelCWComplex (p ⁻¹' C) (p ⁻¹' D) where
  cell := RelCoverCell p C
  map _ c := relCoverCellMap hp c
  source_eq _ _ := rfl
  continuousOn _ c := continuousOn_relCoverCellMap hp c
  continuousOn_symm _ c := continuousOn_symm_relCoverCellMap hp c
  pairwiseDisjoint' := pairwiseDisjoint_relCoverCellMap hp
  disjointBase' := disjointBase_relCoverCellMap hp
  mapsTo := mapsTo_relCoverCellMap hp
  closed' _ hAC h := isClosed_of_isClosed_inter_relCoverCellMap hp hAC h.1 h.2
  isClosedBase := (isClosedBase C).preimage hp.continuous
  union' := union_relCoverCellMap hp

/-- The `n`-cells of `relCWComplexPreimage hp` are pairs of an `n`-cell of `(C, D)` and a point of
`E` over its centre. -/
def cellPreimageEquiv (n : ℕ) :
    let _ := relCWComplexPreimage (C := C) hp
    cell (p ⁻¹' C) n ≃ Σ i : cell C n, p ⁻¹' {map n i 0} :=
  Equiv.refl _

/-- The characteristic map of a lifted cell sends the centre to the chosen point in the fibre. -/
@[simp]
theorem map_cellPreimageEquiv_symm_zero {n : ℕ} (c : Σ i : cell C n, p ⁻¹' {map n i 0}) :
    let _ := relCWComplexPreimage (C := C) hp
    map n ((cellPreimageEquiv (C := C) hp n).symm c) 0 = c.2 := by
  change relCoverCellMap hp c 0 = c.2
  rw [relCoverCellMap_apply, relCoverLiftFun_of_mem hp c (mem_closedBall_self zero_le_one)]
  exact relCoverLift_ballCentre hp c

/-- The characteristic map of a lifted cell lifts the underlying characteristic map on the closed
unit ball. -/
theorem apply_map_cellPreimageEquiv_symm {n : ℕ} (c : Σ i : cell C n, p ⁻¹' {map n i 0})
    {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) :
    let _ := relCWComplexPreimage (C := C) hp
    p (map n ((cellPreimageEquiv (C := C) hp n).symm c) x) = map n c.1 x := by
  change p (relCoverCellMap hp c x) = map n c.1 x
  rw [relCoverCellMap_apply, relCoverLiftFun_apply hp c hx]

end LiftProof

end CoveringLift

/-! ### Relative Whitehead, extension, contractibility, and pair-homotopy lemmas -/

section HomotopyResults

/-- **Relative Whitehead theorem for the base inclusion.** If `(univ, B)` is a relative CW complex
in a Hausdorff space `X` and the inclusion `B ↪ X` is a weak homotopy equivalence, then `B ↪ X` is
the forward map of a homotopy equivalence `B ≃ₕ X`. -/
theorem exists_homotopyEquiv_subtypeVal_of_isWeakHomotopyEquivalence
    {X : Type u} [TopologicalSpace X] [T2Space X] {B : Set X}
    [RelCWComplex (Set.univ : Set X) B]
    (hweak : (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)).IsWeakHomotopyEquivalence) :
    ∃ e : ContinuousMap.HomotopyEquiv B X,
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩ := by
  let ι : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have h₀ : Nonempty (cell (Set.univ : Set X) 0) → ∀ y : X, ∃ b ∈ B, Joined y b := fun _ y ↦ by
    obtain ⟨b, hb⟩ := hweak.exists_joined y
    exact ⟨b.1, b.2, hb.symm⟩
  have hrel : ∀ n, Nonempty (cell (Set.univ : Set X) (n + 1)) → ∀ b : B,
      Subsingleton (TauCeti.RelHomotopyGroup (Fin n)
        ⟨TopPair.ofSubset (X := TopCat.of X) B, b⟩) := fun _ _ _ ↦
    TauCeti.RelHomotopyGroup.subsingleton_of_isWeakHomotopyEquivalence hweak
  let f : C((Set.univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : MapsTo f {x : (Set.univ : Set X) | (x : X) ∈ B} B := fun _ hx ↦ hx
  obtain ⟨g, ⟨H⟩, hrange⟩ :=
    TauCeti.exists_homotopicRel_range_subset_of_relHomotopyGroup
      (C := (Set.univ : Set X)) (D := B) (Y := TopCat.of X) (B := B) h₀ hrel f hf
  let u : X → (Set.univ : Set X) := fun x ↦ ⟨x, mem_univ x⟩
  let r : C(X, B) :=
    { toFun := fun x ↦ ⟨g (u x), hrange (mem_range_self (u x))⟩
      continuous_toFun :=
        (g.continuous.comp (continuous_id.subtype_mk mem_univ)).subtype_mk fun x ↦
          hrange (mem_range_self (u x)) }
  have hleft : r.comp ι = ContinuousMap.id B := by
    ext b
    change g ⟨b.1, mem_univ b.1⟩ = b.1
    exact (H.fst_eq_snd b.2).symm
  have hright : (ContinuousMap.id X).Homotopic (ι.comp r) :=
    ⟨{ toFun := fun q ↦ H (q.1, ⟨q.2, mem_univ q.2⟩)
       continuous_toFun :=
         H.continuous.comp (continuous_fst.prodMk (continuous_snd.subtype_mk fun _ ↦ mem_univ _))
       map_zero_left := fun x ↦ H.apply_zero ⟨x, mem_univ x⟩
       map_one_left := fun x ↦ H.apply_one ⟨x, mem_univ x⟩ }⟩
  exact ⟨⟨ι, r, hleft ▸ ContinuousMap.Homotopic.refl _, hright.symm⟩, rfl⟩

/-- The constant map from `PUnit` to a path-connected space with trivial positive homotopy groups
is a weak homotopy equivalence. -/
private lemma isWeakHomotopyEquivalence_const_punit
    {Y : Type v} [TopologicalSpace Y] [PathConnectedSpace Y] (y₀ : Y)
    (hY : ∀ n : ℕ, Subsingleton (π_ (n + 1) Y y₀)) :
    (ContinuousMap.const PUnit.{v + 1} y₀).IsWeakHomotopyEquivalence := by
  refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective PUnit.unit).2 fun n ↦ ?_
  have hsub : Subsingleton (π_ n Y y₀) := by
    cases n with
    | zero => exact (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := y₀)).subsingleton
    | succ n => exact hY n
  exact @Function.bijective_of_subsingleton' _ _ _ inferInstance hsub _

/-- **Extension lemma into a weakly contractible space.** If `(C, D)` is a Hausdorff relative CW
complex and `Y` is a path-connected space with trivial positive homotopy groups, then every
continuous map `D → Y` extends continuously over `C`. -/
theorem exists_extension_of_subsingleton_homotopyGroup
    {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
    {Y : Type v} [TopologicalSpace Y] [PathConnectedSpace Y] (y₀ : Y)
    (hY : ∀ n : ℕ, Subsingleton (π_ (n + 1) Y y₀)) (f : C(D, Y)) :
    ∃ F : C(C, Y), ∀ x : D, F ⟨x.1, RelCWComplex.base_subset_complex x.2⟩ = f x := by
  have hc := isWeakHomotopyEquivalence_const_punit y₀ hY
  refine TauCeti.exists_extension_of_nullhomotopic (fun n _ g ↦ ?_) f
  obtain ⟨g', hg'⟩ := hc.exists_comp_homotopic g
  refine ⟨y₀, hg'.symm.trans ?_⟩
  have hconst : (ContinuousMap.const PUnit.{v + 1} y₀).comp g' = ContinuousMap.const _ y₀ := rfl
  rw [hconst]

/-- Gluing a continuous map on `X × {0, 1} ∪ B × I` from two maps `f, g : C(X, Y)` and a homotopy
between their restrictions to the closed subset `B ⊆ X`. -/
private lemma exists_cylinderBaseMap
    {X : Type u} [TopologicalSpace X] {B : Set X} (hBclosed : IsClosed B)
    {Y : Type v} [TopologicalSpace Y] {f g : C(X, Y)}
    (H : (f.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(B, Y)).Homotopy
      (g.comp ⟨Subtype.val, continuous_subtype_val⟩)) :
    ∃ φ : C(↥((Set.univ : Set X) ×ˢ ({0, 1} : Set I) ∪ B ×ˢ (Set.univ : Set I)), Y),
      (∀ x : X, φ ⟨(x, 0), Or.inl ⟨mem_univ x, Or.inl rfl⟩⟩ = f x) ∧
      (∀ x : X, φ ⟨(x, 1), Or.inl ⟨mem_univ x, Or.inr rfl⟩⟩ = g x) ∧
      (∀ (b : B) (t : I), φ ⟨(b.1, t), Or.inr ⟨b.2, mem_univ t⟩⟩ = H (t, b)) := by
  classical
  let raw : X × I → Y := fun q ↦
    if q.2 = 0 then f q.1
    else if q.2 = 1 then g q.1
    else if hb : q.1 ∈ B then H (q.2, ⟨q.1, hb⟩)
    else f q.1
  let S₀ : Set (X × I) := (Set.univ : Set X) ×ˢ {0}
  let S₁ : Set (X × I) := (Set.univ : Set X) ×ˢ {1}
  let SB : Set (X × I) := B ×ˢ (Set.univ : Set I)
  have hS₀ : EqOn raw (fun q ↦ f q.1) S₀ := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have ht0 : t = 0 := ht
    simp [raw, ht0]
  have hS₁ : EqOn raw (fun q ↦ g q.1) S₁ := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have ht1 : t = 1 := ht
    simp [raw, ht1]
  have hSB : EqOn raw (fun q ↦ if hb : q.1 ∈ B then H (q.2, ⟨q.1, hb⟩) else f q.1) SB := by
    rintro ⟨x, t⟩ ⟨hxB, -⟩
    by_cases ht0 : t = 0
    · subst ht0
      simp only [raw, ite_true, dite_eq_left hxB]
      exact (H.apply_zero ⟨x, hxB⟩).symm
    · by_cases ht1 : t = 1
      · subst ht1
        simp only [raw, ht0, ite_false, ite_true, dite_eq_left hxB]
        exact (H.apply_one ⟨x, hxB⟩).symm
      · simp [raw, ht0, ht1, hxB]
  have hcont₀ : ContinuousOn raw S₀ :=
    (f.continuous.comp continuous_fst).continuousOn.congr hS₀
  have hcont₁ : ContinuousOn raw S₁ :=
    (g.continuous.comp continuous_fst).continuousOn.congr hS₁
  have hcontB : ContinuousOn raw SB := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ψ : SB → Y := fun q ↦ H (q.1.2, ⟨q.1.1, q.2.1⟩)
    have hψ : Continuous ψ :=
      H.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
        ((continuous_fst.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.1))
    refine hψ.congr fun q ↦ ?_
    have hq : raw q.1 = H (q.1.2, ⟨q.1.1, q.2.1⟩) := by
      have h1 : raw q.1 = if hb : q.1.1 ∈ B then H (q.1.2, ⟨q.1.1, hb⟩) else f q.1.1 := hSB q.2
      have h2 : (if hb : q.1.1 ∈ B then H (q.1.2, ⟨q.1.1, hb⟩) else f q.1.1) =
          H (q.1.2, ⟨q.1.1, q.2.1⟩) := dite_eq_left q.2.1
      exact h1.trans h2
    exact hq.symm
  have hclosed₀ : IsClosed S₀ := isClosed_univ.prod isClosed_singleton
  have hclosed₁ : IsClosed S₁ := isClosed_univ.prod isClosed_singleton
  have hclosedB : IsClosed SB := hBclosed.prod isClosed_univ
  have hcont : ContinuousOn raw ((S₀ ∪ S₁) ∪ SB) :=
    (hcont₀.union_of_isClosed hcont₁ hclosed₀ hclosed₁).union_of_isClosed
      hcontB (hclosed₀.union hclosed₁) hclosedB
  have hset :
      (Set.univ : Set X) ×ˢ ({0, 1} : Set I) ∪ B ×ˢ (Set.univ : Set I) = (S₀ ∪ S₁) ∪ SB := by
    ext ⟨x, t⟩
    simp [S₀, S₁, SB]
  refine ⟨⟨fun q ↦ raw q.1, hcont.comp_continuous continuous_subtype_val fun q ↦ hset ▸ q.2⟩,
    fun x ↦ hS₀ ⟨mem_univ x, rfl⟩,
    fun x ↦ hS₁ ⟨mem_univ x, rfl⟩,
    fun b t ↦ ?_⟩
  have h1 : raw (b.1, t) = if hb : b.1 ∈ B then H (t, ⟨b.1, hb⟩) else f b.1 :=
    hSB ⟨b.2, mem_univ t⟩
  exact h1.trans (dite_eq_left b.2)

/-- **Contractibility of a weakly contractible space with a relative CW structure over a CW
base.** If `(univ, B)` is a relative CW complex in a Hausdorff space `X` whose base `B` is itself
a CW complex, and `X` is path-connected with trivial positive homotopy groups, then `X` is
contractible. -/
theorem contractibleSpace_of_cwComplex_base_of_subsingleton_homotopyGroup
    {X : Type u} [TopologicalSpace X] [T2Space X] {B : Set X} [CWComplex B]
    [RelCWComplex (Set.univ : Set X) B] [PathConnectedSpace X] (x₀ : X)
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 1) X x₀)) :
    ContractibleSpace X := by
  have hc := isWeakHomotopyEquivalence_const_punit x₀ hX
  let ι : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨g', hg'⟩ := hc.exists_comp_homotopic ι
  have hconst : (ContinuousMap.const PUnit.{u + 1} x₀).comp g' = ContinuousMap.const B x₀ := rfl
  rw [hconst] at hg'
  obtain ⟨HB⟩ := hg'.symm
  have := TauCeti.relCWComplexCylinder (Set.univ : Set X) B
  obtain ⟨φ, hφ₀, hφ₁, -⟩ := exists_cylinderBaseMap (isClosedBase (Set.univ : Set X))
    (f := ContinuousMap.id X) (g := ContinuousMap.const X x₀) HB
  obtain ⟨F, hF⟩ := exists_extension_of_subsingleton_homotopyGroup
    (C := (Set.univ : Set X) ×ˢ (Set.univ : Set I))
    (D := (Set.univ : Set X) ×ˢ ({0, 1} : Set I) ∪ B ×ˢ (Set.univ : Set I)) x₀ hX φ
  refine (contractible_iff_id_nullhomotopic X).2 ⟨x₀, ⟨{
    toFun := fun q ↦ F ⟨(q.2, q.1), ⟨mem_univ q.2, mem_univ q.1⟩⟩
    continuous_toFun :=
      F.continuous.comp ((continuous_snd.prodMk continuous_fst).subtype_mk fun _ ↦
        ⟨mem_univ _, mem_univ _⟩)
    map_zero_left := fun x ↦ by
      have h := hF ⟨(x, 0), Or.inl ⟨mem_univ x, Or.inl rfl⟩⟩
      exact h.trans (hφ₀ x)
    map_one_left := fun x ↦ by
      have h := hF ⟨(x, 1), Or.inl ⟨mem_univ x, Or.inr rfl⟩⟩
      exact h.trans (hφ₁ x) }⟩⟩

/-- **Extending a homotopy of maps of pairs into a contractible target.** Let `(univ, B)` be a
relative CW complex in a Hausdorff space `X`, let `Y` be contractible, and let `f, g : C(X, Y)`
map `B` into `A ⊆ Y`. Every homotopy `f|_B ≃ g|_B` through maps `B → A` extends to a homotopy
`f ≃ g` through maps `(X, B) → (Y, A)`. -/
theorem exists_pairHomotopy_of_contractible
    {X : Type u} [TopologicalSpace X] [T2Space X] {B : Set X}
    [RelCWComplex (Set.univ : Set X) B]
    {Y : Type v} [TopologicalSpace Y] [ContractibleSpace Y] {A : Set Y}
    {f g : C(X, Y)} (hf : Set.MapsTo f B A) (hg : Set.MapsTo g B A)
    (hB : (⟨fun b : B ↦ ⟨f b.1, hf b.2⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(B, A)).Homotopy
      ⟨fun b : B ↦ ⟨g b.1, hg b.2⟩,
        (g.continuous.comp continuous_subtype_val).subtype_mk _⟩) :
    ∃ H : f.Homotopy g, ∀ t : unitInterval, Set.MapsTo (fun x ↦ H (t, x)) B A := by
  let HB : (f.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(B, Y)).Homotopy
      (g.comp ⟨Subtype.val, continuous_subtype_val⟩) :=
    { toFun := fun q ↦ (hB q : Y)
      continuous_toFun := continuous_subtype_val.comp hB.continuous
      map_zero_left := fun b ↦ congrArg Subtype.val (hB.apply_zero b)
      map_one_left := fun b ↦ congrArg Subtype.val (hB.apply_one b) }
  have := TauCeti.relCWComplexCylinder (Set.univ : Set X) B
  obtain ⟨φ, hφ₀, hφ₁, hφB⟩ := exists_cylinderBaseMap (isClosedBase (Set.univ : Set X)) HB
  obtain ⟨F, hF⟩ := TauCeti.exists_extension_of_contractibleSpace
    (C := (Set.univ : Set X) ×ˢ (Set.univ : Set I))
    (D := (Set.univ : Set X) ×ˢ ({0, 1} : Set I) ∪ B ×ˢ (Set.univ : Set I)) φ
  refine ⟨{
    toFun := fun q ↦ F ⟨(q.2, q.1), ⟨mem_univ q.2, mem_univ q.1⟩⟩
    continuous_toFun :=
      F.continuous.comp ((continuous_snd.prodMk continuous_fst).subtype_mk fun _ ↦
        ⟨mem_univ _, mem_univ _⟩)
    map_zero_left := fun x ↦ (hF ⟨(x, 0), Or.inl ⟨mem_univ x, Or.inl rfl⟩⟩).trans (hφ₀ x)
    map_one_left := fun x ↦ (hF ⟨(x, 1), Or.inl ⟨mem_univ x, Or.inr rfl⟩⟩).trans (hφ₁ x) },
    fun t b hb ↦ ?_⟩
  have h := (hF ⟨(b, t), Or.inr ⟨hb, mem_univ t⟩⟩).trans (hφB ⟨b, hb⟩ t)
  change F ⟨(b, t), ⟨mem_univ b, mem_univ t⟩⟩ ∈ A
  rw [h]
  exact (hB (t, ⟨b, hb⟩)).2

end HomotopyResults

end PaperLib.Topology.RelCWComplex
