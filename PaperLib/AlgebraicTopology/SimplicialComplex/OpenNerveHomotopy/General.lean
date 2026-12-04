/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.OpenNerveHomotopy.ReplacementSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Equiv

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.Order.Chain
import TauCeti.Topology.CWComplex.Classical.OpenCells
import TauCeti.Topology.CWComplex.Classical.RelativeCWComplex
import TauCeti.Topology.Category.TopCat.ClosedEmbedding
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.Punctured
import TauCeti.Topology.Coherent
import TauCeti.Topology.Homotopy.Extension.Ball
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.Pushout
import TauCeti.Topology.Homotopy.Extension.Tower

/-!
# General Paracompact Homotopy Nerve Theorem and Witnesses

Establishes the general Homotopy Nerve Theorem for good open covers of paracompact Hausdorff spaces
via skeletal pushout induction on the weak simplicial replacement `NerveReplacement`, together with
order-free union/whole-space wrappers and concrete positive and negative domain witnesses in `ℝ`,
`EuclideanSpace ℝ (Fin 2)`, and `Circle`.

## Main declarations

- `AbstractSimplicialComplex.openCoverNerveHomotopyEquiv`: explicit homotopy equivalence
  `Realization (openCoverNerve U hU) ≃ₕ X` for any good open cover of a paracompact Hausdorff
  space `X`.
- `AbstractSimplicialComplex.nerveUnionHomotopyEquiv`,
  `AbstractSimplicialComplex.nerveHomotopyEquivOfIUnionEqUniv`: order-free union and
  whole-space wrappers for `AbstractSimplicialComplex.nerve`.
- `AbstractSimplicialComplex.real_openConvex_twoIntervals_witness`,
  `AbstractSimplicialComplex.euclideanFinTwo_threeOpenBalls_witness`,
  `AbstractSimplicialComplex.circle_twoOpenArcs_not_good_witness`: positive and negative domain
  witnesses.
-/

public section

noncomputable section

open CategoryTheory ContinuousMap Limits Metric Set TauCeti TauCeti.SetLike
  Topology.RelCWComplex
open scoped Topology

namespace AbstractSimplicialComplex

universe u

section SkeletalPushout

@[instance_reducible]
private def canonicalLinearOrder (ι : Type u) : LinearOrder ι :=
  let : DecidableRel (WellOrderingRel (α := ι)) := Classical.decRel _
  linearOrderOfSTO WellOrderingRel

variable {X : Type u} [TopologicalSpace X] {ι : Type u} [LinearOrder ι]
  (U : ι → TopologicalSpace.Opens X)
  (hU : ∀ i, ((U i : TopologicalSpace.Opens X) : Set X).Nonempty)

attribute [local instance] instTopologicalSpaceNerveReplacement

private abbrev RealStage (K : AbstractSimplicialComplex ι) (n : ℕ) : Set (Realization K) :=
  let := realizationCWComplex K
  skeletonLT (Set.univ : Set (Realization K)) (n : ℕ∞)

private abbrev RealCell (K : AbstractSimplicialComplex ι) (n : ℕ) : Type u :=
  let := realizationCWComplex K
  cell (Set.univ : Set (Realization K)) n

private lemma mem_realStage_iff {K : AbstractSimplicialComplex ι} {n : ℕ}
    {x : Realization K} :
    x ∈ RealStage K n ↔ x.1.support.card ≤ n := by
  have h := Set.ext_iff.mp (skeletonLT_realizationCWComplex K (n : ℕ∞)) x
  simp [RealStage]

private lemma support_cellAttachingMap_subset (K : AbstractSimplicialComplex ι) (n : ℕ)
    (j : RealCell K n) (z : TopCat.diskBoundary.{u} n) :
    (let := realizationCWComplex K
     (cellAttachingMap j z : Realization K).1.support ⊆ (realizationCellEquiv K n j).1.1) := by
  let := realizationCWComplex K
  let c := realizationCellEquiv K n j
  rw [coe_cellAttachingMap_apply]
  have hj : j = (realizationCellEquiv K n).symm c :=
    ((realizationCellEquiv K n).symm_apply_apply j).symm
  have hmem : c.characteristicMap
      (diskHomeomorphClosedBall n (TopCat.diskBoundaryInclusion n z)) ∈
      c.characteristicMap '' closedBall 0 1 :=
    ⟨_, (diskHomeomorphClosedBall n _).2, rfl⟩
  rw [c.image_characteristicMap_closedBall] at hmem
  simpa [hj, map_realizationCellEquiv_symm] using hmem

private lemma support_cellDiskHom_subset (K : AbstractSimplicialComplex ι) (n : ℕ)
    (j : RealCell K n) (z : TopCat.disk.{u} n) :
    (let := realizationCWComplex K
     (cellDiskHom j z : Realization K).1.support ⊆ (realizationCellEquiv K n j).1.1) := by
  let := realizationCWComplex K
  let c := realizationCellEquiv K n j
  rw [coe_cellDiskHom_apply]
  have hj : j = (realizationCellEquiv K n).symm c :=
    ((realizationCellEquiv K n).symm_apply_apply j).symm
  have hmem : c.characteristicMap (diskHomeomorphClosedBall n z) ∈
      c.characteristicMap '' closedBall 0 1 :=
    ⟨_, (diskHomeomorphClosedBall n z).2, rfl⟩
  rw [c.image_characteristicMap_closedBall] at hmem
  simpa [hj, map_realizationCellEquiv_symm] using hmem

private abbrev NrStage (n : ℕ) : Set (NerveReplacement U hU) :=
  (piK U hU) ⁻¹' RealStage (OpenNerve U hU) n

private lemma monotone_nrStage : Monotone (NrStage U hU) := fun _ _ hmn p hp ↦ by
  rw [Set.mem_preimage, mem_realStage_iff] at hp ⊢
  exact hp.trans hmn

private lemma iUnion_nrStage : (⋃ n : ℕ, NrStage U hU n) = Set.univ := by
  let := realizationCWComplex (OpenNerve U hU)
  rw [← Set.preimage_iUnion,
    iUnion_skeletonLT_eq_complex (C := (Set.univ : Set (Realization (OpenNerve U hU)))),
    Set.preimage_univ]

private lemma isCoherentWith_realStage (K : AbstractSimplicialComplex ι) :
    Topology.IsCoherentWith (Set.range (RealStage K)) := by
  refine Topology.IsCoherentWith.of_continuous_prop fun f hf ↦ ?_
  rw [continuous_iff_realizationMap_skeleton]
  intro n
  have heq : RealStage K (n + 1) =
      Set.range (AbstractSimplicialComplex.realizationMap (K.skeleton_le n)) := by
    rw [range_realizationMap_skeleton]
    ext x
    simp only [RealStage, skeletonLT_realizationCWComplex, Set.mem_ofPred_eq]
    norm_cast
  have hcontOn : ContinuousOn f
      (Set.range (AbstractSimplicialComplex.realizationMap (K.skeleton_le n))) :=
    heq ▸ hf _ (Set.mem_range_self (n + 1))
  exact hcontOn.comp_continuous (continuous_realizationMap (K.skeleton_le n))
    fun x ↦ Set.mem_range_self x

private lemma isCoherentWith_nrStage :
    Topology.IsCoherentWith (Set.range (NrStage U hU)) := by
  refine Topology.IsCoherentWith.of_continuous_prop fun f hf ↦ ?_
  rw [continuous_iff_faceIncl]
  intro σ
  have hmaps : Set.MapsTo (faceIncl U hU σ) Set.univ (NrStage U hU σ.1.card) := by
    rintro q -
    rw [Set.mem_preimage, mem_realStage_iff]
    change (faceInclusion (OpenNerve U hU) σ q.2).1.support.card ≤ σ.1.card
    rw [faceInclusion_val]
    exact Finset.card_le_card (StandardSimplex.support_subset q.2)
  exact (hf _ (Set.mem_range_self σ.1.card)).comp_continuous (continuous_faceIncl U hU σ)
    fun q ↦ hmaps (Set.mem_univ q)

private lemma hasHomotopyExtensionProperty_range_diskBoundaryInclusion (n : ℕ) :
    HasHomotopyExtensionProperty (Set.range (TopCat.diskBoundaryInclusion.{u} n)) := by
  have heq : (diskHomeomorphClosedBall.{u} n).symm ''
      (Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1 :
        Set (closedBall (0 : Fin n → ℝ) 1)) =
      Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
    ext z
    rw [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, mem_sphere_zero_iff_norm] at hx
      have hx' : ‖(diskHomeomorphClosedBall.{u} n
          ((diskHomeomorphClosedBall.{u} n).symm x) : Fin n → ℝ)‖ = 1 := by
        simpa [Homeomorph.apply_symm_apply] using hx
      exact (norm_diskHomeomorphClosedBall_eq_one_iff _).mp hx'
    · intro hz
      refine ⟨diskHomeomorphClosedBall.{u} n z, ?_,
        (diskHomeomorphClosedBall.{u} n).symm_apply_apply z⟩
      rw [Set.mem_preimage, mem_sphere_zero_iff_norm]
      exact (norm_diskHomeomorphClosedBall_eq_one_iff z).mpr hz
  rw [← heq]
  exact TauCeti.hasHomotopyExtensionProperty_sphere_closedBall.image_of_isClosed
    (diskHomeomorphClosedBall.{u} n).symm (isClosed_sphere.preimage continuous_subtype_val)

private def nrCellBoundaryMap (n : ℕ) (j : RealCell (OpenNerve U hU) n) :
    C(FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j).1.1 × TopCat.diskBoundary.{u} n,
      NrStage U hU n) :=
  let := realizationCWComplex (OpenNerve U hU)
  let c := realizationCellEquiv (OpenNerve U hU) n j
  { toFun := fun q ↦ ⟨⟨(q.1.1, (cellAttachingMap j q.2).1), fun i hi ↦
      (mem_faceOpen_iff U).mp q.1.2 i
        (support_cellAttachingMap_subset (OpenNerve U hU) n j q.2 hi)⟩,
      (cellAttachingMap j q.2).2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      let liftC : FaceOpen U c.1.1 × TopCat.diskBoundary.{u} n →
          FaceOpen U c.1.1 × StandardSimplex c.1.1 := fun q ↦
        (q.1, ⟨(cellAttachingMap j q.2).1.1, by
          have hsim := mem_standardSimplex_iff.mpr
            ⟨Realization.nonneg _ (cellAttachingMap j q.2).1,
              Realization.sum_eq_one _ (cellAttachingMap j q.2).1,
              support_cellAttachingMap_subset (OpenNerve U hU) n j q.2⟩
          convert hsim using 2
          convert Finset.coe_image⟩)
      have hcont_lift : Continuous liftC := by
        refine Continuous.prodMk continuous_fst ?_
        rw [continuous_induced_rng]
        exact (continuous_realization_coe _).comp
          (continuous_subtype_val.comp ((cellAttachingMap j).hom.continuous.comp continuous_snd))
      exact ((continuous_faceIncl U hU c.1).comp hcont_lift).congr fun q ↦
        Subtype.ext (Prod.ext rfl (Subtype.ext (faceInclusion_val _ _ _))) }

private def nrCellDiskMap (n : ℕ) (j : RealCell (OpenNerve U hU) n) :
    C(FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j).1.1 × TopCat.disk.{u} n,
      NrStage U hU (n + 1)) :=
  let := realizationCWComplex (OpenNerve U hU)
  let c := realizationCellEquiv (OpenNerve U hU) n j
  { toFun := fun q ↦ ⟨⟨(q.1.1, (cellDiskHom j q.2).1), fun i hi ↦
      (mem_faceOpen_iff U).mp q.1.2 i
        (support_cellDiskHom_subset (OpenNerve U hU) n j q.2 hi)⟩,
      (cellDiskHom j q.2).2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      let liftC : FaceOpen U c.1.1 × TopCat.disk.{u} n →
          FaceOpen U c.1.1 × StandardSimplex c.1.1 := fun q ↦
        (q.1, ⟨(cellDiskHom j q.2).1.1, by
          have hsim := mem_standardSimplex_iff.mpr
            ⟨Realization.nonneg _ (cellDiskHom j q.2).1,
              Realization.sum_eq_one _ (cellDiskHom j q.2).1,
              support_cellDiskHom_subset (OpenNerve U hU) n j q.2⟩
          convert hsim using 2
          convert Finset.coe_image⟩)
      have hcont_lift : Continuous liftC := by
        refine Continuous.prodMk continuous_fst ?_
        rw [continuous_induced_rng]
        exact (continuous_realization_coe _).comp
          (continuous_subtype_val.comp ((cellDiskHom j).hom.continuous.comp continuous_snd))
      exact ((continuous_faceIncl U hU c.1).comp hcont_lift).congr fun q ↦
        Subtype.ext (Prod.ext rfl (Subtype.ext (faceInclusion_val _ _ _))) }

private abbrev nrTLFam (n : ℕ) (d : RealCell (OpenNerve U hU) n) : TopCat.{u} :=
  TopCat.of (FaceOpen U (realizationCellEquiv (OpenNerve U hU) n d).1.1 ×
    TopCat.diskBoundary.{u} n)

private abbrev nrBLFam (n : ℕ) (d : RealCell (OpenNerve U hU) n) : TopCat.{u} :=
  TopCat.of (FaceOpen U (realizationCellEquiv (OpenNerve U hU) n d).1.1 ×
    TopCat.disk.{u} n)

private abbrev nrTL (n : ℕ) : TopCat.{u} :=
  ∐ nrTLFam U hU n

private abbrev nrBL (n : ℕ) : TopCat.{u} :=
  ∐ nrBLFam U hU n

private def nrLeftMap (n : ℕ) : nrTL U hU n ⟶ nrBL U hU n :=
  Limits.Sigma.map fun j : RealCell (OpenNerve U hU) n ↦
    (TopCat.ofHom ⟨fun q ↦ (q.1, TopCat.diskBoundaryInclusion.{u} n q.2),
      continuous_fst.prodMk
        ((TopCat.diskBoundaryInclusion.{u} n).hom.continuous.comp continuous_snd)⟩ :
      nrTLFam U hU n j ⟶ nrBLFam U hU n j)

private def nrTopMap (n : ℕ) : nrTL U hU n ⟶ TopCat.of (NrStage U hU n) :=
  Sigma.desc fun j ↦ TopCat.ofHom (nrCellBoundaryMap U hU n j)

private def nrBotMap (n : ℕ) : nrBL U hU n ⟶ TopCat.of (NrStage U hU (n + 1)) :=
  Sigma.desc fun j ↦ TopCat.ofHom (nrCellDiskMap U hU n j)

private lemma nrLeftMap_ι (n : ℕ) (j : RealCell (OpenNerve U hU) n)
    (q : nrTLFam U hU n j) :
    nrLeftMap U hU n (Sigma.ι (nrTLFam U hU n) j q) =
      Sigma.ι (nrBLFam U hU n) j (q.1, TopCat.diskBoundaryInclusion.{u} n q.2) := by
  rw [nrLeftMap, ← ConcreteCategory.comp_apply, Sigma.ι_map]
  rfl

private lemma nrTopMap_ι (n : ℕ) (j : RealCell (OpenNerve U hU) n)
    (q : nrTLFam U hU n j) :
    nrTopMap U hU n (Sigma.ι (nrTLFam U hU n) j q) = nrCellBoundaryMap U hU n j q := by
  rw [nrTopMap, ← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]
  rfl

private lemma nrBotMap_ι (n : ℕ) (j : RealCell (OpenNerve U hU) n)
    (q : nrBLFam U hU n j) :
    nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j q) = nrCellDiskMap U hU n j q := by
  rw [nrBotMap, ← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]
  rfl

private def nrInclMap (n : ℕ) :
    TopCat.of (NrStage U hU n) ⟶ TopCat.of (NrStage U hU (n + 1)) :=
  TopCat.ofHom (ContinuousMap.inclusion (monotone_nrStage U hU n.le_succ))

private lemma isClosedEmbedding_nrLeftMap (n : ℕ) :
    Topology.IsClosedEmbedding (nrLeftMap U hU n) :=
  TauCeti.TopCat.isClosedEmbedding_sigmaMap _ fun _ ↦
    Topology.IsClosedEmbedding.id.prodMap (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n)

private lemma hasHomotopyExtensionProperty_range_nrLeftMap (n : ℕ) :
    HasHomotopyExtensionProperty (Set.range (nrLeftMap U hU n)) := by
  refine hasHomotopyExtensionProperty_range_sigmaMap _ (fun _ ↦ ?_) (fun j ↦ ?_)
  · exact (Topology.IsClosedEmbedding.id.prodMap
      (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n)).isClosed_range
  · have hrange : Set.range (fun q : FaceOpen U
        (realizationCellEquiv (OpenNerve U hU) n j).1.1 × TopCat.diskBoundary.{u} n ↦
        (q.1, TopCat.diskBoundaryInclusion.{u} n q.2)) =
        (Set.univ : Set (FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j).1.1)) ×ˢ
          Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
      ext ⟨x, z⟩
      simp
    change HasHomotopyExtensionProperty (Set.range (fun q : FaceOpen U
      (realizationCellEquiv (OpenNerve U hU) n j).1.1 × TopCat.diskBoundary.{u} n ↦
      (q.1, TopCat.diskBoundaryInclusion.{u} n q.2)))
    rw [hrange]
    exact hasHomotopyExtensionProperty_prod_univ
      (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n).isClosed_range
      (hasHomotopyExtensionProperty_range_diskBoundaryInclusion n)

private lemma continuous_of_nrStage_succ (n : ℕ) {W : Type*} [TopologicalSpace W]
    (f : NrStage U hU (n + 1) → W)
    (hincl : Continuous (f ∘ nrInclMap U hU n))
    (hbot : ∀ j : RealCell (OpenNerve U hU) n,
      Continuous (fun q : FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j).1.1 ×
        TopCat.disk.{u} n ↦ f (nrBotMap U hU n
          (Sigma.ι (fun d : RealCell (OpenNerve U hU) n ↦
            TopCat.of (FaceOpen U (realizationCellEquiv (OpenNerve U hU) n d).1.1 ×
              TopCat.disk.{u} n)) j q)))) :
    Continuous f := by
  classical
  let := realizationCWComplex (OpenNerve U hU)
  rw [continuous_iff_isClosed]
  intro C hC
  have hS_closed : IsClosed (NrStage U hU (n + 1)) := by
    have hsk : IsClosed (RealStage (OpenNerve U hU) (n + 1)) := by
      simpa [RealStage] using
        TauCeti.isClosed_skeletonLT_union_iUnion_closedCell
          (C := (Set.univ : Set (Realization (OpenNerve U hU))))
          (n := n + 1) (∅ : Set _)
    exact hsk.preimage (piK U hU).continuous
  refine isClosed_in_closed_subspace_of_iSup_coinduced (faceIncl U hU) rfl hS_closed fun σ ↦ ?_
  let hσ : faceIncl U hU σ ⁻¹' NrStage U hU (n + 1) → NrStage U hU (n + 1) :=
    fun q ↦ ⟨faceIncl U hU σ q.1, q.2⟩
  change IsClosed (hσ ⁻¹' (f ⁻¹' C))
  by_cases hcard : σ.1.card ≤ n
  · have hmem : ∀ q : FaceOpen U σ.1 × StandardSimplex σ.1,
        faceIncl U hU σ q ∈ NrStage U hU n := fun q ↦ by
      rw [Set.mem_preimage, mem_realStage_iff]
      change (faceInclusion (OpenNerve U hU) σ q.2).1.support.card ≤ n
      rw [faceInclusion_val]
      exact (Finset.card_le_card (StandardSimplex.support_subset q.2)).trans hcard
    let g : faceIncl U hU σ ⁻¹' NrStage U hU (n + 1) → NrStage U hU n :=
      fun q ↦ ⟨faceIncl U hU σ q.1, hmem q.1⟩
    have hg_cont : Continuous g :=
      ((continuous_faceIncl U hU σ).comp continuous_subtype_val).subtype_mk _
    have heq : hσ ⁻¹' (f ⁻¹' C) = g ⁻¹' ((f ∘ nrInclMap U hU n) ⁻¹' C) := by
      ext q
      rfl
    rw [heq]
    exact (hC.preimage hincl).preimage hg_cont
  · have hge : n + 1 ≤ σ.1.card := by omega
    let T : Finset (Finset ι) := σ.1.powerset.filter fun τ ↦ τ.card = n + 1
    let Sτ (τ : Finset ι) : Set (faceIncl U hU σ ⁻¹' NrStage U hU (n + 1)) :=
      { q | q.1.2.1.support ⊆ τ }
    have hSτ_closed (τ : Finset ι) : IsClosed (Sτ τ) := by
      have heq : Sτ τ = ⋂ v ∈ σ.1 \ τ,
          { q : faceIncl U hU σ ⁻¹' NrStage U hU (n + 1) |
            (faceInclusion (OpenNerve U hU) σ q.1.2).1 v = 0 } := by
        ext q
        simp only [Sτ, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_sdiff, faceInclusion_val]
        constructor
        · intro hsub v ⟨_, hvτ⟩
          by_contra hv0
          exact hvτ (hsub (Finsupp.mem_support_iff.mpr hv0))
        · intro hzero v hv
          by_contra hvτ
          exact (Finsupp.mem_support_iff.mp hv)
            (hzero v ⟨StandardSimplex.support_subset q.1.2 hv, hvτ⟩)
      rw [heq]
      refine isClosed_biInter fun v _ ↦ isClosed_eq ?_ continuous_const
      exact (continuous_apply v).comp ((continuous_realization_coe (OpenNerve U hU)).comp
        ((continuous_faceInclusion (OpenNerve U hU) σ).comp
          (continuous_snd.comp continuous_subtype_val)))
    have hcover : (⋃ τ ∈ T, Sτ τ) = Set.univ := by
      refine Set.eq_univ_of_forall fun q ↦ ?_
      have hqcard : q.1.2.1.support.card ≤ n + 1 := by
        have hq : piK U hU (faceIncl U hU σ q.1) ∈ RealStage (OpenNerve U hU) (n + 1) := q.2
        rw [mem_realStage_iff] at hq
        change (faceInclusion (OpenNerve U hU) σ q.1.2).1.support.card ≤ n + 1 at hq
        rwa [faceInclusion_val] at hq
      obtain ⟨τ, hsub1, hsub2, hτcard⟩ :=
        Finset.exists_subsuperset_card_eq (StandardSimplex.support_subset q.1.2) hqcard hge
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub2, hτcard⟩) hsub1
    have hunion : hσ ⁻¹' (f ⁻¹' C) = ⋃ τ ∈ T, (Sτ τ ∩ hσ ⁻¹' (f ⁻¹' C)) := by
      rw [← Set.iUnion₂_inter, hcover, Set.univ_inter]
    rw [hunion]
    refine T.finite_toSet.isClosed_biUnion fun τ hτT ↦ ?_
    obtain ⟨hτpow, hτcard⟩ := Finset.mem_filter.mp hτT
    have hτσ : τ ⊆ σ.1 := Finset.mem_powerset.mp hτpow
    have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
    have hτK : τ ∈ OpenNerve U hU :=
      (OpenNerve U hU).isRelLowerSet_faces.mem_of_le σ.2 hτσ hτ_ne
    let c : RealizationCell (OpenNerve U hU) n := ⟨⟨τ, hτK⟩, hτcard⟩
    let j : RealCell (OpenNerve U hU) n := (realizationCellEquiv (OpenNerve U hU) n).symm c
    have hc_eq : (realizationCellEquiv (OpenNerve U hU) n j).1.1 = τ :=
      congrArg (fun d ↦ d.1.1) ((realizationCellEquiv (OpenNerve U hU) n).apply_symm_apply c)
    have himg : Subtype.val '' ((Subtype.val : Sτ τ → _) ⁻¹' (Sτ τ ∩ hσ ⁻¹' (f ⁻¹' C))) =
        Sτ τ ∩ hσ ⁻¹' (f ⁻¹' C) := by
      ext q
      simp
    rw [← himg]
    refine (hSτ_closed τ).isClosedEmbedding_subtypeVal.isClosedMap _ ?_
    have hyc_sub (q : Sτ τ) :
        (faceInclusion (OpenNerve U hU) σ q.1.1.2).1.support ⊆
          Finset.univ.image c.vertexEmbedding := by
      rw [c.image_vertexEmbedding, faceInclusion_val]
      exact q.2
    let φτ : Sτ τ → FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j).1.1 ×
        TopCat.disk.{u} n := fun q ↦
      (⟨q.1.1.1.1, (mem_faceOpen_iff U).mpr fun i hi ↦
          (mem_faceOpen_iff U).mp q.1.1.1.2 i (hτσ (hc_eq ▸ hi))⟩,
        (diskHomeomorphClosedBall.{u} n).symm
          ((simplexClosedBallHomeomorph (OpenNerve U hU) c.vertexEmbedding
            (c.image_vertexEmbedding.symm ▸ c.1.2)).symm
            ⟨faceInclusion (OpenNerve U hU) σ q.1.1.2, hyc_sub q⟩))
    have hφτ_cont : Continuous φτ := by
      refine Continuous.prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _) ?_
      refine (diskHomeomorphClosedBall.{u} n).symm.continuous.comp ?_
      refine (simplexClosedBallHomeomorph (OpenNerve U hU) c.vertexEmbedding
        (c.image_vertexEmbedding.symm ▸ c.1.2)).symm.continuous.comp ?_
      exact ((continuous_faceInclusion (OpenNerve U hU) σ).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
    have hφτ_eq (q : Sτ τ) : nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j (φτ q)) = hσ q.1 := by
      rw [nrBotMap, ← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]
      refine Subtype.ext (Subtype.ext ?_)
      dsimp only [hσ]
      rw [faceIncl_apply]
      simp only [nrCellDiskMap, TopCat.ofHom, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]
      refine Prod.ext rfl ?_
      change ((cellDiskHom j (φτ q).2 : RealStage (OpenNerve U hU) (n + 1)) :
          Realization (OpenNerve U hU)) =
        faceInclusion (OpenNerve U hU) σ q.1.1.2
      rw [coe_cellDiskHom_apply, map_realizationCellEquiv_symm,
        RealizationCell.characteristicMap_def, Homeomorph.apply_symm_apply]
      exact simplexCharacteristicMap_apply_symm (OpenNerve U hU) c.vertexEmbedding _ _
    have hpre_eq : (Subtype.val : Sτ τ → _) ⁻¹' (Sτ τ ∩ hσ ⁻¹' (f ⁻¹' C)) =
        φτ ⁻¹' ((fun p ↦ f (nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j p))) ⁻¹' C) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_inter_iff, q.2, true_and, hφτ_eq q]
    rw [hpre_eq]
    exact (hC.preimage (hbot j)).preimage hφτ_cont

private lemma isPushout_nrStage_succ (n : ℕ) :
    IsPushout (nrTopMap U hU n) (nrLeftMap U hU n) (nrInclMap U hU n) (nrBotMap U hU n) := by
  classical
  let := realizationCWComplex (OpenNerve U hU)
  have hw : nrTopMap U hU n ≫ nrInclMap U hU n = nrLeftMap U hU n ≫ nrBotMap U hU n := by
    refine Sigma.hom_ext _ _ fun j ↦ TopCat.hom_ext (ContinuousMap.ext fun ⟨x, z⟩ ↦ ?_)
    have hlhs : (Sigma.ι (nrTLFam U hU n) j ≫ nrTopMap U hU n ≫ nrInclMap U hU n) (x, z) =
        nrInclMap U hU n (nrCellBoundaryMap U hU n j (x, z)) := by
      simp [nrTopMap]
    have hrhs : (Sigma.ι (nrTLFam U hU n) j ≫ nrLeftMap U hU n ≫ nrBotMap U hU n) (x, z) =
        nrCellDiskMap U hU n j (x, TopCat.diskBoundaryInclusion.{u} n z) := by
      simp [nrLeftMap, nrBotMap]
    rw [hlhs, hrhs]
    simp only [nrCellDiskMap, nrCellBoundaryMap, nrInclMap, TopCat.ofHom,
      ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change ((cellAttachingMap j z : RealStage (OpenNerve U hU) n) : Realization (OpenNerve U hU)) =
      cellDiskHom j (TopCat.diskBoundaryInclusion.{u} n z)
    exact (coe_cellAttachingMap_apply j z).trans (coe_cellDiskHom_apply j _).symm
  have hs (s : PushoutCocone (nrTopMap U hU n) (nrLeftMap U hU n))
      (j : RealCell (OpenNerve U hU) n) :
      TopCat.ofHom (nrCellBoundaryMap U hU n j) ≫ s.inl =
        TopCat.ofHom ⟨fun q : FaceOpen U
          (realizationCellEquiv (OpenNerve U hU) n j).1.1 × TopCat.diskBoundary.{u} n ↦
          (q.1, TopCat.diskBoundaryInclusion.{u} n q.2),
          continuous_fst.prodMk
            ((TopCat.diskBoundaryInclusion.{u} n).hom.continuous.comp continuous_snd)⟩ ≫
          Sigma.ι (nrBLFam U hU n) j ≫ s.inr := by
    have h := Sigma.ι (nrTLFam U hU n) j ≫= s.condition
    simpa [nrTopMap, nrLeftMap] using h
  let descFun (s : PushoutCocone (nrTopMap U hU n) (nrLeftMap U hU n))
      (p : NrStage U hU (n + 1)) : s.pt :=
    if h : p.1.1.2 ∈ RealStage (OpenNerve U hU) n then
      s.inl ⟨p.1, h⟩
    else
      let hex := (mem_skeletonLT_or_exists_map p.2).resolve_left h
      let j : RealCell (OpenNerve U hU) n := hex.choose
      let c := realizationCellEquiv (OpenNerve U hU) n j
      let w : Fin n → ℝ := hex.choose_spec.choose
      let hw_lt : ‖w‖ < 1 := hex.choose_spec.choose_spec.1
      let hwy : map n j w = p.1.1.2 := hex.choose_spec.choose_spec.2
      let x_Uc : FaceOpen U c.1.1 := ⟨p.1.1.1, by
        have hsupp : p.1.1.2.1.support = c.1.1 := by
          have hmem : map n j w ∈ openCell n j := ⟨w, mem_ball_zero_iff.2 hw_lt, rfl⟩
          rw [← (realizationCellEquiv (OpenNerve U hU) n).symm_apply_apply j,
            openCell_realizationCellEquiv_symm] at hmem
          have hmem' : map n j w ∈ {x : Realization (OpenNerve U hU) | x.1.support = c.1.1} := by
            simpa only [(realizationCellEquiv (OpenNerve U hU) n).symm_apply_apply] using hmem
          rw [← hwy]
          exact hmem'
        exact (mem_faceOpen_iff U).mpr fun i hi ↦ p.1.2 i (hsupp ▸ hi)⟩
      let z : TopCat.disk.{u} n :=
        (diskHomeomorphClosedBall.{u} n).symm ⟨w, mem_closedBall_zero_iff.2 hw_lt.le⟩
      (Sigma.ι (nrBLFam U hU n) j ≫ s.inr) (x_Uc, z)
  have hdesc_incl (s : PushoutCocone (nrTopMap U hU n) (nrLeftMap U hU n))
      (q : NrStage U hU n) : descFun s (nrInclMap U hU n q) = s.inl q := by
    dsimp only [descFun]
    split_ifs with h
    · rfl
    · exact absurd q.2 h
  have hdesc_bot (s : PushoutCocone (nrTopMap U hU n) (nrLeftMap U hU n))
      (j : RealCell (OpenNerve U hU) n)
      (x : FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j).1.1)
      (z : TopCat.disk.{u} n) :
      descFun s (nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j (x, z))) =
        (Sigma.ι (nrBLFam U hU n) j ≫ s.inr) (x, z) := by
    let w : Fin n → ℝ := (diskHomeomorphClosedBall.{u} n z : Fin n → ℝ)
    have hwle : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 (diskHomeomorphClosedBall.{u} n z).2
    have hbot : nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j (x, z)) =
        nrCellDiskMap U hU n j (x, z) := by
      simp [nrBotMap]
    rcases lt_or_eq_of_le hwle with hwlt | hweq
    · have hnot : (nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j (x, z))).1.1.2 ∉
          RealStage (OpenNerve U hU) n := by
        rw [hbot]
        change (cellDiskHom j z : Realization (OpenNerve U hU)) ∉ RealStage (OpenNerve U hU) n
        rw [coe_cellDiskHom_apply]
        exact map_notMem_skeletonLT j hwlt
      dsimp only [descFun]
      split_ifs with h
      · exact absurd h hnot
      · set hex := (mem_skeletonLT_or_exists_map
          (nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j (x, z))).2).resolve_left h
        have hmap_eq : map n hex.choose hex.choose_spec.choose = map n j w := by
          rw [hex.choose_spec.choose_spec.2, hbot, piK_apply]
          exact coe_cellDiskHom_apply j z
        obtain ⟨hj_eq, hw_eq⟩ := (map_eq_map_iff hex.choose_spec.choose_spec.1 hwlt).mp hmap_eq
        have hx_eq : (nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j (x, z))).1.1.1 = x.1 := by
          rw [hbot]
          rfl
        have hpair : ∀ (j' : RealCell (OpenNerve U hU) n) (hj : j' = j)
            (x' : FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j').1.1)
            (z' : TopCat.disk.{u} n),
            x'.1 = x.1 → z' = z →
            (Sigma.ι (nrBLFam U hU n) j' ≫ s.inr) (x', z') =
              (Sigma.ι (nrBLFam U hU n) j ≫ s.inr) (x, z) := by
          rintro j' rfl x' z' hx' rfl
          obtain rfl : x' = x := Subtype.ext hx'
          rfl
        refine hpair hex.choose hj_eq _ _ hx_eq ?_
        apply (diskHomeomorphClosedBall.{u} n).injective
        rw [Homeomorph.apply_symm_apply]
        exact Subtype.ext hw_eq
    · obtain ⟨z₀, rfl⟩ := (norm_diskHomeomorphClosedBall_eq_one_iff z).1 hweq
      have hbot₀ : nrBotMap U hU n
          (Sigma.ι (nrBLFam U hU n) j (x, TopCat.diskBoundaryInclusion.{u} n z₀)) =
          nrCellDiskMap U hU n j (x, TopCat.diskBoundaryInclusion.{u} n z₀) := by
        simp [nrBotMap]
      have htop₀ : nrTopMap U hU n (Sigma.ι (nrTLFam U hU n) j (x, z₀)) =
          nrCellBoundaryMap U hU n j (x, z₀) := by
        simp [nrTopMap]
      have hpt : nrBotMap U hU n
          (Sigma.ι (nrBLFam U hU n) j (x, TopCat.diskBoundaryInclusion.{u} n z₀)) =
          nrInclMap U hU n (nrTopMap U hU n (Sigma.ι (nrTLFam U hU n) j (x, z₀))) := by
        rw [hbot₀, htop₀]
        simp only [nrCellDiskMap, nrCellBoundaryMap, nrInclMap, TopCat.ofHom,
          ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        change ((cellDiskHom j (TopCat.diskBoundaryInclusion.{u} n z₀) :
            RealStage (OpenNerve U hU) (n + 1)) : Realization (OpenNerve U hU)) =
          cellAttachingMap j z₀
        exact (coe_cellDiskHom_apply j (TopCat.diskBoundaryInclusion.{u} n z₀)).trans
          (coe_cellAttachingMap_apply j z₀).symm
      rw [hpt, hdesc_incl]
      have hc := ConcreteCategory.congr_hom (hs s j) (x, z₀)
      simpa [nrTopMap] using hc
  have hdesc_cont (s : PushoutCocone (nrTopMap U hU n) (nrLeftMap U hU n)) :
      Continuous (descFun s) :=
    continuous_of_nrStage_succ U hU n (descFun s)
      (s.inl.hom.continuous.congr fun q ↦ (hdesc_incl s q).symm)
      fun j ↦ (Sigma.ι (nrBLFam U hU n) j ≫ s.inr).hom.continuous.congr
        fun q ↦ (hdesc_bot s j q.1 q.2).symm
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw
    (fun s ↦ TopCat.ofHom ⟨descFun s, hdesc_cont s⟩)
    (fun s ↦ by ext q; exact hdesc_incl s q)
    (fun s ↦ Sigma.hom_ext _ _ fun j ↦ by ext ⟨x, z⟩; exact hdesc_bot s j x z)
    fun s m hm1 hm2 ↦ ?_)
  ext p
  rcases mem_skeletonLT_or_exists_map p.2 with hp | ⟨j, w, hwlt, hwy⟩
  · have hp_eq : p = nrInclMap U hU n ⟨p.1, hp⟩ := rfl
    rw [hp_eq]
    exact (ConcreteCategory.congr_hom hm1 ⟨p.1, hp⟩).trans (hdesc_incl s ⟨p.1, hp⟩).symm
  · let c := realizationCellEquiv (OpenNerve U hU) n j
    change map n j w = p.1.1.2 at hwy
    have hsupp : p.1.1.2.1.support = c.1.1 := by
      have hmem : map n j w ∈ openCell n j := ⟨w, mem_ball_zero_iff.2 hwlt, rfl⟩
      rw [← (realizationCellEquiv (OpenNerve U hU) n).symm_apply_apply j,
        openCell_realizationCellEquiv_symm] at hmem
      have hmem' : map n j w ∈ {x : Realization (OpenNerve U hU) | x.1.support = c.1.1} := by
        simpa only [(realizationCellEquiv (OpenNerve U hU) n).symm_apply_apply] using hmem
      rw [← hwy]
      exact hmem'
    let x_Uc : FaceOpen U c.1.1 :=
      ⟨p.1.1.1, (mem_faceOpen_iff U).mpr fun i hi ↦ p.1.2 i (hsupp ▸ hi)⟩
    let z : TopCat.disk.{u} n :=
      (diskHomeomorphClosedBall.{u} n).symm ⟨w, mem_closedBall_zero_iff.2 hwlt.le⟩
    have hbot : nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j (x_Uc, z)) =
        nrCellDiskMap U hU n j (x_Uc, z) := by
      simp [nrBotMap]
    have hp_eq : p = nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j (x_Uc, z)) := by
      rw [hbot]
      simp only [nrCellDiskMap, ContinuousMap.coe_mk]
      refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
      change p.1.1.2 =
        ((cellDiskHom j z : RealStage (OpenNerve U hU) (n + 1)) : Realization (OpenNerve U hU))
      rw [← hwy, coe_cellDiskHom_apply, Homeomorph.apply_symm_apply]
    rw [hp_eq]
    have hc := ConcreteCategory.congr_hom (Sigma.ι (nrBLFam U hU n) j ≫= hm2) (x_Uc, z)
    exact hc.trans (hdesc_bot s j x_Uc z).symm

private lemma hasHomotopyExtensionProperty_nrStage_succ (n : ℕ) :
    HasHomotopyExtensionProperty
      ((Subtype.val : NrStage U hU (n + 1) → NerveReplacement U hU) ⁻¹' NrStage U hU n) := by
  have heq : ((Subtype.val : NrStage U hU (n + 1) → NerveReplacement U hU) ⁻¹' NrStage U hU n) =
      Set.range (nrInclMap U hU n) := by
    ext ⟨p, hp⟩
    constructor
    · intro h
      exact ⟨⟨p, h⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, h⟩
      cases h
      exact ha
  rw [heq]
  exact (isPushout_nrStage_succ U hU n).flip.hasHomotopyExtensionProperty_range_inr
    (isClosedEmbedding_nrLeftMap U hU n).isEmbedding
    (hasHomotopyExtensionProperty_range_nrLeftMap U hU n)

private def piKStage (n : ℕ) : C(NrStage U hU n, RealStage (OpenNerve U hU) n) where
  toFun p := ⟨p.1.1.2, p.2⟩
  continuous_toFun := ((piK U hU).continuous.comp continuous_subtype_val).subtype_mk _

private lemma piK_stage_homotopyEquiv
    (hgood : ∀ s : Finset ι, s.Nonempty → ((s.inf U : TopologicalSpace.Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : TopologicalSpace.Opens X) : Set X))
    (n : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (NrStage U hU n) (RealStage (OpenNerve U hU) n),
      e.toFun = piKStage U hU n := by
  classical
  induction n with
  | zero =>
    have hempty1 : IsEmpty (NrStage U hU 0) := ⟨fun p ↦ by
      have hp := p.2
      rw [Set.mem_preimage, mem_realStage_iff] at hp
      have hpos : 0 < p.1.1.2.1.support.card :=
        Finset.card_pos.mpr
          ((OpenNerve U hU).isRelLowerSet_faces.prop_of_mem (support_mem (OpenNerve U hU) p.1.1.2))
      exact Nat.not_lt_zero _ (lt_of_lt_of_le hpos hp)⟩
    have hempty2 : IsEmpty (RealStage (OpenNerve U hU) 0) := ⟨fun y ↦ by
      have hy := y.2
      rw [mem_realStage_iff] at hy
      let y' : Realization (OpenNerve U hU) := y.1
      have hpos : 0 < y'.1.support.card :=
        Finset.card_pos.mpr
          ((OpenNerve U hU).isRelLowerSet_faces.prop_of_mem (support_mem (OpenNerve U hU) y'))
      exact Nat.not_lt_zero _ (lt_of_lt_of_le hpos hy)⟩
    let h0 : NrStage U hU 0 ≃ₜ RealStage (OpenNerve U hU) 0 :=
      { toFun := hempty1.elim
        invFun := hempty2.elim
        left_inv := hempty1.elim
        right_inv := hempty2.elim
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    refine ⟨h0.toHomotopyEquiv, DFunLike.ext _ _ fun p ↦ hempty1.elim p⟩
  | succ n ih =>
    let := realizationCWComplex (OpenNerve U hU)
    obtain ⟨en, hen⟩ := ih
    let fn : TopCat.of (NrStage U hU n) ⟶ TopCat.of (RealStage (OpenNerve U hU) n) :=
      TopCat.ofHom (piKStage U hU n)
    let gn : TopCat.of (RealStage (OpenNerve U hU) n) ⟶ TopCat.of (NrStage U hU n) :=
      TopCat.ofHom en.invFun
    have hfg : (fn ≫ gn).hom.Homotopic (ContinuousMap.id _) := by
      simpa [fn, gn, ← hen] using en.left_inv
    have hgf : (gn ≫ fn).hom.Homotopic (ContinuousMap.id _) := by
      simpa [fn, gn, ← hen] using en.right_inv
    let Pmid : TopCat.{u} := pushout (nrTopMap U hU n ≫ fn) (nrLeftMap U hU n)
    have hmid : IsPushout (nrLeftMap U hU n) (nrTopMap U hU n ≫ fn)
        (pushout.inr (nrTopMap U hU n ≫ fn) (nrLeftMap U hU n))
        (pushout.inl (nrTopMap U hU n ≫ fn) (nrLeftMap U hU n)) :=
      (IsPushout.of_hasPushout (nrTopMap U hU n ≫ fn) (nrLeftMap U hU n)).flip
    let botMid := pushout.inr (nrTopMap U hU n ≫ fn) (nrLeftMap U hU n)
    let inclMid := pushout.inl (nrTopMap U hU n ≫ fn) (nrLeftMap U hU n)
    let F₁ : TopCat.of (NrStage U hU (n + 1)) ⟶ Pmid :=
      (isPushout_nrStage_succ U hU n).flip.desc botMid (fn ≫ inclMid) (by
        rw [← Category.assoc]
        exact hmid.w)
    obtain ⟨G₁, _, hFG₁, hGF₁⟩ :=
      (isPushout_nrStage_succ U hU n).flip.exists_homotopic_id_of_homotopic_id hmid
        (isClosedEmbedding_nrLeftMap U hU n).isEmbedding
        (hasHomotopyExtensionProperty_range_nrLeftMap U hU n)
        rfl hfg hgf (F := F₁)
        ((isPushout_nrStage_succ U hU n).flip.inl_desc _ _ _)
        ((isPushout_nrStage_succ U hU n).flip.inr_desc _ _ _)
    let projBLFam : ∀ j : RealCell (OpenNerve U hU) n,
        nrBLFam U hU n j ⟶ TopCat.disk.{u} n := fun _ ↦
      { hom' := ⟨Prod.snd, continuous_snd⟩ }
    let projBL : nrBL U hU n ⟶
        ∐ fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.disk.{u} n :=
      Limits.Sigma.map projBLFam
    have hproj : ∀ j x z, projBL (Sigma.ι (nrBLFam U hU n) j (x, z)) =
        Sigma.ι (fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.disk.{u} n) j z := fun j x z ↦ by
      dsimp only [projBL]
      rw [← ConcreteCategory.comp_apply, Sigma.ι_map]
      rfl
    let inclB : TopCat.of (RealStage (OpenNerve U hU) n) ⟶
        TopCat.of (RealStage (OpenNerve U hU) (n + 1)) :=
      (skeletonFunctor (Set.univ : Set (Realization (OpenNerve U hU)))).map (homOfLE n.le_succ)
    let botB : (∐ fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.disk.{u} n) ⟶
        TopCat.of (RealStage (OpenNerve U hU) (n + 1)) :=
      Sigma.desc (cellDiskHom (C := (Set.univ : Set (Realization (OpenNerve U hU)))) (n := n))
    let topB : (∐ fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.diskBoundary.{u} n) ⟶
        TopCat.of (RealStage (OpenNerve U hU) n) :=
      Sigma.desc (cellAttachingMap (C := (Set.univ : Set (Realization (OpenNerve U hU)))) (n := n))
    let leftBFam : ∀ _ : RealCell (OpenNerve U hU) n,
        TopCat.diskBoundary.{u} n ⟶ TopCat.disk.{u} n := fun _ ↦
      TopCat.diskBoundaryInclusion.{u} n
    let leftB : (∐ fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.diskBoundary.{u} n) ⟶
        (∐ fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.disk.{u} n) :=
      Limits.Sigma.map leftBFam
    have hleftB : ∀ j z, leftB (Sigma.ι (fun _ : RealCell (OpenNerve U hU) n ↦
        TopCat.diskBoundary.{u} n) j z) =
        Sigma.ι (fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.disk.{u} n) j
          (TopCat.diskBoundaryInclusion.{u} n z) := fun j z ↦ by
      dsimp only [leftB]
      rw [← ConcreteCategory.comp_apply, Sigma.ι_map]
      rfl
    have hB_po : IsPushout topB leftB inclB botB :=
      isPushout_skeletonObj (Set.univ : Set (Realization (OpenNerve U hU))) n
    have hF₂_comm : nrLeftMap U hU n ≫ (projBL ≫ botB) = (nrTopMap U hU n ≫ fn) ≫ inclB := by
      refine Sigma.hom_ext _ _ fun j ↦ TopCat.hom_ext (ContinuousMap.ext fun ⟨x, z⟩ ↦ ?_)
      have hcell := ConcreteCategory.congr_hom
        (cellAttachingMap_comp_skeletonFunctor_map
          (C := (Set.univ : Set (Realization (OpenNerve U hU)))) j) z
      have hlhs : (nrLeftMap U hU n ≫ (projBL ≫ botB))
          (Sigma.ι (nrTLFam U hU n) j (x, z)) =
          cellDiskHom (C := (Set.univ : Set (Realization (OpenNerve U hU)))) j
            (TopCat.diskBoundaryInclusion.{u} n z) := by
        rw [ConcreteCategory.comp_apply, nrLeftMap_ι, ConcreteCategory.comp_apply, hproj]
        dsimp only [botB]
        rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]
      have hrhs : ((nrTopMap U hU n ≫ fn) ≫ inclB)
          (Sigma.ι (nrTLFam U hU n) j (x, z)) =
          inclB (cellAttachingMap
            (C := (Set.univ : Set (Realization (OpenNerve U hU)))) j z) := by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, nrTopMap_ι]
        rfl
      rw [ConcreteCategory.comp_apply, hlhs]
      rw [ConcreteCategory.comp_apply, hrhs]
      exact hcell.symm
    let F₂ : Pmid ⟶ TopCat.of (RealStage (OpenNerve U hU) (n + 1)) :=
      hmid.desc (projBL ≫ botB) inclB hF₂_comm
    have hcontract : ∀ j : RealCell (OpenNerve U hU) n,
        ∃ (xc : FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j).1.1)
          (Hc : (ContinuousMap.const
            (FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j).1.1) xc).Homotopy
            (ContinuousMap.id
              (FaceOpen U (realizationCellEquiv (OpenNerve U hU) n j).1.1))), True := fun j ↦ by
      let c := realizationCellEquiv (OpenNerve U hU) n j
      have hmem := (mem_openCoverNerve (X := TopCat.of X) (U := U) (hU := hU)).mp c.1.2
      have : ContractibleSpace (FaceOpen U c.1.1) := hgood c.1.1 hmem.1 hmem.2
      obtain ⟨xc, ⟨Hc⟩⟩ := id_nullhomotopic (FaceOpen U c.1.1)
      exact ⟨xc, Hc.symm, trivial⟩
    choose xc Hc _ using hcontract
    let inclBLFam : ∀ j : RealCell (OpenNerve U hU) n,
        TopCat.disk.{u} n ⟶ nrBLFam U hU n j := fun j ↦
      { hom' := ⟨fun z ↦ (xc j, z), by fun_prop⟩ }
    let inclBL : (∐ fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.disk.{u} n) ⟶
        nrBL U hU n :=
      Limits.Sigma.map inclBLFam
    have hincl : ∀ j z, inclBL (Sigma.ι (fun _ : RealCell (OpenNerve U hU) n ↦
        TopCat.disk.{u} n) j z) = Sigma.ι (nrBLFam U hU n) j (xc j, z) := fun j z ↦ by
      dsimp only [inclBL]
      rw [← ConcreteCategory.comp_apply, Sigma.ι_map]
      rfl
    have hG₂_comm : topB ≫ inclMid = leftB ≫ (inclBL ≫ botMid) := by
      refine Sigma.hom_ext _ _ fun j ↦ TopCat.hom_ext (ContinuousMap.ext fun z ↦ ?_)
      have hw_mid := ConcreteCategory.congr_hom hmid.w
        (Sigma.ι (nrTLFam U hU n) j (xc j, z))
      simp only [ConcreteCategory.comp_apply] at hw_mid
      have hleft_eq : nrLeftMap U hU n (Sigma.ι (nrTLFam U hU n) j (xc j, z)) =
          inclBL (leftB (Sigma.ι (fun _ : RealCell (OpenNerve U hU) n ↦
            TopCat.diskBoundary.{u} n) j z)) := by
        rw [nrLeftMap_ι, hleftB, hincl]
      have htop_eq : fn (nrTopMap U hU n (Sigma.ι (nrTLFam U hU n) j (xc j, z))) =
          topB (Sigma.ι (fun _ : RealCell (OpenNerve U hU) n ↦
            TopCat.diskBoundary.{u} n) j z) := by
        rw [nrTopMap_ι]
        dsimp only [topB]
        rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]
        rfl
      rw [hleft_eq, htop_eq] at hw_mid
      exact hw_mid.symm
    let G₂ : TopCat.of (RealStage (OpenNerve U hU) (n + 1)) ⟶ Pmid :=
      hB_po.desc inclMid (inclBL ≫ botMid) hG₂_comm
    have hGF₂ : G₂ ≫ F₂ = 𝟙 _ := by
      refine hB_po.hom_ext ?_ ?_
      · rw [← Category.assoc, hB_po.inl_desc, hmid.inr_desc, Category.comp_id]
      · have hincl_proj : inclBL ≫ projBL = 𝟙 _ := by
          refine Sigma.hom_ext _ _ fun j ↦ TopCat.hom_ext (ContinuousMap.ext fun z ↦ ?_)
          simp only [ConcreteCategory.comp_apply, hproj, hincl, ConcreteCategory.id_apply]
        rw [← Category.assoc, hB_po.inr_desc, Category.assoc, hmid.inl_desc, ← Category.assoc,
          hincl_proj, Category.id_comp, Category.comp_id]
    have hFG₂ : (F₂ ≫ G₂).hom.Homotopic (ContinuousMap.id Pmid) := by
      refine (hmid.homotopicRel_of_homotopicRel_comp_inl (fun b ↦ ?_) ?_).homotopic
      · have h := ConcreteCategory.congr_hom
          (hmid.inr_desc_assoc (projBL ≫ botB) inclB hF₂_comm G₂) b
        rw [hB_po.inl_desc] at h
        exact h
      · let Kc : ∀ j : RealCell (OpenNerve U hU) n,
            C(unitInterval × nrBLFam U hU n j, Pmid) := fun j ↦
          botMid.hom.comp ((Sigma.ι (nrBLFam U hU n) j).hom.comp
            ⟨fun q ↦ (Hc j (q.1, q.2.1), q.2.2),
              ((Hc j).continuous.comp (continuous_fst.prodMk
                (continuous_fst.comp continuous_snd))).prodMk
                (continuous_snd.comp continuous_snd)⟩)
        let K : C(unitInterval × nrBL U hU n, Pmid) := TopCat.sigmaCylinderDesc Kc
        have hzero : ∀ q : nrBL U hU n, K (0, q) = G₂ (F₂ (botMid q)) := fun q ↦ by
          obtain ⟨j, ⟨x, z⟩, rfl⟩ := TopCat.exists_sigma_ι_eq _ q
          rw [TopCat.sigmaCylinderDesc_ι Kc 0 j (x, z)]
          have h1 := ConcreteCategory.congr_hom
            (hmid.inl_desc_assoc (projBL ≫ botB) inclB hF₂_comm G₂)
            (Sigma.ι (nrBLFam U hU n) j (x, z))
          have h2 := ConcreteCategory.congr_hom
            (Sigma.ι (fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.disk.{u} n) j ≫=
              hB_po.inr_desc inclMid (inclBL ≫ botMid) hG₂_comm) z
          have hpb : botB (projBL (Sigma.ι (nrBLFam U hU n) j (x, z))) =
              botB (Sigma.ι (fun _ : RealCell (OpenNerve U hU) n ↦ TopCat.disk.{u} n) j z) := by
            rw [hproj]
          have hib : botMid (inclBL (Sigma.ι (fun _ : RealCell (OpenNerve U hU) n ↦
              TopCat.disk.{u} n) j z)) = Kc j (0, x, z) := by
            rw [hincl]
            simp [Kc]
          simp only [ConcreteCategory.comp_apply] at h1 h2
          rw [hpb] at h1
          rw [hib] at h2
          exact (h1.trans h2).symm
        refine ⟨{
          toFun := K
          continuous_toFun := K.continuous
          map_zero_left := fun q ↦ hzero q
          map_one_left := fun q ↦ by
            obtain ⟨j, ⟨x, z⟩, rfl⟩ := TopCat.exists_sigma_ι_eq _ q
            change K (1, Sigma.ι (nrBLFam U hU n) j (x, z)) =
              botMid (Sigma.ι (nrBLFam U hU n) j (x, z))
            rw [TopCat.sigmaCylinderDesc_ι Kc 1 j (x, z)]
            simp [Kc]
          prop' := fun t q hq ↦ by
            obtain ⟨q₀, rfl⟩ := hq
            obtain ⟨j, ⟨x, z₀⟩, rfl⟩ := TopCat.exists_sigma_ι_eq _ q₀
            rw [nrLeftMap_ι]
            change K (t, Sigma.ι (nrBLFam U hU n) j
              (x, TopCat.diskBoundaryInclusion.{u} n z₀)) =
              G₂ (F₂ (botMid (Sigma.ι (nrBLFam U hU n) j
                (x, TopCat.diskBoundaryInclusion.{u} n z₀))))
            rw [← hzero, TopCat.sigmaCylinderDesc_ι Kc t j _,
              TopCat.sigmaCylinderDesc_ι Kc 0 j _]
            have htop_eq : (nrTopMap U hU n ≫ fn)
                (Sigma.ι (nrTLFam U hU n) j (Hc j (t, x), z₀)) =
                (nrTopMap U hU n ≫ fn) (Sigma.ι (nrTLFam U hU n) j (Hc j (0, x), z₀)) := by
              rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, nrTopMap_ι, nrTopMap_ι]
              rfl
            have hKc_eq : ∀ s : unitInterval,
                Kc j (s, x, TopCat.diskBoundaryInclusion.{u} n z₀) =
                  inclMid ((nrTopMap U hU n ≫ fn)
                    (Sigma.ι (nrTLFam U hU n) j (Hc j (s, x), z₀))) := fun s ↦ by
              change botMid (Sigma.ι (nrBLFam U hU n) j
                (Hc j (s, x), TopCat.diskBoundaryInclusion.{u} n z₀)) = _
              rw [← nrLeftMap_ι U hU n j (Hc j (s, x), z₀), ← ConcreteCategory.comp_apply, hmid.w,
                ConcreteCategory.comp_apply]
            rw [hKc_eq t, hKc_eq 0, htop_eq] }⟩
    let e₁ : ContinuousMap.HomotopyEquiv (NrStage U hU (n + 1)) Pmid :=
      { toFun := F₁.hom
        invFun := G₁.hom
        left_inv := hFG₁
        right_inv := hGF₁ }
    let e₂ : ContinuousMap.HomotopyEquiv Pmid (RealStage (OpenNerve U hU) (n + 1)) :=
      { toFun := F₂.hom
        invFun := G₂.hom
        left_inv := hFG₂
        right_inv := by rw [← TopCat.hom_comp, hGF₂]; exact ContinuousMap.Homotopic.refl _ }
    refine ⟨e₁.trans e₂, ContinuousMap.ext fun p ↦ ?_⟩
    rcases mem_skeletonLT_or_exists_map p.2 with hp | ⟨j, w, hwlt, hwy⟩
    · have hp_eq : p = nrInclMap U hU n ⟨p.1, hp⟩ := rfl
      have hF₁_inr : nrInclMap U hU n ≫ F₁ = fn ≫ inclMid :=
        (isPushout_nrStage_succ U hU n).flip.inr_desc _ _ _
      have hF₂_inr : inclMid ≫ F₂ = inclB := hmid.inr_desc _ _ _
      have h12_inr : nrInclMap U hU n ≫ (F₁ ≫ F₂) = (fn ≫ inclB) := by
        rw [← Category.assoc, hF₁_inr, Category.assoc, hF₂_inr]
      change (F₁ ≫ F₂) p = piKStage U hU (n + 1) p
      rw [hp_eq, ← ConcreteCategory.comp_apply, ConcreteCategory.congr_hom h12_inr ⟨p.1, hp⟩]
      rfl
    · let c := realizationCellEquiv (OpenNerve U hU) n j
      change map n j w = p.1.1.2 at hwy
      have hsupp : p.1.1.2.1.support = c.1.1 := by
        have hmem : map n j w ∈ openCell n j := ⟨w, mem_ball_zero_iff.2 hwlt, rfl⟩
        rw [← (realizationCellEquiv (OpenNerve U hU) n).symm_apply_apply j,
          openCell_realizationCellEquiv_symm] at hmem
        have hmem' : map n j w ∈ {x : Realization (OpenNerve U hU) | x.1.support = c.1.1} := by
          simpa only [(realizationCellEquiv (OpenNerve U hU) n).symm_apply_apply] using hmem
        rw [← hwy]
        exact hmem'
      let x_Uc : FaceOpen U c.1.1 :=
        ⟨p.1.1.1, (mem_faceOpen_iff U).mpr fun i hi ↦ p.1.2 i (hsupp ▸ hi)⟩
      let z : TopCat.disk.{u} n :=
        (diskHomeomorphClosedBall.{u} n).symm ⟨w, mem_closedBall_zero_iff.2 hwlt.le⟩
      have hp_eq : p = nrBotMap U hU n (Sigma.ι (nrBLFam U hU n) j (x_Uc, z)) := by
        rw [nrBotMap_ι]
        apply Subtype.ext
        apply Subtype.ext
        change p.1.1 = (x_Uc.1, (cellDiskHom j z).1)
        apply Prod.ext
        · rfl
        · rw [← hwy]
          change (map n j w : Realization (OpenNerve U hU)) = cellDiskHom j z
          rw [coe_cellDiskHom_apply, Homeomorph.apply_symm_apply]
      have hF₁_inl : nrBotMap U hU n ≫ F₁ = botMid :=
        (isPushout_nrStage_succ U hU n).flip.inl_desc _ _ _
      have hF₂_inl : botMid ≫ F₂ = projBL ≫ botB := hmid.inl_desc _ _ _
      have h12_inl : nrBotMap U hU n ≫ (F₁ ≫ F₂) = projBL ≫ botB := by
        rw [← Category.assoc, hF₁_inl, hF₂_inl]
      have h3 : (projBL ≫ botB) (Sigma.ι (nrBLFam U hU n) j (x_Uc, z)) =
          cellDiskHom (C := (Set.univ : Set (Realization (OpenNerve U hU)))) j z := by
        rw [ConcreteCategory.comp_apply, hproj]
        dsimp only [botB]
        rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]
      change (F₁ ≫ F₂) p = piKStage U hU (n + 1) p
      rw [hp_eq, ← ConcreteCategory.comp_apply, ConcreteCategory.congr_hom h12_inl _,
        h3, nrBotMap_ι]
      rfl

private lemma piK_homotopyEquiv
    (hgood : ∀ s : Finset ι, s.Nonempty → ((s.inf U : TopologicalSpace.Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : TopologicalSpace.Opens X) : Set X)) :
    ∃ e : ContinuousMap.HomotopyEquiv (NerveReplacement U hU) (Realization (OpenNerve U hU)),
      e.toFun = piK U hU := by
  let := realizationCWComplex (OpenNerve U hU)
  choose e he using piK_stage_homotopyEquiv U hU hgood
  obtain ⟨h, hh, _⟩ := TauCeti.exists_homotopyEquiv_of_isCoherentWith
    (B := RealStage (OpenNerve U hU))
    (monotone_nrStage U hU)
    (fun _ _ hmn ↦ skeletonLT_mono (by exact_mod_cast hmn))
    (iUnion_nrStage U hU)
    (iUnion_skeletonLT_eq_complex (C := (Set.univ : Set (Realization (OpenNerve U hU)))))
    (isCoherentWith_nrStage U hU)
    (isCoherentWith_realStage (OpenNerve U hU))
    (hasHomotopyExtensionProperty_nrStage_succ U hU)
    (TauCeti.hasHomotopyExtensionProperty_skeletonLT_succ
      (C := (Set.univ : Set (Realization (OpenNerve U hU)))))
    (piK U hU) e fun n a ↦ by
      have ha := congrArg Subtype.val (DFunLike.congr_fun (he n) a)
      exact ha
  exact ⟨h, DFunLike.coe_injective hh⟩

end SkeletalPushout

section ParacompactTheorems

private def realizationHomotopyEquivOfEq {ι : Type u} {K₁ K₂ : AbstractSimplicialComplex ι}
    (h : K₁ = K₂) : ContinuousMap.HomotopyEquiv (Realization K₁) (Realization K₂) :=
  h ▸ ContinuousMap.HomotopyEquiv.refl _

/-- **The General Paracompact Hausdorff Homotopy Nerve Theorem.** For any open cover
`U : ι → TopologicalSpace.Opens X` of a paracompact Hausdorff space `X` by nonempty open sets
whose nonempty finite intersections `s.inf U` are contractible, `openCoverNerveHomotopyEquiv`
constructs an explicit homotopy equivalence `Realization (openCoverNerve U hU) ≃ₕ X`. -/
def openCoverNerveHomotopyEquiv {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {ι : Type u} (U : ι → TopologicalSpace.Opens X)
    (hU : ∀ i, ((U i : TopologicalSpace.Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty →
      ((s.inf U : TopologicalSpace.Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : TopologicalSpace.Opens X) : Set X)) :
    ContinuousMap.HomotopyEquiv (Realization (openCoverNerve (X := TopCat.of X) U hU)) X := by
  let : LinearOrder ι := canonicalLinearOrder ι
  let := instTopologicalSpaceNerveReplacement U hU
  let eK := (piK_homotopyEquiv U hU hgood).choose
  let eX := (piX_homotopyEquiv U hU hcover).choose
  exact eK.symm.trans eX

/-- **Order-free union wrapper for the Paracompact Homotopy Nerve Theorem.** For any family
`U : ι → Set Z` of nonempty open subsets of a Hausdorff space `Z` such that `↥(⋃ i, U i)` is
paracompact and every nonempty finite intersection `⋂ i ∈ s, U i` is contractible,
`Realization (nerve U hU)` is homotopy equivalent to `↥(⋃ i, U i)`. -/
def nerveUnionHomotopyEquiv {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {ι : Type u} (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    [ParacompactSpace ↥(⋃ i, U i)]
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    ContinuousMap.HomotopyEquiv (Realization (nerve U hU)) ↥(⋃ i, U i) := by
  let V : ι → TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i)) := fun i ↦
    ⟨Subtype.val ⁻¹' U i, (hopen i).preimage continuous_subtype_val⟩
  have hV : ∀ i, ((V i : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
      Set ↥(⋃ i, U i)).Nonempty := fun i ↦ by
    obtain ⟨z, hz⟩ := hU i
    exact ⟨⟨z, Set.mem_iUnion.mpr ⟨i, hz⟩⟩, hz⟩
  have hcover : ⋃ i, (V i : Set ↥(⋃ i, U i)) = Set.univ := by
    ext ⟨z, hz⟩
    simp only [Set.mem_iUnion, TopologicalSpace.Opens.coe_mk, Set.mem_preimage, Set.mem_univ,
      iff_true, V]
    exact Set.mem_iUnion.mp hz
  have hV_inf (s : Finset ι) (z : ↥(⋃ i, U i)) :
      z ∈ ((s.inf V : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
        Set ↥(⋃ i, U i)) ↔ z.1 ∈ ⋂ i ∈ s, U i := by
    rw [TopologicalSpace.Opens.coe_finset_inf]
    simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, TopologicalSpace.Opens.coe_mk,
      Function.comp_apply, Set.mem_iInter, Set.mem_preimage, V]
  have hnerve : nerve U hU = openCoverNerve (X := TopCat.of ↥(⋃ i, U i)) V hV := by
    ext σ
    change σ ∈ nerve U hU ↔ σ ∈ openCoverNerve (X := TopCat.of ↥(⋃ i, U i)) V hV
    rw [mem_nerve_iff, mem_openCoverNerve]
    refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      obtain ⟨i₀, hi₀⟩ := hne
      exact ⟨⟨z, Set.mem_iUnion.mpr ⟨i₀, Set.mem_iInter₂.mp hz i₀ hi₀⟩⟩,
        (hV_inf σ _).mpr hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z.1, (hV_inf σ z).mp hz⟩
  have hgoodV : ∀ s : Finset ι, s.Nonempty →
      ((s.inf V : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
        Set ↥(⋃ i, U i)).Nonempty →
      ContractibleSpace ↥((s.inf V : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
        Set ↥(⋃ i, U i)) := by
    intro s hs ⟨z, hz⟩
    have : ContractibleSpace ↥(⋂ i ∈ s, U i) := hgood s hs ⟨z.1, (hV_inf s z).mp hz⟩
    obtain ⟨i₀, hi₀⟩ := hs
    let e : ↥((s.inf V : TopologicalSpace.Opens (TopCat.of ↥(⋃ i, U i))) :
        Set ↥(⋃ i, U i)) ≃ₜ ↥(⋂ i ∈ s, U i) :=
      { toFun := fun q ↦ ⟨q.1.1, (hV_inf s q.1).mp q.2⟩
        invFun := fun q ↦
          ⟨⟨q.1, Set.mem_iUnion.mpr ⟨i₀, Set.mem_iInter₂.mp q.2 i₀ hi₀⟩⟩,
            (hV_inf s _).mpr q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
    exact e.contractibleSpace_iff.mpr this
  exact (realizationHomotopyEquivOfEq hnerve).trans
    (openCoverNerveHomotopyEquiv V hV hcover hgoodV)

/-- **Whole-space wrapper for the Paracompact Homotopy Nerve Theorem.** When `⋃ i, U i = Set.univ`
in a paracompact Hausdorff space `Z`, `Realization (nerve U hU)` is homotopy equivalent to `Z`. -/
def nerveHomotopyEquivOfIUnionEqUniv {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] {ι : Type u} (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i))
    (hU : ∀ i, (U i).Nonempty) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    ContinuousMap.HomotopyEquiv (Realization (nerve U hU)) Z := by
  let hUniv : ↥(⋃ i, U i) ≃ₜ Z :=
    (Homeomorph.setCongr hcover).trans (Homeomorph.Set.univ Z)
  have : ParacompactSpace ↥(⋃ i, U i) := hUniv.isClosedEmbedding.paracompactSpace
  exact (nerveUnionHomotopyEquiv U hopen hU hgood).trans hUniv.toHomotopyEquiv

@[simp]
theorem openCoverNerveHomotopyEquiv_symm_symm {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {ι : Type u} (U : ι → TopologicalSpace.Opens X)
    (hU : ∀ i, ((U i : TopologicalSpace.Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty →
      ((s.inf U : TopologicalSpace.Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : TopologicalSpace.Opens X) : Set X)) :
    (openCoverNerveHomotopyEquiv U hU hcover hgood).symm.symm =
      openCoverNerveHomotopyEquiv U hU hcover hgood := rfl

@[simp]
theorem nerveUnionHomotopyEquiv_symm_symm {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {ι : Type u} (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    [ParacompactSpace ↥(⋃ i, U i)]
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    (nerveUnionHomotopyEquiv U hopen hU hgood).symm.symm =
      nerveUnionHomotopyEquiv U hopen hU hgood := rfl

@[simp]
theorem nerveHomotopyEquivOfIUnionEqUniv_apply {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] {ι : Type u} (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i))
    (hU : ∀ i, (U i).Nonempty) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (y : Realization (nerve U hU)) :
    let : ParacompactSpace ↥(⋃ i, U i) :=
      ((Homeomorph.setCongr hcover).trans
        (Homeomorph.Set.univ Z)).isClosedEmbedding.paracompactSpace
    nerveHomotopyEquivOfIUnionEqUniv U hopen hU hcover hgood y =
      (nerveUnionHomotopyEquiv U hopen hU hgood y).1 := by
  simp [nerveHomotopyEquivOfIUnionEqUniv]

end ParacompactTheorems

/-! ### 5. Concrete Positive and Negative Domain Witnesses -/

section Witnesses

/-- **Positive domain witness (1D open convex cover & functoriality).** Two overlapping open
intervals `(-2, 1)` and `(-1, 2)` in `ℝ` form a nonempty open convex cover whose nerve has the edge
`{0, 1}`, yielding an explicit homotopy equivalence `↥(⋃ i, U i) ≃ₕ Realization (nerve U hU)`
and homotopy-commutative inclusion into `(-3, 1) ∪ (-1, 3)`. -/
theorem real_openConvex_twoIntervals_witness :
    let U : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Ioo (-2) 1 else Set.Ioo (-1) 2
    let W : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Ioo (-3) 1 else Set.Ioo (-1) 3
    ∃ (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i)) (_hU_conv : ∀ i, Convex ℝ (U i))
      (hW : ∀ i, (W i).Nonempty) (hW_open : ∀ i, IsOpen (W i)) (_hW_conv : ∀ i, Convex ℝ (W i))
      (hUW : ∀ i, U i ⊆ W i),
      ({0, 1} : Finset (Fin 2)) ∈ nerve U hU ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥(⋃ i, U i) (Realization (nerve U hU))) ∧
      ((nerveInclusion hU hW hUW).realizationMap.comp
          (PaperLib.AbstractSimplicialComplex.nerveOpenConvexMap U hU hU_open)).Homotopic
        ((PaperLib.AbstractSimplicialComplex.nerveOpenConvexMap W hW hW_open).comp
          (ContinuousMap.inclusion (Set.iUnion_mono hUW))) := by
  intro U W
  have hU : ∀ i, (U i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨0, by norm_num [U]⟩
    · exact ⟨0, by norm_num [U]⟩
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ by
    fin_cases i <;> exact isOpen_Ioo
  have hU_conv : ∀ i, Convex ℝ (U i) := fun i ↦ by
    fin_cases i <;> exact convex_Ioo _ _
  have hW : ∀ i, (W i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨0, by norm_num [W]⟩
    · exact ⟨0, by norm_num [W]⟩
  have hW_open : ∀ i, IsOpen (W i) := fun i ↦ by
    fin_cases i <;> exact isOpen_Ioo
  have hW_conv : ∀ i, Convex ℝ (W i) := fun i ↦ by
    fin_cases i <;> exact convex_Ioo _ _
  have hUW : ∀ i, U i ⊆ W i := fun i x hx ↦ by
    fin_cases i <;> simp only [U, W] at hx ⊢
    · exact ⟨by linarith [hx.1], hx.2⟩
    · exact ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨hU, hU_open, hU_conv, hW, hW_open, hW_conv, hUW, ?_, ?_, ?_⟩
  · refine (mem_nerve_iff (U := U) (hU := hU)).mpr ⟨⟨0, by simp⟩, 0, ?_⟩
    simp [U]
  · exact ⟨PaperLib.AbstractSimplicialComplex.nerveOpenConvexHomotopyEquiv U hU hU_open hU_conv⟩
  · exact PaperLib.AbstractSimplicialComplex.nerve_openConvex_functorial
      hU hU_open hU_conv hW hW_open hW_conv hUW

/-- **Positive domain witness (2D three-ball nerve of `S¹` homotopy type).** Three open balls of
radius `6 / 5` in `EuclideanSpace ℝ (Fin 2)` centered at `(0, 0)`, `(2, 0)`, and `(1, 2)` have all
three pairwise intersections nonempty, an empty triple intersection, and contractible finite
intersections, so both the open convex nerve theorem and the paracompact union nerve theorem
yield `Realization (nerve B hB) ≃ₕ ↥(⋃ i, B i)`. -/
theorem euclideanFinTwo_threeOpenBalls_witness :
    let c : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then !₂[0, 0] else if i = 1 then !₂[2, 0] else !₂[1, 2]
    let B : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ Metric.ball (c i) (6 / 5)
    ∃ (_hopen : ∀ i, IsOpen (B i)) (hB : ∀ i, (B i).Nonempty),
      ({0, 1} : Finset (Fin 3)) ∈ nerve B hB ∧
      ({0, 2} : Finset (Fin 3)) ∈ nerve B hB ∧
      ({1, 2} : Finset (Fin 3)) ∈ nerve B hB ∧
      ({0, 1, 2} : Finset (Fin 3)) ∉ nerve B hB ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Realization (nerve B hB)) ↥(⋃ i, B i)) := by
  intro c B
  have hopen : ∀ i, IsOpen (B i) := fun _ ↦ Metric.isOpen_ball
  have hconv : ∀ i, Convex ℝ (B i) := fun _ ↦ convex_ball _ _
  have hB : ∀ i, (B i).Nonempty := fun i ↦ ⟨c i, Metric.mem_ball_self (by norm_num)⟩
  have hdist_lt (p q : EuclideanSpace ℝ (Fin 2))
      (hpq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < (6 / 5 : ℝ) ^ 2) :
      p ∈ Metric.ball q (6 / 5) := by
    rw [Metric.mem_ball]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simpa [Real.dist_eq, sq_abs] using hpq
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ nerve B hB := by
    refine (mem_nerve_iff (U := B) (hU := hB)).mpr ⟨⟨0, by simp⟩, !₂[1, 0], ?_⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, B, c]
    exact ⟨hdist_lt _ _ (by norm_num), hdist_lt _ _ (by norm_num)⟩
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ nerve B hB := by
    refine (mem_nerve_iff (U := B) (hU := hB)).mpr ⟨⟨0, by simp⟩, !₂[1 / 2, 1], ?_⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, B, c]
    exact ⟨hdist_lt _ _ (by norm_num), hdist_lt _ _ (by norm_num)⟩
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ nerve B hB := by
    refine (mem_nerve_iff (U := B) (hU := hB)).mpr ⟨⟨1, by simp⟩, !₂[3 / 2, 1], ?_⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, B, c]
    exact ⟨hdist_lt _ _ (by norm_num), hdist_lt _ _ (by norm_num)⟩
  have h012 : ({0, 1, 2} : Finset (Fin 3)) ∉ nerve B hB := by
    rw [mem_nerve_iff]
    rintro ⟨_, p, hp⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, B, c] at hp
    obtain ⟨hp0, hp1, hp2⟩ := hp
    have hp0' : dist p !₂[0, 0] ^ 2 < (6 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (Metric.mem_ball.mp hp0) dist_nonneg (by norm_num : 2 ≠ 0)
    have hp1' : dist p !₂[2, 0] ^ 2 < (6 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (Metric.mem_ball.mp hp1) dist_nonneg (by norm_num : 2 ≠ 0)
    have hp2' : dist p !₂[1, 2] ^ 2 < (6 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (Metric.mem_ball.mp hp2) dist_nonneg (by norm_num : 2 ≠ 0)
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hp0' hp1' hp2'
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.dist_eq, sq_abs] at hp0' hp1' hp2'
    have hy : (p 1) ^ 2 < 11 / 25 := by nlinarith [sq_nonneg (p 0 - 1)]
    have hy2 : (p 1 - 2) ^ 2 > 36 / 25 := by nlinarith [sq_nonneg (p 1 + 4 / 5)]
    linarith [sq_nonneg (p 0 - 1)]
  have hgood : ∀ s : Finset (Fin 3), s.Nonempty → (⋂ i ∈ s, B i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, B i) := by
    intro s _ ⟨p, hp⟩
    exact (convex_iInter₂ fun i _ ↦ hconv i).contractibleSpace ⟨p, hp⟩
  exact ⟨hopen, hB, h01, h02, h12, h012, ⟨nerveUnionHomotopyEquiv B hopen hB hgood⟩⟩

/-- **Negative domain witness (non-good cover of `Circle`).** Covering `Circle` by the two
contractible open arcs `Circle \ {1}` and `Circle \ {-1}` gives a contractible `1`-simplex nerve
whose intersection `{z : Circle | z ≠ 1 ∧ z ≠ -1}` is disconnected (hence not contractible), and
`Realization (openCoverNerve U hU)` is not homotopy equivalent to `Circle`. -/
theorem circle_twoOpenArcs_not_good_witness :
    let U : Fin 2 → TopologicalSpace.Opens Circle := fun i ↦
      if i = 0 then ⟨{z : Circle | z ≠ 1}, isOpen_ne⟩
      else ⟨{z : Circle | z ≠ -1}, isOpen_ne⟩
    ∃ (hU : ∀ i, ((U i : TopologicalSpace.Opens Circle) : Set Circle).Nonempty),
      (⋃ i, (U i : Set Circle) = Set.univ) ∧
      (∀ i, ContractibleSpace ↥((U i : TopologicalSpace.Opens Circle) : Set Circle)) ∧
      ¬ ContractibleSpace
        ↥((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle) ∧
      IsEmpty (ContinuousMap.HomotopyEquiv
        (Realization (openCoverNerve (X := TopCat.of Circle) U hU)) Circle) := by
  intro U
  have hU : ∀ i, ((U i : TopologicalSpace.Opens Circle) : Set Circle).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨-1, Circle.neg_ne_self 1⟩
    · exact ⟨1, (Circle.neg_ne_self 1).symm⟩
  have hcover : (⋃ i, (U i : Set Circle)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ?_
    by_cases hz : z = 1
    · exact ⟨1, by simp [U, hz, (Circle.neg_ne_self 1).symm]⟩
    · exact ⟨0, by simp [U, hz]⟩
  have hcontract_each :
      ∀ i, ContractibleSpace ↥((U i : TopologicalSpace.Opens Circle) : Set Circle) := by
    intro i
    fin_cases i
    · let e : ↥((U 0 : TopologicalSpace.Opens Circle) : Set Circle) ≃ₜ
          {z : Circle | z ≠ -1} :=
        { toFun := fun z ↦ ⟨-z.1, fun h ↦ z.2 (by simpa using congrArg Neg.neg h)⟩
          invFun := fun z ↦ ⟨-z.1, fun h ↦ z.2 (by simpa using congrArg Neg.neg h)⟩
          left_inv := fun z ↦ Subtype.ext (neg_neg z.1)
          right_inv := fun z ↦ Subtype.ext (neg_neg z.1)
          continuous_toFun :=
            (continuous_neg.comp continuous_subtype_val).subtype_mk _
          continuous_invFun :=
            (continuous_neg.comp continuous_subtype_val).subtype_mk _ }
      have h1 : ContractibleSpace {z : Circle | z ≠ -1} :=
        (contractible_iff_id_nullhomotopic {z : Circle | z ≠ -1}).mpr
          ⟨⟨1, (Circle.neg_ne_self 1).symm⟩, ⟨TauCeti.circleChordHomotopy.toHomotopy⟩⟩
      exact e.contractibleSpace_iff.mpr h1
    · exact (contractible_iff_id_nullhomotopic
          ↥((U 1 : TopologicalSpace.Opens Circle) : Set Circle)).mpr
        ⟨⟨1, (Circle.neg_ne_self 1).symm⟩, ⟨TauCeti.circleChordHomotopy.toHomotopy⟩⟩
  have hnot_contract_inter :
      ¬ ContractibleSpace
        ↥((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle) := by
    intro hc
    have hpre : PreconnectedSpace
        ↥((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle) :=
      inferInstance
    let S := ↥((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle)
    let Vpos : Set S := {z : S | 0 < (z.1 : ℂ).im}
    let Vneg : Set S := {z : S | (z.1 : ℂ).im < 0}
    have hVpos_open : IsOpen Vpos :=
      isOpen_Ioi.preimage (Complex.continuous_im.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hVneg_open : IsOpen Vneg :=
      isOpen_Iio.preimage (Complex.continuous_im.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hsub : (Set.univ : Set S) ⊆ Vpos ∪ Vneg := by
      rintro ⟨z, hz⟩ -
      change z ∈ ((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) : Set Circle)
        at hz
      rw [TopologicalSpace.Opens.coe_finset_inf] at hz
      simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq, U] at hz
      obtain ⟨hz1, hzn1⟩ := hz
      change z ≠ 1 at hz1
      change z ≠ -1 at hzn1
      have him0 : (z : ℂ).im ≠ 0 := by
        intro him
        have hre : (z : ℂ).re ^ 2 = 1 := by
          have hn := Circle.normSq_coe z
          rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hn
          exact hn
        rcases sq_eq_one_iff.mp hre with hre1 | hre1
        · exact hz1 (Circle.ext (Complex.ext (by simpa using hre1) (by simpa using him)))
        · exact hzn1 (Circle.ext (Complex.ext (by simpa using hre1) (by simpa using him)))
      rcases lt_or_gt_of_ne him0 with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    have hne1 : (Set.univ ∩ Vpos).Nonempty := by
      let zi : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
      have hzi : zi ∈ ((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) :
          Set Circle) := by
        rw [TopologicalSpace.Opens.coe_finset_inf]
        simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq, U]
        exact ⟨fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h,
          fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h⟩
      exact ⟨⟨zi, hzi⟩, Set.mem_univ _, by simp [Vpos, zi]⟩
    have hne2 : (Set.univ ∩ Vneg).Nonempty := by
      let zni : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
      have hzni : zni ∈ ((({0, 1} : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) :
          Set Circle) := by
        rw [TopologicalSpace.Opens.coe_finset_inf]
        simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_insert,
          Finset.mem_singleton, forall_eq_or_imp, forall_eq, U]
        exact ⟨fun h ↦ by simpa [zni] using congrArg (fun w : Circle ↦ (w : ℂ).im) h,
          fun h ↦ by simpa [zni] using congrArg (fun w : Circle ↦ (w : ℂ).im) h⟩
      exact ⟨⟨zni, hzni⟩, Set.mem_univ _, by simp [Vneg, zni]⟩
    obtain ⟨z, _, hz1, hz2⟩ :=
      hpre.isPreconnected_univ Vpos Vneg hVpos_open hVneg_open hsub hne1 hne2
    change 0 < (z.1 : ℂ).im at hz1
    change (z.1 : ℂ).im < 0 at hz2
    exact lt_asymm hz1 hz2
  have hnot_homotopyEquiv :
      IsEmpty (ContinuousMap.HomotopyEquiv
        (Realization (openCoverNerve (X := TopCat.of Circle) U hU)) Circle) := by
    refine ⟨fun e ↦ ?_⟩
    let K := openCoverNerve (X := TopCat.of Circle) U hU
    have hK_univ : (Finset.univ : Finset (Fin 2)) ∈ K := by
      let zi : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
      have hzi : zi ∈ (((Finset.univ : Finset (Fin 2)).inf U : TopologicalSpace.Opens Circle) :
          Set Circle) := by
        rw [TopologicalSpace.Opens.coe_finset_inf]
        simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_univ,
          forall_true_left]
        intro i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, U, zi]
          exact fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h
        · simp only [Fin.mk_one, Fin.isValue, U, zi]
          exact fun h ↦ by simpa [zi] using congrArg (fun w : Circle ↦ (w : ℂ).im) h
      exact (mem_openCoverNerve (X := TopCat.of Circle) (U := U) (hU := hU)).mpr
        ⟨⟨0, Finset.mem_univ 0⟩, ⟨zi, hzi⟩⟩
    have hfin : K.faces.Finite := Set.toFinite K.faces
    let v₀ := vertex K (0 : Fin 2)
    let H_K : (ContinuousMap.id (Realization K)).Homotopy
        (ContinuousMap.const (Realization K) v₀) :=
      { toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • v₀.1,
          PaperLib.AbstractSimplicialComplex.lineMap_realization_mem_of_subset K hK_univ
            (Finset.subset_univ _) (Finset.subset_univ _) p.1⟩
        continuous_toFun := PaperLib.AbstractSimplicialComplex.continuous_lineMap_realization hfin
          (ContinuousMap.id (Realization K)) (ContinuousMap.const (Realization K) v₀)
          continuous_id continuous_const _
        map_zero_left := fun _ ↦ Subtype.ext (by simp)
        map_one_left := fun _ ↦ Subtype.ext (by simp) }
    have hK_contract : ContractibleSpace (Realization K) :=
      (contractible_iff_id_nullhomotopic (Realization K)).mpr ⟨v₀, ⟨H_K⟩⟩
    have hC_contract : ContractibleSpace Circle := e.symm.contractibleSpace
    obtain ⟨c₀, ⟨H_C⟩⟩ := id_nullhomotopic Circle
    let F : C(unitInterval × unitInterval, Circle) :=
      H_C.toContinuousMap.comp
        ((ContinuousMap.id unitInterval).prodMap Circle.expLoop.toContinuousMap)
    have hdeg := Circle.degree_eq_of_homotopy Circle.expLoop (Path.refl c₀) F
      (fun t ↦ H_C.apply_zero (Circle.expLoop t))
      (fun t ↦ H_C.apply_one (Circle.expLoop t))
      (fun s ↦ by simp [F])
    rw [Circle.degree_expLoop, Circle.degree_refl] at hdeg
    exact one_ne_zero hdeg
  exact ⟨hU, hcover, hcontract_each, hnot_contract_inter, hnot_homotopyEquiv⟩

end Witnesses

end AbstractSimplicialComplex
