module

public import PaperLib.AlgebraicTopology.Cellular.CubicalSet.Homology

import PaperLib.Combinatorics.CubicalComplex.ChainComplex.Acyclicity
import Mathlib.Tactic.FinCases

/-!
# Acyclicity of Elementary Cubes, Cubical Mayer–Vietoris, and Star-Shaped Cubical Sets

This module establishes the three core acyclicity theorems for Euclidean cubical sets
`X : Set (EuclideanSpace ℝ ι)` (following Kaczyński–Mischaikow–Mrozek, *Computational Homology*):

1. **Acyclicity of elementary cubes**: via the face isomorphism `PaperLib.ElementaryCube.subface`
   / `PaperLib.ElementaryCube.toSubcubeBelow` into `CubicalComplex.cube Q.topSubcube _`, every
   elementary cube `Q` is homologically acyclic over any associative unital ring `R`
   (`PaperLib.isHomologicallyAcyclic_elementaryCube`) and cubically acyclic over `ℤ`
   (`PaperLib.isCubicalAcyclic_elementaryCube`).
2. **Cubical Mayer–Vietoris theorem**: using the union-splitting property
   `PaperLib.IsCubicalSet.subset_union_iff`, the inclusion sequence
   `0 → C_k(X ∩ Y; R) → C_k(X; R) × C_k(Y; R) → C_k(X ∪ Y; R) → 0` is exact in every degree `k`,
   yielding `PaperLib.IsCubicalSet.isHomologicallyAcyclic_union_of_inter` and
   `PaperLib.IsCubicalSet.isCubicalAcyclic_union_of_inter`.
3. **Star-shaped cubical sets**: `PaperLib.IsStarShapedAt`, `PaperLib.IsStarShaped`, and their
   acyclicity (`PaperLib.IsStarShapedAt.isHomologicallyAcyclic`,
   `PaperLib.IsStarShaped.isHomologicallyAcyclic`, `PaperLib.IsStarShaped.isCubicalAcyclic`),
   proved by induction on the cube count via cube intersection and Mayer–Vietoris, together with
   concrete `Fin 2` witnesses.

## Main definitions

* `PaperLib.CubicalSet.cubeCellEquiv`, `PaperLib.CubicalSet.cubeChainEquiv`.
* `PaperLib.IsStarShapedAt`, `PaperLib.IsStarShaped`.

## Main results

* `PaperLib.CubicalSet.augmentation_comp_cubeChainEquiv`,
  `PaperLib.CubicalSet.cubicalBoundary_comp_cubeChainEquiv`,
  `PaperLib.isHomologicallyAcyclic_elementaryCube`, `PaperLib.isCubicalAcyclic_elementaryCube`.
* `PaperLib.IsCubicalSet.isHomologicallyAcyclic_union_of_inter`,
  `PaperLib.IsCubicalSet.isCubicalAcyclic_union_of_inter`.
* `PaperLib.isStarShapedAt_def`, `PaperLib.isStarShaped_def`,
  `PaperLib.IsStarShapedAt.isCubicalSet`, `PaperLib.IsStarShaped.isCubicalSet`,
  `PaperLib.isStarShapedAt_biUnion`, `PaperLib.isStarShapedAt_elementaryCube`,
  `PaperLib.IsStarShapedAt.isHomologicallyAcyclic`,
  `PaperLib.IsStarShaped.isHomologicallyAcyclic`,
  `PaperLib.IsStarShapedAt.isCubicalAcyclic`, `PaperLib.IsStarShaped.isCubicalAcyclic`.
* `PaperLib.not_isCubicalAcyclic_empty`, `PaperLib.exists_isStarShaped_nontrivial_fin_two`.

## References

* Tomasz Kaczyński, Konstantin Mischaikow, and Marian Mrozek, *Computational Homology*,
  Applied Mathematical Sciences, vol. 157, Springer, 2004, doi:10.1007/b97315.
* William S. Massey, *Singular Homology Theory*, Graduate Texts in Mathematics, vol. 70,
  Springer, 1980, doi:10.1007/978-1-4684-9231-6.
-/

public section

namespace PaperLib

open Set

universe u v

namespace CubicalSet

section SingleCube

variable {ι : Type u} [Fintype ι]

/-- For `c ≤ Q.topSubcube`, `(Q.subface c).freeFinset` coincides with `hc_fin.freeFinset`. -/
theorem freeFinset_subface_eq (Q : ElementaryCube ι) {c : Subcube ι}
    (hc : c ≤ Q.topSubcube) (hc_fin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c) :
    (Q.subface c).freeFinset = hc_fin.freeFinset := by
  ext j
  rw [ElementaryCube.mem_freeFinset_iff, Subcube.mem_freeFinset_iff, ElementaryCube.subface_apply]
  by_cases hnd : (Q j).isNondegen = true
  · simp only [hnd, ↓reduceIte]
    cases hcj : c j
    · simp [hnd]
    · rename_i b; cases b <;> simp
  · have hndf : (Q j).isNondegen = false := Bool.eq_false_iff.mpr hnd
    have htop : Q.topSubcube j = some false := by simp [hndf]
    have hcj : c j = some false := hc j false htop
    simp [hndf, hcj]

/-- For `c ≤ Q.topSubcube`, `(Q.subface c).dim = c.dim`. -/
theorem dim_subface_eq (Q : ElementaryCube ι) {c : Subcube ι} (hc : c ≤ Q.topSubcube) :
    (Q.subface c).dim = c.dim := by
  have hc_fin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  rw [ElementaryCube.dim_def, freeFinset_subface_eq Q hc hc_fin, hc_fin.card_freeFinset]

/-- Bijection between `k`-cells of an elementary cube `Q` and `k`-cells of the combinatorial
cube complex `CubicalComplex.cube Q.topSubcube _`. -/
@[expose] noncomputable def cubeCellEquiv (Q : ElementaryCube ι) (k : ℕ) :
    Cell (Q : Set (EuclideanSpace ℝ ι)) k ≃
      (CubicalComplex.cube Q.topSubcube
        (Subcube.isFiniteDim_of_finite Q.topSubcube)).DimCell k where
  toFun c :=
    ⟨Q.toSubcubeBelow c.cube,
      CubicalComplex.mem_cube_iff.mpr (Q.toSubcubeBelow_le_topSubcube c.cube),
      by
        have hc_le : c.cube ≤ Q := ElementaryCube.le_iff_subset.mp c.mem
        have hsub : Q.subface (Q.toSubcubeBelow c.cube) = c.cube :=
          ElementaryCube.subface_toSubcubeBelow hc_le
        have hd := dim_subface_eq Q (Q.toSubcubeBelow_le_topSubcube c.cube)
        rw [hsub, c.dim_coe] at hd
        exact hd.symm⟩
  invFun e :=
    ⟨Q.subface e.subcube,
      ElementaryCube.le_iff_subset.mp (Q.subface_le e.subcube),
      (dim_subface_eq Q (CubicalComplex.mem_cube_iff.mp e.mem)).trans e.dim_coe⟩
  left_inv c := Cell.ext (ElementaryCube.subface_toSubcubeBelow
    (ElementaryCube.le_iff_subset.mp c.mem))
  right_inv e := CubicalComplex.DimCell.ext (ElementaryCube.toSubcubeBelow_subface
    (CubicalComplex.mem_cube_iff.mp e.mem))

@[simp, grind =]
theorem cubeCellEquiv_subcube (Q : ElementaryCube ι) {k : ℕ}
    (c : Cell (Q : Set (EuclideanSpace ℝ ι)) k) :
    (cubeCellEquiv Q k c).subcube = Q.toSubcubeBelow c.cube := rfl

@[simp, grind =]
theorem cubeCellEquiv_symm_cube (Q : ElementaryCube ι) {k : ℕ}
    (e : (CubicalComplex.cube Q.topSubcube
      (Subcube.isFiniteDim_of_finite Q.topSubcube)).DimCell k) :
    ((cubeCellEquiv Q k).symm e).cube = Q.subface e.subcube := rfl

/-- `R`-linear isomorphism between `CubicalSet.Chain (Q : Set _) R k` and
`(CubicalComplex.cube Q.topSubcube _).CubicalChain R k`. -/
@[expose] noncomputable def cubeChainEquiv (Q : ElementaryCube ι) (R : Type v) [Ring R] (k : ℕ) :
    Chain (Q : Set (EuclideanSpace ℝ ι)) R k ≃ₗ[R]
      (CubicalComplex.cube Q.topSubcube
        (Subcube.isFiniteDim_of_finite Q.topSubcube)).CubicalChain R k :=
  Finsupp.domLCongr (cubeCellEquiv Q k)

@[simp, grind =]
theorem cubeChainEquiv_single (Q : ElementaryCube ι) (R : Type v) [Ring R] {k : ℕ}
    (c : Cell (Q : Set (EuclideanSpace ℝ ι)) k) (r : R) :
    cubeChainEquiv Q R k (Finsupp.single c r) = Finsupp.single (cubeCellEquiv Q k c) r :=
  Finsupp.domLCongr_single (cubeCellEquiv Q k) c r

@[simp, grind =]
theorem cubeChainEquiv_symm_single (Q : ElementaryCube ι) (R : Type v) [Ring R] {k : ℕ}
    (e : (CubicalComplex.cube Q.topSubcube
      (Subcube.isFiniteDim_of_finite Q.topSubcube)).DimCell k) (r : R) :
    (cubeChainEquiv Q R k).symm (Finsupp.single e r) =
      Finsupp.single ((cubeCellEquiv Q k).symm e) r :=
  Finsupp.domLCongr_single (cubeCellEquiv Q k).symm e r

/-- `cubeChainEquiv` intertwines the degree-`0` augmentation maps. -/
theorem augmentation_comp_cubeChainEquiv (Q : ElementaryCube ι) (R : Type v) [Ring R] :
    ((CubicalComplex.cube Q.topSubcube
        (Subcube.isFiniteDim_of_finite Q.topSubcube)).augmentation R).comp
        (cubeChainEquiv Q R 0).toLinearMap =
      augmentation (Q : Set (EuclideanSpace ℝ ι)) R := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp

variable [LinearOrder ι]

/-- `cubeChainEquiv` intertwines the signed cubical boundary operators. -/
theorem cubicalBoundary_comp_cubeChainEquiv (Q : ElementaryCube ι) (R : Type v) [Ring R]
    (k : ℕ) :
    ((CubicalComplex.cube Q.topSubcube
        (Subcube.isFiniteDim_of_finite Q.topSubcube)).cubicalBoundary R k).comp
        (cubeChainEquiv Q R (k + 1)).toLinearMap =
      (cubeChainEquiv Q R k).toLinearMap.comp (boundary (Q : Set (EuclideanSpace ℝ ι)) R k) := by
  classical
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lsingle_apply,
    cubeChainEquiv_single, CubicalComplex.cubicalBoundary_single, one_smul,
    CubicalComplex.cubicalBoundaryCell_def, boundary_single, boundaryCell_def, map_sum,
    map_zsmul, map_sub]
  set e := cubeCellEquiv Q (k + 1) c
  have he_le : e.subcube ≤ Q.topSubcube := CubicalComplex.mem_cube_iff.mp e.mem
  have hsub_eq : Q.subface e.subcube = c.cube :=
    ElementaryCube.subface_toSubcubeBelow (ElementaryCube.le_iff_subset.mp c.mem)
  have hff : e.isFiniteDim.freeFinset = c.cube.freeFinset := by
    rw [← hsub_eq, freeFinset_subface_eq Q he_le e.isFiniteDim]
  refine Finset.sum_bij
    (fun (x : {a // a ∈ e.isFiniteDim.freeFinset}) _ ↦
      (⟨x.1, hff ▸ x.2⟩ : {a // a ∈ c.cube.freeFinset}))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {a // a ∈ c.cube.freeFinset} ↦ z.1) h))
    (fun (y : {a // a ∈ c.cube.freeFinset}) _ ↦ ⟨⟨y.1, hff.symm ▸ y.2⟩, Finset.mem_attach _ _, rfl⟩)
    (fun x _ ↦ ?_)
  dsimp only
  rw [congrArg (CubicalComplex.coordPos · x.1) hff]
  have hfacet (i : ι) (hi₁ : i ∈ e.isFiniteDim.freeFinset) (hi₂ : i ∈ c.cube.freeFinset)
      (b : Bool) :
      CubicalComplex.facetDimCell e hi₁ b = cubeCellEquiv Q k (facetCell c hi₂ b) := by
    refine CubicalComplex.DimCell.ext ?_
    rw [CubicalComplex.coe_facetDimCell, cubeCellEquiv_subcube, cubeCellEquiv_subcube,
      coe_facetCell]
    have hx_free : i ∈ e.subcube.freeSet :=
      Subcube.mem_freeSet_iff.mpr ((Subcube.mem_freeFinset_iff e.isFiniteDim).mp hi₁)
    have hsf := Q.subface_facet he_le hx_free b
    rw [hsub_eq] at hsf
    rw [← hsf, ElementaryCube.toSubcubeBelow_subface
      ((Subcube.facet_le_of_mem_freeSet hx_free b).trans he_le)]
    dsimp only [e]
    rw [cubeCellEquiv_subcube]
  rw [hfacet x.1 x.2 _ true, hfacet x.1 x.2 _ false]

end SingleCube

end CubicalSet

section ElementaryCubeAcyclicity

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

/-- Every elementary cube `Q : ElementaryCube ι` is homologically acyclic over any associative
unital ring `R`. -/
theorem isHomologicallyAcyclic_elementaryCube (Q : ElementaryCube ι) (R : Type v) [Ring R] :
    IsHomologicallyAcyclic (Q : Set (EuclideanSpace ℝ ι)) R := by
  let K := CubicalComplex.cube Q.topSubcube (Subcube.isFiniteDim_of_finite Q.topSubcube)
  have h0 : LinearMap.range (CubicalSet.boundary (Q : Set (EuclideanSpace ℝ ι)) R 0) =
      LinearMap.ker (CubicalSet.augmentation (Q : Set (EuclideanSpace ℝ ι)) R) := by
    refine le_antisymm
      (LinearMap.range_le_ker_iff.mpr
        (CubicalSet.augmentation_comp_boundary (Q : Set (EuclideanSpace ℝ ι)) R)) ?_
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hKz : CubicalSet.cubeChainEquiv Q R 0 z ∈ LinearMap.ker (K.augmentation R) := by
      rw [LinearMap.mem_ker, ← LinearEquiv.coe_coe (CubicalSet.cubeChainEquiv Q R 0),
        ← LinearMap.comp_apply, CubicalSet.augmentation_comp_cubeChainEquiv Q R]
      exact hz
    rw [← CubicalComplex.range_cubicalBoundary_zero_cube_eq_ker_augmentation
      Q.topSubcube (Subcube.isFiniteDim_of_finite Q.topSubcube) R] at hKz
    obtain ⟨w, hw⟩ := hKz
    refine ⟨(CubicalSet.cubeChainEquiv Q R 1).symm w, ?_⟩
    apply (CubicalSet.cubeChainEquiv Q R 0).injective
    have hcomm := LinearMap.congr_fun (CubicalSet.cubicalBoundary_comp_cubeChainEquiv Q R 0)
      ((CubicalSet.cubeChainEquiv Q R 1).symm w)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply] at hcomm
    rw [← hcomm, hw]
  refine ⟨Q.nonempty, h0, fun k ↦ ?_⟩
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦ ?_)
  rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  change CubicalSet.boundary (Q : Set (EuclideanSpace ℝ ι)) R k z = 0 at hz
  have hKz : CubicalSet.cubeChainEquiv Q R (k + 1) z ∈
      LinearMap.ker (K.cubicalBoundary R k) := by
    rw [LinearMap.mem_ker]
    have hcomm := LinearMap.congr_fun (CubicalSet.cubicalBoundary_comp_cubeChainEquiv Q R k) z
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hcomm
    rw [hcomm, hz, map_zero]
  rw [CubicalComplex.ker_cubicalBoundary_cube_eq_range
    Q.topSubcube (Subcube.isFiniteDim_of_finite Q.topSubcube) R k] at hKz
  obtain ⟨w, hw⟩ := hKz
  refine ⟨(CubicalSet.cubeChainEquiv Q R (k + 2)).symm w, ?_⟩
  apply (CubicalSet.cubeChainEquiv Q R (k + 1)).injective
  have hcomm := LinearMap.congr_fun (CubicalSet.cubicalBoundary_comp_cubeChainEquiv Q R (k + 1))
    ((CubicalSet.cubeChainEquiv Q R (k + 2)).symm w)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply] at hcomm
  rw [← hcomm, hw]

/-- Every elementary cube `Q : ElementaryCube ι` is acyclic (`IsCubicalAcyclic`). -/
theorem isCubicalAcyclic_elementaryCube (Q : ElementaryCube ι) :
    IsCubicalAcyclic (Q : Set (EuclideanSpace ℝ ι)) :=
  (isCubicalSet_elementaryCube Q).isCubicalAcyclic_iff_isHomologicallyAcyclic_int.mpr
    (isHomologicallyAcyclic_elementaryCube Q ℤ)

end ElementaryCubeAcyclicity

section AcyclicityTheorems

variable {ι : Type u} [Fintype ι]

section MayerVietoris

private lemma mv_exact_ker_le_range {X Y : Set (EuclideanSpace ℝ ι)} (R : Type v) [Ring R]
    (k : ℕ) {x : CubicalSet.Chain X R k} {y : CubicalSet.Chain Y R k}
    (hxy : CubicalSet.chainInclusion R Set.subset_union_left k x =
      CubicalSet.chainInclusion R Set.subset_union_right k y) :
    ∃ z : CubicalSet.Chain (X ∩ Y) R k,
      CubicalSet.chainInclusion R Set.inter_subset_left k z = x ∧
      CubicalSet.chainInclusion R Set.inter_subset_right k z = y := by
  let j₁ : X ∩ Y ⊆ X := Set.inter_subset_left
  let j₂ : X ∩ Y ⊆ Y := Set.inter_subset_right
  let i₁ : X ⊆ X ∪ Y := Set.subset_union_left
  let i₂ : Y ⊆ X ∪ Y := Set.subset_union_right
  have hsupp : (x.support : Set (CubicalSet.Cell X k)) ⊆
      Set.range (CubicalSet.cellInclusion j₁) := by
    intro d hd
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hd
    have hmemY : (d.cube : Set (EuclideanSpace ℝ ι)) ⊆ Y := by
      by_contra hnotY
      have hnot_rng : CubicalSet.cellInclusion i₁ d ∉ Set.range (CubicalSet.cellInclusion i₂) := by
        rintro ⟨d', hd'⟩
        have hcube : d'.cube = d.cube :=
          congrArg (fun c : CubicalSet.Cell (X ∪ Y) k ↦ c.cube) hd'
        exact hnotY (hcube ▸ d'.mem)
      have hrhs : (CubicalSet.chainInclusion R i₂ k y) (CubicalSet.cellInclusion i₁ d) = 0 := by
        rw [CubicalSet.chainInclusion_def, Finsupp.lmapDomain_apply]
        exact Finsupp.mapDomain_of_notMem_range y _ hnot_rng
      have hlhs : (CubicalSet.chainInclusion R i₁ k x) (CubicalSet.cellInclusion i₁ d) = x d := by
        rw [CubicalSet.chainInclusion_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply,
          Finsupp.sum, Finset.sum_eq_single d]
        · exact Finsupp.single_eq_same
        · intro b _ hbd
          exact Finsupp.single_eq_of_ne
            (fun h ↦ hbd (CubicalSet.cellInclusion_injective i₁ k h.symm))
        · intro hnd
          exact (hnd (Finsupp.mem_support_iff.mpr hd)).elim
      rw [← hxy, hlhs] at hrhs
      exact hd hrhs
    refine ⟨⟨d.cube, Set.subset_inter d.mem hmemY, d.dim_coe⟩, ?_⟩
    exact CubicalSet.Cell.ext rfl
  let z : CubicalSet.Chain (X ∩ Y) R k :=
    Finsupp.comapDomain (CubicalSet.cellInclusion j₁) x
      (CubicalSet.cellInclusion_injective j₁ k).injOn
  refine ⟨z, ?_, ?_⟩
  · rw [CubicalSet.chainInclusion_def, Finsupp.lmapDomain_apply]
    exact Finsupp.mapDomain_comapDomain _ (CubicalSet.cellInclusion_injective j₁ k) x hsupp
  · apply CubicalSet.chainInclusion_injective R i₂ k
    have hcomp :
        CubicalSet.chainInclusion R i₂ k (CubicalSet.chainInclusion R j₂ k z) =
          CubicalSet.chainInclusion R i₁ k (CubicalSet.chainInclusion R j₁ k z) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← CubicalSet.chainInclusion_trans, ← CubicalSet.chainInclusion_trans]
    rw [hcomp, show CubicalSet.chainInclusion R j₁ k z = x from by
      rw [CubicalSet.chainInclusion_def, Finsupp.lmapDomain_apply]
      exact Finsupp.mapDomain_comapDomain _ (CubicalSet.cellInclusion_injective j₁ k) x hsupp,
      hxy]

private lemma mv_surjective {X Y : Set (EuclideanSpace ℝ ι)} (hX : IsCubicalSet X)
    (hY : IsCubicalSet Y) (R : Type v) [Ring R] (k : ℕ) (w : CubicalSet.Chain (X ∪ Y) R k) :
    ∃ (x : CubicalSet.Chain X R k) (y : CubicalSet.Chain Y R k),
      CubicalSet.chainInclusion R Set.subset_union_left k x -
        CubicalSet.chainInclusion R Set.subset_union_right k y = w := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨x₁, y₁, rfl⟩ := h₁
    obtain ⟨x₂, y₂, rfl⟩ := h₂
    refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
    simp only [map_add]
    abel
  | single c r =>
    rcases (hX.subset_union_iff hY c.cube).mp c.mem with hcX | hcY
    · refine ⟨Finsupp.single ⟨c.cube, hcX, c.dim_coe⟩ r, 0, ?_⟩
      simp only [map_zero, sub_zero, CubicalSet.chainInclusion_single]
      exact congrArg (Finsupp.single · r) (CubicalSet.Cell.ext rfl)
    · refine ⟨0, -Finsupp.single ⟨c.cube, hcY, c.dim_coe⟩ r, ?_⟩
      simp only [map_zero, map_neg, zero_sub, neg_neg, CubicalSet.chainInclusion_single]
      exact congrArg (Finsupp.single · r) (CubicalSet.Cell.ext rfl)

variable [LinearOrder ι]

/-- **Cubical Mayer–Vietoris acyclicity** over any associative unital ring `R`: if cubical sets
`X`, `Y`, and `X ∩ Y` are homologically acyclic over `R`, then so is `X ∪ Y`. -/
theorem IsCubicalSet.isHomologicallyAcyclic_union_of_inter {X Y : Set (EuclideanSpace ℝ ι)}
    (hX : IsCubicalSet X) (hY : IsCubicalSet Y) (R : Type v) [Ring R]
    (haX : IsHomologicallyAcyclic X R) (haY : IsHomologicallyAcyclic Y R)
    (haXY : IsHomologicallyAcyclic (X ∩ Y) R) :
    IsHomologicallyAcyclic (X ∪ Y) R := by
  let j₁ : X ∩ Y ⊆ X := Set.inter_subset_left
  let j₂ : X ∩ Y ⊆ Y := Set.inter_subset_right
  let i₁ : X ⊆ X ∪ Y := Set.subset_union_left
  let i₂ : Y ⊆ X ∪ Y := Set.subset_union_right
  have hne_union : (X ∪ Y).Nonempty := haX.1.mono Set.subset_union_left
  have hXY_cub : IsCubicalSet (X ∩ Y) := hX.inter hY
  have hrange0 : LinearMap.range (CubicalSet.boundary (X ∪ Y) R 0) =
      LinearMap.ker (CubicalSet.augmentation (X ∪ Y) R) := by
    refine le_antisymm
      (LinearMap.range_le_ker_iff.mpr (CubicalSet.augmentation_comp_boundary (X ∪ Y) R)) ?_
    intro w hw
    rw [LinearMap.mem_ker] at hw
    obtain ⟨x, y, hxy⟩ := mv_surjective hX hY R 0 w
    have haug : CubicalSet.augmentation X R x - CubicalSet.augmentation Y R y = 0 := by
      have h0 := congrArg (CubicalSet.augmentation (X ∪ Y) R) hxy
      rw [hw, map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        CubicalSet.augmentation_comp_chainInclusion,
        CubicalSet.augmentation_comp_chainInclusion] at h0
      exact h0
    have haug_eq : CubicalSet.augmentation X R x = CubicalSet.augmentation Y R y :=
      sub_eq_zero.mp haug
    obtain ⟨v₀cube, hv₀mem, hv₀dim⟩ := hXY_cub.exists_vertex_mem haXY.1
    let v₀ : CubicalSet.Cell (X ∩ Y) 0 := ⟨v₀cube, hv₀mem, hv₀dim⟩
    let r : R := CubicalSet.augmentation X R x
    let c₀ : CubicalSet.Chain (X ∩ Y) R 0 := Finsupp.single v₀ r
    let x' := x - CubicalSet.chainInclusion R j₁ 0 c₀
    let y' := y - CubicalSet.chainInclusion R j₂ 0 c₀
    have hx' : x' ∈ LinearMap.ker (CubicalSet.augmentation X R) := by
      rw [LinearMap.mem_ker]
      simp only [x', map_sub, ← LinearMap.comp_apply (CubicalSet.augmentation X R),
        CubicalSet.augmentation_comp_chainInclusion, c₀, CubicalSet.augmentation_single, r,
        sub_self]
    have hy' : y' ∈ LinearMap.ker (CubicalSet.augmentation Y R) := by
      rw [LinearMap.mem_ker]
      simp only [y', map_sub, ← LinearMap.comp_apply (CubicalSet.augmentation Y R),
        CubicalSet.augmentation_comp_chainInclusion, c₀, CubicalSet.augmentation_single]
      rw [← haug_eq, sub_self]
    rw [← haX.2.1] at hx'
    rw [← haY.2.1] at hy'
    obtain ⟨u₁, hu₁⟩ := hx'
    obtain ⟨u₂, hu₂⟩ := hy'
    refine ⟨CubicalSet.chainInclusion R i₁ 1 u₁ - CubicalSet.chainInclusion R i₂ 1 u₂, ?_⟩
    rw [map_sub, ← CubicalSet.chainInclusion_boundary, ← CubicalSet.chainInclusion_boundary,
      hu₁, hu₂]
    have hcomp_c₀ :
        CubicalSet.chainInclusion R i₁ 0 (CubicalSet.chainInclusion R j₁ 0 c₀) -
          CubicalSet.chainInclusion R i₂ 0 (CubicalSet.chainInclusion R j₂ 0 c₀) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← CubicalSet.chainInclusion_trans, ← CubicalSet.chainInclusion_trans, sub_self]
    calc
      CubicalSet.chainInclusion R i₁ 0 x' - CubicalSet.chainInclusion R i₂ 0 y'
          = (CubicalSet.chainInclusion R i₁ 0 x - CubicalSet.chainInclusion R i₂ 0 y) -
              (CubicalSet.chainInclusion R i₁ 0 (CubicalSet.chainInclusion R j₁ 0 c₀) -
                CubicalSet.chainInclusion R i₂ 0 (CubicalSet.chainInclusion R j₂ 0 c₀)) := by
            simp only [x', y', map_sub]; abel
      _ = w - 0 := by rw [hxy, hcomp_c₀]
      _ = w := sub_zero w
  refine ⟨hne_union, hrange0, fun k ↦ ?_⟩
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun ⟨w, hw⟩ _ ↦ ?_)
  rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  change CubicalSet.boundary (X ∪ Y) R k w = 0 at hw
  obtain ⟨x, y, hxy⟩ := mv_surjective hX hY R (k + 1) w
  have hbd_eq :
      CubicalSet.chainInclusion R i₁ k (CubicalSet.boundary X R k x) =
        CubicalSet.chainInclusion R i₂ k (CubicalSet.boundary Y R k y) := by
    apply sub_eq_zero.mp
    rw [CubicalSet.chainInclusion_boundary, CubicalSet.chainInclusion_boundary, ← map_sub, hxy, hw]
  obtain ⟨c, hc₁, hc₂⟩ := mv_exact_ker_le_range R k hbd_eq
  have hc_range : c ∈ LinearMap.range (CubicalSet.boundary (X ∩ Y) R k) := by
    cases k with
    | zero =>
      rw [haXY.2.1, LinearMap.mem_ker]
      have h0 : CubicalSet.augmentation (X ∩ Y) R c =
          CubicalSet.augmentation X R (CubicalSet.chainInclusion R j₁ 0 c) := by
        rw [← LinearMap.comp_apply, CubicalSet.augmentation_comp_chainInclusion]
      rw [h0, hc₁, CubicalSet.augmentation_boundary_eq_zero]
    | succ m =>
      have hker_sub :
          LinearMap.ker (CubicalSet.boundary (X ∩ Y) R m) ≤
            LinearMap.range (CubicalSet.boundary (X ∩ Y) R (m + 1)) := by
        intro z hz
        have hq : (⟨z, hz⟩ : LinearMap.ker (CubicalSet.outBoundary (X ∩ Y) R (m + 1))) ∈
            (LinearMap.range (CubicalSet.boundary (X ∩ Y) R (m + 1))).comap
              (LinearMap.ker (CubicalSet.outBoundary (X ∩ Y) R (m + 1))).subtype := by
          rw [Submodule.Quotient.subsingleton_iff.mp (haXY.2.2 m)]
          exact Submodule.mem_top
        exact hq
      refine hker_sub (LinearMap.mem_ker.mpr ?_)
      apply CubicalSet.chainInclusion_injective R j₁ m
      rw [CubicalSet.chainInclusion_boundary, hc₁, CubicalSet.boundary_boundary_eq_zero, map_zero]
  obtain ⟨d, hd⟩ := hc_range
  let x' := x - CubicalSet.chainInclusion R j₁ (k + 1) d
  let y' := y - CubicalSet.chainInclusion R j₂ (k + 1) d
  have hx'_ker : CubicalSet.boundary X R k x' = 0 := by
    simp only [x', map_sub, ← CubicalSet.chainInclusion_boundary, hd, hc₁, sub_self]
  have hy'_ker : CubicalSet.boundary Y R k y' = 0 := by
    simp only [y', map_sub, ← CubicalSet.chainInclusion_boundary, hd, hc₂, sub_self]
  have hker_X : LinearMap.ker (CubicalSet.boundary X R k) ≤
      LinearMap.range (CubicalSet.boundary X R (k + 1)) := by
    intro z hz
    have hq : (⟨z, hz⟩ : LinearMap.ker (CubicalSet.outBoundary X R (k + 1))) ∈
        (LinearMap.range (CubicalSet.boundary X R (k + 1))).comap
          (LinearMap.ker (CubicalSet.outBoundary X R (k + 1))).subtype := by
      rw [Submodule.Quotient.subsingleton_iff.mp (haX.2.2 k)]
      exact Submodule.mem_top
    exact hq
  have hker_Y : LinearMap.ker (CubicalSet.boundary Y R k) ≤
      LinearMap.range (CubicalSet.boundary Y R (k + 1)) := by
    intro z hz
    have hq : (⟨z, hz⟩ : LinearMap.ker (CubicalSet.outBoundary Y R (k + 1))) ∈
        (LinearMap.range (CubicalSet.boundary Y R (k + 1))).comap
          (LinearMap.ker (CubicalSet.outBoundary Y R (k + 1))).subtype := by
      rw [Submodule.Quotient.subsingleton_iff.mp (haY.2.2 k)]
      exact Submodule.mem_top
    exact hq
  obtain ⟨u₁, hu₁⟩ := hker_X (LinearMap.mem_ker.mpr hx'_ker)
  obtain ⟨u₂, hu₂⟩ := hker_Y (LinearMap.mem_ker.mpr hy'_ker)
  refine ⟨CubicalSet.chainInclusion R i₁ (k + 2) u₁ -
    CubicalSet.chainInclusion R i₂ (k + 2) u₂, ?_⟩
  rw [map_sub, ← CubicalSet.chainInclusion_boundary, ← CubicalSet.chainInclusion_boundary, hu₁, hu₂]
  have hcomp_d :
      CubicalSet.chainInclusion R i₁ (k + 1) (CubicalSet.chainInclusion R j₁ (k + 1) d) -
        CubicalSet.chainInclusion R i₂ (k + 1) (CubicalSet.chainInclusion R j₂ (k + 1) d) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← CubicalSet.chainInclusion_trans, ← CubicalSet.chainInclusion_trans, sub_self]
  calc
    CubicalSet.chainInclusion R i₁ (k + 1) x' - CubicalSet.chainInclusion R i₂ (k + 1) y'
        = (CubicalSet.chainInclusion R i₁ (k + 1) x -
            CubicalSet.chainInclusion R i₂ (k + 1) y) -
            (CubicalSet.chainInclusion R i₁ (k + 1) (CubicalSet.chainInclusion R j₁ (k + 1) d) -
              CubicalSet.chainInclusion R i₂ (k + 1)
                (CubicalSet.chainInclusion R j₂ (k + 1) d)) := by
          simp only [x', y', map_sub]; abel
    _ = w - 0 := by rw [hxy, hcomp_d]
    _ = w := sub_zero w

/-- **Kaczyński–Mischaikow–Mrozek Mayer–Vietoris acyclicity**: if cubical sets `X`, `Y`, and
`X ∩ Y` are acyclic, then `X ∪ Y` is acyclic. -/
theorem IsCubicalSet.isCubicalAcyclic_union_of_inter {X Y : Set (EuclideanSpace ℝ ι)}
    (hX : IsCubicalSet X) (hY : IsCubicalSet Y)
    (haX : IsCubicalAcyclic X) (haY : IsCubicalAcyclic Y) (haXY : IsCubicalAcyclic (X ∩ Y)) :
    IsCubicalAcyclic (X ∪ Y) :=
  (hX.union hY).isCubicalAcyclic_iff_isHomologicallyAcyclic_int.mpr
    (hX.isHomologicallyAcyclic_union_of_inter hY ℤ
      (hX.isCubicalAcyclic_iff_isHomologicallyAcyclic_int.mp haX)
      (hY.isCubicalAcyclic_iff_isHomologicallyAcyclic_int.mp haY)
      ((hX.inter hY).isCubicalAcyclic_iff_isHomologicallyAcyclic_int.mp haXY))

end MayerVietoris

section StarShaped

section StarShapedDefs

variable {ι : Type u}

/-- A subset `X : Set (EuclideanSpace ℝ ι)` is **star-shaped with respect to `x`** if it is the
union of finitely many elementary cubes each containing `x`. -/
@[expose] def IsStarShapedAt (X : Set (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) : Prop :=
  ∃ S : Finset (ElementaryCube ι),
    X = (⋃ Q ∈ S, (Q : Set (EuclideanSpace ℝ ι))) ∧ ∀ Q ∈ S, x ∈ Q

/-- Definitional expansion of `IsStarShapedAt`. -/
lemma isStarShapedAt_def (X : Set (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    IsStarShapedAt X x =
      (∃ S : Finset (ElementaryCube ι),
        X = (⋃ Q ∈ S, (Q : Set (EuclideanSpace ℝ ι))) ∧ ∀ Q ∈ S, x ∈ Q) := rfl

/-- A subset `X : Set (EuclideanSpace ℝ ι)` is **star-shaped** if it is star-shaped with respect
to some point `x : EuclideanSpace ℝ ι`. -/
@[expose] def IsStarShaped (X : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∃ x : EuclideanSpace ℝ ι, IsStarShapedAt X x

/-- Definitional expansion of `IsStarShaped`. -/
lemma isStarShaped_def (X : Set (EuclideanSpace ℝ ι)) :
    IsStarShaped X = ∃ x : EuclideanSpace ℝ ι, IsStarShapedAt X x := rfl

/-- Every star-shaped set is a cubical set. -/
theorem IsStarShapedAt.isCubicalSet {X : Set (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι}
    (h : IsStarShapedAt X x) : IsCubicalSet X :=
  let ⟨S, hS, _⟩ := h
  ⟨S, hS⟩

/-- Every star-shaped set is a cubical set. -/
theorem IsStarShaped.isCubicalSet {X : Set (EuclideanSpace ℝ ι)} (h : IsStarShaped X) :
    IsCubicalSet X :=
  let ⟨_, hx⟩ := h
  hx.isCubicalSet

/-- A finite union of elementary cubes all containing a common point `x` is star-shaped at `x`. -/
theorem isStarShapedAt_biUnion {S : Finset (ElementaryCube ι)} {x : EuclideanSpace ℝ ι}
    (hx : ∀ Q ∈ S, x ∈ Q) :
    IsStarShapedAt (⋃ Q ∈ S, (Q : Set (EuclideanSpace ℝ ι))) x :=
  ⟨S, rfl, hx⟩

/-- A single elementary cube is star-shaped with respect to its midpoint. -/
theorem isStarShapedAt_elementaryCube (Q : ElementaryCube ι) :
    IsStarShapedAt (Q : Set (EuclideanSpace ℝ ι)) Q.midpoint :=
  ⟨{Q}, by simp, fun P hP ↦ (Finset.mem_singleton.mp hP) ▸ Q.midpoint_mem⟩

end StarShapedDefs

variable [LinearOrder ι]

private theorem isHomologicallyAcyclic_biUnion_of_common_mem (R : Type v) [Ring R]
    (x : EuclideanSpace ℝ ι) :
    ∀ n : ℕ, ∀ S : Finset (ElementaryCube ι), S.card = n → S.Nonempty →
      (∀ Q ∈ S, x ∈ Q) →
      IsHomologicallyAcyclic (⋃ Q ∈ S, (Q : Set (EuclideanSpace ℝ ι))) R := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hne hmem
    rcases Nat.lt_trichotomy n 1 with hlt | rfl | hgt
    · have hc0 : S.card = 0 := by omega
      exact absurd (Finset.nonempty_iff_ne_empty.mp hne) (by simp [Finset.card_eq_zero.mp hc0])
    · obtain ⟨Q, hQS⟩ := hne
      have heq : S = {Q} := Finset.card_eq_one.mp hcard |>.elim fun P hP ↦
        have hQP : Q = P := Finset.mem_singleton.mp (hP ▸ hQS)
        hQP ▸ hP
      have hset : (⋃ P ∈ S, (P : Set (EuclideanSpace ℝ ι))) = (Q : Set (EuclideanSpace ℝ ι)) := by
        rw [heq]; simp
      rw [hset]
      exact isHomologicallyAcyclic_elementaryCube Q R
    · obtain ⟨Q, hQS⟩ := hne
      let T : Finset (ElementaryCube ι) := S.erase Q
      have hTcard : T.card = n - 1 := by
        rw [← hcard]; exact Finset.card_erase_of_mem hQS
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTmem : ∀ P ∈ T, x ∈ P := fun P hP ↦ hmem P (Finset.erase_subset Q S hP)
      let X₁ : Set (EuclideanSpace ℝ ι) := (Q : Set (EuclideanSpace ℝ ι))
      let X₂ : Set (EuclideanSpace ℝ ι) := ⋃ P ∈ T, (P : Set (EuclideanSpace ℝ ι))
      have hXeq : (⋃ P ∈ S, (P : Set (EuclideanSpace ℝ ι))) = X₁ ∪ X₂ := by
        ext y
        simp only [X₁, X₂, Set.mem_union, Set.mem_iUnion, exists_prop, T, Finset.mem_erase]
        constructor
        · rintro ⟨P, hPS, hyP⟩
          by_cases hPQ : P = Q
          · exact Or.inl (hPQ ▸ hyP)
          · exact Or.inr ⟨P, ⟨hPQ, hPS⟩, hyP⟩
        · rintro (hyQ | ⟨P, ⟨_, hPS⟩, hyP⟩)
          · exact ⟨Q, hQS, hyQ⟩
          · exact ⟨P, hPS, hyP⟩
      have ha₁ : IsHomologicallyAcyclic X₁ R := isHomologicallyAcyclic_elementaryCube Q R
      have ha₂ : IsHomologicallyAcyclic X₂ R := ih (n - 1) (by omega) T hTcard hTne hTmem
      have hinter_nonempty : ∀ P : {P // P ∈ T}, (Q.inter? P.1).isSome = true := by
        intro P
        by_contra hnone
        have hnone' : Q.inter? P.1 = none := by
          cases hqp : Q.inter? P.1 with
          | none => rfl
          | some _ => simp [hqp] at hnone
        have hcoe := Q.coe_inter? P.1
        rw [hnone', Option.elim_none] at hcoe
        have hxQ : x ∈ (Q : Set (EuclideanSpace ℝ ι)) := hmem Q hQS
        have hxP : x ∈ (P.1 : Set (EuclideanSpace ℝ ι)) := hTmem P.1 P.2
        exact (hcoe ▸ ⟨hxQ, hxP⟩ : x ∈ (∅ : Set (EuclideanSpace ℝ ι)))
      let T' : Finset (ElementaryCube ι) :=
        T.attach.image fun P ↦ (Q.inter? P.1).get (hinter_nonempty P)
      have hT'card : T'.card < n := by
        calc
          T'.card ≤ T.attach.card := Finset.card_image_le
          _ = T.card := Finset.card_attach
          _ = n - 1 := hTcard
          _ < n := by omega
      have hT'ne : T'.Nonempty := by
        obtain ⟨P, hPT⟩ := hTne
        exact ⟨_, Finset.mem_image.mpr ⟨⟨P, hPT⟩, Finset.mem_attach T _, rfl⟩⟩
      have hT'mem : ∀ K ∈ T', x ∈ K := by
        intro K hK
        rw [Finset.mem_image] at hK
        obtain ⟨P, _, rfl⟩ := hK
        have hcoe := Q.coe_inter? P.1
        rw [← Option.some_get (hinter_nonempty P), Option.elim_some] at hcoe
        exact (hcoe ▸ ⟨hmem Q hQS, hTmem P.1 P.2⟩ :
          x ∈ (((Q.inter? P.1).get (hinter_nonempty P) : ElementaryCube ι) :
            Set (EuclideanSpace ℝ ι)))
      have hXinter : X₁ ∩ X₂ = ⋃ K ∈ T', (K : Set (EuclideanSpace ℝ ι)) := by
        ext y
        simp only [X₁, X₂, Set.mem_inter_iff, Set.mem_iUnion, exists_prop, T', Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨hyQ, P, hPT, hyP⟩
          refine ⟨(Q.inter? P).get (hinter_nonempty ⟨P, hPT⟩), ⟨P, hPT, rfl⟩, ?_⟩
          have hcoe := Q.coe_inter? P
          rw [← Option.some_get (hinter_nonempty ⟨P, hPT⟩), Option.elim_some] at hcoe
          exact hcoe ▸ ⟨hyQ, hyP⟩
        · rintro ⟨K, ⟨P, hPT, rfl⟩, hyK⟩
          have hcoe := Q.coe_inter? P
          rw [← Option.some_get (hinter_nonempty ⟨P, hPT⟩), Option.elim_some] at hcoe
          have hyQP := hcoe ▸ hyK
          exact ⟨hyQP.1, P, hPT, hyQP.2⟩
      have ha₁₂ : IsHomologicallyAcyclic (X₁ ∩ X₂) R := by
        rw [hXinter]
        exact ih T'.card hT'card T' rfl hT'ne hT'mem
      have hcub₁ : IsCubicalSet X₁ := isCubicalSet_elementaryCube Q
      have hcub₂ : IsCubicalSet X₂ := ⟨T, rfl⟩
      rw [hXeq]
      exact hcub₁.isHomologicallyAcyclic_union_of_inter hcub₂ R ha₁ ha₂ ha₁₂

/-- Every nonempty star-shaped cubical set is homologically acyclic over any associative unital
ring `R`. -/
theorem IsStarShapedAt.isHomologicallyAcyclic {X : Set (EuclideanSpace ℝ ι)}
    {x : EuclideanSpace ℝ ι} (hstar : IsStarShapedAt X x) (hne : X.Nonempty)
    (R : Type v) [Ring R] :
    IsHomologicallyAcyclic X R := by
  obtain ⟨S, rfl, hx⟩ := hstar
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hne
    simp at hne
  exact isHomologicallyAcyclic_biUnion_of_common_mem R x S.card S rfl hSne hx

/-- Every nonempty star-shaped cubical set is homologically acyclic over any associative unital
ring `R`. -/
theorem IsStarShaped.isHomologicallyAcyclic {X : Set (EuclideanSpace ℝ ι)}
    (hstar : IsStarShaped X) (hne : X.Nonempty) (R : Type v) [Ring R] :
    IsHomologicallyAcyclic X R :=
  let ⟨_, hx⟩ := hstar
  hx.isHomologicallyAcyclic hne R

/-- **Acyclicity of star-shaped cubical sets**: every nonempty star-shaped cubical set is acyclic
(`IsCubicalAcyclic`). -/
theorem IsStarShapedAt.isCubicalAcyclic {X : Set (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι}
    (hstar : IsStarShapedAt X x) (hne : X.Nonempty) : IsCubicalAcyclic X :=
  hstar.isCubicalSet.isCubicalAcyclic_iff_isHomologicallyAcyclic_int.mpr
    (hstar.isHomologicallyAcyclic hne ℤ)

/-- **Acyclicity of star-shaped cubical sets**: every nonempty star-shaped cubical set is acyclic
(`IsCubicalAcyclic`). -/
theorem IsStarShaped.isCubicalAcyclic {X : Set (EuclideanSpace ℝ ι)}
    (hstar : IsStarShaped X) (hne : X.Nonempty) : IsCubicalAcyclic X :=
  let ⟨_, hx⟩ := hstar
  hx.isCubicalAcyclic hne

section Witnesses

/-- Negative witness: the empty set `∅` is vacuously star-shaped at `0` yet is not acyclic. -/
theorem not_isCubicalAcyclic_empty :
    IsStarShaped (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ IsCubicalAcyclic (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨0, ⟨∅, by simp, fun _ hQ ↦ (Finset.notMem_empty _ hQ).elim⟩⟩,
    fun h ↦ (Set.not_nonempty_empty : ¬ (∅ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) h.1⟩

/-- Concrete `Fin 2` witness: the union of the horizontal edge `[0, 1] × {0}` and the vertical edge
`{0} × [0, 1]` is a nonempty star-shaped cubical set at `(0, 0)` that is not a single elementary
cube, and is acyclic (`IsCubicalAcyclic`) with Euler characteristic `1`. -/
theorem exists_isStarShaped_nontrivial_fin_two :
    ∃ X : Set (EuclideanSpace ℝ (Fin 2)),
      IsStarShaped X ∧ X.Nonempty ∧ IsCubicalAcyclic X ∧ CubicalSet.eulerChar X = 1 ∧
        ∀ Q : ElementaryCube (Fin 2), (Q : Set (EuclideanSpace ℝ (Fin 2))) ≠ X := by
  classical
  let Q₁ : ElementaryCube (Fin 2) :=
    ⟨![ElementaryInterval.unit 0, ElementaryInterval.point 0]⟩
  let Q₂ : ElementaryCube (Fin 2) :=
    ⟨![ElementaryInterval.point 0, ElementaryInterval.unit 0]⟩
  let X : Set (EuclideanSpace ℝ (Fin 2)) :=
    (Q₁ : Set (EuclideanSpace ℝ (Fin 2))) ∪ (Q₂ : Set (EuclideanSpace ℝ (Fin 2)))
  have hQ₁_zero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q₁ := by
    intro i; fin_cases i <;> simp [Q₁, SetLike.mem_coe]
  have hQ₂_zero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q₂ := by
    intro i; fin_cases i <;> simp [Q₂, SetLike.mem_coe]
  have hstar : IsStarShapedAt X 0 := by
    refine ⟨{Q₁, Q₂}, ?_, fun Q hQ ↦ ?_⟩
    · ext y; simp [X]
    · rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · exact hQ₁_zero
      · exact (Finset.mem_singleton.mp hQ') ▸ hQ₂_zero
  have hne : X.Nonempty := ⟨0, Or.inl hQ₁_zero⟩
  have hacyc : IsCubicalAcyclic X := hstar.isCubicalAcyclic hne
  refine ⟨X, ⟨0, hstar⟩, hne, hacyc, hstar.isCubicalSet.eulerChar_eq_one_of_isCubicalAcyclic hacyc,
    fun Q hQX ↦ ?_⟩
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp₁ : p₁ ∈ (Q : Set (EuclideanSpace ℝ (Fin 2))) :=
    hQX.symm ▸ Or.inl (fun i ↦ by fin_cases i <;> simp [Q₁, p₁, SetLike.mem_coe])
  have hp₂ : p₂ ∈ (Q : Set (EuclideanSpace ℝ (Fin 2))) :=
    hQX.symm ▸ Or.inr (fun i ↦ by fin_cases i <;> simp [Q₂, p₂, SetLike.mem_coe])
  have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ ∈ X :=
    hQX ▸ Q.convex hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with h1 | h2
  · have h := h1 1; simp [Q₁, p₁, p₂, SetLike.mem_coe] at h
  · have h := h2 0; simp [Q₂, p₁, p₂, SetLike.mem_coe] at h

end Witnesses

end StarShaped

end AcyclicityTheorems

end PaperLib
