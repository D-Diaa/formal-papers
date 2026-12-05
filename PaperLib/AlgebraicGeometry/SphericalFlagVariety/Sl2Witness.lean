/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic.Basic
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic.GenericTransitivity
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.Basic

import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.FieldPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Explicit $\mathrm{SL}_2$ Chevalley Datum and Spherical Flag Witnesses

Constructs the canonical $2$-dimensional $\mathrm{SL}_2$ Chevalley datum
`sl2ChevalleyDatum` of type $A_1$ on `Fin 2 → ℚ`, identifies its $K$-points with $\mathrm{SL}_2(K)$,
its Borel subgroup with upper-triangular matrices, and its complete flag space with `OnePoint K`,
and proves under standard Lean axioms type-$A_1$ base cases and sharpness witnesses for Popov's and
Littelmann--Stembridge's theorems.

## Main declarations

All declarations below live in `PaperLib.AlgebraicGeometry.SphericalFlagVariety`:
- `sl2Representation`, `sl2ChevalleyDatum`, `sl2ChevalleyDatum_dim`,
  `sl2ChevalleyDatum_points_eq_range_toGL`, `sl2PointsMulEquivSL2`, `coe_sl2PointsMulEquivSL2_symm`,
  `coe_sl2PointsMulEquivSL2`, `sl2ChevalleyDatum_mem_borelSubgroup_iff`,
  `sl2ChevalleyDatum_standardParabolic_univ`, `sl2ChevalleyDatum_mk_eq_iff`,
  `sl2FlagEquivOnePoint`, `sl2FlagEquivOnePoint_mk`, `sl2FlagEquivOnePoint_smul`,
  `sl2FlagEquivOnePoint_symm_infty`, `sl2FlagEquivOnePoint_symm_coe`.
- `sl2ChevalleyDatum_isGenericallyTransitiveOnFlag_three`,
  `sl2ChevalleyDatum_not_isGenericallyTransitiveOnFlag_four`,
  `sl2ChevalleyDatum_isGenericallyTransitiveOnFlag_iff`,
  `sl2ChevalleyDatum_flagGenericTransitivityDeg`,
  `sl2ChevalleyDatum_hasOpenBorelDoubleFlagOrbit`,
  `sl2ChevalleyDatum_hasOpenBorelSingleFlagOrbit`,
  `sl2BorelDoubleFlagOrbitEquivFinFive`, `sl2BorelDoubleFlagOrbitEquivFinFive_symm_zero`,
  `sl2BorelDoubleFlagOrbitEquivFinFive_symm_one`, `sl2BorelDoubleFlagOrbitEquivFinFive_symm_two`,
  `sl2BorelDoubleFlagOrbitEquivFinFive_symm_three`, `sl2BorelDoubleFlagOrbitEquivFinFive_symm_four`,
  `sl2ChevalleyDatum_card_borelDoubleFlagOrbit`, `sl2ChevalleyDatum_isSphericalDoubleFlag`,
  `sl2ChevalleyDatum_finite_tripleFlagOrbit`, `sl2ChevalleyDatum_not_hasOpenBorelTripleFlagOrbit`,
  `sl2ChevalleyDatum_isSphericalDoubleFlag_univ`,
  `sl2ChevalleyDatum_hasOpenBorelDoubleFlagOrbit_univ`,
  `sl2ChevalleyDatum_isGenericallyTransitiveOnFlag_univ`.
-/

public noncomputable section
open scoped MatrixGroups
namespace PaperLib.AlgebraicGeometry.SphericalFlagVariety
open TauCeti
open TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

/-! ### Section 1: Explicit Canonical 2-Dimensional $\mathrm{SL}_2$ Chevalley Datum -/

section Sl2Datum
open TauCeti.UniversalEnvelopingAlgebra

private abbrev validA1 : (TauCeti.DynkinType.A 1).Valid := by decide

private abbrev idx0 : Fin (TauCeti.DynkinType.A 1).rank := (0 : Fin 1)

private abbrev a1Basis := (TauCeti.DynkinType.A 1).lieBasis validA1

private theorem eq_idx0 (i : Fin (TauCeti.DynkinType.A 1).rank) : i = idx0 :=
  Fin.ext (Nat.lt_one_iff.mp i.isLt)

private theorem isSl2Triple_A1 : IsSl2Triple (a1Basis.h idx0) (a1Basis.e idx0) (a1Basis.f idx0) :=
  a1Basis.sl2 idx0

private theorem toLieSubalgebra_isSl2Triple_A1_eq_top :
    isSl2Triple_A1.toLieSubalgebra ℚ = ⊤ := by
  rw [eq_top_iff, ← (TauCeti.DynkinType.A 1).lieSpan_lieBasis_e_union_f_eq_top validA1,
    LieSubalgebra.lieSpan_le]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rw [eq_idx0 i]; exact isSl2Triple_A1.e_mem_toLieSubalgebra
  · rw [eq_idx0 i]; exact isSl2Triple_A1.f_mem_toLieSubalgebra

private def sl2LieBasisA1 :
    Module.Basis (Fin 3) ℚ ((TauCeti.DynkinType.A 1).lieAlgebra validA1) :=
  basisOfIsSl2Triple isSl2Triple_A1 toLieSubalgebra_isSl2Triple_A1_eq_top

private def sl2LieHomToSl :
    (TauCeti.DynkinType.A 1).lieAlgebra validA1 →ₗ⁅ℚ⁆
      LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
  lieHomOfSl2Basis sl2LieBasisA1
    (by simpa [sl2LieBasisA1] using isSl2Triple_A1.lie_e_f)
    (by simpa [sl2LieBasisA1] using isSl2Triple_A1.lie_h_e_smul ℚ)
    (by simpa [sl2LieBasisA1] using isSl2Triple_A1.lie_lie_smul_f ℚ)
    (SlStd.rootGenerator 1 (.inl 0)) (SlStd.rootGenerator 1 (.inr 0)) (SlStd.cartanGenerator 1 0)
    (SlStd.isSl2Triple_rootGenerator 1 0).lie_e_f
    ((SlStd.isSl2Triple_rootGenerator 1 0).lie_h_e_smul ℚ)
    ((SlStd.isSl2Triple_rootGenerator 1 0).lie_lie_smul_f ℚ)

private theorem sl2LieHomToSl_apply (k : Fin 3) :
    sl2LieHomToSl (sl2LieBasisA1 k) =
      ![SlStd.rootGenerator 1 (.inl 0), SlStd.rootGenerator 1 (.inr 0),
        SlStd.cartanGenerator 1 0] k := lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ k

private theorem sl2LieHomToSl_h (i : Fin (TauCeti.DynkinType.A 1).rank) :
    sl2LieHomToSl (a1Basis.h i) = SlStd.cartanGenerator 1 i := by
  rw [eq_idx0 i]; simpa [sl2LieBasisA1] using sl2LieHomToSl_apply 2

private theorem sl2LieHomToSl_rootGenerator
    (k : Fin (TauCeti.DynkinType.A 1).rank ⊕ Fin (TauCeti.DynkinType.A 1).rank) :
    sl2LieHomToSl (a1Basis.rootGenerator k) = SlStd.rootGenerator 1 k := by
  cases k with
  | inl i => rw [LieAlgebra.Basis.rootGenerator_inl, eq_idx0 i]
             simpa [sl2LieBasisA1] using sl2LieHomToSl_apply 0
  | inr i => rw [LieAlgebra.Basis.rootGenerator_inr, eq_idx0 i]
             simpa [sl2LieBasisA1] using sl2LieHomToSl_apply 1

private theorem sl2LieHomToSl_injective : Function.Injective sl2LieHomToSl := by
  let e := sl2LieBasisA1.equiv (slFinTwoBasis ℚ) (Equiv.refl _)
  have hlin : (sl2LieHomToSl : _ →ₗ[ℚ] _) = e.toLinearMap :=
    sl2LieBasisA1.ext fun k ↦ Subtype.ext (by
      fin_cases k <;>
        simp [e, sl2LieHomToSl_apply, SlStd.val_rootGenerator, SlStd.val_cartanGenerator])
  have hfx : ∀ x, sl2LieHomToSl x = e x := fun x ↦ LinearMap.congr_fun hlin x
  exact fun x y hxy ↦ e.injective (by rwa [← hfx, ← hfx])

/-- The standard $2$-dimensional enveloping-algebra representation of
`(TauCeti.DynkinType.A 1).lieAlgebra` on `Fin 2 → ℚ`, transporting `TauCeti.SlStd.rep 1` along
$\mathfrak{sl}_2(\mathbb{Q})$. -/
def sl2Representation :
    UniversalEnvelopingAlgebra ℚ ((TauCeti.DynkinType.A 1).lieAlgebra (by decide)) →ₐ[ℚ]
      Module.End ℚ (Fin 2 → ℚ) :=
  (SlStd.rep 1).comp (UniversalEnvelopingAlgebra.map ℚ sl2LieHomToSl)

private theorem sl2Representation_ι (x : (TauCeti.DynkinType.A 1).lieAlgebra validA1) :
    sl2Representation (UniversalEnvelopingAlgebra.ι ℚ x) =
      SlStd.rep 1 (UniversalEnvelopingAlgebra.ι ℚ (sl2LieHomToSl x)) := by
  simp [sl2Representation]

private theorem sl2Representation_ι_rootGenerator
    (k : Fin (TauCeti.DynkinType.A 1).rank ⊕ Fin (TauCeti.DynkinType.A 1).rank) :
    sl2Representation (UniversalEnvelopingAlgebra.ι ℚ (a1Basis.rootGenerator k)) =
      SlStd.rep 1 (UniversalEnvelopingAlgebra.ι ℚ (SlStd.rootGenerator 1 k)) := by
  rw [sl2Representation_ι, sl2LieHomToSl_rootGenerator]

private theorem isCartanWeightVector_sl2_single (k : Fin 2) :
    IsCartanWeightVector a1Basis.h sl2Representation
      (fun i : Fin (TauCeti.DynkinType.A 1).rank ↦ SlStd.weight 1 k i) (Pi.single k 1) := by
  refine (isCartanWeightVector_iff _ _).mpr fun j ↦ ?_
  rw [sl2Representation_ι, sl2LieHomToSl_h]
  exact (isCartanWeightVector_iff (SlStd.cartanGenerator 1) (SlStd.rep 1)).mp
    (SlStd.isCartanWeightVector_single 1 k) j

/-- The canonical $2$-dimensional $\mathrm{SL}_2$ Chevalley datum of Dynkin type $A_1$, built on
`Fin 2 → ℚ`, `TauCeti.SlStd.lattice 1`, `TauCeti.SlStd.latticeBasis 1`, and
`TauCeti.SlStd.weight 1`. -/
@[expose] def sl2ChevalleyDatum : ChevalleyDatum (.A 1) (by decide) where
  carrier := Fin 2 → ℚ
  representation := sl2Representation
  injective_representation_ι := by
    intro x y hxy; apply sl2LieHomToSl_injective; apply Subtype.ext; ext r c
    have hv := congrFun (DFunLike.congr_fun hxy (Pi.single c 1)) r; dsimp only at hv
    rw [sl2Representation_ι, sl2Representation_ι, SlStd.rep_ι_apply, SlStd.rep_ι_apply] at hv
    simpa [Matrix.mulVec_single, mul_one] using hv
  lattice := (SlStd.lattice 1).toAddSubgroup
  representation_mem_lattice := by
    intro u hu m hm
    have hlat : ∀ v, v ∈ coordinateLattice (Fin 2) ↔ v ∈ (SlStd.lattice 1).toAddSubgroup :=
      fun _ ↦ (mem_coordinateLattice_iff (Fin 2)).trans (SlStd.mem_lattice_iff 1).symm
    exact (hlat _).mp (kostantForm_apply_mem_coordinateLattice a1Basis.rootGenerator a1Basis.h
      sl2Representation
      (fun k ↦ sl2Representation_ι_rootGenerator k ▸
        SlStd.pow_two_rep_rootGenerator_eq_zero 1 k)
      (fun k {v} hv ↦ (hlat _).mpr (sl2Representation_ι_rootGenerator k ▸
        SlStd.rep_rootGenerator_mem_lattice 1 k ((hlat _).mp hv)))
      isCartanWeightVector_sl2_single hu ((hlat _).mpr hm))
  span_lattice_eq_top := by
    rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin 2)).span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (by simpa [Pi.basisFun_apply] using SlStd.single_mem_lattice 1 i)
  dim := 2
  basis := SlStd.latticeBasis 1
  weight := SlStd.weight 1
  isCartanWeightVector_basis j := by
    rw [SlStd.coe_latticeBasis]; exact isCartanWeightVector_sl2_single j
  weightLatticeBasis := (Pi.basisFun ℤ (Fin 1)).map
    (LinearEquiv.ofTop _ (SlStd.span_range_weight_eq_top 1)).symm

/-- The dimension of `sl2ChevalleyDatum` is $2$. -/
theorem sl2ChevalleyDatum_dim : sl2ChevalleyDatum.dim = 2 := rfl

private theorem coe_sl2ChevalleyDatum_weightLatticeBasis
    (i : Fin (TauCeti.DynkinType.A 1).rank) :
    (sl2ChevalleyDatum.weightLatticeBasis i : Fin (TauCeti.DynkinType.A 1).rank → ℤ) =
      Pi.single i 1 := by
  rw [eq_idx0 i]
  change (((Pi.basisFun ℤ (Fin 1)).map
    (LinearEquiv.ofTop _ (SlStd.span_range_weight_eq_top 1)).symm (0 : Fin 1)) : Fin 1 → ℤ) =
      Pi.single (0 : Fin 1) 1
  rw [Module.Basis.map_apply]; simp [Pi.basisFun_apply]

@[simp] private theorem sl2ChevalleyDatum_coordinateWeight :
    sl2ChevalleyDatum.coordinateWeight =
      (SlStd.weight 1 : Fin 2 → Fin (TauCeti.DynkinType.A 1).rank → ℤ) := by
  ext j i; have h := congrFun (sl2ChevalleyDatum.sum_coordinateWeight_smul j) i
  simp only [Finset.sum_apply, Pi.smul_apply, coe_sl2ChevalleyDatum_weightLatticeBasis, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at h; exact h

private theorem sl2ChevalleyDatum_rootCoordinateMap_eq
    (k : Fin (TauCeti.DynkinType.A 1).rank ⊕ Fin (TauCeti.DynkinType.A 1).rank) :
    kostantRootSubgroupCoordinateMap a1Basis.rootGenerator a1Basis.h
        sl2ChevalleyDatum.representation sl2ChevalleyDatum.lattice
        sl2ChevalleyDatum.representation_mem_lattice k
        (sl2ChevalleyDatum.isNilpotent_representation_rootGenerator k) sl2ChevalleyDatum.basis =
      kostantRootSubgroupCoordinateMap (SlStd.rootGenerator 1) (SlStd.cartanGenerator 1)
        (SlStd.rep 1) (SlStd.lattice 1).toAddSubgroup (SlStd.rep_kostantForm_mem_lattice 1) k
        (SlStd.isNilpotent_rep_rootGenerator 1 k) (SlStd.latticeBasis 1) := by
  apply CommHopfAlgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective
  apply GeneralLinear.coordinateHopfAlgebra_algHom_ext ℤ 2; intro r s
  let r' : Fin sl2ChevalleyDatum.dim := r; let s' : Fin sl2ChevalleyDatum.dim := s
  let k' : Fin 1 ⊕ Fin 1 := k
  have hL := kostantRootSubgroupCoordinateMap_X a1Basis.rootGenerator a1Basis.h
    sl2ChevalleyDatum.representation sl2ChevalleyDatum.lattice
    sl2ChevalleyDatum.representation_mem_lattice k
    (sl2ChevalleyDatum.isNilpotent_representation_rootGenerator k) sl2ChevalleyDatum.basis r' s'
  have hR := kostantRootSubgroupCoordinateMap_X (SlStd.rootGenerator 1) (SlStd.cartanGenerator 1)
    (SlStd.rep 1) (SlStd.lattice 1).toAddSubgroup (SlStd.rep_kostantForm_mem_lattice 1) k'
    (SlStd.isNilpotent_rep_rootGenerator 1 k') (SlStd.latticeBasis 1) r s
  simp only [Comodule.coefficientMatrix_apply, Comodule.matrixCoefficient_def,
    kostantRootSubgroupComodule_coact] at hL hR
  have hrep : sl2ChevalleyDatum.representation
      (UniversalEnvelopingAlgebra.ι ℚ (a1Basis.rootGenerator k)) =
      SlStd.rep 1 (UniversalEnvelopingAlgebra.ι ℚ (SlStd.rootGenerator 1 k')) :=
    sl2Representation_ι_rootGenerator k
  simp only [hrep] at hL; exact hL.trans hR.symm

private theorem sl2ChevalleyDatum_definingIdeal_eq :
    kostantToralDefiningIdeal a1Basis.rootGenerator a1Basis.h sl2ChevalleyDatum.representation
        sl2ChevalleyDatum.lattice sl2ChevalleyDatum.representation_mem_lattice
        sl2ChevalleyDatum.isNilpotent_representation_rootGenerator sl2ChevalleyDatum.basis
        sl2ChevalleyDatum.coordinateWeight = SlStd.definingIdeal 1 := by
  rw [SlStd.definingIdeal_def]
  exact le_antisymm ((le_kostantToralDefiningIdeal_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨fun k ↦ sl2ChevalleyDatum_rootCoordinateMap_eq k ▸
        kostantToralDefiningIdeal_toIdeal_le_root_ker _ _ _ _ _ _ _ _ k,
       sl2ChevalleyDatum_coordinateWeight ▸
        kostantToralDefiningIdeal_toIdeal_le_torus_ker _ _ _ _ _ _ _ _⟩)
    ((le_kostantToralDefiningIdeal_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨fun k ↦ (sl2ChevalleyDatum_rootCoordinateMap_eq k).symm ▸
        kostantToralDefiningIdeal_toIdeal_le_root_ker _ _ _ _ _ _ _ _ k,
       sl2ChevalleyDatum_coordinateWeight.symm ▸
        kostantToralDefiningIdeal_toIdeal_le_torus_ker _ _ _ _ _ _ _ _⟩)

/-- Over any field $K$, the $K$-points of `sl2ChevalleyDatum` coincide with the image of
$\mathrm{SL}_2(K)$ inside $\mathrm{GL}_2(K)$. -/
theorem sl2ChevalleyDatum_points_eq_range_toGL (K : Type*) [Field K] :
    sl2ChevalleyDatum.points K =
      (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := K)).range := by
  rw [sl2ChevalleyDatum.points_def K, ← SlStd.points_eq_range_toGL 1, SlStd.points_def 1 K]
  exact congrArg (fun I ↦ GeneralLinear.hopfIdealPointsSubgroup 2 I K)
    sl2ChevalleyDatum_definingIdeal_eq

/-- Over any field $K$, `sl2ChevalleyDatum.points K` is canonically isomorphic to
$\mathrm{SL}_2(K)$. -/
def sl2PointsMulEquivSL2 (K : Type*) [Field K] :
    sl2ChevalleyDatum.points K ≃* Matrix.SpecialLinearGroup (Fin 2) K where
  toFun g := ⟨(g.1.1 : Matrix (Fin 2) (Fin 2) K), by
    have hg : (g.1 : Matrix.GeneralLinearGroup (Fin 2) K) ∈
        (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := K)).range := by
      rw [← sl2ChevalleyDatum_points_eq_range_toGL]; exact g.2
    rcases hg with ⟨s, hs⟩; simp [← hs]⟩
  invFun s := ⟨Matrix.SpecialLinearGroup.toGL s, by
    rw [sl2ChevalleyDatum_points_eq_range_toGL]; exact ⟨s, rfl⟩⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The inverse of `sl2PointsMulEquivSL2` sends `g : SL(2, K)` to `toGL g`. -/
@[simp] theorem coe_sl2PointsMulEquivSL2_symm (K : Type*) [Field K]
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    ((sl2PointsMulEquivSL2 K).symm g).1 = Matrix.SpecialLinearGroup.toGL g := (rfl)

/-- The underlying matrix of `sl2PointsMulEquivSL2 K g` equals `g.1.1`. -/
theorem coe_sl2PointsMulEquivSL2 (K : Type*) [Field K]
    (g : sl2ChevalleyDatum.points K) :
    ((sl2PointsMulEquivSL2 K g : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) = (g.1.1 : Matrix (Fin 2) (Fin 2) K) := (rfl)

private abbrev sl2GL {K : Type*} [Field K] (g : sl2ChevalleyDatum.points K) :
    Matrix.GeneralLinearGroup (Fin 2) K :=
  Matrix.SpecialLinearGroup.toGL (sl2PointsMulEquivSL2 K g)

private abbrev sl2Mat {K : Type*} [Field K] (g : sl2ChevalleyDatum.points K) :
    Matrix (Fin 2) (Fin 2) K :=
  (sl2PointsMulEquivSL2 K g : Matrix (Fin 2) (Fin 2) K)

private abbrev sl2Flag (K : Type*) [Field K] :=
  sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅

private def sl2MkPoint (K : Type*) [Field K] (a b c d : K) (h : a * d - b * c = 1) :
    sl2ChevalleyDatum.points K :=
  (sl2PointsMulEquivSL2 K).symm
    ⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact h⟩

@[simp] private theorem coe_sl2MkPoint {K : Type*} [Field K] (a b c d : K)
    (h : a * d - b * c = 1) : sl2Mat (sl2MkPoint K a b c d h) = !![a, b; c, d] :=
  congrArg Subtype.val ((sl2PointsMulEquivSL2 K).apply_symm_apply _)

private theorem sl2_det_eq_one {K : Type*} [Field K] (g : sl2ChevalleyDatum.points K) :
    (sl2Mat g).det = 1 := (sl2PointsMulEquivSL2 K g).prop

private theorem sl2_mem_posRoots_iff (γ : Fin (TauCeti.DynkinType.A 1).numRoots) :
    γ ∈ posRoots ((TauCeti.DynkinType.A 1).rationalRootSystem validA1)
        ((TauCeti.DynkinType.A 1).rationalBase validA1) ↔
      γ = (TauCeti.DynkinType.A 1).simpleIndex validA1 idx0 := by
  let P := posRoots ((TauCeti.DynkinType.A 1).rationalRootSystem validA1)
    ((TauCeti.DynkinType.A 1).rationalBase validA1)
  have hpos : (TauCeti.DynkinType.A 1).simpleIndex validA1 idx0 ∈ P := by
    have hs := ((TauCeti.DynkinType.A 1).simpleSupportEquiv validA1 idx0).property
    rw [TauCeti.DynkinType.coe_simpleSupportEquiv] at hs; exact support_subset_posRoots _ _ hs
  have hneg : (TauCeti.DynkinType.A 1).negSimpleIndex validA1 idx0 ∉ P := by
    rw [TauCeti.DynkinType.negSimpleIndex_def,
      ← TauCeti.DynkinType.reflectionPerm_rationalRootSystem]
    exact fun hmem ↦ Set.disjoint_left.mp (disjoint_posRoots_negRoots _ _) hpos
      ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots _ _ _).mp hmem)
  have hne : (TauCeti.DynkinType.A 1).simpleIndex validA1 idx0 ≠
      (TauCeti.DynkinType.A 1).negSimpleIndex validA1 idx0 := fun heq ↦ hneg (heq ▸ hpos)
  refine ⟨fun hγ ↦ by_contra fun hne' ↦ ?_, fun h ↦ h ▸ hpos⟩
  have hcard : ∀ a b c : Fin 2, a ≠ b → c ≠ a → c = b := by decide
  exact hneg (hcard _ _ γ hne hne' ▸ hγ)

private theorem sl2ChevalleyDatum_kostantRootSubgroupMatrix_eq {K : Type*} [Field K]
    (k : Fin (TauCeti.DynkinType.A 1).rank ⊕ Fin (TauCeti.DynkinType.A 1).rank)
    (u : Multiplicative K) :
    kostantRootSubgroupMatrix a1Basis.rootGenerator a1Basis.h sl2ChevalleyDatum.representation
        sl2ChevalleyDatum.lattice sl2ChevalleyDatum.representation_mem_lattice k
        (sl2ChevalleyDatum.isNilpotent_representation_rootGenerator k) sl2ChevalleyDatum.basis
        ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := K)).symm u) =
      transvectionUnit (SlStd.rootTarget_ne_rootSource 1 k) (Multiplicative.toAdd u) := by
  let src : Fin sl2ChevalleyDatum.dim := SlStd.rootSource 1 k
  let tgt : Fin sl2ChevalleyDatum.dim := SlStd.rootTarget 1 k
  have hact : ∀ s : Fin sl2ChevalleyDatum.dim,
      sl2ChevalleyDatum.representation
          (UniversalEnvelopingAlgebra.ι ℚ (a1Basis.rootGenerator k))
          ((sl2ChevalleyDatum.basis s : sl2ChevalleyDatum.lattice) : sl2ChevalleyDatum.carrier) =
        if s = src then
          ((sl2ChevalleyDatum.basis tgt : sl2ChevalleyDatum.lattice) : sl2ChevalleyDatum.carrier)
        else 0 := fun s ↦ by
    change sl2Representation
      (UniversalEnvelopingAlgebra.ι ℚ (a1Basis.rootGenerator k)) _ = _
    rw [sl2Representation_ι_rootGenerator k]
    exact SlStd.rep_rootGenerator_latticeBasis_apply 1 k s
  exact (kostantRootSubgroupMatrix_eq_transvectionUnit_of_action _ _ _ _ _ _ _ _
      src tgt (SlStd.rootTarget_ne_rootSource 1 k) hact _).trans
    (by rw [MulEquiv.apply_symm_apply]; rfl)

private theorem coe_sl2ChevalleyDatum_rootSubgroupPoints_pos {K : Type*} [Field K] (u : K) :
    sl2Mat (sl2ChevalleyDatum.rootSubgroupPoints
        ((TauCeti.DynkinType.A 1).simpleIndex validA1 idx0) K (Multiplicative.ofAdd u)) =
      !![1, u; 0, 1] := by
  have h := congrArg Units.val ((sl2ChevalleyDatum.coe_rootSubgroupPoints_simpleIndex idx0 K
    (Multiplicative.ofAdd u)).trans
      (sl2ChevalleyDatum_kostantRootSubgroupMatrix_eq (.inl idx0) _))
  change sl2Mat _ = (transvectionUnit (SlStd.rootTarget_ne_rootSource 1 (.inl idx0)) u :
    Matrix (Fin 2) (Fin 2) K) at h
  rw [h, coe_transvectionUnit]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection, idx0]

private theorem coe_sl2ChevalleyDatum_rootSubgroupPoints_neg {K : Type*} [Field K] (u : K) :
    sl2Mat (sl2ChevalleyDatum.rootSubgroupPoints
        ((TauCeti.DynkinType.A 1).negSimpleIndex validA1 idx0) K (Multiplicative.ofAdd u)) =
      !![1, 0; u, 1] := by
  have h := congrArg Units.val
    ((sl2ChevalleyDatum.coe_rootSubgroupPoints_reflectionPerm_simpleIndex idx0 K
      (Multiplicative.ofAdd u)).trans
      (sl2ChevalleyDatum_kostantRootSubgroupMatrix_eq (.inr idx0) _))
  rw [← (TauCeti.DynkinType.A 1).negSimpleIndex_def validA1 idx0] at h
  change sl2Mat _ = (transvectionUnit (SlStd.rootTarget_ne_rootSource 1 (.inr idx0)) u :
    Matrix (Fin 2) (Fin 2) K) at h
  rw [h, coe_transvectionUnit]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection, idx0]

private theorem coe_sl2ChevalleyDatum_torusPoints {K : Type*} [Field K]
    (s : Fin (TauCeti.DynkinType.A 1).rank → Kˣ) :
    sl2Mat (sl2ChevalleyDatum.torusPoints K s) = !![(s idx0 : K), 0; 0, ((s idx0)⁻¹ : Kˣ)] := by
  let s' : Fin 1 → Kˣ := s
  have h3 : sl2Mat (sl2ChevalleyDatum.torusPoints K s) =
      Matrix.diagonal (fun j : Fin 2 ↦ (torusCharacter s' (SlStd.weight 1 j) : K)) :=
    (congrArg Units.val (sl2ChevalleyDatum.coe_torusPoints K s)).trans
      ((congrArg Units.val (kostantTorusMatrix_apply sl2ChevalleyDatum.lattice
        sl2ChevalleyDatum.basis sl2ChevalleyDatum.coordinateWeight s)).trans
        (by rw [diagGL_coe, sl2ChevalleyDatum_coordinateWeight]; rfl))
  have hw : ∀ j : Fin 2, torusCharacter s' (SlStd.weight 1 j) = s' 0 ^ (SlStd.weight 1 j 0) :=
    fun j ↦ by rw [torusCharacter_def, Fin.prod_univ_one]
  rw [h3]; ext i j; fin_cases i <;> fin_cases j <;> simp [hw, s', idx0]

/-- Over any field $K$, a point of `sl2ChevalleyDatum` lies in `sl2ChevalleyDatum.borelSubgroup K`
if and only if its $(1, 0)$-entry vanishes (i.e., it is upper triangular). -/
theorem sl2ChevalleyDatum_mem_borelSubgroup_iff (K : Type*) [Field K]
    (g : sl2ChevalleyDatum.points K) :
    g ∈ sl2ChevalleyDatum.borelSubgroup K ↔
      (sl2PointsMulEquivSL2 K g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
  constructor
  · intro hg
    let P : Subgroup (sl2ChevalleyDatum.points K) := (GL2Borel K).comap
      (Matrix.SpecialLinearGroup.toGL.comp (sl2PointsMulEquivSL2 K).toMonoidHom)
    have hP : ∀ x, x ∈ P ↔ sl2Mat x 1 0 = 0 := fun x ↦ by
      change sl2GL x ∈ GL2Borel K ↔ _; exact GL2Borel.mem_iff
    have hle : sl2ChevalleyDatum.borelSubgroup K ≤ P := by
      rw [ChevalleyDatum.borelSubgroup_le_iff]; refine ⟨fun γ hγ u ↦ ?_, fun s ↦ ?_⟩
      · rw [(sl2_mem_posRoots_iff γ).mp hγ, hP]
        have hm := coe_sl2ChevalleyDatum_rootSubgroupPoints_pos (Multiplicative.toAdd u)
        exact (congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) hm).trans (by simp)
      · rw [hP, coe_sl2ChevalleyDatum_torusPoints]; simp
    exact (hP g).mp (hle hg)
  · intro h10
    have h10' : sl2Mat g 1 0 = 0 := h10
    have hdet : sl2Mat g 0 0 * sl2Mat g 1 1 = 1 := by
      have hd := sl2_det_eq_one g; rw [Matrix.det_fin_two, h10', mul_zero, sub_zero] at hd; exact hd
    have ha0 : sl2Mat g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    let a : Kˣ := Units.mk0 _ ha0
    have hd_eq : sl2Mat g 1 1 = (a⁻¹ : Kˣ) :=
      mul_left_cancel₀ ha0 (by rw [hdet]; exact (mul_inv_cancel₀ ha0).symm)
    let u := sl2ChevalleyDatum.rootSubgroupPoints
      ((TauCeti.DynkinType.A 1).simpleIndex validA1 idx0) K
      (Multiplicative.ofAdd (sl2Mat g 0 1 * (a : K)))
    let t := sl2ChevalleyDatum.torusPoints K (fun _ ↦ a)
    have hprod : u * t = g := by
      apply (sl2PointsMulEquivSL2 K).injective; apply Subtype.ext; ext i j
      change (sl2Mat u * sl2Mat t) i j = sl2Mat g i j
      rw [coe_sl2ChevalleyDatum_rootSubgroupPoints_pos, coe_sl2ChevalleyDatum_torusPoints]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h10', hd_eq, a, mul_inv_cancel_right₀ ha0]
    rw [← hprod]
    exact Subgroup.mul_mem _ (sl2ChevalleyDatum.positivePoints_le_borelSubgroup K
      (sl2ChevalleyDatum.rootSubgroupPoints_mem_positivePoints K
        ((sl2_mem_posRoots_iff _).mpr rfl) _))
      (sl2ChevalleyDatum.range_torusPoints_le_borelSubgroup K ⟨fun _ ↦ a, rfl⟩)

/-- Over any field $K$, the standard parabolic subgroup of `sl2ChevalleyDatum` for `Set.univ` is
the entire group `sl2ChevalleyDatum.points K`. -/
theorem sl2ChevalleyDatum_standardParabolic_univ (K : Type*) [Field K] :
    sl2ChevalleyDatum.standardParabolic K Set.univ = ⊤ := by
  rw [eq_top_iff]; intro g _
  by_cases hc : sl2Mat g 1 0 = 0
  · exact sl2ChevalleyDatum.borelSubgroup_le_standardParabolic K Set.univ
      ((sl2ChevalleyDatum_mem_borelSubgroup_iff K g).mpr hc)
  · let pos (r : K) := sl2ChevalleyDatum.rootSubgroupPoints
      ((TauCeti.DynkinType.A 1).simpleIndex validA1 idx0) K (Multiplicative.ofAdd r)
    let neg (r : K) := sl2ChevalleyDatum.rootSubgroupPoints
      ((TauCeti.DynkinType.A 1).negSimpleIndex validA1 idx0) K (Multiplicative.ofAdd r)
    have hpos : ∀ r : K, pos r ∈ sl2ChevalleyDatum.standardParabolic K Set.univ := fun r ↦
      sl2ChevalleyDatum.borelSubgroup_le_standardParabolic K Set.univ
        (sl2ChevalleyDatum.positivePoints_le_borelSubgroup K
          (sl2ChevalleyDatum.rootSubgroupPoints_mem_positivePoints K
            ((sl2_mem_posRoots_iff _).mpr rfl) _))
    let w := pos 1 * neg (-1) * pos 1; let u := pos (-sl2Mat g 0 0 / sl2Mat g 1 0)
    have hw : w ∈ sl2ChevalleyDatum.standardParabolic K Set.univ :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (hpos 1)
        (sl2ChevalleyDatum.rootSubgroupPoints_negSimple_mem_standardParabolic K
          (Set.mem_univ idx0) _)) (hpos 1)
    have hw_mat : sl2Mat w = !![0, 1; -1, 0] := by
      ext r s; change (sl2Mat (pos 1) * sl2Mat (neg (-1)) * sl2Mat (pos 1)) r s = _
      rw [coe_sl2ChevalleyDatum_rootSubgroupPoints_pos,
        coe_sl2ChevalleyDatum_rootSubgroupPoints_neg]
      fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hwug : w * u * g ∈ sl2ChevalleyDatum.standardParabolic K Set.univ := by
      refine sl2ChevalleyDatum.borelSubgroup_le_standardParabolic K Set.univ
        ((sl2ChevalleyDatum_mem_borelSubgroup_iff K _).mpr ?_)
      change (sl2Mat w * sl2Mat u * sl2Mat g) 1 0 = 0
      rw [hw_mat, coe_sl2ChevalleyDatum_rootSubgroupPoints_pos]
      simp [Matrix.mul_apply, Fin.sum_univ_two, div_mul_cancel₀ _ hc]
    rw [show g = u⁻¹ * w⁻¹ * (w * u * g) by group]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hpos _))
      (Subgroup.inv_mem _ hw)) hwug
end Sl2Datum

/-! ### Section 2: Equivariant Identification with $\mathbb{P}^1(K) = \mathrm{OnePoint}\, K$ -/

section ProjectiveLine
private theorem sl2_inv_matrix {K : Type*} [Field K] (g : sl2ChevalleyDatum.points K) :
    sl2Mat g⁻¹ = !![sl2Mat g 1 1, -sl2Mat g 0 1; -sl2Mat g 1 0, sl2Mat g 0 0] := by
  dsimp only [sl2Mat]; rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- Two points $g_1, g_2 \in \mathrm{SL}_2(K)$ represent the same complete flag in
$G(K) / B(K)$ if and only if the $2 \times 2$ determinant of their first columns vanishes. -/
theorem sl2ChevalleyDatum_mk_eq_iff (K : Type*) [Field K]
    (g₁ g₂ : sl2ChevalleyDatum.points K) :
    (g₁ : sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅) =
        (g₂ : sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅) ↔
      (sl2PointsMulEquivSL2 K g₁ : Matrix (Fin 2) (Fin 2) K) 0 0 *
          (sl2PointsMulEquivSL2 K g₂ : Matrix (Fin 2) (Fin 2) K) 1 0 -
        (sl2PointsMulEquivSL2 K g₁ : Matrix (Fin 2) (Fin 2) K) 1 0 *
          (sl2PointsMulEquivSL2 K g₂ : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 := by
  rw [QuotientGroup.eq, sl2ChevalleyDatum.standardParabolic_empty,
    sl2ChevalleyDatum_mem_borelSubgroup_iff]
  have h10 : sl2Mat (g₁⁻¹ * g₂) 1 0 =
      sl2Mat g₁ 0 0 * sl2Mat g₂ 1 0 - sl2Mat g₁ 1 0 * sl2Mat g₂ 0 0 := by
    change (sl2Mat g₁⁻¹ * sl2Mat g₂) 1 0 = _
    rw [sl2_inv_matrix g₁, Matrix.mul_apply, Fin.sum_univ_two]; simp; ring
  exact h10 ▸ Iff.rfl

/-- Canonical $\mathrm{SL}_2(K)$-equivariant bijection identifying the complete flag space
$G(K) / B(K)$ of `sl2ChevalleyDatum` with the projective line `OnePoint K` via
$g B \mapsto g_{0,0} / g_{1,0}$ (and $\infty$ when $g_{1,0} = 0$). -/
def sl2FlagEquivOnePoint (K : Type*) [Field K] :
    (sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅) ≃ OnePoint K := by
  classical
  let toPt : sl2ChevalleyDatum.points K → OnePoint K := fun g ↦
    if sl2Mat g 1 0 = 0 then OnePoint.infty else ((sl2Mat g 0 0 / sl2Mat g 1 0 : K) : OnePoint K)
  let invPt : OnePoint K → sl2Flag K
    | OnePoint.infty => ((1 : sl2ChevalleyDatum.points K) : sl2Flag K)
    | (z : K) => ((sl2MkPoint K z (-1) 1 0 (by ring) : sl2ChevalleyDatum.points K) : sl2Flag K)
  have ha_ne : ∀ g : sl2ChevalleyDatum.points K, sl2Mat g 1 0 = 0 → sl2Mat g 0 0 ≠ 0 :=
    fun g h0 ↦ left_ne_zero_of_mul_eq_one (by
      have hd := sl2_det_eq_one g; rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hd; exact hd)
  have h1_10 : sl2Mat (1 : sl2ChevalleyDatum.points K) 1 0 = 0 := by
    change (1 : Matrix (Fin 2) (Fin 2) K) 1 0 = 0; simp
  refine
    { toFun := Quotient.lift toPt fun g₁ g₂ hrel ↦ by
        have hdet0 : sl2Mat g₁ 0 0 * sl2Mat g₂ 1 0 - sl2Mat g₁ 1 0 * sl2Mat g₂ 0 0 = 0 :=
          (sl2ChevalleyDatum_mk_eq_iff K g₁ g₂).mp (Quotient.sound hrel)
        dsimp only [toPt]
        by_cases h1 : sl2Mat g₁ 1 0 = 0
        · rw [h1, zero_mul, sub_zero] at hdet0
          simp [h1, (mul_eq_zero.mp hdet0).resolve_left (ha_ne g₁ h1)]
        · by_cases h2 : sl2Mat g₂ 1 0 = 0
          · rw [h2, mul_zero, zero_sub, neg_eq_zero] at hdet0
            exact absurd ((mul_eq_zero.mp hdet0).resolve_right (ha_ne g₂ h2)) h1
          · simp only [h1, h2, ↓reduceIte, OnePoint.coe_eq_coe]
            rw [div_eq_div_iff h1 h2]; linear_combination hdet0
      invFun := invPt
      left_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with | H g =>
        change invPt (toPt g) = (g : sl2Flag K); dsimp only [toPt]
        by_cases h10 : sl2Mat g 1 0 = 0
        · simp only [h10, ↓reduceIte, invPt, sl2ChevalleyDatum_mk_eq_iff]
          change sl2Mat 1 0 0 * 0 - sl2Mat 1 1 0 * sl2Mat g 0 0 = 0; rw [h1_10]; ring
        · simp only [h10, ↓reduceIte, invPt, sl2ChevalleyDatum_mk_eq_iff]
          change sl2Mat (sl2MkPoint K (sl2Mat g 0 0 / sl2Mat g 1 0) (-1) 1 0 _) 0 0 *
            sl2Mat g 1 0 - sl2Mat (sl2MkPoint K (sl2Mat g 0 0 / sl2Mat g 1 0) (-1) 1 0 _) 1 0 *
            sl2Mat g 0 0 = 0; simp [div_mul_cancel₀ _ h10]
      right_inv := fun x ↦ by
        cases x with
        | infty => change toPt 1 = OnePoint.infty; simp [toPt, h1_10]
        | coe z => change toPt (sl2MkPoint K z (-1) 1 0 (by ring)) = (z : OnePoint K); simp [toPt] }

/-- Evaluating `sl2FlagEquivOnePoint` on a coset `g B` gives `g • ∞` on `OnePoint K`. -/
@[simp] theorem sl2FlagEquivOnePoint_mk (K : Type*) [Field K] [DecidableEq K]
    (g : sl2ChevalleyDatum.points K) :
    sl2FlagEquivOnePoint K
        (g : sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅) =
      Matrix.SpecialLinearGroup.toGL (sl2PointsMulEquivSL2 K g) •
        (OnePoint.infty : OnePoint K) := by
  rw [OnePoint.smul_infty_eq_ite]
  change @ite _ (sl2Mat g 1 0 = 0) (Classical.propDecidable _) (OnePoint.infty : OnePoint K) _ =
    @ite _ (sl2Mat g 1 0 = 0) _ (OnePoint.infty : OnePoint K) _
  by_cases h : sl2Mat g 1 0 = 0 <;> simp [h]

/-- `sl2FlagEquivOnePoint` is equivariant for the Möbius action on `OnePoint K`. -/
@[simp] theorem sl2FlagEquivOnePoint_smul (K : Type*) [Field K] [DecidableEq K]
    (g : sl2ChevalleyDatum.points K)
    (q : sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅) :
    sl2FlagEquivOnePoint K (g • q) =
      Matrix.SpecialLinearGroup.toGL (sl2PointsMulEquivSL2 K g) •
        sl2FlagEquivOnePoint K q := by
  induction q using QuotientGroup.induction_on with | H x =>
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, sl2FlagEquivOnePoint_mk, sl2FlagEquivOnePoint_mk,
    map_mul, map_mul, mul_smul]

/-- The point at infinity corresponds to the base flag `1 B`. -/
@[simp] theorem sl2FlagEquivOnePoint_symm_infty (K : Type*) [Field K] :
    (sl2FlagEquivOnePoint K).symm OnePoint.infty =
      ((1 : sl2ChevalleyDatum.points K) :
        sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅) := by
  classical
  apply (sl2FlagEquivOnePoint K).injective
  rw [Equiv.apply_symm_apply, sl2FlagEquivOnePoint_mk, map_one, map_one, one_smul]

/-- An affine point `z : K` corresponds to the flag of `!![z, -1; 1, 0]`. -/
theorem sl2FlagEquivOnePoint_symm_coe (K : Type*) [Field K] (z : K) :
    (sl2FlagEquivOnePoint K).symm (z : OnePoint K) =
      ((sl2PointsMulEquivSL2 K).symm
          ⟨!![z, -1; 1, 0], by rw [Matrix.det_fin_two]; simp⟩ :
        sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅) := (rfl)
end ProjectiveLine

/-! ### Section 3: Popov Base Cases for Type $A_1$ (under standard Lean axioms) -/

section PopovBaseCases
private theorem compl_singleton_zero_A1 :
    ({(0 : Fin 1)}ᶜ : Set (Fin (TauCeti.DynkinType.A 1).rank)) = ∅ := by
  ext i; rw [eq_idx0 i]; exact ⟨fun h ↦ h rfl, False.elim⟩

private def sl2LowerUnipotent (K : Type*) [Field K] (t : K) : sl2ChevalleyDatum.points K :=
  sl2MkPoint K 1 0 t 1 (by ring)

@[simp] private theorem coe_sl2LowerUnipotent (K : Type*) [Field K] (t : K) :
    sl2Mat (sl2LowerUnipotent K t) = !![1, 0; t, 1] := coe_sl2MkPoint 1 0 t 1 (by ring)

private theorem sl2LowerUnipotent_zero (K : Type*) [Field K] : sl2LowerUnipotent K 0 = 1 := by
  apply (sl2PointsMulEquivSL2 K).injective; apply Subtype.ext; ext i j
  change sl2Mat (sl2LowerUnipotent K 0) i j = (1 : Matrix (Fin 2) (Fin 2) K) i j
  rw [coe_sl2LowerUnipotent]; fin_cases i <;> fin_cases j <;> simp

private theorem sl2_mk_ne_mul_lowerUnipotent {K : Type*} [Field K]
    (g : sl2ChevalleyDatum.points K) {t : K} (ht : t ≠ 0) :
    (g : sl2Flag K) ≠ ((g * sl2LowerUnipotent K t : sl2ChevalleyDatum.points K) : sl2Flag K) := by
  intro h
  rw [QuotientGroup.eq, sl2ChevalleyDatum.standardParabolic_empty,
    sl2ChevalleyDatum_mem_borelSubgroup_iff, show g⁻¹ * (g * sl2LowerUnipotent K t) =
      sl2LowerUnipotent K t by group] at h
  change sl2Mat (sl2LowerUnipotent K t) 1 0 = 0 at h
  rw [coe_sl2LowerUnipotent] at h; exact ht (by simpa using h)

private theorem smul_eq_self_of_three_fixed_points {K : Type*} [Field K] [DecidableEq K]
    {g : Matrix.GeneralLinearGroup (Fin 2) K} {x y z : OnePoint K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : g • x = x) (hy : g • y = y) (hz : g • z = z) (w : OnePoint K) : g • w = w := by
  obtain ⟨m, hm0, hm1, hminf⟩ := OnePoint.exists_smul_zero_one_infty_eq hxy hxz hyz
  have hfix : ∀ u : OnePoint K, g • (m • u) = m • u → (m⁻¹ * g * m) • u = u :=
    fun u hu ↦ by rw [mul_smul, mul_smul, hu, inv_smul_smul]
  have hcenter := mem_center_of_smul_zero_one_infty_eq_self
    (hfix _ (hm0.symm ▸ hx)) (hfix _ (hm1.symm ▸ hy)) (hfix _ (hminf.symm ▸ hz))
  have hgcenter : g ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) := by
    rw [Subgroup.mem_center_iff] at hcenter ⊢; intro a
    rw [← show m * (m⁻¹ * a * m * (m⁻¹ * g * m)) * m⁻¹ = a * g by group,
      ← show m * (m⁻¹ * g * m * (m⁻¹ * a * m)) * m⁻¹ = g * a by group,
      hcenter (m⁻¹ * a * m)]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hgcenter
  obtain ⟨u, rfl⟩ := hgcenter; exact scalar_smul_onePoint_eq_self u w

private theorem isOpen_pointsTuple_principal {K : Type*} [Field K] {m : ℕ}
    (f : MvPolynomial (Fin m × Fin 2 × Fin 2) K) :
    @IsOpen _ (sl2ChevalleyDatum.pointsTupleTopology K m)
      {g | MvPolynomial.eval (fun p ↦ sl2Mat (g p.1) p.2.1 p.2.2) f ≠ 0} := by
  let _ := MatrixTupleZariski.topology 2 m K; rw [sl2ChevalleyDatum.pointsTupleTopology_def]
  change @IsOpen _ (TopologicalSpace.induced (fun (g : Fin m → sl2ChevalleyDatum.points K) k ↦
    sl2Mat (g k)) (MatrixTupleZariski.topology 2 m K)) _
  exact isOpen_induced_iff.mpr ⟨_, MatrixTupleZariski.isOpen_principal f, rfl⟩

private theorem exists_curve_mem_of_isOpen_pointsTuple_notMem {K : Type*} [Field K] [Infinite K]
    {m : ℕ} (k : Fin m) {U : Set (Fin m → sl2ChevalleyDatum.points K)}
    (hU : @IsOpen _ (sl2ChevalleyDatum.pointsTupleTopology K m) U)
    {g : Fin m → sl2ChevalleyDatum.points K} (hg : g ∈ U) (S : Finset K) :
    ∃ t : K, t ∉ S ∧ Function.update g k (g k * sl2LowerUnipotent K t) ∈ U := by
  classical
  let _ := MatrixTupleZariski.topology 2 m K
  let coeMat (h : Fin m → sl2ChevalleyDatum.points K) (i : Fin m) : Matrix (Fin 2) (Fin 2) K :=
    sl2Mat (h i)
  have hU' : @IsOpen _ (TopologicalSpace.induced coeMat (MatrixTupleZariski.topology 2 m K)) U := by
    rw [sl2ChevalleyDatum.pointsTupleTopology_def K m] at hU; exact hU
  rcases isOpen_induced_iff.mp hU' with ⟨V, hV, rfl⟩
  rcases MatrixTupleZariski.isClosed_iff_exists_zeroLocus.mp
    (isClosed_compl_iff.mpr hV) with ⟨Z, hZ⟩
  have hnot : coeMat g ∉ Vᶜ := fun hc ↦ hc hg
  rw [hZ] at hnot; simp only [Set.mem_ofPred_eq, not_forall] at hnot
  rcases hnot with ⟨f, hfZ, hfne⟩
  let γ (t : K) := Function.update g k (g k * sl2LowerUnipotent K t)
  let coordPoly (p : Fin m × Fin 2 × Fin 2) : Polynomial K :=
    if p.1 = k then
      if p.2.2 = 0 then Polynomial.C (coeMat g k p.2.1 0) + Polynomial.C (coeMat g k p.2.1 1) *
        Polynomial.X else Polynomial.C (coeMat g k p.2.1 1)
    else Polynomial.C (coeMat g p.1 p.2.1 p.2.2)
  have hcoord : ∀ (t : K) (p : Fin m × Fin 2 × Fin 2),
      Polynomial.eval t (coordPoly p) = coeMat (γ t) p.1 p.2.1 p.2.2 := by
    intro t ⟨i, r, c⟩; dsimp only [coordPoly]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte, γ, coeMat, Function.update_self]
      change _ = (sl2Mat (g i) * sl2Mat (sl2LowerUnipotent K t)) r c
      rw [coe_sl2LowerUnipotent]; fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [hik, ↓reduceIte, γ, coeMat, Function.update_of_ne hik, Polynomial.eval_C]
  let P : Polynomial K := MvPolynomial.eval₂Hom Polynomial.C coordPoly f
  have hP : ∀ t : K, Polynomial.eval t P =
      MvPolynomial.eval (fun p ↦ coeMat (γ t) p.1 p.2.1 p.2.2) f := fun t ↦ by
    have hcomp : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C coordPoly) =
        MvPolynomial.eval (fun p ↦ coeMat (γ t) p.1 p.2.1 p.2.2) :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun p ↦ by simpa using hcoord t p)
    exact RingHom.congr_fun hcomp f
  have hγ0 : γ 0 = g := funext fun i ↦ by
    dsimp only [γ]; by_cases hik : i = k
    · subst hik; rw [sl2LowerUnipotent_zero, mul_one, Function.update_self]
    · rw [Function.update_of_ne hik]
  have hPne : P ≠ 0 := fun h0 ↦ hfne (by rw [← hγ0, ← hP 0, h0, Polynomial.eval_zero])
  obtain ⟨t, ht⟩ := (S.finite_toSet.union P.roots.toFinset.finite_toSet).exists_notMem
  simp only [Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots hPne, Polynomial.IsRoot.def, not_or] at ht
  refine ⟨t, ht.1, by_contra fun hnotV ↦ ?_⟩
  have hmemVc : coeMat (γ t) ∈ Vᶜ := hnotV
  rw [hZ] at hmemVc; exact ht.2 ((hP t).trans (hmemVc f hfZ))

private theorem exists_nonzero_curve_mem_of_isOpen_pointsTuple {K : Type*} [Field K] [Infinite K]
    {m : ℕ} (k : Fin m) {U : Set (Fin m → sl2ChevalleyDatum.points K)}
    (hU : @IsOpen _ (sl2ChevalleyDatum.pointsTupleTopology K m) U)
    {g : Fin m → sl2ChevalleyDatum.points K} (hg : g ∈ U) :
    ∃ t : K, t ≠ 0 ∧ Function.update g k (g k * sl2LowerUnipotent K t) ∈ U := by
  simpa using exists_curve_mem_of_isOpen_pointsTuple_notMem k hU hg {0}

private theorem linear_root_avoid {K : Type*} [Field K] (c₁ c₀ t : K)
    (h : c₁ ≠ 0 ∨ c₀ ≠ 0) (ht : t ≠ -c₀ / c₁) :
    c₁ * t + c₀ ≠ 0 := by
  intro heq
  rcases eq_or_ne c₁ 0 with rfl | hc1
  · simp only [zero_mul, zero_add] at heq
    exact h.resolve_left (fun h0 ↦ h0 rfl) heq
  · exact ht (eq_div_of_mul_eq hc1 (by linear_combination heq))

private noncomputable def sl2BadInfty {K : Type*} [Field K]
    (g : sl2ChevalleyDatum.points K) : K :=
  -(sl2Mat g 1 0) / sl2Mat g 1 1

private theorem sl2Mat_mul_lowerUnipotent_10_ne_zero {K : Type*} [Field K]
    (g : sl2ChevalleyDatum.points K) {t : K} (ht : t ≠ sl2BadInfty g) :
    sl2Mat (g * sl2LowerUnipotent K t) 1 0 ≠ 0 := by
  have h10 : sl2Mat (g * sl2LowerUnipotent K t) 1 0 = sl2Mat g 1 1 * t + sl2Mat g 1 0 := by
    change (sl2Mat g * sl2Mat (sl2LowerUnipotent K t)) 1 0 = _
    rw [coe_sl2LowerUnipotent]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [h10]
  refine linear_root_avoid (sl2Mat g 1 1) (sl2Mat g 1 0) t ?_ ht
  by_contra h
  rw [not_or, not_ne_iff, not_ne_iff] at h
  have hd := sl2_det_eq_one g
  rw [Matrix.det_fin_two, h.1, h.2, mul_zero, mul_zero, sub_zero] at hd
  exact zero_ne_one hd

private noncomputable def sl2BadEq {K : Type*} [Field K]
    (a g : sl2ChevalleyDatum.points K) : K :=
  -(sl2Mat a 0 0 * sl2Mat g 1 0 - sl2Mat a 1 0 * sl2Mat g 0 0) /
    (sl2Mat a 0 0 * sl2Mat g 1 1 - sl2Mat a 1 0 * sl2Mat g 0 1)

private theorem sl2_mk_ne_mul_lowerUnipotent_of_ne {K : Type*} [Field K]
    (a g : sl2ChevalleyDatum.points K) {t : K} (ht : t ≠ sl2BadEq a g) :
    (a : sl2Flag K) ≠ ((g * sl2LowerUnipotent K t : sl2ChevalleyDatum.points K) : sl2Flag K) := by
  rw [ne_eq, sl2ChevalleyDatum_mk_eq_iff]
  have h00 : sl2Mat (g * sl2LowerUnipotent K t) 0 0 = sl2Mat g 0 0 + sl2Mat g 0 1 * t := by
    change (sl2Mat g * sl2Mat (sl2LowerUnipotent K t)) 0 0 = _
    rw [coe_sl2LowerUnipotent]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : sl2Mat (g * sl2LowerUnipotent K t) 1 0 = sl2Mat g 1 0 + sl2Mat g 1 1 * t := by
    change (sl2Mat g * sl2Mat (sl2LowerUnipotent K t)) 1 0 = _
    rw [coe_sl2LowerUnipotent]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  change sl2Mat a 0 0 * sl2Mat (g * sl2LowerUnipotent K t) 1 0 -
      sl2Mat a 1 0 * sl2Mat (g * sl2LowerUnipotent K t) 0 0 ≠ 0
  rw [h00, h10]
  have hlin : sl2Mat a 0 0 * (sl2Mat g 1 0 + sl2Mat g 1 1 * t) -
      sl2Mat a 1 0 * (sl2Mat g 0 0 + sl2Mat g 0 1 * t) =
      (sl2Mat a 0 0 * sl2Mat g 1 1 - sl2Mat a 1 0 * sl2Mat g 0 1) * t +
        (sl2Mat a 0 0 * sl2Mat g 1 0 - sl2Mat a 1 0 * sl2Mat g 0 0) := by ring
  rw [hlin]
  refine linear_root_avoid _ _ t ?_ ht
  have ha : sl2Mat a 0 0 ≠ 0 ∨ sl2Mat a 1 0 ≠ 0 := by
    by_contra h
    rw [not_or, not_ne_iff, not_ne_iff] at h
    have hd := sl2_det_eq_one a
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, mul_zero, sub_zero] at hd
    exact zero_ne_one hd
  have hg : sl2Mat g 0 0 * sl2Mat g 1 1 - sl2Mat g 0 1 * sl2Mat g 1 0 = 1 := by
    have hd := sl2_det_eq_one g; rwa [Matrix.det_fin_two] at hd
  by_contra h
  rw [not_or, not_ne_iff, not_ne_iff] at h
  rcases h with ⟨h1, h0⟩
  have ha0 : sl2Mat a 0 0 = 0 := by
    linear_combination sl2Mat g 0 0 * h1 - sl2Mat g 0 1 * h0 - sl2Mat a 0 0 * hg
  have ha1 : sl2Mat a 1 0 = 0 := by
    linear_combination sl2Mat g 1 0 * h1 - sl2Mat g 1 1 * h0 - sl2Mat a 1 0 * hg
  exact ha.elim (fun hh ↦ hh ha0) (fun hh ↦ hh ha1)

private theorem exists_orbit_update_ne_of_isOpen_flagTuple {K : Type*} [Field K] [Infinite K]
    {G : Type*} [Group G] [MulAction G (sl2Flag K)] {m : ℕ} {x : Fin m → sl2Flag K}
    (hx : @IsOpen _ (sl2ChevalleyDatum.flagTupleTopology K ∅ m) (MulAction.orbit G x))
    (k : Fin m) : ∃ (h : G) (y : sl2Flag K), y ≠ x k ∧ h • x = Function.update x k y := by
  classical
  rw [sl2ChevalleyDatum.isOpen_flagTupleTopology_iff] at hx
  choose g hg using fun a : Fin m ↦ QuotientGroup.mk_surjective (x a)
  have hgU : g ∈ (fun p : Fin m → sl2ChevalleyDatum.points K ↦
      fun a ↦ (p a : sl2Flag K)) ⁻¹' MulAction.orbit G x := by
    change (fun a ↦ (g a : sl2Flag K)) ∈ MulAction.orbit G x
    rw [show (fun a ↦ (g a : sl2Flag K)) = x from funext hg]; exact MulAction.mem_orbit_self x
  obtain ⟨t, ht0, htmem⟩ := exists_nonzero_curve_mem_of_isOpen_pointsTuple k hx hgU
  rcases MulAction.mem_orbit_iff.mp htmem with ⟨h, hh⟩
  refine ⟨h, ((g k * sl2LowerUnipotent K t : sl2ChevalleyDatum.points K) : sl2Flag K),
    (hg k ▸ sl2_mk_ne_mul_lowerUnipotent (g k) ht0).symm, funext fun i ↦ ?_⟩
  have hi := congrFun hh i
  by_cases hik : i = k
  · subst hik; simp only [Pi.smul_apply, Function.update_self] at hi ⊢; exact hi
  · simp only [Pi.smul_apply, Function.update_of_ne hik, hg i] at hi ⊢; exact hi

private theorem ne_of_isOpen_orbit_flagTuple {K : Type*} [Field K] [Infinite K]
    {G : Type*} [Group G] [MulAction G (sl2Flag K)] {m : ℕ} {x : Fin m → sl2Flag K}
    (hx : @IsOpen _ (sl2ChevalleyDatum.flagTupleTopology K ∅ m) (MulAction.orbit G x))
    {i j : Fin m} (hij : i ≠ j) : x i ≠ x j := fun heq ↦ by
  obtain ⟨h, y, hy, hh⟩ := exists_orbit_update_ne_of_isOpen_flagTuple hx j
  have hi := congrFun hh i; have hj := congrFun hh j
  simp only [Pi.smul_apply, Function.update_of_ne hij, Function.update_self] at hi hj
  exact hy (by rw [← hj, ← heq, hi, heq])

/-- Over any algebraically closed field $K$, `sl2ChevalleyDatum` acts generically $3$-transitively
on $(\mathrm{SL}_2(K) / B(K))^3$. -/
theorem sl2ChevalleyDatum_isGenericallyTransitiveOnFlag_three (K : Type*) [Field K]
    [IsAlgClosed K] :
    IsGenericallyTransitiveOnFlag sl2ChevalleyDatum K ({(0 : Fin 1)}ᶜ) 3 := by
  classical
  rw [compl_singleton_zero_A1]; let e := sl2FlagEquivOnePoint K
  let x : Fin 3 → sl2Flag K := fun i ↦ e.symm ((OnePoint.zeroOneInftyTriple K : Fin 3 → _) i)
  refine ⟨x, ?_, ?_⟩
  · have horb : MulAction.orbit (sl2ChevalleyDatum.points K) x =
        {y : Fin 3 → sl2Flag K | y 0 ≠ y 1 ∧ y 0 ≠ y 2 ∧ y 1 ≠ y 2} := by
      ext y; simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]; constructor
      · rintro ⟨g, rfl⟩
        have hi : Function.Injective (fun q : sl2Flag K ↦ g • q) := (MulAction.bijective g).1
        have hx : Function.Injective x := e.symm.injective.comp (OnePoint.zeroOneInftyTriple K).2
        exact ⟨hi.ne (hx.ne (by decide)), hi.ne (hx.ne (by decide)), hi.ne (hx.ne (by decide))⟩
      · rintro ⟨h01, h02, h12⟩
        have hpinj : Function.Injective (fun i : Fin 3 ↦ e (y i)) := fun i j hij ↦ by
          have hyij : y i = y j := e.injective hij; fin_cases i <;> fin_cases j <;> simp_all
        obtain ⟨gPSL, hgPSL, -⟩ := OnePoint.existsUnique_psl_smul_zeroOneInftyTriple_eq hpinj
        obtain ⟨gSL, rfl⟩ := QuotientGroup.mk_surjective gPSL
        refine ⟨(sl2PointsMulEquivSL2 K).symm gSL, funext fun i ↦ e.injective ?_⟩
        rw [Pi.smul_apply, sl2FlagEquivOnePoint_smul, MulEquiv.apply_symm_apply]
        simpa [x, e] using congrFun hgPSL i
    let d : Fin 3 → Fin 3 → MvPolynomial (Fin 3 × Fin 2 × Fin 2) K := fun i j ↦
      MvPolynomial.X (i, 0, 0) * MvPolynomial.X (j, 1, 0) -
        MvPolynomial.X (i, 1, 0) * MvPolynomial.X (j, 0, 0)
    rw [horb, sl2ChevalleyDatum.isOpen_flagTupleTopology_iff]
    convert isOpen_pointsTuple_principal (d 0 1 * d 0 2 * d 1 2) using 1
    ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_sub, MvPolynomial.eval_X,
      mul_ne_zero_iff, ne_eq, sl2ChevalleyDatum_mk_eq_iff, d]; tauto
  · have horb : MulAction.orbit (sl2ChevalleyDatum.points K) x =
        {y : Fin 3 → sl2Flag K | y 0 ≠ y 1 ∧ y 0 ≠ y 2 ∧ y 1 ≠ y 2} := by
      ext y; simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]; constructor
      · rintro ⟨g, rfl⟩
        have hi : Function.Injective (fun q : sl2Flag K ↦ g • q) := (MulAction.bijective g).1
        have hx : Function.Injective x := e.symm.injective.comp (OnePoint.zeroOneInftyTriple K).2
        exact ⟨hi.ne (hx.ne (by decide)), hi.ne (hx.ne (by decide)), hi.ne (hx.ne (by decide))⟩
      · rintro ⟨h01, h02, h12⟩
        have hpinj : Function.Injective (fun i : Fin 3 ↦ e (y i)) := fun i j hij ↦ by
          have hyij : y i = y j := e.injective hij; fin_cases i <;> fin_cases j <;> simp_all
        obtain ⟨gPSL, hgPSL, -⟩ := OnePoint.existsUnique_psl_smul_zeroOneInftyTriple_eq hpinj
        obtain ⟨gSL, rfl⟩ := QuotientGroup.mk_surjective gPSL
        refine ⟨(sl2PointsMulEquivSL2 K).symm gSL, funext fun i ↦ e.injective ?_⟩
        rw [Pi.smul_apply, sl2FlagEquivOnePoint_smul, MulEquiv.apply_symm_apply]
        simpa [x, e] using congrFun hgPSL i
    let _ : TopologicalSpace (Fin 3 → sl2Flag K) := sl2ChevalleyDatum.flagTupleTopology K ∅ 3
    rw [horb, dense_iff_inter_open]
    intro V hV ⟨y, hyV⟩
    rw [sl2ChevalleyDatum.isOpen_flagTupleTopology_iff] at hV
    choose g hg using fun a : Fin 3 ↦ QuotientGroup.mk_surjective (y a)
    have hgV : g ∈ (fun p : Fin 3 → sl2ChevalleyDatum.points K ↦
        fun a ↦ (p a : sl2Flag K)) ⁻¹' V := by
      change (fun a ↦ (g a : sl2Flag K)) ∈ V
      rwa [show (fun a ↦ (g a : sl2Flag K)) = y from funext hg]
    obtain ⟨t₁, ht₁, hg₁⟩ := exists_curve_mem_of_isOpen_pointsTuple_notMem (K := K) 1 hV hgV
      {sl2BadEq (g 0) (g 1)}
    let g₁ := Function.update g 1 (g 1 * sl2LowerUnipotent K t₁)
    obtain ⟨t₂, ht₂, hg₂⟩ := exists_curve_mem_of_isOpen_pointsTuple_notMem (K := K) 2 hV hg₁
      {sl2BadEq (g₁ 0) (g₁ 2), sl2BadEq (g₁ 1) (g₁ 2)}
    let g₂ := Function.update g₁ 2 (g₁ 2 * sl2LowerUnipotent K t₂)
    refine ⟨fun a ↦ (g₂ a : sl2Flag K), hg₂, ?_, ?_, ?_⟩
    · change (g₂ 0 : sl2Flag K) ≠ (g₂ 1 : sl2Flag K)
      have hg0 : g₂ 0 = g 0 := by simp [g₂, g₁]
      have hg1 : g₂ 1 = g 1 * sl2LowerUnipotent K t₁ := by simp [g₂, g₁]
      rw [hg0, hg1]
      exact sl2_mk_ne_mul_lowerUnipotent_of_ne (g 0) (g 1) (by simpa using ht₁)
    · change (g₂ 0 : sl2Flag K) ≠ (g₂ 2 : sl2Flag K)
      have hg0 : g₂ 0 = g₁ 0 := by simp [g₂]
      have hg2 : g₂ 2 = g₁ 2 * sl2LowerUnipotent K t₂ := by simp [g₂]
      rw [hg0, hg2]
      exact sl2_mk_ne_mul_lowerUnipotent_of_ne (g₁ 0) (g₁ 2) (fun h ↦ ht₂ (by simp [h]))
    · change (g₂ 1 : sl2Flag K) ≠ (g₂ 2 : sl2Flag K)
      have hg1 : g₂ 1 = g₁ 1 := by simp [g₂]
      have hg2 : g₂ 2 = g₁ 2 * sl2LowerUnipotent K t₂ := by simp [g₂]
      rw [hg1, hg2]
      exact sl2_mk_ne_mul_lowerUnipotent_of_ne (g₁ 1) (g₁ 2) (fun h ↦ ht₂ (by simp [h]))

/-- Over any infinite field $K$, `sl2ChevalleyDatum` is NOT generically $4$-transitive on
$(\mathrm{SL}_2(K) / B(K))^4$. -/
theorem sl2ChevalleyDatum_not_isGenericallyTransitiveOnFlag_four (K : Type*) [Field K]
    [Infinite K] :
    ¬ IsGenericallyTransitiveOnFlag sl2ChevalleyDatum K ({(0 : Fin 1)}ᶜ) 4 := by
  classical
  rw [compl_singleton_zero_A1]; rintro ⟨x, hx, _⟩; let e := sl2FlagEquivOnePoint K
  obtain ⟨h, y, hy, hh⟩ := exists_orbit_update_ne_of_isOpen_flagTuple hx 3
  have hfix : ∀ i : Fin 3, sl2GL h • e (x i.castSucc) = e (x i.castSucc) := fun i ↦ by
    have hi := congrFun hh i.castSucc
    have hne : i.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last i).ne
    simp only [Pi.smul_apply, Function.update_of_ne hne] at hi
    rw [← sl2FlagEquivOnePoint_smul, hi]
  have h3fix : sl2GL h • e (x 3) = e (x 3) := smul_eq_self_of_three_fixed_points
    (e.injective.ne (ne_of_isOpen_orbit_flagTuple hx (by decide)))
    (e.injective.ne (ne_of_isOpen_orbit_flagTuple hx (by decide)))
    (e.injective.ne (ne_of_isOpen_orbit_flagTuple hx (by decide)))
    (hfix 0) (hfix 1) (hfix 2) (e (x 3))
  have h3 := congrArg e (congrFun hh 3)
  simp only [Pi.smul_apply, Function.update_self, sl2FlagEquivOnePoint_smul, e] at h3
  exact hy (e.injective (h3.symm.trans h3fix))

/-- Popov's exact classification for type $A_1$: over an algebraically closed field $K$,
`sl2ChevalleyDatum` is generically $n$-transitive on $(\mathrm{SL}_2(K) / B(K))^n$ if and only if
$n \le 2$ or $(A_1, n, 1)$ lies in Popov's maximal-parabolic table (equivalently $n \le 3$). -/
theorem sl2ChevalleyDatum_isGenericallyTransitiveOnFlag_iff (K : Type*) [Field K]
    [IsAlgClosed K] (n : ℕ) :
    IsGenericallyTransitiveOnFlag sl2ChevalleyDatum K ({(0 : Fin 1)}ᶜ) n ↔
      n ≤ 2 ∨ (TauCeti.DynkinType.A 1).InPopovMaximalParabolicTable n 1 := by
  rw [inPopovMaximalParabolicTable_A_one_iff]
  refine ⟨fun hn ↦ by_contra fun hgt ↦
    sl2ChevalleyDatum_not_isGenericallyTransitiveOnFlag_four K
      (isGenericallyTransitiveOnFlag_mono_nat sl2ChevalleyDatum (by omega) hn), fun hle ↦
    isGenericallyTransitiveOnFlag_mono_nat sl2ChevalleyDatum (by omega)
      (sl2ChevalleyDatum_isGenericallyTransitiveOnFlag_three K)⟩

/-- Over an algebraically closed field $K$, the generic transitivity degree of
$\mathrm{SL}_2(K) / B(K)$ is exactly $3$. -/
theorem sl2ChevalleyDatum_flagGenericTransitivityDeg (K : Type*) [Field K] [IsAlgClosed K] :
    flagGenericTransitivityDeg sl2ChevalleyDatum K ({(0 : Fin 1)}ᶜ) = 3 := by
  refine le_antisymm ?_ (le_flagGenericTransitivityDeg sl2ChevalleyDatum K
    (sl2ChevalleyDatum_isGenericallyTransitiveOnFlag_three K))
  rw [flagGenericTransitivityDeg_le_iff]; intro n hn
  rw [sl2ChevalleyDatum_isGenericallyTransitiveOnFlag_iff,
    inPopovMaximalParabolicTable_A_one_iff] at hn
  exact_mod_cast (by omega : n ≤ 3)
end PopovBaseCases

/-! ### Section 4: Littelmann--Stembridge Base Cases and Sharpness Witnesses
(under standard Lean axioms) -/

section LittelmannStembridgeWitnesses
private theorem sl2Borel_smul_infty {K : Type*} [Field K] [DecidableEq K]
    (b : sl2ChevalleyDatum.borelSubgroup K) :
    sl2GL b.1 • (OnePoint.infty : OnePoint K) = OnePoint.infty :=
  OnePoint.smul_infty_eq_self_iff.mpr ((sl2ChevalleyDatum_mem_borelSubgroup_iff K b.1).mp b.2)

private def sl2BorelMk {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) :
    sl2ChevalleyDatum.borelSubgroup K :=
  ⟨sl2MkPoint K a b 0 a⁻¹ (by rw [mul_inv_cancel₀ ha]; ring),
    (sl2ChevalleyDatum_mem_borelSubgroup_iff K _).mpr (by
      change sl2Mat (sl2MkPoint K a b 0 a⁻¹ _) 1 0 = 0; simp)⟩

private theorem sl2BorelMk_smul_coe {K : Type*} [Field K] [DecidableEq K]
    (a b z : K) (ha : a ≠ 0) :
    sl2GL (sl2BorelMk a b ha).1 • (z : OnePoint K) =
      (((a * z + b) / a⁻¹ : K) : OnePoint K) := by
  have hbmat : (sl2GL (sl2BorelMk a b ha).1 : Matrix (Fin 2) (Fin 2) K) = !![a, b; 0, a⁻¹] :=
    coe_sl2MkPoint a b 0 a⁻¹ (by rw [mul_inv_cancel₀ ha]; ring)
  rw [OnePoint.smul_some_eq_ite]
  change (if (sl2GL (sl2BorelMk a b ha).1 : Matrix (Fin 2) (Fin 2) K) 1 0 * z +
    (sl2GL (sl2BorelMk a b ha).1 : Matrix (Fin 2) (Fin 2) K) 1 1 = 0 then _ else _) = _
  rw [hbmat]; simp [inv_ne_zero ha]

private theorem exists_sl2Borel_smul_zero_one_eq {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] {z₁ z₂ : K} (hne : z₁ ≠ z₂) :
    ∃ b : sl2ChevalleyDatum.borelSubgroup K,
      sl2GL b.1 • ((0 : K) : OnePoint K) = (z₁ : OnePoint K) ∧
      sl2GL b.1 • ((1 : K) : OnePoint K) = (z₂ : OnePoint K) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z₂ - z₁) two_pos
  have ha0 : a ≠ 0 := fun h0 ↦
    sub_ne_zero.mpr hne.symm (by rw [h0, zero_pow two_ne_zero] at ha; exact ha.symm)
  refine ⟨sl2BorelMk a (z₁ * a⁻¹) ha0, ?_, ?_⟩
  · rw [sl2BorelMk_smul_coe]; simp [div_eq_mul_inv, inv_mul_cancel_right₀ ha0]
  · rw [sl2BorelMk_smul_coe]; congr 1; field_simp [ha0]; linear_combination ha

private theorem exists_sl2Borel_smul_zero_eq {K : Type*} [Field K] [DecidableEq K] (z : K) :
    ∃ b : sl2ChevalleyDatum.borelSubgroup K,
      sl2GL b.1 • ((0 : K) : OnePoint K) = (z : OnePoint K) :=
  ⟨sl2BorelMk 1 z one_ne_zero, by rw [sl2BorelMk_smul_coe]; simp⟩

/-- Over an algebraically closed field $K$, the Borel subgroup of `sl2ChevalleyDatum` has a dense
open diagonal orbit on the double complete flag space $(G(K) / B(K)) \times (G(K) / B(K))$. -/
theorem sl2ChevalleyDatum_hasOpenBorelDoubleFlagOrbit (K : Type*) [Field K] [IsAlgClosed K] :
    HasOpenBorelDoubleFlagOrbit sl2ChevalleyDatum K ∅ ∅ := by
  classical
  let e := sl2FlagEquivOnePoint K
  let x : sl2Flag K × sl2Flag K := (e.symm ((0 : K) : OnePoint K), e.symm ((1 : K) : OnePoint K))
  have horb : MulAction.orbit (sl2ChevalleyDatum.borelSubgroup K) x =
      {y | e y.1 ≠ OnePoint.infty ∧ e y.2 ≠ OnePoint.infty ∧ y.1 ≠ y.2} := by
    ext y; simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨b, rfl⟩
      have hi : Function.Injective (fun p : OnePoint K ↦ sl2GL b.1 • p) :=
        (MulAction.bijective _).1
      refine ⟨?_, ?_, (MulAction.bijective b.1).1.ne (e.symm.injective.ne (by simp))⟩
      · rw [Prod.smul_fst, Subgroup.smul_def, sl2FlagEquivOnePoint_smul, ← sl2Borel_smul_infty b]
        exact hi.ne (by simp [x, e])
      · rw [Prod.smul_snd, Subgroup.smul_def, sl2FlagEquivOnePoint_smul, ← sl2Borel_smul_infty b]
        exact hi.ne (by simp [x, e])
    · rcases y with ⟨y₁, y₂⟩; rintro ⟨h1, h2, hne⟩
      obtain ⟨z₁, hz₁⟩ : ∃ z₁ : K, e y₁ = (z₁ : OnePoint K) := by
        cases h : e y₁ with | infty => exact absurd h h1 | coe z₁ => exact ⟨z₁, rfl⟩
      obtain ⟨z₂, hz₂⟩ : ∃ z₂ : K, e y₂ = (z₂ : OnePoint K) := by
        cases h : e y₂ with | infty => exact absurd h h2 | coe z₂ => exact ⟨z₂, rfl⟩
      obtain ⟨b, hb0, hb1⟩ := exists_sl2Borel_smul_zero_one_eq
        (fun heq : z₁ = z₂ ↦ hne (e.injective (hz₁.trans (by rw [heq, ← hz₂]))))
      refine ⟨b, Prod.ext (e.injective ?_) (e.injective ?_)⟩
      · change e (b.1 • x.1) = e y₁
        rw [sl2FlagEquivOnePoint_smul, e.apply_symm_apply, hb0, hz₁]
      · change e (b.1 • x.2) = e y₂
        rw [sl2FlagEquivOnePoint_smul, e.apply_symm_apply, hb1, hz₂]
  refine ⟨x, ?_, ?_⟩
  · let f : MvPolynomial (Fin 2 × Fin 2 × Fin 2) K :=
      MvPolynomial.X (0, 1, 0) * MvPolynomial.X (1, 1, 0) *
        (MvPolynomial.X (0, 0, 0) * MvPolynomial.X (1, 1, 0) -
          MvPolynomial.X (0, 1, 0) * MvPolynomial.X (1, 0, 0))
    rw [horb, sl2ChevalleyDatum.isOpen_doubleFlagTopology_iff]
    convert isOpen_pointsTuple_principal f using 1
    ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_sub, MvPolynomial.eval_X,
      mul_ne_zero_iff, ne_eq, sl2ChevalleyDatum_mk_eq_iff, f]
    have hinf : ∀ k : Fin 2, e (g k : sl2Flag K) = OnePoint.infty ↔ sl2Mat (g k) 1 0 = 0 :=
      fun k ↦ by rw [sl2FlagEquivOnePoint_mk K (g k), OnePoint.smul_infty_eq_self_iff]; rfl
    rw [hinf 0, hinf 1]; tauto
  · let _ : TopologicalSpace (sl2Flag K × sl2Flag K) := sl2ChevalleyDatum.doubleFlagTopology K ∅ ∅
    rw [horb, dense_iff_inter_open]
    intro V hV ⟨y, hyV⟩
    rw [sl2ChevalleyDatum.isOpen_doubleFlagTopology_iff] at hV
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective y.1
    obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective y.2
    let g : Fin 2 → sl2ChevalleyDatum.points K := ![g₀, g₁]
    have hgV : g ∈ (fun p : Fin 2 → sl2ChevalleyDatum.points K ↦
        ((p 0 : sl2Flag K), (p 1 : sl2Flag K))) ⁻¹' V := by
      have hyV' : (y.1, y.2) ∈ V := hyV
      change ((g 0 : sl2Flag K), (g 1 : sl2Flag K)) ∈ V
      simpa only [g, Matrix.cons_val_zero, Matrix.cons_val_one, hg₀, hg₁] using hyV'
    obtain ⟨t₀, ht₀, hg₀'⟩ := exists_curve_mem_of_isOpen_pointsTuple_notMem (K := K) 0 hV hgV
      {sl2BadInfty (g 0)}
    let g' := Function.update g 0 (g 0 * sl2LowerUnipotent K t₀)
    obtain ⟨t₁, ht₁, hg₁'⟩ := exists_curve_mem_of_isOpen_pointsTuple_notMem (K := K) 1 hV hg₀'
      {sl2BadInfty (g' 1), sl2BadEq (g' 0) (g' 1)}
    let g'' := Function.update g' 1 (g' 1 * sl2LowerUnipotent K t₁)
    have hinf : ∀ k : Fin 2, e (g'' k : sl2Flag K) = OnePoint.infty ↔ sl2Mat (g'' k) 1 0 = 0 :=
      fun k ↦ by rw [sl2FlagEquivOnePoint_mk K (g'' k), OnePoint.smul_infty_eq_self_iff]; rfl
    refine ⟨((g'' 0 : sl2Flag K), (g'' 1 : sl2Flag K)), hg₁', ?_, ?_, ?_⟩
    · dsimp only; rw [ne_eq, hinf 0]
      have h0 : g'' 0 = g 0 * sl2LowerUnipotent K t₀ := by simp [g'', g']
      rw [h0]
      exact sl2Mat_mul_lowerUnipotent_10_ne_zero (g 0) (by simpa using ht₀)
    · dsimp only; rw [ne_eq, hinf 1]
      have h1 : g'' 1 = g' 1 * sl2LowerUnipotent K t₁ := by simp [g'']
      rw [h1]
      exact sl2Mat_mul_lowerUnipotent_10_ne_zero (g' 1) (fun h ↦ ht₁ (by simp [h]))
    · change (g'' 0 : sl2Flag K) ≠ (g'' 1 : sl2Flag K)
      have h0 : g'' 0 = g' 0 := by simp [g'']
      have h1 : g'' 1 = g' 1 * sl2LowerUnipotent K t₁ := by simp [g'']
      rw [h0, h1]
      exact sl2_mk_ne_mul_lowerUnipotent_of_ne (g' 0) (g' 1) (fun h ↦ ht₁ (by simp [h]))

/-- Over any infinite field $K$, the Borel subgroup of `sl2ChevalleyDatum` has a dense open orbit
on the single complete flag space $G(K) / B(K)$ (namely the open opposite cell
$K \subset \mathbb{P}^1(K)$). -/
theorem sl2ChevalleyDatum_hasOpenBorelSingleFlagOrbit (K : Type*) [Field K] [Infinite K] :
    HasOpenBorelMultipleFlagOrbit sl2ChevalleyDatum K (fun _ : Fin 1 ↦ ∅) := by
  classical
  let e := sl2FlagEquivOnePoint K
  let x : Fin 1 → sl2Flag K := fun _ ↦ e.symm ((0 : K) : OnePoint K)
  have horb : MulAction.orbit (sl2ChevalleyDatum.borelSubgroup K) x =
      {y : Fin 1 → sl2Flag K | e (y 0) ≠ OnePoint.infty} := by
    ext y; simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨b, rfl⟩
      have hi : Function.Injective (fun p : OnePoint K ↦ sl2GL b.1 • p) :=
        (MulAction.bijective _).1
      rw [Pi.smul_apply, Subgroup.smul_def, sl2FlagEquivOnePoint_smul, ← sl2Borel_smul_infty b]
      exact hi.ne (by simp [x, e])
    · intro hy; cases h0 : e (y 0) with
      | infty => exact absurd h0 hy
      | coe z =>
        obtain ⟨b, hb⟩ := exists_sl2Borel_smul_zero_eq z
        refine ⟨b, funext fun a ↦ by
          fin_cases a; apply e.injective
          change e (b.1 • x 0) = e (y 0)
          rw [sl2FlagEquivOnePoint_smul, e.apply_symm_apply, hb, h0]⟩
  refine ⟨x, ?_, ?_⟩
  · let f : MvPolynomial (Fin 1 × Fin 2 × Fin 2) K := MvPolynomial.X (0, 1, 0)
    rw [horb, sl2ChevalleyDatum.isOpen_multipleFlagTopology_iff]
    convert isOpen_pointsTuple_principal f using 1
    ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.eval_X, ne_eq, f]
    have hinf : e (g 0 : sl2Flag K) = OnePoint.infty ↔ sl2Mat (g 0) 1 0 = 0 := by
      rw [sl2FlagEquivOnePoint_mk K (g 0), OnePoint.smul_infty_eq_self_iff]; rfl
    exact not_iff_not.mpr hinf
  · let _ : TopologicalSpace (Fin 1 → sl2Flag K) :=
      sl2ChevalleyDatum.multipleFlagTopology K (fun _ : Fin 1 ↦ ∅)
    rw [horb, dense_iff_inter_open]
    intro V hV ⟨y, hyV⟩
    rw [sl2ChevalleyDatum.isOpen_multipleFlagTopology_iff] at hV
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (y 0)
    let g : Fin 1 → sl2ChevalleyDatum.points K := fun _ ↦ g₀
    have hgV : g ∈ (fun p : Fin 1 → sl2ChevalleyDatum.points K ↦
        fun a ↦ (p a : sl2Flag K)) ⁻¹' V := by
      change (fun a ↦ (g a : sl2Flag K)) ∈ V
      have hfun : (fun a : Fin 1 ↦ (g a : sl2Flag K)) = y := by
        ext a; fin_cases a; exact hg₀
      rwa [hfun]
    obtain ⟨t, ht, hg'⟩ := exists_curve_mem_of_isOpen_pointsTuple_notMem (K := K) 0 hV hgV
      {sl2BadInfty (g 0)}
    let g' := Function.update g 0 (g 0 * sl2LowerUnipotent K t)
    refine ⟨fun a ↦ (g' a : sl2Flag K), hg', ?_⟩
    change e (g' 0 : sl2Flag K) ≠ OnePoint.infty
    have hinf : e (g' 0 : sl2Flag K) = OnePoint.infty ↔ sl2Mat (g' 0) 1 0 = 0 := by
      rw [sl2FlagEquivOnePoint_mk K (g' 0), OnePoint.smul_infty_eq_self_iff]; rfl
    rw [ne_eq, hinf]
    have h0 : g' 0 = g 0 * sl2LowerUnipotent K t := by simp [g']
    rw [h0]
    exact sl2Mat_mul_lowerUnipotent_10_ne_zero (g 0) (by simpa using ht)

private theorem sl2_doubleFlag_infty_eq_infty_of_orbit {K : Type*} [Field K]
    {x y : sl2Flag K × sl2Flag K}
    (h : MulAction.orbitRel (sl2ChevalleyDatum.borelSubgroup K) (sl2Flag K × sl2Flag K) x y) :
    (sl2FlagEquivOnePoint K x.1 = OnePoint.infty ↔
      sl2FlagEquivOnePoint K y.1 = OnePoint.infty) ∧
    (sl2FlagEquivOnePoint K x.2 = OnePoint.infty ↔
      sl2FlagEquivOnePoint K y.2 = OnePoint.infty) ∧
    (x.1 = x.2 ↔ y.1 = y.2) := by
  rcases h with ⟨b, rfl⟩
  have hb : ∀ p : sl2Flag K, sl2FlagEquivOnePoint K (b.1 • p) = OnePoint.infty ↔
      sl2FlagEquivOnePoint K p = OnePoint.infty := fun p ↦ by
    classical
    rw [sl2FlagEquivOnePoint_smul]
    calc
      sl2GL b.1 • sl2FlagEquivOnePoint K p = OnePoint.infty
        ↔ sl2GL b.1 • sl2FlagEquivOnePoint K p = sl2GL b.1 • OnePoint.infty := by
          rw [sl2Borel_smul_infty b]
      _ ↔ sl2FlagEquivOnePoint K p = OnePoint.infty :=
          (MulAction.bijective (sl2GL b.1)).1.eq_iff
  exact ⟨hb y.1, hb y.2, (MulAction.bijective b.1).1.eq_iff⟩

private def sl2BorelDoubleFlagClassify {K : Type*} [Field K]
    (p : sl2Flag K × sl2Flag K) : Fin 5 :=
  let _ := Classical.propDecidable
  let e := sl2FlagEquivOnePoint K
  if e p.1 = OnePoint.infty then
    if e p.2 = OnePoint.infty then 0 else 1
  else
    if e p.2 = OnePoint.infty then 2 else if p.1 = p.2 then 3 else 4

private theorem sl2BorelDoubleFlagClassify_of_eq {K : Type*} [Field K]
    {p : sl2Flag K × sl2Flag K} :
    (sl2FlagEquivOnePoint K p.1 = OnePoint.infty →
      sl2FlagEquivOnePoint K p.2 = OnePoint.infty → sl2BorelDoubleFlagClassify p = 0) ∧
    (sl2FlagEquivOnePoint K p.1 = OnePoint.infty →
      sl2FlagEquivOnePoint K p.2 ≠ OnePoint.infty → sl2BorelDoubleFlagClassify p = 1) ∧
    (sl2FlagEquivOnePoint K p.1 ≠ OnePoint.infty →
      sl2FlagEquivOnePoint K p.2 = OnePoint.infty → sl2BorelDoubleFlagClassify p = 2) ∧
    (sl2FlagEquivOnePoint K p.1 ≠ OnePoint.infty →
      sl2FlagEquivOnePoint K p.2 ≠ OnePoint.infty → p.1 = p.2 →
      sl2BorelDoubleFlagClassify p = 3) ∧
    (sl2FlagEquivOnePoint K p.1 ≠ OnePoint.infty →
      sl2FlagEquivOnePoint K p.2 ≠ OnePoint.infty → p.1 ≠ p.2 →
      sl2BorelDoubleFlagClassify p = 4) := by
  dsimp only [sl2BorelDoubleFlagClassify]
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 h12 ↦ ?_,
    fun h1 h2 h12 ↦ ?_⟩ <;> simp [h1, h2] <;> simp [h12]

private theorem sl2BorelDoubleFlagClassify_eq_of_orbit {K : Type*} [Field K]
    {x y : sl2Flag K × sl2Flag K}
    (h : MulAction.orbitRel (sl2ChevalleyDatum.borelSubgroup K) (sl2Flag K × sl2Flag K) x y) :
    sl2BorelDoubleFlagClassify x = sl2BorelDoubleFlagClassify y := by
  classical
  obtain ⟨h1, h2, h12⟩ := sl2_doubleFlag_infty_eq_infty_of_orbit h
  by_cases hx1 : sl2FlagEquivOnePoint K x.1 = OnePoint.infty <;>
    by_cases hx2 : sl2FlagEquivOnePoint K x.2 = OnePoint.infty
  · rw [sl2BorelDoubleFlagClassify_of_eq.1 hx1 hx2,
      sl2BorelDoubleFlagClassify_of_eq.1 (h1.mp hx1) (h2.mp hx2)]
  · rw [sl2BorelDoubleFlagClassify_of_eq.2.1 hx1 hx2,
      sl2BorelDoubleFlagClassify_of_eq.2.1 (h1.mp hx1) (fun hh ↦ hx2 (h2.mpr hh))]
  · rw [sl2BorelDoubleFlagClassify_of_eq.2.2.1 hx1 hx2,
      sl2BorelDoubleFlagClassify_of_eq.2.2.1 (fun hh ↦ hx1 (h1.mpr hh)) (h2.mp hx2)]
  · by_cases hx12 : x.1 = x.2
    · rw [sl2BorelDoubleFlagClassify_of_eq.2.2.2.1 hx1 hx2 hx12,
        sl2BorelDoubleFlagClassify_of_eq.2.2.2.1 (fun hh ↦ hx1 (h1.mpr hh))
          (fun hh ↦ hx2 (h2.mpr hh)) (h12.mp hx12)]
    · rw [sl2BorelDoubleFlagClassify_of_eq.2.2.2.2 hx1 hx2 hx12,
        sl2BorelDoubleFlagClassify_of_eq.2.2.2.2 (fun hh ↦ hx1 (h1.mpr hh))
          (fun hh ↦ hx2 (h2.mpr hh)) (fun hh ↦ hx12 (h12.mpr hh))]

private def sl2BorelDoubleFlagRep (K : Type*) [Field K] :
    Fin 5 → sl2Flag K × sl2Flag K :=
  let e := sl2FlagEquivOnePoint K
  let p0 := e.symm ((0 : K) : OnePoint K)
  let p1 := e.symm ((1 : K) : OnePoint K)
  let pI := e.symm OnePoint.infty
  ![(pI, pI), (pI, p0), (p0, pI), (p0, p0), (p0, p1)]

/-- Over an algebraically closed field $K$, the $B(K)$-orbits on the double complete flag space
$(G(K) / B(K)) \times (G(K) / B(K))$ of `sl2ChevalleyDatum` are canonically in bijection with
`Fin 5` via the Bruhat-diagonal representatives
`![(∞, ∞), (∞, 0), (0, ∞), (0, 0), (0, 1)]`. -/
def sl2BorelDoubleFlagOrbitEquivFinFive (K : Type*) [Field K] [IsAlgClosed K] :
    MulAction.orbitRel.Quotient (sl2ChevalleyDatum.borelSubgroup K)
        ((sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅) ×
          (sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅)) ≃
      Fin 5 where
  toFun := Quotient.lift sl2BorelDoubleFlagClassify
    (fun _ _ h ↦ sl2BorelDoubleFlagClassify_eq_of_orbit h)
  invFun := fun i ↦ Quotient.mk'' (sl2BorelDoubleFlagRep K i)
  left_inv := fun q ↦ by
    classical
    let e := sl2FlagEquivOnePoint K
    let p0 := e.symm ((0 : K) : OnePoint K); let p1 := e.symm ((1 : K) : OnePoint K)
    let pI := e.symm OnePoint.infty
    have heI : e pI = OnePoint.infty := e.apply_symm_apply _
    have he0 : e p0 = ((0 : K) : OnePoint K) := e.apply_symm_apply _
    have he1 : e p1 = ((1 : K) : OnePoint K) := e.apply_symm_apply _
    have hhit : ∀ (i : Fin 5) (b : sl2ChevalleyDatum.borelSubgroup K) (y₁ y₂ : sl2Flag K),
        sl2GL b.1 • e (sl2BorelDoubleFlagRep K i).1 = e y₁ →
        sl2GL b.1 • e (sl2BorelDoubleFlagRep K i).2 = e y₂ →
        (Quotient.mk'' (sl2BorelDoubleFlagRep K i) :
          MulAction.orbitRel.Quotient (sl2ChevalleyDatum.borelSubgroup K) _) =
          Quotient.mk'' (y₁, y₂) := fun i b y₁ y₂ h1' h2' ↦
      Quotient.sound' ⟨b⁻¹, by
        rw [inv_smul_eq_iff]; refine Prod.ext (e.injective ?_) (e.injective ?_)
        · change e y₁ = e (b.1 • (sl2BorelDoubleFlagRep K i).1)
          rw [sl2FlagEquivOnePoint_smul, h1']
        · change e y₂ = e (b.1 • (sl2BorelDoubleFlagRep K i).2)
          rw [sl2FlagEquivOnePoint_smul, h2']⟩
    induction q using Quotient.inductionOn' with | h p =>
    rcases p with ⟨y₁, y₂⟩
    change Quotient.mk'' (sl2BorelDoubleFlagRep K (sl2BorelDoubleFlagClassify (y₁, y₂))) =
      Quotient.mk'' (y₁, y₂)
    cases h1 : e y₁ <;> cases h2 : e y₂
    · rw [sl2BorelDoubleFlagClassify_of_eq.1 h1 h2]
      exact hhit 0 1 y₁ y₂
        (by simpa [sl2BorelDoubleFlagRep, pI, e, heI, h1] using sl2Borel_smul_infty 1)
        (by simpa [sl2BorelDoubleFlagRep, pI, e, heI, h2] using sl2Borel_smul_infty 1)
    · rename_i z; obtain ⟨b, hb⟩ := exists_sl2Borel_smul_zero_eq z
      rw [sl2BorelDoubleFlagClassify_of_eq.2.1 h1 (h2 ▸ OnePoint.coe_ne_infty z)]
      exact hhit 1 b y₁ y₂
        (by simp [sl2BorelDoubleFlagRep, pI, e, heI, h1, sl2Borel_smul_infty])
        (by simp [sl2BorelDoubleFlagRep, p0, e, he0, h2, hb])
    · rename_i z; obtain ⟨b, hb⟩ := exists_sl2Borel_smul_zero_eq z
      rw [sl2BorelDoubleFlagClassify_of_eq.2.2.1 (h1 ▸ OnePoint.coe_ne_infty z) h2]
      exact hhit 2 b y₁ y₂
        (by simp [sl2BorelDoubleFlagRep, p0, e, he0, h1, hb])
        (by simp [sl2BorelDoubleFlagRep, pI, e, heI, h2, sl2Borel_smul_infty])
    · rename_i z₁ z₂; by_cases hz : z₁ = z₂
      · subst hz; obtain ⟨b, hb⟩ := exists_sl2Borel_smul_zero_eq z₁
        have hy : y₁ = y₂ := e.injective (h1.trans h2.symm)
        rw [sl2BorelDoubleFlagClassify_of_eq.2.2.2.1 (h1 ▸ OnePoint.coe_ne_infty z₁)
          (h2 ▸ OnePoint.coe_ne_infty z₁) hy]
        exact hhit 3 b y₁ y₂
          (by simp [sl2BorelDoubleFlagRep, p0, e, he0, h1, hb])
          (by simp [sl2BorelDoubleFlagRep, p0, e, he0, h2, hb])
      · obtain ⟨b, hb0, hb1⟩ := exists_sl2Borel_smul_zero_one_eq hz
        have hy : y₁ ≠ y₂ := fun heq ↦ hz (by simpa [h1, h2] using congrArg e heq)
        rw [sl2BorelDoubleFlagClassify_of_eq.2.2.2.2 (h1 ▸ OnePoint.coe_ne_infty z₁)
          (h2 ▸ OnePoint.coe_ne_infty z₂) hy]
        exact hhit 4 b y₁ y₂
          (by simp [sl2BorelDoubleFlagRep, p0, e, he0, h1, hb0])
          (by simp [sl2BorelDoubleFlagRep, p1, e, he1, h2, hb1])
  right_inv := fun i ↦ by
    let e := sl2FlagEquivOnePoint K
    let p0 := e.symm ((0 : K) : OnePoint K); let p1 := e.symm ((1 : K) : OnePoint K)
    let pI := e.symm OnePoint.infty
    have heI : e pI = OnePoint.infty := e.apply_symm_apply _
    have he0 : e p0 = ((0 : K) : OnePoint K) := e.apply_symm_apply _
    have he1 : e p1 = ((1 : K) : OnePoint K) := e.apply_symm_apply _
    have h01 : p0 ≠ p1 := fun h ↦
      zero_ne_one (by simpa [p0, p1] using congrArg e h : (0 : K) = 1)
    fin_cases i
    · exact sl2BorelDoubleFlagClassify_of_eq.1 heI heI
    · exact sl2BorelDoubleFlagClassify_of_eq.2.1 heI (he0 ▸ OnePoint.coe_ne_infty (0 : K))
    · exact sl2BorelDoubleFlagClassify_of_eq.2.2.1 (he0 ▸ OnePoint.coe_ne_infty (0 : K)) heI
    · exact sl2BorelDoubleFlagClassify_of_eq.2.2.2.1 (he0 ▸ OnePoint.coe_ne_infty (0 : K))
        (he0 ▸ OnePoint.coe_ne_infty (0 : K)) rfl
    · exact sl2BorelDoubleFlagClassify_of_eq.2.2.2.2 (he0 ▸ OnePoint.coe_ne_infty (0 : K))
        (he1 ▸ OnePoint.coe_ne_infty (1 : K)) h01

/-- Over an algebraically closed field `K`, under `(sl2BorelDoubleFlagOrbitEquivFinFive K).symm`,
index `0` maps to the $B(K)$-orbit represented by $(\infty, \infty)$. -/
@[simp] theorem sl2BorelDoubleFlagOrbitEquivFinFive_symm_zero (K : Type*) [Field K]
    [IsAlgClosed K] :
    (sl2BorelDoubleFlagOrbitEquivFinFive K).symm 0 =
      Quotient.mk'' ((sl2FlagEquivOnePoint K).symm OnePoint.infty,
        (sl2FlagEquivOnePoint K).symm OnePoint.infty) := by
  change Quotient.mk'' (sl2BorelDoubleFlagRep K 0) = _; rfl

/-- Over an algebraically closed field `K`, under `(sl2BorelDoubleFlagOrbitEquivFinFive K).symm`,
index `1` maps to the $B(K)$-orbit represented by $(\infty, 0)$. -/
@[simp] theorem sl2BorelDoubleFlagOrbitEquivFinFive_symm_one (K : Type*) [Field K]
    [IsAlgClosed K] :
    (sl2BorelDoubleFlagOrbitEquivFinFive K).symm 1 =
      Quotient.mk'' ((sl2FlagEquivOnePoint K).symm OnePoint.infty,
        (sl2FlagEquivOnePoint K).symm ((0 : K) : OnePoint K)) := by
  change Quotient.mk'' (sl2BorelDoubleFlagRep K 1) = _; rfl

/-- Over an algebraically closed field `K`, under `(sl2BorelDoubleFlagOrbitEquivFinFive K).symm`,
index `2` maps to the $B(K)$-orbit represented by $(0, \infty)$. -/
@[simp] theorem sl2BorelDoubleFlagOrbitEquivFinFive_symm_two (K : Type*) [Field K]
    [IsAlgClosed K] :
    (sl2BorelDoubleFlagOrbitEquivFinFive K).symm 2 =
      Quotient.mk'' ((sl2FlagEquivOnePoint K).symm ((0 : K) : OnePoint K),
        (sl2FlagEquivOnePoint K).symm OnePoint.infty) := by
  change Quotient.mk'' (sl2BorelDoubleFlagRep K 2) = _; rfl

/-- Over an algebraically closed field `K`, under `(sl2BorelDoubleFlagOrbitEquivFinFive K).symm`,
index `3` maps to the $B(K)$-orbit represented by $(0, 0)$. -/
@[simp] theorem sl2BorelDoubleFlagOrbitEquivFinFive_symm_three (K : Type*) [Field K]
    [IsAlgClosed K] :
    (sl2BorelDoubleFlagOrbitEquivFinFive K).symm 3 =
      Quotient.mk'' ((sl2FlagEquivOnePoint K).symm ((0 : K) : OnePoint K),
        (sl2FlagEquivOnePoint K).symm ((0 : K) : OnePoint K)) := by
  change Quotient.mk'' (sl2BorelDoubleFlagRep K 3) = _; rfl

/-- Over an algebraically closed field `K`, under `(sl2BorelDoubleFlagOrbitEquivFinFive K).symm`,
index `4` maps to the $B(K)$-orbit represented by $(0, 1)$. -/
@[simp] theorem sl2BorelDoubleFlagOrbitEquivFinFive_symm_four (K : Type*) [Field K]
    [IsAlgClosed K] :
    (sl2BorelDoubleFlagOrbitEquivFinFive K).symm 4 =
      Quotient.mk'' ((sl2FlagEquivOnePoint K).symm ((0 : K) : OnePoint K),
        (sl2FlagEquivOnePoint K).symm ((1 : K) : OnePoint K)) := by
  change Quotient.mk'' (sl2BorelDoubleFlagRep K 4) = _; rfl

/-- Over an algebraically closed field $K$, the double complete flag space
$(G(K) / B(K)) \times (G(K) / B(K))$ of `sl2ChevalleyDatum` has exactly $5$ diagonal
$B(K)$-orbits. -/
theorem sl2ChevalleyDatum_card_borelDoubleFlagOrbit (K : Type*) [Field K] [IsAlgClosed K] :
    Nat.card (MulAction.orbitRel.Quotient (sl2ChevalleyDatum.borelSubgroup K)
      ((sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅) ×
        (sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅))) = 5 := by
  rw [Nat.card_congr (sl2BorelDoubleFlagOrbitEquivFinFive K), Nat.card_fin]

/-- Over an algebraically closed field $K$, the double complete flag space
$(G(K) / B(K)) \times (G(K) / B(K))$ of `sl2ChevalleyDatum` is spherical (it has $5$
$B(K)$-orbits). -/
theorem sl2ChevalleyDatum_isSphericalDoubleFlag (K : Type*) [Field K] [IsAlgClosed K] :
    IsSphericalDoubleFlag sl2ChevalleyDatum K ∅ ∅ :=
  ⟨inferInstance, Finite.of_equiv _ (sl2BorelDoubleFlagOrbitEquivFinFive K).symm⟩

/-- Over an algebraically closed field $K$, `sl2ChevalleyDatum.points K` has finitely many diagonal
orbits on the triple complete flag space $(G(K) / B(K))^3$. -/
theorem sl2ChevalleyDatum_finite_tripleFlagOrbit (K : Type*) [Field K] [IsAlgClosed K] :
    Finite (MulAction.orbitRel.Quotient (sl2ChevalleyDatum.points K)
      (Fin 3 → sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K ∅)) :=
  finite_tripleFlagOrbit_of_isSphericalDoubleFlag sl2ChevalleyDatum
    (sl2ChevalleyDatum_isSphericalDoubleFlag K)

/-- Over any infinite field $K$, the Borel subgroup of `sl2ChevalleyDatum` has NO dense open
diagonal orbit on the triple complete flag space $(G(K) / B(K))^3$. -/
theorem sl2ChevalleyDatum_not_hasOpenBorelTripleFlagOrbit (K : Type*) [Field K] [Infinite K] :
    ¬ HasOpenBorelMultipleFlagOrbit sl2ChevalleyDatum K
        (fun _ : Fin 3 ↦ (∅ : Set (Fin (TauCeti.DynkinType.A 1).rank))) := by
  classical
  rintro ⟨x, hx, _⟩; let e := sl2FlagEquivOnePoint K; let x' : Fin 3 → sl2Flag K := x
  have hx' : @IsOpen _ (sl2ChevalleyDatum.flagTupleTopology K ∅ 3)
      (MulAction.orbit (sl2ChevalleyDatum.borelSubgroup K) x') := hx
  have hinf : ∀ i : Fin 3, e (x' i) ≠ OnePoint.infty := fun i hi ↦ by
    obtain ⟨b, y, hy, hb⟩ := exists_orbit_update_ne_of_isOpen_flagTuple hx' i
    have hbi := congrArg e (congrFun hb i)
    simp only [Pi.smul_apply, Subgroup.smul_def, Function.update_self,
      sl2FlagEquivOnePoint_smul, e, hi, sl2Borel_smul_infty] at hbi
    exact hy (e.injective (hbi.symm.trans hi.symm))
  obtain ⟨b, y, hy, hb⟩ := exists_orbit_update_ne_of_isOpen_flagTuple hx' 2
  have hfix : ∀ i : Fin 3, i ≠ 2 → sl2GL b.1 • e (x' i) = e (x' i) := fun i hi2 ↦ by
    have hbi := congrFun hb i
    simp only [Pi.smul_apply, Subgroup.smul_def, Function.update_of_ne hi2] at hbi
    rw [← sl2FlagEquivOnePoint_smul, hbi]
  have hfix2 : sl2GL b.1 • e (x' 2) = e (x' 2) := smul_eq_self_of_three_fixed_points
    (Ne.symm (hinf 0)) (Ne.symm (hinf 1))
    (e.injective.ne (ne_of_isOpen_orbit_flagTuple hx' (by decide)))
    (sl2Borel_smul_infty b) (hfix 0 (by decide)) (hfix 1 (by decide)) (e (x' 2))
  have hb2 := congrArg e (congrFun hb 2)
  simp only [Pi.smul_apply, Subgroup.smul_def, Function.update_self,
    sl2FlagEquivOnePoint_smul, e] at hb2
  exact hy (e.injective (hb2.symm.trans hfix2))

private theorem sl2_quotient_univ_subsingleton (K : Type*) [Field K] :
    Subsingleton (sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K Set.univ) :=
  ⟨fun q₁ q₂ ↦ by
    induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ =>
    rw [QuotientGroup.eq, sl2ChevalleyDatum_standardParabolic_univ]; trivial⟩

/-- Properness sharpness witness: for `I = J = Set.univ`, the trivial double flag space
$(G(K) / G(K)) \times (G(K) / G(K))$ of `sl2ChevalleyDatum` is spherical over every infinite
field $K$. -/
theorem sl2ChevalleyDatum_isSphericalDoubleFlag_univ (K : Type*) [Field K] [Infinite K] :
    IsSphericalDoubleFlag sl2ChevalleyDatum K Set.univ Set.univ := by
  have := sl2_quotient_univ_subsingleton K
  exact ⟨inferInstance, Quotient.finite _⟩

/-- Properness sharpness witness: for `I = J = Set.univ`, the Borel subgroup of
`sl2ChevalleyDatum` has a dense open diagonal orbit on $(G(K) / G(K)) \times (G(K) / G(K))$ over
every field $K$. -/
theorem sl2ChevalleyDatum_hasOpenBorelDoubleFlagOrbit_univ (K : Type*) [Field K] :
    HasOpenBorelDoubleFlagOrbit sl2ChevalleyDatum K Set.univ Set.univ := by
  let _ : TopologicalSpace
      ((sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K Set.univ) ×
        (sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K Set.univ)) :=
    sl2ChevalleyDatum.doubleFlagTopology K Set.univ Set.univ
  have := sl2_quotient_univ_subsingleton K
  refine ⟨((1 : sl2ChevalleyDatum.points K), (1 : sl2ChevalleyDatum.points K)), ?_, ?_⟩ <;>
  · rw [show MulAction.orbit (sl2ChevalleyDatum.borelSubgroup K) _ = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ ⟨1, Subsingleton.elim _ _⟩]
    first | exact isOpen_univ | exact dense_univ

/-- Maximality/properness sharpness witness: for `J = Set.univ`, `sl2ChevalleyDatum` is generically
$n$-transitive on $(G(K) / G(K))^n$ for every $n \in \mathbb{N}$ and every field $K$. -/
theorem sl2ChevalleyDatum_isGenericallyTransitiveOnFlag_univ (K : Type*) [Field K] (n : ℕ) :
    IsGenericallyTransitiveOnFlag sl2ChevalleyDatum K Set.univ n := by
  let _ : TopologicalSpace
      (Fin n → sl2ChevalleyDatum.points K ⧸ sl2ChevalleyDatum.standardParabolic K Set.univ) :=
    sl2ChevalleyDatum.flagTupleTopology K Set.univ n
  have := sl2_quotient_univ_subsingleton K
  refine ⟨fun _ ↦ (1 : sl2ChevalleyDatum.points K), ?_, ?_⟩ <;>
  · rw [show MulAction.orbit (sl2ChevalleyDatum.points K) _ = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ ⟨1, Subsingleton.elim _ _⟩]
    first | exact isOpen_univ | exact dense_univ

end LittelmannStembridgeWitnesses
end PaperLib.AlgebraicGeometry.SphericalFlagVariety
