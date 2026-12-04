module

public import PaperLib.AlgebraicTopology.LoopSpace.BasedLoopSphere
public import PaperLib.AlgebraicTopology.LoopSpace.ModTwoReduction
public import PaperLib.AlgebraicTopology.LoopSpace.SphereFrame
public import PaperLib.Topology.Homotopy.ClosedCategory
public import TauCeti.Topology.MappingSpace.FreeLoop

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.ContinuousMap.Compact
import PaperLib.AlgebraicTopology.Cohomology.Slant
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.DirectedUnion
import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere

/-!
# Infinite Mod-Two Cup Length and Compact Category of $\Lambda S^2$

This module proves under standard Lean axioms that the free loop space
$\Lambda S^2 = C(\mathrm{Circle}, \mathrm{TopCat.sphere}\ 2)$ has infinite mod-$2$ cup length
and admits compact subsets of arbitrarily large Lusternik–Schnirelmann category:

1. **Fiberwise lifting from $\Omega_N S^2$ to $\Lambda S^2$**: covering $\Lambda S^2$ by
   $V_+ = \mathrm{ev}_1^{-1}(U_+)$ and $V_- = \mathrm{ev}_1^{-1}(U_-)$ (`SphereFrame`),
   trivializing both pieces over $U_\pm \times \Lambda_N S^2$ via `rodriguesPlusSphere` and
   `rodriguesMinusSphere`, and using $\deg_{\mathbb{Z}/2\mathbb{Z}}(\mathrm{transCircleSelf}) = 0$
   in Mayer–Vietoris shows that the fiber inclusion $\Lambda_N S^2 \hookrightarrow \Lambda S^2$
   induces a surjection on positive-degree mod-$2$ singular cohomology.
2. **Infinite mod-2 cup length**: lifting the dyadic cup products
   `FreeLoopSphere.basedLoop_modTwo_powTwo_prod_ne_zero` along the fiber surjection gives nonzero
   $k$-fold cup products in $H^*(\Lambda S^2; \mathbb{Z}/2\mathbb{Z})$ for every $k$, proving
   `TauCeti.lsCupLength_freeLoop_sphere_two_zmod2`.
3. **Compact subsets of arbitrarily large LS category**: pairing nonzero $n$-fold cup products over
   any field `K` against singular homology classes supported on compact subsets yields
   `TauCeti.exists_isCompact_lsCategoryCount_ge_of_isPositiveDegreeCupProduct` and specializes to
   `TauCeti.exists_isCompact_lsCategoryCount_ge_freeLoop_sphere_two`.
4. **Retract of an open set in $C(S^1, \mathbb{R}^3)$, ANR, closed LS category, and separation**:
   normalizing nowhere-zero loops yields `TauCeti.freeLoopSphereTwoRetractOfOpen`,
   `TauCeti.isAbsoluteNeighborhoodRetractForMetrizable_freeLoop_sphere_two`,
   `TauCeti.exists_isCompact_closedLsCategoryCount_ge_freeLoop_sphere_two`, and
   `TauCeti.freeLoopSphereTwo_cupLength_separation_witness`.

## Main declarations

- `TauCeti.lsCupLength_freeLoop_sphere_two_zmod2`:
  `TauCeti.lsCupLength C(Circle, TopCat.sphere 2) (ZMod 2) = ⊤`.
- `TauCeti.exists_isCompact_lsCategoryCount_ge_of_isPositiveDegreeCupProduct`:
  general compact-support lower bound over any field `K`.
- `TauCeti.exists_isCompact_lsCategoryCount_ge_freeLoop_sphere_two`:
  every `n : ℕ` is bounded above by `lsCategoryCount C(Circle, TopCat.sphere 2) K` for a
  compact subset `K`.
- `TauCeti.freeLoopSphereTwoRetractOfOpen`: continuous retraction of the open set of nowhere-zero
  maps in $C(\mathrm{Circle}, \mathbb{R}^3)$ onto $C(\mathrm{Circle}, \mathrm{TopCat.sphere}\ 2)$.
- `TauCeti.isAbsoluteNeighborhoodRetractForMetrizable_freeLoop_sphere_two` and
  `TauCeti.exists_isCompact_closedLsCategoryCount_ge_freeLoop_sphere_two`: ANR property and closed
  LS category lower bound on compact subsets.
- `TauCeti.freeLoopSphereTwo_cupLength_separation_witness`: `[Nontrivial]` separation witness
  between `Circle`, `TopCat.sphere 2`, and `C(Circle, TopCat.sphere 2)`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology TopologicalSpace ContinuousMap Set Topology
open scoped DirectSum EuclideanSpace unitInterval BoundedContinuousFunction

namespace TauCeti

namespace FreeLoopSphere

/-! ### 1. Open Cover and Trivializations of the Free Loop Space $\Lambda S^2$ -/

/-- The free loop space $\Lambda S^2 = C(\mathrm{Circle}, \mathrm{TopCat.sphere}\ 2)$. -/
abbrev ΛS2Type : Type := C(Circle, _root_.TopCat.sphere.{0} 2)

/-- `ΛS2Type` bundled as a `TopCat.{0}`. -/
abbrev ΛS2 : _root_.TopCat.{0} := _root_.TopCat.of ΛS2Type

/-- The based loop fiber $\Lambda_N S^2 = \mathrm{BasedMap}\ \mathrm{Circle}\ S^2\ 1\ N$. -/
abbrev ΛNS2Type : Type := BasedMap Circle (_root_.TopCat.sphere.{0} 2) 1 northPt

/-- `ΛNS2Type` bundled as a `TopCat.{0}`. -/
abbrev ΛNS2 : _root_.TopCat.{0} := _root_.TopCat.of ΛNS2Type

private def evalOne : C(ΛS2Type, _root_.TopCat.sphere.{0} 2) :=
  ⟨fun γ ↦ γ 1, continuous_eval.comp (continuous_id.prodMk continuous_const)⟩

private def VPlus : Set ΛS2Type := evalOne ⁻¹' UPlus

private def VMinus : Set ΛS2Type := evalOne ⁻¹' UMinus

private lemma isOpen_VPlus : IsOpen VPlus := isOpen_uPlus.preimage evalOne.continuous

private lemma isOpen_VMinus : IsOpen VMinus := isOpen_uMinus.preimage evalOne.continuous

private lemma VPlus_union_VMinus : VPlus ∪ VMinus = Set.univ := by
  ext γ
  simp only [Set.mem_union, Set.mem_univ, iff_true, VPlus, VMinus, Set.mem_preimage, evalOne,
    ContinuousMap.coe_mk]
  have hmem : γ 1 ∈ UPlus ∪ UMinus := by rw [uPlus_union_uMinus]; trivial
  exact hmem

private def fiberIncl : C(ΛNS2Type, ΛS2Type) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private lemma fiberIncl_mem_VPlus (ω : ΛNS2Type) : fiberIncl ω ∈ VPlus := by
  change (ω.1 1) ∈ UPlus
  rw [ω.2]
  exact northPt_mem_uPlus

private def fiberInclToVPlus : C(ΛNS2Type, ↥VPlus) :=
  ⟨fun ω ↦ ⟨fiberIncl ω, fiberIncl_mem_VPlus ω⟩, fiberIncl.continuous.subtype_mk _⟩

private def freeLoopTrivPlus : ↥UPlus × ΛNS2Type ≃ₜ ↥VPlus where
  toFun q :=
    ⟨⟨fun z ↦ rodriguesPlusSphere q.1 (q.2.1 z),
      continuous_rodriguesPlusSphere.comp
        (continuous_const.prodMk (q.2.1.continuous))⟩, by
      change rodriguesPlusSphere q.1 (q.2.1 1) ∈ UPlus
      rw [q.2.2, rodriguesPlusSphere_northPt]
      exact q.1.2⟩
  invFun γ :=
    (⟨γ.1 1, γ.2⟩,
      ⟨⟨fun z ↦ (rodriguesPlusSphere ⟨γ.1 1, γ.2⟩).symm (γ.1 z),
        continuous_rodriguesPlusSphere_symm.comp
          (continuous_const.prodMk γ.1.continuous)⟩, by
        change (rodriguesPlusSphere ⟨γ.1 1, γ.2⟩).symm (γ.1 1) = northPt
        exact rodriguesPlusSphere_symm_self ⟨γ.1 1, γ.2⟩⟩)
  left_inv q := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (ContinuousMap.ext fun z ↦ ?_))
    · change rodriguesPlusSphere q.1 (q.2.1 1) = q.1.1
      rw [q.2.2, rodriguesPlusSphere_northPt]
    · have h1 : (⟨rodriguesPlusSphere q.1 (q.2.1 1), by
          rw [q.2.2, rodriguesPlusSphere_northPt]; exact q.1.2⟩ : ↥UPlus) = q.1 := by
        refine Subtype.ext ?_
        change rodriguesPlusSphere q.1 (q.2.1 1) = q.1.1
        rw [q.2.2, rodriguesPlusSphere_northPt]
      change (rodriguesPlusSphere ⟨rodriguesPlusSphere q.1 (q.2.1 1), _⟩).symm
          (rodriguesPlusSphere q.1 (q.2.1 z)) = q.2.1 z
      have h2 : (rodriguesPlusSphere ⟨rodriguesPlusSphere q.1 (q.2.1 1), _⟩).symm
          (rodriguesPlusSphere q.1 (q.2.1 z)) =
          (rodriguesPlusSphere q.1).symm (rodriguesPlusSphere q.1 (q.2.1 z)) :=
        congrArg (fun u : ↥UPlus ↦ (rodriguesPlusSphere u).symm _) h1
      exact h2.trans (Homeomorph.symm_apply_apply _ _)
  right_inv γ := Subtype.ext (ContinuousMap.ext fun z ↦ by
    change rodriguesPlusSphere ⟨γ.1 1, γ.2⟩ ((rodriguesPlusSphere ⟨γ.1 1, γ.2⟩).symm (γ.1 z)) =
      γ.1 z
    exact Homeomorph.apply_symm_apply _ _)
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact continuous_rodriguesPlusSphere.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
            continuous_snd)))
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (evalOne.continuous.comp continuous_subtype_val).subtype_mk _
    · refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
      exact continuous_rodriguesPlusSphere_symm.comp
        (((evalOne.continuous.comp
            (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
          (continuous_eval.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))

private def freeLoopTrivMinus : ↥UMinus × ΛNS2Type ≃ₜ ↥VMinus where
  toFun q :=
    ⟨⟨fun z ↦ rodriguesMinusSphere q.1 (q.2.1 z),
      continuous_rodriguesMinusSphere.comp
        (continuous_const.prodMk (q.2.1.continuous))⟩, by
      change rodriguesMinusSphere q.1 (q.2.1 1) ∈ UMinus
      rw [q.2.2, rodriguesMinusSphere_northPt]
      exact q.1.2⟩
  invFun γ :=
    (⟨γ.1 1, γ.2⟩,
      ⟨⟨fun z ↦ (rodriguesMinusSphere ⟨γ.1 1, γ.2⟩).symm (γ.1 z),
        continuous_rodriguesMinusSphere_symm.comp
          (continuous_const.prodMk γ.1.continuous)⟩, by
        change (rodriguesMinusSphere ⟨γ.1 1, γ.2⟩).symm (γ.1 1) = northPt
        exact rodriguesMinusSphere_symm_self ⟨γ.1 1, γ.2⟩⟩)
  left_inv q := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (ContinuousMap.ext fun z ↦ ?_))
    · change rodriguesMinusSphere q.1 (q.2.1 1) = q.1.1
      rw [q.2.2, rodriguesMinusSphere_northPt]
    · have h1 : (⟨rodriguesMinusSphere q.1 (q.2.1 1), by
          rw [q.2.2, rodriguesMinusSphere_northPt]; exact q.1.2⟩ : ↥UMinus) = q.1 := by
        refine Subtype.ext ?_
        change rodriguesMinusSphere q.1 (q.2.1 1) = q.1.1
        rw [q.2.2, rodriguesMinusSphere_northPt]
      change (rodriguesMinusSphere ⟨rodriguesMinusSphere q.1 (q.2.1 1), _⟩).symm
          (rodriguesMinusSphere q.1 (q.2.1 z)) = q.2.1 z
      have h2 : (rodriguesMinusSphere ⟨rodriguesMinusSphere q.1 (q.2.1 1), _⟩).symm
          (rodriguesMinusSphere q.1 (q.2.1 z)) =
          (rodriguesMinusSphere q.1).symm (rodriguesMinusSphere q.1 (q.2.1 z)) :=
        congrArg (fun u : ↥UMinus ↦ (rodriguesMinusSphere u).symm _) h1
      exact h2.trans (Homeomorph.symm_apply_apply _ _)
  right_inv γ := Subtype.ext (ContinuousMap.ext fun z ↦ by
    change rodriguesMinusSphere ⟨γ.1 1, γ.2⟩ ((rodriguesMinusSphere ⟨γ.1 1, γ.2⟩).symm (γ.1 z)) =
      γ.1 z
    exact Homeomorph.apply_symm_apply _ _)
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact continuous_rodriguesMinusSphere.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
            continuous_snd)))
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (evalOne.continuous.comp continuous_subtype_val).subtype_mk _
    · refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
      exact continuous_rodriguesMinusSphere_symm.comp
        (((evalOne.continuous.comp
            (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
          (continuous_eval.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))

private def freeLoopProdContractibleHE {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y]
    [ContractibleSpace U] (u₀ : U) : ContinuousMap.HomotopyEquiv (U × Y) Y where
  toFun := ContinuousMap.snd
  invFun := ⟨fun y ↦ (u₀, y), continuous_const.prodMk continuous_id⟩
  left_inv := by
    obtain ⟨u₁, ⟨H1⟩⟩ := id_nullhomotopic U
    have hpc : PathConnectedSpace U := inferInstance
    let γ : Path u₀ u₁ := hpc.somePath u₀ u₁
    let H0 : ContinuousMap.Homotopy (ContinuousMap.const U u₀) (ContinuousMap.const U u₁) :=
      { toFun := fun q ↦ γ q.1
        continuous_toFun := γ.continuous.comp continuous_fst
        map_zero_left := fun _ ↦ γ.source
        map_one_left := fun _ ↦ γ.target }
    let K := H0.trans H1.symm
    exact ⟨{
      toFun := fun q ↦ (K (q.1, q.2.1), q.2.2)
      continuous_toFun :=
        (K.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)
      map_zero_left := fun ⟨u, y⟩ ↦ Prod.ext (K.map_zero_left u) rfl
      map_one_left := fun ⟨u, y⟩ ↦ Prod.ext (K.map_one_left u) rfl }⟩
  right_inv := ContinuousMap.Homotopic.refl _

private def freeLoopEquivPlus : ContinuousMap.HomotopyEquiv ↥VPlus ΛNS2Type :=
  freeLoopTrivPlus.symm.toHomotopyEquiv.trans
    (have := contractibleSpace_uPlus; freeLoopProdContractibleHE ⟨northPt, northPt_mem_uPlus⟩)

private def freeLoopEquivMinus : ContinuousMap.HomotopyEquiv ↥VMinus ΛNS2Type :=
  freeLoopTrivMinus.symm.toHomotopyEquiv.trans
    (have := contractibleSpace_uMinus; freeLoopProdContractibleHE ⟨southPt, southPt_mem_uMinus⟩)

private def freeLoopTrivInter : ↥(UPlus ∩ UMinus) × ΛNS2Type ≃ₜ ↥(VPlus ∩ VMinus) where
  toFun q :=
    ⟨(freeLoopTrivPlus (⟨q.1.1, q.1.2.1⟩, q.2)).1,
      (freeLoopTrivPlus (⟨q.1.1, q.1.2.1⟩, q.2)).2, by
      change rodriguesPlusSphere ⟨q.1.1, q.1.2.1⟩ (q.2.1 1) ∈ UMinus
      rw [q.2.2, rodriguesPlusSphere_northPt]
      exact q.1.2.2⟩
  invFun γ :=
    (⟨γ.1 1, γ.2⟩, (freeLoopTrivPlus.symm ⟨γ.1, γ.2.1⟩).2)
  left_inv q := by
    have hq := freeLoopTrivPlus.left_inv (⟨q.1.1, q.1.2.1⟩, q.2)
    refine Prod.ext (Subtype.ext (congrArg (fun p : ↥UPlus × ΛNS2Type ↦ p.1.1) hq)) ?_
    exact (congrArg (fun γ ↦ (freeLoopTrivPlus.symm γ).2) (Subtype.eta _ _)).trans
      (congrArg Prod.snd hq)
  right_inv γ := Subtype.ext (ContinuousMap.ext fun z ↦ by
    change (freeLoopTrivPlus (⟨γ.1 1, γ.2.1⟩, (freeLoopTrivPlus.symm ⟨γ.1, γ.2.1⟩).2)).1 z = γ.1 z
    have h1 : (⟨γ.1 1, γ.2.1⟩ : ↥UPlus) = (freeLoopTrivPlus.symm ⟨γ.1, γ.2.1⟩).1 := rfl
    rw [h1, Prod.mk.eta]
    exact congrFun (congrArg (fun p : ↥VPlus ↦ (p.1 : Circle → _root_.TopCat.sphere.{0} 2))
      (freeLoopTrivPlus.apply_symm_apply ⟨γ.1, γ.2.1⟩)) z)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp (freeLoopTrivPlus.continuous.comp
      (((ContinuousMap.inclusion Set.inter_subset_left).continuous.comp continuous_fst).prodMk
        continuous_snd))
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (evalOne.continuous.comp continuous_subtype_val).subtype_mk _
    · exact continuous_snd.comp (freeLoopTrivPlus.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun γ ↦ γ.2.1))

private def freeLoopEquivInter :
    ContinuousMap.HomotopyEquiv (_root_.TopCat.sphere.{0} 1 × ΛNS2Type) ↥(VPlus ∩ VMinus) :=
  (equatorHomotopyEquivSphereOne.symm.prodCongr (ContinuousMap.HomotopyEquiv.refl ΛNS2Type)).trans
    freeLoopTrivInter.toHomotopyEquiv

private def inclVPlus : C(↥(VPlus ∩ VMinus), ↥VPlus) :=
  ContinuousMap.inclusion Set.inter_subset_left

private def inclVMinus : C(↥(VPlus ∩ VMinus), ↥VMinus) :=
  ContinuousMap.inclusion Set.inter_subset_right

private def rotAct : C(_root_.TopCat.sphere.{0} 1 × ΛNS2Type, ΛNS2Type) where
  toFun q :=
    ⟨⟨fun z ↦ rotZSphere (sphereOneHomeomorphCircle q.1).down (q.2.1 z),
      continuous_rotZSphere.comp (continuous_const.prodMk q.2.1.continuous)⟩, by
      change rotZSphere (sphereOneHomeomorphCircle q.1).down (q.2.1 1) = northPt
      rw [q.2.2, rotZSphere_northPt]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact continuous_rotZSphere.comp
      (((continuous_uliftDown.comp (sphereOneHomeomorphCircle.continuous.comp
        (continuous_fst.comp continuous_fst)))).prodMk
        (continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
            continuous_snd)))

private lemma freeLoopEquivPlus_comp_fiberInclToVPlus :
    freeLoopEquivPlus.toFun.comp fiberInclToVPlus = ContinuousMap.id ΛNS2Type := by
  ext ω z
  change (rodriguesPlusSphere ⟨ω.1 1, _⟩).symm (ω.1 z) = ω.1 z
  have h1 : (⟨ω.1 1, fiberIncl_mem_VPlus ω⟩ : ↥UPlus) = ⟨northPt, northPt_mem_uPlus⟩ :=
    Subtype.ext ω.2
  rw [h1, rodriguesPlusSphere_at_northPt]
  rfl

private lemma freeLoopEquivPlus_comp_inter_eq_snd :
    freeLoopEquivPlus.toFun.comp (inclVPlus.comp freeLoopEquivInter.toFun) = ContinuousMap.snd := by
  ext ⟨z, ω⟩ t
  change (freeLoopTrivPlus.symm ⟨(freeLoopTrivPlus (⟨(equatorHomotopyEquivSphereOne.invFun z).1,
    _⟩, ω)).1, _⟩).2.1 t = ω.1 t
  exact congrArg (fun p : ↥UPlus × ΛNS2Type ↦ p.2.1 t)
    (freeLoopTrivPlus.left_inv (⟨(equatorHomotopyEquivSphereOne.invFun z).1,
      ((equatorHomotopyEquivSphereOne.symm.prodCongr
        (ContinuousMap.HomotopyEquiv.refl ΛNS2Type)).toFun (z, ω)).1.2.1⟩, ω))

private lemma freeLoopEquivMinus_comp_inter_eq_rotAct :
    freeLoopEquivMinus.toFun.comp (inclVMinus.comp freeLoopEquivInter.toFun) =
      rotAct.comp (transCircleSelf.prodMap (ContinuousMap.id ΛNS2Type)) := by
  ext ⟨z, ω⟩ t
  have heq : equatorHomotopyEquivSphereOne.invFun z = equatorMapToInter z :=
    congrFun (congrArg DFunLike.coe equatorHomotopyEquivSphereOne_symm) z
  change (rodriguesMinusSphere ⟨rodriguesPlusSphere
    ⟨(equatorHomotopyEquivSphereOne.invFun z).1, _⟩ (ω.1 1), _⟩).symm
      (rodriguesPlusSphere ⟨(equatorHomotopyEquivSphereOne.invFun z).1, _⟩ (ω.1 t)) =
    rotZSphere (sphereOneHomeomorphCircle (transCircleSelf z)).down (ω.1 t)
  simp only [heq, equatorMapToInter_val, ω.2, rodriguesPlusSphere_northPt]
  exact transCircleSphere_eq_rotZSphere z (ω.1 t)

/-! ### 2. Mod-2 Cohomology Surjectivity from $\Lambda S^2$ to $\Omega_N S^2$ -/

private def rotTransHom : _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 ⟶ ΛNS2 :=
  _root_.TopCat.ofHom (rotAct.comp (transCircleSelf.prodMap (ContinuousMap.id ΛNS2Type)))

private lemma rotAct_trans_pullback_eq_snd (m : ℕ) (a : ΛNS2.modTwoCohomology (m + 1)) :
    _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) rotTransHom (m + 1) a =
      _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
        (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΛNS2) (m + 1) a := by
  let zI : _root_.TopCat.sphere.{0} 1 :=
    sphereOneHomeomorphCircle.symm ⟨⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩⟩
  have htransI : sphereOneHomeomorphCircle (transCircleSelf zI) = ⟨1⟩ := by
    rw [transCircleSelf_apply]
    refine ULift.ext (Subtype.ext ?_)
    have hzI : ((sphereOneHomeomorphCircle zI).down : ℂ) = Complex.I := by
      dsimp only [zI]
      rw [Homeomorph.apply_symm_apply]
    change ((-(sphereOneHomeomorphCircle zI).down ^ (-2 : ℤ) : Circle) : ℂ) = 1
    rw [Circle.coe_neg, Circle.coe_zpow, hzI]
    norm_num [Complex.I_sq]
  have hrotI : (sphereOneHomeomorphCircle (transCircleSelf zI)).down = 1 :=
    congrArg ULift.down htransI
  let s : _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 ⟶ _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 :=
    _root_.TopCat.ofHom (transCircleSelf.prodMap (ContinuousMap.id ΛNS2Type))
  let r : _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 ⟶ ΛNS2 := _root_.TopCat.ofHom rotAct
  have hfsr : rotTransHom = s ≫ r := rfl
  rw [← sub_eq_zero]
  refine _root_.TopCat.eq_zero_of_singularSlant_sphere_eq_zero (k := ZMod 2)
    (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) ΛNS2 zI (n := m) _ ?_ ?_
  · rw [map_sub,
      PaperLib.AlgebraicTopology.Cohomology.singularSlant_singularHomology₀Section_eq_pullback,
      PaperLib.AlgebraicTopology.Cohomology.singularSlant_singularHomology₀Section_eq_pullback,
      ← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp,
      ← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp]
    have hl : CartesianMonoidalCategory.lift (_root_.TopCat.ofHom (ContinuousMap.const ΛNS2 zI))
        (𝟙 ΛNS2) ≫ rotTransHom = 𝟙 ΛNS2 := by
      ext ω z
      change rotZSphere (sphereOneHomeomorphCircle (transCircleSelf zI)).down (ω.1 z) = ω.1 z
      rw [hrotI, rotZSphere_one]
      rfl
    have hr : CartesianMonoidalCategory.lift (_root_.TopCat.ofHom (ContinuousMap.const ΛNS2 zI))
        (𝟙 ΛNS2) ≫ CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΛNS2 = 𝟙 ΛNS2 := by
      ext ω z; rfl
    rw [hl, hr, sub_self]
  · rw [map_sub]
    have hsnd0 :
        _root_.TopCat.singularSlant (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2)))
          (_root_.TopCat.sphere.{0} 1) ΛNS2 (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom 1 m (m + 1)
          (add_comm 1 m) (singularHomologyTopCatSphereGenerator (ZMod 2) 0)
          (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
            (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
            (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΛNS2) (m + 1) a) = 0 :=
      (_root_.TopCat.mem_range_singularCohomologyMap_snd_sphere_iff (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) ΛNS2 _).mp ⟨a, rfl⟩
    have hf0 :
        _root_.TopCat.singularSlant (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2)))
          (_root_.TopCat.sphere.{0} 1) ΛNS2 (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom 1 m (m + 1)
          (add_comm 1 m) (singularHomologyTopCatSphereGenerator (ZMod 2) 0)
          (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
            (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) rotTransHom (m + 1) a) = 0 := by
      rw [hfsr, _root_.TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
      have hnat :=
        _root_.TopCat.singularSlant_naturality (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
          (_root_.TopCat.ofHom transCircleSelf) (𝟙 ΛNS2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
          1 m (m + 1) (add_comm 1 m) (singularHomologyTopCatSphereGenerator (ZMod 2) 0)
          (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
            (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) r (m + 1) a)
      have hs_eq : _root_.TopCat.ofHom transCircleSelf ⊗ₘ 𝟙 ΛNS2 = s := by
        ext ⟨z, ω⟩ <;> rfl
      rw [hs_eq, _root_.TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply] at hnat
      rw [hnat]
      have hdeg := ConcreteCategory.congr_hom
        (TauCeti.singularHomologyFunctor_map_topCatSphere_eq_sphereDegree_smul
          0 (𝟙_ (ModuleCat.{0} (ZMod 2))) transCircleSelf)
        (singularHomologyTopCatSphereGenerator (ZMod 2) 0)
      simp only [sphereDegree_zmod2_transCircleSelf, zero_smul, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hdeg
      rw [hdeg, map_zero, LinearMap.zero_apply]
    rw [hf0, hsnd0, sub_zero]

private lemma surjective_fiberIncl_singularCohomologyMap_zmod2 (m : ℕ) :
    Function.Surjective
      (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberIncl) (m + 1)) := by
  intro a
  let fP := _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
    (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom freeLoopEquivPlus.toFun) (m + 1)
  let fM := _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
    (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom freeLoopEquivMinus.toFun) (m + 1)
  let fIHom : _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 ⟶ _root_.TopCat.of ↥(VPlus ∩ VMinus) :=
    _root_.TopCat.ofHom freeLoopEquivInter.toFun
  let fIInvHom : _root_.TopCat.of ↥(VPlus ∩ VMinus) ⟶ _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 :=
    _root_.TopCat.ofHom freeLoopEquivInter.invFun
  let fI := _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
    (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) fIHom (m + 1)
  let CWP := (_root_.TopCat.of ↥VPlus).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (m + 1)
  let CWM := (_root_.TopCat.of ↥VMinus).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (m + 1)
  let xPair : ↥(CWP ⊞ CWM) :=
    (biprod.inl (X := CWP) (Y := CWM)) (fP a) + (biprod.inr (X := CWP) (Y := CWM)) (fM a)
  have : IsIso fI := _root_.TopCat.isIso_singularCohomologyMap
    fIHom fIInvHom
    freeLoopEquivInter.left_inv.some freeLoopEquivInter.right_inv.some
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (m + 1)
  have hinjI : Function.Injective fI := (ModuleCat.mono_iff_injective fI).mp inferInstance
  let mvFrom := _root_.TopCat.singularCohomologyMayerVietorisFromBiprod (X := ΛS2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) VPlus VMinus (m + 1)
  have hker : mvFrom xPair = 0 := by
    apply hinjI
    rw [map_zero]
    have hmv : mvFrom xPair =
        _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom inclVPlus) (m + 1) (fP a) -
        _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom inclVMinus) (m + 1) (fM a) := by
      have hinl := ConcreteCategory.congr_hom
        (_root_.TopCat.inl_singularCohomologyMayerVietorisFromBiprod (X := ΛS2)
          (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2)))
          VPlus VMinus (m + 1)) (fP a)
      have hinr := ConcreteCategory.congr_hom
        (_root_.TopCat.inr_singularCohomologyMayerVietorisFromBiprod (X := ΛS2)
          (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2)))
          VPlus VMinus (m + 1)) (fM a)
      dsimp only [xPair]
      rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
      change (biprod.inl (X := CWP) (Y := CWM) ≫ mvFrom) (fP a) +
        (biprod.inr (X := CWP) (Y := CWM) ≫ mvFrom) (fM a) = _
      rw [hinl, hinr, sub_eq_add_neg]
      rfl
    rw [hmv, map_sub]
    have hP : fI (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
        (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom inclVPlus)
        (m + 1) (fP a)) =
        _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
          (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΛNS2) (m + 1) a := by
      rw [← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp]
      have hhom : ((fIHom ≫ _root_.TopCat.ofHom inclVPlus) ≫
          _root_.TopCat.ofHom freeLoopEquivPlus.toFun :
          _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 ⟶ ΛNS2) =
          CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΛNS2 := by
        ext p t
        exact congrArg (fun q : ΛNS2Type ↦ q.1 t)
          (congrFun (congrArg DFunLike.coe freeLoopEquivPlus_comp_inter_eq_snd) p)
      exact congrArg (fun φ : _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 ⟶ ΛNS2 ↦
        (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) φ (m + 1)) a) hhom
    have hM : fI (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
        (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom inclVMinus)
        (m + 1) (fM a)) =
        _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
          (CartesianMonoidalCategory.snd (_root_.TopCat.sphere.{0} 1) ΛNS2) (m + 1) a := by
      rw [← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp]
      have hhom : ((fIHom ≫ _root_.TopCat.ofHom inclVMinus) ≫
          _root_.TopCat.ofHom freeLoopEquivMinus.toFun :
          _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 ⟶ ΛNS2) = rotTransHom := by
        ext ⟨z, ω⟩ t
        exact congrArg (fun q : ΛNS2Type ↦ q.1 t)
          (congrFun (congrArg DFunLike.coe freeLoopEquivMinus_comp_inter_eq_rotAct) (z, ω))
      have hstep := congrArg (fun φ : _root_.TopCat.sphere.{0} 1 ⊗ ΛNS2 ⟶ ΛNS2 ↦
        (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) φ (m + 1)) a) hhom
      exact hstep.trans (rotAct_trans_pullback_eq_snd m a)
    rw [hP, hM, sub_self]
  have hex := (_root_.TopCat.singularCohomologyMayerVietoris_exact₂ (X := ΛS2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2)))
    isOpen_VPlus isOpen_VMinus VPlus_union_VMinus (m + 1)).moduleCat_range_eq_ker
  have hmem : xPair ∈ LinearMap.range
      (_root_.TopCat.singularCohomologyMayerVietorisToBiprod (X := ΛS2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2)))
        VPlus VMinus (m + 1)).hom := by
    rw [hex]
    exact hker
  obtain ⟨α, hα⟩ := hmem
  refine ⟨α, ?_⟩
  have hfst := congrArg (biprod.fst (X := CWP) (Y := CWM)) hα
  have hlhs : biprod.fst (X := CWP) (Y := CWM)
      (_root_.TopCat.singularCohomologyMayerVietorisToBiprod (X := ΛS2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2)))
        VPlus VMinus (m + 1) α) =
      _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
        (_root_.TopCat.ofHom (ContinuousMap.subtypeVal VPlus)) (m + 1) α := by
    rw [← ConcreteCategory.comp_apply, _root_.TopCat.singularCohomologyMayerVietorisToBiprod_fst]
  have hrhs : biprod.fst (X := CWP) (Y := CWM) xPair = fP a := by
    dsimp only [xPair]
    rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    change (biprod.inl (X := CWP) (Y := CWM) ≫ biprod.fst (X := CWP) (Y := CWM)) (fP a) +
      (biprod.inr (X := CWP) (Y := CWM) ≫ biprod.fst (X := CWP) (Y := CWM)) (fM a) = fP a
    rw [biprod.inl_fst, ConcreteCategory.id_apply, biprod.inr_fst]
    exact add_zero _
  rw [hlhs, hrhs] at hfst
  have hfib : _root_.TopCat.ofHom fiberIncl =
      _root_.TopCat.ofHom fiberInclToVPlus ≫
        _root_.TopCat.ofHom (ContinuousMap.subtypeVal VPlus) := rfl
  rw [hfib, _root_.TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hfst]
  rw [← ConcreteCategory.comp_apply, ← _root_.TopCat.singularCohomologyMap_comp]
  have hid : _root_.TopCat.ofHom fiberInclToVPlus ≫ _root_.TopCat.ofHom freeLoopEquivPlus.toFun =
      𝟙 ΛNS2 := by
    ext ω t
    exact congrArg (fun q : ΛNS2Type ↦ q.1 t)
      (congrFun (congrArg DFunLike.coe freeLoopEquivPlus_comp_fiberInclToVPlus) ω)
  rw [hid, _root_.TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-! ### 3. Infinite Mod-2 Cup Length of $\Lambda S^2$ -/

private def fiberToOmega : C(ΛNS2Type, ΩS2Type) :=
  (basedMapCircleOneHomeomorphPath northPt : ΛNS2Type ≃ₜ ΩS2Type)

private def freeLoopModTwoClass (r : ℕ) : ΛS2.modTwoCohomology (r + 1) :=
  (surjective_fiberIncl_singularCohomologyMap_zmod2 r
    (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
      (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberToOmega) (r + 1)
      (basedLoopModTwoClass (r + 1)))).choose

private lemma fiberIncl_freeLoopModTwoClass (r : ℕ) :
    _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberIncl) (r + 1)
        (freeLoopModTwoClass r) =
      _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberToOmega) (r + 1)
        (basedLoopModTwoClass (r + 1)) :=
  (surjective_fiberIncl_singularCohomologyMap_zmod2 r _).choose_spec

private lemma exists_freeLoop_dyadic_cupProduct (k : ℕ) (hk : 1 ≤ k) :
    ∃ x : ΛS2.modTwoCohomology (2 * (2 ^ k - 1)),
      IsPositiveDegreeCupProduct ΛS2Type (ZMod 2) k x ∧
      _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberIncl)
          (2 * (2 ^ k - 1)) x =
        _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
          (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberToOmega)
          (2 * (2 ^ k - 1)) (basedLoopModTwoClass (2 * (2 ^ k - 1))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨freeLoopModTwoClass 1, IsPositiveDegreeCupProduct.single (by omega) _, ?_⟩
    exact fiberIncl_freeLoopModTwoClass 1
  | succ k hk ih =>
    obtain ⟨y, hy, hy_pull⟩ := ih
    let p := 2 * 2 ^ k
    let q := 2 * (2 ^ k - 1)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have harg : (2 ^ k - 1) + 2 ^ k = 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
    have hdeg : p + q = 2 * (2 ^ (k + 1) - 1) := by dsimp [p, q]; omega
    have hp_pos : 1 ≤ p := by dsimp [p]; omega
    have hcup_ne : p ≠ 0 := by omega
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    obtain ⟨a, ha_cast⟩ :
        ∃ a : ΛS2.modTwoCohomology p,
          _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
            (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberIncl) p a =
          _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
            (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberToOmega) p
            (basedLoopModTwoClass p) := by
      rw [← hp1]
      exact ⟨freeLoopModTwoClass (p - 1), fiberIncl_freeLoopModTwoClass (p - 1)⟩
    refine ⟨ΛS2.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (2 * (2 ^ (k + 1) - 1)) hdeg a y,
      IsPositiveDegreeCupProduct.cup hcup_ne hdeg a hy, ?_⟩
    rw [← _root_.TopCat.singularCup_naturality, ha_cast, hy_pull,
      _root_.TopCat.singularCup_naturality]
    have hchoose : ((Nat.choose (2 ^ k + (2 ^ k - 1)) (2 ^ k) : ℕ) : ZMod 2) = 1 := by
      rw [Nat.add_comm, harg]
      exact zmod2_choose_pow_two_sub_one (k + 1) (2 ^ k) (by rw [pow_succ]; omega)
    have hcup := basedLoopModTwoClass_even_cup (2 ^ k) (2 ^ k - 1)
    rw [hchoose, one_smul] at hcup
    have hc : (2 : ℕ) * (2 ^ k + (2 ^ k - 1)) = 2 * (2 ^ (k + 1) - 1) := by
      rw [pow_succ] at harg ⊢
      omega
    have hcup_fn : ∀ (m1 m2 : ℕ) (hm12 : m1 = m2) (h1 : p + q = m1) (h2 : p + q = m2),
        ΩS2.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
            (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q m1 h1
            (basedLoopModTwoClass p) (basedLoopModTwoClass q) =
          basedLoopModTwoClass m1 →
        ΩS2.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
            (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q m2 h2
            (basedLoopModTwoClass p) (basedLoopModTwoClass q) =
          basedLoopModTwoClass m2 := by
      rintro m1 m2 rfl h1 h2 h
      exact h
    rw [hcup_fn (2 * (2 ^ k + (2 ^ k - 1))) (2 * (2 ^ (k + 1) - 1)) hc (by dsimp [p, q]; ring) hdeg
      hcup]

private lemma freeLoop_exists_cupProduct_ne_zero (k : ℕ) (hk : 1 ≤ k) :
    ∃ (d : ℕ) (x : ΛS2.modTwoCohomology d),
      IsPositiveDegreeCupProduct ΛS2Type (ZMod 2) k x ∧ x ≠ 0 := by
  obtain ⟨x, hx, hx_pull⟩ := exists_freeLoop_dyadic_cupProduct k hk
  refine ⟨2 * (2 ^ k - 1), x, hx, fun hx0 ↦ ?_⟩
  rw [hx0, map_zero] at hx_pull
  have hfib_inj : Function.Injective
      (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
        (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberToOmega)
        (2 * (2 ^ k - 1))) := by
    let e := (basedMapCircleOneHomeomorphPath northPt).toHomotopyEquiv
    have : IsIso (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
        (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (_root_.TopCat.ofHom fiberToOmega)
        (2 * (2 ^ k - 1))) :=
      _root_.TopCat.isIso_singularCohomologyMap
        (_root_.TopCat.ofHom e.toFun) (_root_.TopCat.ofHom e.invFun)
        e.left_inv.some e.right_inv.some
        (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (2 * (2 ^ k - 1))
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  exact basedLoopModTwoClass_ne_zero (2 * (2 ^ k - 1))
    (hfib_inj (hx_pull.symm.trans (map_zero _).symm))

end FreeLoopSphere

/-! ### 4. Main Theorems for $\Lambda S^2$ -/

/-- **Infinite mod-$2$ cup length of $\Lambda S^2$**: the free loop space
$C(\mathrm{Circle}, \mathrm{TopCat.sphere}\ 2)$ has mod-$2$ cup length $\infty$. -/
theorem lsCupLength_freeLoop_sphere_two_zmod2 :
    TauCeti.lsCupLength C(Circle, _root_.TopCat.sphere.{0} 2) (ZMod 2) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun m hm ↦ ?_
  lift m to ℕ using ne_top_of_lt hm
  obtain ⟨d, x, hx, hx0⟩ := FreeLoopSphere.freeLoop_exists_cupProduct_ne_zero (m + 1) (by omega)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) (TauCeti.le_lsCupLength hx hx0)

section CompactSupport

attribute [local instance high] ModuleCat.hasColimitsOfShape

private def compactCocone (X : Type) [TopologicalSpace X] :
    Cocone ({ obj := fun K : Compacts X ↦ _root_.TopCat.of ↥(K : Set X)
              map := fun {K L} h ↦
                _root_.TopCat.ofHom (ContinuousMap.inclusion h.le) } :
      Compacts X ⥤ _root_.TopCat.{0}) where
  pt := _root_.TopCat.of X
  ι := { app := fun K ↦ _root_.TopCat.ofHom (ContinuousMap.subtypeVal (K : Set X)) }

/-- **Compact-support LS category lower bound from positive-degree cup products**: over any field
$K$, if a space $X$ carries a nonzero $n$-fold cup product of positive-degree classes in
$H^*(X; K)$, then there exists a compact subset $C \subseteq X$ with
$(n : \mathbb{N}\infty) \le \mathrm{lsCategoryCount}\ X\ C$. -/
theorem exists_isCompact_lsCategoryCount_ge_of_isPositiveDegreeCupProduct
    (X : Type) [TopologicalSpace X] (K : Type) [Field K] {n d : ℕ}
    {x : (_root_.TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{0} K)) K
      (𝟙_ (ModuleCat.{0} K)) d}
    (hx : IsPositiveDegreeCupProduct X K n x) (hx0 : x ≠ 0) :
    ∃ C : Set X, IsCompact C ∧ (n : ℕ∞) ≤ lsCategoryCount X C := by
  have hdual : (_root_.TopCat.of X).singularCohomologyDualEquiv (k := K) d x ≠ 0 :=
    fun h0 ↦ hx0 (((_root_.TopCat.of X).singularCohomologyDualEquiv (k := K) d).injective
      (h0.trans (map_zero _).symm))
  have hne : ∃ w : ((singularHomologyFunctor (ModuleCat.{0} K) d).obj
      (𝟙_ (ModuleCat.{0} K))).obj (_root_.TopCat.of X),
      (_root_.TopCat.of X).singularKronecker K d x w ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hdual
    ext w
    rw [_root_.TopCat.singularCohomologyDualEquiv_apply]
    exact hall w
  obtain ⟨w, hw⟩ := hne
  let c := compactCocone X
  have hc_emb : ∀ C : Compacts X, Topology.IsEmbedding (c.ι.app C) := fun C ↦
    Topology.IsEmbedding.subtypeVal
  have hc_cov : ∀ S : Set c.pt, IsCompact S → ∃ C : Compacts X, S ⊆ Set.range (c.ι.app C) :=
    fun S hS ↦ ⟨⟨S, hS⟩, fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  have : HasColimitsOfShape (Compacts X) (ModuleCat.{0} K) := inferInstance
  have : HasExactColimitsOfShape (Compacts X) (ModuleCat.{0} K) :=
    TauCeti.moduleCat_ab5OfSize K |>.ofShape (Compacts X)
  have hcolim := TauCeti.isColimitMapCoconeSingularHomology (𝟙_ (ModuleCat.{0} K)) d c hc_emb hc_cov
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} K)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  obtain ⟨C, wC, hwC⟩ := Concrete.isColimit_exists_rep _ hcolim w
  refine ⟨(C : Set X), C.isCompact, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hcat_le : lsCategoryCount X (C : Set X) ≤ n := le_of_lt hlt
  obtain ⟨m, hm_le, ⟨cov⟩⟩ := lsCategoryCount_le_iff.mp hcat_le
  have hcov_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hCE : IsEmpty (C : Set X) := by
      refine ⟨fun p ↦ ?_⟩
      obtain ⟨j, _⟩ := mem_iUnion.mp (cov.subset_iUnion p.2)
      exact Fin.elim0 j
    have h0' : wC = 0 := by
      cases d with
      | zero =>
        exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
          (TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty (𝟙_ (ModuleCat.{0} K))
            (_root_.TopCat.of ↥(C : Set X)))) wC 0
      | succ d' =>
        exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
          (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
            (ModuleCat.{0} K) (d' + 1) (𝟙_ (ModuleCat.{0} K)) (_root_.TopCat.of ↥(C : Set X))
            (Nat.succ_ne_zero d'))) wC 0
    exact hw (by rw [← hwC, h0', map_zero]; exact map_zero _)
  let fNat : Fin n → Fin m := fun i ↦ if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, hcov_pos⟩
  let covN : LSCategoricalCover X (C : Set X) n :=
    { opens := fun i ↦ cov.opens (fNat i)
      subset_iUnion := by
        intro p hp
        obtain ⟨j, hj⟩ := mem_iUnion.mp (cov.subset_iUnion hp)
        refine mem_iUnion.mpr ⟨⟨j.val, j.isLt.trans_le hm_le⟩, ?_⟩
        have hf : fNat ⟨j.val, j.isLt.trans_le hm_le⟩ = j := Fin.ext (by simp [fNat, j.isLt])
        rw [hf]
        exact hj
      nullhomotopic := fun i ↦ cov.nullhomotopic (fNat i) }
  obtain ⟨z, hz⟩ := hx.exists_singularCohomologyπ_eq covN.opens covN.nullhomotopic
  let inclC : _root_.TopCat.of ↥(C : Set X) ⟶ _root_.TopCat.of X := c.ι.app C
  have hmaps : Set.MapsTo inclC Set.univ (⋃ i, (covN.opens i : Set X)) :=
    fun p _ ↦ covN.subset_iUnion p.2
  let pairMap : TopPair.ofSubset (X := _root_.TopCat.of ↥(C : Set X)) Set.univ ⟶
      TopPair.ofSubset (X := _root_.TopCat.of X) (⋃ i, (covN.opens i : Set X)) :=
    TopPair.ofSubsetMap inclC hmaps
  have hpull_zero :
      _root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
        (M := 𝟙_ (ModuleCat.{0} K)) inclC d x = 0 := by
    have hnat' := TopPair.singularCohomologyπ_naturality (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
      (M := 𝟙_ (ModuleCat.{0} K)) pairMap d
    rw [TopPair.ofSubsetMap_fst] at hnat'
    have hnat := ConcreteCategory.congr_hom hnat' z
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, hz] at hnat
    have hz_univ :
        (TopPair.ofSubset (X := _root_.TopCat.of ↥(C : Set X)) Set.univ).singularCohomologyπ
          (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) d = 0 :=
      TopPair.singularCohomologyπ_ofSubset_univ (_root_.TopCat.of ↥(C : Set X)) d
    exact hnat.trans (by rw [hz_univ, ModuleCat.hom_zero, LinearMap.zero_apply]; rfl)
  have hk_nat := ConcreteCategory.congr_hom
    (_root_.TopCat.singularKronecker_naturality (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
      (M := 𝟙_ (ModuleCat.{0} K)) inclC d x) wC
  rw [hpull_zero, map_zero] at hk_nat
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at hk_nat
  rw [ConcreteCategory.comp_apply] at hk_nat
  change 0 = (_root_.TopCat.of X).singularKronecker K d x
      (((singularHomologyFunctor (ModuleCat.{0} K) d).obj (𝟙_ (ModuleCat.{0} K))).map
        (c.ι.app C) wC) at hk_nat
  have hwC' :
      (ConcreteCategory.hom
        (((singularHomologyFunctor (ModuleCat.{0} K) d).obj (𝟙_ (ModuleCat.{0} K))).map
          (c.ι.app C))) wC = w := hwC
  rw [hwC'] at hk_nat
  exact hw hk_nat.symm

/-- **Arbitrarily large LS category for compact subsets of $\Lambda S^2$**: for every
$n \in \mathbb{N}$, there exists a compact subset $K \subseteq \Lambda S^2$ with
$(n : \mathbb{N}\infty) \le \mathrm{lsCategoryCount}\ (\Lambda S^2)\ K$. -/
theorem exists_isCompact_lsCategoryCount_ge_freeLoop_sphere_two (n : ℕ) :
    ∃ K : Set C(Circle, _root_.TopCat.sphere.{0} 2),
      IsCompact K ∧
        (n : ℕ∞) ≤ TauCeti.lsCategoryCount C(Circle, _root_.TopCat.sphere.{0} 2) K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, isCompact_empty, by simp⟩
  · obtain ⟨d, x, hx, hx0⟩ := FreeLoopSphere.freeLoop_exists_cupProduct_ne_zero n hn
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact @exists_isCompact_lsCategoryCount_ge_of_isPositiveDegreeCupProduct
      FreeLoopSphere.ΛS2Type inferInstance (ZMod 2) inferInstance n d x hx hx0

end CompactSupport

/-! ### 5. Open Neighborhood Retraction, ANR Property, and Separation Witness -/

private def freeLoopAmbientHomeo :
    C(Circle, EuclideanSpace ℝ (Fin 3)) ≃ₜ (Circle →ᵇ EuclideanSpace ℝ (Fin 3)) where
  toEquiv := ContinuousMap.equivBoundedOfCompact Circle (EuclideanSpace ℝ (Fin 3))
  continuous_toFun :=
    (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact Circle
      (EuclideanSpace ℝ (Fin 3))).isUniformInducing.isInducing.continuous
  continuous_invFun := by
    rw [(ContinuousMap.isUniformEmbedding_equivBoundedOfCompact Circle
      (EuclideanSpace ℝ (Fin 3))).isUniformInducing.isInducing.continuous_iff]
    change Continuous (fun f : Circle →ᵇ EuclideanSpace ℝ (Fin 3) ↦
      (ContinuousMap.equivBoundedOfCompact Circle (EuclideanSpace ℝ (Fin 3)))
        ((ContinuousMap.equivBoundedOfCompact Circle (EuclideanSpace ℝ (Fin 3))).symm f))
    simp only [Equiv.apply_symm_apply]
    exact continuous_id

/-- The open subset of nowhere-zero continuous loops in $C(\mathrm{Circle}, \mathbb{R}^3)$. -/
def freeLoopSphereTwoOpen : Set C(Circle, EuclideanSpace ℝ (Fin 3)) :=
  {f | ∀ z : Circle, f z ≠ 0}

/-- Membership in `TauCeti.freeLoopSphereTwoOpen` characterizes nowhere-zero loops. -/
@[simp]
theorem mem_freeLoopSphereTwoOpen {f : C(Circle, EuclideanSpace ℝ (Fin 3))} :
    f ∈ freeLoopSphereTwoOpen ↔ ∀ z : Circle, f z ≠ 0 := Iff.rfl

/-- `TauCeti.freeLoopSphereTwoOpen` is open in $C(\mathrm{Circle}, \mathbb{R}^3)$. -/
theorem isOpen_freeLoopSphereTwoOpen : IsOpen freeLoopSphereTwoOpen := by
  let S : Set (Circle →ᵇ EuclideanSpace ℝ (Fin 3)) := {f | ∀ z : Circle, f z ≠ 0}
  have hS : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro f hf
    have hcomp : IsCompact (Set.univ : Set Circle) := isCompact_univ
    obtain ⟨z₀, -, hz₀⟩ := hcomp.exists_isMinOn Set.univ_nonempty
      (continuous_norm.comp f.continuous).continuousOn
    have hε : 0 < ‖f z₀‖ := norm_pos_iff.mpr (hf z₀)
    refine ⟨‖f z₀‖, hε, fun g hg z ↦ ?_⟩
    have hdist : ‖f z - g z‖ < ‖f z₀‖ := by
      calc ‖f z - g z‖ = dist (g z) (f z) := by rw [dist_eq_norm, norm_sub_rev]
        _ ≤ dist g f := BoundedContinuousFunction.dist_coe_le_dist z
        _ < ‖f z₀‖ := hg
    intro hg0
    rw [hg0, sub_zero] at hdist
    exact (hz₀ (Set.mem_univ z)).not_gt hdist
  exact hS.preimage freeLoopAmbientHomeo.continuous

/-- **Open-neighborhood retract model for $\Lambda S^2$**: the free loop space
$C(\mathrm{Circle}, \mathrm{TopCat.sphere}\ 2)$ is a continuous retract of the open set
`freeLoopSphereTwoOpen` in $C(\mathrm{Circle}, \mathbb{R}^3)$. -/
theorem freeLoopSphereTwoRetractOfOpen :
    IsRetract C(Circle, _root_.TopCat.sphere.{0} 2) freeLoopSphereTwoOpen := by
  let ι₀ : C(Circle, _root_.TopCat.sphere.{0} 2) → C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    fun γ ↦ ⟨fun z ↦ (γ z).down.1,
      continuous_subtype_val.comp (continuous_uliftDown.comp γ.continuous)⟩
  have hι₀ : Continuous ι₀ := by
    refine ContinuousMap.continuous_of_continuous_uncurry ι₀ ?_
    exact continuous_subtype_val.comp (continuous_uliftDown.comp
      ((continuous_eval :
          Continuous (fun p : C(Circle, _root_.TopCat.sphere.{0} 2) × Circle ↦ p.1 p.2)).comp
        (continuous_fst.prodMk continuous_snd)))
  let iFun : C(Circle, _root_.TopCat.sphere.{0} 2) → freeLoopSphereTwoOpen := fun γ ↦
    ⟨ι₀ γ, fun z ↦ norm_ne_zero_iff.mp (by
      change ‖(γ z).down.1‖ ≠ 0
      rw [mem_sphere_zero_iff_norm.mp (γ z).down.2]
      exact one_ne_zero)⟩
  let ι : C(C(Circle, _root_.TopCat.sphere.{0} 2), freeLoopSphereTwoOpen) :=
    ⟨iFun, Continuous.subtype_mk hι₀ _⟩
  let rFun : freeLoopSphereTwoOpen → C(Circle, _root_.TopCat.sphere.{0} 2) :=
    fun f ↦ ⟨fun z ↦ ⟨⟨‖f.1.1 z‖⁻¹ • f.1.1 z, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm]
        change ‖f.1 z‖⁻¹ * ‖f.1 z‖ = 1
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (f.2 z)))⟩⟩,
      continuous_uliftUp.comp ((((continuous_norm.comp f.1.continuous).inv₀
        fun z ↦ norm_ne_zero_iff.mpr (f.2 z)).smul f.1.continuous).subtype_mk _)⟩
  have hr_cont : Continuous rFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    have heval : Continuous fun p : freeLoopSphereTwoOpen × Circle ↦ p.1.1.1 p.2 :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact ((continuous_norm.comp heval).inv₀ fun p ↦ norm_ne_zero_iff.mpr (p.1.2 p.2)).smul heval
  refine ⟨ι, ⟨rFun, hr_cont⟩, ContinuousMap.ext fun γ ↦ ContinuousMap.ext fun z ↦
    ULift.ext (Subtype.ext ?_)⟩
  change ‖(γ z).down.1‖⁻¹ • (γ z).down.1 = (γ z).down.1
  rw [mem_sphere_zero_iff_norm.mp (γ z).down.2, inv_one, one_smul]

/-- The free loop space $C(\mathrm{Circle}, \mathrm{TopCat.sphere}\ 2)$ is a metrizable ANR. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_freeLoop_sphere_two :
    IsAbsoluteNeighborhoodRetractForMetrizable C(Circle, _root_.TopCat.sphere.{0} 2) := by
  let E := (Circle →ᵇ EuclideanSpace ℝ (Fin 3))
  have hE_anr : IsAbsoluteNeighborhoodRetractForMetrizable E :=
    (isAbsoluteNeighborhoodRetractForMetrizable_of_convex
      (convex_univ : Convex ℝ (Set.univ : Set E))).of_homeomorph (Homeomorph.Set.univ E)
  have hC_anr : IsAbsoluteNeighborhoodRetractForMetrizable
      C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    hE_anr.of_homeomorph freeLoopAmbientHomeo.symm
  have hopen_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥freeLoopSphereTwoOpen :=
    isOpen_freeLoopSphereTwoOpen.isAbsoluteNeighborhoodRetractForMetrizable hC_anr
  exact hopen_anr.of_retract freeLoopSphereTwoRetractOfOpen

/-- **Arbitrarily large closed LS category on compact subsets of $\Lambda S^2$**: via the ANR
coincidence between open and closed LS category on compact sets, every $n \in \mathbb{N}$ is bounded
above by `closedLsCategoryCount C(Circle, TopCat.sphere 2) K` for a compact subset $K$. -/
theorem exists_isCompact_closedLsCategoryCount_ge_freeLoop_sphere_two (n : ℕ) :
    ∃ K : Set C(Circle, _root_.TopCat.sphere.{0} 2),
      IsCompact K ∧
        (n : ℕ∞) ≤ TauCeti.closedLsCategoryCount C(Circle, _root_.TopCat.sphere.{0} 2) K := by
  obtain ⟨K, hK_compact, hK_cat⟩ := exists_isCompact_lsCategoryCount_ge_freeLoop_sphere_two n
  refine ⟨K, hK_compact, ?_⟩
  rw [isAbsoluteNeighborhoodRetractForMetrizable_freeLoop_sphere_two
    |>.closedLsCategoryCount_eq_lsCategoryCount hK_compact]
  exact hK_cat

/-- **`[Nontrivial]` separation witness** for the free loop space $\Lambda S^2$:
`Circle`, `TopCat.sphere 2`, and `C(Circle, TopCat.sphere 2)` are nontrivial spaces whose mod-$2$
cup lengths are $1$, $1$, and $\infty$ respectively. -/
theorem freeLoopSphereTwo_cupLength_separation_witness :
    Nontrivial Circle ∧
      Nontrivial (_root_.TopCat.sphere.{0} 2) ∧
      Nontrivial C(Circle, _root_.TopCat.sphere.{0} 2) ∧
      TauCeti.lsCupLength Circle (ZMod 2) = 1 ∧
      TauCeti.lsCupLength (_root_.TopCat.sphere.{0} 2) (ZMod 2) = 1 ∧
      TauCeti.lsCupLength C(Circle, _root_.TopCat.sphere.{0} 2) (ZMod 2) = ⊤ := by
  have hcircle_cup : TauCeti.lsCupLength Circle (ZMod 2) = 1 := by
    have hE : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
    have e : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      EuclideanSpace.sphereHomeomorphCircle.symm
    rw [e.toHomotopyEquiv.lsCupLength_eq]
    exact TauCeti.lsCupLength_sphere hE (ZMod 2)
  have hsphere_cup : TauCeti.lsCupLength (_root_.TopCat.sphere.{0} 2) (ZMod 2) = 1 := by
    have hE : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
    have e : _root_.TopCat.sphere.{0} 2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      Homeomorph.ulift
    rw [e.toHomotopyEquiv.lsCupLength_eq]
    exact TauCeti.lsCupLength_sphere hE (ZMod 2)
  have hC_nt : Nontrivial Circle := ⟨⟨(1 : Circle), (-1 : Circle), by
    intro h
    have h' := congrArg (fun z : Circle ↦ (z : ℂ)) h
    norm_num at h'⟩⟩
  have hS2_nt : Nontrivial (_root_.TopCat.sphere.{0} 2) :=
    ⟨⟨FreeLoopSphere.northPt, FreeLoopSphere.southPt, FreeLoopSphere.northPt_ne_southPt⟩⟩
  have hΛ_nt : Nontrivial C(Circle, _root_.TopCat.sphere.{0} 2) :=
    ⟨⟨ContinuousMap.const Circle FreeLoopSphere.northPt,
      ContinuousMap.const Circle FreeLoopSphere.southPt,
      fun h ↦ FreeLoopSphere.northPt_ne_southPt (congrFun (congrArg DFunLike.coe h) 1)⟩⟩
  exact ⟨hC_nt, hS2_nt, hΛ_nt, hcircle_cup, hsphere_cup,
    lsCupLength_freeLoop_sphere_two_zmod2⟩

end TauCeti

