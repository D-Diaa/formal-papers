/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.BundleJet.Leibniz
public import PaperLib.Geometry.Manifold.BundleJet.SymModel
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connection

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-Order Jet Bundles of Vector Bundles

This module constructs arbitrary-order $m$-jet bundles $J^m V$
(`PaperLib.Manifold.BundleJet I F V m`) of a $C^{n+m}$ vector bundle `V : M → Type*` with model
fibre `F` over a manifold `M` modelled on `I : ModelWithCorners 𝕜 E H`
(`[NontriviallyNormedField 𝕜]` with `[IsRCLikeNormedField 𝕜]`, uniformly over `ℝ` and `ℂ`),
generalizing first-order jet bundles to arbitrary order `m : ℕ`.

## Main definitions

* `PaperLib.Manifold.BundleJet.coordChange`: coordinate-change cocycle on
  `SymJetModel 𝕜 E F m`.
* `PaperLib.Manifold.bundleJetCore`, `PaperLib.Manifold.BundleJet`: vector bundle core and
  total space `J^m V` of order-`m` jets.
* `PaperLib.Manifold.BundleJet.instContMDiffVectorBundleInfty`,
  `PaperLib.Manifold.BundleJet.instContMDiffVectorBundleOmega`: `C^∞` and `C^ω` vector bundle
  instances on `BundleJet I F V m`.
* `PaperLib.Manifold.jetSection`, `PaperLib.Manifold.value`,
  `PaperLib.Manifold.HasSameSectionJetAt`, `PaperLib.Manifold.jetPullback`: section jet
  prolongation, order-`0` value projection, contact equivalence, and trivial-bundle jet pullback.
* `PaperLib.Manifold.asymBilinearFin2`: concrete non-symmetric bilinear map on `Fin 2 → 𝕜`.

## Main results

* `PaperLib.Manifold.BundleJet.coordChange_eq_iteratedFDerivWithin_taylorPoly`,
  `PaperLib.Manifold.BundleJet.coordChange_self_apply`,
  `PaperLib.Manifold.BundleJet.coordChange_comp_apply`,
  `PaperLib.Manifold.BundleJet.contMDiffOn_coordChange`,
  `PaperLib.Manifold.bundleJetCore_isContMDiff`,
  `PaperLib.Manifold.BundleJet.contMDiffVectorBundle`: cocycle laws and `C^n` structure on
  `BundleJet I F V m`.
* `PaperLib.Manifold.jetSection_apply_of_contMDiffAt`,
  `PaperLib.Manifold.trivializationAt_jetSection`, `PaperLib.Manifold.value_jetSection`,
  `PaperLib.Manifold.value_surjective`, `PaperLib.Manifold.jetSection_eq_iff`,
  `PaperLib.Manifold.hasSameSectionJetAt_iff_localRep`,
  `PaperLib.Manifold.contMDiffOn_jetSection`, `PaperLib.Manifold.contMDiff_jetSection`:
  trivialization, smoothness, surjectivity, and chart independence of jet sections.
* `PaperLib.Manifold.jetPullback_jetSection`, `PaperLib.Manifold.jetPullback_id`,
  `PaperLib.Manifold.jetPullback_comp`: naturality and contravariant functoriality of
  `jetPullback`.
* `PaperLib.Manifold.asymBilinearFin2_notMem`,
  `PaperLib.Manifold.symmetrizeMultilinear_asymBilinearFin2`,
  `PaperLib.Manifold.sqJetSection_two_apply`, `PaperLib.Manifold.hasSameSectionJetAt_sq_zero_one`,
  `PaperLib.Manifold.not_hasSameSectionJetAt_sq_zero_two`,
  `PaperLib.Manifold.jetPullback_sq_plus_id_two`: concrete order-`2` separation and pullback
  witnesses over `ℝ` and `ℂ`.

## References

* D. J. Saunders, *The Geometry of Jet Bundles* (1989), Cambridge University Press,
  doi:10.1017/cbo9780511526411.
* I. Kolář, P. W. Michor, and J. Slovák, *Natural Operations in Differential Geometry* (1993),
  Springer-Verlag, Berlin, doi:10.1007/978-3-662-02950-3.
* D. Krupka, *Introduction to Global Variational Geometry* (2015), Atlantis Press, Paris,
  doi:10.2991/978-94-6239-073-7.
* J. M. Lee, *Introduction to Smooth Manifolds* (2012), 2nd ed., Springer-Verlag, New York,
  doi:10.1007/978-1-4419-9982-5.

## Tags

jet bundle, vector bundle core, jet prolongation, contact equivalence, jet pullback, manifold
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff Nat

namespace PaperLib.Manifold

/-! ### 1. Higher-order jet bundle core and `C^n` vector bundle structure -/

section BundleJetCore

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

namespace BundleJet

/-- Coordinate-change operator on `SymJetModel 𝕜 E F m` at `y : M` from the chart and
trivialization at `i` to those at `j`, defined via `jetPullbackAmbient` followed by
`symmetrizeJet`. -/
def coordChange (m : ℕ) (i j y : M) : SymJetModel 𝕜 E F m →L[𝕜] SymJetModel 𝕜 E F m :=
  (symmetrizeJet 𝕜 E F m).comp
    ((jetPullbackAmbient
      (fun r : Fin (m + 1) ↦
        iteratedFDerivWithin 𝕜 r.1 (TauCeti.FirstJetBundle.fiberCoordChange I F V i j)
          (range I) (extChartAt I j y))
      (fun r : Fin (m + 1) ↦
        iteratedFDerivWithin 𝕜 r.1 (extChartAt I i ∘ (extChartAt I j).symm)
          (range I) (extChartAt I j y))).comp
      (symJetInclusion 𝕜 E F m))

variable {I F V}

omit [IsRCLikeNormedField 𝕜] in
/-- Defining formula for `PaperLib.Manifold.BundleJet.coordChange`. -/
theorem coordChange_def (m : ℕ) (i j y : M) :
    coordChange I F V m i j y =
      (symmetrizeJet 𝕜 E F m).comp
        ((jetPullbackAmbient
          (fun r : Fin (m + 1) ↦
            iteratedFDerivWithin 𝕜 r.1 (TauCeti.FirstJetBundle.fiberCoordChange I F V i j)
              (range I) (extChartAt I j y))
          (fun r : Fin (m + 1) ↦
            iteratedFDerivWithin 𝕜 r.1 (extChartAt I i ∘ (extChartAt I j).symm)
              (range I) (extChartAt I j y))).comp
          (symJetInclusion 𝕜 E F m)) := by
  rfl

/-- Key polynomial-realization identity for `BundleJet.coordChange`: when `M` and `V` are `C^m`,
the `k`-th component of `coordChange I F V m i j y v` equals the `k`-th iterated chart derivative
within `range I` of the transformed Taylor polynomial of `v`. -/
theorem coordChange_eq_iteratedFDerivWithin_taylorPoly {m : ℕ}
    [IsManifold I m M] [ContMDiffVectorBundle m F V I]
    {i j y : M} (hi : y ∈ TauCeti.FirstJetBundle.baseSet (H := H) F V i)
    (hj : y ∈ TauCeti.FirstJetBundle.baseSet (H := H) F V j)
    (v : SymJetModel 𝕜 E F m) (k : Fin (m + 1)) :
    (coordChange I F V m i j y v k : E [×k.1]→L[𝕜] F) =
      iteratedFDerivWithin 𝕜 k.1
        (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V i j z
          (taylorPoly (extChartAt I i y) v ((extChartAt I i ∘ (extChartAt I j).symm) z)))
        (range I) (extChartAt I j y) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have hi_src := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hi
  have hj_src := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hj
  have hzj : extChartAt I j y ∈ range I :=
    extChartAt_target_subset_range j ((extChartAt I j).map_source hj_src)
  have hzi : extChartAt I i y ∈ range I :=
    extChartAt_target_subset_range i ((extChartAt I i).map_source hi_src)
  have hτ_eq : (extChartAt I i ∘ (extChartAt I j).symm) (extChartAt I j y) = extChartAt I i y := by
    rw [Function.comp_apply, (extChartAt I j).left_inv hj_src]
  have hA : ContDiffWithinAt 𝕜 m (TauCeti.FirstJetBundle.fiberCoordChange I F V i j)
      (range I) (extChartAt I j y) :=
    TauCeti.FirstJetBundle.contDiffWithinAt_fiberCoordChange
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hi).1 hj
  have hτ : ContDiffWithinAt 𝕜 m (extChartAt I i ∘ (extChartAt I j).symm)
      (range I) (extChartAt I j y) := by
    refine contDiffWithinAt_ext_coord_change i j ?_
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨(extChartAt I j).map_source hj_src, ?_⟩
    simp only [mem_preimage, (extChartAt I j).left_inv hj_src]
    exact hi_src
  have hh : ContDiffWithinAt 𝕜 m (taylorPoly (extChartAt I i y) v) (range I)
      ((extChartAt I i ∘ (extChartAt I j).symm) (extChartAt I j y)) :=
    ((contDiff_taylorPoly (extChartAt I i y) v).contDiffWithinAt).of_le le_top
  have hst : MapsTo (extChartAt I i ∘ (extChartAt I j).symm) (range I) (range I) :=
    TauCeti.mapsTo_extChartAt_comp_extChartAt_symm I i j _
  have hcomp_c : ContDiffWithinAt 𝕜 k.1
      (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V i j z
        (taylorPoly (extChartAt I i y) v ((extChartAt I i ∘ (extChartAt I j).symm) z)))
      (range I) (extChartAt I j y) := by
    have hk_le : (k.1 : ℕ∞ω) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.2
    exact (hA.of_le hk_le).clm_apply ((hh.of_le hk_le).comp _ (hτ.of_le hk_le) hst)
  have hsymm_mem : iteratedFDerivWithin 𝕜 k.1
      (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V i j z
        (taylorPoly (extChartAt I i y) v ((extChartAt I i ∘ (extChartAt I j).symm) z)))
      (range I) (extChartAt I j y) ∈ symMultilinearSubmodule 𝕜 E F k.1 :=
    iteratedFDerivWithin_mem_symMultilinear I hzj hcomp_c
  have hpull := iteratedFDerivWithin_clm_apply_comp I.uniqueDiffOn I.uniqueDiffOn hzj hst
    hA hh hτ k
  have htaylor_r : (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1
      (taylorPoly (extChartAt I i y) v) (range I)
      ((extChartAt I i ∘ (extChartAt I j).symm) (extChartAt I j y))) =
      symJetInclusion 𝕜 E F m v := by
    ext r w
    rw [hτ_eq, iteratedFDerivWithin_taylorPoly I hzi v r]
    rfl
  rw [htaylor_r] at hpull
  rw [coordChange_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    symmetrizeJet_apply, ← hpull]
  exact (symmetrizeMultilinear_eq_self_iff
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1))).mpr hsymm_mem

/-- Identity law for `BundleJet.coordChange`: on `baseSet F V i`, `coordChange I F V m i i y`
acts as the identity on `SymJetModel 𝕜 E F m`. -/
theorem coordChange_self_apply {m : ℕ} [IsManifold I m M] [ContMDiffVectorBundle m F V I]
    {i y : M} (hy : y ∈ TauCeti.FirstJetBundle.baseSet (H := H) F V i)
    (v : SymJetModel 𝕜 E F m) :
    coordChange I F V m i i y v = v := by
  have hy_src := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hy
  have hzi : extChartAt I i y ∈ range I :=
    extChartAt_target_subset_range i ((extChartAt I i).map_source hy_src)
  ext k u
  rw [coordChange_eq_iteratedFDerivWithin_taylorPoly hy hy v k]
  have hev : (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V i i z
      (taylorPoly (extChartAt I i y) v ((extChartAt I i ∘ (extChartAt I i).symm) z))) =ᶠ[
        𝓝[range I] extChartAt I i y] taylorPoly (extChartAt I i y) v := by
    have hmem_t : (extChartAt I i).target ∈ 𝓝[range I] extChartAt I i y :=
      extChartAt_target_mem_nhdsWithin_of_mem ((extChartAt I i).map_source hy_src)
    filter_upwards [TauCeti.FirstJetBundle.eventually_extChartAt_symm_mem_baseSet I hy
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hy).2, hmem_t] with z hzb hzt
    simp only [Function.comp_apply, (extChartAt I i).right_inv hzt,
      TauCeti.FirstJetBundle.fiberCoordChange_apply]
    exact (trivializationAt F V i).coordChangeL_same_apply 𝕜
      (((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hzb).1) _
  have hpt : TauCeti.FirstJetBundle.fiberCoordChange I F V i i (extChartAt I i y)
      (taylorPoly (extChartAt I i y) v
        ((extChartAt I i ∘ (extChartAt I i).symm) (extChartAt I i y))) =
      taylorPoly (extChartAt I i y) v (extChartAt I i y) := by
    simp only [Function.comp_apply, (extChartAt I i).left_inv hy_src,
      TauCeti.FirstJetBundle.fiberCoordChange_extChartAt
        ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hy).2]
    exact (trivializationAt F V i).coordChangeL_same_apply 𝕜
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hy).1 _
  rw [hev.iteratedFDerivWithin_eq hpt k.1, iteratedFDerivWithin_taylorPoly I hzi v k]

/-- Cocycle law for `BundleJet.coordChange` on triple overlaps of `baseSet`. -/
theorem coordChange_comp_apply {m : ℕ} [IsManifold I m M] [ContMDiffVectorBundle m F V I]
    {i j l y : M} (hi : y ∈ TauCeti.FirstJetBundle.baseSet (H := H) F V i)
    (hj : y ∈ TauCeti.FirstJetBundle.baseSet (H := H) F V j)
    (hl : y ∈ TauCeti.FirstJetBundle.baseSet (H := H) F V l)
    (v : SymJetModel 𝕜 E F m) :
    coordChange I F V m j l y (coordChange I F V m i j y v) =
      coordChange I F V m i l y v := by
  have hi_src := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hi
  have hj_src := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hj
  have hl_src := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hl
  have hzj : extChartAt I j y ∈ range I :=
    extChartAt_target_subset_range j ((extChartAt I j).map_source hj_src)
  have hzl : extChartAt I l y ∈ range I :=
    extChartAt_target_subset_range l ((extChartAt I l).map_source hl_src)
  let P := taylorPoly (extChartAt I i y) v
  let f_ij : E → F := fun w ↦
    TauCeti.FirstJetBundle.fiberCoordChange I F V i j w
      (P ((extChartAt I i ∘ (extChartAt I j).symm) w))
  let Q := taylorPoly (extChartAt I j y) (coordChange I F V m i j y v)
  have hf_ij_c : ContDiffWithinAt 𝕜 m f_ij (range I) (extChartAt I j y) := by
    have hA : ContDiffWithinAt 𝕜 m (TauCeti.FirstJetBundle.fiberCoordChange I F V i j)
        (range I) (extChartAt I j y) :=
      TauCeti.FirstJetBundle.contDiffWithinAt_fiberCoordChange
        ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hi).1 hj
    have hτ : ContDiffWithinAt 𝕜 m (extChartAt I i ∘ (extChartAt I j).symm)
        (range I) (extChartAt I j y) := by
      refine contDiffWithinAt_ext_coord_change i j ?_
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      refine ⟨(extChartAt I j).map_source hj_src, ?_⟩
      simp only [mem_preimage, (extChartAt I j).left_inv hj_src]
      exact hi_src
    exact hA.clm_apply
      (((contDiff_taylorPoly (extChartAt I i y) v).contDiffWithinAt.of_le le_top).comp _ hτ
        (TauCeti.mapsTo_extChartAt_comp_extChartAt_symm I i j _))
  have hQ_deriv : ∀ r : Fin (m + 1),
      iteratedFDerivWithin 𝕜 r.1 Q (range I) (extChartAt I j y) =
        iteratedFDerivWithin 𝕜 r.1 f_ij (range I) (extChartAt I j y) := fun r ↦ by
    rw [iteratedFDerivWithin_taylorPoly I hzj,
      coordChange_eq_iteratedFDerivWithin_taylorPoly hi hj v r]
  have hτ_jl_eq : (extChartAt I j ∘ (extChartAt I l).symm) (extChartAt I l y) =
      extChartAt I j y := by
    rw [Function.comp_apply, (extChartAt I l).left_inv hl_src]
  have hA_jl : ContDiffWithinAt 𝕜 m (TauCeti.FirstJetBundle.fiberCoordChange I F V j l)
      (range I) (extChartAt I l y) :=
    TauCeti.FirstJetBundle.contDiffWithinAt_fiberCoordChange
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hj).1 hl
  have hτ_jl : ContDiffWithinAt 𝕜 m (extChartAt I j ∘ (extChartAt I l).symm)
      (range I) (extChartAt I l y) := by
    refine contDiffWithinAt_ext_coord_change j l ?_
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨(extChartAt I l).map_source hl_src, ?_⟩
    simp only [mem_preimage, (extChartAt I l).left_inv hl_src]
    exact hj_src
  have hst_jl := TauCeti.mapsTo_extChartAt_comp_extChartAt_symm I j l (range I)
  ext k u
  rw [coordChange_eq_iteratedFDerivWithin_taylorPoly hj hl _ k,
    coordChange_eq_iteratedFDerivWithin_taylorPoly hi hl v k]
  have h1 := iteratedFDerivWithin_clm_apply_comp I.uniqueDiffOn I.uniqueDiffOn hzl hst_jl
    hA_jl ((contDiff_taylorPoly (extChartAt I j y)
      (coordChange I F V m i j y v)).contDiffWithinAt.of_le le_top) hτ_jl k
  have h2 := iteratedFDerivWithin_clm_apply_comp I.uniqueDiffOn I.uniqueDiffOn hzl hst_jl
    hA_jl (by rw [hτ_jl_eq]; exact hf_ij_c) hτ_jl k
  have hjet_eq : (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1 Q (range I)
      ((extChartAt I j ∘ (extChartAt I l).symm) (extChartAt I l y))) =
      (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1 f_ij (range I)
      ((extChartAt I j ∘ (extChartAt I l).symm) (extChartAt I l y))) := by
    ext r w
    rw [hτ_jl_eq, hQ_deriv r]
  have hQf : iteratedFDerivWithin 𝕜 k.1
      (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V j l z
        (Q ((extChartAt I j ∘ (extChartAt I l).symm) z))) (range I) (extChartAt I l y) =
      iteratedFDerivWithin 𝕜 k.1
      (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V j l z
        (f_ij ((extChartAt I j ∘ (extChartAt I l).symm) z))) (range I) (extChartAt I l y) := by
    rw [h1, h2, hjet_eq]
  rw [hQf]
  have hev : (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V j l z
      (f_ij ((extChartAt I j ∘ (extChartAt I l).symm) z))) =ᶠ[𝓝[range I] extChartAt I l y]
      (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V i l z
        (P ((extChartAt I i ∘ (extChartAt I l).symm) z))) := by
    have hl_chart := ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hl).2
    filter_upwards [TauCeti.FirstJetBundle.eventually_extChartAt_symm_mem_baseSet I hi hl_chart,
      TauCeti.FirstJetBundle.eventually_extChartAt_symm_mem_baseSet I hj hl_chart,
      TauCeti.FirstJetBundle.eventually_extChartAt_symm_mem_baseSet I hl hl_chart]
      with z hzi hzj' hzl'
    have hj_mem := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hzj'
    simp only [f_ij, Function.comp_apply, (extChartAt I j).left_inv hj_mem,
      TauCeti.FirstJetBundle.fiberCoordChange_apply]
    exact (trivializationAt F V i).coordChangeL_coordChangeL_apply 𝕜 _ _
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hzi).1
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hzj').1
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hzl').1 _
  have hpt : TauCeti.FirstJetBundle.fiberCoordChange I F V j l (extChartAt I l y)
      (f_ij ((extChartAt I j ∘ (extChartAt I l).symm) (extChartAt I l y))) =
      TauCeti.FirstJetBundle.fiberCoordChange I F V i l (extChartAt I l y)
        (P ((extChartAt I i ∘ (extChartAt I l).symm) (extChartAt I l y))) := by
    simp only [f_ij, Function.comp_apply, (extChartAt I l).left_inv hl_src,
      (extChartAt I j).left_inv hj_src,
      TauCeti.FirstJetBundle.fiberCoordChange_extChartAt
        ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hl).2,
      TauCeti.FirstJetBundle.fiberCoordChange_extChartAt
        ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hj).2]
    exact (trivializationAt F V i).coordChangeL_coordChangeL_apply 𝕜 _ _
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hi).1
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hj).1
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hl).1 _
  rw [hev.iteratedFDerivWithin_eq hpt k.1]

omit [IsRCLikeNormedField 𝕜] in
/-- When `M` and `V` are `C^{n+m}`, the `m`-jet coordinate changes are `C^n` on chart overlaps. -/
theorem contMDiffOn_coordChange {n : ℕ∞ω} {m : ℕ} [IsManifold I (n + m) M]
    [ContMDiffVectorBundle (n + m) F V I] (i j : M) :
    ContMDiffOn I 𝓘(𝕜, SymJetModel 𝕜 E F m →L[𝕜] SymJetModel 𝕜 E F m) n
      (coordChange I F V m i j)
      (TauCeti.FirstJetBundle.baseSet (H := H) F V i ∩
        TauCeti.FirstJetBundle.baseSet (H := H) F V j) := by
  have : IsManifold I n M := .of_le (n := n + m) le_self_add
  set U := TauCeti.FirstJetBundle.baseSet (H := H) F V i ∩
    TauCeti.FirstJetBundle.baseSet (H := H) F V j
  have hUj : U ⊆ (chartAt H j).source := fun y hy ↦
    ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hy.2).2
  set T := (extChartAt I j).target ∩ (extChartAt I j).symm ⁻¹' U
  have hTr : T ⊆ range I := fun z hz ↦ extChartAt_target_subset_range j hz.1
  have hTex : T ⊆ ((extChartAt I j).symm ≫ extChartAt I i).source := by
    rintro z ⟨hz, hzU⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, by
      rw [mem_preimage, extChartAt_source]
      exact ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hzU.1).2⟩
  have hfg : ∀ z ∈ T, ContDiffWithinAt 𝕜 (n + m)
      (TauCeti.FirstJetBundle.fiberCoordChange I F V i j) (range I) z := by
    rintro z ⟨hz, hzU⟩
    rw [← (extChartAt I j).right_inv hz]
    exact TauCeti.FirstJetBundle.contDiffWithinAt_fiberCoordChange
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hzU.1).1 hzU.2
  have hfτ : ∀ z ∈ T, ContDiffWithinAt 𝕜 (n + m)
      (extChartAt I i ∘ (extChartAt I j).symm) (range I) z := by
    intro z hz
    exact contDiffWithinAt_ext_coord_change i j (hTex hz)
  have hg_r : ∀ r : Fin (m + 1), ContDiffOn 𝕜 n
      (fun z ↦ iteratedFDerivWithin 𝕜 r.1 (TauCeti.FirstJetBundle.fiberCoordChange I F V i j)
        (range I) z) T := by
    intro r z hz
    have hle : n + (r.1 : ℕ∞ω) ≤ n + m := by
      gcongr
      exact_mod_cast Nat.le_of_lt_succ r.2
    exact ((hfg z hz).iteratedFDerivWithin_right I.uniqueDiffOn hle (hTr hz)).mono hTr
  have hτ_r : ∀ r : Fin (m + 1), r.1 ≠ 0 → ContDiffOn 𝕜 n
      (fun z ↦ iteratedFDerivWithin 𝕜 r.1 (extChartAt I i ∘ (extChartAt I j).symm)
        (range I) z) T := by
    intro r _ z hz
    have hle : n + (r.1 : ℕ∞ω) ≤ n + m := by
      gcongr
      exact_mod_cast Nat.le_of_lt_succ r.2
    exact ((hfτ z hz).iteratedFDerivWithin_right I.uniqueDiffOn hle (hTr hz)).mono hTr
  have hΨ_amb := contDiffOn_jetPullbackAmbient (F := F) (G := F) hg_r hτ_r
  have hΨ : ContDiffOn 𝕜 n (fun z ↦
      (symmetrizeJet 𝕜 E F m).comp
        ((jetPullbackAmbient
          (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1
            (TauCeti.FirstJetBundle.fiberCoordChange I F V i j) (range I) z)
          (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1
            (extChartAt I i ∘ (extChartAt I j).symm) (range I) z)).comp
          (symJetInclusion 𝕜 E F m))) T :=
    contDiffOn_const.clm_comp (hΨ_amb.clm_comp contDiffOn_const)
  have hmaps : MapsTo (extChartAt I j) U T := fun y hy ↦ by
    have hy' := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hy.2
    exact ⟨(extChartAt I j).map_source hy', by rwa [mem_preimage, (extChartAt I j).left_inv hy']⟩
  refine ((contMDiffOn_iff_contDiffOn.2 hΨ).comp (contMDiffOn_extChartAt.mono hUj)
    hmaps).congr fun y _ ↦ rfl

end BundleJet

variable (m : ℕ) [IsManifold I m M] [ContMDiffVectorBundle m F V I]

/-- The `VectorBundleCore` for the `m`-jet bundle `J^m V`, indexed by `M` with model fibre
`SymJetModel 𝕜 E F m`. -/
def bundleJetCore : VectorBundleCore 𝕜 M (SymJetModel 𝕜 E F m) M where
  baseSet := TauCeti.FirstJetBundle.baseSet F V
  isOpen_baseSet := TauCeti.FirstJetBundle.isOpen_baseSet F V
  indexAt := id
  mem_baseSet_at := TauCeti.FirstJetBundle.mem_baseSet_self F V
  coordChange := BundleJet.coordChange I F V m
  coordChange_self _ _ hy v := BundleJet.coordChange_self_apply hy v
  continuousOn_coordChange i j := by
    have : IsManifold I ((0 : ℕ∞ω) + m) M := by simpa
    have : ContMDiffVectorBundle ((0 : ℕ∞ω) + m) F V I := by simpa
    exact (BundleJet.contMDiffOn_coordChange (n := 0) (m := m) i j).continuousOn
  coordChange_comp _ _ _ _ hy v :=
    BundleJet.coordChange_comp_apply hy.1.1 hy.1.2 hy.2 v

/-- The base sets of `bundleJetCore I F V m` are those of `V`. -/
@[simp]
theorem bundleJetCore_baseSet :
    (bundleJetCore I F V m).baseSet = TauCeti.FirstJetBundle.baseSet (H := H) F V := by
  rfl

/-- The preferred trivialization index at `x` in `bundleJetCore I F V m` is `x`. -/
@[simp]
theorem bundleJetCore_indexAt (x : M) :
    (bundleJetCore I F V m).indexAt x = x := by
  rfl

/-- The coordinate-change map of `bundleJetCore I F V m` is `BundleJet.coordChange`. -/
@[simp]
theorem bundleJetCore_coordChange :
    (bundleJetCore I F V m).coordChange = BundleJet.coordChange I F V m := by
  rfl

/-- The `m`-jet bundle `J^m V` of a `C^m` vector bundle `V` over a `C^m` manifold `M`. -/
abbrev BundleJet : M → Type _ :=
  (bundleJetCore I F V m).Fiber

/-- When `M` and `V` are `C^{n+m}`, `bundleJetCore I F V m` has `C^n` transition functions. -/
theorem bundleJetCore_isContMDiff {n : ℕ∞ω} [IsManifold I (n + m) M]
    [ContMDiffVectorBundle (n + m) F V I] :
    (bundleJetCore I F V m).IsContMDiff I n :=
  ⟨BundleJet.contMDiffOn_coordChange⟩

/-- When `M` and `V` are `C^{n+m}`, `BundleJet I F V m` is a `C^n` vector bundle over `M`. -/
theorem BundleJet.contMDiffVectorBundle {n : ℕ∞ω} [IsManifold I (n + m) M]
    [ContMDiffVectorBundle (n + m) F V I] :
    ContMDiffVectorBundle n (SymJetModel 𝕜 E F m) (BundleJet I F V m) I := by
  have := bundleJetCore_isContMDiff I F V m (n := n)
  exact (bundleJetCore I F V m).instContMDiffVectorBundle

/-- Smoothness instance for `BundleJet I F V m` when `M` and `V` are `C^∞`. -/
instance BundleJet.instContMDiffVectorBundleInfty [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] :
    ContMDiffVectorBundle ∞ (SymJetModel 𝕜 E F m) (BundleJet I F V m) I := by
  have h_eq : (∞ : ℕ∞ω) + (m : ℕ∞ω) = ∞ := by
    change ((⊤ : ℕ∞) : ℕ∞ω) + ((m : ℕ∞) : ℕ∞ω) = ((⊤ : ℕ∞) : ℕ∞ω)
    rw [← WithTop.coe_add, top_add]
  have : IsManifold I (∞ + m) M := by rwa [h_eq]
  have : ContMDiffVectorBundle (∞ + m) F V I := by rwa [h_eq]
  exact BundleJet.contMDiffVectorBundle I F V m

/-- Analyticity instance for `BundleJet I F V m` when `M` and `V` are `C^ω`. -/
instance BundleJet.instContMDiffVectorBundleOmega [IsManifold I ω M]
    [ContMDiffVectorBundle ω F V I] :
    ContMDiffVectorBundle ω (SymJetModel 𝕜 E F m) (BundleJet I F V m) I := by
  have : IsManifold I (ω + m) M := by simpa using (inferInstance : IsManifold I ω M)
  have : ContMDiffVectorBundle (ω + m) F V I := by
    simpa using (inferInstance : ContMDiffVectorBundle ω F V I)
  exact BundleJet.contMDiffVectorBundle I F V m

end BundleJetCore

/-! ### 2. Jet sections, value projection, contact equivalence, and pullback along base maps -/

section JetSectionAndPullback

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

section JetSection

variable (m : ℕ) [IsManifold I m M] [ContMDiffVectorBundle m F V I]

/-- The `m`-jet prolongation `j^m s(x)` of a section `s : ∀ x, V x` at `x : M`, recording the
symmetrized chart derivatives up to order `m` of the local representative `localRep I F s x` at
`extChartAt I x x`. -/
def jetSection (s : ∀ x, V x) (x : M) : BundleJet I F V m x :=
  fun k ↦ symmetrizeMultilinear 𝕜 E F k.1
    (iteratedFDerivWithin 𝕜 k.1 (TauCeti.FirstJetBundle.localRep I F s x)
      (range I) (extChartAt I x x))

/-- Defining formula for `PaperLib.Manifold.jetSection`. -/
theorem jetSection_def (s : ∀ x, V x) (x : M) (k : Fin (m + 1)) :
    (jetSection I F m s x k : E [×k.1]→L[𝕜] F) =
      (symmetrizeMultilinear 𝕜 E F k.1
        (iteratedFDerivWithin 𝕜 k.1 (TauCeti.FirstJetBundle.localRep I F s x)
          (range I) (extChartAt I x x)) : E [×k.1]→L[𝕜] F) := by
  rfl

/-- For a section `C^m` at `x`, `jetSection I F m s x k` is directly the `k`-th iterated chart
derivative of `localRep I F s x` at `extChartAt I x x`. -/
theorem jetSection_apply_of_contMDiffAt {s : ∀ x, V x} {x : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) m (fun y ↦ TotalSpace.mk' F y (s y)) x)
    (k : Fin (m + 1)) :
    (jetSection I F m s x k : E [×k.1]→L[𝕜] F) =
      iteratedFDerivWithin 𝕜 k.1 (TauCeti.FirstJetBundle.localRep I F s x)
        (range I) (extChartAt I x x) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have hx := TauCeti.FirstJetBundle.mem_baseSet_self (H := H) F V x
  have hx_src := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hx
  have hzx : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x ((extChartAt I x).map_source hx_src)
  have hrep : ContDiffWithinAt 𝕜 k.1 (TauCeti.FirstJetBundle.localRep I F s x)
      (range I) (extChartAt I x x) :=
    (TauCeti.FirstJetBundle.contDiffWithinAt_localRep I F hs hx).of_le
      (by exact_mod_cast Nat.le_of_lt_succ k.2)
  rw [jetSection_def]
  exact (symmetrizeMultilinear_eq_self_iff
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1))).mpr
      (iteratedFDerivWithin_mem_symMultilinear I hzx hrep)

/-- The preferred trivialization of `BundleJet I F V m` at `i` applies `BundleJet.coordChange`. -/
theorem trivializationAt_bundleJet_snd (i : M)
    (p : TotalSpace (SymJetModel 𝕜 E F m) (BundleJet I F V m)) :
    (trivializationAt (SymJetModel 𝕜 E F m) (BundleJet I F V m) i p).2 =
      BundleJet.coordChange I F V m p.1 i p.1 p.2 := by
  rfl

/-- In any chart `i` with `y ∈ baseSet F V i`, the trivialized `m`-jet of a section `s` that is
`C^m` at `y` has `k`-th component equal to `iteratedFDerivWithin 𝕜 k.1 (localRep I F s i) (range I)
(extChartAt I i y)`. -/
theorem trivializationAt_jetSection {s : ∀ x, V x} {y i : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) m (fun x ↦ TotalSpace.mk' F x (s x)) y)
    (hi : y ∈ TauCeti.FirstJetBundle.baseSet (H := H) F V i) (k : Fin (m + 1)) :
    ((trivializationAt (SymJetModel 𝕜 E F m) (BundleJet I F V m) i
      ⟨y, jetSection I F m s y⟩).2 k : E [×k.1]→L[𝕜] F) =
      iteratedFDerivWithin 𝕜 k.1 (TauCeti.FirstJetBundle.localRep I F s i)
        (range I) (extChartAt I i y) := by
  have hy := TauCeti.FirstJetBundle.mem_baseSet_self (H := H) F V y
  have hy_src := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hy
  have hi_src := TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hi
  have hzi : extChartAt I i y ∈ range I :=
    extChartAt_target_subset_range i ((extChartAt I i).map_source hi_src)
  have hzy : extChartAt I y y ∈ range I :=
    extChartAt_target_subset_range y ((extChartAt I y).map_source hy_src)
  have htriv : ((trivializationAt (SymJetModel 𝕜 E F m) (BundleJet I F V m) i
      ⟨y, jetSection I F m s y⟩).2 k : E [×k.1]→L[𝕜] F) =
      iteratedFDerivWithin 𝕜 k.1
        (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V y i z
          (taylorPoly (extChartAt I y y) (jetSection I F m s y : SymJetModel 𝕜 E F m)
            ((extChartAt I y ∘ (extChartAt I i).symm) z)))
        (range I) (extChartAt I i y) :=
    BundleJet.coordChange_eq_iteratedFDerivWithin_taylorPoly hy hi
      (jetSection I F m s y : SymJetModel 𝕜 E F m) k
  rw [htriv]
  have hτ_eq : (extChartAt I y ∘ (extChartAt I i).symm) (extChartAt I i y) = extChartAt I y y := by
    rw [Function.comp_apply, (extChartAt I i).left_inv hi_src]
  have hA : ContDiffWithinAt 𝕜 m (TauCeti.FirstJetBundle.fiberCoordChange I F V y i)
      (range I) (extChartAt I i y) :=
    TauCeti.FirstJetBundle.contDiffWithinAt_fiberCoordChange
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hy).1 hi
  have hτ : ContDiffWithinAt 𝕜 m (extChartAt I y ∘ (extChartAt I i).symm)
      (range I) (extChartAt I i y) := by
    refine contDiffWithinAt_ext_coord_change y i ?_
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨(extChartAt I i).map_source hi_src, ?_⟩
    simp only [mem_preimage, (extChartAt I i).left_inv hi_src]
    exact hy_src
  have hst := TauCeti.mapsTo_extChartAt_comp_extChartAt_symm I y i (range I)
  have hrep_y : ContDiffWithinAt 𝕜 m (TauCeti.FirstJetBundle.localRep I F s y)
      (range I) ((extChartAt I y ∘ (extChartAt I i).symm) (extChartAt I i y)) := by
    rw [hτ_eq]
    exact TauCeti.FirstJetBundle.contDiffWithinAt_localRep I F hs hy
  have h1 := iteratedFDerivWithin_clm_apply_comp I.uniqueDiffOn I.uniqueDiffOn hzi hst
    hA ((contDiff_taylorPoly (extChartAt I y y)
      (jetSection I F m s y : SymJetModel 𝕜 E F m)).contDiffWithinAt.of_le le_top) hτ k
  have h2 := iteratedFDerivWithin_clm_apply_comp I.uniqueDiffOn I.uniqueDiffOn hzi hst
    hA hrep_y hτ k
  let j_s : SymJetModel 𝕜 E F m := jetSection I F m s y
  have hjet_eq : (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1
      (taylorPoly (extChartAt I y y) j_s) (range I)
      ((extChartAt I y ∘ (extChartAt I i).symm) (extChartAt I i y))) =
      (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1
      (TauCeti.FirstJetBundle.localRep I F s y) (range I)
      ((extChartAt I y ∘ (extChartAt I i).symm) (extChartAt I i y))) := by
    ext r w
    rw [hτ_eq, iteratedFDerivWithin_taylorPoly I hzy j_s r]
    have hjs_r : (j_s r : E [×r.1]→L[𝕜] F) =
        iteratedFDerivWithin 𝕜 r.1 (TauCeti.FirstJetBundle.localRep I F s y)
          (range I) (extChartAt I y y) :=
      jetSection_apply_of_contMDiffAt I F m hs r
    rw [hjs_r]
  have hpoly_eq_rep : iteratedFDerivWithin 𝕜 k.1
      (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V y i z
        (taylorPoly (extChartAt I y y) (jetSection I F m s y)
          ((extChartAt I y ∘ (extChartAt I i).symm) z))) (range I) (extChartAt I i y) =
      iteratedFDerivWithin 𝕜 k.1
      (fun z ↦ TauCeti.FirstJetBundle.fiberCoordChange I F V y i z
        (TauCeti.FirstJetBundle.localRep I F s y
          ((extChartAt I y ∘ (extChartAt I i).symm) z))) (range I) (extChartAt I i y) := by
    rw [h1, h2, hjet_eq]
  rw [hpoly_eq_rep]
  have hev := (TauCeti.FirstJetBundle.localRep_eventuallyEq_fiberCoordChange I F s hy hi).symm
  have hpt : TauCeti.FirstJetBundle.fiberCoordChange I F V y i (extChartAt I i y)
      (TauCeti.FirstJetBundle.localRep I F s y
        ((extChartAt I y ∘ (extChartAt I i).symm) (extChartAt I i y))) =
      TauCeti.FirstJetBundle.localRep I F s i (extChartAt I i y) := by
    rw [hτ_eq,
      TauCeti.FirstJetBundle.localRep_extChartAt I F s
        ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hy).2,
      TauCeti.FirstJetBundle.localRep_extChartAt I F s
        ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hi).2,
      TauCeti.FirstJetBundle.fiberCoordChange_extChartAt
        ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hi).2]
    exact Trivialization.coordChangeL_apply_snd 𝕜 _ _ (p := ⟨y, s y⟩)
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hy).1
      ((TauCeti.FirstJetBundle.mem_baseSet_iff F V).1 hi).1
  exact hev.iteratedFDerivWithin_eq hpt k.1

/-- Order-`0` fibrewise projection `J^m_x V →L[𝕜] V x`. -/
def value (x : M) : BundleJet I F V m x →L[𝕜] V x :=
  ((trivializationAt F V x).symmL 𝕜 x).comp (evalZeroJet 𝕜 E F m)

/-- Unfolding formula for `PaperLib.Manifold.value`. -/
theorem value_apply (x : M) (j : BundleJet I F V m x) :
    value I F m x j =
      (trivializationAt F V x).symm x ((j ⟨0, Nat.zero_lt_succ m⟩ : E [×0]→L[𝕜] F) 0) := by
  have h : value I F m x j =
      (trivializationAt F V x).symmL 𝕜 x ((j ⟨0, Nat.zero_lt_succ m⟩ : E [×0]→L[𝕜] F) 0) := rfl
  rw [h, Trivialization.symmL_apply _ (mem_baseSet_trivializationAt F V x)]

/-- `value` recovers `s x` on `jetSection I F m s x`. -/
@[simp, grind =]
theorem value_jetSection (s : ∀ x, V x) (x : M) :
    value I F m x (jetSection I F m s x) = s x := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  rw [value_apply]
  have h0 : ((jetSection I F m s x ⟨0, Nat.zero_lt_succ m⟩ : E [×0]→L[𝕜] F) 0) =
      (trivializationAt F V x ⟨x, s x⟩).2 := by
    rw [jetSection_def, symmetrizeMultilinear_apply]
    have h2 : ((0 ! : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin 0),
        iteratedFDerivWithin 𝕜 0 (TauCeti.FirstJetBundle.localRep I F s x)
          (range I) (extChartAt I x x) ((0 : Fin 0 → E) ∘ σ)) =
        TauCeti.FirstJetBundle.localRep I F s x (extChartAt I x x) := by
      simp [iteratedFDerivWithin_zero_apply]
    rw [h2, TauCeti.FirstJetBundle.localRep_extChartAt I F s (mem_chart_source H x)]
  rw [h0]
  exact Trivialization.symm_apply_apply_mk _ (mem_baseSet_trivializationAt F V x) (s x)

/-- Every vector in `V x` is the order-`0` value of an `m`-jet at `x`. -/
theorem value_surjective (x : M) : Function.Surjective (value I F (V := V) m x) := by
  intro w
  let v₀ : E [×0]→L[𝕜] F :=
    (continuousMultilinearCurryFin0 𝕜 E F).symm (trivializationAt F V x ⟨x, w⟩).2
  let j : BundleJet I F V m x := fun k ↦
    if hk : k.1 = 0 then
      ⟨v₀.domDomCongr (finCongr hk.symm), fun σ u ↦ by
        simp only [ContinuousMultilinearMap.domDomCongr_apply]
        exact congrArg v₀ (Subsingleton.elim _ _)⟩
    else 0
  refine ⟨j, ?_⟩
  rw [value_apply]
  have hj0 : (j ⟨0, Nat.zero_lt_succ m⟩ : E [×0]→L[𝕜] F) 0 =
      (trivializationAt F V x ⟨x, w⟩).2 := by
    simp [j, v₀]
  rw [hj0]
  exact Trivialization.symm_apply_apply_mk _ (mem_baseSet_trivializationAt F V x) w

omit [IsRCLikeNormedField 𝕜] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V] [IsManifold I m M] [ContMDiffVectorBundle m F V I] in
/-- Order-`m` section contact equivalence at `x : M`: two sections `s₁, s₂` have the same `m`-jet at
`x` if all chart derivatives up to order `m` of their local representatives at `x` coincide. -/
def HasSameSectionJetAt (s₁ s₂ : ∀ x, V x) (x : M) : Prop :=
  ∀ k ≤ m,
    iteratedFDerivWithin 𝕜 k (TauCeti.FirstJetBundle.localRep I F s₁ x)
        (range I) (extChartAt I x x) =
      iteratedFDerivWithin 𝕜 k (TauCeti.FirstJetBundle.localRep I F s₂ x)
        (range I) (extChartAt I x x)

omit [IsRCLikeNormedField 𝕜] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V] [IsManifold I m M] [ContMDiffVectorBundle m F V I] in
/-- Unfolding lemma for `PaperLib.Manifold.HasSameSectionJetAt`. -/
theorem hasSameSectionJetAt_def (s₁ s₂ : ∀ x, V x) (x : M) :
    HasSameSectionJetAt I F m s₁ s₂ x ↔
      ∀ k ≤ m,
        iteratedFDerivWithin 𝕜 k (TauCeti.FirstJetBundle.localRep I F s₁ x)
            (range I) (extChartAt I x x) =
          iteratedFDerivWithin 𝕜 k (TauCeti.FirstJetBundle.localRep I F s₂ x)
            (range I) (extChartAt I x x) := by
  rfl

omit [IsRCLikeNormedField 𝕜] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V] [IsManifold I m M] [ContMDiffVectorBundle m F V I] in
/-- Reflexivity of `HasSameSectionJetAt I F m · · x`. -/
theorem hasSameSectionJetAt_refl (s : ∀ x, V x) (x : M) :
    HasSameSectionJetAt I F m s s x := by
  intro _ _
  rfl

omit [IsRCLikeNormedField 𝕜] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V] [IsManifold I m M] [ContMDiffVectorBundle m F V I] in
/-- Symmetry of `HasSameSectionJetAt I F m · · x`. -/
theorem hasSameSectionJetAt_symm {s₁ s₂ : ∀ x, V x} {x : M}
    (h : HasSameSectionJetAt I F m s₁ s₂ x) :
    HasSameSectionJetAt I F m s₂ s₁ x := by
  intro k hk
  exact (h k hk).symm

omit [IsRCLikeNormedField 𝕜] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V] [IsManifold I m M] [ContMDiffVectorBundle m F V I] in
/-- Transitivity of `HasSameSectionJetAt I F m · · x`. -/
theorem hasSameSectionJetAt_trans {s₁ s₂ s₃ : ∀ x, V x} {x : M}
    (h₁₂ : HasSameSectionJetAt I F m s₁ s₂ x) (h₂₃ : HasSameSectionJetAt I F m s₂ s₃ x) :
    HasSameSectionJetAt I F m s₁ s₃ x := by
  intro k hk
  exact (h₁₂ k hk).trans (h₂₃ k hk)

omit [IsRCLikeNormedField 𝕜] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V] [IsManifold I m M] [ContMDiffVectorBundle m F V I] in
/-- `HasSameSectionJetAt I F m · · x` is an equivalence relation on sections of `V`. -/
theorem hasSameSectionJetAt_equivalence (x : M) :
    Equivalence (fun s₁ s₂ : ∀ y, V y ↦ HasSameSectionJetAt I F m s₁ s₂ x) :=
  ⟨fun s ↦ hasSameSectionJetAt_refl I F m s x,
   fun h ↦ hasSameSectionJetAt_symm I F m h,
   fun h₁ h₂ ↦ hasSameSectionJetAt_trans I F m h₁ h₂⟩

/-- Two `C^m` sections define equal `m`-jets in `BundleJet I F V m x` if and only if they satisfy
`HasSameSectionJetAt I F m s₁ s₂ x`. -/
theorem jetSection_eq_iff {s₁ s₂ : ∀ x, V x} {x : M}
    (hs₁ : ContMDiffAt I (I.prod 𝓘(𝕜, F)) m (fun y ↦ TotalSpace.mk' F y (s₁ y)) x)
    (hs₂ : ContMDiffAt I (I.prod 𝓘(𝕜, F)) m (fun y ↦ TotalSpace.mk' F y (s₂ y)) x) :
    jetSection I F m s₁ x = jetSection I F m s₂ x ↔
      HasSameSectionJetAt I F m s₁ s₂ x := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
  · let k' : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hk_eq := congrArg (fun j : BundleJet I F V m x ↦ (j k' : E [×k]→L[𝕜] F)) h
    rwa [jetSection_apply_of_contMDiffAt I F m hs₁ k',
      jetSection_apply_of_contMDiffAt I F m hs₂ k'] at hk_eq
  · funext k
    apply Subtype.ext
    rw [jetSection_apply_of_contMDiffAt I F m hs₁ k,
      jetSection_apply_of_contMDiffAt I F m hs₂ k]
    exact h k.1 (Nat.le_of_lt_succ k.2)

/-- Independence of chart: on any chart `i` with `x ∈ baseSet F V i`, `HasSameSectionJetAt` is
equivalent to equality of chart derivatives up to order `m` in chart `i`. -/
theorem hasSameSectionJetAt_iff_localRep {s₁ s₂ : ∀ x, V x} {x i : M}
    (hs₁ : ContMDiffAt I (I.prod 𝓘(𝕜, F)) m (fun y ↦ TotalSpace.mk' F y (s₁ y)) x)
    (hs₂ : ContMDiffAt I (I.prod 𝓘(𝕜, F)) m (fun y ↦ TotalSpace.mk' F y (s₂ y)) x)
    (hi : x ∈ TauCeti.FirstJetBundle.baseSet (H := H) F V i) :
    HasSameSectionJetAt I F m s₁ s₂ x ↔
      ∀ k ≤ m,
        iteratedFDerivWithin 𝕜 k (TauCeti.FirstJetBundle.localRep I F s₁ i)
            (range I) (extChartAt I i x) =
          iteratedFDerivWithin 𝕜 k (TauCeti.FirstJetBundle.localRep I F s₂ i)
            (range I) (extChartAt I i x) := by
  rw [← jetSection_eq_iff I F m hs₁ hs₂]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
  · let k' : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    rw [← trivializationAt_jetSection I F m hs₁ hi k',
      ← trivializationAt_jetSection I F m hs₂ hi k', h]
  · have htriv : (trivializationAt (SymJetModel 𝕜 E F m) (BundleJet I F V m) i
        ⟨x, jetSection I F m s₁ x⟩).2 =
        (trivializationAt (SymJetModel 𝕜 E F m) (BundleJet I F V m) i
        ⟨x, jetSection I F m s₂ x⟩).2 := by
      funext k
      apply Subtype.ext
      rw [trivializationAt_jetSection I F m hs₁ hi k,
        trivializationAt_jetSection I F m hs₂ hi k]
      exact h k.1 (Nat.le_of_lt_succ k.2)
    have hxi : x ∈ (trivializationAt (SymJetModel 𝕜 E F m) (BundleJet I F V m) i).baseSet := hi
    have h1 := Trivialization.symm_apply_apply_mk
      (trivializationAt (SymJetModel 𝕜 E F m) (BundleJet I F V m) i) hxi (jetSection I F m s₁ x)
    have h2 := Trivialization.symm_apply_apply_mk
      (trivializationAt (SymJetModel 𝕜 E F m) (BundleJet I F V m) i) hxi (jetSection I F m s₂ x)
    rw [← h1, ← h2, htriv]

/-- The `m`-jet prolongation of a `C^{n+m}` section on an open subset `U ⊆ M` is a `C^n` section of
`BundleJet I F V m` on `U`. -/
theorem contMDiffOn_jetSection {n : ℕ∞ω} [IsManifold I (n + m) M]
    [ContMDiffVectorBundle (n + m) F V I] {s : ∀ x, V x} {U : Set M} (hU : IsOpen U)
    (hs : ContMDiffOn I (I.prod 𝓘(𝕜, F)) (n + m) (fun x ↦ TotalSpace.mk' F x (s x)) U) :
    ContMDiffOn I (I.prod 𝓘(𝕜, SymJetModel 𝕜 E F m)) n
      (fun x ↦ TotalSpace.mk' (SymJetModel 𝕜 E F m) x (jetSection I F m s x)) U := by
  have : IsManifold I n M := .of_le (n := n + m) le_self_add
  intro x₀ hx₀
  have hsx₀ := hs.contMDiffAt (hU.mem_nhds hx₀)
  have hx₀' : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_section_iff x₀).2 ?_)
  have hrep := TauCeti.FirstJetBundle.contDiffWithinAt_localRep I F hsx₀
    (TauCeti.FirstJetBundle.mem_baseSet_self (H := H) F V x₀)
  have h_each : ∀ k : Fin (m + 1), ContMDiffAt I 𝓘(𝕜, SymMultilinear 𝕜 E F k.1) n
      (fun x ↦ symmetrizeMultilinear 𝕜 E F k.1
        (iteratedFDerivWithin 𝕜 k.1 (TauCeti.FirstJetBundle.localRep I F s x₀)
          (range I) (extChartAt I x₀ x))) x₀ := by
    intro k
    have hle : n + (k.1 : ℕ∞ω) ≤ n + m := by
      gcongr
      exact_mod_cast Nat.le_of_lt_succ k.2
    have h₂ := contMDiffWithinAt_iff_contDiffWithinAt.2
      (hrep.iteratedFDerivWithin_right I.uniqueDiffOn hle
        (extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx₀')))
    have h₃ : ContMDiffAt I 𝓘(𝕜, E [×k.1]→L[𝕜] F) n
        (fun x ↦ iteratedFDerivWithin 𝕜 k.1 (TauCeti.FirstJetBundle.localRep I F s x₀)
          (range I) (extChartAt I x₀ x)) x₀ := by
      rw [← contMDiffWithinAt_univ]
      exact h₂.comp x₀ contMDiffAt_extChartAt.contMDiffWithinAt fun x _ ↦ by
        rw [extChartAt_coe]
        exact mem_range_self _
    exact (symmetrizeMultilinear 𝕜 E F k.1).contMDiffAt.comp x₀ h₃
  have hpi : ContMDiffAt I 𝓘(𝕜, SymJetModel 𝕜 E F m) n
      (fun (x : M) (k : Fin (m + 1)) ↦ symmetrizeMultilinear 𝕜 E F k.1
        (iteratedFDerivWithin 𝕜 k.1 (TauCeti.FirstJetBundle.localRep I F s x₀)
          (range I) (extChartAt I x₀ x))) x₀ :=
    contMDiffWithinAt_pi_module_iff.2 h_each
  refine hpi.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx₀, (TauCeti.FirstJetBundle.isOpen_baseSet (H := H) F V x₀).mem_nhds
    (TauCeti.FirstJetBundle.mem_baseSet_self (H := H) F V x₀)] with x hxU hxb
  funext k
  apply Subtype.ext
  have hsx_m : ContMDiffAt I (I.prod 𝓘(𝕜, F)) m (fun y ↦ TotalSpace.mk' F y (s y)) x :=
    ((hs x hxU).contMDiffAt (hU.mem_nhds hxU)).of_le le_add_self
  have hzx : extChartAt I x₀ x ∈ range I :=
    extChartAt_target_subset_range x₀
      ((extChartAt I x₀).map_source
        (TauCeti.FirstJetBundle.mem_extChartAt_source_of_mem_baseSet I hxb))
  have hrep_x : ContDiffWithinAt 𝕜 k.1 (TauCeti.FirstJetBundle.localRep I F s x₀)
      (range I) (extChartAt I x₀ x) :=
    (TauCeti.FirstJetBundle.contDiffWithinAt_localRep I F hsx_m hxb).of_le
      (by exact_mod_cast Nat.le_of_lt_succ k.2)
  let _ := IsRCLikeNormedField.rclike 𝕜
  rw [trivializationAt_jetSection I F m hsx_m hxb k]
  exact ((symmetrizeMultilinear_eq_self_iff
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1))).mpr
      (iteratedFDerivWithin_mem_symMultilinear I hzx hrep_x)).symm

/-- Global `C^n` smoothness of `jetSection I F m s` for a `C^{n+m}` section `s`. -/
theorem contMDiff_jetSection {n : ℕ∞ω} [IsManifold I (n + m) M]
    [ContMDiffVectorBundle (n + m) F V I]
    {s : ∀ x, V x}
    (hs : ContMDiff I (I.prod 𝓘(𝕜, F)) (n + m) fun x ↦ TotalSpace.mk' F x (s x)) :
    ContMDiff I (I.prod 𝓘(𝕜, SymJetModel 𝕜 E F m)) n
      fun x ↦ TotalSpace.mk' (SymJetModel 𝕜 E F m) x (jetSection I F m s x) := by
  rw [← contMDiffOn_univ] at hs ⊢
  exact contMDiffOn_jetSection I F m isOpen_univ hs

end JetSection

section TrivialPullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] (I'' : ModelWithCorners 𝕜 E'' H'')
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

omit [NormedSpace 𝕜 F] [IsRCLikeNormedField 𝕜] in
/-- For the trivial bundle `Bundle.Trivial M F`, the local representative of `s : M → F` in chart
`i` is `s ∘ (extChartAt I i).symm`. -/
theorem localRep_trivial_eq (s : M → F) (i : M) :
    TauCeti.FirstJetBundle.localRep I F (s : ∀ x, Bundle.Trivial M F x) i =
      s ∘ (extChartAt I i).symm := by
  funext z
  exact TauCeti.FirstJetBundle.localRep_apply I F (s : ∀ x, Bundle.Trivial M F x) i z

/-- Pullback of `m`-jets of the trivial bundle `Bundle.Trivial M F` along a map `f : N → M` at
`x : N`, giving a continuous linear map `BundleJet I F (Bundle.Trivial M F) m (f x) →L[𝕜]
BundleJet I' F (Bundle.Trivial N F) m x`. -/
def jetPullback (m : ℕ) [IsManifold I m M] [IsManifold I' m N]
    (f : N → M) (x : N) :
    BundleJet I F (Bundle.Trivial M F) m (f x) →L[𝕜]
      BundleJet I' F (Bundle.Trivial N F) m x :=
  (symmetrizeJet 𝕜 E' F m).comp
    ((taylorPullbackCLM fun r : Fin (m + 1) ↦
      iteratedFDerivWithin 𝕜 r.1 (writtenInExtChartAt I' I x f)
        (range I') (extChartAt I' x x)).comp
      (symJetInclusion 𝕜 E F m))

/-- Defining formula for `PaperLib.Manifold.jetPullback`. -/
theorem jetPullback_def (m : ℕ) [IsManifold I m M] [IsManifold I' m N]
    (f : N → M) (x : N) :
    jetPullback I F I' m f x =
      (symmetrizeJet 𝕜 E' F m).comp
        ((taylorPullbackCLM fun r : Fin (m + 1) ↦
          iteratedFDerivWithin 𝕜 r.1 (writtenInExtChartAt I' I x f)
            (range I') (extChartAt I' x x)).comp
          (symJetInclusion 𝕜 E F m)) := by
  rfl

/-- Polynomial-realization lemma for `jetPullback`: when `f` is `C^m` at `x`, the `k`-th component
of `jetPullback I F I' m f x j` is the `k`-th chart derivative of `taylorPoly (extChartAt I (f x)
(f x)) j ∘ writtenInExtChartAt I' I x f`. -/
theorem jetPullback_eq_iteratedFDerivWithin_taylorPoly (m : ℕ)
    [IsManifold I m M] [IsManifold I' m N] {f : N → M} {x : N}
    (hf : ContMDiffAt I' I m f x)
    (j : BundleJet I F (Bundle.Trivial M F) m (f x)) (k : Fin (m + 1)) :
    (jetPullback I F I' m f x j k : E' [×k.1]→L[𝕜] F) =
      iteratedFDerivWithin 𝕜 k.1
        (taylorPoly (extChartAt I (f x) (f x)) (j : SymJetModel 𝕜 E F m) ∘
          writtenInExtChartAt I' I x f)
        (range I') (extChartAt I' x x) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  let j₀ : SymJetModel 𝕜 E F m := j
  have hzx : extChartAt I' x x ∈ range I' :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hzf : extChartAt I (f x) (f x) ∈ range I :=
    extChartAt_target_subset_range (f x) (mem_extChartAt_target (f x))
  have hw_eq : writtenInExtChartAt I' I x f (extChartAt I' x x) = extChartAt I (f x) (f x) := by
    simp [writtenInExtChartAt]
  have hw_maps : MapsTo (writtenInExtChartAt I' I x f) (range I') (range I) := fun _ _ ↦ by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe]
    exact mem_range_self _
  have hw_c : ContDiffWithinAt 𝕜 m (writtenInExtChartAt I' I x f) (range I')
      (extChartAt I' x x) := by
    have h1 := (contMDiffAt_iff.1 hf).2
    simpa [univ_inter] using h1
  have hk_le : (k.1 : ℕ∞ω) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hh_c : ContDiffWithinAt 𝕜 m (taylorPoly (extChartAt I (f x) (f x)) j₀) (range I)
      (writtenInExtChartAt I' I x f (extChartAt I' x x)) :=
    (contDiff_taylorPoly _ j₀).contDiffWithinAt.of_le le_top
  have hcomp_c : ContDiffWithinAt 𝕜 k.1
      (taylorPoly (extChartAt I (f x) (f x)) j₀ ∘ writtenInExtChartAt I' I x f)
      (range I') (extChartAt I' x x) :=
    (hh_c.of_le hk_le).comp _ (hw_c.of_le hk_le) hw_maps
  have hsymm_mem := iteratedFDerivWithin_mem_symMultilinear I' hzx hcomp_c
  have hdef : (jetPullback I F I' m f x j k : E' [×k.1]→L[𝕜] F) =
      (symmetrizeMultilinear 𝕜 E' F k.1
        (taylorPullbackCLM
          (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1 (writtenInExtChartAt I' I x f)
            (range I') (extChartAt I' x x))
          (symJetInclusion 𝕜 E F m j₀) k) : E' [×k.1]→L[𝕜] F) := rfl
  rw [hdef]
  suffices hpull : taylorPullbackCLM
      (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1 (writtenInExtChartAt I' I x f)
        (range I') (extChartAt I' x x)) (symJetInclusion 𝕜 E F m j₀) k =
      iteratedFDerivWithin 𝕜 k.1
        (taylorPoly (extChartAt I (f x) (f x)) j₀ ∘ writtenInExtChartAt I' I x f)
        (range I') (extChartAt I' x x) by
    rw [hpull]
    exact (symmetrizeMultilinear_eq_self_iff
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1))).mpr hsymm_mem
  by_cases hk0 : k.1 = 0
  · suffices ∀ (q : Fin (m + 1)) (hq0 : q.1 = 0),
        taylorPullbackCLM
          (fun r : Fin (m + 1) ↦ iteratedFDerivWithin 𝕜 r.1 (writtenInExtChartAt I' I x f)
            (range I') (extChartAt I' x x)) (symJetInclusion 𝕜 E F m j₀) q =
        iteratedFDerivWithin 𝕜 q.1
          (taylorPoly (extChartAt I (f x) (f x)) j₀ ∘ writtenInExtChartAt I' I x f)
          (range I') (extChartAt I' x x) by
      exact this k hk0
    intro q hq0
    have hq_eq : q = 0 := Fin.ext hq0
    subst hq_eq
    ext w
    erw [taylorPullbackCLM_zero]
    change (j₀ 0 : E [×(0 : Fin (m + 1)).1]→L[𝕜] F) 0 =
      taylorPoly (extChartAt I (f x) (f x)) j₀ (writtenInExtChartAt I' I x f (extChartAt I' x x))
    rw [hw_eq]
    have h0 := iteratedFDerivWithin_taylorPoly I hzf j₀ 0
    have h0_app := congrArg (fun M : E [×(0 : Fin (m + 1)).1]→L[𝕜] F ↦ M 0) h0
    exact h0_app.symm
  · rw [taylorPullbackCLM_pos _ _ k hk0,
      iteratedFDerivWithin_comp hh_c hw_c I.uniqueDiffOn I'.uniqueDiffOn hzx hw_maps hk_le]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    let cIdx : Fin (m + 1) :=
      ⟨c.length, Nat.lt_succ_of_le (c.length_le.trans (Nat.le_of_lt_succ k.2))⟩
    change (j₀ cIdx : E [×c.length]→L[𝕜] F) =
      iteratedFDerivWithin 𝕜 c.length (taylorPoly (extChartAt I (f x) (f x)) j₀) (range I)
        (writtenInExtChartAt I' I x f (extChartAt I' x x))
    rw [hw_eq]
    exact (iteratedFDerivWithin_taylorPoly I hzf j₀ cIdx).symm

/-- Naturality of `jetPullback` on `m`-jet sections: pulling back `j^m s(f x)` along a `C^m` map
`f` yields `j^m (s ∘ f)(x)`. -/
@[simp]
theorem jetPullback_jetSection (m : ℕ) [IsManifold I m M] [IsManifold I' m N]
    {f : N → M} {x : N} {s : M → F}
    (hf : ContMDiffAt I' I m f x) (hs : ContMDiffAt I 𝓘(𝕜, F) m s (f x)) :
    jetPullback I F I' m f x
        (jetSection I F m (s : ∀ y, Bundle.Trivial M F y) (f x)) =
      jetSection I' F m ((s ∘ f) : ∀ z, Bundle.Trivial N F z) x := by
  have hs_sec : ContMDiffAt I (I.prod 𝓘(𝕜, F)) m
      (fun y ↦ TotalSpace.mk' F (E := Bundle.Trivial M F) y (s y)) (f x) :=
    (contMDiffAt_section_iff (f x)).2 hs
  have hsf_sec : ContMDiffAt I' (I'.prod 𝓘(𝕜, F)) m
      (fun z ↦ TotalSpace.mk' F (E := Bundle.Trivial N F) z ((s ∘ f) z)) x :=
    (contMDiffAt_section_iff x).2 (hs.comp x hf)
  have hzx : extChartAt I' x x ∈ range I' :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hzf : extChartAt I (f x) (f x) ∈ range I :=
    extChartAt_target_subset_range (f x) (mem_extChartAt_target (f x))
  have hw_eq : writtenInExtChartAt I' I x f (extChartAt I' x x) = extChartAt I (f x) (f x) := by
    simp [writtenInExtChartAt]
  have hw_maps : MapsTo (writtenInExtChartAt I' I x f) (range I') (range I) := fun _ _ ↦ by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe]
    exact mem_range_self _
  have hw_c : ContDiffWithinAt 𝕜 m (writtenInExtChartAt I' I x f) (range I')
      (extChartAt I' x x) := by
    simpa [univ_inter] using (contMDiffAt_iff.1 hf).2
  have hs_rep : ContDiffWithinAt 𝕜 m (s ∘ (extChartAt I (f x)).symm) (range I)
      (writtenInExtChartAt I' I x f (extChartAt I' x x)) := by
    rw [hw_eq, ← localRep_trivial_eq]
    exact TauCeti.FirstJetBundle.contDiffWithinAt_localRep I F hs_sec
      (TauCeti.FirstJetBundle.mem_baseSet_self (H := H) F (Bundle.Trivial M F) (f x))
  funext k
  apply Subtype.ext
  rw [jetPullback_eq_iteratedFDerivWithin_taylorPoly I F I' m hf _ k,
    jetSection_apply_of_contMDiffAt I' F m hsf_sec k, localRep_trivial_eq]
  have hk_le : (k.1 : ℕ∞ω) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hev : ((s ∘ (extChartAt I (f x)).symm) ∘ writtenInExtChartAt I' I x f) =ᶠ[
      𝓝[range I'] extChartAt I' x x] (s ∘ f) ∘ (extChartAt I' x).symm := by
    have hmem_src : (extChartAt I' x).symm ⁻¹' (f ⁻¹' (extChartAt I (f x)).source) ∈
        𝓝[range I'] extChartAt I' x x := by
      refine mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_)
      rw [(extChartAt I' x).left_inv (mem_extChartAt_source x)]
      exact hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
    filter_upwards [hmem_src] with z hz
    simp only [Function.comp_apply, writtenInExtChartAt]
    rw [(extChartAt I (f x)).left_inv hz]
  have hpt : ((s ∘ (extChartAt I (f x)).symm) ∘ writtenInExtChartAt I' I x f)
      (extChartAt I' x x) = ((s ∘ f) ∘ (extChartAt I' x).symm) (extChartAt I' x x) := by
    simp [writtenInExtChartAt]
  rw [← hev.iteratedFDerivWithin_eq hpt k.1]
  let js : SymJetModel 𝕜 E F m := jetSection I F m (s : ∀ y, Bundle.Trivial M F y) (f x)
  change iteratedFDerivWithin 𝕜 k.1
      (taylorPoly (extChartAt I (f x) (f x)) js ∘ writtenInExtChartAt I' I x f)
      (range I') (extChartAt I' x x) = _
  by_cases hk0 : k.1 = 0
  · ext w
    revert w
    rw [hk0]
    intro w
    simp only [iteratedFDerivWithin_zero_apply, Function.comp_apply, hw_eq]
    have h0 := iteratedFDerivWithin_taylorPoly I hzf js ⟨0, Nat.zero_lt_succ m⟩
    have h0_app := congrArg (fun T : E [×0]→L[𝕜] F ↦ T 0) h0
    simp only [iteratedFDerivWithin_zero_apply] at h0_app
    rw [h0_app]
    have hjs0 : (js ⟨0, Nat.zero_lt_succ m⟩ : E [×0]→L[𝕜] F) =
        iteratedFDerivWithin 𝕜 0 (TauCeti.FirstJetBundle.localRep I F
          (s : ∀ y, Bundle.Trivial M F y) (f x)) (range I) (extChartAt I (f x) (f x)) :=
      jetSection_apply_of_contMDiffAt I F m hs_sec ⟨0, Nat.zero_lt_succ m⟩
    rw [hjs0, localRep_trivial_eq]
    rfl
  · rw [iteratedFDerivWithin_comp
      ((contDiff_taylorPoly (extChartAt I (f x) (f x)) js).contDiffWithinAt.of_le le_top)
      hw_c I.uniqueDiffOn I'.uniqueDiffOn hzx hw_maps hk_le,
      iteratedFDerivWithin_comp hs_rep hw_c I.uniqueDiffOn I'.uniqueDiffOn hzx hw_maps hk_le]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine congrArg (fun M ↦ c.compAlongOrderedFinpartition M _) ?_
    change iteratedFDerivWithin 𝕜 c.length (taylorPoly (extChartAt I (f x) (f x)) js) (range I)
        (writtenInExtChartAt I' I x f (extChartAt I' x x)) =
      iteratedFDerivWithin 𝕜 c.length (s ∘ (extChartAt I (f x)).symm) (range I)
        (writtenInExtChartAt I' I x f (extChartAt I' x x))
    rw [hw_eq]
    let cIdx : Fin (m + 1) :=
      ⟨c.length, Nat.lt_succ_of_le (c.length_le.trans (Nat.le_of_lt_succ k.2))⟩
    rw [iteratedFDerivWithin_taylorPoly I hzf js cIdx]
    have hjsc : (js cIdx : E [×c.length]→L[𝕜] F) =
        iteratedFDerivWithin 𝕜 c.length (TauCeti.FirstJetBundle.localRep I F
          (s : ∀ y, Bundle.Trivial M F y) (f x)) (range I) (extChartAt I (f x) (f x)) :=
      jetSection_apply_of_contMDiffAt I F m hs_sec cIdx
    rw [hjsc, localRep_trivial_eq]

/-- Identity functoriality of `jetPullback`: pulling back along `id : M → M` is the identity
continuous linear map. -/
@[simp]
theorem jetPullback_id (m : ℕ) [IsManifold I m M] (x : M) :
    jetPullback I F I m (id : M → M) x = ContinuousLinearMap.id 𝕜 _ := by
  ext j
  funext k
  apply Subtype.ext
  let j₀ : SymJetModel 𝕜 E F m := j
  rw [jetPullback_eq_iteratedFDerivWithin_taylorPoly I F I m contMDiffAt_id j k]
  change iteratedFDerivWithin 𝕜 k.1
      (taylorPoly (extChartAt I x x) j₀ ∘ writtenInExtChartAt I I x id)
      (range I) (extChartAt I x x) = (j₀ k : E [×k.1]→L[𝕜] F)
  have hzx : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hev : (taylorPoly (extChartAt I x x) j₀ ∘ writtenInExtChartAt I I x id) =ᶠ[
      𝓝[range I] extChartAt I x x] taylorPoly (extChartAt I x x) j₀ := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    change taylorPoly (extChartAt I x x) j₀
      (extChartAt I x ((extChartAt I x).symm z)) = taylorPoly (extChartAt I x x) j₀ z
    rw [(extChartAt I x).right_inv hz]
  have hpt : (taylorPoly (extChartAt I x x) j₀ ∘ writtenInExtChartAt I I x id)
      (extChartAt I x x) = taylorPoly (extChartAt I x x) j₀ (extChartAt I x x) := by
    simp [writtenInExtChartAt]
  rw [hev.iteratedFDerivWithin_eq hpt k.1, iteratedFDerivWithin_taylorPoly I hzx j₀ k]

/-- Contravariant composition functoriality of `jetPullback`: for `g : P → N` and `f : N → M` of
class `C^m`, `jetPullback (f ∘ g) = jetPullback g ∘L jetPullback f`. -/
theorem jetPullback_comp (m : ℕ) [IsManifold I m M] [IsManifold I' m N] [IsManifold I'' m P]
    {f : N → M} {g : P → N} {x : P}
    (hf : ContMDiffAt I' I m f (g x)) (hg : ContMDiffAt I'' I' m g x) :
    jetPullback I F I'' m (f ∘ g) x =
      (jetPullback I' F I'' m g x).comp (jetPullback I F I' m f (g x)) := by
  ext j
  funext k
  apply Subtype.ext
  let j₀ : SymJetModel 𝕜 E F m := j
  let j_f : SymJetModel 𝕜 E' F m := jetPullback I F I' m f (g x) j
  have hzx : extChartAt I'' x x ∈ range I'' :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hzg : extChartAt I' (g x) (g x) ∈ range I' :=
    extChartAt_target_subset_range (g x) (mem_extChartAt_target (g x))
  let Tf := taylorPoly (extChartAt I (f (g x)) (f (g x))) j₀
  let h_f : E' → F := Tf ∘ writtenInExtChartAt I' I (g x) f
  let Qg := taylorPoly (extChartAt I' (g x) (g x)) j_f
  have hw_g_eq : writtenInExtChartAt I'' I' x g (extChartAt I'' x x) =
      extChartAt I' (g x) (g x) := by
    simp [writtenInExtChartAt]
  have hw_g_maps : MapsTo (writtenInExtChartAt I'' I' x g) (range I'') (range I') := fun _ _ ↦ by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe]
    exact mem_range_self _
  have hw_g_c : ContDiffWithinAt 𝕜 m (writtenInExtChartAt I'' I' x g) (range I'')
      (extChartAt I'' x x) := by
    simpa [univ_inter] using (contMDiffAt_iff.1 hg).2
  have hw_f_maps : MapsTo (writtenInExtChartAt I' I (g x) f) (range I') (range I) := fun _ _ ↦ by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe]
    exact mem_range_self _
  have hw_f_c : ContDiffWithinAt 𝕜 m (writtenInExtChartAt I' I (g x) f) (range I')
      (extChartAt I' (g x) (g x)) := by
    simpa [univ_inter] using (contMDiffAt_iff.1 hf).2
  have hh_f_c : ContDiffWithinAt 𝕜 m h_f (range I')
      (writtenInExtChartAt I'' I' x g (extChartAt I'' x x)) := by
    rw [hw_g_eq]
    exact ((contDiff_taylorPoly _ j₀).contDiffWithinAt.of_le le_top).comp _ hw_f_c hw_f_maps
  simp only [ContinuousLinearMap.comp_apply]
  rw [jetPullback_eq_iteratedFDerivWithin_taylorPoly I F I'' m (hf.comp x hg) j k,
    jetPullback_eq_iteratedFDerivWithin_taylorPoly I' F I'' m hg _ k]
  change iteratedFDerivWithin 𝕜 k.1
      (Tf ∘ writtenInExtChartAt I'' I x (f ∘ g)) (range I'') (extChartAt I'' x x) =
    iteratedFDerivWithin 𝕜 k.1
      (Qg ∘ writtenInExtChartAt I'' I' x g) (range I'') (extChartAt I'' x x)
  have hev_chart : (h_f ∘ writtenInExtChartAt I'' I' x g) =ᶠ[
      𝓝[range I''] extChartAt I'' x x] (Tf ∘ writtenInExtChartAt I'' I x (f ∘ g)) := by
    have hmem : (extChartAt I'' x).symm ⁻¹' (g ⁻¹' (extChartAt I' (g x)).source) ∈
        𝓝[range I''] extChartAt I'' x x := by
      refine mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_)
      rw [(extChartAt I'' x).left_inv (mem_extChartAt_source x)]
      exact hg.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (g x))
    filter_upwards [hmem] with z hz
    simp only [h_f, Function.comp_apply, writtenInExtChartAt]
    rw [(extChartAt I' (g x)).left_inv hz]
  have hpt_chart : (h_f ∘ writtenInExtChartAt I'' I' x g) (extChartAt I'' x x) =
      (Tf ∘ writtenInExtChartAt I'' I x (f ∘ g)) (extChartAt I'' x x) := by
    simp [h_f, writtenInExtChartAt]
  rw [← hev_chart.iteratedFDerivWithin_eq hpt_chart k.1]
  have hk_le : (k.1 : ℕ∞ω) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.2
  by_cases hk0 : k.1 = 0
  · ext u
    revert u
    rw [hk0]
    intro u
    simp only [iteratedFDerivWithin_zero_apply, Function.comp_apply, hw_g_eq]
    have h0 := iteratedFDerivWithin_taylorPoly I' hzg j_f ⟨0, Nat.zero_lt_succ m⟩
    have h0_app := congrArg (fun M : E' [×0]→L[𝕜] F ↦ M 0) h0
    simp only [iteratedFDerivWithin_zero_apply] at h0_app
    change h_f (extChartAt I' (g x) (g x)) =
      taylorPoly (extChartAt I' (g x) (g x)) j_f (extChartAt I' (g x) (g x))
    rw [h0_app]
    have hjf0 : (j_f ⟨0, Nat.zero_lt_succ m⟩ : E' [×0]→L[𝕜] F) =
        iteratedFDerivWithin 𝕜 0 (Tf ∘ writtenInExtChartAt I' I (g x) f)
          (range I') (extChartAt I' (g x) (g x)) :=
      jetPullback_eq_iteratedFDerivWithin_taylorPoly I F I' m hf j ⟨0, Nat.zero_lt_succ m⟩
    rw [hjf0]
    rfl
  · rw [iteratedFDerivWithin_comp hh_f_c hw_g_c I'.uniqueDiffOn I''.uniqueDiffOn hzx
        hw_g_maps hk_le,
      iteratedFDerivWithin_comp ((contDiff_taylorPoly _ j_f).contDiffWithinAt.of_le le_top)
        hw_g_c I'.uniqueDiffOn I''.uniqueDiffOn hzx hw_g_maps hk_le]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine congrArg (fun M ↦ c.compAlongOrderedFinpartition M _) ?_
    change iteratedFDerivWithin 𝕜 c.length h_f (range I')
        (writtenInExtChartAt I'' I' x g (extChartAt I'' x x)) =
      iteratedFDerivWithin 𝕜 c.length Qg (range I')
        (writtenInExtChartAt I'' I' x g (extChartAt I'' x x))
    rw [hw_g_eq]
    let cIdx : Fin (m + 1) :=
      ⟨c.length, Nat.lt_succ_of_le (c.length_le.trans (Nat.le_of_lt_succ k.2))⟩
    rw [iteratedFDerivWithin_taylorPoly I' hzg j_f cIdx]
    exact (jetPullback_eq_iteratedFDerivWithin_taylorPoly I F I' m hf j cIdx).symm

end TrivialPullback

end JetSectionAndPullback

/-! ### 3. Concrete order-2 witnesses over `ℝ` and `ℂ` -/

section ConcreteWitnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Non-symmetric continuous bilinear map `(Fin 2 → 𝕜) [×2]→L[𝕜] 𝕜` given by `v ↦ v 0 0 * v 1 1`. -/
def asymBilinearFin2 : (Fin 2 → 𝕜) [×2]→L[𝕜] 𝕜 :=
  MultilinearMap.mkContinuous
    (MultilinearMap.mk'
      (fun v ↦ v 0 0 * v 1 1)
      (fun v i x y ↦ by
        fin_cases i <;> simp [add_mul, mul_add])
      (fun v i c x ↦ by
        fin_cases i <;> simp [mul_assoc, mul_left_comm]))
    1
    fun v ↦ by
      change ‖v 0 0 * v 1 1‖ ≤ 1 * ∏ i : Fin 2, ‖v i‖
      rw [one_mul, Fin.prod_univ_two, norm_mul]
      gcongr
      · exact norm_le_pi_norm (v 0) 0
      · exact norm_le_pi_norm (v 1) 1

/-- Pointwise evaluation of `asymBilinearFin2 𝕜`. -/
@[simp]
theorem asymBilinearFin2_apply (v : Fin 2 → (Fin 2 → 𝕜)) :
    asymBilinearFin2 𝕜 v = v 0 0 * v 1 1 := by
  rfl

/-- `asymBilinearFin2 𝕜` is not symmetric, witnessing that `symMultilinearSubmodule 𝕜 (Fin 2 → 𝕜)
𝕜 2` is a proper subspace of `((Fin 2 → 𝕜) [×2]→L[𝕜] 𝕜)` over both `ℝ` and `ℂ`. -/
theorem asymBilinearFin2_notMem :
    asymBilinearFin2 𝕜 ∉ symMultilinearSubmodule 𝕜 (Fin 2 → 𝕜) 𝕜 2 := by
  intro hmem
  let e₀ : Fin 2 → 𝕜 := ![1, 0]
  let e₁ : Fin 2 → 𝕜 := ![0, 1]
  have h := hmem (Equiv.swap 0 1) ![e₀, e₁]
  have hlhs : asymBilinearFin2 𝕜 (![e₀, e₁] ∘ Equiv.swap 0 1) = 0 := by
    simp [asymBilinearFin2_apply, e₀, e₁]
  have hrhs : asymBilinearFin2 𝕜 ![e₀, e₁] = 1 := by
    simp [asymBilinearFin2_apply, e₀, e₁]
  rw [hlhs, hrhs] at h
  exact zero_ne_one h

/-- Explicit symmetrization formula for `asymBilinearFin2 𝕜`:
`symmetrizeMultilinear 2 (asymBilinearFin2 𝕜) v = 2⁻¹ * (v 0 0 * v 1 1 + v 1 0 * v 0 1)`. -/
theorem symmetrizeMultilinear_asymBilinearFin2 (v : Fin 2 → (Fin 2 → 𝕜)) :
    (symmetrizeMultilinear 𝕜 (Fin 2 → 𝕜) 𝕜 2 (asymBilinearFin2 𝕜) :
      (Fin 2 → 𝕜) [×2]→L[𝕜] 𝕜) v =
      (2 : 𝕜)⁻¹ * (v 0 0 * v 1 1 + v 1 0 * v 0 1) := by
  rw [symmetrizeMultilinear_apply]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases eq_or_ne (σ 0) 0 with h0 | h0
    · left
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h0
      · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at h1
        have hval := (σ 1).isLt
        have h0' : (σ 1).1 ≠ 0 := fun hc ↦ h1 (Fin.ext hc)
        exact Fin.ext (by change (σ 1).1 = 1; omega)
    · right
      have h01 : σ 0 = 1 := Fin.ext (by
        have hval := (σ 0).isLt
        have h0' : (σ 0).1 ≠ 0 := fun hc ↦ h0 (Fin.ext hc)
        change (σ 0).1 = 1
        omega)
      apply Equiv.ext
      intro i
      fin_cases i
      · simpa using h01
      · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h01] at h1
        have hval := (σ 1).isLt
        have h1' : (σ 1).1 ≠ 1 := fun hc ↦ h1 (Fin.ext hc)
        have : σ 1 = 0 := Fin.ext (by change (σ 1).1 = 0; omega)
        simpa using this
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [huniv, Finset.sum_pair hne]
  simp [Nat.factorial_two, smul_eq_mul]

/-- Explicit evaluation of the order-`2` component of `j^2(z ↦ z^2)(x)` on `𝕜` (over `ℝ` or `ℂ`):
`2 * v 0 * v 1`. -/
theorem sqJetSection_two_apply (x : 𝕜) (v : Fin 2 → 𝕜) :
    (jetSection 𝓘(𝕜, 𝕜) 𝕜 2 (fun z : 𝕜 ↦ (z ^ 2 : Bundle.Trivial 𝕜 𝕜 z)) x ⟨2, by decide⟩ :
      𝕜 [×2]→L[𝕜] 𝕜) v = 2 * v 0 * v 1 := by
  have hs : ContMDiffAt 𝓘(𝕜, 𝕜) (𝓘(𝕜, 𝕜).prod 𝓘(𝕜, 𝕜)) 2
      (fun y : 𝕜 ↦ TotalSpace.mk' 𝕜 (E := Bundle.Trivial 𝕜 𝕜) y (y ^ 2)) x :=
    (contMDiffAt_section_iff x).2 ((contDiff_id.pow 2).contMDiff.contMDiffAt)
  rw [jetSection_apply_of_contMDiffAt 𝓘(𝕜, 𝕜) 𝕜 2 hs ⟨2, by decide⟩, localRep_trivial_eq]
  have hrg : range (𝓘(𝕜, 𝕜) : 𝕜 → 𝕜) = univ := ModelWithCorners.range_eq_univ 𝓘(𝕜, 𝕜)
  have hsym : ((extChartAt 𝓘(𝕜, 𝕜) x).symm : 𝕜 → 𝕜) = id := rfl
  have hex : extChartAt 𝓘(𝕜, 𝕜) x x = x := rfl
  rw [hrg, hsym, hex, Function.comp_id, iteratedFDerivWithin_univ,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two, iteratedDeriv_pow]
  simp only [Nat.descFactorial_self, Nat.factorial_two, Nat.cast_ofNat, tsub_self, pow_zero,
    mul_one, smul_eq_mul]
  ring

/-- `z ↦ z^2` and `0` have the same `1`-jet at `0 : 𝕜` (both value and first derivative vanish). -/
theorem hasSameSectionJetAt_sq_zero_one :
    HasSameSectionJetAt 𝓘(𝕜, 𝕜) 𝕜 1
      (fun z : 𝕜 ↦ (z ^ 2 : Bundle.Trivial 𝕜 𝕜 z))
      (fun _ : 𝕜 ↦ (0 : Bundle.Trivial 𝕜 𝕜 _)) 0 := by
  intro k hk
  rw [localRep_trivial_eq, localRep_trivial_eq]
  have hrg : range (𝓘(𝕜, 𝕜) : 𝕜 → 𝕜) = univ := ModelWithCorners.range_eq_univ 𝓘(𝕜, 𝕜)
  have hsym : ((extChartAt 𝓘(𝕜, 𝕜) (0 : 𝕜)).symm : 𝕜 → 𝕜) = id := rfl
  have hex : extChartAt 𝓘(𝕜, 𝕜) (0 : 𝕜) 0 = 0 := rfl
  rw [hrg, hsym, hex, Function.comp_id, Function.comp_id, iteratedFDerivWithin_univ,
    iteratedFDerivWithin_univ]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  interval_cases k
  · simp
  · simp [iteratedDeriv_pow]

/-- `z ↦ z^2` and `0` do NOT have the same `2`-jet at `0 : 𝕜`: `j^2(z^2)(0) ≠ j^2(0)(0)`. -/
theorem not_hasSameSectionJetAt_sq_zero_two :
    ¬ HasSameSectionJetAt 𝓘(𝕜, 𝕜) 𝕜 2
      (fun z : 𝕜 ↦ (z ^ 2 : Bundle.Trivial 𝕜 𝕜 z))
      (fun _ : 𝕜 ↦ (0 : Bundle.Trivial 𝕜 𝕜 _)) 0 := by
  intro h
  have h2 := congrArg (fun M : 𝕜 [×2]→L[𝕜] 𝕜 ↦ M ![1, 1]) (h 2 le_rfl)
  rw [localRep_trivial_eq, localRep_trivial_eq] at h2
  have hrg : range (𝓘(𝕜, 𝕜) : 𝕜 → 𝕜) = univ := ModelWithCorners.range_eq_univ 𝓘(𝕜, 𝕜)
  have hsym : ((extChartAt 𝓘(𝕜, 𝕜) (0 : 𝕜)).symm : 𝕜 → 𝕜) = id := rfl
  have hex : extChartAt 𝓘(𝕜, 𝕜) (0 : 𝕜) 0 = 0 := rfl
  rw [hrg, hsym, hex, Function.comp_id, Function.comp_id, iteratedFDerivWithin_univ,
    iteratedFDerivWithin_univ, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two, iteratedDeriv_pow] at h2
  have hconst0 : iteratedDeriv 2 (fun _ : 𝕜 ↦ (0 : 𝕜)) 0 = 0 := by simp
  rw [hconst0] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Nat.descFactorial_self,
    Nat.factorial_two, Nat.cast_ofNat, tsub_self, pow_zero, smul_eq_mul, one_mul] at h2
  exact two_ne_zero h2

/-- Second-order nonlinear pullback witness: pulling back `j^2(y ↦ y^2)(0)` along `f(x) = x + x^2`
at `x = 0` yields `2 * v 0 * v 1` at order `2`, matching `(x + x^2)^2 = x^2 + 2x^3 + x^4`. -/
theorem jetPullback_sq_plus_id_two (v : Fin 2 → 𝕜) :
    (jetPullback 𝓘(𝕜, 𝕜) 𝕜 𝓘(𝕜, 𝕜) 2 (fun x : 𝕜 ↦ x + x ^ 2) 0
      (jetSection 𝓘(𝕜, 𝕜) 𝕜 2 (fun y : 𝕜 ↦ (y ^ 2 : Bundle.Trivial 𝕜 𝕜 y))
        ((fun x : 𝕜 ↦ x + x ^ 2) 0)) ⟨2, by decide⟩ : 𝕜 [×2]→L[𝕜] 𝕜) v =
      2 * v 0 * v 1 := by
  have hf : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜) 2 (fun x : 𝕜 ↦ x + x ^ 2) 0 :=
    (contDiff_id.add (contDiff_id.pow 2)).contMDiff.contMDiffAt
  have hs : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜) 2 (fun y : 𝕜 ↦ y ^ 2) ((fun x : 𝕜 ↦ x + x ^ 2) 0) :=
    (contDiff_id.pow 2).contMDiff.contMDiffAt
  rw [jetPullback_jetSection 𝓘(𝕜, 𝕜) 𝕜 𝓘(𝕜, 𝕜) 2 hf hs]
  have hcomp_c : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜) 2
      ((fun y : 𝕜 ↦ y ^ 2) ∘ (fun x : 𝕜 ↦ x + x ^ 2)) 0 := hs.comp 0 hf
  have hcomp_sec : ContMDiffAt 𝓘(𝕜, 𝕜) (𝓘(𝕜, 𝕜).prod 𝓘(𝕜, 𝕜)) 2
      (fun z : 𝕜 ↦ TotalSpace.mk' 𝕜 (E := Bundle.Trivial 𝕜 𝕜) z (((fun y : 𝕜 ↦ y ^ 2) ∘
        (fun x : 𝕜 ↦ x + x ^ 2)) z)) 0 :=
    (contMDiffAt_section_iff 0).2 hcomp_c
  rw [jetSection_apply_of_contMDiffAt 𝓘(𝕜, 𝕜) 𝕜 2 hcomp_sec ⟨2, by decide⟩, localRep_trivial_eq]
  have hrg : range (𝓘(𝕜, 𝕜) : 𝕜 → 𝕜) = univ := ModelWithCorners.range_eq_univ 𝓘(𝕜, 𝕜)
  have hsym : ((extChartAt 𝓘(𝕜, 𝕜) (0 : 𝕜)).symm : 𝕜 → 𝕜) = id := rfl
  have hex : extChartAt 𝓘(𝕜, 𝕜) (0 : 𝕜) 0 = 0 := rfl
  rw [hrg, hsym, hex, Function.comp_id, iteratedFDerivWithin_univ,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two]
  have hfun_eq : ((fun y : 𝕜 ↦ y ^ 2) ∘ (fun x : 𝕜 ↦ x + x ^ 2)) =
      fun x : 𝕜 ↦ x ^ 2 + (2 * x ^ 3 + x ^ 4) := by
    ext x
    simp only [Function.comp_apply]
    ring
  rw [hfun_eq]
  have hc1 : ContDiffAt 𝕜 2 (fun x : 𝕜 ↦ x ^ 2) 0 := (contDiff_id.pow 2).contDiffAt
  have hc2 : ContDiffAt 𝕜 2 (fun x : 𝕜 ↦ 2 * x ^ 3) 0 :=
    (contDiff_const.mul (contDiff_id.pow 3)).contDiffAt
  have hc3 : ContDiffAt 𝕜 2 (fun x : 𝕜 ↦ x ^ 4) 0 := (contDiff_id.pow 4).contDiffAt
  rw [iteratedDeriv_fun_add hc1 (hc2.add hc3), iteratedDeriv_fun_add hc2 hc3,
    iteratedDeriv_const_mul 2 (contDiff_id.pow 3).contDiffAt,
    iteratedDeriv_pow, iteratedDeriv_pow, iteratedDeriv_pow]
  simp only [Nat.descFactorial_self, Nat.factorial_two, Nat.cast_ofNat, tsub_self, pow_zero,
    mul_one, show 3 - 2 = 1 from rfl, pow_one, mul_zero, show 4 - 2 = 2 from rfl,
    zero_pow (by decide : 2 ≠ 0), add_zero, smul_eq_mul]
  ring

end ConcreteWitnesses

end PaperLib.Manifold
