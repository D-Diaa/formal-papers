/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Systole.Defs
public import PaperLib.Geometry.Riemannian.Systole.FlatUniversalCover

import PaperLib.Geometry.Riemannian.Systole.BallEmbedding
import PaperLib.Geometry.Riemannian.Systole.GaussReduction
import PaperLib.Algebra.Order.OrientationPreserving
import PaperLib.Geometry.Riemannian.EuclideanSplitting
import PaperLib.Geometry.Riemannian.PositiveSpaceForm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Loewner's Torus Systolic Inequality

This module proves Loewner's classical systolic inequality (1949) unconditionally under standard
Lean axioms for every closed connected oriented smooth Riemannian surface `(S, g)` of Euler
characteristic `0` (`TauCeti.deRhamEulerChar (𝓡 2) S = 0`):
$$
\frac{\mathrm{sys}_g(S)^2}{\mathrm{Area}_g(S)} \le \frac{2}{\sqrt{3}}.
$$

The proof combines:
1. **Flat conformal uniformization** (`PaperLib.Geometry.Riemannian.Systole.FlatUniversalCover`):
   existence of `φ ∈ C^∞(S)` such that `ĝ = e^(2φ) g` lifts to a universal Riemannian covering
   `pr : ℝ² → TauCeti.WithMetric ĝ`.
2. **Gauss lattice reduction** (`PaperLib.Geometry.Riemannian.Systole.GaussReduction`): the period
   lattice `Λ = pr⁻¹({x₀}) ⊆ ℝ²` admits a `ℤ`-basis `(e₁, e₂)` satisfying `0 < ‖e₁‖ ≤ ‖e₂‖`
   and `2 |⟪e₁, e₂⟫| ≤ ‖e₁‖²`, hence fundamental parallelogram area
   `|det(e₁, e₂)| ≥ (√3 / 2) ‖e₁‖²`.
3. **Conformal Cauchy--Schwarz averaging** (`isLoewnerSurface_of_deRhamEulerChar_eq_zero`):
   integrating the `g`-lengths of the parallel closed geodesics `t ↦ pr(t e₁ + s e₂)` (`s ∈ [0, 1]`)
   over the fundamental domain and applying Cauchy--Schwarz yields `(√3 / 2) sys_g(S)² ≤ Area_g(S)`.

## Main results

* `PaperLib.Riemannian.isLoewnerSurface_of_deRhamEulerChar_eq_zero`: Loewner's torus inequality
  `PaperLib.Riemannian.IsLoewnerSurface S` for any closed connected oriented surface with
  `TauCeti.deRhamEulerChar (𝓡 2) S = 0`.

## References

* M. Berger, *A Panoramic View of Riemannian Geometry*, Springer-Verlag, Berlin, 2003.
* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser, 2007.
* M. G. Katz, *Systolic Geometry and Topology*, Math. Surveys Monogr. 137, AMS, 2007.
* P. M. Pu, *Some inequalities in certain nonorientable Riemannian manifolds*, Pacific J. Math.
  2 (1952), 55–71.
-/

public section

open CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module Set TauCeti TauCeti.Manifold Topology
open scoped Bundle ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold NNReal
  RealInnerProductSpace TauCeti Topology

namespace PaperLib.Riemannian

universe u

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)

section TorusLoewner

private def isometryEquiv_of_diffeomorph_inner_mfderiv
    (T : Euc2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Euc2)
    (hinner : ∀ (z : Euc2) (u w : Euc2),
      inner ℝ (mfderiv (𝓡 2) (𝓡 2) T z u) (mfderiv (𝓡 2) (𝓡 2) T z w) = inner ℝ u w) :
    Euc2 ≃ᵢ Euc2 := by
  have hinner_f : ∀ (z u w : Euc2),
      inner ℝ (fderiv ℝ T z u) (fderiv ℝ T z w) = inner ℝ u w := fun z u w ↦ by
    have h1 : fderiv ℝ T z u = mfderiv (𝓡 2) (𝓡 2) T z u :=
      congrFun (congrArg DFunLike.coe mfderiv_eq_fderiv.symm) u
    have h2 : fderiv ℝ T z w = mfderiv (𝓡 2) (𝓡 2) T z w :=
      congrFun (congrArg DFunLike.coe mfderiv_eq_fderiv.symm) w
    rw [h1, h2]
    exact hinner z u w
  have hlip : ∀ (Φ : Euc2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Euc2),
      (∀ (z u w : Euc2), inner ℝ (fderiv ℝ Φ z u) (fderiv ℝ Φ z w) = inner ℝ u w) →
      ∀ x y : Euc2, ‖Φ x - Φ y‖ ≤ ‖x - y‖ := by
    intro Φ hΦ x y
    have hdiff : ∀ z ∈ (univ : Set Euc2), DifferentiableAt ℝ Φ z := fun z _ ↦
      (Φ.contMDiff.mdifferentiableAt (x := z) (by simp)).differentiableAt
    have hbound : ∀ z ∈ (univ : Set Euc2), ‖fderiv ℝ Φ z‖ ≤ 1 := by
      intro z _
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      have hsq : ‖fderiv ℝ Φ z u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hΦ z u u]
      exact le_of_sq_le_sq hsq (norm_nonneg u)
    simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      hdiff hbound (mem_univ y) (mem_univ x)
  have hinner_symm : ∀ (z u w : Euc2),
      inner ℝ (fderiv ℝ T.symm z u) (fderiv ℝ T.symm z w) = inner ℝ u w := by
    intro z u w
    have hdiffT : DifferentiableAt ℝ T (T.symm z) :=
      (T.contMDiff.mdifferentiableAt (by simp)).differentiableAt
    have hdiffS : DifferentiableAt ℝ T.symm z :=
      (T.symm.contMDiff.mdifferentiableAt (by simp)).differentiableAt
    have hcomp : fderiv ℝ (T ∘ T.symm) z = (fderiv ℝ T (T.symm z)).comp (fderiv ℝ T.symm z) :=
      fderiv_comp z hdiffT hdiffS
    have hid : (T : Euc2 → Euc2) ∘ (T.symm : Euc2 → Euc2) = id :=
      funext fun a ↦ T.apply_symm_apply a
    rw [hid, fderiv_id] at hcomp
    have hu : fderiv ℝ T (T.symm z) (fderiv ℝ T.symm z u) = u := by
      simpa using (congrFun (congrArg DFunLike.coe hcomp) u).symm
    have hw : fderiv ℝ T (T.symm z) (fderiv ℝ T.symm z w) = w := by
      simpa using (congrFun (congrArg DFunLike.coe hcomp) w).symm
    have h1 := hinner_f (T.symm z) (fderiv ℝ T.symm z u) (fderiv ℝ T.symm z w)
    rw [hu, hw] at h1
    exact h1.symm
  refine
    { toEquiv := T.toEquiv
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ ?_ }
  rw [dist_eq_norm, dist_eq_norm]
  refine le_antisymm (hlip T hinner_f x y) ?_
  simpa using hlip T.symm hinner_symm (T x) (T y)

private lemma deck_translation_of_fiber
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    {ĝ : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)}
    {x₀ : TauCeti.WithMetric ĝ} {pr : Euc2 → TauCeti.WithMetric ĝ}
    (hpr_cov : IsCoveringMap pr) (hpr_loc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) pr)
    (hpr0 : pr 0 = x₀) {v : Euc2} (hv : pr v = x₀) (z : Euc2) :
    pr (z + v) = pr z := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  obtain ⟨h_deck, hh_0, hprh⟩ :=
    IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
      hpr_cov hpr_cov (e₀ := (0 : Euc2)) (f₀ := v) rfl (hv.trans hpr0.symm)
  have hprh_symm : pr ∘ h_deck.symm = pr := funext fun w ↦ by
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using
      (congrFun hprh (h_deck.symm w)).symm
  have hpr_diffeo : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ pr :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq hpr_loc.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hpr_loc.isInvertible_mfderiv
  have hh_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ h_deck :=
    ContMDiff.of_comp_isLocalDiffeomorph hpr_diffeo h_deck.continuous
      (by rw [hprh]; exact hpr_loc.contMDiff)
  have hh_symm_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ h_deck.symm :=
    ContMDiff.of_comp_isLocalDiffeomorph hpr_diffeo h_deck.symm.continuous
      (by rw [hprh_symm]; exact hpr_loc.contMDiff)
  let T_diff : Euc2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Euc2 :=
    { toEquiv := h_deck.toEquiv, contMDiff_toFun := hh_sm, contMDiff_invFun := hh_symm_sm }
  have hT_inner : ∀ (w : Euc2) (u₁ u₂ : TangentSpace (𝓡 2) w),
      inner ℝ (mfderiv (𝓡 2) (𝓡 2) T_diff w u₁) (mfderiv (𝓡 2) (𝓡 2) T_diff w u₂) =
        inner ℝ u₁ u₂ := by
    intro w u₁ u₂
    change inner ℝ (mfderiv (𝓡 2) (𝓡 2) h_deck w u₁) (mfderiv (𝓡 2) (𝓡 2) h_deck w u₂) =
      inner ℝ u₁ u₂
    have h1 : inner ℝ (mfderiv (𝓡 2) (𝓡 2) pr w u₁) (mfderiv (𝓡 2) (𝓡 2) pr w u₂) =
        inner ℝ (mfderiv (𝓡 2) (𝓡 2) (pr ∘ h_deck) w u₁)
          (mfderiv (𝓡 2) (𝓡 2) (pr ∘ h_deck) w u₂) := by rw [hprh]
    rw [← hpr_loc.inner_mfderiv w, h1,
      mfderiv_comp_apply w (hpr_loc.mdifferentiableAt (h_deck w))
        (hh_sm.mdifferentiableAt (by simp)),
      mfderiv_comp_apply w (hpr_loc.mdifferentiableAt (h_deck w))
        (hh_sm.mdifferentiableAt (by simp)),
      hpr_loc.inner_mfderiv (h_deck w)]
  let T_iso : Euc2 ≃ᵢ Euc2 := isometryEquiv_of_diffeomorph_inner_mfderiv T_diff hT_inner
  let T_aff : Euc2 ≃ᵢ Euc2 := T_iso.trans (IsometryEquiv.addRight (-T_iso 0))
  have hT_aff_zero : T_aff 0 = 0 := add_neg_cancel (T_iso 0)
  have hT_aff_norm : ∀ w : Euc2, ‖T_aff w‖ = ‖w‖ := fun w ↦ by
    have h := T_aff.dist_eq w 0
    rwa [hT_aff_zero, dist_zero_right, dist_zero_right] at h
  have hT_aff_inner : ∀ u w : Euc2, inner ℝ (T_aff u) (T_aff w) = inner ℝ u w := fun u w ↦ by
    have hd : ‖T_aff u - T_aff w‖ ^ 2 = ‖u - w‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, T_aff.dist_eq u w]
    rw [norm_sub_sq_real, norm_sub_sq_real, hT_aff_norm u, hT_aff_norm w] at hd
    linarith
  have hT_aff_add : ∀ u w : Euc2, T_aff (u + w) = T_aff u + T_aff w := fun u w ↦ by
    have hsq : ‖T_aff (u + w) - (T_aff u + T_aff w)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hT_aff_norm (u + w), norm_add_sq_real, norm_add_sq_real,
        inner_add_right, hT_aff_inner, hT_aff_inner, inner_add_left, inner_add_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w u,
        hT_aff_norm u, hT_aff_norm w, hT_aff_inner u w, real_inner_comm u w]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hT_aff_smul : ∀ (c : ℝ) (w : Euc2), T_aff (c • w) = c • T_aff w := fun c w ↦ by
    have hsq : ‖T_aff (c • w) - c • T_aff w‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hT_aff_norm (c • w), inner_smul_right, hT_aff_inner,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, hT_aff_norm w]
      nlinarith [sq_abs c, sq_nonneg ‖w‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let L : Euc2 ≃ₗᵢ[ℝ] Euc2 :=
    { toLinearEquiv :=
        { toFun := T_aff, map_add' := hT_aff_add, map_smul' := hT_aff_smul,
          invFun := T_aff.symm, left_inv := T_aff.left_inv, right_inv := T_aff.right_inv }
      norm_map' := hT_aff_norm }
  have hT_aff : ∀ w : Euc2, h_deck w = L w + v := fun w ↦ by
    change h_deck w = (h_deck w + -h_deck 0) + v
    rw [hh_0, neg_add_cancel_right]
  have hnofix : ∀ w : Euc2, L w + v ≠ w := by
    intro w hw
    rw [← hT_aff w] at hw
    have heq_id := hpr_cov.eq_of_comp_eq h_deck.continuous continuous_id hprh w hw
    exact hv0 (hh_0.symm.trans (congrFun heq_id 0))
  -- Orientation preservation at `0` implies `0 < LinearMap.det L`
  let f : Euc2 → S := (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric ĝ → S) ∘ pr
  have hf_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ f :=
    (TauCeti.WithMetric.contMDiff_ofWithMetric (g := ĝ)).comp hpr_loc.contMDiff
  have hf_inv : ∀ w : Euc2, (mfderiv (𝓡 2) (𝓡 2) f w).IsInvertible := by
    intro w
    obtain ⟨A, hA⟩ := hpr_loc.isInvertible_mfderiv w
    have hmf_eq : mfderiv (𝓡 2) (𝓡 2) f w = mfderiv (𝓡 2) (𝓡 2) pr w := by
      dsimp only [f]
      rw [mfderiv_comp w (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (pr w)).mdifferentiableAt
        (hpr_loc.mdifferentiableAt w), TauCeti.WithMetric.mfderiv_ofWithMetric]
      ext u
      rfl
    exact ⟨A, hA.trans hmf_eq.symm⟩
  let o_euc : Manifold.Orientation (𝓡 2) Euc2 (Fin 2) :=
    o.pullback (hf_sm.of_le (by simp)) hf_inv (by simp)
  have h_orient_v : o_euc.orientationAt v = o_euc.orientationAt 0 :=
    o_euc.orientationAt_eq_orientationAt v 0
  have hL_fderiv : mfderiv (𝓡 2) (𝓡 2) h_deck 0 = (L : Euc2 →L[ℝ] Euc2) := by
    have h1 : HasFDerivAt (fun w : Euc2 ↦ L w + v) (L : Euc2 →L[ℝ] Euc2) 0 :=
      (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const v
    have heq : (h_deck : Euc2 → Euc2) = fun w ↦ L w + v := funext hT_aff
    rw [heq]
    exact h1.hasMFDerivAt.mfderiv
  have h_map_orient :
      _root_.Orientation.map (Fin 2) L.toLinearEquiv (o_euc.orientationAt 0) =
        o_euc.orientationAt 0 := by
    have hfv : f v = f 0 := congrArg TauCeti.WithMetric.ofWithMetric (hv.trans hpr0.symm)
    have h_comp_f : f ∘ h_deck = f := funext fun w ↦
      congrArg TauCeti.WithMetric.ofWithMetric (congrFun hprh w)
    have h_chain :
        (mfderiv (𝓡 2) (𝓡 2) f v).comp (mfderiv (𝓡 2) (𝓡 2) h_deck 0) =
          mfderiv (𝓡 2) (𝓡 2) f 0 := by
      have h0 := mfderiv_comp (0 : Euc2) (hf_sm.mdifferentiableAt (by simp))
        (hh_sm.mdifferentiableAt (by simp))
      rw [hh_0] at h0
      rw [← h0, h_comp_f]
    obtain ⟨Df0, hDf0⟩ := hf_inv 0
    obtain ⟨Dfv, hDfv⟩ := hf_inv v
    have hD_comp :
        Dfv.toContinuousLinearMap.comp L.toContinuousLinearEquiv.toContinuousLinearMap =
          Df0.toContinuousLinearMap := by
      rw [hDfv, hDf0, ← hL_fderiv]
      exact h_chain
    have hm0 := o.map_orientationAt_pullback (hf_sm.of_le (by simp)) hf_inv (by simp) 0 Df0 hDf0
    have hmv := o.map_orientationAt_pullback (hf_sm.of_le (by simp)) hf_inv (by simp) v Dfv hDfv
    rw [hfv] at hmv
    have hcomp_le : L.toLinearEquiv.trans Dfv.toLinearEquiv = Df0.toLinearEquiv := by
      ext u
      exact DFunLike.congr_fun hD_comp u
    have hm_eq :
        _root_.Orientation.map (Fin 2) Dfv.toLinearEquiv
          (_root_.Orientation.map (Fin 2) L.toLinearEquiv (o_euc.orientationAt 0)) =
        _root_.Orientation.map (Fin 2) Dfv.toLinearEquiv (o_euc.orientationAt 0) := by
      have hm0' :
          _root_.Orientation.map (Fin 2) Dfv.toLinearEquiv
            (_root_.Orientation.map (Fin 2) L.toLinearEquiv (o_euc.orientationAt 0)) =
          o.orientationAt (f 0) := by
        have h_map_trans :
            _root_.Orientation.map (Fin 2) (L.toLinearEquiv.trans Dfv.toLinearEquiv)
              (o_euc.orientationAt 0) =
            _root_.Orientation.map (Fin 2) Dfv.toLinearEquiv
              (_root_.Orientation.map (Fin 2) L.toLinearEquiv (o_euc.orientationAt 0)) := by
          induction o_euc.orientationAt 0 using Module.Ray.ind with | h g hg => rfl
        rw [← h_map_trans, hcomp_le]
        exact hm0
      have hmv' :
          _root_.Orientation.map (Fin 2) Dfv.toLinearEquiv (o_euc.orientationAt 0) =
          o.orientationAt (f 0) := by
        rw [← h_orient_v]
        exact hmv
      exact hm0'.trans hmv'.symm
    exact (_root_.Orientation.map (Fin 2) Dfv.toLinearEquiv).injective hm_eq
  have hdet_pos : 0 < LinearMap.det (L : Euc2 →ₗ[ℝ] Euc2) := by
    rw [show (L : Euc2 →ₗ[ℝ] Euc2) = (L.toLinearEquiv : Euc2 →ₗ[ℝ] Euc2) from rfl,
      ← LinearEquiv.coe_det]
    exact (PaperLib.Orientation.map_eq_self_iff_det_pos
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearEquiv (o_euc.orientationAt 0)).mp
      h_map_orient
  have hL_refl : L = LinearIsometryEquiv.refl ℝ Euc2 :=
    euclidean_two_linearIsometry_eq_refl_of_det_pos_of_no_fixed_add L v hdet_pos hnofix
  have h_deck_z : h_deck z = z + v := by
    rw [hT_aff z, hL_refl]
    rfl
  rw [← h_deck_z]
  exact congrFun hprh z

private theorem riemannianVolume_euclideanSpace_two_eq_volume
    (inst : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : Euc2 ↦ TangentSpace (𝓡 2) x))
    (s : Set Euc2) (hs : MeasurableSet s) :
    @TauCeti.riemannianVolume _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inst s = (volume : Measure Euc2) s := by
  let _ := inst
  rw [TauCeti.riemannianVolume_apply_of_subset (s := s) (α := (0 : Euc2)) (by simp),
    TauCeti.chartRiemannianVolume_apply (0 : Euc2) hs]
  have himg : extChartAt (𝓡 2) (0 : Euc2) '' (s ∩ (extChartAt (𝓡 2) (0 : Euc2)).source) = s := by
    simp
  rw [himg]
  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  let e2 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 := finCongr (by simp)
  let bstd := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex e2.symm
  let L_eq : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    bstd.equiv b (Equiv.refl _)
  let L_b : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := L_eq.toLinearMap
  have hgram_eq : ∀ x : Euc2,
      (_root_.Riemannian.Tensor.chartGramMatrix (I := 𝓡 2) (0 : Euc2) x).det =
        LinearMap.det L_b ^ 2 := by
    intro x
    generalize hM : LinearMap.toMatrix bstd bstd L_b = M
    have hgram_mat :
        _root_.Riemannian.Tensor.chartGramMatrix (I := 𝓡 2) (0 : Euc2) x = M.transpose * M := by
      ext i j
      rw [_root_.Riemannian.Tensor.chartGramMatrix_apply, Matrix.mul_apply]
      have hbf : ∀ k, _root_.Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) (0 : Euc2) k x = b k :=
        fun k ↦ by
          simp [_root_.Riemannian.Tensor.chartLocalFrame_eq_symmL, b]
          rfl
      rw [hbf i, hbf j]
      have hbi_eq : b i = ∑ k, M k i • bstd k := by
        have h1 : L_b (bstd i) = b i := by
          simp [L_b, L_eq]
        rw [← h1, ← bstd.sum_repr (L_b (bstd i))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hM, LinearMap.toMatrix_apply]
      have hbj_eq : b j = ∑ l, M l j • bstd l := by
        have h1 : L_b (bstd j) = b j := by
          simp [L_b, L_eq]
        rw [← h1, ← bstd.sum_repr (L_b (bstd j))]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← hM, LinearMap.toMatrix_apply]
      have hinner_bij :
          @inner ℝ (TangentSpace (𝓡 2) x) _ (b i) (b j) =
            ∑ k, ∑ l, M k i * M l j * inner ℝ (bstd k) (bstd l) := by
        change inner ℝ (b i) (b j) = _
        rw [hbi_eq, hbj_eq]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hinner_bij]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsum_l : ∑ l, M k i * M l j * inner ℝ (bstd k) (bstd l) = M k i * M k j := by
        rw [Finset.sum_eq_single k]
        · have horth_k : inner ℝ (bstd k) (bstd k) = 1 := by
            have h1 : ‖bstd k‖ = 1 := by simp [bstd]
            rw [real_inner_self_eq_norm_sq, h1, one_pow]
          rw [horth_k, mul_one]
        · intro l _ hlk
          have horth_lk : inner ℝ (bstd k) (bstd l) = 0 := by
            simpa [bstd] using
              (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (e2.injective.ne hlk.symm)
          rw [horth_lk, mul_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hsum_l, Matrix.transpose_apply, mul_comm]
    rw [hgram_mat, Matrix.det_mul, Matrix.det_transpose, ← sq, ← hM, LinearMap.det_toMatrix bstd]
  simp_rw [TauCeti.chartVolumeDensity_def, hgram_eq, Real.sqrt_sq_eq_abs]
  rw [setLIntegral_const]
  have hpar_eq : parallelepiped b = L_b '' parallelepiped bstd := by
    ext z
    simp only [parallelepiped, mem_image]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨∑ i, t i • bstd i, ⟨t, ht, rfl⟩, by simpa [L_b, L_eq] using h⟩,
      fun ⟨w, ⟨t, ht, h1⟩, h2⟩ ↦ ⟨t, ht, by rw [← h2, ← h1]; simp [L_b, L_eq]⟩⟩
  have hstd_par : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (parallelepiped bstd) = 1 := by
    have hpe :
        parallelepiped bstd = parallelepiped (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
      ext z
      simp only [parallelepiped]
      refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨t ∘ e2.symm, ⟨fun i ↦ ht.1 _, fun i ↦ ht.2 _⟩, ?_⟩,
        fun ⟨t, ht, h⟩ ↦ ⟨t ∘ e2, ⟨fun i ↦ ht.1 _, fun i ↦ ht.2 _⟩, ?_⟩⟩
      · rw [← h]
        simpa [bstd] using
          e2.symm.sum_comp (fun i ↦ t i • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (e2 i))
      · rw [← h]
        simpa [bstd] using
          (e2.symm.sum_comp
            (fun i ↦ t (e2 i) • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (e2 i))).symm
    rw [hpe, ← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.addHaar_self
  have hvol_par :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (parallelepiped b) =
        ENNReal.ofReal |LinearMap.det L_b| := by
    rw [hpar_eq, Measure.addHaar_image_linearMap, hstd_par, mul_one]
  have hsmul :=
    Measure.isAddLeftInvariant_eq_smul_of_innerRegular
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) b.addHaar
  have heval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ (parallelepiped b)) hsmul
  have hs_eq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ s) hsmul
  rw [smul_apply, b.addHaar_self, hvol_par] at heval
  rw [smul_apply, ← one_mul (b.addHaar s), ← smul_mul_assoc, ← heval] at hs_eq
  convert hs_eq.symm
  all_goals exact (BorelSpace.measurable_eq (α := Euc2)).symm

private theorem exists_gauss_basis_of_euclidean_universalCover
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (ĝ : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x))
    (x₀ : TauCeti.WithMetric ĝ) (pr : Euc2 → TauCeti.WithMetric ĝ)
    (hpr_cov : IsCoveringMap pr) (hpr_loc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) pr)
    (hpr0 : pr 0 = x₀) :
    ∃ (e₁ e₂ : Euc2),
      pr e₁ = x₀ ∧ pr e₂ = x₀ ∧
      (∀ v : Euc2, pr v = x₀ → ∃ a b : ℤ, v = a • e₁ + b • e₂) ∧
      LinearIndependent ℝ ![e₁, e₂] ∧
      0 < ‖e₁‖ ∧ ‖e₁‖ ≤ ‖e₂‖ ∧ 2 * |inner ℝ e₁ e₂| ≤ ‖e₁‖ ^ 2 := by
  have _ : BoundarylessManifold (𝓡 2) S := inferInstance
  have _ : LindelofSpace S := inferInstance
  have _ : Nonempty S := (inferInstance : ConnectedSpace S).toNonempty
  let S₀ := TauCeti.WithMetric ĝ
  have _ : ConnectedSpace S₀ :=
    (TauCeti.WithMetric.homeomorph ĝ).symm.surjective.connectedSpace
      (TauCeti.WithMetric.homeomorph ĝ).symm.continuous
  have _ : T2Space S₀ := (TauCeti.WithMetric.homeomorph ĝ).isEmbedding.t2Space
  -- Step 1: Period lattice `Λ = pr ⁻¹' {x₀}` is a discrete closed full-rank `AddSubgroup Euc2`
  have hdeck : ∀ v : Euc2, pr v = x₀ → ∀ z : Euc2, pr (z + v) = pr z :=
    fun v hv z ↦ deck_translation_of_fiber o hpr_cov hpr_loc hpr0 hv z
  let Λ : AddSubgroup Euc2 :=
    { carrier := {v : Euc2 | pr v = x₀}
      zero_mem' := hpr0
      add_mem' := fun {u₁ v₁} hu₁ hv₁ ↦ (hdeck v₁ hv₁ u₁).trans hu₁
      neg_mem' := fun {v₁} hv₁ ↦ by
        have h := hdeck v₁ hv₁ (-v₁)
        rw [neg_add_cancel, hpr0] at h
        exact h.symm }
  have hΛ_closed : IsClosed (Λ : Set Euc2) := isClosed_singleton.preimage hpr_cov.continuous
  have hΛ_disc : DiscreteTopology Λ := (hpr_cov x₀).discreteTopology_fiber
  have hΛ_span : Submodule.span ℝ (Λ : Set Euc2) = ⊤ := by
    by_contra hne_top
    let W := Submodule.span ℝ (Λ : Set Euc2)
    have hW_lt : Module.finrank ℝ W < 2 := by
      have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
      simpa using h
    have hW_orth_pos : 0 < Module.finrank ℝ Wᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace_fin] at hsum
      omega
    obtain ⟨e₀, he₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hW_orth_pos
    let e : Euc2 := ‖(e₀ : Euc2)‖⁻¹ • (e₀ : Euc2)
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀
          (norm_ne_zero_iff.mpr (mt (fun h : (e₀ : Euc2) = 0 ↦ Subtype.ext h) he₀_ne))]
    have he_orth : ∀ v ∈ Λ, inner ℝ v e = 0 := by
      intro v hv
      have hvW : v ∈ W := Submodule.subset_span hv
      have h0 : inner ℝ (e₀ : Euc2) v = 0 :=
        (Submodule.mem_orthogonal' W (e₀ : Euc2)).mp e₀.2 v hvW
      rw [real_inner_comm] at h0
      dsimp only [e]
      rw [inner_smul_right, h0, mul_zero]
    let _ : PseudoEMetricSpace S₀ := PseudoEMetricSpace.ofRiemannianMetric (𝓡 2) S₀
    have hed_fin : ∀ y : S₀, edist x₀ y ≠ ⊤ := by
      have hclopen : IsClopen {y : S₀ | edist x₀ y < ⊤} := by
        refine ⟨?_, ?_⟩
        · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
          intro y hy
          simp only [mem_compl_iff, mem_ofPred_eq, not_lt, top_le_iff] at hy
          filter_upwards [Metric.isOpen_eball.mem_nhds
            (Metric.mem_eball_self (x := y) zero_lt_one)] with w hw
          simp only [mem_compl_iff, mem_ofPred_eq, not_lt, top_le_iff]
          by_contra hne
          have htri : edist x₀ y ≤ edist x₀ w + edist w y := edist_triangle x₀ w y
          rw [hy, top_le_iff] at htri
          exact ENNReal.add_ne_top.mpr ⟨hne, ((Metric.mem_eball.mp hw).trans ENNReal.one_lt_top).ne⟩
            htri
        · rw [isOpen_iff_mem_nhds]
          intro y hy
          filter_upwards [Metric.isOpen_eball.mem_nhds
            (Metric.mem_eball_self (x := y) zero_lt_one)] with w hw
          have hw' : edist y w < ⊤ := by
            rw [edist_comm]
            exact (Metric.mem_eball.mp hw).trans ENNReal.one_lt_top
          exact (edist_triangle x₀ y w).trans_lt (ENNReal.add_lt_top.mpr ⟨hy, hw'⟩)
      have huniv : {y : S₀ | edist x₀ y < ⊤} = univ :=
        (isClopen_iff.mp hclopen).resolve_left
          (Set.nonempty_iff_ne_empty.mp ⟨x₀, by simp⟩)
      intro y
      have hy : y ∈ ({y : S₀ | edist x₀ y < ⊤} : Set S₀) := huniv ▸ mem_univ y
      exact hy.ne
    have hcont_dist : Continuous (fun y : S₀ ↦ (edist x₀ y).toReal) := by
      rw [continuous_iff_continuousAt]
      intro y
      exact (ENNReal.continuousAt_toReal (hed_fin y)).comp
        (continuous_const.edist continuous_id).continuousAt
    obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_dist.continuousOn
    let R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by dsimp only [R']; linarith [le_max_right R 0]
    let z : Euc2 := R' • e
    have hdist_lt : Manifold.riemannianEDist (𝓡 2) x₀ (pr z) < ENNReal.ofReal R' := by
      change edist x₀ (pr z) < ENNReal.ofReal R'
      rw [← ENNReal.ofReal_toReal (hed_fin (pr z))]
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr ?_
      have hd : (edist x₀ (pr z)).toReal ≤ max R 0 :=
        (le_abs_self _).trans ((hR (pr z) (mem_univ _)).trans (le_max_left R 0))
      dsimp only [R']
      linarith
    rw [riemannianEDist_eq_iInf_pathELength_piecewise_zero_one (𝓡 2) x₀ (pr z)] at hdist_lt
    simp only [iInf_lt_iff, exists_prop] at hdist_lt
    obtain ⟨γ, hγ_pw, hγ0, hγ1, hγ_len⟩ := hdist_lt
    obtain ⟨γ', hγ'_cont, hγ'0, hγ'_lift⟩ :=
      exists_lift_Icc_of_isCoveringMap hpr_cov hγ_pw.continuousOn (hpr0.trans hγ0.symm)
    have hpr_diffeo : IsLocalDiffeomorph (𝓡 2) (𝓡 2) 1 pr :=
      TauCeti.isLocalDiffeomorph_of_mfderiv_eq (hpr_loc.contMDiff.of_le (by simp)) le_rfl
        hpr_loc.isInvertible_mfderiv
    have hγ'_pw : IsPiecewiseContMDiffOn (𝓡 2) 1 γ' 0 1 := by
      have hsub_gen : ∀ {a b : ℝ}, IsPiecewiseContMDiffOn (𝓡 2) 1 γ a b →
          Icc a b ⊆ Icc 0 1 → IsPiecewiseContMDiffOn (𝓡 2) 1 γ' a b := by
        intro a b hpiece
        refine hpiece.induction_on
          (fun a b hab hcont hsub ↦ .of_contMDiffOn hab
            (_root_.ContMDiffOn.of_comp_isLocalDiffeomorph (I' := 𝓘(ℝ, ℝ)) hpr_diffeo
              (hγ'_cont.mono hsub) (hcont.congr fun t ht ↦ hγ'_lift t (hsub ht))))
          (fun a c b h₁ h₂ ih₁ ih₂ hsub ↦
            (ih₁ fun t ht ↦ hsub ⟨ht.1, ht.2.trans h₂.le⟩).trans
              (ih₂ fun t ht ↦ hsub ⟨h₁.le.trans ht.1, ht.2⟩))
      exact hsub_gen hγ_pw Subset.rfl
    have hγ'_len : Manifold.pathELength (𝓡 2) γ' 0 1 < ENNReal.ofReal R' := by
      rw [← IsPiecewiseContMDiffOn.pathELength_comp_of_isLocalRiemannianIsometry hpr_loc hγ'_pw]
      have hcongr :
          Manifold.pathELength (𝓡 2) (pr ∘ γ') 0 1 = Manifold.pathELength (𝓡 2) γ 0 1 := by
        rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
          Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          change ‖(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s ↦ pr (γ' s)) t) 1‖ₑ =
            ‖(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t) 1‖ₑ
          rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
            fun s hs ↦ hγ'_lift s (Ioo_subset_Icc_self hs)).mfderiv_eq,
            hγ'_lift t (Ioo_subset_Icc_self ht)]
          rfl
      rwa [hcongr]
    have hw_norm_lt : ‖γ' 1‖ < R' := by
      have hed := (IsPiecewiseContMDiffOn.edist_le_pathELength hγ'_pw).trans_lt hγ'_len
      rw [hγ'0, edist_dist, dist_zero_left] at hed
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mp hed
    have hpr_w : pr (γ' 1) = pr z := (hγ'_lift 1 ⟨zero_le_one, le_rfl⟩).trans hγ1
    obtain ⟨σ, hσz, hprσ⟩ :=
      _root_.IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
        hpr_cov hpr_cov (e₀ := z) (f₀ := γ' 1) rfl hpr_w
    have hσ0_Λ : σ 0 ∈ Λ := (congrFun hprσ 0).trans hpr0
    have hσ_eq : ∀ y : Euc2, σ y = y + σ 0 := by
      intro y
      have h_id : (σ : Euc2 → Euc2) = fun w ↦ w + σ 0 :=
        hpr_cov.eq_of_comp_eq σ.continuous (continuous_id.add continuous_const)
          (funext fun w ↦ (congrFun hprσ w).trans (hdeck (σ 0) hσ0_Λ w).symm)
          0 (by simp)
      exact congrFun h_id y
    have hw_eq : γ' 1 = R' • e + σ 0 := by
      rw [← hσz, hσ_eq z]
    have h_inner_e : inner ℝ (R' • e) (R' • e) = R' ^ 2 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        he_norm]
      ring
    have hw_sq : ‖γ' 1‖ ^ 2 = R' ^ 2 + ‖σ 0‖ ^ 2 := by
      rw [hw_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, h_inner_e,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        he_orth (σ 0) hσ0_Λ, (real_inner_comm (σ 0) e).trans (he_orth (σ 0) hσ0_Λ),
        real_inner_self_eq_norm_sq]
      ring
    nlinarith [norm_nonneg (γ' 1), norm_nonneg (σ 0)]
  exact exists_gauss_reduced_basis_of_discrete_span Λ hΛ_closed hΛ_disc hΛ_span

private theorem exists_gauss_basis_and_area_eq_volume_of_euclidean_universalCover
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (ĝ : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x))
    (x₀ : TauCeti.WithMetric ĝ) (pr : Euc2 → TauCeti.WithMetric ĝ)
    (hpr_cov : IsCoveringMap pr) (hpr_surj : Surjective pr)
    (hpr_loc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) pr) (hpr0 : pr 0 = x₀) :
    ∃ (e₁ e₂ : Euc2),
      pr e₁ = x₀ ∧ pr e₂ = x₀ ∧
      (∀ v : Euc2, pr v = x₀ → ∃ a b : ℤ, v = a • e₁ + b • e₂) ∧
      LinearIndependent ℝ ![e₁, e₂] ∧
      0 < ‖e₁‖ ∧ ‖e₁‖ ≤ ‖e₂‖ ∧ 2 * |inner ℝ e₁ e₂| ≤ ‖e₁‖ ^ 2 ∧
      |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0| = TauCeti.riemannianTotalVolume (𝓡 2) (TauCeti.WithMetric ĝ) := by
  have _ : BoundarylessManifold (𝓡 2) S := inferInstance
  have _ : LindelofSpace S := inferInstance
  have _ : Nonempty S := (inferInstance : ConnectedSpace S).toNonempty
  let S₀ := TauCeti.WithMetric ĝ
  have _ : ConnectedSpace S₀ :=
    (TauCeti.WithMetric.homeomorph ĝ).symm.surjective.connectedSpace
      (TauCeti.WithMetric.homeomorph ĝ).symm.continuous
  have _ : T2Space S₀ := (TauCeti.WithMetric.homeomorph ĝ).isEmbedding.t2Space
  have hdeck : ∀ v : Euc2, pr v = x₀ → ∀ z : Euc2, pr (z + v) = pr z :=
    fun v hv z ↦ deck_translation_of_fiber o hpr_cov hpr_loc hpr0 hv z
  let Λ : AddSubgroup Euc2 :=
    { carrier := {v : Euc2 | pr v = x₀}
      zero_mem' := hpr0
      add_mem' := fun {u₁ v₁} hu₁ hv₁ ↦ (hdeck v₁ hv₁ u₁).trans hu₁
      neg_mem' := fun {v₁} hv₁ ↦ by
        have h := hdeck v₁ hv₁ (-v₁)
        rw [neg_add_cancel, hpr0] at h
        exact h.symm }
  obtain ⟨e₁, e₂, he₁Λ, he₂Λ, he_gen, he_li, he₁_pos, he₁₂, hred⟩ :=
    exists_gauss_basis_of_euclidean_universalCover o ĝ x₀ pr hpr_cov hpr_loc hpr0
  let areaP : ℝ := |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0|
  have hareaP_ge : (Real.sqrt 3 / 2) * ‖e₁‖ ^ 2 ≤ areaP :=
    parallelogram_area_ge_of_gauss_reduced he₁₂ hred
  have hareaP_pos : 0 < areaP :=
    lt_of_lt_of_le (by positivity) hareaP_ge
  let bℝ : Module.Basis (Fin 2) ℝ Euc2 :=
    basisOfLinearIndependentOfCardEqFinrank he_li (by simp)
  have hb0 : bℝ 0 = e₁ := by simp [bℝ, basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : bℝ 1 = e₂ := by simp [bℝ, basisOfLinearIndependentOfCardEqFinrank]
  let P : Set Euc2 := {z | bℝ.repr z 0 ∈ Ioo 0 1 ∧ bℝ.repr z 1 ∈ Ioo 0 1}
  let e_repr : Euc2 ≃L[ℝ] (Fin 2 → ℝ) := bℝ.equivFun.toContinuousLinearEquiv
  have hP_open : IsOpen P :=
    ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage
      ((continuous_apply (0 : Fin 2)).comp e_repr.continuous)).inter
    ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage
      ((continuous_apply (1 : Fin 2)).comp e_repr.continuous))
  have hP_inj : Set.InjOn pr P := by
    intro z₁ hz₁ z₂ hz₂ hpr12
    obtain ⟨σ, hσ2, hprσ⟩ :=
      _root_.IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
        hpr_cov hpr_cov (e₀ := z₂) (f₀ := z₁) rfl hpr12
    have hσ0_Λ : σ 0 ∈ Λ := (congrFun hprσ 0).trans hpr0
    have hσ_eq : ∀ y : Euc2, σ y = y + σ 0 := fun y ↦ congrFun
      (hpr_cov.eq_of_comp_eq σ.continuous (continuous_id.add continuous_const)
        (funext fun w ↦ (congrFun hprσ w).trans (hdeck (σ 0) hσ0_Λ w).symm) 0 (by simp)) y
    have hdiff_Λ : z₁ - z₂ ∈ Λ := by
      have hz1 : z₁ = z₂ + σ 0 := hσ2.symm.trans (hσ_eq z₂)
      have hsub : z₁ - z₂ = σ 0 := sub_eq_iff_eq_add'.mpr hz1
      rwa [hsub]
    obtain ⟨a, b, hab⟩ := he_gen (z₁ - z₂) hdiff_Λ
    have hc0 : bℝ.repr z₁ 0 - bℝ.repr z₂ 0 = a := by
      have h := congrArg (fun w : Euc2 ↦ bℝ.repr w 0) hab
      simpa [← hb0, ← hb1] using h
    have hc1 : bℝ.repr z₁ 1 - bℝ.repr z₂ 1 = b := by
      have h := congrArg (fun w : Euc2 ↦ bℝ.repr w 1) hab
      simpa [← hb0, ← hb1] using h
    have ha0 : a = 0 := by
      have hlt1 : (a : ℝ) < 1 := by linarith [hz₁.1.2, hz₂.1.1]
      have hgt1 : (-1 : ℝ) < (a : ℝ) := by linarith [hz₁.1.1, hz₂.1.2]
      have ha_lt : a < 1 := by exact_mod_cast hlt1
      have ha_gt : -1 < a := by exact_mod_cast hgt1
      omega
    have hb0_int : b = 0 := by
      have hlt1 : (b : ℝ) < 1 := by linarith [hz₁.2.2, hz₂.2.1]
      have hgt1 : (-1 : ℝ) < (b : ℝ) := by linarith [hz₁.2.1, hz₂.2.2]
      have hb_lt : b < 1 := by exact_mod_cast hlt1
      have hb_gt : -1 < b := by exact_mod_cast hgt1
      omega
    rw [ha0, hb0_int, zero_smul, zero_smul, add_zero] at hab
    exact sub_eq_zero.mp hab
  -- Step 3: `areaP = volume P = Vol_ĝ(S)`
  let L_lin : Euc2 →ₗ[ℝ] Euc2 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ ![e₁, e₂]
  have hL_apply : ∀ w : Euc2, L_lin w = w 0 • e₁ + w 1 • e₂ := fun w ↦ by
    have hw : w = w 0 • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 +
        w 1 • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hw]
    simp [L_lin]
  have hL_det : |LinearMap.det L_lin| = areaP := by
    let bstd := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix bstd L_lin, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix bstd bstd L_lin 0 0 = e₁ 0 := by
      simp [L_lin, LinearMap.toMatrix_apply, bstd, EuclideanSpace.basisFun_apply]
    have h10 : LinearMap.toMatrix bstd bstd L_lin 1 0 = e₁ 1 := by
      simp [L_lin, LinearMap.toMatrix_apply, bstd, EuclideanSpace.basisFun_apply]
    have h01 : LinearMap.toMatrix bstd bstd L_lin 0 1 = e₂ 0 := by
      simp [L_lin, LinearMap.toMatrix_apply, bstd, EuclideanSpace.basisFun_apply]
    have h11 : LinearMap.toMatrix bstd bstd L_lin 1 1 = e₂ 1 := by
      simp [L_lin, LinearMap.toMatrix_apply, bstd, EuclideanSpace.basisFun_apply]
    rw [h00, h11, h01, h10]
    dsimp only [areaP]
    ring_nf
  let Q : Set Euc2 := {w | w 0 ∈ Ioo 0 1 ∧ w 1 ∈ Ioo 0 1}
  have hP_eq_img : P = L_lin '' Q := by
    ext z
    simp only [P, Q, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hz0, hz1⟩
      let w : Euc2 := WithLp.toLp 2 ![bℝ.repr z 0, bℝ.repr z 1]
      refine ⟨w, ⟨by simpa [w] using hz0, by simpa [w] using hz1⟩, ?_⟩
      rw [hL_apply]
      have hsum := bℝ.sum_repr z
      rw [Fin.sum_univ_two, hb0, hb1] at hsum
      simpa [w] using hsum
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      rw [hL_apply]
      simp [← hb0, ← hb1, hw0, hw1]
  have hvol_Q : (volume : Measure Euc2) Q = 1 := by
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume
        (Measure.pi fun _ : Fin 2 ↦ volume) :=
      _root_.EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    have hpre : Q = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (Set.pi univ fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) := by
      ext w; simp [Q, Fin.forall_fin_two]
    rw [hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Measure.pi_pi]
    simp
  have hvol_P : (volume : Measure Euc2) P = ENNReal.ofReal areaP := by
    rw [hP_eq_img, Measure.addHaar_image_linearMap, hL_det, hvol_Q, mul_one]
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : Euc2 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ω)
  have hvol_euc : TauCeti.riemannianVolume (𝓡 2) Euc2 P = (volume : Measure Euc2) P :=
    riemannianVolume_euclideanSpace_two_eq_volume
      (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ω))
      P hP_open.measurableSet
  have hvol_S₀_ge : ENNReal.ofReal areaP ≤ TauCeti.riemannianVolume (𝓡 2) S₀ Set.univ := by
    rw [← hvol_P, ← hvol_euc,
      PaperLib.Riemannian.riemannianVolume_eq_of_isLocalRiemannianIsometry_injOn
        hpr_loc hP_open hP_inj]
    exact measure_mono (Set.subset_univ _)
  have hcov_univ : Set.univ ⊆ pr '' P ∪ Set.range (fun t : ℝ ↦ pr (t • e₁)) ∪
      Set.range (fun t : ℝ ↦ pr (t • e₂)) := by
    rintro y -
    obtain ⟨z, rfl⟩ := hpr_surj y
    let c₀ : ℝ := bℝ.repr z 0
    let c₁ : ℝ := bℝ.repr z 1
    let a : ℤ := ⌊c₀⌋
    let b : ℤ := ⌊c₁⌋
    let z' : Euc2 := z - ((a : ℝ) • e₁ + (b : ℝ) • e₂)
    have hlat_mem : -(a • e₁ + b • e₂) ∈ Λ :=
      Λ.neg_mem (Λ.add_mem (Λ.zsmul_mem he₁Λ a) (Λ.zsmul_mem he₂Λ b))
    have hprz : pr z' = pr z := by
      have h1 : z' = z + -(a • e₁ + b • e₂) := by
        simp only [z', sub_eq_add_neg, neg_add, ← Int.cast_smul_eq_zsmul ℝ]
      rw [h1]
      exact hdeck _ hlat_mem z
    have hc₀' : bℝ.repr z' 0 = c₀ - a := by
      change bℝ.repr (z - ((a : ℝ) • e₁ + (b : ℝ) • e₂)) 0 = c₀ - a
      simp [c₀, ← hb0, ← hb1]
    have hc₁' : bℝ.repr z' 1 = c₁ - b := by
      change bℝ.repr (z - ((a : ℝ) • e₁ + (b : ℝ) • e₂)) 1 = c₁ - b
      simp [c₁, ← hb0, ← hb1]
    have hz'_eq : z' = (c₀ - a) • e₁ + (c₁ - b) • e₂ := by
      have hsum := bℝ.sum_repr z'
      rw [Fin.sum_univ_two, hb0, hb1, hc₀', hc₁'] at hsum
      exact hsum.symm
    have h0_nonneg : 0 ≤ c₀ - a := Int.fract_nonneg c₀
    have h0_lt : c₀ - a < 1 := Int.fract_lt_one c₀
    have h1_nonneg : 0 ≤ c₁ - b := Int.fract_nonneg c₁
    have h1_lt : c₁ - b < 1 := Int.fract_lt_one c₁
    by_cases h0 : c₀ - a = 0
    · right
      refine ⟨c₁ - b, ?_⟩
      rw [← hprz, hz'_eq, h0, zero_smul, zero_add]
    · by_cases h1 : c₁ - b = 0
      · left; right
        refine ⟨c₀ - a, ?_⟩
        rw [← hprz, hz'_eq, h1, zero_smul, add_zero]
      · left; left
        refine ⟨z', ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hprz⟩
        · rw [hc₀']; exact lt_of_le_of_ne h0_nonneg (Ne.symm h0)
        · rw [hc₀']; exact h0_lt
        · rw [hc₁']; exact lt_of_le_of_ne h1_nonneg (Ne.symm h1)
        · rw [hc₁']; exact h1_lt
  have hnull₁ : TauCeti.riemannianVolume (𝓡 2) S₀ (Set.range (fun t : ℝ ↦ pr (t • e₁))) = 0 := by
    have hsm₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ ↦ pr (t • e₁)) :=
      hpr_loc.contMDiff.comp ((contMDiff_id (I := 𝓘(ℝ, ℝ))).smul contMDiff_const)
    exact ((hsm₁.mdifferentiable (by simp)).isNullSet_range_of_finrank_lt_finrank
      (by simp)).riemannianVolume_eq_zero
  have hnull₂ : TauCeti.riemannianVolume (𝓡 2) S₀ (Set.range (fun t : ℝ ↦ pr (t • e₂))) = 0 := by
    have hsm₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ ↦ pr (t • e₂)) :=
      hpr_loc.contMDiff.comp ((contMDiff_id (I := 𝓘(ℝ, ℝ))).smul contMDiff_const)
    exact ((hsm₂.mdifferentiable (by simp)).isNullSet_range_of_finrank_lt_finrank
      (by simp)).riemannianVolume_eq_zero
  have hvol_S₀_le : TauCeti.riemannianVolume (𝓡 2) S₀ Set.univ ≤ ENNReal.ofReal areaP := by
    calc
      TauCeti.riemannianVolume (𝓡 2) S₀ Set.univ
        ≤ TauCeti.riemannianVolume (𝓡 2) S₀
            (pr '' P ∪ Set.range (fun t : ℝ ↦ pr (t • e₁)) ∪
              Set.range (fun t : ℝ ↦ pr (t • e₂))) := measure_mono hcov_univ
      _ ≤ TauCeti.riemannianVolume (𝓡 2) S₀ (pr '' P) +
            TauCeti.riemannianVolume (𝓡 2) S₀ (Set.range (fun t : ℝ ↦ pr (t • e₁))) +
            TauCeti.riemannianVolume (𝓡 2) S₀ (Set.range (fun t : ℝ ↦ pr (t • e₂))) :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = ENNReal.ofReal areaP := by
          rw [← PaperLib.Riemannian.riemannianVolume_eq_of_isLocalRiemannianIsometry_injOn
                hpr_loc hP_open hP_inj,
              hvol_euc, hvol_P, hnull₁, hnull₂, add_zero, add_zero]
  set A_ĝ : ℝ := TauCeti.riemannianTotalVolume (𝓡 2) S₀
  have hA_ĝ_ge : areaP ≤ A_ĝ := by
    dsimp only [A_ĝ]
    rw [TauCeti.riemannianTotalVolume_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hvol_S₀_ge
  have hA_ĝ_le : A_ĝ ≤ areaP := by
    dsimp only [A_ĝ]
    rw [TauCeti.riemannianTotalVolume_def]
    exact ENNReal.toReal_le_of_le_ofReal hareaP_pos.le hvol_S₀_le
  exact ⟨e₁, e₂, he₁Λ, he₂Λ, he_gen, he_li, he₁_pos, he₁₂, hred, le_antisymm hA_ĝ_ge hA_ĝ_le⟩

private theorem area_mul_integral_square_le_integral_withMetric
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (φ : S → ℝ) (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ)
    (ĝ : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x))
    (x₀ : TauCeti.WithMetric ĝ) (pr : Euc2 → TauCeti.WithMetric ĝ)
    (hpr_cov : IsCoveringMap pr) (hpr_loc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) pr)
    (hpr0 : pr 0 = x₀) (e₁ e₂ : Euc2)
    (he_gen : ∀ v : Euc2, pr v = x₀ → ∃ a b : ℤ, v = a • e₁ + b • e₂)
    (he_li : LinearIndependent ℝ ![e₁, e₂]) :
    |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0| *
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric) ∂(volume.prod volume) ≤
      ∫ y : TauCeti.WithMetric ĝ,
        Real.exp (-φ y.ofWithMetric) ∂TauCeti.riemannianVolume (𝓡 2) (TauCeti.WithMetric ĝ) := by
  let S₀ := TauCeti.WithMetric ĝ
  let areaP : ℝ := |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0|
  let bℝ : Module.Basis (Fin 2) ℝ Euc2 :=
    basisOfLinearIndependentOfCardEqFinrank he_li (by simp)
  have hb0 : bℝ 0 = e₁ := by simp [bℝ, basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : bℝ 1 = e₂ := by simp [bℝ, basisOfLinearIndependentOfCardEqFinrank]
  let P : Set Euc2 := {z | bℝ.repr z 0 ∈ Ioo 0 1 ∧ bℝ.repr z 1 ∈ Ioo 0 1}
  let e_repr : Euc2 ≃L[ℝ] (Fin 2 → ℝ) := bℝ.equivFun.toContinuousLinearEquiv
  have hP_open : IsOpen P :=
    ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage
      ((continuous_apply (0 : Fin 2)).comp e_repr.continuous)).inter
    ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage
      ((continuous_apply (1 : Fin 2)).comp e_repr.continuous))
  have hdeck : ∀ v : Euc2, pr v = x₀ → ∀ z : Euc2, pr (z + v) = pr z :=
    fun v hv z ↦ deck_translation_of_fiber o hpr_cov hpr_loc hpr0 hv z
  have hP_inj : Set.InjOn pr P := by
    intro z₁ hz₁ z₂ hz₂ hpr12
    obtain ⟨σ, hσ2, hprσ⟩ :=
      _root_.IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
        hpr_cov hpr_cov (e₀ := z₂) (f₀ := z₁) rfl hpr12
    have hσ0_Λ : pr (σ 0) = x₀ := (congrFun hprσ 0).trans hpr0
    have hσ_eq : ∀ y : Euc2, σ y = y + σ 0 := fun y ↦ congrFun
      (hpr_cov.eq_of_comp_eq σ.continuous (continuous_id.add continuous_const)
        (funext fun w ↦ (congrFun hprσ w).trans (hdeck (σ 0) hσ0_Λ w).symm) 0 (by simp)) y
    have hdiff_Λ : pr (z₁ - z₂) = x₀ := by
      have hz1 : z₁ = z₂ + σ 0 := hσ2.symm.trans (hσ_eq z₂)
      rw [sub_eq_iff_eq_add'.mpr hz1]
      exact hσ0_Λ
    obtain ⟨a, b, hab⟩ := he_gen (z₁ - z₂) hdiff_Λ
    have hc0 : bℝ.repr z₁ 0 - bℝ.repr z₂ 0 = a := by
      simpa [← hb0, ← hb1] using congrArg (fun w : Euc2 ↦ bℝ.repr w 0) hab
    have hc1 : bℝ.repr z₁ 1 - bℝ.repr z₂ 1 = b := by
      simpa [← hb0, ← hb1] using congrArg (fun w : Euc2 ↦ bℝ.repr w 1) hab
    have ha0 : a = 0 := by
      have hlt : a < 1 := by exact_mod_cast (by linarith [hz₁.1.2, hz₂.1.1] : (a : ℝ) < 1)
      have hgt : -1 < a := by exact_mod_cast (by linarith [hz₁.1.1, hz₂.1.2] : (-1 : ℝ) < a)
      omega
    have hb0_int : b = 0 := by
      have hlt : b < 1 := by exact_mod_cast (by linarith [hz₁.2.2, hz₂.2.1] : (b : ℝ) < 1)
      have hgt : -1 < b := by exact_mod_cast (by linarith [hz₁.2.1, hz₂.2.2] : (-1 : ℝ) < b)
      omega
    rw [ha0, hb0_int, zero_smul, zero_smul, add_zero] at hab
    exact sub_eq_zero.mp hab
  let L_lin : Euc2 →ₗ[ℝ] Euc2 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ ![e₁, e₂]
  have hL_apply : ∀ w : Euc2, L_lin w = w 0 • e₁ + w 1 • e₂ := fun w ↦ by
    have hw : w = w 0 • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 +
        w 1 • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hw]
    simp [L_lin]
  have hL_det : |LinearMap.det L_lin| = areaP := by
    let bstd := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix bstd L_lin, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix bstd bstd L_lin 0 0 = e₁ 0 := by
      simp [L_lin, LinearMap.toMatrix_apply, bstd, EuclideanSpace.basisFun_apply]
    have h10 : LinearMap.toMatrix bstd bstd L_lin 1 0 = e₁ 1 := by
      simp [L_lin, LinearMap.toMatrix_apply, bstd, EuclideanSpace.basisFun_apply]
    have h01 : LinearMap.toMatrix bstd bstd L_lin 0 1 = e₂ 0 := by
      simp [L_lin, LinearMap.toMatrix_apply, bstd, EuclideanSpace.basisFun_apply]
    have h11 : LinearMap.toMatrix bstd bstd L_lin 1 1 = e₂ 1 := by
      simp [L_lin, LinearMap.toMatrix_apply, bstd, EuclideanSpace.basisFun_apply]
    rw [h00, h11, h01, h10]
    dsimp only [areaP]
    ring_nf
  have hareaP_pos : 0 < areaP := by
    have hdet_ne : LinearMap.det L_lin ≠ 0 := by
      let L_inv : Euc2 →ₗ[ℝ] Euc2 :=
        { toFun := fun z ↦ WithLp.toLp 2 ![bℝ.repr z 0, bℝ.repr z 1]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
      have hcomp_id : L_lin.comp L_inv = LinearMap.id := by
        ext z
        simp only [LinearMap.comp_apply, LinearMap.id_apply, hL_apply, L_inv]
        have hsum := bℝ.sum_repr z
        rw [Fin.sum_univ_two, hb0, hb1] at hsum
        exact congrArg (fun w : Euc2 ↦ w.ofLp _) hsum
      have hmul_det : LinearMap.det L_lin * LinearMap.det L_inv = 1 := by
        rw [← LinearMap.det_comp, hcomp_id, LinearMap.det_id]
      exact left_ne_zero_of_mul_eq_one hmul_det
    rw [← hL_det]
    exact abs_pos.mpr hdet_ne
  let Q : Set Euc2 := {w | w 0 ∈ Ioo 0 1 ∧ w 1 ∈ Ioo 0 1}
  have hP_eq_img : P = L_lin '' Q := by
    ext z
    simp only [P, Q, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hz0, hz1⟩
      let w : Euc2 := WithLp.toLp 2 ![bℝ.repr z 0, bℝ.repr z 1]
      refine ⟨w, ⟨by simpa [w] using hz0, by simpa [w] using hz1⟩, ?_⟩
      rw [hL_apply]
      have hsum := bℝ.sum_repr z
      rw [Fin.sum_univ_two, hb0, hb1] at hsum
      simpa [w] using hsum
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      rw [hL_apply]
      simp [← hb0, ← hb1, hw0, hw1]
  let e_to_Euc : (ℝ × ℝ) ≃ᵐ Euc2 :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp_euc : MeasurePreserving e_to_Euc (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.trans
      (_root_.EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hQ_pre : e_to_Euc ⁻¹' Q = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    ext p; simp [Q, e_to_Euc, MeasurableEquiv.finTwoArrow]
  have hQ_meas : MeasurableSet Q := by
    rw [← e_to_Euc.measurableSet_preimage, hQ_pre]
    exact measurableSet_Ioo.prod measurableSet_Ioo
  have h_int_Q :
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric) ∂(volume.prod volume) =
      ∫ w in Q, Real.exp (-φ (pr (L_lin w)).ofWithMetric) ∂volume := by
    rw [← hQ_pre, ← hmp_euc.setIntegral_preimage_emb e_to_Euc.measurableEmbedding
      (fun w : Euc2 ↦ Real.exp (-φ (pr (L_lin w)).ofWithMetric)) Q]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      fun p _ ↦ ?_
    congr 3
    rw [hL_apply]
    simp [e_to_Euc, MeasurableEquiv.finTwoArrow]
  have hL_det_ne : LinearMap.det L_lin ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hL_det; linarith
  have h_int_P :
      areaP * ∫ w in Q, Real.exp (-φ (pr (L_lin w)).ofWithMetric) ∂volume =
        ∫ z in P, Real.exp (-φ (pr z).ofWithMetric) ∂volume := by
    have hmap_L := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Euc2) hL_det_ne
    have hP_meas : MeasurableSet P := hP_open.measurableSet
    have hpre_P : L_lin ⁻¹' P = Q := by
      rw [hP_eq_img]
      exact Set.preimage_image_eq Q (L_lin.equivOfDetNeZero hL_det_ne).injective
    have hint_map : ∫ z in P, Real.exp (-φ (pr z).ofWithMetric) ∂(Measure.map L_lin volume) =
        ∫ w in Q, Real.exp (-φ (pr (L_lin w)).ofWithMetric) ∂volume := by
      rw [← hpre_P]
      exact MeasureTheory.setIntegral_map hP_meas
        (Real.continuous_exp.comp (hφ.continuous.comp
          (TauCeti.WithMetric.continuous_ofWithMetric.comp
            hpr_cov.continuous)).neg).aestronglyMeasurable
        (L_lin.continuous_of_finiteDimensional.aemeasurable)
    rw [hmap_L, Measure.restrict_smul, MeasureTheory.integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, hL_det] at hint_map
    have harea_ne : areaP ≠ 0 := hareaP_pos.ne'
    calc
      areaP * ∫ w in Q, Real.exp (-φ (pr (L_lin w)).ofWithMetric) ∂volume =
          areaP * (areaP⁻¹ * ∫ z in P, Real.exp (-φ (pr z).ofWithMetric) ∂volume) := by
        rw [hint_map]
      _ = ∫ z in P, Real.exp (-φ (pr z).ofWithMetric) ∂volume := by field_simp
  let Φ_ld : IsLocalDiffeomorph (𝓡 2) (𝓡 2) 1 pr :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq (hpr_loc.contMDiff.of_le (by simp)) le_rfl
      hpr_loc.isInvertible_mfderiv
  let Φ_part := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn
    (Φ_ld.isLocalDiffeomorphOn P) hP_open hP_inj
  have hΦ_coe : (⇑Φ_part : Euc2 → S₀) = pr :=
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
  have hΦ_src : Φ_part.source = P :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _
  have hΦ_tgt : Φ_part.target = pr '' P :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  have hmap_P : Measure.map pr ((volume : Measure Euc2).restrict P) =
      (TauCeti.riemannianVolume (𝓡 2) S₀).restrict (pr '' P) := by
    have hriem := Φ_part.map_withDensity_riemannianJacobian (by simp)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hwd :
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.addHaar.restrict Φ_part.source).withDensity
          (fun x ↦ ENNReal.ofReal (TauCeti.riemannianJacobian
            (I := 𝓡 2) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis Φ_part x)) =
        (volume : Measure Euc2).restrict P := by
      rw [(EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume, hΦ_src]
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
      have hcongr : ∫⁻ x in s ∩ P, ENNReal.ofReal (TauCeti.riemannianJacobian
            (I := 𝓡 2) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis Φ_part x) ∂volume =
          ∫⁻ _ in s ∩ P, (1 : ENNReal) ∂volume :=
        setLIntegral_congr_fun (hs.inter hP_open.measurableSet) fun x _ ↦ by
          rw [hΦ_coe, TauCeti.riemannianJacobian_eq_sqrt_det_gram]
          have hgram : Matrix.gram ℝ (fun i : Fin 2 ↦
              mfderiv (𝓡 2) (𝓡 2) pr x ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = 1 := by
            ext i j
            rw [Matrix.gram_apply, Matrix.one_apply]
            exact (hpr_loc.inner_mfderiv x _ _).trans
              ((orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal) i j)
          rw [hgram, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
      rw [hcongr, setLIntegral_one, Measure.restrict_apply hs]
    rw [hwd, hΦ_coe, hΦ_tgt] at hriem
    exact hriem
  have hg_cont : Continuous (fun y : S₀ ↦ Real.exp (-φ y.ofWithMetric)) :=
    Real.continuous_exp.comp (hφ.continuous.comp TauCeti.WithMetric.continuous_ofWithMetric).neg
  have hmap_int :
      ∫ y : S₀, Real.exp (-φ y.ofWithMetric)
        ∂(Measure.map pr ((volume : Measure Euc2).restrict P)) =
        ∫ z in P, Real.exp (-φ (pr z).ofWithMetric) ∂volume :=
    MeasureTheory.integral_map hpr_cov.continuous.aemeasurable hg_cont.aestronglyMeasurable
  rw [h_int_Q, h_int_P, ← hmap_int, hmap_P]
  exact MeasureTheory.setIntegral_le_integral
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)

private theorem systole_le_norm_mul_integral_exp_neg_phi
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [IsManifold (𝓡 2) ∞ S]
    [Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (φ : S → ℝ) (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ)
    (ĝ : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x))
    (hĝ : ĝ = (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
      (V := fun x : S ↦ TangentSpace (𝓡 2) x)).rescale
      (fun x ↦ Real.exp (2 * φ x))
      (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hφ)) fun _ ↦ Real.exp_pos _)
    (x₀ : TauCeti.WithMetric ĝ) (pr : Euc2 → TauCeti.WithMetric ĝ)
    (hpr_cov : IsCoveringMap pr)
    (hpr_loc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) pr) (hpr0 : pr 0 = x₀)
    (e₁ e₂ : Euc2) (he₁Λ : pr e₁ = x₀) (he_li : LinearIndependent ℝ ![e₁, e₂]) :
    PaperLib.Riemannian.riemannianSystole (𝓡 2) S < ⊤ ∧
      PaperLib.Riemannian.riemannianSystoleReal (𝓡 2) S ≤
        ‖e₁‖ * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric) ∂(volume.prod volume) := by
  have _ : BoundarylessManifold (𝓡 2) S := inferInstance
  have _ : LindelofSpace S := inferInstance
  let g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let f : S → ℝ := fun x ↦ Real.exp (2 * φ x)
  have hf_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hφ)
  have hf_pos : ∀ x : S, 0 < f x := fun _ ↦ Real.exp_pos _
  let S₀ := TauCeti.WithMetric ĝ
  have hdeck : ∀ v : Euc2, pr v = x₀ → ∀ z : Euc2, pr (z + v) = pr z :=
    fun v hv z ↦ deck_translation_of_fiber o hpr_cov hpr_loc hpr0 hv z
  set s_g : ℝ := PaperLib.Riemannian.riemannianSystoleReal (𝓡 2) S
  have hloop_bound : ∀ s ∈ Ioo (0 : ℝ) 1,
      PaperLib.Riemannian.riemannianSystole (𝓡 2) S < ⊤ ∧
      s_g ≤ ‖e₁‖ * ∫ t in Ioo (0 : ℝ) 1,
        Real.exp (-φ (pr (t • e₁ + s • e₂)).ofWithMetric) := by
    intro s _
    let γ₀ : ℝ → S₀ := fun t ↦ pr (t • e₁ + s • e₂)
    let γ : ℝ → S := fun t ↦ (γ₀ t).ofWithMetric
    have hγ₀_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ ↦ t • e₁ + s • e₂) :=
      ((contMDiff_id (I := 𝓘(ℝ, ℝ))).smul contMDiff_const).add contMDiff_const
    have hγ₀_cont : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ₀ := hpr_loc.contMDiff.comp hγ₀_sm
    have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ :=
      (TauCeti.WithMetric.contMDiff_ofWithMetric (g := ĝ)).comp hγ₀_cont
    have hγ_pw : IsPiecewiseContMDiffOn (𝓡 2) 1 γ 0 1 :=
      .of_contMDiffOn zero_lt_one (hγ_sm.of_le (by simp)).contMDiffOn
    have hγ_loop : γ 0 = γ 1 := by
      dsimp only [γ, γ₀]
      congr 1
      have h1 : (1 : ℝ) • e₁ + s • e₂ = (s • e₂) + e₁ := by
        rw [one_smul, add_comm]
      rw [zero_smul, zero_add, h1]
      exact (hdeck e₁ he₁Λ (s • e₂)).symm
    have hγ_nc : ¬ IsContractibleLoop γ := by
      intro hc
      have hc₀ : IsContractibleLoop γ₀ := by
        have hcomp : (TauCeti.WithMetric.homeomorph ĝ : S₀ → S) ∘ γ₀ = γ :=
          funext fun t ↦ congrFun (TauCeti.WithMetric.coe_homeomorph ĝ) (γ₀ t)
        rw [← isContractibleLoop_comp_iff_of_homeomorph (TauCeti.WithMetric.homeomorph ĝ) γ₀,
          hcomp]
        exact hc
      rw [isContractibleLoop_iff_lift_eq hpr_cov hγ₀_sm.continuous.continuousOn
        (fun _ _ ↦ rfl)] at hc₀
      have h1 : (1 : ℝ) • e₁ + s • e₂ = (0 : ℝ) • e₁ + s • e₂ := hc₀
      rw [one_smul, zero_smul, zero_add] at h1
      exact he_li.ne_zero 0 (add_right_cancel (h1.trans (zero_add (s • e₂)).symm))
    have hsys_le_enn : PaperLib.Riemannian.riemannianSystole (𝓡 2) S ≤
        Manifold.pathELength (𝓡 2) γ 0 1 :=
      riemannianSystole_le_pathELength
        ((isNonContractiblePiecewiseLoop_iff (𝓡 2) γ).mpr ⟨hγ_pw, hγ_loop, hγ_nc⟩)
    have hlen_eq : Manifold.pathELength (𝓡 2) γ 0 1 =
        ENNReal.ofReal (‖e₁‖ * ∫ t in Ioo (0 : ℝ) 1,
          Real.exp (-φ (pr (t • e₁ + s • e₂)).ofWithMetric)) := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      have hpt : ∀ t : ℝ,
          ENNReal.ofReal ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1‖ =
            ENNReal.ofReal (‖e₁‖ * Real.exp (-φ (pr (t • e₁ + s • e₂)).ofWithMetric)) := by
        intro t
        congr 1
        let w : TangentSpace (𝓡 2) (γ₀ t) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ₀ t 1
        have hw_norm : ‖w‖ = ‖e₁‖ := by
          have hlift_deriv :
              mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun r : ℝ ↦ r • e₁ + s • e₂) t 1 = e₁ := by
            have h1 : HasFDerivAt (fun r : ℝ ↦ r • e₁ + s • e₂)
                ((ContinuousLinearMap.id ℝ ℝ).smulRight e₁) t :=
              ((hasFDerivAt_id (𝕜 := ℝ) t).smul_const e₁).add_const (s • e₂)
            have h2 := h1.hasMFDerivAt.mfderiv
            have h3 := DFunLike.congr_fun h2 (1 : ℝ)
            exact h3.trans (one_smul ℝ e₁)
          let v_e₁ : TangentSpace (𝓡 2) (t • e₁ + s • e₂) := e₁
          have hcomp_w : w = mfderiv (𝓡 2) (𝓡 2) pr (t • e₁ + s • e₂) v_e₁ := by
            change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (pr ∘ fun r : ℝ ↦ r • e₁ + s • e₂) t 1 =
              mfderiv (𝓡 2) (𝓡 2) pr (t • e₁ + s • e₂) v_e₁
            rw [mfderiv_comp_apply t (hpr_loc.mdifferentiableAt _)
              (hγ₀_sm.mdifferentiableAt (by simp)),
              hlift_deriv]
          have hsq_w : ‖w‖ ^ 2 = ‖e₁‖ ^ 2 := by
            rw [hcomp_w, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            exact hpr_loc.inner_mfderiv (t • e₁ + s • e₂) v_e₁ v_e₁
          nlinarith [norm_nonneg w, norm_nonneg e₁]
        have hv_eq : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1 =
            mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (γ₀ t) w := by
          dsimp only [γ, w]
          exact mfderiv_comp_apply t
            (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (γ₀ t)).mdifferentiableAt
            (hγ₀_cont.mdifferentiableAt (by simp)) 1
        have hsq : ‖w‖ ^ 2 = f (γ t) * ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1‖ ^ 2 := by
          rw [hv_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          have hinner_ĝ :
              @inner ℝ (TangentSpace (𝓡 2) (γ₀ t)) _ w w =
              ĝ.inner (γ t)
                (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (γ₀ t) w)
                (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (γ₀ t) w) :=
            TauCeti.WithMetric.inner_def (γ₀ t) w w
          have hĝ_inner : ĝ.inner (γ t) = (g.rescale f hf_smooth hf_pos).inner (γ t) := by
            rw [hĝ]
          rw [hinner_ĝ, hĝ_inner, Bundle.ContMDiffRiemannianMetric.rescale_inner]
          have hinst :
              g.inner (γ t)
                (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (γ₀ t) w)
                (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (γ₀ t) w) =
              inner ℝ (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (γ₀ t) w)
                (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric (γ₀ t) w) :=
            Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
              (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2)) (γ t) _ _
          rw [hinst]
        have hf_gamma : f (γ t) = (Real.exp (-φ (γ t)))⁻¹ ^ 2 := by
          dsimp only [f]
          rw [Real.exp_neg, inv_inv, sq, ← Real.exp_add, ← two_mul]
        rw [hf_gamma, hw_norm] at hsq
        have hpos_exp : 0 < Real.exp (-φ (γ t)) := Real.exp_pos _
        have hne_exp : Real.exp (-φ (γ t)) ≠ 0 := hpos_exp.ne'
        have hsq' : (‖e₁‖ * Real.exp (-φ (γ t))) ^ 2 = ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1‖ ^ 2 := by
          field_simp at hsq ⊢
          linarith
        have heq_norm : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1‖ = ‖e₁‖ * Real.exp (-φ (γ t)) := by
          nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1),
            mul_nonneg (norm_nonneg e₁) hpos_exp.le]
        exact heq_norm
      simp_rw [← ofReal_norm, hpt]
      have hcont_int : Continuous (fun t : ℝ ↦ ‖e₁‖ * Real.exp (-φ (γ t))) :=
        continuous_const.mul (Real.continuous_exp.comp (hφ.continuous.comp hγ_sm.continuous).neg)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hcont_int.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
        (ae_of_all _ fun _ ↦ by positivity),
        MeasureTheory.integral_const_mul]
    rw [hlen_eq] at hsys_le_enn
    dsimp only [s_g]
    rw [PaperLib.Riemannian.riemannianSystoleReal_def]
    exact ⟨hsys_le_enn.trans_lt ENNReal.ofReal_lt_top,
      ENNReal.toReal_le_of_le_ofReal (by positivity) hsys_le_enn⟩
  have h_integrand_cont : Continuous (fun p : ℝ × ℝ ↦
      Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric)) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric) :=
      (TauCeti.WithMetric.continuous_ofWithMetric).comp (hpr_cov.continuous.comp
        ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)))
    exact Real.continuous_exp.comp (hφ.continuous.comp h1).neg
  have h_prod_int : IntegrableOn (fun p : ℝ × ℝ ↦
      Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) :=
    (h_integrand_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have h_prod_int' : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at h_prod_int
  have h_left_int0 := h_prod_int'.integral_prod_right
  dsimp only at h_left_int0
  have h_left_int : IntegrableOn
      (fun s ↦ ‖e₁‖ * ∫ t in Ioo (0 : ℝ) 1,
        Real.exp (-φ (pr (t • e₁ + s • e₂)).ofWithMetric))
      (Ioo (0 : ℝ) 1) volume :=
    h_left_int0.const_mul ‖e₁‖
  refine ⟨(hloop_bound (1 / 2) ⟨by norm_num, by norm_num⟩).1, ?_⟩
  have h1 : ∫ _ in Ioo (0 : ℝ) 1, s_g = s_g := by simp
  have h2 : ∫ _ in Ioo (0 : ℝ) 1, s_g ≤
      ∫ s in Ioo (0 : ℝ) 1, ‖e₁‖ * ∫ t in Ioo (0 : ℝ) 1,
        Real.exp (-φ (pr (t • e₁ + s • e₂)).ofWithMetric) :=
    MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
      h_left_int measurableSet_Ioo fun s hs ↦ (hloop_bound s hs).2
  have h_prod_swap_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ Real.exp (-φ (pr (q.2 • e₁ + q.1 • e₂)).ofWithMetric))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) :=
    ((h_integrand_cont.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hswap_eq :
      (∫ z : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Real.exp (-φ (pr (z.2 • e₁ + z.1 • e₂)).ofWithMetric) ∂(volume.prod volume)) =
      ∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric) ∂(volume.prod volume) :=
    MeasureTheory.setIntegral_prod_swap (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
      (fun (p : ℝ × ℝ) ↦ Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric))
  rw [h1, MeasureTheory.integral_const_mul,
    ← MeasureTheory.setIntegral_prod
      (fun (q : ℝ × ℝ) ↦ Real.exp (-φ (pr (q.2 • e₁ + q.1 • e₂)).ofWithMetric))
      h_prod_swap_int,
    hswap_eq] at h2
  exact h2

private theorem isLoewnerSurface_of_euclidean_universalCover_rescale
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S] [IsManifold (𝓡 2) ∞ S]
    [MeasurableSpace S] [BorelSpace S]
    [Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (φ : S → ℝ) (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ)
    (ĝ : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x))
    (hĝ : ĝ = (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
      (V := fun x : S ↦ TangentSpace (𝓡 2) x)).rescale
      (fun x ↦ Real.exp (2 * φ x))
      (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hφ)) fun _ ↦ Real.exp_pos _)
    (x₀ : TauCeti.WithMetric ĝ) (pr : Euc2 → TauCeti.WithMetric ĝ)
    (hpr_cov : IsCoveringMap pr) (hpr_surj : Surjective pr)
    (hpr_loc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) pr) (hpr0 : pr 0 = x₀) :
    PaperLib.Riemannian.IsLoewnerSurface S := by
  have _ : BoundarylessManifold (𝓡 2) S := inferInstance
  have _ : LindelofSpace S := inferInstance
  have _ : Nonempty S := (inferInstance : ConnectedSpace S).toNonempty
  let g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let u : S → ℝ := fun x ↦ Real.exp (φ x)
  have hu_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u := Real.contDiff_exp.contMDiff.comp hφ
  let f : S → ℝ := fun x ↦ Real.exp (2 * φ x)
  have hf_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hφ)
  have hf_pos : ∀ x : S, 0 < f x := fun _ ↦ Real.exp_pos _
  have hf_eq_u_sq : ∀ x : S, f x = u x ^ 2 := fun x ↦ by
    dsimp only [f, u]
    rw [two_mul, Real.exp_add, sq]
  let S₀ := TauCeti.WithMetric ĝ
  obtain ⟨e₁, e₂, he₁Λ, _, he_gen, he_li, he₁_pos, he₁₂, hred, harea_eq⟩ :=
    exists_gauss_basis_and_area_eq_volume_of_euclidean_universalCover
      o ĝ x₀ pr hpr_cov hpr_surj hpr_loc hpr0
  let areaP : ℝ := |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0|
  have hareaP_ge : (Real.sqrt 3 / 2) * ‖e₁‖ ^ 2 ≤ areaP :=
    parallelogram_area_ge_of_gauss_reduced he₁₂ hred
  have hareaP_pos : 0 < areaP := lt_of_lt_of_le (by positivity) hareaP_ge
  set A_g : ℝ := TauCeti.riemannianTotalVolume (𝓡 2) S
  set A_ĝ : ℝ := TauCeti.riemannianTotalVolume (𝓡 2) S₀
  have hA_g_pos : 0 < A_g := TauCeti.riemannianTotalVolume_pos
  have hA_ĝ_ge : areaP ≤ A_ĝ := le_of_eq harea_eq
  have hA_ĝ_le : A_ĝ ≤ areaP := le_of_eq harea_eq.symm
  have hA_ĝ_pos : 0 < A_ĝ := lt_of_lt_of_le hareaP_pos hA_ĝ_ge
  set s_g : ℝ := PaperLib.Riemannian.riemannianSystoleReal (𝓡 2) S
  have hs_g_nonneg : 0 ≤ s_g := PaperLib.Riemannian.riemannianSystoleReal_nonneg
  obtain ⟨hsys_lt_top, h_avg_prod⟩ :=
    systole_le_norm_mul_integral_exp_neg_phi o φ hφ ĝ hĝ x₀ pr hpr_cov hpr_loc hpr0
      e₁ e₂ he₁Λ he_li
  have h_int_S₀_le :
      areaP * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric) ∂(volume.prod volume) ≤
        ∫ y : S₀, Real.exp (-φ y.ofWithMetric) ∂TauCeti.riemannianVolume (𝓡 2) S₀ :=
    area_mul_integral_square_le_integral_withMetric o φ hφ ĝ x₀ pr hpr_cov hpr_loc hpr0
      e₁ e₂ he_gen he_li
  have hmp_g : MeasurePreserving (TauCeti.WithMetric.diffeomorph g ∞).toHomeomorph
      (TauCeti.riemannianVolume (𝓡 2) (TauCeti.WithMetric g))
      (TauCeti.riemannianVolume (𝓡 2) S) :=
    (TauCeti.WithMetric.diffeomorph g ∞).toHomeomorph.measurePreserving_riemannianVolume
      (I := 𝓡 2) (I' := 𝓡 2)
      (fun x v w ↦ by
        rw [Diffeomorph.coe_toHomeomorph, TauCeti.WithMetric.coe_diffeomorph]
        change @inner ℝ (TangentSpace (𝓡 2) x.ofWithMetric) _
          (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric x v)
          (mfderiv (𝓡 2) (𝓡 2) TauCeti.WithMetric.ofWithMetric x w) =
          @inner ℝ (TangentSpace (𝓡 2) x) _ v w
        rw [TauCeti.WithMetric.inner_def x v w]
        exact (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
          (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
          (V := fun y : S ↦ TangentSpace (𝓡 2) y) x.ofWithMetric _ _).symm)
  have h_int_S₀_eq_u :
      ∫ y : S₀, Real.exp (-φ y.ofWithMetric) ∂TauCeti.riemannianVolume (𝓡 2) S₀ =
        ∫ x : S, u x ∂TauCeti.riemannianVolume (𝓡 2) S := by
    have hresc := TauCeti.WithMetric.integral_riemannianVolume_rescale
      (g := g) (hf := hf_smooth) (hf_pos := hf_pos) (fun x : S ↦ Real.exp (-φ x))
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hresc
    have hcomp_g := hmp_g.integral_comp
      (TauCeti.WithMetric.diffeomorph g ∞).toHomeomorph.measurableEmbedding
      (fun x : S ↦ f x ^ ((2 : ℝ) / 2) • Real.exp (-φ x))
    simp only [Diffeomorph.coe_toHomeomorph, TauCeti.WithMetric.coe_diffeomorph] at hcomp_g
    have hintegrand : ∀ x : S,
        f x ^ ((2 : ℝ) / 2) • Real.exp (-φ x) = u x := fun x ↦ by
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, smul_eq_mul, hf_eq_u_sq]
      dsimp only [u]
      rw [sq, Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
    have hcongr_ĝ :
        ∫ y : S₀, Real.exp (-φ y.ofWithMetric) ∂TauCeti.riemannianVolume (𝓡 2) S₀ =
        ∫ y : TauCeti.WithMetric (g.rescale f hf_smooth hf_pos),
          Real.exp (-φ y.ofWithMetric)
            ∂TauCeti.riemannianVolume (𝓡 2)
              (TauCeti.WithMetric (g.rescale f hf_smooth hf_pos)) := by
      subst hĝ; rfl
    rw [hcongr_ĝ, hresc, hcomp_g]
    simp_rw [hintegrand]
  have hA_ĝ_eq_u_sq : A_ĝ = ∫ x : S, u x ^ 2 ∂TauCeti.riemannianVolume (𝓡 2) S := by
    have hcongr_A :
        A_ĝ = TauCeti.riemannianTotalVolume (𝓡 2)
          (TauCeti.WithMetric (g.rescale f hf_smooth hf_pos)) := by
      dsimp only [A_ĝ]; subst hĝ; rfl
    rw [hcongr_A, TauCeti.WithMetric.riemannianTotalVolume_rescale,
      finrank_euclideanSpace_fin, Nat.cast_ofNat]
    have hcomp_g := hmp_g.integral_comp
      (TauCeti.WithMetric.diffeomorph g ∞).toHomeomorph.measurableEmbedding
      (fun x : S ↦ f x ^ ((2 : ℝ) / 2))
    simp only [Diffeomorph.coe_toHomeomorph, TauCeti.WithMetric.coe_diffeomorph] at hcomp_g
    rw [hcomp_g]
    simp_rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, hf_eq_u_sq]
  -- Step 5: Cauchy--Schwarz `(∫ u dV_g)^2 ≤ A_g * A_ĝ` and final inequality
  have hCS : (∫ x : S, u x ∂TauCeti.riemannianVolume (𝓡 2) S) ^ 2 ≤ A_g * A_ĝ := by
    let μ := TauCeti.riemannianVolume (𝓡 2) S
    have hu_int : Integrable u μ :=
      hu_smooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hu2_int : Integrable (fun x : S ↦ u x ^ 2) μ :=
      (hu_smooth.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnonneg : ∀ t : ℝ, 0 ≤ A_g * t ^ 2 + 2 * (∫ x, u x ∂μ) * t + A_ĝ := by
      intro t
      have hquad : 0 ≤ ∫ x, (t + u x) ^ 2 ∂μ :=
        MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ x, (t + u x) ^ 2 ∂μ =
          A_g * t ^ 2 + 2 * (∫ x, u x ∂μ) * t + A_ĝ := by
        have h1 : (fun x : S ↦ (t + u x) ^ 2) =
            (fun _ : S ↦ t ^ 2) + (fun x : S ↦ 2 * t * u x) + (fun x : S ↦ u x ^ 2) := by
          ext x; simp only [Pi.add_apply]; ring
        rw [h1, MeasureTheory.integral_add'
          ((integrable_const _).add (hu_int.const_mul _)) hu2_int,
          MeasureTheory.integral_add' (integrable_const _) (hu_int.const_mul _),
          MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
          ← hA_ĝ_eq_u_sq]
        dsimp only [A_g, μ]
        rw [TauCeti.riemannianTotalVolume_def, Measure.real]
        ring
      linarith
    have hspec := hnonneg (-(∫ x, u x ∂μ) / A_g)
    have hA_ne : A_g ≠ 0 := hA_g_pos.ne'
    have hsimpl : A_g * (-(∫ x, u x ∂μ) / A_g) ^ 2 +
        2 * (∫ x, u x ∂μ) * (-(∫ x, u x ∂μ) / A_g) + A_ĝ =
        (A_g * A_ĝ - (∫ x, u x ∂μ) ^ 2) / A_g := by
      field_simp
      ring
    rw [hsimpl, div_nonneg_iff] at hspec
    rcases hspec with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  have h_area_sys : areaP * s_g ≤ ‖e₁‖ * ∫ x : S, u x ∂TauCeti.riemannianVolume (𝓡 2) S := by
    calc
      areaP * s_g ≤ areaP * (‖e₁‖ * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric) ∂(volume.prod volume)) :=
        mul_le_mul_of_nonneg_left h_avg_prod hareaP_pos.le
      _ = ‖e₁‖ * (areaP * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          Real.exp (-φ (pr (p.1 • e₁ + p.2 • e₂)).ofWithMetric) ∂(volume.prod volume)) := by ring
      _ ≤ ‖e₁‖ * ∫ y : S₀, Real.exp (-φ y.ofWithMetric) ∂TauCeti.riemannianVolume (𝓡 2) S₀ :=
        mul_le_mul_of_nonneg_left h_int_S₀_le (norm_nonneg e₁)
      _ = ‖e₁‖ * ∫ x : S, u x ∂TauCeti.riemannianVolume (𝓡 2) S := by rw [h_int_S₀_eq_u]
  have h_sq_chain :
      ((Real.sqrt 3 / 2) * ‖e₁‖ ^ 2) * A_ĝ * s_g ^ 2 ≤ ‖e₁‖ ^ 2 * (A_g * A_ĝ) := by
    have h1 : (areaP * s_g) ^ 2 ≤
        (‖e₁‖ * ∫ x : S, u x ∂TauCeti.riemannianVolume (𝓡 2) S) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hareaP_pos.le hs_g_nonneg) h_area_sys 2
    have h2 : (‖e₁‖ * ∫ x : S, u x ∂TauCeti.riemannianVolume (𝓡 2) S) ^ 2 ≤
        ‖e₁‖ ^ 2 * (A_g * A_ĝ) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    have h3 : ((Real.sqrt 3 / 2) * ‖e₁‖ ^ 2) * A_ĝ * s_g ^ 2 ≤ (areaP * s_g) ^ 2 := by
      have hprod : ((Real.sqrt 3 / 2) * ‖e₁‖ ^ 2) * A_ĝ ≤ areaP * areaP :=
        mul_le_mul hareaP_ge hA_ĝ_le hA_ĝ_pos.le hareaP_pos.le
      calc
        ((Real.sqrt 3 / 2) * ‖e₁‖ ^ 2) * A_ĝ * s_g ^ 2 ≤ (areaP * areaP) * s_g ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (sq_nonneg s_g)
        _ = (areaP * s_g) ^ 2 := by ring
    exact h3.trans (h1.trans h2)
  have h_cancel : (Real.sqrt 3 / 2) * s_g ^ 2 ≤ A_g := by
    have hpos_fac : 0 < ‖e₁‖ ^ 2 * A_ĝ := mul_pos (sq_pos_of_pos he₁_pos) hA_ĝ_pos
    have hrearr :
        ((Real.sqrt 3 / 2) * s_g ^ 2) * (‖e₁‖ ^ 2 * A_ĝ) ≤ A_g * (‖e₁‖ ^ 2 * A_ĝ) := by
      linarith [show ((Real.sqrt 3 / 2) * s_g ^ 2) * (‖e₁‖ ^ 2 * A_ĝ) =
          ((Real.sqrt 3 / 2) * ‖e₁‖ ^ 2) * A_ĝ * s_g ^ 2 by ring,
        show A_g * (‖e₁‖ ^ 2 * A_ĝ) = ‖e₁‖ ^ 2 * (A_g * A_ĝ) by ring]
    exact le_of_mul_le_mul_right hrearr hpos_fac
  rw [PaperLib.Riemannian.isLoewnerSurface_iff, PaperLib.Riemannian.systolicRatio_def]
  refine ⟨hsys_lt_top, ?_⟩
  change s_g ^ 2 / A_g ≤ 2 / Real.sqrt 3
  rw [div_le_div_iff₀ hA_g_pos (Real.sqrt_pos.mpr (by norm_num))]
  have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith [show (Real.sqrt 3 / 2) * s_g ^ 2 * (2 * Real.sqrt 3) =
      s_g ^ 2 * (Real.sqrt 3 * Real.sqrt 3) by ring, hsqrt3_sq]

/-- **Loewner's torus systolic inequality**: every closed connected oriented smooth Riemannian
surface `(S, g)` with `TauCeti.deRhamEulerChar (𝓡 2) S = 0` is a Loewner surface
(`PaperLib.Riemannian.IsLoewnerSurface S`). -/
theorem isLoewnerSurface_of_deRhamEulerChar_eq_zero
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S] [IsManifold (𝓡 2) ∞ S]
    [MeasurableSpace S] [BorelSpace S]
    [Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (hχ : TauCeti.deRhamEulerChar (𝓡 2) S = 0) :
    PaperLib.Riemannian.IsLoewnerSurface S := by
  obtain ⟨φ, hφ, x₀, pr, hpr_cov, hpr_surj, hpr_loc, hpr0⟩ :=
    exists_euclidean_universalCover_of_deRhamEulerChar_eq_zero o hχ
  exact isLoewnerSurface_of_euclidean_universalCover_rescale o φ hφ _ rfl x₀ pr
    hpr_cov hpr_surj hpr_loc hpr0

end TorusLoewner

end PaperLib.Riemannian

