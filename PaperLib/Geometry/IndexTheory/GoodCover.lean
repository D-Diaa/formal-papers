/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Homology.HomologySequenceBiprod
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Finrank
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Curve.Speed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Flow.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.LinearAlgebra.Exact

/-!
# Geodesically Convex Good Covers and the De Rham–Morse Euler Characteristic

This module proves that on a closed smooth Riemannian manifold `M` modelled on `𝓡 m`, the
de Rham Euler characteristic agrees with the singular Euler characteristic and hence with the
signed critical-point count of any Morse function `f : M → ℝ`:

* Section 1: Second derivative along a geodesic `(f ∘ γ)''(t) = Hess f(γ'(t), γ'(t))` and
  Whitehead strongly geodesically convex finite open covers of compact Riemannian manifolds.
* Section 2: Cohomology-direction alternating-sum relation along a long exact sequence and
  de Rham / singular Mayer–Vietoris Euler characteristic additivity.
* Section 3: Good-cover induction comparing `deRhamEulerChar` and singular homology over `ℝ`,
  concluding `TauCeti.deRhamEulerChar_eq_sum_morseIndex`.
-/

public section

noncomputable section

open Bundle CategoryTheory CovariantDerivative Filter Limits Manifold Module Set
open TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

/-! ### Section 1: Geodesic Second Derivative and Whitehead Strongly Convex Balls -/

section WhiteheadConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
/-- Along a geodesic `γ` on an open interval `s`, the second derivative of `f ∘ γ` equals
`hessian I f (γ t) (γ' t) (γ' t)`. -/
private theorem hasDerivAt_deriv_comp_geodesic {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hγ : IsGeodesicCurveOn I γ s) {t : ℝ} (ht : t ∈ s) (hγU : ∀ r ∈ s, γ r ∈ U) :
    HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (curveVelocity I γ t)) t ∧
      HasDerivAt (deriv (f ∘ γ))
        (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  have hγ_open := (isGeodesicCurveOn_iff_of_isOpen hs).mp hγ
  have hγ2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s := hγ_open.1
  have hacc : ∀ r ∈ s, acceleration (leviCivitaConnection I M) γ r = 0 := hγ_open.2
  have hfirst : ∀ r ∈ s,
      HasDerivAt (f ∘ γ) (⟪mgradient I f (γ r), curveVelocity I γ r⟫_ℝ) r := fun r hr ↦ by
    have hfr : MDifferentiableAt I 𝓘(ℝ) f (γ r) :=
      (hf.contMDiffAt (hU.mem_nhds (hγU r hr))).mdifferentiableAt (by norm_num)
    have hγr : MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
      (hγ2.contMDiffAt (hs.mem_nhds hr)).mdifferentiableAt (by norm_num)
    have h1 := hasDerivAt_comp_curve hfr (hasMFDerivAt_curveVelocity hγr)
    rw [← inner_mgradient (curveVelocity I γ r)] at h1
    exact h1
  refine ⟨by rw [← inner_mgradient]; exact hfirst t ht, ?_⟩
  have hgrad_diff : ContMDiffAt I I.tangent 1
      (fun x ↦ (⟨x, mgradient I f x⟩ : TangentBundle I M)) (γ t) := by
    have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    simpa only [one_add_one_eq_two] using
      contMDiffAt_mgradient (I := I) (n := 1)
        (by simpa only [one_add_one_eq_two] using hf.contMDiffAt (hU.mem_nhds (hγU t ht)))
  have hγt_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    (hγ2.contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by norm_num)
  have hgrad_sec : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ mgradient I f (γ r)) (γ t)) t := by
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
        (fun r ↦ (⟨γ r, mgradient I f (γ r)⟩ : TangentBundle I M)) t :=
      (hgrad_diff.mdifferentiableAt one_ne_zero).comp t hγt_diff
    exact differentiableAt_sectionCoord γ (fun r ↦ mgradient I f (γ r)) hcomp
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hvel_sec : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t :=
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ) hγ2 hs ht
  have hmetric := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    ).hasDerivAt_inner_alongCurve hγt_diff hgrad_sec hvel_sec
  have hpull : alongCurve (leviCivitaConnection I M) γ (fun r ↦ mgradient I f (γ r)) t =
      leviCivitaConnection I M (mgradient I f) (γ t) (curveVelocity I γ t) :=
    alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I f)
      (hasMFDerivAt_curveVelocity hγt_diff) (hgrad_diff.mdifferentiableAt one_ne_zero)
  have hacc_t : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
    rw [← acceleration_def]
    exact hacc t ht
  rw [hpull, hacc_t, inner_zero_right, add_zero, ← hessian_def] at hmetric
  exact hmetric.congr_of_eventuallyEq (Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦
    (hfirst r hr).deriv)

/-- The Hessian of `q ↦ ‖log_p q‖²` is strictly positive definite on a neighborhood of `p`. -/
private theorem exists_open_nhds_hessian_norm_sq_riemannianLog_nonneg {p : M} {R : ℝ}
    (_hR : 0 < R) (hN : IsNormalDomain I M p (Metric.ball 0 R)) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ riemannianExp I M p '' Metric.ball 0 R ∧
      ∀ q ∈ V, ∀ v : TangentSpace I q,
        0 ≤ hessian I (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 R) x‖ ^ 2) q v v := by
  let Np := riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R
  let fp : M → ℝ := fun x ↦ ‖riemannianLog I M p (Metric.ball 0 R) x‖ ^ 2
  have hfp_smooth : ContMDiffOn I 𝓘(ℝ) ∞ fp Np := fun x hx ↦
    ((contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp x
      (hN.contMDiffOn_riemannianLog.contMDiffAt (hN.isOpen_image.mem_nhds hx))).contMDiffWithinAt
  -- At `p`, `mvfderiv I (riemannianLog I M p (ball 0 R)) p = id`, so `hessian fp p v v = 2 ‖v‖²`.
  have hmvf : ∀ v : TangentSpace I p,
      mvfderiv I (riemannianLog I M p (Metric.ball 0 R)) p v = v := fun v ↦ by
    have hcomp := hN.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hN.zero_mem
    rw [riemannianExp_zero, mfderiv_riemannianExp_zero] at hcomp
    exact DFunLike.congr_fun hcomp v
  have hhess_p : ∀ v : TangentSpace I p, hessian I fp p v v = 2 * ‖v‖ ^ 2 := fun v ↦ by
    have hlog2 : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) 2
        (riemannianLog I M p (Metric.ball 0 R)) p :=
      (hN.contMDiffOn_riemannianLog.contMDiffAt (hN.image_mem_nhds)).of_le (by simp)
    rw [hessian_norm_sq_comp_of_eq_zero hlog2 hN.riemannianLog_self v v, hmvf v,
      real_inner_self_eq_norm_sq]
  -- Evaluate `hessian fp` in the tangent-bundle trivialization at `p` over the unit sphere in `E`.
  let e := trivializationAt E (TangentSpace I) p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  let Hfun : M × E → ℝ := fun z ↦ hessian I fp z.1 (e.symmL ℝ z.1 z.2) (e.symmL ℝ z.1 z.2)
  have hH_cont : ContinuousOn Hfun ((Np ∩ e.baseSet) ×ˢ (Set.univ : Set E)) := by
    intro ⟨q, u⟩ ⟨⟨hqN, hqe⟩, _⟩
    have hsec : ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent 0
        (fun z : M × E ↦ TotalSpace.mk' E z.1 (e.symmL ℝ z.1 z.2)) (q, u) := by
      have hfst : ContMDiffAt (I.prod 𝓘(ℝ, E)) I ∞ Prod.fst (q, u) := contMDiffAt_fst
      have hsnd : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Prod.snd (q, u) := contMDiffAt_snd
      have hsec' : ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent ∞
          (fun z : M × E ↦ TotalSpace.mk' E z.1 (e.symmL ℝ z.1 z.2)) (q, u) := by
        rw [contMDiffAt_totalSpace_iff]
        refine ⟨hfst, ?_⟩
        let tr := trivializationAt E (TangentSpace I) q
        have htr : q ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q
        have hnhds : e.baseSet ∩ tr.baseSet ∈ 𝓝 q :=
          (e.open_baseSet.inter tr.open_baseSet).mem_nhds ⟨hqe, htr⟩
        have hnhds_prod : Prod.fst ⁻¹' (e.baseSet ∩ tr.baseSet) ∈ 𝓝 (q, u) :=
          continuous_fst.continuousAt.preimage_mem_nhds hnhds
        have hclm : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞
            (fun z : M × E ↦ tr.continuousLinearMapAt ℝ z.1 ∘L e.symmL ℝ z.1) (q, u) := by
          have htrans := contMDiffOn_coordChangeL (n := ∞) (IB := I) (F := E)
            (E := TangentSpace I) e tr
          have hc := (htrans.contMDiffAt hnhds).comp (q, u) hfst
          refine hc.congr_of_eventuallyEq ?_
          filter_upwards [hnhds_prod] with z hz
          ext w
          simp [Trivialization.coordChangeL_apply e tr hz,
            Trivialization.continuousLinearMapAt_apply, Trivialization.symmL_apply, hz.1, hz.2]
        exact (hclm.clm_apply hsnd).congr_of_eventuallyEq (by
          filter_upwards [hnhds_prod] with z hz
          simp only [ContinuousLinearMap.comp_apply, tr,
            Trivialization.continuousLinearMapAt_apply]
          exact (congrFun (tr.coe_linearMapAt_of_mem hz.2) _).symm)
      exact hsec'.of_le (by simp)
    have hH_at : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) 0 Hfun (q, u) :=
      contMDiffAt_hessian_pair (I := I) (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
        hN.isOpen_image (hfp_smooth.of_le (by simp)) hqN hsec hsec
    exact hH_at.continuousAt.continuousWithinAt
  have hH_pos : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < Hfun (p, u) := fun u hu ↦ by
    dsimp only [Hfun]
    rw [hhess_p]
    have hne : e.symmL ℝ p u ≠ 0 := by
      intro h0
      have h1 := congrArg (e.continuousLinearMapAt ℝ p) h0
      rw [map_zero, e.continuousLinearMapAt_symmL hpe] at h1
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      rw [h1, norm_zero] at hu1
      norm_num at hu1
    positivity
  have hopen_pos : IsOpen (((Np ∩ e.baseSet) ×ˢ (Set.univ : Set E)) ∩ Hfun ⁻¹' Ioi 0) :=
    hH_cont.isOpen_inter_preimage ((hN.isOpen_image.inter e.open_baseSet).prod isOpen_univ)
      isOpen_Ioi
  obtain ⟨V, W, hVopen, _, hpV, hSW, hVW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := p)) (isCompact_sphere (0 : E) 1) hopen_pos (by
      rintro ⟨q, u⟩ ⟨hq, hu⟩
      rw [mem_singleton_iff] at hq
      subst hq
      exact ⟨⟨⟨hN.self_mem_image, hpe⟩, mem_univ u⟩, hH_pos u hu⟩)
  refine ⟨V ∩ Np ∩ e.baseSet, (hVopen.inter hN.isOpen_image).inter e.open_baseSet,
    ⟨⟨hpV (mem_singleton p), hN.self_mem_image⟩, hpe⟩,
    fun _ hx ↦ hx.1.2, fun q ⟨⟨hqV, _⟩, hqe⟩ v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [hessian_def]
  let u : E := e.continuousLinearMapAt ℝ q v
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congrArg (e.symmL ℝ q) h0
    rw [map_zero, e.symmL_continuousLinearMapAt hqe] at h1
    exact hv h1
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let u0 : E := ‖u‖⁻¹ • u
  have hu0 : u0 ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
  have hv_eq : v = ‖u‖ • e.symmL ℝ q u0 := by
    rw [map_smul, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    exact (e.symmL_continuousLinearMapAt hqe v).symm
  have hpos : 0 < Hfun (q, u0) := (hVW (a := (q, u0)) ⟨hqV, hSW hu0⟩).2
  have hbilin : hessian I fp q (‖u‖ • e.symmL ℝ q u0) (‖u‖ • e.symmL ℝ q u0) =
      ‖u‖ ^ 2 * Hfun (q, u0) := by
    simp only [hessian_def, Hfun, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hv_eq, hbilin]
  exact mul_nonneg (sq_nonneg _) hpos.le

/-- **Whitehead strongly geodesically convex ball** at `p` inside a uniform normal radius `R₀ > 0`:
there exists `ε ∈ (0, R₀)` such that `B := exp_p '' ball 0 ε` is contained in `exp_q '' ball 0 R₀`
for every `q ∈ B` and is geodesically convex along radial geodesics in `ball 0 R₀`. -/
private theorem exists_stronglyConvex_normalBall {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hnorm : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 R₀)) (p : M) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R₀ ∧
      let B := riemannianExp I M p '' Metric.ball 0 ε
      (∀ q ∈ B, B ⊆ riemannianExp I M q '' Metric.ball 0 R₀) ∧
      (∀ q ∈ B, ∀ x ∈ B, ∀ t ∈ Icc (0 : ℝ) 1,
        riemannianExp I M q (t • riemannianLog I M q (Metric.ball 0 R₀) x) ∈ B) := by
  obtain ⟨Vp, hVp_open, hpVp, hVp_sub, hVp_hess⟩ :=
    exists_open_nhds_hessian_norm_sq_riemannianLog_nonneg hR₀ (hnorm p)
  -- Use `TangentBundle.exists_contMDiffOn_maximalGeodesic_of_isCompact` around `(0_p, [0, 1])`.
  let z0 : TangentBundle I M := zeroSection E (TangentSpace I) p
  have hsub0 : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M z0.proj z0.2 := by
    change Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p (0 : TangentSpace I p)
    rw [geodesicInterval_zero]
    exact subset_univ _
  obtain ⟨U1, V1, hU1_open, hV1_open, hz0U1, hIccV1, hV1_geo, hgeo_smooth⟩ :=
    z0.exists_contMDiffOn_maximalGeodesic_of_isCompact isCompact_Icc hsub0
  -- Restrict to the open subset of `U1 × V1` where `maximalGeodesic` lands in `Vp`.
  have hopen_Vp : IsOpen ((U1 ×ˢ V1) ∩
      (fun q : TangentBundle I M × ℝ ↦ maximalGeodesic I M q.1.proj q.1.2 q.2) ⁻¹' Vp) :=
    hgeo_smooth.continuousOn.isOpen_inter_preimage (hU1_open.prod hV1_open) hVp_open
  obtain ⟨U2, V2, hU2_open, _, hz0U2, hIccV2, hU2V2⟩ := generalized_tube_lemma
    (isCompact_singleton (x := z0)) isCompact_Icc hopen_Vp (by
      rintro ⟨w, t⟩ ⟨hw, ht⟩
      rw [mem_singleton_iff] at hw
      subst hw
      refine ⟨⟨hz0U1, hIccV1 ht⟩, ?_⟩
      change maximalGeodesic I M p (0 : TangentSpace I p) t ∈ Vp
      rw [← riemannianExp_smul, smul_zero, riemannianExp_zero]
      exact hpVp)
  -- Intersect `U2` with the local diffeomorphism neighborhood of `F(z) = (z.proj, exp z.proj z.2)`
  -- and `{‖z.2‖ < R₀}` to push forward to a neighborhood `Wp × Wp` of `(p, p)`.
  let F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.2)
  have hloc := isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (I := I) (M := M) p
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hnorm_cont : Continuous fun z : TangentBundle I M ↦ ‖z.2‖ :=
    TauCeti.continuous_norm_bundle E (TangentSpace I)
  let S : Set (TangentBundle I M) := U2 ∩
    {z | IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F z} ∩
    {z | ‖z.2‖ < R₀}
  have hS_open : IsOpen S :=
    (hU2_open.inter
      (isOpen_iff_mem_nhds.mpr fun _ (hz : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F _) ↦
        hz.eventually)).inter
      (isOpen_lt hnorm_cont continuous_const)
  have hz0S : z0 ∈ S := ⟨⟨hz0U2 (mem_singleton z0), hloc⟩, by
    change ‖(0 : TangentSpace I p)‖ < R₀
    simpa [norm_zero] using hR₀⟩
  have hFS_nhds : F '' S ∈ 𝓝 (p, p) := by
    have hlocS : IsLocalDiffeomorphOn I.tangent (I.prod I) ∞ F S := fun z ↦ z.2.1.2
    have hFz0 : F z0 = (p, p) := by simp [F, z0, zeroSection]
    exact (hlocS.isLocalHomeomorphOn.isOpen_image hS_open).mem_nhds ⟨z0, hz0S, hFz0⟩
  obtain ⟨W1, hW1, W2, hW2, hWprod⟩ := mem_nhds_prod_iff.mp hFS_nhds
  -- Choose `ε ∈ (0, R₀]` so that `B = exp_p '' ball 0 ε ⊆ W1 ∩ W2`.
  have hcont_exp : ContinuousAt (riemannianExp I M p) 0 :=
    ((hnorm p).isLocalDiffeomorphOn ⟨0, (hnorm p).zero_mem⟩).contMDiffAt.continuousAt
  have hpre : riemannianExp I M p ⁻¹' (W1 ∩ W2) ∈ 𝓝 (0 : TangentSpace I p) :=
    hcont_exp.preimage_mem_nhds (by rw [riemannianExp_zero]; exact inter_mem hW1 hW2)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let ε : ℝ := min (δ / 2) R₀
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) hR₀
  have hε_le : ε ≤ R₀ := min_le_right _ _
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let B : Set M := riemannianExp I M p '' Metric.ball 0 ε
  have hB_sub_W : B ⊆ W1 ∩ W2 := by
    rintro _ ⟨v, hv, rfl⟩
    exact hδ_sub (Metric.ball_subset_ball hε_lt_δ.le hv)
  -- Any two points `q, x ∈ B` have `(q, x) ∈ F '' S`.
  have hpair : ∀ q ∈ B, ∀ x ∈ B, ∃ v : TangentSpace I q,
      ‖v‖ < R₀ ∧ riemannianExp I M q v = x ∧
      (∀ t ∈ Icc (0 : ℝ) 1, maximalGeodesic I M q v t ∈ Vp) ∧
      IsOpen (geodesicInterval I M q v ∩ (maximalGeodesic I M q v) ⁻¹' Vp) ∧
      Icc (0 : ℝ) 1 ⊆ geodesicInterval I M q v ∩ (maximalGeodesic I M q v) ⁻¹' Vp := by
    intro q hq x hx
    have hqx : (q, x) ∈ F '' S := hWprod (mk_mem_prod (hB_sub_W hq).1 (hB_sub_W hx).2)
    obtain ⟨⟨b, v⟩, ⟨⟨hbU2, _⟩, hvn⟩, hFbv⟩ := hqx
    simp only [F, Prod.mk.injEq] at hFbv
    obtain ⟨rfl, rfl⟩ := hFbv
    have hv_ball : v ∈ Metric.ball (0 : TangentSpace I b) R₀ := mem_ball_zero_iff.mpr hvn
    have hIcc_geo : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M b v := fun t ht ↦
      (hnorm b).mem_geodesicInterval hv_ball ht.1 ht.2
    have hIcc_Vp : ∀ t ∈ Icc (0 : ℝ) 1, maximalGeodesic I M b v t ∈ Vp := fun t ht ↦
      (hU2V2 (a := (⟨b, v⟩, t)) ⟨hbU2, hIccV2 ht⟩).2
    have hcont_geo : ContinuousOn (maximalGeodesic I M b v) (geodesicInterval I M b v) :=
      ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) b v).isGeodesicCurveOn.contMDiffOn
        ).continuousOn
    refine ⟨v, hvn, rfl, hIcc_Vp,
      hcont_geo.isOpen_inter_preimage isOpen_geodesicInterval hVp_open,
      fun t ht ↦ ⟨hIcc_geo ht, hIcc_Vp t ht⟩⟩
  refine ⟨ε, hε_pos, hε_le, ?_, ?_⟩
  · intro q hq x hx
    obtain ⟨v, hvn, hvx, -, -, -⟩ := hpair q hq x hx
    exact ⟨v, mem_ball_zero_iff.mpr hvn, hvx⟩
  · intro q hq x hx t ht
    obtain ⟨v, hvn, hvx, hVp_t, hs_open, hIcc_s⟩ := hpair q hq x hx
    have hv_eq : riemannianLog I M q (Metric.ball 0 R₀) x = v := by
      rw [← hvx]
      exact (hnorm q).riemannianLog_riemannianExp (mem_ball_zero_iff.mpr hvn)
    rw [hv_eq, riemannianExp_smul]
    -- Show `h(r) := ‖log_p(γ(r))‖²` is convex on `[0, 1]`, hence `h(t) < ε²`.
    let γ : ℝ → M := maximalGeodesic I M q v
    let s : Set ℝ := geodesicInterval I M q v ∩ γ ⁻¹' Vp
    let fp : M → ℝ := fun y ↦ ‖riemannianLog I M p (Metric.ball 0 R₀) y‖ ^ 2
    have hfp2 : ContMDiffOn I 𝓘(ℝ) 2 fp Vp := fun y hy ↦
      (((contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp y
        ((hnorm p).contMDiffOn_riemannianLog.contMDiffAt
          ((hnorm p).isOpen_image.mem_nhds (hVp_sub hy)))).of_le (by simp)).contMDiffWithinAt
    have hγs : IsGeodesicCurveOn I γ s :=
      (isGeodesicCurveOnFrom_maximalGeodesic (I := I) q v).isGeodesicCurveOn.mono
        hs_open.uniqueDiffOn inter_subset_left
    have hd2 : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fp ∘ γ) (mvfderiv I fp (γ r) (curveVelocity I γ r)) r ∧
        HasDerivAt (deriv (fp ∘ γ))
          (hessian I fp (γ r) (curveVelocity I γ r) (curveVelocity I γ r)) r := fun r hr ↦
      hasDerivAt_deriv_comp_geodesic hVp_open hfp2 hs_open hγs (hIcc_s hr) (fun _ hu ↦ hu.2)
    have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fp ∘ γ) := by
      refine convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
        (fun r hr ↦ (hd2 r hr).1.differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hd2 r hr).2.differentiableAt.differentiableWithinAt)
        (fun r hr ↦ ?_)
      change 0 ≤ deriv (deriv (fp ∘ γ)) r
      rw [(hd2 r hr).2.deriv]
      exact hVp_hess (γ r) (hVp_t r hr) (curveVelocity I γ r)
    have h0_lt : (fp ∘ γ) 0 < ε ^ 2 := by
      have hγ0 : γ 0 = q := by
        change maximalGeodesic I M q v 0 = q
        rw [← riemannianExp_smul, zero_smul, riemannianExp_zero]
      obtain ⟨w, hw, rfl⟩ := hq
      dsimp only [Function.comp_apply, fp]
      rw [hγ0, (hnorm p).riemannianLog_riemannianExp (Metric.ball_subset_ball hε_le hw)]
      exact sq_lt_sq' (by linarith [norm_nonneg w, hε_pos]) (mem_ball_zero_iff.mp hw)
    have h1_lt : (fp ∘ γ) 1 < ε ^ 2 := by
      have hγ1 : γ 1 = x := by
        change maximalGeodesic I M q v 1 = x
        rw [← riemannianExp_def, hvx]
      obtain ⟨w, hw, rfl⟩ := hx
      dsimp only [Function.comp_apply, fp]
      rw [hγ1, (hnorm p).riemannianLog_riemannianExp (Metric.ball_subset_ball hε_le hw)]
      exact sq_lt_sq' (by linarith [norm_nonneg w, hε_pos]) (mem_ball_zero_iff.mp hw)
    have ht_le : fp (γ t) ≤ (1 - t) * (fp ∘ γ) 0 + t * (fp ∘ γ) 1 := by
      have h := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
      simpa only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add, mul_one] using h
    have ht_lt : fp (γ t) < ε ^ 2 := by
      have hlin : (1 - t) * (fp ∘ γ) 0 + t * (fp ∘ γ) 1 < (1 - t) * ε ^ 2 + t * ε ^ 2 := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa using h0_lt
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · simpa using h1_lt
          · exact add_lt_add (mul_lt_mul_of_pos_left h0_lt (sub_pos.mpr ht1))
              (mul_lt_mul_of_pos_left h1_lt ht0)
      linarith
    have hnorm_lt : ‖riemannianLog I M p (Metric.ball 0 R₀) (γ t)‖ < ε := by
      nlinarith [norm_nonneg (riemannianLog I M p (Metric.ball 0 R₀) (γ t))]
    exact ⟨riemannianLog I M p (Metric.ball 0 R₀) (γ t), mem_ball_zero_iff.mpr hnorm_lt,
      riemannianExp_riemannianLog (hVp_sub (hVp_t t ht))⟩

/-- A smooth contraction of an open subset `U : Opens M` onto a point `p₀ : U`. -/
private def IsSmoothlyContractible (U : Opens M) : Prop :=
  ∃ (p₀ : U) (H : U × Icc (0 : ℝ) 1 → U),
    ContMDiff (I.prod (𝓡∂ 1)) I ∞ H ∧ (∀ x, H (x, 0) = p₀) ∧ (∀ x, H (x, 1) = x)

/-- Membership in a finite supremum of open sets. -/
private theorem mem_opens_finset_sup {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → Opens α} {x : α} : x ∈ (s.sup f : Opens α) ↔ ∃ i ∈ s, x ∈ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sup_cons, ih]

/-- Membership in a nonempty finite infimum of open sets. -/
private theorem mem_opens_finset_inf' {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Opens α} {x : α} :
    x ∈ (s.inf' hs f : Opens α) ↔ ∀ i ∈ s, x ∈ f i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.inf'_cons hs]
    simp [ih]

/-- Every compact smooth Riemannian manifold admits a finite open cover `U : Fin N → Opens M`
covering `M` such that every nonempty finite intersection is empty or smoothly contractible. -/
private theorem exists_finite_goodCover [CompactSpace M] :
    ∃ (N : ℕ) (U : Fin N → Opens M),
      Finset.univ.sup U = ⊤ ∧
      ∀ (S : Finset (Fin N)) (hS : S.Nonempty),
        IsEmpty (S.inf' hS U : Opens M) ∨ IsSmoothlyContractible (I := I) (S.inf' hS U) := by
  obtain ⟨R₀, hR₀, U₀, -, hU₀_univ, hnorm_univ⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball
      (I := I) (E := E) (M := M)
  have hnorm : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 R₀) :=
    fun q ↦ hnorm_univ q (hU₀_univ (mem_univ q))
  choose! ε hε_pos hε_le hB_sub hB_conv using exists_stronglyConvex_normalBall hR₀ hnorm
  let B : M → Opens M := fun p ↦
    ⟨riemannianExp I M p '' Metric.ball 0 (ε p),
      ((hnorm p).ball (Metric.ball_subset_ball (hε_le p)) (hε_pos p)).isOpen_image⟩
  have hpB : ∀ p : M, p ∈ (B p : Set M) := fun p ↦
    ((hnorm p).ball (Metric.ball_subset_ball (hε_le p)) (hε_pos p)).self_mem_image
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun p : M ↦ (B p : Set M))
    (fun p ↦ (B p).isOpen) (fun p _ ↦ mem_iUnion.mpr ⟨p, hpB p⟩)
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let U : Fin t.card → Opens M := fun i ↦ B (e i).1
  refine ⟨t.card, U, ?_, ?_⟩
  · ext x
    change x ∈ Finset.univ.sup U ↔ x ∈ (⊤ : Opens M)
    simp only [Opens.mem_top, iff_true]
    have hx := ht_cov (mem_univ x)
    rw [mem_iUnion₂] at hx
    obtain ⟨p, hpt, hxp⟩ := hx
    have hmem : x ∈ U (e.symm ⟨p, hpt⟩) := by
      change x ∈ B (e (e.symm ⟨p, hpt⟩)).1
      rw [Equiv.apply_symm_apply]
      exact hxp
    exact mem_opens_finset_sup.mpr ⟨e.symm ⟨p, hpt⟩, Finset.mem_univ _, hmem⟩
  · intro S hS
    let W : Opens M := S.inf' hS U
    by_cases hE : IsEmpty W
    · exact Or.inl hE
    · right
      rw [not_isEmpty_iff] at hE
      obtain ⟨p₀⟩ := hE
      have hp₀_mem : ∀ i ∈ S, p₀.1 ∈ (U i : Set M) := fun i hi ↦
        (Finset.inf'_le U hi) p₀.2
      have hW_sub_N : (W : Set M) ⊆ riemannianExp I M p₀.1 '' Metric.ball 0 R₀ := by
        obtain ⟨i₀, hi₀⟩ := hS
        intro x hx
        exact hB_sub (e i₀).1 p₀.1 (hp₀_mem i₀ hi₀) ((Finset.inf'_le U hi₀) hx)
      have hmem_W : ∀ (x : W) (t : Icc (0 : ℝ) 1),
          riemannianExp I M p₀.1 (t.1 • riemannianLog I M p₀.1 (Metric.ball 0 R₀) x.1) ∈ W := by
        intro x t
        have hmem_all : ∀ i ∈ S,
            riemannianExp I M p₀.1 (t.1 • riemannianLog I M p₀.1 (Metric.ball 0 R₀) x.1) ∈
              (U i : Set M) := fun i hi ↦
          hB_conv (e i).1 p₀.1 (hp₀_mem i hi) x.1 ((Finset.inf'_le U hi) x.2) t.1 t.2
        exact mem_opens_finset_inf' hS |>.mpr hmem_all
      let H : W × Icc (0 : ℝ) 1 → W := fun z ↦
        ⟨riemannianExp I M p₀.1 (z.2.1 • riemannianLog I M p₀.1 (Metric.ball 0 R₀) z.1.1),
          hmem_W z.1 z.2⟩
      have hH_smooth : ContMDiff (I.prod (𝓡∂ 1)) I ∞ H := by
        refine (TauCeti.ContMDiff.subtypeVal_comp_iff W H).mp ?_
        have hlog : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, TangentSpace I p₀.1) ∞
            (fun z : W × Icc (0 : ℝ) 1 ↦ riemannianLog I M p₀.1 (Metric.ball 0 R₀) z.1.1) := by
          intro z
          have h1 := (hnorm p₀.1).contMDiffOn_riemannianLog.contMDiffAt
            ((hnorm p₀.1).isOpen_image.mem_nhds (hW_sub_N z.1.2))
          exact h1.comp z (contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt
        have ht : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
            (fun z : W × Icc (0 : ℝ) 1 ↦ (z.2 : ℝ)) :=
          (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := (1 : ℝ))).comp contMDiff_snd
        have hsmul : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, TangentSpace I p₀.1) ∞
            (fun z : W × Icc (0 : ℝ) 1 ↦
              z.2.1 • riemannianLog I M p₀.1 (Metric.ball 0 R₀) z.1.1) :=
          ht.smul hlog
        intro z
        have hv : z.2.1 • riemannianLog I M p₀.1 (Metric.ball 0 R₀) z.1.1 ∈
            Metric.ball (0 : TangentSpace I p₀.1) R₀ :=
          (hnorm p₀.1).smul_mem (riemannianLog_mem (hW_sub_N z.1.2)) z.2.2.1 z.2.2.2
        have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p₀.1) I ∞ (riemannianExp I M p₀.1)
            (z.2.1 • riemannianLog I M p₀.1 (Metric.ball 0 R₀) z.1.1) :=
          ((hnorm p₀.1).isLocalDiffeomorphOn ⟨_, hv⟩).contMDiffAt
        change ContMDiffAt (I.prod (𝓡∂ 1)) I ∞
          (riemannianExp I M p₀.1 ∘ fun w : W × Icc (0 : ℝ) 1 ↦
            w.2.1 • riemannianLog I M p₀.1 (Metric.ball 0 R₀) w.1.1) z
        exact hexp.comp z (hsmul z)
      refine ⟨p₀, H, hH_smooth, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
      · change riemannianExp I M p₀.1 ((0 : ℝ) • _) = p₀.1
        rw [zero_smul, riemannianExp_zero]
      · change riemannianExp I M p₀.1 ((1 : ℝ) • _) = x.1
        rw [one_smul, riemannianExp_riemannianLog (hW_sub_N x.2)]

end WhiteheadConvex

/-! ### Section 2: Cohomology Long Exact Sequence and Mayer–Vietoris Additivity -/

section CohomologyExact

variable {k : Type*} [DivisionRing k] {A B C : ℕ → Type*}
  [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)] [∀ n, FiniteDimensional k (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)] [∀ n, FiniteDimensional k (B n)]
  [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)] [∀ n, FiniteDimensional k (C n)]
  {f : ∀ n, A n →ₗ[k] B n} {g : ∀ n, B n →ₗ[k] C n} {δ : ∀ n, C n →ₗ[k] A (n + 1)}

/-- Cohomology-direction truncated Euler relation for a long exact sequence
`0 ⟶ A₀ ⟶ B₀ ⟶ C₀ ⟶ A₁ ⟶ B₁ ⟶ C₁ ⟶ ⋯`. -/
private theorem sum_range_neg_one_pow_finrank_cohomology_of_exact
    (hf0 : Function.Injective (f 0))
    (hfg : ∀ n, Function.Exact (f n) (g n))
    (hgδ : ∀ n, Function.Exact (g n) (δ n))
    (hδf : ∀ n, Function.Exact (δ n) (f (n + 1))) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * (finrank k (A i) - finrank k (B i) + finrank k (C i)) =
      (-1 : ℤ) ^ n * finrank k (LinearMap.range (δ n)) := by
  have hA0 : finrank k (A 0) = finrank k (LinearMap.range (f 0)) :=
    (LinearMap.finrank_range_of_inj hf0).symm
  have hA (i : ℕ) : finrank k (A (i + 1)) =
      finrank k (LinearMap.range (δ i)) + finrank k (LinearMap.range (f (i + 1))) := by
    rw [← (f (i + 1)).finrank_range_add_finrank_ker, (hδf i).linearMap_ker_eq, add_comm]
  have hB (i : ℕ) : finrank k (B i) =
      finrank k (LinearMap.range (f i)) + finrank k (LinearMap.range (g i)) := by
    rw [← (g i).finrank_range_add_finrank_ker, (hfg i).linearMap_ker_eq, add_comm]
  have hC (i : ℕ) : finrank k (C i) =
      finrank k (LinearMap.range (g i)) + finrank k (LinearMap.range (δ i)) := by
    rw [← (δ i).finrank_range_add_finrank_ker, (hgδ i).linearMap_ker_eq, add_comm]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, hA0, hB, hC]
    push_cast
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hA, hB, hC]
    push_cast
    ring

end CohomologyExact

/-! ### Section 3: Good-Cover Comparison of De Rham and Singular Euler Characteristics -/

section GoodCoverComparison

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [T2Space M]

/-- Shorthand for singular homology of a space `X : Type` with real coefficients. -/
private abbrev SingH (X : Type) [TopologicalSpace X] (q : ℕ) : ModuleCat.{0} ℝ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj
    (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)

/-- Shorthand for the singular Euler characteristic of `X : Type` with real coefficients. -/
private def singEulerChar (X : Type) [TopologicalSpace X] : ℤ :=
  ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (finrank ℝ (SingH X q) : ℤ)

/-- Homeomorphic spaces have isomorphic singular homology and equal singular Euler
characteristics. -/
private def singH_equiv_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (q : ℕ) : SingH X q ≃ₗ[ℝ] SingH Y q :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj
    (ModuleCat.of ℝ ℝ)).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv

private theorem singEulerChar_eq_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : singEulerChar X = singEulerChar Y := by
  unfold singEulerChar
  congr 1
  funext q
  rw [(singH_equiv_of_homeomorph e q).finrank_eq]

/-- Comparison invariant for an open subset `W : Opens M`: finite-dimensional de Rham cohomology
and finite-dimensional, bounded-degree singular homology with matching Euler characteristics. -/
private structure GoodEuler (W : Opens M) : Prop where
  deRham_finite : ∀ k : ℕ, FiniteDimensional ℝ (deRhamCohomology (𝓡 m) W k)
  sing_finite : ∀ q : ℕ, Module.Finite ℝ (SingH W q)
  sing_support_finite : (Function.support fun q ↦ finrank ℝ (SingH W q)).Finite
  euler_eq : deRhamEulerChar (𝓡 m) W = singEulerChar W

omit [CompactSpace M] [T2Space M] in
/-- An empty open subset satisfies `GoodEuler`. -/
private theorem goodEuler_of_isEmpty {W : Opens M} [IsEmpty W] : GoodEuler (m := m) W := by
  have hsub_dR : ∀ k : ℕ, Subsingleton (deRhamCohomology (𝓡 m) W k) := fun k ↦ by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective (I := 𝓡 m) k x
    obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective (I := 𝓡 m) k y
    congr 1
    exact Subtype.ext (Subtype.ext (funext fun p ↦ isEmptyElim p))
  have hzero_sing : ∀ q : ℕ, IsZero (SingH W q) := fun q ↦ by
    cases q with
    | zero => exact isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of ℝ ℝ) (TopCat.of W)
    | succ q =>
      exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℝ) (q + 1) (ModuleCat.of ℝ ℝ) (TopCat.of W) q.succ_ne_zero
  have hsub_sing : ∀ q : ℕ, Subsingleton (SingH W q) := fun q ↦
    ModuleCat.isZero_iff_subsingleton.mp (hzero_sing q)
  refine ⟨fun k ↦ by let _ := hsub_dR k; exact inferInstance,
    fun q ↦ by let _ := hsub_sing q; exact inferInstance, ?_, ?_⟩
  · have hfun : (fun q ↦ finrank ℝ (SingH W q)) = 0 := funext fun q ↦ by
      let _ := hsub_sing q; exact finrank_zero_of_subsingleton
    rw [hfun, Function.support_zero]
    exact finite_empty
  · have hdR0 : deRhamEulerChar (𝓡 m) W = 0 := by
      rw [deRhamEulerChar_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      let _ := hsub_dR k
      simp [deRhamBetti_def, finrank_zero_of_subsingleton]
    have hsing0 : singEulerChar W = 0 := by
      unfold singEulerChar
      have h0 : ∀ q : ℕ, (-1 : ℤ) ^ q * (finrank ℝ (SingH W q) : ℤ) = 0 := fun q ↦ by
        let _ := hsub_sing q
        simp [finrank_zero_of_subsingleton]
      simp [h0]
    rw [hdR0, hsing0]

omit [CompactSpace M] [T2Space M] in
/-- A smoothly contractible open subset satisfies `GoodEuler`. -/
private theorem goodEuler_of_isSmoothlyContractible {W : Opens M}
    (hW : IsSmoothlyContractible (I := 𝓡 m) W) : GoodEuler (m := m) W := by
  obtain ⟨p₀, H, hH_smooth, hH0, hH1⟩ := hW
  -- Smooth homotopy equivalence between `W` and `EuclideanSpace ℝ (Fin 0)`.
  let pt := EuclideanSpace ℝ (Fin 0)
  let f : W → pt := fun _ ↦ 0
  let g : pt → W := fun _ ↦ p₀
  have hf : ContMDiff (𝓡 m) 𝓘(ℝ, pt) ∞ f := contMDiff_const
  have hg : ContMDiff 𝓘(ℝ, pt) (𝓡 m) ∞ g := contMDiff_const
  let G : pt × Icc (0 : ℝ) 1 → pt := fun _ ↦ 0
  have hG : ContMDiff ((𝓘(ℝ, pt)).prod (𝓡∂ 1)) 𝓘(ℝ, pt) ∞ G := contMDiff_const
  have hdR_eq : ∀ k : ℕ, deRhamCohomology 𝓘(ℝ, pt) pt k ≃ₗ[ℝ] deRhamCohomology (𝓡 m) W k :=
    fun k ↦ deRhamCohomology.equivOfHomotopy hf hg hH_smooth hH0 hH1 hG
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _) k
  have hdR0 : finrank ℝ (deRhamCohomology (𝓡 m) W 0) = 1 :=
    (hdR_eq 0).symm.finrank_eq.trans (finrank_deRhamCohomology_zero 𝓘(ℝ, pt) pt)
  have hdR_succ : ∀ k : ℕ, Subsingleton (deRhamCohomology (𝓡 m) W (k + 1)) := fun k ↦ by
    let _ := subsingleton_deRhamCohomology_normedSpace pt k
    exact (hdR_eq (k + 1)).symm.toEquiv.subsingleton
  -- Topological contractibility of `W`.
  let Htop : ContinuousMap.Homotopy (ContinuousMap.id W) (ContinuousMap.const W p₀) :=
    { toFun := fun z ↦ H (z.2, ⟨1 - z.1.1, sub_nonneg.mpr z.1.2.2, by linarith [z.1.2.1]⟩)
      continuous_toFun := by
        have hc1 : Continuous (fun z : unitInterval × W ↦
            (z.2, (⟨1 - z.1.1, sub_nonneg.mpr z.1.2.2, by linarith [z.1.2.1]⟩ : Icc (0 : ℝ) 1))) :=
          continuous_snd.prodMk
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
        exact hH_smooth.continuous.comp hc1
      map_zero_left := fun x ↦ by
        have h1 : (⟨1 - (0 : ℝ), by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) = 1 :=
          Subtype.ext (by norm_num)
        simpa [h1] using hH1 x
      map_one_left := fun x ↦ by
        have h0 : (⟨1 - (1 : ℝ), by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) = 0 :=
          Subtype.ext (by norm_num)
        simpa [h0] using hH0 x }
  let _ : ContractibleSpace W := (contractible_iff_id_nullhomotopic W).mpr ⟨p₀, ⟨Htop⟩⟩
  let _ : ContractibleSpace (TopCat.of W) := inferInstanceAs (ContractibleSpace W)
  have hsing_fr : ∀ q : ℕ, finrank ℝ (SingH W q) = if q = 0 then 1 else 0 := fun q ↦ by
    have h := ModuleCat.finrank_singularHomology_of_contractibleSpace (ModuleCat.of ℝ ℝ)
      (TopCat.of W) q
    rw [ModuleCat.finrank_of_self] at h
    exact h
  refine ⟨fun k ↦ ?_,
    fun q ↦ ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of ℝ ℝ)
      (TopCat.of W) q, ?_, ?_⟩
  · cases k with
    | zero => exact finite_of_finrank_eq_succ hdR0
    | succ k => let _ := hdR_succ k; exact inferInstance
  · refine (Set.finite_singleton (0 : ℕ)).subset fun q hq ↦ ?_
    rw [Function.mem_support, hsing_fr q] at hq
    by_contra h0
    rw [mem_singleton_iff] at h0
    simp [h0] at hq
  · have hdR_chi : deRhamEulerChar (𝓡 m) W = 1 := by
      rw [deRhamEulerChar_def, Finset.sum_eq_single 0 (fun k _ hk ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        let _ := hdR_succ j
        simp [deRhamBetti_def, finrank_zero_of_subsingleton]) (by simp)]
      simp [deRhamBetti_def, hdR0]
    have hsing_chi : singEulerChar W = 1 := by
      unfold singEulerChar
      rw [finsum_eq_single _ 0 (fun q hq ↦ by simp [hsing_fr q, hq]), hsing_fr 0]
      simp
    rw [hdR_chi, hsing_chi]

/-- Mayer–Vietoris step for `GoodEuler`: if `A`, `V`, and `A ⊓ V` satisfy `GoodEuler`, then
so does `A ⊔ V`. -/
private theorem goodEuler_sup {A V : Opens M}
    (hA : GoodEuler (m := m) A) (hV : GoodEuler (m := m) V)
    (hAV : GoodEuler (m := m) (A ⊓ V)) : GoodEuler (m := m) (A ⊔ V) := by
  let _ : ∀ k, FiniteDimensional ℝ (deRhamCohomology (𝓡 m) A k) := hA.deRham_finite
  let _ : ∀ k, FiniteDimensional ℝ (deRhamCohomology (𝓡 m) V k) := hV.deRham_finite
  let _ : ∀ k, FiniteDimensional ℝ (deRhamCohomology (𝓡 m) (A ⊓ V : Opens M) k) := hAV.deRham_finite
  -- Part A: de Rham Mayer–Vietoris sequence.
  have hSE := mayerVietorisShortComplex_shortExact (I := 𝓡 m) A V
  let f1 := deRhamComplex.map (I := 𝓡 m) (I' := 𝓡 m)
    (Opens.inclusion (le_sup_left : A ≤ A ⊔ V)) (contMDiff_inclusion _)
  let f2 := deRhamComplex.map (I := 𝓡 m) (I' := 𝓡 m)
    (Opens.inclusion (le_sup_right : V ≤ A ⊔ V)) (contMDiff_inclusion _)
  let g1 := deRhamComplex.map (I := 𝓡 m) (I' := 𝓡 m)
    (Opens.inclusion (inf_le_left : A ⊓ V ≤ A)) (contMDiff_inclusion _)
  let g2 := -deRhamComplex.map (I := 𝓡 m) (I' := 𝓡 m)
    (Opens.inclusion (inf_le_right : A ⊓ V ≤ V)) (contMDiff_inclusion _)
  let HA (k : ℕ) : ModuleCat ℝ := (deRhamComplex (𝓡 m) A).homology k
  let HV (k : ℕ) : ModuleCat ℝ := (deRhamComplex (𝓡 m) V).homology k
  let fM (k : ℕ) : deRhamCohomology (𝓡 m) (A ⊔ V : Opens M) k →ₗ[ℝ]
      (HA k ⊞ HV k : ModuleCat ℝ) :=
    (biprod.lift (HomologicalComplex.homologyMap f1 k)
      (HomologicalComplex.homologyMap f2 k)).hom
  let gM (k : ℕ) : (HA k ⊞ HV k : ModuleCat ℝ) →ₗ[ℝ]
      deRhamCohomology (𝓡 m) (A ⊓ V : Opens M) k :=
    (biprod.desc (HomologicalComplex.homologyMap g1 k)
      (HomologicalComplex.homologyMap g2 k)).hom
  let δM (k : ℕ) : deRhamCohomology (𝓡 m) (A ⊓ V : Opens M) k →ₗ[ℝ]
      deRhamCohomology (𝓡 m) (A ⊔ V : Opens M) (k + 1) :=
    (hSE.δ k (k + 1) rfl).hom
  have hfg : ∀ k, Function.Exact (fM k) (gM k) := fun k ↦
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hSE.biprod_homology_exact₂ k)
  have hgδ : ∀ k, Function.Exact (gM k) (δM k) := fun k ↦
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hSE.biprod_homology_exact₃ k (k + 1) rfl)
  have hδf : ∀ k, Function.Exact (δM k) (fM (k + 1)) := fun k ↦
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hSE.biprod_homology_exact₁ k (k + 1) rfl)
  have hf0_inj : Function.Injective (fM 0) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective (I := 𝓡 m) 0 c
    have h1 : deRhamCohomology.map (Opens.inclusion (le_sup_left : A ≤ A ⊔ V))
        (contMDiff_inclusion _) 0 (deRhamCohomology.mk (𝓡 m) 0 φ) = 0 := by
      have h := congrArg (biprod.fst (X := HA 0) (Y := HV 0)).hom hc
      have h' : (HomologicalComplex.homologyMap f1 0).hom (deRhamCohomology.mk (𝓡 m) 0 φ) = 0 := by
        simpa [fM, HA, HV, ← ModuleCat.comp_apply] using h
      simpa [f1, deRhamComplex.homologyMap_map] using h'
    have h2 : deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ A ⊔ V))
        (contMDiff_inclusion _) 0 (deRhamCohomology.mk (𝓡 m) 0 φ) = 0 := by
      have h := congrArg (biprod.snd (X := HA 0) (Y := HV 0)).hom hc
      have h' : (HomologicalComplex.homologyMap f2 0).hom (deRhamCohomology.mk (𝓡 m) 0 φ) = 0 := by
        simpa [fM, HA, HV, ← ModuleCat.comp_apply] using h
      simpa [f2, deRhamComplex.homologyMap_map] using h'
    rw [deRhamCohomology.map_mk, deRhamCohomology.mk_eq_zero_iff, exactForms_zero,
      Submodule.mem_bot, closedForms.coe_mpullback] at h1 h2
    have hφ0 : φ.1 = 0 := SmoothForm.injective_mayerVietoris (I := 𝓡 m) A V (by
      rw [map_zero, LinearMap.prod_apply]
      exact Prod.ext h1 h2)
    rw [deRhamCohomology.mk_eq_zero_iff, exactForms_zero, Submodule.mem_bot]
    exact hφ0
  have hB_fin : ∀ k, FiniteDimensional ℝ (HA k ⊞ HV k : ModuleCat ℝ) := fun k ↦
    Module.Finite.equiv (ModuleCat.biprodIsoProd (HA k) (HV k)).symm.toLinearEquiv
  have hX_fin : ∀ k, FiniteDimensional ℝ (deRhamCohomology (𝓡 m) (A ⊔ V : Opens M) k) := fun k ↦ by
    cases k with
    | zero =>
      let _ := hB_fin 0
      exact FiniteDimensional.of_injective (fM 0) hf0_inj
    | succ k =>
      let _ := hB_fin (k + 1)
      exact finiteDimensional_of_exact (hδf k)
  let _ := hB_fin
  let _ := hX_fin
  have hdR_add : deRhamEulerChar (𝓡 m) (A ⊔ V : Opens M) =
      deRhamEulerChar (𝓡 m) A + deRhamEulerChar (𝓡 m) V -
        deRhamEulerChar (𝓡 m) (A ⊓ V : Opens M) := by
    have hsum := sum_range_neg_one_pow_finrank_cohomology_of_exact hf0_inj hfg hgδ hδf m
    have hsub_top : Subsingleton (deRhamCohomology (𝓡 m) (A ⊔ V : Opens M) (m + 1)) :=
      subsingleton_deRhamCohomology_of_finrank_lt (𝓡 m) (A ⊔ V : Opens M)
        (by rw [finrank_euclideanSpace_fin]; omega)
    have hδm0 : finrank ℝ (LinearMap.range (δM m)) = 0 := by
      let _ := hsub_top
      exact finrank_zero_of_subsingleton
    rw [hδm0, Nat.cast_zero, mul_zero] at hsum
    have hB_fr : ∀ k, finrank ℝ (HA k ⊞ HV k : ModuleCat ℝ) =
        finrank ℝ (deRhamCohomology (𝓡 m) A k) + finrank ℝ (deRhamCohomology (𝓡 m) V k) :=
      fun k ↦ ModuleCat.finrank_biprod (HA k) (HV k)
    simp only [hB_fr, Nat.cast_add] at hsum
    have hexpand :
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
          ((finrank ℝ (deRhamCohomology (𝓡 m) (A ⊔ V : Opens M) i) : ℤ) -
            (finrank ℝ (deRhamCohomology (𝓡 m) A i) + finrank ℝ (deRhamCohomology (𝓡 m) V i)) +
            finrank ℝ (deRhamCohomology (𝓡 m) (A ⊓ V : Opens M) i)) =
        deRhamEulerChar (𝓡 m) (A ⊔ V : Opens M) - deRhamEulerChar (𝓡 m) A -
          deRhamEulerChar (𝓡 m) V + deRhamEulerChar (𝓡 m) (A ⊓ V : Opens M) := by
      simp only [deRhamEulerChar_def, finrank_euclideanSpace_fin, deRhamBetti_def]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  -- Part B: Singular homology Mayer–Vietoris on `X := ↥(A ⊔ V)`.
  let X : Type := ↥(A ⊔ V : Opens M)
  let U1 : Set X := {x | x.1 ∈ (A : Set M)}
  let U2 : Set X := {x | x.1 ∈ (V : Set M)}
  have hU1 : IsOpen U1 := A.isOpen.preimage continuous_subtype_val
  have hU2 : IsOpen U2 := V.isOpen.preimage continuous_subtype_val
  have hU12 : U1 ∪ U2 = Set.univ := by
    ext ⟨x, hx⟩
    simpa [U1, U2] using Opens.mem_sup.mp hx
  let e1 : ↥U1 ≃ₜ ↥A :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, Opens.mem_sup.mpr (Or.inl x.2)⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let e2 : ↥U2 ≃ₜ ↥V :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, Opens.mem_sup.mpr (Or.inr x.2)⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let e12 : ↥(U1 ∩ U2) ≃ₜ ↥(A ⊓ V : Opens M) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, Opens.mem_sup.mpr (Or.inl x.2.1)⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let _ : ∀ q, Module.Finite ℝ (SingH ↥U1 q) := fun q ↦ by
    let _ := hA.sing_finite q
    exact Module.Finite.equiv (singH_equiv_of_homeomorph e1 q).symm
  let _ : ∀ q, Module.Finite ℝ (SingH ↥U2 q) := fun q ↦ by
    let _ := hV.sing_finite q
    exact Module.Finite.equiv (singH_equiv_of_homeomorph e2 q).symm
  let _ : ∀ q, Module.Finite ℝ (SingH ↥(U1 ∩ U2) q) := fun q ↦ by
    let _ := hAV.sing_finite q
    exact Module.Finite.equiv (singH_equiv_of_homeomorph e12 q).symm
  let S1 (q : ℕ) : ModuleCat.{0} ℝ :=
    (TopCat.toSSet.obj (TopCat.of ↥U1)).homology (ModuleCat.of ℝ ℝ) q
  let S2 (q : ℕ) : ModuleCat.{0} ℝ :=
    (TopCat.toSSet.obj (TopCat.of ↥U2)).homology (ModuleCat.of ℝ ℝ) q
  let S12 (q : ℕ) : ModuleCat.{0} ℝ :=
    (TopCat.toSSet.obj (TopCat.of ↥(U1 ∩ U2))).homology (ModuleCat.of ℝ ℝ) q
  have hS1_fin : ∀ q, Module.Finite ℝ (S1 q) := fun q ↦
    inferInstanceAs (Module.Finite ℝ (SingH ↥U1 q))
  have hS2_fin : ∀ q, Module.Finite ℝ (S2 q) := fun q ↦
    inferInstanceAs (Module.Finite ℝ (SingH ↥U2 q))
  have hS12_fin : ∀ q, Module.Finite ℝ (S12 q) := fun q ↦
    inferInstanceAs (Module.Finite ℝ (SingH ↥(U1 ∩ U2) q))
  let _ := hS1_fin
  let _ := hS2_fin
  let _ := hS12_fin
  have hsing_X_fin : ∀ q, Module.Finite ℝ (SingH X q) := fun q ↦ by
    cases q with
    | zero =>
      have hsurj := (ModuleCat.epi_iff_surjective _).mp
        (TopCat.epi_mayerVietorisFromBiprod_zero (X := TopCat.of X) (U := U1) (V := U2)
          (ModuleCat.of ℝ ℝ) hU12)
      let _ : Module.Finite ℝ (S1 0 ⊞ S2 0 : ModuleCat ℝ) :=
        Module.Finite.equiv (ModuleCat.biprodIsoProd (S1 0) (S2 0)).symm.toLinearEquiv
      exact Module.Finite.of_surjective _ hsurj
    | succ q =>
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (TopCat.mayerVietoris_exact₃ (X := TopCat.of X) (ModuleCat.of ℝ ℝ) hU1 hU2 hU12 (q + 1) q)
      let _ : FiniteDimensional ℝ (S1 (q + 1) ⊞ S2 (q + 1) : ModuleCat ℝ) :=
        Module.Finite.equiv (ModuleCat.biprodIsoProd (S1 (q + 1)) (S2 (q + 1))).symm.toLinearEquiv
      exact finiteDimensional_of_exact hex
  let _ := hsing_X_fin
  have hsup_U1 : (Function.support fun q ↦ finrank ℝ (SingH ↥U1 q)).Finite := by
    have heq : (fun q ↦ finrank ℝ (SingH ↥U1 q)) = (fun q ↦ finrank ℝ (SingH ↥A q)) :=
      funext fun q ↦ (singH_equiv_of_homeomorph e1 q).finrank_eq
    rw [heq]
    exact hA.sing_support_finite
  have hsup_U2 : (Function.support fun q ↦ finrank ℝ (SingH ↥U2 q)).Finite := by
    have heq : (fun q ↦ finrank ℝ (SingH ↥U2 q)) = (fun q ↦ finrank ℝ (SingH ↥V q)) :=
      funext fun q ↦ (singH_equiv_of_homeomorph e2 q).finrank_eq
    rw [heq]
    exact hV.sing_support_finite
  have hsup_U12 : (Function.support fun q ↦ finrank ℝ (SingH ↥(U1 ∩ U2) q)).Finite := by
    have heq : (fun q ↦ finrank ℝ (SingH ↥(U1 ∩ U2) q)) =
        (fun q ↦ finrank ℝ (SingH ↥(A ⊓ V : Opens M) q)) :=
      funext fun q ↦ (singH_equiv_of_homeomorph e12 q).finrank_eq
    rw [heq]
    exact hAV.sing_support_finite
  have hsup_X : (Function.support fun q ↦ finrank ℝ (SingH X q)).Finite := by
    obtain ⟨N1, hN1⟩ := hsup_U1.bddAbove
    obtain ⟨N2, hN2⟩ := hsup_U2.bddAbove
    obtain ⟨N12, hN12⟩ := hsup_U12.bddAbove
    refine (Finset.range (max (max N1 N2) (N12 + 1) + 1)).finite_toSet.subset fun q hq ↦ ?_
    rw [Finset.coe_range, mem_Iio]
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have h0_1 : finrank ℝ (SingH ↥U1 (p + 1)) = 0 :=
      by_contra fun h ↦ (by omega : ¬p + 1 ≤ N1) (hN1 h)
    have h0_2 : finrank ℝ (SingH ↥U2 (p + 1)) = 0 :=
      by_contra fun h ↦ (by omega : ¬p + 1 ≤ N2) (hN2 h)
    have h0_12 : finrank ℝ (SingH ↥(U1 ∩ U2) p) = 0 :=
      by_contra fun h ↦ (by omega : ¬p ≤ N12) (hN12 h)
    have hsub1' : Subsingleton (SingH ↥U1 (p + 1)) := Module.finrank_zero_iff.mp h0_1
    have hsub2' : Subsingleton (SingH ↥U2 (p + 1)) := Module.finrank_zero_iff.mp h0_2
    have hsub12' : Subsingleton (SingH ↥(U1 ∩ U2) p) := Module.finrank_zero_iff.mp h0_12
    have hsub1 : Subsingleton (S1 (p + 1)) := hsub1'
    have hsub2 : Subsingleton (S2 (p + 1)) := hsub2'
    have hsub12 : Subsingleton (S12 p) := hsub12'
    have hsubB : Subsingleton (S1 (p + 1) ⊞ S2 (p + 1) : ModuleCat ℝ) := by
      let _ := hsub1; let _ := hsub2
      exact (ModuleCat.biprodIsoProd (S1 (p + 1)) (S2 (p + 1))).toLinearEquiv.toEquiv.subsingleton
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.mayerVietoris_exact₃ (X := TopCat.of X) (ModuleCat.of ℝ ℝ) hU1 hU2 hU12 (p + 1) p)
    let _ := hsubB
    let _ := hsub12
    have hsubX : Subsingleton (SingH X (p + 1)) := subsingleton_of_exact hex
    let _ := hsubX
    exact hq (finrank_zero_of_subsingleton)
  have hsing_mv := finsum_finrank_singularHomology_mayerVietoris
    (X := TopCat.of X) hU1 hU2 hU12 ℝ hsup_U12
  have hsing_add : singEulerChar X =
      singEulerChar A + singEulerChar V - singEulerChar (A ⊓ V : Opens M) := by
    have hfin_all : ((Function.support fun q ↦ finrank ℝ (SingH ↥(U1 ∩ U2) q)) ∪
        (Function.support fun q ↦ finrank ℝ (SingH ↥U1 q)) ∪
        (Function.support fun q ↦ finrank ℝ (SingH ↥U2 q)) ∪
        (Function.support fun q ↦ finrank ℝ (SingH X q))).Finite :=
      ((hsup_U12.union hsup_U1).union hsup_U2).union hsup_X
    let S := hfin_all.toFinset
    have hS12 : ∀ q ∉ S, finrank ℝ (SingH ↥(U1 ∩ U2) q) = 0 := fun q hq ↦
      by_contra fun h ↦ hq (hfin_all.mem_toFinset.mpr (Or.inl (Or.inl (Or.inl h))))
    have hS1 : ∀ q ∉ S, finrank ℝ (SingH ↥U1 q) = 0 := fun q hq ↦
      by_contra fun h ↦ hq (hfin_all.mem_toFinset.mpr (Or.inl (Or.inl (Or.inr h))))
    have hS2 : ∀ q ∉ S, finrank ℝ (SingH ↥U2 q) = 0 := fun q hq ↦
      by_contra fun h ↦ hq (hfin_all.mem_toFinset.mpr (Or.inl (Or.inr h)))
    have hSX : ∀ q ∉ S, finrank ℝ (SingH X q) = 0 := fun q hq ↦
      by_contra fun h ↦ hq (hfin_all.mem_toFinset.mpr (Or.inr h))
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun q hq ↦ by
      by_contra hqS; simp [hS12 q hqS, hS1 q hqS, hS2 q hqS, hSX q hqS] at hq)] at hsing_mv
    have heq12 : singEulerChar (A ⊓ V : Opens M) =
        ∑ q ∈ S, (-1 : ℤ) ^ q * (finrank ℝ (SingH ↥(U1 ∩ U2) q) : ℤ) := by
      rw [← singEulerChar_eq_of_homeomorph e12]
      unfold singEulerChar
      exact finsum_eq_sum_of_support_subset _ fun q hq ↦ by
        by_contra hqS; simp [hS12 q hqS] at hq
    have heq1 : singEulerChar A =
        ∑ q ∈ S, (-1 : ℤ) ^ q * (finrank ℝ (SingH ↥U1 q) : ℤ) := by
      rw [← singEulerChar_eq_of_homeomorph e1]
      unfold singEulerChar
      exact finsum_eq_sum_of_support_subset _ fun q hq ↦ by
        by_contra hqS; simp [hS1 q hqS] at hq
    have heq2 : singEulerChar V =
        ∑ q ∈ S, (-1 : ℤ) ^ q * (finrank ℝ (SingH ↥U2 q) : ℤ) := by
      rw [← singEulerChar_eq_of_homeomorph e2]
      unfold singEulerChar
      exact finsum_eq_sum_of_support_subset _ fun q hq ↦ by
        by_contra hqS; simp [hS2 q hqS] at hq
    have heqX : singEulerChar X =
        ∑ q ∈ S, (-1 : ℤ) ^ q * (finrank ℝ (SingH X q) : ℤ) := by
      unfold singEulerChar
      exact finsum_eq_sum_of_support_subset _ fun q hq ↦ by
        by_contra hqS; simp [hSX q hqS] at hq
    have hsplit : ∑ q ∈ S, (-1 : ℤ) ^ q *
          ((finrank ℝ (SingH ↥(U1 ∩ U2) q) : ℤ) -
            (finrank ℝ (SingH ↥U1 q) + finrank ℝ (SingH ↥U2 q) : ℕ) +
            finrank ℝ (SingH X q)) =
        singEulerChar (A ⊓ V : Opens M) - singEulerChar A - singEulerChar V + singEulerChar X := by
      rw [heq12, heq1, heq2, heqX, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      push_cast
      ring
    change ∑ q ∈ S, (-1 : ℤ) ^ q *
          ((finrank ℝ (SingH ↥(U1 ∩ U2) q) : ℤ) -
            (finrank ℝ (SingH ↥U1 q) + finrank ℝ (SingH ↥U2 q) : ℕ) +
            finrank ℝ (SingH X q)) = 0 at hsing_mv
    linarith
  refine ⟨hX_fin, hsing_X_fin, hsup_X, ?_⟩
  rw [hdR_add, hsing_add, hA.euler_eq, hV.euler_eq, hAV.euler_eq]

/-- Induction on the size of a good cover: the union of any finite family of open sets whose
nonempty finite intersections are empty or smoothly contractible satisfies `GoodEuler`. -/
private theorem goodEuler_sup_goodCover :
    ∀ (N : ℕ) (U : Fin N → Opens M),
      (∀ (S : Finset (Fin N)) (hS : S.Nonempty),
        IsEmpty (S.inf' hS U : Opens M) ∨ IsSmoothlyContractible (I := 𝓡 m) (S.inf' hS U)) →
      GoodEuler (m := m) (Finset.univ.sup U)
  | 0, U, _ => by
    have hemp : Finset.univ.sup U = ⊥ := by simp
    rw [hemp]
    let _ : IsEmpty (⊥ : Opens M) := ⟨fun x ↦ x.2⟩
    exact goodEuler_of_isEmpty
  | N + 1, U, hgood => by
    let U' : Fin N → Opens M := fun i ↦ U i.castSucc
    let V : Opens M := U (Fin.last N)
    have hsup_eq : Finset.univ.sup U = Finset.univ.sup U' ⊔ V := by
      ext x
      simp only [SetLike.mem_coe, mem_opens_finset_sup, Opens.mem_sup, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.lastCases (fun hi ↦ Or.inr hi) (fun j hi ↦ Or.inl ⟨j, hi⟩) i
      · rintro (⟨j, hj⟩ | hV)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last N, hV⟩
    have hinf_eq : Finset.univ.sup U' ⊓ V = Finset.univ.sup (fun i : Fin N ↦ U' i ⊓ V) := by
      ext x
      simp only [SetLike.mem_coe, Opens.mem_inf, mem_opens_finset_sup, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨i, hi⟩, hxV⟩ ↦ ⟨i, hi, hxV⟩, fun ⟨i, hi, hxV⟩ ↦ ⟨⟨i, hi⟩, hxV⟩⟩
    have hgood_U' : ∀ (S : Finset (Fin N)) (hS : S.Nonempty),
        IsEmpty (S.inf' hS U' : Opens M) ∨ IsSmoothlyContractible (I := 𝓡 m) (S.inf' hS U') := by
      intro S hS
      have hS' : (S.image Fin.castSucc).Nonempty := hS.image _
      have heq : S.inf' hS U' = (S.image Fin.castSucc).inf' hS' U := by
        ext x
        simp only [SetLike.mem_coe, mem_opens_finset_inf', Finset.mem_image, U']
        exact ⟨fun h i ⟨j, hj, hij⟩ ↦ hij ▸ h j hj, fun h j hj ↦ h j.castSucc ⟨j, hj, rfl⟩⟩
      rw [heq]
      exact hgood _ hS'
    have hgood_inf : ∀ (S : Finset (Fin N)) (hS : S.Nonempty),
        IsEmpty (S.inf' hS (fun i ↦ U' i ⊓ V) : Opens M) ∨
        IsSmoothlyContractible (I := 𝓡 m) (S.inf' hS (fun i ↦ U' i ⊓ V)) := by
      intro S hS
      let T : Finset (Fin (N + 1)) := insert (Fin.last N) (S.image Fin.castSucc)
      have hT : T.Nonempty := Finset.insert_nonempty _ _
      have heq : S.inf' hS (fun i ↦ U' i ⊓ V) = T.inf' hT U := by
        ext x
        simp only [SetLike.mem_coe, mem_opens_finset_inf', Opens.mem_inf, T, Finset.mem_insert,
          Finset.mem_image, U', V]
        constructor
        · rintro h i (rfl | ⟨j, hj, rfl⟩)
          · obtain ⟨j₀, hj₀⟩ := hS
            exact (h j₀ hj₀).2
          · exact (h j hj).1
        · intro h j hj
          exact ⟨h j.castSucc (Or.inr ⟨j, hj, rfl⟩), h (Fin.last N) (Or.inl rfl)⟩
      rw [heq]
      exact hgood T hT
    have hgood_V : GoodEuler (m := m) V := by
      have hV_eq :
          V = ({Fin.last N} : Finset (Fin (N + 1))).inf' (Finset.singleton_nonempty _) U := by
        simp [V]
      rw [hV_eq]
      rcases hgood {Fin.last N} (Finset.singleton_nonempty _) with hE | hC
      · let _ := hE; exact goodEuler_of_isEmpty
      · exact goodEuler_of_isSmoothlyContractible hC
    rw [hsup_eq]
    refine goodEuler_sup (goodEuler_sup_goodCover N U' hgood_U') hgood_V ?_
    rw [hinf_eq]
    exact goodEuler_sup_goodCover N (fun i ↦ U' i ⊓ V) hgood_inf

/-- **De Rham–Morse Euler characteristic theorem**: on a compact smooth Riemannian manifold `M`
modelled on `𝓡 m`, the de Rham Euler characteristic equals the signed count of critical points
of any Morse function `f : M → ℝ`. -/
theorem deRhamEulerChar_eq_sum_morseIndex
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 m) x)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : M ↦ TangentSpace (𝓡 m) x)]
    {f : M → ℝ} (hf : IsMorse (𝓡 m) f) :
    deRhamEulerChar (𝓡 m) M =
      ∑ p ∈ hf.finite_criticalPoints.toFinset, (-1 : ℤ) ^ (manifoldMorseIndex (𝓡 m) f p) := by
  obtain ⟨N, U, hU_top, hU_good⟩ := exists_finite_goodCover (I := 𝓡 m) (M := M)
  have htop : GoodEuler (m := m) (⊤ : Opens M) := by
    rw [← hU_top]
    exact goodEuler_sup_goodCover N U hU_good
  let Φ : (⊤ : Opens M) ≃ₘ⟮𝓡 m, 𝓡 m⟯ M := Diffeomorph.ofTop (⊤ : Opens M) rfl
  have hdR_eq : deRhamEulerChar (𝓡 m) (⊤ : Opens M) = deRhamEulerChar (𝓡 m) M :=
    deRhamEulerChar_eq_of_diffeomorph (𝓡 m) (⊤ : Opens M) Φ
  have hsing_eq : singEulerChar (⊤ : Opens M) = singEulerChar M :=
    singEulerChar_eq_of_homeomorph Φ.toHomeomorph
  have hmorse := hf.finsum_neg_one_pow_mul_finrank_singularHomology (ModuleCat.of ℝ ℝ)
  rw [ModuleCat.finrank_of_self, Nat.cast_one, one_mul,
    sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum hf.finite_criticalPoints le_rfl] at hmorse
  rw [← hdR_eq, htop.euler_eq, hsing_eq]
  exact hmorse

end GoodCoverComparison

end TauCeti
