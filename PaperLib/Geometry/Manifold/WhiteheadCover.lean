/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Curve.Speed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Flow.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Whitehead Strongly Geodesically Convex Finite Open Covers

Smooth contractibility of open subsets of manifolds and Whitehead's theorem on the existence of
strongly geodesically convex balls and finite geodesically convex good covers on compact smooth
Riemannian manifolds.

1. **Smooth contractibility (`WhiteheadCover.IsSmoothlyContractible`)**: an open subset
   `U : TopologicalSpace.Opens M` is smoothly contractible when there exist `p₀ : U` and a
   `C^∞` homotopy `Φ : U × Set.Icc (0 : ℝ) 1 → U` from the constant map `p₀` at `0` to the
   identity at `1`. Every smoothly contractible open subset is nonempty and topologically
   contractible (`WhiteheadCover.IsSmoothlyContractible.contractibleSpace`), and every nonempty
   open convex subset of a real normed space is smoothly contractible
   (`WhiteheadCover.isSmoothlyContractible_of_convex`).
2. **Whitehead strongly geodesically convex balls
   (`WhiteheadCover.exists_stronglyConvex_normalBall`)**: inside a uniform normal radius
   `R₀ > 0`, every point `p` admits `ε ∈ (0, R₀]` such that `B = exp_p '' ball 0 ε` lies in
   the normal ball of radius `R₀` around every `q ∈ B` and is closed under radial geodesic
   segments joining any two of its points.
3. **Finite Whitehead good covers (`WhiteheadCover.exists_finite_whiteheadCover`)**: every compact
   boundaryless Hausdorff smooth Riemannian manifold admits a finite open cover `U : Fin N →
   TopologicalSpace.Opens M` whose nonempty finite intersections are either empty or smoothly
   contractible.

## Main declarations

* `WhiteheadCover.IsSmoothlyContractible`, `WhiteheadCover.isSmoothlyContractible_def`,
  `WhiteheadCover.IsSmoothlyContractible.nonempty`,
  `WhiteheadCover.IsSmoothlyContractible.contractibleSpace`,
  `WhiteheadCover.not_isSmoothlyContractible_bot`,
  `WhiteheadCover.isSmoothlyContractible_of_convex`,
  `WhiteheadCover.isSmoothlyContractible_top_normedSpace`.
* `WhiteheadCover.exists_stronglyConvex_normalBall`.
* `WhiteheadCover.exists_finite_whiteheadCover`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace WhiteheadCover

open TauCeti.Manifold

/-! ### 1. Smooth Contractibility of Open Subsets -/

section SmoothlyContractible

/-- An open subset `U : TopologicalSpace.Opens M` is **smoothly contractible** with respect to
model `I` if there exist a basepoint `p₀ : U` and a smooth homotopy
`Φ : U × Set.Icc (0 : ℝ) 1 → U` satisfying `Φ (x, 0) = p₀` and `Φ (x, 1) = x` for all
`x : U`. -/
def IsSmoothlyContractible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (U : Opens M) : Prop :=
  ∃ (p₀ : U) (Φ : U × Icc (0 : ℝ) 1 → U),
    ContMDiff (I.prod (𝓡∂ 1)) I ∞ Φ ∧ (∀ x, Φ (x, 0) = p₀) ∧ (∀ x, Φ (x, 1) = x)

/-- Definitional characterization of `WhiteheadCover.IsSmoothlyContractible`. -/
theorem isSmoothlyContractible_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (U : Opens M) :
    IsSmoothlyContractible I U ↔
      ∃ (p₀ : U) (Φ : U × Icc (0 : ℝ) 1 → U),
        ContMDiff (I.prod (𝓡∂ 1)) I ∞ Φ ∧ (∀ x, Φ (x, 0) = p₀) ∧ (∀ x, Φ (x, 1) = x) :=
  Iff.rfl

/-- Every smoothly contractible open subset is nonempty. -/
theorem IsSmoothlyContractible.nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {U : Opens M} (hU : IsSmoothlyContractible I U) : Nonempty U :=
  let ⟨p₀, _⟩ := hU
  ⟨p₀⟩

/-- The empty open subset `(⊥ : Opens M)` is not smoothly contractible. -/
theorem not_isSmoothlyContractible_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] :
    ¬ IsSmoothlyContractible I (⊥ : Opens M) :=
  fun ⟨p₀, _⟩ ↦ p₀.2

/-- Every smoothly contractible open subset of a charted space is topologically contractible. -/
theorem IsSmoothlyContractible.contractibleSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {U : Opens M} (hU : IsSmoothlyContractible I U) : ContractibleSpace U := by
  obtain ⟨p₀, Φ, hΦ, h0, h1⟩ := hU
  let Htop : ContinuousMap.Homotopy (ContinuousMap.id U) (ContinuousMap.const U p₀) :=
    { toFun := fun z ↦
        Φ (z.2, ⟨1 - z.1.1, sub_nonneg.mpr z.1.2.2, by linarith [z.1.2.1]⟩)
      continuous_toFun := by
        have hc : Continuous (fun z : unitInterval × U ↦
            (z.2, (⟨1 - z.1.1, sub_nonneg.mpr z.1.2.2,
              by linarith [z.1.2.1]⟩ : Icc (0 : ℝ) 1))) :=
          continuous_snd.prodMk
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
        exact hΦ.continuous.comp hc
      map_zero_left := fun x ↦ by
        have hsub : (⟨1 - (0 : ℝ), by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) = 1 :=
          Subtype.ext (by norm_num)
        simpa [hsub] using h1 x
      map_one_left := fun x ↦ by
        have hsub : (⟨1 - (1 : ℝ), by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) = 0 :=
          Subtype.ext (by norm_num)
        simpa [hsub] using h0 x }
  exact (contractible_iff_id_nullhomotopic U).mpr ⟨p₀, ⟨Htop⟩⟩

/-- Every nonempty open convex subset of a real normed space is smoothly contractible. -/
theorem isSmoothlyContractible_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} (hconv : Convex ℝ (U : Set E)) (hne : (U : Set E).Nonempty) :
    IsSmoothlyContractible 𝓘(ℝ, E) U := by
  obtain ⟨p₀, hp₀⟩ := hne
  have hmem : ∀ (x : U) (t : Icc (0 : ℝ) 1),
      t.1 • x.1 + (1 - t.1) • p₀ ∈ (U : Set E) := fun x t ↦
    hconv x.2 hp₀ t.2.1 (sub_nonneg.mpr t.2.2) (by ring)
  let Φ : U × Icc (0 : ℝ) 1 → U := fun z ↦
    ⟨z.2.1 • z.1.1 + (1 - z.2.1) • p₀, hmem z.1 z.2⟩
  have hΦ : ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ Φ := by
    refine (ContMDiff.subtypeVal_comp_iff U Φ).mp ?_
    have hx : ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞
        (fun z : U × Icc (0 : ℝ) 1 ↦ (z.1 : E)) :=
      contMDiff_subtype_val.comp contMDiff_fst
    have ht : ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun z : U × Icc (0 : ℝ) 1 ↦ (z.2 : ℝ)) :=
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := (1 : ℝ))).comp contMDiff_snd
    exact (ht.smul hx).add ((contMDiff_const.sub ht).smul contMDiff_const)
  refine ⟨⟨p₀, hp₀⟩, Φ, hΦ, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
  · change (0 : ℝ) • x.1 + (1 - (0 : ℝ)) • p₀ = p₀
    simp
  · change (1 : ℝ) • x.1 + (1 - (1 : ℝ)) • p₀ = x.1
    simp

/-- Every real normed space is smoothly contractible as `(⊤ : TopologicalSpace.Opens E)`. -/
theorem isSmoothlyContractible_top_normedSpace
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSmoothlyContractible 𝓘(ℝ, E) (⊤ : Opens E) :=
  isSmoothlyContractible_of_convex convex_univ ⟨0, Set.mem_univ 0⟩

end SmoothlyContractible

/-! ### 2. Geodesic Second Derivative and Whitehead Strongly Convex Balls -/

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
  have hvel_sec :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t :=
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ) hγ2 hs ht
  have hmetric := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    ).hasDerivAt_inner_alongCurve hγt_diff hgrad_sec hvel_sec
  have hpull :
      alongCurve (leviCivitaConnection I M) γ (fun r ↦ mgradient I f (γ r)) t =
        leviCivitaConnection I M (mgradient I f) (γ t) (curveVelocity I γ t) :=
    alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I f)
      (hasMFDerivAt_curveVelocity hγt_diff) (hgrad_diff.mdifferentiableAt one_ne_zero)
  have hacc_t : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
    rw [← acceleration_def]
    exact hacc t ht
  rw [hpull, hacc_t, inner_zero_right, add_zero, ← hessian_def] at hmetric
  exact hmetric.congr_of_eventuallyEq (Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦
    (hfirst r hr).deriv)

/-- The Hessian of `q ↦ ‖log_p q‖²` is positive semidefinite on a neighborhood of `p`. -/
private theorem exists_open_nhds_hessian_norm_sq_riemannianLog_nonneg {p : M} {R : ℝ}
    (hN : IsNormalDomain I M p (Metric.ball 0 R)) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ riemannianExp I M p '' Metric.ball 0 R ∧
      ∀ q ∈ V, ∀ v : TangentSpace I q,
        0 ≤ hessian I (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 R) x‖ ^ 2) q v v := by
  let Np := riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R
  let fp : M → ℝ := fun x ↦ ‖riemannianLog I M p (Metric.ball 0 R) x‖ ^ 2
  have hfp_smooth : ContMDiffOn I 𝓘(ℝ) ∞ fp Np := fun x hx ↦
    ((contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp x
      (hN.contMDiffOn_riemannianLog.contMDiffAt (hN.isOpen_image.mem_nhds hx))).contMDiffWithinAt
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
        have htr : q ∈ tr.baseSet :=
          FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q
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
  have hopen_pos :
      IsOpen (((Np ∩ e.baseSet) ×ˢ (Set.univ : Set E)) ∩ Hfun ⁻¹' Ioi 0) :=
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
  have hbilin :
      hessian I fp q (‖u‖ • e.symmL ℝ q u0) (‖u‖ • e.symmL ℝ q u0) =
        ‖u‖ ^ 2 * Hfun (q, u0) := by
    simp only [hessian_def, Hfun, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hv_eq, hbilin]
  exact mul_nonneg (sq_nonneg _) hpos.le

/-- **Whitehead strongly geodesically convex ball** at `p` inside a uniform normal radius
`R₀ > 0`: there exists `ε ∈ (0, R₀]` such that `B := exp_p '' ball 0 ε` is contained in
`exp_q '' ball 0 R₀` for every `q ∈ B` and is geodesically convex along radial geodesics in
`ball 0 R₀`. -/
theorem exists_stronglyConvex_normalBall {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hnorm : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 R₀)) (p : M) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R₀ ∧
      let B := riemannianExp I M p '' Metric.ball 0 ε
      (∀ q ∈ B, B ⊆ riemannianExp I M q '' Metric.ball 0 R₀) ∧
      (∀ q ∈ B, ∀ x ∈ B, ∀ t ∈ Icc (0 : ℝ) 1,
        riemannianExp I M q (t • riemannianLog I M q (Metric.ball 0 R₀) x) ∈ B) := by
  obtain ⟨Vp, hVp_open, hpVp, hVp_sub, hVp_hess⟩ :=
    exists_open_nhds_hessian_norm_sq_riemannianLog_nonneg (hnorm p)
  let z0 : TangentBundle I M := zeroSection E (TangentSpace I) p
  have hsub0 : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M z0.proj z0.2 := by
    change Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p (0 : TangentSpace I p)
    rw [geodesicInterval_zero]
    exact subset_univ _
  obtain ⟨U1, V1, hU1_open, hV1_open, hz0U1, hIccV1, _, hgeo_smooth⟩ :=
    z0.exists_contMDiffOn_maximalGeodesic_of_isCompact isCompact_Icc hsub0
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
      (isOpen_iff_mem_nhds.mpr
        fun _ (hz : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F _) ↦ hz.eventually)).inter
      (isOpen_lt hnorm_cont continuous_const)
  have hz0S : z0 ∈ S := ⟨⟨hz0U2 (mem_singleton z0), hloc⟩, by
    change ‖(0 : TangentSpace I p)‖ < R₀
    rw [norm_zero]
    exact hR₀⟩
  have hFS_nhds : F '' S ∈ 𝓝 (p, p) := by
    have hlocS : IsLocalDiffeomorphOn I.tangent (I.prod I) ∞ F S := fun z ↦ z.2.1.2
    have hFz0 : F z0 = (p, p) := by simp [F, z0, zeroSection]
    exact (hlocS.isLocalHomeomorphOn.isOpen_image hS_open).mem_nhds ⟨z0, hz0S, hFz0⟩
  obtain ⟨W1, hW1, W2, hW2, hWprod⟩ := mem_nhds_prod_iff.mp hFS_nhds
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
    let γ : ℝ → M := maximalGeodesic I M q v
    let s : Set ℝ := geodesicInterval I M q v ∩ γ ⁻¹' Vp
    let fp : M → ℝ := fun y ↦ ‖riemannianLog I M p (Metric.ball 0 R₀) y‖ ^ 2
    have hfp2 : ContMDiffOn I 𝓘(ℝ) 2 fp Vp := fun y hy ↦
      (((contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp y
        ((hnorm p).contMDiffOn_riemannianLog.contMDiffAt
          ((hnorm p).isOpen_image.mem_nhds (hVp_sub hy)))).of_le
            (by simp)).contMDiffWithinAt
    have hγs : IsGeodesicCurveOn I γ s :=
      (isGeodesicCurveOnFrom_maximalGeodesic (I := I) q v).isGeodesicCurveOn.mono
        hs_open.uniqueDiffOn inter_subset_left
    have hd2 : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fp ∘ γ) (mvfderiv I fp (γ r) (curveVelocity I γ r)) r ∧
        HasDerivAt (deriv (fp ∘ γ))
          (hessian I fp (γ r) (curveVelocity I γ r) (curveVelocity I γ r)) r :=
      fun r hr ↦ hasDerivAt_deriv_comp_geodesic hVp_open hfp2 hs_open hγs
        (hIcc_s hr) (fun _ hu ↦ hu.2)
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
      have hlin :
          (1 - t) * (fp ∘ γ) 0 + t * (fp ∘ γ) 1 < (1 - t) * ε ^ 2 + t * ε ^ 2 := by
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

end WhiteheadConvex

/-! ### 3. Finite Whitehead Good Covers -/

section FiniteCover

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

/-- **Whitehead good cover theorem**: every compact boundaryless Hausdorff smooth Riemannian
manifold `M` admits a finite open cover `U : Fin N → TopologicalSpace.Opens M` such that every
nonempty finite intersection is either empty or smoothly contractible. -/
theorem exists_finite_whiteheadCover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ∃ (N : ℕ) (U : Fin N → Opens M),
      Finset.univ.sup U = ⊤ ∧
      ∀ (S : Finset (Fin N)) (hS : S.Nonempty),
        IsEmpty (S.inf' hS U : Opens M) ∨ IsSmoothlyContractible I (S.inf' hS U) := by
  obtain ⟨R₀, hR₀, U_univ, -, hU_univ, hnorm_univ⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball
      (I := I) (E := E) (M := M)
  have hnorm : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 R₀) :=
    fun q ↦ hnorm_univ q (hU_univ (mem_univ q))
  choose! ε hε_pos hε_le hB_sub hB_conv using
    exists_stronglyConvex_normalBall (I := I) (M := M) hR₀ hnorm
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
        exact (mem_opens_finset_inf' hS).mpr hmem_all
      let Φ : W × Icc (0 : ℝ) 1 → W := fun z ↦
        ⟨riemannianExp I M p₀.1 (z.2.1 • riemannianLog I M p₀.1 (Metric.ball 0 R₀) z.1.1),
          hmem_W z.1 z.2⟩
      have hΦ_smooth : ContMDiff (I.prod (𝓡∂ 1)) I ∞ Φ := by
        refine (ContMDiff.subtypeVal_comp_iff W Φ).mp ?_
        have hlog : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, TangentSpace I p₀.1) ∞
            (fun z : W × Icc (0 : ℝ) 1 ↦
              riemannianLog I M p₀.1 (Metric.ball 0 R₀) z.1.1) := by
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
      refine ⟨p₀, Φ, hΦ_smooth, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
      · change riemannianExp I M p₀.1 ((0 : ℝ) • _) = p₀.1
        rw [zero_smul, riemannianExp_zero]
      · change riemannianExp I M p₀.1 ((1 : ℝ) • _) = x.1
        rw [one_smul, riemannianExp_riemannianLog (hW_sub_N x.2)]

end FiniteCover

end WhiteheadCover
