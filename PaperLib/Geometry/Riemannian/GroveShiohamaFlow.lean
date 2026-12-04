/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import PaperLib.Geometry.Riemannian.HessianComparison
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Flow.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Betweenness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Obtuse Vector Field and Hitting-Time Flow (Grove–Shiohama Flow)

Construction (under standard Lean axioms) of the smooth vector field `Y` and hitting-time maps `τ_p,
τ_q` between
normal collars around two distinct points `p ≠ q` whose minimizing geodesics meet at an obtuse
angle at every `x ∉ {p, q}`. See `PaperLib.Geometry.Riemannian.GroveShiohamaFlow.Gluing` for
the twisted-sphere gluing to `Sⁿ` and round-sphere witnesses.

## Main declarations

* `TauCeti.Manifold.exists_obtuse_vectorField`: global `C^∞` vector field `Y` matching `∇ d_p` and
  `-∇ d_q` on radial collars and making a strictly negative inner product with minimizing geodesics
  to `p` on the intermediate annulus.
* `TauCeti.Manifold.exists_finrank_pos_of_ne`: positive ambient dimension from `p ≠ q`.
* `TauCeti.Manifold.exists_hitting_times`: continuous hitting times `τ_p ≤ 0 ≤ τ_q` between the
  `r₀`-spheres around `p` and `q`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Real RealInnerProductSpace Topology

namespace TauCeti.Manifold


/-! ### 1. Elementary Analysis, Geodesic Segments, and Compactness of Minimizers -/

section Helpers

/-- Elementary left-local monotonicity criterion on a compact interval `[a, b]`: a continuous
function that is locally non-increasing to the left of every `t₀ ∈ (a, b]` satisfies `f a ≤ f b`. -/
private theorem monotone_left_of_locally_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hloc : ∀ t₀ ∈ Ioc a b, ∃ δ > 0, ∀ t ∈ Ioo (t₀ - δ) t₀, f t ≤ f t₀) :
    f a ≤ f b := by
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := {t ∈ Icc a b | f t ≤ f b}
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, le_rfl⟩
  have hS_ne : S.Nonempty := ⟨b, hbS⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_gt : a < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 ?_
    intro h_eq
    have hfa : f a ≤ f b := h_eq ▸ ht₀_mem.2
    linarith
  obtain ⟨δ, hδ, hle⟩ := hloc t₀ ⟨ht₀_gt, ht₀_mem.1.2⟩
  set t₁ : ℝ := max a (t₀ - δ / 2)
  have ht₁_lt : t₁ < t₀ := max_lt ht₀_gt (by linarith)
  have ht₁_mem : t₁ ∈ Ioo (t₀ - δ) t₀ := ⟨by linarith [le_max_right a (t₀ - δ / 2)], ht₁_lt⟩
  have ht₁_Icc : t₁ ∈ Icc a b := ⟨le_max_left _ _, ht₁_lt.le.trans ht₀_mem.1.2⟩
  have ht₁_S : t₁ ∈ S := ⟨ht₁_Icc, (hle t₁ ht₁_mem).trans ht₀_mem.2⟩
  exact absurd (csInf_le hS_bdd ht₁_S) (not_le.mpr ht₁_lt)

private theorem continuousOn_first_hit {M : Type*} [MetricSpace M] {f : M → ℝ}
    (hf : Continuous f) (Φ : Flow ℝ M) {r₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀) {K : Set M}
    (hmem : ∀ x ∈ K, ∃ t ≥ 0, f (Φ t x) ≤ r₀)
    (hcross : ∀ x ∈ K, ∀ δ ∈ Ioo 0 δ₀,
      f (Φ (sInf {t : ℝ | 0 ≤ t ∧ f (Φ t x) ≤ r₀} + δ) x) < r₀) :
    ContinuousOn (fun x ↦ sInf {t : ℝ | 0 ≤ t ∧ f (Φ t x) ≤ r₀}) K := by
  let τ : M → ℝ := fun x ↦ sInf {t : ℝ | 0 ≤ t ∧ f (Φ t x) ≤ r₀}
  rw [Metric.continuousOn_iff]
  intro x hx η hη
  let δ : ℝ := min (η / 2) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hη) (half_pos hδ₀)
  have hlt_top : f (Φ (τ x + δ) x) < r₀ :=
    hcross x hx δ ⟨hδ, (min_le_right _ _).trans_lt (half_lt_self hδ₀)⟩
  have hU₁ : {y : M | f (Φ (τ x + δ) y) < r₀} ∈ 𝓝 x :=
    (isOpen_lt (hf.comp (Φ.continuous continuous_const continuous_id)) continuous_const).mem_nhds
      hlt_top
  have hU₂ : {y : M | δ < τ x → ∀ t ∈ Icc 0 (τ x - δ), r₀ < f (Φ t y)} ∈ 𝓝 x := by
    by_cases hτ : δ < τ x
    · have hWo : IsOpen {z : M × ℝ | r₀ < f (Φ z.2 z.1)} :=
        isOpen_lt continuous_const (hf.comp (Φ.continuous continuous_snd continuous_fst))
      obtain ⟨U, V, hUo, -, hxU, hIV, hUV⟩ := generalized_tube_lemma
        (isCompact_singleton (x := x)) (isCompact_Icc (a := (0 : ℝ)) (b := τ x - δ)) hWo
        fun z ⟨hz1, hz2⟩ ↦ by
          change r₀ < f (Φ z.2 z.1); rw [mem_singleton_iff.mp hz1]
          by_contra hle
          have hle_τ : τ x ≤ z.2 := csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hz2.1, not_lt.mp hle⟩
          linarith [hz2.2]
      filter_upwards [hUo.mem_nhds (hxU (mem_singleton x))] with y hy _ t ht
      exact hUV (mk_mem_prod hy (hIV ht))
    · filter_upwards with _ h _; exact absurd h hτ
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  refine ⟨ρ, hρ, fun y hy hdist ↦ ?_⟩
  obtain ⟨hy1, hy2⟩ := hρ_sub hdist
  have hτy_nonneg : 0 ≤ τ y := by
    obtain ⟨t, ht0, hft⟩ := hmem y hy; exact le_csInf ⟨t, ht0, hft⟩ fun _ h ↦ h.1
  have hτy_le : τ y ≤ τ x + δ := by
    obtain ⟨t, ht0, hft⟩ := hmem x hx
    have hx0 : 0 ≤ τ x := le_csInf ⟨t, ht0, hft⟩ fun _ h ↦ h.1
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ (show 0 ≤ τ x + δ ∧ f (Φ (τ x + δ) y) ≤ r₀ from
      ⟨by linarith, hy1.le⟩)
  have hτy_ge : τ x - δ ≤ τ y := by
    by_cases hτ : δ < τ x
    · refine le_csInf (hmem y hy) fun t ⟨ht0, hft⟩ ↦ ?_
      by_contra hlt; exact absurd hft (hy2 hτ t ⟨ht0, (not_le.mp hlt).le⟩).not_ge
    · linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (η / 2) (δ₀ / 2)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
private theorem curveVelocityWithin_maximalGeodesic_Icc_zero (x : M) (u : TangentSpace I x)
    {L : ℝ} (hL : 0 < L) :
    curveVelocityWithin I (maximalGeodesic I M x u) (Icc 0 L) 0 = u := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) (M := M) x u
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (maximalGeodesic I M x u) 0 :=
    (hgeo.isGeodesicCurveOn.contMDiffOn.contMDiffAt Filter.univ_mem).mdifferentiableAt
      (by simp)
  have hwithin :
      curveVelocityWithin I (maximalGeodesic I M x u) (Icc 0 L) 0 =
        curveVelocityWithin I (maximalGeodesic I M x u) univ 0 :=
    curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hL 0 ⟨le_rfl, hL.le⟩)
      hmd.mdifferentiableWithinAt
  rw [hwithin]
  exact eq_of_heq hgeo.velocity_heq

private theorem isGeodesicCurveOn_maximalGeodesic_Icc (x : M) (u : TangentSpace I x)
    {L : ℝ} (hL : 0 < L) :
    IsGeodesicCurveOn I (maximalGeodesic I M x u) (Icc 0 L) ∧
      ∀ t ∈ Icc 0 L,
        ‖curveVelocityWithin I (maximalGeodesic I M x u) (Icc 0 L) t‖ = ‖u‖ := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) (M := M) x u
  refine ⟨hgeo.isGeodesicCurveOn.mono (uniqueDiffOn_Icc hL) (subset_univ _), fun t ht ↦ ?_⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (maximalGeodesic I M x u) t :=
    (hgeo.isGeodesicCurveOn.contMDiffOn.contMDiffAt Filter.univ_mem).mdifferentiableAt
      (by simp)
  have hwithin :
      curveVelocityWithin I (maximalGeodesic I M x u) (Icc 0 L) t =
        curveVelocityWithin I (maximalGeodesic I M x u) univ t :=
    curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hL t ht)
      hmd.mdifferentiableWithinAt
  rw [hwithin]
  have hdom : geodesicInterval I M x u = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace x, preimage_univ]
  have hnv := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (hdom ▸ mem_univ t)
  rwa [hdom] at hnv

private theorem exists_unit_maximalGeodesic_eq [IsRiemannianManifold I M] (x p : M) (hx : x ≠ p) :
    ∃ u : TangentSpace I x, ‖u‖ = 1 ∧ maximalGeodesic I M x u (dist x p) = p := by
  obtain ⟨v, hvp, hv⟩ := exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_eq_univ_of_compactSpace (I := I) x) p
  have hpos : 0 < dist x p := dist_pos.mpr hx
  refine ⟨(dist x p)⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hv, inv_mul_cancel₀ hpos.ne']
  · rw [← riemannianExp_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, hvp]

/-- Inside a normal ball `Metric.ball p r`, every unit-speed minimizing geodesic from `y ≠ p` to
`p` has initial velocity `-mgradient I (dist p) y`. -/
private theorem eq_neg_mgradient_dist_of_maximalGeodesic_eq [IsRiemannianManifold I M]
    {p y : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hy : y ∈ Metric.ball p r) (hy_ne : y ≠ p)
    {u : TangentSpace I y} (hu : ‖u‖ = 1) (hσ : maximalGeodesic I M y u (dist y p) = p) :
    u = -mgradient I (dist p) y := by
  let L : ℝ := dist y p
  have hL : 0 < L := dist_pos.mpr hy_ne
  let w : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) y
  have hy_img := mem_image_riemannianExp_ball_of_mem_ball hU hy
  have hw_mem : w ∈ Metric.ball (0 : TangentSpace I p) r := riemannianLog_mem hy_img
  have hw_norm : ‖w‖ = L := by simpa only [L, dist_comm] using norm_riemannianLog_eq_dist hU hy
  have hexp_w : riemannianExp I M p w = y := riemannianExp_riemannianLog hy_img
  let τ : ℝ → M := fun s ↦ maximalGeodesic I M y u (L * (1 - s))
  have hexp_Lu : riemannianExp I M y (L • u) = p := by rw [riemannianExp_smul, hσ]
  have hmin : ‖L • u‖ ≤ dist y (riemannianExp I M y (L • u)) := by
    rw [hexp_Lu, norm_smul, Real.norm_of_nonneg hL.le, hu, mul_one]
  have hseg_fwd := isGeodesicSegment_maximalGeodesic hmin
  have hτ : IsGeodesicSegment τ p (riemannianExp I M p w) := by
    rw [hexp_w]
    refine ⟨by simpa [τ, mul_one, ← riemannianExp_smul] using hσ,
      by simp [τ, maximalGeodesic_zero], fun s hs t ht ↦ ?_⟩
    have heq := hseg_fwd.dist_eq (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
      (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    rw [hexp_Lu] at heq
    have hsub : |(1 - s) - (1 - t)| = |s - t| := by
      rw [show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]
    rw [← riemannianExp_smul, ← riemannianExp_smul, smul_smul, smul_smul,
      mul_comm (1 - s) L, mul_comm (1 - t) L, riemannianExp_smul, riemannianExp_smul] at heq
    simpa only [τ, hsub, dist_comm p y] using heq
  let γ₂ : ℝ → M := fun s ↦ riemannianExp I M p ((s * L) • (L⁻¹ • w))
  have hτ_eq' : EqOn τ γ₂ (Icc 0 1) := fun s hs ↦ by
    have := hU.eqOn_riemannianExp_smul_of_isGeodesicSegment Subset.rfl hw_mem hτ hs
    dsimp only [γ₂]; rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
  have hgeo_y := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) (M := M) y u
  have hmd_y : MDifferentiableAt 𝓘(ℝ, ℝ) I (maximalGeodesic I M y u) 0 :=
    (hgeo_y.isGeodesicCurveOn.contMDiffOn.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have hmd_exp : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) :=
    contMDiffOn_univ.mp (by
      simpa only [expDomain_eq_univ_of_compactSpace] using
        contMDiffOn_riemannianExp (I := I) (M := M) p)
  have hmd_p : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ riemannianExp I M p (t • (L⁻¹ • w))) L :=
    (hmd_exp.comp (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const))).mdifferentiable
      (by simp) L
  have hmd_τ : MDifferentiableAt 𝓘(ℝ, ℝ) I τ 1 :=
    (by simpa only [sub_self, mul_zero] using hmd_y :
      MDifferentiableAt 𝓘(ℝ, ℝ) I (maximalGeodesic I M y u) (L * (1 - 1))).comp 1
      (((contDiff_const.mul (contDiff_const.sub contDiff_id)).differentiable
        one_ne_zero 1).mdifferentiableAt)
  have hmd_γ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ₂ 1 :=
    (hmd_exp.comp (contMDiff_iff_contDiff.mpr
      ((contDiff_id.mul contDiff_const).smul contDiff_const))).mdifferentiable (by simp) 1
  have huq := uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩
  have hvel_congr :
      (curveVelocityWithin I τ (Icc 0 1) 1 : E) = (curveVelocityWithin I γ₂ (Icc 0 1) 1 : E) := by
    rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
      mfderivWithin_congr hτ_eq' (hτ_eq' ⟨zero_le_one, le_rfl⟩)]; rfl
  have hvel_τ : curveVelocityWithin I τ (Icc 0 1) 1 = curveVelocity I τ 1 :=
    (curveVelocityWithin_subset (subset_univ _) huq hmd_τ.mdifferentiableWithinAt).trans
      (congrFun curveVelocityWithin_univ 1)
  have hvel_γ₂ : curveVelocityWithin I γ₂ (Icc 0 1) 1 = curveVelocity I γ₂ 1 :=
    (curveVelocityWithin_subset (subset_univ _) huq hmd_γ₂.mdifferentiableWithinAt).trans
      (congrFun curveVelocityWithin_univ 1)
  have hτ_comp : curveVelocity I τ 1 = (-L) • curveVelocity I (maximalGeodesic I M y u) 0 := by
    have hd : HasDerivAt (fun s : ℝ ↦ L * (1 - s)) (-L) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul L
    have hc := curveVelocity_comp hd
      (by simpa only [show L * (1 - (1 : ℝ)) = 0 by ring] using hmd_y)
    rwa [show L * (1 - (1 : ℝ)) = 0 by ring] at hc
  have hγ₂_comp :
      curveVelocity I γ₂ 1 =
        L • curveVelocity I (fun t : ℝ ↦ riemannianExp I M p (t • (L⁻¹ • w))) L := by
    have hd : HasDerivAt (fun s : ℝ ↦ s * L) L 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const L
    have hc := curveVelocity_comp hd (by simpa only [one_mul] using hmd_p)
    rwa [one_mul] at hc
  have hgrad :
      mgradient I (dist p) (riemannianExp I M p (L • (L⁻¹ • w))) =
        curveVelocity I (fun t : ℝ ↦ riemannianExp I M p (t • (L⁻¹ • w))) L :=
    mgradient_dist_eq_curveVelocity hU (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), hw_norm, inv_mul_cancel₀ hL.ne'])
      hL (by simpa only [L, dist_comm, Metric.mem_ball] using hy)
  have hexp_y : riemannianExp I M p (L • (L⁻¹ • w)) = y := by
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]; exact hexp_w
  have hu_base : curveVelocity I (maximalGeodesic I M y u) 0 = u := by
    rw [← curveVelocityWithin_univ]; exact eq_of_heq hgeo_y.velocity_heq
  have hmain : (-L) • (u : E) = L • (mgradient I (dist p) y : E) := by
    have heq : (curveVelocity I τ 1 : E) = (curveVelocity I γ₂ 1 : E) := by
      rw [← hvel_τ, ← hvel_γ₂, hvel_congr]
    rw [hτ_comp, hγ₂_comp, ← hgrad] at heq
    have hL1 : (((-L) • curveVelocity I (maximalGeodesic I M y u) 0 :
        TangentSpace I (maximalGeodesic I M y u 0)) : E) = (-L) • (u : E) :=
      congrArg (fun v : E ↦ (-L) • v) (congrArg (fun v : TangentSpace I y ↦ (v : E)) hu_base)
    have hL2 : ((L • mgradient I (dist p) (riemannianExp I M p (L • (L⁻¹ • w))) :
        TangentSpace I (riemannianExp I M p (L • (L⁻¹ • w)))) : E) =
        L • (mgradient I (dist p) y : E) :=
      congrArg (fun x ↦ L • (mgradient I (dist p) x : E)) hexp_y
    exact hL1.symm.trans ((congrArg (fun v : TangentSpace I (τ 1) ↦ (v : E)) heq).trans hL2)
  exact smul_right_injective (TangentSpace I y) hL.ne' (by
    dsimp only; rw [smul_neg, ← neg_smul]; exact neg_inj.mp (by simpa [neg_smul] using hmain))

private theorem isCompact_unitMinimizingDirections {K : Set M} (hK : IsCompact K) (p : M) :
    IsCompact {z : TangentBundle I M |
      z.proj ∈ K ∧ ‖z.2‖ = 1 ∧ maximalGeodesic I M z.proj z.2 (dist z.proj p) = p} := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hB : IsCompact {z : TangentBundle I M | z.proj ∈ K ∧ ‖z.2‖ ≤ 1} :=
    hK.norm_le_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) 1
  have hnorm_closed : IsClosed {z : TangentBundle I M | ‖z.2‖ = 1} :=
    isClosed_eq (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)) continuous_const
  have hgeod_cont :
      Continuous (fun z : TangentBundle I M ↦ maximalGeodesic I M z.proj z.2 (dist z.proj p)) := by
    have hdom : {q : TangentBundle I M × ℝ | q.2 ∈ geodesicInterval I M q.1.proj q.1.2} = univ := by
      ext q
      rw [mem_ofPred_eq, geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace]
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_univ _⟩
    have hcontOn := (contMDiffOn_maximalGeodesic (I := I) (M := M)).continuousOn
    rw [hdom, continuousOn_univ] at hcontOn
    exact hcontOn.comp (continuous_id.prodMk (continuous_dist.comp
      ((FiberBundle.continuous_proj E (fun x : M ↦ TangentSpace I x)).prodMk continuous_const)))
  have heq :
      {z : TangentBundle I M |
        z.proj ∈ K ∧ ‖z.2‖ = 1 ∧ maximalGeodesic I M z.proj z.2 (dist z.proj p) = p} =
      {z : TangentBundle I M | z.proj ∈ K ∧ ‖z.2‖ ≤ 1} ∩ ({z : TangentBundle I M | ‖z.2‖ = 1} ∩
        {z : TangentBundle I M | maximalGeodesic I M z.proj z.2 (dist z.proj p) = p}) := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2.le⟩, h2, h3⟩, fun ⟨⟨h1, _⟩, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [heq]
  exact hB.inter_right (hnorm_closed.inter (isClosed_eq hgeod_cont continuous_const))

end Helpers

/-! ### 2. Smooth Obtuse Vector Field Construction -/

section VectorField

private theorem inner_eq_of_base_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {x y : M} (h : y = x)
    {u₁ v₁ : TangentSpace I y} {u₂ v₂ : TangentSpace I x}
    (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) :
    inner ℝ u₁ v₁ = inner ℝ u₂ v₂ := by
  subst h
  cases hu
  cases hv
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem inner_neg_of_hangle {p q x : M}
    (hangle : ∀ x : M, x ≠ p → x ≠ q →
      ∀ (σ γ : ℝ → M),
        (σ 0 = x ∧ σ (dist x p) = p ∧ IsGeodesicCurveOn I σ (Icc 0 (dist x p)) ∧
          ∀ t ∈ Icc 0 (dist x p), ‖curveVelocityWithin I σ (Icc 0 (dist x p)) t‖ = 1) →
        (γ 0 = x ∧ γ (dist x q) = q ∧ IsGeodesicCurveOn I γ (Icc 0 (dist x q)) ∧
          ∀ t ∈ Icc 0 (dist x q), ‖curveVelocityWithin I γ (Icc 0 (dist x q)) t‖ = 1) →
        ⟪curveVelocityWithin I σ (Icc 0 (dist x p)) 0,
          curveVelocityWithin I γ (Icc 0 (dist x q)) 0⟫_ℝ < 0)
    (hxp : x ≠ p) (hxq : x ≠ q) {u v : TangentSpace I x}
    (hu : ‖u‖ = 1) (hσ : maximalGeodesic I M x u (dist x p) = p)
    (hv : ‖v‖ = 1) (hγ : maximalGeodesic I M x v (dist x q) = q) :
    inner ℝ u v < 0 := by
  have hLp : 0 < dist x p := dist_pos.mpr hxp
  have hLq : 0 < dist x q := dist_pos.mpr hxq
  obtain ⟨hσ_geod, hσ_norm⟩ := isGeodesicCurveOn_maximalGeodesic_Icc (I := I) x u hLp
  obtain ⟨hγ_geod, hγ_norm⟩ := isGeodesicCurveOn_maximalGeodesic_Icc (I := I) x v hLq
  have hres := hangle x hxp hxq (maximalGeodesic I M x u) (maximalGeodesic I M x v)
    ⟨maximalGeodesic_zero x u, hσ, hσ_geod, fun t ht ↦ (hσ_norm t ht).trans hu⟩
    ⟨maximalGeodesic_zero x v, hγ, hγ_geod, fun t ht ↦ (hγ_norm t ht).trans hv⟩
  have hin := inner_eq_of_base_eq (maximalGeodesic_zero x u)
    (heq_of_eq (curveVelocityWithin_maximalGeodesic_Icc_zero x u hLp))
    (heq_of_eq (curveVelocityWithin_maximalGeodesic_Icc_zero x v hLq))
  rwa [hin] at hres

private theorem exists_local_obtuse_field [IsRiemannianManifold I M] {p q x : M}
    (hangle : ∀ x : M, x ≠ p → x ≠ q →
      ∀ (σ γ : ℝ → M),
        (σ 0 = x ∧ σ (dist x p) = p ∧ IsGeodesicCurveOn I σ (Icc 0 (dist x p)) ∧
          ∀ t ∈ Icc 0 (dist x p), ‖curveVelocityWithin I σ (Icc 0 (dist x p)) t‖ = 1) →
        (γ 0 = x ∧ γ (dist x q) = q ∧ IsGeodesicCurveOn I γ (Icc 0 (dist x q)) ∧
          ∀ t ∈ Icc 0 (dist x q), ‖curveVelocityWithin I γ (Icc 0 (dist x q)) t‖ = 1) →
        ⟪curveVelocityWithin I σ (Icc 0 (dist x p)) 0,
          curveVelocityWithin I γ (Icc 0 (dist x q)) 0⟫_ℝ < 0)
    {r₂ : ℝ} (hp₂ : r₂ < dist p x) (hq₂ : r₂ < dist q x) (hxp : x ≠ p) (hxq : x ≠ q) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ {y | r₂ < dist p y ∧ r₂ < dist q y} ∧
      ∃ V : (y : M) → TangentSpace I y,
        ContMDiffOn I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) U ∧
        ∀ y ∈ U, ∀ u : TangentSpace I y, ‖u‖ = 1 → maximalGeodesic I M y u (dist y p) = p →
          inner ℝ u (V y) < 0 := by
  obtain ⟨r_x, _, hUx⟩ := exists_isNormalDomain_ball (I := I) (M := M) x
  obtain ⟨w_x, hw_norm, hw_geod⟩ := exists_unit_maximalGeodesic_eq (I := I) x q hxq
  let V := normalCoordinateField I M x (Metric.ball 0 r_x) w_x
  have hV_smooth := hUx.contMDiffOn_normalCoordinateField w_x
  let O' : Set M :=
    (riemannianExp I M x '' Metric.ball 0 r_x) ∩ {y | r₂ < dist p y ∧ r₂ < dist q y}
  have hO'_open : IsOpen O' :=
    hUx.isOpen_image.inter ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hO'_open x ⟨hUx.self_mem_image, hp₂, hq₂⟩
  let K_x : Set M := Metric.closedBall x (δ / 2)
  have hK_sub : K_x ⊆ O' := (Metric.closedBall_subset_ball (by linarith)).trans hδ_sub
  let S_x : Set (TangentBundle I M) :=
    {z | z.proj ∈ K_x ∧ ‖z.2‖ = 1 ∧ maximalGeodesic I M z.proj z.2 (dist z.proj p) = p}
  have hS_compact : IsCompact S_x :=
    isCompact_unitMinimizingDirections (I := I) (isCompact_closedBall x (δ / 2)) p
  let Z_x : Set (TangentBundle I M) := {z ∈ S_x | 0 ≤ inner ℝ z.2 (V z.proj)}
  have hinner_cont : ContinuousOn (fun z : TangentBundle I M ↦ inner ℝ z.2 (V z.proj))
      {z | z.proj ∈ O'} := by
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y)
    exact ContinuousOn.inner_bundle continuousOn_id
      ((hV_smooth.continuousOn.mono inter_subset_left).comp
        (FiberBundle.continuous_proj E (fun y : M ↦ TangentSpace I y)).continuousOn fun _ hz ↦ hz)
  have hZ_compact : IsCompact Z_x := by
    let _ : CompactSpace S_x := isCompact_iff_compactSpace.mp hS_compact
    have hsub_closed : IsClosed {z : S_x | 0 ≤ inner ℝ z.1.2 (V z.1.proj)} :=
      isClosed_Ici.preimage
        (hinner_cont.comp_continuous continuous_subtype_val fun z ↦ hK_sub z.2.1)
    have hZ_eq : Z_x = Subtype.val '' {z : S_x | 0 ≤ inner ℝ z.1.2 (V z.1.proj)} := by
      ext z
      simp only [Z_x, mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hZ_eq]; exact hsub_closed.isCompact.image continuous_subtype_val
  have hproj_closed : IsClosed (Bundle.TotalSpace.proj '' Z_x) :=
    (hZ_compact.image (FiberBundle.continuous_proj E (fun y : M ↦ TangentSpace I y))).isClosed
  have hx_not_mem : x ∉ Bundle.TotalSpace.proj '' Z_x := by
    rintro ⟨⟨x', v⟩, ⟨⟨_, hv_norm, hv_geod⟩, hv_ge⟩, hzx⟩
    dsimp only at hzx; subst hzx
    have hlt := inner_neg_of_hangle hangle hxp hxq hv_norm hv_geod hw_norm hw_geod
    dsimp only [V] at hv_ge; rw [hUx.normalCoordinateField_self w_x] at hv_ge; linarith
  refine ⟨Metric.ball x (δ / 2) \ (Bundle.TotalSpace.proj '' Z_x),
    Metric.isOpen_ball.sdiff hproj_closed, ⟨Metric.mem_ball_self (by linarith), hx_not_mem⟩,
    fun y hy ↦ (hK_sub (Metric.ball_subset_closedBall hy.1)).2, V,
    hV_smooth.mono fun y hy ↦ (hK_sub (Metric.ball_subset_closedBall hy.1)).1,
    fun y hy u hu hσ ↦ ?_⟩
  by_contra hge; push Not at hge
  exact hy.2 ⟨⟨y, u⟩, ⟨⟨Metric.ball_subset_closedBall hy.1, hu, hσ⟩, hge⟩, rfl⟩

/-- Given distinct points `p ≠ q` on a compact boundaryless Riemannian manifold whose
minimizing geodesics from every `x ∉ {p, q}` meet at an obtuse angle, constructs a global `C^∞`
vector field `Y` matching `mgradient I (dist p)` and `-mgradient I (dist q)` on normal collars
around `p` and `q` and having strictly negative inner product with minimizing initial velocities
toward `p` on the intermediate annulus. -/
theorem exists_obtuse_vectorField [IsRiemannianManifold I M] {p q : M}
    (hangle : ∀ x : M, x ≠ p → x ≠ q →
      ∀ (σ γ : ℝ → M),
        (σ 0 = x ∧ σ (dist x p) = p ∧ IsGeodesicCurveOn I σ (Icc 0 (dist x p)) ∧
          ∀ t ∈ Icc 0 (dist x p), ‖curveVelocityWithin I σ (Icc 0 (dist x p)) t‖ = 1) →
        (γ 0 = x ∧ γ (dist x q) = q ∧ IsGeodesicCurveOn I γ (Icc 0 (dist x q)) ∧
          ∀ t ∈ Icc 0 (dist x q), ‖curveVelocityWithin I γ (Icc 0 (dist x q)) t‖ = 1) →
        ⟪curveVelocityWithin I σ (Icc 0 (dist x p)) 0,
          curveVelocityWithin I γ (Icc 0 (dist x q)) 0⟫_ℝ < 0)
    {ε : ℝ} (hε : 0 < ε) (hdist_pq : 4 * ε < dist p q)
    (hUp : IsNormalDomain I M p (Metric.ball 0 (2 * ε)))
    (hUq : IsNormalDomain I M q (Metric.ball 0 (2 * ε))) :
    ∃ Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) ∧
      (∀ y, ε / 4 ≤ dist p y → dist p y ≤ 3 * ε / 8 → Y y = mgradient I (dist p) y) ∧
      (∀ y, ε / 4 ≤ dist q y → dist q y ≤ 3 * ε / 8 → Y y = -mgradient I (dist q) y) ∧
      (∀ y, ε / 4 ≤ dist p y → ε / 4 ≤ dist q y →
        ∀ u : TangentSpace I y, ‖u‖ = 1 → maximalGeodesic I M y u (dist y p) = p →
          inner ℝ u (Y y) < 0) := by
  let r₁ : ℝ := ε / 4; let r₂ : ℝ := 3 * ε / 8; let r₃ : ℝ := 2 * ε / 5; let r₄ : ℝ := ε / 2
  have hloc : ∀ x : M, ∃ U_x : Set M, IsOpen U_x ∧
      (x ∈ {y | r₃ ≤ dist p y ∧ r₃ ≤ dist q y} → x ∈ U_x) ∧
      U_x ⊆ {y | r₂ < dist p y ∧ r₂ < dist q y} ∧
      ∃ V_x : (y : M) → TangentSpace I y,
        ContMDiffOn I I.tangent ∞ (fun y ↦ (⟨y, V_x y⟩ : TangentBundle I M)) U_x ∧
        ∀ y ∈ U_x, ∀ u : TangentSpace I y, ‖u‖ = 1 → maximalGeodesic I M y u (dist y p) = p →
          inner ℝ u (V_x y) < 0 := by
    intro x
    by_cases hx : x ∈ {y | r₃ ≤ dist p y ∧ r₃ ≤ dist q y}
    · have hp₂ : r₂ < dist p x := by dsimp only [r₂, r₃, mem_ofPred_eq] at *; linarith [hx.1]
      have hq₂ : r₂ < dist q x := by dsimp only [r₂, r₃, mem_ofPred_eq] at *; linarith [hx.2]
      have hxp : x ≠ p := fun h ↦ by rw [h, dist_self] at hp₂; dsimp only [r₂] at hp₂; linarith
      have hxq : x ≠ q := fun h ↦ by rw [h, dist_self] at hq₂; dsimp only [r₂] at hq₂; linarith
      obtain ⟨U_x, hU_open, hxU, hU_sub, V_x, hV_smooth, hV_neg⟩ :=
        exists_local_obtuse_field hangle hp₂ hq₂ hxp hxq
      exact ⟨U_x, hU_open, fun _ ↦ hxU, hU_sub, V_x, hV_smooth, hV_neg⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hx, empty_subset _, fun _ ↦ 0,
        fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  choose U_mid hU_mid_open hU_mid_mem hU_mid_sub V_mid hV_mid_smooth hV_mid_neg using hloc
  let U : Fin 3 ⊕ M → Set M
    | Sum.inl 0 => Metric.ball p r₁ ∪ Metric.ball q r₁
    | Sum.inl 1 => {y | ε / 5 < dist p y ∧ dist p y < r₄}
    | Sum.inl 2 => {y | ε / 5 < dist q y ∧ dist q y < r₄}
    | Sum.inr x => U_mid x
  let V : Fin 3 ⊕ M → (y : M) → TangentSpace I y
    | Sum.inl 0 => fun _ ↦ 0
    | Sum.inl 1 => mgradient I (dist p)
    | Sum.inl 2 => -mgradient I (dist q)
    | Sum.inr x => V_mid x
  have hU_open : ∀ i, IsOpen (U i) := by
    rintro (j | x)
    · fin_cases j
      · exact Metric.isOpen_ball.union Metric.isOpen_ball
      · exact (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
          (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
      · exact (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
          (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
    · exact hU_mid_open x
  have hU_cover : (univ : Set M) ⊆ ⋃ i, U i := by
    intro y _
    by_cases hp1 : dist p y < r₁
    · exact mem_iUnion.mpr ⟨Sum.inl 0, Or.inl (by simpa [Metric.mem_ball, dist_comm] using hp1)⟩
    · by_cases hq1 : dist q y < r₁
      · exact mem_iUnion.mpr ⟨Sum.inl 0, Or.inr (by simpa [Metric.mem_ball, dist_comm] using hq1)⟩
      · push Not at hp1 hq1
        by_cases hp3 : dist p y < r₃
        · exact mem_iUnion.mpr ⟨Sum.inl 1,
            by dsimp only [r₁] at hp1; linarith, by dsimp only [r₃, r₄] at *; linarith⟩
        · by_cases hq3 : dist q y < r₃
          · exact mem_iUnion.mpr ⟨Sum.inl 2,
              by dsimp only [r₁] at hq1; linarith, by dsimp only [r₃, r₄] at *; linarith⟩
          · push Not at hp3 hq3
            exact mem_iUnion.mpr ⟨Sum.inr y, hU_mid_mem y ⟨hp3, hq3⟩⟩
  have hV_smooth : ∀ i,
      ContMDiffOn I I.tangent (∞ : ℕ∞ω) (fun y ↦ (⟨y, V i y⟩ : TangentBundle I M)) (U i) := by
    rintro (j | x)
    · fin_cases j
      · exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).contMDiffOn
      · intro y hy
        have hy_ball : y ∈ Metric.ball p (2 * ε) := by
          rw [Metric.mem_ball, dist_comm]; dsimp only [U, r₄] at hy; linarith [hy.2]
        have hy_ne : y ≠ p := fun h ↦ by
          dsimp only [U, mem_ofPred_eq] at hy; rw [h, dist_self] at hy; linarith [hy.1]
        let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
        let _ : IsContMDiffRiemannianBundle I (∞ : ℕ∞ω) E (fun x : M ↦ TangentSpace I x) :=
          inferInstance
        exact (contMDiffAt_mgradient (I := I) (n := (∞ : ℕ∞ω))
          ((contMDiffAt_dist_of_mem_ball_ne hUp hy_ball hy_ne).of_le (by simp))).contMDiffWithinAt
      · intro y hy
        have hy_ball : y ∈ Metric.ball q (2 * ε) := by
          rw [Metric.mem_ball, dist_comm]; dsimp only [U, r₄] at hy; linarith [hy.2]
        have hy_ne : y ≠ q := fun h ↦ by
          dsimp only [U, mem_ofPred_eq] at hy; rw [h, dist_self] at hy; linarith [hy.1]
        let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
        exact ((contMDiffAt_mgradient (I := I) (n := (∞ : ℕ∞ω))
          ((contMDiffAt_dist_of_mem_ball_ne hUq hy_ball hy_ne).of_le
            (by simp))).neg_section).contMDiffWithinAt
    · exact hV_mid_smooth x
  have : SigmaCompactSpace M := inferInstance
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU_open hU_cover
  let Y : (y : M) → TangentSpace I y := fun y ↦ ∑ᶠ i, ρ i y • V i y
  have hneg_elem : ∀ y, ε / 4 ≤ dist p y → ε / 4 ≤ dist q y →
      ∀ i, i ≠ Sum.inl 0 → y ∈ U i →
      ∀ u : TangentSpace I y, ‖u‖ = 1 → maximalGeodesic I M y u (dist y p) = p →
        inner ℝ u (V i y) < 0 := by
    intro y hyp hyq i hi0 hyU u hu hσ
    rcases i with (j | x)
    · fin_cases j
      · exact absurd rfl hi0
      · have hy_ball : y ∈ Metric.ball p (2 * ε) := by
          rw [Metric.mem_ball, dist_comm]; dsimp only [U, r₄] at hyU; linarith [hyU.2]
        have hyp_ne : y ≠ p := fun h ↦ by rw [h, dist_self] at hyp; linarith
        rw [eq_neg_mgradient_dist_of_maximalGeodesic_eq hUp hy_ball hyp_ne hu hσ,
          inner_neg_left, real_inner_self_eq_norm_sq, norm_mgradient_dist_eq_one hUp hy_ball hyp_ne]
        norm_num
      · have hy_ball : y ∈ Metric.ball q (2 * ε) := by
          rw [Metric.mem_ball, dist_comm]; dsimp only [U, r₄] at hyU; linarith [hyU.2]
        have hyq_ne : y ≠ q := fun h ↦ by rw [h, dist_self] at hyq; linarith
        have hyp_ne : y ≠ p := fun h ↦ by rw [h, dist_self] at hyp; linarith
        obtain ⟨v, hv_norm, hv_geod⟩ := exists_unit_maximalGeodesic_eq (I := I) y q hyq_ne
        have hv_eq := eq_neg_mgradient_dist_of_maximalGeodesic_eq hUq hy_ball hyq_ne hv_norm hv_geod
        simpa only [V, Pi.neg_apply, hv_eq] using
          inner_neg_of_hangle hangle hyp_ne hyq_ne hu hσ hv_norm hv_geod
    · exact hV_mid_neg x y hyU u hu hσ
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · refine ContMDiff.finsum_section_of_locallyFinite
      (ρ.locallyFinite.subset fun i y (hy : ρ i y • V i y ≠ 0) ↦ left_ne_zero_of_smul hy) fun i ↦
      ((ρ i).contMDiff.of_le (by simp)).contMDiffOn.smul_section_of_tsupport
        (hU_open i) (hρ i) (hV_smooth i)
  · intro y hy1 hy2
    have hnot : ∀ i, i ≠ Sum.inl 1 → ρ i y = 0 := fun i hi ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have hyU := hρ i hmem
        rcases i with (j | x)
        · fin_cases j
          · rcases hyU with h | h <;> rw [Metric.mem_ball, dist_comm] at h <;>
              dsimp only [r₁] at h
            · linarith
            · have htr := dist_triangle p y q; linarith [dist_comm q y]
          · exact hi rfl
          · have htr := dist_triangle p y q; dsimp only [U, r₄] at hyU
            linarith [hyU.2, dist_comm q y]
        · have hsub := (hU_mid_sub x hyU).1; dsimp only [r₂] at hsub; linarith
    have hsum1 : ρ (Sum.inl 1) y = 1 := by
      have h1 := ρ.sum_eq_one (mem_univ y)
      rwa [finsum_eq_single _ (Sum.inl 1) (fun i hi ↦ hnot i hi)] at h1
    dsimp only [Y]
    rw [finsum_eq_single _ (Sum.inl 1) (fun i hi ↦ by rw [hnot i hi, zero_smul]), hsum1, one_smul]
  · intro y hy1 hy2
    have hnot : ∀ i, i ≠ Sum.inl 2 → ρ i y = 0 := fun i hi ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have hyU := hρ i hmem
        rcases i with (j | x)
        · fin_cases j
          · rcases hyU with h | h <;> rw [Metric.mem_ball, dist_comm] at h <;>
              dsimp only [r₁] at h
            · have htr := dist_triangle p y q; linarith [dist_comm q y]
            · linarith
          · have htr := dist_triangle p y q; dsimp only [U, r₄] at hyU
            linarith [hyU.2, dist_comm q y]
          · exact hi rfl
        · have hsub := (hU_mid_sub x hyU).2; dsimp only [r₂] at hsub; linarith
    have hsum1 : ρ (Sum.inl 2) y = 1 := by
      have h1 := ρ.sum_eq_one (mem_univ y)
      rwa [finsum_eq_single _ (Sum.inl 2) (fun i hi ↦ hnot i hi)] at h1
    dsimp only [Y]
    rw [finsum_eq_single _ (Sum.inl 2) (fun i hi ↦ by rw [hnot i hi, zero_smul]), hsum1, one_smul]
    rfl
  · intro y hyp hyq u hu hσ
    have h0 : ρ (Sum.inl 0) y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      rcases hρ (Sum.inl 0) hmem with h | h <;>
        rw [Metric.mem_ball, dist_comm] at h <;> dsimp only [r₁] at h <;> linarith
    have hterm_le : ∀ i, ρ i y * inner ℝ u (V i y) ≤ 0 := fun i ↦ by
      by_cases hi : ρ i y = 0
      · simp [hi]
      · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i y) (hneg_elem y hyp hyq i
          (fun h ↦ hi (h ▸ h0)) (hρ i (subset_closure (mem_support.mpr hi))) u hu hσ).le
    have hpf := ρ.locallyFinite.point_finite y
    let S : Finset (Fin 3 ⊕ M) := hpf.toFinset
    have hS : (fun i ↦ ρ i y).support ⊆ S := fun i hi ↦ hpf.mem_toFinset.mpr hi
    have hsum1 : ∑ i ∈ S, ρ i y = 1 := by
      have := ρ.sum_eq_one (mem_univ y)
      rwa [finsum_eq_sum_of_support_subset _ hS] at this
    have hY_eq : Y y = ∑ i ∈ S, ρ i y • V i y :=
      finsum_eq_sum_of_support_subset _ fun i hi ↦ hS (left_ne_zero_of_smul hi)
    have hinner_eq : inner ℝ u (Y y) = ∑ i ∈ S, ρ i y * inner ℝ u (V i y) := by
      rw [hY_eq, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
    have hex_pos : ∃ i ∈ S, 0 < ρ i y := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_nonpos fun i hi ↦ hno i hi]
    obtain ⟨i₀, hi₀S, hi₀_pos⟩ := hex_pos
    have hi₀_ne0 : i₀ ≠ Sum.inl 0 := fun h ↦ by subst h; linarith
    have hlt₀ : ρ i₀ y * inner ℝ u (V i₀ y) < 0 := mul_neg_of_pos_of_neg hi₀_pos
      (hneg_elem y hyp hyq i₀ hi₀_ne0
        (hρ i₀ (subset_closure (mem_support.mpr hi₀_pos.ne'))) u hu hσ)
    rw [hinner_eq]
    simpa only [Finset.sum_const_zero] using Finset.sum_lt_sum (fun i _ ↦ hterm_le i)
      ⟨i₀, hi₀S, hlt₀⟩

end VectorField

/-! ### 3. First-Variation Growth Bound and Collar Formulas -/

/-- A Riemannian manifold containing two distinct points `p ≠ q` has positive model dimension
`1 ≤ Module.finrank ℝ E`. -/
theorem exists_finrank_pos_of_ne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {p q : M} (hpq : p ≠ q) : 1 ≤ Module.finrank ℝ E := by
  by_contra h0
  push Not at h0
  have hzero : Module.finrank ℝ E = 0 := Nat.lt_one_iff.mp h0
  have : Subsingleton E := Module.finrank_zero_iff.mp hzero
  have : Subsingleton H := I.injective.subsingleton
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsub : (chartAt H x).source = {x} := by
      refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr (mem_chart_source H x))
      exact (chartAt H x).injOn hy (mem_chart_source H x) (Subsingleton.elim _ _)
    rw [← hsub]
    exact (chartAt H x).open_source
  obtain ⟨γ, hγ0, hγ1, hγ, _⟩ :=
    IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := I) (lt_add_one (dist p q))
  have himg : IsPreconnected (γ '' Icc 0 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  have hp_mem : p ∈ γ '' Icc 0 1 := ⟨0, left_mem_Icc.mpr zero_le_one, hγ0⟩
  have hq_mem : q ∈ γ '' Icc 0 1 := ⟨1, right_mem_Icc.mpr zero_le_one, hγ1⟩
  exact hpq (himg.subsingleton hp_mem hq_mem)

section FlowBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

private theorem globalFlow_neg_apply
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    (t : ℝ) (x : M) :
    globalFlow (-Y) (hY.neg_section.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (hY.neg_section.of_le (by simp))) t x =
      globalFlow Y (hY.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) (-t) x := by
  have hY1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) :=
    hY.of_le (by simp)
  have hcomp := isCompleteVectorField_of_compactSpace hY1
  have hcurve :
      IsMIntegralCurve (fun s ↦ globalFlow Y hY1 hcomp (-s) x) (-Y) := by
    simpa only [Function.comp_def, mul_neg, mul_one, neg_one_smul] using
      (isMIntegralCurve_globalFlow hY1 hcomp x).comp_mul (-1)
  have heq := globalFlow_eq_of_isMIntegralCurve (hY.neg_section.of_le (by simp))
    (isCompleteVectorField_of_compactSpace (hY.neg_section.of_le (by simp))) hcurve t
  simpa only [Flow.map_zero_apply, neg_zero] using heq

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem dist_flow_le_of_chartVariation
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    {p x : M} {t₀ c₀ c : ℝ} (hcc₀ : c < c₀)
    (hxp : globalFlow Y (hY.of_le (by simp))
      (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t₀ x ≠ p)
    (hinner : ∀ u : TangentSpace I (globalFlow Y (hY.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t₀ x),
      ‖u‖ = 1 →
      maximalGeodesic I M (globalFlow Y (hY.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t₀ x) u
        (dist (globalFlow Y (hY.of_le (by simp))
          (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t₀ x) p) = p →
      inner ℝ u (Y (globalFlow Y (hY.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t₀ x)) ≤ -c₀) :
    ∃ δ > 0, ∀ t ∈ Ioo (t₀ - δ) t₀,
      dist p (globalFlow Y (hY.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t x) - c * t ≤
      dist p (globalFlow Y (hY.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t₀ x) - c * t₀ := by
  have hY1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) := hY.of_le (by simp)
  have hcomp := isCompleteVectorField_of_compactSpace hY1
  let Φ := globalFlow Y hY1 hcomp; let y₀ : M := Φ t₀ x; let L₀ : ℝ := dist y₀ p
  have hL₀ : 0 < L₀ := dist_pos.mpr hxp
  obtain ⟨u₀, hu₀_norm, hu₀_geod⟩ := exists_unit_maximalGeodesic_eq (I := I) y₀ p hxp
  let σ₀ : ℝ → M := maximalGeodesic I M y₀ u₀
  have hσ₀_geod :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) (M := M) y₀ u₀
  have hσ₀_c2 : ContMDiff 𝓘(ℝ, ℝ) I 2 σ₀ :=
    contMDiffOn_univ.mp hσ₀_geod.isGeodesicCurveOn.contMDiffOn
  let ψ := extChartAt I y₀
  have hσ₀_pre : σ₀ ⁻¹' ψ.source ∈ 𝓝 (0 : ℝ) :=
    hσ₀_c2.continuous.continuousAt.preimage_mem_nhds <| by
      dsimp only [σ₀]; rw [maximalGeodesic_zero]
      exact (isOpen_extChartAt_source (I := I) y₀).mem_nhds (mem_extChartAt_source (I := I) y₀)
  obtain ⟨δ_raw, hδ_raw, hδ_sub⟩ := Metric.mem_nhds_iff.mp hσ₀_pre
  let δ' : ℝ := min δ_raw (L₀ / 2); let J : Set ℝ := Metric.ball 0 δ'
  have hδ' : 0 < δ' := lt_min hδ_raw (half_pos hL₀)
  have h0J : (0 : ℝ) ∈ J := Metric.mem_ball_self hδ'
  have hL₀J : L₀ ∉ J := by
    simp only [J, Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hL₀.le, not_lt]
    exact (min_le_right _ _).trans (by linarith)
  have hJ_src : ∀ t ∈ J, σ₀ t ∈ ψ.source := fun t ht ↦
    hδ_sub (Metric.ball_subset_ball (min_le_left _ _) ht)
  let b : ContDiffBump (0 : ℝ) := ⟨δ' / 3, 2 * δ' / 3, by positivity, by linarith⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  have hb_supp : tsupport b ⊆ J := by
    rw [b.tsupport_eq]; exact Metric.closedBall_subset_ball (by dsimp only [b]; linarith)
  let e : E := (trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y₀ (Y y₀)
  let F : ℝ → ℝ → M := chartVariation I σ₀ y₀ J b e
  have hF_at : ∀ t ∈ Icc 0 L₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    fun t _ ↦ contMDiffAt_chartVariation Metric.isOpen_ball hJ_src (b.contDiff (n := 2)) hb_supp
      hσ₀_c2.contMDiffAt fun htJ ↦ by
        simpa only [zero_mul, zero_smul, add_zero] using ψ.map_source (hJ_src t htJ)
  have hdom_u₀ : geodesicInterval I M y₀ u₀ = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace, preimage_univ]
  have hσ₀_vel : ∀ t ∈ Icc 0 L₀, ‖curveVelocity I σ₀ t‖ = 1 := fun t _ ↦ by
    have hn := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (hdom_u₀ ▸ mem_univ t)
    rw [hdom_u₀, curveVelocityWithin_univ] at hn; exact hn.trans hu₀_norm
  have hlen_deriv :
      HasDerivAt (fun s ↦ (Manifold.pathELength I (F s) 0 L₀).toReal) (-inner ℝ u₀ (Y y₀)) 0 := by
    have hF0 : F 0 = σ₀ := chartVariation_zero hJ_src
    have hd := hasDerivAt_toReal_pathELength_of_norm_curveVelocity_eq_one hL₀.le hF_at
      fun t ht ↦ (congrArg (fun γ : ℝ → M ↦ ‖curveVelocity I γ t‖) hF0).trans (hσ₀_vel t ht)
    have h0 : σ₀ 0 = y₀ := maximalGeodesic_zero y₀ u₀
    have hV0_heq : HEq (variationField I F 0) (Y y₀) := by
      dsimp only [F, e]; rw [variationField_chartVariation hJ_src h0J, hb0, one_smul]
      refine (congr_arg_heq (fun z : M ↦ (trivializationAt E (TangentSpace I) y₀).symmL ℝ z
        ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y₀ (Y y₀))) h0).trans ?_
      exact heq_of_eq ((trivializationAt E (TangentSpace I) y₀).symmL_continuousLinearMapAt
        (FiberBundle.mem_baseSet_trivializationAt' y₀) (Y y₀))
    have hvel0_heq : HEq (curveVelocity I (F 0) 0) u₀ := by
      refine (congr_arg_heq (fun γ : ℝ → M ↦ curveVelocity I γ 0) hF0).trans ?_
      rw [← curveVelocityWithin_univ]; exact hσ₀_geod.velocity_heq
    have hinner_eq :
        inner ℝ (variationField I F 0) (curveVelocity I (F 0) 0) = inner ℝ (Y y₀) u₀ := by
      have hcongr {z₁ z₂ : M} (h : z₁ = z₂) {v₁ : TangentSpace I z₁} {v₂ : TangentSpace I z₂}
          {w₁ : TangentSpace I z₁} {w₂ : TangentSpace I z₂} (hv : HEq v₁ v₂) (hw : HEq w₁ w₂) :
          inner ℝ v₁ w₁ = inner ℝ v₂ w₂ := by subst h; rw [eq_of_heq hv, eq_of_heq hw]
      exact hcongr (by rw [hF0, h0]) hV0_heq hvel0_heq
    have hVL : variationField I F L₀ = 0 :=
      variationField_eq_zero <| Eventually.of_forall fun s ↦ by
      dsimp only [F]; rw [chartVariation_of_notMem hL₀J, chartVariation_of_notMem hL₀J]
    have hacc0 : ∀ t ∈ uIcc 0 L₀, acceleration (leviCivitaConnection I M) (F 0) t = 0 :=
      fun t _ ↦ by
      dsimp only [F]; rw [chartVariation_zero hJ_src]
      exact ((isGeodesicCurveOn_iff_of_isOpen isOpen_univ).mp
        hσ₀_geod.isGeodesicCurveOn).2 t (mem_univ t)
    have hint0 : ∫ t in (0 : ℝ)..L₀, ⟪variationField I F t,
        acceleration (leviCivitaConnection I M) (F 0) t⟫_ℝ = 0 := by
      rw [intervalIntegral.integral_congr (fun t ht ↦ by rw [hacc0 t ht, inner_zero_right]),
        intervalIntegral.integral_zero]
    rw [hVL, inner_zero_left, hint0, zero_sub, sub_zero, hinner_eq, real_inner_comm] at hd; exact hd
  obtain ⟨U_s, V_t, hUo, _, h0U, hLV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) isCompact_Icc
    (TauCeti.isOpen_setOfPred_contMDiffAt (by simp) :
      IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun w : ℝ × ℝ ↦ F w.1 w.2) z})
    (by rintro ⟨s, t⟩ ⟨hs, ht⟩; rcases mem_singleton_iff.mp hs with rfl; exact hF_at t ht)
  replace h0U : (0 : ℝ) ∈ U_s := h0U (mem_singleton 0)
  have hF_UV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (U_s ×ˢ V_t) :=
    fun z hz ↦ (hUV hz).contMDiffWithinAt
  have : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hψ_symm : ContMDiffAt 𝓘(ℝ, E) I 1 ψ.symm (ψ y₀) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) y₀).contMDiffAt
      ((isOpen_extChartAt_target y₀).mem_nhds (ψ.map_source (mem_extChartAt_source y₀)))
  obtain ⟨r_L, hr_L, C, hLip⟩ := IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hψ_symm
  let u₁ : ℝ → E := fun s ↦ ψ (Φ s y₀); let u₂ : ℝ → E := fun s ↦ ψ y₀ + s • e
  have h0_flow : Φ 0 y₀ = y₀ := Flow.map_zero_apply _ _
  have hu₁_deriv : HasDerivAt u₁ e 0 := by
    have hψ_md : MDifferentiableAt I 𝓘(ℝ, E) ψ (Φ 0 y₀) := by
      rw [h0_flow]; exact mdifferentiableAt_extChartAt (mem_chart_source H y₀)
    have hc := Manifold.hasDerivAt_comp_curve hψ_md (isMIntegralCurve_globalFlow hY1 hcomp y₀ 0)
    change HasDerivAt u₁ (mvfderiv I ψ (Φ 0 y₀) (Y (Φ 0 y₀))) 0 at hc
    have he_eq : mvfderiv I ψ y₀ (Y y₀) = e := by
      dsimp only [ψ, mvfderiv, e]
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H y₀)]; rfl
    rw [h0_flow, he_eq] at hc; exact hc
  have hu₂_deriv : HasDerivAt u₂ e 0 := by
    change HasDerivAt (fun s ↦ ψ y₀ + s • e) e 0
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (ψ y₀)
  let η : ℝ := (c₀ - c) / (2 * ((C : ℝ) + 1))
  have hη : 0 < η := div_pos (sub_pos.mpr hcc₀) (by positivity)
  have hdiff_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖u₁ s - u₂ s‖ ≤ η * |s| := by
    filter_upwards [((hu₁_deriv.sub hu₂_deriv).congr_deriv (sub_self e)).isLittleO.bound hη]
      with s hs
    have h0' : u₁ 0 - u₂ 0 = 0 := by
      dsimp only [u₁, u₂]; rw [h0_flow, zero_smul, add_zero, sub_self]
    simpa only [Pi.sub_apply, h0', sub_zero, smul_zero, Real.norm_eq_abs] using hs
  have hα_src : ∀ᶠ s in 𝓝 (0 : ℝ), Φ s y₀ ∈ ψ.source :=
    (Φ.continuous continuous_id continuous_const).continuousAt.preimage_mem_nhds <| by
      simpa only [id, h0_flow] using (isOpen_extChartAt_source (I := I) y₀).mem_nhds
        (mem_extChartAt_source (I := I) y₀)
  have hu₁_ball : ∀ᶠ s in 𝓝 (0 : ℝ), u₁ s ∈ Metric.ball (ψ y₀) r_L :=
    hu₁_deriv.continuousAt.preimage_mem_nhds <| by
      dsimp only [u₁]; rw [h0_flow]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_L)
  have hu₂_ball : ∀ᶠ s in 𝓝 (0 : ℝ), u₂ s ∈ Metric.ball (ψ y₀) r_L :=
    hu₂_deriv.continuousAt.preimage_mem_nhds <| by
      dsimp only [u₂]; rw [zero_smul, add_zero]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_L)
  let c_mid : ℝ := (c + c₀) / 2
  have hc_mid_lt : c_mid < -inner ℝ u₀ (Y y₀) := by
    have hle : c₀ ≤ -inner ℝ u₀ (Y y₀) := le_neg.mp (hinner u₀ hu₀_norm hu₀_geod)
    dsimp only [c_mid]; linarith
  have h0_len : (Manifold.pathELength I (F 0) 0 L₀).toReal = L₀ := by
    dsimp only [F]
    rw [chartVariation_zero hJ_src, pathELength_maximalGeodesic (hdom_u₀ ▸ mem_univ _)
      (hdom_u₀ ▸ mem_univ _), sub_zero, ← ofReal_norm, hu₀_norm, ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_ofReal hL₀.le]
  have hL_ev : ∀ᶠ s in 𝓝[<] (0 : ℝ),
      (Manifold.pathELength I (F s) 0 L₀).toReal ≤ L₀ + c_mid * s := by
    have htend : Tendsto (fun s ↦ ((Manifold.pathELength I (F s) 0 L₀).toReal - L₀) / s)
        (𝓝[≠] (0 : ℝ)) (𝓝 (-inner ℝ u₀ (Y y₀))) := by
      simpa only [h0_len, zero_add, smul_eq_mul, ← div_eq_inv_mul] using
        hlen_deriv.tendsto_slope_zero
    filter_upwards [Filter.Eventually.filter_mono (nhdsLT_le_nhdsNE (a := 0))
      (htend.eventually (lt_mem_nhds hc_mid_lt)), self_mem_nhdsWithin] with s hs hneg
    have hs_neg : s < 0 := hneg
    have hm := mul_lt_mul_of_neg_right hs hs_neg
    rw [div_mul_cancel₀ _ hs_neg.ne] at hm; linarith
  have hcomb : ∀ᶠ s in 𝓝[<] (0 : ℝ),
      s ∈ U_s ∧ ‖u₁ s - u₂ s‖ ≤ η * |s| ∧ Φ s y₀ ∈ ψ.source ∧
      u₁ s ∈ Metric.ball (ψ y₀) r_L ∧ u₂ s ∈ Metric.ball (ψ y₀) r_L ∧
      (Manifold.pathELength I (F s) 0 L₀).toReal ≤ L₀ + c_mid * s ∧ s < 0 :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hUo.mem_nhds h0U)).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hdiff_ev).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hα_src).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hu₁_ball).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hu₂_ball).and
      (hL_ev.and self_mem_nhdsWithin)))))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hcomb
  obtain ⟨δ, hδ, hδ_prop⟩ := hcomb
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hs_mem : t - t₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hsU, hs_diff, hs_src, hsu1, hsu2, hsL, hs_neg⟩ := hδ_prop ⟨hs_mem, sub_neg.mpr ht.2⟩
  have hflow_eq : Φ (t - t₀) y₀ = Φ t x := by
    dsimp only [y₀, Φ]; rw [← Flow.map_add, sub_add_cancel]
  have hFs_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (F (t - t₀)) V_t :=
    (hF_UV.of_le (by simp)).comp (contDiff_prodMk_right (t - t₀)).contMDiff.contMDiffOn
      fun _ hr ↦ ⟨hsU, hr⟩
  have hne_top : Manifold.pathELength I (F (t - t₀)) 0 L₀ ≠ ⊤ := by
    rw [hFs_c1.pathELength_eq_ofReal_integral_norm_curveVelocityWithin hLV]
    exact ENNReal.ofReal_ne_top
  have hdist_F :
      dist (ψ.symm (u₂ (t - t₀))) p ≤ (Manifold.pathELength I (F (t - t₀)) 0 L₀).toReal :=
    IsRiemannianManifold.dist_le_toReal_pathELength (I := I) (hFs_c1.mono hLV)
      (by dsimp only [F, u₂, ψ]; rw [chartVariation_of_mem h0J]
          simp only [σ₀, maximalGeodesic_zero, hb0, mul_one])
      (by dsimp only [F]; rw [chartVariation_of_notMem hL₀J]; exact hu₀_geod) hL₀.le hne_top
  have hdist_lip : dist (Φ t x) (ψ.symm (u₂ (t - t₀))) ≤ C * (η * |t - t₀|) := by
    have hinv : ψ.symm (u₁ (t - t₀)) = Φ t x := by dsimp only [u₁]; rw [ψ.left_inv hs_src, hflow_eq]
    rw [← hinv]
    refine (hLip.dist_le_mul (u₁ (t - t₀)) hsu1 (u₂ (t - t₀)) hsu2).trans ?_
    rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left hs_diff C.coe_nonneg
  have hCη : (C : ℝ) * η ≤ (c₀ - c) / 2 := by
    dsimp only [η]
    have hdiv : (C : ℝ) / ((C : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [C.coe_nonneg]) (by positivity)
    calc (C : ℝ) * ((c₀ - c) / (2 * ((C : ℝ) + 1)))
        = ((C : ℝ) / ((C : ℝ) + 1)) * ((c₀ - c) / 2) := by field_simp
      _ ≤ 1 * ((c₀ - c) / 2) := mul_le_mul_of_nonneg_right hdiv (by linarith)
      _ = (c₀ - c) / 2 := one_mul _
  have htri : dist p (Φ t x) ≤ dist (Φ t x) (ψ.symm (u₂ (t - t₀))) +
      dist (ψ.symm (u₂ (t - t₀))) p := by rw [dist_comm p (Φ t x)]; exact dist_triangle _ _ _
  have hle : dist p (Φ t x) ≤ L₀ + c * (t - t₀) := calc
    dist p (Φ t x) ≤ (C : ℝ) * (η * |t - t₀|) + (L₀ + c_mid * (t - t₀)) :=
        htri.trans (add_le_add hdist_lip (hdist_F.trans hsL))
    _ = L₀ + (c_mid - (C : ℝ) * η) * (t - t₀) := by rw [abs_of_neg hs_neg]; ring
    _ ≤ L₀ + c * (t - t₀) := by
        have hcoef : c ≤ c_mid - (C : ℝ) * η := by dsimp only [c_mid]; linarith
        linarith [mul_le_mul_of_nonpos_right hcoef hs_neg.le]
  change dist p (Φ t x) - c * t ≤ dist p y₀ - c * t₀
  dsimp only [L₀] at hle; rw [dist_comm y₀ p] at hle; linarith

private theorem dist_flow_ge_of_mapsTo
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    {p q : M} {ε : ℝ} (hε : 0 < ε)
    (hY_neg : ∀ y, ε / 4 ≤ dist p y → ε / 4 ≤ dist q y →
      ∀ u : TangentSpace I y, ‖u‖ = 1 → maximalGeodesic I M y u (dist y p) = p →
        inner ℝ u (Y y) < 0) :
    ∃ c > 0, ∀ {x : M} {a b : ℝ}, a ≤ b →
      (∀ t ∈ Ioc a b,
        ε / 4 ≤ dist p (globalFlow Y (hY.of_le (by simp))
          (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t x) ∧
        ε / 4 ≤ dist q (globalFlow Y (hY.of_le (by simp))
          (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t x)) →
      dist p (globalFlow Y (hY.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) a x) + c * (b - a) ≤
      dist p (globalFlow Y (hY.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) b x) := by
  have hY1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) := hY.of_le (by simp)
  have hcomp := isCompleteVectorField_of_compactSpace hY1
  let Φ := globalFlow Y hY1 hcomp; let K' : Set M := {y | ε / 4 ≤ dist p y ∧ ε / 4 ≤ dist q y}
  have hK'_compact : IsCompact K' :=
    ((isClosed_le continuous_const (continuous_const.dist continuous_id)).inter
      (isClosed_le continuous_const (continuous_const.dist continuous_id))).isCompact
  let S : Set (TangentBundle I M) :=
    {z | z.proj ∈ K' ∧ ‖z.2‖ = 1 ∧ maximalGeodesic I M z.proj z.2 (dist z.proj p) = p}
  have hS_compact : IsCompact S := isCompact_unitMinimizingDirections (I := I) hK'_compact p
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
    (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y)
  have hinner_cont : Continuous (fun z : TangentBundle I M ↦ inner ℝ z.2 (Y z.proj)) :=
    Continuous.inner_bundle continuous_id
      (hY.continuous.comp (FiberBundle.continuous_proj E (fun y : M ↦ TangentSpace I y)))
  have hbound : ∃ c₀ > 0, ∀ z ∈ S, inner ℝ z.2 (Y z.proj) ≤ -c₀ := by
    by_cases hSne : S.Nonempty
    · obtain ⟨z₀, hz₀S, hz₀_max⟩ := hS_compact.exists_isMaxOn hSne hinner_cont.continuousOn
      exact ⟨-inner ℝ z₀.2 (Y z₀.proj), neg_pos.mpr
        (hY_neg z₀.proj hz₀S.1.1 hz₀S.1.2 z₀.2 hz₀S.2.1 hz₀S.2.2), fun z hz ↦
          (hz₀_max hz : inner ℝ z.2 (Y z.proj) ≤ inner ℝ z₀.2 (Y z₀.proj)).trans_eq
            (neg_neg _).symm⟩
    · rw [not_nonempty_iff_eq_empty] at hSne
      exact ⟨1, one_pos, fun z hz ↦ absurd (hSne ▸ hz) (notMem_empty z)⟩
  obtain ⟨c₀, hc₀, hS_le⟩ := hbound
  refine ⟨c₀ / 2, half_pos hc₀, fun {x a b} hab hmaps ↦ ?_⟩
  have hmono := monotone_left_of_locally_le hab
    ((continuous_const.dist (Φ.continuous continuous_id continuous_const)).sub
      (continuous_const.mul continuous_id)).continuousOn fun t₀ ht₀ ↦ by
      obtain ⟨hp₀, hq₀⟩ := hmaps t₀ ht₀
      exact dist_flow_le_of_chartVariation hY (half_lt_self hc₀)
        (fun h ↦ by rw [h, dist_self] at hp₀; linarith)
        fun u hu hgeo ↦ hS_le ⟨Φ t₀ x, u⟩ ⟨⟨hp₀, hq₀⟩, hu, hgeo⟩
  change dist p (Φ a x) - (c₀ / 2) * a ≤ dist p (Φ b x) - (c₀ / 2) * b at hmono
  linarith

private theorem dist_p_collar
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    {p : M} {ε : ℝ} (hε : 0 < ε) (hUp : IsNormalDomain I M p (Metric.ball 0 (2 * ε)))
    (hYp : ∀ y, ε / 4 ≤ dist p y → dist p y ≤ 3 * ε / 8 → Y y = mgradient I (dist p) y)
    {x : M} {t : ℝ} (hx1 : 9 * ε / 32 ≤ dist p x) (hx2 : dist p x ≤ 11 * ε / 32)
    (ht1 : 9 * ε / 32 ≤ dist p x + t) (ht2 : dist p x + t ≤ 11 * ε / 32) :
    dist p (globalFlow Y (hY.of_le (by simp))
      (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t x) = dist p x + t := by
  have hY1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) := hY.of_le (by simp)
  have hcomp := isCompleteVectorField_of_compactSpace hY1; let Φ := globalFlow Y hY1 hcomp
  let U : Set M := {y | ε / 4 < dist p y ∧ dist p y < 3 * ε / 8}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
  have hband : ∀ y, 9 * ε / 32 ≤ dist p y → dist p y ≤ 11 * ε / 32 → y ∈ U := fun y h1 h2 ↦
    ⟨by linarith, by linarith⟩
  have hvU : ∀ y ∈ U, mvfderiv I (dist p) y (Y y) = 1 := by
    rintro y ⟨hy1, hy2⟩
    have hy_ball : y ∈ Metric.ball p (2 * ε) := by
      rw [Metric.mem_ball, dist_comm]; exact hy2.trans (by linarith)
    have hy_ne : y ≠ p := by rintro rfl; rw [dist_self] at hy1; linarith
    rw [hYp y hy1.le hy2.le, ← inner_mgradient, real_inner_self_eq_norm_sq,
      norm_mgradient_dist_eq_one hUp hy_ball hy_ne, one_pow]
  rcases le_total 0 t with ht | ht
  · have heq := apply_globalFlow_eq_sub hY1 hcomp (f := fun y ↦ -dist p y)
      (a := -(11 * ε / 32)) (b := -(9 * ε / 32)) (continuous_const.dist continuous_id).neg hU_open
      (fun y hy ↦ by
        rw [show (fun y ↦ -dist p y) = -dist p from rfl, mvfderiv_neg, neg_apply, hvU y hy])
      (fun y h1 h2 ↦ hband y (by linarith) (by linarith)) (x := x) ht (by linarith) (by linarith)
    change -dist p (Φ t x) = -dist p x - t at heq; change dist p (Φ t x) = dist p x + t; linarith
  · have hneg := apply_globalFlow_eq_sub (hY.neg_section.of_le (by simp))
      (isCompleteVectorField_of_compactSpace (hY.neg_section.of_le (by simp)))
      (f := dist p) (a := 9 * ε / 32) (b := 11 * ε / 32) (continuous_const.dist continuous_id)
      hU_open (fun y hy ↦ by change mvfderiv I (dist p) y (-Y y) = -1; rw [map_neg, hvU y hy])
      hband (x := x) (neg_nonneg.mpr ht) (by linarith) hx2
    rw [globalFlow_neg_apply hY, neg_neg] at hneg
    change dist p (Φ t x) = dist p x - (-t) at hneg; change dist p (Φ t x) = dist p x + t; linarith

private theorem dist_q_collar
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    {q : M} {ε : ℝ} (hε : 0 < ε) (hUq : IsNormalDomain I M q (Metric.ball 0 (2 * ε)))
    (hYq : ∀ y, ε / 4 ≤ dist q y → dist q y ≤ 3 * ε / 8 → Y y = -mgradient I (dist q) y)
    {x : M} {t : ℝ} (hx1 : 9 * ε / 32 ≤ dist q x) (hx2 : dist q x ≤ 11 * ε / 32)
    (ht1 : 9 * ε / 32 ≤ dist q x - t) (ht2 : dist q x - t ≤ 11 * ε / 32) :
    dist q (globalFlow Y (hY.of_le (by simp))
      (isCompleteVectorField_of_compactSpace (hY.of_le (by simp))) t x) = dist q x - t := by
  have hnegY := dist_p_collar (p := q) hY.neg_section hε hUq
    (fun y h1 h2 ↦ by simp only [Pi.neg_apply, hYq y h1 h2, neg_neg])
    (t := -t) hx1 hx2 (by linarith) (by linarith)
  rw [globalFlow_neg_apply hY, neg_neg] at hnegY; exact hnegY.trans (sub_eq_add_neg _ _).symm

end FlowBounds

/-! ### 4. Hitting Times Between Normal Spheres -/

section HittingTimes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem dist_p_ge_of_nonneg
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    {p : M} {ε : ℝ} (hε : 0 < ε) (hUp : IsNormalDomain I M p (Metric.ball 0 (2 * ε)))
    (hYp : ∀ y, ε / 4 ≤ dist p y → dist p y ≤ 3 * ε / 8 → Y y = mgradient I (dist p) y)
    {x : M} (hx : ε / 3 ≤ dist p x) :
    let Φ := globalFlow Y (hY.of_le (by simp))
      (isCompleteVectorField_of_compactSpace (hY.of_le (by simp)))
    (∀ t ≥ 0, ε / 3 ≤ dist p (Φ t x)) ∧ (∀ t > 0, ε / 3 < dist p (Φ t x)) := by
  intro Φ
  have hf_cont : Continuous (fun s ↦ dist p (Φ s x)) :=
    continuous_const.dist (Φ.continuous continuous_id continuous_const)
  have hge : ∀ t ≥ 0, ε / 3 ≤ dist p (Φ t x) := by
    intro t ht; by_contra hlt; push Not at hlt
    let S : Set ℝ := {s | s ∈ Icc 0 t ∧ dist p (Φ s x) < ε / 3}
    have hSne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hlt⟩
    have hSbdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_0 : 0 ≤ t₁ := le_csInf hSne fun _ hs ↦ hs.1.1
    have hge_t₁ : ε / 3 ≤ dist p (Φ t₁ x) := by
      rcases eq_or_lt_of_le ht₁_0 with h0 | hpos
      · simpa only [← h0, Flow.map_zero_apply] using hx
      · refine ge_of_tendsto (hf_cont.continuousWithinAt (x := t₁) (s := Iio t₁)) ?_
        filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
        by_contra hlt_s; push Not at hlt_s
        exact (csInf_le hSbdd ⟨⟨hs.1.le, hs.2.le.trans (csInf_le hSbdd ⟨⟨ht, le_rfl⟩, hlt⟩)⟩,
          hlt_s⟩).not_gt hs.2
    have hle_t₁ : dist p (Φ t₁ x) ≤ ε / 3 := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt
        (dist p (Φ t₁ x) - ε / 3) (sub_pos.mpr hgt)
      obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right t₁ hδ)
      have hdist : dist u t₁ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hSbdd huS))]; linarith
      have hdu := hδ_prop hdist; rw [Real.dist_eq, abs_lt] at hdu; linarith [huS.2]
    have heq_t₁ : dist p (Φ t₁ x) = ε / 3 := le_antisymm hle_t₁ hge_t₁
    obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hSne
      (lt_add_of_pos_right t₁ (by linarith : 0 < ε / 96))
    have hu_ge : t₁ ≤ u := csInf_le hSbdd huS
    have hcol := dist_p_collar hY hε hUp hYp (x := Φ t₁ x) (t := u - t₁)
      (by linarith) (by linarith) (by linarith) (by linarith)
    change dist p (Φ (u - t₁) (Φ t₁ x)) = dist p (Φ t₁ x) + (u - t₁) at hcol
    rw [← Flow.map_add, sub_add_cancel, heq_t₁] at hcol; linarith [huS.2]
  refine ⟨hge, fun t ht ↦ ?_⟩
  rcases lt_or_ge (ε / 3) (dist p (Φ t x)) with hlt | hle
  · exact hlt
  · have heq : dist p (Φ t x) = ε / 3 := le_antisymm hle (hge t ht.le)
    let δ : ℝ := min t (ε / 96)
    have hδ : 0 < δ := lt_min ht (by positivity)
    have hcol := dist_p_collar hY hε hUp hYp (x := Φ t x) (t := -δ)
      (by linarith) (by linarith) (by linarith [min_le_right t (ε / 96)]) (by linarith)
    change dist p (Φ (-δ) (Φ t x)) = dist p (Φ t x) + (-δ) at hcol
    rw [← Flow.map_add, heq] at hcol
    have hge' := hge (-δ + t) (by linarith [min_le_left t (ε / 96)])
    linarith


/-- For the smooth flow `Φ` of an obtuse-angle vector field `Y` matching `mgradient I (dist p)`
and `-mgradient I (dist q)` in collars around `p` and `q`, every point `x` in
`K = {y | ε / 3 ≤ dist p y ∧ ε / 3 ≤ dist q y}` admits continuous hitting times
`τp x ≤ 0 ≤ τq x` reaching `dist p (Φ (τp x) x) = ε / 3` and `dist q (Φ (τq x) x) = ε / 3`
with equivariant flow translations. -/
theorem exists_hitting_times
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    {p q : M} {ε : ℝ} (hε : 0 < ε) (hpq : 4 * ε < dist p q)
    (hUp : IsNormalDomain I M p (Metric.ball 0 (2 * ε)))
    (hUq : IsNormalDomain I M q (Metric.ball 0 (2 * ε)))
    (hYp : ∀ y, ε / 4 ≤ dist p y → dist p y ≤ 3 * ε / 8 → Y y = mgradient I (dist p) y)
    (hYq : ∀ y, ε / 4 ≤ dist q y → dist q y ≤ 3 * ε / 8 → Y y = -mgradient I (dist q) y)
    (hY_neg : ∀ y, ε / 4 ≤ dist p y → ε / 4 ≤ dist q y →
      ∀ u : TangentSpace I y, ‖u‖ = 1 → maximalGeodesic I M y u (dist y p) = p →
        inner ℝ u (Y y) < 0) :
    let Φ := globalFlow Y (hY.of_le (by simp))
      (isCompleteVectorField_of_compactSpace (hY.of_le (by simp)))
    let r₀ : ℝ := ε / 3
    let K : Set M := {y | r₀ ≤ dist p y ∧ r₀ ≤ dist q y}
    ∃ τp τq : M → ℝ,
      ContinuousOn τp K ∧ ContinuousOn τq K ∧
      (∀ x ∈ K, τp x ≤ 0 ∧ 0 ≤ τq x ∧ τp x < τq x) ∧
      (∀ x ∈ K, dist p (Φ (τp x) x) = r₀ ∧ dist q (Φ (τq x) x) = r₀) ∧
      (∀ x ∈ K, ∀ t ∈ Icc (τp x) (τq x),
        Φ t x ∈ K ∧ τp (Φ t x) = τp x - t ∧ τq (Φ t x) = τq x - t) ∧
      (∀ x ∈ K, dist p x = r₀ → τp x = 0) ∧
      (∀ x ∈ K, dist q x = r₀ → τq x = 0) := by
  intro Φ r₀ K
  obtain ⟨c, hc, hgrow⟩ := dist_flow_ge_of_mapsTo hY hε hY_neg
  have hp_ge : ∀ {x : M}, r₀ ≤ dist p x →
      (∀ t ≥ 0, r₀ ≤ dist p (Φ t x)) ∧ (∀ t > 0, r₀ < dist p (Φ t x)) :=
    fun hx ↦ dist_p_ge_of_nonneg hY hε hUp hYp hx
  have hq_ge : ∀ {x : M}, r₀ ≤ dist q x →
      (∀ t ≤ 0, r₀ ≤ dist q (Φ t x)) ∧ (∀ t < 0, r₀ < dist q (Φ t x)) := by
    intro x hx
    have h := dist_p_ge_of_nonneg hY.neg_section hε hUq
      (fun y h1 h2 ↦ by simp only [Pi.neg_apply, hYq y h1 h2, neg_neg]) hx
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h1 := h.1 (-t) (neg_nonneg.mpr ht); rwa [globalFlow_neg_apply hY, neg_neg] at h1
    · have h2 := h.2 (-t) (neg_pos.mpr ht); rwa [globalFlow_neg_apply hY, neg_neg] at h2
  have hbound_M : ∃ D : ℝ, ∀ y : M, dist p y ≤ D := by
    rcases isEmpty_or_nonempty M with _ | hNE
    · exact ⟨0, fun y ↦ isEmptyElim y⟩
    · obtain ⟨y₀⟩ := hNE
      obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMaxOn ⟨y₀, mem_univ y₀⟩
        (continuous_const.dist continuous_id).continuousOn
      exact ⟨dist p y₁, fun y ↦ hy₁ (mem_univ y)⟩
  obtain ⟨D, hD⟩ := hbound_M
  let T : ℝ := (max D 0 + 1) / c
  have hT : 0 < T := div_pos (by positivity) hc
  have hT_gt : D < c * T := by
    dsimp only [T]; rw [mul_div_cancel₀ _ hc.ne']; linarith [le_max_left D 0]
  have hex_q : ∀ x ∈ K, ∃ t ≥ 0, dist q (Φ t x) ≤ r₀ := by
    rintro x ⟨hxp, _⟩; by_contra hno; push Not at hno
    have hmaps : ∀ t ∈ Ioc 0 T, ε / 4 ≤ dist p (Φ t x) ∧ ε / 4 ≤ dist q (Φ t x) := fun t ht ↦
      ⟨by linarith [(hp_ge hxp).1 t ht.1.le, show ε / 4 ≤ r₀ by dsimp only [r₀]; linarith],
       by linarith [hno t ht.1.le, show ε / 4 ≤ r₀ by dsimp only [r₀]; linarith]⟩
    have hg := hgrow hT.le hmaps; rw [Flow.map_zero_apply] at hg
    linarith [hD (Φ T x), dist_nonneg (x := p) (y := x)]
  have hex_p : ∀ x ∈ K, ∃ s ≥ 0, dist p (Φ (-s) x) ≤ r₀ := by
    rintro x ⟨_, hxq⟩; by_contra hno; push Not at hno
    have hmaps : ∀ t ∈ Ioc (-T) 0, ε / 4 ≤ dist p (Φ t x) ∧ ε / 4 ≤ dist q (Φ t x) := fun t ht ↦ by
      have hp_t := hno (-t) (neg_nonneg.mpr ht.2); rw [neg_neg] at hp_t
      exact ⟨by linarith [show ε / 4 ≤ r₀ by dsimp only [r₀]; linarith],
        by linarith [(hq_ge hxq).1 t ht.2, show ε / 4 ≤ r₀ by dsimp only [r₀]; linarith]⟩
    have hg := hgrow (by linarith : -T ≤ 0) hmaps
    rw [Flow.map_zero_apply, sub_neg_eq_add, zero_add] at hg
    linarith [hD x, dist_nonneg (x := p) (y := Φ (-T) x)]
  let τq : M → ℝ := fun x ↦ sInf {t : ℝ | 0 ≤ t ∧ dist q (Φ t x) ≤ r₀}
  let σp : M → ℝ := fun x ↦ sInf {s : ℝ | 0 ≤ s ∧ dist p (Φ (-s) x) ≤ r₀}
  let τp : M → ℝ := fun x ↦ -σp x
  have hbdd_q : ∀ x, BddBelow {t : ℝ | 0 ≤ t ∧ dist q (Φ t x) ≤ r₀} := fun _ ↦ ⟨0, fun _ h ↦ h.1⟩
  have hbdd_p : ∀ x, BddBelow {s : ℝ | 0 ≤ s ∧ dist p (Φ (-s) x) ≤ r₀} := fun _ ↦ ⟨0, fun _ h ↦ h.1⟩
  have hτq_nonneg : ∀ x ∈ K, 0 ≤ τq x := fun x hx ↦ le_csInf (hex_q x hx) fun _ h ↦ h.1
  have hσp_nonneg : ∀ x ∈ K, 0 ≤ σp x := fun x hx ↦ le_csInf (hex_p x hx) fun _ h ↦ h.1
  have hdist_q_eq : ∀ x ∈ K, dist q (Φ (τq x) x) = r₀ := by
    intro x hx
    have hcl : IsClosed {t : ℝ | 0 ≤ t ∧ dist q (Φ t x) ≤ r₀} := isClosed_Ici.inter
      (isClosed_le (continuous_const.dist (Φ.continuous continuous_id continuous_const))
        continuous_const)
    have hmem := hcl.csInf_mem (hex_q x hx) (hbdd_q x)
    rcases eq_or_lt_of_le hmem.1 with h0 | hpos
    · refine le_antisymm hmem.2 ?_
      change r₀ ≤ dist q (Φ (sInf _) x); rw [← h0, Flow.map_zero_apply]; exact hx.2
    · refine le_antisymm hmem.2 (ge_of_tendsto ((continuous_const.dist
        (Φ.continuous continuous_id continuous_const)).continuousWithinAt
        (x := τq x) (s := Iio (τq x))) ?_)
      filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
      by_contra hlt; exact (csInf_le (hbdd_q x) ⟨ht.1.le, (not_le.mp hlt).le⟩).not_gt ht.2
  have hdist_p_eq : ∀ x ∈ K, dist p (Φ (τp x) x) = r₀ := by
    intro x hx
    have hcl : IsClosed {s : ℝ | 0 ≤ s ∧ dist p (Φ (-s) x) ≤ r₀} := isClosed_Ici.inter
      (isClosed_le (continuous_const.dist (Φ.continuous continuous_id.neg continuous_const))
        continuous_const)
    have hmem := hcl.csInf_mem (hex_p x hx) (hbdd_p x)
    rcases eq_or_lt_of_le hmem.1 with h0 | hpos
    · refine le_antisymm hmem.2 ?_
      change r₀ ≤ dist p (Φ (-sInf _) x); rw [← h0, neg_zero, Flow.map_zero_apply]; exact hx.1
    · refine le_antisymm hmem.2 (ge_of_tendsto ((continuous_const.dist
        (Φ.continuous continuous_id.neg continuous_const)).continuousWithinAt
        (x := σp x) (s := Iio (σp x))) ?_)
      filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
      by_contra hlt; exact (csInf_le (hbdd_p x) ⟨hs.1.le, (not_le.mp hlt).le⟩).not_gt hs.2
  have hτq_cross : ∀ x ∈ K, ∀ δ ∈ Ioo 0 (ε / 96), dist q (Φ (τq x + δ) x) < r₀ := by
    intro x hx δ hδ
    have hqx := hdist_q_eq x hx; dsimp only [r₀] at hqx
    have hcol := dist_q_collar hY hε hUq hYq (x := Φ (τq x) x) (t := δ)
      (by linarith) (by linarith) (by linarith [hδ.2]) (by linarith [hδ.1])
    change dist q (Φ δ (Φ (τq x) x)) = dist q (Φ (τq x) x) - δ at hcol
    rw [← Flow.map_add, add_comm δ, hqx] at hcol; dsimp only [r₀]; linarith [hδ.1]
  let Φneg := globalFlow (-Y) (hY.neg_section.of_le (by simp))
    (isCompleteVectorField_of_compactSpace (hY.neg_section.of_le (by simp)))
  have hσp_cross : ∀ x ∈ K, ∀ δ ∈ Ioo 0 (ε / 96),
      dist p (Φneg (sInf {s : ℝ | 0 ≤ s ∧ dist p (Φneg s x) ≤ r₀} + δ) x) < r₀ := by
    intro x hx δ hδ
    have hpx := hdist_p_eq x hx; dsimp only [r₀] at hpx
    have hcongr : ∀ t, Φneg t x = Φ (-t) x := fun t ↦ globalFlow_neg_apply hY t x
    simp_rw [hcongr]
    have hcol := dist_p_collar hY hε hUp hYp (x := Φ (τp x) x) (t := -δ)
      (by linarith) (by linarith) (by linarith [hδ.2]) (by linarith [hδ.1])
    change dist p (Φ (-δ) (Φ (τp x) x)) = dist p (Φ (τp x) x) + (-δ) at hcol
    rw [← Flow.map_add, hpx] at hcol
    rw [show -(sInf {s : ℝ | 0 ≤ s ∧ dist p (Φ (-s) x) ≤ r₀} + δ) = -δ + τp x from by
      change -(σp x + δ) = -δ + τp x; dsimp only [τp]; ring, hcol]
    dsimp only [r₀]; linarith [hδ.1]
  have hτq_cont : ContinuousOn τq K :=
    continuousOn_first_hit (continuous_const.dist continuous_id) Φ (by positivity : 0 < ε / 96)
      hex_q hτq_cross
  have hτp_cont : ContinuousOn τp K := by
    have hcongr : EqOn σp (fun x ↦ sInf {s : ℝ | 0 ≤ s ∧ dist p (Φneg s x) ≤ r₀}) K :=
      fun x _ ↦ by dsimp only [σp, Φneg, Φ]; simp_rw [globalFlow_neg_apply hY]
    refine (ContinuousOn.congr (continuousOn_first_hit (continuous_const.dist continuous_id) Φneg
      (by positivity : 0 < ε / 96) (fun x hx ↦ ?_) hσp_cross) hcongr).neg
    obtain ⟨s, hs0, hfs⟩ := hex_p x hx
    exact ⟨s, hs0, by dsimp only [Φneg, Φ] at *; rw [globalFlow_neg_apply hY]; exact hfs⟩
  refine ⟨τp, τq, hτp_cont, hτq_cont, fun x hx ↦ ?_,
    fun x hx ↦ ⟨hdist_p_eq x hx, hdist_q_eq x hx⟩, fun x hx t ht ↦ ?_, fun x hx hpx ↦ ?_,
    fun x hx hqx ↦ ?_⟩
  · refine ⟨neg_nonpos.mpr (hσp_nonneg x hx), hτq_nonneg x hx, ?_⟩
    by_contra hle
    have h0p : τp x = 0 :=
      le_antisymm (neg_nonpos.mpr (hσp_nonneg x hx)) (by linarith [hτq_nonneg x hx])
    have h0q : τq x = 0 := le_antisymm (by linarith [hσp_nonneg x hx]) (hτq_nonneg x hx)
    have hp0 := hdist_p_eq x hx; rw [h0p, Flow.map_zero_apply] at hp0
    have hq0 := hdist_q_eq x hx; rw [h0q, Flow.map_zero_apply] at hq0
    have htr := dist_triangle p x q; rw [dist_comm x q] at htr
    dsimp only [r₀] at hp0 hq0; linarith
  · have ht_mem : Φ t x ∈ K := by
      refine ⟨?_, ?_⟩
      · rcases le_total 0 t with h0t | ht0
        · exact (hp_ge hx.1).1 t h0t
        · rcases eq_or_lt_of_le ht.1 with rfl | hlt
          · exact (hdist_p_eq x hx).ge
          · by_contra hlt_p
            have hle_s := csInf_le (hbdd_p x)
              ⟨neg_nonneg.mpr ht0, by rw [neg_neg]; exact (not_le.mp hlt_p).le⟩
            change σp x ≤ -t at hle_s; linarith [show τp x = -σp x from rfl]
      · rcases le_total t 0 with ht0 | h0t
        · exact (hq_ge hx.2).1 t ht0
        · rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · exact (hdist_q_eq x hx).ge
          · by_contra hlt_q
            exact (csInf_le (hbdd_q x) ⟨h0t, (not_le.mp hlt_q).le⟩).not_gt hlt
    have hτq_flow : τq (Φ t x) = τq x - t := by
      refine le_antisymm (csInf_le (hbdd_q (Φ t x)) ⟨sub_nonneg.mpr ht.2, by
          rw [← Flow.map_add, sub_add_cancel]; exact (hdist_q_eq x hx).le⟩)
        (le_csInf (hex_q (Φ t x) ht_mem) fun s ⟨hs0, hfs⟩ ↦ ?_)
      rw [← Flow.map_add] at hfs; by_contra hlt
      rcases le_or_gt 0 (s + t) with h0st | hst0
      · exact (csInf_le (hbdd_q x) ⟨h0st, hfs⟩).not_gt (by linarith)
      · exact ((hq_ge hx.2).2 (s + t) hst0).not_ge hfs
    have hτp_flow : τp (Φ t x) = τp x - t := by
      suffices h : σp (Φ t x) = σp x + t by dsimp only [τp]; linarith
      refine le_antisymm (csInf_le (hbdd_p (Φ t x)) ⟨by dsimp only [τp] at ht; linarith [ht.1], by
          rw [← Flow.map_add, show -(σp x + t) + t = τp x from by dsimp only [τp]; ring]
          exact (hdist_p_eq x hx).le⟩)
        (le_csInf (hex_p (Φ t x) ht_mem) fun s ⟨hs0, hfs⟩ ↦ ?_)
      rw [← Flow.map_add] at hfs; by_contra hlt
      rcases le_or_gt (-s + t) 0 with hts0 | h0ts
      · have hle := csInf_le (hbdd_p x) (a := s - t)
          ⟨by linarith, by rw [show -(s - t) = -s + t by ring]; exact hfs⟩
        change σp x ≤ s - t at hle; linarith
      · exact ((hp_ge hx.1).2 (-s + t) h0ts).not_ge hfs
    exact ⟨ht_mem, hτp_flow, hτq_flow⟩
  · have h0 : (0 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ dist p (Φ (-s) x) ≤ r₀} :=
      ⟨le_rfl, by simpa only [neg_zero, Flow.map_zero_apply] using hpx.le⟩
    have hσ0 : σp x = 0 := le_antisymm (csInf_le (hbdd_p x) h0) (hσp_nonneg x hx)
    change -σp x = 0; rw [hσ0, neg_zero]
  · have h0 : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ dist q (Φ t x) ≤ r₀} :=
      ⟨le_rfl, by simpa only [Flow.map_zero_apply] using hqx.le⟩
    exact le_antisymm (csInf_le (hbdd_q x) h0) (hτq_nonneg x hx)

end HittingTimes

end TauCeti.Manifold

end
