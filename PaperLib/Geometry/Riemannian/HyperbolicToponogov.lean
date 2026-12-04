/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import PaperLib.Geometry.Riemannian.SecondVariation
public import PaperLib.Geometry.Riemannian.SpaceForm
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

/-!
# Toponogov's Hinge Comparison Theorem for `K ≥ κ` (`κ ≤ 0`)

This module proves Toponogov's global hinge comparison theorem for complete boundaryless smooth
Riemannian manifolds `(M, g)` with sectional curvature bounded below by a nonpositive constant
`κ ≤ 0` (without dimension restrictions `n ≥ 2` or diameter bounds):

* When `κ < 0`, writing `α = √(-κ)`, every minimizing geodesic hinge `(γ, σ)` starting at `x`
  with lengths `a, b ≥ 0`, unit initial velocities `u, v`, and endpoints `p = γ(a)`, `q = σ(b)`
  satisfies the hyperbolic law of cosines in the comparison direction:
  `cosh (α * dist p q) ≤ cosh (α * a) * cosh (α * b) - sinh (α * a) * sinh (α * b) * ⟪u, v⟫`.
* When `κ = 0` (`K ≥ 0`), passing `κ → 0⁻` yields the Euclidean hinge comparison inequality:
  `dist p q ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * ⟪u, v⟫`.

For `κ < 0`, the comparison defect
`w(s) = cosh(α * a) * cosh(α * s) - sinh(α * a) * sinh(α * s) * ⟪u, v⟫ - cosh(α * dist(p, σ(s)))`
vanishes at `0`, admits a smooth lower support at `0` with vanishing derivative by the first
variation of energy, and admits at every `s₀ ∈ (0, b)` a smooth lower support `ψ` satisfying
`ψ''(0) + κ * ψ(0) ≥ 0` via the second variation of energy along a minimizing geodesic from `p` to
`σ(s₀)` using hyperbolic test vector fields `sinh(α * t) / sinh(α * r₀)` (or directly
`h₀(s₀ + ·) - cosh(α * ·)` when `p = σ(s₀)`). A 1D hyperbolic Sturm–Liouville barrier maximum
principle yields `0 ≤ w(b)`.

## Main declarations

* `RiemannianComparison.toponogov_hinge_cosh_le_riemannianExp`: hyperbolic Toponogov hinge
  comparison for `K ≥ κ` (`κ < 0`) in exponential-map form.
* `RiemannianComparison.toponogov_hinge_cosh_le_of_isGeodesicCurveOnFrom`: initial-data geodesic
  form for `K ≥ κ` (`κ < 0`).
* `RiemannianComparison.toponogov_hinge_cosh_le_of_sectionalCurvature_ge`: geodesic-segment form
  for `K ≥ κ` (`κ < 0`).
* `RiemannianComparison.toponogov_hinge_sq_le_riemannianExp`: Euclidean Toponogov hinge
  comparison for `K ≥ 0` in exponential-map form.
* `RiemannianComparison.toponogov_hinge_sq_le_of_isGeodesicCurveOnFrom`: initial-data geodesic form
  for `K ≥ 0`.
* `RiemannianComparison.toponogov_hinge_sq_le_of_sectionalCurvature_ge_zero`: geodesic-segment form
  for `K ≥ 0`.
* `RiemannianComparison.riemannianExp_hinge_sq_eq_euclideanSpace`: flat equality witness on
  `EuclideanSpace ℝ (Fin 2)`.
* `RiemannianComparison.exists_hinge_sq_gt_riemannianExp_upperHalfSpace`,
  `RiemannianComparison.exists_hinge_cosh_gt_riemannianExp_upperHalfSpace`: sharpness witnesses on
  hyperbolic upper half-space (`K ≡ -1`) showing `K ≥ 0` and `K ≥ -1/4` fail.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace RiemannianComparison

/-! ### 1. One-dimensional hyperbolic Sturm–Liouville barrier comparison principle -/

section BarrierODE

private theorem hasDerivAt_nonpos_of_eventually_nonpos_nhdsGT {f : ℝ → ℝ} {d : ℝ}
    (hf0 : f 0 = 0) (hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≤ 0) (hd : HasDerivAt f d 0) :
    d ≤ 0 := by
  have hmax : IsLocalMaxOn f (Ici 0) 0 := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    rw [eventually_nhdsWithin_iff] at hle
    filter_upwards [hle] with s hs hge
    rcases eq_or_lt_of_le (mem_Ici.mp hge) with rfl | hpos
    · exact le_rfl
    · rw [hf0]; exact hs hpos
  exact hmax.hasDerivWithinAt_Ici_nonpos hd.hasDerivWithinAt

private theorem hasDerivAt_sinh_affine (α c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (α * (t + c))) (α * Real.cosh (α * (s + c))) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ α * (t + c)) α s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).add_const c).const_mul α
  exact ((Real.hasDerivAt_sinh (α * (s + c))).comp s h1).congr_deriv (mul_comm _ _)

private theorem hasDerivAt_cosh_affine (α c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (α * (t + c))) (α * Real.sinh (α * (s + c))) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ α * (t + c)) α s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).add_const c).const_mul α
  exact ((Real.hasDerivAt_cosh (α * (s + c))).comp s h1).congr_deriv (mul_comm _ _)

private theorem hasDerivAt_sinh_mul (α s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (α * t)) (α * Real.cosh (α * s)) s := by
  simpa only [add_zero] using hasDerivAt_sinh_affine α 0 s

private theorem hasDerivAt_cosh_mul (α s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (α * t)) (α * Real.sinh (α * s)) s := by
  simpa only [add_zero] using hasDerivAt_cosh_affine α 0 s

private theorem nonneg_of_lower_support_second_deriv_add_mul_nonneg_of_neg {κ b : ℝ}
    (hκ : κ < 0) (hb : 0 < b) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 b)) (hw0 : w 0 = 0)
    (hsupp0 : ∃ ψ₀ : ℝ → ℝ, ψ₀ 0 = 0 ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ψ₀ s ≤ w s) ∧
      HasDerivAt ψ₀ 0 0)
    (hsupp : ∀ s₀ ∈ Ioo 0 b, ∃ (ψ : ℝ → ℝ) (d₁ d₂ : ℝ),
      ψ 0 = w s₀ ∧ (∀ᶠ u in 𝓝 (0 : ℝ), ψ u ≤ w (s₀ + u)) ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ u) ∧
      HasDerivAt ψ d₁ 0 ∧ HasDerivAt (deriv ψ) d₂ 0 ∧ 0 ≤ d₂ + κ * ψ 0) :
    0 ≤ w b := by
  set α := Real.sqrt (-κ)
  have hnegκ_pos : 0 < -κ := neg_pos.mpr hκ
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hnegκ_pos
  have hα_sq : α ^ 2 = -κ := Real.sq_sqrt hnegκ_pos.le
  have hsinh_pos : 0 < Real.sinh (α * b) := Real.sinh_pos_iff.mpr (mul_pos hα_pos hb)
  let v : ℝ → ℝ := fun s ↦ (w b / Real.sinh (α * b)) * Real.sinh (α * s)
  have hv0 : v 0 = 0 := by simp [v]
  have hvb : v b = w b := by dsimp only [v]; exact div_mul_cancel₀ (w b) hsinh_pos.ne'
  have hv_le : ∀ s ∈ Icc 0 b, w s ≤ v s := by
    let q : ℝ → ℝ := fun s ↦ w s - v s
    have hq_cont : ContinuousOn q (Icc 0 b) :=
      hw_cont.sub ((by fun_prop : Continuous v).continuousOn)
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le) hq_cont
    have hq_nonpos : q s₀ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set c := q s₀
      have hs₀_ne0 : s₀ ≠ 0 := fun h ↦ by
        have hc0 : c = 0 := by dsimp only [c, q]; rw [h, hw0, hv0, sub_self]
        linarith
      have hs₀_neb : s₀ ≠ b := fun h ↦ by
        have hc0 : c = 0 := by dsimp only [c, q]; rw [h, hvb, sub_self]
        linarith
      have hs₀_ioo : s₀ ∈ Ioo 0 b :=
        ⟨lt_of_le_of_ne hs₀_mem.1 hs₀_ne0.symm, lt_of_le_of_ne hs₀_mem.2 hs₀_neb⟩
      obtain ⟨ψ, d₁, d₂, hψ0, hψ_le, hψ_diff, hψ_d1, hψ_d2, hψ_ineq⟩ := hsupp s₀ hs₀_ioo
      have hw_le_bar : ∀ s ∈ Icc 0 b, w s ≤ v s + c := fun s hs ↦ by
        have hqs : q s ≤ c := hs₀_max hs; dsimp only [q] at hqs; linarith
      have hw_eq_bar : w s₀ = v s₀ + c := by
        have : w s₀ - v s₀ = c := rfl; linarith
      let Φ : ℝ → ℝ := fun u ↦ ψ u - v (s₀ + u) - c
      have hΦ0 : Φ 0 = 0 := by dsimp only [Φ]; rw [hψ0, add_zero, hw_eq_bar]; ring
      have hΦ_max : IsLocalMax Φ 0 := by
        rw [IsLocalMax, IsMaxFilter]
        have hmem_ev : ∀ᶠ u in 𝓝 (0 : ℝ), s₀ + u ∈ Icc 0 b := by
          have hcont : ContinuousAt (fun u : ℝ ↦ s₀ + u) 0 :=
            (continuous_const.add continuous_id).continuousAt
          have hnhds : ∀ᶠ y in 𝓝 (s₀ + 0), y ∈ Icc 0 b := by
            rw [add_zero]; exact Icc_mem_nhds hs₀_ioo.1 hs₀_ioo.2
          exact hcont.eventually hnhds
        filter_upwards [hψ_le, hmem_ev] with u hu hmem
        rw [hΦ0]; linarith [hw_le_bar (s₀ + u) hmem]
      have hv_d1 : ∀ u : ℝ, HasDerivAt (fun t ↦ v (s₀ + t))
          ((w b / Real.sinh (α * b)) * (α * Real.cosh (α * (u + s₀)))) u := fun u ↦ by
        rw [show (fun t ↦ v (s₀ + t)) =
            fun t ↦ (w b / Real.sinh (α * b)) * Real.sinh (α * (t + s₀)) by
          funext t; dsimp only [v]; ring_nf]
        exact (hasDerivAt_sinh_affine α s₀ u).const_mul (w b / Real.sinh (α * b))
      have hΦ_d1_ev : deriv Φ =ᶠ[𝓝 (0 : ℝ)] fun u ↦
          deriv ψ u - (w b / Real.sinh (α * b)) * (α * Real.cosh (α * (u + s₀))) := by
        filter_upwards [hψ_diff] with u hu; exact ((hu.hasDerivAt.sub (hv_d1 u)).sub_const c).deriv
      have hv_d2 : HasDerivAt
          (fun u ↦ (w b / Real.sinh (α * b)) * (α * Real.cosh (α * (u + s₀))))
          (-κ * v s₀) 0 :=
        (((hasDerivAt_cosh_affine α s₀ 0).const_mul α).const_mul
          (w b / Real.sinh (α * b))).congr_deriv (by dsimp only [v]; rw [zero_add, ← hα_sq]; ring)
      have hΦ_d2 : HasDerivAt (deriv Φ) (d₂ - (-κ * v s₀)) 0 :=
        (hψ_d2.sub hv_d2).congr_of_eventuallyEq hΦ_d1_ev
      have hnonpos : deriv (deriv Φ) 0 ≤ 0 := TauCeti.deriv_deriv_nonpos_of_isLocalMax
        ((hψ_d1.continuousAt.sub (hv_d1 0).continuousAt).sub continuousAt_const) hΦ_max
      rw [hΦ_d2.deriv] at hnonpos
      have hid : d₂ - (-κ * v s₀) = (d₂ + κ * ψ 0) + (-κ) * c := by rw [hψ0, hw_eq_bar]; ring
      linarith [mul_pos hnegκ_pos hpos]
    intro s hs; have hqs : q s ≤ 0 := (hs₀_max hs).trans hq_nonpos; dsimp only [q] at hqs; linarith
  obtain ⟨ψ₀, hψ₀0, hψ₀_le, hψ₀_d⟩ := hsupp0
  let L : ℝ → ℝ := fun s ↦ ψ₀ s - v s
  have hL_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), L s ≤ 0 := by
    filter_upwards [hψ₀_le, Ioo_mem_nhdsGT hb] with s hs hs_mem
    dsimp only [L]; linarith [hv_le s (Ioo_subset_Icc_self hs_mem)]
  have hv_d0 : HasDerivAt v ((w b / Real.sinh (α * b)) * α) 0 :=
    ((hasDerivAt_sinh_mul α 0).const_mul (w b / Real.sinh (α * b))).congr_deriv
      (by rw [mul_zero, Real.cosh_zero, mul_one])
  have hd_le : 0 - (w b / Real.sinh (α * b)) * α ≤ 0 :=
    hasDerivAt_nonpos_of_eventually_nonpos_nhdsGT (by dsimp only [L]; rw [hψ₀0, hv0, sub_zero])
      hL_le (hψ₀_d.sub hv_d0)
  have hdiv_nn : 0 ≤ w b / Real.sinh (α * b) := nonneg_of_mul_nonneg_left (by linarith) hα_pos
  exact (div_nonneg_iff.mp hdiv_nn).resolve_right (fun h ↦ hsinh_pos.not_ge h.2) |>.1

end BarrierODE

/-! ### 2. Riemannian variational support functions -/

section BasicHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem inner_eq_of_totalSpace_eq [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y : M} {u₁ u₂ : TangentSpace I x} {v₁ v₂ : TangentSpace I y}
    (h₁ : TotalSpace.mk' E x u₁ = TotalSpace.mk' E y v₁)
    (h₂ : TotalSpace.mk' E x u₂ = TotalSpace.mk' E y v₂) :
    inner ℝ u₁ u₂ = inner ℝ v₁ v₂ := by
  have hxy : x = y := congrArg TotalSpace.proj h₁
  subst hxy
  rw [TotalSpace.mk_inj.mp h₁, TotalSpace.mk_inj.mp h₂]

private theorem totalSpace_smul_tangentSpaceCast {x y : M} (hxy : x = y)
    (s : ℝ) (v : TangentSpace I x) :
    TotalSpace.mk' E y (s • tangentSpaceCast I x y v) = TotalSpace.mk' E x (s • v) := by
  subst hxy; rfl

private theorem hasDerivAt_energy_exponentialVariation_geodesic [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} (hγ : IsGeodesicCurve I γ)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t))) (a b : ℝ) :
    HasDerivAt (fun s ↦ energy I (exponentialVariation I γ V s) a b)
      (inner ℝ (V b) (curveVelocity I γ b) - inner ℝ (V a) (curveVelocity I γ a)) 0 := by
  have hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2
      (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2) (0, t) := fun t _ ↦
    (contMDiffAt_exponentialVariation_zero γ V (hV t)).of_le (by simp)
  have h := hasDerivAt_energy hF
  have hacc : ∀ t,
      acceleration (leviCivitaConnection I M) (exponentialVariation I γ V 0) t = 0 := fun t ↦ by
    rw [exponentialVariation_zero]
    exact (isGeodesicCurve_iff.mp hγ).2 t
  have hint : (∫ t in a..b, inner ℝ (variationField I (exponentialVariation I γ V) t)
      (acceleration (leviCivitaConnection I M) (exponentialVariation I γ V 0) t)) = 0 := by
    simp only [hacc, inner_zero_right, intervalIntegral.integral_zero]
  refine h.congr_deriv ?_
  rw [hint, sub_zero, exponentialVariation_zero, variationField_exponentialVariation,
    variationField_exponentialVariation]

end BasicHelpers

section MetricHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem dist_le_sqrt_two_mul_energy_of_contMDiff {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {L : ℝ} (hL : 0 ≤ L) :
    dist (c 0) (c L) ≤ Real.sqrt (2 * L * energy I c 0 L) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hc1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c univ := (hc.of_le (by simp)).contMDiffOn
  have hle : ENNReal.ofReal (dist (c 0) (c L)) ≤
      ENNReal.ofReal (Real.sqrt (2 * L * energy I c 0 L)) :=
    calc ENNReal.ofReal (dist (c 0) (c L))
        = edist (c 0) (c L) := (edist_dist _ _).symm
      _ ≤ pathELength I c 0 L :=
          IsRiemannianManifold.edist_le_pathELength (hc1.mono (subset_univ _)) hL
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * (L - 0) * energy I c 0 L)) :=
          hc1.pathELength_le_ofReal_sqrt_energy (subset_univ _)
      _ = ENNReal.ofReal (Real.sqrt (2 * L * energy I c 0 L)) := by rw [sub_zero]
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hle

end MetricHelpers

section VariationalSupport

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem geodesicInterval_eq_univ_of_completeSpace (p : M) (v : TangentSpace I p) :
    geodesicInterval I M p v = univ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := I) p,
    preimage_univ]

private theorem isGeodesicCurve_maximalGeodesic_of_completeSpace (p : M) (v : TangentSpace I p) :
    IsGeodesicCurve I (maximalGeodesic I M p v) := by
  have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) p v
  exact isGeodesicCurveOn_univ.mp
    (hJ ▸ (isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn)

private theorem norm_curveVelocity_maximalGeodesic_of_completeSpace (p : M) (v : TangentSpace I p)
    (t : ℝ) : ‖curveVelocity I (maximalGeodesic I M p v) t‖ = ‖v‖ := by
  have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) p v
  have h := norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v) (hJ ▸ mem_univ t)
  rwa [hJ, curveVelocityWithin_univ] at h

private theorem curveVelocity_maximalGeodesic_zero_of_completeSpace (p : M) (v : TangentSpace I p) :
    TotalSpace.mk' E (maximalGeodesic I M p v 0) (curveVelocity I (maximalGeodesic I M p v) 0) =
      TotalSpace.mk' E p v := by
  have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) p v
  have hinit := (isGeodesicCurveOnFrom_maximalGeodesic (I := I) p v).initial_eq
  rwa [hJ, curveVelocityWithin_univ] at hinit

private theorem energy_unit_speed_maximalGeodesic (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {L : ℝ} : energy I (maximalGeodesic I M p v) 0 L = L / 2 := by
  rw [energy_def]
  have h : (fun t ↦ ‖curveVelocity I (maximalGeodesic I M p v) t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext t; rw [norm_curveVelocity_maximalGeodesic_of_completeSpace, hv, one_pow]
  rw [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

private theorem contMDiff_exponentialVariation_of_completeSpace {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  intro z
  exact contMDiffAt_exponentialVariation γ V (hV z.2)
    (by rw [expDomain_eq_univ_of_completeSpace (I := I)]; exact mem_univ _)

private theorem exists_lower_support_at_zero_of_neg {x : M} {u v : TangentSpace I x} {a κ : ℝ}
    (hu : ‖u‖ = 1) (ha : 0 < a) (hκ : κ < 0) :
    ∃ ψ₀ : ℝ → ℝ, ψ₀ 0 = 0 ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ),
        ψ₀ s ≤ (Real.cosh (Real.sqrt (-κ) * a) * Real.cosh (Real.sqrt (-κ) * s) -
          Real.sinh (Real.sqrt (-κ) * a) * Real.sinh (Real.sqrt (-κ) * s) * inner ℝ u v) -
          Real.cosh (Real.sqrt (-κ) * dist (riemannianExp I M x (a • u))
            (riemannianExp I M x (s • v)))) ∧
      HasDerivAt ψ₀ 0 0 := by
  let γ := maximalGeodesic I M x u
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_maximalGeodesic_of_completeSpace x u
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  let v₀ : TangentSpace I (γ 0) := tangentSpaceCast I x (γ 0) v
  obtain ⟨P, hP0, hP_smooth, _, _⟩ := hγ_geo.exists_parallelSection_univ 0 v₀
  let V₀ : ∀ t, TangentSpace I (γ t) := fun t ↦ (1 - t / a) • P t
  have hV₀_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V₀ t)) :=
    ((contDiff_const.sub (contDiff_id.div_const a)).contMDiff).smul_totalSpace hP_smooth
  let F₀ := exponentialVariation I γ V₀
  have hF₀_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F₀ z.1 z.2) :=
    contMDiff_exponentialVariation_of_completeSpace hV₀_smooth
  have hF₀_left : ∀ s : ℝ, F₀ s 0 = riemannianExp I M x (s • v) := fun s ↦ by
    change exponentialVariation I γ V₀ s 0 = riemannianExp I M x (s • v)
    rw [exponentialVariation_apply]
    dsimp only [V₀]
    rw [zero_div, sub_zero, one_smul, hP0]
    exact congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2)
      (totalSpace_smul_tangentSpaceCast hγ0.symm s v)
  have hF₀_right : ∀ s : ℝ, F₀ s a = riemannianExp I M x (a • u) := fun s ↦ by
    change exponentialVariation I γ V₀ s a = riemannianExp I M x (a • u)
    rw [exponentialVariation_apply]
    dsimp only [V₀]
    rw [div_self ha.ne', sub_self, zero_smul, smul_zero, riemannianExp_zero]
    exact (riemannianExp_smul x u a).symm
  let E₀ : ℝ → ℝ := fun s ↦ energy I (F₀ s) 0 a
  let G₀ : ℝ → ℝ := fun s ↦ Real.sqrt (2 * a * E₀ s)
  have hE₀0 : E₀ 0 = a / 2 := by
    dsimp only [E₀, F₀]; rw [exponentialVariation_zero]
    exact energy_unit_speed_maximalGeodesic x hu
  have hG₀0 : G₀ 0 = a := by
    dsimp only [G₀]; rw [hE₀0]
    have : 2 * a * (a / 2) = a ^ 2 := by ring
    rw [this, Real.sqrt_sq ha.le]
  have hdist_le : ∀ s : ℝ, dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v)) ≤
      G₀ s := fun s ↦ by
    rw [dist_comm, ← hF₀_left s, ← hF₀_right s]
    have hFs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (F₀ s) :=
      hF₀_smooth.comp (contDiff_prodMk_right s).contMDiff
    exact dist_le_sqrt_two_mul_energy_of_contMDiff hFs ha.le
  have hE₀_d : HasDerivAt E₀ (-inner ℝ u v) 0 := by
    have h := hasDerivAt_energy_exponentialVariation_geodesic hγ_geo hV₀_smooth 0 a
    refine h.congr_deriv ?_
    have hVa : V₀ a = 0 := by dsimp only [V₀]; rw [div_self ha.ne', sub_self, zero_smul]
    have hV0 : V₀ 0 = v₀ := by dsimp only [V₀]; rw [zero_div, sub_zero, one_smul, hP0]
    rw [hVa, inner_zero_left, zero_sub, hV0]
    have hvel0 := curveVelocity_maximalGeodesic_zero_of_completeSpace (I := I) x u
    have hinner : inner ℝ v₀ (curveVelocity I γ 0) = inner ℝ v u :=
      inner_eq_of_totalSpace_eq (TotalSpace.ext hγ0 (TauCeti.heq_tangentSpaceCast hγ0.symm v)) hvel0
    rw [hinner, real_inner_comm]
  have hG₀_d : HasDerivAt G₀ (-inner ℝ u v) 0 := by
    have hmul : HasDerivAt (fun s ↦ 2 * a * E₀ s) (2 * a * (-inner ℝ u v)) 0 :=
      hE₀_d.const_mul (2 * a)
    have hne : 2 * a * E₀ 0 ≠ 0 := by rw [hE₀0]; positivity
    have hsq := hmul.sqrt hne
    refine hsq.congr_deriv ?_
    change 2 * a * (-inner ℝ u v) / (2 * G₀ 0) = -inner ℝ u v
    rw [hG₀0]; field_simp
  let α := Real.sqrt (-κ)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
  let h₀ : ℝ → ℝ := fun s ↦
    Real.cosh (α * a) * Real.cosh (α * s) - Real.sinh (α * a) * Real.sinh (α * s) * inner ℝ u v
  let ψ₀ : ℝ → ℝ := fun s ↦ h₀ s - Real.cosh (α * G₀ s)
  refine ⟨ψ₀, ?_, ?_, ?_⟩
  · dsimp only [ψ₀, h₀]; rw [hG₀0]; simp
  · refine Eventually.of_forall fun s ↦ ?_
    dsimp only [ψ₀, h₀]
    have hd_nn : 0 ≤ α * dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v)) :=
      mul_nonneg hα_pos.le dist_nonneg
    have hG_nn : 0 ≤ α * G₀ s := mul_nonneg hα_pos.le (Real.sqrt_nonneg _)
    have hd_le : α * dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v)) ≤ α * G₀ s :=
      mul_le_mul_of_nonneg_left (hdist_le s) hα_pos.le
    have hcosh_le :
        Real.cosh (α * dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v))) ≤
          Real.cosh (α * G₀ s) :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hd_nn, abs_of_nonneg hG_nn]; exact hd_le)
    linarith
  · have hcosh_d : HasDerivAt (fun s ↦ Real.cosh (α * G₀ s))
        (-α * Real.sinh (α * a) * inner ℝ u v) 0 := by
      have h1 := (Real.hasDerivAt_cosh (α * G₀ 0)).comp (0 : ℝ) (hG₀_d.const_mul α)
      refine h1.congr_deriv ?_
      rw [hG₀0]; ring
    have hh₀_d : HasDerivAt h₀ (-α * Real.sinh (α * a) * inner ℝ u v) 0 := by
      have hc := (hasDerivAt_cosh_mul α 0).const_mul (Real.cosh (α * a))
      have hs := ((hasDerivAt_sinh_mul α 0).const_mul (Real.sinh (α * a))).mul_const (inner ℝ u v)
      refine (hc.sub hs).congr_deriv ?_
      rw [mul_zero, Real.sinh_zero, Real.cosh_zero]; ring
    exact (hh₀_d.sub hcosh_d).congr_deriv (sub_self _)

end VariationalSupport

section IndexFormHelper

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private theorem contMDiff_curveVelocity_of_isGeodesicCurve
    {η : ℝ → M} (hη : IsGeodesicCurve I η) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (curveVelocity I η t)) := by
  have h1 := (isGeodesicCurveOn_univ.mpr hη).contMDiffOn_curveVelocityLiftWithin_infty
  rw [contMDiffOn_univ] at h1
  exact h1.congr fun t ↦ by rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]

private theorem geodesicIndexForm_sinh_coth_le
    {κ : ℝ} (hκ : κ < 0)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      κ ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {η : ℝ → M} (hη : IsGeodesicCurve I η)
    (hη_unit : ∀ t : ℝ, ‖curveVelocity I η t‖ = 1)
    {r₀ c : ℝ} (hr₀ : 0 < r₀)
    {E_perp : ∀ t, TangentSpace I (η t)}
    (hE_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (E_perp t)))
    (hE_par : ∀ t : ℝ, alongCurve (leviCivitaConnection I M) η E_perp t = 0)
    (hE_orth : ∀ t : ℝ, inner ℝ (E_perp t) (curveVelocity I η t) = 0)
    (hE_norm : ∀ t : ℝ, ‖E_perp t‖ ^ 2 = 1 - c ^ 2) :
    geodesicIndexForm I η
      (fun t ↦ (Real.sinh (Real.sqrt (-κ) * t) / Real.sinh (Real.sqrt (-κ) * r₀)) • E_perp t +
        ((c / r₀) * t) • curveVelocity I η t)
      (fun t ↦ (Real.sinh (Real.sqrt (-κ) * t) / Real.sinh (Real.sqrt (-κ) * r₀)) • E_perp t +
        ((c / r₀) * t) • curveVelocity I η t) 0 r₀ ≤
      (Real.sqrt (-κ) * Real.cosh (Real.sqrt (-κ) * r₀) / Real.sinh (Real.sqrt (-κ) * r₀)) *
        (1 - c ^ 2) + c ^ 2 / r₀ := by
  set α := Real.sqrt (-κ)
  have hnegκ_pos : 0 < -κ := neg_pos.mpr hκ
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hnegκ_pos
  have hα_sq : α ^ 2 = -κ := Real.sq_sqrt hnegκ_pos.le
  have hsinh_pos : 0 < Real.sinh (α * r₀) := Real.sinh_pos_iff.mpr (mul_pos hα_pos hr₀)
  let f : ℝ → ℝ := fun t ↦ Real.sinh (α * t) / Real.sinh (α * r₀)
  let f' : ℝ → ℝ := fun t ↦ α * Real.cosh (α * t) / Real.sinh (α * r₀)
  let g : ℝ → ℝ := fun t ↦ (c / r₀) * t
  let T : ∀ t, TangentSpace I (η t) := fun t ↦ curveVelocity I η t
  let V : ∀ t, TangentSpace I (η t) := fun t ↦ f t • E_perp t + g t • T t
  have hT_smooth := contMDiff_curveVelocity_of_isGeodesicCurve (I := I) hη
  have hf_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f :=
    ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _).contMDiff
  have hg_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g := (contDiff_const.mul contDiff_id).contMDiff
  have hV_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (V t)) :=
    (hf_smooth.smul_totalSpace hE_smooth).add_sectionAlong (hg_smooth.smul_totalSpace hT_smooth)
  have hf_d : ∀ t, HasDerivAt f (f' t) t := fun t ↦
    (hasDerivAt_sinh_mul α t).div_const (Real.sinh (α * r₀))
  have hg_d : ∀ t, HasDerivAt g (c / r₀) t := fun t ↦ by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (c / r₀)
  have hcoord : ∀ (W : ∀ t, TangentSpace I (η t)),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (W t)) →
      ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) η W (η t)) t := fun W hW t ↦
    differentiableAt_sectionCoord η W ((hW t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hDV : ∀ t : ℝ, alongCurve (leviCivitaConnection I M) η V t =
      f' t • E_perp t + (c / r₀) • T t := fun t ↦ by
    have hT_par : alongCurve (leviCivitaConnection I M) η T t = 0 := by
      simpa only [acceleration_def] using (isGeodesicCurve_iff.mp hη).2 t
    dsimp only [V]
    rw [alongCurve_add (leviCivitaConnection I M) η _ _
        (hcoord _ (hf_smooth.smul_totalSpace hE_smooth) t)
        (hcoord _ (hg_smooth.smul_totalSpace hT_smooth) t),
      alongCurve_smul (leviCivitaConnection I M) η E_perp f (hf_d t).differentiableAt
        (hcoord E_perp hE_smooth t),
      alongCurve_smul (leviCivitaConnection I M) η T g (hg_d t).differentiableAt
        (hcoord T hT_smooth t),
      (hf_d t).deriv, (hg_d t).deriv, hE_par t, hT_par, smul_zero, smul_zero, add_zero, add_zero]
  have hDV_norm_sq : ∀ t : ℝ, ‖alongCurve (leviCivitaConnection I M) η V t‖ ^ 2 =
      f' t ^ 2 * (1 - c ^ 2) + (c / r₀) ^ 2 := fun t ↦ by
    have horth' : inner ℝ (T t) (E_perp t) = 0 := (real_inner_comm _ _).trans (hE_orth t)
    rw [hDV t, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hE_norm t, hη_unit t,
      hE_orth t, horth']
    ring
  have hcurv_eq : ∀ t : ℝ,
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (V t) (T t) (T t)) (V t) =
        f t ^ 2 * inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (E_perp t) (T t) (T t))
          (E_perp t) := fun t ↦ by
    have hself : (leviCivitaConnection I M).curvatureTensor (η t) (T t) (T t) (T t) = 0 := by
      rw [(leviCivitaConnection I M).curvatureTensor_self]; simp
    have hskew : inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (E_perp t) (T t) (T t))
        (T t) = 0 := by
      have h := (isMetricCompatible_leviCivitaConnection I (M := M)).inner_curvatureTensor_eq_neg
        (η t) (E_perp t) (T t) (T t) (T t)
      rw [real_inner_comm] at h; rw [real_inner_comm]; linarith
    dsimp only [V]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hself, smul_zero,
      add_zero, inner_add_right, real_inner_smul_left, real_inner_smul_right, hskew, mul_zero]
    ring
  have hcurv_ge : ∀ t : ℝ, κ * (1 - c ^ 2) ≤
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (E_perp t) (T t) (T t))
        (E_perp t) := fun t ↦ by
    have hnum := ((leviCivitaConnection I M).forall_le_sectionalCurvature_fixed_iff
      (isMetricCompatible_leviCivitaConnection I) (η t) (T t) κ).mp
      (fun u huv ↦ hK (η t) u (T t) huv) (E_perp t)
    have hdet : (Matrix.gram ℝ ![E_perp t, T t]).det = 1 - c ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hE_norm t, hη_unit t, hE_orth t]; ring
    rwa [hdet] at hnum
  have hpt_le : ∀ t : ℝ,
      inner ℝ (alongCurve (leviCivitaConnection I M) η V t)
          (alongCurve (leviCivitaConnection I M) η V t) -
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (V t) (T t) (T t)) (V t) ≤
        (f' t ^ 2 - κ * f t ^ 2) * (1 - c ^ 2) + (c / r₀) ^ 2 := fun t ↦ by
    rw [real_inner_self_eq_norm_sq, hDV_norm_sq t, hcurv_eq t]
    linarith [mul_le_mul_of_nonneg_left (hcurv_ge t) (sq_nonneg (f t))]
  rw [geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
    (hV_smooth.of_le (by simp)).contMDiffOn (hV_smooth.of_le (by simp)).contMDiffOn]
  have hR_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (η t)
        ((leviCivitaConnection I M).curvatureTensor (η t) (V t) (T t) (T t))) univ :=
    contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
      hV_smooth.contMDiffOn hT_smooth.contMDiffOn hT_smooth.contMDiffOn
  have hlhs_int : IntervalIntegrable (fun t ↦
      inner ℝ (alongCurve (leviCivitaConnection I M) η V t)
          (alongCurve (leviCivitaConnection I M) η V t) -
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (η t) (V t) (T t) (T t)) (V t))
      volume 0 r₀ := by
    have h1 : ContinuousOn (fun t ↦ inner ℝ (alongCurve (leviCivitaConnection I M) η V t)
        (alongCurve (leviCivitaConnection I M) η V t)) (Icc 0 r₀) :=
      (by dsimp only [f']; fun_prop : Continuous fun t ↦ f' t ^ 2 * (1 - c ^ 2) + (c / r₀) ^ 2)
        |>.continuousOn.congr fun t _ ↦ by rw [real_inner_self_eq_norm_sq, hDV_norm_sq t]
    exact (h1.sub ((continuousOn_inner_sectionAlong hR_smooth.continuousOn
      hV_smooth.continuous.continuousOn).mono (subset_univ _))).intervalIntegrable_of_Icc hr₀.le
  refine (intervalIntegral.integral_mono_on hr₀.le hlhs_int
    (Continuous.intervalIntegrable (by dsimp only [f, f']; fun_prop) 0 r₀)
    fun t _ ↦ hpt_le t).trans_eq ?_
  have hff'_d : ∀ t : ℝ, HasDerivAt (fun s ↦ f s * f' s) (f' t ^ 2 - κ * f t ^ 2) t := fun t ↦ by
    have hf'_d : HasDerivAt f' (-κ * f t) t := by
      refine (((hasDerivAt_cosh_mul α t).const_mul α).div_const
        (Real.sinh (α * r₀))).congr_deriv ?_
      dsimp only [f]; rw [← hα_sq]; ring
    exact ((hf_d t).mul hf'_d).congr_deriv (by ring)
  have hint_ff' : ∫ t in (0 : ℝ)..r₀, (f' t ^ 2 - κ * f t ^ 2) =
      α * Real.cosh (α * r₀) / Real.sinh (α * r₀) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hff'_d t)
      (Continuous.intervalIntegrable (by dsimp only [f, f']; fun_prop) 0 r₀)]
    dsimp only [f, f']
    rw [div_self hsinh_pos.ne', one_mul, mul_zero, Real.sinh_zero, zero_div, zero_mul, sub_zero]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by dsimp only [f, f']; fun_prop) 0 r₀)
      intervalIntegrable_const,
    intervalIntegral.integral_mul_const, hint_ff', intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, show r₀ * (c / r₀) ^ 2 = c ^ 2 / r₀ by field_simp]

end IndexFormHelper

section VariationalSupportInterior

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem exists_upper_support_interior_of_neg
    {κ : ℝ} (hκ : κ < 0)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      κ ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x : M} {u v : TangentSpace I x} {a : ℝ}
    (hv : ‖v‖ = 1) (s₀ : ℝ) :
    ∃ (ψφ : ℝ → ℝ) (d₁ d₂ : ℝ),
      ψφ 0 = Real.cosh (Real.sqrt (-κ) * dist (riemannianExp I M x (a • u))
        (riemannianExp I M x (s₀ • v))) ∧
      (∀ᶠ u' in 𝓝 (0 : ℝ), Real.cosh (Real.sqrt (-κ) * dist (riemannianExp I M x (a • u))
        (riemannianExp I M x ((s₀ + u') • v))) ≤ ψφ u') ∧
      (∀ᶠ u' in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψφ u') ∧
      HasDerivAt ψφ d₁ 0 ∧ HasDerivAt (deriv ψφ) d₂ 0 ∧ d₂ ≤ (-κ) * ψφ 0 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  set α := Real.sqrt (-κ)
  have hnegκ_pos : 0 < -κ := neg_pos.mpr hκ
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hnegκ_pos
  have hα_sq : α ^ 2 = -κ := Real.sq_sqrt hnegκ_pos.le
  set p := riemannianExp I M x (a • u)
  let σ := maximalGeodesic I M x v
  simp_rw [riemannianExp_smul x v]
  by_cases hp : p = σ s₀
  · let ψφ : ℝ → ℝ := fun t ↦ Real.cosh (α * t)
    have hψ_d1 : ∀ t, HasDerivAt ψφ (α * Real.sinh (α * t)) t := fun t ↦ hasDerivAt_cosh_mul α t
    have hψ_d2 : HasDerivAt (deriv ψφ) ((-κ) * Real.cosh (α * 0)) 0 := by
      have heq : deriv ψφ = fun t ↦ α * Real.sinh (α * t) := funext fun t ↦ (hψ_d1 t).deriv
      rw [heq]
      exact ((hasDerivAt_sinh_mul α 0).const_mul α).congr_deriv (by rw [← hα_sq]; ring)
    refine ⟨ψφ, α * Real.sinh (α * 0), (-κ) * Real.cosh (α * 0), ?_,
      Eventually.of_forall fun t ↦ ?_, Eventually.of_forall fun t ↦ (hψ_d1 t).differentiableAt,
      hψ_d1 0, hψ_d2, by rfl⟩
    · dsimp only [ψφ]; rw [hp, dist_self, mul_zero]
    have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) x v
    have hσ_add : σ (s₀ + t) = riemannianExp I M (σ s₀) (t • curveVelocity I σ s₀) := by
      rw [riemannianExp_smul]
      simpa only [σ, hJ, curveVelocityWithin_univ] using maximalGeodesic_add (I := I) (M := M)
        (p := x) (v := v) (hJ ▸ mem_univ s₀) (hJ ▸ mem_univ (s₀ + t))
    have hdist_t : dist p (σ (s₀ + t)) ≤ |t| := by
      rw [hp, hσ_add]
      exact (dist_riemannianExp_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_eq_abs, norm_curveVelocity_maximalGeodesic_of_completeSpace,
          hv, mul_one])
    have hcosh : Real.cosh (α * dist p (σ (s₀ + t))) ≤ Real.cosh (α * |t|) := by
      refine Real.cosh_le_cosh.mpr ?_
      rw [abs_of_nonneg (mul_nonneg hα_pos.le dist_nonneg),
        abs_of_nonneg (mul_nonneg hα_pos.le (abs_nonneg t))]
      exact mul_le_mul_of_nonneg_left hdist_t hα_pos.le
    rwa [show Real.cosh (α * |t|) = Real.cosh (α * t) by
      rw [← abs_of_pos hα_pos, ← abs_mul, Real.cosh_abs, abs_of_pos hα_pos]] at hcosh
  · set r₀ := dist p (σ s₀)
    have hr₀ : 0 < r₀ := dist_pos.mpr hp
    have hsinh_pos : 0 < Real.sinh (α * r₀) := Real.sinh_pos_iff.mpr (mul_pos hα_pos hr₀)
    obtain ⟨w_init, hw_exp, hw_norm⟩ :=
      exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) p)
        (σ s₀)
    set e_init : TangentSpace I p := r₀⁻¹ • w_init
    have he_unit : ‖e_init‖ = 1 := by
      dsimp only [e_init]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀, hw_norm,
        inv_mul_cancel₀ hr₀.ne']
    let η := maximalGeodesic I M p e_init
    have hη_geo := isGeodesicCurve_maximalGeodesic_of_completeSpace p e_init
    have hη_unit : ∀ t, ‖curveVelocity I η t‖ = 1 := fun t ↦
      (norm_curveVelocity_maximalGeodesic_of_completeSpace p e_init t).trans he_unit
    have hη0 : η 0 = p := maximalGeodesic_zero p e_init
    have hηr₀ : η r₀ = σ s₀ := by
      dsimp only [η]; rw [← riemannianExp_smul, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul,
        hw_exp]
    let ξ_σ : TangentSpace I (σ s₀) := curveVelocity I σ s₀
    have hξσ_unit : ‖ξ_σ‖ = 1 :=
      (norm_curveVelocity_maximalGeodesic_of_completeSpace x v s₀).trans hv
    let ξ : TangentSpace I (η r₀) := tangentSpaceCast I (σ s₀) (η r₀) ξ_σ
    have hξ_unit : ‖ξ‖ = 1 := by
      have h1 : HEq ξ ξ_σ := TauCeti.heq_tangentSpaceCast hηr₀.symm ξ_σ
      have htot : TotalSpace.mk' E (η r₀) ξ = TotalSpace.mk' E (σ s₀) ξ_σ :=
        TotalSpace.ext hηr₀ h1
      simpa only [← hξσ_unit] using congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) htot
    set c := inner ℝ ξ (curveVelocity I η r₀)
    let w_perp : TangentSpace I (η r₀) := ξ - c • curveVelocity I η r₀
    have hw_orth : inner ℝ w_perp (curveVelocity I η r₀) = 0 := by
      dsimp only [w_perp, c]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη_unit r₀,
        one_pow, mul_one, sub_self]
    have hw_norm_sq : ‖w_perp‖ ^ 2 = 1 - c ^ 2 := by
      dsimp only [w_perp, c]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hξ_unit, hη_unit r₀,
        real_inner_comm (curveVelocity I η r₀) ξ]
      ring
    obtain ⟨E_perp, hE_r₀, hE_smooth, hE_par, _⟩ :=
      hη_geo.exists_parallelSection_univ r₀ w_perp
    have hT_smooth := contMDiff_curveVelocity_of_isGeodesicCurve (I := I) hη_geo
    have hE_coord : ∀ s,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) η E_perp (η s)) univ s :=
      fun s ↦ (differentiableAt_sectionCoord η E_perp ((hE_smooth s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt
    have hT_coord : ∀ s, DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) η (curveVelocity I η) (η s)) univ s := fun s ↦
      (differentiableAt_sectionCoord η (curveVelocity I η)
        ((hT_smooth s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt
    have hη_mdiff : ∀ s ∈ (univ : Set ℝ), MDifferentiableWithinAt 𝓘(ℝ, ℝ) I η univ s := fun s _ ↦
      ((hη_geo.contMDiff_infty s).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have hE_orth : ∀ t, inner ℝ (E_perp t) (curveVelocity I η t) = 0 := fun t ↦ by
      have hconst :=
        (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
          isPreconnected_univ hη_mdiff (fun s _ ↦ hE_coord s) (fun s _ ↦ hT_coord s)
          (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hE_par s)
          (fun s _ ↦ by
            rw [alongCurveWithin_univ]
            simpa only [acceleration_def] using (isGeodesicCurve_iff.mp hη_geo).2 s)
          (mem_univ t) (mem_univ r₀)
      rw [hconst, hE_r₀, hw_orth]
    have hE_norm_sq : ∀ t, ‖E_perp t‖ ^ 2 = 1 - c ^ 2 := fun t ↦ by
      have hconst :=
        (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
          isPreconnected_univ hη_mdiff (fun s _ ↦ hE_coord s) (fun s _ ↦ hE_coord s)
          (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hE_par s)
          (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hE_par s)
          (mem_univ t) (mem_univ r₀)
      rw [← real_inner_self_eq_norm_sq, hconst, hE_r₀, real_inner_self_eq_norm_sq, hw_norm_sq]
    let V : ∀ t, TangentSpace I (η t) := fun t ↦
      (Real.sinh (α * t) / Real.sinh (α * r₀)) • E_perp t + ((c / r₀) * t) • curveVelocity I η t
    have hV_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (V t)) :=
      (((Real.contDiff_sinh.comp
          (contDiff_const.mul contDiff_id)).div_const _).contMDiff.smul_totalSpace
        hE_smooth).add_sectionAlong
        ((contDiff_const.mul contDiff_id).contMDiff.smul_totalSpace hT_smooth)
    let F := exponentialVariation I η V
    have hF_smooth := contMDiff_exponentialVariation_of_completeSpace hV_smooth
    have hV0 : V 0 = 0 := by simp [V]
    have hVr₀ : V r₀ = ξ := by
      dsimp only [V]
      rw [div_self hsinh_pos.ne', one_smul, div_mul_cancel₀ c hr₀.ne', hE_r₀]
      dsimp only [w_perp]; abel
    have hF_left : ∀ u' : ℝ, F u' 0 = p := fun u' ↦ by
      change exponentialVariation I η V u' 0 = p
      rw [exponentialVariation_apply, hV0, smul_zero, riemannianExp_zero, hη0]
    have hF_right : ∀ u' : ℝ, F u' r₀ = σ (s₀ + u') := fun u' ↦ by
      change exponentialVariation I η V u' r₀ = σ (s₀ + u')
      rw [exponentialVariation_apply, hVr₀]
      have hexp : riemannianExp I M (η r₀) (u' • ξ) = riemannianExp I M (σ s₀) (u' • ξ_σ) :=
        congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2)
          (totalSpace_smul_tangentSpaceCast hηr₀.symm u' ξ_σ)
      rw [hexp, riemannianExp_smul]
      have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) x v
      simpa only [σ, ξ_σ, hJ, curveVelocityWithin_univ] using (maximalGeodesic_add (I := I)
        (M := M) (p := x) (v := v) (hJ ▸ mem_univ s₀) (hJ ▸ mem_univ (s₀ + u'))).symm
    let E_var : ℝ → ℝ := fun u' ↦ energy I (F u') 0 r₀
    let G : ℝ → ℝ := fun u' ↦ Real.sqrt (2 * r₀ * E_var u')
    have hE0 : E_var 0 = r₀ / 2 := by
      dsimp only [E_var, F]; rw [exponentialVariation_zero]
      exact energy_unit_speed_maximalGeodesic p he_unit
    have hG0 : G 0 = r₀ := by
      dsimp only [G]; rw [hE0, show 2 * r₀ * (r₀ / 2) = r₀ ^ 2 by ring, Real.sqrt_sq hr₀.le]
    have hdist_le : ∀ u' : ℝ, dist p (σ (s₀ + u')) ≤ G u' := fun u' ↦ by
      rw [← hF_left u', ← hF_right u']
      exact dist_le_sqrt_two_mul_energy_of_contMDiff
        (hF_smooth.comp (contDiff_prodMk_right u').contMDiff) hr₀.le
    have hE_d1 : HasDerivAt E_var c 0 :=
      (hasDerivAt_energy_exponentialVariation_geodesic hη_geo hV_smooth 0 r₀).congr_deriv (by
        rw [hV0, hVr₀, inner_zero_left, sub_zero])
    have hE_diff_ev : ∀ᶠ u' in 𝓝 (0 : ℝ), DifferentiableAt ℝ E_var u' :=
      eventually_differentiableAt_energy (a := 0) (b := r₀) (u := 0)
        (fun t _ ↦ (hF_smooth (0, t)).of_le (by simp))
    have hE_d2 : HasDerivAt (deriv E_var) (geodesicIndexForm I η V V 0 r₀) 0 :=
      hasDerivAt_deriv_energy_exponentialVariation
        ((isGeodesicCurveOn_univ.mpr hη_geo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _))
        (fun t _ ↦ (hV_smooth t).of_le (by simp))
    set I₀ := geodesicIndexForm I η V V 0 r₀
    have hI₀_le :=
      geodesicIndexForm_sinh_coth_le hκ hK hη_geo hη_unit hr₀ hE_smooth hE_par hE_orth hE_norm_sq
    have hG_pos_ev : ∀ᶠ u' in 𝓝 (0 : ℝ), 0 < 2 * r₀ * E_var u' :=
      (continuousAt_const.mul hE_d1.continuousAt).eventually
        (Ioi_mem_nhds (by change 0 < 2 * r₀ * E_var 0; rw [hE0]; positivity))
    have hG_d1_ev : ∀ᶠ u' in 𝓝 (0 : ℝ), HasDerivAt G (r₀ * deriv E_var u' / G u') u' := by
      filter_upwards [hE_diff_ev, hG_pos_ev] with u' hu' hpos
      refine ((hu'.hasDerivAt.const_mul (2 * r₀)).sqrt hpos.ne').congr_deriv ?_
      change 2 * r₀ * deriv E_var u' / (2 * G u') = r₀ * deriv E_var u' / G u'; ring
    have hG_d1_0 : HasDerivAt G c 0 :=
      hG_d1_ev.self_of_nhds.congr_deriv (by rw [hE_d1.deriv, hG0, mul_div_cancel_left₀ c hr₀.ne'])
    have hG_d2 : HasDerivAt (deriv G) (I₀ - c ^ 2 / r₀) 0 :=
      (((hE_d2.const_mul r₀).div hG_d1_0 (by rw [hG0]; exact hr₀.ne')).congr_of_eventuallyEq
        (hG_d1_ev.mono fun _ h ↦ h.deriv)).congr_deriv (by rw [hE_d1.deriv, hG0]; field_simp)
    let ψφ : ℝ → ℝ := fun u' ↦ Real.cosh (α * G u')
    have hψ_d1_ev : ∀ᶠ u' in 𝓝 (0 : ℝ),
        HasDerivAt ψφ (α * Real.sinh (α * G u') * deriv G u') u' := by
      filter_upwards [hG_d1_ev] with u' hu'
      have h := (Real.hasDerivAt_cosh (α * G u')).comp u' (hu'.const_mul α)
      refine h.congr_deriv ?_
      rw [← hu'.deriv]; ring
    have hψ_d2 : HasDerivAt (deriv ψφ)
        ((-κ) * Real.cosh (α * r₀) * c ^ 2 + α * Real.sinh (α * r₀) * (I₀ - c ^ 2 / r₀)) 0 := by
      have hsinh_d : HasDerivAt (fun u' ↦ α * Real.sinh (α * G u'))
          ((-κ) * Real.cosh (α * r₀) * c) 0 := by
        have h := ((Real.hasDerivAt_sinh (α * G 0)).comp (0 : ℝ) (hG_d1_0.const_mul α)).const_mul α
        refine h.congr_deriv ?_
        rw [hG0, ← hα_sq]; ring
      exact ((hsinh_d.mul hG_d2).congr_of_eventuallyEq
        (hψ_d1_ev.mono fun _ h ↦ h.deriv)).congr_deriv (by rw [hG0, hG_d1_0.deriv]; ring)
    refine ⟨ψφ, α * Real.sinh (α * G 0) * deriv G 0,
      (-κ) * Real.cosh (α * r₀) * c ^ 2 + α * Real.sinh (α * r₀) * (I₀ - c ^ 2 / r₀),
      by dsimp only [ψφ]; rw [hG0], Eventually.of_forall fun u' ↦ ?_,
      hψ_d1_ev.mono fun _ h ↦ h.differentiableAt, hψ_d1_ev.self_of_nhds, hψ_d2, ?_⟩
    · dsimp only [ψφ]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (mul_nonneg hα_pos.le dist_nonneg),
          abs_of_nonneg (mul_nonneg hα_pos.le (Real.sqrt_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hdist_le u') hα_pos.le)
    · dsimp only [ψφ]; rw [hG0]
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
          I₀ - c ^ 2 / r₀ ≤ (α * Real.cosh (α * r₀) / Real.sinh (α * r₀)) * (1 - c ^ 2))
        (mul_nonneg hα_pos.le hsinh_pos.le)
      have hsimp : α * Real.sinh (α * r₀) *
          ((α * Real.cosh (α * r₀) / Real.sinh (α * r₀)) * (1 - c ^ 2)) =
          (-κ) * Real.cosh (α * r₀) * (1 - c ^ 2) := by
        rw [← hα_sq]; field_simp [hsinh_pos.ne']
      linarith

end VariationalSupportInterior

/-! ### 3. Main Toponogov hinge comparison theorems for `K ≥ κ` (`κ ≤ 0`) -/

section Toponogov

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Toponogov's hinge comparison theorem for `K ≥ κ` with `κ < 0` (exponential-map form).**
On a complete boundaryless smooth Riemannian manifold `(M, g)` with sectional curvature `≥ κ`
everywhere (`κ < 0`), writing `α = √(-κ)`, every hinge formed by two unit-speed minimizing radial
geodesics `t ↦ exp_x (t • u)` on `[0, a]` and `s ↦ exp_x (s • v)` on `[0, b]` (`0 ≤ a`, `0 ≤ b`)
satisfies
`cosh (α * dist (exp_x (a • u)) (exp_x (b • v))) ≤
  cosh (α * a) * cosh (α * b) - sinh (α * a) * sinh (α * b) * ⟪u, v⟫`. -/
theorem toponogov_hinge_cosh_le_riemannianExp
    {κ : ℝ} (hκ : κ < 0)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      κ ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x : M} {u v : TangentSpace I x} {a b : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmin_a : dist x (riemannianExp I M x (a • u)) = a)
    (hmin_b : dist x (riemannianExp I M x (b • v)) = b) :
    Real.cosh (Real.sqrt (-κ) *
        dist (riemannianExp I M x (a • u)) (riemannianExp I M x (b • v))) ≤
      Real.cosh (Real.sqrt (-κ) * a) * Real.cosh (Real.sqrt (-κ) * b) -
        Real.sinh (Real.sqrt (-κ) * a) * Real.sinh (Real.sqrt (-κ) * b) * inner ℝ u v := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [hmin_b]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [dist_comm, hmin_a]
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  set α := Real.sqrt (-κ)
  have hα_sq : α ^ 2 = -κ := Real.sq_sqrt (neg_pos.mpr hκ).le
  let h₀ : ℝ → ℝ := fun s ↦
    Real.cosh (α * a) * Real.cosh (α * s) - Real.sinh (α * a) * Real.sinh (α * s) * inner ℝ u v
  let φ : ℝ → ℝ := fun s ↦
    Real.cosh (α * dist (riemannianExp I M x (a • u)) (riemannianExp I M x (s • v)))
  let w : ℝ → ℝ := fun s ↦ h₀ s - φ s
  have hw_cont : ContinuousOn w (Icc 0 b) := by
    have hexp : Continuous (riemannianExp I M x) := by
      rw [← continuousOn_univ, ← expDomain_eq_univ_of_completeSpace (I := I) x]
      exact continuousOn_riemannianExp x
    have hφ : Continuous φ := Real.continuous_cosh.comp
      (continuous_const.mul
        (continuous_const.dist (hexp.comp (continuous_id.smul continuous_const))))
    exact ((by dsimp only [h₀]; fun_prop : Continuous h₀).sub hφ).continuousOn
  have hw0 : w 0 = 0 := by
    dsimp only [w, φ, h₀]; rw [zero_smul, riemannianExp_zero, dist_comm, hmin_a]; simp
  have hsupp : ∀ s₀ ∈ Ioo 0 b, ∃ (ψ : ℝ → ℝ) (d₁ d₂ : ℝ),
      ψ 0 = w s₀ ∧ (∀ᶠ u' in 𝓝 (0 : ℝ), ψ u' ≤ w (s₀ + u')) ∧
      (∀ᶠ u' in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ u') ∧
      HasDerivAt ψ d₁ 0 ∧ HasDerivAt (deriv ψ) d₂ 0 ∧ 0 ≤ d₂ + κ * ψ 0 := fun s₀ _ ↦ by
    obtain ⟨ψφ, d₁, d₂, h0, hle, hdiff, hd1, hd2, hineq⟩ :=
      exists_upper_support_interior_of_neg hκ hK (u := u) (a := a) hv s₀
    let ψ : ℝ → ℝ := fun u' ↦ h₀ (s₀ + u') - ψφ u'
    let h' : ℝ → ℝ := fun u' ↦ Real.cosh (α * a) * (α * Real.sinh (α * (u' + s₀))) -
      Real.sinh (α * a) * (α * Real.cosh (α * (u' + s₀))) * inner ℝ u v
    have hh_shift_d1 : ∀ u', HasDerivAt (fun t ↦ h₀ (s₀ + t)) (h' u') u' := fun u' ↦ by
      rw [show (fun t ↦ h₀ (s₀ + t)) = fun t ↦ Real.cosh (α * a) * Real.cosh (α * (t + s₀)) -
          Real.sinh (α * a) * Real.sinh (α * (t + s₀)) * inner ℝ u v by
        funext t; dsimp only [h₀]; ring_nf]
      exact ((hasDerivAt_cosh_affine α s₀ u').const_mul (Real.cosh (α * a))).sub
        (((hasDerivAt_sinh_affine α s₀ u').const_mul (Real.sinh (α * a))).mul_const (inner ℝ u v))
    have hh_shift_d2 : HasDerivAt h' ((-κ) * h₀ s₀) 0 := by
      have hc := ((hasDerivAt_sinh_affine α s₀ 0).const_mul α).const_mul (Real.cosh (α * a))
      have hs := (((hasDerivAt_cosh_affine α s₀ 0).const_mul α).const_mul
        (Real.sinh (α * a))).mul_const (inner ℝ u v)
      refine (hc.sub hs).congr_deriv ?_; dsimp only [h₀]; rw [zero_add, ← hα_sq]; ring
    have hψ_deriv_ev : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun u' ↦ h' u' - deriv ψφ u' := by
      filter_upwards [hdiff] with u' hu'; exact ((hh_shift_d1 u').sub hu'.hasDerivAt).deriv
    refine ⟨ψ, h' 0 - d₁, (-κ) * h₀ s₀ - d₂, by dsimp only [ψ, w]; rw [h0, add_zero],
      hle.mono fun u' hu' ↦ by dsimp only [ψ, w]; linarith,
      hdiff.mono fun u' hu' ↦ (hh_shift_d1 u').differentiableAt.sub hu',
      (hh_shift_d1 0).sub hd1, (hh_shift_d2.sub hd2).congr_of_eventuallyEq hψ_deriv_ev,
      by dsimp only [ψ]; rw [add_zero]; linarith⟩
  have hwb := nonneg_of_lower_support_second_deriv_add_mul_nonneg_of_neg hκ hb_pos hw_cont hw0
    (exists_lower_support_at_zero_of_neg (v := v) hu ha_pos hκ) hsupp
  dsimp only [w, φ, h₀] at hwb
  linarith

private theorem eq_riemannianExp_and_dist_of_isGeodesicCurveOnFrom
    {x : M} {u : TangentSpace I x} {γ : ℝ → M} {a : ℝ} (ha : 0 < a)
    (hγ : IsGeodesicCurveOnFrom I γ (Icc 0 a) x u) (hu : ‖u‖ = 1)
    (hγ_min : pathELength I γ 0 a = ENNReal.ofReal (dist x (γ a))) :
    γ a = riemannianExp I M x (a • u) ∧ dist x (riemannianExp I M x (a • u)) = a := by
  have hJ := geodesicInterval_eq_univ_of_completeSpace (I := I) x u
  have hγ_eq : EqOn (maximalGeodesic I M x u) γ (Icc 0 a) :=
    hγ.eqOn_maximalGeodesic_of_subset isPreconnected_Icc (hJ ▸ subset_univ _)
  have hγa : γ a = riemannianExp I M x (a • u) :=
    (hγ_eq ⟨ha.le, le_rfl⟩).symm.trans (riemannianExp_smul x u a).symm
  have hvel : ‖curveVelocityWithin I γ (Icc 0 a) 0‖ = 1 := by
    simpa only [hu] using congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hγ.initial_eq
  have hlen : pathELength I γ 0 a = ENNReal.ofReal a := by
    rw [hγ.isGeodesicCurveOn.pathELength_eq isPreconnected_Icc ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩
      ⟨le_rfl, ha.le⟩, ← ofReal_norm, hvel, ENNReal.ofReal_one, one_mul, sub_zero]
  refine ⟨hγa, ?_⟩
  rw [← hγa]
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg ha.le).mp (hγ_min.symm.trans hlen)

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem isGeodesicCurveOnFrom_unit_of_isGeodesicCurveOn
    {x : M} {γ : ℝ → M} {a : ℝ} (ha : 0 < a)
    (hγ : IsGeodesicCurveOn I γ (Icc 0 a)) (hγ0 : γ 0 = x)
    (hγ_unit : ‖curveVelocityWithin I γ (Icc 0 a) 0‖ = 1) :
    IsGeodesicCurveOnFrom I γ (Icc 0 a) x
        (tangentSpaceCast I (γ 0) x (curveVelocityWithin I γ (Icc 0 a) 0)) ∧
      ‖tangentSpaceCast I (γ 0) x (curveVelocityWithin I γ (Icc 0 a) 0)‖ = 1 := by
  have hfrom : IsGeodesicCurveOnFrom I γ (Icc 0 a) x
      (tangentSpaceCast I (γ 0) x (curveVelocityWithin I γ (Icc 0 a) 0)) :=
    ⟨hγ, ⟨le_rfl, ha.le⟩, TotalSpace.ext hγ0 (TauCeti.heq_tangentSpaceCast hγ0 _).symm⟩
  have hu : ‖tangentSpaceCast I (γ 0) x (curveVelocityWithin I γ (Icc 0 a) 0)‖ = 1 := by
    have h := congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hfrom.initial_eq
    simpa only [hγ_unit] using h.symm
  exact ⟨hfrom, hu⟩

/-- **Toponogov's hinge comparison theorem for `K ≥ κ` (`κ < 0`, initial-data geodesic form).**
For unit-speed minimizing geodesic segments `γ` on `[0, a]` and `σ` on `[0, b]` (`0 < a`, `0 < b`)
with initial data `(x, u)` and `(x, v)`,
`cosh (√(-κ) * dist (γ a) (σ b)) ≤ cosh (√(-κ) * a) * cosh (√(-κ) * b) -
sinh (√(-κ) * a) * sinh (√(-κ) * b) * ⟪u, v⟫`. -/
theorem toponogov_hinge_cosh_le_of_isGeodesicCurveOnFrom
    {κ : ℝ} (hκ : κ < 0)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      κ ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x : M} {u v : TangentSpace I x} {γ σ : ℝ → M} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hγ : IsGeodesicCurveOnFrom I γ (Icc 0 a) x u) (hu : ‖u‖ = 1)
    (hγ_min : pathELength I γ 0 a = ENNReal.ofReal (dist x (γ a)))
    (hσ : IsGeodesicCurveOnFrom I σ (Icc 0 b) x v) (hv : ‖v‖ = 1)
    (hσ_min : pathELength I σ 0 b = ENNReal.ofReal (dist x (σ b))) :
    Real.cosh (Real.sqrt (-κ) * dist (γ a) (σ b)) ≤
      Real.cosh (Real.sqrt (-κ) * a) * Real.cosh (Real.sqrt (-κ) * b) -
        Real.sinh (Real.sqrt (-κ) * a) * Real.sinh (Real.sqrt (-κ) * b) * inner ℝ u v := by
  obtain ⟨hγa, hmin_a⟩ := eq_riemannianExp_and_dist_of_isGeodesicCurveOnFrom ha hγ hu hγ_min
  obtain ⟨hσb, hmin_b⟩ := eq_riemannianExp_and_dist_of_isGeodesicCurveOnFrom hb hσ hv hσ_min
  rw [hγa, hσb]
  exact toponogov_hinge_cosh_le_riemannianExp hκ hK hu hv ha.le hb.le hmin_a hmin_b

/-- **Toponogov's hinge comparison theorem for `K ≥ κ` (`κ < 0`, geodesic-segment form).**
On a complete boundaryless smooth Riemannian manifold `(M, g)` with sectional curvature `≥ κ`
everywhere (`κ < 0`), let `γ` on `[0, a]` (`0 < a`) and `σ` on `[0, b]` (`0 < b`) be unit-speed
minimizing geodesics starting at `x` with endpoints `p = γ a` and `q = σ b`. Then
`cosh (√(-κ) * dist p q) ≤ cosh (√(-κ) * a) * cosh (√(-κ) * b) -
sinh (√(-κ) * a) * sinh (√(-κ) * b) * ⟪u₀, v₀⟫`,
where `u₀` and `v₀` are the initial velocities of `γ` and `σ` cast to `TangentSpace I x`. -/
theorem toponogov_hinge_cosh_le_of_sectionalCurvature_ge
    {κ : ℝ} (hκ : κ < 0)
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      κ ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x p q : M} {γ σ : ℝ → M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : IsGeodesicCurveOn I γ (Icc 0 a)) (hγ0 : γ 0 = x) (hγa : γ a = p)
    (hγ_unit : ‖curveVelocityWithin I γ (Icc 0 a) 0‖ = 1)
    (hγ_min : pathELength I γ 0 a = ENNReal.ofReal (dist x p))
    (hσ : IsGeodesicCurveOn I σ (Icc 0 b)) (hσ0 : σ 0 = x) (hσb : σ b = q)
    (hσ_unit : ‖curveVelocityWithin I σ (Icc 0 b) 0‖ = 1)
    (hσ_min : pathELength I σ 0 b = ENNReal.ofReal (dist x q)) :
    Real.cosh (Real.sqrt (-κ) * dist p q) ≤
      Real.cosh (Real.sqrt (-κ) * a) * Real.cosh (Real.sqrt (-κ) * b) -
        Real.sinh (Real.sqrt (-κ) * a) * Real.sinh (Real.sqrt (-κ) * b) *
          inner ℝ (tangentSpaceCast I (γ 0) x (curveVelocityWithin I γ (Icc 0 a) 0))
            (tangentSpaceCast I (σ 0) x (curveVelocityWithin I σ (Icc 0 b) 0)) := by
  obtain ⟨hγ_from, hu⟩ := isGeodesicCurveOnFrom_unit_of_isGeodesicCurveOn ha hγ hγ0 hγ_unit
  obtain ⟨hσ_from, hv⟩ := isGeodesicCurveOnFrom_unit_of_isGeodesicCurveOn hb hσ hσ0 hσ_unit
  rw [← hγa, ← hσb]
  exact toponogov_hinge_cosh_le_of_isGeodesicCurveOnFrom hκ hK ha hb hγ_from hu
    (hγa ▸ hγ_min) hσ_from hv (hσb ▸ hσ_min)

private theorem tendsto_sinh_mul_div_nhdsGT (t : ℝ) :
    Tendsto (fun α : ℝ ↦ Real.sinh (α * t) / α) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
  have hd : HasDerivAt (fun α : ℝ ↦ Real.sinh (α * t)) t 0 := by
    have h := (Real.hasDerivAt_sinh (0 * t)).comp (0 : ℝ) ((hasDerivAt_id' 0).mul_const t)
    exact h.congr_deriv (by simp)
  have hslope' : Tendsto (fun α : ℝ ↦ Real.sinh (α * t) / α) (𝓝[≠] (0 : ℝ)) (𝓝 t) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr' (Eventually.of_forall fun α ↦ by
      simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul])
  exact hslope'.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)

/-- **Toponogov's hinge comparison theorem for `K ≥ 0` (exponential-map form).** On a complete
boundaryless smooth Riemannian manifold `(M, g)` with nonnegative sectional curvature everywhere,
every hinge formed by two unit-speed minimizing radial geodesics `t ↦ exp_x (t • u)` on `[0, a]`
and `s ↦ exp_x (s • v)` on `[0, b]` (`0 ≤ a`, `0 ≤ b`) satisfies
`dist (exp_x (a • u)) (exp_x (b • v)) ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * ⟪u, v⟫`. -/
theorem toponogov_hinge_sq_le_riemannianExp
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      0 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x : M} {u v : TangentSpace I x} {a b : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmin_a : dist x (riemannianExp I M x (a • u)) = a)
    (hmin_b : dist x (riemannianExp I M x (b • v)) = b) :
    dist (riemannianExp I M x (a • u)) (riemannianExp I M x (b • v)) ^ 2 ≤
      a ^ 2 + b ^ 2 - 2 * a * b * inner ℝ u v := by
  set d := dist (riemannianExp I M x (a • u)) (riemannianExp I M x (b • v))
  have hcosh_sub (t : ℝ) : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
    have h := Real.cosh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    linarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
  have hineq : ∀ α ∈ Ioi (0 : ℝ),
      2 * (Real.sinh (α * d / 2) / α) ^ 2 ≤
        2 * (Real.sinh (α * a / 2) / α) ^ 2 * Real.cosh (α * b) +
          2 * (Real.sinh (α * b / 2) / α) ^ 2 -
          (Real.sinh (α * a) / α) * (Real.sinh (α * b) / α) * inner ℝ u v := fun α hα ↦ by
    have hκ : -(α ^ 2) < 0 := neg_lt_zero.mpr (pow_pos hα 2)
    have htop := toponogov_hinge_cosh_le_riemannianExp hκ
      (fun y w₁ w₂ huv ↦ hκ.le.trans (hK y w₁ w₂ huv)) hu hv ha hb hmin_a hmin_b
    change Real.cosh (Real.sqrt (-(-(α ^ 2))) * d) ≤ _ at htop
    rw [neg_neg, Real.sqrt_sq hα.le] at htop
    have hid : Real.cosh (α * a) * Real.cosh (α * b) - 1 =
        (Real.cosh (α * a) - 1) * Real.cosh (α * b) + (Real.cosh (α * b) - 1) := by ring
    have hd_sub := hcosh_sub (α * d)
    have ha_sub := hcosh_sub (α * a)
    have hb_sub := hcosh_sub (α * b)
    have hsub : 2 * Real.sinh (α * d / 2) ^ 2 ≤
        2 * Real.sinh (α * a / 2) ^ 2 * Real.cosh (α * b) + 2 * Real.sinh (α * b / 2) ^ 2 -
          Real.sinh (α * a) * Real.sinh (α * b) * inner ℝ u v := by
      rw [ha_sub, hb_sub] at hid
      linarith
    have hdiv := div_le_div_of_nonneg_right hsub (pow_pos hα 2).le
    have hlhs : 2 * Real.sinh (α * d / 2) ^ 2 / α ^ 2 =
        2 * (Real.sinh (α * d / 2) / α) ^ 2 := by ring
    have hrhs : (2 * Real.sinh (α * a / 2) ^ 2 * Real.cosh (α * b) +
        2 * Real.sinh (α * b / 2) ^ 2 -
        Real.sinh (α * a) * Real.sinh (α * b) * inner ℝ u v) / α ^ 2 =
        2 * (Real.sinh (α * a / 2) / α) ^ 2 * Real.cosh (α * b) +
        2 * (Real.sinh (α * b / 2) / α) ^ 2 -
        (Real.sinh (α * a) / α) * (Real.sinh (α * b) / α) * inner ℝ u v := by ring
    rwa [hlhs, hrhs] at hdiv
  have ht_d : Tendsto (fun α : ℝ ↦ 2 * (Real.sinh (α * d / 2) / α) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (d / 2) ^ 2)) := by
    simpa only [mul_div_assoc'] using
      tendsto_const_nhds.mul ((tendsto_sinh_mul_div_nhdsGT (d / 2)).pow 2)
  have ht_rhs : Tendsto (fun α : ℝ ↦
      2 * (Real.sinh (α * a / 2) / α) ^ 2 * Real.cosh (α * b) +
        2 * (Real.sinh (α * b / 2) / α) ^ 2 -
        (Real.sinh (α * a) / α) * (Real.sinh (α * b) / α) * inner ℝ u v)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (a / 2) ^ 2 * 1 + 2 * (b / 2) ^ 2 - a * b * inner ℝ u v)) := by
    have hcosh : Tendsto (fun α : ℝ ↦ Real.cosh (α * b)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun α : ℝ ↦ Real.cosh (α * b)) := by fun_prop
      simpa only [zero_mul, Real.cosh_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_div_assoc'] using
      ((((((tendsto_sinh_mul_div_nhdsGT (a / 2)).pow 2).const_mul 2).mul hcosh).add
        (((tendsto_sinh_mul_div_nhdsGT (b / 2)).pow 2).const_mul 2)).sub
        (((tendsto_sinh_mul_div_nhdsGT a).mul (tendsto_sinh_mul_div_nhdsGT b)).mul_const
          (inner ℝ u v)))
  have hlim : 2 * (d / 2) ^ 2 ≤ 2 * (a / 2) ^ 2 * 1 + 2 * (b / 2) ^ 2 - a * b * inner ℝ u v :=
    le_of_tendsto_of_tendsto ht_d ht_rhs
      ((eventually_mem_of_tendsto_nhdsWithin (s := Ioi 0) tendsto_id).mono hineq)
  linarith

/-- **Toponogov's hinge comparison theorem for `K ≥ 0` (initial-data geodesic form).** For
unit-speed minimizing geodesic segments `γ` on `[0, a]` and `σ` on `[0, b]` (`0 < a`, `0 < b`) with
initial data `(x, u)` and `(x, v)`,
`dist (γ a) (σ b) ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * ⟪u, v⟫`. -/
theorem toponogov_hinge_sq_le_of_isGeodesicCurveOnFrom
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      0 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x : M} {u v : TangentSpace I x} {γ σ : ℝ → M} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hγ : IsGeodesicCurveOnFrom I γ (Icc 0 a) x u) (hu : ‖u‖ = 1)
    (hγ_min : pathELength I γ 0 a = ENNReal.ofReal (dist x (γ a)))
    (hσ : IsGeodesicCurveOnFrom I σ (Icc 0 b) x v) (hv : ‖v‖ = 1)
    (hσ_min : pathELength I σ 0 b = ENNReal.ofReal (dist x (σ b))) :
    dist (γ a) (σ b) ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * inner ℝ u v := by
  obtain ⟨hγa, hmin_a⟩ := eq_riemannianExp_and_dist_of_isGeodesicCurveOnFrom ha hγ hu hγ_min
  obtain ⟨hσb, hmin_b⟩ := eq_riemannianExp_and_dist_of_isGeodesicCurveOnFrom hb hσ hv hσ_min
  rw [hγa, hσb]
  exact toponogov_hinge_sq_le_riemannianExp hK hu hv ha.le hb.le hmin_a hmin_b

/-- **Toponogov's hinge comparison theorem for `K ≥ 0` (geodesic-segment form).** On a complete
boundaryless smooth Riemannian manifold `(M, g)` with nonnegative sectional curvature everywhere,
let `γ` on `[0, a]` (`0 < a`) and `σ` on `[0, b]` (`0 < b`) be unit-speed minimizing geodesics
starting at `x` with endpoints `p = γ a` and `q = σ b`. Then
`dist p q ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * ⟪u₀, v₀⟫`, where `u₀` and `v₀` are the initial
velocities of `γ` and `σ` cast to `TangentSpace I x`. -/
theorem toponogov_hinge_sq_le_of_sectionalCurvature_ge_zero
    (hK : ∀ (y : M) (w₁ w₂ : TangentSpace I y), LinearIndependent ℝ ![w₁, w₂] →
      0 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y w₁ w₂)
    {x p q : M} {γ σ : ℝ → M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : IsGeodesicCurveOn I γ (Icc 0 a)) (hγ0 : γ 0 = x) (hγa : γ a = p)
    (hγ_unit : ‖curveVelocityWithin I γ (Icc 0 a) 0‖ = 1)
    (hγ_min : pathELength I γ 0 a = ENNReal.ofReal (dist x p))
    (hσ : IsGeodesicCurveOn I σ (Icc 0 b)) (hσ0 : σ 0 = x) (hσb : σ b = q)
    (hσ_unit : ‖curveVelocityWithin I σ (Icc 0 b) 0‖ = 1)
    (hσ_min : pathELength I σ 0 b = ENNReal.ofReal (dist x q)) :
    dist p q ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b *
      inner ℝ (tangentSpaceCast I (γ 0) x (curveVelocityWithin I γ (Icc 0 a) 0))
        (tangentSpaceCast I (σ 0) x (curveVelocityWithin I σ (Icc 0 b) 0)) := by
  obtain ⟨hγ_from, hu⟩ := isGeodesicCurveOnFrom_unit_of_isGeodesicCurveOn ha hγ hγ0 hγ_unit
  obtain ⟨hσ_from, hv⟩ := isGeodesicCurveOnFrom_unit_of_isGeodesicCurveOn hb hσ hσ0 hσ_unit
  rw [← hγa, ← hσb]
  exact toponogov_hinge_sq_le_of_isGeodesicCurveOnFrom hK ha hb hγ_from hu
    (hγa ▸ hγ_min) hσ_from hv (hσb ▸ hσ_min)

end Toponogov

/-! ### 4. Flat equality and hyperbolic sharpness witnesses -/

section SharpnessWitness

/-- **Flat Euclidean equality witness for Toponogov's `K ≥ 0` comparison.** On
`EuclideanSpace ℝ (Fin 2)` (`K ≡ 0`), every hinge attains exact equality in the Euclidean law of
cosines. -/
theorem riemannianExp_hinge_sq_eq_euclideanSpace
    (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (a b : ℝ) :
    dist (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x (a • u))
        (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x (b • v)) ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 - 2 * a * b * inner ℝ u v := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace x u
  let v₀ : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace x v
  have hfu : NormedSpace.fromTangentSpace x (a • u) = a • u₀ := rfl
  have hfv : NormedSpace.fromTangentSpace x (b • v) = b • v₀ := rfl
  have hnu : ‖u₀‖ = ‖u‖ := (norm_tangentSpace_vectorSpace (x := x) (v := u)).symm
  have hnv : ‖v₀‖ = ‖v‖ := (norm_tangentSpace_vectorSpace (x := x) (v := v)).symm
  have huv : inner ℝ u₀ v₀ = inner ℝ u v := rfl
  rw [riemannianExp_model_space, riemannianExp_model_space, hfu, hfv, dist_eq_norm,
    add_sub_add_left_eq_sub, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, hnu, hnv, huv]
  ring_nf
  simp only [sq_abs]
  ring

private theorem abs_log_height_sub_le_riemannianDist_upperHalfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : UpperHalfSpace E) :
    let _ : MetricSpace (UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
    |Real.log (UpperHalfSpace.height p) - Real.log (UpperHalfSpace.height q)| ≤ dist p q := by
  intro hMS
  let P := WithLp 2 (E × ℝ)
  let J := 𝓘(ℝ, P)
  have hed : ENNReal.ofReal
      |Real.log (UpperHalfSpace.height p) - Real.log (UpperHalfSpace.height q)| ≤
      Manifold.riemannianEDist J p q := by
    refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    let c : ℝ → P := UpperHalfSpace.coe ∘ γ
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, P) 1 c (Icc 0 1) :=
      ((UpperHalfSpace.contMDiff_coe (E := E)).of_le le_top).comp_contMDiffOn hγ
    have hc_diff : ContDiffOn ℝ 1 c (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hc
    let hFn : ℝ → ℝ := UpperHalfSpace.height ∘ γ
    have hh_eq : hFn = (WithLp.sndL 2 ℝ E ℝ) ∘ c := by
      ext t; exact (UpperHalfSpace.snd_coe (γ t)).symm
    have hh_diff : ContDiffOn ℝ 1 hFn (Icc 0 1) := by
      rw [hh_eq]; exact (WithLp.sndL 2 ℝ E ℝ).contDiff.comp_contDiffOn hc_diff
    let g : ℝ → ℝ := fun t ↦ Real.log (hFn t)
    let v : ℝ → ℝ := fun t ↦ derivWithin hFn (Icc 0 1) t / hFn t
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      Real.continuousOn_log.comp hh_diff.continuousOn fun t _ ↦
        (UpperHalfSpace.height_pos (γ t)).ne'
    have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (v t) t := fun t ht ↦ by
      have ht_d : HasDerivAt hFn (derivWithin hFn (Icc 0 1) t) t := by
        have hd :=
          (hh_diff.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
        have hnhds := hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        simpa only [hnhds.deriv] using hnhds
      have hcomp := (Real.hasDerivAt_log (UpperHalfSpace.height_pos (γ t)).ne').comp t ht_d
      exact hcomp.congr_deriv (inv_mul_eq_div _ _)
    have hv_cont : ContinuousOn v (Icc 0 1) :=
      (hh_diff.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).div
        hh_diff.continuousOn fun t _ ↦ (UpperHalfSpace.height_pos (γ t)).ne'
    have hftc : g 1 - g 0 = ∫ t in (0 : ℝ)..1, v t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hg_deriv
        (hv_cont.intervalIntegrable_of_Icc zero_le_one)).symm
    have hg0 : g 0 = Real.log (UpperHalfSpace.height p) := by
      change Real.log (UpperHalfSpace.height (γ 0)) = _; rw [hγ0]
    have hg1 : g 1 = Real.log (UpperHalfSpace.height q) := by
      change Real.log (UpperHalfSpace.height (γ 1)) = _; rw [hγ1]
    have habs_int : |Real.log (UpperHalfSpace.height p) - Real.log (UpperHalfSpace.height q)| ≤
        ∫ t in (0 : ℝ)..1, |v t| := by
      rw [← hg0, ← hg1, abs_sub_comm, hftc]
      exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have hofReal_int : ENNReal.ofReal (∫ t in (0 : ℝ)..1, |v t|) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |v t| := by
      have hv_int := hv_cont.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (hv_int.1.mono_set Ioo_subset_Ioc_self)
          (Eventually.of_forall fun t ↦ abs_nonneg (v t))]
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    refine (ENNReal.ofReal_le_ofReal habs_int).trans ?_
    rw [hofReal_int]
    refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo
      (Eventually.of_forall fun t ht ↦ ?_)
    have hext : extChartAt J (γ t) ∘ γ = c := by
      ext1 s; rw [Function.comp_apply, extChartAt_coe, Function.comp_apply,
        modelWithCornersSelf_coe, id_eq, UpperHalfSpace.chartAt_apply]; rfl
    have hvel : Manifold.curveVelocity J γ t = derivWithin c (Icc 0 1) t := by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t :=
        (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
      have hdv := Manifold.derivWithin_extChartAt_comp_curve hmd.mdifferentiableWithinAt
        (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self ht))
      rw [hext] at hdv
      rw [← Manifold.curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), ← hdv]
    have hv_bound : |v t| ≤ ‖derivWithin c (Icc 0 1) t‖ / hFn t := by
      have hd_snd : derivWithin hFn (Icc 0 1) t = (derivWithin c (Icc 0 1) t).snd := by
        have hc_t := hc_diff.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)
        have hcomp :=
          (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t hc_t.hasDerivWithinAt
        rw [← hh_eq] at hcomp
        exact hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self ht))
      have hsnd_le : |(derivWithin c (Icc 0 1) t).snd| ≤ ‖derivWithin c (Icc 0 1) t‖ := by
        have hsq : (derivWithin c (Icc 0 1) t).snd ^ 2 ≤ ‖derivWithin c (Icc 0 1) t‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg ‖(derivWithin c (Icc 0 1) t).fst‖]
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      dsimp only [v]
      have hpos : 0 < hFn t := UpperHalfSpace.height_pos (γ t)
      rw [abs_div, abs_of_pos hpos, hd_snd]
      exact div_le_div_of_nonneg_right hsnd_le hpos.le
    have hnorm_eq : ‖derivWithin c (Icc 0 1) t‖ / hFn t =
        ‖mfderiv 𝓘(ℝ, ℝ) J γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ := by
      rw [← hvel, UpperHalfSpace.norm_def, Manifold.curveVelocity_apply]; rfl
    change ENNReal.ofReal |v t| ≤ ‖mfderiv 𝓘(ℝ, ℝ) J γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ
    rw [← ofReal_norm, ← hnorm_eq]
    exact ENNReal.ofReal_le_ofReal hv_bound
  have hed' : ENNReal.ofReal
      |Real.log (UpperHalfSpace.height p) - Real.log (UpperHalfSpace.height q)| ≤
      edist p q := hed
  rw [dist_edist]
  exact (ENNReal.ofReal_le_iff_le_toReal (edist_ne_top p q)).mp hed'

private theorem exists_upperHalfSpace_orthogonal_hinge_lower_bound (a : ℝ) (ha : 0 < a) :
    let _ : MetricSpace (UpperHalfSpace ℝ) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)
    ∃ (x : UpperHalfSpace ℝ) (u v : TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
      dist x (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (a • u)) = a ∧
      dist x (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (a • v)) = a ∧
      a + Real.log (Real.cosh a) ≤
        dist (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (a • u))
          (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (a • v)) := by
  intro hMS
  let P := WithLp 2 (ℝ × ℝ)
  let J := 𝓘(ℝ, P)
  let x : UpperHalfSpace ℝ := upperHalfSpaceOrigin ℝ
  let u₀ : P := WithLp.toLp 2 (0, 1)
  let v₀ : P := WithLp.toLp 2 (1, 0)
  let u : TangentSpace J x := (tangentSpaceCastModel J x).symm u₀
  let v : TangentSpace J x := (tangentSpaceCastModel J x).symm v₀
  have hx_h : UpperHalfSpace.height x = 1 := height_upperHalfSpaceOrigin ℝ
  have hu₀_norm : ‖u₀‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [u₀]
  have hv₀_norm : ‖v₀‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [v₀]
  have hcast_u : tangentSpaceCastModel J x u = u₀ := (tangentSpaceCastModel J x).apply_symm_apply u₀
  have hcast_v : tangentSpaceCastModel J x v = v₀ := (tangentSpaceCastModel J x).apply_symm_apply v₀
  have hu : ‖u‖ = 1 := by
    rw [UpperHalfSpace.norm_def, hx_h, div_one]
    change ‖tangentSpaceCastModel J x u‖ = 1; rw [hcast_u, hu₀_norm]
  have hv : ‖v‖ = 1 := by
    rw [UpperHalfSpace.norm_def, hx_h, div_one]
    change ‖tangentSpaceCastModel J x v‖ = 1; rw [hcast_v, hv₀_norm]
  have huv : inner ℝ u v = 0 := by
    rw [UpperHalfSpace.inner_def, hx_h, one_pow, div_one]
    change inner ℝ (tangentSpaceCastModel J x u) (tangentSpaceCastModel J x v) = 0
    rw [hcast_u, hcast_v, WithLp.prod_inner_apply]; simp [u₀, v₀]
  have hU := isNormalDomain_univ_upperHalfSpace (E := ℝ)
  have hmin : ∀ w : TangentSpace J x, ‖w‖ = 1 →
      dist x (riemannianExp J (UpperHalfSpace ℝ) x (a • w)) = a := fun w hw ↦ by
    let w' : TangentSpace J (upperHalfSpaceOrigin ℝ) := w
    have hball : a • w' ∈ Metric.ball 0 (a + 1) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ha.le, show ‖w'‖ = 1 from hw]; linarith
    have hd := hU.dist_riemannianExp_eq_of_mem_ball (r := a + 1) (subset_univ _) hball
    rw [norm_smul, Real.norm_of_nonneg ha.le, show ‖w'‖ = 1 from hw, mul_one] at hd
    exact hd
  refine ⟨x, u, v, hu, hv, huv, hmin u hu, hmin v hv, ?_⟩
  set p := riemannianExp J (UpperHalfSpace ℝ) x (a • u)
  set q := riemannianExp J (UpperHalfSpace ℝ) x (a • v)
  have hcoe_p := coe_riemannianExp_upperHalfSpace (a • u)
  have hcoe_q := coe_riemannianExp_upperHalfSpace (a • v)
  have hp_w : tangentSpaceCastModel J x (a • u) = a • u₀ := by rw [map_smul, hcast_u]
  have hq_w : tangentSpaceCastModel J x (a • v) = a • v₀ := by rw [map_smul, hcast_v]
  have hnw_u : ‖a • u₀‖ = a := by rw [norm_smul, Real.norm_of_nonneg ha.le, hu₀_norm, mul_one]
  have hnw_v : ‖a • v₀‖ = a := by rw [norm_smul, Real.norm_of_nonneg ha.le, hv₀_norm, mul_one]
  have hcos : curvatureCosine (-(a ^ 2)) 1 = Real.cosh a := by
    rw [curvatureCosine_of_neg (neg_lt_zero.mpr (pow_pos ha 2)),
      neg_neg, Real.sqrt_sq ha.le, mul_one]
  have hsin : curvatureSine (-(a ^ 2)) 1 = Real.sinh a / a := by
    rw [curvatureSine_of_neg (neg_lt_zero.mpr (pow_pos ha 2)), neg_neg, Real.sqrt_sq ha.le, mul_one]
  have hp_h : UpperHalfSpace.height p = Real.exp a := by
    rw [← UpperHalfSpace.snd_coe]
    have h1 := congrArg WithLp.snd hcoe_p
    change (p : P).snd = _ at h1
    rw [hp_w, hnw_u] at h1
    have hden : Real.cosh a - (a • u₀).snd * (Real.sinh a / a) = Real.exp (-a) := by
      have hus : (a • u₀).snd = a := by change a * u₀.snd = a; simp [u₀]
      rw [hus, mul_div_cancel₀ _ ha.ne', Real.cosh_eq, Real.sinh_eq]; ring
    rw [h1]
    simp only [WithLp.toLp_snd, hcos, hsin, hden, Real.exp_neg, one_div, inv_inv]
  have hq_h : UpperHalfSpace.height q = (Real.cosh a)⁻¹ := by
    rw [← UpperHalfSpace.snd_coe]
    have h1 := congrArg WithLp.snd hcoe_q
    change (q : P).snd = _ at h1
    rw [hq_w, hnw_v] at h1
    have hvs : (a • v₀).snd = 0 := by change a * v₀.snd = 0; simp [v₀]
    rw [h1]; simp only [WithLp.toLp_snd, hcos, hvs, zero_mul, sub_zero, one_div]
  have hlog := abs_log_height_sub_le_riemannianDist_upperHalfSpace p q
  rw [hp_h, hq_h, Real.log_exp, Real.log_inv, sub_neg_eq_add] at hlog
  have hnn : 0 ≤ a + Real.log (Real.cosh a) :=
    add_nonneg ha.le (Real.log_nonneg (Real.one_le_cosh a))
  exact (abs_of_nonneg hnn) ▸ hlog

/-- **Sharpness of `K ≥ 0` on hyperbolic upper half-space (`K ≡ -1`).** On `UpperHalfSpace ℝ`,
the orthogonal hinge at `(0, 1)` of leg lengths `2` strictly violates the Euclidean `K ≥ 0` hinge
comparison bound. -/
theorem exists_hinge_sq_gt_riemannianExp_upperHalfSpace :
    let _ : MetricSpace (UpperHalfSpace ℝ) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)
    ∃ (x : UpperHalfSpace ℝ)
      (u v : TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x) (a b : ℝ),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < a ∧ 0 < b ∧
      dist x (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (a • u)) = a ∧
      dist x (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (b • v)) = b ∧
      a ^ 2 + b ^ 2 - 2 * a * b * inner ℝ u v <
        dist (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (a • u))
          (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (b • v)) ^ 2 := by
  intro hMS
  obtain ⟨x, u, v, hu, hv, huv, hmin_a, hmin_b, hd_ge⟩ :=
    exists_upperHalfSpace_orthogonal_hinge_lower_bound 2 zero_lt_two
  refine ⟨x, u, v, 2, 2, hu, hv, zero_lt_two, zero_lt_two, hmin_a, hmin_b, ?_⟩
  rw [huv, mul_zero, sub_zero]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hcosh2 : Real.exp 1 < Real.cosh 2 := by
    rw [Real.cosh_eq, show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    have hpos : 0 < Real.exp (-2) := Real.exp_pos _
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hlog2 : 1 < Real.log (Real.cosh 2) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hcosh2
  nlinarith

/-- **Sharpness of curvature lower bound `κ` in hyperbolic Toponogov comparison.** On
`UpperHalfSpace ℝ` (`K ≡ -1`), the orthogonal hinge at `(0, 1)` of leg lengths `4` strictly
violates the `K ≥ -1/4` (`α = 1/2`) Toponogov comparison bound. -/
theorem exists_hinge_cosh_gt_riemannianExp_upperHalfSpace :
    let _ : MetricSpace (UpperHalfSpace ℝ) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ)
    ∃ (x : UpperHalfSpace ℝ)
      (u v : TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x) (a b : ℝ),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 < a ∧ 0 < b ∧
      dist x (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (a • u)) = a ∧
      dist x (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (b • v)) = b ∧
      Real.cosh (Real.sqrt (-((-1 / 4 : ℝ))) * a) *
          Real.cosh (Real.sqrt (-((-1 / 4 : ℝ))) * b) -
        Real.sinh (Real.sqrt (-((-1 / 4 : ℝ))) * a) *
          Real.sinh (Real.sqrt (-((-1 / 4 : ℝ))) * b) * inner ℝ u v <
        Real.cosh (Real.sqrt (-((-1 / 4 : ℝ))) *
          dist (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (a • u))
            (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x (b • v))) := by
  intro hMS
  obtain ⟨x, u, v, hu, hv, huv, hmin_a, hmin_b, hd_ge⟩ :=
    exists_upperHalfSpace_orthogonal_hinge_lower_bound 4 (by norm_num)
  refine ⟨x, u, v, 4, 4, hu, hv, by norm_num, by norm_num, hmin_a, hmin_b, ?_⟩
  have hα : Real.sqrt (-((-1 / 4 : ℝ))) = 1 / 2 := by
    rw [show -((-1 / 4 : ℝ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [huv, mul_zero, sub_zero, hα]
  norm_num only
  set d := dist (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x ((4 : ℝ) • u))
    (riemannianExp 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (UpperHalfSpace ℝ) x ((4 : ℝ) • v))
  have hhalf_ge : 2 + Real.log (Real.cosh 4) / 2 ≤ 1 / 2 * d := by linarith
  have hnn_lhs : 0 ≤ 2 + Real.log (Real.cosh 4) / 2 :=
    add_nonneg zero_le_two (div_nonneg (Real.log_nonneg (Real.one_le_cosh 4)) zero_le_two)
  have hcosh_mono : Real.cosh (2 + Real.log (Real.cosh 4) / 2) ≤ Real.cosh (1 / 2 * d) :=
    Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg hnn_lhs, abs_of_nonneg (mul_nonneg (by norm_num) dist_nonneg)]
      exact hhalf_ge)
  suffices h : Real.cosh 2 * Real.cosh 2 < Real.cosh (2 + Real.log (Real.cosh 4) / 2) from
    h.trans_le hcosh_mono
  have hexp_half :
      Real.exp (2 + Real.log (Real.cosh 4) / 2) = Real.exp 2 * Real.sqrt (Real.cosh 4) := by
    rw [Real.exp_add, show Real.log (Real.cosh 4) / 2 = Real.log (Real.cosh 4) * (1 / 2) by ring,
      Real.exp_mul, Real.exp_log (Real.cosh_pos 4), ← Real.sqrt_eq_rpow]
  have hcosh_lb :
      Real.exp 2 * Real.sqrt (Real.cosh 4) / 2 < Real.cosh (2 + Real.log (Real.cosh 4) / 2) := by
    rw [Real.cosh_eq (2 + Real.log (Real.cosh 4) / 2), hexp_half]
    linarith [Real.exp_pos (-(2 + Real.log (Real.cosh 4) / 2))]
  suffices hsq :
      (Real.cosh 2 * Real.cosh 2) ^ 2 < (Real.exp 2 * Real.sqrt (Real.cosh 4) / 2) ^ 2 from
    ((sq_lt_sq₀ (mul_nonneg (Real.cosh_pos 2).le (Real.cosh_pos 2).le)
      (by positivity)).mp hsq).trans hcosh_lb
  conv_rhs =>
    rw [div_pow, mul_pow, Real.sq_sqrt (Real.cosh_pos 4).le, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * 2 = 4 by norm_num]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp2_gt : (4 : ℝ) < Real.exp 2 := by rw [hexp2]; nlinarith
  have hexp4_gt : (16 : ℝ) < Real.exp 4 := by rw [hexp4]; nlinarith
  set E4 := Real.exp 4; set Em4 := Real.exp (-4)
  have hEm4_le : Em4 ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hEm4_pos : 0 < Em4 := Real.exp_pos (-4)
  have h4m : E4 * Em4 = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he2_m2 : Real.exp 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hem2_sq : Real.exp (-2) ^ 2 = Em4 := by
    change Real.exp (-2) ^ 2 = Real.exp (-4); rw [← Real.exp_nat_mul]; norm_num
  rw [Real.cosh_eq 2, Real.cosh_eq 4]
  have h16 : ((Real.exp 2 + Real.exp (-2)) / 2 * ((Real.exp 2 + Real.exp (-2)) / 2)) ^ 2 =
      (E4 ^ 2 + 4 * E4 + 6 + 4 * Em4 + Em4 ^ 2) / 16 := by
    calc ((Real.exp 2 + Real.exp (-2)) / 2 * ((Real.exp 2 + Real.exp (-2)) / 2)) ^ 2
        = ((Real.exp 2 ^ 2 + 2 * (Real.exp 2 * Real.exp (-2)) + Real.exp (-2) ^ 2) / 4) ^ 2 := by
            ring
      _ = ((E4 + 2 * 1 + Em4) / 4) ^ 2 := by rw [← hexp4, he2_m2, hem2_sq]
      _ = (E4 ^ 2 + 4 * E4 + 4 + 2 * (E4 * Em4) + 4 * Em4 + Em4 ^ 2) / 16 := by ring
      _ = (E4 ^ 2 + 4 * E4 + 6 + 4 * Em4 + Em4 ^ 2) / 16 := by rw [h4m]; ring
  have hrhs16 : E4 * ((E4 + Em4) / 2) / (2 : ℝ) ^ 2 = (2 * E4 ^ 2 + 2) / 16 := by
    calc E4 * ((E4 + Em4) / 2) / (2 : ℝ) ^ 2
        = (2 * E4 ^ 2 + 2 * (E4 * Em4)) / 16 := by ring
      _ = (2 * E4 ^ 2 + 2) / 16 := by rw [h4m]; ring
  rw [h16, hrhs16]
  nlinarith

end SharpnessWitness

end RiemannianComparison

end
