/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.PickLaplacian
import PaperLib.Geometry.Riemannian.BonnetMyers
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Global Pick-Invariant Bound and Exponential Conormal Growth

On a complete hyperbolic affine sphere `(M, g)` of dimension `n ≥ 1`, proves:
1. Calabi–Cheng–Yau–Li's global Pick-invariant bound:
   `hS.pickNormSq p ≤ n * (n + 1) * lam` (`IsHyperbolicAffineSphere.pickNormSq_le`),
   obtained via Calabi's differential inequality (`laplaceBeltrami_pickNormSq_ge`) and the
   second-variation barrier estimate along minimizing geodesics using `Ric ≥ -(n - 1) λ g`.
2. The exponential conormal growth bound along minimizing geodesics:
   `lam * ν p (f p₀) ≤ exp ((√lam + √(n (n + 1) lam)) * dist p₀ p)`
   (`IsHyperbolicAffineSphere.mul_conormal_imm_le_exp`).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti.Manifold Topology
open scoped Bundle ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti

section Helpers

variable {n : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)] in
/-- Derivative of a smooth scalar function composed with a smooth curve. -/
private lemma hasDerivAt_comp_curve {g : M → ℝ} {γ : ℝ → M}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ) (t : ℝ) :
    HasDerivAt (g ∘ γ) (mvfderiv (𝓡 n) g (γ t) (curveVelocity (𝓡 n) γ t)) t :=
  TauCeti.Manifold.hasDerivAt_comp_curve
    ((hg (γ t)).mdifferentiableAt (by simp))
    (hasMFDerivAt_curveVelocity ((hγ t).mdifferentiableAt (by simp)))

/-- Second derivative of a smooth scalar function along a complete maximal geodesic equals its
Riemannian Hessian applied to the velocity vector. -/
private lemma hasDerivAt_deriv_comp_maximalGeodesic
    {g : M → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g)
    {p : M} {u : TangentSpace (𝓡 n) p}
    (hJ : geodesicInterval (𝓡 n) M p u = univ) (t : ℝ) :
    let γ := maximalGeodesic (𝓡 n) M p u
    HasDerivAt (deriv (g ∘ γ))
      (TauCeti.Manifold.hessian (𝓡 n) g (γ t)
        (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t)) t := by
  intro γ
  have hγ_geo : IsGeodesicCurveOn (𝓡 n) γ univ := by
    rw [← hJ]; exact (isGeodesicCurveOnFrom_maximalGeodesic p u).isGeodesicCurveOn
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ :=
    contMDiffOn_univ.mp hγ_geo.contMDiffOn_infty
  have hgrad_md : MDifferentiable (𝓡 n) (𝓡 n).tangent
      (fun x ↦ (⟨x, mgradient (𝓡 n) g x⟩ : TangentBundle (𝓡 n) M)) :=
    mdifferentiable_mgradient (hg.of_le (by simp))
  have hder : deriv (g ∘ γ) = fun r ↦
      inner ℝ (mgradient (𝓡 n) g (γ r)) (curveVelocity (𝓡 n) γ r) := funext fun r ↦ by
    rw [(hasDerivAt_comp_curve hg hγ_sm r).deriv, ← inner_mgradient]
  rw [hder]
  have hVcoord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin n)) γ
        (fun r ↦ mgradient (𝓡 n) g (γ r)) (γ t)) t :=
    differentiableAt_sectionCoord γ (fun r ↦ mgradient (𝓡 n) g (γ r))
      ((hgrad_md (γ t)).comp t ((hγ_sm t).mdifferentiableAt (by simp)))
      (FiberBundle.mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) (γ t))
  have hγ_2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 γ := hγ_sm.of_le (by simp)
  have hWcoord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin n)) γ (curveVelocity (𝓡 n) γ) (γ t)) t :=
    differentiableAt_sectionCoord_curveVelocity (I := 𝓡 n) γ
      hγ_2.contMDiffOn isOpen_univ (mem_univ t)
  have hd := (isMetricCompatible_leviCivitaConnection (I := 𝓡 n)
    (M := M)).hasDerivAt_inner_alongCurve
    ((hγ_sm t).mdifferentiableAt (by simp)) hVcoord hWcoord
  refine hd.congr_deriv ?_
  have hpull : alongCurve (leviCivitaConnection (𝓡 n) M) γ
      (fun r ↦ mgradient (𝓡 n) g (γ r)) t =
      leviCivitaConnection (𝓡 n) M (mgradient (𝓡 n) g) (γ t) (curveVelocity (𝓡 n) γ t) :=
    alongCurve_pullback (leviCivitaConnection (𝓡 n) M) γ (mgradient (𝓡 n) g)
      (hasMFDerivAt_curveVelocity ((hγ_sm t).mdifferentiableAt (by simp)))
      (hgrad_md (γ t))
  have hacc :
      alongCurve (leviCivitaConnection (𝓡 n) M) γ (curveVelocity (𝓡 n) γ) t = 0 := by
    rw [← acceleration_def]; exact acceleration_maximalGeodesic_eq_zero (hJ ▸ mem_univ t)
  rw [hpull, hacc, inner_zero_right, add_zero, hessian_def]

/-- Derivative of `‖∇w(γ s)‖²` along a complete smooth curve `γ`. -/
private lemma hasDerivAt_norm_sq_mgradient_comp_curve
    {w : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖mgradient (𝓡 n) w (γ s)‖ ^ 2)
      (2 * TauCeti.Manifold.hessian (𝓡 n) w (γ t)
        (curveVelocity (𝓡 n) γ t) (mgradient (𝓡 n) w (γ t))) t := by
  have hgrad_md : MDifferentiable (𝓡 n) (𝓡 n).tangent
      (fun x ↦ (⟨x, mgradient (𝓡 n) w x⟩ : TangentBundle (𝓡 n) M)) :=
    mdifferentiable_mgradient (hw.of_le (by simp))
  have hVcoord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin n)) γ
        (fun r ↦ mgradient (𝓡 n) w (γ r)) (γ t)) t :=
    differentiableAt_sectionCoord γ (fun r ↦ mgradient (𝓡 n) w (γ r))
      ((hgrad_md (γ t)).comp t ((hγ t).mdifferentiableAt (by simp)))
      (FiberBundle.mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) (γ t))
  have hd := (isMetricCompatible_leviCivitaConnection (I := 𝓡 n)
    (M := M)).hasDerivAt_inner_alongCurve
    ((hγ t).mdifferentiableAt (by simp)) hVcoord hVcoord
  have hfun : (fun s ↦ ‖mgradient (𝓡 n) w (γ s)‖ ^ 2) =
      fun s ↦ inner ℝ (mgradient (𝓡 n) w (γ s)) (mgradient (𝓡 n) w (γ s)) :=
    funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hfun]
  refine hd.congr_deriv ?_
  have hpull : alongCurve (leviCivitaConnection (𝓡 n) M) γ
      (fun r ↦ mgradient (𝓡 n) w (γ r)) t =
      leviCivitaConnection (𝓡 n) M (mgradient (𝓡 n) w) (γ t) (curveVelocity (𝓡 n) γ t) :=
    alongCurve_pullback (leviCivitaConnection (𝓡 n) M) γ (mgradient (𝓡 n) w)
      (hasMFDerivAt_curveVelocity ((hγ t).mdifferentiableAt (by simp)))
      (hgrad_md (γ t))
  rw [hpull, real_inner_comm (mgradient (𝓡 n) w (γ t)), ← two_mul, hessian_def,
    real_inner_comm]

/-- Equality of Riemannian Hessians across `tangentSpaceCast` for equal base points. -/
private lemma hessian_tangentSpaceCast_eq {g : M → ℝ} {x y : M} (hxy : x = y)
    (v : TangentSpace (𝓡 n) x) :
    TauCeti.Manifold.hessian (𝓡 n) g x v v =
      TauCeti.Manifold.hessian (𝓡 n) g y
        (tangentSpaceCast (𝓡 n) x y v) (tangentSpaceCast (𝓡 n) x y v) := by
  subst hxy
  rw [eq_of_heq (heq_tangentSpaceCast rfl v)]

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)] in
/-- Equality of fiber inner products at equal base points. -/
private lemma inner_eq_of_eq {x y : M} (hxy : x = y)
    {u v : TangentSpace (𝓡 n) x} {u' v' : TangentSpace (𝓡 n) y}
    (hu : (u : EuclideanSpace ℝ (Fin n)) = u')
    (hv : (v : EuclideanSpace ℝ (Fin n)) = v') :
    inner ℝ u v = inner ℝ u' v' := by
  subst hxy
  exact congrArg₂ (inner ℝ) hu hv

/-- Unified 1D second-derivative bound at a local maximum of `(R² - L s)² * h s` at `s = 0`. -/
private lemma sq_sub_mul_second_deriv_le
    {R L₀ L₁ L₂ h₁ h₂ : ℝ} {L h : ℝ → ℝ}
    (hL0 : L 0 = L₀) (hS_pos : 0 < R ^ 2 - L₀)
    (hL_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ L s)
    (hh_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ h s)
    (hL1 : HasDerivAt L L₁ 0) (hL2 : HasDerivAt (deriv L) L₂ 0)
    (hh1 : HasDerivAt h h₁ 0) (hh2 : HasDerivAt (deriv h) h₂ 0)
    (hmax : IsLocalMax (fun s ↦ (R ^ 2 - L s) ^ 2 * h s) 0) :
    (R ^ 2 - L₀) ^ 2 * h₂ ≤ (6 * L₁ ^ 2 + 2 * (R ^ 2 - L₀) * L₂) * h 0 := by
  set S := R ^ 2 - L₀
  let ψ : ℝ → ℝ := fun s ↦ (R ^ 2 - L s) ^ 2 * h s
  have hψ_at : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt ψ
        (-2 * (R ^ 2 - L s) * deriv L s * h s + (R ^ 2 - L s) ^ 2 * deriv h s) s := by
    filter_upwards [hL_diff, hh_diff] with s hsL hsh
    have hsub : HasDerivAt (fun r ↦ R ^ 2 - L r) (-deriv L s) s :=
      (hasDerivAt_const s (R ^ 2)).sub hsL.hasDerivAt |>.congr_deriv (by ring)
    have hsq : HasDerivAt (fun r ↦ (R ^ 2 - L r) ^ 2)
        (2 * (R ^ 2 - L s) * (-deriv L s)) s := by
      exact (hsub.pow 2).congr_deriv (by ring)
    exact (hsq.mul hsh.hasDerivAt).congr_deriv (by ring)
  have hψ0 : HasDerivAt ψ (-2 * S * L₁ * h 0 + S ^ 2 * h₁) 0 := by
    have h0 := hψ_at.self_of_nhds
    rw [hL0, hL1.deriv, hh1.deriv] at h0
    exact h0
  have hfirst : -2 * S * L₁ * h 0 + S ^ 2 * h₁ = 0 :=
    hψ0.deriv.symm.trans hmax.deriv_eq_zero
  have hdψ_eq : deriv ψ =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ -2 * (R ^ 2 - L s) * deriv L s * h s + (R ^ 2 - L s) ^ 2 * deriv h s :=
    hψ_at.mono fun s hs ↦ hs.deriv
  have hsub0 : HasDerivAt (fun s ↦ R ^ 2 - L s) (-L₁) 0 :=
    ((hasDerivAt_const (0 : ℝ) (R ^ 2)).sub hL1).congr_deriv (by ring)
  have ht1 : HasDerivAt (fun s ↦ -2 * (R ^ 2 - L s) * deriv L s * h s)
      (2 * L₁ ^ 2 * h 0 - 2 * S * L₂ * h 0 - 2 * S * L₁ * h₁) 0 := by
    have ha : HasDerivAt (fun s ↦ -2 * (R ^ 2 - L s)) (2 * L₁) 0 :=
      (hsub0.const_mul (-2)).congr_deriv (by ring)
    have hb : HasDerivAt (fun s ↦ -2 * (R ^ 2 - L s) * deriv L s)
        (2 * L₁ * L₁ + (-2 * S) * L₂) 0 := by
      have h := ha.mul hL2
      rw [hL0, hL1.deriv] at h
      exact h.congr_deriv (by ring)
    have hc := hb.mul hh1
    rw [hL0, hL1.deriv] at hc
    exact hc.congr_deriv (by ring)
  have ht2 : HasDerivAt (fun s ↦ (R ^ 2 - L s) ^ 2 * deriv h s)
      (-2 * S * L₁ * h₁ + S ^ 2 * h₂) 0 := by
    have hsq : HasDerivAt (fun s ↦ (R ^ 2 - L s) ^ 2) (-2 * S * L₁) 0 := by
      have h := hsub0.pow 2
      rw [hL0] at h
      exact h.congr_deriv (by ring)
    have hc := hsq.mul hh2
    rw [hL0, hh1.deriv] at hc
    exact hc.congr_deriv (by ring)
  have h2nd : HasDerivAt (deriv ψ)
      ((2 * L₁ ^ 2 - 2 * S * L₂) * h 0 - 4 * S * L₁ * h₁ + S ^ 2 * h₂) 0 :=
    ((ht1.add ht2).congr_of_eventuallyEq hdψ_eq).congr_deriv (by ring)
  have hnonpos : deriv (deriv ψ) 0 ≤ 0 :=
    TauCeti.deriv_deriv_nonpos_of_isLocalMax hψ0.continuousAt hmax
  rw [h2nd.deriv] at hnonpos
  have hSh1 : S * h₁ = 2 * L₁ * h 0 := by
    have hmul : S * (S * h₁ - 2 * L₁ * h 0) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hS_pos.ne')
  have h4 : 4 * S * L₁ * h₁ = 8 * L₁ ^ 2 * h 0 := by
    calc 4 * S * L₁ * h₁ = 4 * L₁ * (S * h₁) := by ring
      _ = 4 * L₁ * (2 * L₁ * h 0) := by rw [hSh1]
      _ = 8 * L₁ ^ 2 * h 0 := by ring
  linarith

/-- Hyperbolic-sine profile integral identity and elementary upper bound
`r₀ * κ * cosh(κ r₀) / sinh(κ r₀) ≤ 1 + κ * r₀`. -/
private lemma integral_sinh_profile_bound {κ r₀ : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀) :
    let φ : ℝ → ℝ := fun t ↦ Real.sinh (κ * t) / Real.sinh (κ * r₀)
    (∫ t in (0 : ℝ)..r₀, ((κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 +
        κ ^ 2 * φ t ^ 2)) = κ * Real.cosh (κ * r₀) / Real.sinh (κ * r₀) ∧
    r₀ * (κ * Real.cosh (κ * r₀) / Real.sinh (κ * r₀)) ≤ 1 + κ * r₀ := by
  intro φ
  have hx_pos : 0 < κ * r₀ := mul_pos hκ hr₀
  have hsh_pos : 0 < Real.sinh (κ * r₀) := Real.sinh_pos_iff.mpr hx_pos
  constructor
  · let G : ℝ → ℝ := fun t ↦ φ t * (κ * Real.cosh (κ * t) / Real.sinh (κ * r₀))
    have hG : ∀ t ∈ uIcc (0 : ℝ) r₀, HasDerivAt G
        ((κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 +
          κ ^ 2 * φ t ^ 2) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ t :=
        ((hasDerivAt_id t).const_mul κ).congr_deriv (by ring)
      have hφ' : HasDerivAt φ (κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) t := by
        have h1 := ((Real.hasDerivAt_sinh (κ * t)).comp t hlin).div_const (Real.sinh (κ * r₀))
        exact h1.congr_deriv (by ring)
      have hc' : HasDerivAt (fun s : ℝ ↦ κ * Real.cosh (κ * s) / Real.sinh (κ * r₀))
          (κ ^ 2 * φ t) t := by
        have h1 := (((Real.hasDerivAt_cosh (κ * t)).comp t hlin).const_mul κ).div_const
          (Real.sinh (κ * r₀))
        exact h1.congr_deriv (by dsimp only [φ]; ring)
      exact (hφ'.mul hc').congr_deriv (by ring)
    have hint : IntervalIntegrable
        (fun t ↦ (κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 + κ ^ 2 * φ t ^ 2)
        volume 0 r₀ := Continuous.intervalIntegrable (by fun_prop) 0 r₀
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    simp only [G, φ, mul_zero, Real.sinh_zero, zero_div, zero_mul, sub_zero,
      div_self hsh_pos.ne', one_mul]
  · set x := κ * r₀
    have hmul : r₀ * (κ * Real.cosh x / Real.sinh x) = x * Real.cosh x / Real.sinh x := by
      dsimp only [x]; ring
    rw [hmul, div_le_iff₀ hsh_pos, Real.sinh_eq, Real.cosh_eq]
    have hexp : 2 * x + 1 ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)
    have hprod : Real.exp (-x) * Real.exp (2 * x) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos_e : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hmul_le : Real.exp (-x) * (2 * x + 1) ≤ Real.exp (-x) * Real.exp (2 * x) :=
      mul_le_mul_of_nonneg_left hexp hpos_e.le
    rw [hprod] at hmul_le
    linarith

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)] in
/-- Splits `laplaceBeltrami` at `q` into the Hessian along a unit vector `v₀` plus the sum over an
orthonormal basis of `(ℝ ∙ v₀)ᗮ`. -/
private lemma laplaceBeltrami_eq_hessian_add_sum_orthogonal
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    {g : M → ℝ} {q : M} {v₀ : TangentSpace (𝓡 n) q} (hv₀ : ‖v₀‖ = 1)
    {ι : Type*} [Fintype ι] (bOrth : OrthonormalBasis ι ℝ (ℝ ∙ v₀)ᗮ) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n) g q =
      TauCeti.Manifold.hessian (𝓡 n) g q v₀ v₀ +
        ∑ i : ι, TauCeti.Manifold.hessian (𝓡 n) g q (bOrth i) (bOrth i) := by
  let w : Option ι → TangentSpace (𝓡 n) q :=
    Option.elim' v₀ (fun i ↦ (bOrth i : TangentSpace (𝓡 n) q))
  have hw_orth : Orthonormal ℝ w := by
    refine ⟨?_, ?_⟩
    · rintro (rfl | i)
      · simpa only [w, Option.elim'_none] using hv₀
      · exact bOrth.orthonormal.1 i
    · rintro (rfl | i) (rfl | j) hij
      · exact absurd rfl hij
      · simp only [w, Option.elim'_none, Option.elim'_some]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bOrth j).2
      · simp only [w, Option.elim'_none, Option.elim'_some]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bOrth i).2
      · simp only [w, Option.elim'_some]
        exact bOrth.orthonormal.2 (fun h ↦ hij (congrArg some h))
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₀]; exact one_ne_zero)
  have hcard : Fintype.card (Option ι) = Module.finrank ℝ (TangentSpace (𝓡 n) q) := by
    have h1 : Module.finrank ℝ (ℝ ∙ v₀) + Module.finrank ℝ (ℝ ∙ v₀)ᗮ =
        Module.finrank ℝ (TangentSpace (𝓡 n) q) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
    have h2 : Fintype.card ι = Module.finrank ℝ (ℝ ∙ v₀)ᗮ := by
      rw [Module.finrank_eq_card_basis bOrth.toBasis]
    rw [finrank_span_singleton hv₀_ne] at h1
    rw [Fintype.card_option, h2]
    omega
  let bas := basisOfLinearIndependentOfCardEqFinrank hw_orth.linearIndependent hcard
  have hbas_orth : Orthonormal ℝ bas := by
    simpa only [bas, coe_basisOfLinearIndependentOfCardEqFinrank] using hw_orth
  let B := bas.toOrthonormalBasis hbas_orth
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) g q B, Fintype.sum_option]
  have hB_apply : ∀ x : Option ι, B x = w x := fun x ↦ by
    simp only [B, bas, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  simp only [hB_apply, w, Option.elim'_none, Option.elim'_some]

/-- Pointwise trace of the tidal curvature operator along a parallel-transported frame on
`[a, b]`. -/
private lemma sum_curvatureTensor_geodesicParallelSection_eq_ricciTensor
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : IsGeodesicCurveOn (𝓡 n) γ (Icc a b))
    {ι : Type*} [Fintype ι]
    (bOrth : OrthonormalBasis ι ℝ (ℝ ∙ curveVelocityWithin (𝓡 n) γ (Icc a b) a)ᗮ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∑ i : ι, inner ℝ ((leviCivitaConnection (𝓡 n) M).curvatureTensor (γ t)
      (geodesicParallelSection hγ hab (bOrth i : TangentSpace (𝓡 n) (γ a)) t)
      (curveVelocityWithin (𝓡 n) γ (Icc a b) t) (curveVelocityWithin (𝓡 n) γ (Icc a b) t))
      (geodesicParallelSection hγ hab (bOrth i : TangentSpace (𝓡 n) (γ a)) t) =
      (leviCivitaConnection (𝓡 n) M).ricciTensor (γ t)
        (curveVelocityWithin (𝓡 n) γ (Icc a b) t)
        (curveVelocityWithin (𝓡 n) γ (Icc a b) t) := by
  let Pt : TangentSpace (𝓡 n) (γ a) →ₗᵢ[ℝ] TangentSpace (𝓡 n) (γ t) :=
    { toFun := fun u ↦ geodesicParallelSection hγ hab u t
      map_add' := fun u w ↦ geodesicParallelSection_add hγ hab u w ht
      map_smul' := fun c u ↦ geodesicParallelSection_smul hγ hab c u ht
      norm_map' := fun u ↦ norm_geodesicParallelSection hγ hab u ht }
  let et : TangentSpace (𝓡 n) (γ a) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) (γ t) :=
    LinearIsometryEquiv.ofSurjective Pt
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Pt.toLinearMap)
        ((TauCeti.finrank_tangentSpace (I := 𝓡 n) (γ a)).trans
          (TauCeti.finrank_tangentSpace (I := 𝓡 n) (γ t)).symm)).mp Pt.injective)
  have het_v₀ : et (curveVelocityWithin (𝓡 n) γ (Icc a b) a) =
      curveVelocityWithin (𝓡 n) γ (Icc a b) t :=
    geodesicParallelSection_curveVelocityWithin hγ hab ht
  have hmap_orth :
      (ℝ ∙ curveVelocityWithin (𝓡 n) γ (Icc a b) a)ᗮ.map
        (et.toLinearEquiv : _ →ₗ[ℝ] _) =
      (ℝ ∙ curveVelocityWithin (𝓡 n) γ (Icc a b) t)ᗮ := by
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span]
    simp only [Set.image_singleton, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      het_v₀]
  let bt := bOrth.map ((LinearIsometryEquiv.submoduleMap _ et).trans
    (LinearIsometryEquiv.ofEq _ _ hmap_orth))
  have hbt_coe : ∀ i, (bt i : TangentSpace (𝓡 n) (γ t)) =
      geodesicParallelSection hγ hab (bOrth i : TangentSpace (𝓡 n) (γ a)) t := fun _ ↦ rfl
  simpa only [hbt_coe] using
    (leviCivitaConnection (𝓡 n) M).sum_inner_curvatureTensor_orthogonal_eq_ricciTensor
      (γ t) (curveVelocityWithin (𝓡 n) γ (Icc a b) t) bt

/-- Barrier Laplacian upper bound at a maximum point `q = p₀` (`dist p₀ q = 0`). -/
private lemma laplaceBeltrami_le_at_max_zero [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]
    {g : M → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g) (hg_nn : ∀ x, 0 ≤ g x)
    {p₀ : M} {R : ℝ} (hR : 0 < R)
    (hmax : ∀ x ∈ Metric.closedBall p₀ R,
      (R ^ 2 - dist p₀ x ^ 2) ^ 2 * g x ≤ (R ^ 2 - dist p₀ p₀ ^ 2) ^ 2 * g p₀) :
    R ^ 4 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) g p₀ ≤
      4 * (n : ℝ) * R ^ 2 * g p₀ := by
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p₀) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p₀)).reindex
      (finCongr (by
        change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
        exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) g p₀ b, Finset.mul_sum]
  have heach : ∀ i : Fin n,
      R ^ 4 * TauCeti.Manifold.hessian (𝓡 n) g p₀ (b i) (b i) ≤
        4 * R ^ 2 * g p₀ := fun i ↦ by
    let v := b i
    have hv_norm : ‖v‖ = 1 := b.orthonormal.1 i
    have hJ : geodesicInterval (𝓡 n) M p₀ v = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
    let γ := maximalGeodesic (𝓡 n) M p₀ v
    have hγ_geo : IsGeodesicCurveOn (𝓡 n) γ univ := by
      rw [← hJ]; exact (isGeodesicCurveOnFrom_maximalGeodesic p₀ v).isGeodesicCurveOn
    have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ :=
      contMDiffOn_univ.mp hγ_geo.contMDiffOn_infty
    have hγ0 : γ 0 = p₀ := maximalGeodesic_zero p₀ v
    have hvel0 : curveVelocity (𝓡 n) γ 0 = v := by
      have hfun : γ = fun s ↦ riemannianExp (𝓡 n) M p₀ (s • v) :=
        funext fun s ↦ (riemannianExp_smul p₀ v s).symm
      rw [hfun]; exact curveVelocity_riemannianExp_smul_zero p₀ v
    have hloc : IsLocalMax (fun s : ℝ ↦ (R ^ 2 - s ^ 2) ^ 2 * g (γ s)) 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with s hs
      have hs_abs : |s| < R := by simpa [Real.dist_eq] using hs
      have hdist : dist p₀ (γ s) ≤ |s| := by
        have h1 : γ s = riemannianExp (𝓡 n) M p₀ (s • v) :=
          (riemannianExp_smul p₀ v s).symm
        rw [h1]
        refine (dist_riemannianExp_le p₀ (s • v)).trans ?_
        rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      have hmem : γ s ∈ Metric.closedBall p₀ R := by
        rw [Metric.mem_closedBall, dist_comm]
        exact hdist.trans hs_abs.le
      have hsq_le : dist p₀ (γ s) ^ 2 ≤ s ^ 2 := by
        have h1 := pow_le_pow_left₀ dist_nonneg hdist 2
        rwa [sq_abs] at h1
      have hnonneg : 0 ≤ R ^ 2 - s ^ 2 := by
        nlinarith [sq_abs s, abs_nonneg s, hs_abs]
      have hsub_le : R ^ 2 - s ^ 2 ≤ R ^ 2 - dist p₀ (γ s) ^ 2 := by linarith
      have hpow_le : (R ^ 2 - s ^ 2) ^ 2 ≤ (R ^ 2 - dist p₀ (γ s) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hnonneg hsub_le 2
      have hstep := mul_le_mul_of_nonneg_right hpow_le (hg_nn (γ s))
      have hm := hmax (γ s) hmem
      simp only [dist_self, zero_pow two_ne_zero, sub_zero, hγ0] at hm ⊢
      exact hstep.trans hm
    have hL1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have hL2 : HasDerivAt (deriv (fun s : ℝ ↦ s ^ 2)) 2 0 := by
      have hd : deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s :=
        funext fun s ↦ by rw [(hasDerivAt_pow 2 s).deriv]; simp
      rw [hd]
      exact ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hh1 : HasDerivAt (g ∘ γ) (mvfderiv (𝓡 n) g p₀ v) 0 := by
      have h := hasDerivAt_comp_curve hg hγ_sm 0
      rw [hγ0, hvel0] at h; exact h
    have hh2 : HasDerivAt (deriv (g ∘ γ))
        (TauCeti.Manifold.hessian (𝓡 n) g p₀ v v) 0 := by
      have h := hasDerivAt_deriv_comp_maximalGeodesic hg hJ 0
      change HasDerivAt (deriv (g ∘ γ))
        (TauCeti.Manifold.hessian (𝓡 n) g (γ 0)
          (curveVelocity (𝓡 n) γ 0) (curveVelocity (𝓡 n) γ 0)) 0 at h
      rw [hγ0, hvel0] at h; exact h
    have hbound := sq_sub_mul_second_deriv_le (R := R) (L₀ := 0) (L₁ := 0) (L₂ := 2)
      (by simp) (by rw [sub_zero]; exact pow_pos hR 2)
      (Eventually.of_forall fun s ↦ (hasDerivAt_pow 2 s).differentiableAt)
      (Eventually.of_forall fun s ↦ (hasDerivAt_comp_curve hg hγ_sm s).differentiableAt)
      hL1 hL2 hh1 hh2 hloc
    simp only [sub_zero, Function.comp_apply, hγ0] at hbound
    have hr4 : (R ^ 2) ^ 2 = R ^ 4 := by ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ heach i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- Single transverse-direction second-variation bound at an interior maximum `q = γ r₀`. -/
private lemma transverse_hessian_le [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]
    {g : M → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g) (hg_nn : ∀ x, 0 ≤ g x)
    {p₀ q : M} {R κ : ℝ} (hκ : 0 < κ) (hr₀_pos : 0 < dist p₀ q)
    (hr₀_lt : dist p₀ q < R)
    (hmax : ∀ x ∈ Metric.closedBall p₀ R,
      (R ^ 2 - dist p₀ x ^ 2) ^ 2 * g x ≤ (R ^ 2 - dist p₀ q ^ 2) ^ 2 * g q)
    {u : TangentSpace (𝓡 n) p₀} (hJ : geodesicInterval (𝓡 n) M p₀ u = univ)
    (hγ_geo : IsGeodesicCurveOn (𝓡 n) (maximalGeodesic (𝓡 n) M p₀ u) univ)
    (hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (maximalGeodesic (𝓡 n) M p₀ u))
    (hγ0 : maximalGeodesic (𝓡 n) M p₀ u 0 = p₀)
    (hγr₀ : maximalGeodesic (𝓡 n) M p₀ u (dist p₀ q) = q)
    (hvel_norm : ∀ t : ℝ,
      ‖curveVelocity (𝓡 n) (maximalGeodesic (𝓡 n) M p₀ u) t‖ = 1)
    (hbig_le : (-1 : ℝ) ≤ dist p₀ q + 1)
    (hγ_big : IsGeodesicCurveOn (𝓡 n) (maximalGeodesic (𝓡 n) M p₀ u)
      (Icc (-1) (dist p₀ q + 1)))
    (hvel_Icc : ∀ t ∈ Icc (0 : ℝ) (dist p₀ q),
      curveVelocityWithin (𝓡 n) (maximalGeodesic (𝓡 n) M p₀ u) (Icc 0 (dist p₀ q)) t =
        curveVelocity (𝓡 n) (maximalGeodesic (𝓡 n) M p₀ u) t)
    (w₀ : TangentSpace (𝓡 n) (maximalGeodesic (𝓡 n) M p₀ u (-1)))
    (hw₀_norm : ‖w₀‖ = 1)
    (hE_orth : inner ℝ (geodesicParallelSection hγ_big hbig_le w₀ (dist p₀ q))
      (curveVelocity (𝓡 n) (maximalGeodesic (𝓡 n) M p₀ u) (dist p₀ q)) = 0) :
    let r₀ := dist p₀ q
    let S := R ^ 2 - r₀ ^ 2
    let γ := maximalGeodesic (𝓡 n) M p₀ u
    let E := geodesicParallelSection hγ_big hbig_le w₀
    let φ : ℝ → ℝ := fun t ↦ Real.sinh (κ * t) / Real.sinh (κ * r₀)
    S ^ 2 * TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (E r₀) (E r₀) ≤
      4 * S * r₀ *
        (∫ t in (0 : ℝ)..r₀,
          ((κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 -
            φ t ^ 2 *
              inner ℝ ((leviCivitaConnection (𝓡 n) M).curvatureTensor (γ t)
                (E t) (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t))
                (E t))) * g q := by
  intro r₀ S γ E φ
  have hS_pos : 0 < S := by dsimp only [S]; nlinarith [sq_nonneg (R - r₀)]
  have hsh_pos : 0 < Real.sinh (κ * r₀) := Real.sinh_pos_iff.mpr (mul_pos hκ hr₀_pos)
  have hφ_sm : ContDiff ℝ ∞ φ :=
    (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _
  have hφ_deriv : ∀ t,
      HasDerivAt φ (κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ t :=
      ((hasDerivAt_id' t).const_mul κ).congr_deriv (by ring)
    exact (((Real.hasDerivAt_sinh (κ * t)).comp t hlin).div_const _).congr_deriv (by ring)
  let V : ∀ t, TangentSpace (𝓡 n) (γ t) := fun t ↦ φ t • E t
  let F := exponentialVariation (𝓡 n) γ V
  have hE_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (γ t) (E t))
      (Icc (-1) (r₀ + 1)) :=
    contMDiffOn_geodesicParallelSection hγ_big hbig_le w₀
  have hV_sm_big : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (γ t) (V t))
      (Icc (-1) (r₀ + 1)) :=
    hφ_sm.contMDiff.contMDiffOn.smul_totalSpace hE_sm
  have hV_at : ∀ t ∈ Ioo (-1) (r₀ + 1),
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
        (fun r ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (γ r) (V r)) t := fun t ht ↦
    hV_sm_big.contMDiffAt (mem_nhds_iff.mpr ⟨Ioo (-1) (r₀ + 1), Ioo_subset_Icc_self,
      isOpen_Ioo, ht⟩)
  have hIcc_sub : Icc (0 : ℝ) r₀ ⊆ Ioo (-1) (r₀ + 1) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hF_at : ∀ s : ℝ, ∀ t ∈ Ioo (-1) (r₀ + 1),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
    fun s t ht ↦
      contMDiffAt_exponentialVariation γ V (hV_at t ht)
        (expDomain_eq_univ_of_completeSpace (I := 𝓡 n) (γ t) ▸ mem_univ _)
  have hF_0 : ∀ s : ℝ, F s 0 = p₀ := fun s ↦ by
    simp only [F, exponentialVariation_apply, V, φ, mul_zero, Real.sinh_zero, zero_div,
      zero_smul, smul_zero, riemannianExp_zero]
    exact hγ0
  let e : TangentSpace (𝓡 n) (γ r₀) := E r₀
  have hF_r₀ : ∀ s : ℝ, F s r₀ = maximalGeodesic (𝓡 n) M (γ r₀) e s := fun s ↦ by
    simp only [F, exponentialVariation_apply, V, φ, div_self hsh_pos.ne', one_smul,
      riemannianExp_smul, e]
  let L : ℝ → ℝ := fun s ↦ 2 * r₀ * energy (𝓡 n) (F s) 0 r₀
  have hL0 : L 0 = r₀ ^ 2 := by
    have hE0 : energy (𝓡 n) (F 0) 0 r₀ = r₀ / 2 := by
      rw [show F 0 = γ from exponentialVariation_zero γ V]
      have hγ0r₀ : IsGeodesicCurveOn (𝓡 n) γ (Icc 0 r₀) :=
        hγ_geo.mono (uniqueDiffOn_Icc hr₀_pos) (subset_univ _)
      rw [hγ0r₀.energy_eq (by rw [uIcc_of_le hr₀_pos.le]),
        hvel_Icc 0 ⟨le_rfl, hr₀_pos.le⟩, hvel_norm 0]
      ring
    dsimp only [L]; rw [hE0]; ring
  have hL_diff : ∀ s : ℝ, DifferentiableAt ℝ L s := fun s ↦ by
    have h := hasDerivAt_energy_curveVelocity_fst (I := 𝓡 n) (F := F) (a := 0) (b := r₀)
      (u := s) (fun t ht ↦
        (hF_at s t (hIcc_sub (uIcc_of_le hr₀_pos.le ▸ ht))).of_le (by simp))
    exact (h.const_mul (2 * r₀)).differentiableAt
  have hL1 : HasDerivAt L 0 0 := by
    have h1 := hasDerivAt_energy (I := 𝓡 n) (F := F) (a := 0) (b := r₀)
      (fun t ht ↦ (hF_at 0 t (hIcc_sub (uIcc_of_le hr₀_pos.le ▸ ht))).of_le (by simp))
    have hF0 : F 0 = γ := exponentialVariation_zero γ V
    have hder0 : inner ℝ (variationField (𝓡 n) F r₀) (curveVelocity (𝓡 n) (F 0) r₀) -
        inner ℝ (variationField (𝓡 n) F 0) (curveVelocity (𝓡 n) (F 0) 0) -
        ∫ t in (0 : ℝ)..r₀, inner ℝ (variationField (𝓡 n) F t)
          (acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t) = 0 := by
      have hVr₀ :
          inner ℝ (variationField (𝓡 n) F r₀) (curveVelocity (𝓡 n) (F 0) r₀) = 0 := by
        have hv1 : (variationField (𝓡 n) F r₀ : EuclideanSpace ℝ (Fin n)) = E r₀ := by
          rw [variationField_exponentialVariation]
          simp only [V, φ, div_self hsh_pos.ne', one_smul]; rfl
        have hv2 : (curveVelocity (𝓡 n) (F 0) r₀ : EuclideanSpace ℝ (Fin n)) =
            curveVelocity (𝓡 n) γ r₀ := by
          rw [hF0]
        exact (inner_eq_of_eq (congrFun hF0 r₀) hv1 hv2).trans hE_orth
      have hV0 :
          inner ℝ (variationField (𝓡 n) F 0) (curveVelocity (𝓡 n) (F 0) 0) = 0 := by
        have hv1 : variationField (𝓡 n) F 0 = 0 := by
          rw [variationField_exponentialVariation]
          simp only [V, φ, mul_zero, Real.sinh_zero, zero_div, zero_smul]; rfl
        rw [hv1, inner_zero_left]
      have hint0 : (∫ t in (0 : ℝ)..r₀, inner ℝ (variationField (𝓡 n) F t)
          (acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t)) = 0 := by
        have hz : ∀ t ∈ uIcc (0 : ℝ) r₀,
            inner ℝ (variationField (𝓡 n) F t)
              (acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t) = 0 := fun t _ ↦ by
          have hacc : acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t = 0 := by
            rw [hF0]
            exact acceleration_maximalGeodesic_eq_zero (hJ ▸ mem_univ t)
          rw [hacc, inner_zero_right]
        rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
      rw [hVr₀, hV0, hint0]; ring
    rw [hder0] at h1
    exact (h1.const_mul (2 * r₀)).congr_deriv (by ring)
  have hL2 : HasDerivAt (deriv L) (2 * r₀ * geodesicIndexForm (𝓡 n) γ V V 0 r₀) 0 := by
    have hdeq : deriv L = fun s ↦ 2 * r₀ * deriv (fun r ↦ energy (𝓡 n) (F r) 0 r₀) s :=
      funext fun s ↦ by
        have hd := hasDerivAt_energy_curveVelocity_fst (I := 𝓡 n) (F := F) (a := 0) (b := r₀)
          (u := s) (fun t ht ↦
            (hF_at s t (hIcc_sub (uIcc_of_le hr₀_pos.le ▸ ht))).of_le (by simp))
        dsimp only [L]
        rw [(hd.const_mul (2 * r₀)).deriv, hd.deriv]
    rw [hdeq]
    have h2 := hasDerivAt_deriv_energy_exponentialVariation (I := 𝓡 n)
      (γ := γ) (V := V) (a := 0) (b := r₀)
      (hγ_geo.mono isOpen_Ioo.uniqueDiffOn (subset_univ _))
      (fun t ht ↦ (hV_at t (hIcc_sub (uIcc_of_le hr₀_pos.le ▸ ht))).of_le (by simp))
    exact h2.const_mul (2 * r₀)
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  have hdist_sq_le : ∀ s : ℝ, dist p₀ (F s r₀) ^ 2 ≤ L s := fun s ↦ by
    have hFs_C1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (F s) (Ioo (-1) (r₀ + 1)) := fun t ht ↦
      ((hF_at s t ht).of_le (by simp)).comp t
        (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right s)).contMDiffAt |>.contMDiffWithinAt
    have hlen : edist (F s 0) (F s r₀) ≤ ENNReal.ofReal √(L s) := by
      calc edist (F s 0) (F s r₀)
          ≤ pathELength (𝓡 n) (F s) 0 r₀ :=
            IsRiemannianManifold.edist_le_pathELength (hFs_C1.mono hIcc_sub) hr₀_pos.le
        _ ≤ ENNReal.ofReal √(2 * (r₀ - 0) * energy (𝓡 n) (F s) 0 r₀) :=
            hFs_C1.pathELength_le_ofReal_sqrt_energy hIcc_sub
        _ = ENNReal.ofReal √(L s) := by simp [L]
    rw [hF_0 s, edist_dist] at hlen
    have hle_real : dist p₀ (F s r₀) ≤ √(L s) :=
      (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hlen
    have hL_nn : 0 ≤ L s := mul_nonneg (by positivity) (energy_nonneg (F s) hr₀_pos.le)
    have hsq := pow_le_pow_left₀ dist_nonneg hle_real 2
    rwa [Real.sq_sqrt hL_nn] at hsq
  have hloc : IsLocalMax (fun s ↦ (R ^ 2 - L s) ^ 2 * g (F s r₀)) 0 := by
    have hcontL : ContinuousAt L 0 := (hL_diff 0).continuousAt
    have hlt : ∀ᶠ s in 𝓝 (0 : ℝ), L s < R ^ 2 :=
      hcontL.eventually (gt_mem_nhds (by rw [hL0]; nlinarith))
    filter_upwards [hlt] with s hs
    have hdist_sq : dist p₀ (F s r₀) ^ 2 ≤ L s := hdist_sq_le s
    have hdist_lt : dist p₀ (F s r₀) < R := by
      nlinarith [sq_nonneg (R - dist p₀ (F s r₀)), dist_nonneg (x := p₀) (y := F s r₀)]
    have hmem : F s r₀ ∈ Metric.closedBall p₀ R := by
      rw [Metric.mem_closedBall, dist_comm]; exact hdist_lt.le
    have hpow : (R ^ 2 - L s) ^ 2 ≤ (R ^ 2 - dist p₀ (F s r₀) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hstep := (mul_le_mul_of_nonneg_right hpow (hg_nn (F s r₀))).trans (hmax (F s r₀) hmem)
    have h0eq : F 0 r₀ = q := by rw [hF_r₀ 0, maximalGeodesic_zero]; exact hγr₀
    simpa only [hL0, h0eq] using hstep
  have hJe : geodesicInterval (𝓡 n) M (γ r₀) e = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  let c := maximalGeodesic (𝓡 n) M (γ r₀) e
  have hc_geo : IsGeodesicCurveOn (𝓡 n) c univ := by
    rw [← hJe]; exact (isGeodesicCurveOnFrom_maximalGeodesic (γ r₀) e).isGeodesicCurveOn
  have hc_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c :=
    contMDiffOn_univ.mp hc_geo.contMDiffOn_infty
  have hc0 : c 0 = γ r₀ := maximalGeodesic_zero (γ r₀) e
  have hc_vel0 : curveVelocity (𝓡 n) c 0 = e := by
    have hfun : c = fun s ↦ riemannianExp (𝓡 n) M (γ r₀) (s • e) :=
      funext fun s ↦ (riemannianExp_smul (γ r₀) e s).symm
    rw [hfun]; exact curveVelocity_riemannianExp_smul_zero (γ r₀) e
  have hloc_c : IsLocalMax (fun s ↦ (R ^ 2 - L s) ^ 2 * (g ∘ c) s) 0 := by
    simpa only [Function.comp_apply, c, hF_r₀] using hloc
  have hh1 : HasDerivAt (g ∘ c) (mvfderiv (𝓡 n) g (γ r₀) e) 0 := by
    have h := hasDerivAt_comp_curve hg hc_sm 0
    rw [hc0, hc_vel0] at h; exact h
  have hh2 : HasDerivAt (deriv (g ∘ c))
      (TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) e e) 0 := by
    have h := hasDerivAt_deriv_comp_maximalGeodesic hg hJe 0
    change HasDerivAt (deriv (g ∘ c))
      (TauCeti.Manifold.hessian (𝓡 n) g (c 0)
        (curveVelocity (𝓡 n) c 0) (curveVelocity (𝓡 n) c 0)) 0 at h
    rw [hc0, hc_vel0] at h; exact h
  have hbound := sq_sub_mul_second_deriv_le (R := R) (L₀ := r₀ ^ 2) (L₁ := 0)
    (L₂ := 2 * r₀ * geodesicIndexForm (𝓡 n) γ V V 0 r₀)
    hL0 hS_pos (Eventually.of_forall hL_diff)
    (Eventually.of_forall fun s ↦ (hasDerivAt_comp_curve hg hc_sm s).differentiableAt)
    hL1 hL2 hh1 hh2 hloc_c
  have hidx : geodesicIndexForm (𝓡 n) γ V V 0 r₀ =
      ∫ t in (0 : ℝ)..r₀,
        ((κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 -
          φ t ^ 2 *
            inner ℝ ((leviCivitaConnection (𝓡 n) M).curvatureTensor (γ t)
              (E t) (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t)) (E t)) := by
    rw [geodesicIndexForm_def, uIcc_of_le hr₀_pos.le]
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht : t ∈ Icc (0 : ℝ) r₀ := uIcc_of_le hr₀_pos.le ▸ ht_u
    have ht_big : t ∈ Icc (-1) (r₀ + 1) := Ioo_subset_Icc_self (hIcc_sub ht)
    have hE_coord : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin n)) γ E (γ t)) (Icc 0 r₀) t :=
      differentiableWithinAt_sectionCoord γ E
        ((hE_sm.mono (hIcc_sub.trans Ioo_subset_Icc_self) t ht).mdifferentiableWithinAt
          (by simp))
        (FiberBundle.mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n)) (γ t))
    have hE_par : alongCurveWithin (leviCivitaConnection (𝓡 n) M) γ E (Icc 0 r₀) t = 0 := by
      have h1 := alongCurveWithin_geodesicParallelSection hγ_big hbig_le w₀ ht_big
      have hE_big : DifferentiableWithinAt ℝ
          (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin n)) γ E (γ t)) (Icc (-1) (r₀ + 1)) t :=
        differentiableWithinAt_sectionCoord γ E
          ((hE_sm t ht_big).mdifferentiableWithinAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n))
            (TangentSpace (𝓡 n)) (γ t))
      have hγ_big_diff : DifferentiableWithinAt ℝ (extChartAt (𝓡 n) (γ t) ∘ γ)
          (Icc (-1) (r₀ + 1)) t :=
        (((hγ_sm t).mdifferentiableAt (by simp)).differentiableWithinAt_writtenInExtChartAt.mono
          fun x _ ↦ ⟨x, rfl⟩)
      have h2 := alongCurveWithin_subset (leviCivitaConnection (𝓡 n) M) γ E
        (hIcc_sub.trans Ioo_subset_Icc_self) (uniqueDiffOn_Icc hr₀_pos t ht) hE_big hγ_big_diff
      exact h2.trans h1
    have hDtV : alongCurveWithin (leviCivitaConnection (𝓡 n) M) γ V (Icc 0 r₀) t =
        (κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) • E t := by
      rw [alongCurveWithin_smul (leviCivitaConnection (𝓡 n) M) γ E φ (Icc 0 r₀)
        (hφ_deriv t).differentiableAt.differentiableWithinAt hE_coord,
        (hφ_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr₀_pos t ht),
        hE_par, smul_zero, add_zero]
    have hnorm_E : ‖E t‖ = 1 :=
      (norm_geodesicParallelSection hγ_big hbig_le _ ht_big).trans hw₀_norm
    rw [hDtV, hvel_Icc t ht, real_inner_self_eq_norm_sq, norm_smul, hnorm_E, mul_one,
      Real.norm_eq_abs, sq_abs]
    dsimp only [V]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [Function.comp_apply, hc0, hidx] at hbound
  have hcoeff : (6 * (0 : ℝ) ^ 2 +
      2 * S * (2 * r₀ * ∫ t in (0 : ℝ)..r₀,
        ((κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 -
          φ t ^ 2 *
            inner ℝ ((leviCivitaConnection (𝓡 n) M).curvatureTensor (γ t)
              (E t) (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t)) (E t)))) =
      4 * S * r₀ * ∫ t in (0 : ℝ)..r₀,
        ((κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 -
          φ t ^ 2 *
            inner ℝ ((leviCivitaConnection (𝓡 n) M).curvatureTensor (γ t)
              (E t) (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t)) (E t)) := by ring
  rw [hcoeff] at hbound
  have hgq : g (γ r₀) = g q := congrArg g hγr₀
  rw [hgq] at hbound
  exact hbound

/-- Radial Hessian upper bound at an interior maximum `q = γ r₀` along a minimizing geodesic. -/
private lemma radial_hessian_le [IsRiemannianManifold (𝓡 n) M]
    {g : M → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g) (hg_nn : ∀ x, 0 ≤ g x)
    {p₀ q : M} {R : ℝ} (hr₀_pos : 0 < dist p₀ q) (hr₀_lt : dist p₀ q < R)
    (hmax : ∀ x ∈ Metric.closedBall p₀ R,
      (R ^ 2 - dist p₀ x ^ 2) ^ 2 * g x ≤ (R ^ 2 - dist p₀ q ^ 2) ^ 2 * g q)
    {u : TangentSpace (𝓡 n) p₀} (hu_norm : ‖u‖ = 1)
    (hJ : geodesicInterval (𝓡 n) M p₀ u = univ)
    (hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (maximalGeodesic (𝓡 n) M p₀ u))
    (hγr₀ : maximalGeodesic (𝓡 n) M p₀ u (dist p₀ q) = q) :
    let r₀ := dist p₀ q
    let S := R ^ 2 - r₀ ^ 2
    let γ := maximalGeodesic (𝓡 n) M p₀ u
    let v₀ : TangentSpace (𝓡 n) q :=
      tangentSpaceCast (𝓡 n) (γ r₀) q (curveVelocity (𝓡 n) γ r₀)
    S ^ 2 * TauCeti.Manifold.hessian (𝓡 n) g q v₀ v₀ ≤
      (24 * r₀ ^ 2 + 4 * S) * g q := by
  intro r₀ S γ v₀
  have hS_pos : 0 < S := by dsimp only [S]; nlinarith [sq_nonneg (R - r₀)]
  let c : ℝ → M := fun s ↦ γ (r₀ + s)
  have hc_loc : IsLocalMax (fun s : ℝ ↦ (R ^ 2 - (r₀ + s) ^ 2) ^ 2 * g (c s)) 0 := by
    have hδ : 0 < min r₀ (R - r₀) := lt_min hr₀_pos (sub_pos.mpr hr₀_lt)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    have hs_abs : |s| < min r₀ (R - r₀) := by simpa [Real.dist_eq] using hs
    have hs1 : 0 ≤ r₀ + s := by linarith [(abs_lt.mp (hs_abs.trans_le (min_le_left _ _))).1]
    have hs2 : r₀ + s ≤ R := by linarith [(abs_lt.mp (hs_abs.trans_le (min_le_right _ _))).2]
    have hdist : dist p₀ (c s) ≤ r₀ + s := by
      have h1 : c s = riemannianExp (𝓡 n) M p₀ ((r₀ + s) • u) :=
        (riemannianExp_smul p₀ u (r₀ + s)).symm
      rw [h1]
      refine (dist_riemannianExp_le p₀ ((r₀ + s) • u)).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs1, hu_norm, mul_one]
    have hmem : c s ∈ Metric.closedBall p₀ R := by
      rw [Metric.mem_closedBall, dist_comm]; exact hdist.trans hs2
    have hsq_le : dist p₀ (c s) ^ 2 ≤ (r₀ + s) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdist 2
    have hsub_nn : 0 ≤ R ^ 2 - (r₀ + s) ^ 2 := by nlinarith
    have hpow : (R ^ 2 - (r₀ + s) ^ 2) ^ 2 ≤ (R ^ 2 - dist p₀ (c s) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hsub_nn (by linarith) 2
    have hstep := (mul_le_mul_of_nonneg_right hpow (hg_nn (c s))).trans (hmax (c s) hmem)
    have hc0 : c 0 = q := by simp only [c, add_zero]; exact hγr₀
    simpa only [add_zero, hc0] using hstep
  have hL1 : HasDerivAt (fun s : ℝ ↦ (r₀ + s) ^ 2) (2 * r₀) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_add r₀).pow 2).congr_deriv (by ring)
  have hL2 : HasDerivAt (deriv (fun s : ℝ ↦ (r₀ + s) ^ 2)) 2 0 := by
    have hd : deriv (fun s : ℝ ↦ (r₀ + s) ^ 2) = fun s : ℝ ↦ 2 * (r₀ + s) :=
      funext fun s ↦ ((((hasDerivAt_id' s).const_add r₀).pow 2).congr_deriv (by ring)).deriv
    rw [hd]
    exact (((hasDerivAt_id' (0 : ℝ)).const_add r₀).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hshift : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ r₀ + r) 1 s :=
    fun s ↦ (hasDerivAt_id' s).const_add r₀
  have hc_deriv : ∀ s : ℝ,
      HasDerivAt (fun r ↦ g (c r))
        (mvfderiv (𝓡 n) g (γ (r₀ + s)) (curveVelocity (𝓡 n) γ (r₀ + s))) s :=
    fun s ↦
      ((hasDerivAt_comp_curve hg hγ_sm (r₀ + s)).comp s (hshift s)).congr_deriv (by ring)
  have hshift0 : HasDerivAt (fun r : ℝ ↦ r₀ + r) 1 0 := hshift 0
  have hh1 : HasDerivAt (fun s ↦ g (c s))
      (mvfderiv (𝓡 n) g (γ r₀) (curveVelocity (𝓡 n) γ r₀)) 0 := by
    have h0 := hasDerivAt_comp_curve hg hγ_sm r₀
    have h1 : HasDerivAt (fun r ↦ (g ∘ γ) (r₀ + r))
        (mvfderiv (𝓡 n) g (γ r₀) (curveVelocity (𝓡 n) γ r₀) * 1) 0 :=
      (by rwa [add_zero] : HasDerivAt (g ∘ γ) _ (r₀ + 0)).comp 0 hshift0
    exact h1.congr_deriv (mul_one _)
  have hh2 : HasDerivAt (deriv (fun s ↦ g (c s)))
      (TauCeti.Manifold.hessian (𝓡 n) g (γ r₀)
        (curveVelocity (𝓡 n) γ r₀) (curveVelocity (𝓡 n) γ r₀)) 0 := by
    have hdeq : deriv (fun s ↦ g (c s)) = fun s ↦ deriv (g ∘ γ) (r₀ + s) :=
      funext fun s ↦
        (hc_deriv s).deriv.trans (hasDerivAt_comp_curve hg hγ_sm (r₀ + s)).deriv.symm
    rw [hdeq]
    have h0 : HasDerivAt (deriv (g ∘ γ))
        (TauCeti.Manifold.hessian (𝓡 n) g (γ r₀)
          (curveVelocity (𝓡 n) γ r₀) (curveVelocity (𝓡 n) γ r₀)) (r₀ + 0) := by
      rw [add_zero]
      exact hasDerivAt_deriv_comp_maximalGeodesic hg hJ r₀
    exact (h0.comp (0 : ℝ) hshift0).congr_deriv (mul_one _)
  have hbound := sq_sub_mul_second_deriv_le (R := R) (L₀ := r₀ ^ 2)
    (L₁ := 2 * r₀) (L₂ := 2) (by simp) hS_pos
    (Eventually.of_forall fun s ↦ (((hasDerivAt_id' s).const_add r₀).pow 2).differentiableAt)
    (Eventually.of_forall fun s ↦ (hc_deriv s).differentiableAt)
    hL1 hL2 hh1 hh2 hc_loc
  rw [hessian_tangentSpaceCast_eq hγr₀ (curveVelocity (𝓡 n) γ r₀)] at hbound
  change S ^ 2 * TauCeti.Manifold.hessian (𝓡 n) g q v₀ v₀ ≤
    (6 * (2 * r₀) ^ 2 + 2 * S * 2) * g (c 0) at hbound
  have hc0 : g (c 0) = g q := by simp only [c, add_zero]; exact congrArg g hγr₀
  rw [hc0] at hbound
  linarith

/-- Summed transverse index-form integral upper bound under a Ricci lower bound. -/
private lemma transverse_sum_integral_le
    {κ : ℝ} (hκ : 0 < κ)
    (hRic : ∀ (x : M) (X : TangentSpace (𝓡 n) x),
      -(((n : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection (𝓡 n) M).ricciTensor x X X)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    {γ : ℝ → M} (hγ_geo : IsGeodesicCurveOn (𝓡 n) γ univ)
    (hvel_norm : ∀ t : ℝ, ‖curveVelocity (𝓡 n) γ t‖ = 1)
    (hbig_le : (-1 : ℝ) ≤ r₀ + 1)
    (hγ_big : IsGeodesicCurveOn (𝓡 n) γ (Icc (-1) (r₀ + 1)))
    (hvel_big : ∀ t ∈ Icc (-1) (r₀ + 1),
      curveVelocityWithin (𝓡 n) γ (Icc (-1) (r₀ + 1)) t = curveVelocity (𝓡 n) γ t)
    (hvel_Icc : ∀ t ∈ Icc (0 : ℝ) r₀,
      curveVelocityWithin (𝓡 n) γ (Icc 0 r₀) t = curveVelocity (𝓡 n) γ t)
    {k : ℕ} (hk : (k : ℝ) = (n : ℝ) - 1)
    (bOrth : OrthonormalBasis (Fin k) ℝ
      (ℝ ∙ curveVelocityWithin (𝓡 n) γ (Icc (-1) (r₀ + 1)) (-1))ᗮ) :
    ∑ i : Fin k, ∫ t in (0 : ℝ)..r₀,
      ((κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 -
        (Real.sinh (κ * t) / Real.sinh (κ * r₀)) ^ 2 *
          inner ℝ ((leviCivitaConnection (𝓡 n) M).curvatureTensor (γ t)
            (geodesicParallelSection hγ_big hbig_le
              (bOrth i : TangentSpace (𝓡 n) (γ (-1))) t)
            (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t))
            (geodesicParallelSection hγ_big hbig_le
              (bOrth i : TangentSpace (𝓡 n) (γ (-1))) t)) ≤
      ((n : ℝ) - 1) * (κ * Real.cosh (κ * r₀) / Real.sinh (κ * r₀)) := by
  let φ : ℝ → ℝ := fun t ↦ Real.sinh (κ * t) / Real.sinh (κ * r₀)
  let f_int (i : Fin k) (t : ℝ) : ℝ :=
    (κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 -
      φ t ^ 2 *
        inner ℝ ((leviCivitaConnection (𝓡 n) M).curvatureTensor (γ t)
          (geodesicParallelSection hγ_big hbig_le (bOrth i : TangentSpace (𝓡 n) (γ (-1))) t)
          (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t))
          (geodesicParallelSection hγ_big hbig_le (bOrth i : TangentSpace (𝓡 n) (γ (-1))) t)
  change ∑ i : Fin k, (∫ t in (0 : ℝ)..r₀, f_int i t) ≤ _
  have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (γ t) (curveVelocity (𝓡 n) γ t))
      (Icc 0 r₀) := by
    have h1 := (hγ_geo.mono (uniqueDiffOn_Icc hr₀_pos)
      (subset_univ _)).contMDiffOn_curveVelocityLiftWithin_infty
    exact h1.congr fun t ht ↦ by rw [curveVelocityLiftWithin_apply, hvel_Icc t ht]
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  have hcont_c1 :
      Continuous (fun t : ℝ ↦ (κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2) :=
    ((continuous_const.mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).div_const _).pow 2
  have hcont_φ2 : Continuous (fun t : ℝ ↦ φ t ^ 2) :=
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const _).pow 2
  have hint_each : ∀ i, IntervalIntegrable (f_int i) volume 0 r₀ := fun i ↦ by
    have hsub : Icc (0 : ℝ) r₀ ⊆ Icc (-1) (r₀ + 1) :=
      fun t ht ↦ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hsec := (contMDiffOn_geodesicParallelSection hγ_big hbig_le
      (bOrth i : TangentSpace (𝓡 n) (γ (-1)))).mono hsub
    have hR_sm := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection (𝓡 n) M)
      hsec hvel_sm hvel_sm
    have hcurv_cont : ContinuousOn (fun t ↦
        inner ℝ ((leviCivitaConnection (𝓡 n) M).curvatureTensor (γ t)
          (geodesicParallelSection hγ_big hbig_le (bOrth i : TangentSpace (𝓡 n) (γ (-1))) t)
          (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t))
          (geodesicParallelSection hγ_big hbig_le (bOrth i : TangentSpace (𝓡 n) (γ (-1))) t))
        (Icc 0 r₀) :=
      ContinuousOn.inner_bundle (F := EuclideanSpace ℝ (Fin n))
        (E := fun x : M ↦ TangentSpace (𝓡 n) x) hR_sm.continuousOn hsec.continuousOn
    exact (hcont_c1.continuousOn.sub
      (hcont_φ2.continuousOn.mul hcurv_cont)).intervalIntegrable_of_Icc hr₀_pos.le
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_each i]
  have hpt : ∀ t ∈ Icc (0 : ℝ) r₀,
      ∑ i : Fin k, f_int i t ≤
        ((n : ℝ) - 1) *
          ((κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 + κ ^ 2 * φ t ^ 2) :=
    fun t ht ↦ by
      have ht_big : t ∈ Icc (-1) (r₀ + 1) :=
        ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have htr := sum_curvatureTensor_geodesicParallelSection_eq_ricciTensor hbig_le hγ_big
        bOrth ht_big
      rw [hvel_big t ht_big] at htr
      have hsum_eq : ∑ i : Fin k, f_int i t =
          ((n : ℝ) - 1) * (κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 -
            φ t ^ 2 * (leviCivitaConnection (𝓡 n) M).ricciTensor (γ t)
              (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t) := by
        dsimp only [f_int]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, htr, hk]
      rw [hsum_eq]
      have hRic_t := hRic (γ t) (curveVelocity (𝓡 n) γ t)
      rw [hvel_norm t, one_pow, mul_one] at hRic_t
      have hmul := mul_le_mul_of_nonneg_left hRic_t (sq_nonneg (φ t))
      linarith only [hmul]
  have hsum_i : IntervalIntegrable (fun t ↦ ∑ i, f_int i t) volume 0 r₀ := by
    have hfn : (fun t ↦ ∑ i, f_int i t) = ∑ i, f_int i := by ext t; simp
    rw [hfn]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_each i
  have hrhs_i : IntervalIntegrable (fun t ↦
      ((n : ℝ) - 1) *
        ((κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 + κ ^ 2 * φ t ^ 2))
      volume 0 r₀ :=
    (continuous_const.mul (hcont_c1.add (continuous_const.mul hcont_φ2))).intervalIntegrable 0 r₀
  have hmono := intervalIntegral.integral_mono_on hr₀_pos.le hsum_i hrhs_i hpt
  rw [intervalIntegral.integral_const_mul, (integral_sinh_profile_bound hκ hr₀_pos).1] at hmono
  exact hmono

/-- Barrier Laplacian upper bound at an interior maximum point `q` with `0 < dist p₀ q < R`
under the Ricci lower bound `Ric(X, X) ≥ -(n - 1) κ² ‖X‖²`. -/
private lemma laplaceBeltrami_le_at_max_pos [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]
    (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (hRic : ∀ (x : M) (X : TangentSpace (𝓡 n) x),
      -(((n : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection (𝓡 n) M).ricciTensor x X X)
    {g : M → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g) (hg_nn : ∀ x, 0 ≤ g x)
    {p₀ q : M} {R : ℝ} (hr₀_pos : 0 < dist p₀ q) (hr₀_lt : dist p₀ q < R)
    (hmax : ∀ x ∈ Metric.closedBall p₀ R,
      (R ^ 2 - dist p₀ x ^ 2) ^ 2 * g x ≤ (R ^ 2 - dist p₀ q ^ 2) ^ 2 * g q) :
    let r₀ := dist p₀ q
    let S := R ^ 2 - r₀ ^ 2
    S ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) g q ≤
      (24 * r₀ ^ 2 + 4 * S + 4 * ((n : ℝ) - 1) * (1 + κ * r₀) * S) * g q := by
  intro r₀ S
  have hS_pos : 0 < S := by
    dsimp only [S]; nlinarith only [hr₀_pos, hr₀_lt]
  obtain ⟨v_exp, hv_eq, hv_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p₀) q
  let u : TangentSpace (𝓡 n) p₀ := r₀⁻¹ • v_exp
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, hv_norm]
    exact inv_mul_cancel₀ hr₀_pos.ne'
  have hJ : geodesicInterval (𝓡 n) M p₀ u = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  let γ := maximalGeodesic (𝓡 n) M p₀ u
  have hγ_geo : IsGeodesicCurveOn (𝓡 n) γ univ := by
    rw [← hJ]; exact (isGeodesicCurveOnFrom_maximalGeodesic p₀ u).isGeodesicCurveOn
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ :=
    contMDiffOn_univ.mp hγ_geo.contMDiffOn_infty
  have hγ0 : γ 0 = p₀ := maximalGeodesic_zero p₀ u
  have hγr₀ : γ r₀ = q := by
    change maximalGeodesic (𝓡 n) M p₀ u r₀ = q
    rw [← riemannianExp_smul p₀ u r₀]
    have hsm : r₀ • u = v_exp := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
    rw [hsm, hv_eq]
  have hvel_norm : ∀ t : ℝ, ‖curveVelocity (𝓡 n) γ t‖ = 1 := fun t ↦ by
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := 𝓡 n) (p := p₀) (v := u)
      (hJ ▸ mem_univ t)
    rw [hJ, curveVelocityWithin_univ, hu_norm] at h1
    exact h1
  let v₀ : TangentSpace (𝓡 n) q :=
    tangentSpaceCast (𝓡 n) (γ r₀) q (curveVelocity (𝓡 n) γ r₀)
  have hrad : S ^ 2 * TauCeti.Manifold.hessian (𝓡 n) g q v₀ v₀ ≤
      (24 * r₀ ^ 2 + 4 * S) * g q :=
    radial_hessian_le hg hg_nn hr₀_pos hr₀_lt hmax hu_norm hJ hγ_sm hγr₀
  -- Parallel-transported orthogonal frame on `[-1, r₀ + 1]`.
  have hbig_lt : (-1 : ℝ) < r₀ + 1 := by linarith only [hr₀_pos]
  have hbig_le : (-1 : ℝ) ≤ r₀ + 1 := hbig_lt.le
  have hγ_big : IsGeodesicCurveOn (𝓡 n) γ (Icc (-1) (r₀ + 1)) :=
    hγ_geo.mono (uniqueDiffOn_Icc hbig_lt) (subset_univ _)
  have hvel_big : ∀ t ∈ Icc (-1) (r₀ + 1),
      curveVelocityWithin (𝓡 n) γ (Icc (-1) (r₀ + 1)) t = curveVelocity (𝓡 n) γ t :=
    fun t ht ↦ by
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hbig_lt t ht)
        ((hγ_sm t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hvel_Icc : ∀ t ∈ Icc (0 : ℝ) r₀,
      curveVelocityWithin (𝓡 n) γ (Icc 0 r₀) t = curveVelocity (𝓡 n) γ t :=
    fun t ht ↦ by
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hr₀_pos t ht)
        ((hγ_sm t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  set v_neg1 := curveVelocityWithin (𝓡 n) γ (Icc (-1) (r₀ + 1)) (-1)
  have hv_neg1_norm : ‖v_neg1‖ = 1 := by
    dsimp only [v_neg1]
    rw [hvel_big (-1) ⟨le_rfl, hbig_le⟩]; exact hvel_norm (-1)
  have hv_neg1_ne : v_neg1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_neg1_norm]; exact one_ne_zero)
  let W_neg1 := (ℝ ∙ v_neg1)ᗮ
  have hfin_W : Module.finrank ℝ W_neg1 = n - 1 := by
    have h1 : Module.finrank ℝ (ℝ ∙ v_neg1) + Module.finrank ℝ W_neg1 =
        Module.finrank ℝ (TangentSpace (𝓡 n) (γ (-1))) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v_neg1)
    have h2 : Module.finrank ℝ (TangentSpace (𝓡 n) (γ (-1))) = n := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
      exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
    rw [finrank_span_singleton hv_neg1_ne, h2] at h1; omega
  let bOrth := stdOrthonormalBasis ℝ W_neg1
  have hr₀_big : r₀ ∈ Icc (-1) (r₀ + 1) :=
    ⟨by linarith only [hr₀_pos], by linarith only⟩
  let Pq : TangentSpace (𝓡 n) (γ (-1)) →ₗᵢ[ℝ] TangentSpace (𝓡 n) (γ r₀) :=
    { toFun := fun w ↦ geodesicParallelSection hγ_big hbig_le w r₀
      map_add' := fun w₁ w₂ ↦ geodesicParallelSection_add hγ_big hbig_le w₁ w₂ hr₀_big
      map_smul' := fun c w ↦ geodesicParallelSection_smul hγ_big hbig_le c w hr₀_big
      norm_map' := fun w ↦ norm_geodesicParallelSection hγ_big hbig_le w hr₀_big }
  let eq_iso : TangentSpace (𝓡 n) (γ (-1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) (γ r₀) :=
    LinearIsometryEquiv.ofSurjective Pq
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Pq.toLinearMap)
        ((TauCeti.finrank_tangentSpace (I := 𝓡 n) (γ (-1))).trans
          (TauCeti.finrank_tangentSpace (I := 𝓡 n) (γ r₀)).symm)).mp Pq.injective)
  have heq_v : eq_iso v_neg1 = curveVelocity (𝓡 n) γ r₀ := by
    calc eq_iso v_neg1
        = curveVelocityWithin (𝓡 n) γ (Icc (-1) (r₀ + 1)) r₀ :=
          geodesicParallelSection_curveVelocityWithin hγ_big hbig_le hr₀_big
      _ = curveVelocity (𝓡 n) γ r₀ := hvel_big r₀ hr₀_big
  have hmap_orth_q : W_neg1.map (eq_iso.toLinearEquiv : _ →ₗ[ℝ] _) =
      (ℝ ∙ curveVelocity (𝓡 n) γ r₀)ᗮ := by
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span]
    simp only [Set.image_singleton, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      heq_v]
  let bOrth_γr₀ : OrthonormalBasis (Fin (Module.finrank ℝ W_neg1)) ℝ
      (ℝ ∙ curveVelocity (𝓡 n) γ r₀)ᗮ :=
    bOrth.map ((LinearIsometryEquiv.submoduleMap _ eq_iso).trans
      (LinearIsometryEquiv.ofEq _ _ hmap_orth_q))
  let f_int (i : Fin (Module.finrank ℝ W_neg1)) (t : ℝ) : ℝ :=
    (κ * Real.cosh (κ * t) / Real.sinh (κ * r₀)) ^ 2 -
      (Real.sinh (κ * t) / Real.sinh (κ * r₀)) ^ 2 *
        inner ℝ ((leviCivitaConnection (𝓡 n) M).curvatureTensor (γ t)
          (geodesicParallelSection hγ_big hbig_le (bOrth i : TangentSpace (𝓡 n) (γ (-1))) t)
          (curveVelocity (𝓡 n) γ t) (curveVelocity (𝓡 n) γ t))
          (geodesicParallelSection hγ_big hbig_le (bOrth i : TangentSpace (𝓡 n) (γ (-1))) t)
  have htrans : ∀ i : Fin (Module.finrank ℝ W_neg1),
      S ^ 2 * TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (bOrth_γr₀ i) (bOrth_γr₀ i) ≤
        4 * S * r₀ * (∫ t in (0 : ℝ)..r₀, f_int i t) * g q := fun i ↦ by
    have hw_norm : ‖(bOrth i : TangentSpace (𝓡 n) (γ (-1)))‖ = 1 := bOrth.orthonormal.1 i
    have hE_orth : inner ℝ (geodesicParallelSection hγ_big hbig_le
        (bOrth i : TangentSpace (𝓡 n) (γ (-1))) r₀) (curveVelocity (𝓡 n) γ r₀) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bOrth_γr₀ i).2
    exact transverse_hessian_le hg hg_nn hκ hr₀_pos hr₀_lt hmax hJ hγ_geo hγ_sm hγ0 hγr₀
      hvel_norm hbig_le hγ_big hvel_Icc (bOrth i : TangentSpace (𝓡 n) (γ (-1))) hw_norm hE_orth
  have hcast : (Module.finrank ℝ W_neg1 : ℝ) = (n : ℝ) - 1 := by
    rw [hfin_W, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_int_le :
      ∑ i : Fin (Module.finrank ℝ W_neg1), (∫ t in (0 : ℝ)..r₀, f_int i t) ≤
        ((n : ℝ) - 1) * (κ * Real.cosh (κ * r₀) / Real.sinh (κ * r₀)) :=
    transverse_sum_integral_le hκ hRic hr₀_pos hγ_geo hvel_norm hbig_le hγ_big hvel_big
      hvel_Icc hcast bOrth
  have hsum_trans : S ^ 2 *
      ∑ i, TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (bOrth_γr₀ i) (bOrth_γr₀ i) ≤
      4 * ((n : ℝ) - 1) * (1 + κ * r₀) * S * g q := by
    have h1 : S ^ 2 *
        ∑ i, TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (bOrth_γr₀ i) (bOrth_γr₀ i) ≤
        (4 * S * r₀ * ∑ i, ∫ t in (0 : ℝ)..r₀, f_int i t) * g q := by
      calc S ^ 2 *
            ∑ i, TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (bOrth_γr₀ i) (bOrth_γr₀ i)
          = ∑ i, S ^ 2 *
              TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (bOrth_γr₀ i) (bOrth_γr₀ i) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ i, 4 * S * r₀ * (∫ t in (0 : ℝ)..r₀, f_int i t) * g q :=
            Finset.sum_le_sum fun i _ ↦ htrans i
        _ = (∑ i, 4 * S * r₀ * (∫ t in (0 : ℝ)..r₀, f_int i t)) * g q :=
            (Finset.sum_mul _ _ _).symm
        _ = (4 * S * r₀ * ∑ i, ∫ t in (0 : ℝ)..r₀, f_int i t) * g q := by
            rw [Finset.mul_sum]
    have h2 : 4 * S * r₀ * (∑ i, ∫ t in (0 : ℝ)..r₀, f_int i t) ≤
        4 * ((n : ℝ) - 1) * (1 + κ * r₀) * S := by
      have hn1 : 0 ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [this]
      calc 4 * S * r₀ * (∑ i, ∫ t in (0 : ℝ)..r₀, f_int i t)
          ≤ 4 * S * r₀ *
              (((n : ℝ) - 1) * (κ * Real.cosh (κ * r₀) / Real.sinh (κ * r₀))) :=
            mul_le_mul_of_nonneg_left hsum_int_le (by positivity)
        _ = 4 * S * ((n : ℝ) - 1) *
              (r₀ * (κ * Real.cosh (κ * r₀) / Real.sinh (κ * r₀))) := by ring
        _ ≤ 4 * S * ((n : ℝ) - 1) * (1 + κ * r₀) :=
            mul_le_mul_of_nonneg_left (integral_sinh_profile_bound hκ hr₀_pos).2
              (by positivity)
        _ = 4 * ((n : ℝ) - 1) * (1 + κ * r₀) * S := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (hg_nn q))
  have hlap_split : TauCeti.Manifold.laplaceBeltrami (𝓡 n) g (γ r₀) =
      TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (curveVelocity (𝓡 n) γ r₀)
        (curveVelocity (𝓡 n) γ r₀) +
      ∑ i, TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (bOrth_γr₀ i) (bOrth_γr₀ i) :=
    laplaceBeltrami_eq_hessian_add_sum_orthogonal (hvel_norm r₀) bOrth_γr₀
  have hlap_q : TauCeti.Manifold.laplaceBeltrami (𝓡 n) g q =
      TauCeti.Manifold.hessian (𝓡 n) g q v₀ v₀ +
      ∑ i, TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (bOrth_γr₀ i) (bOrth_γr₀ i) := by
    calc TauCeti.Manifold.laplaceBeltrami (𝓡 n) g q
        = TauCeti.Manifold.laplaceBeltrami (𝓡 n) g (γ r₀) := by rw [hγr₀]
      _ = TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (curveVelocity (𝓡 n) γ r₀)
            (curveVelocity (𝓡 n) γ r₀) +
          ∑ i, TauCeti.Manifold.hessian (𝓡 n) g (γ r₀) (bOrth_γr₀ i) (bOrth_γr₀ i) :=
          hlap_split
      _ = TauCeti.Manifold.hessian (𝓡 n) g q v₀ v₀ +
          ∑ i, TauCeti.Manifold.hessian (𝓡 n) g (γ r₀)
            (bOrth_γr₀ i) (bOrth_γr₀ i) := by
          rw [hessian_tangentSpaceCast_eq hγr₀ (curveVelocity (𝓡 n) γ r₀)]
  rw [hlap_q, mul_add]
  linarith only [hrad, hsum_trans]

end Helpers

section MainBounds

variable {n : ℕ} {M V : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
  [CompleteSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

/-- **Calabi–Cheng–Yau–Li global Pick-invariant bound**: on a complete hyperbolic affine
sphere of dimension `n ≥ 1`, `|A|² ≤ n (n + 1) λ` everywhere. -/
theorem IsHyperbolicAffineSphere.pickNormSq_le
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ : M) :
    hS.pickNormSq p₀ ≤ (n : ℝ) * ((n : ℝ) + 1) * lam := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := hS.isContMDiffRiemannianBundle
  have _ : ProperSpace M := properSpace_of_completeSpace (I := 𝓡 n)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hzero : hS.pickNormSq p₀ = 0 := by
      let b : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) p₀) :=
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) p₀)).reindex
          (finCongr (by
            change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
            exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)))
      rw [hS.pickNormSq_eq_sum_inner_orthonormalBasis p₀ b]
      have htr : inner ℝ (b 0) (hS.pickTensor p₀ (b 0) (b 0)) = 0 := by
        have h1 := LinearMap.trace_eq_sum_inner (hS.pickTensor p₀ (b 0)).toLinearMap b
        rw [hS.trace_pickTensor p₀ (b 0), Fin.sum_univ_one] at h1
        simpa only [ContinuousLinearMap.coe_coe] using h1.symm
      rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
        real_inner_comm (b 0) (hS.pickTensor p₀ (b 0) (b 0)), htr, zero_pow two_ne_zero]
    rw [hzero]
    exact mul_nonneg (by positivity) hS.lam_pos.le
  · have hA0_nn := hS.pickNormSq_nonneg p₀
    rcases hA0_nn.eq_or_lt with hzero | hA0_pos
    · rw [← hzero]; exact mul_nonneg (by positivity) hS.lam_pos.le
    · -- For every `R > 0`, maximize `(R² - d(p₀, x)²)² |A(x)|²` on `closedBall p₀ R`.
      set κ := Real.sqrt lam
      have hκ : 0 < κ := Real.sqrt_pos.mpr hS.lam_pos
      have hκ_sq : κ ^ 2 = lam := Real.sq_sqrt hS.lam_pos.le
      have hR_bound : ∀ R : ℝ, 0 < R →
          (2 / (n : ℝ)) * hS.pickNormSq p₀ ≤
            2 * ((n : ℝ) + 1) * lam +
              (4 * (n : ℝ) + 28 + 4 * ((n : ℝ) - 1) * (1 + κ * R)) / R ^ 2 := fun R hR ↦ by
        let Φ : M → ℝ := fun x ↦ (R ^ 2 - dist p₀ x ^ 2) ^ 2 * hS.pickNormSq x
        have hΦ_cont : Continuous Φ := by
          have h1 : Continuous (fun x : M ↦ dist p₀ x) := continuous_const.dist continuous_id
          exact ((continuous_const.sub (h1.pow 2)).pow 2).mul hS.contMDiff_pickNormSq.continuous
        obtain ⟨q, hq_mem, hq_max⟩ := (isCompact_closedBall p₀ R).exists_isMaxOn
          ⟨p₀, Metric.mem_closedBall_self hR.le⟩ hΦ_cont.continuousOn
        have hΦ_p₀ : Φ p₀ = R ^ 4 * hS.pickNormSq p₀ := by
          simp only [Φ, dist_self, zero_pow two_ne_zero, sub_zero]; ring
        have hΦ_ge : R ^ 4 * hS.pickNormSq p₀ ≤ Φ q := by
          rw [← hΦ_p₀]; exact hq_max (Metric.mem_closedBall_self hR.le)
        have hΦ_pos : 0 < Φ q := (mul_pos (pow_pos hR 4) hA0_pos).trans_le hΦ_ge
        set r₀ := dist p₀ q
        set S := R ^ 2 - r₀ ^ 2
        have hAq_pos : 0 < hS.pickNormSq q := by
          by_contra! hle
          have h0 : hS.pickNormSq q = 0 := le_antisymm hle (hS.pickNormSq_nonneg q)
          simp only [Φ, h0, mul_zero] at hΦ_pos
          exact lt_irrefl 0 hΦ_pos
        have hr₀_le : r₀ ≤ R := by
          simpa only [Metric.mem_closedBall, dist_comm] using hq_mem
        have hr₀_lt : r₀ < R := by
          rcases hr₀_le.eq_or_lt with heq | hlt
          · exfalso
            have h0 : R ^ 2 - r₀ ^ 2 = 0 := by rw [heq, sub_self]
            have hΦ0 : Φ q = 0 := by simp [Φ, r₀, h0]
            linarith
          · exact hlt
        have hS_pos : 0 < S := by dsimp only [S]; nlinarith [dist_nonneg (x := p₀) (y := q)]
        have hS_le : S ≤ R ^ 2 := by dsimp only [S]; nlinarith
        -- Upper bound on `S² * Δ(|A|²)(q)`.
        have hlap_upper : S ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) hS.pickNormSq q ≤
            (4 * (n : ℝ) + 28 + 4 * ((n : ℝ) - 1) * (1 + κ * R)) * R ^ 2 *
              hS.pickNormSq q := by
          rcases (dist_nonneg (x := p₀) (y := q)).eq_or_lt with h0 | hr₀_pos
          · have hqp : q = p₀ := dist_eq_zero.mp h0.symm |>.symm
            subst hqp
            have hS_eq : S = R ^ 2 := by simp [S, r₀]
            have h0b := laplaceBeltrami_le_at_max_zero hS.contMDiff_pickNormSq
              hS.pickNormSq_nonneg hR (fun x hx ↦ hq_max hx)
            have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              linarith
            have hextra : 0 ≤ (28 + 4 * ((n : ℝ) - 1) * (1 + κ * R)) * R ^ 2 *
                hS.pickNormSq q := by positivity
            have hS2 : S ^ 2 = R ^ 4 := by rw [hS_eq]; ring
            rw [hS2]; linarith
          · have hRic : ∀ (x : M) (X : TangentSpace (𝓡 n) x),
                -(((n : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
                  (leviCivitaConnection (𝓡 n) M).ricciTensor x X X := fun x X ↦ by
              rw [hκ_sq]; exact hS.ricciTensor_ge x X
            have hposb := laplaceBeltrami_le_at_max_pos hn2 hκ hRic hS.contMDiff_pickNormSq
              hS.pickNormSq_nonneg hr₀_pos hr₀_lt (fun x hx ↦ hq_max hx)
            have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              linarith
            have hterm1 : 24 * r₀ ^ 2 + 4 * S ≤ 28 * R ^ 2 := by
              have : r₀ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr₀_pos.le hr₀_le 2
              nlinarith
            have hterm2 : 4 * ((n : ℝ) - 1) * (1 + κ * r₀) * S ≤
                4 * ((n : ℝ) - 1) * (1 + κ * R) * R ^ 2 := by
              have h1 : 1 + κ * r₀ ≤ 1 + κ * R := by nlinarith
              have h2 : (1 + κ * r₀) * S ≤ (1 + κ * R) * R ^ 2 :=
                mul_le_mul h1 hS_le hS_pos.le (by positivity)
              nlinarith
            have hterm3 : (0 : ℝ) ≤ 4 * (n : ℝ) * R ^ 2 := by positivity
            nlinarith
        -- Combine with Calabi's differential inequality at `q`.
        have hcal := hS.laplaceBeltrami_pickNormSq_ge hn q
        have hcal_S2 : S ^ 2 * ((2 / (n : ℝ)) * hS.pickNormSq q ^ 2 -
            2 * ((n : ℝ) + 1) * lam * hS.pickNormSq q) ≤
            S ^ 2 * TauCeti.Manifold.laplaceBeltrami (𝓡 n) hS.pickNormSq q :=
          mul_le_mul_of_nonneg_left hcal (sq_nonneg S)
        have hcomb : (2 / (n : ℝ)) * (S ^ 2 * hS.pickNormSq q) * hS.pickNormSq q ≤
            (2 * ((n : ℝ) + 1) * lam * S ^ 2 +
              (4 * (n : ℝ) + 28 + 4 * ((n : ℝ) - 1) * (1 + κ * R)) * R ^ 2) *
              hS.pickNormSq q := by linarith
        have hcancel : (2 / (n : ℝ)) * (S ^ 2 * hS.pickNormSq q) ≤
            2 * ((n : ℝ) + 1) * lam * S ^ 2 +
              (4 * (n : ℝ) + 28 + 4 * ((n : ℝ) - 1) * (1 + κ * R)) * R ^ 2 :=
          le_of_mul_le_mul_right hcomb hAq_pos
        have hS2_le : S ^ 2 ≤ R ^ 4 := by
          have h := pow_le_pow_left₀ hS_pos.le hS_le 2
          nlinarith
        have hLHS_ge : (2 / (n : ℝ)) * (R ^ 4 * hS.pickNormSq p₀) ≤
            (2 / (n : ℝ)) * (S ^ 2 * hS.pickNormSq q) :=
          mul_le_mul_of_nonneg_left hΦ_ge (by positivity)
        have hRHS_le : 2 * ((n : ℝ) + 1) * lam * S ^ 2 ≤
            2 * ((n : ℝ) + 1) * lam * R ^ 4 :=
          mul_le_mul_of_nonneg_left hS2_le (by positivity [hS.lam_pos.le])
        have hR4 : (2 / (n : ℝ)) * hS.pickNormSq p₀ * R ^ 4 ≤
            (2 * ((n : ℝ) + 1) * lam +
              (4 * (n : ℝ) + 28 + 4 * ((n : ℝ) - 1) * (1 + κ * R)) / R ^ 2) * R ^ 4 := by
          have hdiv : (4 * (n : ℝ) + 28 + 4 * ((n : ℝ) - 1) * (1 + κ * R)) / R ^ 2 * R ^ 4 =
              (4 * (n : ℝ) + 28 + 4 * ((n : ℝ) - 1) * (1 + κ * R)) * R ^ 2 := by
            field_simp
          nlinarith
        exact le_of_mul_le_mul_right hR4 (pow_pos hR 4)
      -- Let `R → ∞` to drop the `O(1/R + 1/R²)` error term.
      have hle : (2 / (n : ℝ)) * hS.pickNormSq p₀ ≤ 2 * ((n : ℝ) + 1) * lam := by
        by_contra! hgt
        set ε := (2 / (n : ℝ)) * hS.pickNormSq p₀ - 2 * ((n : ℝ) + 1) * lam
        have hε : 0 < ε := sub_pos.mpr hgt
        set C₀ := 4 * (n : ℝ) + 28 + 4 * ((n : ℝ) - 1)
        set C₁ := 4 * ((n : ℝ) - 1) * κ
        have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        have hC₀ : 0 ≤ C₀ := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          dsimp only [C₀]; linarith
        have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (by positivity) hn1) hκ.le
        set R := max 1 ((C₀ + C₁ + 1) / ε)
        have hR1 : 1 ≤ R := le_max_left _ _
        have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
        have hR_ge : (C₀ + C₁ + 1) / ε ≤ R := le_max_right _ _
        have hεR : C₀ + C₁ + 1 ≤ ε * R := by
          rwa [div_le_iff₀ hε, mul_comm] at hR_ge
        have hnum : 4 * (n : ℝ) + 28 + 4 * ((n : ℝ) - 1) * (1 + κ * R) = C₀ + C₁ * R := by
          dsimp only [C₀, C₁]; ring
        have hlt_ε : (C₀ + C₁ * R) / R ^ 2 < ε := by
          rw [div_lt_iff₀ (pow_pos hR_pos 2)]
          have hC₀R : C₀ ≤ C₀ * R := le_mul_of_one_le_right hC₀ hR1
          have hRR : (C₀ + C₁ + 1) * R ≤ ε * R ^ 2 := by
            calc (C₀ + C₁ + 1) * R ≤ (ε * R) * R := mul_le_mul_of_nonneg_right hεR hR_pos.le
              _ = ε * R ^ 2 := by ring
          linarith
        have hRb := hR_bound R hR_pos
        rw [hnum] at hRb
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hmul : 2 * hS.pickNormSq p₀ ≤ 2 * ((n : ℝ) * ((n : ℝ) + 1) * lam) := by
        have h := mul_le_mul_of_nonneg_left hle hn_pos.le
        have h1 : (n : ℝ) * ((2 / (n : ℝ)) * hS.pickNormSq p₀) = 2 * hS.pickNormSq p₀ := by
          field_simp
        have h2 : (n : ℝ) * (2 * ((n : ℝ) + 1) * lam) =
            2 * ((n : ℝ) * ((n : ℝ) + 1) * lam) := by ring
        rw [h1, h2] at h
        exact h
      linarith only [hmul]

/-- **Exponential conormal growth bound**: on a complete hyperbolic affine sphere of dimension
`n ≥ 1`, for any `p₀, p : M`,
`lam * ν p (f p₀) ≤ exp ((√lam + √(n (n + 1) lam)) * dist p₀ p)`. -/
theorem IsHyperbolicAffineSphere.mul_conormal_imm_le_exp
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p₀ p : M) :
    lam * ν p (f p₀) ≤
      Real.exp ((Real.sqrt lam + Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) * lam)) * dist p₀ p) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := hS.isContMDiffRiemannianBundle
  set α := Real.sqrt lam + Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) * lam)
  rcases eq_or_ne p p₀ with rfl | hne
  · rw [hS.conormal_imm p, dist_self, mul_zero, Real.exp_zero, mul_inv_cancel₀ hS.lam_pos.ne']
  · set r₀ := dist p₀ p
    have hr₀_pos : 0 < r₀ := dist_pos.mpr hne.symm
    obtain ⟨v_exp, hv_eq, hv_norm⟩ :=
      exists_riemannianExp_eq_and_norm_eq_dist
        (expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p₀) p
    let u : TangentSpace (𝓡 n) p₀ := r₀⁻¹ • v_exp
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀_pos, hv_norm]
      exact inv_mul_cancel₀ hr₀_pos.ne'
    have hJ : geodesicInterval (𝓡 n) M p₀ u = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
    let γ := maximalGeodesic (𝓡 n) M p₀ u
    have hγ_geo : IsGeodesicCurveOn (𝓡 n) γ univ := by
      rw [← hJ]; exact (isGeodesicCurveOnFrom_maximalGeodesic p₀ u).isGeodesicCurveOn
    have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ :=
      contMDiffOn_univ.mp hγ_geo.contMDiffOn_infty
    have hγ0 : γ 0 = p₀ := maximalGeodesic_zero p₀ u
    have hγr₀ : γ r₀ = p := by
      change maximalGeodesic (𝓡 n) M p₀ u r₀ = p
      rw [← riemannianExp_smul p₀ u r₀]
      have hsm : r₀ • u = v_exp := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
      rw [hsm, hv_eq]
    have hvel_norm : ∀ s : ℝ, ‖curveVelocity (𝓡 n) γ s‖ = 1 := fun s ↦ by
      have h1 := norm_curveVelocityWithin_maximalGeodesic (I := 𝓡 n) (p := p₀) (v := u)
        (hJ ▸ mem_univ s)
      rw [hJ, curveVelocityWithin_univ, hu_norm] at h1
      exact h1
    let ev : StrongDual ℝ (StrongDual ℝ V) := NormedSpace.inclusionInDoubleDual ℝ V (f p₀)
    let w : M → ℝ := fun q ↦ ν q (f p₀)
    have hw_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w :=
      ev.contDiff.contMDiff.comp hS.contMDiff_conormal
    have hdw : ∀ (q : M) (X : TangentSpace (𝓡 n) q),
        mvfderiv (𝓡 n) w q X = (mvfderiv (𝓡 n) ν q X) (f p₀) := fun q X ↦
      ev.mvfderiv_comp_apply ((hS.contMDiff_conormal q).mdifferentiableAt (by simp)) X
    have hgrad_p₀ : mgradient (𝓡 n) w p₀ = 0 := by
      have h0 : ∀ X : TangentSpace (𝓡 n) p₀,
          inner ℝ (mgradient (𝓡 n) w p₀) X = 0 := fun X ↦ by
        rw [inner_mgradient, hdw p₀ X]
        have hlam := hS.dconormal_affineNormal p₀ X
        rw [map_smul, smul_eq_mul] at hlam
        exact (mul_eq_zero.mp hlam).resolve_left hS.lam_pos.ne'
      have hsq : ‖mgradient (𝓡 n) w p₀‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]; exact h0 _
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let E : ℝ → ℝ := fun s ↦ lam * w (γ s) ^ 2 + ‖mgradient (𝓡 n) w (γ s)‖ ^ 2
    have hE0 : E 0 = lam⁻¹ := by
      dsimp only [E]; rw [hγ0, hgrad_p₀, norm_zero, zero_pow two_ne_zero, add_zero]
      dsimp only [w]; rw [hS.conormal_imm p₀]; field_simp [hS.lam_pos.ne']
    have hE_deriv : ∀ s : ℝ, ∃ dE : ℝ, HasDerivAt E dE s ∧ dE ≤ 2 * α * E s :=
      fun s ↦ by
        have hw1 : HasDerivAt (w ∘ γ)
            (inner ℝ (mgradient (𝓡 n) w (γ s)) (curveVelocity (𝓡 n) γ s)) s := by
          simpa only [inner_mgradient] using hasDerivAt_comp_curve hw_sm hγ_sm s
        have h1 : HasDerivAt (fun r ↦ lam * w (γ r) ^ 2)
            (2 * lam * w (γ s) *
              inner ℝ (mgradient (𝓡 n) w (γ s)) (curveVelocity (𝓡 n) γ s)) s :=
          ((hw1.pow 2).const_mul lam).congr_deriv (by dsimp only [Function.comp_apply]; ring)
        have h2 := hasDerivAt_norm_sq_mgradient_comp_curve hw_sm hγ_sm s
        refine ⟨_, h1.add h2, ?_⟩
        rw [hS.hessian_conormal_eval (f p₀) (γ s) (curveVelocity (𝓡 n) γ s)
          (mgradient (𝓡 n) w (γ s)), ← hdw, ← inner_mgradient,
          real_inner_comm (curveVelocity (𝓡 n) γ s)]
        set ws := w (γ s)
        set gs := mgradient (𝓡 n) w (γ s)
        set vs := curveVelocity (𝓡 n) γ s
        have hvs_norm : ‖vs‖ = 1 := hvel_norm s
        have hterm1 : 4 * lam * ws * inner ℝ gs vs ≤ 2 * Real.sqrt lam * E s := by
          have hcs : |inner ℝ gs vs| ≤ ‖gs‖ := by
            have h := abs_real_inner_le_norm gs vs
            rwa [hvs_norm, mul_one] at h
          have habs : 4 * lam * ws * inner ℝ gs vs ≤ 4 * lam * |ws| * ‖gs‖ := by
            calc 4 * lam * ws * inner ℝ gs vs
                ≤ |4 * lam * ws * inner ℝ gs vs| := le_abs_self _
              _ = 4 * lam * |ws| * |inner ℝ gs vs| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
                    abs_of_pos hS.lam_pos]
              _ ≤ 4 * lam * |ws| * ‖gs‖ :=
                  mul_le_mul_of_nonneg_left hcs (by positivity [hS.lam_pos.le])
          have ham : 2 * (Real.sqrt lam * |ws|) * ‖gs‖ ≤ lam * ws ^ 2 + ‖gs‖ ^ 2 := by
            have hsq : 0 ≤ (Real.sqrt lam * |ws| - ‖gs‖) ^ 2 := sq_nonneg _
            have hrt : (Real.sqrt lam * |ws|) ^ 2 = lam * ws ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hS.lam_pos.le, sq_abs]
            nlinarith
          have hsqrt : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hS.lam_pos.le
          have hmul := mul_le_mul_of_nonneg_left ham (by positivity : 0 ≤ 2 * Real.sqrt lam)
          have hlhs : 2 * Real.sqrt lam * (2 * (Real.sqrt lam * |ws|) * ‖gs‖) =
              4 * lam * |ws| * ‖gs‖ := by
            calc 2 * Real.sqrt lam * (2 * (Real.sqrt lam * |ws|) * ‖gs‖)
                = 4 * (Real.sqrt lam * Real.sqrt lam) * |ws| * ‖gs‖ := by ring
              _ = 4 * lam * |ws| * ‖gs‖ := by rw [hsqrt]
          have hEs : lam * ws ^ 2 + ‖gs‖ ^ 2 = E s := rfl
          linarith
        have hterm2 : -2 * inner ℝ gs (hS.pickTensor (γ s) vs gs) ≤
            2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) * lam) * E s := by
          have hcs : -inner ℝ gs (hS.pickTensor (γ s) vs gs) ≤
              ‖gs‖ * ‖hS.pickTensor (γ s) vs gs‖ :=
            (neg_le_abs _).trans (abs_real_inner_le_norm gs _)
          have hop :
              ‖hS.pickTensor (γ s) vs gs‖ ≤ Real.sqrt (hS.pickNormSq (γ s)) * ‖gs‖ := by
            have h := hS.norm_pickTensor_le (γ s) vs gs
            rwa [hvs_norm, mul_one] at h
          have hpb : Real.sqrt (hS.pickNormSq (γ s)) ≤
              Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) * lam) :=
            Real.sqrt_le_sqrt (hS.pickNormSq_le hn (γ s))
          have hgs_le : ‖gs‖ ^ 2 ≤ E s := by
            dsimp only [E, gs]; nlinarith [hS.lam_pos, sq_nonneg (w (γ s))]
          have h1 : ‖gs‖ * ‖hS.pickTensor (γ s) vs gs‖ ≤
              Real.sqrt ((n : ℝ) * ((n : ℝ) + 1) * lam) * ‖gs‖ ^ 2 := by
            have ha := mul_le_mul_of_nonneg_left hop (norm_nonneg gs)
            have hb := mul_le_mul_of_nonneg_right hpb (sq_nonneg ‖gs‖)
            nlinarith
          have h2 := mul_le_mul_of_nonneg_left hgs_le
            (Real.sqrt_nonneg ((n : ℝ) * ((n : ℝ) + 1) * lam))
          nlinarith
        have hcomm : inner ℝ vs gs = inner ℝ gs vs := real_inner_comm gs vs
        have hw_val : ν (γ s) (f p₀) = ws := rfl
        rw [hw_val, hcomm]
        dsimp only [α]
        linarith
    -- Decay of `G(s) = exp(-2 α s) * E(s)` on `[0, r₀]`.
    let G : ℝ → ℝ := fun s ↦ Real.exp (-(2 * α) * s) * E s
    have hG_deriv : ∀ s : ℝ, ∃ dG : ℝ, HasDerivAt G dG s ∧ dG ≤ 0 := fun s ↦ by
      obtain ⟨dE, hdE, hdE_le⟩ := hE_deriv s
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(2 * α) * r))
          (-(2 * α) * Real.exp (-(2 * α) * s)) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ -(2 * α) * r) (-(2 * α)) s :=
          ((hasDerivAt_id' s).const_mul (-(2 * α))).congr_deriv (by ring)
        exact ((Real.hasDerivAt_exp (-(2 * α) * s)).comp s hlin).congr_deriv (by ring)
      refine ⟨Real.exp (-(2 * α) * s) * (dE - 2 * α * E s),
        (hexp.mul hdE).congr_deriv (by ring),
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)⟩
    have hG_anti : AntitoneOn G (Icc 0 r₀) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 r₀)
        (fun s _ ↦ (hG_deriv s).choose_spec.1.continuousAt.continuousWithinAt)
        (fun s _ ↦ (hG_deriv s).choose_spec.1.differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by
          obtain ⟨dG, hdG, hdG_le⟩ := hG_deriv s
          rw [hdG.deriv]; exact hdG_le)
    have hGr₀ : G r₀ ≤ G 0 :=
      hG_anti ⟨le_rfl, hr₀_pos.le⟩ ⟨hr₀_pos.le, le_rfl⟩ hr₀_pos.le
    have hEr₀ : E r₀ ≤ lam⁻¹ * Real.exp (2 * α * r₀) := by
      dsimp only [G] at hGr₀
      simp only [mul_zero, Real.exp_zero, one_mul, hE0] at hGr₀
      have hmul := mul_le_mul_of_nonneg_left hGr₀ (Real.exp_pos (2 * α * r₀)).le
      have hcan : Real.exp (2 * α * r₀) * (Real.exp (-(2 * α) * r₀) * E r₀) = E r₀ := by
        rw [← mul_assoc, ← Real.exp_add, show 2 * α * r₀ + -(2 * α) * r₀ = 0 by ring,
          Real.exp_zero, one_mul]
      rw [hcan] at hmul
      linarith
    have hsq : (lam * ν p (f p₀)) ^ 2 ≤ Real.exp (α * r₀) ^ 2 := by
      have hw_le : lam * w p ^ 2 ≤ E r₀ := by
        dsimp only [E]; rw [hγr₀]; linarith [sq_nonneg ‖mgradient (𝓡 n) w p‖]
      have h1 := mul_le_mul_of_nonneg_left (hw_le.trans hEr₀) hS.lam_pos.le
      have h2 : lam * (lam * w p ^ 2) = (lam * ν p (f p₀)) ^ 2 := by dsimp only [w]; ring
      have h3 : lam * (lam⁻¹ * Real.exp (2 * α * r₀)) = Real.exp (α * r₀) ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hS.lam_pos.ne', one_mul, sq, ← Real.exp_add]
        congr 1; ring
      linarith
    have habs : |lam * ν p (f p₀)| ≤ Real.exp (α * r₀) := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.exp_pos _).le] at h1
    exact (le_abs_self _).trans habs

end MainBounds

end TauCeti

end
