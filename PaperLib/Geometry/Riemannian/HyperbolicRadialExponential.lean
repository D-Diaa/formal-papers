/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic

import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Proper

/-!
# Hyperbolic Radial Exponential Rigidity

Formalizes the radial geodesic ODE profile, global minimum attainment, and radial hyperbolic
Jacobi field diffeomorphism rigidity (`C₁ < 0` regime of Kanai's theorem) on a complete,
connected, Hausdorff, boundaryless smooth Riemannian manifold $(M, g)$ admitting a smooth
function $s \ge B > 0$ satisfying
$$\mathrm{Hess}\,s = \alpha^2 s\,g, \qquad \|\nabla s\|_g^2 = \alpha^2(s^2 - B^2)$$
($\alpha > 0$). Following a unit-speed geodesic in the direction $-\nabla s / \|\nabla s\|_g$
reaches a global minimum $o \in M$ with $s(o) = B$ and $\nabla s(o) = 0$; along every radial
geodesic $\gamma(t) = \exp_o(tv)$, $s(\gamma(t)) = B\cosh(\alpha\|v\|t)$ and every orthogonal
radial Jacobi field satisfies $D_t^2 J = \alpha^2\|v\|^2 J$, proving that $\exp_o : T_o M \to M$
is a global smooth diffeomorphism satisfying the hyperbolic metric distortion identity.

## Main declarations

- `Manifold.comp_maximalGeodesic_eq_of_hessian_eq_sq_mul`: radial hyperbolic geodesic ODE
  profile for solutions to `Hess s = α² s g`.
- `Manifold.exists_min_of_hessian_eq_sq_mul`: existence of a global minimum `o ∈ M` with
  `s(o) = B` along the steepest-descent geodesic.
- `Manifold.exists_exp_diffeo_norm_sq_of_min`: global smooth diffeomorphism `Φ_exp : T_o M ≃ₘ^∞ M`
  extending `riemannianExp I M o` with exact hyperbolic differential norm-squared formula.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Metric Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Manifold

open TauCeti TauCeti.Manifold

section Helpers

private lemma hasDerivAt_exp_mul (c r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * r)) r := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (c * r)).comp r ((hasDerivAt_id r).const_mul c)

private lemma hasDerivAt_sinh_mul (c r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sinh (c * u)) (c * Real.cosh (c * r)) r := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sinh (c * r)).comp r ((hasDerivAt_id r).const_mul c)

private lemma hasDerivAt_cosh_mul (c r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cosh (c * u)) (c * Real.sinh (c * r)) r := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cosh (c * r)).comp r ((hasDerivAt_id r).const_mul c)

private lemma geodesicInterval_eq_univ_of_complete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ z : M, IsGeodesicallyCompleteAt I M z) (x : M) (v : TangentSpace I x) :
    geodesicInterval I M x v = univ := by
  rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp x), preimage_univ]

private lemma isGeodesicCurve_maximalGeodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ z : M, IsGeodesicallyCompleteAt I M z) (x : M) (v : TangentSpace I x) :
    IsGeodesicCurve I (maximalGeodesic I M x v) :=
  isGeodesicCurveOn_univ.mp (geodesicInterval_eq_univ_of_complete hcomp x v ▸
    (isGeodesicCurveOnFrom_maximalGeodesic x v).isGeodesicCurveOn)

private lemma curveVelocity_maximalGeodesic_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (x : M) (v : TangentSpace I x) :
    curveVelocity I (maximalGeodesic I M x v) 0 = v := by
  have hcv : curveVelocity I (maximalGeodesic I M x v) 0 =
      curveVelocityWithin I (maximalGeodesic I M x v) (geodesicInterval I M x v) 0 :=
    (curveVelocityWithin_of_mem_nhds
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).symm
  exact eq_of_heq (hcv ▸ (isGeodesicCurveOnFrom_maximalGeodesic x v).velocity_heq)

end Helpers

section HyperbolicRadialExponential

private lemma real_cosh_eq_one_iff {x : ℝ} : Real.cosh x = 1 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [Real.cosh_eq, Real.exp_neg] at h
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have hsq : (Real.exp x - 1) ^ 2 = 0 := by field_simp [hexp] at h; linarith
  have hlog := congrArg Real.log (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rwa [Real.log_exp, Real.log_one] at hlog

private theorem eq_zero_of_deriv_deriv_eq_sq_mul {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    {c : ℝ} (hc : 0 < c) (hd2 : ∀ t : ℝ, deriv (deriv u) t = c ^ 2 * u t)
    (hu0 : u 0 = 0) (hdu0 : deriv u 0 = 0) (t : ℝ) : u t = 0 := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by simp)
  have hdu_diff : Differentiable ℝ (deriv u) :=
    ((contDiff_succ_iff_deriv (n := ∞)).mp hu).2.2.differentiable (by simp)
  have hconst : ∀ s : ℝ, s ^ 2 = 1 → Real.exp (s * c * t) * (deriv u t - s * c * u t) = 0 :=
    fun s hs2 ↦ by
      let F : ℝ → ℝ := fun x ↦ Real.exp (s * c * x) * (deriv u x - s * c * u x)
      have hF_diff : Differentiable ℝ F :=
        (Real.differentiable_exp.comp (differentiable_const (s * c) |>.mul differentiable_id)).mul
          (hdu_diff.sub (differentiable_const (s * c) |>.mul hu_diff))
      have h1 := is_const_of_deriv_eq_zero hF_diff (fun r ↦ by
        have hg : HasDerivAt (fun x : ℝ ↦ deriv u x - s * c * u x)
            (c ^ 2 * u r - s * c * deriv u r) r := by
          have h' := (hdu_diff r).hasDerivAt; rw [hd2 r] at h'
          exact h'.sub ((hu_diff r).hasDerivAt.const_mul (s * c))
        have hprod : HasDerivAt F
            (s * c * Real.exp (s * c * r) * (deriv u r - s * c * u r) +
              Real.exp (s * c * r) * (c ^ 2 * u r - s * c * deriv u r)) r :=
          (hasDerivAt_exp_mul (s * c) r).mul hg
        rw [hprod.deriv]
        linear_combination -Real.exp (s * c * r) * c ^ 2 * u r * hs2) t 0
      simpa [F, hu0, hdu0] using h1
  have h1 : deriv u t - c * u t = 0 := by
    have h := hconst 1 (by norm_num)
    simpa using (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
  have h2 : deriv u t + c * u t = 0 := by
    have h := hconst (-1) (by norm_num)
    simpa [sub_eq_add_neg] using (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
  exact (mul_eq_zero.mp (by linarith : 2 * c * u t = 0)).resolve_left (by linarith)

/-- **Hyperbolic geodesic ODE profile**: on a geodesically complete, Hausdorff, boundaryless
smooth Riemannian manifold `(M, g)`, along any maximal geodesic `γ(t) = exp_x(t v)`, a smooth
solution `s : M → ℝ` to `Hess s = α² s g` (`α > 0`) satisfies
`s(γ(t)) = s(x) cosh(α ‖v‖ t) + (⟪∇s(x), v⟫ / (α ‖v‖)) sinh(α ‖v‖ t)` for `v ≠ 0`. -/
theorem comp_maximalGeodesic_eq_of_hessian_eq_sq_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) {α : ℝ} (hα : 0 < α)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = α ^ 2 * s x * inner ℝ u v)
    (x : M) (v : TangentSpace I x) (t : ℝ) :
    s (maximalGeodesic I M x v t) =
      @ite ℝ (v = 0) (Classical.propDecidable _) (s x)
        (s x * Real.cosh (α * ‖v‖ * t) +
          (inner ℝ (mgradient I s x) v / (α * ‖v‖)) * Real.sinh (α * ‖v‖ * t)) := by
  classical
  split_ifs with hv
  · subst hv; simp
  · let γ := maximalGeodesic I M x v
    have hgeo := isGeodesicCurve_maximalGeodesic hcomp x v
    have hγ_sm := hgeo.contMDiff_infty
    have hγ_diff : ∀ r : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r := fun r ↦
      (hγ_sm.mdifferentiable (by simp)) r
    have hγ0 : γ 0 = x := maximalGeodesic_zero x v
    have hvel0 : curveVelocity I γ 0 = v := curveVelocity_maximalGeodesic_zero x v
    have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hG_sm : CMDiff ∞ (T% (mgradient I s)) := contMDiff_mgradient (n := ∞) (by simpa using hs)
    have hd1 : deriv (s ∘ γ) = fun r : ℝ ↦ inner ℝ (mgradient I s (γ r)) (curveVelocity I γ r) :=
      funext fun r ↦ by
        rw [(hasDerivAt_comp_curve ((hs.mdifferentiable (by simp)) (γ r))
          (hasMFDerivAt_curveVelocity (hγ_diff r))).deriv, ← inner_mgradient]
    have hd2 : ∀ r : ℝ, deriv (deriv (s ∘ γ)) r = (α * ‖v‖) ^ 2 * (s ∘ γ) r := fun r ↦ by
      have hd := (isMetricCompatible_leviCivitaConnection (I := I)
        (M := M)).hasDerivAt_inner_alongCurve
        (hγ_diff r)
        (differentiableAt_sectionCoord γ (fun u ↦ mgradient I s (γ u))
          (((hG_sm.mdifferentiable (by simp)) (γ r)).comp r (hγ_diff r))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)))
        (differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
          (hγ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ r))
      have hacc : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) r = 0 := by
        rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hgeo).2 r
      have hbr_norm : ∀ (y : M) (_ : y = x) (w : TangentSpace I y), w ≍ v → ‖w‖ = ‖v‖ := by
        rintro _ rfl _ rfl; rfl
      rw [hd1, hd.deriv, alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I s)
        (hasMFDerivAt_curveVelocity (hγ_diff r)) ((hG_sm.mdifferentiable (by simp)) (γ r)),
        hacc, inner_zero_right, add_zero, ← hessian_def, hH, real_inner_self_eq_norm_sq,
        hgeo.norm_curveVelocity_eq r 0,
        hbr_norm (γ 0) hγ0 (curveVelocity I γ 0) (heq_of_eq hvel0)]
      change α ^ 2 * (s ∘ γ) r * ‖v‖ ^ 2 = _; ring
    set c : ℝ := α * ‖v‖
    have hc : 0 < c := mul_pos hα (norm_pos_iff.mpr hv)
    let u_mod : ℝ → ℝ := fun r ↦
      s x * Real.cosh (c * r) + (inner ℝ (mgradient I s x) v / c) * Real.sinh (c * r)
    have hu_mod_sm : ContDiff ℝ ∞ u_mod :=
      (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))
    have hu_mod_d1 : ∀ r : ℝ, deriv u_mod r = c * s x * Real.sinh (c * r) +
        inner ℝ (mgradient I s x) v * Real.cosh (c * r) := fun r ↦ by
      have hd : HasDerivAt u_mod (c * s x * Real.sinh (c * r) +
          inner ℝ (mgradient I s x) v * Real.cosh (c * r)) r := by
        convert (((hasDerivAt_cosh_mul c r).const_mul (s x)).add
          ((hasDerivAt_sinh_mul c r).const_mul (inner ℝ (mgradient I s x) v / c))) using 1
        have hc_ne : c ≠ 0 := hc.ne'; field_simp [hc_ne]
      exact hd.deriv
    have hu_mod_d2 : ∀ r : ℝ, deriv (deriv u_mod) r = c ^ 2 * u_mod r := fun r ↦ by
      have hd : HasDerivAt (fun x' : ℝ ↦ c * s x * Real.sinh (c * x') +
          inner ℝ (mgradient I s x) v * Real.cosh (c * x')) (c ^ 2 * u_mod r) r := by
        convert (((hasDerivAt_sinh_mul c r).const_mul (c * s x)).add
          ((hasDerivAt_cosh_mul c r).const_mul (inner ℝ (mgradient I s x) v))) using 1
        dsimp only [u_mod]; have hc_ne : c ≠ 0 := hc.ne'; field_simp [hc_ne]
      rw [funext hu_mod_d1]; exact hd.deriv
    have hdiff_sm : ContDiff ℝ ∞ ((s ∘ γ) - u_mod) :=
      (contMDiff_iff_contDiff.mp (hs.comp hγ_sm)).sub hu_mod_sm
    have hdiff_d1 : ∀ r : ℝ, deriv ((s ∘ γ) - u_mod) r = deriv (s ∘ γ) r - deriv u_mod r :=
      fun r ↦ (((contMDiff_iff_contDiff.mp
        (hs.comp hγ_sm)).differentiable (by simp) r).hasDerivAt.sub
        ((hu_mod_sm.differentiable (by simp) r).hasDerivAt)).deriv
    have hdiff_d2 : ∀ r : ℝ, deriv (deriv ((s ∘ γ) - u_mod)) r = c ^ 2 * ((s ∘ γ) - u_mod) r :=
      fun r ↦ by
        rw [funext hdiff_d1]
        have hs1 := ((contDiff_succ_iff_deriv (n := ∞)).mp
          (contMDiff_iff_contDiff.mp (hs.comp hγ_sm))).2.2.differentiable (by simp)
        have hu1 := ((contDiff_succ_iff_deriv (n := ∞)).mp hu_mod_sm).2.2.differentiable (by simp)
        have hd : HasDerivAt (fun x' : ℝ ↦ deriv (s ∘ γ) x' - deriv u_mod x')
            (deriv (deriv (s ∘ γ)) r - deriv (deriv u_mod) r) r :=
          (hs1 r).hasDerivAt.sub (hu1 r).hasDerivAt
        rw [hd.deriv, hd2 r, hu_mod_d2 r]
        change c ^ 2 * (s ∘ γ) r - c ^ 2 * u_mod r = c ^ 2 * ((s ∘ γ) r - u_mod r); ring
    have h0_der : deriv ((s ∘ γ) - u_mod) 0 = 0 := by
      rw [hdiff_d1 0, hd1, hu_mod_d1 0]
      dsimp only
      have hbr : ∀ (y : M) (_ : y = x) (w : TangentSpace I y),
          w ≍ v → inner ℝ (mgradient I s y) w = inner ℝ (mgradient I s x) v := by
        rintro _ rfl _ rfl; rfl
      rw [hbr (γ 0) hγ0 (curveVelocity I γ 0) (heq_of_eq hvel0)]
      simp only [mul_zero, Real.sinh_zero, Real.cosh_zero, mul_one, zero_add, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_deriv_deriv_eq_sq_mul hdiff_sm hc hdiff_d2
      (by change s (γ 0) - u_mod 0 = 0; simp [hγ0, u_mod]) h0_der t)

/-- **Global minimum attainment**: on a geodesically complete, Hausdorff, boundaryless smooth
Riemannian manifold `(M, g)`, a smooth solution `s : M → ℝ` to `Hess s = α² s g` (`α > 0`,
`B > 0`) satisfying `‖∇s‖² = α² (s² - B²)` and `B ≤ s x₀` attains the value `B` at some
point `o ∈ M` along the unit-speed geodesic from `x₀` in the direction `-∇s(x₀)`. -/
theorem exists_min_of_hessian_eq_sq_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) {α B : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = α ^ 2 * s x * inner ℝ u v)
    (hcons : ∀ x : M, ‖mgradient I s x‖ ^ 2 = α ^ 2 * (s x ^ 2 - B ^ 2))
    (x₀ : M) (hx₀ : B ≤ s x₀) :
    ∃ o : M, s o = B := by
  classical
  rcases eq_or_lt_of_le hx₀ with heq | hlt
  · exact ⟨x₀, heq.symm⟩
  · set g₀ := mgradient I s x₀
    have hsq_pos : 0 < s x₀ ^ 2 - B ^ 2 := by nlinarith
    have hgnorm : ‖g₀‖ = α * Real.sqrt (s x₀ ^ 2 - B ^ 2) := by
      have h1 : ‖g₀‖ ^ 2 = (α * Real.sqrt (s x₀ ^ 2 - B ^ 2)) ^ 2 := by
        rw [hcons x₀, mul_pow, Real.sq_sqrt hsq_pos.le]
      nlinarith [norm_nonneg g₀, mul_nonneg hα.le (Real.sqrt_nonneg (s x₀ ^ 2 - B ^ 2))]
    have hg_ne : g₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hgnorm]; positivity)
    let v : TangentSpace I x₀ := -‖g₀‖⁻¹ • g₀
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; norm_num)
    set num : ℝ := s x₀ + Real.sqrt (s x₀ ^ 2 - B ^ 2)
    have hnum_pos : 0 < num := by dsimp only [num]; linarith [Real.sqrt_nonneg (s x₀ ^ 2 - B ^ 2)]
    set t₀ : ℝ := α⁻¹ * Real.log (num / B)
    refine ⟨maximalGeodesic I M x₀ v t₀, ?_⟩
    rw [comp_maximalGeodesic_eq_of_hessian_eq_sq_mul hcomp hs hα hH x₀ v t₀]
    simp only [hv_ne, ↓reduceIte, hv_norm, mul_one]
    have hαt : α * t₀ = Real.log (num / B) := by
      dsimp only [t₀]; rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    have hexp_pos : Real.exp (α * t₀) = num / B := by
      rw [hαt, Real.exp_log (div_pos hnum_pos hB)]
    have hexp_neg : Real.exp (-(α * t₀)) = (s x₀ - Real.sqrt (s x₀ ^ 2 - B ^ 2)) / B := by
      rw [Real.exp_neg, hexp_pos, inv_div]
      have hprod : num * (s x₀ - Real.sqrt (s x₀ ^ 2 - B ^ 2)) = B ^ 2 := by
        dsimp only [num]; nlinarith [Real.sq_sqrt hsq_pos.le]
      have hnum_ne : num ≠ 0 := hnum_pos.ne'; have hB_ne : B ≠ 0 := hB.ne'
      field_simp [hnum_ne, hB_ne]; linarith
    have hinner_v : inner ℝ (mgradient I s x₀) v = -‖g₀‖ := by
      change inner ℝ g₀ (-‖g₀‖⁻¹ • g₀) = -‖g₀‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul,
        inv_mul_eq_div, sq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hg_ne)]
    rw [Real.cosh_eq, Real.sinh_eq, hexp_pos, hexp_neg, hinner_v, hgnorm]
    have hα_ne : α ≠ 0 := hα.ne'; have hB_ne : B ≠ 0 := hB.ne'
    field_simp [hα_ne, hB_ne]; nlinarith [Real.sq_sqrt hsq_pos.le]

private theorem curvatureTensor_mgradient_eq_of_hessian_eq_sq_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) {α : ℝ}
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = α ^ 2 * s x * inner ℝ u v)
    (x : M) (u w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u w (mgradient I s x) =
      (α ^ 2) • (inner ℝ (mgradient I s x) u • w - inner ℝ (mgradient I s x) w • u) := by
  have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hG_sm : CMDiff ∞ (T% (mgradient I s)) := contMDiff_mgradient (n := ∞) (by simpa using hs)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  let cov := leviCivitaConnection I M
  have hcov_grad : ∀ (Z : Π y : M, TangentSpace I y),
      (fun y : M ↦ cov (mgradient I s) y (Z y)) = fun y : M ↦ (α ^ 2 * s y) • Z y :=
    fun Z ↦ funext fun y ↦ by
      apply ext_inner_right ℝ; intro z; rw [← hessian_def, hH y (Z y) z, real_inner_smul_left]
  have hcov_smul : ∀ (A B : Π y : M, TangentSpace I y), CMDiff ∞ (T% B) →
      cov (fun y : M ↦ (α ^ 2 * s y) • B y) x (A x) =
        (α ^ 2 * mvfderiv I s x (A x)) • B x + (α ^ 2 * s x) • (cov B x (A x)) :=
    fun A B hB ↦ by
      have hsd : MDiffAt (fun y : M ↦ α ^ 2 * s y) x :=
        mdifferentiableAt_const.mul ((hs.mdifferentiable (by simp)) x)
      have h1 := congrArg (fun L ↦ L (A x))
        (cov.isCovariantDerivativeOnUniv.leibniz (σ := B) ((hB.mdifferentiable (by simp)) x) hsd)
      have hcm := congrArg (fun L ↦ L (A x))
        (mvfderiv_const_smul (c := α ^ 2) ((hs.mdifferentiable (by simp)) x))
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h1
      change cov ((fun y : M ↦ α ^ 2 * s y) • B) x (A x) = _
      rw [h1, show mvfderiv I (fun y : M ↦ α ^ 2 * s y) x (A x) =
        α ^ 2 * mvfderiv I s x (A x) from hcm, add_comm]
  rw [cov.curvatureTensor_apply x hX hY hG_sm, CovariantDerivative.curvatureOperator_apply,
    hcov_grad Y, hcov_grad X, hcov_smul X Y hY, hcov_smul Y X hX]
  have hbracket : cov (mgradient I s) x (VectorField.mlieBracket I X Y x) =
      (α ^ 2 * s x) • VectorField.mlieBracket I X Y x := by
    apply ext_inner_right ℝ; intro z; rw [← hessian_def, hH x _ z, real_inner_smul_left]
  have htor : cov.torsion x (X x) (Y x) = 0 := by rw [torsion_leviCivitaConnection_eq_zero I]; rfl
  rw [cov.torsion_apply ((hX.mdifferentiable (by simp)) x) ((hY.mdifferentiable (by simp)) x)]
    at htor
  have hlie : VectorField.mlieBracket I X Y x = cov Y x (X x) - cov X x (Y x) :=
    (sub_eq_zero.mp htor).symm
  rw [hbracket, hlie, ← inner_mgradient (I := I) (f := s) (X x),
    ← inner_mgradient (I := I) (f := s) (Y x), smul_sub (α ^ 2), smul_smul, smul_smul]
  module

private theorem mgradient_riemannianExp_smul_eq_of_min
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) {α B : ℝ} (hα : 0 < α)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = α ^ 2 * s x * inner ℝ u v)
    {o : M} (ho : s o = B) (ho_grad : mgradient I s o = 0)
    {v : TangentSpace I o} (hv : v ≠ 0) (t : ℝ) :
    mgradient I s (riemannianExp I M o (t • v)) =
      (B * α * Real.sinh (α * ‖v‖ * t) / ‖v‖) •
        curveVelocity I (fun r : ℝ ↦ riemannianExp I M o (r • v)) t := by
  classical
  have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hG_sm : CMDiff ∞ (T% (mgradient I s)) := contMDiff_mgradient (n := ∞) (by simpa using hs)
  let γ : ℝ → M := fun r ↦ riemannianExp I M o (r • v)
  have hγ_eq : γ = maximalGeodesic I M o v := funext fun r ↦ riemannianExp_smul o v r
  have hgeo : IsGeodesicCurve I γ := hγ_eq ▸ isGeodesicCurve_maximalGeodesic hcomp o v
  have hγ_sm := hgeo.contMDiff_infty
  have hγ_diff : ∀ r : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r := fun r ↦
    (hγ_sm.mdifferentiable (by simp)) r
  have hs_γ : ∀ r : ℝ, s (γ r) = B * Real.cosh (α * ‖v‖ * r) := fun r ↦ by
    rw [hγ_eq, comp_maximalGeodesic_eq_of_hessian_eq_sq_mul hcomp hs hα hH o v r]
    simp [hv, ho, ho_grad]
  let W₁ : ∀ r : ℝ, TangentSpace I (γ r) := fun r ↦ mgradient I s (γ r)
  let W₂ : ∀ r : ℝ, TangentSpace I (γ r) := fun r ↦
    (B * α * Real.sinh (α * ‖v‖ * r) / ‖v‖) • curveVelocity I γ r
  have hW₁_coord : ∀ r : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W₁ (γ r)) r := fun r ↦
    differentiableAt_sectionCoord γ W₁
      (((hG_sm.mdifferentiable (by simp)) (γ r)).comp r (hγ_diff r))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))
  have hvel_coord : ∀ r : ℝ,
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ r)) r := fun r ↦
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
      (hγ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ r)
  have hcoef_diff : Differentiable ℝ (fun r : ℝ ↦ B * α * Real.sinh (α * ‖v‖ * r) / ‖v‖) :=
    (((Real.differentiable_sinh.comp
      (differentiable_const (α * ‖v‖) |>.mul differentiable_id)).const_mul
      (B * α)).div_const ‖v‖)
  have hW₂_coord : ∀ r : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W₂ (γ r)) r :=
      fun r ↦ by
    dsimp only [W₂]; rw [sectionCoord_fun_smul]; exact (hcoef_diff r).smul (hvel_coord r)
  have hW_par : ∀ r ∈ univ,
      alongCurve (leviCivitaConnection I M) γ (fun u ↦ W₁ u - W₂ u) r = 0 := fun r _ ↦ by
    have h1 : alongCurve (leviCivitaConnection I M) γ W₁ r =
        (α ^ 2 * B * Real.cosh (α * ‖v‖ * r)) • curveVelocity I γ r := by
      rw [alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I s)
        (hasMFDerivAt_curveVelocity (hγ_diff r)) ((hG_sm.mdifferentiable (by simp)) (γ r))]
      apply ext_inner_right ℝ; intro w
      rw [← hessian_def, hH, hs_γ r, real_inner_smul_left]; ring
    have h2 : alongCurve (leviCivitaConnection I M) γ W₂ r =
        (α ^ 2 * B * Real.cosh (α * ‖v‖ * r)) • curveVelocity I γ r := by
      have hacc : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) r = 0 := by
        rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hgeo).2 r
      dsimp only [W₂]
      rw [alongCurve_smul (leviCivitaConnection I M) γ (curveVelocity I γ) _
        (hcoef_diff r) (hvel_coord r), hacc, smul_zero, add_zero,
        (((hasDerivAt_sinh_mul (α * ‖v‖) r).const_mul (B * α)).div_const ‖v‖).deriv]
      have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv; field_simp [hv_ne]
    rw [alongCurve_sub (leviCivitaConnection I M) γ W₁ W₂ (hW₁_coord r) (hW₂_coord r), h1, h2,
      sub_self]
  have hW0 : (W₁ 0 - W₂ 0) = 0 := by
    have h01 : W₁ 0 = 0 := by
      dsimp only [W₁]; rw [show γ 0 = o by simp [γ, riemannianExp_zero], ho_grad]
    have h02 : W₂ 0 = 0 := by dsimp only [W₂]; simp
    rw [h01, h02, sub_zero]
  exact sub_eq_zero.mp ((isMetricCompatible_leviCivitaConnection (I := I)
    (M := M)).eq_of_alongCurve_eq_zero isPreconnected_univ (fun r _ ↦ hγ_diff r)
    (fun r _ ↦ by rw [sectionCoord_fun_sub]; exact (hW₁_coord r).sub (hW₂_coord r))
    (fun r _ ↦ by
      change DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ 0 (γ r)) r
      rw [sectionCoord_zero]; exact differentiableAt_const 0)
    hW_par (fun r _ ↦ alongCurve_zero (leviCivitaConnection I M) γ r)
    (mem_univ 0) (mem_univ t) hW0)

private theorem norm_sq_mfderiv_riemannianExp_orth_of_min
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) {α B : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = α ^ 2 * s x * inner ℝ u v)
    {o : M} (ho : s o = B) (ho_grad : mgradient I s o = 0)
    {v w : TangentSpace I o} (hv : v ≠ 0) (hvw : inner ℝ v w = 0) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) v w‖ ^ 2 =
      (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 * ‖w‖ ^ 2 := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M o (t • v)
  let J : ∀ t : ℝ, TangentSpace I (γ t) :=
    fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) (t • v) (t • w)
  have hdom : geodesicInterval I M o v = univ := geodesicInterval_eq_univ_of_complete hcomp o v
  have hJ : IsJacobiFieldOn I γ J univ := hdom ▸ isJacobiFieldOn_mfderiv_riemannianExp o v w
  let DJ : ∀ t : ℝ, TangentSpace I (γ t) := alongCurveWithin (leviCivitaConnection I M) γ J univ
  have hDJ0 : DJ 0 = w := by
    have h1 := alongCurveWithin_mfderiv_riemannianExp_zero (I := I) o v w; rwa [hdom] at h1
  have hJ0 : J 0 = 0 := by
    dsimp only [J]; rw [zero_smul, zero_smul]
    exact (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) 0).map_zero
  have hvel0 : curveVelocity I γ 0 = v := by
    rw [show γ = maximalGeodesic I M o v from funext fun r ↦ riemannianExp_smul o v r]
    exact curveVelocity_maximalGeodesic_zero o v
  have hgeo : IsGeodesicCurve I γ := isGeodesicCurveOn_univ.mp hJ.isGeodesicCurveOn
  have hvel_norm : ∀ t : ℝ, ‖curveVelocity I γ t‖ = ‖v‖ := fun t ↦ by
    have hγ0 : γ 0 = o := by simp [γ, riemannianExp_zero]
    have hbr_norm : ∀ (x : M) (_ : x = o) (u : TangentSpace I x), u ≍ v → ‖u‖ = ‖v‖ := by
      rintro _ rfl _ rfl; rfl
    rw [hgeo.norm_curveVelocity_eq t 0,
      hbr_norm (γ 0) hγ0 (curveVelocity I γ 0) (heq_of_eq hvel0)]
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hDJ0_v : inner ℝ (DJ 0) (curveVelocity I γ 0) = 0 := by
    have h : ∀ (x : M) (_ : x = o) (u₁ u₂ : TangentSpace I x),
        u₁ ≍ w → u₂ ≍ v → inner ℝ u₁ u₂ = inner ℝ w v := by rintro _ rfl _ _ rfl rfl; rfl
    rw [h (γ 0) (by simp [γ, riemannianExp_zero]) (DJ 0) (curveVelocity I γ 0)
      (heq_of_eq hDJ0) (heq_of_eq hvel0), real_inner_comm, hvw]
  have hJ_orth : ∀ t : ℝ, inner ℝ (J t) (curveVelocity I γ t) = 0 := fun t ↦ by
    have hacc : ∀ r : ℝ, alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) r = 0 :=
      fun r ↦ by rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hgeo).2 r
    have hvel_coord : ∀ r : ℝ,
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ r)) r := fun r ↦
      differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
        (hgeo.contMDiff_infty.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ r)
    have hq1 : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ inner ℝ (J u) (curveVelocity I γ u))
        (inner ℝ (DJ r) (curveVelocity I γ r)) r := fun r ↦ by
      have hd := hm.hasDerivWithinAt_inner_alongCurveWithin
        (hJ.isGeodesicCurveOn.mdifferentiableOn r (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord (mem_univ r)) (hvel_coord r).differentiableWithinAt
      rw [hasDerivWithinAt_univ] at hd; convert hd using 1
      dsimp only [DJ]; simp_rw [alongCurveWithin_univ, hacc r, inner_zero_right, add_zero]
    have hq2 : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ inner ℝ (DJ u) (curveVelocity I γ u)) 0 r :=
      fun r ↦ by
        have hd := hm.hasDerivWithinAt_inner_alongCurveWithin
          (hJ.isGeodesicCurveOn.mdifferentiableOn r (mem_univ r))
          (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
          (hvel_coord r).differentiableWithinAt
        rw [hasDerivWithinAt_univ] at hd; convert hd using 1
        simp_rw [hJ.alongCurveWithin_alongCurveWithin_eq (mem_univ r), alongCurveWithin_univ,
          hacc r, inner_zero_right, add_zero, curveVelocityWithin_univ, inner_neg_left]
        have h0 := hm.inner_curvatureTensor_eq_neg (γ r) (J r) (curveVelocity I γ r)
          (curveVelocity I γ r) (curveVelocity I γ r)
        rw [real_inner_comm (curveVelocity I γ r)] at h0
        rw [real_inner_comm]
        linarith
    have hDJ_v : ∀ r : ℝ, inner ℝ (DJ r) (curveVelocity I γ r) = 0 := fun r ↦
      (is_const_of_deriv_eq_zero (fun u ↦ (hq2 u).differentiableAt)
        (fun u ↦ (hq2 u).deriv) r 0).trans hDJ0_v
    exact (is_const_of_deriv_eq_zero (fun u ↦ (hq1 u).differentiableAt)
      (fun u ↦ (hq1 u).deriv.trans (hDJ_v u)) t 0).trans (by rw [hJ0, inner_zero_left])
  have hD2J : ∀ t : ℝ,
      alongCurveWithin (leviCivitaConnection I M) γ DJ univ t = (α * ‖v‖) ^ 2 • J t := fun t ↦ by
    rw [hJ.alongCurveWithin_alongCurveWithin_eq (mem_univ t), curveVelocityWithin_univ]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [hJ0]
    · set κ : ℝ := B * α * Real.sinh (α * ‖v‖ * t) / ‖v‖
      have hκ_ne : κ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hB.ne' hα.ne')
        (Real.sinh_ne_zero.mpr (mul_ne_zero (mul_ne_zero hα.ne' (norm_ne_zero_iff.mpr hv)) ht)))
        (norm_ne_zero_iff.mpr hv)
      have hcurv_grad := curvatureTensor_mgradient_eq_of_hessian_eq_sq_mul hs hH (γ t) (J t)
        (curveVelocity I γ t)
      rw [mgradient_riemannianExp_smul_eq_of_min hcomp hs hα hH ho ho_grad hv t, map_smul,
        real_inner_smul_left, real_inner_smul_left, smul_sub] at hcurv_grad
      have hcurv : ((leviCivitaConnection I M).curvatureTensor (γ t)) (J t) (curveVelocity I γ t)
          (curveVelocity I γ t) =
          α ^ 2 • (inner ℝ (curveVelocity I γ t) (J t) • curveVelocity I γ t -
            inner ℝ (curveVelocity I γ t) (curveVelocity I γ t) • J t) := by
        refine smul_right_injective (TangentSpace I (γ t)) hκ_ne ?_
        dsimp only [γ] at hcurv_grad ⊢
        rw [hcurv_grad]
        simp only [smul_sub, smul_smul]
        congr 1 <;> congr 1 <;> ring
      rw [hcurv, real_inner_comm (J t) (curveVelocity I γ t), hJ_orth t, zero_smul, zero_sub,
        real_inner_self_eq_norm_sq, hvel_norm t, smul_neg, neg_neg, smul_smul]
      ring_nf
  set c : ℝ := α * ‖v‖
  have hc : 0 < c := mul_pos hα (norm_pos_iff.mpr hv)
  have hDJ0_norm : ‖DJ 0‖ = ‖w‖ := by
    have h : ∀ (x : M) (_ : x = o) (u : TangentSpace I x), u ≍ w → ‖u‖ = ‖w‖ := by
      rintro _ rfl _ rfl; rfl
    exact h (γ 0) (by simp [γ, riemannianExp_zero]) (DJ 0) (heq_of_eq hDJ0)
  have hDJ_deriv : ∀ r : ℝ,
      HasDerivAt (fun u : ℝ ↦ inner ℝ (DJ u) (DJ u)) (2 * c ^ 2 * inner ℝ (DJ r) (J r)) r :=
    fun r ↦ by
      have hd := hm.hasDerivWithinAt_inner_alongCurveWithin
        (hJ.isGeodesicCurveOn.mdifferentiableOn r (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
      rw [hasDerivWithinAt_univ] at hd
      convert hd using 1; rw [hD2J r, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (J r) (DJ r)]; ring
  have hP_deriv : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ inner ℝ (DJ u) (J u))
      (c ^ 2 * inner ℝ (J r) (J r) + inner ℝ (DJ r) (DJ r)) r := fun r ↦ by
    have hd := hm.hasDerivWithinAt_inner_alongCurveWithin
      (hJ.isGeodesicCurveOn.mdifferentiableOn r (mem_univ r))
      (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
      (hJ.differentiableWithinAt_sectionCoord (mem_univ r))
    rw [hasDerivWithinAt_univ] at hd
    convert hd using 1; rw [hD2J r, real_inner_smul_left]
  have hN_deriv : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ ‖J u‖ ^ 2) (2 * inner ℝ (DJ r) (J r)) r :=
    fun r ↦ by
      have hd := hJ.hasDerivWithinAt_norm_sq (mem_univ r); rwa [hasDerivWithinAt_univ] at hd
  have hE_const : ∀ r : ℝ, ‖DJ r‖ ^ 2 - c ^ 2 * ‖J r‖ ^ 2 = ‖w‖ ^ 2 := fun r ↦ by
    have h0 := is_const_of_deriv_eq_zero
      (fun u ↦ ((hDJ_deriv u).sub ((hN_deriv u).const_mul (c ^ 2))).differentiableAt)
      (fun u ↦ by rw [((hDJ_deriv u).sub ((hN_deriv u).const_mul (c ^ 2))).deriv]; ring) r 0
    dsimp only [Pi.sub_apply] at h0
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hDJ0_norm, hJ0, norm_zero,
      zero_pow two_ne_zero, mul_zero, sub_zero] at h0
    exact h0
  let N_fn : ℝ → ℝ := fun r ↦ ‖J r‖ ^ 2
  let P_fn : ℝ → ℝ := fun r ↦ inner ℝ (DJ r) (J r)
  let N_mod : ℝ → ℝ := fun r ↦ (‖w‖ ^ 2 / c ^ 2) * Real.sinh (c * r) ^ 2
  have hdN : deriv N_fn = fun u : ℝ ↦ 2 * P_fn u := funext fun u ↦ (hN_deriv u).deriv
  have hdP : deriv P_fn = fun u : ℝ ↦ 2 * c ^ 2 * N_fn u + ‖w‖ ^ 2 := funext fun u ↦ by
    rw [(hP_deriv u).deriv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hE := hE_const u; dsimp only [N_fn]; linarith
  have hNP_nat : ∀ k : ℕ, ContDiff ℝ (k : ℕ∞ω) N_fn ∧ ContDiff ℝ (k : ℕ∞ω) P_fn := by
    intro k; induction k with
    | zero =>
      exact ⟨contDiff_zero.mpr (Differentiable.continuous fun r ↦ (hN_deriv r).differentiableAt),
        contDiff_zero.mpr (Differentiable.continuous fun r ↦ (hP_deriv r).differentiableAt)⟩
    | succ k ih =>
      refine ⟨(contDiff_succ_iff_deriv (n := k)).mpr
          ⟨fun r ↦ (hN_deriv r).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩,
        (contDiff_succ_iff_deriv (n := k)).mpr
          ⟨fun r ↦ (hP_deriv r).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩⟩
      · rw [hdN]; exact contDiff_const.mul ih.2
      · rw [hdP]; exact (contDiff_const.mul ih.1).add contDiff_const
  have hN_sm : ContDiff ℝ ∞ N_fn := contDiff_infty.mpr fun k ↦ (hNP_nat k).1
  have hN_d2 : ∀ r : ℝ, deriv (deriv N_fn) r = (2 * c) ^ 2 * N_fn r + 2 * ‖w‖ ^ 2 := fun r ↦ by
    rw [hdN, ((hP_deriv r).const_mul 2).deriv, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    have hE := hE_const r; dsimp only [N_fn]; linarith
  have hN_mod_d1 : ∀ r : ℝ,
      deriv N_mod r = (2 * ‖w‖ ^ 2 / c) * Real.sinh (c * r) * Real.cosh (c * r) := fun r ↦ by
    have hd : HasDerivAt N_mod
        ((2 * ‖w‖ ^ 2 / c) * Real.sinh (c * r) * Real.cosh (c * r)) r := by
      convert (((hasDerivAt_pow 2 (Real.sinh (c * r))).comp r
        (hasDerivAt_sinh_mul c r)).const_mul (‖w‖ ^ 2 / c ^ 2)) using 1
      · ext y; simp [N_mod]
      · have hc_ne : c ≠ 0 := hc.ne'
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hc_ne]
    exact hd.deriv
  have hN_mod_d2 : ∀ r : ℝ, deriv (deriv N_mod) r = (2 * c) ^ 2 * N_mod r + 2 * ‖w‖ ^ 2 :=
    fun r ↦ by
      rw [funext hN_mod_d1]
      have hd : HasDerivAt (fun x : ℝ ↦ (2 * ‖w‖ ^ 2 / c) * Real.sinh (c * x) * Real.cosh (c * x))
          ((2 * c) ^ 2 * N_mod r + 2 * ‖w‖ ^ 2) r := by
        convert (((hasDerivAt_sinh_mul c r).const_mul (2 * ‖w‖ ^ 2 / c)).mul
          (hasDerivAt_cosh_mul c r)) using 1
        dsimp only [N_mod]
        have hch_sq : Real.cosh (c * r) ^ 2 = Real.sinh (c * r) ^ 2 + 1 := by
          linarith [Real.cosh_sq_sub_sinh_sq (c * r)]
        have hc_ne : c ≠ 0 := hc.ne'; field_simp [hc_ne]; rw [hch_sq]; ring
      exact hd.deriv
  have hN_mod_sm : ContDiff ℝ ∞ N_mod :=
    contDiff_const.mul ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).pow 2)
  have hdiff_d1 : ∀ r : ℝ, deriv (N_fn - N_mod) r = deriv N_fn r - deriv N_mod r := fun r ↦
    (((hN_sm.differentiable (by simp) r).hasDerivAt).sub
      ((hN_mod_sm.differentiable (by simp) r).hasDerivAt)).deriv
  have hdiff_d2 : ∀ r : ℝ, deriv (deriv (N_fn - N_mod)) r = (2 * c) ^ 2 * (N_fn - N_mod) r :=
    fun r ↦ by
      rw [funext hdiff_d1]
      have h1 := ((contDiff_succ_iff_deriv (n := ∞)).mp hN_sm).2.2.differentiable (by simp)
      have h2 := ((contDiff_succ_iff_deriv (n := ∞)).mp hN_mod_sm).2.2.differentiable (by simp)
      have hd : deriv (fun x : ℝ ↦ deriv N_fn x - deriv N_mod x) r =
          deriv (deriv N_fn) r - deriv (deriv N_mod) r :=
        ((h1 r).hasDerivAt.sub (h2 r).hasDerivAt).deriv
      rw [hd, hN_d2 r, hN_mod_d2 r]
      change (2 * c) ^ 2 * N_fn r + 2 * ‖w‖ ^ 2 - ((2 * c) ^ 2 * N_mod r + 2 * ‖w‖ ^ 2) =
        (2 * c) ^ 2 * (N_fn r - N_mod r); ring
  have hzero := eq_zero_of_deriv_deriv_eq_sq_mul (hN_sm.sub hN_mod_sm) (by positivity : 0 < 2 * c)
    hdiff_d2 (by change ‖J 0‖ ^ 2 - N_mod 0 = 0; simp [hJ0, N_mod])
    (by
      have hd0 := hdiff_d1 0
      change deriv (N_fn - N_mod) 0 = 0
      rw [hd0, (hN_deriv 0).deriv, hN_mod_d1 0, hJ0]; simp) 1
  have htr1 : ∀ (x : M) (_ : x = riemannianExp I M o v) (u : TangentSpace I x),
      HEq u (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) v w) →
      ‖u‖ ^ 2 = ‖mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) v w‖ ^ 2 := by
    rintro _ rfl _ rfl; rfl
  have h1_eq : ‖J 1‖ ^ 2 =
      ‖mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) v w‖ ^ 2 :=
    htr1 (γ 1) (by simp [γ, one_smul]) (J 1) (by
      dsimp only [J]
      have htr2 : ∀ (u : TangentSpace I o) (_ : u = v),
          HEq (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) u ((1 : ℝ) • w))
            (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) v w) := by
        rintro _ rfl; simp
      exact htr2 ((1 : ℝ) • v) (one_smul ℝ v))
  have h1 := sub_eq_zero.mp hzero; dsimp only [N_fn, N_mod] at h1
  rw [h1_eq, mul_one] at h1
  exact h1.trans (show ‖w‖ ^ 2 / c ^ 2 * Real.sinh c ^ 2 = (Real.sinh c / c) ^ 2 * ‖w‖ ^ 2 by ring)

/-- **Hyperbolic exponential diffeomorphism and Jacobi distortion formula**: on a complete,
connected, Hausdorff, boundaryless smooth Riemannian manifold `(M, g)`, a smooth solution
`s : M → ℝ` to `Hess s = α² s g` (`α > 0`, `B > 0`) with minimum `s o = B` and `∇s(o) = 0`
induces a global smooth diffeomorphism `Φ_exp : T_o M ≃ₘ^∞ M` extending `riemannianExp I M o`
and satisfying the exact constant-curvature `-α²` radial Jacobi norm-squared identity. -/
theorem exists_exp_diffeo_norm_sq_of_min
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) {α B : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = α ^ 2 * s x * inner ℝ u v)
    {o : M} (ho : s o = B) (ho_grad : mgradient I s o = 0) :
    ∃ Φ_exp : TangentSpace I o ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I o), I⟯ M,
      (∀ v : TangentSpace I o, Φ_exp v = riemannianExp I M o v) ∧
      ∀ (v w : TangentSpace I o),
        ‖mfderiv 𝓘(ℝ, TangentSpace I o) I Φ_exp v w‖ ^ 2 =
          @ite ℝ (v = 0) (Classical.propDecidable _) (‖w‖ ^ 2)
            ((inner ℝ v w / ‖v‖) ^ 2 +
              (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 * (‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2)) := by
  classical
  let f := riemannianExp I M o
  have hf_sm : ContMDiff 𝓘(ℝ, TangentSpace I o) I ∞ f :=
    contMDiffOn_univ.1 ((expDomain_eq_univ_iff.2 (hcomp o)) ▸ contMDiffOn_riemannianExp (I := I) o)
  have hs_f : ∀ v : TangentSpace I o, s (f v) = B * Real.cosh (α * ‖v‖) := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; simp [f, riemannianExp_zero, ho]
    · have h1 := comp_maximalGeodesic_eq_of_hessian_eq_sq_mul hcomp hs hα hH o v 1
      rw [← riemannianExp_def] at h1
      simp only [hv, ↓reduceIte, ho, ho_grad, inner_zero_left, zero_div, zero_mul, add_zero,
        mul_one] at h1
      exact h1
  have hnorm_sq : ∀ (v w : TangentSpace I o),
      ‖mfderiv 𝓘(ℝ, TangentSpace I o) I f v w‖ ^ 2 =
        if v = 0 then ‖w‖ ^ 2
        else (inner ℝ v w / ‖v‖) ^ 2 +
          (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 * (‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2) := by
    intro v w; split_ifs with hv
    · subst hv
      have h0 : f 0 = o := riemannianExp_zero o
      have htr : ∀ (y : M) (_ : y = o) (u : TangentSpace I y), HEq u w → ‖u‖ ^ 2 = ‖w‖ ^ 2 := by
        rintro _ rfl _ rfl; rfl
      refine htr (f 0) h0 _ ?_
      have hmf := (hasMFDerivAt_riemannianExp_zero (I := I) o).mfderiv
      exact heq_of_eq ((congrFun (congrArg DFunLike.coe hmf) w).trans rfl)
    · let L : TangentSpace I o →L[ℝ] TangentSpace I (f v) :=
        mfderiv 𝓘(ℝ, TangentSpace I o) I f v
      set c_rad : ℝ := inner ℝ v w / ‖v‖
      let w_rad : TangentSpace I o := (c_rad / ‖v‖) • v
      let w_orth : TangentSpace I o := w - w_rad
      have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hw_split : w = w_rad + w_orth := (add_sub_cancel w_rad w).symm
      have hw_orth_v : inner ℝ v w_orth = 0 := by
        dsimp only [w_orth, w_rad, c_rad]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hv_ne]; ring
      have hw_orth_rad : inner ℝ w_rad w_orth = 0 := by
        dsimp only [w_rad]
        rw [real_inner_smul_left, hw_orth_v, mul_zero]
      have hw_rad_norm_sq : ‖w_rad‖ ^ 2 = c_rad ^ 2 := by
        dsimp only [w_rad]
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (norm_pos_iff.mpr hv),
          div_mul_cancel₀ _ hv_ne, sq_abs]
      have hw_orth_norm_sq : ‖w_orth‖ ^ 2 = ‖w‖ ^ 2 - c_rad ^ 2 := by
        have h1 : ‖w‖ ^ 2 = ‖w_rad‖ ^ 2 + ‖w_orth‖ ^ 2 := by
          rw [hw_split, norm_add_sq_real, hw_orth_rad]; ring
        linarith
      let γ_v : ℝ → M := fun r ↦ riemannianExp I M o (r • v)
      have hγ1 : γ_v 1 = f v := by simp [γ_v, f, one_smul]
      have htr_norm : ∀ (x : M) (_ : x = f v) (a : TangentSpace I x) (b : TangentSpace I (f v)),
          HEq a b → ‖a‖ = ‖b‖ := by rintro _ rfl _ _ rfl; rfl
      have htr_inner : ∀ (x : M) (_ : x = f v) (a : TangentSpace I x) (b : TangentSpace I (f v))
          (c : TangentSpace I x) (d : TangentSpace I (f v)),
          HEq a b → HEq c d → inner ℝ a c = inner ℝ b d := by rintro _ rfl _ _ _ _ rfl rfl; rfl
      have hcv_heq : HEq (curveVelocity I γ_v 1) (L v) := by
        have h1 : curveVelocity I γ_v 1 =
            mfderiv 𝓘(ℝ, ℝ) I (f ∘ fun r : ℝ ↦ r • v) (1 : ℝ) (1 : ℝ) :=
          TauCeti.Manifold.curveVelocity_apply
        have hline_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) ∞ (fun r : ℝ ↦ r • v) :=
          ((ContinuousLinearMap.id ℝ ℝ).smulRight v).contMDiff.of_le le_top
        have hcomp_mf := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, TangentSpace I o))
          (I'' := I) (1 : ℝ) ((hf_sm.mdifferentiable (by simp)) ((1 : ℝ) • v))
          ((hline_sm.mdifferentiable (by simp)) (1 : ℝ)) (1 : ℝ)
        have hline_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) (fun r : ℝ ↦ r • v) (1 : ℝ)
            (1 : ℝ) = v :=
          (congrFun (congrArg DFunLike.coe (@ContinuousLinearMap.hasMFDerivAt ℝ _ ℝ _ _
            (TangentSpace I o) _ _ ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (1 : ℝ)).mfderiv)
            (1 : ℝ)).trans (one_smul ℝ v)
        rw [h1, hcomp_mf, hline_mf]
        have htr : ∀ (u : TangentSpace I o) (_ : u = v),
            HEq (mfderiv 𝓘(ℝ, TangentSpace I o) I f u v) (L v) := by
          rintro _ rfl; rfl
        exact htr ((1 : ℝ) • v) (one_smul ℝ v)
      have hL_orth_rad : inner ℝ (L w_rad) (L w_orth) = 0 := by
        have hκ : B * α * Real.sinh (α * ‖v‖ * 1) / ‖v‖ ≠ 0 := div_ne_zero
          (mul_ne_zero (mul_ne_zero hB.ne' hα.ne') (Real.sinh_ne_zero.mpr (by positivity))) hv_ne
        have hgrad1 := mgradient_riemannianExp_smul_eq_of_min hcomp hs hα hH ho ho_grad hv 1
        have horth_g : inner ℝ (mgradient I s (f v)) (L w_orth) = 0 := by
          rw [inner_mgradient, mvfderiv_apply_eq_mfderiv_apply]
          have hcomp_mf := mfderiv_comp_apply (I := 𝓘(ℝ, TangentSpace I o)) (I' := I) (I'' := 𝓘(ℝ))
            v ((hs.mdifferentiable (by simp)) (f v)) ((hf_sm.mdifferentiable (by simp)) v) w_orth
          change mfderiv I 𝓘(ℝ) s (f v) (mfderiv 𝓘(ℝ, TangentSpace I o) I f v w_orth) = 0
          rw [← hcomp_mf]
          let γ_orth : ℝ → TangentSpace I o := fun r ↦ v + r • w_orth
          have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) ∞ γ_orth :=
            contMDiff_const.add (((ContinuousLinearMap.id ℝ ℝ).smulRight w_orth).contMDiff.of_le
              le_top)
          have hlin := @ContinuousLinearMap.hasMFDerivAt ℝ _ ℝ _ _ (TangentSpace I o) _ _
            ((ContinuousLinearMap.id ℝ ℝ).smulRight w_orth) (0 : ℝ)
          have hvc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) (fun _ : ℝ ↦ v) (0 : ℝ)
              (0 : ℝ →L[ℝ] TangentSpace I o) :=
            hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, TangentSpace I o)) v (0 : ℝ)
          let e1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
          have hγ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) γ_orth (0 : ℝ) e1 = w_orth :=
            (congrFun (congrArg DFunLike.coe (hvc.add hlin).mfderiv) e1).trans (by
              change (0 : ℝ →L[ℝ] TangentSpace I o) (1 : ℝ) +
                ((ContinuousLinearMap.id ℝ ℝ).smulRight w_orth) (1 : ℝ) = w_orth
              simp)
          have hsf_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I o) 𝓘(ℝ)
              (s ∘ f) (γ_orth (0 : ℝ)) := by
            simpa [γ_orth] using
              (hs.mdifferentiable (by simp) (f v)).comp v (hf_sm.mdifferentiable (by simp) v)
          have hcomp_g := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, TangentSpace I o))
            (I'' := 𝓘(ℝ)) (0 : ℝ) hsf_md
            (hγ_sm.mdifferentiable (by simp) (0 : ℝ)) e1
          have hγ0 : v = γ_orth (0 : ℝ) := by simp [γ_orth]
          have h_chain_step : ∀ (u : TangentSpace I o) (_ : u = γ_orth (0 : ℝ))
              (w' : TangentSpace 𝓘(ℝ, TangentSpace I o) u),
              HEq w' (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) γ_orth (0 : ℝ) e1) →
              mvfderiv 𝓘(ℝ, TangentSpace I o) (s ∘ f) u w' =
                mvfderiv 𝓘(ℝ, TangentSpace I o) (s ∘ f) (γ_orth (0 : ℝ))
                  (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) γ_orth (0 : ℝ) e1) := by
            rintro _ rfl _ rfl; rfl
          have hcomp_mv : mvfderiv 𝓘(ℝ, ℝ) ((s ∘ f) ∘ γ_orth) (0 : ℝ) e1 =
              mvfderiv 𝓘(ℝ, TangentSpace I o) (s ∘ f) (γ_orth (0 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) γ_orth (0 : ℝ) e1) := by
            change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((s ∘ f) ∘ γ_orth) (0 : ℝ) e1 :
                TangentSpace 𝓘(ℝ, ℝ) (((s ∘ f) ∘ γ_orth) (0 : ℝ))) =
              mfderiv 𝓘(ℝ, TangentSpace I o) 𝓘(ℝ) (s ∘ f) (γ_orth (0 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) γ_orth (0 : ℝ) e1)
            exact hcomp_g
          let w_orth' : TangentSpace 𝓘(ℝ, TangentSpace I o) v := w_orth
          have hγ_mf' : HEq w_orth'
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I o) γ_orth (0 : ℝ) e1) := by
            dsimp only [w_orth']
            exact heq_of_eq hγ_mf.symm
          change mvfderiv 𝓘(ℝ, TangentSpace I o) (s ∘ f) v w_orth' = 0
          rw [(h_chain_step v hγ0 w_orth' hγ_mf').trans hcomp_mv.symm]
          have hsq : ∀ r : ℝ, α * ‖v + r • w_orth‖ =
              α * Real.sqrt (‖v‖ ^ 2 + r ^ 2 * ‖w_orth‖ ^ 2) := fun r ↦ by
            congr 1
            rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, real_inner_smul_right,
              hw_orth_v, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
              mul_pow, sq_abs]
          have hfun : (s ∘ f) ∘ γ_orth = fun r : ℝ ↦
              B * Real.cosh (α * Real.sqrt (‖v‖ ^ 2 + r ^ 2 * ‖w_orth‖ ^ 2)) :=
            funext fun r ↦ by simp only [Function.comp_def, γ_orth, hs_f, hsq r]
          have hd0 : HasDerivAt (fun r : ℝ ↦
              B * Real.cosh (α * Real.sqrt (‖v‖ ^ 2 + r ^ 2 * ‖w_orth‖ ^ 2))) 0 (0 : ℝ) := by
            convert (((Real.hasDerivAt_cosh
              (α * Real.sqrt (‖v‖ ^ 2 + (0 : ℝ) ^ 2 * ‖w_orth‖ ^ 2))).comp (0 : ℝ)
              (((((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w_orth‖ ^ 2)).const_add
                (‖v‖ ^ 2)).sqrt (by positivity)).const_mul α)).const_mul B) using 1
            · rfl
            · norm_num
          rw [hfun, mvfderiv_eq_fderiv]
          simp only [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, hd0.deriv,
            smul_eq_mul, mul_zero]
        obtain ⟨u₀, hu₀⟩ : ∃ u₀ : TangentSpace I (γ_v 1), HEq u₀ (L w_orth) :=
          (by rintro _ rfl; exact ⟨L w_orth, HEq.rfl⟩ :
            ∀ x : M, x = f v → ∃ u₀ : TangentSpace I x, HEq u₀ (L w_orth)) (γ_v 1) hγ1
        have hmg : HEq (mgradient I s (γ_v 1)) (mgradient I s (f v)) :=
          (by rintro _ rfl; rfl :
            ∀ x : M, x = f v → HEq (mgradient I s x) (mgradient I s (f v))) (γ_v 1) hγ1
        have hgrad_inner : inner ℝ ((B * α * Real.sinh (α * ‖v‖ * 1) / ‖v‖) •
            curveVelocity I γ_v 1) u₀ = 0 := by
          rw [← hgrad1]
          exact (htr_inner (γ_v 1) hγ1 _ _ _ _ hmg hu₀).trans horth_g
        rw [real_inner_smul_left] at hgrad_inner
        have horth_vel : inner ℝ (curveVelocity I γ_v 1) u₀ = 0 :=
          (mul_eq_zero.mp hgrad_inner).resolve_left hκ
        have hLv_orth : inner ℝ (L v) (L w_orth) = 0 :=
          (htr_inner (γ_v 1) hγ1 _ _ _ _ hcv_heq hu₀).symm.trans horth_vel
        dsimp only [w_rad]; rw [map_smul, real_inner_smul_left, hLv_orth, mul_zero]
      have hL_rad_norm_sq : ‖L w_rad‖ ^ 2 = c_rad ^ 2 := by
        have hγ_eq : γ_v = maximalGeodesic I M o v := funext fun r ↦ riemannianExp_smul o v r
        have hγ : IsGeodesicCurve I γ_v := hγ_eq ▸ isGeodesicCurve_maximalGeodesic hcomp o v
        have hvel0 : curveVelocity I γ_v 0 = v :=
          curveVelocity_riemannianExp_smul_zero (I := I) (M := M) o v
        have hLv_norm : ‖L v‖ = ‖v‖ := by
          have hγ0 : γ_v 0 = o := by simp [γ_v, riemannianExp_zero]
          have htr_n0 : ∀ (x : M) (_ : x = o) (a : TangentSpace I x),
              HEq a v → ‖a‖ = ‖v‖ := by rintro _ rfl _ rfl; rfl
          rw [← htr_norm (γ_v 1) hγ1 (curveVelocity I γ_v 1) (L v) hcv_heq,
            hγ.norm_curveVelocity_eq 1 0,
            htr_n0 (γ_v 0) hγ0 (curveVelocity I γ_v 0) (heq_of_eq hvel0)]
        dsimp only [w_rad]; rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hLv_norm]
        field_simp [hv_ne]
      have hL_orth_norm_sq : ‖L w_orth‖ ^ 2 =
          (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 * ‖w_orth‖ ^ 2 :=
        norm_sq_mfderiv_riemannianExp_orth_of_min hcomp hs hα hB hH ho ho_grad hv hw_orth_v
      calc ‖L w‖ ^ 2
          = ‖L w_rad + L w_orth‖ ^ 2 := by rw [hw_split, map_add L]
        _ = ‖L w_rad‖ ^ 2 + ‖L w_orth‖ ^ 2 := by rw [norm_add_sq_real, hL_orth_rad]; ring
        _ = c_rad ^ 2 + (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 * (‖w‖ ^ 2 - c_rad ^ 2) := by
            rw [hL_rad_norm_sq, hL_orth_norm_sq, hw_orth_norm_sq]
  have hinv_mf :
      ∀ v : TangentSpace I o, Function.Bijective (mfderiv 𝓘(ℝ, TangentSpace I o) I f v) :=
    fun v ↦ by
      let L := mfderiv 𝓘(ℝ, TangentSpace I o) I f v
      have hinj : Function.Injective L := by
        rw [injective_iff_map_eq_zero]; intro w hw
        have h0 := hnorm_sq v w; rw [show L w = 0 from hw, norm_zero, sq, zero_mul] at h0
        split_ifs at h0 with hv
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0.symm)
        · have hsinh_pos : 0 < (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 :=
            sq_pos_of_pos (div_pos (Real.sinh_pos_iff.mpr (by positivity)) (by positivity))
          have hw_sub : 0 ≤ ‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2 := by
            have hcs_sq : inner ℝ v w ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
              calc inner ℝ v w ^ 2 = |inner ℝ v w| ^ 2 := (sq_abs _).symm
                _ ≤ (‖v‖ * ‖w‖) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v w) 2
                _ = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by ring
            rw [div_pow, sub_nonneg, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))]
            linarith [show (‖v‖ * ‖w‖) ^ 2 = ‖w‖ ^ 2 * ‖v‖ ^ 2 by ring]
          have hsum0 : (inner ℝ v w / ‖v‖) ^ 2 +
              (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 * (‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2) = 0 :=
            h0.symm
          have hterm1 : (inner ℝ v w / ‖v‖) ^ 2 = 0 := by
            linarith [sq_nonneg (inner ℝ v w / ‖v‖), mul_nonneg hsinh_pos.le hw_sub]
          have hterm2 : (Real.sinh (α * ‖v‖) / (α * ‖v‖)) ^ 2 *
              (‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2) = 0 := by
            linarith [sq_nonneg (inner ℝ v w / ‖v‖), mul_nonneg hsinh_pos.le hw_sub]
          have h_sub0 : ‖w‖ ^ 2 - (inner ℝ v w / ‖v‖) ^ 2 = 0 :=
            (mul_eq_zero.mp hterm2).resolve_left hsinh_pos.ne'
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      exact (L.toLinearMap.linearEquivOfInjective hinj
        (by simp only [TauCeti.finrank_tangentSpace])).bijective
  have hf_diffeo : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I o) I ∞ f :=
    isLocalDiffeomorph_of_mfderiv_eq hf_sm (WithTop.coe_le_coe.mpr le_top) fun v ↦ by
      let L := mfderiv 𝓘(ℝ, TangentSpace I o) I f v
      let e := L.toLinearMap.linearEquivOfInjective (hinv_mf v).1
        (by simp only [TauCeti.finrank_tangentSpace])
      exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hcov : IsCoveringMap f := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    have _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    refine IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
      (by simpa using hf_diffeo.isLocalHomeomorph.isLocalHomeomorphOn) fun K _ hK ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨M_K, hM_K⟩ := (hK.image hs.continuous).bddAbove
      set R : ℝ := α⁻¹ * Real.log (2 * max M_K B / B + 1)
      have hpos_arg : 0 < 2 * max M_K B / B := by positivity
      have hR : 0 ≤ R := mul_nonneg (inv_nonneg.mpr hα.le) (Real.log_nonneg (by linarith))
      have hsub : f ⁻¹' K ⊆ Metric.closedBall (0 : TangentSpace I o) R := by
        intro v hv; rw [Metric.mem_closedBall, dist_zero_right]
        have hcosh : B * Real.cosh (α * ‖v‖) ≤ max M_K B := by
          rw [← hs_f v]; exact le_trans (hM_K (mem_image_of_mem s hv)) (le_max_left M_K B)
        have h1 : Real.exp (α * ‖v‖) / 2 ≤ Real.cosh (α * ‖v‖) := by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-(α * ‖v‖))]
        have h2 : B * (Real.exp (α * ‖v‖) / 2) ≤ max M_K B :=
          le_trans (mul_le_mul_of_nonneg_left h1 hB.le) hcosh
        have h3 : Real.exp (α * ‖v‖) ≤ 2 * max M_K B / B := by rw [le_div_iff₀ hB]; linarith
        have hlog : α * ‖v‖ ≤ Real.log (2 * max M_K B / B + 1) := by
          rw [← Real.log_exp (α * ‖v‖)]; exact Real.log_le_log (Real.exp_pos _) (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hα.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hmul
      exact (isCompact_closedBall (0 : TangentSpace I o) R).of_isClosed_subset
        (hK.isClosed.preimage hf_sm.continuous) hsub
  have hfiber_o : Subsingleton (f ⁻¹' {o}) := by
    refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ Subtype.ext ?_⟩
    have hv0 : ∀ v ∈ f ⁻¹' {o}, v = 0 := fun v hv ↦ by
      have h1 : B * Real.cosh (α * ‖v‖) = B := by rw [← hs_f v, mem_singleton_iff.mp hv, ho]
      have h0 := real_cosh_eq_one_iff.mp (mul_left_cancel₀ hB.ne' (h1.trans (mul_one B).symm))
      exact norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hα.ne')
    exact (hv0 v₁ hv₁).trans (hv0 v₂ hv₂).symm
  have hbij : Function.Bijective f := by
    refine ⟨fun v₁ v₂ hv12 ↦ ?_, hcov.surjective⟩
    obtain ⟨e⟩ := hcov.nonempty_fiber_equiv (f v₁) o
    have _ : Subsingleton (f ⁻¹' {f v₁}) := e.subsingleton
    exact congrArg Subtype.val (Subsingleton.elim (⟨v₁, rfl⟩ : f ⁻¹' {f v₁}) ⟨v₂, hv12.symm⟩)
  let Φ_exp := hf_diffeo.diffeomorphOfBijective hbij
  have hcoe : (⇑Φ_exp : TangentSpace I o → M) = f :=
    IsLocalDiffeomorph.coe_diffeomorphOfBijective hf_diffeo hbij
  refine ⟨Φ_exp, fun v ↦ congrFun hcoe v, fun v w ↦ ?_⟩
  rw [hcoe]; exact hnorm_sq v w

end HyperbolicRadialExponential

end Manifold

end
