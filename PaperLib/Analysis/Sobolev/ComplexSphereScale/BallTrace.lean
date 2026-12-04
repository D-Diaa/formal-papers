/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBridge
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallPoisson
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallRotation
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereRotation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Higher-Order Unit-Ball Trace Operator

On the open unit ball $B_d = B(0, 1) \subset \mathbb{R}^{d+1}$ ($d \ge 1$) bounded by the unit
sphere $S^d = \partial B_d$, this module constructs — purely under standard Lean axioms — the
higher-order Lions--Magenes spherical trace operator
`ballTraceHigherL d s hd : W^{s+1,2}(B_d; ℂ) →L[ℂ] H^{s+1/2}(S^d; ℂ)`:

1. `PaperLib.SphereSobolev.inner_complexBallGradL_ballHarmonicMode`: Green identity
   `⟪∇(ballHarmonicMode d idx), ∇u⟫ = idx.1 * (γu).coeff idx`.
2. `PaperLib.SphereSobolev.ballTraceHalfL`: Bessel inequality yields `γu ∈ H^{1/2}(S^d)`.
3. `PaperLib.SphereSobolev.ballTraceHigherL`: induction on `s` via the Casimir identity
   `norm_sq_add_one_eq_norm_sq_add_half_sum_rot` and trace commutation
   `complexBallTraceL2_complexBallRotL`.

* `\label{prop:css-ball-trace-half}`:
  `PaperLib.SphereSobolev.inner_complexBallGradL_ballHarmonicMode`,
  `PaperLib.SphereSobolev.ballTraceHalfL`, `PaperLib.SphereSobolev.inclCLM_ballTraceHalfL`,
  `PaperLib.SphereSobolev.norm_ballTraceHalfL_le`.
* `\label{thm:css-ball-trace-higher}`: `PaperLib.SphereSobolev.ballTraceHigherL`,
  `PaperLib.SphereSobolev.inclCLM_ballTraceHigherL`,
  `PaperLib.SphereSobolev.exists_norm_ballTraceHigherL_le`,
  `PaperLib.SphereSobolev.ballTraceHigherL_ballHarmonicModeWkp`.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972, Ch. 1, Theorems 8.3 & 9.4.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985, Theorem 1.5.1.2 & §2.5.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff Distributions ENNReal InnerProductSpace

namespace PaperLib.SphereSobolev

section BaseTrace

private lemma contDiff_eval_poly (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval x P) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap P).contDiff

private lemma integral_inner_grad_harmonic_zero (d : ℕ)
    (φ g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) (hΔ : Laplacian.laplacian g = 0) :
    ∫ x : EuclideanSpace ℝ (Fin (d + 1)), ⟪_root_.gradient φ x, _root_.gradient g x⟫_ℝ = 0 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let e : Fin (d + 1) → E := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hint_l : ∀ k : Fin (d + 1),
      Integrable (fun x : E ↦ fderiv ℝ φ x (e k) * fderiv ℝ g x (e k)) volume := fun k ↦ by
    have hcont : Continuous (fun x : E ↦ fderiv ℝ φ x (e k) * fderiv ℝ g x (e k)) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact hcont.integrable_of_hasCompactSupport
      (((hsupp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (e k)).map_zero).mul_right)
  have hint_r : ∀ k : Fin (d + 1),
      Integrable (fun x : E ↦ φ x * fderiv ℝ (fun y ↦ fderiv ℝ g y (e k)) x (e k)) volume :=
    fun k ↦ by
      have hg' : ContDiff ℝ ∞ (fun y : E ↦ fderiv ℝ g y (e k)) :=
        (hg.fderiv_right (by simp)).clm_apply contDiff_const
      have hcont : Continuous (fun x : E ↦ φ x * fderiv ℝ (fun y ↦ fderiv ℝ g y (e k)) x (e k)) :=
        hφ.continuous.mul ((hg'.continuous_fderiv (by simp)).clm_apply continuous_const)
      exact hcont.integrable_of_hasCompactSupport hsupp.mul_right
  have hterm : ∀ k : Fin (d + 1),
      ∫ x : E, fderiv ℝ φ x (e k) * fderiv ℝ g x (e k) =
        -∫ x : E, φ x * fderiv ℝ (fun y ↦ fderiv ℝ g y (e k)) x (e k) := fun k ↦ by
    have hg' : ContDiff ℝ ∞ (fun y : E ↦ fderiv ℝ g y (e k)) :=
      (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have hint2 : Integrable (fun x : E ↦ φ x * fderiv ℝ g x (e k)) volume :=
      (hφ.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
        ).integrable_of_hasCompactSupport hsupp.mul_right
    have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint_l k) (hint_r k) hint2
      (fun x _ ↦ (hφ.differentiable (by simp)) x)
      (fun x _ ↦ (hg'.differentiable (by simp)) x)
    linarith
  have hinner_eq : ∀ x : E,
      ⟪_root_.gradient φ x, _root_.gradient g x⟫_ℝ =
        ∑ k : Fin (d + 1), fderiv ℝ φ x (e k) * fderiv ℝ g x (e k) := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (_root_.gradient φ x) k = fderiv ℝ φ x (e k) := by
      rw [← inner_gradient_left]
      simpa [e] using (EuclideanSpace.inner_single_right k (1 : ℝ) (_root_.gradient φ x)).symm
    have h2 : (_root_.gradient g x) k = fderiv ℝ g x (e k) := by
      rw [← inner_gradient_left]
      simpa [e] using (EuclideanSpace.inner_single_right k (1 : ℝ) (_root_.gradient g x)).symm
    rw [h1, h2, mul_comm]
  simp_rw [hinner_eq]
  rw [integral_finsetSum _ fun k _ ↦ hint_l k]
  simp_rw [hterm, Finset.sum_neg_distrib, ← integral_finsetSum _ fun k _ ↦ hint_r k]
  have hzero : (fun x : E ↦ ∑ k : Fin (d + 1),
      φ x * fderiv ℝ (fun y ↦ fderiv ℝ g y (e k)) x (e k)) = fun _ ↦ 0 := by
    funext x
    rw [← Finset.mul_sum]
    let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
    have hb : ∀ k : Fin (d + 1), b k = e k := fun k ↦ by
      ext j; simp [b, e, EuclideanSpace.basisFun_apply]
    have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      (((hg.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable (by simp)) x)
    have hsum : ∑ k : Fin (d + 1), fderiv ℝ (fun y ↦ fderiv ℝ g y (e k)) x (e k) =
        Laplacian.laplacian g x := by
      rw [hlap]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hb k]
    rw [hsum, hΔ]; simp
  rw [hzero, integral_zero, neg_zero]

private lemma realTestToComplexWkp_one_re_gradient_ae (d : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) :
    (W1p.gradient (complexBallFirstOrderL d 0 (realTestToComplexWkp d 1 φ)).re :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
      =ᵐ[volume.restrict (ball 0 1)]
      _root_.gradient (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
  rw [complexBallFirstOrderL_re, Wkp.firstOrder_zero, ← Wkp.iteratedGradient_zero]
  have h := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (realTestToComplexWkp d 1 φ).re
    ((φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
    (realTestToComplexWkp_re_value_ae d 1 φ)
  rw [iteratedGradientChain_zero] at h
  exact h

/-- **Green identity for `W^{1,2}(B_d; ℂ)` against homogeneous ball harmonics**:
`⟪∇(ballHarmonicMode d idx), ∇u⟫_ℂ = idx.1 * (γu).coeff idx`. -/
theorem inner_complexBallGradL_ballHarmonicMode (d : ℕ) (hd : 1 ≤ d)
    (idx : SphereHarmonicIdx d) (u : ComplexBallW12 d) :
    ⟪complexBallGradL d (ballHarmonicMode d idx), complexBallGradL d u⟫_ℂ =
      (idx.1 : ℂ) * (complexBallTraceL2 d hd u).coeff idx := by
  let coeffL : SphereHs d 0 →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : SphereHarmonicIdx d ↦ ℂ) 2 idx).comp
      (SphereHs.toLpEquiv d 0).toContinuousLinearEquiv.toContinuousLinearMap
  have hcoeffL : ∀ g : SphereHs d 0, coeffL g = g.coeff idx := fun g ↦ by
    change (((sphereWeight d idx) ^ ((0 : ℝ) / 2) : ℝ) : ℂ) * g.coeff idx = g.coeff idx
    simp
  let LHS : ComplexBallWkp d 1 →L[ℂ] ℂ :=
    ((innerSL ℂ (complexBallGradL d (ballHarmonicMode d idx))).comp
      (complexBallGradL d)).comp (complexBallFirstOrderL d 0)
  let RHS : ComplexBallWkp d 1 →L[ℂ] ℂ :=
    (idx.1 : ℂ) • (coeffL.comp ((complexBallTraceL2 d hd).comp (complexBallFirstOrderL d 0)))
  have hEq : LHS = RHS := by
    refine clm_eq_of_eq_on_realTest LHS RHS fun φ ↦ ?_
    let E := EuclideanSpace ℝ (Fin (d + 1))
    let f : E → ℝ := (φ : E → ℝ)
    let g : E → ℝ := fun x ↦ MvPolynomial.eval x (ballHarmonicPoly d idx)
    have hf_cd : ContDiff ℝ ∞ f := φ.contDiff
    have hg_cd : ContDiff ℝ ∞ g := contDiff_eval_poly d (ballHarmonicPoly d idx)
    have hgrad_f : Continuous (_root_.gradient f) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf_cd.continuous_fderiv (by simp))
    have hgrad_g : Continuous (_root_.gradient g) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_cd.continuous_fderiv (by simp))
    have hΔg : Laplacian.laplacian g = 0 := by
      change Laplacian.laplacian (fun x : E ↦ MvPolynomial.eval x (ballHarmonicPoly d idx)) = 0
      rw [MvPolynomial.laplacian_eval_euclidean, ballHarmonicPoly_laplacian]; rfl
    let F : E → E := fun x ↦ f x • _root_.gradient g x
    let divF : E → ℝ := fun x ↦ ⟪_root_.gradient f x, _root_.gradient g x⟫_ℝ
    have hF_cont : Continuous F := hf_cd.continuous.smul hgrad_g
    have hdiv_loc : LocallyIntegrable divF volume := (hgrad_f.inner hgrad_g).locallyIntegrable
    have hdiv : ∀ ψ : 𝓓((⊤ : Opens E), ℝ),
        ∫ x : E, (ψ : E → ℝ) x * divF x = -∫ x : E, ⟪_root_.gradient (ψ : E → ℝ) x, F x⟫_ℝ := by
      intro ψ
      let ψf : E → ℝ := fun x ↦ (ψ : E → ℝ) x * f x
      have hprod_grad : ∀ x : E, _root_.gradient ψf x =
          f x • _root_.gradient (ψ : E → ℝ) x + (ψ : E → ℝ) x • _root_.gradient f x := fun x ↦ by
        apply (InnerProductSpace.toDual ℝ E).injective; ext v
        have h1 : HasFDerivAt (ψ : E → ℝ) (fderiv ℝ (ψ : E → ℝ) x) x :=
          (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
        have h2 : HasFDerivAt f (fderiv ℝ f x) x := (hf_cd.differentiable (by simp) x).hasFDerivAt
        have hfd : fderiv ℝ ψf x = (ψ : E → ℝ) x • fderiv ℝ f x + f x • fderiv ℝ (ψ : E → ℝ) x :=
          (h1.fun_mul h2).fderiv
        simp_rw [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
          inner_gradient_left, starRingEnd_apply, star_trivial]
        rw [hfd]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      have hsplit : ∀ x : E, ⟪_root_.gradient ψf x, _root_.gradient g x⟫_ℝ =
          ⟪_root_.gradient (ψ : E → ℝ) x, F x⟫_ℝ + (ψ : E → ℝ) x * divF x := fun x ↦ by
        rw [hprod_grad x, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right]
        simp only [divF, starRingEnd_apply, star_trivial]
      have hint1 : Integrable (fun x : E ↦ ⟪_root_.gradient (ψ : E → ℝ) x, F x⟫_ℝ) volume := by
        have hcont : Continuous (fun x : E ↦ ⟪_root_.gradient (ψ : E → ℝ) x, F x⟫_ℝ) :=
          ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            (ψ.contDiff.continuous_fderiv (by simp))).inner hF_cont
        refine hcont.integrable_of_hasCompactSupport ?_
        have hg_supp : HasCompactSupport (fun x ↦ _root_.gradient (ψ : E → ℝ) x) := by
          have hg_eq : _root_.gradient (ψ : E → ℝ) =
              fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x) :=
            funext fun x ↦ (InnerProductSpace.toDual ℝ E).injective (by ext v; simp)
          rw [hg_eq]
          exact (ψ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
        exact hg_supp.mono fun x hx ↦ by
          simp only [Function.mem_support, ne_eq] at hx ⊢
          intro h0; exact hx (by simp [h0])
      have hint2 : Integrable (fun x : E ↦ (ψ : E → ℝ) x * divF x) volume :=
        (ψ.continuous.mul (hgrad_f.inner hgrad_g)).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.mul_right
      have h0 := integral_inner_grad_harmonic_zero d ψf g (ψ.contDiff.mul hf_cd)
        ψ.hasCompactSupport.mul_right hg_cd hΔg
      simp_rw [hsplit] at h0
      rw [integral_add hint1 hint2] at h0
      linarith
    have hrad := TauCeti.radial_divergence_ball (N := d + 1) (Nat.succ_pos d)
      hF_cont hdiv_loc hdiv (r := 1) zero_lt_one
    have hLHS_eq : LHS (realTestToComplexWkp d 1 φ) =
        ((∫ x in ball (0 : E) 1, divF x : ℝ) : ℂ) := by
      have him_φ : (complexBallFirstOrderL d 0 (realTestToComplexWkp d 1 φ)).im = 0 := by
        rw [complexBallFirstOrderL_im, realTestToComplexWkp_im, ← Wkp.firstOrderL_apply, map_zero]
      have hgrad0 : W1p.gradient (0 : W1p (volume : Measure E) (unitBallOpens d) 2) = 0 := by
        rw [← W1p.gradientL_apply, map_zero]
      change ⟪complexBallGradL d (ballHarmonicMode d idx),
        complexBallGradL d (complexBallFirstOrderL d 0 (realTestToComplexWkp d 1 φ))⟫_ℂ = _
      apply Complex.ext
      · simp only [WithLp.complexification_re_inner, complexBallGradL_apply_re,
          complexBallGradL_apply_im, ballHarmonicMode_im, him_φ, hgrad0, inner_zero_left, add_zero,
          Complex.ofReal_re]
        rw [L2.inner_def]
        change ∫ x in ball (0 : E) 1,
            ⟪W1p.gradient (ballHarmonicMode d idx).re x,
              W1p.gradient (complexBallFirstOrderL d 0 (realTestToComplexWkp d 1 φ)).re x⟫_ℝ = _
        refine setIntegral_congr_ae measurableSet_ball ?_
        filter_upwards [(ae_restrict_iff' measurableSet_ball).mp
            (ballHarmonicMode_re_gradient_ae d idx),
          (ae_restrict_iff' measurableSet_ball).mp
            (realTestToComplexWkp_one_re_gradient_ae d φ)] with x hxg hxf hx
        rw [hxg hx, hxf hx, real_inner_comm]
      · simp only [WithLp.complexification_im_inner, complexBallGradL_apply_re,
          complexBallGradL_apply_im, ballHarmonicMode_im, him_φ, hgrad0, inner_zero_left,
          inner_zero_right, sub_self, Complex.ofReal_im]
    have hRHS_eq : RHS (realTestToComplexWkp d 1 φ) =
        ((idx.1 : ℝ) * ∫ θ : sphere (0 : E) 1,
          f θ.1 * sphereHarmonicBasis d idx θ ∂(volume : Measure E).toSphere : ℂ) := by
      simp only [RHS, smul_apply, ContinuousLinearMap.comp_apply,
        hcoeffL, smul_eq_mul]
      have htr : (complexBallTraceL2 d hd
          (complexBallFirstOrderL d 0 (realTestToComplexWkp d 1 φ))).coeff idx =
          ((∫ θ : sphere (0 : E) 1,
            f θ.1 * sphereHarmonicBasis d idx θ ∂(volume : Measure E).toSphere : ℝ) : ℂ) := by
        refine coeff_complexBallTraceL2_of_continuousOn hd _ hf_cd.continuous.continuousOn ?_ ?_ idx
        · rw [complexBallFirstOrderL_re, Wkp.value_firstOrder]
          exact realTestToComplexWkp_re_value_ae d 1 φ
        · rw [complexBallFirstOrderL_im, realTestToComplexWkp_im, ← Wkp.firstOrderL_apply,
            map_zero]
      rw [htr]; push_cast; rfl
    rw [hLHS_eq, hRHS_eq, hrad, one_pow, one_mul]
    have hbdry : ∀ θ : sphere (0 : E) 1, ⟪F ((1 : ℝ) • θ.1), θ.1⟫_ℝ =
        (idx.1 : ℝ) * (f θ.1 * sphereHarmonicBasis d idx θ) := fun θ ↦ by
      rw [one_smul]
      have heuler : fderiv ℝ g θ.1 θ.1 = (idx.1 : ℝ) * g θ.1 := by
        have hhom : ∀ t : ℝ, g (t • θ.1) = t ^ idx.1 * g θ.1 := fun t ↦ by
          have hc : (⇑(t • θ.1) : Fin (d + 1) → ℝ) = t • (⇑θ.1 : Fin (d + 1) → ℝ) := rfl
          change MvPolynomial.eval (⇑(t • θ.1)) (ballHarmonicPoly d idx) =
            t ^ idx.1 * MvPolynomial.eval (⇑θ.1) (ballHarmonicPoly d idx)
          rw [hc, (ballHarmonicPoly_isHomogeneous d idx).eval_smul]
        have hline : HasDerivAt (fun t : ℝ ↦ t • θ.1) θ.1 (1 : ℝ) := by
          simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const θ.1
        have hd1 :=
          ((hg_cd.differentiable (by simp)) ((1 : ℝ) • θ.1)).hasFDerivAt.comp_hasDerivAt
            (1 : ℝ) hline
        rw [one_smul] at hd1
        have hd2 : HasDerivAt (g ∘ fun t : ℝ ↦ t • θ.1)
            ((idx.1 : ℝ) * (1 : ℝ) ^ (idx.1 - 1) * g θ.1) (1 : ℝ) := by
          have hfun : (g ∘ fun t : ℝ ↦ t • θ.1) = fun t : ℝ ↦ t ^ idx.1 * g θ.1 := funext hhom
          rw [hfun]
          exact (hasDerivAt_pow idx.1 (1 : ℝ)).mul_const (g θ.1)
        simpa only [one_pow, mul_one] using hd1.unique hd2
      have hbasis : sphereHarmonicBasis d idx θ = g θ.1 := by
        have h1 := congrArg (fun h : C(sphere (0 : E) 1, ℝ) ↦ h θ)
          (sphereEval_ballHarmonicPoly d idx)
        exact h1.symm.trans (MvPolynomial.sphereEval_apply (ballHarmonicPoly d idx) θ)
      simp only [F]
      rw [real_inner_smul_left, inner_gradient_left, heuler, hbasis]
      ring
    simp_rw [hbdry, integral_const_mul]
    push_cast; rfl
  have hu := congrArg (· ((complexBallWkpOneEquivW12 d).symm u)) hEq
  have h1 : complexBallFirstOrderL d 0 ((complexBallWkpOneEquivW12 d).symm u) = u := by
    rw [← complexBallWkpOneEquivW12_apply]
    exact (complexBallWkpOneEquivW12 d).apply_symm_apply u
  simpa only [LHS, RHS, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, hcoeffL, smul_eq_mul, h1] using hu

private lemma inner_grad_ballHarmonicMode_eq (d : ℕ) (i j : SphereHarmonicIdx d) :
    ⟪complexBallGradL d (ballHarmonicMode d i), complexBallGradL d (ballHarmonicMode d j)⟫_ℂ =
      if i = j then (i.1 : ℂ) else 0 := by
  have hconj : complexBallW12Conj (ballHarmonicMode d i) = ballHarmonicMode d i := by
    apply ComplexBallW12.ext_re_im
    · exact complexBallW12Conj_apply_re _
    · rw [complexBallW12Conj_apply_im, ballHarmonicMode_im, neg_zero]
  rw [← hconj, ← complexBallBilinearGrad_def, inner_ballHarmonicMode_grad]

private lemma sum_deg_mul_trace_coeff_sq_le (d : ℕ) (hd : 1 ≤ d) (u : ComplexBallW12 d)
    (S : Finset (SphereHarmonicIdx d)) :
    ∑ idx ∈ S, (idx.1 : ℝ) * ‖(complexBallTraceL2 d hd u).coeff idx‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let c : SphereHarmonicIdx d → ℂ := (complexBallTraceL2 d hd u).coeff
  let g := complexBallGradL d u
  let v : BallGradL2Complex d := ∑ idx ∈ S, c idx • complexBallGradL d (ballHarmonicMode d idx)
  have hv_g : ⟪v, g⟫_ℂ = ∑ idx ∈ S, (((idx.1 : ℝ) * ‖c idx‖ ^ 2 : ℝ) : ℂ) := by
    simp only [v, sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [inner_complexBallGradL_ballHarmonicMode d hd idx u]
    have hmul : (starRingEnd ℂ) (c idx) * c idx = ((‖c idx‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    change (starRingEnd ℂ) (c idx) * ((idx.1 : ℂ) * c idx) =
      (((idx.1 : ℝ) * ‖c idx‖ ^ 2 : ℝ) : ℂ)
    rw [mul_left_comm, hmul, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hv_v : ⟪v, v⟫_ℂ = ∑ idx ∈ S, (((idx.1 : ℝ) * ‖c idx‖ ^ 2 : ℝ) : ℂ) := by
    classical
    simp only [v, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum]
    have hinner : ∑ j ∈ S,
        ⟪c i • complexBallGradL d (ballHarmonicMode d i),
          c j • complexBallGradL d (ballHarmonicMode d j)⟫_ℂ =
        (starRingEnd ℂ) (c i) * (c i * (i.1 : ℂ)) := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, inner_grad_ballHarmonicMode_eq]
        simp
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, inner_grad_ballHarmonicMode_eq]
        simp [Ne.symm hji]
      · intro hni; exact absurd hi hni
    rw [hinner]
    have hmul : (starRingEnd ℂ) (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [← mul_assoc, hmul, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  have hnorm_v : ‖v‖ ^ 2 = ∑ idx ∈ S, (idx.1 : ℝ) * ‖c idx‖ ^ 2 := by
    have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v)
    rw [hv_v, Complex.re_sum] at h
    have hL : ((((‖v‖ : ℂ) ^ 2))).re = ‖v‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hR : ∑ x ∈ S, ((((x.1 : ℝ) * ‖c x‖ ^ 2 : ℝ) : ℂ)).re =
        ∑ idx ∈ S, (idx.1 : ℝ) * ‖c idx‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
    change ∑ i ∈ S, ((((i.1 : ℝ) * ‖c i‖ ^ 2 : ℝ) : ℂ)).re = (((‖v‖ : ℂ) ^ 2)).re at h
    rw [hL, hR] at h
    exact h.symm
  have hre_vg : (⟪v, g⟫_ℂ).re = ∑ idx ∈ S, (idx.1 : ℝ) * ‖c idx‖ ^ 2 := by
    rw [hv_g, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  have hsq : 0 ≤ ‖g - v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ) g v, RCLike.re_to_complex, ← inner_conj_symm g v,
    Complex.conj_re, hre_vg, hnorm_v] at hsq
  have hgrad_le : ‖g‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have := norm_complexBallGradL_le d u
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  linarith

private lemma sphereWeight_rpow_half_le (d : ℕ) (hd : 1 ≤ d) (idx : SphereHarmonicIdx d) :
    (sphereWeight d idx) ^ (1 / 2 : ℝ) ≤ 1 + (d : ℝ) * (idx.1 : ℝ) := by
  have h1 : 0 ≤ 1 + (d : ℝ) * (idx.1 : ℝ) := by positivity
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  refine ⟨h1, ?_⟩
  rw [sphereWeight_def, sphereEigenvalue_def]
  have hd' : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hℓ : (0 : ℝ) ≤ (idx.1 : ℝ) := Nat.cast_nonneg _
  have hd2 : (0 : ℝ) ≤ ((d : ℝ) ^ 2 - 1) * (idx.1 : ℝ) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  have hd1 : (0 : ℝ) ≤ ((d : ℝ) + 1) * (idx.1 : ℝ) := mul_nonneg (by linarith) hℓ
  nlinarith

private lemma memSphereHs_half_complexBallTraceL2 (d : ℕ) (hd : 1 ≤ d) (u : ComplexBallW12 d) :
    MemSphereHs d (1 / 2 : ℝ) (complexBallTraceL2 d hd u).coeff ∧
      sphereHsNorm d (1 / 2 : ℝ) (complexBallTraceL2 d hd u).coeff ≤
        Real.sqrt (‖complexBallTraceL2 d hd‖ ^ 2 + (d : ℝ)) * ‖u‖ := by
  let c := (complexBallTraceL2 d hd u).coeff
  have h0_summ : Summable fun idx : SphereHarmonicIdx d ↦ ‖c idx‖ ^ 2 := by
    have hm := (complexBallTraceL2 d hd u).mem
    rw [memSphereHs_def] at hm
    exact hm.congr fun idx ↦ by simp [c]
  have h0_tsum : ∑' idx : SphereHarmonicIdx d, ‖c idx‖ ^ 2 = ‖complexBallTraceL2 d hd u‖ ^ 2 := by
    rw [SphereHs.norm_sq_eq_tsum]
    exact tsum_congr fun idx ↦ by simp [c]
  have h1_summ : Summable fun idx : SphereHarmonicIdx d ↦ (idx.1 : ℝ) * ‖c idx‖ ^ 2 :=
    summable_of_sum_le (fun idx ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (sum_deg_mul_trace_coeff_sq_le d hd u)
  have h1_tsum : ∑' idx : SphereHarmonicIdx d, (idx.1 : ℝ) * ‖c idx‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    h1_summ.tsum_le_of_sum_le (sum_deg_mul_trace_coeff_sq_le d hd u)
  have hdom : ∀ idx : SphereHarmonicIdx d,
      (sphereWeight d idx) ^ (1 / 2 : ℝ) * ‖c idx‖ ^ 2 ≤
        ‖c idx‖ ^ 2 + (d : ℝ) * ((idx.1 : ℝ) * ‖c idx‖ ^ 2) := fun idx ↦ by
    have hw := sphereWeight_rpow_half_le d hd idx
    have hsq : 0 ≤ ‖c idx‖ ^ 2 := sq_nonneg _
    nlinarith
  have hsum_dom : Summable fun idx : SphereHarmonicIdx d ↦
      ‖c idx‖ ^ 2 + (d : ℝ) * ((idx.1 : ℝ) * ‖c idx‖ ^ 2) :=
    h0_summ.add (h1_summ.mul_left (d : ℝ))
  have hmem : MemSphereHs d (1 / 2 : ℝ) c := by
    rw [memSphereHs_def]
    exact Summable.of_nonneg_of_le
      (fun idx ↦ mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _) (sq_nonneg _))
      hdom hsum_dom
  refine ⟨hmem, ?_⟩
  rw [sphereHsNorm_def]
  have htsum_le : ∑' idx : SphereHarmonicIdx d, (sphereWeight d idx) ^ (1 / 2 : ℝ) * ‖c idx‖ ^ 2 ≤
      (‖complexBallTraceL2 d hd‖ ^ 2 + (d : ℝ)) * ‖u‖ ^ 2 := by
    calc ∑' idx, (sphereWeight d idx) ^ (1 / 2 : ℝ) * ‖c idx‖ ^ 2
        ≤ ∑' idx, (‖c idx‖ ^ 2 + (d : ℝ) * ((idx.1 : ℝ) * ‖c idx‖ ^ 2)) :=
          hmem.tsum_le_tsum hdom hsum_dom
      _ = (∑' idx, ‖c idx‖ ^ 2) + (d : ℝ) * (∑' idx, (idx.1 : ℝ) * ‖c idx‖ ^ 2) := by
          rw [h0_summ.tsum_add (h1_summ.mul_left (d : ℝ)), tsum_mul_left]
      _ ≤ ‖complexBallTraceL2 d hd‖ ^ 2 * ‖u‖ ^ 2 + (d : ℝ) * ‖u‖ ^ 2 := by
          rw [h0_tsum]
          have htr_le : ‖complexBallTraceL2 d hd u‖ ^ 2 ≤
              ‖complexBallTraceL2 d hd‖ ^ 2 * ‖u‖ ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((complexBallTraceL2 d hd).le_opNorm u) 2
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith
      _ = (‖complexBallTraceL2 d hd‖ ^ 2 + (d : ℝ)) * ‖u‖ ^ 2 := by ring
  calc Real.sqrt (∑' idx, (sphereWeight d idx) ^ (1 / 2 : ℝ) * ‖c idx‖ ^ 2)
      ≤ Real.sqrt ((‖complexBallTraceL2 d hd‖ ^ 2 + (d : ℝ)) * ‖u‖ ^ 2) :=
        Real.sqrt_le_sqrt htsum_le
    _ = Real.sqrt (‖complexBallTraceL2 d hd‖ ^ 2 + (d : ℝ)) * ‖u‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)]

/-- Bounded `ℂ`-linear half-order trace operator
`ballTraceHalfL d hd : W^{1,2}(B_d; ℂ) →L[ℂ] H^{1/2}(S^d; ℂ)`. -/
def ballTraceHalfL (d : ℕ) (hd : 1 ≤ d) :
    ComplexBallW12 d →L[ℂ] SphereHs d (1 / 2 : ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨(complexBallTraceL2 d hd u).coeff, (memSphereHs_half_complexBallTraceL2 d hd u).1⟩
      map_add' := fun u v ↦ SphereHs.ext (funext fun idx ↦ by
        change (complexBallTraceL2 d hd (u + v)).coeff idx =
          (complexBallTraceL2 d hd u).coeff idx + (complexBallTraceL2 d hd v).coeff idx
        rw [map_add, SphereHs.coeff_add])
      map_smul' := fun c u ↦ SphereHs.ext (funext fun idx ↦ by
        change (complexBallTraceL2 d hd (c • u)).coeff idx =
          c * (complexBallTraceL2 d hd u).coeff idx
        rw [map_smul, SphereHs.coeff_smul]) }
    (Real.sqrt (‖complexBallTraceL2 d hd‖ ^ 2 + (d : ℝ)))
    fun u ↦ by
      rw [SphereHs.norm_eq_sphereHsNorm]
      exact (memSphereHs_half_complexBallTraceL2 d hd u).2

@[simp]
theorem coeff_ballTraceHalfL (d : ℕ) (hd : 1 ≤ d) (u : ComplexBallW12 d)
    (idx : SphereHarmonicIdx d) :
    (ballTraceHalfL d hd u).coeff idx = (complexBallTraceL2 d hd u).coeff idx := by
  rw [ballTraceHalfL]; rfl

theorem inclCLM_ballTraceHalfL (d : ℕ) (hd : 1 ≤ d) (u : ComplexBallW12 d) :
    SphereHs.inclCLM d (by norm_num : (0 : ℝ) ≤ 1 / 2) (ballTraceHalfL d hd u) =
      complexBallTraceL2 d hd u := by
  apply SphereHs.ext; funext idx
  rw [SphereHs.coeff_inclCLM_apply, coeff_ballTraceHalfL]

theorem norm_ballTraceHalfL_le (d : ℕ) (hd : 1 ≤ d) (u : ComplexBallW12 d) :
    ‖ballTraceHalfL d hd u‖ ≤ Real.sqrt (‖complexBallTraceL2 d hd‖ ^ 2 + (d : ℝ)) * ‖u‖ := by
  rw [SphereHs.norm_eq_sphereHsNorm]
  exact (memSphereHs_half_complexBallTraceL2 d hd u).2

end BaseTrace

section HigherTrace

private lemma complexBallFirstOrderL_complexBallCastLEL (d : ℕ) {k m : ℕ} (hkm : k ≤ m)
    (u : ComplexBallWkp d (m + 1)) :
    complexBallFirstOrderL d k (complexBallCastLEL d (Nat.succ_le_succ hkm) u) =
      complexBallFirstOrderL d m u := by
  apply ComplexBallW12.ext_re_im
  · apply W1p.ext_value
    rw [complexBallFirstOrderL_re, complexBallCastLEL_re, Wkp.value_firstOrder,
      value_realWkpCastLEL, complexBallFirstOrderL_re, Wkp.value_firstOrder]
  · apply W1p.ext_value
    rw [complexBallFirstOrderL_im, complexBallCastLEL_im, Wkp.value_firstOrder,
      value_realWkpCastLEL, complexBallFirstOrderL_im, Wkp.value_firstOrder]

private lemma complexBallTraceL2_complexBallRotL_higher {d s : ℕ} (hd : 1 ≤ d)
    (i j : Fin (d + 1)) (u : ComplexBallWkp d (s + 2)) (idx : SphereHarmonicIdx d) :
    (complexBallTraceL2 d hd
      (complexBallFirstOrderL d s (complexBallRotL d (s + 1) i j u))).coeff idx =
      sphereRotCoeff d i j
        (complexBallTraceL2 d hd (complexBallFirstOrderL d (s + 1) u)).coeff idx := by
  have h1 : complexBallFirstOrderL d s (complexBallRotL d (s + 1) i j u) =
      complexBallFirstOrderL d 0
        (complexBallRotL d 1 i j (complexBallCastLEL d (by omega : 2 ≤ s + 2) u)) := by
    rw [← complexBallFirstOrderL_complexBallCastLEL d (Nat.zero_le s)
        (complexBallRotL d (s + 1) i j u),
      complexBallCastLEL_complexBallRotL d (by omega : 1 ≤ s + 1) i j u]
  have h2 : complexBallFirstOrderL d (s + 1) u =
      complexBallFirstOrderL d 1 (complexBallCastLEL d (by omega : 2 ≤ s + 2) u) := by
    exact (complexBallFirstOrderL_complexBallCastLEL d (by omega : 1 ≤ s + 1) u).symm
  rw [h1, h2]
  exact complexBallTraceL2_complexBallRotL hd i j _ idx

private lemma ballTraceHigher_mem_and_bound (d s : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : ComplexBallWkp d (s + 1),
        MemSphereHs d ((s : ℝ) + 1 / 2)
          (complexBallTraceL2 d hd (complexBallFirstOrderL d s u)).coeff ∧
        sphereHsNorm d ((s : ℝ) + 1 / 2)
          (complexBallTraceL2 d hd (complexBallFirstOrderL d s u)).coeff ≤ C * ‖u‖ := by
  induction s with
  | zero =>
    let C₀ : ℝ := Real.sqrt (‖complexBallTraceL2 d hd‖ ^ 2 + (d : ℝ))
    have hC₀_pos : 0 < C₀ := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      exact Real.sqrt_pos.mpr (by positivity)
    refine ⟨C₀, hC₀_pos, fun u ↦ ?_⟩
    simp only [Nat.cast_zero, zero_add]
    have h := memSphereHs_half_complexBallTraceL2 d hd (complexBallFirstOrderL d 0 u)
    have hnorm : ‖complexBallFirstOrderL d 0 u‖ = ‖u‖ := by
      rw [← complexBallWkpOneEquivW12_apply]
      exact (complexBallWkpOneEquivW12 d).norm_map u
    exact ⟨h.1, h.2.trans_eq (by rw [hnorm])⟩
  | succ s ih =>
    obtain ⟨C_s, hC_s_pos, h_s⟩ := ih
    let B : ℝ := ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      ‖(complexBallRotL d (s + 1) i j).restrictScalars ℝ‖ ^ 2
    have hB_nn : 0 ≤ B :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let C_next : ℝ := C_s * Real.sqrt (1 + (1 / 2 : ℝ) * B)
    have hC_next_pos : 0 < C_next := mul_pos hC_s_pos (Real.sqrt_pos.mpr (by linarith))
    refine ⟨C_next, hC_next_pos, fun u ↦ ?_⟩
    let u₀ : ComplexBallWkp d (s + 1) := complexBallCastLEL d (Nat.le_succ (s + 1)) u
    have hfo : complexBallFirstOrderL d s u₀ = complexBallFirstOrderL d (s + 1) u :=
      complexBallFirstOrderL_complexBallCastLEL d (Nat.le_succ s) u
    let ξ : SphereHarmonicIdx d → ℂ :=
      (complexBallTraceL2 d hd (complexBallFirstOrderL d (s + 1) u)).coeff
    have hξ_s : MemSphereHs d ((s : ℝ) + 1 / 2) ξ := by
      have := (h_s u₀).1; rwa [hfo] at this
    have hξ_rot : ∀ i j : Fin (d + 1),
        MemSphereHs d ((s : ℝ) + 1 / 2) (sphereRotCoeff d i j ξ) := fun i j ↦ by
      have h := (h_s (complexBallRotL d (s + 1) i j u)).1
      have heq : (complexBallTraceL2 d hd
          (complexBallFirstOrderL d s (complexBallRotL d (s + 1) i j u))).coeff =
          sphereRotCoeff d i j ξ :=
        funext fun idx ↦ complexBallTraceL2_complexBallRotL_higher hd i j u idx
      rwa [heq] at h
    have hcast_eq : (((s + 1 : ℕ) : ℝ) + 1 / 2) = ((s : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have hmem : MemSphereHs d (((s + 1 : ℕ) : ℝ) + 1 / 2) ξ := by
      rw [hcast_eq]
      exact memSphereHs_add_one_of_sphereRotCoeff hξ_s hξ_rot
    refine ⟨hmem, ?_⟩
    let w : SphereHs d (((s : ℝ) + 1 / 2) + 1) := ⟨ξ, by rwa [← hcast_eq]⟩
    have hw_norm : sphereHsNorm d (((s + 1 : ℕ) : ℝ) + 1 / 2) ξ = ‖w‖ := by
      rw [hcast_eq, SphereHs.norm_eq_sphereHsNorm]
    rw [hw_norm]
    have hcas := norm_sq_add_one_eq_norm_sq_add_half_sum_rot d ((s : ℝ) + 1 / 2) w
    have hbase_le : ‖SphereHs.inclCLM d (by linarith : (s : ℝ) + 1 / 2 ≤
        ((s : ℝ) + 1 / 2) + 1) w‖ ≤ C_s * ‖u‖ := by
      rw [SphereHs.norm_eq_sphereHsNorm]
      have hcoeff_eq : (SphereHs.inclCLM d (by linarith : (s : ℝ) + 1 / 2 ≤
          ((s : ℝ) + 1 / 2) + 1) w).coeff = ξ :=
        funext fun idx ↦ SphereHs.coeff_inclCLM_apply d _ w idx
      rw [hcoeff_eq]
      have h1 := (h_s u₀).2
      rw [hfo] at h1
      have h2 := norm_complexBallCastLEL_le d (Nat.le_succ (s + 1)) u
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_s_pos.le)
    have hrot_le : ∀ i j : Fin (d + 1),
        ‖sphereRotL d ((s : ℝ) + 1 / 2) i j w‖ ≤
          C_s * ‖(complexBallRotL d (s + 1) i j).restrictScalars ℝ‖ * ‖u‖ := fun i j ↦ by
      rw [SphereHs.norm_eq_sphereHsNorm]
      have h1 := (h_s (complexBallRotL d (s + 1) i j u)).2
      have heq : (complexBallTraceL2 d hd
          (complexBallFirstOrderL d s (complexBallRotL d (s + 1) i j u))).coeff =
          (sphereRotL d ((s : ℝ) + 1 / 2) i j w).coeff :=
        funext fun idx ↦ (complexBallTraceL2_complexBallRotL_higher hd i j u idx).trans
          (coeff_sphereRotL d ((s : ℝ) + 1 / 2) i j w idx).symm
      rw [heq] at h1
      have h2 := ((complexBallRotL d (s + 1) i j).restrictScalars ℝ).le_opNorm u
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC_s_pos.le).trans_eq (by ring))
    have hsq_le : ‖w‖ ^ 2 ≤ (C_next * ‖u‖) ^ 2 := by
      rw [hcas]
      have h0sq : ‖SphereHs.inclCLM d (by linarith : (s : ℝ) + 1 / 2 ≤
          ((s : ℝ) + 1 / 2) + 1) w‖ ^ 2 ≤ (C_s * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbase_le 2
      have hsum_sq : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          ‖sphereRotL d ((s : ℝ) + 1 / 2) i j w‖ ^ 2 ≤ (C_s * ‖u‖) ^ 2 * B := by
        calc ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ‖sphereRotL d ((s : ℝ) + 1 / 2) i j w‖ ^ 2
            ≤ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
                (C_s * ‖(complexBallRotL d (s + 1) i j).restrictScalars ℝ‖ * ‖u‖) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (hrot_le i j) 2
          _ = (C_s * ‖u‖) ^ 2 * B := by
              simp only [B, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      have hCnext_sq : (C_next * ‖u‖) ^ 2 = (C_s * ‖u‖) ^ 2 * (1 + (1 / 2 : ℝ) * B) := by
        simp only [C_next, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + (1 / 2 : ℝ) * B)]
        ring
      rw [hCnext_sq]; linarith
    exact (sq_le_sq₀ (norm_nonneg w) (mul_nonneg hC_next_pos.le (norm_nonneg u))).mp hsq_le

/-- Higher-order `ℂ`-linear spherical trace operator
`ballTraceHigherL d s hd : W^{s+1,2}(B_d; ℂ) →L[ℂ] H^{s+1/2}(S^d; ℂ)`. -/
def ballTraceHigherL (d s : ℕ) (hd : 1 ≤ d) :
    ComplexBallWkp d (s + 1) →L[ℂ] SphereHs d ((s : ℝ) + 1 / 2) :=
  let lin : ComplexBallWkp d (s + 1) →ₗ[ℂ] SphereHs d ((s : ℝ) + 1 / 2) :=
    { toFun := fun u ↦
        ⟨(complexBallTraceL2 d hd (complexBallFirstOrderL d s u)).coeff,
          ((ballTraceHigher_mem_and_bound d s hd).choose_spec.2 u).1⟩
      map_add' := fun u v ↦ SphereHs.ext (funext fun idx ↦ by
        change (complexBallTraceL2 d hd (complexBallFirstOrderL d s (u + v))).coeff idx =
          (complexBallTraceL2 d hd (complexBallFirstOrderL d s u)).coeff idx +
            (complexBallTraceL2 d hd (complexBallFirstOrderL d s v)).coeff idx
        rw [map_add, map_add, SphereHs.coeff_add])
      map_smul' := fun c u ↦ SphereHs.ext (funext fun idx ↦ by
        change (complexBallTraceL2 d hd (complexBallFirstOrderL d s (c • u))).coeff idx =
          c * (complexBallTraceL2 d hd (complexBallFirstOrderL d s u)).coeff idx
        rw [map_smul, map_smul, SphereHs.coeff_smul]) }
  { toLinearMap := lin
    cont := (LinearMap.mkContinuous (lin.restrictScalars ℝ)
      (ballTraceHigher_mem_and_bound d s hd).choose
      fun u ↦ by
        rw [SphereHs.norm_eq_sphereHsNorm]
        exact ((ballTraceHigher_mem_and_bound d s hd).choose_spec.2 u).2).continuous }

@[simp]
theorem coeff_ballTraceHigherL (d s : ℕ) (hd : 1 ≤ d) (u : ComplexBallWkp d (s + 1))
    (idx : SphereHarmonicIdx d) :
    (ballTraceHigherL d s hd u).coeff idx =
      (complexBallTraceL2 d hd (complexBallFirstOrderL d s u)).coeff idx := by
  rw [ballTraceHigherL]; rfl

theorem inclCLM_ballTraceHigherL (d s : ℕ) (hd : 1 ≤ d) (u : ComplexBallWkp d (s + 1)) :
    SphereHs.inclCLM d (add_nonneg (Nat.cast_nonneg s) one_half_pos.le)
        (ballTraceHigherL d s hd u) =
      complexBallTraceL2 d hd (complexBallFirstOrderL d s u) := by
  apply SphereHs.ext; funext idx
  rw [SphereHs.coeff_inclCLM_apply, coeff_ballTraceHigherL]

theorem exists_norm_ballTraceHigherL_le (d s : ℕ) (hd : 1 ≤ d) :
    ∃ C_tr : ℝ, 0 < C_tr ∧ ∀ u : ComplexBallWkp d (s + 1),
      ‖ballTraceHigherL d s hd u‖ ≤ C_tr * ‖u‖ := by
  refine ⟨(ballTraceHigher_mem_and_bound d s hd).choose,
    (ballTraceHigher_mem_and_bound d s hd).choose_spec.1, fun u ↦ ?_⟩
  rw [SphereHs.norm_eq_sphereHsNorm]
  have hc : (ballTraceHigherL d s hd u).coeff =
      (complexBallTraceL2 d hd (complexBallFirstOrderL d s u)).coeff :=
    funext fun idx ↦ coeff_ballTraceHigherL d s hd u idx
  rw [hc]
  exact ((ballTraceHigher_mem_and_bound d s hd).choose_spec.2 u).2

@[simp]
theorem ballTraceHigherL_ballHarmonicModeWkp (d s : ℕ) (hd : 1 ≤ d)
    (idx : SphereHarmonicIdx d) :
    ballTraceHigherL d s hd (ballHarmonicModeWkp d (s + 1) idx) =
      SphereHs.basisVec d ((s : ℝ) + 1 / 2) idx := by
  apply SphereHs.ext; funext j
  rw [coeff_ballTraceHigherL, complexBallFirstOrderL_ballHarmonicModeWkp,
    complexBallTraceL2_ballHarmonicMode hd idx, SphereHs.coeff_basisVec, SphereHs.coeff_basisVec]

end HigherTrace

end PaperLib.SphereSobolev

end
