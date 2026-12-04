module

public import PaperLib.Optimization.Conic.OmegaBounds
public import PaperLib.Optimization.SelfConcordant.Nesterov

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Self-Concordant Functional Suboptimality and Gradient-Difference Bounds

This module extends `PaperLib.Optimization.SelfConcordant.Nesterov` with Nesterov's
self-concordant functional bounds and suboptimality gap estimates on `EuclideanSpace ℝ ι`:

1. **Local primal–dual Cauchy–Schwarz inequality**:
   `|⟪u, v⟫_ℝ| ≤ hessianDualNorm f x u * hessianLocalNorm f x v` whenever
   `(hessianMat f x).PosDef`.
2. **Dikin-ball functional upper bound** (Nesterov, Theorem 4.1.8):
   `f y ≤ f x + ⟪∇f x, y - x⟫_ℝ + Msc⁻² ω_*(Msc ‖y - x‖_x)` when `Msc ‖y - x‖_x < 1`.
3. **Affine-tilt invariance and gradient-difference bounds** (Nesterov, Theorems 4.1.13–4.1.14):
   unconditional lower bound via `Conic.nesterovOmega` and Dikin-dual upper bound via
   `Conic.nesterovOmegaStar` in terms of `‖∇f y - ∇f x‖_y^*`.
4. **Suboptimality gap at stationary points and global minimizers**:
   two-sided `ω`/`ω_*` estimates and the quadratic `λ(x)²` upper bound for
   `Msc λ(x) ≤ 17 / 25` (`0.68`).

## Main declarations

* `Optimization.abs_inner_le_hessianDualNorm_mul_hessianLocalNorm`.
* `Optimization.IsSelfConcordant.apply_le_add_inner_add_nesterovOmegaStar_of_posDef`,
  `Optimization.IsSelfConcordant.apply_le_add_inner_add_nesterovOmegaStar`.
* `Optimization.gradient_sub_inner`, `Optimization.hessianMat_sub_inner`,
  `Optimization.IsSelfConcordant.sub_inner`.
* `Optimization.IsSelfConcordant.add_inner_add_nesterovOmega_le_of_posDef`,
  `Optimization.IsSelfConcordant.add_inner_add_nesterovOmega_le`,
  `Optimization.IsSelfConcordant.le_add_inner_add_nesterovOmegaStar_of_posDef`,
  `Optimization.IsSelfConcordant.le_add_inner_add_nesterovOmegaStar`.
* `Optimization.IsSelfConcordant.nesterovOmega_le_sub_of_gradient_eq_zero_of_posDef`,
  `Optimization.IsSelfConcordant.nesterovOmega_le_sub_of_isMinOn_of_posDef`,
  `Optimization.IsSelfConcordant.nesterovOmega_le_sub_of_isMinOn`,
  `Optimization.IsSelfConcordant.sub_le_nesterovOmegaStar_of_gradient_eq_zero_of_posDef`,
  `Optimization.IsSelfConcordant.sub_le_nesterovOmegaStar_of_isMinOn_of_posDef`,
  `Optimization.IsSelfConcordant.sub_le_nesterovOmegaStar_of_isMinOn`,
  `Optimization.IsSelfConcordant.sub_le_sq_newtonDecrement_of_gradient_eq_zero_of_posDef`,
  `Optimization.IsSelfConcordant.sub_le_sq_newtonDecrement_of_isMinOn_of_posDef`,
  `Optimization.IsSelfConcordant.sub_le_sq_newtonDecrement_of_isMinOn`.
-/

public section

open Filter InnerProductSpace Set
open scoped Matrix RealInnerProductSpace Topology

namespace Optimization

section Suboptimality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma line_rescaled_derivs_sub {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (c : ℝ) (x d : EuclideanSpace ℝ ι) :
    deriv (fun s : ℝ ↦ c * f (x + s • d)) 0 = c * ⟪gradient f x, d⟫_ℝ ∧
      deriv (deriv (fun s : ℝ ↦ c * f (x + s • d))) 0 =
        c * (d.ofLp ⬝ᵥ (hessianMat f x *ᵥ d.ofLp)) := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • d) d t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c * f (x + s • d))
      (c * fderiv ℝ f (x + t • d) d) t := fun t ↦ by
    have hd := (hf.differentiable (by norm_num) (x + t • d)).hasFDerivAt
    simpa only [Function.comp_def] using (hd.comp_hasDerivAt t (hγ t)).const_mul c
  have h1_fun : deriv (fun s : ℝ ↦ c * f (x + s • d)) =
      fun t : ℝ ↦ c * fderiv ℝ f (x + t • d) d :=
    funext fun t ↦ (h1 t).deriv
  have hd2_at0 : HasDerivAt (fun t : ℝ ↦ c * fderiv ℝ f (x + t • d) d)
      (c * (d.ofLp ⬝ᵥ (hessianMat f x *ᵥ d.ofLp))) 0 := by
    have hf1 : DifferentiableAt ℝ (fderiv ℝ f) (x + (0 : ℝ) • d) :=
      (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) _
    let ev : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ d
    have hcomp := (ev.hasFDerivAt.comp (x + (0 : ℝ) • d) hf1.hasFDerivAt).comp_hasDerivAt 0
      (hγ 0)
    have heq : (c * (fderiv ℝ (fderiv ℝ f) (x + (0 : ℝ) • d)) d d) =
        c * (d.ofLp ⬝ᵥ (hessianMat f x *ᵥ d.ofLp)) := by
      simp [dotProduct_hessianMat_mulVec]
    simpa only [Function.comp_def, ev, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, heq] using hcomp.const_mul c
  refine ⟨?_, ?_⟩
  · have hg := (hf.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt.fderiv
    rw [(h1 0).deriv, zero_smul, add_zero, hg, toDual_apply_apply]
  · rw [h1_fun, hd2_at0.deriv]

omit [DecidableEq ι] in
private lemma isMinOn_univ_of_convexOn_of_gradient_eq_zero {g : EuclideanSpace ℝ ι → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hd : Differentiable ℝ g) {x : EuclideanSpace ℝ ι}
    (hgrad : gradient g x = 0) : IsMinOn g Set.univ x := by
  intro y _
  have hfderiv : fderiv ℝ g x = 0 := by
    rw [(hd x).hasGradientAt.hasFDerivAt.fderiv, hgrad, map_zero]
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hderiv0 : HasDerivAt φ 0 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hdx : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (y - x)) := by
      simpa using (hd x).hasFDerivAt
    simpa [φ, Function.comp_def, hfderiv] using hdx.comp_hasDerivAt 0 hγ
  have hslope_tend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [smul_eq_mul] using hderiv0.tendsto_slope_zero_right
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (φ t - φ 0) ≤ g y - g x := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) fun t ht ↦ ?_
    have hconv := hg.2 (mem_univ x) (mem_univ y) (by linarith [ht.2] : 0 ≤ 1 - t)
      ht.1.le (by ring)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    have hsub : φ t - φ 0 ≤ t * (g y - g x) := by
      dsimp only [φ]; simp only [zero_smul, add_zero]; linarith
    calc t⁻¹ * (φ t - φ 0) ≤ t⁻¹ * (t * (g y - g x)) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.1.le)
      _ = g y - g x := by rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
  have hle : 0 ≤ g y - g x := le_of_tendsto hslope_tend hslope_le
  change g x ≤ g y
  linarith

omit [DecidableEq ι] in
/-- Gradient of a linearly tilted differentiable function `w ↦ f w - ⟪v, w⟫_ℝ`. -/
theorem gradient_sub_inner {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (v z : EuclideanSpace ℝ ι) :
    gradient (fun w ↦ f w - ⟪v, w⟫_ℝ) z = gradient f z - v := by
  refine (toDual ℝ (EuclideanSpace ℝ ι)).injective ?_
  have hsub : HasFDerivAt (fun w ↦ f w - ⟪v, w⟫_ℝ) (fderiv ℝ f z - innerSL ℝ v) z :=
    (hf z).hasFDerivAt.sub (innerSL ℝ v).hasFDerivAt
  rw [toDual_gradient, hsub.fderiv, map_sub, toDual_gradient]
  ext w; simp

/-- Hessian matrix of a linearly tilted differentiable function `w ↦ f w - ⟪v, w⟫_ℝ`. -/
theorem hessianMat_sub_inner {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (v z : EuclideanSpace ℝ ι) :
    hessianMat (fun w ↦ f w - ⟪v, w⟫_ℝ) z = hessianMat f z := by
  have hfd : fderiv ℝ (fun w ↦ f w - ⟪v, w⟫_ℝ) = fun w ↦ fderiv ℝ f w - innerSL ℝ v := by
    ext w d
    have h1 := ((hf w).hasFDerivAt.sub (innerSL ℝ v).hasFDerivAt).fderiv
    exact congrFun (congrArg DFunLike.coe h1) d
  ext i j
  rw [hessianMat_apply, hessianMat_apply, hfd, fderiv_sub_const]

/-- Cauchy–Schwarz inequality for dual and primal local Hessian norms at any point where
`hessianMat f x` is positive definite: `|⟪u, v⟫_ℝ| ≤ ‖u‖_x^* ‖v‖_x`. -/
theorem abs_inner_le_hessianDualNorm_mul_hessianLocalNorm {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hH : (hessianMat f x).PosDef) (u v : EuclideanSpace ℝ ι) :
    |⟪u, v⟫_ℝ| ≤ hessianDualNorm f x u * hessianLocalNorm f x v := by
  set H : Matrix ι ι ℝ := hessianMat f x
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv_pos : 0 < hessianLocalNorm f x v := (hessianLocalNorm_pos_iff hH v).mpr hv
    have hnv_sq : 0 < hessianLocalNorm f x v ^ 2 := sq_pos_of_pos hnv_pos
    set w : EuclideanSpace ℝ ι := WithLp.toLp 2 (H⁻¹ *ᵥ u.ofLp)
    have hw_norm : hessianLocalNorm f x w = hessianDualNorm f x u := by
      simpa [w, H] using hessianLocalNorm_inv_mulVec hH u
    have hHsym : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
    have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
    have hHw : H *ᵥ w.ofLp = u.ofLp := by
      dsimp only [w, H]
      rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
    have hcross : w.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = ⟪u, v⟫_ℝ := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHsym.eq, hHw,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hcross' : v.ofLp ⬝ᵥ (H *ᵥ w.ofLp) = ⟪u, v⟫_ℝ := by
      rw [hHw, dotProduct_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
    set t : ℝ := -⟪u, v⟫_ℝ / hessianLocalNorm f x v ^ 2
    have hq_nonneg : 0 ≤ (w + t • v).ofLp ⬝ᵥ (H *ᵥ (w + t • v).ofLp) := by
      simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (w + t • v).ofLp
    have hq_exp : (w + t • v).ofLp ⬝ᵥ (H *ᵥ (w + t • v).ofLp) =
        hessianDualNorm f x u ^ 2 + 2 * t * ⟪u, v⟫_ℝ + t ^ 2 * hessianLocalNorm f x v ^ 2 := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← sq_hessianLocalNorm_of_posSemidef hH.posSemidef w, hw_norm,
        ← sq_hessianLocalNorm_of_posSemidef hH.posSemidef v, hcross, hcross']
      ring
    have hquad : 0 ≤ hessianDualNorm f x u ^ 2 - ⟪u, v⟫_ℝ ^ 2 / hessianLocalNorm f x v ^ 2 := by
      have hsimp : hessianDualNorm f x u ^ 2 + 2 * t * ⟪u, v⟫_ℝ +
          t ^ 2 * hessianLocalNorm f x v ^ 2 =
          hessianDualNorm f x u ^ 2 - ⟪u, v⟫_ℝ ^ 2 / hessianLocalNorm f x v ^ 2 := by
        dsimp only [t]; field_simp [hnv_sq.ne']; ring
      linarith [hq_nonneg, hq_exp, hsimp]
    have hsq : ⟪u, v⟫_ℝ ^ 2 ≤ (hessianDualNorm f x u * hessianLocalNorm f x v) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (sub_nonneg.mp hquad) hnv_sq.le
      rw [div_mul_cancel₀ _ hnv_sq.ne'] at hmul
      linarith [show (hessianDualNorm f x u * hessianLocalNorm f x v) ^ 2 =
        hessianDualNorm f x u ^ 2 * hessianLocalNorm f x v ^ 2 by ring]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
      (mul_nonneg (hessianDualNorm_nonneg f x u) (hessianLocalNorm_nonneg f x v)))

/-- Nesterov's Dikin-ball functional upper bound at a point with positive-definite Hessian:
`f y ≤ f x + ⟪∇f x, y - x⟫_ℝ + Msc⁻² ω_*(Msc ‖y - x‖_x)` when `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.apply_le_add_inner_add_nesterovOmegaStar_of_posDef
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x y : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef) (hM : 0 < Msc)
    (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (1 / Msc ^ 2) * Conic.nesterovOmegaStar (Msc * hessianLocalNorm f x (y - x)) := by
  set d : EuclideanSpace ℝ ι := y - x
  by_cases hd : d = 0
  · have hyx : y = x := sub_eq_zero.mp hd
    subst hyx; simp [d]
  · have hr_pos : 0 < hessianLocalNorm f x d := (hessianLocalNorm_pos_iff hx d).mpr hd
    have hM2_pos : 0 < Msc ^ 2 := sq_pos_of_pos hM
    let φ : ℝ → ℝ := fun t ↦ Msc ^ 2 * f (x + t • d)
    obtain ⟨hd1, hd2⟩ := line_rescaled_derivs_sub hf.contDiff (Msc ^ 2) x d
    have hφ''0 : deriv (deriv φ) 0 = (Msc * hessianLocalNorm f x d) ^ 2 := by
      rw [hd2, ← sq_hessianLocalNorm_of_posSemidef hx.posSemidef d]; ring
    have hφ''0_pos : 0 < deriv (deriv φ) 0 := by
      rw [hφ''0]; exact sq_pos_of_pos (mul_pos hM hr_pos)
    have hsqrt : Real.sqrt (deriv (deriv φ) 0) = Msc * hessianLocalNorm f x d := by
      rw [hφ''0, Real.sqrt_sq (mul_nonneg hM.le hr_pos.le)]
    have hup := (hf.isSelfConcordant1DOn_line x d).upper_bound_on_Icc (Set.subset_univ _)
      hφ''0_pos (by rwa [one_mul, hsqrt]) (Set.right_mem_Icc.mpr zero_le_one)
    rw [one_mul, one_mul, hsqrt, hd1] at hup
    have hφ0 : Msc ^ 2 * f (x + (0 : ℝ) • d) = Msc ^ 2 * f x := by simp
    have hφ1 : Msc ^ 2 * f (x + (1 : ℝ) • d) = Msc ^ 2 * f y := by simp [d]
    rw [hφ0, hφ1] at hup
    have hscaled := mul_le_mul_of_nonneg_left hup (one_div_pos.mpr hM2_pos).le
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, one_div_mul_cancel hM2_pos.ne',
      one_mul, one_mul, ← mul_assoc, one_div_mul_cancel hM2_pos.ne', one_mul] at hscaled
    exact hscaled

/-- Nesterov's Dikin-ball functional upper bound under global strict convexity:
`f y ≤ f x + ⟪∇f x, y - x⟫_ℝ + Msc⁻² ω_*(Msc ‖y - x‖_x)` when `Msc ‖y - x‖_x < 1`. -/
theorem IsSelfConcordant.apply_le_add_inner_add_nesterovOmegaStar
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {x y : EuclideanSpace ℝ ι} (hr : Msc * hessianLocalNorm f x (y - x) < 1) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (1 / Msc ^ 2) * Conic.nesterovOmegaStar (Msc * hessianLocalNorm f x (y - x)) :=
  hf.apply_le_add_inner_add_nesterovOmegaStar_of_posDef (hf.posDef_hessianMat hstrict x) hM hr

/-- Linear tilting `z ↦ f z - ⟪v, z⟫_ℝ` preserves `Msc`-self-concordance. -/
theorem IsSelfConcordant.sub_inner {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (v : EuclideanSpace ℝ ι) :
    IsSelfConcordant (fun z ↦ f z - ⟪v, z⟫_ℝ) Msc := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ v
  have hfun : (fun z ↦ f z - ⟪v, z⟫_ℝ) = f - ⇑L := rfl
  have hcd_L : ContDiff ℝ 3 (⇑L) := L.contDiff
  have hconv : ConvexOn ℝ Set.univ (fun z ↦ f z - ⟪v, z⟫_ℝ) := by
    have hlin : ConvexOn ℝ Set.univ (⇑(-L)) := (-L).toLinearMap.convexOn convex_univ
    change ConvexOn ℝ Set.univ (f + ⇑(-L))
    exact hf.convexOn.add hlin
  have hL1 : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun z ↦ L.fderiv
  have hL2 : iteratedFDeriv ℝ 2 (⇑L) = 0 := by
    ext z m; simp [iteratedFDeriv_two_apply, hL1]
  have hL3 : ∀ x : EuclideanSpace ℝ ι, iteratedFDeriv ℝ 3 (⇑L) x = 0 := fun x ↦ by
    ext m; simp [iteratedFDeriv_succ_apply_left, hL2]
  refine ⟨hf.nonneg, hf.contDiff.sub hcd_L, hconv, fun x u ↦ ?_⟩
  have hdiff : Differentiable ℝ f := hf.contDiff.differentiable (by norm_num)
  have h3 : iteratedFDeriv ℝ 3 (fun z ↦ f z - ⟪v, z⟫_ℝ) x = iteratedFDeriv ℝ 3 f x := by
    rw [hfun, iteratedFDeriv_sub hf.contDiff hcd_L]
    simp only [Pi.sub_apply, hL3 x, sub_zero]
  rw [h3, hessianMat_sub_inner hdiff v x]
  exact hf.bound x u

/-- Nesterov's unconditional gradient-difference functional lower bound at `y` where
`(hessianMat f y).PosDef`:
`f x + ⟪∇f x, y - x⟫_ℝ + Msc⁻² ω(Msc ‖∇f y - ∇f x‖_y^*) ≤ f y`. -/
theorem IsSelfConcordant.add_inner_add_nesterovOmega_le_of_posDef
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x y : EuclideanSpace ℝ ι} (hy : (hessianMat f y).PosDef) (hM : 0 < Msc) :
    f x + ⟪gradient f x, y - x⟫_ℝ + (1 / Msc ^ 2) *
      Conic.nesterovOmega (Msc * hessianDualNorm f y (gradient f y - gradient f x)) ≤ f y := by
  let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ f z - ⟪gradient f x, z⟫_ℝ
  have hg : IsSelfConcordant g Msc := hf.sub_inner (gradient f x)
  have hdiff_f : Differentiable ℝ f := hf.contDiff.differentiable (by norm_num)
  have hdiff_g : Differentiable ℝ g := hg.contDiff.differentiable (by norm_num)
  have hgrad_x : gradient g x = 0 := by
    dsimp only [g]; rw [gradient_sub_inner hdiff_f, sub_self]
  have hmin : IsMinOn g Set.univ x :=
    isMinOn_univ_of_convexOn_of_gradient_eq_zero hg.convexOn hdiff_g hgrad_x
  have hHy : (hessianMat g y).PosDef := by
    dsimp only [g]; rwa [hessianMat_sub_inner hdiff_f]
  have hdamped := hg.dampedNewtonStep_le_of_posDef hHy hM
  have hle_step : g x ≤ g (dampedNewtonStep g (Msc * newtonDecrement g y) y) :=
    hmin (Set.mem_univ _)
  have hlam : newtonDecrement g y = hessianDualNorm f y (gradient f y - gradient f x) := by
    rw [newtonDecrement_def, hessianDualNorm_def, hessianDualNorm_def,
      hessianMat_sub_inner hdiff_f, gradient_sub_inner hdiff_f]
  have hdiff_val : g y - g x = f y - f x - ⟪gradient f x, y - x⟫_ℝ := by
    dsimp only [g]; rw [inner_sub_right]; ring
  rw [hlam] at hdamped hle_step
  linarith [hle_step, hdamped, hdiff_val]

/-- Nesterov's unconditional gradient-difference functional lower bound under global strict
convexity: `f x + ⟪∇f x, y - x⟫_ℝ + Msc⁻² ω(Msc ‖∇f y - ∇f x‖_y^*) ≤ f y`. -/
theorem IsSelfConcordant.add_inner_add_nesterovOmega_le
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc) (x y : EuclideanSpace ℝ ι) :
    f x + ⟪gradient f x, y - x⟫_ℝ + (1 / Msc ^ 2) *
      Conic.nesterovOmega (Msc * hessianDualNorm f y (gradient f y - gradient f x)) ≤ f y :=
  hf.add_inner_add_nesterovOmega_le_of_posDef (hf.posDef_hessianMat hstrict y) hM

/-- Nesterov's Dikin-dual gradient-difference functional upper bound at `y` where
`(hessianMat f y).PosDef`: when `Msc ‖∇f y - ∇f x‖_y^* < 1`,
`f y ≤ f x + ⟪∇f x, y - x⟫_ℝ + Msc⁻² ω_*(Msc ‖∇f y - ∇f x‖_y^*)`. -/
theorem IsSelfConcordant.le_add_inner_add_nesterovOmegaStar_of_posDef
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x y : EuclideanSpace ℝ ι} (hy : (hessianMat f y).PosDef) (hM : 0 < Msc)
    (hr : Msc * hessianDualNorm f y (gradient f y - gradient f x) < 1) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / Msc ^ 2) *
      Conic.nesterovOmegaStar (Msc * hessianDualNorm f y (gradient f y - gradient f x)) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · set d : EuclideanSpace ℝ ι := x - y
    have hd : d ≠ 0 := sub_ne_zero.mpr hxy
    have hs_pos : 0 < hessianLocalNorm f y d := (hessianLocalNorm_pos_iff hy d).mpr hd
    have hM2_pos : 0 < Msc ^ 2 := sq_pos_of_pos hM
    let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ f z - ⟪gradient f x, z⟫_ℝ
    have hg : IsSelfConcordant g Msc := hf.sub_inner (gradient f x)
    have hdiff_f : Differentiable ℝ f := hf.contDiff.differentiable (by norm_num)
    have hgrad_g : gradient g y = gradient f y - gradient f x := gradient_sub_inner hdiff_f _ y
    have hHy : hessianMat g y = hessianMat f y := hessianMat_sub_inner hdiff_f _ y
    let φ : ℝ → ℝ := fun t ↦ Msc ^ 2 * g (y + t • d)
    obtain ⟨hd1, hd2⟩ := line_rescaled_derivs_sub hg.contDiff (Msc ^ 2) y d
    set s : ℝ := Msc * hessianLocalNorm f y d
    set r : ℝ := Msc * hessianDualNorm f y (gradient f y - gradient f x)
    have hs0 : 0 ≤ s := mul_nonneg hM.le hs_pos.le
    have hr0 : 0 ≤ r := mul_nonneg hM.le (hessianDualNorm_nonneg f y _)
    have hφ''0 : deriv (deriv φ) 0 = s ^ 2 := by
      rw [hd2, hHy, ← sq_hessianLocalNorm_of_posSemidef hy.posSemidef d]
      dsimp only [s]; ring
    have hφ''0_pos : 0 < deriv (deriv φ) 0 := by rw [hφ''0]; exact sq_pos_of_pos (mul_pos hM hs_pos)
    have hsqrt : Real.sqrt (deriv (deriv φ) 0) = s := by rw [hφ''0, Real.sqrt_sq hs0]
    have hlow := (hg.isSelfConcordant1DOn_line y d).lower_bound_on_Icc (Set.subset_univ _)
      hφ''0_pos (Set.right_mem_Icc.mpr zero_le_one)
    rw [one_mul, one_mul, hsqrt, hd1, hgrad_g] at hlow
    have hcs := abs_inner_le_hessianDualNorm_mul_hessianLocalNorm hy
      (gradient f y - gradient f x) d
    have hderiv_ge : -(r * s) ≤ Msc ^ 2 * ⟪gradient f y - gradient f x, d⟫_ℝ := by
      have habs := (abs_le.mp hcs).1
      have hmul := mul_le_mul_of_nonneg_left habs hM2_pos.le
      have hprod : Msc ^ 2 * (hessianDualNorm f y (gradient f y - gradient f x) *
          hessianLocalNorm f y d) = r * s := by
        dsimp only [r, s]; ring
      linarith
    have hconj := Conic.neg_mul_add_nesterovOmega_ge_neg_nesterovOmegaStar hr0 hr hs0
    have hφ0 : Msc ^ 2 * g (y + (0 : ℝ) • d) = Msc ^ 2 * g y := by simp
    have hφ1 : Msc ^ 2 * g (y + (1 : ℝ) • d) = Msc ^ 2 * g x := by simp [d]
    rw [hφ0, hφ1] at hlow
    have hdiff_val : g y - g x = f y - f x - ⟪gradient f x, y - x⟫_ℝ := by
      dsimp only [g]; rw [inner_sub_right]; ring
    have hM2_ineq : Msc ^ 2 * (g y - g x) ≤ Conic.nesterovOmegaStar r := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hM2_ineq (one_div_pos.mpr hM2_pos).le
    rw [← mul_assoc, one_div_mul_cancel hM2_pos.ne', one_mul, hdiff_val] at hdiv
    linarith

/-- Nesterov's Dikin-dual gradient-difference functional upper bound under global strict convexity:
when `Msc ‖∇f y - ∇f x‖_y^* < 1`,
`f y ≤ f x + ⟪∇f x, y - x⟫_ℝ + Msc⁻² ω_*(Msc ‖∇f y - ∇f x‖_y^*)`. -/
theorem IsSelfConcordant.le_add_inner_add_nesterovOmegaStar
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc) {x y : EuclideanSpace ℝ ι}
    (hr : Msc * hessianDualNorm f y (gradient f y - gradient f x) < 1) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / Msc ^ 2) *
      Conic.nesterovOmegaStar (Msc * hessianDualNorm f y (gradient f y - gradient f x)) :=
  hf.le_add_inner_add_nesterovOmegaStar_of_posDef (hf.posDef_hessianMat hstrict y) hM hr

/-- Lower suboptimality gap bound at a stationary point `∇f xStar = 0` where
`(hessianMat f x).PosDef`: `Msc⁻² ω(Msc λ(x)) ≤ f x - f xStar`. -/
theorem IsSelfConcordant.nesterovOmega_le_sub_of_gradient_eq_zero_of_posDef
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x xStar : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef) (hM : 0 < Msc)
    (hxStar : gradient f xStar = 0) :
    (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * newtonDecrement f x) ≤ f x - f xStar := by
  have h := hf.add_inner_add_nesterovOmega_le_of_posDef (x := xStar) (y := x) hx hM
  rw [hxStar, sub_zero, inner_zero_left, add_zero, ← newtonDecrement_def] at h
  linarith

/-- Lower suboptimality gap bound at a global minimizer where `(hessianMat f x).PosDef`:
`Msc⁻² ω(Msc λ(x)) ≤ f x - f xStar`. -/
theorem IsSelfConcordant.nesterovOmega_le_sub_of_isMinOn_of_posDef
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x xStar : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef) (hM : 0 < Msc)
    (hxStar : IsMinOn f Set.univ xStar) :
    (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * newtonDecrement f x) ≤ f x - f xStar := by
  have hgrad0 : gradient f xStar = 0 := by
    have hf0 : fderiv ℝ f xStar = 0 :=
      IsLocalMin.fderiv_eq_zero (hxStar.isLocalMin Filter.univ_mem)
    simp [gradient, hf0]
  exact hf.nesterovOmega_le_sub_of_gradient_eq_zero_of_posDef hx hM hgrad0

/-- Lower suboptimality gap bound at a global minimizer under global strict convexity:
`Msc⁻² ω(Msc λ(x)) ≤ f x - f xStar`. -/
theorem IsSelfConcordant.nesterovOmega_le_sub_of_isMinOn
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {xStar : EuclideanSpace ℝ ι} (hxStar : IsMinOn f Set.univ xStar)
    (x : EuclideanSpace ℝ ι) :
    (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * newtonDecrement f x) ≤ f x - f xStar :=
  hf.nesterovOmega_le_sub_of_isMinOn_of_posDef (hf.posDef_hessianMat hstrict x) hM hxStar

/-- Upper suboptimality gap bound at a stationary point `∇f xStar = 0` where
`(hessianMat f x).PosDef` and `Msc λ(x) < 1`: `f x - f xStar ≤ Msc⁻² ω_*(Msc λ(x))`. -/
theorem IsSelfConcordant.sub_le_nesterovOmegaStar_of_gradient_eq_zero_of_posDef
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x xStar : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef) (hM : 0 < Msc)
    (hxStar : gradient f xStar = 0) (hlam : Msc * newtonDecrement f x < 1) :
    f x - f xStar ≤ (1 / Msc ^ 2) * Conic.nesterovOmegaStar (Msc * newtonDecrement f x) := by
  have hlam' : Msc * hessianDualNorm f x (gradient f x - gradient f xStar) < 1 := by
    simpa [hxStar, newtonDecrement_def] using hlam
  have h := hf.le_add_inner_add_nesterovOmegaStar_of_posDef (x := xStar) (y := x) hx hM hlam'
  rw [hxStar, sub_zero, inner_zero_left, add_zero, ← newtonDecrement_def] at h
  linarith

/-- Upper suboptimality gap bound at a global minimizer where `(hessianMat f x).PosDef` and
`Msc λ(x) < 1`: `f x - f xStar ≤ Msc⁻² ω_*(Msc λ(x))`. -/
theorem IsSelfConcordant.sub_le_nesterovOmegaStar_of_isMinOn_of_posDef
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x xStar : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef) (hM : 0 < Msc)
    (hxStar : IsMinOn f Set.univ xStar) (hlam : Msc * newtonDecrement f x < 1) :
    f x - f xStar ≤ (1 / Msc ^ 2) * Conic.nesterovOmegaStar (Msc * newtonDecrement f x) := by
  have hgrad0 : gradient f xStar = 0 := by
    have hf0 : fderiv ℝ f xStar = 0 :=
      IsLocalMin.fderiv_eq_zero (hxStar.isLocalMin Filter.univ_mem)
    simp [gradient, hf0]
  exact hf.sub_le_nesterovOmegaStar_of_gradient_eq_zero_of_posDef hx hM hgrad0 hlam

/-- Upper suboptimality gap bound at a global minimizer under global strict convexity when
`Msc λ(x) < 1`: `f x - f xStar ≤ Msc⁻² ω_*(Msc λ(x))`. -/
theorem IsSelfConcordant.sub_le_nesterovOmegaStar_of_isMinOn
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {xStar : EuclideanSpace ℝ ι} (hxStar : IsMinOn f Set.univ xStar)
    {x : EuclideanSpace ℝ ι} (hlam : Msc * newtonDecrement f x < 1) :
    f x - f xStar ≤ (1 / Msc ^ 2) * Conic.nesterovOmegaStar (Msc * newtonDecrement f x) :=
  hf.sub_le_nesterovOmegaStar_of_isMinOn_of_posDef (hf.posDef_hessianMat hstrict x) hM
    hxStar hlam

/-- Quadratic suboptimality gap `f x - f xStar ≤ λ(x)²` at a stationary point when
`Msc λ(x) ≤ 17 / 25` (`0.68`). -/
theorem IsSelfConcordant.sub_le_sq_newtonDecrement_of_gradient_eq_zero_of_posDef
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x xStar : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef) (hM : 0 < Msc)
    (hxStar : gradient f xStar = 0) (hlam : Msc * newtonDecrement f x ≤ 17 / 25) :
    f x - f xStar ≤ newtonDecrement f x ^ 2 := by
  have hlt : Msc * newtonDecrement f x < 1 := hlam.trans_lt (by norm_num)
  have hup := hf.sub_le_nesterovOmegaStar_of_gradient_eq_zero_of_posDef hx hM hxStar hlt
  have hω := Conic.nesterovOmegaStar_le_sq
    (mul_nonneg hM.le (newtonDecrement_nonneg f x)) hlam
  have hmul := mul_le_mul_of_nonneg_left hω (one_div_pos.mpr (sq_pos_of_pos hM)).le
  have hid : (1 / Msc ^ 2) * (Msc * newtonDecrement f x) ^ 2 = newtonDecrement f x ^ 2 := by
    field_simp [hM.ne']
  exact hup.trans (hmul.trans_eq hid)

/-- Quadratic suboptimality gap `f x - f xStar ≤ λ(x)²` at a global minimizer where
`(hessianMat f x).PosDef` and `Msc λ(x) ≤ 17 / 25` (`0.68`). -/
theorem IsSelfConcordant.sub_le_sq_newtonDecrement_of_isMinOn_of_posDef
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    {x xStar : EuclideanSpace ℝ ι} (hx : (hessianMat f x).PosDef) (hM : 0 < Msc)
    (hxStar : IsMinOn f Set.univ xStar) (hlam : Msc * newtonDecrement f x ≤ 17 / 25) :
    f x - f xStar ≤ newtonDecrement f x ^ 2 := by
  have hgrad0 : gradient f xStar = 0 := by
    have hf0 : fderiv ℝ f xStar = 0 :=
      IsLocalMin.fderiv_eq_zero (hxStar.isLocalMin Filter.univ_mem)
    simp [gradient, hf0]
  exact hf.sub_le_sq_newtonDecrement_of_gradient_eq_zero_of_posDef hx hM hgrad0 hlam

/-- Quadratic suboptimality gap `f x - f xStar ≤ λ(x)²` at a global minimizer under global strict
convexity when `Msc λ(x) ≤ 17 / 25` (`0.68`). -/
theorem IsSelfConcordant.sub_le_sq_newtonDecrement_of_isMinOn
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hM : 0 < Msc)
    {xStar : EuclideanSpace ℝ ι} (hxStar : IsMinOn f Set.univ xStar)
    {x : EuclideanSpace ℝ ι} (hlam : Msc * newtonDecrement f x ≤ 17 / 25) :
    f x - f xStar ≤ newtonDecrement f x ^ 2 :=
  hf.sub_le_sq_newtonDecrement_of_isMinOn_of_posDef (hf.posDef_hessianMat hstrict x) hM
    hxStar hlam

end Suboptimality

end Optimization
