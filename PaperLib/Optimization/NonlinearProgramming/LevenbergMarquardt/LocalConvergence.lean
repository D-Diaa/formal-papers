module

public import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.HilbertStep
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fan–Yuan Local Quadratic Convergence of the Levenberg–Marquardt Method

Reusable formalization of the Fan–Yuan (2005) local Q-quadratic convergence theorem for
Levenberg–Marquardt methods with adaptive damping `λ_k = ‖r(z_k)‖ ^ η` (`η ∈ [1, 2]`) and Armijo
backtracking line search, together with $C^2$ and nonsingular-Jacobian corollaries and concrete
rank-deficient and sharpness witnesses. Builds on the Hilbert-space LM step, local error bound,
Armijo backtracking, and spectral lower bound on `Z` established in
`PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.HilbertStep`.

## Main declarations

- **Fan–Yuan local Q-quadratic convergence**:
  `PaperLib.Optimization.fanYuan_step_estimates`,
  `PaperLib.Optimization.fanYuan_quadratic_convergence_armijo`,
  `PaperLib.Optimization.exists_isLMIterateSeq_of_fanYuan`,
  `PaperLib.Optimization.fanYuan_quadratic_convergence_armijo_of_contDiffAt`,
  `PaperLib.Optimization.fanYuan_quadratic_convergence_of_injective_fderiv`.
- **Concrete residuals & sharpness**: `PaperLib.Optimization.rankDeficientResidual`,
  `PaperLib.Optimization.sqResidual`, `PaperLib.Optimization.not_localErrorBound_sqResidual`,
  `PaperLib.Optimization.isLMIterateSeq_sqResidual_linear`.

## References

- J.-Y. Fan and Y.-X. Yuan, *On the quadratic convergence of the Levenberg–Marquardt method
  without nonsingularity assumption*, Computing 74 (2005), 23–39, `doi:10.1007/s00607-004-0083-1`.
- N. Yamashita and M. Fukushima, *On the rate of convergence of the Levenberg–Marquardt method*,
  Computing Supplementa 15, Springer (2001), 239–249, `doi:10.1007/978-3-7091-6217-0_18`.
- C. Kanzow, N. Yamashita, and M. Fukushima, *Levenberg–Marquardt methods with strong local
  convergence properties for solving nonlinear equations with convex constraints*,
  J. Comput. Appl. Math. 172 (2004), 375–397, `doi:10.1016/j.cam.2004.02.013`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed.,
  Springer (2006), `doi:10.1007/978-0-387-40065-5`.
- Å. Björck, *Numerical Methods for Least Squares Problems*,
  SIAM (1996), `doi:10.1137/1.9781611971484`.
- H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*,
  Springer (1996), `doi:10.1007/978-94-009-1740-8`.
-/

public section

open Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 4. Fan–Yuan (2005) Local Quadratic Convergence with Armijo Line Search -/

section FanYuan

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma rpow_bounds_of_Icc_one_two {x η : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hη1 : 1 ≤ η) (hη2 : η ≤ 2) : x ^ (2 : ℕ) ≤ x ^ η ∧ x ^ η ≤ x := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · have hη0 : η ≠ 0 := by linarith
    simp [Real.zero_rpow hη0]
  · constructor
    · calc
        x ^ (2 : ℕ) = x ^ (2 : ℝ) := (Real.rpow_natCast x 2).symm
        _ ≤ x ^ η := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hη2
    · calc
        x ^ η ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hη1
        _ = x := Real.rpow_one x

private lemma norm_J_sq_eigenbasis {J : E →L[ℝ] F}
    (hT : (J.adjoint.comp J).toLinearMap.IsSymmetric) (x : E) :
    let b := hT.eigenvectorBasis rfl
    ‖J x‖ ^ 2 = ∑ i, hT.eigenvalues rfl i * (b.repr x i) ^ 2 := by
  intro b
  let T := (J.adjoint.comp J).toLinearMap
  have h1 : ‖J x‖ ^ 2 = ⟪x, T x⟫ := by
    change ‖J x‖ ^ 2 = ⟪x, J.adjoint (J x)⟫
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [h1, ← b.repr.inner_map_map x (T x), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_eq_re_inner, RCLike.re_to_real]
  have heig : b.repr (T x) i = hT.eigenvalues rfl i * b.repr x i :=
    hT.eigenvectorBasis_apply_self_apply rfl x i
  change b.repr (T x) i * b.repr x i = hT.eigenvalues rfl i * (b.repr x i) ^ 2
  rw [heig]
  ring

private lemma norm_T_sq_eigenbasis {J : E →L[ℝ] F}
    (hT : (J.adjoint.comp J).toLinearMap.IsSymmetric) (x : E) :
    let b := hT.eigenvectorBasis rfl
    ‖(J.adjoint.comp J) x‖ ^ 2 = ∑ i, (hT.eigenvalues rfl i) ^ 2 * (b.repr x i) ^ 2 := by
  intro b
  rw [← b.repr.norm_map ((J.adjoint.comp J) x), EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heig : b.repr ((J.adjoint.comp J) x) i =
      hT.eigenvalues rfl i * b.repr x i :=
    hT.eigenvectorBasis_apply_self_apply rfl x i
  rw [heig]
  ring

private lemma eigenvalues_nonneg_of_gram {J : E →L[ℝ] F}
    (hT : (J.adjoint.comp J).toLinearMap.IsSymmetric) (i : Fin (Module.finrank ℝ E)) :
    0 ≤ hT.eigenvalues rfl i := by
  let b := hT.eigenvectorBasis rfl
  have h1 : ‖J (b i)‖ ^ 2 = ⟪b i, (J.adjoint.comp J).toLinearMap (b i)⟫ := by
    change ‖J (b i)‖ ^ 2 = ⟪b i, J.adjoint (J (b i))⟫
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have heig := hT.apply_eigenvectorBasis rfl i
  change (J.adjoint.comp J).toLinearMap (b i) = (hT.eigenvalues rfl i) • b i at heig
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one] at h1
  linarith [sq_nonneg ‖J (b i)‖]

omit [FiniteDimensional ℝ F] in
private lemma norm_starProjection_le_local {U : Submodule ℝ F} [U.HasOrthogonalProjection]
    (y : F) : ‖U.starProjection y‖ ≤ ‖y‖ := by
  have hpy := U.norm_sq_eq_add_norm_sq_starProjection y
  have hsq : ‖U.starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith [sq_nonneg ‖Uᗮ.starProjection y‖]
  nlinarith [norm_nonneg (U.starProjection y), norm_nonneg y, hsq]

private lemma gram_isSymmetric (J : E →L[ℝ] F) :
    (J.adjoint.comp J).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪J.adjoint (J u), v⟫ = ⟪u, J.adjoint (J v)⟫
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

private lemma fanYuan_primal_step_bound {r : E → F} {zBar z zp : E} {δ₀ L c η : ℝ}
    (hdiff : ∀ x ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r x)
    (hlip : ∀ y ∈ Metric.ball zBar δ₀, ∀ x ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r y - fderiv ℝ r x‖ ≤ L * ‖y - x‖)
    (hc : 0 < c) (hη : η ∈ Set.Icc (1 : ℝ) 2)
    (hz_ball : z ∈ Metric.ball zBar δ₀) (hzp_ball : zp ∈ Metric.ball zBar δ₀)
    (hzpZ : r zp = 0) (hrz_ne : r z ≠ 0) (hrz_lb : c * ‖zp - z‖ ≤ ‖r z‖)
    (hrz_le_one : ‖r z‖ ≤ 1) :
    let L₁ : ℝ := max L 1
    let Cd : ℝ := √(1 + 9 * L₁ ^ 2 / (4 * c ^ 2))
    let d := lmHilbertStep (fderiv ℝ r z) (r z) (‖r z‖ ^ η)
    ‖d‖ ^ 2 ≤ Cd ^ 2 * ‖zp - z‖ ^ 2 ∧ ‖d‖ ≤ Cd * ‖zp - z‖ := by
  intro L₁ Cd d
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hCd_pos : 0 < Cd := Real.sqrt_pos.mpr (by positivity)
  have hlip₁ : ∀ u ∈ Metric.ball zBar δ₀, ∀ v ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r u - fderiv ℝ r v‖ ≤ L₁ * ‖u - v‖ := fun u hu v hv ↦
    (hlip u hu v hv).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _))
  let J := fderiv ℝ r z
  let Jp := fderiv ℝ r zp
  let u : E := zp - z
  have hu_pos : 0 < ‖u‖ := by
    by_contra h0
    have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    exact hrz_ne ((sub_eq_zero.mp hu0) ▸ hzpZ)
  let lam : ℝ := ‖r z‖ ^ η
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (norm_pos_iff.mpr hrz_ne) η
  have hlam_lb : c ^ 2 * ‖u‖ ^ 2 ≤ lam := by
    have hrpow := rpow_bounds_of_Icc_one_two (norm_nonneg (r z)) hrz_le_one hη.1 hη.2
    calc
      c ^ 2 * ‖u‖ ^ 2 = (c * ‖u‖) ^ 2 := by ring
      _ ≤ ‖r z‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) hrz_lb 2
      _ ≤ lam := hrpow.1
  have hTp_symm : (Jp.adjoint.comp Jp).toLinearMap.IsSymmetric := gram_isSymmetric Jp
  let b := hTp_symm.eigenvectorBasis rfl
  let p : E := b.repr.symm (WithLp.toLp 2 fun i ↦
    if 0 < hTp_symm.eigenvalues rfl i then b.repr u i else 0)
  let q : E := b.repr.symm (WithLp.toLp 2 fun i ↦
    if 0 < hTp_symm.eigenvalues rfl i then 0 else b.repr u i)
  have hpq_add : p + q = u := by
    apply b.repr.injective
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
  have hp_le_u : ‖p‖ ≤ ‖u‖ := by
    rw [← b.repr.norm_map p, ← b.repr.norm_map u]
    have hsq : ‖b.repr p‖ ^ 2 ≤ ‖b.repr u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [p, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
      split_ifs <;> simp [sq_nonneg]
    nlinarith [norm_nonneg (b.repr p), norm_nonneg (b.repr u)]
  have hJp_q : Jp q = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_J_sq_eigenbasis hTp_symm q]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [q]
    change hTp_symm.eigenvalues rfl i * (b.repr (b.repr.symm (WithLp.toLp 2 _)) i) ^ 2 = 0
    rw [LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
    split_ifs with hpos
    · simp
    · have h0 : hTp_symm.eigenvalues rfl i = 0 :=
        le_antisymm (not_lt.mp hpos) (eigenvalues_nonneg_of_gram hTp_symm i)
      rw [h0, zero_mul]
  have hq_le_u : ‖q‖ ≤ ‖u‖ := by
    rw [← b.repr.norm_map q, ← b.repr.norm_map u]
    have hsq : ‖b.repr q‖ ^ 2 ≤ ‖b.repr u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [q, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
      split_ifs <;> simp [sq_nonneg]
    nlinarith [norm_nonneg (b.repr q), norm_nonneg (b.repr u)]
  have hrz_Jp_eq : ‖r z + J p‖ ≤ (3 * L₁ / 2) * ‖u‖ ^ 2 := by
    have hrem := norm_sub_fderiv_le_of_fderiv_lipschitzOn (convex_ball zBar δ₀) hz_ball hzp_ball
      hdiff hlip₁
    rw [hzpZ, zero_sub] at hrem
    have hJJp : ‖(J - Jp) q‖ ≤ L₁ * ‖u‖ ^ 2 := by
      calc
        ‖(J - Jp) q‖ ≤ ‖J - Jp‖ * ‖q‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L₁ * ‖z - zp‖) * ‖q‖ :=
          mul_le_mul (hlip₁ z hz_ball zp hzp_ball) le_rfl (norm_nonneg _) (by positivity)
        _ ≤ L₁ * ‖u‖ * ‖u‖ := by rw [norm_sub_rev z zp]; gcongr
        _ = L₁ * ‖u‖ ^ 2 := by ring
    have hsplit : r z + J p = -(-r z - J (zp - z)) - (J - Jp) q := by
      have hu_eq : zp - z = p + q := hpq_add.symm
      change r z + J p = -(-r z - J u) - (J q - Jp q)
      rw [show u = p + q from hu_eq, map_add, hJp_q, sub_zero]
      abel
    rw [hsplit]
    have hnorm_sub := norm_sub_le (-(-r z - J (zp - z))) ((J - Jp) q)
    rw [norm_neg] at hnorm_sub
    linarith
  have hopt : ‖r z + J d‖ ^ 2 + lam * ‖d‖ ^ 2 ≤
      ((3 * L₁ / 2) * ‖u‖ ^ 2) ^ 2 + lam * ‖u‖ ^ 2 := by
    have hle := lmHilbertQuadModel_lmHilbertStep_le J (r z) hlam_pos p
    change lmHilbertQuadModel J (r z) lam d ≤ lmHilbertQuadModel J (r z) lam p at hle
    rw [lmHilbertQuadModel_def, lmHilbertQuadModel_def] at hle
    have h1 : ‖r z + J p‖ ^ 2 ≤ ((3 * L₁ / 2) * ‖u‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hrz_Jp_eq 2
    have h2 : lam * ‖p‖ ^ 2 ≤ lam * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp_le_u 2) hlam_pos.le
    linarith
  have hd_sq : ‖d‖ ^ 2 ≤ Cd ^ 2 * ‖u‖ ^ 2 := by
    have hlam_d : lam * ‖d‖ ^ 2 ≤ ((3 * L₁ / 2) * ‖u‖ ^ 2) ^ 2 + lam * ‖u‖ ^ 2 := by
      linarith [sq_nonneg ‖r z + J d‖]
    have hdiv : ‖d‖ ^ 2 ≤ ((3 * L₁ / 2) * ‖u‖ ^ 2) ^ 2 / lam + ‖u‖ ^ 2 := by
      rw [← mul_le_mul_iff_of_pos_left hlam_pos]
      calc
        lam * ‖d‖ ^ 2 ≤ ((3 * L₁ / 2) * ‖u‖ ^ 2) ^ 2 + lam * ‖u‖ ^ 2 := hlam_d
        _ = lam * (((3 * L₁ / 2) * ‖u‖ ^ 2) ^ 2 / lam + ‖u‖ ^ 2) := by
          field_simp [hlam_pos.ne']
    have hterm1 : ((3 * L₁ / 2) * ‖u‖ ^ 2) ^ 2 / lam ≤ (9 * L₁ ^ 2 / (4 * c ^ 2)) * ‖u‖ ^ 2 := by
      have hc2u2 : 0 < c ^ 2 * ‖u‖ ^ 2 := mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hu_pos)
      exact (div_le_div_of_nonneg_left (sq_nonneg ((3 * L₁ / 2) * ‖u‖ ^ 2)) hc2u2 hlam_lb).trans_eq
        (by field_simp [hc.ne', hu_pos.ne']; ring)
    have hCd_sq : Cd ^ 2 = 1 + 9 * L₁ ^ 2 / (4 * c ^ 2) := Real.sq_sqrt (by positivity)
    rw [hCd_sq]; linarith
  refine ⟨hd_sq, ?_⟩
  have hsq : ‖d‖ ^ 2 ≤ (Cd * ‖u‖) ^ 2 := by rw [mul_pow]; exact hd_sq
  nlinarith [norm_nonneg d, mul_nonneg hCd_pos.le (norm_nonneg u), hsq]

private lemma fanYuan_linearized_res_bound {r : E → F} {zBar z zp : E} {δ₀ L c η : ℝ}
    (hzBar : r zBar = 0)
    (hdiff : ∀ x ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r x)
    (hlip : ∀ y ∈ Metric.ball zBar δ₀, ∀ x ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r y - fderiv ℝ r x‖ ≤ L * ‖y - x‖)
    (hc : 0 < c)
    (herr : ∀ x ∈ Metric.ball zBar δ₀, c * Metric.infDist x {w | r w = 0} ≤ ‖r x‖)
    (hz_ball : z ∈ Metric.ball zBar δ₀) (hzp_ball : zp ∈ Metric.ball zBar (δ₀ / 2))
    (hzp_ball0 : zp ∈ Metric.ball zBar δ₀) (hzpZ : r zp = 0) (hrz_ne : r z ≠ 0)
    (hL₁_u : max L 1 * ‖zp - z‖ ≤ c / 2) (hlam_ub : ‖r z‖ ^ η ≤
      (‖fderiv ℝ r zBar‖ + max L 1 * δ₀ + 1) * ‖zp - z‖)
    (hd_bd : ‖lmHilbertStep (fderiv ℝ r z) (r z) (‖r z‖ ^ η)‖ ≤
      √(1 + 9 * (max L 1) ^ 2 / (4 * c ^ 2)) * ‖zp - z‖) :
    let L₁ : ℝ := max L 1
    let MJ : ℝ := ‖fderiv ℝ r zBar‖ + L₁ * δ₀ + 1
    let Cd : ℝ := √(1 + 9 * L₁ ^ 2 / (4 * c ^ 2))
    let Clin : ℝ := 2 * MJ * Cd / c + L₁ * (1 + 2 * Cd)
    let d := lmHilbertStep (fderiv ℝ r z) (r z) (‖r z‖ ^ η)
    ‖r z + fderiv ℝ r z d‖ ≤ Clin * ‖zp - z‖ ^ 2 := by
  intro L₁ MJ Cd Clin d
  have hMJ_pos : 0 < MJ := by
    have hδ₀_pos : 0 < δ₀ := by
      have h1 : dist z zBar < δ₀ := Metric.mem_ball.mp hz_ball
      linarith [dist_nonneg (x := z) (y := zBar)]
    positivity
  have hlip₁ : ∀ u ∈ Metric.ball zBar δ₀, ∀ v ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r u - fderiv ℝ r v‖ ≤ L₁ * ‖u - v‖ := fun u hu v hv ↦
    (hlip u hu v hv).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _))
  let J := fderiv ℝ r z
  let Jp := fderiv ℝ r zp
  let u : E := zp - z
  let lam : ℝ := ‖r z‖ ^ η
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (norm_pos_iff.mpr hrz_ne) η
  have hTp_symm : (Jp.adjoint.comp Jp).toLinearMap.IsSymmetric := gram_isSymmetric Jp
  let b := hTp_symm.eigenvectorBasis rfl
  let vTot : F := r z + J d
  let R : Submodule ℝ F := LinearMap.range Jp.toLinearMap
  have hR_proj : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
  let v₁ : F := R.starProjection vTot
  let v₂ : F := Rᗮ.starProjection vTot
  have hv_split : v₁ + v₂ = vTot := R.starProjection_add_starProjection_orthogonal vTot
  have hv₂_ker : Jp.adjoint v₂ = 0 := by
    change v₂ ∈ Jp.adjoint.ker
    rw [← ContinuousLinearMap.orthogonal_range]
    exact Rᗮ.starProjection_apply_mem vTot
  have hv₁_lb : c * ‖v₁‖ ≤ ‖Jp.adjoint v₁‖ := by
    rcases R.starProjection_apply_mem vTot with ⟨ξ₀, hξ₀⟩
    let ξ : E := b.repr.symm (WithLp.toLp 2 fun i ↦
      if 0 < hTp_symm.eigenvalues rfl i then b.repr ξ₀ i else 0)
    have hJ_ξ_sub : Jp (ξ₀ - ξ) = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_J_sq_eigenbasis hTp_symm (ξ₀ - ξ)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hcoord : b.repr (ξ₀ - ξ) i = b.repr ξ₀ i -
          (if 0 < hTp_symm.eigenvalues rfl i then b.repr ξ₀ i else 0) := by
        rw [map_sub, PiLp.sub_apply]
        simp only [ξ, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
      change hTp_symm.eigenvalues rfl i * (b.repr (ξ₀ - ξ) i) ^ 2 = 0
      rw [hcoord]
      split_ifs with hpos
      · simp
      · have h0 : hTp_symm.eigenvalues rfl i = 0 :=
          le_antisymm (not_lt.mp hpos) (eigenvalues_nonneg_of_gram hTp_symm i)
        rw [h0, zero_mul]
    have hJ_ξ : Jp ξ = v₁ := by
      have heq : ξ = ξ₀ - (ξ₀ - ξ) := (sub_sub_cancel ξ₀ ξ).symm
      rw [heq, map_sub, hJ_ξ_sub, sub_zero]; exact hξ₀
    have hsq_bound : c ^ 2 * ‖v₁‖ ^ 2 ≤ ‖Jp.adjoint v₁‖ ^ 2 := by
      have hTp_ξ : (Jp.adjoint.comp Jp) ξ = Jp.adjoint (Jp ξ) := rfl
      rw [← hJ_ξ, norm_J_sq_eigenbasis hTp_symm ξ, ← hTp_ξ, norm_T_sq_eigenbasis hTp_symm ξ,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : b.repr ξ i = if 0 < hTp_symm.eigenvalues rfl i then b.repr ξ₀ i else 0 := by
        simp only [ξ, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
      change c ^ 2 * (hTp_symm.eigenvalues rfl i * (b.repr ξ i) ^ 2) ≤
        (hTp_symm.eigenvalues rfl i) ^ 2 * (b.repr ξ i) ^ 2
      rw [hcoord]
      split_ifs with hpos
      · have heig_lb : c ^ 2 ≤ hTp_symm.eigenvalues rfl i :=
          eigenvectorBasis_eigenvalue_ge_sq_of_localErrorBound hzBar hdiff hlip hc herr
            hzpZ hzp_ball hTp_symm hpos.ne'
        have hterm : c ^ 2 * hTp_symm.eigenvalues rfl i ≤ (hTp_symm.eigenvalues rfl i) ^ 2 := by
          nlinarith [hpos.le]
        calc
          c ^ 2 * (hTp_symm.eigenvalues rfl i * (b.repr ξ₀ i) ^ 2)
              = (c ^ 2 * hTp_symm.eigenvalues rfl i) * (b.repr ξ₀ i) ^ 2 := by ring
          _ ≤ (hTp_symm.eigenvalues rfl i) ^ 2 * (b.repr ξ₀ i) ^ 2 :=
            mul_le_mul_of_nonneg_right hterm (sq_nonneg _)
      · simp
    have hsq' : (c * ‖v₁‖) ^ 2 ≤ ‖Jp.adjoint v₁‖ ^ 2 := by rw [mul_pow]; exact hsq_bound
    nlinarith [mul_nonneg hc.le (norm_nonneg v₁), norm_nonneg (Jp.adjoint v₁), hsq']
  have hv₂_ub : ‖v₂‖ ≤ (L₁ / 2 + L₁ * Cd) * ‖u‖ ^ 2 := by
    let w₀ : F := Jp (d - u)
    have hw₀_proj : Rᗮ.starProjection w₀ = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact ⟨d - u, rfl⟩
    have hv₂_eq : v₂ = Rᗮ.starProjection (vTot - w₀) := by
      dsimp [v₂]; rw [map_sub, hw₀_proj, sub_zero]
    have hvTot_sub : vTot - w₀ = (r z - r zp - Jp (z - zp)) + (J - Jp) d := by
      change (r z + J d) - Jp (d - u) = (r z - r zp - Jp (z - zp)) + (J d - Jp d)
      have hsub_zp : u = -(z - zp) := (neg_sub z zp).symm
      rw [hzpZ, sub_zero, hsub_zp, map_sub, map_neg]
      abel
    have hrem_zp := norm_sub_fderiv_le_of_fderiv_lipschitzOn (convex_ball zBar δ₀) hzp_ball0
      hz_ball hdiff hlip₁
    rw [norm_sub_rev z zp] at hrem_zp
    have hdiff_d : ‖(J - Jp) d‖ ≤ L₁ * Cd * ‖u‖ ^ 2 := by
      calc
        ‖(J - Jp) d‖ ≤ ‖J - Jp‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L₁ * ‖z - zp‖) * ‖d‖ :=
          mul_le_mul (hlip₁ z hz_ball zp hzp_ball0) le_rfl (norm_nonneg _) (by positivity)
        _ ≤ (L₁ * ‖u‖) * (Cd * ‖u‖) := by rw [norm_sub_rev z zp]; gcongr
        _ = L₁ * Cd * ‖u‖ ^ 2 := by ring
    calc
      ‖v₂‖ = ‖Rᗮ.starProjection (vTot - w₀)‖ := by rw [hv₂_eq]
      _ ≤ ‖vTot - w₀‖ := norm_starProjection_le_local _
      _ ≤ ‖r z - r zp - Jp (z - zp)‖ + ‖(J - Jp) d‖ := by rw [hvTot_sub]; exact norm_add_le _ _
      _ ≤ (L₁ / 2 + L₁ * Cd) * ‖u‖ ^ 2 := by linarith
  have hv₁_ub_raw : c * ‖v₁‖ ≤ MJ * Cd * ‖u‖ ^ 2 + L₁ * ‖u‖ * (‖v₁‖ + ‖v₂‖) := by
    have hadj_eq : Jp.adjoint v₁ = J.adjoint vTot + (Jp.adjoint - J.adjoint) vTot := by
      have h1 : Jp.adjoint v₁ = Jp.adjoint vTot := by rw [← hv_split, map_add, hv₂_ker, add_zero]
      rw [h1, sub_apply]; abel
    have hJ_vTot : ‖J.adjoint vTot‖ ≤ MJ * Cd * ‖u‖ ^ 2 := by
      rw [adjoint_add_lmHilbertStep J (r z) hlam_pos, norm_neg, norm_smul,
        Real.norm_of_nonneg hlam_pos.le]
      calc
        lam * ‖d‖ ≤ (MJ * ‖u‖) * (Cd * ‖u‖) :=
          mul_le_mul hlam_ub hd_bd (norm_nonneg _) (by positivity)
        _ = MJ * Cd * ‖u‖ ^ 2 := by ring
    have hadj_diff : ‖(Jp.adjoint - J.adjoint) vTot‖ ≤ L₁ * ‖u‖ * (‖v₁‖ + ‖v₂‖) := by
      have hJpJ : ‖Jp - J‖ ≤ L₁ * ‖u‖ := by
        simpa [Jp, J, u, norm_sub_rev zp z] using hlip₁ zp hzp_ball0 z hz_ball
      calc
        ‖(Jp.adjoint - J.adjoint) vTot‖ ≤ ‖Jp.adjoint - J.adjoint‖ * ‖vTot‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖Jp - J‖ * ‖vTot‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
        _ ≤ (L₁ * ‖u‖) * ‖v₁ + v₂‖ := by
          rw [hv_split]; exact mul_le_mul hJpJ le_rfl (norm_nonneg _) (by positivity)
        _ ≤ L₁ * ‖u‖ * (‖v₁‖ + ‖v₂‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le v₁ v₂) (by positivity)
    calc
      c * ‖v₁‖ ≤ ‖Jp.adjoint v₁‖ := hv₁_lb
      _ ≤ ‖J.adjoint vTot‖ + ‖(Jp.adjoint - J.adjoint) vTot‖ := by
          rw [hadj_eq]; exact norm_add_le _ _
      _ ≤ MJ * Cd * ‖u‖ ^ 2 + L₁ * ‖u‖ * (‖v₁‖ + ‖v₂‖) := add_le_add hJ_vTot hadj_diff
  have hv₁_ub : (c / 2) * ‖v₁‖ ≤ MJ * Cd * ‖u‖ ^ 2 + (c / 2) * ‖v₂‖ := by
    have h1 : L₁ * ‖u‖ * ‖v₁‖ ≤ (c / 2) * ‖v₁‖ := mul_le_mul_of_nonneg_right hL₁_u (norm_nonneg _)
    have h2 : L₁ * ‖u‖ * ‖v₂‖ ≤ (c / 2) * ‖v₂‖ := mul_le_mul_of_nonneg_right hL₁_u (norm_nonneg _)
    linarith
  have hv₁_le : ‖v₁‖ ≤ (2 * MJ * Cd / c) * ‖u‖ ^ 2 + ‖v₂‖ := by
    have hmul : (c / 2) * ‖v₁‖ ≤ (c / 2) * ((2 * MJ * Cd / c) * ‖u‖ ^ 2 + ‖v₂‖) := by
      calc
        (c / 2) * ‖v₁‖ ≤ MJ * Cd * ‖u‖ ^ 2 + (c / 2) * ‖v₂‖ := hv₁_ub
        _ = (c / 2) * ((2 * MJ * Cd / c) * ‖u‖ ^ 2 + ‖v₂‖) := by field_simp [hc.ne']
    exact le_of_mul_le_mul_left hmul (half_pos hc)
  calc
    ‖vTot‖ = ‖v₁ + v₂‖ := by rw [hv_split]
    _ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le _ _
    _ ≤ (2 * MJ * Cd / c) * ‖u‖ ^ 2 + 2 * ‖v₂‖ := by linarith
    _ ≤ (2 * MJ * Cd / c) * ‖u‖ ^ 2 + 2 * ((L₁ / 2 + L₁ * Cd) * ‖u‖ ^ 2) := by linarith
    _ = Clin * ‖u‖ ^ 2 := by dsimp [Clin]; ring

/-- Single-step Fan–Yuan estimates on a neighborhood `ball zBar δ₁` (`δ₁ > 0`): step bound
`‖d‖ ≤ C_d * infDist z Z`, linearized residual bound `‖r z + fderiv ℝ r z d‖ ≤ C_lin * infDist^2`,
next-step residual bound `‖r (z + d)‖ ≤ C_r * infDist^2`, and strict unit-step Armijo decrease
whenever `r z ≠ 0`. -/
theorem fanYuan_step_estimates {r : E → F} {zBar : E} {δ₀ L c η σ : ℝ}
    (hzBar : r zBar = 0) (hδ₀ : 0 < δ₀)
    (hdiff : ∀ z ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r z)
    (hlip : ∀ y ∈ Metric.ball zBar δ₀, ∀ z ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r y - fderiv ℝ r z‖ ≤ L * ‖y - z‖)
    (hc : 0 < c)
    (herr : ∀ z ∈ Metric.ball zBar δ₀, c * Metric.infDist z {w | r w = 0} ≤ ‖r z‖)
    (hη : η ∈ Set.Icc (1 : ℝ) 2) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    let L₁ : ℝ := max L 1
    let MJ : ℝ := ‖fderiv ℝ r zBar‖ + L₁ * δ₀ + 1
    let Cd : ℝ := √(1 + 9 * L₁ ^ 2 / (4 * c ^ 2))
    let Clin : ℝ := 2 * MJ * Cd / c + L₁ * (1 + 2 * Cd)
    let Cr : ℝ := Clin + (L₁ / 2) * Cd ^ 2
    ∃ δ₁ > 0, δ₁ ≤ δ₀ / 2 ∧ (1 + Cd) * δ₁ ≤ δ₀ / 2 ∧
      Cr * δ₁ ≤ (1 / 2) * √(1 - σ) * c ∧
      (∀ z ∈ Metric.ball zBar δ₁, r z ≠ 0 →
        let d := lmHilbertStep (fderiv ℝ r z) (r z) (‖r z‖ ^ η)
        ‖d‖ ≤ Cd * Metric.infDist z {w | r w = 0} ∧
        ‖r z + fderiv ℝ r z d‖ ≤ Clin * Metric.infDist z {w | r w = 0} ^ 2 ∧
        ‖r (z + d)‖ ≤ Cr * Metric.infDist z {w | r w = 0} ^ 2 ∧
        IsStrictArmijoStep r z d σ 1) := by
  intro L₁ MJ Cd Clin Cr
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hMJ_pos : 0 < MJ :=
    add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (mul_nonneg hL₁_pos.le hδ₀.le)) one_pos
  have hCd_ge : 1 ≤ Cd :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (by norm_num) (sq_nonneg _))))
  have hCd_pos : 0 < Cd := lt_of_lt_of_le zero_lt_one hCd_ge
  have hClin_pos : 0 < Clin :=
    add_pos (div_pos (mul_pos (mul_pos two_pos hMJ_pos) hCd_pos) hc)
      (mul_pos hL₁_pos (by linarith))
  have hCr_pos : 0 < Cr := add_pos hClin_pos (mul_pos (half_pos hL₁_pos) (sq_pos_of_pos hCd_pos))
  have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hσ.2
  have hsqrtσ_pos : 0 < √(1 - σ) := Real.sqrt_pos.mpr h1σ_pos
  have hnum_pos : 0 < (1 / 2 : ℝ) * √(1 - σ) * c :=
    mul_pos (mul_pos (by norm_num) hsqrtσ_pos) hc
  let δ₁ : ℝ := min (min (δ₀ / (2 * (1 + Cd))) (1 / MJ))
    (min (c / (2 * L₁)) ((1 / 2) * √(1 - σ) * c / Cr))
  have hδ₁_pos : 0 < δ₁ := lt_min
    (lt_min (div_pos hδ₀ (mul_pos two_pos (add_pos one_pos hCd_pos))) (div_pos one_pos hMJ_pos))
    (lt_min (div_pos hc (mul_pos two_pos hL₁_pos)) (div_pos hnum_pos hCr_pos))
  have hδ₁_Cd : (1 + Cd) * δ₁ ≤ δ₀ / 2 := by
    have h1 : δ₁ ≤ δ₀ / (2 * (1 + Cd)) := (min_le_left _ _).trans (min_le_left _ _)
    calc
      (1 + Cd) * δ₁ ≤ (1 + Cd) * (δ₀ / (2 * (1 + Cd))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ₀ / 2 := by field_simp [(by positivity : 1 + Cd ≠ 0)]
  have hδ₁_half : δ₁ ≤ δ₀ / 2 := (le_mul_of_one_le_left hδ₁_pos.le (by linarith)).trans hδ₁_Cd
  have hδ₁_MJ : MJ * δ₁ ≤ 1 := by
    have h1 : δ₁ ≤ 1 / MJ := (min_le_left _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left h1 hMJ_pos.le).trans_eq (mul_one_div_cancel hMJ_pos.ne')
  have hδ₁_L₁ : L₁ * δ₁ ≤ c / 2 := by
    have h1 : δ₁ ≤ c / (2 * L₁) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      L₁ * δ₁ ≤ L₁ * (c / (2 * L₁)) := mul_le_mul_of_nonneg_left h1 hL₁_pos.le
      _ = c / 2 := by field_simp [hL₁_pos.ne']
  have hδ₁_Cr : Cr * δ₁ ≤ (1 / 2) * √(1 - σ) * c := by
    have h1 : δ₁ ≤ (1 / 2) * √(1 - σ) * c / Cr := (min_le_right _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left h1 hCr_pos.le).trans_eq (mul_div_cancel₀ _ hCr_pos.ne')
  refine ⟨δ₁, hδ₁_pos, hδ₁_half, hδ₁_Cd, hδ₁_Cr, fun z hz_ball hrz_ne ↦ ?_⟩
  dsimp only
  have hz_ball2 : z ∈ Metric.ball zBar (δ₀ / 2) := Metric.ball_subset_ball hδ₁_half hz_ball
  have hz_ball0 : z ∈ Metric.ball zBar δ₀ :=
    Metric.ball_subset_ball (half_le_self hδ₀.le) hz_ball2
  have hlip₁ : ∀ u ∈ Metric.ball zBar δ₀, ∀ v ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r u - fderiv ℝ r v‖ ≤ L₁ * ‖u - v‖ := fun u hu v hv ↦
    (hlip u hu v hv).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _))
  obtain ⟨zp, hzpZ, hzp_ball, hzp_dist⟩ := exists_closest_zero_of_mem_ball hzBar hdiff hz_ball2
  let u : E := zp - z
  have hu_norm : ‖u‖ = Metric.infDist z {w | r w = 0} := by
    rw [hzp_dist, dist_eq_norm, norm_sub_rev]
  have hdist_lt_δ₁ : ‖u‖ < δ₁ := by
    rw [hu_norm]
    exact (Metric.infDist_le_dist_of_mem (x := z) (s := {w | r w = 0}) hzBar).trans_lt
      (Metric.mem_ball.mp hz_ball)
  have hzp_ball2 : zp ∈ Metric.ball zBar (δ₀ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖zp - zBar‖ ≤ ‖zp - z‖ + ‖z - zBar‖ := by
      have heq : zp - zBar = (zp - z) + (z - zBar) := by abel
      rw [heq]; exact norm_add_le _ _
    have hz_lt : ‖z - zBar‖ < δ₁ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz_ball
    have h2 : 2 * δ₁ ≤ δ₀ / 2 := by nlinarith
    linarith
  have hrz_ub : ‖r z‖ ≤ MJ * ‖u‖ := by
    have h1 := norm_sub_le_of_ball_lipschitz hdiff hlip hz_ball0 hzp_ball
    rwa [hzpZ, sub_zero, norm_sub_rev] at h1
  have hrz_le_one : ‖r z‖ ≤ 1 := hrz_ub.trans
    ((mul_le_mul_of_nonneg_left hdist_lt_δ₁.le hMJ_pos.le).trans hδ₁_MJ)
  have hrz_lb : c * ‖u‖ ≤ ‖r z‖ := by rw [hu_norm]; exact herr z hz_ball0
  have hu_pos : 0 < ‖u‖ := by
    by_contra h0
    have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [hu0, norm_zero, mul_zero] at hrz_ub
    exact hrz_ne (norm_eq_zero.mp (le_antisymm hrz_ub (norm_nonneg _)))
  have hlam_pos : 0 < ‖r z‖ ^ η := Real.rpow_pos_of_pos (norm_pos_iff.mpr hrz_ne) η
  have hlam_ub : ‖r z‖ ^ η ≤ MJ * ‖u‖ :=
    (rpow_bounds_of_Icc_one_two (norm_nonneg _) hrz_le_one hη.1 hη.2).2.trans hrz_ub
  obtain ⟨hd_sq, hd_bound⟩ := fanYuan_primal_step_bound hdiff hlip hc hη hz_ball0 hzp_ball
    hzpZ hrz_ne hrz_lb hrz_le_one
  have hL₁_u : L₁ * ‖u‖ ≤ c / 2 :=
    (mul_le_mul_of_nonneg_left hdist_lt_δ₁.le hL₁_pos.le).trans hδ₁_L₁
  have hvTot_ub := fanYuan_linearized_res_bound hzBar hdiff hlip hc herr hz_ball0
    hzp_ball2 hzp_ball hzpZ hrz_ne hL₁_u hlam_ub hd_bound
  let d := lmHilbertStep (fderiv ℝ r z) (r z) (‖r z‖ ^ η)
  have hzd_ball : z + d ∈ Metric.ball zBar δ₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖(z + d) - zBar‖ ≤ ‖z - zBar‖ + ‖d‖ := by
      have heq : (z + d) - zBar = (z - zBar) + d := by abel
      rw [heq]; exact norm_add_le _ _
    have hz_lt : ‖z - zBar‖ < δ₁ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz_ball
    have hd_lt : ‖d‖ < Cd * δ₁ := hd_bound.trans_lt (mul_lt_mul_of_pos_left hdist_lt_δ₁ hCd_pos)
    linarith [half_le_self hδ₀.le]
  have hrzd_ub : ‖r (z + d)‖ ≤ Cr * ‖u‖ ^ 2 := by
    have hrem := norm_sub_fderiv_le_of_fderiv_lipschitzOn (convex_ball zBar δ₀) hz_ball0 hzd_ball
      hdiff hlip₁
    rw [add_sub_cancel_left] at hrem
    have htri := norm_add_le (r z + fderiv ℝ r z d) (r (z + d) - (r z + fderiv ℝ r z d))
    rw [add_sub_cancel] at htri
    have hsub_eq : r (z + d) - (r z + fderiv ℝ r z d) = r (z + d) - r z - fderiv ℝ r z d := by
      abel
    rw [hsub_eq] at htri
    have hd_sq2 : (L₁ / 2) * ‖d‖ ^ 2 ≤ (L₁ / 2) * (Cd ^ 2 * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hd_sq (by positivity)
    have hClin_eq : Cr * ‖u‖ ^ 2 = Clin * ‖u‖ ^ 2 + (L₁ / 2) * (Cd ^ 2 * ‖u‖ ^ 2) := by
      dsimp [Cr]; ring
    linarith
  have harmijo : IsStrictArmijoStep r z d σ 1 := by
    rw [isStrictArmijoStep_iff, one_smul, mul_one]
    have h1 : ‖r (z + d)‖ ^ 2 ≤ (Cr * ‖u‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrzd_ub 2
    have hCr_lt : Cr * ‖u‖ < √(1 - σ) * c := by
      have h1' : Cr * ‖u‖ < Cr * δ₁ := mul_lt_mul_of_pos_left hdist_lt_δ₁ hCr_pos
      have h2' : (1 / 2) * √(1 - σ) * c < √(1 - σ) * c := by
        have : 0 < √(1 - σ) * c := mul_pos hsqrtσ_pos hc; linarith
      linarith [h2']
    have hsq_lt : (Cr * ‖u‖ ^ 2) ^ 2 < (1 - σ) * c ^ 2 * ‖u‖ ^ 2 := by
      have h1' : (Cr * ‖u‖) ^ 2 < (√(1 - σ) * c) ^ 2 :=
        pow_lt_pow_left₀ hCr_lt (mul_nonneg hCr_pos.le (norm_nonneg _)) (by norm_num)
      rw [mul_pow, mul_pow, Real.sq_sqrt h1σ_pos.le] at h1'
      have h2' := mul_lt_mul_of_pos_right h1' (sq_pos_of_pos hu_pos)
      linarith
    have hrhs := armijo_rhs_ge_of_lmHilbertStep (fderiv ℝ r z) (r z) hlam_pos hσ.1.le
    have hrz_sq : (1 - σ) * c ^ 2 * ‖u‖ ^ 2 ≤ (1 - σ) * ‖r z‖ ^ 2 := by
      have hpow : (c * ‖u‖) ^ 2 ≤ ‖r z‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) hrz_lb 2
      linarith [mul_le_mul_of_nonneg_left hpow h1σ_pos.le]
    linarith
  rw [← hu_norm]
  exact ⟨hd_bound, hvTot_ub, hrzd_ub, harmijo⟩

private lemma sum_range_half_pow_le (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ t ≤ 2 := by
  have h : ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ t = 2 - 2 * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private lemma fanYuan_inductive_bounds {r : E → F} {zBar : E} {δ₀ δ₁ c σ ρ η Cd Cr : ℝ}
    (_hδ₀ : 0 < δ₀) (hc : 0 < c) (hCd_pos : 0 < Cd) (hCr_pos : 0 < Cr)
    (_hδ₁_half : δ₁ ≤ δ₀ / 2) (hδ₁_Cd : (1 + Cd) * δ₁ ≤ δ₀ / 2)
    (herr : ∀ z ∈ Metric.ball zBar δ₀, c * Metric.infDist z {w | r w = 0} ≤ ‖r z‖)
    (hstep : ∀ z ∈ Metric.ball zBar δ₁, r z ≠ 0 →
      let d := lmHilbertStep (fderiv ℝ r z) (r z) (‖r z‖ ^ η)
      ‖d‖ ≤ Cd * Metric.infDist z {w | r w = 0} ∧
      ‖r (z + d)‖ ≤ Cr * Metric.infDist z {w | r w = 0} ^ 2 ∧
      IsStrictArmijoStep r z d σ 1)
    {z : ℕ → E} {d : ℕ → E} {γ : ℕ → ℝ}
    (hseq : IsLMIterateSeq r η σ ρ 1 z d γ) (hzBar : r zBar = 0)
    (δtilde : ℝ) (hδtilde_pos : 0 < δtilde)
    (hδtilde_Cd : (1 + 2 * Cd) * δtilde ≤ δ₁) (hδtilde_κ : (Cr / c) * δtilde ≤ 1 / 2)
    (hz0 : z 0 ∈ Metric.ball zBar δtilde) (k : ℕ) :
    let Z : Set E := {w | r w = 0}
    let s₀ : ℝ := ‖z 0 - zBar‖
    let κ : ℝ := Cr / c
    Metric.infDist (z k) Z ≤ (1 / 2 : ℝ) ^ k * s₀ ∧
    ‖z k - z 0‖ ≤ 2 * Cd * (1 - (1 / 2 : ℝ) ^ k) * s₀ ∧
    z k ∈ Metric.ball zBar δ₁ ∧
    γ k = 1 ∧
    (r (z k) ≠ 0 → IsStrictArmijoStep r (z k) (d k) σ 1) ∧
    ‖z (k + 1) - z k‖ ≤ Cd * Metric.infDist (z k) Z ∧
    Metric.infDist (z (k + 1)) Z ≤ κ * Metric.infDist (z k) Z ^ 2 := by
  intro Z s₀ κ
  have hs₀_lt : s₀ < δtilde := by simpa [s₀, dist_eq_norm] using Metric.mem_ball.mp hz0
  have hκ_pos : 0 < κ := div_pos hCr_pos hc
  have hδtilde_le_δ₁ : δtilde ≤ δ₁ :=
    (le_mul_of_one_le_left hδtilde_pos.le (by linarith)).trans hδtilde_Cd
  have step_case : ∀ n, z n ∈ Metric.ball zBar δ₁ →
      Metric.infDist (z n) Z ≤ s₀ →
      γ n = 1 ∧ (r (z n) ≠ 0 → IsStrictArmijoStep r (z n) (d n) σ 1) ∧
      ‖z (n + 1) - z n‖ ≤ Cd * Metric.infDist (z n) Z ∧
      Metric.infDist (z (n + 1)) Z ≤ κ * Metric.infDist (z n) Z ^ 2 := by
    intro n hzn_ball1 hinf_le_s0
    by_cases hrn : r (z n) = 0
    · obtain ⟨_, hγn, hzn1⟩ := (hseq n).1 hrn
      have hinf0 : Metric.infDist (z n) Z = 0 := Metric.infDist_zero_of_mem hrn
      refine ⟨hγn, fun h ↦ absurd hrn h, ?_, ?_⟩
      · rw [hzn1, sub_self, norm_zero, hinf0, mul_zero]
      · rw [hzn1, hinf0, sq, mul_zero, mul_zero]
    · obtain ⟨hdn, ⟨m, _, hm_min, hγm⟩, hzn1⟩ := (hseq n).2 hrn
      obtain ⟨hd_bd, hrzd_ub, harm⟩ := hstep (z n) hzn_ball1 hrn
      rw [← hdn] at hd_bd hrzd_ub harm
      have hm0 : m = 0 := by
        by_contra hm_ne
        exact hm_min 0 (Nat.pos_of_ne_zero hm_ne) (by simpa using harm.isArmijoStep)
      have hγn : γ n = 1 := by simpa [hm0] using hγm
      have hzn1_eq : z (n + 1) = z n + d n := by rw [hzn1, hγn, one_smul]
      have hzn1_ball0 : z (n + 1) ∈ Metric.ball zBar δ₀ := by
        rw [hzn1_eq, Metric.mem_ball, dist_eq_norm]
        have htri : ‖(z n + d n) - zBar‖ ≤ ‖z n - zBar‖ + ‖d n‖ := by
          have heq : (z n + d n) - zBar = (z n - zBar) + d n := by abel
          rw [heq]; exact norm_add_le _ _
        have hzn_lt : ‖z n - zBar‖ < δ₁ := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hzn_ball1
        have hinf_lt : Metric.infDist (z n) Z < δ₁ :=
          hinf_le_s0.trans_lt (hs₀_lt.trans_le hδtilde_le_δ₁)
        have hd_lt : ‖d n‖ < Cd * δ₁ := hd_bd.trans_lt (mul_lt_mul_of_pos_left hinf_lt hCd_pos)
        linarith [half_le_self _hδ₀.le]
      have hinf_n1 : Metric.infDist (z (n + 1)) Z ≤ κ * Metric.infDist (z n) Z ^ 2 := by
        rw [hzn1_eq]
        have herr1 := herr (z n + d n) (hzn1_eq ▸ hzn1_ball0)
        calc
          Metric.infDist (z n + d n) Z ≤ ‖r (z n + d n)‖ / c :=
            (le_div_iff₀ hc).mpr (by linarith)
          _ ≤ (Cr * Metric.infDist (z n) Z ^ 2) / c := div_le_div_of_nonneg_right hrzd_ub hc.le
          _ = κ * Metric.infDist (z n) Z ^ 2 := by dsimp [κ]; ring
      refine ⟨hγn, fun _ ↦ harm, ?_, hinf_n1⟩
      rw [hzn1_eq, add_sub_cancel_left]; exact hd_bd
  induction k with
  | zero =>
    have hinf0 : Metric.infDist (z 0) Z ≤ (1 / 2 : ℝ) ^ 0 * s₀ := by
      simpa [s₀, dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := z 0) (s := Z) hzBar
    have hz0_ball1 : z 0 ∈ Metric.ball zBar δ₁ := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hs₀_lt.trans_le hδtilde_le_δ₁
    obtain ⟨hγ0, harm0, hstep0, hquad0⟩ := step_case 0 hz0_ball1 (by simpa using hinf0)
    exact ⟨hinf0, by simp, hz0_ball1, hγ0, harm0, hstep0, hquad0⟩
  | succ k ih =>
    rcases ih with ⟨hinf_k, hdiff_k, _, _, _, hstep_k, hquad_k⟩
    have hinf_k1 : Metric.infDist (z (k + 1)) Z ≤ (1 / 2 : ℝ) ^ (k + 1) * s₀ := by
      have hk_le_s0 : Metric.infDist (z k) Z ≤ s₀ := hinf_k.trans
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
      have hκ_le : κ * Metric.infDist (z k) Z ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hk_le_s0.trans hs₀_lt.le) hκ_pos.le).trans hδtilde_κ
      calc
        Metric.infDist (z (k + 1)) Z ≤ κ * Metric.infDist (z k) Z ^ 2 := hquad_k
        _ = (κ * Metric.infDist (z k) Z) * Metric.infDist (z k) Z := by ring
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * s₀) :=
          mul_le_mul hκ_le hinf_k Metric.infDist_nonneg (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * s₀ := by rw [pow_succ']; ring
    have hdiff_k1 : ‖z (k + 1) - z 0‖ ≤ 2 * Cd * (1 - (1 / 2 : ℝ) ^ (k + 1)) * s₀ := by
      have htri : ‖z (k + 1) - z 0‖ ≤ ‖z (k + 1) - z k‖ + ‖z k - z 0‖ := by
        have heq : z (k + 1) - z 0 = (z (k + 1) - z k) + (z k - z 0) := by abel
        rw [heq]; exact norm_add_le _ _
      have hstep_bd : ‖z (k + 1) - z k‖ ≤ Cd * ((1 / 2 : ℝ) ^ k * s₀) :=
        hstep_k.trans (mul_le_mul_of_nonneg_left hinf_k hCd_pos.le)
      calc
        ‖z (k + 1) - z 0‖ ≤ Cd * ((1 / 2 : ℝ) ^ k * s₀) +
            2 * Cd * (1 - (1 / 2 : ℝ) ^ k) * s₀ := by linarith
        _ = 2 * Cd * (1 - (1 / 2 : ℝ) ^ (k + 1)) * s₀ := by rw [pow_succ']; ring
    have hz_k1_ball1 : z (k + 1) ∈ Metric.ball zBar δ₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖z (k + 1) - zBar‖ ≤ ‖z (k + 1) - z 0‖ + s₀ := by
        have heq : z (k + 1) - zBar = (z (k + 1) - z 0) + (z 0 - zBar) := by abel
        rw [heq]; exact norm_add_le _ _
      have h1m : 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
      have hbd1 : 2 * Cd * (1 - (1 / 2 : ℝ) ^ (k + 1)) * s₀ ≤ 2 * Cd * s₀ := by
        have : 0 ≤ 2 * Cd * s₀ := by positivity
        nlinarith
      linarith [show (1 + 2 * Cd) * s₀ < (1 + 2 * Cd) * δtilde from
        mul_lt_mul_of_pos_left hs₀_lt (by positivity)]
    have hinf_le_s0 : Metric.infDist (z (k + 1)) Z ≤ s₀ := hinf_k1.trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
    obtain ⟨hγk1, harmk1, hstepk1, hquadk1⟩ := step_case (k + 1) hz_k1_ball1 hinf_le_s0
    exact ⟨hinf_k1, hdiff_k1, hz_k1_ball1, hγk1, harmk1, hstepk1, hquadk1⟩

/-- **Fan–Yuan (2005) local Q-quadratic convergence theorem with Armijo line search**:
under local Lipschitz continuity of `fderiv ℝ r` and local error bound
`c * Metric.infDist z Z ≤ ‖r z‖` on `ball zBar δ₀`, with `η ∈ [1, 2]`, `σ ∈ (0, 1)`, `ρ ∈ (0, 1)`,
and initial trial step `γ₀ = 1`, there exist `δtilde > 0`, `C_Q > 0`, and `C_Z > 0` such that every
LM Armijo iterate sequence `(z, d, γ)` starting in `ball zBar δtilde` stays in `ball zBar δ₀`,
takes full unit steps `γ k = 1` for all `k` (satisfying strict Armijo whenever `r (z k) ≠ 0`),
converges to some zero `zStar ∈ ball zBar δ₀`, and converges Q-quadratically both to `zStar` and in
distance to `Z`. -/
theorem fanYuan_quadratic_convergence_armijo {r : E → F} {zBar : E} {δ₀ L c η σ ρ : ℝ}
    (hzBar : r zBar = 0) (hδ₀ : 0 < δ₀)
    (hdiff : ∀ z ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r z)
    (hlip : ∀ y ∈ Metric.ball zBar δ₀, ∀ z ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r y - fderiv ℝ r z‖ ≤ L * ‖y - z‖)
    (hc : 0 < c)
    (herr : ∀ z ∈ Metric.ball zBar δ₀, c * Metric.infDist z {w | r w = 0} ≤ ‖r z‖)
    (hη : η ∈ Set.Icc (1 : ℝ) 2) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (_hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δtilde > 0, ∃ C_Q > 0, ∃ C_Z > 0, ∀ {z : ℕ → E} {d : ℕ → E} {γ : ℕ → ℝ},
      IsLMIterateSeq r η σ ρ 1 z d γ → z 0 ∈ Metric.ball zBar δtilde →
        (∀ k, z k ∈ Metric.ball zBar δ₀) ∧
        (∀ k, γ k = 1) ∧
        (∀ k, r (z k) ≠ 0 → IsStrictArmijoStep r (z k) (d k) σ 1) ∧
        ∃ zStar ∈ Metric.ball zBar δ₀, r zStar = 0 ∧ Tendsto z atTop (𝓝 zStar) ∧
          (∀ k, ‖z (k + 1) - zStar‖ ≤ C_Q * ‖z k - zStar‖ ^ 2) ∧
          (∀ k, Metric.infDist (z (k + 1)) {w | r w = 0} ≤
            C_Z * Metric.infDist (z k) {w | r w = 0} ^ 2) := by
  let Z : Set E := {w | r w = 0}
  let L₁ : ℝ := max L 1
  let MJ : ℝ := ‖fderiv ℝ r zBar‖ + L₁ * δ₀ + 1
  let Cd : ℝ := √(1 + 9 * L₁ ^ 2 / (4 * c ^ 2))
  let Clin : ℝ := 2 * MJ * Cd / c + L₁ * (1 + 2 * Cd)
  let Cr : ℝ := Clin + (L₁ / 2) * Cd ^ 2
  let κ : ℝ := Cr / c
  have hMJ_pos : 0 < MJ := by positivity
  have hCd_pos : 0 < Cd := Real.sqrt_pos.mpr (by positivity)
  have hCr_pos : 0 < Cr := by positivity
  have hκ_pos : 0 < κ := div_pos hCr_pos hc
  obtain ⟨δ₁, hδ₁_pos, hδ₁_half, hδ₁_Cd, _, hstep⟩ :=
    fanYuan_step_estimates hzBar hδ₀ hdiff hlip hc herr hη hσ
  let δtilde : ℝ := min (δ₁ / (1 + 2 * Cd)) (1 / (2 * κ))
  have hδtilde_pos : 0 < δtilde :=
    lt_min (div_pos hδ₁_pos (by positivity)) (div_pos one_pos (by positivity))
  have hδtilde_Cd : (1 + 2 * Cd) * δtilde ≤ δ₁ :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hδtilde_κ : κ * δtilde ≤ 1 / 2 := by
    have h1 : δtilde ≤ 1 / (2 * κ) := min_le_right _ _
    calc
      κ * δtilde ≤ κ * (1 / (2 * κ)) := mul_le_mul_of_nonneg_left h1 hκ_pos.le
      _ = 1 / 2 := by field_simp [hκ_pos.ne']
  refine ⟨δtilde, hδtilde_pos, 2 * Cd * κ, by positivity, κ, hκ_pos,
    fun {z d γ} hseq hz0 ↦ ?_⟩
  let s₀ : ℝ := ‖z 0 - zBar‖
  have hs₀_lt : s₀ < δtilde := by simpa [s₀, dist_eq_norm] using Metric.mem_ball.mp hz0
  have hstep' : ∀ w ∈ Metric.ball zBar δ₁, r w ≠ 0 →
      let dw := lmHilbertStep (fderiv ℝ r w) (r w) (‖r w‖ ^ η)
      ‖dw‖ ≤ Cd * Metric.infDist w Z ∧ ‖r (w + dw)‖ ≤ Cr * Metric.infDist w Z ^ 2 ∧
        IsStrictArmijoStep r w dw σ 1 := by
    intro w hw hrw
    obtain ⟨h1, _, h3, h4⟩ := hstep w hw hrw
    exact ⟨h1, h3, h4⟩
  have hmain := fun k ↦ fanYuan_inductive_bounds hδ₀ hc hCd_pos hCr_pos hδ₁_half hδ₁_Cd
    herr hstep' hseq hzBar δtilde hδtilde_pos hδtilde_Cd hδtilde_κ hz0 k
  have hzk_ball0 : ∀ k, z k ∈ Metric.ball zBar δ₀ := fun k ↦
    Metric.ball_subset_ball (hδ₁_half.trans (half_le_self hδ₀.le)) (hmain k).2.2.1
  have hcauchy : CauchySeq z := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (Cd * s₀) (by norm_num) fun k ↦ ?_
    rw [dist_comm, dist_eq_norm]
    calc
      ‖z (k + 1) - z k‖ ≤ Cd * Metric.infDist (z k) Z := (hmain k).2.2.2.2.2.1
      _ ≤ Cd * ((1 / 2 : ℝ) ^ k * s₀) := mul_le_mul_of_nonneg_left (hmain k).1 hCd_pos.le
      _ = Cd * s₀ * (1 / 2 : ℝ) ^ k := by ring
  obtain ⟨zStar, hzStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzStar_ball1 : zStar ∈ Metric.closedBall zBar δ₁ :=
    isClosed_closedBall.mem_of_tendsto hzStar_lim
      (Eventually.of_forall fun k ↦ Metric.ball_subset_closedBall (hmain k).2.2.1)
  have hzStar_ball0 : zStar ∈ Metric.ball zBar δ₀ :=
    Metric.closedBall_subset_ball (hδ₁_half.trans_lt (half_lt_self hδ₀)) hzStar_ball1
  have hr_lim : Tendsto (fun k ↦ r (z k)) atTop (𝓝 (r zStar)) :=
    (hdiff zStar hzStar_ball0).continuousAt.tendsto.comp hzStar_lim
  have hr_norm_zero : Tendsto (fun k ↦ ‖r (z k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ MJ * ((1 / 2 : ℝ) ^ k * s₀))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · obtain ⟨wk, hwkZ, hwk_ball, hwk_dist⟩ := exists_closest_zero_of_mem_ball hzBar hdiff
        (Metric.ball_subset_ball hδ₁_half (hmain k).2.2.1)
      have hbd := norm_sub_le_of_ball_lipschitz hdiff hlip (hzk_ball0 k) hwk_ball
      rw [hwkZ, sub_zero, ← dist_eq_norm, ← hwk_dist] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left (hmain k).1 hMJ_pos.le)
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const s₀).const_mul MJ
  have hr_zStar : r zStar = 0 := by
    rw [← norm_eq_zero]; exact tendsto_nhds_unique hr_lim.norm hr_norm_zero
  have htail_dist : ∀ m, ‖z m - zStar‖ ≤ 2 * Cd * Metric.infDist (z m) Z := fun m ↦ by
    have hinf_tail : ∀ t : ℕ, Metric.infDist (z (m + t)) Z ≤
        (1 / 2 : ℝ) ^ t * Metric.infDist (z m) Z := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht =>
        have hle_s0 : Metric.infDist (z (m + t)) Z ≤ s₀ :=
          (hmain (m + t)).1.trans (mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (by norm_num) (by norm_num)))
        have hκ_le : κ * Metric.infDist (z (m + t)) Z ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left (hle_s0.trans hs₀_lt.le) hκ_pos.le).trans hδtilde_κ
        have hstep_t : Metric.infDist (z (m + t + 1)) Z ≤
            (1 / 2) * Metric.infDist (z (m + t)) Z :=
          (hmain (m + t)).2.2.2.2.2.2.trans (by
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hκ_le Metric.infDist_nonneg)
        calc
          Metric.infDist (z (m + (t + 1))) Z = Metric.infDist (z (m + t + 1)) Z := by
            rw [Nat.add_assoc]
          _ ≤ (1 / 2) * Metric.infDist (z (m + t)) Z := hstep_t
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ t * Metric.infDist (z m) Z) :=
            mul_le_mul_of_nonneg_left iht (by norm_num)
          _ = (1 / 2 : ℝ) ^ (t + 1) * Metric.infDist (z m) Z := by rw [pow_succ']; ring
    have hpartial : ∀ N : ℕ, ‖z m - z (m + N)‖ ≤ 2 * Cd * Metric.infDist (z m) Z := fun N ↦ by
      have htri : ‖z m - z (m + N)‖ ≤ ∑ t ∈ Finset.range N, ‖z (m + t + 1) - z (m + t)‖ := by
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [Finset.sum_range_succ]
          have heq : z m - z (m + (N + 1)) = (z m - z (m + N)) - (z (m + N + 1) - z (m + N)) := by
            rw [Nat.add_assoc]; abel
          rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
      have hsum_le : ∑ t ∈ Finset.range N, ‖z (m + t + 1) - z (m + t)‖ ≤
          2 * Cd * Metric.infDist (z m) Z := by
        calc
          ∑ t ∈ Finset.range N, ‖z (m + t + 1) - z (m + t)‖
              ≤ ∑ t ∈ Finset.range N, Cd * ((1 / 2 : ℝ) ^ t * Metric.infDist (z m) Z) :=
                Finset.sum_le_sum fun t _ ↦ (hmain (m + t)).2.2.2.2.2.1.trans
                  (mul_le_mul_of_nonneg_left (hinf_tail t) hCd_pos.le)
          _ = (Cd * Metric.infDist (z m) Z) * ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ t := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
          _ ≤ (Cd * Metric.infDist (z m) Z) * 2 :=
              mul_le_mul_of_nonneg_left (sum_range_half_pow_le N)
                (mul_nonneg hCd_pos.le Metric.infDist_nonneg)
          _ = 2 * Cd * Metric.infDist (z m) Z := by ring
      exact htri.trans hsum_le
    exact le_of_tendsto
      ((tendsto_const_nhds.sub (hzStar_lim.comp (tendsto_add_atTop_nat m))).norm)
      (Eventually.of_forall fun N ↦ by
        simpa only [Function.comp_def, Nat.add_comm N m] using hpartial N)
  refine ⟨hzk_ball0, fun k ↦ (hmain k).2.2.2.1, fun k ↦ (hmain k).2.2.2.2.1,
    zStar, hzStar_ball0, hr_zStar, hzStar_lim, fun k ↦ ?_, fun k ↦ (hmain k).2.2.2.2.2.2⟩
  have h3 : Metric.infDist (z k) Z ≤ ‖z k - zStar‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := z k) (s := Z) hr_zStar
  calc
    ‖z (k + 1) - zStar‖ ≤ 2 * Cd * Metric.infDist (z (k + 1)) Z := htail_dist (k + 1)
    _ ≤ 2 * Cd * (κ * Metric.infDist (z k) Z ^ 2) :=
      mul_le_mul_of_nonneg_left (hmain k).2.2.2.2.2.2 (by positivity)
    _ ≤ 2 * Cd * (κ * ‖z k - zStar‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg h3 2) hκ_pos.le)
        (by positivity)
    _ = 2 * Cd * κ * ‖z k - zStar‖ ^ 2 := by ring

/-- Constructive existence of a unit-step Armijo LM sequence `lmArmijoSeq` converging
Q-quadratically under the Fan–Yuan hypotheses. -/
theorem exists_isLMIterateSeq_of_fanYuan {r : E → F} {zBar : E} {δ₀ L c η σ ρ : ℝ}
    (hzBar : r zBar = 0) (hδ₀ : 0 < δ₀)
    (hdiff : ∀ z ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r z)
    (hlip : ∀ y ∈ Metric.ball zBar δ₀, ∀ z ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r y - fderiv ℝ r z‖ ≤ L * ‖y - z‖)
    (hc : 0 < c)
    (herr : ∀ z ∈ Metric.ball zBar δ₀, c * Metric.infDist z {w | r w = 0} ≤ ‖r z‖)
    (hη : η ∈ Set.Icc (1 : ℝ) 2) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δtilde > 0, ∃ C_Q > 0, ∃ C_Z > 0, ∀ z₀ ∈ Metric.ball zBar δtilde,
      let z := lmArmijoSeq r η σ ρ 1 z₀
      (∀ k, z k ∈ Metric.ball zBar δ₀) ∧
      ∃ zStar ∈ Metric.ball zBar δ₀, r zStar = 0 ∧ Tendsto z atTop (𝓝 zStar) ∧
        (∀ k, ‖z (k + 1) - zStar‖ ≤ C_Q * ‖z k - zStar‖ ^ 2) ∧
        (∀ k, Metric.infDist (z (k + 1)) {w | r w = 0} ≤
          C_Z * Metric.infDist (z k) {w | r w = 0} ^ 2) := by
  classical
  let Z : Set E := {w | r w = 0}
  let L₁ : ℝ := max L 1
  let MJ : ℝ := ‖fderiv ℝ r zBar‖ + L₁ * δ₀ + 1
  let Cd : ℝ := √(1 + 9 * L₁ ^ 2 / (4 * c ^ 2))
  let Clin : ℝ := 2 * MJ * Cd / c + L₁ * (1 + 2 * Cd)
  let Cr : ℝ := Clin + (L₁ / 2) * Cd ^ 2
  let κ : ℝ := Cr / c
  have hCd_pos : 0 < Cd := Real.sqrt_pos.mpr (by positivity)
  have hCr_pos : 0 < Cr := by positivity
  have hκ_pos : 0 < κ := div_pos hCr_pos hc
  obtain ⟨δ₁, hδ₁_pos, hδ₁_half, hδ₁_Cd, _, hstep⟩ :=
    fanYuan_step_estimates hzBar hδ₀ hdiff hlip hc herr hη hσ
  let δtilde : ℝ := min (δ₁ / (1 + 2 * Cd)) (1 / (2 * κ))
  have hδtilde_pos : 0 < δtilde :=
    lt_min (div_pos hδ₁_pos (by positivity)) (div_pos one_pos (by positivity))
  have hδtilde_Cd : (1 + 2 * Cd) * δtilde ≤ δ₁ :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hδtilde_κ : κ * δtilde ≤ 1 / 2 := by
    have h1 : δtilde ≤ 1 / (2 * κ) := min_le_right _ _
    calc
      κ * δtilde ≤ κ * (1 / (2 * κ)) := mul_le_mul_of_nonneg_left h1 hκ_pos.le
      _ = 1 / 2 := by field_simp [hκ_pos.ne']
  obtain ⟨δtilde', hδtilde'_pos, C_Q, hCQ_pos, C_Z, hCZ_pos, hconv⟩ :=
    fanYuan_quadratic_convergence_armijo hzBar hδ₀ hdiff hlip hc herr hη hσ hρ
  refine ⟨min δtilde δtilde', lt_min hδtilde_pos hδtilde'_pos, C_Q, hCQ_pos, C_Z, hCZ_pos,
    fun z₀ hz₀ ↦ ?_⟩
  let z := lmArmijoSeq r η σ ρ 1 z₀
  let s₀ : ℝ := ‖z 0 - zBar‖
  have hs₀_lt : s₀ < δtilde := by
    have hz0' : ‖z₀ - zBar‖ < δtilde := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hz₀).trans_le (min_le_left _ _)
    simpa [s₀, z, lmArmijoSeq_zero] using hz0'
  have hδtilde_le_δ₁ : δtilde ≤ δ₁ :=
    (le_mul_of_one_le_left hδtilde_pos.le (by linarith)).trans hδtilde_Cd
  have hinv : ∀ k, Metric.infDist (z k) Z ≤ (1 / 2 : ℝ) ^ k * s₀ ∧
      ‖z k - z 0‖ ≤ 2 * Cd * (1 - (1 / 2 : ℝ) ^ k) * s₀ ∧
      z k ∈ Metric.ball zBar δ₁ ∧
      ‖z (k + 1) - z k‖ ≤ Cd * Metric.infDist (z k) Z ∧
      Metric.infDist (z (k + 1)) Z ≤ κ * Metric.infDist (z k) Z ^ 2 := by
    intro k
    induction k with
    | zero =>
      have hinf0 : Metric.infDist (z 0) Z ≤ (1 / 2 : ℝ) ^ 0 * s₀ := by
        simpa [s₀, dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := z 0) (s := Z) hzBar
      have hz0_ball1 : z 0 ∈ Metric.ball zBar δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hs₀_lt.trans_le hδtilde_le_δ₁
      by_cases hr0 : r (z 0) = 0
      · have hz1 : z 1 = z 0 := by
          change (if r (z 0) = 0 then z 0 else _) = z 0
          exact ite_eq_left hr0
        have hinf0' : Metric.infDist (z 0) Z = 0 := Metric.infDist_zero_of_mem hr0
        refine ⟨hinf0, by simp, hz0_ball1, ?_, ?_⟩
        · rw [hz1, sub_self, norm_zero, hinf0', mul_zero]
        · rw [hz1, hinf0', sq, mul_zero, mul_zero]
      · obtain ⟨hd_bd, _, hrzd_ub, harm⟩ := hstep (z 0) hz0_ball1 hr0
        set d0 := lmHilbertStep (fderiv ℝ r (z 0)) (r (z 0)) (‖r (z 0)‖ ^ η)
        have hstep1 : lmArmijoStepSize r σ ρ 1 (z 0) d0 = 1 :=
          lmArmijoStepSize_eq_init harm.isArmijoStep
        have hz1_eq : z 1 = z 0 + d0 := by
          change (if r (z 0) = 0 then z 0 else
            z 0 + lmArmijoStepSize r σ ρ 1 (z 0) d0 • d0) = _
          rw [ite_eq_right hr0, hstep1, one_smul]
        have hz1_ball0 : z 1 ∈ Metric.ball zBar δ₀ := by
          rw [hz1_eq, Metric.mem_ball, dist_eq_norm]
          have htri : ‖(z 0 + d0) - zBar‖ ≤ ‖z 0 - zBar‖ + ‖d0‖ := by
            have heq : (z 0 + d0) - zBar = (z 0 - zBar) + d0 := by abel
            rw [heq]; exact norm_add_le _ _
          have hinf_lt : Metric.infDist (z 0) Z < δ₁ :=
            (by simpa using hinf0 : Metric.infDist (z 0) Z ≤ s₀).trans_lt
              (hs₀_lt.trans_le hδtilde_le_δ₁)
          have hd_lt : ‖d0‖ < Cd * δ₁ := hd_bd.trans_lt (mul_lt_mul_of_pos_left hinf_lt hCd_pos)
          have hz0_lt : ‖z 0 - zBar‖ < δ₁ := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp hz0_ball1
          linarith [half_le_self hδ₀.le, hz0_lt]
        have hinf1 : Metric.infDist (z 1) Z ≤ κ * Metric.infDist (z 0) Z ^ 2 := by
          rw [hz1_eq]
          have herr1 := herr (z 0 + d0) (hz1_eq ▸ hz1_ball0)
          calc
            Metric.infDist (z 0 + d0) Z ≤ ‖r (z 0 + d0)‖ / c :=
              (le_div_iff₀ hc).mpr (by linarith)
            _ ≤ (Cr * Metric.infDist (z 0) Z ^ 2) / c := div_le_div_of_nonneg_right hrzd_ub hc.le
            _ = κ * Metric.infDist (z 0) Z ^ 2 := by dsimp [κ]; ring
        refine ⟨hinf0, by simp, hz0_ball1, ?_, hinf1⟩
        rw [hz1_eq, add_sub_cancel_left]; exact hd_bd
    | succ k ih =>
      rcases ih with ⟨hinf_k, hdiff_k, _, hstep_k, hquad_k⟩
      have hinf_k1 : Metric.infDist (z (k + 1)) Z ≤ (1 / 2 : ℝ) ^ (k + 1) * s₀ := by
        have hk_le_s0 : Metric.infDist (z k) Z ≤ s₀ := hinf_k.trans
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
        have hκ_le : κ * Metric.infDist (z k) Z ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left (hk_le_s0.trans hs₀_lt.le) hκ_pos.le).trans hδtilde_κ
        calc
          Metric.infDist (z (k + 1)) Z ≤ κ * Metric.infDist (z k) Z ^ 2 := hquad_k
          _ = (κ * Metric.infDist (z k) Z) * Metric.infDist (z k) Z := by ring
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * s₀) :=
            mul_le_mul hκ_le hinf_k Metric.infDist_nonneg (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * s₀ := by rw [pow_succ']; ring
      have hdiff_k1 : ‖z (k + 1) - z 0‖ ≤ 2 * Cd * (1 - (1 / 2 : ℝ) ^ (k + 1)) * s₀ := by
        have htri : ‖z (k + 1) - z 0‖ ≤ ‖z (k + 1) - z k‖ + ‖z k - z 0‖ := by
          have heq : z (k + 1) - z 0 = (z (k + 1) - z k) + (z k - z 0) := by abel
          rw [heq]; exact norm_add_le _ _
        have hstep_bd : ‖z (k + 1) - z k‖ ≤ Cd * ((1 / 2 : ℝ) ^ k * s₀) :=
          hstep_k.trans (mul_le_mul_of_nonneg_left hinf_k hCd_pos.le)
        calc
          ‖z (k + 1) - z 0‖ ≤ Cd * ((1 / 2 : ℝ) ^ k * s₀) +
              2 * Cd * (1 - (1 / 2 : ℝ) ^ k) * s₀ := by linarith
          _ = 2 * Cd * (1 - (1 / 2 : ℝ) ^ (k + 1)) * s₀ := by rw [pow_succ']; ring
      have hz_k1_ball1 : z (k + 1) ∈ Metric.ball zBar δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖z (k + 1) - zBar‖ ≤ ‖z (k + 1) - z 0‖ + s₀ := by
          have heq : z (k + 1) - zBar = (z (k + 1) - z 0) + (z 0 - zBar) := by abel
          rw [heq]; exact norm_add_le _ _
        have h1m : 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
        have hbd1 : 2 * Cd * (1 - (1 / 2 : ℝ) ^ (k + 1)) * s₀ ≤ 2 * Cd * s₀ := by
          have : 0 ≤ 2 * Cd * s₀ := by positivity
          nlinarith
        linarith [show (1 + 2 * Cd) * s₀ < (1 + 2 * Cd) * δtilde from
          mul_lt_mul_of_pos_left hs₀_lt (by positivity)]
      by_cases hrk1 : r (z (k + 1)) = 0
      · have hz2 : z (k + 2) = z (k + 1) := by
          change (if r (z (k + 1)) = 0 then z (k + 1) else _) = z (k + 1)
          exact ite_eq_left hrk1
        have hinf_0 : Metric.infDist (z (k + 1)) Z = 0 := Metric.infDist_zero_of_mem hrk1
        refine ⟨hinf_k1, hdiff_k1, hz_k1_ball1, ?_, ?_⟩
        · rw [hz2, sub_self, norm_zero, hinf_0, mul_zero]
        · rw [hz2, hinf_0, sq, mul_zero, mul_zero]
      · obtain ⟨hd_bd, _, hrzd_ub, harm⟩ := hstep (z (k + 1)) hz_k1_ball1 hrk1
        set dk1 := lmHilbertStep (fderiv ℝ r (z (k + 1))) (r (z (k + 1))) (‖r (z (k + 1))‖ ^ η)
        have hstepk1 : lmArmijoStepSize r σ ρ 1 (z (k + 1)) dk1 = 1 :=
          lmArmijoStepSize_eq_init harm.isArmijoStep
        have hz2_eq : z (k + 2) = z (k + 1) + dk1 := by
          change (if r (z (k + 1)) = 0 then z (k + 1) else
            z (k + 1) + lmArmijoStepSize r σ ρ 1 (z (k + 1)) dk1 • dk1) = _
          rw [ite_eq_right hrk1, hstepk1, one_smul]
        have hz2_ball0 : z (k + 2) ∈ Metric.ball zBar δ₀ := by
          rw [hz2_eq, Metric.mem_ball, dist_eq_norm]
          have htri : ‖(z (k + 1) + dk1) - zBar‖ ≤ ‖z (k + 1) - zBar‖ + ‖dk1‖ := by
            have heq : (z (k + 1) + dk1) - zBar = (z (k + 1) - zBar) + dk1 := by abel
            rw [heq]; exact norm_add_le _ _
          have hinf_le_s0 : Metric.infDist (z (k + 1)) Z ≤ s₀ := hinf_k1.trans
            (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
          have hinf_lt : Metric.infDist (z (k + 1)) Z < δ₁ :=
            hinf_le_s0.trans_lt (hs₀_lt.trans_le hδtilde_le_δ₁)
          have hd_lt : ‖dk1‖ < Cd * δ₁ := hd_bd.trans_lt (mul_lt_mul_of_pos_left hinf_lt hCd_pos)
          have hzk1_lt : ‖z (k + 1) - zBar‖ < δ₁ := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp hz_k1_ball1
          linarith [half_le_self hδ₀.le, hzk1_lt]
        have hinf2 : Metric.infDist (z (k + 2)) Z ≤ κ * Metric.infDist (z (k + 1)) Z ^ 2 := by
          rw [hz2_eq]
          have herr2 := herr (z (k + 1) + dk1) (hz2_eq ▸ hz2_ball0)
          calc
            Metric.infDist (z (k + 1) + dk1) Z ≤ ‖r (z (k + 1) + dk1)‖ / c :=
              (le_div_iff₀ hc).mpr (by linarith)
            _ ≤ (Cr * Metric.infDist (z (k + 1)) Z ^ 2) / c :=
              div_le_div_of_nonneg_right hrzd_ub hc.le
            _ = κ * Metric.infDist (z (k + 1)) Z ^ 2 := by dsimp [κ]; ring
        refine ⟨hinf_k1, hdiff_k1, hz_k1_ball1, ?_, hinf2⟩
        rw [hz2_eq, add_sub_cancel_left]; exact hd_bd
  have hzk_ball0 : ∀ k, z k ∈ Metric.ball zBar δ₀ := fun k ↦
    Metric.ball_subset_ball (hδ₁_half.trans (half_le_self hδ₀.le)) (hinv k).2.2.1
  have hdiff_seq : ∀ k, DifferentiableAt ℝ r (z k) := fun k ↦ hdiff (z k) (hzk_ball0 k)
  have hseq := lmArmijoSeq_isLMIterateSeq z₀ hdiff_seq hσ.2 hρ.1 hρ.2 zero_lt_one
  have hz0' : z₀ ∈ Metric.ball zBar δtilde' :=
    Metric.ball_subset_ball (min_le_right _ _) hz₀
  obtain ⟨_, _, _, zStar, hzStar_ball0, hr_zStar, hzStar_lim, hq_zStar, hq_Z⟩ := hconv hseq hz0'
  exact ⟨hzk_ball0, zStar, hzStar_ball0, hr_zStar, hzStar_lim, hq_zStar, hq_Z⟩

/-- $C^2$ corollary of Fan–Yuan's local Q-quadratic convergence theorem: `ContDiffAt ℝ 2 r zBar`
plus the local error bound on a neighborhood `ball zBar δ_eb` yields local Q-quadratic
convergence of Armijo LM iterates. -/
theorem fanYuan_quadratic_convergence_armijo_of_contDiffAt {r : E → F} {zBar : E}
    {δ_eb c η σ ρ : ℝ} (hzBar : r zBar = 0) (hr_c2 : ContDiffAt ℝ 2 r zBar)
    (hδ_eb : 0 < δ_eb)
    (herr : ∀ z ∈ Metric.ball zBar δ_eb, c * Metric.infDist z {w | r w = 0} ≤ ‖r z‖)
    (hc : 0 < c) (hη : η ∈ Set.Icc (1 : ℝ) 2) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ δtilde > 0, ∃ C_Q > 0, ∃ C_Z > 0, ∀ {z : ℕ → E} {d : ℕ → E} {γ : ℕ → ℝ},
      IsLMIterateSeq r η σ ρ 1 z d γ → z 0 ∈ Metric.ball zBar δtilde →
        (∀ k, z k ∈ Metric.ball zBar δ₀) ∧
        (∀ k, γ k = 1) ∧
        (∀ k, r (z k) ≠ 0 → IsStrictArmijoStep r (z k) (d k) σ 1) ∧
        ∃ zStar ∈ Metric.ball zBar δ₀, r zStar = 0 ∧ Tendsto z atTop (𝓝 zStar) ∧
          (∀ k, ‖z (k + 1) - zStar‖ ≤ C_Q * ‖z k - zStar‖ ^ 2) ∧
          (∀ k, Metric.infDist (z (k + 1)) {w | r w = 0} ≤
            C_Z * Metric.infDist (z k) {w | r w = 0} ^ 2) := by
  have hr_ev : ∀ᶠ z in 𝓝 zBar, ContDiffAt ℝ 2 r z := hr_c2.eventually (by norm_num)
  obtain ⟨δ_c2, hδ_c2_pos, hδ_c2⟩ := Metric.eventually_nhds_iff_ball.mp hr_ev
  have hf_c1 : ContDiffAt ℝ 1 (fderiv ℝ r) zBar := hr_c2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht_nhds, hK⟩ := hf_c1.exists_lipschitzOnWith
  obtain ⟨δ_lip, hδ_lip_pos, hδ_lip⟩ := Metric.eventually_nhds_iff_ball.mp ht_nhds
  let δ₀ : ℝ := min (min δ_eb δ_c2) δ_lip
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ_eb hδ_c2_pos) hδ_lip_pos
  have hdiff : ∀ z ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r z := fun z hz ↦
    (hδ_c2 z (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
      hz)).differentiableAt (by norm_num)
  have hlip : ∀ y ∈ Metric.ball zBar δ₀, ∀ z ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r y - fderiv ℝ r z‖ ≤ (K : ℝ) * ‖y - z‖ := fun y hy z hz ↦ by
    have hK_dist := hK.dist_le_mul y (hδ_lip y (Metric.ball_subset_ball (min_le_right _ _) hy))
      z (hδ_lip z (Metric.ball_subset_ball (min_le_right _ _) hz))
    simpa [dist_eq_norm] using hK_dist
  have herr₀ : ∀ z ∈ Metric.ball zBar δ₀, c * Metric.infDist z {w | r w = 0} ≤ ‖r z‖ :=
    fun z hz ↦ herr z (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)
  obtain ⟨δtilde, hδtilde_pos, C_Q, hCQ_pos, C_Z, hCZ_pos, hconv⟩ :=
    fanYuan_quadratic_convergence_armijo hzBar hδ₀_pos hdiff hlip hc herr₀ hη hσ hρ
  exact ⟨δ₀, hδ₀_pos, δtilde, hδtilde_pos, C_Q, hCQ_pos, C_Z, hCZ_pos, hconv⟩

/-- Nonsingular-Jacobian corollary: if `r` is $C^2$ at `zBar` with `r zBar = 0` and injective
`fderiv ℝ r zBar`, then Armijo LM iterates converge Q-quadratically to `zBar` (with uniqueness of
the limit zero on a small ball). -/
theorem fanYuan_quadratic_convergence_of_injective_fderiv {r : E → F} {zBar : E} {η σ ρ : ℝ}
    (hzBar : r zBar = 0) (hr_c2 : ContDiffAt ℝ 2 r zBar)
    (hinj : Function.Injective (fderiv ℝ r zBar))
    (hη : η ∈ Set.Icc (1 : ℝ) 2) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ δtilde > 0, ∃ C_Q > 0, ∀ {z : ℕ → E} {d : ℕ → E} {γ : ℕ → ℝ},
      IsLMIterateSeq r η σ ρ 1 z d γ → z 0 ∈ Metric.ball zBar δtilde →
        (∀ k, z k ∈ Metric.ball zBar δ₀) ∧
        (∀ k, γ k = 1) ∧
        (∀ k, r (z k) ≠ 0 → IsStrictArmijoStep r (z k) (d k) σ 1) ∧
        Tendsto z atTop (𝓝 zBar) ∧
        (∀ k, ‖z (k + 1) - zBar‖ ≤ C_Q * ‖z k - zBar‖ ^ 2) := by
  have hr_diff : DifferentiableAt ℝ r zBar := hr_c2.differentiableAt (by norm_num)
  obtain ⟨c, hc_pos, δ_eb, hδ_eb_pos, hnorm_bd⟩ :=
    localNormBound_of_injective_fderiv hr_diff hzBar (LinearMap.ker_eq_bot.mpr hinj)
  have herr' : ∀ z ∈ Metric.ball zBar δ_eb, c * ‖z - zBar‖ ≤ ‖r z‖ := hnorm_bd
  have hr_ev : ∀ᶠ z in 𝓝 zBar, ContDiffAt ℝ 2 r z := hr_c2.eventually (by norm_num)
  obtain ⟨δ_c2, hδ_c2_pos, hδ_c2⟩ := Metric.eventually_nhds_iff_ball.mp hr_ev
  have hf_c1 : ContDiffAt ℝ 1 (fderiv ℝ r) zBar := hr_c2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht_nhds, hK⟩ := hf_c1.exists_lipschitzOnWith
  obtain ⟨δ_lip, hδ_lip_pos, hδ_lip⟩ := Metric.eventually_nhds_iff_ball.mp ht_nhds
  let δ₁ : ℝ := min δ_eb (min δ_c2 δ_lip)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_eb_pos (lt_min hδ_c2_pos hδ_lip_pos)
  have hdiff₁ : ∀ z ∈ Metric.ball zBar δ₁, DifferentiableAt ℝ r z := fun z hz ↦
    (hδ_c2 z (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
      hz)).differentiableAt (by norm_num)
  have hlip₁ : ∀ y ∈ Metric.ball zBar δ₁, ∀ z ∈ Metric.ball zBar δ₁,
      ‖fderiv ℝ r y - fderiv ℝ r z‖ ≤ (K : ℝ) * ‖y - z‖ := fun y hy z hz ↦ by
    have hK_dist := hK.dist_le_mul y
      (hδ_lip y (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy))
      z (hδ_lip z (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz))
    simpa [dist_eq_norm] using hK_dist
  have herr₁ : ∀ z ∈ Metric.ball zBar δ₁, c * Metric.infDist z {w | r w = 0} ≤ ‖r z‖ := by
    intro z hz
    have hinf : Metric.infDist z {w | r w = 0} ≤ ‖z - zBar‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := z) (s := {w | r w = 0}) hzBar
    exact (mul_le_mul_of_nonneg_left hinf hc_pos.le).trans
      (herr' z (Metric.ball_subset_ball (min_le_left _ _) hz))
  obtain ⟨δtilde', hδtilde'_pos, C_Q', hCQ'_pos, _, _, hconv'⟩ :=
    fanYuan_quadratic_convergence_armijo hzBar hδ₁_pos hdiff₁ hlip₁ hc_pos herr₁ hη hσ hρ
  refine ⟨δ₁, hδ₁_pos, δtilde', hδtilde'_pos, C_Q', hCQ'_pos, fun hseq hz0 ↦ ?_⟩
  obtain ⟨hzk, hγ, harm, zStar, hzStar_ball, hr_zStar, hzStar_lim, hquad, _⟩ := hconv' hseq hz0
  have hzStar_eq : zStar = zBar := by
    have hbd := herr' zStar (Metric.ball_subset_ball (min_le_left _ _) hzStar_ball)
    rw [hr_zStar, norm_zero] at hbd
    have hle0 : ‖zStar - zBar‖ ≤ 0 := le_of_mul_le_mul_left (by simpa using hbd) hc_pos
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
  subst hzStar_eq
  exact ⟨hzk, hγ, harm, hzStar_lim, hquad⟩

end FanYuan

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Singular-Jacobian residual map `r (x, y) = (x + y^2, 0)` on `EuclideanSpace ℝ (Fin 2)` whose
zero set is `{(-t^2, t) | t : ℝ}` and whose Jacobian has rank `1 < 2` everywhere. -/
@[expose] noncomputable def rankDeficientResidual (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.ofLp 0 + (z.ofLp 1) ^ 2, 0]

private lemma rankDeficientResidual_zero :
    rankDeficientResidual (WithLp.toLp 2 ![0, 0]) = 0 := by
  ext i; fin_cases i <;> simp [rankDeficientResidual]

private lemma rankDeficientResidual_contDiff : ContDiff ℝ 2 rankDeficientResidual := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq : rankDeficientResidual = fun z ↦
      e (fun i : Fin 2 ↦ if i = 0 then L0 z + (L1 z) ^ 2 else 0) := by
    ext z i
    fin_cases i <;> simp [rankDeficientResidual, e, L0, L1]
  rw [heq]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using L0.contDiff.add (L1.contDiff.pow 2)
  · simpa using contDiff_const

private lemma rankDeficientResidual_fderiv_not_injective :
    ¬ Function.Injective (fderiv ℝ rankDeficientResidual (WithLp.toLp 2 ![0, 0])) := by
  let z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he2_ne : e2 ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp [e2] at h1
  have hline : HasDerivAt (fun t : ℝ ↦ rankDeficientResidual (z0 + t • e2)) 0 0 := by
    let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t ^ 2) • v0
    have hg_eq : (fun t : ℝ ↦ rankDeficientResidual (z0 + t • e2)) = g := by
      ext t i
      fin_cases i <;> simp [rankDeficientResidual, z0, e2, v0, g]
    rw [hg_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa [g] using hd.smul_const v0
  have hdiff := (rankDeficientResidual_contDiff.contDiffAt (x := z0)).differentiableAt (by norm_num)
  have hray : HasDerivAt (fun t : ℝ ↦ z0 + t • e2) e2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e2).const_add z0
  have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ rankDeficientResidual (z0 + t • e2))
      ((fderiv ℝ rankDeficientResidual z0) e2) 0 := by
    have hf' : HasFDerivAt rankDeficientResidual (fderiv ℝ rankDeficientResidual z0)
        (z0 + (0 : ℝ) • e2) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf' hray
  have hcomp := hcomp_deriv.unique hline
  intro hinj
  exact he2_ne (hinj (hcomp.trans (map_zero _).symm))

/-- **Singular-Jacobian rank-deficient witness** on `EuclideanSpace ℝ (Fin 2)`: for
`rankDeficientResidual (x, y) = (x + y^2, 0)` at `(0, 0)`, the Jacobian is singular (rank `1 < 2`),
yet the local error bound `c * infDist z Z ≤ ‖r z‖` holds on `ball 0 (1 / 2)` with `c = 1`,
yielding full Fan–Yuan Q-quadratic convergence of Armijo LM iterates with `η = 1`. -/
private theorem fanYuan_rankDeficient_witness :
    let z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    rankDeficientResidual z0 = 0 ∧
    ¬ Function.Injective (fderiv ℝ rankDeficientResidual z0) ∧
    ∃ δtilde > 0, ∃ C_Q > 0, ∃ C_Z > 0, ∀ z₀ ∈ Metric.ball z0 δtilde,
      let z := lmArmijoSeq rankDeficientResidual 1 (1 / 4) (1 / 2) 1 z₀
      ∃ zStar ∈ Metric.ball z0 (1 / 2), rankDeficientResidual zStar = 0 ∧
        Tendsto z atTop (𝓝 zStar) ∧
        (∀ k, ‖z (k + 1) - zStar‖ ≤ C_Q * ‖z k - zStar‖ ^ 2) ∧
        (∀ k, Metric.infDist (z (k + 1)) {w | rankDeficientResidual w = 0} ≤
          C_Z * Metric.infDist (z k) {w | rankDeficientResidual w = 0} ^ 2) := by
  let z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  refine ⟨rankDeficientResidual_zero, rankDeficientResidual_fderiv_not_injective, ?_⟩
  have herr : ∀ z ∈ Metric.ball z0 (1 / 2),
      1 * Metric.infDist z {w | rankDeficientResidual w = 0} ≤ ‖rankDeficientResidual z‖ := by
    intro z _
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(z.ofLp 1) ^ 2, z.ofLp 1]
    have hwZ : rankDeficientResidual w = 0 := by
      ext i; fin_cases i <;> simp [rankDeficientResidual, w]
    have hinf : Metric.infDist z {u | rankDeficientResidual u = 0} ≤ dist z w :=
      Metric.infDist_le_dist_of_mem hwZ
    have hdist_eq : dist z w = ‖rankDeficientResidual z‖ := by
      rw [dist_eq_norm]
      have hsq : ‖z - w‖ ^ 2 = ‖rankDeficientResidual z‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, rankDeficientResidual, w, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      nlinarith [norm_nonneg (z - w), norm_nonneg (rankDeficientResidual z)]
    linarith
  have hc2 := rankDeficientResidual_contDiff.contDiffAt (x := z0)
  have hf_c1 : ContDiffAt ℝ 1 (fderiv ℝ rankDeficientResidual) z0 :=
    hc2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht_nhds, hK⟩ := hf_c1.exists_lipschitzOnWith
  obtain ⟨δ_lip, hδ_lip_pos, hδ_lip⟩ := Metric.eventually_nhds_iff_ball.mp ht_nhds
  let δm : ℝ := min (1 / 2) δ_lip
  have hδm_pos : 0 < δm := lt_min (by norm_num) hδ_lip_pos
  have hdiffm : ∀ z ∈ Metric.ball z0 δm, DifferentiableAt ℝ rankDeficientResidual z :=
    fun z _ ↦ rankDeficientResidual_contDiff.differentiable (by norm_num) z
  have hlipm : ∀ y ∈ Metric.ball z0 δm, ∀ z ∈ Metric.ball z0 δm,
      ‖fderiv ℝ rankDeficientResidual y - fderiv ℝ rankDeficientResidual z‖ ≤ (K : ℝ) * ‖y - z‖ :=
    fun y hy z hz ↦ by
      have hK_dist := hK.dist_le_mul y (hδ_lip y (Metric.ball_subset_ball (min_le_right _ _) hy))
        z (hδ_lip z (Metric.ball_subset_ball (min_le_right _ _) hz))
      simpa [dist_eq_norm] using hK_dist
  have herrm : ∀ z ∈ Metric.ball z0 δm,
      1 * Metric.infDist z {w | rankDeficientResidual w = 0} ≤ ‖rankDeficientResidual z‖ :=
    fun z hz ↦ herr z (Metric.ball_subset_ball (min_le_left _ _) hz)
  obtain ⟨δt, hδt_pos, CQ', hCQ'_pos, CZ', hCZ'_pos, hex⟩ :=
    exists_isLMIterateSeq_of_fanYuan rankDeficientResidual_zero hδm_pos hdiffm hlipm zero_lt_one
      herrm (η := 1) (σ := 1 / 4) (ρ := 1 / 2)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨δt, hδt_pos, CQ', hCQ'_pos, CZ', hCZ'_pos, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨_, zStar, hzStar_ball, hr_zStar, hzStar_lim, hq1, hq2⟩ := hex z₀ hz₀
  exact ⟨zStar, Metric.ball_subset_ball (min_le_left _ _) hzStar_ball, hr_zStar, hzStar_lim,
    hq1, hq2⟩

/-- Quadratic scalar residual `r x = x ^ 2` on `ℝ`, whose local error bound fails near `0` and
causes LM iterates (`η = 1`) to converge only linearly with ratio `1 / 2`. -/
@[expose] def sqResidual (x : ℝ) : ℝ := x ^ 2

/-- Definitional equality for `PaperLib.Optimization.sqResidual`. -/
lemma sqResidual_def (x : ℝ) : sqResidual x = x ^ 2 := rfl

@[simp, grind =]
lemma sqResidual_apply (x : ℝ) : sqResidual x = x ^ 2 := rfl

private lemma hasDerivAt_sqResidual (x : ℝ) : HasDerivAt sqResidual (2 * x) x := by
  change HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x
  simpa [pow_one] using hasDerivAt_pow 2 x

private lemma fderiv_sqResidual (x : ℝ) :
    fderiv ℝ sqResidual x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
  ext
  rw [(hasDerivAt_sqResidual x).hasFDerivAt.fderiv]
  simp [smul_eq_mul]

/-- Sharpness witness for the local error bound: `sqResidual x = x ^ 2` violates
`c * infDist x {0} ≤ |x ^ 2|` on every open ball around `0`. -/
theorem not_localErrorBound_sqResidual :
    ¬ ∃ c > 0, ∃ δ > 0, ∀ x ∈ Metric.ball (0 : ℝ) δ,
      c * Metric.infDist x {w | sqResidual w = 0} ≤ ‖sqResidual x‖ := by
  rintro ⟨c, hc, δ, hδ, hbd⟩
  have hZ : {w : ℝ | sqResidual w = 0} = ({0} : Set ℝ) := by
    ext w; simp [sqResidual]
  let x : ℝ := min (δ / 2) (c / 2)
  have hx_pos : 0 < x := lt_min (half_pos hδ) (half_pos hc)
  have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 := hbd x hx_ball
  rw [hZ, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hx_pos,
    sqResidual_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)] at h1
  have h2 : c ≤ x := le_of_mul_le_mul_right (by linarith [sq x]) hx_pos
  have hx_le : x ≤ c / 2 := min_le_right _ _
  linarith

/-- Sharpness witness for quadratic convergence: on `sqResidual x = x ^ 2` with `η = 1`, `σ = 1/4`,
`ρ = 1/2`, starting at `z₀ > 0`, the exact Armijo LM trajectory has `d k = -(2 / 5) * z k` and
`z (k + 1) = (3 / 5) * z k` (linear convergence with ratio `3 / 5`, failing Q-quadratic convergence
since the local error bound fails). -/
theorem isLMIterateSeq_sqResidual_linear {z₀ : ℝ} (hz0 : 0 < z₀) :
    let z : ℕ → ℝ := fun k ↦ (3 / 5 : ℝ) ^ k * z₀
    let d : ℕ → ℝ := fun k ↦ -((2 / 5 : ℝ) * z k)
    let γ : ℕ → ℝ := fun _ ↦ 1
    IsLMIterateSeq sqResidual 1 (1 / 4) (1 / 2) 1 z d γ ∧
    (∀ k, z (k + 1) = (3 / 5 : ℝ) * z k) ∧
    ¬ ∃ C_Q > 0, ∀ k, ‖z (k + 1) - 0‖ ≤ C_Q * ‖z k - 0‖ ^ 2 := by
  intro z d γ
  have hzk_pos : ∀ k, 0 < z k := fun k ↦ mul_pos (pow_pos (by norm_num) k) hz0
  have hseq : IsLMIterateSeq sqResidual 1 (1 / 4) (1 / 2) 1 z d γ := by
    intro k
    have hadj_val : (fderiv ℝ sqResidual (z k)).adjoint =
        (2 * z k) • ContinuousLinearMap.id ℝ ℝ := by
      rw [fderiv_sqResidual (z k)]
      exact LinearMap.IsSymmetric.clm_adjoint_eq fun u v ↦ by
        simp [smul_eq_mul]; ring
    constructor
    · intro hr0
      have hk0 : z k = 0 := by simpa [sqResidual] using hr0
      exact absurd hk0 (hzk_pos k).ne'
    · intro hrne
      have hd_eq : d k = lmHilbertStep (fderiv ℝ sqResidual (z k)) (sqResidual (z k))
          (‖sqResidual (z k)‖ ^ (1 : ℝ)) := by
        have hlam : 0 < ‖sqResidual (z k)‖ ^ (1 : ℝ) :=
          Real.rpow_pos_of_pos (norm_pos_iff.mpr hrne) 1
        refine lmHilbertStep_eq_of_apply hlam ?_
        have hlam_val : ‖sqResidual (z k)‖ ^ (1 : ℝ) = (z k) ^ 2 := by
          rw [Real.rpow_one, sqResidual_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rw [lmHilbertOp_apply, hadj_val, fderiv_sqResidual (z k), hlam_val]
        simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
          id_eq, smul_eq_mul, sqResidual_apply]
        dsimp [d]
        ring
      have harm0 : IsArmijoStep sqResidual (z k) (d k) (1 / 4) ((1 / 2) ^ 0 * 1) := by
        rw [pow_zero, one_mul, isArmijoStep_iff, one_smul]
        have hadj_apply : (fderiv ℝ sqResidual (z k)).adjoint (sqResidual (z k)) =
            2 * (z k) ^ 3 := by
          rw [hadj_val]
          simp [smul_eq_mul, sqResidual_apply]
          ring
        rw [hadj_apply, sqResidual_apply, sqResidual_apply]
        dsimp [d]
        rw [show z k + -(2 / 5 * z k) = (3 / 5 : ℝ) * z k by ring]
        simp only [starRingEnd_apply, star_trivial,
          abs_of_nonneg (sq_nonneg ((3 / 5 : ℝ) * z k)), abs_of_nonneg (sq_nonneg (z k))]
        nlinarith [pow_nonneg (hzk_pos k).le 4]
      have hz_next : z (k + 1) = z k + γ k • d k := by
        change z (k + 1) = z k + (1 : ℝ) * d k
        dsimp [z, d]; rw [pow_succ']; ring
      refine ⟨hd_eq, ⟨0, harm0, fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_⟩, hz_next⟩
      dsimp [γ]
      ring
  refine ⟨hseq, fun k ↦ by dsimp [z]; rw [pow_succ']; ring, ?_⟩
  rintro ⟨C_Q, hCQ_pos, hbd⟩
  have hlim : Tendsto (fun k ↦ (3 / 5 : ℝ) ^ k * z₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 / 5 : ℝ) < 1)).mul_const z₀
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 4)
    hCQ_pos))).exists
  have hk_bd := hbd k
  have hk_pos := hzk_pos k
  have hstep : z (k + 1) = (3 / 5 : ℝ) * z k := by dsimp [z]; rw [pow_succ']; ring
  rw [hstep, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) hk_pos), abs_of_pos hk_pos] at hk_bd
  have h1 : 3 / 5 ≤ C_Q * z k := by nlinarith
  have h2 : C_Q * z k < 1 / 4 := by
    have := mul_lt_mul_of_pos_left hk hCQ_pos
    rwa [mul_div_cancel₀ _ hCQ_pos.ne'] at this
  linarith

end Witnesses

end PaperLib.Optimization
