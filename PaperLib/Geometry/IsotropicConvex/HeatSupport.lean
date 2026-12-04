module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.IsotropicConvex.GaussianHeatFlow
public import PaperLib.Geometry.IsotropicConvex.Isotropic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Volume-Contraction Divergence Bounds and Heat-Flow Mean-Width Inequalities

Coordinate-free theory connecting the Gaussian heat semigroup (`GaussianHeatFlow`) to convex
bodies: Hahn–Banach dual characterization of convex body membership, inclusion of the
heat-smoothed support function gradient $\nabla (P_s h_K)(x) \in K$, an unconditional Jacobian
volume-contraction bound on the integrated divergence of $C^1$ self-maps of compact convex sets,
and Bizeul's heat-flow Gaussian mean-width inequality comparing the Gaussian mean width of a
convex body to its average support function over the body.

## Main declarations

- **Support-function smoothing (`ConvexBody`)**:
  `ConvexBody.mem_iff_forall_inner_le_innerSupportFun`,
  `ConvexBody.gradient_gaussianHeatSemigroup_innerSupportFun_mem`.
- **Volume-contraction divergence bound (`Convex`)**:
  `Convex.integral_trace_fderiv_le_of_mapsTo`.
- **Gaussian mean-width inequality (`ConvexBody`)**:
  `ConvexBody.sq_integral_innerSupportFun_stdGaussian_le`,
  `ConvexBody.sq_integral_innerSupportFun_stdGaussian_le_sub_barycenter`.
- **One-dimensional evaluations (`ConvexBody`)**:
  `ConvexBody.integral_innerSupportFun_closedBall_zero_one_real_stdGaussian`,
  `ConvexBody.average_innerSupportFun_closedBall_zero_one_real`.
-/

public section

open Set MeasureTheory Filter
open scoped Pointwise RealInnerProductSpace Topology

/-! ### 1. Support-function gradient membership -/

namespace ConvexBody

section DualChar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Hahn–Banach dual characterization of membership in a convex body in a finite-dimensional real
inner product space: `x ∈ K` if and only if `⟪x, v⟫ ≤ K.innerSupportFun v` for all `v ∈ E`. -/
theorem mem_iff_forall_inner_le_innerSupportFun {K : ConvexBody E} {x : E} :
    x ∈ (K : Set E) ↔ ∀ v : E, ⟪x, v⟫ ≤ K.innerSupportFun v := by
  refine ⟨fun hx v ↦ K.inner_le_innerSupportFun v hx, fun hle ↦ ?_⟩
  let S : ConvexBody E :=
    ⟨{x}, convex_singleton x, isCompact_singleton, singleton_nonempty x⟩
  have hSK : S ≤ K := ConvexBody.le_iff_forall_supportFun_le.mpr fun f ↦ by
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    have hf : f = InnerProductSpace.toDual ℝ E v :=
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
    have hS : S.supportFun f = f x := by
      rw [ConvexBody.supportFun_def]
      change sSup (f '' {x}) = f x
      rw [image_singleton, csSup_singleton]
    rw [hS, hf, ← K.innerSupportFun_eq_supportFun_toDual v,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
    exact hle v
  exact hSK (mem_singleton x)

private lemma innerSupportFun_add_le (K : ConvexBody E) (u v : E) :
    K.innerSupportFun (u + v) ≤ K.innerSupportFun u + K.innerSupportFun v := by
  rw [K.innerSupportFun_eq_supportFun_toDual, K.innerSupportFun_eq_supportFun_toDual,
    K.innerSupportFun_eq_supportFun_toDual, map_add]
  exact K.supportFun_add_le _ _

private lemma abs_innerSupportFun_sub_le (K : ConvexBody E) (u v : E) :
    |K.innerSupportFun u - K.innerSupportFun v| ≤ sSup ((‖·‖) '' (K : Set E)) * ‖u - v‖ := by
  rw [K.innerSupportFun_eq_supportFun_toDual, K.innerSupportFun_eq_supportFun_toDual]
  simpa [← map_sub, LinearIsometryEquiv.norm_map] using
    K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E u) (InnerProductSpace.toDual ℝ E v)

private lemma continuous_innerSupportFun (K : ConvexBody E) :
    Continuous K.innerSupportFun :=
  (LipschitzWith.of_dist_le_mul (K := ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩)
    fun u v ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact abs_innerSupportFun_sub_le K u v).continuous

private lemma abs_innerSupportFun_le (K : ConvexBody E) (u : E) :
    |K.innerSupportFun u| ≤ sSup ((‖·‖) '' (K : Set E)) * (1 + ‖u‖) := by
  have h1 := abs_innerSupportFun_sub_le K u 0
  rw [K.innerSupportFun_zero, sub_zero, sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) K.sSup_norm_image_nonneg)

end DualChar

section GradientMem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_innerSupportFun_comp_stdGaussian (K : ConvexBody E) (s : ℝ) (x : E) :
    Integrable (fun y : E ↦ K.innerSupportFun (x + Real.sqrt s • y))
      (ProbabilityTheory.stdGaussian E) := by
  let R := sSup ((‖·‖) '' (K : Set E))
  have hR : 0 ≤ R := K.sSup_norm_image_nonneg
  have hnorm_int : Integrable (fun y : E ↦ ‖y‖) (ProbabilityTheory.stdGaussian E) :=
    ProbabilityTheory.IsGaussian.integrable_id.norm
  have hdom : Integrable (fun y : E ↦ R * (1 + ‖x‖) + (R * Real.sqrt s) * ‖y‖)
      (ProbabilityTheory.stdGaussian E) :=
    (integrable_const _).add (hnorm_int.const_mul _)
  refine hdom.mono'
    ((continuous_innerSupportFun K).comp
      (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |K.innerSupportFun (x + Real.sqrt s • y)|
      ≤ R * (1 + ‖x + Real.sqrt s • y‖) := abs_innerSupportFun_le K _
    _ ≤ R * (1 + (‖x‖ + Real.sqrt s * ‖y‖)) := by
        gcongr
        calc ‖x + Real.sqrt s • y‖ ≤ ‖x‖ + ‖Real.sqrt s • y‖ := norm_add_le _ _
          _ = ‖x‖ + Real.sqrt s * ‖y‖ := by
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
    _ = R * (1 + ‖x‖) + (R * Real.sqrt s) * ‖y‖ := by ring

/-- For any convex body `K : ConvexBody E`, positive time `s > 0`, and point `x : E`, the gradient
of the heat-smoothed support function `P_s h_K` at `x` lies in `K`. -/
theorem gradient_gaussianHeatSemigroup_innerSupportFun_mem (K : ConvexBody E)
    {s : ℝ} (hs : 0 < s) (x : E) :
    gradient (ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun) x ∈ (K : Set E) := by
  rw [mem_iff_forall_inner_le_innerSupportFun]
  intro v
  have hgrad := ProbabilityTheory.hasGradientAt_gaussianHeatSemigroup hs
    (continuous_innerSupportFun K).aestronglyMeasurable K.sSup_norm_image_nonneg
    (abs_innerSupportFun_le K) x
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun (x + t • v))
      ⟪gradient (ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun) x, v⟫ (0 : ℝ) := by
    have hgrad0 : HasFDerivAt (ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun)
        (InnerProductSpace.toDual ℝ E
          (gradient (ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun) x))
        (x + (0 : ℝ) • v) := by
      simpa [hgrad.gradient] using hgrad.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad0.comp_hasDerivAt (0 : ℝ) hline
  have htend := hcomp.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun (x + (0 + t) • v) -
        ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun (x + (0 : ℝ) • v)) ≤
      K.innerSupportFun v := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hsub : ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun (x + t • v) ≤
        ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun x +
          t * K.innerSupportFun v := by
      have hpt : ∀ y : E,
          K.innerSupportFun (x + t • v + Real.sqrt s • y) ≤
            K.innerSupportFun (x + Real.sqrt s • y) + t * K.innerSupportFun v := fun y ↦ by
        rw [show x + t • v + Real.sqrt s • y = (x + Real.sqrt s • y) + t • v by abel]
        exact (innerSupportFun_add_le K _ _).trans_eq
          (by rw [K.innerSupportFun_smul_of_nonneg v ht_pos.le])
      rw [ProbabilityTheory.gaussianHeatSemigroup_def, ProbabilityTheory.gaussianHeatSemigroup_def]
      calc ∫ y, K.innerSupportFun (x + t • v + Real.sqrt s • y)
              ∂(ProbabilityTheory.stdGaussian E)
          ≤ ∫ y, (K.innerSupportFun (x + Real.sqrt s • y) + t * K.innerSupportFun v)
              ∂(ProbabilityTheory.stdGaussian E) :=
            integral_mono (integrable_innerSupportFun_comp_stdGaussian K s (x + t • v))
              ((integrable_innerSupportFun_comp_stdGaussian K s x).add (integrable_const _)) hpt
        _ = (∫ y, K.innerSupportFun (x + Real.sqrt s • y) ∂(ProbabilityTheory.stdGaussian E)) +
              t * K.innerSupportFun v := by
            rw [integral_add (integrable_innerSupportFun_comp_stdGaussian K s x)
              (integrable_const _), integral_const]
            simp
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_le_iff₀ ht_pos]
    linarith
  exact le_of_tendsto htend hbound

end GradientMem

end ConvexBody

/-! ### 2. Volume-contraction divergence bound for `C¹` self-maps -/

namespace Convex

section DivergenceBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma prod_one_erase_eq_zero_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1)
    (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin n) (Fin n) ℝ) (σ j) j = 0 := by
  have hex : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
    by_contra hall
    push Not at hall
    apply hσ
    refine Equiv.ext fun k ↦ ?_
    by_cases hki : k = i
    · subst hki
      by_contra hsi
      have hfix : σ (σ k) = σ k := hall (σ k) (Finset.mem_erase.mpr ⟨hsi, Finset.mem_univ _⟩)
      exact hsi (σ.injective hfix)
    · exact hall k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
  obtain ⟨j, hj, hne⟩ := hex
  refine Finset.prod_eq_zero hj ?_
  simp [hne]

private lemma hasDerivAt_matrix_det_one_add_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 + r • M).det)
      (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          ∑ i : Fin n,
            (∏ j ∈ Finset.univ.erase i, (1 + t • M) (σ j) j) * M (σ i) i) t := by
  have hdet : (fun r : ℝ ↦ (1 + r • M).det) = fun r : ℝ ↦
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (1 + r • M) (σ i) i := by
    ext r
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine HasDerivAt.fun_sum fun σ _ ↦ ?_
  refine (HasDerivAt.fun_finsetProd fun i _ ↦ ?_).const_mul _
  have hentry : (fun r : ℝ ↦ (1 + r • M) (σ i) i) =
      fun r : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + r * M (σ i) i :=
    funext fun r ↦ by simp
  rw [hentry]
  simpa using (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i)).fun_add
    ((hasDerivAt_id t).mul_const (M (σ i) i))

private lemma det_deriv_at_zero_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          ∑ i : Fin n,
            (∏ j ∈ Finset.univ.erase i, (1 + (0 : ℝ) • M) (σ j) j) * M (σ i) i) = M.trace := by
  simp only [zero_smul, add_zero]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [Matrix.trace, Matrix.diag, Matrix.one_apply]
  · intro σ _ hσ
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [prod_one_erase_eq_zero_of_ne_one hσ i, zero_mul],
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Volume-contraction divergence bound**: for any compact convex set `K ⊆ E` and any
continuously differentiable self-map `g : E → E` sending `K` into `K`, the integral of the
divergence `LinearMap.trace ℝ E (fderiv ℝ g x).toLinearMap` over `K` is at most
`(Module.finrank ℝ E : ℝ) * volume.real K`.

Proved directly without smooth-boundary approximation or the divergence theorem, via the
Jacobian change-of-variables formula applied to the injective perturbations
`x ↦ (1 - t) • x + t • g x` for small `t > 0`. -/
theorem integral_trace_fderiv_le_of_mapsTo {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) {g : E → E} (hg : ContDiff ℝ 1 g) (hmaps : MapsTo g K K) :
    ∫ x in K, LinearMap.trace ℝ E (fderiv ℝ g x).toLinearMap ≤
      (Module.finrank ℝ E : ℝ) * volume.real K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp
  have hfd_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨x_max, _, hx_max⟩ := hK_cpt.exists_isMaxOn hK_ne hfd_cont.norm.continuousOn
  let L : ℝ := ‖fderiv ℝ g x_max‖
  have hL : 0 ≤ L := norm_nonneg _
  have hDg_le : ∀ x ∈ K, ‖fderiv ℝ g x‖ ≤ L := fun x hx ↦ hx_max hx
  have hLip : ∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ L * ‖x - y‖ := fun x hx y hy ↦
    hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hg.differentiable one_ne_zero z) hDg_le hy hx
  let A : E → E →L[ℝ] E := fun x ↦ fderiv ℝ g x - ContinuousLinearMap.id ℝ E
  let b := (stdOrthonormalBasis ℝ E).toBasis
  let M : E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun x ↦ LinearMap.toMatrix b b (A x).toLinearMap
  have hA_cont : Continuous A := hfd_cont.sub continuous_const
  have hM_entry_cont : ∀ i j, Continuous (fun x : E ↦ M x i j) := fun i j ↦ by
    have heq : (fun x : E ↦ M x i j) = fun x : E ↦
        ⟪stdOrthonormalBasis ℝ E i, A x (stdOrthonormalBasis ℝ E j)⟫ := by
      ext x
      simp only [M, b, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    rw [heq]
    exact continuous_const.inner
      ((ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E j)).continuous.comp hA_cont)
  let F : ℝ → E → ℝ := fun t x ↦ (1 + t • M x).det
  let F' : ℝ → E → ℝ := fun t x ↦
    ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
      (Equiv.Perm.sign σ : ℝ) *
        ∑ i : Fin (Module.finrank ℝ E),
          (∏ j ∈ Finset.univ.erase i, (1 + t • M x) (σ j) j) * M x (σ i) i
  have hF_det : ∀ t x, F t x = (ContinuousLinearMap.id ℝ E + t • A x).det := fun t x ↦ by
    change (1 + t • LinearMap.toMatrix b b (A x).toLinearMap).det =
      LinearMap.det (ContinuousLinearMap.id ℝ E + t • A x).toLinearMap
    rw [← LinearMap.det_toMatrix b]
    simp
  have hF_cont : ∀ t, Continuous (F t) := fun t ↦ by
    have hdet : F t = fun x ↦ ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i, (1 + t • M x) (σ i) i := by
      ext x; simp only [F, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet]
    have hterm : ∀ σ : Equiv.Perm (Fin (Module.finrank ℝ E)), ∀ i,
        Continuous (fun x ↦ (1 + t • M x) (σ i) i) := fun σ i ↦ by
      have heq : (fun x ↦ (1 + t • M x) (σ i) i) =
          fun x ↦ (1 : Matrix _ _ ℝ) (σ i) i + t * M x (σ i) i := funext fun x ↦ by simp
      rw [heq]
      exact continuous_const.add (continuous_const.mul (hM_entry_cont (σ i) i))
    fun_prop
  have hF'_joint : Continuous (fun p : ℝ × E ↦ F' p.1 p.2) := by
    have hterm : ∀ σ : Equiv.Perm (Fin (Module.finrank ℝ E)), ∀ j,
        Continuous (fun p : ℝ × E ↦ (1 + p.1 • M p.2) (σ j) j) := fun σ j ↦ by
      have heq : (fun p : ℝ × E ↦ (1 + p.1 • M p.2) (σ j) j) =
          fun p : ℝ × E ↦ (1 : Matrix _ _ ℝ) (σ j) j + p.1 * M p.2 (σ j) j :=
        funext fun p ↦ by simp
      rw [heq]
      exact continuous_const.add (continuous_fst.mul ((hM_entry_cont (σ j) j).comp continuous_snd))
    have hM2 : ∀ i j, Continuous (fun p : ℝ × E ↦ M p.2 i j) := fun i j ↦
      (hM_entry_cont i j).comp continuous_snd
    dsimp only [F']
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) 1 |>.prod hK_cpt).exists_bound_of_continuousOn
    hF'_joint.continuousOn
  have hψ_deriv : HasDerivAt (fun t : ℝ ↦ ∫ x in K, F t x)
      (∫ x in K, F' 0 x) 0 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont 0).continuousOn.integrableOn_compact hK_cpt)
    (hF'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hK_cpt.measurableSet] with x hx t ht
      exact hB (t, x) ⟨Metric.ball_subset_closedBall ht, hx⟩)
    (integrableOn_const hK_cpt.measure_lt_top.ne)
    (ae_of_all _ fun x t _ ↦ hasDerivAt_matrix_det_one_add_smul (M x) t)).2
  have hψ_zero : ∫ x in K, F 0 x = volume.real K := by
    simp [F]
  have hψ_le : ∀ᶠ t : ℝ in 𝓝[>] 0, ∫ x in K, F t x ≤ volume.real K := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + L))] with t ht
    have ht_pos : 0 < t := ht.1
    have htL : t * (1 + L) < 1 := by
      have hmul := mul_lt_mul_of_pos_right ht.2 (by linarith : (0 : ℝ) < 1 + L)
      rwa [inv_mul_cancel₀ (by linarith : (1 + L : ℝ) ≠ 0)] at hmul
    have ht1 : t < 1 := by nlinarith
    let Φ : E → E := fun x ↦ (1 - t) • x + t • g x
    have hΦ_maps : Φ '' K ⊆ K := by
      rintro _ ⟨x, hx, rfl⟩
      exact hK_conv hx (hmaps hx) (by linarith) ht_pos.le (by ring)
    have hΦ_inj : InjOn Φ K := fun x hx y hy hxy ↦ by
      have hdiff : Φ x - Φ y = (1 - t) • (x - y) + t • (g x - g y) := by
        simp only [Φ, smul_sub]; abel
      have hnorm : (1 - t - t * L) * ‖x - y‖ ≤ ‖Φ x - Φ y‖ := by
        have h1 : ‖(1 - t) • (x - y)‖ - ‖t • (g x - g y)‖ ≤ ‖Φ x - Φ y‖ := by
          rw [hdiff]
          have := norm_sub_le ((1 - t) • (x - y) + t • (g x - g y)) (t • (g x - g y))
          simpa [add_sub_cancel_right] using this
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg ht_pos.le] at h1
        nlinarith [hLip x hx y hy]
      rw [hxy, sub_self, norm_zero] at hnorm
      have hxy0 : ‖x - y‖ = 0 :=
        le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hxy0)
    have hΦ_deriv : ∀ x ∈ K, HasFDerivWithinAt Φ (ContinuousLinearMap.id ℝ E + t • A x) K x := by
      intro x _
      have h1 : HasFDerivAt Φ
          ((1 - t) • ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x) x :=
        ((hasFDerivAt_id x).const_smul (1 - t)).add
          ((hg.differentiable one_ne_zero x).hasFDerivAt.const_smul t)
      convert h1.hasFDerivWithinAt using 1
      ext v
      simp only [A, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_sub,
        sub_smul, one_smul]
      abel
    have hjac := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure E)
      hK_cpt.measurableSet hΦ_deriv hΦ_inj
    have hint_abs : IntegrableOn (fun x ↦ |(ContinuousLinearMap.id ℝ E + t • A x).det|) K := by
      have heq : (fun x ↦ |(ContinuousLinearMap.id ℝ E + t • A x).det|) = fun x ↦ |F t x| :=
        funext fun x ↦ congrArg abs (hF_det t x).symm
      rw [heq]
      exact (hF_cont t).abs.continuousOn.integrableOn_compact hK_cpt
    have hle_abs : ∫ x in K, |(ContinuousLinearMap.id ℝ E + t • A x).det| ≤ volume.real K := by
      have hof : ENNReal.ofReal (∫ x in K, |(ContinuousLinearMap.id ℝ E + t • A x).det|) ≤
          volume K := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _), hjac]
        exact measure_mono hΦ_maps
      rw [← ENNReal.ofReal_toReal hK_cpt.measure_lt_top.ne] at hof
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hof
    calc ∫ x in K, F t x
        = ∫ x in K, (ContinuousLinearMap.id ℝ E + t • A x).det :=
          setIntegral_congr_fun hK_cpt.measurableSet fun x _ ↦ hF_det t x
      _ ≤ ∫ x in K, |(ContinuousLinearMap.id ℝ E + t • A x).det| :=
          integral_mono (by
            have : (fun x ↦ (ContinuousLinearMap.id ℝ E + t • A x).det) = F t :=
              funext fun x ↦ (hF_det t x).symm
            rw [this]
            exact (hF_cont t).continuousOn.integrableOn_compact hK_cpt)
            hint_abs fun x ↦ le_abs_self _
      _ ≤ volume.real K := hle_abs
  have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • ((∫ x in K, F (0 + t) x) - ∫ x in K, F 0 x) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, hψ_le] with t ht hle
    rw [zero_add, hψ_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (sub_nonpos.mpr hle)
  have htr_nonpos : ∫ x in K, F' 0 x ≤ 0 :=
    le_of_tendsto hψ_deriv.tendsto_slope_zero_right hslope_le
  have hF'0_eq : ∀ x, F' 0 x =
      LinearMap.trace ℝ E (fderiv ℝ g x).toLinearMap - (Module.finrank ℝ E : ℝ) := fun x ↦ by
    dsimp only [F']
    rw [det_deriv_at_zero_eq_trace (M x), ← LinearMap.trace_eq_matrix_trace ℝ b]
    simp [A]
  simp_rw [hF'0_eq] at htr_nonpos
  have htr_cont : Continuous (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x).toLinearMap) := by
    have htr_eq : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x).toLinearMap) =
        fun x ↦ ∑ i : Fin (Module.finrank ℝ E),
          ⟪stdOrthonormalBasis ℝ E i, fderiv ℝ g x (stdOrthonormalBasis ℝ E i)⟫ := by
      ext x; exact LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)
    rw [htr_eq]
    fun_prop
  rw [integral_sub (htr_cont.continuousOn.integrableOn_compact hK_cpt)
    (integrableOn_const hK_cpt.measure_lt_top.ne), setIntegral_const, smul_eq_mul] at htr_nonpos
  linarith

end DivergenceBound

end Convex

/-! ### 3. Gaussian mean-width inequality -/

namespace ConvexBody

section MeanWidthInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_innerSupportFun_stdGaussian_nonneg (K : ConvexBody E) :
    0 ≤ ∫ y, K.innerSupportFun y ∂(ProbabilityTheory.stdGaussian E) := by
  have hneg_map : (ProbabilityTheory.stdGaussian E).map (fun y : E ↦ -y) =
      ProbabilityTheory.stdGaussian E := by
    simpa using ProbabilityTheory.stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))
  have hneg_eq : (∫ y, K.innerSupportFun (-y) ∂(ProbabilityTheory.stdGaussian E)) =
      ∫ y, K.innerSupportFun y ∂(ProbabilityTheory.stdGaussian E) := by
    have h := integral_map (μ := ProbabilityTheory.stdGaussian E) continuous_neg.aemeasurable
      (continuous_innerSupportFun K).aestronglyMeasurable
    rw [hneg_map] at h
    exact h.symm
  have hint : Integrable K.innerSupportFun (ProbabilityTheory.stdGaussian E) := by
    simpa using integrable_innerSupportFun_comp_stdGaussian K 1 0
  have hint_neg : Integrable (fun y ↦ K.innerSupportFun (-y)) (ProbabilityTheory.stdGaussian E) :=
    (integrable_map_measure (μ := ProbabilityTheory.stdGaussian E)
      (continuous_innerSupportFun K).aestronglyMeasurable continuous_neg.aemeasurable).mp
      (by rwa [hneg_map])
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hsum : 0 ≤ ∫ y, (K.innerSupportFun y + K.innerSupportFun (-y))
      ∂(ProbabilityTheory.stdGaussian E) :=
    integral_nonneg (f := fun y ↦ K.innerSupportFun y + K.innerSupportFun (-y)) fun y ↦ by
      change (0 : ℝ) ≤ K.innerSupportFun y + K.innerSupportFun (-y)
      have hneg : ⟪x₀, -y⟫ = -⟪x₀, y⟫ := inner_neg_right x₀ y
      linarith [K.inner_le_innerSupportFun y hx₀, K.inner_le_innerSupportFun (-y) hx₀]
  rw [integral_add hint hint_neg, hneg_eq] at hsum
  linarith

/-- **Heat-flow Gaussian mean-width inequality**: for every compact convex body `K : ConvexBody E`
with nonempty interior and barycenter `0`, the squared Gaussian mean width satisfies
`(∫ y, K.innerSupportFun y ∂stdGaussian E) ^ 2 ≤
  2 * finrank ℝ E * ((volume.real K)⁻¹ * ∫ x in K, K.innerSupportFun x)`. -/
theorem sq_integral_innerSupportFun_stdGaussian_le (K : ConvexBody E)
    (hint : (interior (K : Set E)).Nonempty)
    (hbar : Convex.barycenter (K : Set E) = 0) :
    (∫ y, K.innerSupportFun y ∂(ProbabilityTheory.stdGaussian E)) ^ 2 ≤
      2 * (Module.finrank ℝ E : ℝ) *
        ((volume.real (K : Set E))⁻¹ * ∫ x in (K : Set E), K.innerSupportFun x) := by
  have hvol_pos : 0 < volume.real (K : Set E) :=
    ENNReal.toReal_pos (lt_of_lt_of_le (isOpen_interior.measure_pos volume hint)
      (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne
  set W_G : ℝ := ∫ y, K.innerSupportFun y ∂(ProbabilityTheory.stdGaussian E)
  set W_K : ℝ := (volume.real (K : Set E))⁻¹ * ∫ x in (K : Set E), K.innerSupportFun x
  have hWG_nn : 0 ≤ W_G := integral_innerSupportFun_stdGaussian_nonneg K
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn0 | hn_pos
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn0
    have hW0 : W_G = 0 := by
      simp only [W_G]
      have hzero : K.innerSupportFun = fun _ ↦ 0 :=
        funext fun y ↦ by rw [Subsingleton.elim y 0, K.innerSupportFun_zero]
      simp [hzero]
    rw [hW0, hn0]
    simp
  let F : ℝ → ℝ := fun s ↦
    (volume.real (K : Set E))⁻¹ *
      ∫ x in (K : Set E), ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun x
  have hF0 : F 0 = W_K := by simp [F, W_K]
  have hR : 0 ≤ sSup ((‖·‖) '' (K : Set E)) := K.sSup_norm_image_nonneg
  have hF_cont : Continuous F := by
    let R := sSup ((‖·‖) '' (K : Set E))
    let M := ∫ y : E, ‖y‖ ∂(ProbabilityTheory.stdGaussian E)
    have hM_int : Integrable (fun y : E ↦ ‖y‖) (ProbabilityTheory.stdGaussian E) :=
      ProbabilityTheory.IsGaussian.integrable_id.norm
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
    have hF_lip : ∀ s t : ℝ, |F s - F t| ≤ R * M * |Real.sqrt s - Real.sqrt t| := fun s t ↦ by
      have hP_int : ∀ r : ℝ,
          IntegrableOn (ProbabilityTheory.gaussianHeatSemigroup r K.innerSupportFun)
            (K : Set E) := by
        intro r
        have hcont_r :
            Continuous (ProbabilityTheory.gaussianHeatSemigroup r K.innerSupportFun) := by
          rw [continuous_iff_continuousAt]
          intro x₀
          have hP_lip : ∀ x y : E,
              |ProbabilityTheory.gaussianHeatSemigroup r K.innerSupportFun x -
                ProbabilityTheory.gaussianHeatSemigroup r K.innerSupportFun y| ≤ R * ‖x - y‖ := by
            intro x y
            rw [ProbabilityTheory.gaussianHeatSemigroup_def,
              ProbabilityTheory.gaussianHeatSemigroup_def,
              ← integral_sub (integrable_innerSupportFun_comp_stdGaussian K r x)
                (integrable_innerSupportFun_comp_stdGaussian K r y)]
            calc |∫ z, (K.innerSupportFun (x + Real.sqrt r • z) -
                    K.innerSupportFun (y + Real.sqrt r • z)) ∂(ProbabilityTheory.stdGaussian E)|
                ≤ ∫ z, |K.innerSupportFun (x + Real.sqrt r • z) -
                    K.innerSupportFun (y + Real.sqrt r • z)| ∂(ProbabilityTheory.stdGaussian E) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _z : E, R * ‖x - y‖ ∂(ProbabilityTheory.stdGaussian E) := by
                  refine integral_mono
                    ((integrable_innerSupportFun_comp_stdGaussian K r x).sub
                      (integrable_innerSupportFun_comp_stdGaussian K r y)).abs
                    (integrable_const _) fun z ↦ ?_
                  simpa [add_sub_add_right_eq_sub] using
                    abs_innerSupportFun_sub_le K (x + Real.sqrt r • z) (y + Real.sqrt r • z)
              _ = R * ‖x - y‖ := by simp
          exact (LipschitzWith.of_dist_le_mul (K := ⟨R, hR⟩) fun x y ↦ by
            rw [Real.dist_eq, dist_eq_norm]; exact hP_lip x y).continuous.continuousAt
        exact hcont_r.continuousOn.integrableOn_compact K.isCompact
      have hdiff_x : ∀ x : E,
          |ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun x -
            ProbabilityTheory.gaussianHeatSemigroup t K.innerSupportFun x| ≤
            R * M * |Real.sqrt s - Real.sqrt t| := fun x ↦ by
        rw [ProbabilityTheory.gaussianHeatSemigroup_def,
          ProbabilityTheory.gaussianHeatSemigroup_def,
          ← integral_sub (integrable_innerSupportFun_comp_stdGaussian K s x)
            (integrable_innerSupportFun_comp_stdGaussian K t x)]
        calc |∫ y, (K.innerSupportFun (x + Real.sqrt s • y) -
                K.innerSupportFun (x + Real.sqrt t • y)) ∂(ProbabilityTheory.stdGaussian E)|
            ≤ ∫ y, |K.innerSupportFun (x + Real.sqrt s • y) -
                K.innerSupportFun (x + Real.sqrt t • y)| ∂(ProbabilityTheory.stdGaussian E) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y, (R * |Real.sqrt s - Real.sqrt t|) * ‖y‖ ∂(ProbabilityTheory.stdGaussian E) := by
              refine integral_mono
                ((integrable_innerSupportFun_comp_stdGaussian K s x).sub
                  (integrable_innerSupportFun_comp_stdGaussian K t x)).abs
                (hM_int.const_mul _) fun y ↦ ?_
              have h1 := abs_innerSupportFun_sub_le K (x + Real.sqrt s • y) (x + Real.sqrt t • y)
              rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs] at h1
              linarith
          _ = R * M * |Real.sqrt s - Real.sqrt t| := by
              rw [integral_const_mul]; ring
      simp only [F]
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hvol_pos.le),
        ← integral_sub (hP_int s) (hP_int t)]
      calc (volume.real (K : Set E))⁻¹ *
            |∫ x in (K : Set E),
              (ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun x -
                ProbabilityTheory.gaussianHeatSemigroup t K.innerSupportFun x)|
          ≤ (volume.real (K : Set E))⁻¹ *
              ∫ x in (K : Set E),
                |ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun x -
                  ProbabilityTheory.gaussianHeatSemigroup t K.innerSupportFun x| := by
            gcongr; exact abs_integral_le_integral_abs
        _ ≤ (volume.real (K : Set E))⁻¹ *
              ∫ _x in (K : Set E), R * M * |Real.sqrt s - Real.sqrt t| :=
            mul_le_mul_of_nonneg_left
              (integral_mono (((hP_int s).fun_sub (hP_int t)).abs)
                (integrableOn_const K.isCompact.measure_lt_top.ne) hdiff_x)
              (inv_nonneg.mpr hvol_pos.le)
        _ = R * M * |Real.sqrt s - Real.sqrt t| := by
            rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
    rw [Metric.continuous_iff]
    intro s₀ ε hε
    have hsqrt_cont := Real.continuous_sqrt.continuousAt (x := s₀)
    rw [Metric.continuousAt_iff] at hsqrt_cont
    obtain ⟨δ, hδ, hδ_lt⟩ := hsqrt_cont (ε / (R * M + 1)) (by positivity)
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    rw [Real.dist_eq]
    calc |F s - F s₀| ≤ R * M * |Real.sqrt s - Real.sqrt s₀| := hF_lip s s₀
      _ ≤ (R * M + 1) * |Real.sqrt s - Real.sqrt s₀| := by
          gcongr; linarith
      _ < (R * M + 1) * (ε / (R * M + 1)) := by
          gcongr; exact hδ_lt hs
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hF_deriv_le : ∀ s > 0, DifferentiableAt ℝ F s ∧
      deriv F s ≤ (Module.finrank ℝ E : ℝ) / 2 := fun s hs ↦ by
    have hd := (ProbabilityTheory.hasDerivAt_setIntegral_gaussianHeatSemigroup hs K.isCompact
      (continuous_innerSupportFun K).aestronglyMeasurable hR (abs_innerSupportFun_le K)).const_mul
      (volume.real (K : Set E))⁻¹
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have hdiv := Convex.integral_trace_fderiv_le_of_mapsTo K.isCompact K.convex
      (ProbabilityTheory.contDiff_one_gradient_gaussianHeatSemigroup hs
        (continuous_innerSupportFun K).aestronglyMeasurable hR (abs_innerSupportFun_le K))
      (fun x _ ↦ K.gradient_gaussianHeatSemigroup_innerSupportFun_mem hs x)
    calc (volume.real (K : Set E))⁻¹ *
            ((1 / 2 : ℝ) * ∫ x in (K : Set E),
              LinearMap.trace ℝ E
                (fderiv ℝ (gradient (ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun))
                  x).toLinearMap)
        ≤ (volume.real (K : Set E))⁻¹ *
            ((1 / 2 : ℝ) * ((Module.finrank ℝ E : ℝ) * volume.real (K : Set E))) := by
          gcongr
      _ = (Module.finrank ℝ E : ℝ) / 2 := by
          field_simp [hvol_pos.ne']
  have hF_upper : ∀ s ≥ 0, F s ≤ W_K + ((Module.finrank ℝ E : ℝ) / 2) * s := fun s hs ↦ by
    let G : ℝ → ℝ := fun t ↦ F t - ((Module.finrank ℝ E : ℝ) / 2) * t
    have hanti : AntitoneOn G (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (hF_cont.sub (continuous_const.mul continuous_id)).continuousOn ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        exact ((hF_deriv_le t ht).1.sub
          ((differentiableAt_id).const_mul _)).differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have hdF := (hF_deriv_le t ht).1.hasDerivAt
        have hdL : HasDerivAt (fun r : ℝ ↦ ((Module.finrank ℝ E : ℝ) / 2) * r)
            ((Module.finrank ℝ E : ℝ) / 2) t := by
          simpa using (hasDerivAt_id t).const_mul ((Module.finrank ℝ E : ℝ) / 2)
        rw [(hdF.fun_sub hdL).deriv]
        linarith [(hF_deriv_le t ht).2]
    have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    simp only [G, mul_zero, sub_zero, hF0] at hle
    linarith
  have hF_lower : ∀ s ≥ 0, Real.sqrt s * W_G ≤ F s := fun s hs ↦ by
    have hbar_int : ∫ x in (K : Set E), x = 0 := by
      rw [Convex.barycenter_def, smul_eq_zero] at hbar
      exact hbar.resolve_left (inv_ne_zero hvol_pos.ne')
    have hint_id : IntegrableOn (fun x : E ↦ x) (K : Set E) :=
      continuous_id.continuousOn.integrableOn_compact K.isCompact
    have hpt_y : ∀ y : E, Real.sqrt s * K.innerSupportFun y ≤
        (volume.real (K : Set E))⁻¹ *
          ∫ x in (K : Set E), K.innerSupportFun (x + Real.sqrt s • y) := fun y ↦ by
      obtain ⟨z, hzK, hzy⟩ := K.exists_mem_inner_eq_innerSupportFun y
      have hinner_zero : ∫ x in (K : Set E), ⟪z, x⟫ = 0 := by
        have hcomm := (InnerProductSpace.toDual ℝ E z).integral_comp_comm hint_id
        simpa [InnerProductSpace.toDual_apply_apply, hbar_int] using hcomm
      have hle_x : ∀ x : E, ⟪z, x⟫ + Real.sqrt s * K.innerSupportFun y ≤
          K.innerSupportFun (x + Real.sqrt s • y) := fun x ↦ by
        rw [← hzy, ← real_inner_smul_right, ← inner_add_right]
        exact K.inner_le_innerSupportFun _ hzK
      have hint_K : IntegrableOn (fun x : E ↦ K.innerSupportFun (x + Real.sqrt s • y))
          (K : Set E) :=
        ((continuous_innerSupportFun K).comp
          (continuous_id.add continuous_const)).continuousOn.integrableOn_compact K.isCompact
      have hint_lhs : IntegrableOn (fun x : E ↦ ⟪z, x⟫ + Real.sqrt s * K.innerSupportFun y)
          (K : Set E) :=
        ((continuous_const.inner continuous_id).continuousOn.integrableOn_compact K.isCompact).add
          (integrableOn_const K.isCompact.measure_lt_top.ne)
      have hint_mono := integral_mono hint_lhs hint_K hle_x
      rw [integral_add
        ((continuous_const.inner continuous_id).continuousOn.integrableOn_compact K.isCompact)
        (integrableOn_const K.isCompact.measure_lt_top.ne), hinner_zero, zero_add,
        setIntegral_const, smul_eq_mul] at hint_mono
      have := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hvol_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul] at this
    have hprod_int : Integrable (fun p : E × E ↦ K.innerSupportFun (p.1 + Real.sqrt s • p.2))
        ((volume.restrict (K : Set E)).prod (ProbabilityTheory.stdGaussian E)) := by
      let R := sSup ((‖·‖) '' (K : Set E))
      obtain ⟨RK, hRK⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
      have hμK : IsFiniteMeasure (volume.restrict (K : Set E)) :=
        ⟨by simp [K.isCompact.measure_lt_top]⟩
      have hnorm_y : Integrable (fun p : E × E ↦ ‖p.2‖)
          ((volume.restrict (K : Set E)).prod (ProbabilityTheory.stdGaussian E)) :=
        ((integrable_const (1 : ℝ)).mul_prod
          (ProbabilityTheory.IsGaussian.integrable_id.norm)).congr
          (ae_of_all _ fun _ ↦ by dsimp; simp)
      have hdom : Integrable (fun p : E × E ↦ R * (1 + max RK 0) + (R * Real.sqrt s) * ‖p.2‖)
          ((volume.restrict (K : Set E)).prod (ProbabilityTheory.stdGaussian E)) :=
        (integrable_const _).add (hnorm_y.const_mul _)
      refine hdom.mono'
        ((continuous_innerSupportFun K).comp
          (continuous_fst.add (continuous_const.smul continuous_snd))).aestronglyMeasurable ?_
      have hmemK : ∀ᵐ p ∂((volume.restrict (K : Set E)).prod (ProbabilityTheory.stdGaussian E)),
          p.1 ∈ (K : Set E) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem K.isCompact.measurableSet)
      filter_upwards [hmemK] with p hp
      rw [Real.norm_eq_abs]
      have hp1 : ‖p.1‖ ≤ max RK 0 :=
        (mem_closedBall_zero_iff.mp (hRK hp)).trans (le_max_left _ _)
      calc |K.innerSupportFun (p.1 + Real.sqrt s • p.2)|
          ≤ R * (1 + ‖p.1 + Real.sqrt s • p.2‖) := abs_innerSupportFun_le K _
        _ ≤ R * (1 + (max RK 0 + Real.sqrt s * ‖p.2‖)) := by
            gcongr
            calc ‖p.1 + Real.sqrt s • p.2‖
                ≤ ‖p.1‖ + ‖Real.sqrt s • p.2‖ := norm_add_le _ _
              _ = ‖p.1‖ + Real.sqrt s * ‖p.2‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
              _ ≤ max RK 0 + Real.sqrt s * ‖p.2‖ := by linarith
        _ = R * (1 + max RK 0) + (R * Real.sqrt s) * ‖p.2‖ := by ring
    have hμK : IsFiniteMeasure (volume.restrict (K : Set E)) :=
      ⟨by simp [K.isCompact.measure_lt_top]⟩
    have hfub : (∫ y, (∫ x in (K : Set E), K.innerSupportFun (x + Real.sqrt s • y))
          ∂(ProbabilityTheory.stdGaussian E)) =
        ∫ x in (K : Set E),
          ProbabilityTheory.gaussianHeatSemigroup s K.innerSupportFun x := by
      exact (integral_integral_swap hprod_int).symm
    have hint_rhs : Integrable (fun y ↦ (volume.real (K : Set E))⁻¹ *
        ∫ x in (K : Set E), K.innerSupportFun (x + Real.sqrt s • y))
        (ProbabilityTheory.stdGaussian E) :=
      hprod_int.swap.integral_prod_left.const_mul _
    have hint_base : Integrable K.innerSupportFun (ProbabilityTheory.stdGaussian E) := by
      simpa using integrable_innerSupportFun_comp_stdGaussian K 1 0
    have hint_lhs : Integrable (fun y ↦ Real.sqrt s * K.innerSupportFun y)
        (ProbabilityTheory.stdGaussian E) :=
      hint_base.const_mul _
    calc Real.sqrt s * W_G
        = ∫ y, Real.sqrt s * K.innerSupportFun y ∂(ProbabilityTheory.stdGaussian E) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ y, (volume.real (K : Set E))⁻¹ *
            (∫ x in (K : Set E), K.innerSupportFun (x + Real.sqrt s • y))
            ∂(ProbabilityTheory.stdGaussian E) :=
          integral_mono hint_lhs hint_rhs hpt_y
      _ = F s := by rw [integral_const_mul, hfub]
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_real : 0 < n := Nat.cast_pos.mpr hn_pos
  let s₀ : ℝ := (W_G / n) ^ 2
  have hs₀ : 0 ≤ s₀ := sq_nonneg _
  have hsqrt : Real.sqrt s₀ = W_G / n := Real.sqrt_sq (div_nonneg hWG_nn hn_real.le)
  have hineq := (hF_lower s₀ hs₀).trans (hF_upper s₀ hs₀)
  rw [hsqrt] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : (0 : ℝ) ≤ 2 * n)
  have hL_eq : 2 * n * (W_G / n * W_G) = 2 * W_G ^ 2 := by field_simp [hn_real.ne']
  have hR_eq : 2 * n * (W_K + n / 2 * (W_G / n) ^ 2) = 2 * n * W_K + W_G ^ 2 := by
    field_simp [hn_real.ne']
  rw [hL_eq, hR_eq] at hmul
  linarith

/-- Uncentered form of `ConvexBody.sq_integral_innerSupportFun_stdGaussian_le`: for any compact
convex body `K : ConvexBody E` with nonempty interior, shifting by `-Convex.barycenter K` yields
`(∫ y, K.innerSupportFun y ∂stdGaussian E) ^ 2 ≤
  2 * finrank ℝ E * ((volume.real K)⁻¹ * ∫ x in K, K.innerSupportFun (x - Convex.barycenter K))`. -/
theorem sq_integral_innerSupportFun_stdGaussian_le_sub_barycenter (K : ConvexBody E)
    (hint : (interior (K : Set E)).Nonempty) :
    (∫ y, K.innerSupportFun y ∂(ProbabilityTheory.stdGaussian E)) ^ 2 ≤
      2 * (Module.finrank ℝ E : ℝ) *
        ((volume.real (K : Set E))⁻¹ *
          ∫ x in (K : Set E), K.innerSupportFun (x - Convex.barycenter (K : Set E))) := by
  let b : E := Convex.barycenter (K : Set E)
  let K₀ : ConvexBody E :=
    { carrier := (-b) +ᵥ (K : Set E)
      convex' := K.convex.vadd (-b)
      isCompact' := K.isCompact.vadd (-b)
      nonempty' := K.nonempty.vadd_set }
  have hK₀_int : (interior (K₀ : Set E)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hint
    refine ⟨-b + x₀, ?_⟩
    have hmap := (Homeomorph.addLeft (-b)).image_interior (K : Set E)
    have himg : (Homeomorph.addLeft (-b)) '' (K : Set E) = (K₀ : Set E) := by
      ext y
      simp only [mem_image, Homeomorph.coe_addLeft, K₀, ConvexBody.coe_mk, mem_vadd_set,
        vadd_eq_add]
    rw [← himg, ← hmap]
    exact ⟨x₀, hx₀, rfl⟩
  have hK₀_bar : Convex.barycenter (K₀ : Set E) = 0 := by
    change Convex.barycenter ((-b) +ᵥ (K : Set E)) = 0
    rw [Convex.barycenter_vadd_of_isCompact K.isCompact hint (-b)]
    exact neg_add_cancel b
  have hK₀_h : ∀ u : E, K₀.innerSupportFun u = K.innerSupportFun u - ⟪b, u⟫ := fun u ↦ by
    refine le_antisymm ?_ ?_
    · rw [ConvexBody.innerSupportFun_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [vadd_eq_add, inner_add_left, inner_neg_left, ← sub_eq_neg_add]
      exact sub_le_sub_right (K.inner_le_innerSupportFun u hx) _
    · obtain ⟨x, hx, hxu⟩ := K.exists_mem_inner_eq_innerSupportFun u
      have hx0 : -b + x ∈ (K₀ : Set E) := ⟨x, hx, rfl⟩
      have h1 := K₀.inner_le_innerSupportFun u hx0
      rwa [inner_add_left, inner_neg_left, hxu, ← sub_eq_neg_add] at h1
  have hmain := sq_integral_innerSupportFun_stdGaussian_le K₀ hK₀_int hK₀_bar
  have hWG : (∫ y, K₀.innerSupportFun y ∂(ProbabilityTheory.stdGaussian E)) =
      ∫ y, K.innerSupportFun y ∂(ProbabilityTheory.stdGaussian E) := by
    simp_rw [hK₀_h]
    have h1 : Integrable K.innerSupportFun (ProbabilityTheory.stdGaussian E) := by
      simpa using integrable_innerSupportFun_comp_stdGaussian K 1 0
    have h2 : Integrable (fun y : E ↦ ⟪b, y⟫) (ProbabilityTheory.stdGaussian E) :=
      (InnerProductSpace.toDual ℝ E b).integrable_comp ProbabilityTheory.IsGaussian.integrable_id
    rw [integral_sub h1 h2, show (∫ y : E, ⟪b, y⟫ ∂(ProbabilityTheory.stdGaussian E)) = 0 from by
      simpa using ProbabilityTheory.integral_strongDual_stdGaussian
        (InnerProductSpace.toDual ℝ E b), sub_zero]
  have hvol : volume.real (K₀ : Set E) = volume.real (K : Set E) := by
    change volume.real ((-b) +ᵥ (K : Set E)) = volume.real (K : Set E)
    simp [Measure.real]
  have hWK : (∫ x in (K₀ : Set E), K₀.innerSupportFun x) =
      ∫ x in (K : Set E), K.innerSupportFun (x - b) := by
    let he : E ≃ᵐ E := (Homeomorph.addLeft (-b)).toMeasurableEquiv
    have hmap : Measure.map he (volume.restrict (K : Set E)) = volume.restrict (K₀ : Set E) := by
      ext s hs
      rw [he.map_apply, Measure.restrict_apply (he.measurable hs), Measure.restrict_apply hs]
      have hset : he ⁻¹' s ∩ (K : Set E) = he ⁻¹' (s ∩ (K₀ : Set E)) := by
        ext x; simp [he, K₀, mem_vadd_set, vadd_eq_add]
      rw [hset, ← he.map_apply]
      change Measure.map (fun x : E ↦ -b + x) volume (s ∩ (K₀ : Set E)) = _
      rw [(measurePreserving_add_left volume (-b)).map_eq]
    rw [← hmap, he.measurableEmbedding.integral_map]
    simp_rw [he, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_addLeft, hK₀_h, neg_add_eq_sub]
    have h1 : IntegrableOn (fun x : E ↦ K.innerSupportFun (x - b)) (K : Set E) :=
      ((continuous_innerSupportFun K).comp
        (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact K.isCompact
    have h2 : IntegrableOn (fun x : E ↦ ⟪b, x - b⟫) (K : Set E) :=
      (continuous_const.inner
        (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact K.isCompact
    have hzero : ∫ x in (K : Set E), ⟪b, x - b⟫ = 0 := by
      have hvol_pos : 0 < volume.real (K : Set E) :=
        ENNReal.toReal_pos (lt_of_lt_of_le (isOpen_interior.measure_pos volume hint)
          (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne
      have hint_sub : IntegrableOn (fun x : E ↦ x - b) (K : Set E) :=
        (continuous_id.sub continuous_const).continuousOn.integrableOn_compact K.isCompact
      have hcomm := (InnerProductSpace.toDual ℝ E b).integral_comp_comm hint_sub
      have hx_sub : ∫ x in (K : Set E), (x - b) = 0 := by
        have hint_id : IntegrableOn (fun x : E ↦ x) (K : Set E) :=
          continuous_id.continuousOn.integrableOn_compact K.isCompact
        rw [integral_sub hint_id (integrableOn_const K.isCompact.measure_lt_top.ne),
          setIntegral_const]
        have hb_eq : volume.real (K : Set E) • b = ∫ x in (K : Set E), x := by
          simp only [b, Convex.barycenter_def, smul_smul, mul_inv_cancel₀ hvol_pos.ne', one_smul]
        rw [hb_eq, sub_self]
      simpa [InnerProductSpace.toDual_apply_apply, hx_sub] using hcomm
    rw [integral_sub h1 h2, hzero, sub_zero]
  rwa [hWG, hvol, hWK] at hmain

end MeanWidthInequality

/-! ### 4. Explicit one-dimensional evaluations -/

section OneDimensional

private lemma innerSupportFun_closedBall_zero_one_real (u : ℝ) :
    (ConvexBody.closedBall (0 : ℝ) 1 zero_le_one).innerSupportFun u = |u| := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_closedBall]
  simp [Real.norm_eq_abs]

/-- The Gaussian mean width of the one-dimensional unit interval `[-1, 1]` equals `√(2 / π)`. -/
theorem integral_innerSupportFun_closedBall_zero_one_real_stdGaussian :
    ∫ y : ℝ, (ConvexBody.closedBall (0 : ℝ) 1 zero_le_one).innerSupportFun y
        ∂(ProbabilityTheory.stdGaussian ℝ) =
      Real.sqrt (2 / Real.pi) := by
  simp_rw [innerSupportFun_closedBall_zero_one_real]
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm ℝ]
  have hmeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))) := by
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsimp : ∀ y : ℝ,
      (ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) *
        Real.exp (-‖y‖ ^ 2 / 2))).toReal • |y| =
      (Real.sqrt (2 * Real.pi))⁻¹ * (|y| * Real.exp (-(y ^ 2 / 2))) := fun y ↦ by
    have hnn : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) *
        Real.exp (-‖y‖ ^ 2 / 2) := by positivity
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, Module.finrank_self, Nat.cast_one,
      Real.norm_eq_abs, sq_abs, neg_div, neg_div, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]
    ring
  simp_rw [hsimp, integral_const_mul]
  have hint_all : Integrable (fun y : ℝ ↦ |y| * Real.exp (-(y ^ 2 / 2))) volume := by
    have h := (integrable_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).norm
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    congr 2; ring
  have hpos_int : ∫ y in Ioi (0 : ℝ), y * Real.exp (-(y ^ 2 / 2)) = 1 := by
    have hderiv : ∀ y ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t ^ 2 / 2))) (y * Real.exp (-(y ^ 2 / 2))) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-y) y := by
        have h2 := ((hasDerivAt_pow 2 y).div_const 2).neg
        convert h2 using 1; ring
      convert h1.exp.neg using 1; ring
    have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const two_pos)
      simpa using (Real.tendsto_exp_atBot.comp h1).neg
    have hint_Ioi : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-(y ^ 2 / 2))) (Ioi 0) :=
      (hint_all.integrableOn (s := Ioi 0)).congr_fun
        (fun y hy ↦ by dsimp only; rw [abs_of_pos hy]) measurableSet_Ioi
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi htend
    simpa using h
  have hsplit : (∫ y : ℝ, |y| * Real.exp (-(y ^ 2 / 2))) =
      2 * ∫ y in Ioi (0 : ℝ), y * Real.exp (-(y ^ 2 / 2)) := by
    have hIic : (∫ y in Iic (0 : ℝ), |y| * Real.exp (-(y ^ 2 / 2))) =
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-(y ^ 2 / 2)) := by
      have heq : ∫ y in Iic (0 : ℝ), |y| * Real.exp (-(y ^ 2 / 2)) =
          ∫ y in Ici (0 : ℝ), |(-y)| * Real.exp (-((-y) ^ 2 / 2)) := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun y : ℝ ↦ |y| * Real.exp (-(y ^ 2 / 2))) (Iic (0 : ℝ))
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by
          ext y; simp
        rw [hpre] at hmp
        exact hmp.symm
      rw [heq, integral_Ici_eq_integral_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [abs_neg, abs_of_pos hy, neg_sq]
    have hIoi : (∫ y in Ioi (0 : ℝ), |y| * Real.exp (-(y ^ 2 / 2))) =
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-(y ^ 2 / 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [abs_of_pos hy]
    have hadd := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_all
    rw [compl_Iic, hIic, hIoi, ← two_mul] at hadd
    exact hadd.symm
  rw [hsplit, hpos_int, mul_one, ← div_eq_inv_mul,
    show 2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) by
      rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [h2, hpi]
      exact (Real.sq_sqrt zero_le_two).symm]

/-- The one-dimensional unit interval `[-1, 1]` has nonempty interior, barycenter `0`, and
average support function `1 / 2` over itself, illustrating
`ConvexBody.sq_integral_innerSupportFun_stdGaussian_le` (`2 / π ≤ 2 * 1 * (1 / 2) = 1`). -/
theorem average_innerSupportFun_closedBall_zero_one_real :
    (interior (ConvexBody.closedBall (0 : ℝ) 1 zero_le_one : Set ℝ)).Nonempty ∧
      Convex.barycenter (ConvexBody.closedBall (0 : ℝ) 1 zero_le_one : Set ℝ) = 0 ∧
      (volume.real (ConvexBody.closedBall (0 : ℝ) 1 zero_le_one : Set ℝ))⁻¹ *
          ∫ x in (ConvexBody.closedBall (0 : ℝ) 1 zero_le_one : Set ℝ),
            (ConvexBody.closedBall (0 : ℝ) 1 zero_le_one).innerSupportFun x =
        1 / 2 := by
  have hcoe : (ConvexBody.closedBall (0 : ℝ) 1 zero_le_one : Set ℝ) = Icc (-1) 1 := by
    rw [ConvexBody.coe_closedBall, Real.closedBall_eq_Icc]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoe, interior_Icc]
    exact ⟨0, by norm_num⟩
  · refine Convex.barycenter_eq_zero_of_neg_eq ?_
    rw [hcoe]; ext x; simp [and_comm]
  · simp_rw [innerSupportFun_closedBall_zero_one_real]
    rw [hcoe, Real.volume_real_Icc_of_le (by norm_num)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hsplit : ∫ x in (-1 : ℝ)..1, |x| =
        (∫ x in (-1 : ℝ)..0, |x|) + ∫ x in (0 : ℝ)..1, |x| :=
      (intervalIntegral.integral_add_adjacent_intervals
        (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _)).symm
    have hleft : ∫ x in (-1 : ℝ)..0, |x| = 1 / 2 := by
      have heq : ∫ x in (-1 : ℝ)..0, |x| = ∫ x in (-1 : ℝ)..0, -x :=
        intervalIntegral.integral_congr fun x hx ↦
          abs_of_nonpos (by rw [Set.uIcc_of_le (by norm_num)] at hx; exact hx.2)
      rw [heq, intervalIntegral.integral_neg, integral_id]
      norm_num
    have hright : ∫ x in (0 : ℝ)..1, |x| = 1 / 2 := by
      have heq : ∫ x in (0 : ℝ)..1, |x| = ∫ x in (0 : ℝ)..1, x :=
        intervalIntegral.integral_congr fun x hx ↦
          abs_of_nonneg (by rw [Set.uIcc_of_le (by norm_num)] at hx; exact hx.1)
      rw [heq, integral_id]
      norm_num
    rw [hsplit, hleft, hright]
    norm_num

end OneDimensional

end ConvexBody
