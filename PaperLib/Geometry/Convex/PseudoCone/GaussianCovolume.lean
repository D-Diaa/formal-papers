module

public import PaperLib.Geometry.Convex.PseudoCone.Convergence
public import PaperLib.Geometry.Convex.PseudoCone.Radial
public import PaperLib.Geometry.Convex.PseudoCone.Wulff
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Geometry.Convex.PseudoCone.SphericalMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Covolume and Continuity of $C$-Pseudo-Cones

This module develops the Gaussian covolume $V_G(K) = \gamma_E(C \setminus K)$ of a
$C$-pseudo-cone in a finite-dimensional real inner product space $E$ equipped with its standard
Gaussian probability measure $\gamma_E = \mathrm{stdGaussian}\, E$:

- **Definitions and basic bounds**: `Convex.gaussianCovolume` and `Convex.gaussianCovolumeReal`,
  antitonicity, unit upper bound, additive decomposition
  $\gamma_E(K) + \gamma_E(C \setminus K) = \gamma_E(C)$, and strict positivity for
  $C$-pseudo-cones in proper cones with nonempty interior.
- **Orthogonal invariance and polar formulas**: invariance of `gaussianCovolume` and
  `gaussianCovolumeReal` under linear isometry equivalences (in particular negation), and spherical
  polar integration formulas for both `gaussianCovolumeReal` and `(stdGaussian E).real K` over
  $\Omega_C = S_E \cap \mathrm{int}\, C$.
- **Continuity under $C$-pseudo-cone convergence**: pointwise convergence of radial functions
  `pseudoRadialFun (K_seq j) v` on $\Omega_C$ and dominated-convergence continuity of
  `gaussianCovolumeReal` and `(stdGaussian E).real` under `TendstoPseudoCone`.
- **Non-vacuity witnesses**: positivity and scaling continuity of `gaussianCovolumeReal` on
  `nonnegQuadrantFinTwo` and `diagWulffFinTwo` in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.gaussianCovolume`, `Convex.gaussianCovolume_def`,
  `Convex.gaussianCovolume_le_one`, `Convex.gaussianCovolume_ne_top`,
  `Convex.gaussianCovolume_mono`, `Convex.gaussianCovolumeReal`,
  `Convex.gaussianCovolumeReal_def`, `Convex.gaussianCovolumeReal_nonneg`,
  `Convex.gaussianCovolumeReal_le_one`, `Convex.gaussianCovolumeReal_eq_measureReal`,
  `Convex.gaussianCovolumeReal_mono`.
- `Convex.stdGaussian_add_gaussianCovolume_eq`,
  `Convex.stdGaussian_real_add_gaussianCovolumeReal_eq`,
  `Convex.stdGaussian_pos_of_interior_nonempty`, `Convex.stdGaussian_real_pos`,
  `Convex.gaussianCovolume_pos`, `Convex.gaussianCovolumeReal_pos`.
- `Convex.map_linearIsometryEquiv_stdGaussian`,
  `Convex.gaussianCovolume_map_linearIsometryEquiv`,
  `Convex.gaussianCovolumeReal_map_linearIsometryEquiv`,
  `Convex.gaussianCovolume_neg`, `Convex.gaussianCovolumeReal_neg`.
- `Convex.gaussianCovolume_eq_lintegral_omegaCone`,
  `Convex.gaussianCovolumeReal_eq_integral_omegaCone`,
  `Convex.stdGaussian_real_eq_integral_omegaCone`.
- `Convex.tendsto_pseudoRadialFun_of_tendstoPseudoCone`,
  `Convex.tendsto_gaussianCovolumeReal_of_tendstoPseudoCone`,
  `Convex.tendsto_stdGaussian_real_of_tendstoPseudoCone`.
- `Convex.gaussianCovolumeReal_pos_diagWulffFinTwo`,
  `Convex.tendsto_gaussianCovolumeReal_diagWulffFinTwo_smul`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Module ProbabilityTheory Set Topology TauCeti
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic and geometric helpers -/

private lemma norm_sphere_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    ‖(u : E)‖ = 1 :=
  norm_eq_of_mem_sphere u

private lemma nontrivial_of_isPseudoCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK : IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty
  ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private def negLinearIsometryEquiv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv :=
    { toFun := Neg.neg
      map_add' := neg_add
      map_smul' := fun c x ↦ by simp [smul_neg]
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg }
  norm_map' := norm_neg

private lemma coe_properCone_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : ProperCone ℝ E) (g : E ≃ₗᵢ[ℝ] E) :
    (C.map g.toContinuousLinearEquiv.toContinuousLinearMap : Set E) = g '' (C : Set E) := by
  ext y; rw [SetLike.mem_coe, ProperCone.mem_map]
  change y ∈ ((C.toPointedCone.map
    (g.toContinuousLinearEquiv.toContinuousLinearMap : E →ₗ[ℝ] E)).closure : Set E) ↔ _
  rw [PointedCone.coe_closure, PointedCone.coe_map]
  have hcl : closure (((g.toContinuousLinearEquiv.toContinuousLinearMap : E →ₗ[ℝ] E) ''
      ((C.toPointedCone : PointedCone ℝ E) : Set E))) = g '' (C : Set E) := by
    change closure ((g : E → E) '' (C : Set E)) = g '' (C : Set E)
    exact (g.toHomeomorph.isClosed_image.mpr C.isClosed).closure_eq
  rw [hcl]

private lemma exists_rpow_mul_exp_bound (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 ≤ r → r ^ k * Real.exp (-r ^ 2 / 2) ≤ M := by
  refine ⟨max 1 ((2 : ℝ) ^ k * (k.factorial : ℝ)), by positivity, fun r hr ↦ ?_⟩
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (mul_le_mul (pow_le_one₀ hr hr1) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))
      (Real.exp_pos _).le zero_le_one).trans (by simp)
  · have hpow_le : r ^ k ≤ r ^ (2 * k) :=
      two_mul k ▸ pow_le_pow_right₀ hr1.le (Nat.le_add_left k k)
    have hexp := Real.pow_div_factorial_le_exp (r ^ 2 / 2) (by positivity) k
    have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul : (r ^ 2 / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (r ^ 2 / 2) := by
      rwa [div_le_iff₀ hk_pos, mul_comm] at hexp
    have hr2k : r ^ (2 * k) * Real.exp (-r ^ 2 / 2) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
      rw [show r ^ (2 * k) = (2 : ℝ) ^ k * (r ^ 2 / 2) ^ k by
        rw [← mul_pow, mul_div_cancel₀ _ two_ne_zero, ← pow_mul, mul_comm 2 k]]
      calc (2 : ℝ) ^ k * (r ^ 2 / 2) ^ k * Real.exp (-r ^ 2 / 2)
          = (2 : ℝ) ^ k * ((r ^ 2 / 2) ^ k * Real.exp (-r ^ 2 / 2)) := by ring
        _ ≤ (2 : ℝ) ^ k * (((k.factorial : ℝ) * Real.exp (r ^ 2 / 2)) *
              Real.exp (-r ^ 2 / 2)) := by gcongr
        _ = (2 : ℝ) ^ k * (k.factorial : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring, Real.exp_zero,
              mul_one]
    exact ((mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hr2k).trans
      (le_max_right _ _)

private lemma integrableOn_Ioi_exp_mul_pow (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * r ^ k) (Set.Ioi 0) volume := by
  obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_bound (k + 2)
  have h1 : IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * r ^ k) (Set.Ioc 0 1) volume :=
    ((by fun_prop : Continuous fun r : ℝ ↦
      Real.exp (-r ^ 2 / 2) * r ^ k).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * r ^ k) (Set.Ioi 1) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      M).mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r (hr : 1 < r) ↦ ?_)
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr0.le k)),
      Real.rpow_neg hr0.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hr0)]
    calc Real.exp (-r ^ 2 / 2) * r ^ k * r ^ 2 = r ^ (k + 2) * Real.exp (-r ^ 2 / 2) := by
          rw [pow_add]; ring
      _ ≤ M := hM r hr0.le
  simpa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using h1.union h2

/-! ### Gaussian covolume and polar representations -/

section GaussianCovolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The **Gaussian covolume** of `K` in a proper cone `C`: $\gamma_E(C \setminus K)$. -/
@[expose] def gaussianCovolume (C : ProperCone ℝ E) (K : Set E) : ℝ≥0∞ :=
  stdGaussian E ((C : Set E) \ K)

theorem gaussianCovolume_def (C : ProperCone ℝ E) (K : Set E) :
    gaussianCovolume C K = stdGaussian E ((C : Set E) \ K) := rfl

/-- The Gaussian covolume of any set in a proper cone is at most `1`. -/
theorem gaussianCovolume_le_one (C : ProperCone ℝ E) (K : Set E) :
    gaussianCovolume C K ≤ 1 :=
  (measure_mono (Set.subset_univ _)).trans_eq measure_univ

/-- The Gaussian covolume of any set in a proper cone is finite (`≠ ⊤`). -/
theorem gaussianCovolume_ne_top (C : ProperCone ℝ E) (K : Set E) :
    gaussianCovolume C K ≠ ⊤ :=
  ne_of_lt ((gaussianCovolume_le_one C K).trans_lt ENNReal.one_lt_top)

/-- Antitonicity of `gaussianCovolume` with respect to set inclusion. -/
theorem gaussianCovolume_mono (C : ProperCone ℝ E) {K₁ K₂ : Set E} (hKL : K₁ ⊆ K₂) :
    gaussianCovolume C K₂ ≤ gaussianCovolume C K₁ :=
  measure_mono (Set.sdiff_subset_sdiff_right hKL)

/-- The real-valued **Gaussian covolume** of `K` in `C`: `(gaussianCovolume C K).toReal`. -/
@[expose] def gaussianCovolumeReal (C : ProperCone ℝ E) (K : Set E) : ℝ :=
  (gaussianCovolume C K).toReal

theorem gaussianCovolumeReal_def (C : ProperCone ℝ E) (K : Set E) :
    gaussianCovolumeReal C K = (gaussianCovolume C K).toReal := rfl

/-- Nonnegativity of `gaussianCovolumeReal`. -/
theorem gaussianCovolumeReal_nonneg (C : ProperCone ℝ E) (K : Set E) :
    0 ≤ gaussianCovolumeReal C K := ENNReal.toReal_nonneg

/-- Upper bound `gaussianCovolumeReal C K ≤ 1`. -/
theorem gaussianCovolumeReal_le_one (C : ProperCone ℝ E) (K : Set E) :
    gaussianCovolumeReal C K ≤ 1 := by
  rw [gaussianCovolumeReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (gaussianCovolume_le_one C K)

/-- `gaussianCovolumeReal` in terms of `Measure.real`. -/
theorem gaussianCovolumeReal_eq_measureReal (C : ProperCone ℝ E) (K : Set E) :
    gaussianCovolumeReal C K = (stdGaussian E).real ((C : Set E) \ K) := rfl

/-- Antitonicity of `gaussianCovolumeReal` with respect to set inclusion. -/
theorem gaussianCovolumeReal_mono (C : ProperCone ℝ E) {K₁ K₂ : Set E}
    (hKL : K₁ ⊆ K₂) :
    gaussianCovolumeReal C K₂ ≤ gaussianCovolumeReal C K₁ :=
  ENNReal.toReal_mono (gaussianCovolume_ne_top C K₁) (gaussianCovolume_mono C hKL)

variable [BorelSpace E]

/-- **Additive decomposition** $\gamma_E(K) + \gamma_E(C \setminus K) = \gamma_E(C)$. -/
theorem stdGaussian_add_gaussianCovolume_eq {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    stdGaussian E K + gaussianCovolume C K = stdGaussian E (C : Set E) := by
  rw [gaussianCovolume_def, ← measure_union disjoint_sdiff_self_right
    (C.isClosed.measurableSet.diff hK.isClosed.measurableSet), Set.union_sdiff_cancel hK.subset]

/-- Real-valued **additive decomposition**
$\gamma_E(K) + \gamma_E(C \setminus K) = \gamma_E(C)$. -/
theorem stdGaussian_real_add_gaussianCovolumeReal_eq {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    (stdGaussian E).real K + gaussianCovolumeReal C K = (stdGaussian E).real (C : Set E) := by
  rw [measureReal_def, gaussianCovolumeReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top _ _) (gaussianCovolume_ne_top _ _),
    stdGaussian_add_gaussianCovolume_eq hK]

private lemma stdGaussian_pos_of_isOpen_nonempty {S : Set E} (hS : IsOpen S) (hne : S.Nonempty) :
    0 < stdGaussian E S := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E, withDensity_apply _ hS.measurableSet]
  refine (setLIntegral_pos_iff (by fun_prop)).mpr ?_
  have hsupp : Function.support (fun x : E ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) =
      Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_univ, iff_true]
    exact mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _) (Real.exp_pos _)
  simpa [hsupp] using hS.measure_pos volume hne

/-- If `C` has nonempty interior, every $C$-pseudo-cone `K` has positive `stdGaussian E`-measure. -/
theorem stdGaussian_pos_of_interior_nonempty {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (hint : (interior (C : Set E)).Nonempty) : 0 < stdGaussian E K :=
  (stdGaussian_pos_of_isOpen_nonempty isOpen_interior (hK.interior_nonempty hint)).trans_le
    (measure_mono interior_subset)

/-- Real-valued strict positivity of `(stdGaussian E).real K` when `interior C` is nonempty. -/
theorem stdGaussian_real_pos {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    (hint : (interior (C : Set E)).Nonempty) : 0 < (stdGaussian E).real K :=
  ENNReal.toReal_pos (stdGaussian_pos_of_interior_nonempty hK hint).ne' (measure_ne_top _ _)

/-- If `C` has nonempty interior, every $C$-pseudo-cone `K` has positive Gaussian covolume. -/
theorem gaussianCovolume_pos {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    (hint : (interior (C : Set E)).Nonempty) : 0 < gaussianCovolume C K := by
  have hb_pos : 0 < pseudoConeDist K := hK.isPseudoCone.pseudoConeDist_pos
  obtain ⟨p, hp⟩ := hint
  have hne : (Metric.ball (0 : E) (pseudoConeDist K) ∩ interior (C : Set E)).Nonempty := by
    by_cases hp0 : p = 0
    · exact ⟨0, Metric.mem_ball_self hb_pos, hp0 ▸ hp⟩
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      refine ⟨(pseudoConeDist K / (2 * ‖p‖)) • p, ?_, smul_mem_interior_cone (by positivity) hp⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (pseudoConeDist K / (2 * ‖p‖)) * ‖p‖ = pseudoConeDist K / 2 := by
            field_simp [hp_pos.ne']
        _ < pseudoConeDist K := half_lt_self hb_pos
  refine (stdGaussian_pos_of_isOpen_nonempty (Metric.isOpen_ball.inter isOpen_interior)
    hne).trans_le (measure_mono fun y hy ↦ ⟨interior_subset hy.2, fun hyK ↦ ?_⟩)
  exact (mem_ball_zero_iff.mp hy.1).not_ge (pseudoConeDist_le_norm hyK)

/-- Real-valued strict positivity of `gaussianCovolumeReal C K` when `interior C` is nonempty. -/
theorem gaussianCovolumeReal_pos {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    (hint : (interior (C : Set E)).Nonempty) : 0 < gaussianCovolumeReal C K :=
  ENNReal.toReal_pos (gaussianCovolume_pos hK hint).ne' (gaussianCovolume_ne_top C K)

/-- Orthogonal invariance of `stdGaussian E` under linear isometry equivalences. -/
theorem map_linearIsometryEquiv_stdGaussian (g : E ≃ₗᵢ[ℝ] E) :
    (stdGaussian E).map g = stdGaussian E := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  have hvol : (volume : Measure E).map g.toMeasurableEquiv = volume := g.measurePreserving.map_eq
  rw [← g.coe_toMeasurableEquiv, g.toMeasurableEquiv.map_withDensity, hvol]
  exact withDensity_congr_ae (Eventually.of_forall fun x ↦ by simp [g.symm.norm_map])

/-- Orthogonal invariance of `gaussianCovolume` under linear isometry equivalences. -/
theorem gaussianCovolume_map_linearIsometryEquiv (C : ProperCone ℝ E) (K : Set E)
    (g : E ≃ₗᵢ[ℝ] E) :
    gaussianCovolume (C.map g.toContinuousLinearEquiv.toContinuousLinearMap) (g '' K) =
      gaussianCovolume C K := by
  have hpre : g.toMeasurableEquiv ⁻¹'
      ((C.map g.toContinuousLinearEquiv.toContinuousLinearMap : Set E) \ (g '' K)) =
      (C : Set E) \ K := by
    rw [coe_properCone_map_linearIsometryEquiv, ← Set.image_sdiff g.injective]
    exact g.injective.preimage_image _
  rw [gaussianCovolume_def, gaussianCovolume_def]
  conv_lhs => arg 1; rw [← map_linearIsometryEquiv_stdGaussian g, ← g.coe_toMeasurableEquiv]
  rw [g.toMeasurableEquiv.map_apply, hpre]

/-- Orthogonal invariance of `gaussianCovolumeReal` under linear isometry equivalences. -/
theorem gaussianCovolumeReal_map_linearIsometryEquiv (C : ProperCone ℝ E) (K : Set E)
    (g : E ≃ₗᵢ[ℝ] E) :
    gaussianCovolumeReal (C.map g.toContinuousLinearEquiv.toContinuousLinearMap) (g '' K) =
      gaussianCovolumeReal C K := by
  rw [gaussianCovolumeReal_def, gaussianCovolume_map_linearIsometryEquiv, gaussianCovolumeReal_def]

/-- Invariance of `gaussianCovolume` under negation `-K` inside `-C`. -/
theorem gaussianCovolume_neg (C : ProperCone ℝ E) (K : Set E) :
    gaussianCovolume (C.map (-ContinuousLinearMap.id ℝ E)) (-K) = gaussianCovolume C K := by
  let g := negLinearIsometryEquiv E
  have hg_clm : g.toContinuousLinearEquiv.toContinuousLinearMap = -ContinuousLinearMap.id ℝ E := by
    ext x; change -x = -x; rfl
  have hg_img : (g '' K) = -K := by
    ext x
    refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun hx ↦ ⟨-x, hx, by change -(-x) = x; exact neg_neg x⟩⟩
    change -y = x at h; rw [← h, Set.mem_neg, neg_neg]; exact hy
  simpa [hg_clm, hg_img] using gaussianCovolume_map_linearIsometryEquiv C K g

/-- Invariance of `gaussianCovolumeReal` under negation `-K` inside `-C`. -/
theorem gaussianCovolumeReal_neg (C : ProperCone ℝ E) (K : Set E) :
    gaussianCovolumeReal (C.map (-ContinuousLinearMap.id ℝ E)) (-K) = gaussianCovolumeReal C K := by
  rw [gaussianCovolumeReal_def, gaussianCovolume_neg, gaussianCovolumeReal_def]

private lemma ae_toSphere_notMem_frontier_cone (C : ProperCone ℝ E) :
    ∀ᵐ v : Metric.sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      v.1 ∉ frontier (C : Set E) := by
  simpa [ae_iff] using toSphere_frontier_cone_inter_sphere_eq_zero C

/-- **Polar formula for `gaussianCovolume` (`ENNReal` `lintegral` form)**. -/
theorem gaussianCovolume_eq_lintegral_omegaCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    gaussianCovolume C K =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ v in omegaCone C,
          ∫⁻ r in Set.Ioo 0 (pseudoRadialFun K v.1),
            ENNReal.ofReal (Real.exp (-r ^ 2 / 2) * r ^ (Module.finrank ℝ E - 1))
          ∂volume ∂(volume : Measure E).toSphere := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  set c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hS : MeasurableSet ((C : Set E) \ K) :=
    C.isClosed.measurableSet.diff hK.isClosed.measurableSet
  let f : E → ℝ≥0∞ :=
    ((C : Set E) \ K).indicator fun x ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2))
  have hf_meas : Measurable f := (Measurable.ennreal_ofReal (by fun_prop)).indicator hS
  rw [gaussianCovolume_def, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ hS]
  have hsplit : ∫⁻ x in (C : Set E) \ K, ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2)) ∂volume =
      ENNReal.ofReal c * ∫⁻ x, f x ∂volume := by
    rw [← lintegral_indicator hS, ← lintegral_const_mul _ hf_meas]
    exact lintegral_congr fun x ↦ by
      by_cases hx : x ∈ (C : Set E) \ K <;>
        simp [f, hx, ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
  rw [hsplit, lintegral_eq_lintegral_toSphere_lintegral_Ioi hf_meas]
  congr 1
  have hae : (fun v : Metric.sphere (0 : E) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • v.1))
      =ᵐ[(volume : Measure E).toSphere]
      (omegaCone C).indicator (fun v : Metric.sphere (0 : E) 1 ↦
        ∫⁻ r in Set.Ioo 0 (pseudoRadialFun K v.1),
          ENNReal.ofReal (Real.exp (-r ^ 2 / 2) * r ^ (Module.finrank ℝ E - 1))) := by
    filter_upwards [ae_toSphere_notMem_frontier_cone C] with v hv_fr
    by_cases hv : v ∈ omegaCone C
    · rw [indicator_of_mem hv]
      have hv_dom := interior_cone_subset_radialConeDomain hK hv
      have hset : Set.Ioi (0 : ℝ) ∩ {r : ℝ | r • v.1 ∈ (C : Set E) \ K} =
          Set.Ioo 0 (pseudoRadialFun K v.1) := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_sdiff,
          Set.mem_Ioo]
        refine ⟨fun ⟨hr, _, hrK⟩ ↦ ⟨hr, by_contra fun hge ↦ hrK
            ((smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone hv_dom hr).mpr (not_lt.mp hge))⟩,
          fun ⟨hr, hr_lt⟩ ↦ ⟨hr, C.smul_mem (interior_subset hv) hr.le, fun hrK ↦
            not_le_of_gt hr_lt ((smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone hv_dom hr).mp
              hrK)⟩⟩
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr0 : 0 < r
      · by_cases hrlt : r < pseudoRadialFun K v.1
        · have hr_mem : r • v.1 ∈ (C : Set E) \ K := by
            have h1 : r ∈ Set.Ioi (0 : ℝ) ∩ {r : ℝ | r • v.1 ∈ (C : Set E) \ K} :=
              hset.symm ▸ Set.mem_Ioo.mpr ⟨hr0, hrlt⟩
            exact h1.2
          rw [indicator_of_mem (Set.mem_Ioi.mpr hr0),
            indicator_of_mem (Set.mem_Ioo.mpr ⟨hr0, hrlt⟩)]
          dsimp [f]; rw [Set.indicator_of_mem hr_mem, norm_smul, Real.norm_of_nonneg hr0.le,
            norm_sphere_one v, mul_one, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), mul_comm]
        · have hr_nmem : r • v.1 ∉ (C : Set E) \ K := fun hmem ↦ by
            have h1 : r ∈ Set.Ioo 0 (pseudoRadialFun K v.1) := hset ▸ ⟨hr0, hmem⟩
            exact hrlt h1.2
          simp [f, hr0, hrlt, hr_nmem]
      · simp [f, hr0]
    · rw [indicator_of_notMem hv]
      have hv_notC : v.1 ∉ (C : Set E) := fun hvC ↦
        hv_fr (by rw [C.isClosed.frontier_eq]; exact ⟨hvC, hv⟩)
      refine lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun r (hr : 0 < r) ↦ ?_))
      have hr_notC : r • v.1 ∉ (C : Set E) := fun hmem ↦
        hv_notC ((inv_smul_smul₀ hr.ne' v.1) ▸ C.smul_mem hmem (inv_pos.mpr hr).le)
      simp [f, hr_notC]
  rw [lintegral_congr_ae hae, lintegral_indicator (isOpen_omegaCone C).measurableSet]

/-- **Polar formula for `gaussianCovolumeReal`**. -/
theorem gaussianCovolumeReal_eq_integral_omegaCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    gaussianCovolumeReal C K =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ v in omegaCone C,
          ∫ r in Set.Ioo 0 (pseudoRadialFun K v.1),
            Real.exp (-r ^ 2 / 2) * r ^ (Module.finrank ℝ E - 1)
          ∂volume ∂(volume : Measure E).toSphere := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  let ϕ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / 2) * r ^ (Module.finrank ℝ E - 1)
  have hϕ_int : IntegrableOn ϕ (Set.Ioi 0) volume :=
    integrableOn_Ioi_exp_mul_pow (Module.finrank ℝ E - 1)
  let F : Metric.sphere (0 : E) 1 → ℝ := fun v ↦ ∫ r in Set.Ioo 0 (pseudoRadialFun K v.1), ϕ r
  have hF_eq : ∀ v : Metric.sphere (0 : E) 1,
      ENNReal.ofReal (F v) =
        ∫⁻ r in Set.Ioo 0 (pseudoRadialFun K v.1), ENNReal.ofReal (ϕ r) := fun v ↦ by
    dsimp [F]
    rw [ofReal_integral_eq_lintegral_ofReal
      (hϕ_int.mono_set Set.Ioo_subset_Ioi_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr ↦ by
        dsimp [ϕ]; exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.1.le _)))]
  have hF_meas :
      AEStronglyMeasurable F ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
    have hcont : Continuous (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, ϕ r) := by
      rw [continuous_iff_continuousAt]
      exact fun x ↦
        ((by fun_prop : Continuous ϕ).integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
    have hcont_on : ContinuousOn
        (fun v : Metric.sphere (0 : E) 1 ↦ ∫ r in (0 : ℝ)..pseudoRadialFun K v.1, ϕ r)
        (omegaCone C) :=
      hcont.comp_continuousOn (continuousOn_pseudoRadialFun_omegaCone hK)
    have heq : (fun v : Metric.sphere (0 : E) 1 ↦ ∫ r in (0 : ℝ)..pseudoRadialFun K v.1, ϕ r)
        =ᵐ[(volume : Measure E).toSphere.restrict (omegaCone C)] F := by
      refine ae_restrict_of_forall_mem (isOpen_omegaCone C).measurableSet fun v _ ↦ ?_
      dsimp [F]; rw [intervalIntegral.integral_of_le (pseudoRadialFun_nonneg _ _),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact AEStronglyMeasurable.congr
      (hcont_on.aestronglyMeasurable (isOpen_omegaCone C).measurableSet) heq
  have hF_nonneg : 0 ≤ᵐ[(volume : Measure E).toSphere.restrict (omegaCone C)] F :=
    Eventually.of_forall fun v ↦ setIntegral_nonneg measurableSet_Ioo fun r hr ↦ by
      dsimp [ϕ]; exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.1.le _)
  rw [gaussianCovolumeReal_def, gaussianCovolume_eq_lintegral_omegaCone hK, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_pos two_pos Real.pi_pos).le _),
    integral_eq_lintegral_of_nonneg_ae hF_nonneg hF_meas]
  congr 2; exact setLIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v _ ↦ (hF_eq v).symm

/-- **Polar formula for `(stdGaussian E).real K`**. -/
theorem stdGaussian_real_eq_integral_omegaCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    (stdGaussian E).real K =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ v in omegaCone C,
          ∫ r in Set.Ioi (pseudoRadialFun K v.1),
            Real.exp (-r ^ 2 / 2) * r ^ (Module.finrank ℝ E - 1)
          ∂volume ∂(volume : Measure E).toSphere := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  let ϕ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / 2) * r ^ (Module.finrank ℝ E - 1)
  have hϕ_int : IntegrableOn ϕ (Set.Ioi 0) volume :=
    integrableOn_Ioi_exp_mul_pow (Module.finrank ℝ E - 1)
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (mul_pos two_pos Real.pi_pos).le _
  let g : E → ℝ := (C : Set E).indicator fun x ↦ c * Real.exp (-‖x‖ ^ 2 / 2)
  have hg_int : Integrable g volume := by
    have : Integrable (fun x : E ↦ c * Real.exp (-‖x‖ ^ 2 / 2)) volume := by
      let f_e : E → ℝ := fun x ↦ c * Real.exp (-‖x‖ ^ 2 / 2)
      have hlin : ∫⁻ x : E, ‖f_e x‖ₑ ∂volume = 1 := by
        have heq : (fun x : E ↦ ‖f_e x‖ₑ) = fun x : E ↦ ENNReal.ofReal (f_e x) := by
          ext x; rw [Real.eNorm_eq_ofReal (mul_nonneg hc_nn (Real.exp_pos _).le)]
        rw [heq]
        have hw := congrArg (fun μ : Measure E ↦ μ Set.univ)
          (TauCeti.Probability.stdGaussian_eq_withDensity_norm E)
        rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hw
        exact hw.symm
      exact ⟨(by fun_prop : Continuous f_e).aestronglyMeasurable,
        by rw [HasFiniteIntegral, hlin]; exact ENNReal.one_lt_top⟩
    exact this.indicator C.isClosed.measurableSet
  have hC_real : (stdGaussian E).real (C : Set E) =
      c * ∫ v in omegaCone C,
        ∫ r in Set.Ioi (0 : ℝ), ϕ r ∂volume ∂(volume : Measure E).toSphere := by
    have hg_eq : (stdGaussian E).real (C : Set E) = ∫ x, g x ∂volume := by
      rw [measureReal_def, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
        withDensity_apply _ C.isClosed.measurableSet,
        ← lintegral_indicator C.isClosed.measurableSet]
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ (C : Set E)
          · simp only [Pi.zero_apply, g, Set.indicator_of_mem hx]
            exact mul_nonneg hc_nn (Real.exp_pos _).le
          · simp only [Pi.zero_apply, g, Set.indicator_of_notMem hx, le_refl])
        hg_int.aestronglyMeasurable]
      congr 1; exact lintegral_congr fun x ↦ by by_cases hx : x ∈ C <;> simp [g, hx, c]
    rw [hg_eq, integral_eq_integral_toSphere_integral_Ioi g hg_int]
    have hae : (fun v : Metric.sphere (0 : E) 1 ↦
        ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • g (r • v.1))
        =ᵐ[(volume : Measure E).toSphere]
        (omegaCone C).indicator (fun _ ↦ c * ∫ r in Set.Ioi (0 : ℝ), ϕ r ∂volume) := by
      filter_upwards [ae_toSphere_notMem_frontier_cone C] with v hv_fr
      by_cases hv : v ∈ omegaCone C
      · rw [indicator_of_mem hv, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        have hmem : r • v.1 ∈ C := C.smul_mem (interior_subset hv) hr.le
        simp [g, hmem, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le, norm_sphere_one v, ϕ]
        ring
      · rw [indicator_of_notMem hv]
        have hv_notC : v.1 ∉ (C : Set E) := fun hvC ↦
          hv_fr (by rw [C.isClosed.frontier_eq]; exact ⟨hvC, hv⟩)
        refine setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) ↦ ?_
        have hr_notC : r • v.1 ∉ (C : Set E) := fun hmem ↦
          hv_notC ((inv_smul_smul₀ hr.ne' v.1) ▸ C.smul_mem hmem (inv_pos.mpr hr).le)
        simp [g, hr_notC]
    rw [integral_congr_ae hae, integral_indicator (isOpen_omegaCone C).measurableSet,
      integral_const_mul]
  have hsub : (stdGaussian E).real K =
      (stdGaussian E).real (C : Set E) - gaussianCovolumeReal C K := by
    linarith [stdGaussian_real_add_gaussianCovolumeReal_eq hK]
  rw [hsub, hC_real, gaussianCovolumeReal_eq_integral_omegaCone hK, ← mul_sub]
  congr 1
  have hI_int1 : IntegrableOn (fun _ : Metric.sphere (0 : E) 1 ↦ ∫ r in Set.Ioi (0 : ℝ), ϕ r)
      (omegaCone C) (volume : Measure E).toSphere := integrable_const _
  have hI_int2 : IntegrableOn (fun v : Metric.sphere (0 : E) 1 ↦
      ∫ r in Set.Ioo 0 (pseudoRadialFun K v.1), ϕ r)
      (omegaCone C) (volume : Measure E).toSphere := by
    have hcont : Continuous (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, ϕ r) := by
      rw [continuous_iff_continuousAt]
      exact fun x ↦
        ((by fun_prop : Continuous ϕ).integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
    have hcont_on : ContinuousOn
        (fun v : Metric.sphere (0 : E) 1 ↦ ∫ r in (0 : ℝ)..pseudoRadialFun K v.1, ϕ r)
        (omegaCone C) :=
      hcont.comp_continuousOn (continuousOn_pseudoRadialFun_omegaCone hK)
    have heq : (fun v : Metric.sphere (0 : E) 1 ↦ ∫ r in (0 : ℝ)..pseudoRadialFun K v.1, ϕ r)
        =ᵐ[(volume : Measure E).toSphere.restrict (omegaCone C)]
        (fun v ↦ ∫ r in Set.Ioo 0 (pseudoRadialFun K v.1), ϕ r) := by
      refine ae_restrict_of_forall_mem (isOpen_omegaCone C).measurableSet fun v _ ↦ ?_
      dsimp; rw [intervalIntegral.integral_of_le (pseudoRadialFun_nonneg _ _),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine Integrable.of_bound (AEStronglyMeasurable.congr
      (hcont_on.aestronglyMeasurable (isOpen_omegaCone C).measurableSet) heq)
      (∫ r in Set.Ioi (0 : ℝ), ϕ r) (Eventually.of_forall fun v ↦ ?_)
    have hnn : 0 ≤ ∫ r in Set.Ioo 0 (pseudoRadialFun K v.1), ϕ r :=
      setIntegral_nonneg measurableSet_Ioo fun r hr ↦ by
        dsimp [ϕ]; exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.1.le _)
    rw [Real.norm_of_nonneg hnn]
    exact setIntegral_mono_set hϕ_int ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun r (hr : 0 < r) ↦
        mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.le _))) (Eventually.of_forall fun _ h ↦ h.1)
  rw [← integral_sub hI_int1 hI_int2]
  refine setIntegral_congr_fun (isOpen_omegaCone C).measurableSet fun v hv ↦ ?_
  have hρ_pos := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK hv)).1
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (pseudoRadialFun K v.1))
      (Set.Ici (pseudoRadialFun K v.1)) :=
    Set.disjoint_iff.mpr fun r ⟨hr1, hr2⟩ ↦ not_lt_of_ge hr2 hr1.2
  have hunion : Set.Ioo 0 (pseudoRadialFun K v.1) ∪ Set.Ici (pseudoRadialFun K v.1) =
      Set.Ioi 0 := by
    ext r; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    exact ⟨fun hr ↦ hr.elim (fun h ↦ h.1) (fun h ↦ hρ_pos.trans_le h),
      fun hr ↦ (lt_or_ge r _).imp (fun hlt ↦ ⟨hr, hlt⟩) fun hle ↦ hle⟩
  have hIoi_eq : ∫ r in Set.Ioi (pseudoRadialFun K v.1), ϕ r =
      ∫ r in Set.Ici (pseudoRadialFun K v.1), ϕ r := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hsplit := setIntegral_union hdisj measurableSet_Ici (hϕ_int.mono_set Set.Ioo_subset_Ioi_self)
    (hϕ_int.mono_set (Set.Ici_subset_Ioi.mpr hρ_pos))
  rw [hunion, ← hIoi_eq] at hsplit
  linarith

end GaussianCovolume

/-! ### Continuity under $C$-pseudo-cone convergence -/

section CovolumeContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pointwise convergence of radial functions under `TendstoPseudoCone`**. -/
theorem tendsto_pseudoRadialFun_of_tendstoPseudoCone {C : ProperCone ℝ E} {v₀ : E}
    (hv₀ : -v₀ ∈ interior (polarCone C : Set E)) {K_seq : ℕ → Set E} {K₀ : Set E}
    (hK_seq : ∀ j : ℕ, IsCPseudoCone C (K_seq j)) (hK₀ : IsCPseudoCone C K₀)
    (htend : TendstoPseudoCone C v₀ K_seq K₀) :
    ∀ v ∈ omegaCone C,
      Tendsto (fun j ↦ pseudoRadialFun (K_seq j) v.1) atTop (𝓝 (pseudoRadialFun K₀ v.1)) := by
  intro v hv
  have hv_dom := interior_cone_subset_radialConeDomain hK₀ hv
  obtain ⟨hρ₀, _, _⟩ := exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone hv_dom
  set ρ₀ := pseudoRadialFun K₀ v.1
  obtain ⟨t₀, _, hcap_seq, hcap₀, hhd⟩ := htend
  rw [Metric.tendsto_nhds]; intro ε hε
  set ε' := min (ε / 2) (ρ₀ / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hρ₀)
  have hlow_ev : ∀ᶠ j in atTop, ρ₀ - ε' < pseudoRadialFun (K_seq j) v.1 := by
    set y := (ρ₀ - ε') • v.1
    have hy_notK₀ : y ∉ K₀ := fun hyK ↦ by
      have hle := (smul_mem_iff_pseudoRadialFun_le hK₀.isPseudoCone hv_dom
        (by linarith [min_le_right (ε / 2) (ρ₀ / 2)] : 0 < ρ₀ - ε')).mp hyK
      linarith
    obtain ⟨δ, hδ, hball_disj⟩ := Metric.isOpen_iff.mp hK₀.isClosed.isOpen_compl y hy_notK₀
    set t := max t₀ (⟪y, v₀⟫ + 1); have ht_ge : t₀ ≤ t := le_max_left _ _
    have hbdd := (isCompact_coneCap hv₀ t).isBounded
    filter_upwards [(Metric.tendsto_nhds.mp (hhd t ht_ge)) δ hδ] with j hj
    by_contra hle; push Not at hle
    have hy_mem : y ∈ K_seq j ∩ coneCap C v₀ t :=
      ⟨(smul_mem_iff_pseudoRadialFun_le (hK_seq j).isPseudoCone
        (interior_cone_subset_radialConeDomain (hK_seq j) hv)
        (by linarith [min_le_right (ε / 2) (ρ₀ / 2)] : 0 < ρ₀ - ε')).mpr hle,
       C.smul_mem (interior_subset hv) (by linarith [min_le_right (ε / 2) (ρ₀ / 2)]),
       le_trans (by linarith) (le_max_right _ _)⟩
    obtain ⟨z, hz, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt hy_mem
      (by simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj)
      (hausdorffEDist_ne_top_of_nonempty_of_bounded
        ((hcap_seq j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v₀ ht_ge)))
        (hcap₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v₀ ht_ge)))
        (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right))
    exact (hball_disj (by simpa [Metric.mem_ball, dist_comm] using hdist)) hz.1
  have hup_ev : ∀ᶠ j in atTop, pseudoRadialFun (K_seq j) v.1 < ρ₀ + ε' := by
    set z₀ := (ρ₀ + ε' / 2) • v.1
    have hz₀_int : z₀ ∈ interior K₀ := by
      obtain ⟨_, hr₀_mem, _⟩ := exists_smul_eq_pseudoRadialFun hK₀.isPseudoCone hv_dom
      refine interior_maximal ?_ ((Homeomorph.addLeft (ρ₀ • v.1)).isOpenMap _ isOpen_interior)
        ⟨(ε' / 2) • v.1, smul_mem_interior_cone (half_pos hε'_pos) hv, by
          change ρ₀ • v.1 + (ε' / 2) • v.1 = z₀; dsimp [z₀]; rw [add_smul]⟩
      rintro z ⟨w, hw, hweq⟩
      exact hweq ▸ hK₀.add_mem_of_mem_cone hr₀_mem (interior_subset hw)
    obtain ⟨δ₁, hδ₁, hball_K₀⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀_int
    obtain ⟨δ₂, hδ₂, hball_C⟩ := Metric.isOpen_iff.mp isOpen_interior z₀
      (smul_mem_interior_cone (by linarith) hv)
    set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
    set t := max t₀ (⟪z₀, v₀⟫ + δ * ‖v₀‖ + 1); have ht_ge : t₀ ≤ t := le_max_left _ _
    have hball_sub : Metric.ball z₀ δ ⊆ K₀ ∩ coneCap C v₀ t := fun z hz ↦ by
      refine ⟨interior_subset (hball_K₀ (mem_ball_iff_norm.mpr
          ((mem_ball_iff_norm.mp hz).trans_le (min_le_left _ _)))),
        interior_subset (hball_C (mem_ball_iff_norm.mpr
          ((mem_ball_iff_norm.mp hz).trans_le (min_le_right _ _)))), ?_⟩
      have h1 : ⟪z - z₀, v₀⟫ ≤ δ * ‖v₀‖ := (le_abs_self _).trans
        ((abs_real_inner_le_norm (z - z₀) v₀).trans (mul_le_mul_of_nonneg_right
          (mem_ball_iff_norm.mp hz).le (norm_nonneg _)))
      rw [show ⟪z, v₀⟫ = ⟪z₀, v₀⟫ + ⟪z - z₀, v₀⟫ by rw [← inner_add_left, add_sub_cancel]]
      exact le_trans (by linarith) (le_max_right _ _)
    have hbdd := (isCompact_coneCap hv₀ t).isBounded
    filter_upwards [(Metric.tendsto_nhds.mp (hhd t ht_ge)) (δ / 2) (half_pos hδ)] with j hj
    have hj_lt : hausdorffDist (K_seq j ∩ coneCap C v₀ t) (K₀ ∩ coneCap C v₀ t) < δ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
    have hz₀_mem : z₀ ∈ K_seq j := by
      by_contra hz₀_not
      obtain ⟨f_hb, γ, hA_lt, hz₀_gt⟩ := geometric_hahn_banach_closed_point
        ((hK_seq j).convex.inter (convex_coneCap C v₀ t))
        ((hK_seq j).isClosed.inter (isClosed_coneCap C v₀ t)) (fun h ↦ hz₀_not h.1)
      let w₀ := (InnerProductSpace.toDual ℝ E).symm f_hb
      have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
        obtain ⟨q, hq⟩ :=
          (hcap_seq j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v₀ ht_ge))
        have h1 : ⟪w₀, q⟫ < γ := by simpa [w₀] using hA_lt q hq
        have h2 : γ < ⟪w₀, z₀⟫ := by simpa [w₀] using hz₀_gt
        simp [h0] at h1 h2; linarith
      let w : E := ‖w₀‖⁻¹ • w₀
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
      let z' : E := z₀ + (δ / 2) • w
      have hz'_ball : z' ∈ Metric.ball z₀ δ := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hδ).le, hw_norm, mul_one]; exact half_lt_self hδ
      obtain ⟨x, hxA, hx_dist⟩ := exists_dist_lt_of_hausdorffDist_lt' (hball_sub hz'_ball) hj_lt
        (hausdorffEDist_ne_top_of_nonempty_of_bounded
          ((hcap_seq j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v₀ ht_ge)))
          (hcap₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v₀ ht_ge)))
          (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right))
      have hinner_diff : ⟪w, z₀ - x⟫ > 0 := by
        have h1 : ⟪w₀, x⟫ < γ := by simpa [w₀] using hA_lt x hxA
        have h2 : γ < ⟪w₀, z₀⟫ := by simpa [w₀] using hz₀_gt
        rw [real_inner_smul_left, inner_sub_right]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw₀_ne)) (by linarith)
      have hcs := abs_real_inner_le_norm w (z' - x); rw [hw_norm, one_mul] at hcs
      have h1 : ⟪w, z' - x⟫ = ⟪w, z₀ - x⟫ + δ / 2 := by
        dsimp [z']; rw [show z₀ + (δ / 2) • w - x = (z₀ - x) + (δ / 2) • w by abel,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm,
          one_pow, mul_one]
      rw [dist_comm, dist_eq_norm] at hx_dist; linarith [(le_abs_self _).trans hcs]
    exact ((smul_mem_iff_pseudoRadialFun_le (hK_seq j).isPseudoCone
      (interior_cone_subset_radialConeDomain (hK_seq j) hv)
      (by linarith : 0 < ρ₀ + ε' / 2)).mp hz₀_mem).trans_lt (by linarith)
  filter_upwards [hlow_ev, hup_ev] with j hlow hup
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left (ε / 2) (ρ₀ / 2)], by linarith [min_le_left (ε / 2) (ρ₀ / 2)]⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **Continuity of `gaussianCovolumeReal` under `TendstoPseudoCone`**. -/
theorem tendsto_gaussianCovolumeReal_of_tendstoPseudoCone {C : ProperCone ℝ E} {v₀ : E}
    (hv₀ : -v₀ ∈ interior (polarCone C : Set E)) {K_seq : ℕ → Set E} {K₀ : Set E}
    (hK_seq : ∀ j : ℕ, IsCPseudoCone C (K_seq j)) (hK₀ : IsCPseudoCone C K₀)
    (htend : TendstoPseudoCone C v₀ K_seq K₀) :
    Tendsto (fun j ↦ gaussianCovolumeReal C (K_seq j)) atTop
      (𝓝 (gaussianCovolumeReal C K₀)) := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK₀.isPseudoCone
  rw [show (fun j ↦ gaussianCovolumeReal C (K_seq j)) = fun j ↦
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ v in omegaCone C, ∫ r in Set.Ioo 0 (pseudoRadialFun (K_seq j) v.1),
          Real.exp (-r ^ 2 / 2) * r ^ (Module.finrank ℝ E - 1)
          ∂volume ∂(volume : Measure E).toSphere
    from funext fun j ↦ gaussianCovolumeReal_eq_integral_omegaCone (hK_seq j),
    gaussianCovolumeReal_eq_integral_omegaCone hK₀]
  refine tendsto_const_nhds.mul ?_
  let ϕ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / 2) * r ^ (Module.finrank ℝ E - 1)
  have hG_cont : Continuous (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, ϕ r) := by
    rw [continuous_iff_continuousAt]
    exact fun x ↦
      ((by fun_prop : Continuous ϕ).integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  let F : ℕ → Metric.sphere (0 : E) 1 → ℝ := fun j v ↦
    ∫ r in Set.Ioo 0 (pseudoRadialFun (K_seq j) v.1), ϕ r
  have hF_meas : ∀ j, AEStronglyMeasurable (F j)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) := fun j ↦ by
    have heqF :
        (fun v : Metric.sphere (0 : E) 1 ↦ ∫ r in (0 : ℝ)..pseudoRadialFun (K_seq j) v.1, ϕ r)
        =ᵐ[(volume : Measure E).toSphere.restrict (omegaCone C)] F j := by
      refine ae_restrict_of_forall_mem (isOpen_omegaCone C).measurableSet fun v _ ↦ ?_
      dsimp [F]; rw [intervalIntegral.integral_of_le (pseudoRadialFun_nonneg _ _),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact AEStronglyMeasurable.congr
      ((hG_cont.comp_continuousOn (continuousOn_pseudoRadialFun_omegaCone
        (hK_seq j))).aestronglyMeasurable (isOpen_omegaCone C).measurableSet) heqF
  have hF_bound : ∀ j, ∀ᵐ v ∂((volume : Measure E).toSphere.restrict (omegaCone C)),
      ‖F j v‖ ≤ ∫ r in Set.Ioi (0 : ℝ), ϕ r := fun j ↦ Eventually.of_forall fun v ↦ by
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun r hr ↦ by
      dsimp [ϕ]; exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.1.le _))]
    exact setIntegral_mono_set (integrableOn_Ioi_exp_mul_pow (Module.finrank ℝ E - 1))
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun r (hr : 0 < r) ↦
          mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.le _)))
      (Eventually.of_forall fun _ h ↦ h.1)
  have hF_tend : ∀ᵐ v ∂((volume : Measure E).toSphere.restrict (omegaCone C)),
      Tendsto (fun j ↦ F j v) atTop (𝓝 (∫ r in Set.Ioo 0 (pseudoRadialFun K₀ v.1), ϕ r)) := by
    rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
    refine Eventually.of_forall fun v hv ↦ ?_
    have heq_seq : (fun j ↦ F j v) =
        fun j ↦ ∫ r in (0 : ℝ)..pseudoRadialFun (K_seq j) v.1, ϕ r := by
      ext j; dsimp [F]; rw [intervalIntegral.integral_of_le (pseudoRadialFun_nonneg _ _),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have heq_lim : ∫ r in Set.Ioo 0 (pseudoRadialFun K₀ v.1), ϕ r =
        ∫ r in (0 : ℝ)..pseudoRadialFun K₀ v.1, ϕ r := by
      rw [intervalIntegral.integral_of_le (pseudoRadialFun_nonneg _ _),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [heq_seq, heq_lim]
    exact hG_cont.continuousAt.tendsto.comp
      (tendsto_pseudoRadialFun_of_tendstoPseudoCone hv₀ hK_seq hK₀ htend v hv)
  exact tendsto_integral_of_dominated_convergence _ hF_meas (integrable_const _) hF_bound hF_tend

/-- **Continuity of `(stdGaussian E).real` under `TendstoPseudoCone`**. -/
theorem tendsto_stdGaussian_real_of_tendstoPseudoCone {C : ProperCone ℝ E} {v₀ : E}
    (hv₀ : -v₀ ∈ interior (polarCone C : Set E)) {K_seq : ℕ → Set E} {K₀ : Set E}
    (hK_seq : ∀ j : ℕ, IsCPseudoCone C (K_seq j)) (hK₀ : IsCPseudoCone C K₀)
    (htend : TendstoPseudoCone C v₀ K_seq K₀) :
    Tendsto (fun j ↦ (stdGaussian E).real (K_seq j)) atTop (𝓝 ((stdGaussian E).real K₀)) := by
  have heq : (fun j ↦ (stdGaussian E).real (K_seq j)) =
      fun j ↦ (stdGaussian E).real (C : Set E) - gaussianCovolumeReal C (K_seq j) := by
    ext j; linarith [stdGaussian_real_add_gaussianCovolumeReal_eq (hK_seq j)]
  rw [heq, show (stdGaussian E).real K₀ = (stdGaussian E).real (C : Set E) -
      gaussianCovolumeReal C K₀ by linarith [stdGaussian_real_add_gaussianCovolumeReal_eq hK₀]]
  exact tendsto_const_nhds.sub
    (tendsto_gaussianCovolumeReal_of_tendstoPseudoCone hv₀ hK_seq hK₀ htend)

end CovolumeContinuity

/-! ### Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

private lemma nonempty_cone_nonnegQuadrantFinTwo :
    ∃ p ∈ nonnegQuadrantFinTwo, p ≠ 0 := by
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  exact ⟨p, ⟨zero_le_one, zero_le_one⟩, fun h0 ↦ by
    have h : p 0 = 0 := by rw [h0]; rfl
    simp [p] at h⟩

/-- Positive witness: `diagWulffFinTwo` has strictly positive Gaussian covolume in
`nonnegQuadrantFinTwo`. -/
theorem gaussianCovolumeReal_pos_diagWulffFinTwo :
    0 < gaussianCovolumeReal nonnegQuadrantFinTwo diagWulffFinTwo :=
  gaussianCovolumeReal_pos
    (diagWulffFinTwo_def ▸ isCPseudoCone_coneWulffShape nonempty_cone_nonnegQuadrantFinTwo
      (Set.singleton_nonempty negDiagUnitFinTwo) isCompact_singleton
      (Set.singleton_subset_iff.mpr mem_omegaDualCone_negDiagUnitFinTwo)
      continuousOn_const fun _ _ ↦ zero_lt_one)
    interior_nonnegQuadrantFinTwo_nonempty

/-- Continuity witness: the Gaussian covolume of `(1 + (j + 1)⁻¹) • diagWulffFinTwo` converges
to `gaussianCovolumeReal nonnegQuadrantFinTwo diagWulffFinTwo`. -/
theorem tendsto_gaussianCovolumeReal_diagWulffFinTwo_smul :
    Tendsto
      (fun j : ℕ ↦ gaussianCovolumeReal nonnegQuadrantFinTwo
        ((1 + ((j : ℝ) + 1)⁻¹) • diagWulffFinTwo))
      atTop (𝓝 (gaussianCovolumeReal nonnegQuadrantFinTwo diagWulffFinTwo)) := by
  have hK := isCPseudoCone_coneWulffShape nonempty_cone_nonnegQuadrantFinTwo
    (Set.singleton_nonempty negDiagUnitFinTwo) isCompact_singleton
    (Set.singleton_subset_iff.mpr mem_omegaDualCone_negDiagUnitFinTwo)
    continuousOn_const (fun _ _ ↦ zero_lt_one)
  rw [← diagWulffFinTwo_def] at hK
  have hsmul_eq : ∀ j : ℕ, (1 + ((j : ℝ) + 1)⁻¹) • diagWulffFinTwo =
      coneWulffShape nonnegQuadrantFinTwo {negDiagUnitFinTwo}
        (fun _ ↦ 1 + ((j : ℝ) + 1)⁻¹) := fun j ↦ by
    rw [diagWulffFinTwo_def, ← coneWulffShape_smul_pos _ _ _ (by positivity)]
    congr 1; ext u; simp
  have hv₀ : -(-negDiagUnitFinTwo.1) ∈ interior (polarCone nonnegQuadrantFinTwo : Set _) := by
    rw [neg_neg]; exact mem_omegaDualCone_negDiagUnitFinTwo
  have htend_cone := tendstoPseudoCone_coneWulffShape nonempty_cone_nonnegQuadrantFinTwo hv₀
    (Set.singleton_nonempty negDiagUnitFinTwo) isCompact_singleton
    (Set.singleton_subset_iff.mpr mem_omegaDualCone_negDiagUnitFinTwo)
    (fun _ ↦ continuousOn_const)
    (fun (j : ℕ) _ _ ↦ add_pos zero_lt_one (inv_pos.mpr (Nat.cast_add_one_pos j)))
    continuousOn_const (fun _ _ ↦ zero_lt_one) (by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [(tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).eventually
        (Metric.ball_mem_nhds 0 hε)] with j hj u _
      have hpos : (0 : ℝ) < (j : ℝ) + 1 := Nat.cast_add_one_pos j
      rw [Real.dist_eq, show (1 : ℝ) - (1 + ((j : ℝ) + 1)⁻¹) = -((j : ℝ) + 1)⁻¹ by ring,
        abs_neg, abs_of_pos (inv_pos.mpr hpos)]
      rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos)] at hj
      exact hj)
  simpa [hsmul_eq, ← diagWulffFinTwo_def] using
    tendsto_gaussianCovolumeReal_of_tendstoPseudoCone hv₀
      (fun j ↦ by
        rw [← hsmul_eq j]
        exact hK.smul_pos (add_pos zero_lt_one (inv_pos.mpr (Nat.cast_add_one_pos j))))
      hK htend_cone

end EuclideanFinTwoWitnesses

end Convex
