module

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Uniform.Ball.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Ball-Cap Measure Bounds and Proportional Geodesic Expansion on the Unit Sphere

This module establishes two concentration phenomena for the normalized uniform surface probability
measure `TauCeti.Probability.uniformSphereMeasure E` on the unit sphere `Metric.sphere (0 : E) 1`
of a finite-dimensional real inner product space `E`:

1. **High-dimensional spherical ball-cap volume bound**: above the explicit dimension threshold
   `ProbabilityTheory.sphereBallVolThreshold δ`, every intersection of `Metric.sphere (0 : E) 1`
   with a closed Euclidean ball `Metric.closedBall x δ` of radius `δ > 0` has uniform sphere
   measure at most `2 * δ ^ Module.finrank ℝ E` (both in `ℝ≥0∞` and `.toReal`). For `δ ≥ 1 / 2`,
   this follows directly from the spherical isodiametric inequality
   `TauCeti.Probability.uniformSphereMeasure_le_ofReal_pow_of_diam_le`, whereas for `0 < δ < 1 / 2`
   the cap embeds into a radially shifted ball around `√(1 - δ²) • (‖x‖⁻¹ • x)` and is bounded via
   the polar factorization of `TauCeti.Probability.uniformBallMeasure`.
2. **Artstein proportional geodesic expansion concentration for linear subspheres**: for the
   `ε`-geodesic neighborhood `ProbabilityTheory.sphereGeodesicExpansion ε A` under
   `Metric.sphericalDist 1`, the expansion of the linear subsphere `{v | (v : E) ∈ W}` of a
   nontrivial closed subspace `W` coincides with `{u | Real.cos ε ≤ ‖W.starProjection (u : E)‖}`
   for `ε ∈ [0, π]` (and equals `Set.univ` for `π / 2 ≤ ε`). In finite dimension, the squared
   projection norm `‖W.starProjection (u : E)‖ ^ 2` follows `betaMeasure (m / 2) ((n - m) / 2)`,
   yielding a sharp `0`-`1` concentration dichotomy around the critical angle `arcsin √(1 - α)` when
   `dim (W n) / n → α ∈ (0, 1)`.

## Main declarations

* `ProbabilityTheory.sphereBallVolThreshold`, `ProbabilityTheory.sphereBallVolThreshold_def`,
  `ProbabilityTheory.uniformSphereMeasure_closedBall_le_ofReal_two_mul_pow`,
  `ProbabilityTheory.uniformSphereMeasure_closedBall_le_two_mul_pow`,
  `ProbabilityTheory.eventually_uniformSphereMeasure_closedBall_le_two_mul_pow`: explicit
  dimension threshold and exponential ball-cap spherical measure upper bounds.
* `ProbabilityTheory.sphereGeodesicExpansion`, `ProbabilityTheory.sphereGeodesicExpansion_def`,
  `ProbabilityTheory.mem_sphereGeodesicExpansion_iff`,
  `ProbabilityTheory.mem_sphereGeodesicExpansion_submodule_iff`,
  `ProbabilityTheory.sphereGeodesicExpansion_submodule_eq_univ`: intrinsic geodesic expansion on
  the unit sphere and exact orthogonal-projection characterization for linear subspheres.
* `ProbabilityTheory.map_norm_sq_starProjection_uniformSphereMeasure`,
  `ProbabilityTheory.tendsto_uniformSphereMeasure_geodesicExpansion_one`,
  `ProbabilityTheory.tendsto_uniformSphereMeasure_geodesicExpansion_zero`: Beta law of the squared
  subspace projection on the unit sphere and Artstein's sharp `0`-`1` geodesic expansion
  concentration theorems.
* Concrete witnesses and sharpness results on `EuclideanSpace ℝ (Fin 3)`,
  `EuclideanSpace ℝ (Fin 1)`, and coordinate subspace families at `α = 1 / 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Ball-Cap Spherical Measure Upper Bound -/

section BallCapBound

/-- Dimension threshold above which every unit-sphere section of a closed `δ`-ball in `E` has
uniform sphere measure at most `2 * δ ^ dim E`. -/
def sphereBallVolThreshold (δ : ℝ) : ℕ :=
  if δ < 1 / 2 then Nat.ceil (Real.log (1 / 2) / Real.log (1 - 2 * δ ^ 2)) + 1 else 1

/-- Definitional unfolding of `ProbabilityTheory.sphereBallVolThreshold`. -/
theorem sphereBallVolThreshold_def (δ : ℝ) :
    sphereBallVolThreshold δ =
      if δ < 1 / 2 then Nat.ceil (Real.log (1 / 2) / Real.log (1 - 2 * δ ^ 2)) + 1 else 1 :=
  (rfl)

/-- For `1 / 2 ≤ δ`, the dimension threshold `ProbabilityTheory.sphereBallVolThreshold δ` equals
`1`. -/
theorem sphereBallVolThreshold_of_one_half_le {δ : ℝ} (hδ : 1 / 2 ≤ δ) :
    sphereBallVolThreshold δ = 1 := by
  rw [sphereBallVolThreshold_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hδ)

/-- The dimension threshold `ProbabilityTheory.sphereBallVolThreshold δ` is always at least `1`. -/
theorem one_le_sphereBallVolThreshold (δ : ℝ) : 1 ≤ sphereBallVolThreshold δ := by
  rw [sphereBallVolThreshold_def]
  split_ifs <;> omega

/-- The dimension threshold `ProbabilityTheory.sphereBallVolThreshold δ` is strictly positive. -/
theorem sphereBallVolThreshold_pos (δ : ℝ) : 0 < sphereBallVolThreshold δ :=
  one_le_sphereBallVolThreshold δ

/-- Above `ProbabilityTheory.sphereBallVolThreshold δ`, `(1 - 2 * δ ^ 2) ^ n ≤ 1 / 2` whenever
`0 < δ < 1 / 2`. -/
theorem pow_one_sub_two_sq_le_one_half_of_sphereBallVolThreshold_le {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) {n : ℕ} (hn : sphereBallVolThreshold δ ≤ n) :
    (1 - 2 * δ ^ 2) ^ n ≤ 1 / 2 := by
  rw [sphereBallVolThreshold_def, ite_eq_left_iff.mpr (fun h ↦ absurd hδ1 h)] at hn
  set q : ℝ := 1 - 2 * δ ^ 2
  have hq_pos : 0 < q := by simp only [q]; nlinarith
  have hq_lt : q < 1 := by simp only [q]; nlinarith [sq_pos_of_pos hδ0]
  have hlog_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt
  have hceil : Real.log (1 / 2) / Real.log q ≤ (n : ℝ) := by
    have h1 : Real.log (1 / 2) / Real.log q ≤
        (Nat.ceil (Real.log (1 / 2) / Real.log q) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.log (1 / 2) / Real.log q) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.log (1 / 2) / Real.log q) ≤ n)
    exact h1.trans h2
  have hmul : (n : ℝ) * Real.log q ≤ Real.log (1 / 2) := by
    have h := mul_le_mul_of_nonpos_right hceil hlog_neg.le
    rwa [div_mul_cancel₀ _ hlog_neg.ne] at h
  rw [← Real.log_pow] at hmul
  exact (Real.log_le_log_iff (pow_pos hq_pos n) (by norm_num)).mp hmul

private lemma sphere_closedBall_subset_shifted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {x : E} (hx : x ≠ 0) :
    {u : sphere (0 : E) 1 | (u : E) ∈ closedBall x δ} ⊆
      {u : sphere (0 : E) 1 |
        (u : E) ∈ closedBall (Real.sqrt (1 - δ ^ 2) • (‖x‖⁻¹ • x)) δ} := by
  intro u hu
  simp only [mem_ofPred_eq, mem_closedBall, dist_eq_norm] at hu ⊢
  set w : E := ‖x‖⁻¹ • x
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hw_norm : ‖w‖ = 1 := by
    simp [w, norm_smul, inv_mul_cancel₀ hx_norm_pos.ne']
  have hxw : x = ‖x‖ • w := by
    simp [w, smul_smul, mul_inv_cancel₀ hx_norm_pos.ne']
  have hu_norm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hsq_in : ‖(u : E) - x‖ ^ 2 ≤ δ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hδ0.le).mpr hu
  have hinner_x : 1 - δ ^ 2 + ‖x‖ ^ 2 ≤ 2 * ⟪(u : E), x⟫ := by
    rw [norm_sub_sq_real, hu_norm, one_pow] at hsq_in
    linarith
  have hamgm : 2 * Real.sqrt (1 - δ ^ 2) * ‖x‖ ≤ (1 - δ ^ 2) + ‖x‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (1 - δ ^ 2) - ‖x‖) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt (1 - δ ^ 2) ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hinner_w : Real.sqrt (1 - δ ^ 2) ≤ ⟪(u : E), w⟫ := by
    have h1 : 2 * ‖x‖ * Real.sqrt (1 - δ ^ 2) ≤ 2 * ‖x‖ * ⟪(u : E), w⟫ := by
      have h2 : ⟪(u : E), x⟫ = ‖x‖ * ⟪(u : E), w⟫ := by
        conv_lhs => rw [hxw]
        rw [real_inner_smul_right]
      linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hx0_norm_sq : ‖Real.sqrt (1 - δ ^ 2) • w‖ ^ 2 = 1 - δ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hw_norm, mul_one,
      Real.sq_sqrt (by nlinarith)]
  have hsq_out : ‖(u : E) - Real.sqrt (1 - δ ^ 2) • w‖ ^ 2 ≤ δ ^ 2 := by
    rw [norm_sub_sq_real, hu_norm, one_pow, hx0_norm_sq, real_inner_smul_right]
    have hpos_sqrt : 0 ≤ Real.sqrt (1 - δ ^ 2) := Real.sqrt_nonneg _
    have hprod : 1 - δ ^ 2 ≤ Real.sqrt (1 - δ ^ 2) * ⟪(u : E), w⟫ := by
      calc 1 - δ ^ 2 = Real.sqrt (1 - δ ^ 2) * Real.sqrt (1 - δ ^ 2) :=
            (Real.mul_self_sqrt (by nlinarith)).symm
        _ ≤ Real.sqrt (1 - δ ^ 2) * ⟪(u : E), w⟫ :=
            mul_le_mul_of_nonneg_left hinner_w hpos_sqrt
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) hδ0.le).mp hsq_out

private lemma mem_closedBall_shifted_of_sphereDirection_and_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (u₀ : sphere (0 : E) 1) {x₀ : E} (hx₀ : ‖x₀‖ ^ 2 = 1 - δ ^ 2) {y : E}
    (hy_norm : ‖y‖ ∈ Ioo (1 - 2 * δ ^ 2) 1)
    (hy_dir : (TauCeti.sphereDirection u₀ y : E) ∈ closedBall x₀ δ) :
    y ∈ closedBall x₀ δ := by
  have hq_pos : 0 < 1 - 2 * δ ^ 2 := by nlinarith
  have hy_norm_pos : 0 < ‖y‖ := hq_pos.trans hy_norm.1
  set d : sphere (0 : E) 1 := TauCeti.sphereDirection u₀ y
  have hy_eq : y = ‖y‖ • (d : E) := (TauCeti.norm_smul_sphereDirection u₀ y).symm
  have hd_norm : ‖(d : E)‖ = 1 := norm_eq_of_mem_sphere d
  have hd_ball : ‖(d : E) - x₀‖ ^ 2 ≤ δ ^ 2 := by
    rw [mem_closedBall, dist_eq_norm] at hy_dir
    exact (sq_le_sq₀ (norm_nonneg _) hδ0.le).mpr hy_dir
  have hinner : 1 - δ ^ 2 ≤ ⟪(d : E), x₀⟫ := by
    rw [norm_sub_sq_real, hd_norm, one_pow, hx₀] at hd_ball
    linarith
  have hquad : (‖y‖ - 1) * (‖y‖ - (1 - 2 * δ ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy_norm.2.le) (sub_nonneg.mpr hy_norm.1.le)
  have hsq_y : ‖y - x₀‖ ^ 2 ≤ δ ^ 2 := by
    conv_lhs => rw [hy_eq]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hy_norm_pos.le, hd_norm, mul_one, hx₀,
      real_inner_smul_left]
    have hmul : ‖y‖ * (1 - δ ^ 2) ≤ ‖y‖ * ⟪(d : E), x₀⟫ :=
      mul_le_mul_of_nonneg_left hinner hy_norm_pos.le
    nlinarith
  rw [mem_closedBall, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) hδ0.le).mp hsq_y

/-- **High-dimensional ball-cap spherical measure bound (`ℝ≥0∞` form)**: if
`sphereBallVolThreshold δ ≤ Module.finrank ℝ E` with `0 < δ`, then the uniform sphere measure of
any closed Euclidean ball `Metric.closedBall x δ` intersected with `Metric.sphere (0 : E) 1` is at
most `ENNReal.ofReal (2 * δ ^ Module.finrank ℝ E)`. -/
theorem uniformSphereMeasure_closedBall_le_ofReal_two_mul_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {δ : ℝ}
    (hδ : 0 < δ) (hn : sphereBallVolThreshold δ ≤ Module.finrank ℝ E) (x : E) :
    TauCeti.Probability.uniformSphereMeasure E
        {u : sphere (0 : E) 1 | (u : E) ∈ closedBall x δ} ≤
      ENNReal.ofReal (2 * δ ^ Module.finrank ℝ E) := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 1 ≤ n := (one_le_sphereBallVolThreshold δ).trans hn
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn_pos
  set A : Set (sphere (0 : E) 1) := {u | (u : E) ∈ closedBall x δ}
  by_cases hδ_one : 1 ≤ δ
  · have hpow : (1 : ℝ) ≤ 2 * δ ^ n := by
      have h1 : (1 : ℝ) ≤ δ ^ n := one_le_pow₀ hδ_one
      linarith
    exact (measure_mono (subset_univ A)).trans <| by
      rw [measure_univ, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hpow
  push Not at hδ_one
  by_cases hδ_half : 1 / 2 ≤ δ
  · have hdiam : ∀ u ∈ A, ∀ v ∈ A, dist (u : E) (v : E) ≤ 2 * δ := by
      intro u hu v hv
      have hux : dist (u : E) x ≤ δ := mem_closedBall.mp hu
      have hxv : dist x (v : E) ≤ δ := dist_comm (v : E) x ▸ mem_closedBall.mp hv
      exact (dist_triangle (u : E) x (v : E)).trans (by linarith)
    have hiso := TauCeti.Probability.uniformSphereMeasure_le_ofReal_pow_of_diam_le A (D := 2 * δ)
      (by linarith) hdiam
    rw [show (2 * δ) / 2 = δ by ring] at hiso
    exact hiso.trans (ENNReal.ofReal_le_ofReal (by
      have hnn : 0 ≤ δ ^ n := pow_nonneg hδ.le n
      linarith))
  push Not at hδ_half
  rcases A.eq_empty_or_nonempty with hA_empty | ⟨u₀, hu₀⟩
  · rw [hA_empty, measure_empty]
    exact bot_le
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hmem : (u₀ : E) ∈ closedBall (0 : E) δ := hx0 ▸ hu₀
    rw [mem_closedBall_zero_iff, norm_eq_of_mem_sphere u₀] at hmem
    linarith
  set x₀ : E := Real.sqrt (1 - δ ^ 2) • (‖x‖⁻¹ • x)
  set A₀ : Set (sphere (0 : E) 1) := {u | (u : E) ∈ closedBall x₀ δ}
  have hA_sub : A ⊆ A₀ := sphere_closedBall_subset_shifted hδ hδ_half hx_ne
  have hx₀_norm_sq : ‖x₀‖ ^ 2 = 1 - δ ^ 2 := by
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
    have hw : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn]
    rw [show x₀ = Real.sqrt (1 - δ ^ 2) • (‖x‖⁻¹ • x) from rfl, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), hw, mul_one, Real.sq_sqrt (by nlinarith)]
  set q : ℝ := 1 - 2 * δ ^ 2
  have hq_lt : q < 1 := by simp only [q]; nlinarith [sq_pos_of_pos hδ]
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := ⟨by simp only [q]; nlinarith, hq_lt.le⟩
  let Φ : E → sphere (0 : E) 1 × ℝ := fun y ↦ (TauCeti.sphereDirection u₀ y, ‖y‖)
  have hΦ_meas : Measurable Φ := (TauCeti.measurable_sphereDirection u₀).prodMk measurable_norm
  have hA₀_meas : MeasurableSet A₀ :=
    (isClosed_closedBall.preimage continuous_subtype_val).measurableSet
  have hPre : Φ ⁻¹' (A₀ ×ˢ Ioo q 1) ⊆ closedBall x₀ δ := by
    intro y hy
    rcases hy with ⟨hy_dir, hy_norm⟩
    exact mem_closedBall_shifted_of_sphereDirection_and_norm hδ hδ_half u₀ hx₀_norm_sq
      hy_norm hy_dir
  have hn_cast_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hbeta_prob : IsProbabilityMeasure (betaMeasure (n : ℝ) 1) :=
    isProbabilityMeasureBeta hn_cast_pos one_pos
  have hbeta_Ioo : betaMeasure (n : ℝ) 1 (Ioo q 1) = betaMeasure (n : ℝ) 1 (Ioi q) := by
    have hunion : Ioi q = Ioo q 1 ∪ Ici 1 := by
      ext t
      simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      constructor
      · intro ht
        rcases lt_or_ge t 1 with h1 | h1
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr h1
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · linarith [hq_lt]
    have hsub_compl : Ici (1 : ℝ) ⊆ (Ioo (0 : ℝ) 1)ᶜ := fun t ht hmem ↦
      not_lt_of_ge ht hmem.2
    have hnull : betaMeasure (n : ℝ) 1 (Ici 1) = 0 :=
      measure_mono_null hsub_compl
        (ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_betaMeasure (n : ℝ) 1))
    rw [hunion]
    exact le_antisymm (measure_mono subset_union_left)
      ((measure_union_le (Ioo q 1) (Ici 1)).trans (by simp [hnull]))
  have hbeta_ge : ENNReal.ofReal (1 / 2) ≤ betaMeasure (n : ℝ) 1 (Ioo q 1) := by
    rw [hbeta_Ioo, ← ofReal_measureReal, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have hreal : (betaMeasure (n : ℝ) 1).real (Ioi q) = 1 - q ^ n := by
      rw [TauCeti.Probability.measureReal_Ioi_betaMeasure hn_cast_pos one_pos q,
        ← TauCeti.Probability.cdf_betaMeasure_eq hn_cast_pos one_pos q,
        TauCeti.Probability.cdf_betaMeasure_one_right hn_cast_pos hq_mem, Real.rpow_natCast]
    have hq_pow : q ^ n ≤ 1 / 2 :=
      pow_one_sub_two_sq_le_one_half_of_sphereBallVolThreshold_le hδ hδ_half hn
    linarith
  have hball_le : TauCeti.Probability.uniformBallMeasure (0 : E) 1 (closedBall x₀ δ) ≤
      ENNReal.ofReal (δ ^ n) := by
    rw [TauCeti.Probability.uniformBallMeasure_apply one_ne_zero]
    have hvol_le : volume (ball (0 : E) 1 ∩ closedBall x₀ δ) ≤ volume (closedBall x₀ δ) :=
      measure_mono inter_subset_right
    have hdiv_le : volume (ball (0 : E) 1 ∩ closedBall x₀ δ) / volume (ball (0 : E) 1) ≤
        volume (closedBall x₀ δ) / volume (ball (0 : E) 1) :=
      ENNReal.div_le_div_right hvol_le _
    refine hdiv_le.trans_eq ?_
    rw [Measure.addHaar_closedBall volume x₀ hδ.le,
      ENNReal.mul_div_cancel_right (measure_ball_pos volume (0 : E) one_pos).ne'
        measure_ball_lt_top.ne]
  have hprod_eq : (TauCeti.Probability.uniformBallMeasure (0 : E) 1).map Φ =
      (TauCeti.Probability.uniformSphereMeasure E).prod (betaMeasure (n : ℝ) 1) := by
    simpa only [Φ, sub_zero, div_one] using
      TauCeti.Probability.map_sphereDirection_prod_uniformBallMeasure u₀ (0 : E) one_pos
  have hhalf_mul : (2 : ℝ≥0∞)⁻¹ * TauCeti.Probability.uniformSphereMeasure E A₀ ≤
      ENNReal.ofReal (δ ^ n) := by
    have hhalf_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    calc (2 : ℝ≥0∞)⁻¹ * TauCeti.Probability.uniformSphereMeasure E A₀
        = TauCeti.Probability.uniformSphereMeasure E A₀ * ENNReal.ofReal (1 / 2) := by
          rw [mul_comm, hhalf_eq]
      _ ≤ TauCeti.Probability.uniformSphereMeasure E A₀ * betaMeasure (n : ℝ) 1 (Ioo q 1) :=
          mul_le_mul_right hbeta_ge _
      _ = ((TauCeti.Probability.uniformSphereMeasure E).prod (betaMeasure (n : ℝ) 1))
            (A₀ ×ˢ Ioo q 1) := (Measure.prod_prod A₀ (Ioo q 1)).symm
      _ = ((TauCeti.Probability.uniformBallMeasure (0 : E) 1).map Φ) (A₀ ×ˢ Ioo q 1) := by
          rw [hprod_eq]
      _ = TauCeti.Probability.uniformBallMeasure (0 : E) 1 (Φ ⁻¹' (A₀ ×ˢ Ioo q 1)) :=
          Measure.map_apply hΦ_meas (hA₀_meas.prod measurableSet_Ioo)
      _ ≤ TauCeti.Probability.uniformBallMeasure (0 : E) 1 (closedBall x₀ δ) :=
          measure_mono hPre
      _ ≤ ENNReal.ofReal (δ ^ n) := hball_le
  have hA₀_le : TauCeti.Probability.uniformSphereMeasure E A₀ ≤ ENNReal.ofReal (2 * δ ^ n) := by
    calc TauCeti.Probability.uniformSphereMeasure E A₀
        = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * TauCeti.Probability.uniformSphereMeasure E A₀) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (δ ^ n) := mul_le_mul_right hhalf_mul 2
      _ = ENNReal.ofReal (2 * δ ^ n) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact (measure_mono hA_sub).trans hA₀_le

/-- **High-dimensional ball-cap spherical measure bound (real-valued form)**: if
`sphereBallVolThreshold δ ≤ Module.finrank ℝ E` with `0 < δ`, then the uniform sphere measure of
any closed Euclidean ball `Metric.closedBall x δ` intersected with `Metric.sphere (0 : E) 1` has
`.toReal ≤ 2 * δ ^ Module.finrank ℝ E`. -/
theorem uniformSphereMeasure_closedBall_le_two_mul_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {δ : ℝ}
    (hδ : 0 < δ) (hn : sphereBallVolThreshold δ ≤ Module.finrank ℝ E) (x : E) :
    (TauCeti.Probability.uniformSphereMeasure E
        {u : sphere (0 : E) 1 | (u : E) ∈ closedBall x δ}).toReal ≤
      2 * δ ^ Module.finrank ℝ E := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (uniformSphereMeasure_closedBall_le_ofReal_two_mul_pow hδ hn x)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (pow_nonneg hδ.le _))] at h

/-- **Asymptotic ball-cap spherical measure bound**: for every `δ > 0`, eventually as `n → ∞`,
every closed Euclidean ball of radius `δ` in `EuclideanSpace ℝ (Fin n)` captures at most
`2 * δ ^ n` of the uniform unit sphere measure. -/
theorem eventually_uniformSphereMeasure_closedBall_le_two_mul_pow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : EuclideanSpace ℝ (Fin n),
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            (u : EuclideanSpace ℝ (Fin n)) ∈ closedBall x δ}).toReal ≤
        2 * δ ^ n := by
  refine eventually_atTop.mpr ⟨sphereBallVolThreshold δ, fun n hn x ↦ ?_⟩
  have h := uniformSphereMeasure_closedBall_le_two_mul_pow hδ (by simpa using hn) x
  simpa using h

end BallCapBound

/-! ### 2. Intrinsic Geodesic Expansion and Subspace Characterization -/

section GeodesicExpansion

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The intrinsic `ε`-geodesic expansion on the unit sphere `Metric.sphere (0 : E) 1`: the set of
unit vectors at spherical geodesic distance `Metric.sphericalDist 1 u v ≤ ε` from some point `v`
in `A`. -/
def sphereGeodesicExpansion (ε : ℝ) (A : Set (sphere (0 : E) 1)) : Set (sphere (0 : E) 1) :=
  {u | ∃ v ∈ A, sphericalDist 1 u v ≤ ε}

/-- Definitional unfolding of `ProbabilityTheory.sphereGeodesicExpansion`. -/
theorem sphereGeodesicExpansion_def (ε : ℝ) (A : Set (sphere (0 : E) 1)) :
    sphereGeodesicExpansion ε A = {u : sphere (0 : E) 1 | ∃ v ∈ A, sphericalDist 1 u v ≤ ε} :=
  (rfl)

/-- Membership characterization for `ProbabilityTheory.sphereGeodesicExpansion`. -/
@[simp, grind =]
theorem mem_sphereGeodesicExpansion_iff {ε : ℝ} {A : Set (sphere (0 : E) 1)}
    {u : sphere (0 : E) 1} :
    u ∈ sphereGeodesicExpansion ε A ↔ ∃ v ∈ A, sphericalDist 1 u v ≤ ε :=
  Iff.rfl

/-- `ProbabilityTheory.sphereGeodesicExpansion` is monotone in the expansion radius `ε`. -/
theorem sphereGeodesicExpansion_mono_radius {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (A : Set (sphere (0 : E) 1)) :
    sphereGeodesicExpansion ε₁ A ⊆ sphereGeodesicExpansion ε₂ A := by
  rintro u ⟨v, hv, huv⟩
  exact ⟨v, hv, huv.trans hε⟩

/-- `ProbabilityTheory.sphereGeodesicExpansion` is monotone in the base set `A`. -/
theorem sphereGeodesicExpansion_mono (ε : ℝ) {A B : Set (sphere (0 : E) 1)} (hAB : A ⊆ B) :
    sphereGeodesicExpansion ε A ⊆ sphereGeodesicExpansion ε B := by
  rintro u ⟨v, hv, huv⟩
  exact ⟨v, hAB hv, huv⟩

/-- The geodesic expansion of the empty set is empty for every radius `ε`. -/
@[simp]
theorem sphereGeodesicExpansion_empty (ε : ℝ) :
    sphereGeodesicExpansion ε (∅ : Set (sphere (0 : E) 1)) = ∅ := by
  ext u
  simp

/-- For negative expansion radius `ε < 0`, the geodesic expansion of any set is empty. -/
theorem sphereGeodesicExpansion_eq_empty_of_lt_zero {ε : ℝ} (hε : ε < 0)
    (A : Set (sphere (0 : E) 1)) :
    sphereGeodesicExpansion ε A = ∅ := by
  ext u
  simp only [mem_sphereGeodesicExpansion_iff, mem_empty_iff_false, iff_false, not_exists, not_and,
    not_le]
  intro v _
  exact hε.trans_le (sphericalDist_nonneg zero_le_one u v)

/-- For nonnegative expansion radius `0 ≤ ε`, every set is contained in its geodesic expansion. -/
theorem subset_sphereGeodesicExpansion {ε : ℝ} (hε : 0 ≤ ε) (A : Set (sphere (0 : E) 1)) :
    A ⊆ sphereGeodesicExpansion ε A := fun u hu ↦
  ⟨u, hu, by rwa [sphericalDist_self zero_le_one]⟩

/-- For `π ≤ ε`, the geodesic expansion of any nonempty subset covers the entire unit sphere. -/
theorem sphereGeodesicExpansion_eq_univ_of_pi_le {ε : ℝ} (hε : Real.pi ≤ ε)
    {A : Set (sphere (0 : E) 1)} (hA : A.Nonempty) :
    sphereGeodesicExpansion ε A = univ := by
  ext u
  simp only [mem_sphereGeodesicExpansion_iff, mem_univ, iff_true]
  obtain ⟨v, hv⟩ := hA
  exact ⟨v, hv, (sphericalDist_le_mul_pi zero_le_one u v).trans (by simpa using hε)⟩

/-- Geodesic expansions commute with linear isometric equivalences restricted to the unit sphere. -/
theorem sphereGeodesicExpansion_image_sphereEquiv (e : E ≃ₗᵢ[ℝ] F) (ε : ℝ)
    (A : Set (sphere (0 : E) 1)) :
    sphereGeodesicExpansion ε (e.sphereEquiv 1 '' A) =
      e.sphereEquiv 1 '' sphereGeodesicExpansion ε A := by
  ext y
  simp only [mem_sphereGeodesicExpansion_iff, mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hyv⟩
    refine ⟨(e.sphereEquiv 1).symm y, ⟨v, hv, ?_⟩, (e.sphereEquiv 1).apply_symm_apply y⟩
    have h1 := sphericalDist_sphereEquiv e 1 ((e.sphereEquiv 1).symm y) v
    rw [(e.sphereEquiv 1).apply_symm_apply] at h1
    exact h1.symm.trans_le hyv
  · rintro ⟨u, ⟨v, hv, huv⟩, rfl⟩
    exact ⟨e.sphereEquiv 1 v, ⟨v, hv, rfl⟩,
      (sphericalDist_sphereEquiv e 1 u v).le.trans huv⟩

/-- **Geodesic expansion characterization for linear subspheres**: for any nontrivial subspace
`W : Submodule ℝ E` admitting an orthogonal projection and any `ε ∈ [0, π]`, a unit vector `u`
lies in the `ε`-geodesic expansion of the linear subsphere `{v | (v : E) ∈ W}` if and only if
`Real.cos ε ≤ ‖W.starProjection (u : E)‖`. -/
theorem mem_sphereGeodesicExpansion_submodule_iff {W : Submodule ℝ E}
    [W.HasOrthogonalProjection] (hW : W ≠ ⊥) {ε : ℝ} (hε : ε ∈ Icc 0 Real.pi)
    (u : sphere (0 : E) 1) :
    u ∈ sphereGeodesicExpansion ε {v : sphere (0 : E) 1 | (v : E) ∈ W} ↔
      Real.cos ε ≤ ‖W.starProjection (u : E)‖ := by
  set p : E := W.starProjection (u : E)
  have hinner_p : ∀ {w : E}, w ∈ W → ⟪(u : E), w⟫ = ⟪p, w⟫ := fun {w} hw ↦ by
    have horth : ⟪(u : E) - p, w⟫ = 0 := Submodule.starProjection_inner_eq_zero (u : E) w hw
    rw [inner_sub_left] at horth
    linarith
  have hdist_iff : ∀ v : sphere (0 : E) 1,
      sphericalDist 1 u v ≤ ε ↔ Real.cos ε ≤ ⟪(u : E), (v : E)⟫ := fun v ↦ by
    rw [sphericalDist_one]
    have hang_mem : InnerProductGeometry.angle (u : E) (v : E) ∈ Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hcos_eq : Real.cos (InnerProductGeometry.angle (u : E) (v : E)) = ⟪(u : E), (v : E)⟫ :=
      (InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)).symm
    rw [← hcos_eq]
    exact ⟨fun h ↦ Real.cos_le_cos_of_nonneg_of_le_pi hang_mem.1 hε.2 h,
      fun h ↦ by
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge h (Real.strictAntiOn_cos hε hang_mem hlt)⟩
  constructor
  · rintro ⟨v, hvW, huv⟩
    have hcos : Real.cos ε ≤ ⟪(u : E), (v : E)⟫ := (hdist_iff v).mp huv
    rw [hinner_p hvW] at hcos
    have hcs : ⟪p, (v : E)⟫ ≤ ‖p‖ * ‖(v : E)‖ := real_inner_le_norm p (v : E)
    rw [norm_eq_of_mem_sphere v, mul_one] at hcs
    exact hcos.trans hcs
  · intro hp
    by_cases hp0 : p = 0
    · obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      let v : sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]⟩
      have hvW : (v : E) ∈ W := W.smul_mem _ hwW
      refine ⟨v, hvW, (hdist_iff v).mpr ?_⟩
      rw [hinner_p hvW, hp0, inner_zero_left]
      rwa [hp0, norm_zero] at hp
    · have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
      let v : sphere (0 : E) 1 := ⟨‖p‖⁻¹ • p, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpn]⟩
      have hvW : (v : E) ∈ W := W.smul_mem _ (Submodule.starProjection_apply_mem W (u : E))
      refine ⟨v, hvW, (hdist_iff v).mpr ?_⟩
      rw [hinner_p hvW]
      change Real.cos ε ≤ ⟪p, ‖p‖⁻¹ • p⟫
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpn, one_mul]
      exact hp

/-- Any geodesic expansion of radius `ε ≥ π / 2` around a nontrivial linear subsphere covers the
entire unit sphere. -/
theorem sphereGeodesicExpansion_submodule_eq_univ {W : Submodule ℝ E}
    [W.HasOrthogonalProjection] (hW : W ≠ ⊥) {ε : ℝ} (hε : Real.pi / 2 ≤ ε) :
    sphereGeodesicExpansion ε {v : sphere (0 : E) 1 | (v : E) ∈ W} = univ := by
  by_cases hpi : ε ≤ Real.pi
  · ext u
    simp only [mem_univ, iff_true]
    rw [mem_sphereGeodesicExpansion_submodule_iff hW ⟨(by linarith [Real.pi_pos]), hpi⟩]
    have hcos : Real.cos ε ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hε (by linarith)
    exact hcos.trans (norm_nonneg _)
  · push Not at hpi
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hne : ({v : sphere (0 : E) 1 | (v : E) ∈ W}).Nonempty :=
      ⟨⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hwn]⟩, W.smul_mem _ hwW⟩
    exact sphereGeodesicExpansion_eq_univ_of_pi_le hpi.le hne

/-- The `ε`-geodesic expansion of a nontrivial linear subsphere is always Borel measurable. -/
theorem measurableSet_sphereGeodesicExpansion_submodule [MeasurableSpace E] [BorelSpace E]
    {W : Submodule ℝ E} [W.HasOrthogonalProjection] (hW : W ≠ ⊥) (ε : ℝ) :
    MeasurableSet (sphereGeodesicExpansion ε {v : sphere (0 : E) 1 | (v : E) ∈ W}) := by
  by_cases hneg : ε < 0
  · rw [sphereGeodesicExpansion_eq_empty_of_lt_zero hneg]
    exact MeasurableSet.empty
  push Not at hneg
  by_cases hpi : Real.pi / 2 ≤ ε
  · rw [sphereGeodesicExpansion_submodule_eq_univ hW hpi]
    exact MeasurableSet.univ
  push Not at hpi
  have hset : sphereGeodesicExpansion ε {v : sphere (0 : E) 1 | (v : E) ∈ W} =
      {u : sphere (0 : E) 1 | Real.cos ε ≤ ‖W.starProjection (u : E)‖} := by
    ext u
    exact mem_sphereGeodesicExpansion_submodule_iff hW
      ⟨hneg, hpi.le.trans (by linarith [Real.pi_pos])⟩ u
  rw [hset]
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖) :=
    (W.starProjection.continuous.comp continuous_subtype_val).norm
  exact (isClosed_le continuous_const hcont).measurableSet

end GeodesicExpansion

/-! ### 3. Artstein Proportional Geodesic Expansion Concentration -/

section ArtsteinConcentration

private lemma exists_orthonormalBasis_submodule_split {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) :
    ∃ B : OrthonormalBasis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ)) ℝ E,
      (∀ i : Fin (Module.finrank ℝ W), B (Sum.inl i) ∈ W) ∧
        (∀ j : Fin (Module.finrank ℝ Wᗮ), B (Sum.inr j) ∈ Wᗮ) := by
  let bW := stdOrthonormalBasis ℝ W
  let bO := stdOrthonormalBasis ℝ Wᗮ
  let v : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ) → E :=
    Sum.elim (fun i ↦ (bW i : E)) (fun j ↦ (bO j : E))
  have hv : Orthonormal ℝ v := by
    refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
    · rcases x with i | j
      · exact bW.orthonormal.1 i
      · exact bO.orthonormal.1 j
    · rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
      · exact bW.orthonormal.2 fun h ↦ hne (congrArg Sum.inl h)
      · exact (Submodule.mem_orthogonal W _).mp (bO j₂).2 (bW i₁) (bW i₁).2
      · rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W _).mp (bO j₁).2 (bW i₂) (bW i₂).2
      · exact bO.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Submodule.finrank_add_finrank_orthogonal]
  refine ⟨OrthonormalBasis.mk hv hspan_top, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [OrthonormalBasis.coe_mk]
    exact (bW i).2
  · rw [OrthonormalBasis.coe_mk]
    exact (bO j).2

/-- **Beta distribution of the squared subspace projection on the unit sphere**: for any proper
nontrivial subspace `W` of a finite-dimensional real inner product space `E` (`0 < dim W < dim E`),
pushing `TauCeti.Probability.uniformSphereMeasure E` forward by `u ↦ ‖W.starProjection (u : E)‖ ^ 2`
yields `betaMeasure (dim W / 2) ((dim E - dim W) / 2)`. -/
theorem map_norm_sq_starProjection_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) (hW₀ : 0 < Module.finrank ℝ W)
    (hWn : Module.finrank ℝ W < Module.finrank ℝ E) :
    (TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2) =
      betaMeasure ((Module.finrank ℝ W : ℝ) / 2)
        (((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ) / 2) := by
  set m : ℕ := Module.finrank ℝ W
  set k : ℕ := Module.finrank ℝ Wᗮ
  obtain ⟨B, hBW, hBO⟩ := exists_orthonormalBasis_submodule_split W
  have hk_eq : k = Module.finrank ℝ E - m := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    omega
  have hk_pos : 0 < k := by omega
  let ι := Fin m ⊕ Fin k
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := B.repr
  have hproj : ∀ y : E, ‖W.starProjection y‖ ^ 2 = ∑ i : Fin m, (e y (Sum.inl i)) ^ 2 := by
    intro y
    let y₁ : E := ∑ i : Fin m, e y (Sum.inl i) • B (Sum.inl i)
    let y₂ : E := ∑ j : Fin k, e y (Sum.inr j) • B (Sum.inr j)
    have hy₁ : y₁ ∈ W := Submodule.sum_mem _ fun i _ ↦ W.smul_mem _ (hBW i)
    have hy₂ : y₂ ∈ Wᗮ := Submodule.sum_mem _ fun j _ ↦ Wᗮ.smul_mem _ (hBO j)
    have hy_sum : y₁ + y₂ = y := by
      have hrepr : ∑ x : ι, e y x • B x = y := B.sum_repr y
      rw [Fintype.sum_sum_type] at hrepr
      exact hrepr
    have hsub : y - y₁ = y₂ := by
      rw [← hy_sum, add_sub_cancel_left]
    have hstar : W.starProjection y = y₁ :=
      Submodule.eq_starProjection_of_mem_orthogonal hy₁ (hsub.symm ▸ hy₂)
    rw [hstar, ← real_inner_self_eq_norm_sq]
    simp only [y₁, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · have h11 : ⟪B (Sum.inl i₁), B (Sum.inl i₁)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, B.orthonormal.1 (Sum.inl i₁), one_pow]
      rw [h11, mul_one, sq]
    · intro i₂ _ hne
      have h0 : ⟪B (Sum.inl i₂), B (Sum.inl i₁)⟫ = 0 :=
        B.orthonormal.2 (fun h ↦ hne (Sum.inl.inj h))
      simp only [h0, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  let s : Finset ι := Finset.univ.image Sum.inl
  have hs_ne : s.Nonempty := ⟨Sum.inl ⟨0, hW₀⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsc_ne : sᶜ.Nonempty := ⟨Sum.inr ⟨0, hk_pos⟩, by simp [s]⟩
  have hs_card : s.card = m := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hsc_card : sᶜ.card = k := by
    have hsum : s.card + sᶜ.card = Fintype.card ι := Finset.card_add_card_compl s
    dsimp only [ι] at hsum
    simp only [Fintype.card_sum, Fintype.card_fin, hs_card] at hsum
    omega
  let g : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ ι) 1 :=
    Subtype.map e (fun x hx ↦ by simpa using hx)
  have hg_meas : Measurable g := e.continuous.measurable.subtype_map _
  have hsum_meas : Measurable
      (fun u' : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        ∑ x ∈ s, ((u' : EuclideanSpace ℝ ι) x) ^ 2) := by
    fun_prop
  have hfn_eq : (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2) =
      (fun u' : sphere (0 : EuclideanSpace ℝ ι) 1 ↦ ∑ x ∈ s, ((u' : EuclideanSpace ℝ ι) x) ^ 2) ∘
        g := by
    funext u
    simp only [Function.comp_apply, g, Subtype.map_coe, hproj (u : E), s]
    exact (Finset.sum_image (f := fun x : Fin m ⊕ Fin k ↦ (e (u : E) x) ^ 2)
      (g := (Sum.inl : Fin m → Fin m ⊕ Fin k))
      (fun a _ b _ h ↦ Sum.inl.inj h)).symm
  have hbeta_eq :=
    @TauCeti.Probability.map_sum_sq_uniformSphereMeasure (Fin m ⊕ Fin k) inferInstance inferInstance
      s hs_ne hsc_ne
  rw [hfn_eq, ← Measure.map_map hsum_meas hg_meas, e.map_uniformSphereMeasure, hbeta_eq,
    hs_card, hsc_card, hk_eq]

private lemma cos_arcsin_sqrt_one_sub {α : ℝ} (hα1 : α ≤ 1) :
    Real.cos (Real.arcsin (Real.sqrt (1 - α))) = Real.sqrt α := by
  rw [Real.cos_arcsin, Real.sq_sqrt (sub_nonneg.mpr hα1)]
  congr 1
  ring

private lemma beta_mean_var_and_chebyshev_upper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) (hW₀ : 0 < Module.finrank ℝ W)
    (hWn : Module.finrank ℝ W < Module.finrank ℝ E) {t c : ℝ} (hc : 0 < c)
    (ht : (Module.finrank ℝ W : ℝ) / Module.finrank ℝ E + c ≤ t) :
    TauCeti.Probability.uniformSphereMeasure E
        {u : sphere (0 : E) 1 | t ≤ ‖W.starProjection (u : E)‖ ^ 2} ≤
      ENNReal.ofReal (1 / (((Module.finrank ℝ E : ℝ) / 2 + 1) * c ^ 2)) := by
  set m : ℕ := Module.finrank ℝ W
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hW₀.trans hWn)
  set a : ℝ := (m : ℝ) / 2
  set b : ℝ := ((n - m : ℕ) : ℝ) / 2
  have ha_pos : 0 < a := by simp only [a]; positivity
  have hb_pos : 0 < b := by
    have : 0 < n - m := by omega
    simp only [b]; positivity
  have hab : a + b = (n : ℝ) / 2 := by
    simp only [a, b, Nat.cast_sub hWn.le]
    ring
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha_pos hb_pos
  have hmem : MemLp (id : ℝ → ℝ) 2 (betaMeasure a b) :=
    memLp_of_bounded (TauCeti.Probability.ae_mem_Icc_betaMeasure a b)
      measurable_id.aestronglyMeasurable 2
  have hmean : (betaMeasure a b)[(id : ℝ → ℝ)] = (m : ℝ) / n := by
    simp only [id_eq, TauCeti.Probability.integral_id_betaMeasure ha_pos hb_pos, hab, a]
    field_simp [hn_pos.ne']
  have hvar_le : variance (id : ℝ → ℝ) (betaMeasure a b) ≤ 1 / ((n : ℝ) / 2 + 1) := by
    rw [TauCeti.Probability.variance_id_betaMeasure ha_pos hb_pos, hab]
    have hmul : a * b ≤ ((n : ℝ) / 2) ^ 2 := by
      have ha_le : a ≤ (n : ℝ) / 2 := by linarith [hb_pos]
      have hb_le : b ≤ (n : ℝ) / 2 := by linarith [ha_pos]
      nlinarith
    have hden_pos : 0 < ((n : ℝ) / 2) ^ 2 * ((n : ℝ) / 2 + 1) := by positivity
    calc a * b / (((n : ℝ) / 2) ^ 2 * ((n : ℝ) / 2 + 1))
        ≤ ((n : ℝ) / 2) ^ 2 / (((n : ℝ) / 2) ^ 2 * ((n : ℝ) / 2 + 1)) :=
          div_le_div_of_nonneg_right hmul hden_pos.le
      _ = 1 / ((n : ℝ) / 2 + 1) := by
          have hn2 : (n : ℝ) / 2 ≠ 0 := by linarith [hab, hab_pos]
          field_simp [hn2]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hc
  have hpre : {u : sphere (0 : E) 1 | t ≤ ‖W.starProjection (u : E)‖ ^ 2} ⊆
      (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2) ⁻¹'
        {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|} := by
    intro u hu
    simp only [mem_ofPred_eq, mem_preimage, hmean] at hu ⊢
    have h1 : (m : ℝ) / n + c ≤ ‖W.starProjection (u : E)‖ ^ 2 := ht.trans hu
    exact le_trans (by linarith) (le_abs_self _)
  have hmeas_set : MeasurableSet {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|} :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).measurableSet
  have hproj_meas : Measurable (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2) :=
    ((W.starProjection.continuous.comp continuous_subtype_val).norm.pow 2).measurable
  calc TauCeti.Probability.uniformSphereMeasure E
          {u : sphere (0 : E) 1 | t ≤ ‖W.starProjection (u : E)‖ ^ 2}
      ≤ TauCeti.Probability.uniformSphereMeasure E
          ((fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2) ⁻¹'
            {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|}) := measure_mono hpre
    _ = ((TauCeti.Probability.uniformSphereMeasure E).map
            (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2))
          {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|} :=
        (Measure.map_apply hproj_meas hmeas_set).symm
    _ = betaMeasure a b {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|} := by
        rw [map_norm_sq_starProjection_uniformSphereMeasure W hW₀ hWn]
    _ ≤ ENNReal.ofReal (variance id (betaMeasure a b) / c ^ 2) := hcheb
    _ ≤ ENNReal.ofReal (1 / (((n : ℝ) / 2 + 1) * c ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc variance id (betaMeasure a b) / c ^ 2
            ≤ (1 / ((n : ℝ) / 2 + 1)) / c ^ 2 :=
              div_le_div_of_nonneg_right hvar_le (sq_nonneg c)
          _ = 1 / (((n : ℝ) / 2 + 1) * c ^ 2) := by rw [div_div]

private lemma beta_mean_var_and_chebyshev_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) (hW₀ : 0 < Module.finrank ℝ W)
    (hWn : Module.finrank ℝ W < Module.finrank ℝ E) {t c : ℝ} (hc : 0 < c)
    (ht : t ≤ (Module.finrank ℝ W : ℝ) / Module.finrank ℝ E - c) :
    TauCeti.Probability.uniformSphereMeasure E
        {u : sphere (0 : E) 1 | ‖W.starProjection (u : E)‖ ^ 2 < t} ≤
      ENNReal.ofReal (1 / (((Module.finrank ℝ E : ℝ) / 2 + 1) * c ^ 2)) := by
  set m : ℕ := Module.finrank ℝ W
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hW₀.trans hWn)
  set a : ℝ := (m : ℝ) / 2
  set b : ℝ := ((n - m : ℕ) : ℝ) / 2
  have ha_pos : 0 < a := by simp only [a]; positivity
  have hb_pos : 0 < b := by
    have : 0 < n - m := by omega
    simp only [b]; positivity
  have hab : a + b = (n : ℝ) / 2 := by
    simp only [a, b, Nat.cast_sub hWn.le]
    ring
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha_pos hb_pos
  have hmem : MemLp (id : ℝ → ℝ) 2 (betaMeasure a b) :=
    memLp_of_bounded (TauCeti.Probability.ae_mem_Icc_betaMeasure a b)
      measurable_id.aestronglyMeasurable 2
  have hmean : (betaMeasure a b)[(id : ℝ → ℝ)] = (m : ℝ) / n := by
    simp only [id_eq, TauCeti.Probability.integral_id_betaMeasure ha_pos hb_pos, hab, a]
    field_simp [hn_pos.ne']
  have hvar_le : variance (id : ℝ → ℝ) (betaMeasure a b) ≤ 1 / ((n : ℝ) / 2 + 1) := by
    rw [TauCeti.Probability.variance_id_betaMeasure ha_pos hb_pos, hab]
    have hmul : a * b ≤ ((n : ℝ) / 2) ^ 2 := by
      have ha_le : a ≤ (n : ℝ) / 2 := by linarith [hb_pos]
      have hb_le : b ≤ (n : ℝ) / 2 := by linarith [ha_pos]
      nlinarith
    have hden_pos : 0 < ((n : ℝ) / 2) ^ 2 * ((n : ℝ) / 2 + 1) := by positivity
    calc a * b / (((n : ℝ) / 2) ^ 2 * ((n : ℝ) / 2 + 1))
        ≤ ((n : ℝ) / 2) ^ 2 / (((n : ℝ) / 2) ^ 2 * ((n : ℝ) / 2 + 1)) :=
          div_le_div_of_nonneg_right hmul hden_pos.le
      _ = 1 / ((n : ℝ) / 2 + 1) := by
          have hn2 : (n : ℝ) / 2 ≠ 0 := by linarith [hab, hab_pos]
          field_simp [hn2]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hc
  have hpre : {u : sphere (0 : E) 1 | ‖W.starProjection (u : E)‖ ^ 2 < t} ⊆
      (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2) ⁻¹'
        {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|} := by
    intro u hu
    simp only [mem_ofPred_eq, mem_preimage, hmean] at hu ⊢
    have h1 : ‖W.starProjection (u : E)‖ ^ 2 ≤ (m : ℝ) / n - c := (hu.trans_le ht).le
    exact le_trans (by linarith) (neg_le_abs _)
  have hmeas_set : MeasurableSet {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|} :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).measurableSet
  have hproj_meas : Measurable (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2) :=
    ((W.starProjection.continuous.comp continuous_subtype_val).norm.pow 2).measurable
  calc TauCeti.Probability.uniformSphereMeasure E
          {u : sphere (0 : E) 1 | ‖W.starProjection (u : E)‖ ^ 2 < t}
      ≤ TauCeti.Probability.uniformSphereMeasure E
          ((fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2) ⁻¹'
            {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|}) := measure_mono hpre
    _ = ((TauCeti.Probability.uniformSphereMeasure E).map
            (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection (u : E)‖ ^ 2))
          {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|} :=
        (Measure.map_apply hproj_meas hmeas_set).symm
    _ = betaMeasure a b {y : ℝ | c ≤ |y - (betaMeasure a b)[id]|} := by
        rw [map_norm_sq_starProjection_uniformSphereMeasure W hW₀ hWn]
    _ ≤ ENNReal.ofReal (variance id (betaMeasure a b) / c ^ 2) := hcheb
    _ ≤ ENNReal.ofReal (1 / (((n : ℝ) / 2 + 1) * c ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc variance id (betaMeasure a b) / c ^ 2
            ≤ (1 / ((n : ℝ) / 2 + 1)) / c ^ 2 :=
              div_le_div_of_nonneg_right hvar_le (sq_nonneg c)
          _ = 1 / (((n : ℝ) / 2 + 1) * c ^ 2) := by rw [div_div]

private lemma tendsto_inv_half_add_one_mul_sq {c : ℝ} :
    Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) / 2 + 1) * c ^ 2)) atTop (nhds 0) := by
  have hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) / 2 + 1) * c ^ 2) atTop atTop ∨ c = 0 := by
    by_cases hc : c = 0
    · exact Or.inr hc
    · left
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2 + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds
      exact h1.atTop_mul_const (sq_pos_of_ne_zero hc)
  rcases hden with htop | rfl
  · exact tendsto_const_nhds.div_atTop htop
  · simp

/-- **Artstein (2002) upper concentration of proportional linear-subsphere geodesic expansions**:
if `dim (W n) / n → α ∈ (0, 1)` and `ε > arcsin √(1 - α)`, then the uniform sphere measure of the
`ε`-geodesic expansion of the linear subsphere `{v | (v : E) ∈ W n}` converges to `1`. -/
theorem tendsto_uniformSphereMeasure_geodesicExpansion_one {α : ℝ} (hα : α ∈ Ioo 0 1)
    (W : ∀ n : ℕ, Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW : Tendsto (fun n ↦ (Module.finrank ℝ (W n) : ℝ) / n) atTop (nhds α))
    {ε : ℝ} (hε : Real.arcsin (Real.sqrt (1 - α)) < ε) :
    Tendsto (fun n ↦ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (sphereGeodesicExpansion ε
          {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            (v : EuclideanSpace ℝ (Fin n)) ∈ W n})).toReal)
      atTop (nhds 1) := by
  have hα_pos : 0 < α := hα.1
  have hα_lt : α < 1 := hα.2
  have hθ_pos : 0 < Real.arcsin (Real.sqrt (1 - α)) := by
    rw [Real.arcsin_pos]
    exact Real.sqrt_pos.mpr (sub_pos.mpr hα_lt)
  have hθ_lt : Real.arcsin (Real.sqrt (1 - α)) < Real.pi / 2 := by
    rw [Real.arcsin_lt_pi_div_two]
    have : Real.sqrt (1 - α) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    simpa using this
  have hW_ne_bot : ∀ᶠ n : ℕ in atTop, W n ≠ ⊥ := by
    have hgt : ∀ᶠ n : ℕ in atTop, α / 2 < (Module.finrank ℝ (W n) : ℝ) / n :=
      hW.eventually (lt_mem_nhds (by linarith))
    refine hgt.mono fun n hn hbot ↦ ?_
    have hr : Module.finrank ℝ (W n) = 0 := by simp [hbot]
    rw [hr, Nat.cast_zero, zero_div] at hn
    linarith
  by_cases hpi : Real.pi / 2 ≤ ε
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hW_ne_bot, eventually_ge_atTop 1] with n hne hn
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa)
    rw [sphereGeodesicExpansion_submodule_eq_univ hne hpi, measure_univ, ENNReal.toReal_one]
  push Not at hpi
  have hε_pos : 0 < ε := hθ_pos.trans hε
  have hcos_lt : Real.cos ε < Real.sqrt α := by
    have h1 := Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt.le.trans (by linarith [Real.pi_pos])⟩
      ⟨hε_pos.le, hpi.le.trans (by linarith [Real.pi_pos])⟩ hε
    rwa [cos_arcsin_sqrt_one_sub hα_lt.le] at h1
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi.le⟩
  have hcos_sq_lt : (Real.cos ε) ^ 2 < α := by
    have h1 : (Real.cos ε) ^ 2 < (Real.sqrt α) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg α]) hcos_lt
    rwa [Real.sq_sqrt hα_pos.le] at h1
  set c : ℝ := (α - (Real.cos ε) ^ 2) / 2
  have hc_pos : 0 < c := by simp only [c]; linarith
  have h_close : ∀ᶠ n : ℕ in atTop,
      (Real.cos ε) ^ 2 ≤ (Module.finrank ℝ (W n) : ℝ) / n - c ∧
        0 < Module.finrank ℝ (W n) ∧ Module.finrank ℝ (W n) < n := by
    have h1 : ∀ᶠ n : ℕ in atTop, α - c < (Module.finrank ℝ (W n) : ℝ) / n :=
      hW.eventually (lt_mem_nhds (by linarith))
    have h2 : ∀ᶠ n : ℕ in atTop, 0 < (Module.finrank ℝ (W n) : ℝ) / n :=
      hW.eventually (lt_mem_nhds hα_pos)
    have h3 : ∀ᶠ n : ℕ in atTop, (Module.finrank ℝ (W n) : ℝ) / n < 1 :=
      hW.eventually (gt_mem_nhds hα_lt)
    filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with n hn1 hn2 hn3 hn_ge
    refine ⟨by simp only [c] at hn1 ⊢; linarith, ?_, ?_⟩
    · by_contra hm0
      have hm_eq : Module.finrank ℝ (W n) = 0 := Nat.eq_zero_of_not_pos hm0
      rw [hm_eq, Nat.cast_zero, zero_div] at hn2
      exact lt_irrefl 0 hn2
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_ge
      have hlt_real : (Module.finrank ℝ (W n) : ℝ) < n := (div_lt_one hn_pos).mp hn3
      exact_mod_cast hlt_real
  have hbound : ∀ᶠ n : ℕ in atTop,
      1 - 1 / (((n : ℝ) / 2 + 1) * c ^ 2) ≤
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          (sphereGeodesicExpansion ε
            {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
              (v : EuclideanSpace ℝ (Fin n)) ∈ W n})).toReal := by
    filter_upwards [h_close, hW_ne_bot, eventually_ge_atTop 1] with n ⟨ht, hm0, hmn⟩ hWne hn1
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa)
    set S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      sphereGeodesicExpansion ε
        {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | (v : EuclideanSpace ℝ (Fin n)) ∈ W n}
    have hS_meas : MeasurableSet S := measurableSet_sphereGeodesicExpansion_submodule hWne ε
    have hSc : Sᶜ = {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ‖(W n).starProjection (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 < (Real.cos ε) ^ 2} := by
      ext u
      simp only [S, mem_compl_iff, mem_ofPred_eq]
      rw [mem_sphereGeodesicExpansion_submodule_iff hWne
        ⟨hε_pos.le, hpi.le.trans (by linarith [Real.pi_pos])⟩, not_le]
      have hnn : 0 ≤ ‖(W n).starProjection (u : EuclideanSpace ℝ (Fin n))‖ := norm_nonneg _
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hcheb := beta_mean_var_and_chebyshev_lower (W n) hm0 (by simpa using hmn) hc_pos
      (by simpa using ht)
    rw [← hSc, finrank_euclideanSpace_fin] at hcheb
    have hcheb_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (by positivity)] at hcheb_real
    have hprob : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) S).toReal +
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) Sᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hS_meas, measure_univ, ENNReal.toReal_one]
    linarith
  have hlow : Tendsto (fun n : ℕ ↦ 1 - 1 / (((n : ℝ) / 2 + 1) * c ^ 2)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_half_add_one_mul_sq (c := c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hbound ?_
  refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa)
  exact measureReal_le_one

/-- **Artstein (2002) lower concentration of proportional linear-subsphere geodesic expansions**:
if `dim (W n) / n → α ∈ (0, 1)` and `ε < arcsin √(1 - α)`, then the uniform sphere measure of the
`ε`-geodesic expansion of the linear subsphere `{v | (v : E) ∈ W n}` converges to `0`. -/
theorem tendsto_uniformSphereMeasure_geodesicExpansion_zero {α : ℝ} (hα : α ∈ Ioo 0 1)
    (W : ∀ n : ℕ, Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW : Tendsto (fun n ↦ (Module.finrank ℝ (W n) : ℝ) / n) atTop (nhds α))
    {ε : ℝ} (hε : ε < Real.arcsin (Real.sqrt (1 - α))) :
    Tendsto (fun n ↦ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (sphereGeodesicExpansion ε
          {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            (v : EuclideanSpace ℝ (Fin n)) ∈ W n})).toReal)
      atTop (nhds 0) := by
  by_cases hneg : ε < 0
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [sphereGeodesicExpansion_eq_empty_of_lt_zero hneg, measure_empty, ENNReal.toReal_zero]
  push Not at hneg
  have hα_pos : 0 < α := hα.1
  have hα_lt : α < 1 := hα.2
  have hθ_lt : Real.arcsin (Real.sqrt (1 - α)) < Real.pi / 2 := by
    rw [Real.arcsin_lt_pi_div_two]
    have : Real.sqrt (1 - α) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    simpa using this
  have hε_lt_pi_half : ε < Real.pi / 2 := hε.trans hθ_lt
  have hcos_gt : Real.sqrt α < Real.cos ε := by
    have h1 := Real.strictAntiOn_cos ⟨hneg, hε_lt_pi_half.le.trans (by linarith [Real.pi_pos])⟩
      ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _),
        hθ_lt.le.trans (by linarith [Real.pi_pos])⟩ hε
    rwa [cos_arcsin_sqrt_one_sub hα_lt.le] at h1
  have hcos_sq_gt : α < (Real.cos ε) ^ 2 := by
    have h1 : (Real.sqrt α) ^ 2 < (Real.cos ε) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg α]) hcos_gt
    rwa [Real.sq_sqrt hα_pos.le] at h1
  set c : ℝ := ((Real.cos ε) ^ 2 - α) / 2
  have hc_pos : 0 < c := by simp only [c]; linarith
  have h_close : ∀ᶠ n : ℕ in atTop,
      (Module.finrank ℝ (W n) : ℝ) / n + c ≤ (Real.cos ε) ^ 2 ∧
        0 < Module.finrank ℝ (W n) ∧ Module.finrank ℝ (W n) < n := by
    have h1 : ∀ᶠ n : ℕ in atTop, (Module.finrank ℝ (W n) : ℝ) / n < α + c :=
      hW.eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ n : ℕ in atTop, 0 < (Module.finrank ℝ (W n) : ℝ) / n :=
      hW.eventually (lt_mem_nhds hα_pos)
    have h3 : ∀ᶠ n : ℕ in atTop, (Module.finrank ℝ (W n) : ℝ) / n < 1 :=
      hW.eventually (gt_mem_nhds hα_lt)
    filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with n hn1 hn2 hn3 hn_ge
    refine ⟨by simp only [c] at hn1 ⊢; linarith, ?_, ?_⟩
    · by_contra hm0
      have hm_eq : Module.finrank ℝ (W n) = 0 := Nat.eq_zero_of_not_pos hm0
      rw [hm_eq, Nat.cast_zero, zero_div] at hn2
      exact lt_irrefl 0 hn2
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_ge
      have hlt_real : (Module.finrank ℝ (W n) : ℝ) < n := (div_lt_one hn_pos).mp hn3
      exact_mod_cast hlt_real
  have hW_ne_bot : ∀ᶠ n : ℕ in atTop, W n ≠ ⊥ := by
    refine h_close.mono fun n ⟨_, hm0, _⟩ hbot ↦ ?_
    have hr : Module.finrank ℝ (W n) = 0 := by simp [hbot]
    omega
  have hbound : ∀ᶠ n : ℕ in atTop,
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          (sphereGeodesicExpansion ε
            {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
              (v : EuclideanSpace ℝ (Fin n)) ∈ W n})).toReal ≤
        1 / (((n : ℝ) / 2 + 1) * c ^ 2) := by
    filter_upwards [h_close, hW_ne_bot] with n ⟨ht, hm0, hmn⟩ hWne
    have hset : sphereGeodesicExpansion ε
        {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | (v : EuclideanSpace ℝ (Fin n)) ∈ W n} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          (Real.cos ε) ^ 2 ≤ ‖(W n).starProjection (u : EuclideanSpace ℝ (Fin n))‖ ^ 2} := by
      ext u
      rw [mem_sphereGeodesicExpansion_submodule_iff hWne
        ⟨hneg, hε_lt_pi_half.le.trans (by linarith [Real.pi_pos])⟩, mem_ofPred_eq]
      have hcos_nn : 0 ≤ Real.cos ε :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hε_lt_pi_half.le⟩
      have hnn : 0 ≤ ‖(W n).starProjection (u : EuclideanSpace ℝ (Fin n))‖ := norm_nonneg _
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hset]
    have hcheb := beta_mean_var_and_chebyshev_upper (W n) hm0 (by simpa using hmn) hc_pos
      (by simpa using ht)
    rw [finrank_euclideanSpace_fin] at hcheb
    have hcheb_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (by positivity)] at hcheb_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_half_add_one_mul_sq (c := c)) (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hbound

end ArtsteinConcentration

/-! ### 4. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Positive concrete witness for `uniformSphereMeasure_closedBall_le_two_mul_pow` on
`EuclideanSpace ℝ (Fin 3)` at `δ = 1 / 2`: `sphereBallVolThreshold (1 / 2) = 1 ≤ 3`, giving
spherical measure at most `1 / 4`. -/
theorem uniformSphereMeasure_closedBall_one_half_euclideanFinThree_le :
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          (u : EuclideanSpace ℝ (Fin 3)) ∈ closedBall x (1 / 2)}).toReal ≤ 1 / 4 := by
  intro x
  have h := uniformSphereMeasure_closedBall_le_two_mul_pow (E := EuclideanSpace ℝ (Fin 3))
    (δ := 1 / 2) (by norm_num)
    (by rw [sphereBallVolThreshold_of_one_half_le le_rfl, finrank_euclideanSpace_fin]; norm_num) x
  rw [finrank_euclideanSpace_fin] at h
  norm_num at h
  exact h

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 1)` at `δ = 1 / 10`: because `1` lies strictly below
`sphereBallVolThreshold (1 / 10)`, the ball-cap bound `2 * (1 / 10) ^ 1 = 1 / 5` fails, as the
unit sphere consists of two antipodal points and the closed `(1 / 10)`-ball around `e₀` carries
exact measure `1 / 2 > 1 / 5`. -/
theorem uniformSphereMeasure_closedBall_one_tenth_euclideanFinOne :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    2 * (1 / 10 : ℝ) ^ 1 <
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
          {u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
            (u : EuclideanSpace ℝ (Fin 1)) ∈ closedBall e₀ (1 / 10)}).toReal ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
        {u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
          (u : EuclideanSpace ℝ (Fin 1)) ∈ closedBall e₀ (1 / 10)}).toReal = 1 / 2 := by
  intro e₀
  have he₀_mem : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [e₀]
  let p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨e₀, he₀_mem⟩
  let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    {u | (u : EuclideanSpace ℝ (Fin 1)) ∈ closedBall e₀ (1 / 10)}
  have hunit_coord : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      |(u : EuclideanSpace ℝ (Fin 1)) 0| = 1 := fun u ↦ by
    have h1 : ‖(u : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere u, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at h1
    have h2 : |(u : EuclideanSpace ℝ (Fin 1)) 0| ^ 2 = 1 := by simpa [sq_abs] using h1
    nlinarith [abs_nonneg ((u : EuclideanSpace ℝ (Fin 1)) 0)]
  have hA_eq : A = {p} := by
    ext u
    simp only [A, mem_ofPred_eq, mem_closedBall, dist_eq_norm, mem_singleton_iff, Subtype.ext_iff,
      p]
    constructor
    · intro hu
      have hu_norm : |(u : EuclideanSpace ℝ (Fin 1)) 0| = 1 := hunit_coord u
      have hsq_sub : |(u : EuclideanSpace ℝ (Fin 1)) 0 - 1| ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        have h1 : ‖(u : EuclideanSpace ℝ (Fin 1)) - e₀‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
          nlinarith [norm_nonneg ((u : EuclideanSpace ℝ (Fin 1)) - e₀)]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at h1
        simpa [e₀, sq_abs] using h1
      have hsub : |(u : EuclideanSpace ℝ (Fin 1)) 0 - 1| ≤ 1 / 10 := by
        nlinarith [abs_nonneg ((u : EuclideanSpace ℝ (Fin 1)) 0 - 1)]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hu_norm with h0 | h0
      · ext i
        fin_cases i
        simpa [e₀] using h0
      · rw [h0] at hsub
        norm_num at hsub
    · intro h
      simp [h]
  have hp_ne : p ≠ -p := by
    intro h
    have h0 := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      (u : EuclideanSpace ℝ (Fin 1)) 0) h
    have h1 : (1 : ℝ) = -1 := by simpa [p, e₀] using h0
    norm_num at h1
  have huniv : ({p} ∪ {-p} : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) = univ := by
    ext u
    simp only [mem_union, mem_singleton_iff, mem_univ, iff_true]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hunit_coord u) with h0 | h0
    · left
      apply Subtype.ext
      ext i
      fin_cases i
      simpa [p, e₀] using h0
    · right
      apply Subtype.ext
      ext i
      fin_cases i
      simpa [p, e₀] using h0
  let f : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearIsometryEquiv.neg ℝ
  let g : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := f.continuous.measurable.subtype_map _
  have hpre : g ⁻¹' {p} = {-p} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, g, f]
    constructor
    · intro h
      have h' : -(u : EuclideanSpace ℝ (Fin 1)) = (p : EuclideanSpace ℝ (Fin 1)) := by
        simpa [Subtype.ext_iff] using h
      apply Subtype.ext
      rw [coe_neg_sphere, neg_eq_iff_eq_neg.mp h']
    · intro h
      subst h
      apply Subtype.ext
      simp
  have hneg_eq : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {-p} =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {p} := by
    rw [← hpre, ← Measure.map_apply hg_meas (measurableSet_singleton p)]
    exact congrArg (· {p}) f.map_uniformSphereMeasure
  have hdisj : Disjoint ({p} : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) {-p} :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hp_ne (hx₁ ▸ hx₂)
  have hsum : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {p} +
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {p} = 1 := by
    calc TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {p} +
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {p}
        = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {p} +
            TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {-p} := by
          rw [hneg_eq]
      _ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) ({p} ∪ {-p}) :=
          (measure_union hdisj (measurableSet_singleton (-p))).symm
      _ = 1 := by rw [huniv, measure_univ]
  have hp_meas : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {p}).toReal =
      1 / 2 := by
    have h2 : ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {p}).toReal +
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {p}).toReal) = 1 := by
      have hcon := congrArg ENNReal.toReal hsum
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hcon
    linarith
  rw [show {u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
      (u : EuclideanSpace ℝ (Fin 1)) ∈ closedBall e₀ (1 / 10)} = A from rfl, hA_eq, hp_meas]
  exact ⟨by norm_num, rfl⟩

/-- Non-vacuity and non-tautology witness for
`ProbabilityTheory.mem_sphereGeodesicExpansion_submodule_iff` on `EuclideanSpace ℝ (Fin 3)`:
for the coordinate plane `W = span {e₀, e₁}`, the unit vector `(1 / 2, 0, √3 / 2)` belongs to
the `(π / 3)`-expansion of `W` yet lies outside the `(π / 6)`-expansion of `W`. -/
theorem exists_mem_and_notMem_sphereGeodesicExpansion_euclideanFinThree :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ)}
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      u ∈ sphereGeodesicExpansion (Real.pi / 3)
          {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            (v : EuclideanSpace ℝ (Fin 3)) ∈ W} ∧
        u ∉ sphereGeodesicExpansion (Real.pi / 6)
          {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            (v : EuclideanSpace ℝ (Fin 3)) ∈ W} := by
  intro W
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have h0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ (⊥ : Submodule ℝ _) := by
      rw [← hbot]
      exact Submodule.subset_span (by simp)
    rw [Submodule.mem_bot] at h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    norm_num at h1
  let v : EuclideanSpace ℝ (Fin 3) :=
    (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1 +
      (Real.sqrt 3 / 2) • EuclideanSpace.single (2 : Fin 3) 1
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, v, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg v]
  let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩
  have hproj : W.starProjection (u : EuclideanSpace ℝ (Fin 3)) =
      (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1 := by
    have hmem : (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1 ∈ W :=
      W.smul_mem _ (Submodule.subset_span (by simp))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
    have hsub : (u : EuclideanSpace ℝ (Fin 3)) - (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1 =
        (Real.sqrt 3 / 2) • EuclideanSpace.single (2 : Fin 3) 1 := by
      change v - _ = _
      simp [v]
    rw [hsub]
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
        norm_num
      · rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
        norm_num
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  have hnorm_proj : ‖W.starProjection (u : EuclideanSpace ℝ (Fin 3))‖ = 1 / 2 := by
    rw [hproj, norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp
  refine ⟨u, ?_, ?_⟩
  · rw [mem_sphereGeodesicExpansion_submodule_iff hW_ne ⟨by positivity, by linarith [Real.pi_pos]⟩,
      hnorm_proj, Real.cos_pi_div_three]
  · rw [mem_sphereGeodesicExpansion_submodule_iff hW_ne ⟨by positivity, by linarith [Real.pi_pos]⟩,
      hnorm_proj, Real.cos_pi_div_six, not_le]
    have h13 : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

/-- Concrete asymptotic witness exercising both
`ProbabilityTheory.tendsto_uniformSphereMeasure_geodesicExpansion_one` and
`ProbabilityTheory.tendsto_uniformSphereMeasure_geodesicExpansion_zero`: for the half-dimensional
coordinate subspaces `W n` of `EuclideanSpace ℝ (Fin n)` (`α = 1 / 2`, critical radius `π / 4`),
the `(π / 3)`-expansion measure tends to `1` while the `(π / 6)`-expansion measure tends to `0`. -/
theorem tendsto_uniformSphereMeasure_geodesicExpansion_half_witness :
    let W : ∀ n : ℕ, Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun n ↦
      Submodule.span ℝ (Set.range fun i : Fin (n / 2) ↦
        EuclideanSpace.single (Fin.castLE (Nat.div_le_self n 2) i) (1 : ℝ))
    Tendsto (fun n ↦ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (sphereGeodesicExpansion (Real.pi / 3)
          {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            (v : EuclideanSpace ℝ (Fin n)) ∈ W n})).toReal) atTop (nhds 1) ∧
      Tendsto (fun n ↦ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          (sphereGeodesicExpansion (Real.pi / 6)
            {v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
              (v : EuclideanSpace ℝ (Fin n)) ∈ W n})).toReal) atTop (nhds 0) := by
  intro W
  have hfin : ∀ n : ℕ, Module.finrank ℝ (W n) = n / 2 := fun n ↦ by
    have hli : LinearIndependent ℝ (fun i : Fin (n / 2) ↦
        EuclideanSpace.single (Fin.castLE (Nat.div_le_self n 2) i) (1 : ℝ)) := by
      convert (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.comp
        (Fin.castLE (Nat.div_le_self n 2)) (Fin.castLE_injective (Nat.div_le_self n 2)) using 1
      funext i
      simp [EuclideanSpace.basisFun_apply]
    simp only [W, finrank_span_eq_card hli, Fintype.card_fin]
  have hW : Tendsto (fun n ↦ (Module.finrank ℝ (W n) : ℝ) / n) atTop (nhds (1 / 2)) := by
    have hmod : ∀ n : ℕ, 1 ≤ n →
        |(n / 2 : ℕ) / (n : ℝ) - 1 / 2| ≤ 1 / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hdiv : 2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 := by omega
      have hdiv_r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) ∧
          (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hdiv
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, neg_add_eq_sub]
        have h1 : (1 / 2 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
          field_simp
        rw [h1, div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
        have hrew : (1 / (n : ℝ) + 1 / 2) * (n : ℝ) = 1 + (n : ℝ) / 2 := by
          field_simp
        linarith
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hN_le : N ≤ n := (le_max_left N 1).trans hn
    have hn_gt : 1 / δ < (n : ℝ) := hN.trans_le (by exact_mod_cast hN_le)
    rw [Real.dist_eq, hfin n]
    refine (hmod n hn1).trans_lt ?_
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn1)]
    rwa [div_lt_iff₀ hδ, mul_comm] at hn_gt
  have hcrit : Real.arcsin (Real.sqrt (1 - (1 / 2 : ℝ))) = Real.pi / 4 := by
    have hsq : Real.sqrt (1 - (1 / 2 : ℝ)) = Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      have h1 : (1 : ℝ) - 1 / 2 = (Real.sqrt 2 / 2) ^ 2 := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [h1, Real.sqrt_sq (by positivity)]
    rw [hsq, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  refine ⟨tendsto_uniformSphereMeasure_geodesicExpansion_one ⟨by norm_num, by norm_num⟩ W hW ?_,
    tendsto_uniformSphereMeasure_geodesicExpansion_zero ⟨by norm_num, by norm_num⟩ W hW ?_⟩
  · rw [hcrit]; linarith [Real.pi_pos]
  · rw [hcrit]; linarith [Real.pi_pos]

end Witnesses

end ProbabilityTheory
