module

public import PaperLib.Analysis.Variational.Constrained.Spray
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial Parallel Transport, Holonomy, and Second-Order Descent

Canonical Riemannian parallel transport along $F_1$-geodesics on $S_\mu$, deviation and
negative-definiteness transfer estimates, holonomy bounds along great circles, second-order
descent, and asymptotic polynomial lower bounds on $\delta_3$.

## Main declarations

- `ConstrainedVariational.parallelTransportGen`, `ConstrainedVariational.parallelTransportAlong`,
  `ConstrainedVariational.radialParallelTransport`, `ConstrainedVariational.transportedSubspace`,
  `ConstrainedVariational.mem_transportedSubspace_iff`,
  `ConstrainedVariational.radialParallelTransport_self`,
  `ConstrainedVariational.radialParallelTransport_mem_tangentSubspace`,
  `ConstrainedVariational.inner_radialParallelTransport`,
  `ConstrainedVariational.norm_radialParallelTransport`,
  `ConstrainedVariational.radialParallelTransport_inv`,
  `ConstrainedVariational.continuousOn_radialParallelTransport`,
  `ConstrainedVariational.finrank_transportedSubspace`, `ConstrainedVariational.delta0`,
  `ConstrainedVariational.delta0_pos`, `ConstrainedVariational.transportConst`,
  `ConstrainedVariational.transportConst_pos`,
  `ConstrainedVariational.norm_radialParallelTransport_sub_le`,
  `ConstrainedVariational.norm_image_expInv_le_sqrt_mul_arccos`, `ConstrainedVariational.delta2`,
  `ConstrainedVariational.delta2_pos`, `ConstrainedVariational.neg_def_transportedSubspace_ball`,
  `ConstrainedVariational.delta3`, `ConstrainedVariational.delta3_pos`,
  `ConstrainedVariational.delta3_le_delta2`,
  `ConstrainedVariational.covariantHessian_geodesicDeriv_lt`,
  `ConstrainedVariational.covariantHessian_taylor_bound`,
  `ConstrainedVariational.transportedGradProj`, `ConstrainedVariational.projectedNegUnitGrad`,
  `ConstrainedVariational.secondOrderDescent`,
  `ConstrainedVariational.exists_gamma_mul_rpow_le_delta3`.
-/

@[expose] public section

open scoped InnerProductSpace Topology

open PaperLib.ConstrainedVariational

namespace ConstrainedVariational

/-! ### Transport radii and deviation constants -/

section RadiiScalar
/-- Basic transport radius $\delta_0(\mu) = \min(1, \sqrt{\mu})$. -/
noncomputable def delta0 (μ : ℝ) : ℝ := min 1 (Real.sqrt μ)

/-- Definitional equality expanding `ConstrainedVariational.delta0`. -/
theorem delta0_def (μ : ℝ) : delta0 μ = min 1 (Real.sqrt μ) := rfl

/-- Positivity of `ConstrainedVariational.delta0` when $\mu > 0$. -/
theorem delta0_pos {μ : ℝ} (hμ : 0 < μ) : 0 < delta0 μ :=
  lt_min zero_lt_one (Real.sqrt_pos.mpr hμ)

private lemma maxTravelTime_unit_eq (R μ δ : ℝ) :
    maxTravelTime 1 1 1 R μ (δ / 2) δ = min (2 * μ / R) (δ / 4) := by
  rw [maxTravelTime_def]; congr 1 <;> ring

private lemma maxTravelTime_unit_pos {R μ δ : ℝ} (hR : 0 < R) (hμ : 0 < μ) (hδ : 0 < δ) :
    0 < maxTravelTime 1 1 1 R μ (δ / 2) δ :=
  maxTravelTime_pos zero_lt_one zero_lt_one zero_lt_one hR hμ (by linarith)

private lemma maxTravelTime_unit_le_two_mul_div (R μ δ : ℝ) :
    maxTravelTime 1 1 1 R μ (δ / 2) δ ≤ 2 * μ / R := by
  rw [maxTravelTime_unit_eq]; exact min_le_left _ _

private lemma maxTravelTime_unit_le_div_four (R μ δ : ℝ) :
    maxTravelTime 1 1 1 R μ (δ / 2) δ ≤ δ / 4 := by
  rw [maxTravelTime_unit_eq]; exact min_le_right _ _

/-- Parallel-transport deviation constant
$C(R, \mu) = \frac{1}{\mu}\bigl(R + \frac{R - 1}{\sqrt{\mu}}\bigr)$. -/
noncomputable def transportConst (R μ : ℝ) : ℝ := (1 / μ) * (R + (R - 1) / Real.sqrt μ)

/-- Definitional equality expanding `ConstrainedVariational.transportConst`. -/
theorem transportConst_def (R μ : ℝ) :
    transportConst R μ = (1 / μ) * (R + (R - 1) / Real.sqrt μ) := rfl

/-- Positivity of `ConstrainedVariational.transportConst` when $R > 1$ and $\mu > 0$. -/
theorem transportConst_pos {R μ : ℝ} (hR : 1 < R) (hμ : 0 < μ) : 0 < transportConst R μ :=
  mul_pos (div_pos zero_lt_one hμ)
    (add_pos (by linarith) (div_pos (by linarith) (Real.sqrt_pos.mpr hμ)))

private lemma pos_ite_cos_min {μ θ d : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hd : 0 < d) :
    0 < if θ < Real.pi then min (Real.sqrt μ * (1 - Real.cos θ)) d else d := by
  split_ifs with hlt
  · refine lt_min (mul_pos (Real.sqrt_pos.mpr hμ) (sub_pos.mpr ?_)) hd
    simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.le, hlt.le⟩ hθ
  · exact hd

private lemma arccos_sub_div_sqrt_le_of_le_branch {μ δ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ)
    (hnn : 0 ≤ 1 - δ / Real.sqrt μ) (hbr : θ < Real.pi → δ ≤ Real.sqrt μ * (1 - Real.cos θ)) :
    Real.arccos (1 - δ / Real.sqrt μ) ≤ θ := by
  have hsqrt := Real.sqrt_pos.mpr hμ
  by_cases hlt : θ < Real.pi
  · have hmul : δ ≤ (1 - Real.cos θ) * Real.sqrt μ := by linarith [hbr hlt]
    have harg : Real.cos θ ≤ 1 - δ / Real.sqrt μ := by linarith [(div_le_iff₀ hsqrt).mpr hmul]
    exact (Real.arccos_le_arccos harg).trans_eq (Real.arccos_cos hθ.le hlt.le)
  · push Not at hlt; exact (Real.arccos_le_pi_div_two.mpr hnn).trans (by linarith [Real.pi_pos])
end RadiiScalar

section RadiiCovariant
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma covariantHessianRadius_quarter_eq (φ : E → ℝ) (μ R α M β : ℝ) :
    covariantHessianRadius φ 1 μ R α M M (β / 4) 1 =
      min 1 ((β / (4 * holderHessConst φ 1 μ R α M M)) ^ (1 / α)) := by
  rw [covariantHessianRadius_def]; congr 2; ring

private lemma covariantHessianRadius_quarter_pos (φ : E → ℝ) {μ R α M β : ℝ}
    (hμ : 0 < μ) (hR : 0 ≤ R) (hM : 0 < M) (hβ : 0 < β) :
    0 < covariantHessianRadius φ 1 μ R α M M (β / 4) 1 :=
  covariantHessianRadius_pos φ hμ hR hM.le hM (by positivity) zero_lt_one

/-- Perturbation radius $\delta_2$ for negative definiteness of $D^2\phi$ on transported
subspaces $T_u W$, built on `covariantHessianRadius` and `delta0`. -/
noncomputable def delta2 (φ : E → ℝ) (R μ α β M K : ℝ) : ℝ :=
  if β / (8 * Real.sqrt μ * K * transportConst R μ) < Real.pi then
    min (Real.sqrt μ * (1 - Real.cos (β / (8 * Real.sqrt μ * K * transportConst R μ))))
      (min (covariantHessianRadius φ 1 μ R α M M (β / 4) 1) (delta0 μ))
  else min (covariantHessianRadius φ 1 μ R α M M (β / 4) 1) (delta0 μ)

/-- Definitional equality expanding `ConstrainedVariational.delta2`. -/
theorem delta2_def (φ : E → ℝ) (R μ α β M K : ℝ) :
    delta2 φ R μ α β M K =
      if β / (8 * Real.sqrt μ * K * transportConst R μ) < Real.pi then
        min (Real.sqrt μ * (1 - Real.cos (β / (8 * Real.sqrt μ * K * transportConst R μ))))
          (min (covariantHessianRadius φ 1 μ R α M M (β / 4) 1) (delta0 μ))
      else min (covariantHessianRadius φ 1 μ R α M M (β / 4) 1) (delta0 μ) := rfl

/-- Positivity of `ConstrainedVariational.delta2` under standard parameter assumptions. -/
theorem delta2_pos (φ : E → ℝ) {R μ α β M K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hβ : 0 < β) (hM : 0 < M) (hK : 0 < K) :
    0 < delta2 φ R μ α β M K := by
  rw [delta2_def]
  have hmin : 0 < min (covariantHessianRadius φ 1 μ R α M M (β / 4) 1) (delta0 μ) :=
    lt_min (covariantHessianRadius_quarter_pos φ hμ (by linarith) hM hβ) (delta0_pos hμ)
  exact pos_ite_cos_min hμ (div_pos hβ (mul_pos (mul_pos (mul_pos (by norm_num)
    (Real.sqrt_pos.mpr hμ)) hK) (transportConst_pos hR hμ))) hmin

/-- Upper bound `delta2 φ R μ α β M K ≤ covariantHessianRadius φ 1 μ R α M M (β / 4) 1`. -/
theorem delta2_le_delta1 (φ : E → ℝ) (R μ α β M K : ℝ) :
    delta2 φ R μ α β M K ≤ covariantHessianRadius φ 1 μ R α M M (β / 4) 1 := by
  rw [delta2_def]; split_ifs; exacts [(min_le_right _ _).trans (min_le_left _ _), min_le_left _ _]

/-- Upper bound `delta2 φ R μ α β M K ≤ delta0 μ`. -/
theorem delta2_le_delta0 (φ : E → ℝ) (R μ α β M K : ℝ) :
    delta2 φ R μ α β M K ≤ delta0 μ := by
  rw [delta2_def]; split_ifs; exacts [(min_le_right _ _).trans (min_le_right _ _), min_le_right _ _]

/-- Holonomy and geodesic velocity-deviation radius $\delta_3$. -/
noncomputable def delta3 (φ : E → ℝ) (n : ℕ) (R μ α β M K : ℝ) : ℝ :=
  if β / (96 * Real.sqrt μ * K * (3 + Real.sqrt (n + 1 : ℝ)) * transportConst R μ) <
      Real.pi then
    min (Real.sqrt μ * (1 - Real.cos (β /
        (96 * Real.sqrt μ * K * (3 + Real.sqrt (n + 1 : ℝ)) * transportConst R μ))))
      (min (β * μ / (12 * K * R * (1 + Real.sqrt (n + 1 : ℝ)))) (delta2 φ R μ α β M K))
  else min (β * μ / (12 * K * R * (1 + Real.sqrt (n + 1 : ℝ)))) (delta2 φ R μ α β M K)

/-- Definitional equality expanding `ConstrainedVariational.delta3`. -/
theorem delta3_def (φ : E → ℝ) (n : ℕ) (R μ α β M K : ℝ) :
    delta3 φ n R μ α β M K =
      if β / (96 * Real.sqrt μ * K * (3 + Real.sqrt (n + 1 : ℝ)) * transportConst R μ) <
          Real.pi then
        min (Real.sqrt μ * (1 - Real.cos (β /
            (96 * Real.sqrt μ * K * (3 + Real.sqrt (n + 1 : ℝ)) * transportConst R μ))))
          (min (β * μ / (12 * K * R * (1 + Real.sqrt (n + 1 : ℝ)))) (delta2 φ R μ α β M K))
      else min (β * μ / (12 * K * R * (1 + Real.sqrt (n + 1 : ℝ)))) (delta2 φ R μ α β M K) := rfl

/-- Positivity of `ConstrainedVariational.delta3` under standard parameter assumptions. -/
theorem delta3_pos (φ : E → ℝ) (n : ℕ) {R μ α β M K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hβ : 0 < β) (hM : 0 < M) (hK : 0 < K) :
    0 < delta3 φ n R μ α β M K := by
  rw [delta3_def]
  have hsqrt := Real.sqrt_pos.mpr hμ; have hsn := Real.sqrt_nonneg (n + 1 : ℝ)
  have hC := transportConst_pos hR hμ
  exact pos_ite_cos_min hμ (div_pos hβ (by positivity))
    (lt_min (div_pos (mul_pos hβ hμ) (by positivity)) (delta2_pos φ hR hμ hβ hM hK))

/-- Upper bound `delta3 φ n R μ α β M K ≤ delta2 φ R μ α β M K`. -/
theorem delta3_le_delta2 (φ : E → ℝ) (n : ℕ) (R μ α β M K : ℝ) :
    delta3 φ n R μ α β M K ≤ delta2 φ R μ α β M K := by
  rw [delta3_def]; split_ifs; exacts [(min_le_right _ _).trans (min_le_right _ _), min_le_right _ _]

private lemma delta3_le_linear_term (φ : E → ℝ) (n : ℕ) (R μ α β M K : ℝ) :
    delta3 φ n R μ α β M K ≤ β * μ / (12 * K * R * (1 + Real.sqrt (n + 1 : ℝ))) := by
  rw [delta3_def]; split_ifs; exacts [(min_le_right _ _).trans (min_le_left _ _), min_le_left _ _]
end RadiiCovariant

/-! ### Parallel transport along curves and radial parallel transport -/

section BallAndExpInvHelpers
variable {E : Type*} [SeminormedAddCommGroup E]
private lemma mem_ball_R_of_mem_ball_delta0 {R μ δ : ℝ} {u₀ u : E}
    (hu₀ : u₀ ∈ Metric.ball (0 : E) (R - 1)) (hu : u ∈ Metric.ball u₀ δ) (hδ : δ ≤ delta0 μ) :
    u ∈ Metric.ball (0 : E) R := by
  have hu₀_lt : ‖u₀‖ < R - 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu₀
  have hdist : ‖u - u₀‖ < 1 :=
    (show ‖u - u₀‖ < δ by simpa [Metric.mem_ball, dist_eq_norm] using hu).trans_le
      (hδ.trans (by rw [delta0_def]; exact min_le_left _ _))
  rw [Metric.mem_ball, dist_zero_right]
  exact ((norm_add_le (u - u₀) u₀).trans_eq' (by rw [sub_add_cancel])).trans_lt (by linarith)
end BallAndExpInvHelpers

section GeodesicContinuityAndArccos
variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma continuous_geodesic_time (ι : E →L[ℝ] H) (μ : ℝ) (u v : E) :
    Continuous (fun t : ℝ ↦ geodesic ι μ t u v) := by
  rw [show (fun t : ℝ ↦ geodesic ι μ t u v) = fun t ↦ Real.cos (‖ι v‖ / Real.sqrt μ * t) • u +
      (t * Real.sinc (‖ι v‖ / Real.sqrt μ * t)) • v from funext fun t ↦ geodesic_def ι μ t u v]
  have h : Continuous (fun t : ℝ ↦ ‖ι v‖ / Real.sqrt μ * t) := by fun_prop
  exact ((Real.continuous_cos.comp h).smul continuous_const).add
    ((continuous_id.mul (Real.continuous_sinc.comp h)).smul continuous_const)

private lemma continuous_geodesicDeriv_time (ι : E →L[ℝ] H) (μ : ℝ) (u v : E) :
    Continuous (fun t : ℝ ↦ geodesicDeriv ι μ t u v) := by
  rw [show (fun t : ℝ ↦ geodesicDeriv ι μ t u v) =
      fun t ↦ -(‖ι v‖ / Real.sqrt μ * Real.sin (‖ι v‖ / Real.sqrt μ * t)) • u +
        Real.cos (‖ι v‖ / Real.sqrt μ * t) • v from
    funext fun t ↦ geodesicDeriv_def ι μ t u v]
  have h : Continuous (fun t : ℝ ↦ ‖ι v‖ / Real.sqrt μ * t) := by fun_prop
  exact (((continuous_const.mul (Real.continuous_sin.comp h)).neg).smul continuous_const).add
    ((Real.continuous_cos.comp h).smul continuous_const)

private lemma eq_of_arccos_inner_div_mu_eq_zero {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ)
    (hθ : Real.arccos (⟪ι u, ι u₀⟫_ℝ / μ) = 0) : u = u₀ := by
  have hc1 : ⟪ι u, ι u₀⟫_ℝ / μ = 1 := le_antisymm ((div_le_one hμ).mpr
    ((real_inner_le_norm _ _).trans_eq (by
      rw [norm_image_eq_sqrt_of_mem hu, norm_image_eq_sqrt_of_mem hu₀, Real.mul_self_sqrt hμ.le])))
    (Real.arccos_eq_zero.mp hθ)
  have hsq : ‖ι (u - u₀)‖ ^ 2 = 0 := by
    rw [map_sub, norm_sub_sq_real, (mem_constraintManifold_iff ι μ u).mp hu,
      (mem_constraintManifold_iff ι μ u₀).mp hu₀, (div_eq_one_iff_eq hμ.ne').mp hc1]; ring
  exact sub_eq_zero.mp
    (hι_inj ((norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)).trans (map_zero ι).symm))

private lemma one_sub_div_sqrt_le_inner_div_mu {ι : E →L[ℝ] H} (hι_norm : ‖ι‖ ≤ 1)
    {μ δ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ Metric.ball u₀ δ ∩ constraintManifold ι μ) :
    1 - δ / Real.sqrt μ ≤ ⟪ι u, ι u₀⟫_ℝ / μ := by
  have hdist : ‖u - u₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hu.1
  have hsqrt := Real.sqrt_pos.mpr hμ
  have hdiff : |⟪ι (u - u₀), ι u₀⟫_ℝ| ≤ δ * Real.sqrt μ := calc
    |⟪ι (u - u₀), ι u₀⟫_ℝ| ≤ ‖ι (u - u₀)‖ * ‖ι u₀‖ := abs_real_inner_le_norm _ _
    _ = ‖ι (u - u₀)‖ * Real.sqrt μ := by rw [norm_image_eq_sqrt_of_mem hu₀]
    _ ≤ (1 * δ) * Real.sqrt μ := by gcongr; exact (ι.le_opNorm _).trans (by gcongr)
    _ = δ * Real.sqrt μ := by ring
  have hadd : ⟪ι u, ι u₀⟫_ℝ = μ + ⟪ι (u - u₀), ι u₀⟫_ℝ := by
    rw [map_sub, inner_sub_left, real_inner_self_eq_norm_sq,
      (mem_constraintManifold_iff ι μ u₀).mp hu₀]; ring
  have hsimp : -(δ * Real.sqrt μ) / μ = -(δ / Real.sqrt μ) := by
    rw [neg_div]; congr 1; rw [div_eq_div_iff hμ.ne' hsqrt.ne', mul_assoc, Real.mul_self_sqrt hμ.le]
  rw [hadd, add_div, div_self hμ.ne']
  linarith [div_le_div_of_nonneg_right (abs_le.mp hdiff).1 hμ.le]

private lemma ne_neg_of_mem_ball_delta0 {ι : E →L[ℝ] H} (hι_norm : ‖ι‖ ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E} (hu₀ : u₀ ∈ constraintManifold ι μ)
    (hu : u ∈ Metric.ball u₀ (delta0 μ) ∩ constraintManifold ι μ) :
    u ≠ -u₀ := by
  intro heq
  have hdist : ‖u - u₀‖ < delta0 μ := by simpa [Metric.mem_ball, dist_eq_norm] using hu.1
  have hle : delta0 μ ≤ Real.sqrt μ := by rw [delta0_def]; exact min_le_right _ _
  have hnorm_u₀ := sqrt_le_norm_of_mem_constraintManifold hι_norm hu₀
  have h2 : ‖u - u₀‖ = 2 * ‖u₀‖ := by
    rw [heq, show -u₀ - u₀ = (-2 : ℝ) • u₀ by module, norm_smul, Real.norm_eq_abs]; norm_num
  linarith [Real.sqrt_pos.mpr hμ]

/-- Upper bound $\|\iota(\exp_{u_0}^{-1}(u))\|_H \le \sqrt{\mu}\,\arccos(1 - \delta / \sqrt{\mu})$
for $u \in B(u_0, \delta) \cap S_\mu$ with $\delta \le \delta_0(\mu)$. -/
theorem norm_image_expInv_le_sqrt_mul_arccos {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    (hι_norm : ‖ι‖ ≤ 1) {μ δ : ℝ} (hμ : 0 < μ) (hδ : δ ≤ delta0 μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ Metric.ball u₀ δ ∩ constraintManifold ι μ) :
    ‖ι (expInv ι μ u₀ u)‖ ≤ Real.sqrt μ * Real.arccos (1 - δ / Real.sqrt μ) ∧
      0 ≤ 1 - δ / Real.sqrt μ := by
  have hsqrt := Real.sqrt_pos.mpr hμ
  have hnn : 0 ≤ 1 - δ / Real.sqrt μ := by
    rw [sub_nonneg, div_le_one hsqrt]; exact hδ.trans (by rw [delta0_def]; exact min_le_right _ _)
  have hne := ne_neg_of_mem_ball_delta0 hι_norm hμ hu₀ ⟨Metric.ball_subset_ball hδ hu.1, hu.2⟩
  rw [norm_image_expInv hι_inj hμ hu₀ hu.2 hne]
  exact ⟨mul_le_mul_of_nonneg_left
    (Real.arccos_le_arccos (one_sub_div_sqrt_le_inner_div_mu hι_norm hμ hu₀ hu)) hsqrt.le, hnn⟩

private lemma norm_geodesic_expInv_le {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    (hι_norm : ‖ι‖ ≤ 1) {R μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ Metric.ball 0 (R - 1) ∩ constraintManifold ι μ)
    (hu : u ∈ Metric.ball u₀ (delta0 μ) ∩ constraintManifold ι μ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖geodesic ι μ t u₀ (expInv ι μ u₀ u)‖ ≤ R + (R - 1) / Real.sqrt μ := by
  intro t ht
  have hsqrt := Real.sqrt_pos.mpr hμ; have hne := ne_neg_of_mem_ball_delta0 hι_norm hμ hu₀.2 hu
  have hu₀_norm : ‖u₀‖ < R - 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu₀.1
  have hu_dist1 : ‖u - u₀‖ < 1 :=
    (show ‖u - u₀‖ < delta0 μ by simpa [Metric.mem_ball, dist_eq_norm] using hu.1).trans_le
      (by rw [delta0_def]; exact min_le_left _ _)
  have hc_nn : 0 ≤ ⟪ι u, ι u₀⟫_ℝ / μ := by
    have hle1 : delta0 μ / Real.sqrt μ ≤ 1 :=
      (div_le_one hsqrt).mpr (by rw [delta0_def]; exact min_le_right _ _)
    linarith [one_sub_div_sqrt_le_inner_div_mu hι_norm hμ hu₀.2 hu]
  set v := expInv ι μ u₀ u; set θ := Real.arccos (⟪ι u, ι u₀⟫_ℝ / μ)
  have hθ_le := Real.arccos_le_pi_div_two.mpr hc_nn
  have hω : ‖ι v‖ / Real.sqrt μ = θ := by
    rw [norm_image_expInv hι_inj hμ hu₀.2 hu.2 hne, mul_div_cancel_left₀ _ hsqrt.ne']
  have hdiff_bound : ‖u - (⟪ι u, ι u₀⟫_ℝ / μ) • u₀‖ ≤ 1 + (R - 1) / Real.sqrt μ := by
    have h1 : ⟪ι u, ι u₀⟫_ℝ / μ - 1 = ⟪ι (u - u₀), ι u₀⟫_ℝ / μ := by
      rw [map_sub, inner_sub_left, real_inner_self_eq_norm_sq,
        (mem_constraintManifold_iff ι μ u₀).mp hu₀.2, sub_div, div_self hμ.ne']
    rw [show u - (⟪ι u, ι u₀⟫_ℝ / μ) • u₀ = (u - u₀) - (⟪ι (u - u₀), ι u₀⟫_ℝ / μ) • u₀ by
      rw [← h1]; module]
    have hnum : |⟪ι (u - u₀), ι u₀⟫_ℝ| ≤ Real.sqrt μ :=
      (abs_real_inner_le_norm _ _).trans (by
        rw [norm_image_eq_sqrt_of_mem hu₀.2]
        exact (mul_le_mul_of_nonneg_right ((ι.le_opNorm _).trans
          ((mul_le_mul hι_norm hu_dist1.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
          hsqrt.le).trans_eq (one_mul _))
    have hcoeff : |⟪ι (u - u₀), ι u₀⟫_ℝ / μ| ≤ 1 / Real.sqrt μ := by
      rw [abs_div, abs_of_pos hμ, div_le_div_iff₀ hμ hsqrt]
      simpa [Real.mul_self_sqrt hμ.le] using mul_le_mul_of_nonneg_right hnum hsqrt.le
    calc ‖(u - u₀) - (⟪ι (u - u₀), ι u₀⟫_ℝ / μ) • u₀‖
        ≤ ‖u - u₀‖ + |⟪ι (u - u₀), ι u₀⟫_ℝ / μ| * ‖u₀‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ 1 + (1 / Real.sqrt μ) * (R - 1) :=
          add_le_add hu_dist1.le (mul_le_mul hcoeff hu₀_norm.le (norm_nonneg _) (by positivity))
      _ = 1 + (R - 1) / Real.sqrt μ := by ring
  have hterm2 : ‖(t * Real.sinc (θ * t)) • v‖ ≤ ‖u - (⟪ι u, ι u₀⟫_ℝ / μ) • u₀‖ := by
    by_cases hθ0 : θ = 0
    · obtain rfl := eq_of_arccos_inner_div_mu_eq_zero hι_inj hμ hu₀.2 hu.2 hθ0
      simp [v, expInv_self hμ hu₀.2]
    · have hθ_pos := lt_of_le_of_ne (Real.arccos_nonneg _) (Ne.symm hθ0)
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ_pos
        (lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos]))
      have hratio : t * Real.sinc (θ * t) * (Real.sinc θ)⁻¹ = Real.sin (θ * t) / Real.sin θ := by
        rw [Real.sinc_of_ne_zero hθ0, inv_div]
        by_cases ht0 : t = 0
        · simp [ht0]
        · rw [Real.sinc_of_ne_zero (mul_ne_zero hθ0 ht0)]; field_simp [hθ0, ht0, hsin_pos.ne']
      have hsin_le : Real.sin (θ * t) ≤ Real.sin θ := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [ht.1, Real.pi_pos]) hθ_le (by nlinarith [ht.2])
      have hsin_nn : 0 ≤ Real.sin (θ * t) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hθ_pos.le ht.1) (by nlinarith [ht.2, Real.pi_pos])
      rw [show v = (Real.sinc θ)⁻¹ • (u - (⟪ι u, ι u₀⟫_ℝ / μ) • u₀) from expInv_def ι μ u₀ u,
        smul_smul, hratio, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hsin_nn hsin_pos.le)]
      exact (mul_le_mul_of_nonneg_right ((div_le_one hsin_pos).mpr hsin_le)
        (norm_nonneg _)).trans_eq (one_mul _)
  rw [geodesic_def, hω]
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul (Real.abs_cos_le_one (θ * t)) hu₀_norm.le (norm_nonneg _) zero_le_one
    linarith [hterm2.trans hdiff_bound])

end GeodesicContinuityAndArccos

section GeodesicReversalAndHessianQuad
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma geodesic_rev_eq {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀)
    (t : ℝ) :
    geodesic ι μ (1 - t) u₀ (expInv ι μ u₀ u) = geodesic ι μ t u (expInv ι μ u u₀) := by
  have hne' : u₀ ≠ -u := fun h ↦ hne (by rw [h, neg_neg])
  set c := ⟪ι u, ι u₀⟫_ℝ / μ
  have hc_symm : ⟪ι u₀, ι u⟫_ℝ / μ = c := by simp [c, real_inner_comm]
  set θ := Real.arccos c; have hsqrt := Real.sqrt_pos.mpr hμ
  have hω₁ : ‖ι (expInv ι μ u₀ u)‖ / Real.sqrt μ = θ := by
    rw [norm_image_expInv hι_inj hμ hu₀ hu hne, mul_div_cancel_left₀ _ hsqrt.ne']
  have hω₂ : ‖ι (expInv ι μ u u₀)‖ / Real.sqrt μ = θ := by
    rw [norm_image_expInv hι_inj hμ hu hu₀ hne', hc_symm, mul_div_cancel_left₀ _ hsqrt.ne']
  have hinner_abs : |⟪ι u, ι u₀⟫_ℝ| ≤ μ := (abs_real_inner_le_norm _ _).trans_eq (by
    rw [norm_image_eq_sqrt_of_mem hu, norm_image_eq_sqrt_of_mem hu₀, Real.mul_self_sqrt hμ.le])
  have hc_le : c ≤ 1 := (div_le_one hμ).mpr (abs_le.mp hinner_abs).2
  by_cases hθ0 : θ = 0
  · obtain rfl := eq_of_arccos_inner_div_mu_eq_zero hι_inj hμ hu₀ hu hθ0; simp [expInv_self hμ hu]
  · have hc_gt : -1 < c := by
      have hne_neg : ⟪ι u, ι u₀⟫_ℝ ≠ -μ := fun heq ↦ by
        have hsq : ‖ι (u + u₀)‖ ^ 2 = 0 := by
          rw [map_add, norm_add_sq_real, (mem_constraintManifold_iff ι μ u).mp hu,
            (mem_constraintManifold_iff ι μ u₀).mp hu₀, heq]; ring
        exact hne (eq_neg_of_add_eq_zero_left
          (hι_inj ((norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)).trans (map_zero ι).symm)))
      rw [lt_div_iff₀ hμ]; linarith [lt_of_le_of_ne (abs_le.mp hinner_abs).1 hne_neg.symm]
    have hθ_pos : 0 < θ := lt_of_le_of_ne (Real.arccos_nonneg c) (Ne.symm hθ0)
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (Real.arccos_lt_pi.mpr hc_gt)
    have hcos_θ : Real.cos θ = c := Real.cos_arccos hc_gt.le hc_le
    have h_mul_sinc : ∀ s : ℝ, s * Real.sinc (θ * s) * (Real.sinc θ)⁻¹ =
        Real.sin (θ * s) / Real.sin θ := fun s ↦ by
      rw [Real.sinc_of_ne_zero hθ0, inv_div]
      by_cases hs : s = 0
      · simp [hs]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hθ0 hs)]; field_simp [hθ0, hs, hsin_pos.ne']
    have hsplit1 : ∀ a b : ℝ, a • u₀ + b • (u - c • u₀) = (a - b * c) • u₀ + b • u :=
      fun _ _ ↦ by module
    have hsplit2 : ∀ a b : ℝ, a • u + b • (u₀ - c • u) = b • u₀ + (a - b * c) • u :=
      fun _ _ ↦ by module
    rw [geodesic_def, geodesic_def, hω₁, hω₂, expInv_def, expInv_def, hc_symm,
      smul_smul, smul_smul, h_mul_sinc (1 - t), h_mul_sinc t, hsplit1, hsplit2,
      show θ * (1 - t) = θ - θ * t by ring, Real.cos_sub, Real.sin_sub]
    have hcu : (Real.sin θ * Real.cos (θ * t) - Real.cos θ * Real.sin (θ * t)) / Real.sin θ =
        Real.cos (θ * t) - Real.sin (θ * t) / Real.sin θ * c := by
      rw [← hcos_θ]; field_simp [hsin_pos.ne']
    have hcu₀ : Real.cos θ * Real.cos (θ * t) + Real.sin θ * Real.sin (θ * t) -
        (Real.cos (θ * t) - Real.sin (θ * t) / Real.sin θ * c) * c =
        Real.sin (θ * t) / Real.sin θ := by
      rw [← hcos_θ]; field_simp [hsin_pos.ne']
      calc Real.sin θ * (Real.cos θ * Real.cos (θ * t) + Real.sin θ * Real.sin (θ * t)) -
              Real.cos θ * (Real.cos (θ * t) * Real.sin θ - Real.cos θ * Real.sin (θ * t))
          = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.sin (θ * t) := by ring
        _ = Real.sin (θ * t) := by rw [Real.sin_sq_add_cos_sq, one_mul]
    rw [hcu, hcu₀]

private lemma geodesicDeriv_rev_eq {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀)
    (t : ℝ) :
    -geodesicDeriv ι μ (1 - t) u₀ (expInv ι μ u₀ u) = geodesicDeriv ι μ t u (expInv ι μ u u₀) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ geodesic ι μ (1 - s) u₀ (expInv ι μ u₀ u))
      (-geodesicDeriv ι μ (1 - t) u₀ (expInv ι μ u₀ u)) t :=
    (HasDerivAt.scomp t (hasDerivAt_geodesic ι μ (1 - t) u₀ (expInv ι μ u₀ u))
      ((hasDerivAt_id t).const_sub (1 : ℝ))).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ ↦ geodesic ι μ (1 - s) u₀ (expInv ι μ u₀ u))
      (geodesicDeriv ι μ t u (expInv ι μ u u₀)) t := by
    rw [funext (geodesic_rev_eq hι_inj hμ hu₀ hu hne)]
    exact hasDerivAt_geodesic ι μ t u (expInv ι μ u u₀)
  exact h1.unique h2

private lemma abs_covariantHessian_sub_le {ι : E →L[ℝ] H} {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) {u x y : E} {K : ℝ} (hK : ‖covariantHessian ι φ u‖ ≤ K) :
    |covariantHessian ι φ u x x - covariantHessian ι φ u y y| ≤ K * ‖x - y‖ * ‖x + y‖ := by
  have hsymm : covariantHessian ι φ u x x - covariantHessian ι φ u y y =
      covariantHessian ι φ u (x - y) (x + y) := by
    simp only [map_sub, map_add, sub_apply]; rw [covariantHessian_symm ι hφ u y x]; ring
  rw [hsymm, ← Real.norm_eq_abs]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans
    (by gcongr)
end GeodesicReversalAndHessianQuad

section ParallelTransportCore
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Time-dependent rank-1 bounded linear generator for parallel transport along $(\sigma, \sigma')$:
$A(t) x = -(\langle \iota x, \iota(\sigma'(t)) \rangle_H / \|G(\sigma(t))\|_E^2)\,G(\sigma(t))$. -/
noncomputable def parallelTransportGen (ι : E →L[ℝ] H) (σ σ' : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  -((innerSL ℝ (riemannianOperator ι (σ' t))).smulRight
    ((‖riemannianOperator ι (σ t)‖ ^ 2)⁻¹ • riemannianOperator ι (σ t)))

/-- Definitional equality expanding `ConstrainedVariational.parallelTransportGen`. -/
theorem parallelTransportGen_def (ι : E →L[ℝ] H) (σ σ' : ℝ → E) (t : ℝ) :
    parallelTransportGen ι σ σ' t =
      -((innerSL ℝ (riemannianOperator ι (σ' t))).smulRight
        ((‖riemannianOperator ι (σ t)‖ ^ 2)⁻¹ • riemannianOperator ι (σ t))) := rfl

/-- Pointwise evaluation formula for `ConstrainedVariational.parallelTransportGen`. -/
@[simp, grind =]
theorem parallelTransportGen_apply (ι : E →L[ℝ] H) (σ σ' : ℝ → E) (t : ℝ) (x : E) :
    parallelTransportGen ι σ σ' t x =
      -(⟪ι x, ι (σ' t)⟫_ℝ / ‖riemannianOperator ι (σ t)‖ ^ 2) • riemannianOperator ι (σ t) := by
  simp only [parallelTransportGen_def, neg_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_riemannianOperator_left, real_inner_comm (ι (σ' t)) (ι x),
    smul_smul, neg_smul, div_eq_mul_inv]

/-- Parallel transport propagator along a curve $(\sigma, \sigma')$ via
`TauCeti.dysonSeriesLeft`. -/
noncomputable def parallelTransportAlong (ι : E →L[ℝ] H) (σ σ' : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  TauCeti.dysonSeriesLeft (parallelTransportGen ι σ σ') t

/-- Definitional equality expanding `ConstrainedVariational.parallelTransportAlong`. -/
theorem parallelTransportAlong_def (ι : E →L[ℝ] H) (σ σ' : ℝ → E) (t : ℝ) :
    parallelTransportAlong ι σ σ' t =
      TauCeti.dysonSeriesLeft (parallelTransportGen ι σ σ') t := rfl

/-- At $t = 0$, parallel transport along any curve is the identity operator. -/
@[simp, grind =]
theorem parallelTransportAlong_zero (ι : E →L[ℝ] H) (σ σ' : ℝ → E) :
    parallelTransportAlong ι σ σ' 0 = ContinuousLinearMap.id ℝ E := by
  rw [parallelTransportAlong_def, TauCeti.dysonSeriesLeft_zero]; rfl

/-- Radial parallel transport $T_u : E \to_L E$ from $u_0$ to $u$ along the $F_1$-geodesic
$t \mapsto \sigma(t, u_0, \exp_{u_0}^{-1}(u))$ for $t \in [0, 1]$. -/
noncomputable def radialParallelTransport (ι : E →L[ℝ] H) (μ : ℝ) (u₀ u : E) : E →L[ℝ] E :=
  parallelTransportAlong ι (fun t ↦ geodesic ι μ t u₀ (expInv ι μ u₀ u))
    (fun t ↦ geodesicDeriv ι μ t u₀ (expInv ι μ u₀ u)) 1

/-- Definitional equality expanding `ConstrainedVariational.radialParallelTransport`. -/
theorem radialParallelTransport_def (ι : E →L[ℝ] H) (μ : ℝ) (u₀ u : E) :
    radialParallelTransport ι μ u₀ u = parallelTransportAlong ι
      (fun t ↦ geodesic ι μ t u₀ (expInv ι μ u₀ u))
      (fun t ↦ geodesicDeriv ι μ t u₀ (expInv ι μ u₀ u)) 1 := rfl

/-- The radially transported subspace $W(u) = T_u W \le E$ of a subspace $W \le E$. -/
noncomputable def transportedSubspace (ι : E →L[ℝ] H) (μ : ℝ) (u₀ u : E)
    (W : Submodule ℝ E) : Submodule ℝ E :=
  W.map (radialParallelTransport ι μ u₀ u).toLinearMap

/-- Definitional equality expanding `ConstrainedVariational.transportedSubspace`. -/
theorem transportedSubspace_def (ι : E →L[ℝ] H) (μ : ℝ) (u₀ u : E) (W : Submodule ℝ E) :
    transportedSubspace ι μ u₀ u W = W.map (radialParallelTransport ι μ u₀ u).toLinearMap := rfl

/-- Membership characterization for `ConstrainedVariational.transportedSubspace`. -/
@[simp, grind =]
theorem mem_transportedSubspace_iff (ι : E →L[ℝ] H) (μ : ℝ) (u₀ u : E) (W : Submodule ℝ E)
    (w : E) :
    w ∈ transportedSubspace ι μ u₀ u W ↔ ∃ w₀ ∈ W, radialParallelTransport ι μ u₀ u w₀ = w :=
  Iff.rfl

private lemma continuous_parallelTransportGen_pair {X : Type*} [TopologicalSpace X]
    {ι : E →L[ℝ] H} {f g : X → E} (hf : Continuous f) (hg : Continuous g)
    (hG : ∀ x, riemannianOperator ι (f x) ≠ 0) :
    Continuous (fun x ↦ -((innerSL ℝ (riemannianOperator ι (g x))).smulRight
      ((‖riemannianOperator ι (f x)‖ ^ 2)⁻¹ • riemannianOperator ι (f x)))) := by
  have hGf := (riemannianOperator ι).continuous.comp hf
  have hGg := (riemannianOperator ι).continuous.comp hg
  have hinv := (hGf.norm.pow 2).inv₀ fun x ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hG x))
  have hlin := (ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
    ((innerSL ℝ).continuous.comp hGg)
  exact (hlin.clm_apply (hinv.smul hGf)).neg

/-- Along a $C^1$ curve $(\sigma, \sigma')$ with $G(\sigma(t)) \neq 0$, the parallel transport
$t \mapsto \Phi(t) w_0$ solves
$\varphi'(t) = \mathrm{parallelTransportGen}(\iota, \sigma, \sigma', t)(\varphi(t))$. -/
theorem hasDerivAt_parallelTransportAlong_apply {ι : E →L[ℝ] H} {σ σ' : ℝ → E}
    (hσ : Continuous σ) (hσ' : Continuous σ')
    (hG : ∀ t, riemannianOperator ι (σ t) ≠ 0) (w₀ : E) (t : ℝ) :
    HasDerivAt (fun s ↦ parallelTransportAlong ι σ σ' s w₀)
      (parallelTransportGen ι σ σ' t (parallelTransportAlong ι σ σ' t w₀)) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft_apply (continuous_parallelTransportGen_pair hσ hσ' hG) w₀ t

/-- Parallel transport along any $C^1$ curve $(\sigma, \sigma')$ with $G(\sigma(t)) \neq 0$
preserves tangency to $S_\mu$. -/
theorem parallelTransportAlong_mem_tangentSubspace {ι : E →L[ℝ] H} {σ σ' : ℝ → E}
    (hσ' : ∀ t, HasDerivAt σ (σ' t) t) (hσ'_cont : Continuous σ')
    (hG : ∀ t, riemannianOperator ι (σ t) ≠ 0) {w₀ : E}
    (hw₀ : w₀ ∈ tangentSubspace ι (σ 0)) (t : ℝ) :
    parallelTransportAlong ι σ σ' t w₀ ∈ tangentSubspace ι (σ t) := by
  have hσ_cont := continuous_iff_continuousAt.mpr fun s ↦ (hσ' s).continuousAt
  let φ := fun s ↦ parallelTransportAlong ι σ σ' s w₀
  have hd_zero : ∀ s : ℝ, HasDerivAt (fun r ↦ ⟪ι (φ r), ι (σ r)⟫_ℝ) 0 s := fun s ↦ by
    refine ((ι.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_parallelTransportAlong_apply
      hσ_cont hσ'_cont hG w₀ s)).inner ℝ (ι.hasFDerivAt.comp_hasDerivAt s (hσ' s))).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [parallelTransportGen_apply, map_smul, inner_smul_left, RCLike.conj_to_real,
      show ⟪ι (riemannianOperator ι (σ s)), ι (σ s)⟫_ℝ = ‖riemannianOperator ι (σ s)‖ ^ 2 by
        rw [← inner_riemannianOperator_right, real_inner_self_eq_norm_sq],
      neg_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hG s))), add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd_zero s).differentiableAt)
    (fun s ↦ (hd_zero s).deriv) t 0
  rw [mem_tangentSubspace_iff, real_inner_comm]
  calc ⟪ι (φ t), ι (σ t)⟫_ℝ = ⟪ι (φ 0), ι (σ 0)⟫_ℝ := hconst
    _ = ⟪ι w₀, ι (σ 0)⟫_ℝ := by simp [φ]
    _ = 0 := by rw [real_inner_comm]; exact (mem_tangentSubspace_iff ι (σ 0) w₀).mp hw₀

/-- Parallel transport along any $C^1$ curve $(\sigma, \sigma')$ with $G(\sigma(t)) \neq 0$
preserves the $E$-inner product of tangent vectors. -/
theorem inner_parallelTransportAlong {ι : E →L[ℝ] H} {σ σ' : ℝ → E}
    (hσ' : ∀ t, HasDerivAt σ (σ' t) t) (hσ'_cont : Continuous σ')
    (hG : ∀ t, riemannianOperator ι (σ t) ≠ 0) {w₀ z₀ : E}
    (hw₀ : w₀ ∈ tangentSubspace ι (σ 0)) (hz₀ : z₀ ∈ tangentSubspace ι (σ 0)) (t : ℝ) :
    ⟪parallelTransportAlong ι σ σ' t w₀, parallelTransportAlong ι σ σ' t z₀⟫_ℝ = ⟪w₀, z₀⟫_ℝ := by
  have hσ_cont := continuous_iff_continuousAt.mpr fun s ↦ (hσ' s).continuousAt
  let φ := fun s ↦ parallelTransportAlong ι σ σ' s w₀
  let ψ := fun s ↦ parallelTransportAlong ι σ σ' s z₀
  have hd_zero : ∀ s : ℝ, HasDerivAt (fun r ↦ ⟪φ r, ψ r⟫_ℝ) 0 s := fun s ↦ by
    have hφ_tan : ⟪ι (φ s), ι (σ s)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (mem_tangentSubspace_iff ι (σ s) (φ s)).mp
        (parallelTransportAlong_mem_tangentSubspace hσ' hσ'_cont hG hw₀ s)
    have hψ_tan := (mem_tangentSubspace_iff ι (σ s) (ψ s)).mp
      (parallelTransportAlong_mem_tangentSubspace hσ' hσ'_cont hG hz₀ s)
    refine ((hasDerivAt_parallelTransportAlong_apply hσ_cont hσ'_cont hG w₀ s).inner ℝ
      (hasDerivAt_parallelTransportAlong_apply hσ_cont hσ'_cont hG z₀ s)).congr_deriv ?_
    rw [parallelTransportGen_apply, parallelTransportGen_apply, inner_smul_left, inner_smul_right,
      inner_riemannianOperator_left, inner_riemannianOperator_right, hφ_tan, hψ_tan]; simp
  calc ⟪φ t, ψ t⟫_ℝ = ⟪φ 0, ψ 0⟫_ℝ := is_const_of_deriv_eq_zero
        (fun s ↦ (hd_zero s).differentiableAt) (fun s ↦ (hd_zero s).deriv) t 0
    _ = ⟪w₀, z₀⟫_ℝ := by simp [φ, ψ]

/-- Parallel transport along a $C^1$ curve preserves the $E$-norm of tangent vectors. -/
theorem norm_parallelTransportAlong {ι : E →L[ℝ] H} {σ σ' : ℝ → E}
    (hσ' : ∀ t, HasDerivAt σ (σ' t) t) (hσ'_cont : Continuous σ')
    (hG : ∀ t, riemannianOperator ι (σ t) ≠ 0) {w₀ : E}
    (hw₀ : w₀ ∈ tangentSubspace ι (σ 0)) (t : ℝ) :
    ‖parallelTransportAlong ι σ σ' t w₀‖ = ‖w₀‖ := by
  have hsq : ‖parallelTransportAlong ι σ σ' t w₀‖ ^ 2 = ‖w₀‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact inner_parallelTransportAlong hσ' hσ'_cont hG hw₀ hw₀ t
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma riemannianOperator_geodesic_ne_zero {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {u v : E} (hu : u ∈ constraintManifold ι μ) (hv : v ∈ tangentSubspace ι u) (t : ℝ) :
    riemannianOperator ι (geodesic ι μ t u v) ≠ 0 :=
  riemannianOperator_ne_zero_of_mem hμ (geodesic_mem_constraintManifold hμ hu hv t)

/-- Radial parallel transport maps $T_{u_0} S_\mu$ into $T_u S_\mu$ for $u_0, u \in S_\mu$ with
$u \neq -u_0$. -/
theorem radialParallelTransport_mem_tangentSubspace {ι : E →L[ℝ] H}
    (hι_inj : Function.Injective ι) {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀)
    {w₀ : E} (hw₀ : w₀ ∈ tangentSubspace ι u₀) :
    radialParallelTransport ι μ u₀ u w₀ ∈ tangentSubspace ι u := by
  have hmem := parallelTransportAlong_mem_tangentSubspace
    (fun t ↦ hasDerivAt_geodesic ι μ t u₀ (expInv ι μ u₀ u))
    (continuous_geodesicDeriv_time ι μ u₀ (expInv ι μ u₀ u))
    (riemannianOperator_geodesic_ne_zero hμ hu₀ (expInv_mem_tangentSubspace hμ hu₀ u))
    (by simpa using hw₀) 1
  have hend : geodesic ι μ 1 u₀ (expInv ι μ u₀ u) = u := by
    rw [← expMap_def]; exact expMap_expInv hι_inj hμ hu₀ hu hne
  simpa [radialParallelTransport_def, hend] using hmem

/-- Radial parallel transport $T_u$ preserves the $E$-inner product on $T_{u_0} S_\mu$. -/
theorem inner_radialParallelTransport {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u₀ : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (u : E) {w₀ z₀ : E}
    (hw₀ : w₀ ∈ tangentSubspace ι u₀) (hz₀ : z₀ ∈ tangentSubspace ι u₀) :
    ⟪radialParallelTransport ι μ u₀ u w₀, radialParallelTransport ι μ u₀ u z₀⟫_ℝ = ⟪w₀, z₀⟫_ℝ :=
  inner_parallelTransportAlong (fun t ↦ hasDerivAt_geodesic ι μ t u₀ (expInv ι μ u₀ u))
    (continuous_geodesicDeriv_time ι μ u₀ (expInv ι μ u₀ u))
    (riemannianOperator_geodesic_ne_zero hμ hu₀ (expInv_mem_tangentSubspace hμ hu₀ u))
    (by simpa using hw₀) (by simpa using hz₀) 1

/-- Radial parallel transport $T_u$ preserves the $E$-norm on $T_{u_0} S_\mu$. -/
theorem norm_radialParallelTransport {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u₀ : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (u : E) {w₀ : E} (hw₀ : w₀ ∈ tangentSubspace ι u₀) :
    ‖radialParallelTransport ι μ u₀ u w₀‖ = ‖w₀‖ :=
  norm_parallelTransportAlong (fun t ↦ hasDerivAt_geodesic ι μ t u₀ (expInv ι μ u₀ u))
    (continuous_geodesicDeriv_time ι μ u₀ (expInv ι μ u₀ u))
    (riemannianOperator_geodesic_ne_zero hμ hu₀ (expInv_mem_tangentSubspace hμ hu₀ u))
    (by simpa using hw₀) 1

/-- Time-reversal inverse identity for radial parallel transport:
$T_{u, u_0}(T_{u_0, u} w_0) = w_0$ for all $w_0 \in E$ whenever $u_0, u \in S_\mu$ and
$u \neq -u_0$. -/
theorem radialParallelTransport_inv {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀)
    (w₀ : E) :
    radialParallelTransport ι μ u u₀ (radialParallelTransport ι μ u₀ u w₀) = w₀ := by
  set σ₁ := fun t ↦ geodesic ι μ t u₀ (expInv ι μ u₀ u)
  set σ₁' := fun t ↦ geodesicDeriv ι μ t u₀ (expInv ι μ u₀ u)
  set σ₂ := fun t ↦ geodesic ι μ t u (expInv ι μ u u₀)
  set σ₂' := fun t ↦ geodesicDeriv ι μ t u (expInv ι μ u u₀)
  have hG₁ := riemannianOperator_geodesic_ne_zero hμ hu₀ (expInv_mem_tangentSubspace hμ hu₀ u)
  have hG₂ := riemannianOperator_geodesic_ne_zero hμ hu (expInv_mem_tangentSubspace hμ hu u₀)
  let φ := fun t ↦ parallelTransportAlong ι σ₁ σ₁' t w₀; let ψ := fun t ↦ φ (1 - t)
  have hψ_ode : ∀ t : ℝ, HasDerivAt ψ (parallelTransportGen ι σ₂ σ₂' t (ψ t)) t := fun t ↦ by
    have hφd := hasDerivAt_parallelTransportAlong_apply
      (continuous_geodesic_time ι μ u₀ (expInv ι μ u₀ u))
      (continuous_geodesicDeriv_time ι μ u₀ (expInv ι μ u₀ u)) hG₁ w₀ (1 - t)
    refine (HasDerivAt.scomp t hφd ((hasDerivAt_id t).const_sub (1 : ℝ))).congr_deriv ?_
    simp only [neg_one_smul, ψ, parallelTransportGen_apply, σ₂, σ₂']
    rw [← geodesic_rev_eq hι_inj hμ hu₀ hu hne t, ← geodesicDeriv_rev_eq hι_inj hμ hu₀ hu hne t,
      map_neg, inner_neg_right, neg_div, neg_neg, neg_smul, neg_neg]
  have hM₂ : Continuous (parallelTransportGen ι σ₂ σ₂') := continuous_parallelTransportGen_pair
    (continuous_geodesic_time ι μ u (expInv ι μ u u₀))
    (continuous_geodesicDeriv_time ι μ u (expInv ι μ u u₀)) hG₂
  simpa [ψ, φ, radialParallelTransport_def, parallelTransportAlong_def, σ₂, σ₂'] using
    (TauCeti.eq_dysonSeriesLeft_apply hM₂ hψ_ode 1).symm

/-- Radial parallel transport from $u_0$ to itself is the identity operator on $E$. -/
@[simp, grind =]
theorem radialParallelTransport_self {ι : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {u₀ : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) :
    radialParallelTransport ι μ u₀ u₀ = ContinuousLinearMap.id ℝ E := by
  have hv0 := expInv_self hμ hu₀
  have hgen0 : parallelTransportGen ι (fun t ↦ geodesic ι μ t u₀ (expInv ι μ u₀ u₀))
      (fun t ↦ geodesicDeriv ι μ t u₀ (expInv ι μ u₀ u₀)) = fun _ ↦ 0 := by
    ext t x; simp [parallelTransportGen_apply, hv0, geodesicDeriv_def]
  rw [radialParallelTransport_def, parallelTransportAlong_def, hgen0,
    TauCeti.dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero]; rfl

/-- Operator-norm continuity of radial parallel transport $u \mapsto T_u$ on
$\{u \in S_\mu \mid u \neq -u_0\}$. -/
theorem continuousOn_radialParallelTransport {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ : E} (hu₀ : u₀ ∈ constraintManifold ι μ) :
    ContinuousOn (fun u ↦ radialParallelTransport ι μ u₀ u)
      {u | u ∈ constraintManifold ι μ ∧ u ≠ -u₀} := by
  let S : Set E := {u | u ∈ constraintManifold ι μ ∧ u ≠ -u₀}
  have hexp := continuousOn_iff_continuous_domRestrict.mp (continuousOn_expInv hι_inj hμ hu₀)
  have hω : Continuous (fun q : S × ℝ ↦ ‖ι (expInv ι μ u₀ q.1.1)‖ / Real.sqrt μ) :=
    ((ι.continuous.comp hexp).norm.div_const (Real.sqrt μ)).comp continuous_fst
  have harg := hω.mul continuous_snd
  let f : S × ℝ → E := fun q ↦ geodesic ι μ q.2 u₀ (expInv ι μ u₀ q.1.1)
  let g : S × ℝ → E := fun q ↦ geodesicDeriv ι μ q.2 u₀ (expInv ι μ u₀ q.1.1)
  have hf : Continuous f := by
    rw [show f = fun q ↦ Real.cos (‖ι (expInv ι μ u₀ q.1.1)‖ / Real.sqrt μ * q.2) • u₀ +
        (q.2 * Real.sinc (‖ι (expInv ι μ u₀ q.1.1)‖ / Real.sqrt μ * q.2)) •
          expInv ι μ u₀ q.1.1 from funext fun q ↦ geodesic_def ι μ q.2 u₀ _]
    exact ((Real.continuous_cos.comp harg).smul continuous_const).add
      ((continuous_snd.mul (Real.continuous_sinc.comp harg)).smul (hexp.comp continuous_fst))
  have hg : Continuous g := by
    rw [show g = fun q ↦ -(‖ι (expInv ι μ u₀ q.1.1)‖ / Real.sqrt μ *
        Real.sin (‖ι (expInv ι μ u₀ q.1.1)‖ / Real.sqrt μ * q.2)) • u₀ +
        Real.cos (‖ι (expInv ι μ u₀ q.1.1)‖ / Real.sqrt μ * q.2) • expInv ι μ u₀ q.1.1 from
      funext fun q ↦ geodesicDeriv_def ι μ q.2 u₀ _]
    exact (((hω.mul (Real.continuous_sin.comp harg)).neg).smul continuous_const).add
      ((Real.continuous_cos.comp harg).smul (hexp.comp continuous_fst))
  have hgen := continuous_parallelTransportGen_pair hf hg fun q ↦
    riemannianOperator_geodesic_ne_zero hμ hu₀ (expInv_mem_tangentSubspace hμ hu₀ q.1.1) q.2
  have hdys := (TauCeti.continuous_parametric_dysonSeriesLeft (p := fun (u : S) (t : ℝ) ↦
    -((innerSL ℝ (riemannianOperator ι (g (u, t)))).smulRight
      ((‖riemannianOperator ι (f (u, t))‖ ^ 2)⁻¹ • riemannianOperator ι (f (u, t))))) hgen).comp
    (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
  refine continuousOn_iff_continuous_domRestrict.mpr (hdys.congr fun u ↦ ?_)
  rw [Set.domRestrict_apply, radialParallelTransport_def, parallelTransportAlong_def]; rfl

/-- If $W \le T_{u_0} S_\mu$, then its radially transported image $T_u W$ is contained in
$T_u S_\mu$ for all $u \in S_\mu$ with $u \neq -u_0$. -/
theorem transportedSubspace_le_tangentSubspace {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀)
    {W : Submodule ℝ E} (hW : W ≤ tangentSubspace ι u₀) :
    transportedSubspace ι μ u₀ u W ≤ tangentSubspace ι u := by
  rintro _ ⟨w₀, hw₀, rfl⟩
  exact radialParallelTransport_mem_tangentSubspace hι_inj hμ hu₀ hu hne (hW hw₀)

/-- Radial parallel transport preserves the dimension of any subspace $W \le E$ for
$u_0, u \in S_\mu$ with $u \neq -u_0$. -/
theorem finrank_transportedSubspace {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀)
    (W : Submodule ℝ E) :
    Module.finrank ℝ (transportedSubspace ι μ u₀ u W) = Module.finrank ℝ W := by
  have hinj : Function.Injective (radialParallelTransport ι μ u₀ u).toLinearMap := fun x y hxy ↦ by
    simpa [radialParallelTransport_inv hι_inj hμ hu₀ hu hne] using
      congrArg (radialParallelTransport ι μ u u₀) hxy
  exact (Submodule.equivMapOfInjective _ hinj W).symm.finrank_eq

/-! ### Deviation estimates and negative-definiteness transfer -/

/-- Deviation estimate for radial parallel transport: for $u_0 \in B(0, R - 1) \cap S_\mu$,
$u \in B(u_0, \delta_0(\mu)) \cap S_\mu$, and $w_0 \in T_{u_0} S_\mu$,
$\|T_u w_0 - w_0\|_E \le C(R, \mu)\,\|\iota(\exp_{u_0}^{-1}(u))\|_H\,\|w_0\|_E$. -/
theorem norm_radialParallelTransport_sub_le {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    (hι_norm : ‖ι‖ ≤ 1) {R μ : ℝ} (hμ : 0 < μ) {u₀ u : E}
    (hu₀ : u₀ ∈ Metric.ball 0 (R - 1) ∩ constraintManifold ι μ)
    (hu : u ∈ Metric.ball u₀ (delta0 μ) ∩ constraintManifold ι μ)
    {w₀ : E} (hw₀ : w₀ ∈ tangentSubspace ι u₀) :
    ‖radialParallelTransport ι μ u₀ u w₀ - w₀‖ ≤
      transportConst R μ * ‖ι (expInv ι μ u₀ u)‖ * ‖w₀‖ := by
  set v := expInv ι μ u₀ u; set σ := fun t ↦ geodesic ι μ t u₀ v
  set σ' := fun t ↦ geodesicDeriv ι μ t u₀ v; set φ := fun t ↦ parallelTransportAlong ι σ σ' t w₀
  have hv_tan := expInv_mem_tangentSubspace hμ hu₀.2 u
  have hG := riemannianOperator_geodesic_ne_zero hμ hu₀.2 hv_tan
  have hσ_bound := norm_geodesic_expInv_le hι_inj hι_norm hμ hu₀ hu
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (parallelTransportGen ι σ σ' t (φ t)) (Set.Icc 0 1) t := fun t _ ↦
    (hasDerivAt_parallelTransportAlong_apply (continuous_geodesic_time ι μ u₀ v)
      (continuous_geodesicDeriv_time ι μ u₀ v) hG w₀ t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖parallelTransportGen ι σ σ' t (φ t)‖ ≤ transportConst R μ * ‖ι v‖ * ‖w₀‖ := fun t ht ↦ by
    rw [parallelTransportGen_apply, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_nonneg (sq_nonneg ‖riemannianOperator ι (σ t)‖)]
    have hGt_pos : 0 < ‖riemannianOperator ι (σ t)‖ := norm_pos_iff.mpr (hG t)
    have hφ_norm := norm_parallelTransportAlong (fun s ↦ hasDerivAt_geodesic ι μ s u₀ v)
      (continuous_geodesicDeriv_time ι μ u₀ v) hG (by simpa [σ] using hw₀) t
    have hnum : |⟪ι (φ t), ι (σ' t)⟫_ℝ| ≤ ‖w₀‖ * ‖ι v‖ := (abs_real_inner_le_norm _ _).trans (by
      rw [norm_image_geodesicDeriv hμ hu₀.2 hv_tan t]
      exact mul_le_mul_of_nonneg_right ((ι.le_opNorm _).trans
        (by rw [hφ_norm]; nlinarith [norm_nonneg w₀])) (norm_nonneg _))
    have hσ_pos : 0 < ‖σ t‖ := norm_pos_iff.mpr (ne_zero_of_mem_constraintManifold hμ
      (geodesic_mem_constraintManifold hμ hu₀.2 hv_tan t))
    have hinv_G : (‖riemannianOperator ι (σ t)‖)⁻¹ ≤ ‖σ t‖ / μ := by
      rw [inv_le_comm₀ hGt_pos (div_pos hσ_pos hμ), inv_div]
      exact div_le_norm_riemannianOperator hμ (geodesic_mem_constraintManifold hμ hu₀.2 hv_tan t)
    calc |⟪ι (φ t), ι (σ' t)⟫_ℝ| / ‖riemannianOperator ι (σ t)‖ ^ 2 *
            ‖riemannianOperator ι (σ t)‖
        = |⟪ι (φ t), ι (σ' t)⟫_ℝ| * (‖riemannianOperator ι (σ t)‖)⁻¹ := by
          field_simp [hGt_pos.ne']
      _ ≤ (‖w₀‖ * ‖ι v‖) * ((R + (R - 1) / Real.sqrt μ) / μ) :=
          mul_le_mul hnum (hinv_G.trans (div_le_div_of_nonneg_right (hσ_bound t ht) hμ.le))
            (inv_nonneg.mpr hGt_pos.le) (by positivity)
      _ = transportConst R μ * ‖ι v‖ * ‖w₀‖ := by rw [transportConst_def]; ring
  simpa [φ, radialParallelTransport_def, σ, σ', v] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

/-- Negative definiteness of $D^2\phi(u_0)$ on $W \le T_{u_0} S_\mu$ propagates to
$D^2\phi(u)[w, w] < -\frac{\beta}{2}\|w\|^2$ on $T_u W$ for every
$u \in B(u_0, \delta_2) \cap S_\mu$. -/
theorem neg_def_transportedSubspace_ball {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    (hι_norm : ‖ι‖ ≤ 1) {R μ α β M K : ℝ} (hR : 1 < R) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1)
    (hβ : 0 < β) (hM : 0 < M) (hK_pos : 0 < K) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hHol : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hK : ∀ u ∈ Metric.ball 0 R ∩ constraintManifold ι μ,
      ‖covariantHessian ι φ u‖ ≤ K ∧ ‖fderiv ℝ φ u‖ ≤ K)
    {u₀ : E} (hu₀ : u₀ ∈ Metric.ball 0 (R - 1) ∩ constraintManifold ι μ)
    {W : Submodule ℝ E} (hW_le : W ≤ tangentSubspace ι u₀)
    (hW_neg : ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u₀ w w < -β * ‖w‖ ^ 2) :
    ∀ u ∈ Metric.ball u₀ (delta2 φ R μ α β M K) ∩ constraintManifold ι μ,
      ∀ w ∈ transportedSubspace ι μ u₀ u W, w ≠ 0 →
        covariantHessian ι φ u w w < -(β / 2) * ‖w‖ ^ 2 := by
  intro u ⟨hu_ball, hu_mem⟩ w hw hw0
  obtain ⟨w₀, hw₀_mem, rfl⟩ := (mem_transportedSubspace_iff ι μ u₀ u W w).mp hw
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
  have hw₀_tan := hW_le hw₀_mem; have hd2_le_d0 := delta2_le_delta0 φ R μ α β M K
  have hstep1 := neg_def_covariantHessian_ball hι_norm hμ zero_lt_one le_rfl hα hM.le hM
    (by positivity) (fun u₁ hu₁ u₂ hu₂ ↦ (hHol u₁ hu₁ u₂ hu₂).1)
    (fun u₁ hu₁ u₂ hu₂ ↦ (hHol u₁ hu₁ u₂ hu₂).2) ⟨hu₀.2, hu₀.1⟩ hW_neg u
    ⟨Metric.ball_subset_ball (delta2_le_delta1 φ R μ α β M K) hu_ball, hu_mem⟩
    w₀ hw₀_mem hw₀_ne
  have hD2u := (hK u ⟨mem_ball_R_of_mem_ball_delta0 hu₀.1 hu_ball hd2_le_d0, hu_mem⟩).1
  set Tw₀ := radialParallelTransport ι μ u₀ u w₀
  have hnorm_eq : ‖Tw₀‖ = ‖w₀‖ := norm_radialParallelTransport hμ hu₀.2 u hw₀_tan
  have hdev := norm_radialParallelTransport_sub_le hι_inj hι_norm hμ hu₀
    ⟨Metric.ball_subset_ball hd2_le_d0 hu_ball, hu_mem⟩ hw₀_tan
  have hC_pos := transportConst_pos hR hμ; have hsqrt := Real.sqrt_pos.mpr hμ
  have harccos := norm_image_expInv_le_sqrt_mul_arccos hι_inj hι_norm hμ hd2_le_d0 hu₀.2
    ⟨hu_ball, hu_mem⟩
  have hquarter : 2 * K * transportConst R μ * ‖ι (expInv ι μ u₀ u)‖ ≤ β / 4 := by
    set θ := β / (8 * Real.sqrt μ * K * transportConst R μ)
    have harc_le : Real.arccos (1 - delta2 φ R μ α β M K / Real.sqrt μ) ≤ θ :=
      arccos_sub_div_sqrt_le_of_le_branch hμ (by positivity) harccos.2 fun hlt ↦ by
        rw [delta2_def]; simp only [θ] at hlt ⊢; simp only [hlt, ↓reduceIte]; exact min_le_left _ _
    exact (mul_le_mul_of_nonneg_left (harccos.1.trans (mul_le_mul_of_nonneg_left harc_le
      hsqrt.le)) (by positivity)).trans_eq (by
      simp only [θ]; field_simp [hsqrt.ne', hK_pos.ne', hC_pos.ne']; ring)
  have hsum_le : ‖Tw₀ + w₀‖ ≤ 2 * ‖w₀‖ := (norm_add_le _ _).trans (by rw [hnorm_eq]; linarith)
  have hdiff_le : covariantHessian ι φ u Tw₀ Tw₀ - covariantHessian ι φ u w₀ w₀ ≤
      (β / 4) * ‖w₀‖ ^ 2 := by
    have hbound : |covariantHessian ι φ u Tw₀ Tw₀ - covariantHessian ι φ u w₀ w₀| ≤
        2 * K * transportConst R μ * ‖ι (expInv ι μ u₀ u)‖ * ‖w₀‖ ^ 2 := calc
      |covariantHessian ι φ u Tw₀ Tw₀ - covariantHessian ι φ u w₀ w₀|
          ≤ K * ‖Tw₀ - w₀‖ * ‖Tw₀ + w₀‖ := abs_covariantHessian_sub_le hφ hD2u
      _ ≤ K * (transportConst R μ * ‖ι (expInv ι μ u₀ u)‖ * ‖w₀‖) * (2 * ‖w₀‖) := by gcongr
      _ = 2 * K * transportConst R μ * ‖ι (expInv ι μ u₀ u)‖ * ‖w₀‖ ^ 2 := by ring
    exact (le_abs_self _).trans (hbound.trans (mul_le_mul_of_nonneg_right hquarter (sq_nonneg _)))
  rw [hnorm_eq]; linarith

/-! ### Holonomy bounds and second-order descent -/

private lemma norm_proj_geodesicDeriv_sub_le {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    (hι_norm : ‖ι‖ ≤ 1) {n : ℕ} {R μ : ℝ} (hR : 1 < R) (hμ : 0 < μ)
    {u₀ u u₁ w w₁ Pw₁ : E} {W : Submodule ℝ E} [FiniteDimensional ℝ W]
    (hW_dim : Module.finrank ℝ W = n + 1) (hW_le : W ≤ tangentSubspace ι u₀)
    (hu₀ : u₀ ∈ Metric.ball 0 (R - 1) ∩ constraintManifold ι μ)
    (hu : u ∈ Metric.ball u₀ (delta0 μ) ∩ constraintManifold ι μ)
    (hu₁ : u₁ ∈ Metric.ball u₀ (delta0 μ) ∩ constraintManifold ι μ)
    (hw_mem : w ∈ transportedSubspace ι μ u₀ u W) (hw_norm : ‖w‖ = 1)
    (hPw₁_mem : Pw₁ ∈ transportedSubspace ι μ u₀ u₁ W)
    (hPw₁_proj : ∀ y ∈ transportedSubspace ι μ u₀ u₁ W, ⟪Pw₁, y⟫_ℝ = ⟪w₁, y⟫_ℝ)
    (hPw₁_norm : ‖Pw₁‖ ≤ ‖w₁‖) (hw₁_norm : ‖w₁‖ ≤ 3) {E_vel : ℝ}
    (hw₁_sub : ‖w₁ - w‖ ≤ E_vel) :
    ‖Pw₁ - w₁‖ ≤
      (3 + Real.sqrt (n + 1 : ℝ)) * transportConst R μ *
        (‖ι (expInv ι μ u₀ u)‖ + ‖ι (expInv ι μ u₀ u₁)‖) +
      (1 + Real.sqrt (n + 1 : ℝ)) * E_vel := by
  have hC_pos := transportConst_pos hR hμ; have hE_nn := (norm_nonneg (w₁ - w)).trans hw₁_sub
  let b : OrthonormalBasis (Fin (n + 1)) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
  set v₀ := expInv ι μ u₀ u; set v₁ := expInv ι μ u₀ u₁
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := (mem_transportedSubspace_iff ι μ u₀ u W w).mp hw_mem
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := (mem_transportedSubspace_iff ι μ u₀ u₁ W Pw₁).mp hPw₁_mem
  have hw₀_tan := hW_le hw₀_mem; have hp₀_tan := hW_le hp₀_mem
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [← norm_radialParallelTransport hμ hu₀.2 u hw₀_tan, hw₀_eq, hw_norm]
  have hp₀_norm : ‖p₀‖ = ‖Pw₁‖ := by
    rw [← norm_radialParallelTransport hμ hu₀.2 u₁ hp₀_tan, hp₀_eq]
  have hcoeff_p : ∀ i, b.repr ⟨p₀, hp₀_mem⟩ i =
      ⟪w₁, radialParallelTransport ι μ u₀ u₁ (b i : E)⟫_ℝ := fun i ↦ by
    rw [b.repr_apply_apply]; change ⟪(b i : E), p₀⟫_ℝ = _
    rw [← inner_radialParallelTransport hμ hu₀.2 u₁ (hW_le (b i).2) hp₀_tan, hp₀_eq,
      real_inner_comm]
    exact hPw₁_proj _ ((mem_transportedSubspace_iff ι μ u₀ u₁ W _).mpr ⟨(b i : E), (b i).2, rfl⟩)
  have hcoeff_w : ∀ i, b.repr ⟨w₀, hw₀_mem⟩ i =
      ⟪w, radialParallelTransport ι μ u₀ u (b i : E)⟫_ℝ := fun i ↦ by
    rw [b.repr_apply_apply]; change ⟪(b i : E), w₀⟫_ℝ = _
    rw [← inner_radialParallelTransport hμ hu₀.2 u (hW_le (b i).2) hw₀_tan, hw₀_eq,
      real_inner_comm]
  have hdev_b : ∀ z ∈ Metric.ball u₀ (delta0 μ) ∩ constraintManifold ι μ, ∀ i : Fin (n + 1),
      |⟪w, radialParallelTransport ι μ u₀ z (b i : E) - (b i : E)⟫_ℝ| ≤
        transportConst R μ * ‖ι (expInv ι μ u₀ z)‖ := fun z hz i ↦
    (abs_real_inner_le_norm _ _).trans (by
      rw [hw_norm, one_mul]; simpa [show ‖(b i : E)‖ = 1 from b.orthonormal.1 i] using
        norm_radialParallelTransport_sub_le hι_inj hι_norm hμ hu₀ hz (hW_le (b i).2))
  set B := E_vel + (‖ι v₁‖ + ‖ι v₀‖) * transportConst R μ
  have hterm_le : ∀ i, |⟪w₁, radialParallelTransport ι μ u₀ u₁ (b i : E)⟫_ℝ -
      ⟪w, radialParallelTransport ι μ u₀ u (b i : E)⟫_ℝ| ≤ B := fun i ↦ by
    set ei : E := (b i : E)
    have hT1_norm : ‖radialParallelTransport ι μ u₀ u₁ ei‖ = 1 := by
      rw [norm_radialParallelTransport hμ hu₀.2 u₁ (hW_le (b i).2)]; exact b.orthonormal.1 i
    rw [show ⟪w₁, radialParallelTransport ι μ u₀ u₁ ei⟫_ℝ -
          ⟪w, radialParallelTransport ι μ u₀ u ei⟫_ℝ =
        ⟪w₁ - w, radialParallelTransport ι μ u₀ u₁ ei⟫_ℝ +
          (⟪w, radialParallelTransport ι μ u₀ u₁ ei - ei⟫_ℝ -
           ⟪w, radialParallelTransport ι μ u₀ u ei - ei⟫_ℝ) by
      simp only [inner_sub_left, inner_sub_right]; ring]
    have h1 : |⟪w₁ - w, radialParallelTransport ι μ u₀ u₁ ei⟫_ℝ| ≤ E_vel :=
      (abs_real_inner_le_norm _ _).trans (by rw [hT1_norm, mul_one]; exact hw₁_sub)
    exact (abs_add_le _ _).trans ((add_le_add h1 ((abs_sub _ _).trans
      (add_le_add (hdev_b u₁ hu₁ i) (hdev_b u hu i)))).trans_eq (by simp only [B]; ring))
  have hhol_norm : ‖p₀ - w₀‖ ≤ Real.sqrt (n + 1 : ℝ) * B := by
    have hB_nn : 0 ≤ B := by positivity
    have hsq_le : ‖p₀ - w₀‖ ^ 2 ≤ (Real.sqrt (n + 1 : ℝ) * B) ^ 2 := by
      rw [show ‖p₀ - w₀‖ ^ 2 = ‖b.repr (⟨p₀, hp₀_mem⟩ - ⟨w₀, hw₀_mem⟩)‖ ^ 2 from by
        rw [LinearIsometryEquiv.norm_map]; rfl,
        EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
      calc ∑ i : Fin (n + 1), ‖(b.repr (⟨p₀, hp₀_mem⟩ - ⟨w₀, hw₀_mem⟩)) i‖ ^ 2
          = ∑ i : Fin (n + 1), (⟪w₁, radialParallelTransport ι μ u₀ u₁ (b i : E)⟫_ℝ -
              ⟪w, radialParallelTransport ι μ u₀ u (b i : E)⟫_ℝ) ^ 2 := Finset.sum_congr rfl
            fun i _ ↦ by rw [map_sub, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hcoeff_p, hcoeff_w]
        _ ≤ ∑ _i : Fin (n + 1), B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hterm_le i) 2
        _ = (n + 1 : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) hB_nn)
  have htri : ‖Pw₁ - w₁‖ ≤ ‖Pw₁ - p₀‖ + ‖p₀ - w₀‖ + ‖w₀ - w‖ + ‖w - w₁‖ := by
    rw [show Pw₁ - w₁ = (Pw₁ - p₀) + (p₀ - w₀) + (w₀ - w) + (w - w₁) by abel]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hterm1 : ‖Pw₁ - p₀‖ ≤ 3 * transportConst R μ * ‖ι v₁‖ := by
    rw [← hp₀_eq]
    have h1 := norm_radialParallelTransport_sub_le hι_inj hι_norm hμ hu₀ hu₁ hp₀_tan
    have h2 : transportConst R μ * ‖ι v₁‖ * ‖p₀‖ ≤ transportConst R μ * ‖ι v₁‖ * 3 := by
      rw [hp₀_norm]; exact mul_le_mul_of_nonneg_left (hPw₁_norm.trans hw₁_norm) (by positivity)
    linarith
  have hterm3 : ‖w₀ - w‖ ≤ transportConst R μ * ‖ι v₀‖ := by
    rw [norm_sub_rev, ← hw₀_eq]
    simpa [hw₀_norm] using norm_radialParallelTransport_sub_le hι_inj hι_norm hμ hu₀ hu hw₀_tan
  have hterm4 : ‖w - w₁‖ ≤ E_vel := by rw [norm_sub_rev]; exact hw₁_sub
  have hnn : 0 ≤ 2 * transportConst R μ * ‖ι v₀‖ := by positivity
  linarith

/-- Holonomy and geodesic second-order negative bound: for $u \in B(u_0, \delta_3 / 2) \cap S_\mu$,
unit vector $w \in T_u W$, and $\tau \in (0, t_{\max}(R, \mu, \delta_3))$,
$D^2\phi(\sigma(\tau, u, w))[\sigma'(\tau, u, w), \sigma'(\tau, u, w)] < -\beta / 6$. -/
theorem covariantHessian_geodesicDeriv_lt {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    (hι_norm : ‖ι‖ ≤ 1) {n : ℕ} {R μ α β M K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hM : 0 < M) (hK_ge : 1 ≤ K)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hHol : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hK : ∀ u ∈ Metric.ball 0 R ∩ constraintManifold ι μ,
      ‖covariantHessian ι φ u‖ ≤ K ∧ ‖fderiv ℝ φ u‖ ≤ K)
    {u₀ : E} (hu₀ : u₀ ∈ Metric.ball 0 (R - 1) ∩ constraintManifold ι μ)
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (hW_dim : Module.finrank ℝ W = n + 1)
    (hW_le : W ≤ tangentSubspace ι u₀)
    (hW_neg : ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u₀ w w < -β * ‖w‖ ^ 2)
    {u : E} (hu : u ∈ Metric.ball u₀ (delta3 φ n R μ α β M K / 2) ∩ constraintManifold ι μ)
    {w : E} (hw_mem : w ∈ transportedSubspace ι μ u₀ u W) (hw_norm : ‖w‖ = 1)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0
      (maxTravelTime 1 1 1 R μ (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K))) :
    covariantHessian ι φ (geodesic ι μ τ u w)
      (geodesicDeriv ι μ τ u w) (geodesicDeriv ι μ τ u w) < -(β / 6) := by
  have hβ_pos := hβ.1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
  have hsqrt := Real.sqrt_pos.mpr hμ; have hC_pos := transportConst_pos hR hμ
  set δ₃ := delta3 φ n R μ α β M K
  have hδ₃_pos : 0 < δ₃ := delta3_pos φ n hR hμ hβ_pos hM hK_pos
  have hδ₃_le_d2 := delta3_le_delta2 φ n R μ α β M K
  have hδ₃_le_d0 : δ₃ ≤ delta0 μ := hδ₃_le_d2.trans (delta2_le_delta0 φ R μ α β M K)
  have hu₀_R : u₀ ∈ Metric.ball (0 : E) R := Metric.ball_subset_ball (by linarith) hu₀.1
  have hu_ball_δ₃ : u ∈ Metric.ball u₀ δ₃ := Metric.ball_subset_ball (by linarith) hu.1
  have hu_d0 : u ∈ Metric.ball u₀ (delta0 μ) ∩ constraintManifold ι μ :=
    ⟨Metric.ball_subset_ball hδ₃_le_d0 hu_ball_δ₃, hu.2⟩
  have hw_tan := transportedSubspace_le_tangentSubspace hι_inj hμ hu₀.2 hu.2
    (ne_neg_of_mem_ball_delta0 hι_norm hμ hu₀.2 hu_d0) hW_le hw_mem
  set u₁ := geodesic ι μ τ u w; set w₁ := geodesicDeriv ι μ τ u w
  have hu₁_mem := geodesic_mem_constraintManifold hμ hu.2 hw_tan τ
  have hu₁_ball := geodesic_mem_ball_of_lt_maxTravelTime hι_norm hμ zero_le_one (by norm_num) hu₀_R
    hu.1 hw_norm.le hτ.1.le hτ.2
  have hu₁_d0 : u₁ ∈ Metric.ball u₀ (delta0 μ) ∩ constraintManifold ι μ :=
    ⟨Metric.ball_subset_ball hδ₃_le_d0 hu₁_ball, hu₁_mem⟩
  have hσ_le_R : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖geodesic ι μ s u w‖ ≤ R := fun s hs ↦ by
    have hs_R := mem_ball_R_of_mem_ball_delta0 hu₀.1 (geodesic_mem_ball_of_lt_maxTravelTime
      hι_norm hμ zero_le_one (by norm_num) hu₀_R hu.1 hw_norm.le hs.1 (hs.2.trans_lt hτ.2))
      hδ₃_le_d0
    rw [Metric.mem_ball, dist_zero_right] at hs_R; exact hs_R.le
  have hιw_le : ‖ι w‖ ≤ 1 := (ι.le_opNorm w).trans (by rw [hw_norm, mul_one]; exact hι_norm)
  have hw₁_sub_w : ‖w₁ - w‖ ≤ R * maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃ / μ :=
    (norm_geodesicDeriv_sub_le hμ hτ.1.le hσ_le_R).trans (by
      calc (‖ι w‖ ^ 2 * R / μ) * τ
          ≤ (1 ^ 2 * R / μ) * τ := by gcongr; exact hτ.1.le
        _ ≤ (1 ^ 2 * R / μ) * maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃ := by gcongr; exact hτ.2.le
        _ = R * maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃ / μ := by ring)
  have hRtmax_le_two : R * maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃ / μ ≤ 2 :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (maxTravelTime_unit_le_two_mul_div R μ δ₃)
        (by linarith)) hμ.le).trans_eq (by field_simp [hμ.ne', (show R ≠ 0 by linarith)])
  have hw₁_norm_le : ‖w₁‖ ≤ 3 := (norm_add_le w (w₁ - w)).trans_eq' (by rw [add_sub_cancel])
    |>.trans (by linarith [hw_norm, hw₁_sub_w, hRtmax_le_two])
  let W1 := transportedSubspace ι μ u₀ u₁ W
  let _ : FiniteDimensional ℝ W1 :=
    Module.Finite.map W (radialParallelTransport ι μ u₀ u₁).toLinearMap
  let _ : W1.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W1
  let Pw₁ := W1.starProjection w₁
  have hPw₁_mem := Submodule.starProjection_apply_mem W1 w₁
  have hPw₁_norm_le := W1.norm_starProjection_apply_le w₁
  have hPw₁_inner : ∀ y ∈ W1, ⟪Pw₁, y⟫_ℝ = ⟪w₁, y⟫_ℝ := fun y hy ↦ by
    change ⟪W1.starProjection w₁, y⟫_ℝ = _
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hy]
  have hPw₁_sub_w₁ := norm_proj_geodesicDeriv_sub_le hι_inj hι_norm hR hμ hW_dim hW_le hu₀ hu_d0
    hu₁_d0 hw_mem hw_norm hPw₁_mem hPw₁_inner hPw₁_norm_le hw₁_norm_le hw₁_sub_w
  have harc₀ := norm_image_expInv_le_sqrt_mul_arccos hι_inj hι_norm hμ hδ₃_le_d0 hu₀.2
    ⟨hu_ball_δ₃, hu.2⟩
  have harc₁ := norm_image_expInv_le_sqrt_mul_arccos hι_inj hι_norm hμ hδ₃_le_d0 hu₀.2
    ⟨hu₁_ball, hu₁_mem⟩
  have hpart1 : (3 + Real.sqrt (n + 1 : ℝ)) * transportConst R μ *
      (‖ι (expInv ι μ u₀ u)‖ + ‖ι (expInv ι μ u₀ u₁)‖) ≤ β / (48 * K) := by
    set cHat := 96 * Real.sqrt μ * K * (3 + Real.sqrt (n + 1 : ℝ)) * transportConst R μ
    have hsn : 0 < 3 + Real.sqrt (n + 1 : ℝ) := by positivity
    have harc_le : Real.arccos (1 - δ₃ / Real.sqrt μ) ≤ β / cHat :=
      arccos_sub_div_sqrt_le_of_le_branch hμ (div_pos hβ_pos (by positivity)) harc₀.2 fun hlt ↦ by
        simp only [δ₃, delta3_def]; simp only [cHat] at hlt ⊢; simp only [hlt, ↓reduceIte]
        exact min_le_left _ _
    have hsum_v : ‖ι (expInv ι μ u₀ u)‖ + ‖ι (expInv ι μ u₀ u₁)‖ ≤ 2 * Real.sqrt μ * (β / cHat) :=
      by linarith [harc₀.1.trans (mul_le_mul_of_nonneg_left harc_le hsqrt.le),
        harc₁.1.trans (mul_le_mul_of_nonneg_left harc_le hsqrt.le)]
    exact (mul_le_mul_of_nonneg_left hsum_v (by positivity)).trans_eq (by
      simp only [cHat]; field_simp [hsqrt.ne', hK_pos.ne', hsn.ne', hC_pos.ne']; ring)
  have hpart2 :
      (1 + Real.sqrt (n + 1 : ℝ)) * (R * maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃ / μ) ≤
        β / (48 * K) := by
    have hsn : 0 < 1 + Real.sqrt (n + 1 : ℝ) := by positivity
    calc (1 + Real.sqrt (n + 1 : ℝ)) * (R * maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃ / μ)
        ≤ (1 + Real.sqrt (n + 1 : ℝ)) *
            (R * (β * μ / (12 * K * R * (1 + Real.sqrt (n + 1 : ℝ))) / 4) / μ) := by
          gcongr; exact (maxTravelTime_unit_le_div_four R μ δ₃).trans
            (div_le_div_of_nonneg_right (delta3_le_linear_term φ n R μ α β M K) (by norm_num))
      _ = β / (48 * K) := by
          field_simp [hμ.ne', hK_pos.ne', (show R ≠ 0 by linarith), hsn.ne']; ring
  have hPw₁_dist : ‖Pw₁ - w₁‖ ≤ β / (24 * K) := by
    have hsum_eq : β / (48 * K) + β / (48 * K) = β / (24 * K) := by field_simp [hK_pos.ne']; ring
    linarith [hPw₁_sub_w₁, hpart1, hpart2, hsum_eq]
  have hD2_u₁ := (hK u₁ ⟨mem_ball_R_of_mem_ball_delta0 hu₀.1 hu₁_ball hδ₃_le_d0, hu₁_mem⟩).1
  have hD2_diff : |covariantHessian ι φ u₁ w₁ w₁ - covariantHessian ι φ u₁ Pw₁ Pw₁| ≤ β / 4 := by
    have hsum6 : ‖w₁ + Pw₁‖ ≤ 6 :=
      (norm_add_le _ _).trans (by linarith [hPw₁_norm_le.trans hw₁_norm_le])
    calc |covariantHessian ι φ u₁ w₁ w₁ - covariantHessian ι φ u₁ Pw₁ Pw₁|
        ≤ K * ‖w₁ - Pw₁‖ * ‖w₁ + Pw₁‖ := abs_covariantHessian_sub_le hφ hD2_u₁
      _ ≤ K * (β / (24 * K)) * 6 := by rw [norm_sub_rev]; gcongr
      _ = β / 4 := by field_simp [hK_pos.ne']; ring
  have hPw₁_lb : 1 - β / 16 ≤ ‖Pw₁‖ := by
    have h1 := (norm_sub_le Pw₁ (Pw₁ - w₁)).trans_eq' (by rw [sub_sub_cancel])
    have h2 := (norm_sub_le w₁ (w₁ - w)).trans_eq' (by rw [sub_sub_cancel, hw_norm])
    have h3 : R * maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃ / μ ≤ β / (48 * K) :=
      (le_mul_of_one_le_left
        (div_nonneg (mul_nonneg (by linarith)
          (maxTravelTime_unit_pos (by linarith) hμ hδ₃_pos).le) hμ.le)
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans hpart2
    have h4 : β / (48 * K) + β / (24 * K) ≤ β / 16 :=
      (show β / (48 * K) + β / (24 * K) = β / (16 * K) by field_simp [hK_pos.ne']; ring) ▸
        div_le_div_of_nonneg_left hβ_pos.le (by positivity) (by linarith)
    linarith
  have hPw₁_ne : Pw₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hPw₁_lb; linarith [hβ.2]
  have hD2_Pw₁ := neg_def_transportedSubspace_ball hι_inj hι_norm hR hμ hα hβ_pos hM hK_pos hφ
    hHol hK hu₀ hW_le hW_neg u₁ ⟨Metric.ball_subset_ball hδ₃_le_d2 hu₁_ball, hu₁_mem⟩ Pw₁
    hPw₁_mem hPw₁_ne
  have hsq_lb := pow_le_pow_left₀ (by linarith [hβ.2] : 0 ≤ 1 - β / 16) hPw₁_lb 2
  nlinarith [hβ_pos, hβ.2, sq_nonneg β, (le_abs_self _).trans hD2_diff]

/-- Second-order Taylor upper bound along geodesics in $T_u W$ for arbitrary nonzero tangent
vectors $v \in T_u W$ with $0 < \|v\| < t_{\max}(R, \mu, \delta_3)$:
$\phi(\exp_u v) < \phi(u) + \phi'(u)[v] - \frac{\beta}{12}\|v\|^2$. -/
theorem covariantHessian_taylor_bound {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    (hι_norm : ‖ι‖ ≤ 1) {n : ℕ} {R μ α β M K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hM : 0 < M) (hK_ge : 1 ≤ K)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hHol : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hK : ∀ u ∈ Metric.ball 0 R ∩ constraintManifold ι μ,
      ‖covariantHessian ι φ u‖ ≤ K ∧ ‖fderiv ℝ φ u‖ ≤ K)
    {u₀ : E} (hu₀ : u₀ ∈ Metric.ball 0 (R - 1) ∩ constraintManifold ι μ)
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (hW_dim : Module.finrank ℝ W = n + 1)
    (hW_le : W ≤ tangentSubspace ι u₀)
    (hW_neg : ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u₀ w w < -β * ‖w‖ ^ 2)
    {u : E} (hu : u ∈ Metric.ball u₀ (delta3 φ n R μ α β M K / 2) ∩ constraintManifold ι μ)
    {v : E} (hv_mem : v ∈ transportedSubspace ι μ u₀ u W)
    (hv_pos : 0 < ‖v‖)
    (hv_lt : ‖v‖ <
      maxTravelTime 1 1 1 R μ (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)) :
    φ (expMap ι μ u v) < φ u + fderiv ℝ φ u v - (β / 12) * ‖v‖ ^ 2 := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
  have hδ₃_pos : 0 < delta3 φ n R μ α β M K := delta3_pos φ n hR hμ hβ.1 hM hK_pos
  have hne_u := ne_neg_of_mem_ball_delta0 hι_norm hμ hu₀.2 ⟨Metric.ball_subset_ball
    ((half_le_self hδ₃_pos.le).trans ((delta3_le_delta2 φ n R μ α β M K).trans
      (delta2_le_delta0 φ R μ α β M K))) hu.1, hu.2⟩
  set t := ‖v‖; set w := t⁻¹ • v
  have hw_mem : w ∈ transportedSubspace ι μ u₀ u W := Submodule.smul_mem _ _ hv_mem
  have hw_tan := transportedSubspace_le_tangentSubspace hι_inj hμ hu₀.2 hu.2 hne_u hW_le hw_mem
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have htw : t • w = v := by simp only [w, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  obtain ⟨τ, hτ_mem, htaylor⟩ := taylor_lagrange_expMap hμ hφ hu.2 hw_tan hv_pos
  rw [htw, show t * fderiv ℝ φ u w = fderiv ℝ φ u v by rw [← smul_eq_mul, ← map_smul, htw]]
    at htaylor
  have hD2 := covariantHessian_geodesicDeriv_lt hι_inj hι_norm hR hμ hα hβ hM hK_ge hφ hHol hK
    hu₀ hW_dim hW_le hW_neg hu hw_mem hw_norm ⟨hτ_mem.1, hτ_mem.2.trans hv_lt⟩
  linarith [mul_lt_mul_of_pos_left hD2 (show 0 < t ^ 2 / 2 by positivity)]

/-- Orthogonal projection $P_u \nabla\phi(u)$ onto the transported subspace $T_u W$. -/
noncomputable def transportedGradProj (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ) (u₀ : E)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (u : E) : E :=
  let _ : FiniteDimensional ℝ (transportedSubspace ι μ u₀ u W) :=
    Module.Finite.map W (radialParallelTransport ι μ u₀ u).toLinearMap
  let _ : (transportedSubspace ι μ u₀ u W).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  (transportedSubspace ι μ u₀ u W).starProjection (constrainedGrad ι φ u)

/-- Definitional equality expanding `ConstrainedVariational.transportedGradProj`. -/
theorem transportedGradProj_def (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ) (u₀ : E)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (u : E) :
    transportedGradProj ι μ φ u₀ W u =
      let _ : FiniteDimensional ℝ (transportedSubspace ι μ u₀ u W) :=
        Module.Finite.map W (radialParallelTransport ι μ u₀ u).toLinearMap
      let _ : (transportedSubspace ι μ u₀ u W).HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace _
      (transportedSubspace ι μ u₀ u W).starProjection (constrainedGrad ι φ u) := rfl

private lemma transportedGradProj_mem (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ) (u₀ : E)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (u : E) :
    transportedGradProj ι μ φ u₀ W u ∈ transportedSubspace ι μ u₀ u W := by
  let _ : FiniteDimensional ℝ (transportedSubspace ι μ u₀ u W) :=
    Module.Finite.map W (radialParallelTransport ι μ u₀ u).toLinearMap
  let _ : (transportedSubspace ι μ u₀ u W).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  exact Submodule.starProjection_apply_mem _ _

/-- Projected negative unit gradient $\hat{w}(u)$ on the transported subspace $T_u W$:
$-P_u \nabla\phi(u) / \|P_u \nabla\phi(u)\|$ when $P_u \nabla\phi(u) \neq 0$, and $0$ otherwise. -/
noncomputable def projectedNegUnitGrad (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ) (u₀ : E)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (u : E) : E :=
  @ite E (transportedGradProj ι μ φ u₀ W u = 0) (Classical.propDecidable _) 0
    (-(‖transportedGradProj ι μ φ u₀ W u‖⁻¹ • transportedGradProj ι μ φ u₀ W u))

/-- Definitional equality expanding `ConstrainedVariational.projectedNegUnitGrad`. -/
theorem projectedNegUnitGrad_def (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ) (u₀ : E)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (u : E) :
    projectedNegUnitGrad ι μ φ u₀ W u =
      @ite E (transportedGradProj ι μ φ u₀ W u = 0) (Classical.propDecidable _) 0
        (-(‖transportedGradProj ι μ φ u₀ W u‖⁻¹ • transportedGradProj ι μ φ u₀ W u)) := rfl

/-- `ConstrainedVariational.projectedNegUnitGrad` always belongs to
`transportedSubspace ι μ u₀ u W`. -/
theorem projectedNegUnitGrad_mem_transportedSubspace (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ) (u₀ : E)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (u : E) :
    projectedNegUnitGrad ι μ φ u₀ W u ∈ transportedSubspace ι μ u₀ u W := by
  rw [projectedNegUnitGrad_def]; split_ifs
  exacts [Submodule.zero_mem _, Submodule.neg_mem _
    (Submodule.smul_mem _ _ (transportedGradProj_mem ι μ φ u₀ W u))]

/-- Whenever `projectedNegUnitGrad ι μ φ u₀ W u ≠ 0`, it has unit norm. -/
theorem norm_projectedNegUnitGrad_of_ne_zero {ι : E →L[ℝ] H} {μ : ℝ} {φ : E → ℝ} {u₀ : E}
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] {u : E}
    (h : projectedNegUnitGrad ι μ φ u₀ W u ≠ 0) : ‖projectedNegUnitGrad ι μ φ u₀ W u‖ = 1 := by
  rw [projectedNegUnitGrad_def] at h ⊢; split_ifs with hg
  · exact absurd (by simp [hg]) h
  · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hg)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

private lemma projectedNegUnitGrad_eq_zero_iff_gradProj (ι : E →L[ℝ] H) (μ : ℝ) (φ : E → ℝ)
    (u₀ : E) (W : Submodule ℝ E) [FiniteDimensional ℝ W] (u : E) :
    projectedNegUnitGrad ι μ φ u₀ W u = 0 ↔ transportedGradProj ι μ φ u₀ W u = 0 := by
  set g := transportedGradProj ι μ φ u₀ W u
  rw [projectedNegUnitGrad_def]; split_ifs with hg
  · exact ⟨fun _ ↦ hg, fun _ ↦ rfl⟩
  · refine ⟨fun heq ↦ ?_, fun hg0 ↦ absurd hg0 hg⟩
    have hpos := norm_pos_iff.mpr hg
    have hnorm : ‖-(‖g‖⁻¹ • g)‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    rw [heq, norm_zero] at hnorm; norm_num at hnorm

/-- `ConstrainedVariational.projectedNegUnitGrad` vanishes iff `fderiv ℝ φ u` vanishes on
`transportedSubspace ι μ u₀ u W` (when $u_0, u \in S_\mu$, $u \neq -u_0$,
$W \le T_{u_0} S_\mu$). -/
theorem projectedNegUnitGrad_eq_zero_iff {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι)
    {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ} {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀)
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (hW_le : W ≤ tangentSubspace ι u₀) :
    projectedNegUnitGrad ι μ φ u₀ W u = 0 ↔
      ∀ w ∈ transportedSubspace ι μ u₀ u W, fderiv ℝ φ u w = 0 := by
  let _ : FiniteDimensional ℝ (transportedSubspace ι μ u₀ u W) :=
    Module.Finite.map W (radialParallelTransport ι μ u₀ u).toLinearMap
  let _ : (transportedSubspace ι μ u₀ u W).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [projectedNegUnitGrad_eq_zero_iff_gradProj]
  change (transportedSubspace ι μ u₀ u W).starProjection (constrainedGrad ι φ u) = 0 ↔ _
  rw [Submodule.starProjection_apply_eq_zero_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [← inner_constrainedGrad_eq_fderiv ι φ
      (transportedSubspace_le_tangentSubspace hι_inj hμ hu₀ hu hne hW_le hw), real_inner_comm]
    exact h w hw
  · rw [real_inner_comm, inner_constrainedGrad_eq_fderiv ι φ
      (transportedSubspace_le_tangentSubspace hι_inj hμ hu₀ hu hne hW_le hw)]; exact h w hw

private lemma fderiv_projectedNegUnitGrad_eq_neg_norm {ι : E →L[ℝ] H}
    (hι_inj : Function.Injective ι) {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ} {u₀ u : E}
    (hu₀ : u₀ ∈ constraintManifold ι μ) (hu : u ∈ constraintManifold ι μ) (hne : u ≠ -u₀)
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (hW_le : W ≤ tangentSubspace ι u₀)
    (hw_ne : projectedNegUnitGrad ι μ φ u₀ W u ≠ 0) :
    fderiv ℝ φ u (projectedNegUnitGrad ι μ φ u₀ W u) = -‖transportedGradProj ι μ φ u₀ W u‖ := by
  set g := transportedGradProj ι μ φ u₀ W u
  have hg_ne : g ≠ 0 := mt (projectedNegUnitGrad_eq_zero_iff_gradProj ι μ φ u₀ W u).mpr hw_ne
  have hwHat_eq : projectedNegUnitGrad ι μ φ u₀ W u = -(‖g‖⁻¹ • g) := by
    rw [projectedNegUnitGrad_def]; simp [g, hg_ne]
  rw [← inner_constrainedGrad_eq_fderiv ι φ (transportedSubspace_le_tangentSubspace hι_inj hμ
    hu₀ hu hne hW_le (projectedNegUnitGrad_mem_transportedSubspace ι μ φ u₀ W u)),
    hwHat_eq, inner_neg_right, inner_smul_right]
  let _ : FiniteDimensional ℝ (transportedSubspace ι μ u₀ u W) :=
    Module.Finite.map W (radialParallelTransport ι μ u₀ u).toLinearMap
  let _ : (transportedSubspace ι μ u₀ u W).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hg_eq : g = (transportedSubspace ι μ u₀ u W).starProjection (constrainedGrad ι φ u) := rfl
  have hproj_inner : ⟪constrainedGrad ι φ u, g⟫_ℝ = ‖g‖ ^ 2 := calc
    ⟪constrainedGrad ι φ u, g⟫_ℝ
        = ⟪constrainedGrad ι φ u, (transportedSubspace ι μ u₀ u W).starProjection g⟫_ℝ := by
          rw [Submodule.starProjection_eq_self_iff.mpr (transportedGradProj_mem ι μ φ u₀ W u)]
    _ = ‖g‖ ^ 2 := by
        rw [← Submodule.inner_starProjection_left_eq_right, ← hg_eq, real_inner_self_eq_norm_sq]
  rw [hproj_inner, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hg_ne)]

/-- Local second-order quadratic descent along $F_1$-geodesics in $T_u W$ for
$u \in B(u_0, \delta_3 / 2) \cap S_\mu$, covering both $\hat{w}(u) \neq 0$ and $\hat{w}(u) = 0$
(including uniform descent on a closed ball $\overline{B}(u, \delta_u) \cap S_\mu$ for
$t \in [t_0, t_{\max})$). -/
theorem secondOrderDescent {ι : E →L[ℝ] H} (hι_inj : Function.Injective ι) (hι_norm : ‖ι‖ ≤ 1)
    {n : ℕ} {R μ α β M K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hM : 0 < M) (hK_ge : 1 ≤ K)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hHol : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hK : ∀ u ∈ Metric.ball 0 R ∩ constraintManifold ι μ,
      ‖covariantHessian ι φ u‖ ≤ K ∧ ‖fderiv ℝ φ u‖ ≤ K)
    {u₀ : E} (hu₀ : u₀ ∈ Metric.ball 0 (R - 1) ∩ constraintManifold ι μ)
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (hW_dim : Module.finrank ℝ W = n + 1)
    (hW_le : W ≤ tangentSubspace ι u₀)
    (hW_neg : ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u₀ w w < -β * ‖w‖ ^ 2)
    {u : E} (hu : u ∈ Metric.ball u₀ (delta3 φ n R μ α β M K / 2) ∩ constraintManifold ι μ) :
    (projectedNegUnitGrad ι μ φ u₀ W u ≠ 0 →
      ∀ t ∈ Set.Ioo 0
        (maxTravelTime 1 1 1 R μ (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)),
        φ (expMap ι μ u (t • projectedNegUnitGrad ι μ φ u₀ W u)) < φ u - (β / 12) * t ^ 2) ∧
    (projectedNegUnitGrad ι μ φ u₀ W u = 0 →
      (∀ w ∈ transportedSubspace ι μ u₀ u W, ‖w‖ = 1 →
        ∀ t ∈ Set.Ioo 0
          (maxTravelTime 1 1 1 R μ (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)),
          φ (expMap ι μ u (t • w)) < φ u - (β / 12) * t ^ 2) ∧
      (∀ t₀ ∈ Set.Ioo 0
          (maxTravelTime 1 1 1 R μ (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)),
        ∃ δ_u > 0, δ_u < delta3 φ n R μ α β M K / 2 - ‖u - u₀‖ ∧
          ∀ z ∈ Metric.closedBall u δ_u ∩ constraintManifold ι μ,
            ∀ w ∈ transportedSubspace ι μ u₀ z W, ‖w‖ = 1 →
              ∀ t ∈ Set.Ico t₀
                (maxTravelTime 1 1 1 R μ (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)),
                φ (expMap ι μ z (t • w)) < φ z - (β / 24) * t ^ 2)) := by
  have hβ_pos := hβ.1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
  set δ₃ := delta3 φ n R μ α β M K
  have hδ₃_pos : 0 < δ₃ := delta3_pos φ n hR hμ hβ_pos hM hK_pos
  have hδ₃_le_d0 : δ₃ ≤ delta0 μ :=
    (delta3_le_delta2 φ n R μ α β M K).trans (delta2_le_delta0 φ R μ α β M K)
  have hne_u := ne_neg_of_mem_ball_delta0 hι_norm hμ hu₀.2
    ⟨Metric.ball_subset_ball (by linarith) hu.1, hu.2⟩
  refine ⟨?_, ?_⟩
  · intro hw_ne t ht
    set wHat := projectedNegUnitGrad ι μ φ u₀ W u
    have htw_norm : ‖t • wHat‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, norm_projectedNegUnitGrad_of_ne_zero hw_ne,
        mul_one]
    have htaylor := covariantHessian_taylor_bound hι_inj hι_norm hR hμ hα hβ hM hK_ge hφ hHol hK
      hu₀ hW_dim hW_le hW_neg hu
      (Submodule.smul_mem _ _ (projectedNegUnitGrad_mem_transportedSubspace ι μ φ u₀ W u))
      (by rw [htw_norm]; exact ht.1) (by rw [htw_norm]; exact ht.2)
    rw [htw_norm] at htaylor
    have hinner := fderiv_projectedNegUnitGrad_eq_neg_norm hι_inj hμ hu₀.2 hu.2 hne_u hW_le hw_ne
    have hlin_neg : fderiv ℝ φ u (t • wHat) ≤ 0 := by
      rw [map_smul, smul_eq_mul, hinner, mul_neg]
      exact neg_nonpos.mpr (mul_nonneg ht.1.le (norm_nonneg _))
    linarith
  · intro hw_eq0
    have hderiv0 := (projectedNegUnitGrad_eq_zero_iff hι_inj hμ hu₀.2 hu.2 hne_u hW_le).mp hw_eq0
    refine ⟨fun w hw_mem hw_norm t ht ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
    · have htw_norm : ‖t • w‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hw_norm, mul_one]
      have htaylor := covariantHessian_taylor_bound hι_inj hι_norm hR hμ hα hβ hM hK_ge hφ hHol hK
        hu₀ hW_dim hW_le hW_neg hu (Submodule.smul_mem _ _ hw_mem)
        (by rw [htw_norm]; exact ht.1) (by rw [htw_norm]; exact ht.2)
      rwa [htw_norm, hderiv0 (t • w) (Submodule.smul_mem _ _ hw_mem), add_zero] at htaylor
    · have ht₀_pos := ht₀.1
      have hu_lt : ‖u - u₀‖ < δ₃ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu.1
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp
        (((hφ.fderiv_right (m := 1) (by norm_num)).continuous).continuousAt :
          ContinuousAt (fderiv ℝ φ) u) (β * t₀ / 48) (by positivity)
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousWithinAt_iff.mp
        (continuousOn_radialParallelTransport hι_inj hμ hu₀.2 u ⟨hu.2, hne_u⟩)
        (β * t₀ / (48 * K)) (by positivity)
      let δ_u := min ((δ₃ / 2 - ‖u - u₀‖) / 2) (min (r₁ / 2) (r₂ / 2))
      have hδu_lt : δ_u < δ₃ / 2 - ‖u - u₀‖ :=
        (min_le_left _ _).trans_lt (by linarith [sub_pos.mpr hu_lt])
      refine ⟨δ_u, lt_min (by linarith) (lt_min (by linarith) (by linarith)), hδu_lt,
        fun z ⟨hz_ball, hz_mem⟩ w hw_mem hw_norm t ht ↦ ?_⟩
      have hz_dist : ‖z - u‖ ≤ δ_u := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_ball
      have hz_ball_u₀ : z ∈ Metric.ball u₀ (δ₃ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [(norm_add_le (z - u) (u - u₀)).trans_eq' (by rw [sub_add_sub_cancel])]
      have hne_z := ne_neg_of_mem_ball_delta0 hι_norm hμ hu₀.2
        ⟨Metric.ball_subset_ball (by linarith) hz_ball_u₀, hz_mem⟩
      have hf'u_le := (hK u ⟨mem_ball_R_of_mem_ball_delta0 hu₀.1
        (Metric.ball_subset_ball (by linarith) hu.1) hδ₃_le_d0, hu.2⟩).2
      have hf'_diff : ‖fderiv ℝ φ z - fderiv ℝ φ u‖ < β * t₀ / 48 := by
        simpa [dist_eq_norm] using hr₁ (by
          rw [dist_eq_norm]; exact hz_dist.trans_lt
            (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)))
      have hT_diff : ‖radialParallelTransport ι μ u₀ z - radialParallelTransport ι μ u₀ u‖ <
          β * t₀ / (48 * K) := by
        simpa [dist_eq_norm] using hr₂ ⟨hz_mem, hne_z⟩ (by
          rw [dist_eq_norm]; exact hz_dist.trans_lt
            (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)))
      obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := (mem_transportedSubspace_iff ι μ u₀ z W w).mp hw_mem
      have hw₀_norm : ‖w₀‖ = 1 := by
        rw [← norm_radialParallelTransport hμ hu₀.2 z (hW_le hw₀_mem), hw₀_eq, hw_norm]
      have hlin_bound : |fderiv ℝ φ z w| ≤ β * t₀ / 24 := by
        rw [show fderiv ℝ φ z w = (fderiv ℝ φ z - fderiv ℝ φ u) w + fderiv ℝ φ u
            ((radialParallelTransport ι μ u₀ z - radialParallelTransport ι μ u₀ u) w₀) by
          simp only [sub_apply, map_sub, hw₀_eq, hderiv0 _
            ((mem_transportedSubspace_iff ι μ u₀ u W _).mpr ⟨w₀, hw₀_mem, rfl⟩), sub_zero]; ring]
        have h1 : |(fderiv ℝ φ z - fderiv ℝ φ u) w| ≤ β * t₀ / 48 := by
          rw [← Real.norm_eq_abs]; exact (ContinuousLinearMap.le_opNorm _ _).trans
            (by rw [hw_norm, mul_one]; exact hf'_diff.le)
        have h2 : |fderiv ℝ φ u ((radialParallelTransport ι μ u₀ z -
              radialParallelTransport ι μ u₀ u) w₀)| ≤ β * t₀ / 48 := by
          rw [← Real.norm_eq_abs]; exact ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans
            (by rw [hw₀_norm, mul_one]; exact (mul_le_mul hf'u_le hT_diff.le (norm_nonneg _)
              hK_pos.le).trans_eq (by field_simp [hK_pos.ne']))
        exact (abs_add_le _ _).trans (by linarith)
      have ht_pos := lt_of_lt_of_le ht₀.1 ht.1
      have htw_norm : ‖t • w‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hw_norm, mul_one]
      have htaylor := covariantHessian_taylor_bound hι_inj hι_norm hR hμ hα hβ hM hK_ge hφ hHol hK
        hu₀ hW_dim hW_le hW_neg ⟨hz_ball_u₀, hz_mem⟩ (Submodule.smul_mem _ _ hw_mem)
        (by rw [htw_norm]; exact ht_pos) (by rw [htw_norm]; exact ht.2)
      rw [htw_norm, map_smul, smul_eq_mul] at htaylor
      have hlin_t : t * fderiv ℝ φ z w ≤ (β / 24) * t ^ 2 := by
        have hle2 : β * t₀ / 24 ≤ β * t / 24 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 hβ.1.le) (by norm_num)
        exact (mul_le_mul_of_nonneg_left (((le_abs_self _).trans hlin_bound).trans hle2)
          ht_pos.le).trans_eq (by ring)
      linarith
end ParallelTransportCore

/-! ### Asymptotic polynomial lower bound on $\delta_3$ -/

section AsymptoticDelta3
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
private lemma one_sub_cos_ge_sq_div_pi_sq {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    2 / Real.pi ^ 2 * x ^ 2 ≤ 1 - Real.cos x := by
  linarith [Real.cos_le_one_sub_mul_cos_sq (x := x) (by rwa [abs_of_nonneg hx0])]

/-- Uniform asymptotic polynomial lower bound on `ConstrainedVariational.delta3`: for
$\alpha \in (0, 1 / 2]$, there exist $\gamma > 0$ and $\beta_0 \in (0, 1)$ such that
$\gamma \beta^{1 / \alpha} \le \delta_3(\phi, n, R, \mu, \alpha, \beta, M, K)$ for every
$\beta \in (0, \beta_0)$. -/
theorem exists_gamma_mul_rpow_le_delta3 (φ : E → ℝ) (n : ℕ) {R μ α M K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 (1 / 2)) (hM : 0 < M) (hK : 1 ≤ K) :
    ∃ γ > 0, ∃ β₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ β ∈ Set.Ioo (0 : ℝ) β₀,
      γ * β ^ (1 / α) ≤ delta3 φ n R μ α β M K := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hsqrt := Real.sqrt_pos.mpr hμ; have hC_pos := transportConst_pos hR hμ
  have hH_pos : 0 < holderHessConst φ 1 μ R α M M :=
    holderHessConst_pos φ hμ (by linarith) hM.le hM
  have hinv_ge_two : (2 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα.1]; linarith [hα.2]
  set cHat := 96 * Real.sqrt μ * K * (3 + Real.sqrt (n + 1 : ℝ)) * transportConst R μ
  set c2 := 8 * Real.sqrt μ * K * transportConst R μ
  have hsn := Real.sqrt_nonneg (n + 1 : ℝ)
  have hcHat_pos : 0 < cHat := by positivity
  have hc2_pos : 0 < c2 := by positivity
  let a₁ := Real.sqrt μ * (2 / Real.pi ^ 2) / cHat ^ 2
  let a₂ := μ / (12 * K * R * (1 + Real.sqrt (n + 1 : ℝ)))
  let a₃ := Real.sqrt μ * (2 / Real.pi ^ 2) / c2 ^ 2
  let a₄ := (1 / (4 * holderHessConst φ 1 μ R α M M)) ^ (1 / α)
  let γ := min a₁ (min a₂ (min a₃ (min a₄ (min (delta0 μ) 1))))
  let β₀ := min (1 / 2) (min (cHat * Real.pi / 2) (c2 * Real.pi / 2))
  have ha₄ : 0 < a₄ := Real.rpow_pos_of_pos (div_pos zero_lt_one (by positivity)) _
  refine ⟨γ, lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min ha₄ (lt_min (delta0_pos hμ) zero_lt_one)))), β₀,
    ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num)⟩, fun β ⟨hβ_pos, hβ_lt⟩ ↦ ?_⟩
  have hβ_le1 : β ≤ 1 := (hβ_lt.trans ((min_le_left _ _).trans_lt (by norm_num))).le
  have hrpow_le_sq : β ^ (1 / α) ≤ β ^ 2 := (Real.rpow_natCast β 2).symm ▸
    Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_le1 (by exact_mod_cast hinv_ge_two)
  have hrpow_le_self : β ^ (1 / α) ≤ β := hrpow_le_sq.trans (by nlinarith)
  have hrpow_le_one : β ^ (1 / α) ≤ 1 := hrpow_le_self.trans hβ_le1
  have hrpow_nn := Real.rpow_nonneg hβ_pos.le (1 / α)
  have hβ_cHat_lt : β / cHat < Real.pi := (div_lt_iff₀ hcHat_pos).mpr
    (by linarith [hβ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      mul_pos hcHat_pos Real.pi_pos])
  have hβ_c2_lt : β / c2 < Real.pi := (div_lt_iff₀ hc2_pos).mpr
    (by linarith [hβ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      mul_pos hc2_pos Real.pi_pos])
  have hγ_r1 := min_le_right a₁ (min a₂ (min a₃ (min a₄ (min (delta0 μ) 1))))
  have hγ_r2 := hγ_r1.trans (min_le_right _ _); have hγ_r3 := hγ_r2.trans (min_le_right _ _)
  have hcos_cHat : γ * β ^ (1 / α) ≤ Real.sqrt μ * (1 - Real.cos (β / cHat)) :=
    (mul_le_mul (min_le_left _ _) hrpow_le_sq hrpow_nn (by positivity)).trans (by
      rw [show a₁ * β ^ 2 = Real.sqrt μ * (2 / Real.pi ^ 2 * (β / cHat) ^ 2) by
        simp only [a₁]; field_simp [hcHat_pos.ne', Real.pi_pos.ne']]
      exact mul_le_mul_of_nonneg_left (one_sub_cos_ge_sq_div_pi_sq
        (div_nonneg hβ_pos.le hcHat_pos.le) hβ_cHat_lt.le) hsqrt.le)
  have hlin : γ * β ^ (1 / α) ≤ β * μ / (12 * K * R * (1 + Real.sqrt (n + 1 : ℝ))) :=
    (mul_le_mul (hγ_r1.trans (min_le_left _ _)) hrpow_le_self hrpow_nn
      (by positivity)).trans_eq (by simp only [a₂]; ring)
  have hcos_c2 : γ * β ^ (1 / α) ≤ Real.sqrt μ * (1 - Real.cos (β / c2)) :=
    (mul_le_mul (hγ_r2.trans (min_le_left _ _)) hrpow_le_sq hrpow_nn (by positivity)).trans (by
      rw [show a₃ * β ^ 2 = Real.sqrt μ * (2 / Real.pi ^ 2 * (β / c2) ^ 2) by
        simp only [a₃]; field_simp [hc2_pos.ne', Real.pi_pos.ne']]
      exact mul_le_mul_of_nonneg_left (one_sub_cos_ge_sq_div_pi_sq
        (div_nonneg hβ_pos.le hc2_pos.le) hβ_c2_lt.le) hsqrt.le)
  have hd1 : γ * β ^ (1 / α) ≤ covariantHessianRadius φ 1 μ R α M M (β / 4) 1 := by
    rw [covariantHessianRadius_quarter_eq]
    refine le_min ((mul_le_mul (hγ_r3.trans ((min_le_right _ _).trans (min_le_right _ _)))
      hrpow_le_one hrpow_nn zero_le_one).trans_eq (one_mul 1)) ?_
    exact (mul_le_mul_of_nonneg_right (hγ_r3.trans (min_le_left _ _)) hrpow_nn).trans_eq (by
      simp only [a₄]; rw [← Real.mul_rpow (by positivity) hβ_pos.le]; ring_nf)
  have hd0 : γ * β ^ (1 / α) ≤ delta0 μ :=
    (mul_le_mul (hγ_r3.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hrpow_le_one hrpow_nn (delta0_pos hμ).le).trans_eq (mul_one _)
  have hd2 : γ * β ^ (1 / α) ≤ delta2 φ R μ α β M K := by
    rw [delta2_def]; simp only [c2] at hβ_c2_lt hcos_c2; simp only [hβ_c2_lt, ↓reduceIte]
    exact le_min hcos_c2 (le_min hd1 hd0)
  rw [delta3_def]; simp only [cHat] at hβ_cHat_lt hcos_cHat; simp only [hβ_cHat_lt, ↓reduceIte]
  exact le_min hcos_cHat (le_min hlin hd2)
end AsymptoticDelta3
end ConstrainedVariational
