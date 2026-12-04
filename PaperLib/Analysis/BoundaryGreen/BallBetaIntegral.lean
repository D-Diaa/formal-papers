module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric
public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Topology.MetricSpace.Holder

import TauCeti.Analysis.Calculus.Gradient

/-!
# Unit-Ball Euler Beta Integrals, Torsion Function, and Radial Power Barriers

This module develops explicit radial integration and barrier calculus on the Euclidean unit ball
`B_1(0) ⊂ ℝ^N` (`EuclideanSpace ℝ (Fin N)`):

1. **Unit-ball radial Euler Beta integrals**: the sharp integrability criterion (`α > -1`) and
   exact Beta-function formula for `∫_{B_1(0)} (1 - ‖x‖ ^ 2) ^ α dx`, together with evaluation of
   `B(1 / 2, 2) = 4 / 3` and antitone monotonicity of `ProbabilityTheory.beta` in either argument.
2. **Unit-ball and radius-`R` torsion functions**: `TauCeti.PDE.ballTorsion` and
   `TauCeti.PDE.ballTorsionRadius`, their smoothness, positivity, boundary vanishing, exact
   pointwise PDE `-Δ w = 1`, weighted unit-ball singular integrals, and scale-explicit integral
   ratios.
3. **Radial power barrier profiles**: `TauCeti.PDE.ballPowerProfile`
   (`x ↦ κ * (1 - ‖x‖ ^ 2) ^ γ`), orthogonal invariance, interior `C^∞` smoothness, global
   continuity and sharp `γ`-Hölder regularity on `closedBall 0 1` for `γ ∈ (0, 1)`, two-sided
   comparison with `(Metric.boundaryDist (ball 0 1) x) ^ γ`, the exact pointwise Laplacian
   decomposition on `ball 0 1`, its specialization at `γ = 2 / 3`, and boundedness of `|Δ v|` on
   compact interior balls `closedBall 0 r` (`0 ≤ r < 1`).

## Main declarations

* `TauCeti.PDE.integrableOn_unitBall_one_sub_norm_sq_rpow_iff`,
  `TauCeti.PDE.integrableOn_unitBall_one_sub_norm_sq_rpow`,
  `TauCeti.PDE.not_integrableOn_unitBall_inv_one_sub_norm_sq`,
  `TauCeti.PDE.setIntegral_unitBall_one_sub_norm_sq_rpow`:
  sharp integrability threshold and exact Euler Beta integral of `(1 - ‖x‖ ^ 2) ^ α` on `B_1(0)`.
* `TauCeti.PDE.beta_one_half_two`, `TauCeti.PDE.beta_anti_right`, `TauCeti.PDE.beta_anti_left`,
  `TauCeti.PDE.four_div_three_le_beta_one_half_two_sub_two_mul`:
  `B(1 / 2, 2) = 4 / 3`, monotonicity of the Beta function, and uniform `4 / 3` lower bound on
  `[0, 2 / 3]`.
* `TauCeti.PDE.ballTorsion`, `TauCeti.PDE.ballTorsionRadius`,
  `TauCeti.PDE.neg_laplacian_ballTorsion`, `TauCeti.PDE.neg_laplacian_ballTorsionRadius`,
  `TauCeti.PDE.integrableOn_unitBall_ballTorsion_div_sq_iff`,
  `TauCeti.PDE.setIntegral_unitBall_ballTorsion_div_sq`,
  `TauCeti.PDE.setIntegral_unitBall_mul_rpow_div_ballTorsion_div_sq`:
  Euclidean ball torsion function, `-Δ w = 1`, and weighted Beta integral identities.
* `TauCeti.PDE.ballPowerProfile`, `TauCeti.PDE.contDiffOn_ballPowerProfile`,
  `TauCeti.PDE.continuousOn_ballPowerProfile`, `TauCeti.PDE.holderOnWith_ballPowerProfile`,
  `TauCeti.PDE.ballPowerProfile_bounds_boundaryDist`,
  `TauCeti.PDE.neg_laplacian_ballPowerProfile`,
  `TauCeti.PDE.neg_laplacian_ballPowerProfile_two_thirds`,
  `TauCeti.PDE.le_neg_laplacian_ballPowerProfile_two_thirds`,
  `TauCeti.PDE.abs_laplacian_ballPowerProfile_le_of_mem_closedBall`,
  `TauCeti.PDE.bddAbove_abs_laplacian_ballPowerProfile_closedBall`,
  `TauCeti.PDE.exists_abs_laplacian_ballPowerProfile_le_closedBall`:
  radial boundary-power barrier profile, global `C^{0, γ}` regularity, boundary-distance bounds,
  pointwise Laplacian formula, `γ = 2 / 3` barrier estimate, and interior Laplacian bounds.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module ProbabilityTheory Real Set
  Topology
open scoped Gradient NNReal

/-! ### 1. Unit-ball radial Euler Beta integrals -/

section BetaIntegral

private lemma nontrivial_euclideanSpace_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma image_sq_Ioo_zero_one : (fun r : ℝ ↦ r ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    exact ⟨sq_pos_of_pos hr0, pow_lt_one₀ hr0.le hr1 two_ne_zero⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨√t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩
    nlinarith [Real.sq_sqrt ht0.le, Real.sqrt_nonneg t]

private lemma injOn_sq_Ioo_zero_one : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo 0 1) :=
  fun _ hr₁ _ hr₂ h ↦ (sq_eq_sq₀ hr₁.1.le hr₂.1.le).mp h

private lemma hasDerivWithinAt_sq_Ioo {r : ℝ} :
    HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * r) (Ioo 0 1) r := by
  simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt

private lemma abs_deriv_sq_smul_beta_integrand {N : ℕ} (hN : 1 ≤ N) (α : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    |2 * r| • ((r ^ 2) ^ ((N : ℝ) / 2 - 1) * (1 - r ^ 2) ^ ((α + 1) - 1)) =
      2 * ((1 - r ^ 2) ^ α * r ^ (N - 1)) := by
  have hr0 : 0 < r := hr.1
  have hpow : r * (r ^ 2) ^ ((N : ℝ) / 2 - 1) = r ^ (N - 1) := by
    calc r * (r ^ 2) ^ ((N : ℝ) / 2 - 1)
        = r ^ (1 : ℝ) * (r ^ (2 : ℝ)) ^ ((N : ℝ) / 2 - 1) := by
            rw [Real.rpow_one, Real.rpow_two]
      _ = r ^ ((1 : ℝ) + 2 * ((N : ℝ) / 2 - 1)) := by
            rw [← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
      _ = r ^ (((N - 1 : ℕ) : ℝ)) := by
            congr 1
            rw [Nat.cast_sub hN, Nat.cast_one]
            ring
      _ = r ^ (N - 1) := Real.rpow_natCast r (N - 1)
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * r), add_sub_cancel_right]
  calc 2 * r * ((r ^ 2) ^ ((N : ℝ) / 2 - 1) * (1 - r ^ 2) ^ α)
      = 2 * ((1 - r ^ 2) ^ α * (r * (r ^ 2) ^ ((N : ℝ) / 2 - 1))) := by ring
    _ = 2 * ((1 - r ^ 2) ^ α * r ^ (N - 1)) := by rw [hpow]

/-- Sharp radial integrability criterion on the Euclidean unit ball `B_1(0) ⊂ ℝ^N` (`1 ≤ N`):
`x ↦ (1 - ‖x‖ ^ 2) ^ α` is integrable on `ball 0 1` if and only if `-1 < α`. -/
theorem integrableOn_unitBall_one_sub_norm_sq_rpow_iff {N : ℕ} (hN : 1 ≤ N) {α : ℝ} :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 - ‖x‖ ^ 2) ^ α) (Metric.ball 0 1) volume ↔
      -1 < α := by
  rw [TauCeti.integrableOn_ball_norm_comp_iff hN (g := fun r ↦ (1 - r ^ 2) ^ α)]
  have hcov := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun r _ ↦ hasDerivWithinAt_sq_Ioo (r := r)) injOn_sq_Ioo_zero_one
    (fun t : ℝ ↦ t ^ ((N : ℝ) / 2 - 1) * (1 - t) ^ ((α + 1) - 1))
  rw [image_sq_Ioo_zero_one, TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff,
    integrableOn_congr_fun (fun r hr ↦ abs_deriv_sq_smul_beta_integrand hN α hr)
      measurableSet_Ioo] at hcov
  have hmul : IntegrableOn (fun r : ℝ ↦ 2 * ((1 - r ^ 2) ^ α * r ^ (N - 1))) (Ioo 0 1) ↔
      IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ α * r ^ (N - 1)) (Ioo 0 1) :=
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr two_ne_zero) _
  rw [hmul] at hcov
  have hN_pos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  constructor
  · intro hint
    linarith [(hcov.mpr hint).2]
  · intro hα
    exact hcov.mp ⟨hN_pos, by linarith⟩

/-- For `1 ≤ N` and `-1 < α`, `x ↦ (1 - ‖x‖ ^ 2) ^ α` is integrable on the unit ball `B_1(0)`. -/
theorem integrableOn_unitBall_one_sub_norm_sq_rpow {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 - ‖x‖ ^ 2) ^ α) (Metric.ball 0 1) volume :=
  (integrableOn_unitBall_one_sub_norm_sq_rpow_iff hN).mpr hα

/-- Sharpness of the `-1 < α` threshold: at the critical exponent `α = -1`,
`x ↦ (1 - ‖x‖ ^ 2)⁻¹` is not integrable on the Euclidean unit ball `B_1(0)` (`1 ≤ N`). -/
theorem not_integrableOn_unitBall_inv_one_sub_norm_sq {N : ℕ} (hN : 1 ≤ N) :
    ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 - ‖x‖ ^ 2)⁻¹) (Metric.ball 0 1) volume :=
  fun h ↦ by
    have hrpow : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 - ‖x‖ ^ 2) ^ (-1 : ℝ))
        (Metric.ball 0 1) volume :=
      h.congr_fun (fun x _ ↦ (Real.rpow_neg_one (1 - ‖x‖ ^ 2)).symm) measurableSet_ball
    exact lt_irrefl (-1 : ℝ) ((integrableOn_unitBall_one_sub_norm_sq_rpow_iff hN).mp hrpow)

/-- Exact radial Euler Beta integral on the Euclidean unit ball `B_1(0) ⊂ ℝ^N` (`1 ≤ N`,
`-1 < α`):
`∫_{B_1(0)} (1 - ‖x‖ ^ 2) ^ α dx = (1 / 2) * |S^{N - 1}| * B(N / 2, α + 1)`. -/
theorem setIntegral_unitBall_one_sub_norm_sq_rpow {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, (1 - ‖x‖ ^ 2) ^ α =
      (1 / 2 : ℝ) * TauCeti.roundSphereVolume (N - 1) *
        ProbabilityTheory.beta ((N : ℝ) / 2) (α + 1) := by
  rw [TauCeti.setIntegral_ball_norm_comp hN (fun r ↦ (1 - r ^ 2) ^ α) 1]
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun r _ ↦ hasDerivWithinAt_sq_Ioo (r := r)) injOn_sq_Ioo_zero_one
    (fun t : ℝ ↦ t ^ ((N : ℝ) / 2 - 1) * (1 - t) ^ ((α + 1) - 1))
  rw [image_sq_Ioo_zero_one,
    setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ abs_deriv_sq_smul_beta_integrand hN α hr),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by linarith)] at hcov
  have hrad : (∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ α * r ^ (N - 1)) =
      (1 / 2 : ℝ) * ProbabilityTheory.beta ((N : ℝ) / 2) (α + 1) := by linarith
  rw [hrad]
  ring

/-- Explicit evaluation `B(1 / 2, 2) = 4 / 3`. -/
theorem beta_one_half_two : ProbabilityTheory.beta (1 / 2) 2 = 4 / 3 := by
  calc ProbabilityTheory.beta (1 / 2) 2
      = ProbabilityTheory.beta (1 + 1) (1 / 2) := by
          rw [ProbabilityTheory.beta_comm]
          norm_num
    _ = 1 / (1 + 1 / 2) * ProbabilityTheory.beta 1 (1 / 2) :=
          ProbabilityTheory.beta_add_one_left one_ne_zero (by norm_num)
    _ = 4 / 3 := by
          rw [ProbabilityTheory.beta_one_left (by norm_num)]
          norm_num

/-- Euler's Beta function `B(a, b)` is antitone in its second parameter on `(0, ∞)`:
for `0 < a` and `0 < b₁ ≤ b₂`, `B(a, b₂) ≤ B(a, b₁)`. -/
theorem beta_anti_right {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    ProbabilityTheory.beta a b₂ ≤ ProbabilityTheory.beta a b₁ := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb₂,
    ← TauCeti.integral_rpow_mul_one_sub_rpow ha hb₁,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_mono_on
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb₂⟩)
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb₁⟩)
    measurableSet_Ioo fun t ht ↦ ?_
  refine mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.2) (by linarith [ht.1])
      (sub_le_sub_right hb 1))
    (Real.rpow_nonneg ht.1.le _)

/-- Euler's Beta function `B(a, b)` is antitone in its first parameter on `(0, ∞)`:
for `0 < a₁ ≤ a₂` and `0 < b`, `B(a₂, b) ≤ B(a₁, b)`. -/
theorem beta_anti_left {a₁ a₂ b : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (hb : 0 < b) :
    ProbabilityTheory.beta a₂ b ≤ ProbabilityTheory.beta a₁ b := by
  rw [ProbabilityTheory.beta_comm a₂ b, ProbabilityTheory.beta_comm a₁ b]
  exact beta_anti_right hb ha₁ ha

/-- Uniform lower bound `4 / 3 ≤ B(1 / 2, 2 - 2 * γ)` for `γ ∈ [0, 2 / 3]`. -/
theorem four_div_three_le_beta_one_half_two_sub_two_mul {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) (2 / 3)) :
    (4 / 3 : ℝ) ≤ ProbabilityTheory.beta (1 / 2) (2 - 2 * γ) := by
  rw [← beta_one_half_two]
  exact beta_anti_right (by norm_num) (by linarith [hγ.2]) (by linarith [hγ.1])

end BetaIntegral

/-! ### 2. Unit-ball and radius-`R` torsion functions -/

section BallTorsion

/-- The explicit torsion function `w_{B_1}(x) = (1 - ‖x‖ ^ 2) / (2 N)` on `ℝ^N`, solving
`-Δ w = 1` on `B_1(0)` with homogeneous Dirichlet boundary values on `∂B_1(0)` for `1 ≤ N`. -/
def ballTorsion (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 - ‖x‖ ^ 2) / (2 * (N : ℝ))

/-- Unfolding lemma for `TauCeti.PDE.ballTorsion`. -/
theorem ballTorsion_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    ballTorsion N x = (1 - ‖x‖ ^ 2) / (2 * (N : ℝ)) := by
  rfl

/-- The explicit torsion function `w_{B_R}(x) = (R ^ 2 - ‖x‖ ^ 2) / (2 N)` on `ℝ^N`, solving
`-Δ w = 1` on `B_R(0)` with homogeneous Dirichlet boundary values on `∂B_R(0)` for `1 ≤ N`. -/
def ballTorsionRadius (N : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (R ^ 2 - ‖x‖ ^ 2) / (2 * (N : ℝ))

/-- Unfolding lemma for `TauCeti.PDE.ballTorsionRadius`. -/
theorem ballTorsionRadius_def (N : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ballTorsionRadius N R x = (R ^ 2 - ‖x‖ ^ 2) / (2 * (N : ℝ)) := by
  rfl

/-- At radius `R = 1`, `ballTorsionRadius` coincides with `ballTorsion`. -/
theorem ballTorsionRadius_one (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    ballTorsionRadius N 1 x = ballTorsion N x := by
  simp [ballTorsionRadius_def, ballTorsion_def]

@[simp, grind =]
theorem ballTorsion_zero (N : ℕ) :
    ballTorsion N 0 = 1 / (2 * (N : ℝ)) := by
  simp [ballTorsion_def]

@[simp, grind =]
theorem ballTorsionRadius_zero (N : ℕ) (R : ℝ) :
    ballTorsionRadius N R 0 = R ^ 2 / (2 * (N : ℝ)) := by
  simp [ballTorsionRadius_def]

@[simp, grind =]
theorem ballTorsionRadius_map_linearIsometry {N : ℕ} (R : ℝ)
    (e : EuclideanSpace ℝ (Fin N) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    ballTorsionRadius N R (e x) = ballTorsionRadius N R x := by
  simp [ballTorsionRadius_def]

@[simp, grind =]
theorem ballTorsion_map_linearIsometry {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    ballTorsion N (e x) = ballTorsion N x := by
  simp [ballTorsion_def]

/-- For `1 ≤ N`, `ballTorsionRadius N R` is strictly positive at every point of `ball 0 R`. -/
theorem ballTorsionRadius_pos {N : ℕ} (hN : 1 ≤ N) {R : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 R) :
    0 < ballTorsionRadius N R x := by
  have hx_norm : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hsq : ‖x‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg x]
  rw [ballTorsionRadius_def]
  exact div_pos (sub_pos.mpr hsq) (by positivity)

/-- For `1 ≤ N`, `ballTorsion N` is strictly positive at every point of `ball 0 1`. -/
theorem ballTorsion_pos {N : ℕ} (hN : 1 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    0 < ballTorsion N x := by
  rw [← ballTorsionRadius_one]
  exact ballTorsionRadius_pos hN hx

/-- Nonnegativity of `ballTorsionRadius N R` on `closedBall 0 R` when `0 ≤ R`. -/
theorem ballTorsionRadius_nonneg_of_mem_closedBall (N : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 R) :
    0 ≤ ballTorsionRadius N R x := by
  have hx_norm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
  rw [ballTorsionRadius_def]
  exact div_nonneg (sub_nonneg.mpr hsq) (by positivity)

/-- Nonnegativity of `ballTorsion N` on `closedBall 0 1`. -/
theorem ballTorsion_nonneg_of_mem_closedBall (N : ℕ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    0 ≤ ballTorsion N x := by
  rw [← ballTorsionRadius_one]
  exact ballTorsionRadius_nonneg_of_mem_closedBall N zero_le_one hx

/-- `ballTorsionRadius N R` vanishes identically on `sphere 0 R`. -/
theorem ballTorsionRadius_eq_zero_of_mem_sphere (N : ℕ) (R : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.sphere 0 R) :
    ballTorsionRadius N R x = 0 := by
  have hx_norm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
  simp [ballTorsionRadius_def, hx_norm]

/-- `ballTorsionRadius N R` vanishes identically on `frontier (ball 0 R)`. -/
theorem ballTorsionRadius_eq_zero_of_mem_frontier (N : ℕ) (R : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ frontier (Metric.ball 0 R)) :
    ballTorsionRadius N R x = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ballTorsionRadius_def]
  · have := nontrivial_euclideanSpace_of_one_le hN
    rcases le_or_gt R 0 with hR | hR
    · rw [Metric.ball_eq_empty.mpr hR, frontier_empty] at hx
      exact False.elim hx
    · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin N)) hR.ne'] at hx
      exact ballTorsionRadius_eq_zero_of_mem_sphere N R hx

/-- `ballTorsion N` vanishes identically on `frontier (ball 0 1)`. -/
theorem ballTorsion_eq_zero_of_mem_frontier (N : ℕ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ frontier (Metric.ball 0 1)) :
    ballTorsion N x = 0 := by
  rw [← ballTorsionRadius_one]
  exact ballTorsionRadius_eq_zero_of_mem_frontier N 1 hx

/-- Global `C^∞` smoothness of `ballTorsionRadius N R` on `ℝ^N`. -/
theorem contDiff_ballTorsionRadius (N : ℕ) (R : ℝ) :
    ContDiff ℝ ⊤ (ballTorsionRadius N R) :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const (2 * (N : ℝ))

/-- Global `C^∞` smoothness of `ballTorsion N` on `ℝ^N`. -/
theorem contDiff_ballTorsion (N : ℕ) :
    ContDiff ℝ ⊤ (ballTorsion N) :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const (2 * (N : ℝ))

/-- Pointwise Laplacian `Δ (ballTorsionRadius N R) x = -1` on `ℝ^N` (`1 ≤ N`). -/
theorem laplacian_ballTorsionRadius {N : ℕ} (hN : 1 ≤ N) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    Δ (ballTorsionRadius N R) x = -1 := by
  let ρ : ℝ → ℝ := fun t ↦ (R ^ 2 - t) / (2 * (N : ℝ))
  have hρ : ContDiff ℝ 2 ρ := (contDiff_const.sub contDiff_id).div_const (2 * (N : ℝ))
  have hd1 : ∀ t : ℝ, HasDerivAt ρ (-1 / (2 * (N : ℝ))) t := fun t ↦ by
    simpa [ρ] using ((hasDerivAt_id t).const_sub (R ^ 2)).div_const (2 * (N : ℝ))
  have hd1_eq : deriv ρ = fun _ : ℝ ↦ -1 / (2 * (N : ℝ)) := funext fun t ↦ (hd1 t).deriv
  have hd2_eq : deriv (deriv ρ) (‖x‖ ^ 2) = 0 := by rw [hd1_eq, deriv_const]
  have hcomp : ballTorsionRadius N R = fun y : EuclideanSpace ℝ (Fin N) ↦ ρ (‖y‖ ^ 2) := rfl
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  rw [hcomp, hρ.laplacian_comp_norm_sq x, hd2_eq, hd1_eq, finrank_euclideanSpace_fin]
  field_simp
  ring

/-- Pointwise torsion PDE `-Δ (ballTorsionRadius N R) x = 1` on `ℝ^N` (`1 ≤ N`). -/
theorem neg_laplacian_ballTorsionRadius {N : ℕ} (hN : 1 ≤ N) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    -Δ (ballTorsionRadius N R) x = 1 := by
  rw [laplacian_ballTorsionRadius hN R x, neg_neg]

/-- Pointwise Laplacian `Δ (ballTorsion N) x = -1` on `ℝ^N` (`1 ≤ N`). -/
theorem laplacian_ballTorsion {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    Δ (ballTorsion N) x = -1 := by
  have heq : ballTorsion N = ballTorsionRadius N 1 := funext (ballTorsionRadius_one N) |>.symm
  rw [heq, laplacian_ballTorsionRadius hN 1 x]

/-- Pointwise torsion PDE `-Δ (ballTorsion N) x = 1` on `ℝ^N` (`1 ≤ N`). -/
theorem neg_laplacian_ballTorsion {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    -Δ (ballTorsion N) x = 1 := by
  rw [laplacian_ballTorsion hN x, neg_neg]

private lemma ballTorsion_div_rpow_sq_eq {N : ℕ} (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    ballTorsion N x / ((1 - ‖x‖ ^ 2) ^ γ) ^ 2 =
      (1 / (2 * (N : ℝ))) * (1 - ‖x‖ ^ 2) ^ (1 - 2 * γ) := by
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hs : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hsq : ((1 - ‖x‖ ^ 2) ^ γ) ^ 2 = (1 - ‖x‖ ^ 2) ^ (2 * γ) := by
    rw [← Real.rpow_natCast ((1 - ‖x‖ ^ 2) ^ γ) 2, ← Real.rpow_mul hs.le, Nat.cast_ofNat, mul_comm]
  rw [ballTorsion_def, hsq, Real.rpow_sub hs, Real.rpow_one]
  ring

/-- Sharp integrability criterion for the weighted torsion integral
`∫_{B_1(0)} w_{B_1}(x) / ((1 - ‖x‖ ^ 2) ^ γ) ^ 2 dx` (`1 ≤ N`): integrable iff `γ < 1`. -/
theorem integrableOn_unitBall_ballTorsion_div_sq_iff {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} :
    IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin N) ↦ ballTorsion N x / ((1 - ‖x‖ ^ 2) ^ γ) ^ 2)
        (Metric.ball 0 1) volume ↔
      γ < 1 := by
  rw [integrableOn_congr_fun (fun x hx ↦ ballTorsion_div_rpow_sq_eq γ hx) measurableSet_ball]
  have hc : (1 : ℝ) / (2 * (N : ℝ)) ≠ 0 := by positivity
  rw [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc), ← IntegrableOn,
    integrableOn_unitBall_one_sub_norm_sq_rpow_iff hN]
  constructor <;> intro h <;> linarith

/-- Exact weighted unit-ball torsion integral (`1 ≤ N`, `γ < 1`):
`∫_{B_1(0)} w_{B_1}(x) / ((1 - ‖x‖ ^ 2) ^ γ) ^ 2 dx = (|S^{N - 1}| / (4 N)) * B(N / 2, 2 - 2 γ)`. -/
theorem setIntegral_unitBall_ballTorsion_div_sq {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : γ < 1) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ballTorsion N x / ((1 - ‖x‖ ^ 2) ^ γ) ^ 2 =
      TauCeti.roundSphereVolume (N - 1) / (4 * (N : ℝ)) *
        ProbabilityTheory.beta ((N : ℝ) / 2) (2 - 2 * γ) := by
  rw [setIntegral_congr_fun measurableSet_ball (fun x hx ↦ ballTorsion_div_rpow_sq_eq γ hx),
    integral_const_mul, setIntegral_unitBall_one_sub_norm_sq_rpow hN (by linarith),
    show (1 - 2 * γ) + 1 = 2 - 2 * γ by ring]
  ring

/-- Scale-explicit Beta ratio for `κ * (1 - ‖x‖ ^ 2) ^ γ` and `ballTorsion N` on `B_1(0)`
(`1 ≤ N`, `0 < κ`, `0 ≤ γ`, `γ < 1`). -/
theorem setIntegral_unitBall_mul_rpow_div_ballTorsion_div_sq {N : ℕ} (hN : 1 ≤ N)
    {κ γ : ℝ} (hκ : 0 < κ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, κ * (1 - ‖x‖ ^ 2) ^ γ) /
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ballTorsion N x / (κ * (1 - ‖x‖ ^ 2) ^ γ) ^ 2) =
      2 * (N : ℝ) * κ ^ 3 *
        (ProbabilityTheory.beta ((N : ℝ) / 2) (γ + 1) /
          ProbabilityTheory.beta ((N : ℝ) / 2) (2 - 2 * γ)) := by
  have hnum : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, κ * (1 - ‖x‖ ^ 2) ^ γ) =
      κ * ((1 / 2 : ℝ) * TauCeti.roundSphereVolume (N - 1) *
        ProbabilityTheory.beta ((N : ℝ) / 2) (γ + 1)) := by
    rw [integral_const_mul, setIntegral_unitBall_one_sub_norm_sq_rpow hN (by linarith [hγ0])]
  have hden : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ballTorsion N x / (κ * (1 - ‖x‖ ^ 2) ^ γ) ^ 2) =
      (κ ^ 2)⁻¹ * (TauCeti.roundSphereVolume (N - 1) / (4 * (N : ℝ)) *
        ProbabilityTheory.beta ((N : ℝ) / 2) (2 - 2 * γ)) := by
    have hcongr : ∀ x : EuclideanSpace ℝ (Fin N),
        ballTorsion N x / (κ * (1 - ‖x‖ ^ 2) ^ γ) ^ 2 =
          (κ ^ 2)⁻¹ * (ballTorsion N x / ((1 - ‖x‖ ^ 2) ^ γ) ^ 2) := fun x ↦ by ring
    simp_rw [hcongr]
    rw [integral_const_mul, setIntegral_unitBall_ballTorsion_div_sq hN hγ1]
  have hS : TauCeti.roundSphereVolume (N - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos _).ne'
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hB : ProbabilityTheory.beta ((N : ℝ) / 2) (2 - 2 * γ) ≠ 0 :=
    (ProbabilityTheory.beta_pos (by positivity) (by linarith)).ne'
  rw [hnum, hden]
  field_simp
  ring

end BallTorsion

/-! ### 3. Radial power barrier calculus on `B_1(0)` -/

section RadialPowerProfile

/-- The radial boundary-power barrier profile `v_{κ, γ}(x) = κ * (1 - ‖x‖ ^ 2) ^ γ` on `ℝ^N`. -/
def ballPowerProfile (N : ℕ) (κ γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  κ * (1 - ‖x‖ ^ 2) ^ γ

/-- Unfolding lemma for `TauCeti.PDE.ballPowerProfile`. -/
theorem ballPowerProfile_def (N : ℕ) (κ γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ballPowerProfile N κ γ x = κ * (1 - ‖x‖ ^ 2) ^ γ := by
  rfl

@[simp, grind =]
theorem ballPowerProfile_zero (N : ℕ) (κ γ : ℝ) :
    ballPowerProfile N κ γ 0 = κ := by
  simp [ballPowerProfile_def]

@[simp, grind =]
theorem ballPowerProfile_zero_left (N : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ballPowerProfile N 0 γ x = 0 := by
  simp [ballPowerProfile_def]

/-- Orthogonal invariance of `ballPowerProfile` under any linear isometry `e`. -/
@[simp, grind =]
theorem ballPowerProfile_map_linearIsometry {N : ℕ} (κ γ : ℝ)
    (e : EuclideanSpace ℝ (Fin N) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    ballPowerProfile N κ γ (e x) = ballPowerProfile N κ γ x := by
  simp [ballPowerProfile_def]

/-- Orthogonal invariance of `ballPowerProfile` under any linear isometric equivalence `e`. -/
@[simp, grind =]
theorem ballPowerProfile_map_linearIsometryEquiv {N : ℕ} (κ γ : ℝ)
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    ballPowerProfile N κ γ (e x) = ballPowerProfile N κ γ x :=
  ballPowerProfile_map_linearIsometry κ γ e.toLinearIsometry x

/-- Strict positivity of `ballPowerProfile N κ γ` on `ball 0 1` when `0 < κ`. -/
theorem ballPowerProfile_pos {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    0 < ballPowerProfile N κ γ x := by
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hs : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [ballPowerProfile_def]
  exact mul_pos hκ (Real.rpow_pos_of_pos hs γ)

/-- Nonnegativity of `ballPowerProfile N κ γ` on `closedBall 0 1` when `0 ≤ κ`. -/
theorem ballPowerProfile_nonneg_of_mem_closedBall {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    0 ≤ ballPowerProfile N κ γ x := by
  have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hs : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [ballPowerProfile_def]
  exact mul_nonneg hκ (Real.rpow_nonneg hs γ)

/-- For `0 < γ`, `ballPowerProfile N κ γ` vanishes on the unit sphere `sphere 0 1`. -/
theorem ballPowerProfile_eq_zero_of_mem_sphere {N : ℕ} (κ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.sphere 0 1) :
    ballPowerProfile N κ γ x = 0 := by
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  rw [ballPowerProfile_def, hx_norm, one_pow, sub_self, Real.zero_rpow hγ.ne', mul_zero]

/-- For `0 < γ`, `ballPowerProfile N κ γ` vanishes on `frontier (ball 0 1)`. -/
theorem ballPowerProfile_eq_zero_of_mem_frontier {N : ℕ} (κ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ frontier (Metric.ball 0 1)) :
    ballPowerProfile N κ γ x = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have huniv : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      eq_univ_of_forall fun y ↦ by simp [Subsingleton.elim y 0]
    rw [huniv, frontier_univ] at hx
    exact False.elim hx
  · have := nontrivial_euclideanSpace_of_one_le hN
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin N)) one_ne_zero] at hx
    exact ballPowerProfile_eq_zero_of_mem_sphere κ hγ hx

/-- Interior `C^∞` smoothness of `ballPowerProfile N κ γ` on the open unit ball `ball 0 1`. -/
theorem contDiffOn_ballPowerProfile (N : ℕ) (κ γ : ℝ) :
    ContDiffOn ℝ ⊤ (ballPowerProfile N κ γ) (Metric.ball 0 1) := by
  refine contDiffOn_const.mul
    ((contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).rpow_const_of_ne fun x hx ↦ ?_)
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hs : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  exact hs.ne'

/-- Global continuity of `ballPowerProfile N κ γ` up to the boundary on `closedBall 0 1`
whenever `0 ≤ γ`. -/
theorem continuousOn_ballPowerProfile (N : ℕ) (κ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (ballPowerProfile N κ γ) (Metric.closedBall 0 1) :=
  continuousOn_const.mul
    ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).rpow_const fun _ _ ↦ Or.inr hγ)

private lemma abs_rpow_sub_rpow_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    |a ^ γ - b ^ γ| ≤ |a - b| ^ γ := by
  have key : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ^ γ - u ^ γ ≤ (v - u) ^ γ := fun u v hu huv ↦ by
    have h := Real.rpow_add_le_add_rpow hu (sub_nonneg.mpr huv) hγ0 hγ1
    rw [add_sub_cancel] at h
    linarith
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hγ0)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact key b a hb hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab hγ0)), neg_sub, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact key a b ha hab

/-- Global `γ`-Hölder continuity of `ballPowerProfile N κ γ` on `closedBall 0 1` for
`γ ∈ (0, 1)`, with explicit sharp constant `‖κ‖₊ * 2 ^ γ`. -/
theorem holderOnWith_ballPowerProfile {N : ℕ} (κ : ℝ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    HolderOnWith (‖κ‖₊ * (2 : ℝ≥0) ^ γ) γ.toNNReal (ballPowerProfile N κ γ)
      (Metric.closedBall 0 1) := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  have ha : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hb : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hdiff : |(1 - ‖x‖ ^ 2) - (1 - ‖y‖ ^ 2)| ≤ 2 * dist x y := by
    have hfac : (1 - ‖x‖ ^ 2) - (1 - ‖y‖ ^ 2) = (‖y‖ + ‖x‖) * (‖y‖ - ‖x‖) := by ring
    have hsum : |‖y‖ + ‖x‖| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
      linarith
    have hsub : |‖y‖ - ‖x‖| ≤ dist x y := by
      rw [dist_comm, dist_eq_norm]
      exact abs_norm_sub_norm_le y x
    rw [hfac, abs_mul]
    exact mul_le_mul hsum hsub (abs_nonneg _) zero_le_two
  have hrpow : |(1 - ‖x‖ ^ 2) ^ γ - (1 - ‖y‖ ^ 2) ^ γ| ≤ (2 : ℝ) ^ γ * dist x y ^ γ :=
    (abs_rpow_sub_rpow_le ha hb hγ.1.le hγ.2.le).trans
      ((Real.rpow_le_rpow (abs_nonneg _) hdiff hγ.1.le).trans_eq
        (Real.mul_rpow zero_le_two dist_nonneg))
  rw [Real.dist_eq, ballPowerProfile_def, ballPowerProfile_def, ← mul_sub, abs_mul,
    Real.coe_toNNReal γ hγ.1.le, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_rpow, NNReal.coe_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left hrpow (abs_nonneg κ)

/-- Lower boundary-distance comparison `κ * δ_{B_1}(x) ^ γ ≤ ballPowerProfile N κ γ x` on
`ball 0 1` (`1 ≤ N`, `0 ≤ κ`, `0 ≤ γ`). -/
theorem le_ballPowerProfile_of_mem_unitBall {N : ℕ} (hN : 1 ≤ N)
    {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    κ * (Metric.boundaryDist (Metric.ball 0 1) x) ^ γ ≤ ballPowerProfile N κ γ x := by
  have := nontrivial_euclideanSpace_of_one_le hN
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  rw [Metric.boundaryDist_unitBall hx_norm, ballPowerProfile_def]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hx_norm.le) ?_ hγ) hκ
  nlinarith [norm_nonneg x]

/-- Upper boundary-distance comparison `ballPowerProfile N κ γ x ≤ 2 ^ γ * κ * δ_{B_1}(x) ^ γ`
on `ball 0 1` (`1 ≤ N`, `0 ≤ κ`, `0 ≤ γ`). -/
theorem ballPowerProfile_le_of_mem_unitBall {N : ℕ} (hN : 1 ≤ N)
    {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    ballPowerProfile N κ γ x ≤
      (2 : ℝ) ^ γ * κ * (Metric.boundaryDist (Metric.ball 0 1) x) ^ γ := by
  have := nontrivial_euclideanSpace_of_one_le hN
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hd : 0 ≤ 1 - ‖x‖ := sub_nonneg.mpr hx_norm.le
  have h2 : 1 - ‖x‖ ^ 2 ≤ 2 * (1 - ‖x‖) := by nlinarith [norm_nonneg x]
  rw [Metric.boundaryDist_unitBall hx_norm, ballPowerProfile_def,
    show (2 : ℝ) ^ γ * κ * (1 - ‖x‖) ^ γ = κ * ((2 : ℝ) ^ γ * (1 - ‖x‖) ^ γ) by ring,
    ← Real.mul_rpow zero_le_two hd]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by nlinarith [norm_nonneg x]) h2 hγ) hκ

/-- Two-sided boundary-distance comparison for `ballPowerProfile N κ γ` on `ball 0 1`
(`1 ≤ N`, `0 ≤ κ`, `0 ≤ γ`):
`κ * δ_{B_1}(x) ^ γ ≤ ballPowerProfile N κ γ x ≤ 2 ^ γ * κ * δ_{B_1}(x) ^ γ`. -/
theorem ballPowerProfile_bounds_boundaryDist {N : ℕ} (hN : 1 ≤ N)
    {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    κ * (Metric.boundaryDist (Metric.ball 0 1) x) ^ γ ≤ ballPowerProfile N κ γ x ∧
      ballPowerProfile N κ γ x ≤
        (2 : ℝ) ^ γ * κ * (Metric.boundaryDist (Metric.ball 0 1) x) ^ γ :=
  ⟨le_ballPowerProfile_of_mem_unitBall hN hκ hγ hx,
    ballPowerProfile_le_of_mem_unitBall hN hκ hγ hx⟩

private lemma hasDerivAt_mul_one_sub_rpow (κ γ : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun u : ℝ ↦ κ * (1 - u) ^ γ) (-(κ * γ) * (1 - t) ^ (γ - 1)) t := by
  have hs : 0 < 1 - t := sub_pos.mpr ht
  refine (((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).comp t
    ((hasDerivAt_id t).const_sub 1)).const_mul κ).congr_deriv ?_
  ring

/-- Exact pointwise Laplacian decomposition of `ballPowerProfile N κ γ` on `ball 0 1`:
`Δ (ballPowerProfile N κ γ) x = 4 κ γ (γ - 1) (1 - ‖x‖ ^ 2) ^ (γ - 2)
  - 2 κ γ (N - 2 + 2 γ) (1 - ‖x‖ ^ 2) ^ (γ - 1)`. -/
theorem laplacian_ballPowerProfile {N : ℕ} (κ γ : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    Δ (ballPowerProfile N κ γ) x =
      4 * κ * γ * (γ - 1) * (1 - ‖x‖ ^ 2) ^ (γ - 2) -
        2 * κ * γ * ((N : ℝ) - 2 + 2 * γ) * (1 - ‖x‖ ^ 2) ^ (γ - 1) := by
  let F : ℝ → ℝ := fun t ↦ κ * (1 - t) ^ γ
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hqx_lt : q x < 1 := by dsimp [q]; nlinarith [norm_nonneg x]
  have hs : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hqx_lt
  have hq : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt
  have hF : ContDiffAt ℝ 2 F (q x) :=
    contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne hs.ne')
  have hd1 : deriv F (q x) = -(κ * γ) * (1 - ‖x‖ ^ 2) ^ (γ - 1) :=
    (hasDerivAt_mul_one_sub_rpow κ γ hqx_lt).deriv
  have hd1_ev : deriv F =ᶠ[𝓝 (q x)] fun u ↦ -(κ * γ) * (1 - u) ^ (γ - 1) := by
    filter_upwards [isOpen_Iio.mem_nhds hqx_lt] with u hu
    exact (hasDerivAt_mul_one_sub_rpow κ γ hu).deriv
  have hd2 : deriv (deriv F) (q x) = κ * γ * (γ - 1) * (1 - ‖x‖ ^ 2) ^ (γ - 2) := by
    rw [hd1_ev.deriv_eq, (hasDerivAt_mul_one_sub_rpow (-(κ * γ)) (γ - 1) hqx_lt).deriv]
    have hexp : (γ - 1) - 1 = γ - 2 := by ring
    rw [hexp]
    ring
  have hgrad : ‖∇ q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hq_eq : q = fun y : EuclideanSpace ℝ (Fin N) ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
      ext y; dsimp [q]; ring
    rw [hq_eq, TauCeti.gradient_mul_norm_sq_add, norm_smul, Real.norm_of_nonneg zero_le_two]
    ring
  have hΔq : Δ q x = 2 * (N : ℝ) := by
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  have hcomp : ballPowerProfile N κ γ = F ∘ q := rfl
  have hpow : (1 - ‖x‖ ^ 2) ^ (γ - 2) * (1 - ‖x‖ ^ 2) = (1 - ‖x‖ ^ 2) ^ (γ - 1) := by
    rw [← Real.rpow_add_one hs.ne']
    congr 1
    ring
  rw [hcomp, hF.laplacian_comp hq, hd2, hgrad, hd1, hΔq]
  linear_combination 4 * κ * γ * (1 - γ) * hpow

/-- Exact pointwise `-Δ` identity for `ballPowerProfile N κ γ` on `ball 0 1`:
`-Δ (ballPowerProfile N κ γ) x = 4 κ γ (1 - γ) (1 - ‖x‖ ^ 2) ^ (γ - 2)
  + 2 κ γ (N - 2 + 2 γ) (1 - ‖x‖ ^ 2) ^ (γ - 1)`. -/
theorem neg_laplacian_ballPowerProfile {N : ℕ} (κ γ : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    -Δ (ballPowerProfile N κ γ) x =
      4 * κ * γ * (1 - γ) * (1 - ‖x‖ ^ 2) ^ (γ - 2) +
        2 * κ * γ * ((N : ℝ) - 2 + 2 * γ) * (1 - ‖x‖ ^ 2) ^ (γ - 1) := by
  rw [laplacian_ballPowerProfile κ γ hx]
  ring

/-- Pointwise lower bound `4 κ γ (1 - γ) (1 - ‖x‖ ^ 2) ^ (γ - 2) ≤ -Δ (ballPowerProfile N κ γ) x`
on `ball 0 1` whenever `0 ≤ κ`, `0 ≤ γ`, and `0 ≤ N - 2 + 2 γ`. -/
theorem le_neg_laplacian_ballPowerProfile {N : ℕ} {κ γ : ℝ}
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hNγ : 0 ≤ (N : ℝ) - 2 + 2 * γ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    4 * κ * γ * (1 - γ) * (1 - ‖x‖ ^ 2) ^ (γ - 2) ≤ -Δ (ballPowerProfile N κ γ) x := by
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hs : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hrem : 0 ≤ 2 * κ * γ * ((N : ℝ) - 2 + 2 * γ) * (1 - ‖x‖ ^ 2) ^ (γ - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ) hγ) hNγ)
      (Real.rpow_nonneg hs _)
  rw [neg_laplacian_ballPowerProfile κ γ hx]
  linarith

/-- Specialization of `-Δ (ballPowerProfile N (t * κ) γ)` at `γ = 2 / 3` on `ball 0 1`:
`-Δ v(x) = (8 / 9) t κ (1 - ‖x‖ ^ 2) ^ (-4 / 3)
  + (4 / 3) t κ (N - 2 / 3) (1 - ‖x‖ ^ 2) ^ (-1 / 3)`. -/
theorem neg_laplacian_ballPowerProfile_two_thirds {N : ℕ} (t κ : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    -Δ (ballPowerProfile N (t * κ) (2 / 3)) x =
      (8 / 9 : ℝ) * t * κ * (1 - ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) +
        (4 / 3 : ℝ) * t * κ * ((N : ℝ) - 2 / 3) * (1 - ‖x‖ ^ 2) ^ (-(1 / 3 : ℝ)) := by
  rw [neg_laplacian_ballPowerProfile (t * κ) (2 / 3) hx,
    show (2 / 3 : ℝ) - 2 = -(4 / 3 : ℝ) by norm_num,
    show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num]
  ring

/-- Pointwise barrier lower bound at `γ = 2 / 3` on `ball 0 1` (`1 ≤ N`, `0 ≤ t`, `0 ≤ κ`):
`(8 / 9) t κ (1 - ‖x‖ ^ 2) ^ (-4 / 3) ≤ -Δ (ballPowerProfile N (t * κ) (2 / 3)) x`. -/
theorem le_neg_laplacian_ballPowerProfile_two_thirds {N : ℕ} (hN : 1 ≤ N)
    {t κ : ℝ} (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    (8 / 9 : ℝ) * t * κ * (1 - ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) ≤
      -Δ (ballPowerProfile N (t * κ) (2 / 3)) x := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have h := le_neg_laplacian_ballPowerProfile (N := N) (κ := t * κ) (γ := 2 / 3)
    (mul_nonneg ht hκ) (by norm_num) (by linarith) hx
  rw [show (2 / 3 : ℝ) - 2 = -(4 / 3 : ℝ) by norm_num] at h
  linarith

private lemma rpow_le_max_one_of_Icc {a s p : ℝ} (ha : 0 < a) (has : a ≤ s) (hs1 : s ≤ 1) :
    s ^ p ≤ max 1 (a ^ p) := by
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_one (ha.trans_le has).le hs1 hp).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha has hp.le).trans (le_max_right _ _)

/-- Explicit uniform upper bound on `|Δ (ballPowerProfile N κ γ) x|` over any compact interior
ball `closedBall 0 r` (`0 ≤ r < 1`). -/
theorem abs_laplacian_ballPowerProfile_le_of_mem_closedBall {N : ℕ} (κ γ : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 r) :
    |Δ (ballPowerProfile N κ γ) x| ≤
      4 * |κ| * |γ| * |γ - 1| * max 1 ((1 - r ^ 2) ^ (γ - 2)) +
        2 * |κ| * |γ| * |(N : ℝ) - 2 + 2 * γ| * max 1 ((1 - r ^ 2) ^ (γ - 1)) := by
  have hx_ball : x ∈ Metric.ball 0 1 := Metric.closedBall_subset_ball hr1 hx
  have hx_norm : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
  have hr_sq : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
  have ha : 0 < 1 - r ^ 2 := sub_pos.mpr hr_sq
  have has : 1 - r ^ 2 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hs1 : 1 - ‖x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖x‖]
  have hs0 : 0 < 1 - ‖x‖ ^ 2 := ha.trans_le has
  rw [laplacian_ballPowerProfile κ γ hx_ball]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_max_one_of_Icc ha has hs1) (by positivity)
  · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_max_one_of_Icc ha has hs1) (by positivity)

/-- On any compact interior ball `closedBall 0 r` (`r < 1`), `|Δ (ballPowerProfile N κ γ) x|` is
bounded above. -/
theorem bddAbove_abs_laplacian_ballPowerProfile_closedBall (N : ℕ) (κ γ : ℝ)
    {r : ℝ} (hr : r < 1) :
    BddAbove ((fun x ↦ |Δ (ballPowerProfile N κ γ) x|) '' Metric.closedBall 0 r) := by
  have hcd2 : ContDiffOn ℝ 2 (ballPowerProfile N κ γ) (Metric.ball 0 1) :=
    (contDiffOn_ballPowerProfile N κ γ).of_le le_top
  have hcont : ContinuousOn (fun x ↦ |Δ (ballPowerProfile N κ γ) x|) (Metric.closedBall 0 r) :=
    continuous_abs.comp_continuousOn
      ((hcd2.continuousOn_laplacian Metric.isOpen_ball).mono (Metric.closedBall_subset_ball hr))
  exact (isCompact_closedBall 0 r).bddAbove_image hcont

/-- Existence of a nonnegative uniform bound on `|Δ (ballPowerProfile N κ γ) x|` over any
compact interior ball `closedBall 0 r` (`r < 1`). -/
theorem exists_abs_laplacian_ballPowerProfile_le_closedBall (N : ℕ) (κ γ : ℝ)
    {r : ℝ} (hr : r < 1) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r,
        |Δ (ballPowerProfile N κ γ) x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := bddAbove_abs_laplacian_ballPowerProfile_closedBall N κ γ hr
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun x hx ↦ ?_⟩
  exact (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left M₀ 0)

end RadialPowerProfile

end TauCeti.PDE
