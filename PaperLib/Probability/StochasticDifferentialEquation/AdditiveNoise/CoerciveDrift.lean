module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Coercive Locally Lipschitz Additive-Noise SDEs and Radial Clamping

Global pathwise and filtered-probability-space well-posedness for additive-noise SDEs with
locally Lipschitz coercive drifts on `EuclideanSpace ℝ (Fin d)` via radial ball clamping,
pathwise Grönwall energy bounds, and exit-time bootstrapping:

1. **Radial clamping (`radialClamp`, `clampedDrift`)**: `1`-Lipschitz retraction onto
   `Metric.closedBall 0 R` (`0 ≤ R`), lifting locally Lipschitz drifts to globally Lipschitz ones.
2. **Coercive drifts & pathwise well-posedness (`IsLocLipschitzCoerciveDrift`,
   `SolvesGlobalAdditivePath`, `coerciveAdditivePath`)**: shows `C¹` superlinearly dissipative
   drifts are locally Lipschitz coercive, proves the quadratic Grönwall a priori estimate, and
   constructs unique global solutions via `ProbabilityTheory.pathwiseFlow` and exit times.
3. **Filtered SDE lifting (`IsGlobalAdditiveSDESolution`, `coerciveAdditiveSDESolution`)**:
   constructs the unique globally continuous `StronglyAdapted` solution via Picard iteration on
   clamped drifts and pathwise exhaustion.
4. **Generator Lyapunov criterion & witnesses (`addNoiseGenerator`)**: computes the generator on
   `1 + ‖v - U‖ ^ 2`, derives `L V ≤ a V` under superlinear dissipativity, proves global
   well-posedness for `-(‖v‖ ^ 2) • v`, and proves finite-time blowup for `(‖v‖ ^ 2) • v`.

## Main declarations

* `ProbabilityTheory.radialClamp`, `ProbabilityTheory.radialClamp_def`,
  `ProbabilityTheory.radialClamp_of_norm_le`, `ProbabilityTheory.norm_radialClamp_le`,
  `ProbabilityTheory.lipschitzWith_one_radialClamp`, `ProbabilityTheory.clampedDrift`,
  `ProbabilityTheory.clampedDrift_def`, `ProbabilityTheory.clampedDrift_apply`,
  `ProbabilityTheory.clampedDrift_of_norm_le`, `ProbabilityTheory.lipschitzWith_clampedDrift`.
* `ProbabilityTheory.IsLocLipschitzCoerciveDrift`,
  `ProbabilityTheory.isLocLipschitzCoerciveDrift_def`,
  `ProbabilityTheory.isLocLipschitzCoerciveDrift_iff`,
  `ProbabilityTheory.IsLocLipschitzCoerciveDrift.continuous`,
  `ProbabilityTheory.isLocLipschitzCoerciveDrift_of_contDiff_superlinearDissipative`.
* `ProbabilityTheory.SolvesGlobalAdditivePath`, `ProbabilityTheory.solvesGlobalAdditivePath_def`,
  `ProbabilityTheory.solvesGlobalAdditivePath_iff`,
  `ProbabilityTheory.one_add_norm_sub_sq_le_of_solvesAdditiveIntegralEqOn`,
  `ProbabilityTheory.eqOn_of_solvesGlobalAdditivePath_of_locLipschitz`,
  `ProbabilityTheory.coerciveAdditivePath`,
  `ProbabilityTheory.existsUnique_solvesGlobalAdditivePath_of_isLocLipschitzCoerciveDrift`.
* `ProbabilityTheory.IsGlobalAdditiveSDESolution`,
  `ProbabilityTheory.isGlobalAdditiveSDESolution_def`,
  `ProbabilityTheory.isGlobalAdditiveSDESolution_iff`,
  `ProbabilityTheory.coerciveAdditiveSDESolution`, `ProbabilityTheory.stronglyAdapted_pathwiseFlow`,
  `ProbabilityTheory.existsUnique_isGlobalAdditiveSDESolution`.
* `ProbabilityTheory.addNoiseGenerator`, `ProbabilityTheory.addNoiseGenerator_def`,
  `ProbabilityTheory.addNoiseGenerator_apply`,
  `ProbabilityTheory.addNoiseGenerator_one_add_norm_sq_sub`,
  `ProbabilityTheory.exists_addNoiseGenerator_le_of_superlinearDissipative`.
* `ProbabilityTheory.isLocLipschitzCoerciveDrift_neg_norm_sq_smul`,
  `ProbabilityTheory.existsUnique_solvesGlobalAdditivePath_neg_norm_sq_smul`,
  `ProbabilityTheory.existsUnique_isGlobalAdditiveSDESolution_neg_norm_sq_smul`,
  `ProbabilityTheory.not_exists_solvesGlobalAdditivePath_pos_norm_sq_smul`,
  `ProbabilityTheory.not_isLocLipschitzCoerciveDrift_pos_norm_sq_smul`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Gradient NNReal Real

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Section 1: Radial clamping onto closed balls and clamped drifts -/

section RadialClamping

/-- Radial retraction onto the closed ball `Metric.closedBall 0 R` in `EuclideanSpace ℝ (Fin d)`:
leaves points with `‖x‖ ≤ R` unchanged and projects `‖x‖ > R` radially onto `(R / ‖x‖) • x`. -/
def radialClamp {d : ℕ} (R : ℝ) (x : Euc(d)) : Euc(d) :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Definitional unfolding of `ProbabilityTheory.radialClamp`. -/
theorem radialClamp_def {d : ℕ} (R : ℝ) (x : Euc(d)) :
    radialClamp R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := by rfl

/-- Inside `Metric.closedBall 0 R`, `radialClamp R` acts as the identity. -/
@[simp, grind =] theorem radialClamp_of_norm_le {d : ℕ} {R : ℝ} {x : Euc(d)} (hx : ‖x‖ ≤ R) :
    radialClamp R x = x := by rw [radialClamp_def]; split_ifs; rfl

/-- For `0 ≤ R`, `radialClamp R x` always has norm at most `R`. -/
theorem norm_radialClamp_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : Euc(d)) : ‖radialClamp R x‖ ≤ R := by
  rw [radialClamp_def]; split_ifs with hx
  · exact hx
  · push Not at hx; have hn : 0 < ‖x‖ := hR.trans_lt hx
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hn.le), div_mul_cancel₀ _ hn.ne']

private lemma inner_sub_radialClamp_nonpos {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {x z : Euc(d)}
    (hz : ‖z‖ ≤ R) : inner ℝ (x - radialClamp R x) (z - radialClamp R x) ≤ 0 := by
  rw [radialClamp_def]; split_ifs with hx
  · simp
  · push Not at hx; have hn : 0 < ‖x‖ := hR.trans_lt hx; let t : ℝ := R / ‖x‖
    have hxz : inner ℝ x (z - t • x) ≤ 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have h1 := real_inner_le_norm x z; have h2 := mul_le_mul_of_nonneg_left hz hn.le
      have htr : t * ‖x‖ ^ 2 = ‖x‖ * R := by dsimp only [t]; field_simp [hn.ne']
      linarith
    rw [show x - t • x = (1 - t) • x by rw [sub_smul, one_smul], real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_lt_one hn).mpr hx).le) hxz

/-- For `0 ≤ R`, `radialClamp R` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_one_radialClamp {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (radialClamp (d := d) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  let u : Euc(d) := radialClamp R x; let v : Euc(d) := radialClamp R y
  change ‖u - v‖ ≤ ‖x - y‖
  have h1 := inner_sub_radialClamp_nonpos hR (x := x) (norm_radialClamp_le hR y)
  have h2 := inner_sub_radialClamp_nonpos hR (x := y) (norm_radialClamp_le hR x)
  have hge : ‖u - v‖ ^ 2 ≤ inner ℝ (x - y) (u - v) := by
    have hsum : 0 ≤ inner ℝ ((x - y) - (u - v)) (u - v) := by
      have h1n : inner ℝ (x - u) (v - u) = -inner ℝ (x - u) (u - v) := by
        rw [← inner_neg_right, neg_sub]
      rw [show (x - y) - (u - v) = (x - u) - (y - v) by abel, inner_sub_left]; linarith
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum; linarith
  have hsq : ‖u - v‖ ^ 2 ≤ ‖x - y‖ * ‖u - v‖ := hge.trans (real_inner_le_norm _ _)
  rcases eq_or_ne (u - v) 0 with huv | huv
  · simp [huv]
  · exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr huv)).mp (by simpa [sq] using hsq)

/-- Radially clamped drift `clampedDrift R A := A ∘ radialClamp R`. -/
def clampedDrift {d : ℕ} (R : ℝ) (A : Euc(d) → Euc(d)) : Euc(d) → Euc(d) := A ∘ radialClamp R

/-- Definitional unfolding of `ProbabilityTheory.clampedDrift`. -/
theorem clampedDrift_def {d : ℕ} (R : ℝ) (A : Euc(d) → Euc(d)) :
    clampedDrift R A = A ∘ radialClamp R := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.clampedDrift`. -/
@[simp, grind =] theorem clampedDrift_apply {d : ℕ} (R : ℝ) (A : Euc(d) → Euc(d)) (x : Euc(d)) :
    clampedDrift R A x = A (radialClamp R x) := by rfl

/-- Inside `Metric.closedBall 0 R`, `clampedDrift R A` agrees with `A`. -/
theorem clampedDrift_of_norm_le {d : ℕ} {R : ℝ} (A : Euc(d) → Euc(d)) {x : Euc(d)}
    (hx : ‖x‖ ≤ R) : clampedDrift R A x = A x := by
  rw [clampedDrift_apply, radialClamp_of_norm_le hx]

/-- If `0 ≤ R` and `A` is `K`-Lipschitz on `Metric.closedBall 0 R` (`0 ≤ K`), then
`clampedDrift R A` is globally `K.toNNReal`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_clampedDrift {d : ℕ} {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    {A : Euc(d) → Euc(d)} (hA : ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R,
      ‖A x - A y‖ ≤ K * ‖x - y‖) : LipschitzWith K.toNNReal (clampedDrift R A) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal K hK, dist_eq_norm, dist_eq_norm, clampedDrift_apply, clampedDrift_apply]
  exact (hA _ (mem_closedBall_zero_iff.mpr (norm_radialClamp_le hR x)) _
    (mem_closedBall_zero_iff.mpr (norm_radialClamp_le hR y))).trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using (lipschitzWith_one_radialClamp hR).dist_le_mul x y) hK)
end RadialClamping

/-! ### Section 2: Locally Lipschitz coercive drifts and superlinear dissipativity -/

section CoerciveDrifts

/-- A drift `A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` is **locally Lipschitz and
coercive** if it is Lipschitz on every closed ball `Metric.closedBall 0 R` (`0 ≤ R`) and satisfies
the shifted one-sided quadratic coercivity bound `inner ℝ (A (y + w)) y ≤ C * (1 + ‖y‖ ^ 2)`
uniformly over bounded shifts `‖w‖ ≤ Rw` (`0 ≤ Rw`). -/
def IsLocLipschitzCoerciveDrift {d : ℕ} (A : Euc(d) → Euc(d)) : Prop :=
  (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 0 ≤ K ∧
    ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, ‖A x - A y‖ ≤ K * ‖x - y‖) ∧
  (∀ Rw : ℝ, 0 ≤ Rw → ∃ C : ℝ, 0 ≤ C ∧
    ∀ y w : Euc(d), ‖w‖ ≤ Rw → inner ℝ (A (y + w)) y ≤ C * (1 + ‖y‖ ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.IsLocLipschitzCoerciveDrift`. -/
theorem isLocLipschitzCoerciveDrift_def {d : ℕ} (A : Euc(d) → Euc(d)) :
    IsLocLipschitzCoerciveDrift A =
      ((∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 0 ≤ K ∧
        ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, ‖A x - A y‖ ≤ K * ‖x - y‖) ∧
      (∀ Rw : ℝ, 0 ≤ Rw → ∃ C : ℝ, 0 ≤ C ∧
        ∀ y w : Euc(d), ‖w‖ ≤ Rw → inner ℝ (A (y + w)) y ≤ C * (1 + ‖y‖ ^ 2))) := by rfl

/-- Characterization of `ProbabilityTheory.IsLocLipschitzCoerciveDrift`. -/
@[simp, grind =] theorem isLocLipschitzCoerciveDrift_iff {d : ℕ} {A : Euc(d) → Euc(d)} :
    IsLocLipschitzCoerciveDrift A ↔
      (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 0 ≤ K ∧
        ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, ‖A x - A y‖ ≤ K * ‖x - y‖) ∧
      (∀ Rw : ℝ, 0 ≤ Rw → ∃ C : ℝ, 0 ≤ C ∧
        ∀ y w : Euc(d), ‖w‖ ≤ Rw → inner ℝ (A (y + w)) y ≤ C * (1 + ‖y‖ ^ 2)) := by rfl

/-- Any locally Lipschitz coercive drift is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsLocLipschitzCoerciveDrift.continuous {d : ℕ} {A : Euc(d) → Euc(d)}
    (hA : IsLocLipschitzCoerciveDrift A) : Continuous A := by
  rw [continuous_iff_continuousAt]; intro x₀
  let R : ℝ := ‖x₀‖ + 1; obtain ⟨K, _, hball⟩ := hA.1 R (by positivity)
  have hnhds : Metric.closedBall (0 : Euc(d)) R ∈ 𝓝 x₀ := by
    refine mem_of_superset (Metric.ball_mem_nhds x₀ zero_lt_one) fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]; rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri := norm_add_le (y - x₀) x₀; rw [sub_add_cancel] at htri; linarith
  have htend : Tendsto (fun y : Euc(d) ↦ K * ‖y - x₀‖) (𝓝 x₀) (𝓝 0) := by
    have hc : Continuous fun y : Euc(d) ↦ K * ‖y - x₀‖ :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    have h0 := (hc.continuousAt (x := x₀)).tendsto; simpa using h0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [hnhds] with y hy
  simpa using hball y hy x₀ (mem_closedBall_zero_iff.mpr (by dsimp only [R]; linarith))

/-- Every `ContDiff ℝ 1` drift satisfying a superlinear dissipative coercivity inequality
`inner ℝ (A z) (z - U) ≤ C₁ - c₀ * ‖z - U‖ ^ p` (`2 ≤ p`, `0 < c₀`) together with the matching
polynomial growth bound `‖A z‖ ≤ C₂ * (1 + ‖z - U‖ ^ (p - 1))` is locally Lipschitz and coercive. -/
theorem isLocLipschitzCoerciveDrift_of_contDiff_superlinearDissipative {d : ℕ}
    {A : Euc(d) → Euc(d)} (hA_c1 : ContDiff ℝ 1 A)
    (hA_diss : ∃ (U : Euc(d)) (p : ℝ) (c₀ C₁ C₂ : ℝ),
      2 ≤ p ∧ 0 < c₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ z, inner ℝ (A z) (z - U) ≤ C₁ - c₀ * ‖z - U‖ ^ p) ∧
      (∀ z, ‖A z‖ ≤ C₂ * (1 + ‖z - U‖ ^ (p - 1)))) : IsLocLipschitzCoerciveDrift A := by
  refine ⟨fun R _ ↦ ?_, fun Rw _ ↦ ?_⟩
  · obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : Euc(d)) R).exists_bound_of_continuousOn
      (hA_c1.continuous_fderiv one_ne_zero).norm.continuousOn
    refine ⟨max K₀ 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
    refine (convex_closedBall 0 R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hA_c1.differentiable one_ne_zero z) (fun z hz ↦ ?_) hy hx
    exact ((Real.norm_of_nonneg (norm_nonneg (fderiv ℝ A z))) ▸ hK₀ z hz).trans (le_max_left K₀ 0)
  · obtain ⟨U, p, c₀, C₁, C₂, hp, hc₀, _, hC₂, hdiss, hgrowth⟩ := hA_diss
    let M : ℝ := ‖U‖ + Rw; let a : ℝ := C₂ * M; let C : ℝ := max (C₁ + a + a * (a / c₀) ^ (p - 1)) 0
    refine ⟨C, le_max_right _ _, fun y w hw ↦ ?_⟩
    let z : Euc(d) := y + w; let v : Euc(d) := z - U
    have hM : 0 ≤ M := by positivity
    have ha : 0 ≤ a := mul_nonneg hC₂ hM
    have hsplit : inner ℝ (A z) y = inner ℝ (A z) v + inner ℝ (A z) (U - w) := by
      conv_lhs => rw [show y = v + (U - w) by dsimp only [v, z]; abel, inner_add_right]
    have ht1 : inner ℝ (A z) v ≤ C₁ - c₀ * ‖v‖ ^ p := hdiss z
    have ht2 : inner ℝ (A z) (U - w) ≤ a + a * ‖v‖ ^ (p - 1) := by
      have h2 : ‖A z‖ * ‖U - w‖ ≤ C₂ * (1 + ‖v‖ ^ (p - 1)) * M :=
        mul_le_mul (hgrowth z) ((norm_sub_le U w).trans (by linarith))
          (norm_nonneg (U - w)) (by positivity)
      exact ((real_inner_le_norm _ _).trans h2).trans_eq (by dsimp only [a]; ring)
    have hr_pow : ‖v‖ ^ p = ‖v‖ ^ (p - 1) * ‖v‖ := by
      rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv0
      · rw [← hv0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
      · rw [← Real.rpow_add_one hv0.ne', sub_add_cancel]
    have habs : a * ‖v‖ ^ (p - 1) - c₀ * ‖v‖ ^ p ≤ a * (a / c₀) ^ (p - 1) := by
      rw [hr_pow, show a * ‖v‖ ^ (p - 1) - c₀ * (‖v‖ ^ (p - 1) * ‖v‖) =
        ‖v‖ ^ (p - 1) * (a - c₀ * ‖v‖) by ring]
      by_cases hcmp : c₀ * ‖v‖ ≤ a
      · exact (mul_le_mul (Real.rpow_le_rpow (norm_nonneg v) ((le_div_iff₀ hc₀).mpr (by linarith))
          (by linarith)) (by linarith [mul_nonneg hc₀.le (norm_nonneg v)])
          (sub_nonneg.mpr hcmp) (by positivity)).trans_eq (mul_comm _ _)
      · push Not at hcmp
        exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg v) _)
          (by linarith)).trans (by positivity)
    have hle : inner ℝ (A (y + w)) y ≤ C := by
      have h1 : inner ℝ (A z) y ≤ C₁ + a + (a * ‖v‖ ^ (p - 1) - c₀ * ‖v‖ ^ p) := by linarith
      linarith [le_max_left (C₁ + a + a * (a / c₀) ^ (p - 1)) 0]
    exact hle.trans (le_mul_of_one_le_right (le_max_right _ _)
      (le_add_of_nonneg_right (sq_nonneg _)))

end CoerciveDrifts

/-! ### Section 3: Global pathwise additive-noise solutions and Grönwall well-posedness -/

section GlobalPathwiseSolutions

/-- A path `X : ℝ → EuclideanSpace ℝ (Fin d)` solves the global pathwise additive-noise integral
equation driven by `w` with drift `A` and initial state `x₀` if `X` is continuous on `[0, ∞)` and
satisfies `X t = x₀ + (∫ s in (0 : ℝ)..t, A (X s)) + (w t - w 0)` for every `t ≥ 0`. -/
def SolvesGlobalAdditivePath {d : ℕ} (A : Euc(d) → Euc(d)) (w : ℝ → Euc(d)) (x₀ : Euc(d))
    (X : ℝ → Euc(d)) : Prop :=
  ContinuousOn X (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → X t = x₀ + (∫ s in (0 : ℝ)..t, A (X s)) + (w t - w 0)

/-- Definitional unfolding of `ProbabilityTheory.SolvesGlobalAdditivePath`. -/
theorem solvesGlobalAdditivePath_def {d : ℕ} (A : Euc(d) → Euc(d)) (w : ℝ → Euc(d))
    (x₀ : Euc(d)) (X : ℝ → Euc(d)) :
    SolvesGlobalAdditivePath A w x₀ X = (ContinuousOn X (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → X t = x₀ + (∫ s in (0 : ℝ)..t, A (X s)) + (w t - w 0)) := by rfl

/-- Characterization of `ProbabilityTheory.SolvesGlobalAdditivePath`. -/
@[simp, grind =] theorem solvesGlobalAdditivePath_iff {d : ℕ} {A : Euc(d) → Euc(d)}
    {w : ℝ → Euc(d)} {x₀ : Euc(d)} {X : ℝ → Euc(d)} :
    SolvesGlobalAdditivePath A w x₀ X ↔ ContinuousOn X (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → X t = x₀ + (∫ s in (0 : ℝ)..t, A (X s)) + (w t - w 0) := by rfl

/-- Continuity on `[0, ∞)` of any solution to `SolvesGlobalAdditivePath`. -/
theorem SolvesGlobalAdditivePath.continuousOn {d : ℕ} {A : Euc(d) → Euc(d)} {w : ℝ → Euc(d)}
    {x₀ : Euc(d)} {X : ℝ → Euc(d)} (hX : SolvesGlobalAdditivePath A w x₀ X) :
    ContinuousOn X (Set.Ici 0) := hX.1

/-- Integral identity at any `t ≥ 0` for a solution to `SolvesGlobalAdditivePath`. -/
theorem SolvesGlobalAdditivePath.eq_integral {d : ℕ} {A : Euc(d) → Euc(d)} {w : ℝ → Euc(d)}
    {x₀ : Euc(d)} {X : ℝ → Euc(d)} (hX : SolvesGlobalAdditivePath A w x₀ X) {t : ℝ}
    (ht : 0 ≤ t) : X t = x₀ + (∫ s in (0 : ℝ)..t, A (X s)) + (w t - w 0) := hX.2 t ht

/-- Initial condition `X 0 = x₀` for any solution to `SolvesGlobalAdditivePath`. -/
theorem SolvesGlobalAdditivePath.apply_zero {d : ℕ} {A : Euc(d) → Euc(d)} {w : ℝ → Euc(d)}
    {x₀ : Euc(d)} {X : ℝ → Euc(d)} (hX : SolvesGlobalAdditivePath A w x₀ X) : X 0 = x₀ := by
  simpa using hX.2 0 le_rfl

/-- Any solution of `SolvesGlobalAdditivePath` restricts to `SolvesAdditiveIntegralEqOn T` for
every horizon `T : ℝ`. -/
theorem SolvesGlobalAdditivePath.solvesAdditiveIntegralEqOn {d : ℕ} {A : Euc(d) → Euc(d)}
    {w : ℝ → Euc(d)} {x₀ : Euc(d)} {X : ℝ → Euc(d)} (hX : SolvesGlobalAdditivePath A w x₀ X)
    (T : ℝ) : SolvesAdditiveIntegralEqOn T A w x₀ X :=
  solvesAdditiveIntegralEqOn_iff.mpr ⟨hX.1.mono fun _ ht ↦ ht.1, fun t ht ↦ hX.2 t ht.1⟩

/-- **Quadratic Grönwall a priori energy bound**: if `X` solves `SolvesAdditiveIntegralEqOn T A`
driven by `w` from `x₀` on `[0, T]` with continuous `A`, `‖w s - w 0‖ ≤ Rw` on `[0, T]`, and
coercivity `inner ℝ (A (y + v)) y ≤ C * (1 + ‖y‖ ^ 2)` for `‖v‖ ≤ Rw`, then for `t ∈ [0, T]`,
`1 + ‖X t - (w t - w 0)‖ ^ 2 ≤ (1 + ‖x₀‖ ^ 2) * Real.exp (2 * C * t)`. -/
theorem one_add_norm_sub_sq_le_of_solvesAdditiveIntegralEqOn {d : ℕ} {T Rw C : ℝ}
    {A : Euc(d) → Euc(d)} (hA_cont : Continuous A) {w : ℝ → Euc(d)}
    (hw_bd : ∀ s ∈ Icc 0 T, ‖w s - w 0‖ ≤ Rw)
    (hcoer : ∀ y v : Euc(d), ‖v‖ ≤ Rw → inner ℝ (A (y + v)) y ≤ C * (1 + ‖y‖ ^ 2))
    {x₀ : Euc(d)} {X : ℝ → Euc(d)} (hX : SolvesAdditiveIntegralEqOn T A w x₀ X)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    1 + ‖X t - (w t - w 0)‖ ^ 2 ≤ (1 + ‖x₀‖ ^ 2) * Real.exp (2 * C * t) := by
  have ht0T : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨hX_cont, hX_eq⟩ := solvesAdditiveIntegralEqOn_iff.mp hX
  let X_ext : ℝ → Euc(d) := fun s ↦ X (projIcc 0 T ht0T s).1
  have hX_ext_cont : Continuous X_ext := hX_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun s ↦ (projIcc 0 T ht0T s).2)
  let Z : ℝ → Euc(d) := fun s ↦ x₀ + ∫ r in (0 : ℝ)..s, A (X_ext r)
  have hZ_eq : ∀ s ∈ Icc 0 T, Z s = X s - (w s - w 0) := fun s hs ↦ by
    have hcongr : ∫ r in (0 : ℝ)..s, A (X_ext r) = ∫ r in (0 : ℝ)..s, A (X r) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr; simp [X_ext, projIcc_of_mem ht0T ⟨hr.1, hr.2.trans hs.2⟩]
    dsimp only [Z]; rw [hcongr, hX_eq s hs]; abel
  have hZ_deriv : ∀ s : ℝ, HasDerivAt Z (A (X_ext s)) s := fun s ↦
    ((hA_cont.comp hX_ext_cont).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add x₀
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-2 * C * s) * (1 + ‖Z s‖ ^ 2)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (Real.exp (-2 * C * s) *
      (2 * inner ℝ (A (X_ext s)) (Z s) - 2 * C * (1 + ‖Z s‖ ^ 2))) s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * C * r))
        ((-2 * C) * Real.exp (-2 * C * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 * C)).exp
    convert hexp.mul ((hZ_deriv s).norm_sq.const_add 1) using 1
    rw [real_inner_comm (Z s) (A (X_ext s))]; ring
  have hψ_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt) (fun s hs ↦ by
      have hsIcc := interior_subset hs
      have hX_s : X_ext s = X s := by simp [X_ext, projIcc_of_mem ht0T hsIcc]
      have hZ_s := hZ_eq s hsIcc; have hco := hcoer (Z s) (w s - w 0) (hw_bd s hsIcc)
      rw [show Z s + (w s - w 0) = X s by rw [hZ_s]; abel, ← hX_s] at hco
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  have hψ_le : ψ t ≤ ψ 0 := hψ_anti ⟨le_rfl, ht0T⟩ ht ht.1
  have hψ0 : ψ 0 = 1 + ‖x₀‖ ^ 2 := by simp [ψ, Z]
  rw [hψ0] at hψ_le
  have hmul := mul_le_mul_of_nonneg_left hψ_le (Real.exp_pos (2 * C * t)).le
  have hcancel : Real.exp (2 * C * t) * ψ t = 1 + ‖Z t‖ ^ 2 := by
    dsimp only [ψ]
    rw [← mul_assoc, ← Real.exp_add, show 2 * C * t + -2 * C * t = 0 by ring, Real.exp_zero,
      one_mul]
  rwa [hcancel, hZ_eq t ht, mul_comm (Real.exp (2 * C * t))] at hmul

/-- **Pathwise uniqueness on `[0, T]`** for solutions to `SolvesAdditiveIntegralEqOn T A w x₀`
under local Lipschitzness of `A` on closed balls, proved by clamping to a ball enclosing both
trajectories and applying `eqOn_of_solvesAdditiveIntegralEqOn`. -/
theorem eqOn_of_solvesAdditiveIntegralEqOn_of_locLipschitz {d : ℕ} {T : ℝ} {A : Euc(d) → Euc(d)}
    (hA_loc : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, ‖A x - A y‖ ≤ K * ‖x - y‖)
    {w : ℝ → Euc(d)} {x₀ : Euc(d)} {X₁ X₂ : ℝ → Euc(d)}
    (hX₁ : SolvesAdditiveIntegralEqOn T A w x₀ X₁)
    (hX₂ : SolvesAdditiveIntegralEqOn T A w x₀ X₂) : EqOn X₁ X₂ (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (solvesAdditiveIntegralEqOn_iff.mp hX₁).1
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (solvesAdditiveIntegralEqOn_iff.mp hX₂).1
    let R : ℝ := max (max M₁ M₂) 0
    obtain ⟨K, hK, hball⟩ := hA_loc R (le_max_right _ _)
    have hlip := lipschitzWith_clampedDrift (le_max_right _ _) hK hball
    have hsol : ∀ {X : ℝ → Euc(d)}, SolvesAdditiveIntegralEqOn T A w x₀ X →
        (∀ s ∈ Icc 0 T, ‖X s‖ ≤ R) → SolvesAdditiveIntegralEqOn T (clampedDrift R A) w x₀ X :=
      fun {X} hX hbd ↦ by
        rw [solvesAdditiveIntegralEqOn_iff] at hX ⊢
        refine ⟨hX.1, fun t ht ↦ ?_⟩
        have hc : ∫ s in (0 : ℝ)..t, clampedDrift R A (X s) = ∫ s in (0 : ℝ)..t, A (X s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht.1] at hs
            exact clampedDrift_of_norm_le A (hbd s ⟨hs.1, hs.2.trans ht.2⟩)
        rw [hc, hX.2 t ht]
    exact eqOn_of_solvesAdditiveIntegralEqOn K.toNNReal.coe_nonneg hlip.continuous hlip.norm_sub_le
      (hsol hX₁ fun s hs ↦ (hM₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (hsol hX₂ fun s hs ↦ (hM₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · rw [Icc_eq_empty hT]; exact eqOn_empty _ _

/-- **Global pathwise uniqueness on `[0, ∞)`** for `SolvesGlobalAdditivePath` under local
Lipschitzness of `A` on closed balls. -/
theorem eqOn_of_solvesGlobalAdditivePath_of_locLipschitz {d : ℕ} {A : Euc(d) → Euc(d)}
    (hA_loc : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, ‖A x - A y‖ ≤ K * ‖x - y‖)
    {w : ℝ → Euc(d)} {x₀ : Euc(d)} {X₁ X₂ : ℝ → Euc(d)}
    (hX₁ : SolvesGlobalAdditivePath A w x₀ X₁) (hX₂ : SolvesGlobalAdditivePath A w x₀ X₂) :
    EqOn X₁ X₂ (Set.Ici 0) := fun t ht ↦
  eqOn_of_solvesAdditiveIntegralEqOn_of_locLipschitz hA_loc
    (hX₁.solvesAdditiveIntegralEqOn t) (hX₂.solvesAdditiveIntegralEqOn t) ⟨ht, le_rfl⟩

private lemma exists_solvesAdditiveIntegralEqOn_nat {d : ℕ} {A : Euc(d) → Euc(d)}
    (hA : IsLocLipschitzCoerciveDrift A) {w : ℝ → Euc(d)} (hw : ContinuousOn w (Set.Ici 0))
    (x₀ : Euc(d)) (N : ℕ) :
    ∃ X : ℝ → Euc(d), Continuous X ∧ SolvesAdditiveIntegralEqOn (N : ℝ) A w x₀ X := by
  let w_ext : ℝ → Euc(d) := fun s ↦ w (max 0 s)
  have hw_ext : Continuous w_ext :=
    hw.comp_continuous (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)
  have hw_eq : ∀ s : ℝ, 0 ≤ s → w_ext s = w s := fun s hs ↦ by simp [w_ext, max_eq_right hs]
  obtain ⟨Rw₀, hRw₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (N : ℝ))).exists_bound_of_continuousOn
    (hw_ext.sub continuous_const).continuousOn
  let Rw : ℝ := max Rw₀ 0
  have hw_bd : ∀ s ∈ Icc (0 : ℝ) (N : ℝ), ‖w_ext s - w_ext 0‖ ≤ Rw := fun s hs ↦
    (hRw₀ s hs).trans (le_max_left _ _)
  obtain ⟨C, hC, hcoer⟩ := hA.2 Rw (le_max_right _ _)
  let Y_bd : ℝ := √((1 + ‖x₀‖ ^ 2) * Real.exp (2 * C * (N : ℝ)))
  have hx₀_le_Y : ‖x₀‖ ≤ Y_bd := Real.le_sqrt_of_sq_le <|
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  let R : ℝ := Y_bd + Rw + 1
  obtain ⟨K, hK, hball⟩ := hA.1 R (by positivity)
  let A_R := clampedDrift R A
  have hlip : LipschitzWith K.toNNReal A_R := lipschitzWith_clampedDrift (by positivity) hK hball
  let X_R : ℝ → Euc(d) := pathwiseFlow A_R w_ext x₀
  have hXR_cont : Continuous X_R := continuous_pathwiseFlow A_R hw_ext x₀
  let E : Set ℝ := {t ∈ Icc (0 : ℝ) (N : ℝ) | R ≤ ‖X_R t‖}
  have hE_empty : ¬ E.Nonempty := fun hne ↦ by
    have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1.1⟩
    let τ : ℝ := sInf E
    have hτ_mem : τ ∈ E :=
      (isClosed_Icc.inter (isClosed_le continuous_const hXR_cont.norm)).csInf_mem hne hE_bdd
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦ by
      have hge := hτ_mem.2; rw [← h0] at hge; dsimp only [X_R] at hge
      rw [pathwiseFlow_zero] at hge
      linarith [Real.sqrt_nonneg ((1 + ‖x₀‖ ^ 2) * Real.exp (2 * C * N)), le_max_right Rw₀ 0]
    have h_lt_R : ∀ s ∈ Ico (0 : ℝ) τ, ‖X_R s‖ < R := fun s hs ↦ by
      by_contra! hsR; exact (notMem_of_lt_csInf hs.2 hE_bdd) ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hsR⟩
    have hτ_le_R : ‖X_R τ‖ ≤ R :=
      (isClosed_le hXR_cont.norm continuous_const).closure_subset_iff.mpr
        (fun s hs ↦ (h_lt_R s hs).le) (by rw [closure_Ico hτ_pos.ne]; exact ⟨hτ_pos.le, le_rfl⟩)
    have hsol_τ : SolvesAdditiveIntegralEqOn τ A w_ext x₀ X_R := by
      have hflow := solvesAdditiveIntegralEqOn_pathwiseFlow τ hlip hw_ext x₀
      rw [solvesAdditiveIntegralEqOn_iff] at hflow ⊢
      refine ⟨hflow.1, fun t ht ↦ ?_⟩
      have hcongr : ∫ s in (0 : ℝ)..t, A (X_R s) = ∫ s in (0 : ℝ)..t, A_R (X_R s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs
          rcases eq_or_lt_of_le (hs.2.trans ht.2) with rfl | hlt
          · exact (clampedDrift_of_norm_le A hτ_le_R).symm
          · exact (clampedDrift_of_norm_le A (h_lt_R s ⟨hs.1, hlt⟩).le).symm
      rw [hcongr]; exact hflow.2 t ht
    have hgr := one_add_norm_sub_sq_le_of_solvesAdditiveIntegralEqOn hA.continuous
      (fun s hs ↦ hw_bd s ⟨hs.1, hs.2.trans hτ_mem.1.2⟩) hcoer hsol_τ ⟨hτ_mem.1.1, le_rfl⟩
    have hsq_le : ‖X_R τ - (w_ext τ - w_ext 0)‖ ^ 2 ≤ Y_bd ^ 2 :=
      (by linarith : ‖X_R τ - (w_ext τ - w_ext 0)‖ ^ 2 ≤
        (1 + ‖x₀‖ ^ 2) * Real.exp (2 * C * τ)).trans <| by
        rw [Real.sq_sqrt (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hτ_mem.1.2 (by positivity))) (by positivity)
    have hnorm_sub : ‖X_R τ - (w_ext τ - w_ext 0)‖ ≤ Y_bd :=
      le_of_sq_le_sq (by simpa only [sq] using hsq_le) (Real.sqrt_nonneg _)
    have htri := norm_add_le (X_R τ - (w_ext τ - w_ext 0)) (w_ext τ - w_ext 0)
    rw [sub_add_cancel] at htri; linarith [hτ_mem.2, hw_bd τ hτ_mem.1]
  have h_all_le : ∀ t ∈ Icc (0 : ℝ) (N : ℝ), ‖X_R t‖ ≤ R := fun t ht ↦ by
    by_contra! hgt; exact hE_empty ⟨t, ht, hgt.le⟩
  refine ⟨X_R, hXR_cont, solvesAdditiveIntegralEqOn_iff.mpr ⟨hXR_cont.continuousOn, fun t ht ↦ ?_⟩⟩
  have hflow := (solvesAdditiveIntegralEqOn_iff.mp
    (solvesAdditiveIntegralEqOn_pathwiseFlow (N : ℝ) hlip hw_ext x₀)).2 t ht
  have hcongr : ∫ s in (0 : ℝ)..t, A (X_R s) = ∫ s in (0 : ℝ)..t, A_R (X_R s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      exact (clampedDrift_of_norm_le A (h_all_le s ⟨hs.1, hs.2.trans ht.2⟩)).symm
  rw [hcongr, ← hw_eq t ht.1, ← hw_eq 0 le_rfl]; exact hflow

private def horizonCoercivePath {d : ℕ} {A : Euc(d) → Euc(d)}
    (hA : IsLocLipschitzCoerciveDrift A) {w : ℝ → Euc(d)} (hw : ContinuousOn w (Set.Ici 0))
    (x₀ : Euc(d)) (N : ℕ) : ℝ → Euc(d) := (exists_solvesAdditiveIntegralEqOn_nat hA hw x₀ N).choose

private lemma horizonCoercivePath_eq_of_le {d : ℕ} {A : Euc(d) → Euc(d)}
    (hA : IsLocLipschitzCoerciveDrift A) {w : ℝ → Euc(d)} (hw : ContinuousOn w (Set.Ici 0))
    (x₀ : Euc(d)) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (N₁ : ℝ)) :
    horizonCoercivePath hA hw x₀ N₁ t = horizonCoercivePath hA hw x₀ N₂ t := by
  have hsol₁ := (exists_solvesAdditiveIntegralEqOn_nat hA hw x₀ N₁).choose_spec.2
  have hsol₂ := (exists_solvesAdditiveIntegralEqOn_nat hA hw x₀ N₂).choose_spec.2
  have hsol₂' : SolvesAdditiveIntegralEqOn (N₁ : ℝ) A w x₀ (horizonCoercivePath hA hw x₀ N₂) := by
    rw [solvesAdditiveIntegralEqOn_iff] at hsol₂ ⊢
    have hN' : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hN
    exact ⟨hsol₂.1.mono (Icc_subset_Icc_right hN'), fun s hs ↦ hsol₂.2 s ⟨hs.1, hs.2.trans hN'⟩⟩
  exact eqOn_of_solvesAdditiveIntegralEqOn_of_locLipschitz hA.1 hsol₁ hsol₂' ht

/-- Canonical global continuous pathwise solution to
`X t = x₀ + (∫ s in (0 : ℝ)..t, A (X s)) + (w t - w 0)` (`t ≥ 0`) for locally Lipschitz coercive
`A` and `w` continuous on `[0, ∞)` (extended constantly to `x₀` for `t < 0`, and defaulting to
`x₀ + (w (max 0 t) - w 0)` outside that domain). -/
def coerciveAdditivePath {d : ℕ} (A : Euc(d) → Euc(d)) (w : ℝ → Euc(d)) (x₀ : Euc(d))
    (t : ℝ) : Euc(d) := by
  classical
  exact if h : IsLocLipschitzCoerciveDrift A ∧ ContinuousOn w (Set.Ici 0) then
    horizonCoercivePath h.1 h.2 x₀ (⌈max t 0⌉₊ + 1) (max 0 t) else x₀ + (w (max 0 t) - w 0)

private lemma coerciveAdditivePath_eq_horizon {d : ℕ} {A : Euc(d) → Euc(d)}
    (hA : IsLocLipschitzCoerciveDrift A) {w : ℝ → Euc(d)} (hw : ContinuousOn w (Set.Ici 0))
    (x₀ : Euc(d)) {N : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (N : ℝ)) :
    coerciveAdditivePath A w x₀ t = horizonCoercivePath hA hw x₀ N t := by
  classical
  rw [coerciveAdditivePath, dite_eq_left_of_eq_true (eq_true ⟨hA, hw⟩), max_eq_right ht.1]
  let N_t : ℕ := ⌈max t 0⌉₊ + 1
  have ht_Nt : t ≤ (N_t : ℝ) := by
    dsimp only [N_t]; push_cast; linarith [le_max_left t 0, Nat.le_ceil (max t 0)]
  rcases le_total N_t N with hle | hle
  · exact horizonCoercivePath_eq_of_le hA hw x₀ hle ⟨ht.1, ht_Nt⟩
  · exact (horizonCoercivePath_eq_of_le hA hw x₀ hle ht).symm

/-- Global sample-path continuity of `coerciveAdditivePath A w x₀` on `ℝ` whenever `w` is
continuous on `[0, ∞)`. -/
theorem continuous_coerciveAdditivePath {d : ℕ} (A : Euc(d) → Euc(d)) {w : ℝ → Euc(d)}
    (hw : ContinuousOn w (Set.Ici 0)) (x₀ : Euc(d)) : Continuous (coerciveAdditivePath A w x₀) := by
  classical
  by_cases hA : IsLocLipschitzCoerciveDrift A
  · rw [continuous_iff_continuousAt]; intro t₀
    let N : ℕ := ⌈|t₀| + 1⌉₊ + 1
    have hN_gt : |t₀| + 1 ≤ (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil (|t₀| + 1)]
    have hev : coerciveAdditivePath A w x₀ =ᶠ[𝓝 t₀]
        fun s ↦ horizonCoercivePath hA hw x₀ N (max 0 s) := by
      filter_upwards [Iio_mem_nhds (by linarith [le_abs_self t₀] : t₀ < |t₀| + 1)] with s hs
      have hs_mem : max 0 s ∈ Icc (0 : ℝ) (N : ℝ) :=
        ⟨le_max_left 0 s, max_le (by positivity) (hs.le.trans hN_gt)⟩
      rcases le_total 0 s with hs0 | hs0
      · rw [max_eq_right hs0] at hs_mem ⊢; exact coerciveAdditivePath_eq_horizon hA hw x₀ hs_mem
      · rw [coerciveAdditivePath, dite_eq_left_of_eq_true (eq_true ⟨hA, hw⟩),
          max_eq_left hs0, max_eq_right hs0, Nat.ceil_zero, zero_add]
        exact horizonCoercivePath_eq_of_le hA hw x₀ (Nat.le_add_left 1 _) (by simp)
    exact ((exists_solvesAdditiveIntegralEqOn_nat hA hw x₀ N).choose_spec.1.comp
      (continuous_const.max continuous_id)).continuousAt.congr hev.symm
  · have heq : coerciveAdditivePath A w x₀ = fun t ↦ x₀ + (w (max 0 t) - w 0) := by
      ext t
      rw [coerciveAdditivePath, dite_eq_right_of_eq_false (eq_false (not_and_of_not_left _ hA))]
    rw [heq]
    exact continuous_const.add ((hw.comp_continuous (continuous_const.max continuous_id)
      (fun _ ↦ le_max_left 0 _)).sub continuous_const)

/-- Initial condition `coerciveAdditivePath A w x₀ 0 = x₀`. -/
@[simp, grind =] theorem coerciveAdditivePath_zero {d : ℕ} (A : Euc(d) → Euc(d)) (w : ℝ → Euc(d))
    (x₀ : Euc(d)) : coerciveAdditivePath A w x₀ 0 = x₀ := by
  classical
  by_cases h : IsLocLipschitzCoerciveDrift A ∧ ContinuousOn w (Set.Ici 0)
  · rw [coerciveAdditivePath_eq_horizon h.1 h.2 x₀ (N := 1) ⟨le_rfl, by norm_num⟩]
    exact (exists_solvesAdditiveIntegralEqOn_nat h.1 h.2 x₀ 1).choose_spec.2.apply_zero
      (by norm_num)
  · rw [coerciveAdditivePath, dite_eq_right_of_eq_false (eq_false h)]; simp

/-- For locally Lipschitz coercive `A` and continuous `w` on `[0, ∞)`, `coerciveAdditivePath A w x₀`
solves `SolvesGlobalAdditivePath A w x₀`. -/
theorem solvesGlobalAdditivePath_coerciveAdditivePath {d : ℕ} {A : Euc(d) → Euc(d)}
    (hA : IsLocLipschitzCoerciveDrift A) {w : ℝ → Euc(d)} (hw : ContinuousOn w (Set.Ici 0))
    (x₀ : Euc(d)) : SolvesGlobalAdditivePath A w x₀ (coerciveAdditivePath A w x₀) := by
  refine ⟨(continuous_coerciveAdditivePath A hw x₀).continuousOn, fun t ht ↦ ?_⟩
  let N : ℕ := ⌈t⌉₊ + 1
  have htN : t ∈ Icc (0 : ℝ) (N : ℝ) := ⟨ht, by dsimp only [N]; push_cast; linarith [Nat.le_ceil t]⟩
  have hcongr : ∫ s in (0 : ℝ)..t, A (coerciveAdditivePath A w x₀ s) =
      ∫ s in (0 : ℝ)..t, A (horizonCoercivePath hA hw x₀ N s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      rw [coerciveAdditivePath_eq_horizon hA hw x₀ ⟨hs.1, hs.2.trans htN.2⟩]
  rw [coerciveAdditivePath_eq_horizon hA hw x₀ htN, hcongr]
  exact (solvesAdditiveIntegralEqOn_iff.mp
    (exists_solvesAdditiveIntegralEqOn_nat hA hw x₀ N).choose_spec.2).2 t htN

/-- **Global pathwise existence and uniqueness under locally Lipschitz coercive drift**:
for any `IsLocLipschitzCoerciveDrift A`, `w` continuous on `[0, ∞)`, and `x₀`, there exists a
globally continuous path `X` solving `SolvesGlobalAdditivePath A w x₀ X`, and every solution `Y` of
`SolvesGlobalAdditivePath A w x₀ Y` coincides with `X` on `[0, ∞)`. -/
theorem existsUnique_solvesGlobalAdditivePath_of_isLocLipschitzCoerciveDrift {d : ℕ}
    {A : Euc(d) → Euc(d)} (hA : IsLocLipschitzCoerciveDrift A) {w : ℝ → Euc(d)}
    (hw : ContinuousOn w (Set.Ici 0)) (x₀ : Euc(d)) :
    ∃ X : ℝ → Euc(d), Continuous X ∧ SolvesGlobalAdditivePath A w x₀ X ∧
        ∀ Y, SolvesGlobalAdditivePath A w x₀ Y → EqOn Y X (Set.Ici 0) :=
  ⟨coerciveAdditivePath A w x₀, continuous_coerciveAdditivePath A hw x₀,
    solvesGlobalAdditivePath_coerciveAdditivePath hA hw x₀,
    fun _ hY ↦ eqOn_of_solvesGlobalAdditivePath_of_locLipschitz hA.1 hY
      (solvesGlobalAdditivePath_coerciveAdditivePath hA hw x₀)⟩
end GlobalPathwiseSolutions
/-! ### Section 4: Filtered probability space lifting and adapted global SDE solutions -/
section FilteredProbabilitySpace

/-- A process `X : ℝ → Ω → EuclideanSpace ℝ (Fin d)` is a **global additive-noise SDE solution**
with respect to a filtration `ℱ : Filtration ℝ≥0 mΩ`, drift `A`, diffusion matrix `σ`, driving
process `W`, and initial state `X₀` if `X` restricted to `ℝ≥0` is `StronglyAdapted ℱ`, every
sample path is continuous on `[0, ∞)`, and
`X t ω = X₀ ω + (∫ s in (0 : ℝ)..t, A (X s ω)) + Matrix.toEuclideanLin σ (W t ω)` holds for all
`t ≥ 0` and all `ω`. -/
def IsGlobalAdditiveSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (A : Euc(d) → Euc(d)) (σ : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → Euc(m)) (X₀ : Ω → Euc(d)) (X : ℝ → Ω → Euc(d)) : Prop :=
  StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ X (t : ℝ) ω) ∧
    (∀ ω, ContinuousOn (fun t ↦ X t ω) (Set.Ici 0)) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ ω,
      X t ω = X₀ ω + (∫ s in (0 : ℝ)..t, A (X s ω)) + Matrix.toEuclideanLin σ (W t ω)

/-- Definitional unfolding of `ProbabilityTheory.IsGlobalAdditiveSDESolution`. -/
theorem isGlobalAdditiveSDESolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (A : Euc(d) → Euc(d)) (σ : Matrix (Fin d) (Fin m) ℝ)
    (W : ℝ → Ω → Euc(m)) (X₀ : Ω → Euc(d)) (X : ℝ → Ω → Euc(d)) :
    IsGlobalAdditiveSDESolution ℱ A σ W X₀ X = (StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ X (t : ℝ) ω) ∧
      (∀ ω, ContinuousOn (fun t ↦ X t ω) (Set.Ici 0)) ∧ ∀ t : ℝ, 0 ≤ t → ∀ ω,
        X t ω = X₀ ω + (∫ s in (0 : ℝ)..t, A (X s ω)) + Matrix.toEuclideanLin σ (W t ω)) := by rfl

/-- Characterization of `ProbabilityTheory.IsGlobalAdditiveSDESolution`. -/
@[simp, grind =] theorem isGlobalAdditiveSDESolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d m : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {A : Euc(d) → Euc(d)} {σ : Matrix (Fin d) (Fin m) ℝ}
    {W : ℝ → Ω → Euc(m)} {X₀ : Ω → Euc(d)} {X : ℝ → Ω → Euc(d)} :
    IsGlobalAdditiveSDESolution ℱ A σ W X₀ X ↔ StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ X (t : ℝ) ω) ∧
      (∀ ω, ContinuousOn (fun t ↦ X t ω) (Set.Ici 0)) ∧ ∀ t : ℝ, 0 ≤ t → ∀ ω,
        X t ω = X₀ ω + (∫ s in (0 : ℝ)..t, A (X s ω)) + Matrix.toEuclideanLin σ (W t ω) := by rfl

/-- Every sample path of a global additive-noise SDE solution driven by a process with `W 0 ω = 0`
satisfies `SolvesGlobalAdditivePath`. -/
theorem IsGlobalAdditiveSDESolution.toSolvesGlobalAdditivePath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d m : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {A : Euc(d) → Euc(d)} {σ : Matrix (Fin d) (Fin m) ℝ}
    {W : ℝ → Ω → Euc(m)} {X₀ : Ω → Euc(d)} {X : ℝ → Ω → Euc(d)}
    (hX : IsGlobalAdditiveSDESolution ℱ A σ W X₀ X) (hW0 : ∀ ω, W 0 ω = 0) (ω : Ω) :
    SolvesGlobalAdditivePath A (fun s ↦ Matrix.toEuclideanLin σ (W s ω)) (X₀ ω)
      (fun s ↦ X s ω) :=
  solvesGlobalAdditivePath_iff.mpr
    ⟨hX.2.1 ω, fun t ht ↦ by simpa [hW0 ω] using hX.2.2 t ht ω⟩

private def picardLipSDE {Ω : Type*} {d m : ℕ} (f : Euc(d) → Euc(d))
    (σ : Matrix (Fin d) (Fin m) ℝ) (W : ℝ → Ω → Euc(m)) (X₀ : Ω → Euc(d)) :
    ℕ → ℝ≥0 → Ω → Euc(d)
  | 0 => fun _ ω ↦ X₀ ω
  | n + 1 => fun t ω ↦
      X₀ ω + (∫ s in (0 : ℝ)..(t : ℝ), f (picardLipSDE f σ W X₀ n s.toNNReal ω)) +
        Matrix.toEuclideanLin σ (W (t : ℝ) ω)

private lemma continuous_picardLipSDE {Ω : Type*} {d m : ℕ} {f : Euc(d) → Euc(d)}
    (hf : Continuous f) (σ : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (X₀ : Ω → Euc(d)) (ω : Ω) :
    ∀ n : ℕ, Continuous (fun t : ℝ≥0 ↦ picardLipSDE f σ W X₀ n t ω)
  | 0 => continuous_const
  | n + 1 => by
    have hcomp : Continuous (fun s : ℝ ↦ f (picardLipSDE f σ W X₀ n s.toNNReal ω)) :=
      hf.comp ((continuous_picardLipSDE hf σ hW_cont X₀ ω n).comp continuous_real_toNNReal)
    have hprim := (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hcomp.intervalIntegrable a b) 0).comp NNReal.continuous_coe
    exact (continuous_const.add hprim).add
      ((Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp
        ((hW_cont ω).comp NNReal.continuous_coe))

private lemma stronglyAdapted_picardLipSDE {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {f : Euc(d) → Euc(d)} (hf : Continuous f)
    (σ : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω))
    {X₀ : Ω → Euc(d)} (hX₀ : Measurable[ℱ 0] X₀) :
    ∀ n : ℕ, StronglyAdapted ℱ (picardLipSDE f σ W X₀ n)
  | 0 => fun t ↦ hX₀.stronglyMeasurable.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))
  | n + 1 => by
    have ih := stronglyAdapted_picardLipSDE hf σ hW_cont hW_adap hX₀ n
    have hprog : IsStronglyProgressive ℱ (fun s ω ↦ f (picardLipSDE f σ W X₀ n s ω)) :=
      (show StronglyAdapted ℱ (fun s ω ↦ f (picardLipSDE f σ W X₀ n s ω)) from
        fun s ↦ hf.comp_stronglyMeasurable (ih s)).isStronglyProgressive_of_isRightContinuous
        fun ω ↦ (hf.comp (continuous_picardLipSDE hf σ hW_cont X₀ ω n)).isRightContinuous
    intro t
    exact ((hX₀.stronglyMeasurable.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))).add
      (hprog.stronglyAdapted_timeIntegral t)).add
      ((Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp_stronglyMeasurable
        (hW_adap t))

private lemma norm_picardLipSDE_sub_le {Ω : Type*} {d m : ℕ} {f : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hf : LipschitzWith K f) (σ : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)}
    (hW0 : ∀ ω, W 0 ω = 0) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (X₀ : Ω → Euc(d)) (ω : Ω) {T : ℝ} {M : ℝ} (hM : ∀ s ∈ Icc 0 T,
      ‖pathwiseFlow f (fun r ↦ Matrix.toEuclideanLin σ (W r ω)) (X₀ ω) s - X₀ ω‖ ≤ M) :
    ∀ (n : ℕ) {s : ℝ}, s ∈ Icc 0 T →
      ‖picardLipSDE f σ W X₀ n s.toNNReal ω -
          pathwiseFlow f (fun r ↦ Matrix.toEuclideanLin σ (W r ω)) (X₀ ω) s‖ ≤
        M * ((K : ℝ) * s) ^ n / (n.factorial : ℝ) := by
  let Bw : ℝ → Euc(d) := fun r ↦ Matrix.toEuclideanLin σ (W r ω)
  have hBw_cont : Continuous Bw :=
    (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp (hW_cont ω)
  have hBw0 : Bw 0 = 0 := by simp [Bw, hW0 ω]
  let X : ℝ → Euc(d) := pathwiseFlow f Bw (X₀ ω)
  have hX_cont : Continuous X := continuous_pathwiseFlow f hBw_cont (X₀ ω)
  intro n; induction n with
  | zero => intro s hs; simpa [picardLipSDE, norm_sub_rev] using hM s hs
  | succ n ih =>
    intro s hs
    have hi_pic : IntervalIntegrable
        (fun r : ℝ ↦ f (picardLipSDE f σ W X₀ n r.toNNReal ω)) volume 0 s :=
      (hf.continuous.comp ((continuous_picardLipSDE hf.continuous σ hW_cont X₀ ω n).comp
        continuous_real_toNNReal)).intervalIntegrable 0 s
    have hi_X : IntervalIntegrable (fun r : ℝ ↦ f (X r)) volume 0 s :=
      (hf.continuous.comp hX_cont).intervalIntegrable 0 s
    have hdiff : picardLipSDE f σ W X₀ (n + 1) s.toNNReal ω - X s =
        ∫ r in (0 : ℝ)..s, (f (picardLipSDE f σ W X₀ n r.toNNReal ω) - f (X r)) := by
      have hXs := pathwiseFlow_eq_integral hf hBw_cont (X₀ ω) s; change X s = _ at hXs
      rw [picardLipSDE]; dsimp only
      rw [Real.coe_toNNReal s hs.1, hXs, hBw0, sub_zero]; dsimp only [Bw]
      rw [show (X₀ ω + (∫ r in (0 : ℝ)..s, f (picardLipSDE f σ W X₀ n r.toNNReal ω)) +
            Matrix.toEuclideanLin σ (W s ω)) -
          (X₀ ω + (∫ r in (0 : ℝ)..s, f (X r)) + Matrix.toEuclideanLin σ (W s ω)) =
          (∫ r in (0 : ℝ)..s, f (picardLipSDE f σ W X₀ n r.toNNReal ω)) -
            ∫ r in (0 : ℝ)..s, f (X r) by abel, ← intervalIntegral.integral_sub hi_pic hi_X]
    have hpow_int : ∫ r in (0 : ℝ)..s, r ^ n = s ^ (n + 1) / ((n : ℝ) + 1) := by
      have hd : ∀ r ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun u : ℝ ↦ u ^ (n + 1) / ((n : ℝ) + 1)) (r ^ n) r := fun r _ ↦ by
        convert (hasDerivAt_pow (n + 1) r).div_const ((n : ℝ) + 1) using 1
        push_cast; field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)]
      simpa only [zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.pow n).intervalIntegrable 0 s)
    have hint_le : ‖∫ r in (0 : ℝ)..s,
          (f (picardLipSDE f σ W X₀ n r.toNNReal ω) - f (X r))‖ ≤
        ∫ r in (0 : ℝ)..s, (K : ℝ) * (M * ((K : ℝ) * r) ^ n / (n.factorial : ℝ)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_
        ((by fun_prop : Continuous fun r : ℝ ↦
          (K : ℝ) * (M * ((K : ℝ) * r) ^ n / (n.factorial : ℝ))).intervalIntegrable 0 s)
      filter_upwards with r hr
      exact (hf.norm_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left (ih ⟨hr.1.le, hr.2.trans hs.2⟩) K.coe_nonneg)
    have hint_eq : ∫ r in (0 : ℝ)..s,
          (K : ℝ) * (M * ((K : ℝ) * r) ^ n / (n.factorial : ℝ)) =
        M * ((K : ℝ) * s) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [show (fun r : ℝ ↦ (K : ℝ) * (M * ((K : ℝ) * r) ^ n / (n.factorial : ℝ))) =
          fun r : ℝ ↦ ((K : ℝ) ^ (n + 1) * M / (n.factorial : ℝ)) * r ^ n from funext fun r ↦ by
            rw [mul_pow, pow_succ]; ring,
        intervalIntegral.integral_const_mul, hpow_int, Nat.factorial_succ]
      push_cast; field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
        (by positivity : (1 + (n : ℝ)) ≠ 0)]
      rw [mul_pow, pow_succ]; ring
    rw [hdiff]; exact hint_le.trans_eq hint_eq

/-- Strong `(ℱ t)`-adaptedness of `pathwiseFlow` driven by a continuous adapted Brownian-type path
and globally Lipschitz drift `f`, proved via Picard iteration. -/
theorem stronglyAdapted_pathwiseFlow {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {f : Euc(d) → Euc(d)} {K : ℝ≥0} (hf : LipschitzWith K f)
    (σ : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)} (hW0 : ∀ ω, W 0 ω = 0)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω))
    {X₀ : Ω → Euc(d)} (hX₀ : Measurable[ℱ 0] X₀) :
    StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦
      pathwiseFlow f (fun s ↦ Matrix.toEuclideanLin σ (W s ω)) (X₀ ω) (t : ℝ)) := by
  have had_pic := stronglyAdapted_picardLipSDE hf.continuous σ hW_cont hW_adap hX₀
  intro t; let : MeasurableSpace Ω := ℱ t
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ had_pic n t) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hBw_cont : Continuous (fun s ↦ Matrix.toEuclideanLin σ (W s ω)) :=
    (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp (hW_cont ω)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).exists_bound_of_continuousOn
    ((continuous_pathwiseFlow f hBw_cont (X₀ ω)).sub continuous_const).continuousOn
  have hzero : Tendsto (fun n : ℕ ↦ max M₀ 0 * ((K : ℝ) * (t : ℝ)) ^ n / (n.factorial : ℝ))
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (Real.summable_pow_div_factorial ((K : ℝ) * (t : ℝ))).tendsto_atTop_zero.const_mul (max M₀ 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  simpa only [Real.toNNReal_coe] using norm_picardLipSDE_sub_le hf σ hW0 hW_cont X₀ ω
    (fun s hs ↦ (hM₀ s hs).trans (le_max_left _ _)) n ⟨t.coe_nonneg, le_rfl⟩

/-- Canonical global additive-noise SDE solution driven by `(A, σ, W, X₀)`. -/
def coerciveAdditiveSDESolution {Ω : Type*} {d m : ℕ} (A : Euc(d) → Euc(d))
    (σ : Matrix (Fin d) (Fin m) ℝ) (W : ℝ → Ω → Euc(m)) (X₀ : Ω → Euc(d))
    (t : ℝ) (ω : Ω) : Euc(d) :=
  coerciveAdditivePath A (fun s ↦ Matrix.toEuclideanLin σ (W s ω)) (X₀ ω) t

/-- Definitional unfolding of `ProbabilityTheory.coerciveAdditiveSDESolution`. -/
theorem coerciveAdditiveSDESolution_def {Ω : Type*} {d m : ℕ} (A : Euc(d) → Euc(d))
    (σ : Matrix (Fin d) (Fin m) ℝ) (W : ℝ → Ω → Euc(m)) (X₀ : Ω → Euc(d)) :
    coerciveAdditiveSDESolution A σ W X₀ =
      fun t ω ↦ coerciveAdditivePath A (fun s ↦ Matrix.toEuclideanLin σ (W s ω)) (X₀ ω) t := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.coerciveAdditiveSDESolution`. -/
@[simp, grind =] theorem coerciveAdditiveSDESolution_apply {Ω : Type*} {d m : ℕ}
    (A : Euc(d) → Euc(d)) (σ : Matrix (Fin d) (Fin m) ℝ) (W : ℝ → Ω → Euc(m))
    (X₀ : Ω → Euc(d)) (t : ℝ) (ω : Ω) : coerciveAdditiveSDESolution A σ W X₀ t ω =
      coerciveAdditivePath A (fun s ↦ Matrix.toEuclideanLin σ (W s ω)) (X₀ ω) t := by rfl

/-- Sample-path continuity on `ℝ` of `coerciveAdditiveSDESolution A σ W X₀`. -/
theorem continuous_coerciveAdditiveSDESolution {Ω : Type*} {d m : ℕ} (A : Euc(d) → Euc(d))
    (σ : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (X₀ : Ω → Euc(d)) (ω : Ω) :
    Continuous (fun t ↦ coerciveAdditiveSDESolution A σ W X₀ t ω) :=
  continuous_coerciveAdditivePath A
    ((Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp (hW_cont ω)).continuousOn
    (X₀ ω)

/-- Strong `(ℱ t)`-adaptedness of `coerciveAdditiveSDESolution` under locally Lipschitz coercive
drift `A`, proven by exhausting sample paths with deterministic clamped `pathwiseFlow`s. -/
theorem stronglyAdapted_coerciveAdditiveSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {A : Euc(d) → Euc(d)} (hA : IsLocLipschitzCoerciveDrift A)
    (σ : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)} (hW0 : ∀ ω, W 0 ω = 0)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω))
    {X₀ : Ω → Euc(d)} (hX₀ : Measurable[ℱ 0] X₀) :
    StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ coerciveAdditiveSDESolution A σ W X₀ (t : ℝ) ω) := by
  have hclamp_ad : ∀ M : ℕ, StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦
      pathwiseFlow (clampedDrift (M : ℝ) A) (fun s ↦ Matrix.toEuclideanLin σ (W s ω)) (X₀ ω)
        (t : ℝ)) := fun M ↦ by
    obtain ⟨K, hK, hball⟩ := hA.1 (M : ℝ) (Nat.cast_nonneg M)
    exact stronglyAdapted_pathwiseFlow (lipschitzWith_clampedDrift (Nat.cast_nonneg M) hK hball)
      σ hW0 hW_cont hW_adap hX₀
  intro t
  let : MeasurableSpace Ω := ℱ t
  refine stronglyMeasurable_of_tendsto atTop (fun M ↦ hclamp_ad M t)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  let Bw : ℝ → Euc(d) := fun s ↦ Matrix.toEuclideanLin σ (W s ω)
  have hBw_cont : Continuous Bw :=
    (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp (hW_cont ω)
  let X : ℝ → Euc(d) := coerciveAdditivePath A Bw (X₀ ω)
  have hX_sol : SolvesGlobalAdditivePath A Bw (X₀ ω) X :=
    solvesGlobalAdditivePath_coerciveAdditivePath hA hBw_cont.continuousOn (X₀ ω)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).exists_bound_of_continuousOn
    (hX_sol.continuousOn.mono (fun _ ht ↦ ht.1))
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge B₀
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
  obtain ⟨K, hK, hball⟩ := hA.1 (M : ℝ) (Nat.cast_nonneg M)
  have hlip := lipschitzWith_clampedDrift (Nat.cast_nonneg M) hK hball
  have hsol_M : SolvesAdditiveIntegralEqOn (t : ℝ) (clampedDrift (M : ℝ) A) Bw (X₀ ω) X := by
    have ht_sol := hX_sol.solvesAdditiveIntegralEqOn (t : ℝ)
    rw [solvesAdditiveIntegralEqOn_iff] at ht_sol ⊢; refine ⟨ht_sol.1, fun r hr ↦ ?_⟩
    have hcongr : ∫ s in (0 : ℝ)..r, clampedDrift (M : ℝ) A (X s) = ∫ s in (0 : ℝ)..r, A (X s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.1] at hs
        exact clampedDrift_of_norm_le A ((hB₀ s ⟨hs.1, hs.2.trans hr.2⟩).trans
          (hM₀.trans (Nat.cast_le.mpr hM)))
    rw [hcongr]; exact ht_sol.2 r hr
  exact eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hlip hBw_cont hsol_M
    ⟨t.coe_nonneg, le_rfl⟩

/-- **Global existence and uniqueness on filtered probability spaces**: given a locally Lipschitz
coercive drift `A`, diffusion matrix `σ`, filtered standard multivariate Brownian motion
`(W, P, ℱ)`, and `ℱ 0`-measurable initial state `X₀`, there exists a globally continuous
process `X` solving `IsGlobalAdditiveSDESolution ℱ A σ W X₀ X`, and any other solution `Y` of
`IsGlobalAdditiveSDESolution ℱ A σ W X₀ Y` agrees with `X` at all `t ≥ 0` and all `ω`. -/
theorem existsUnique_isGlobalAdditiveSDESolution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {d m : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {A : Euc(d) → Euc(d)}
    (hA : IsLocLipschitzCoerciveDrift A) (σ : Matrix (Fin d) (Fin m) ℝ)
    {W : ℝ → Ω → Euc(m)} (hW : IsStandardBrownianVec W P)
    (hW_adap : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω))
    {X₀ : Ω → Euc(d)} (hX₀ : Measurable[ℱ 0] X₀) :
    ∃ X : ℝ → Ω → Euc(d), (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      IsGlobalAdditiveSDESolution ℱ A σ W X₀ X ∧
      ∀ Y, IsGlobalAdditiveSDESolution ℱ A σ W X₀ Y → ∀ t : ℝ, 0 ≤ t → ∀ ω, Y t ω = X t ω := by
  let X := coerciveAdditiveSDESolution A σ W X₀
  have hX_cont := continuous_coerciveAdditiveSDESolution A σ hW.continuous_path X₀
  have hX_sol : IsGlobalAdditiveSDESolution ℱ A σ W X₀ X := by
    refine isGlobalAdditiveSDESolution_iff.mpr ⟨stronglyAdapted_coerciveAdditiveSDESolution hA σ
      hW.init_zero hW.continuous_path hW_adap hX₀,
      fun ω ↦ (hX_cont ω).continuousOn, fun t ht ω ↦ ?_⟩
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin σ (W s ω)) :=
      (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp (hW.continuous_path ω)
    simpa [X, hW.init_zero ω] using
      (solvesGlobalAdditivePath_coerciveAdditivePath hA hBw.continuousOn (X₀ ω)).eq_integral ht
  exact ⟨X, hX_cont, hX_sol, fun Y hY t ht ω ↦ eqOn_of_solvesGlobalAdditivePath_of_locLipschitz hA.1
    (hY.toSolvesGlobalAdditivePath hW.init_zero ω)
    (hX_sol.toSolvesGlobalAdditivePath hW.init_zero ω) ht⟩

end FilteredProbabilitySpace

/-! ### Section 5: Generator Lyapunov criterion and cubic drift witnesses -/

section GeneratorLyapunovAndWitnesses

/-- Infinitesimal generator `(L V)(v) = inner ℝ (A v) (∇ V v) + D * Δ V v` of the additive-noise
SDE `dV_t = A(V_t) dt + √(2 D) dW_t` acting on `V : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def addNoiseGenerator {d : ℕ} (A : Euc(d) → Euc(d)) (D : ℝ) (V : Euc(d) → ℝ) (v : Euc(d)) : ℝ :=
  inner ℝ (A v) (∇ V v) + D * Δ V v

/-- Definitional unfolding of `ProbabilityTheory.addNoiseGenerator`. -/
theorem addNoiseGenerator_def {d : ℕ} (A : Euc(d) → Euc(d)) (D : ℝ) (V : Euc(d) → ℝ)
    (v : Euc(d)) : addNoiseGenerator A D V v = inner ℝ (A v) (∇ V v) + D * Δ V v := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.addNoiseGenerator`. -/
@[simp, grind =] theorem addNoiseGenerator_apply {d : ℕ} (A : Euc(d) → Euc(d)) (D : ℝ)
    (V : Euc(d) → ℝ) (v : Euc(d)) :
    addNoiseGenerator A D V v = inner ℝ (A v) (∇ V v) + D * Δ V v := by rfl

/-- Exact formula for `addNoiseGenerator A D` acting on the quadratic Lyapunov function
`V v = 1 + ‖v - U‖ ^ 2`:
`addNoiseGenerator A D (fun z ↦ 1 + ‖z - U‖ ^ 2) v = 2 * inner ℝ (A v) (v - U) + 2 * D * d`. -/
theorem addNoiseGenerator_one_add_norm_sq_sub {d : ℕ} (A : Euc(d) → Euc(d)) (D : ℝ)
    (U v : Euc(d)) :
    addNoiseGenerator A D (fun z ↦ (1 : ℝ) + ‖z - U‖ ^ 2) v =
      2 * inner ℝ (A v) (v - U) + 2 * D * (d : ℝ) := by
  have hgrad : ∇ (fun z : Euc(d) ↦ (1 : ℝ) + ‖z - U‖ ^ 2) v = (2 : ℝ) • (v - U) := by
    have hfd : HasFDerivAt (fun z : Euc(d) ↦ (1 : ℝ) + ‖z - U‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (v - U)) v := by
      refine (((hasFDerivAt_id v).sub_const U).norm_sq.const_add (1 : ℝ)).congr_fderiv ?_
      ext y; simp [two_smul]
    have hdual : (InnerProductSpace.toDual ℝ (Euc(d))).symm (innerSL ℝ (v - U)) = v - U := by
      apply (InnerProductSpace.toDual ℝ (Euc(d))).injective; ext y; simp
    rw [gradient, hfd.fderiv, map_smul, hdual]
  have hlap : Δ (fun z : Euc(d) ↦ (1 : ℝ) + ‖z - U‖ ^ 2) v = 2 * (d : ℝ) := by
    have hc2 : ContDiffAt ℝ 2 (fun z : Euc(d) ↦ ‖z - U‖ ^ 2) v :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
    rw [show (fun z : Euc(d) ↦ (1 : ℝ) + ‖z - U‖ ^ 2) =
      (fun _ ↦ (1 : ℝ)) + fun z ↦ ‖z - U‖ ^ 2 from rfl, contDiffAt_const.laplacian_add hc2]
    have hconst : Δ (fun _ : Euc(d) ↦ (1 : ℝ)) v = 0 := by rw [laplacian_const]; rfl
    have hshift : (fun z : Euc(d) ↦ ‖z - U‖ ^ 2) =
        fun z ↦ (fun y : Euc(d) ↦ ‖y‖ ^ 2) (z + (-U)) := by ext z; simp [sub_eq_add_neg]
    rw [hconst, zero_add, hshift,
      congrFun (TauCeti.laplacian_comp_add_right (fun y : Euc(d) ↦ ‖y‖ ^ 2) (-U)) v,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  rw [addNoiseGenerator_apply, hgrad, hlap, inner_smul_right]; ring

/-- **Khasminskii Lyapunov criterion under superlinear dissipativity**: if `0 ≤ c₀` and
`inner ℝ (A z) (z - U) ≤ C₁ - c₀ * ‖z - U‖ ^ p` globally, then the quadratic Lyapunov function
`V v = 1 + ‖v - U‖ ^ 2` satisfies `addNoiseGenerator A D V v ≤ a * V v` for an explicit `a > 0`. -/
theorem exists_addNoiseGenerator_le_of_superlinearDissipative {d : ℕ} (A : Euc(d) → Euc(d))
    (D : ℝ) (U : Euc(d)) {p c₀ C₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hdiss : ∀ z, inner ℝ (A z) (z - U) ≤ C₁ - c₀ * ‖z - U‖ ^ p) :
    ∃ a : ℝ, 0 < a ∧
      ∀ v, addNoiseGenerator A D (fun z ↦ 1 + ‖z - U‖ ^ 2) v ≤ a * (1 + ‖v - U‖ ^ 2) := by
  let a : ℝ := max (2 * C₁ + 2 * D * (d : ℝ)) 0 + 1
  refine ⟨a, by positivity, fun v ↦ ?_⟩
  rw [addNoiseGenerator_one_add_norm_sq_sub]
  have h1 : inner ℝ (A v) (v - U) ≤ C₁ := by
    have h := hdiss v; linarith [mul_nonneg hc₀ (Real.rpow_nonneg (norm_nonneg (v - U)) p)]
  have hconst : 2 * inner ℝ (A v) (v - U) + 2 * D * (d : ℝ) ≤ a := by
    dsimp only [a]; linarith [le_max_left (2 * C₁ + 2 * D * (d : ℝ)) 0]
  exact hconst.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))

/-- **Coercive cubic drift witness**: `A v = -(‖v‖ ^ 2) • v` satisfies
`IsLocLipschitzCoerciveDrift` in every dimension `d`. -/
theorem isLocLipschitzCoerciveDrift_neg_norm_sq_smul (d : ℕ) :
    IsLocLipschitzCoerciveDrift (fun v : Euc(d) ↦ -(‖v‖ ^ 2) • v) := by
  refine isLocLipschitzCoerciveDrift_of_contDiff_superlinearDissipative
    ((contDiff_id.norm_sq ℝ).neg.smul contDiff_id)
    ⟨0, 4, 1, 0, 1, by norm_num, zero_lt_one, le_rfl, zero_le_one, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [sub_zero, neg_smul, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ‖z‖ ^ (4 : ℝ) = ‖z‖ ^ 2 * ‖z‖ ^ 2 by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    linarith
  · rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg _), sub_zero, one_mul,
      show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith [show ‖z‖ ^ 2 * ‖z‖ = ‖z‖ ^ 3 by ring]

/-- Global pathwise existence and uniqueness for the coercive cubic drift `A v = -(‖v‖ ^ 2) • v`
for any continuous driving path on `[0, ∞)` and any initial state. -/
theorem existsUnique_solvesGlobalAdditivePath_neg_norm_sq_smul (d : ℕ) {w : ℝ → Euc(d)}
    (hw : ContinuousOn w (Set.Ici 0)) (x₀ : Euc(d)) :
    ∃ X : ℝ → Euc(d), Continuous X ∧ SolvesGlobalAdditivePath (fun v ↦ -(‖v‖ ^ 2) • v) w x₀ X ∧
      ∀ Y, SolvesGlobalAdditivePath (fun v ↦ -(‖v‖ ^ 2) • v) w x₀ Y → EqOn Y X (Set.Ici 0) :=
  existsUnique_solvesGlobalAdditivePath_of_isLocLipschitzCoerciveDrift
    (isLocLipschitzCoerciveDrift_neg_norm_sq_smul d) hw x₀

/-- Global filtered-SDE existence and uniqueness for the coercive cubic drift `-(‖v‖ ^ 2) • v`. -/
theorem existsUnique_isGlobalAdditiveSDESolution_neg_norm_sq_smul {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {d m : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
    (σ : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)} (hW : IsStandardBrownianVec W P)
    (hW_adap : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω))
    {X₀ : Ω → Euc(d)} (hX₀ : Measurable[ℱ 0] X₀) :
    ∃ X : ℝ → Ω → Euc(d), (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      IsGlobalAdditiveSDESolution ℱ (fun v ↦ -(‖v‖ ^ 2) • v) σ W X₀ X ∧
      ∀ Y, IsGlobalAdditiveSDESolution ℱ (fun v ↦ -(‖v‖ ^ 2) • v) σ W X₀ Y →
        ∀ t : ℝ, 0 ≤ t → ∀ ω, Y t ω = X t ω :=
  existsUnique_isGlobalAdditiveSDESolution (isLocLipschitzCoerciveDrift_neg_norm_sq_smul d) σ hW
    hW_adap hX₀

/-- **Non-coercive cubic blowup witness**: in any dimension `d ≥ 1` (`[NeZero d]`), the
repulsive cubic drift `A v = (‖v‖ ^ 2) • v` with zero driving noise `w = 0` and unit initial
state `x₀ = EuclideanSpace.single 0 1` admits no global solution on `[0, ∞)`. -/
theorem not_exists_solvesGlobalAdditivePath_pos_norm_sq_smul {d : ℕ} [NeZero d] :
    ¬ ∃ X : ℝ → Euc(d),
      SolvesGlobalAdditivePath (fun v ↦ (‖v‖ ^ 2) • v) 0 (EuclideanSpace.single 0 1) X := by
  rintro ⟨X, hX⟩
  let x₀ : Euc(d) := EuclideanSpace.single 0 1; let X_nn : ℝ → Euc(d) := fun s ↦ X (max 0 s)
  have hX_nn_cont : Continuous X_nn :=
    hX.continuousOn.comp_continuous (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)
  let Z : ℝ → Euc(d) := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, (‖X_nn s‖ ^ 2) • X_nn s
  have hZ_eq : ∀ t : ℝ, 0 ≤ t → Z t = X t := fun t ht ↦ by
    have hc : ∫ s in (0 : ℝ)..t, (‖X_nn s‖ ^ 2) • X_nn s = ∫ s in (0 : ℝ)..t, (‖X s‖ ^ 2) • X s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; simp [X_nn, max_eq_right hs.1]
    have hXt := hX.eq_integral ht; dsimp only [Z]; rw [hc]; simpa using hXt.symm
  have hZ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt Z ((‖Z t‖ ^ 2) • Z t) t := fun t ht ↦ by
    have hA_cont : Continuous fun s : ℝ ↦ (‖X_nn s‖ ^ 2) • X_nn s :=
      (hX_nn_cont.norm.pow 2).smul hX_nn_cont
    have hd := (hA_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀
    have heq : X_nn t = Z t := by dsimp only [X_nn]; rw [max_eq_right ht, hZ_eq t ht]
    rwa [heq] at hd
  let φ : ℝ → ℝ := fun t ↦ ‖Z t‖ ^ 2
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (2 * φ t ^ 2) t := fun t ht ↦ by
    have h1 := (hZ_deriv t ht.1).norm_sq
    rw [show 2 * inner ℝ (Z t) ((‖Z t‖ ^ 2) • Z t) = 2 * φ t ^ 2 by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]; dsimp only [φ]; ring] at h1
    exact h1
  have hφ0 : φ 0 = 1 := by simp [φ, Z, x₀]
  have hφ_ge_one : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ φ t := fun t ht ↦ hφ0.symm.le.trans <|
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ ↦ by positivity)) ⟨le_rfl, zero_le_one⟩ ht ht.1
  let G : ℝ → ℝ := fun t ↦ -(φ t)⁻¹
  have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G 2 t := by
    rw [uIcc_of_le zero_le_one]; intro t ht
    have hφ_pos := lt_of_lt_of_le zero_lt_one (hφ_ge_one t ht)
    have hneg := ((hφ_deriv t ht).inv hφ_pos.ne').neg
    rwa [show -(-(2 * φ t ^ 2) / φ t ^ 2) = 2 by field_simp [hφ_pos.ne']] at hneg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv intervalIntegrable_const
  have hint2 : ∫ _t in (0 : ℝ)..1, (2 : ℝ) = 2 := by simp
  have hG0 : G 0 = -1 := by simp [G, hφ0]
  have hG1_neg : G 1 < 0 :=
    neg_neg_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hφ_ge_one 1 ⟨zero_le_one, le_rfl⟩)))
  linarith

/-- Sharpness witness: in any dimension `d ≥ 1` (`[NeZero d]`), the repulsive cubic drift
`A v = (‖v‖ ^ 2) • v` fails `IsLocLipschitzCoerciveDrift`. -/
theorem not_isLocLipschitzCoerciveDrift_pos_norm_sq_smul {d : ℕ} [NeZero d] :
    ¬ IsLocLipschitzCoerciveDrift (fun v : Euc(d) ↦ (‖v‖ ^ 2) • v) := fun hA ↦
  let ⟨_, _, hsol, _⟩ := existsUnique_solvesGlobalAdditivePath_of_isLocLipschitzCoerciveDrift hA
    (w := 0) continuousOn_const (EuclideanSpace.single 0 1)
  not_exists_solvesGlobalAdditivePath_pos_norm_sq_smul ⟨_, hsol⟩

end GeneratorLyapunovAndWitnesses
end ProbabilityTheory
end
