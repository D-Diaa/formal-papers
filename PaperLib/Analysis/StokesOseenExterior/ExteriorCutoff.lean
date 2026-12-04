/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.RotSemigroup
public import PaperLib.Analysis.StokesOseenExterior.BoundaryStokes
public import PaperLib.Analysis.StokesOseenExterior.HarmonicDecay

import TauCeti.Analysis.Sobolev.CompactSupport

/-!
# Scaled Radial Cutoff and Whole-Space Exterior Oseen Cutoff Solution

This module constructs:
1. A scaled smooth radial cutoff `radialCutoff R x = b(‖x‖² / R²)` equal to `1` on
   `closedBall 0 R` and `0` outside `ball 0 (2 * R)`, with orthogonal gradient
   `(e₁ × x) · ∇(radialCutoff R) = 0` and `O(R⁻¹)` / `O(R⁻²)` derivative bounds.
2. The dyadic-shell integral bound for `‖z‖⁻²` on `ball 0 R` and elementary Young-type
   inequalities for `Lʳ` (`1 ≤ r`) pairings without Hölder conjugates.
3. The whole-space exterior cutoff solution `(u, π, F, d)` of the $\lambda = 0$ rotating
   Oseen system obtained from an exterior strong solution via `local_L2_regularity_truncatedDomain`
   and `exterior_harmonic_decay_complex`.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

lemma norm_proj_le_vec3C (v : Vec3C) (j : Fin 3) : ‖v j‖ ≤ ‖v‖ :=
  PiLp.norm_apply_le v j

lemma norm_proj_le_euclid3 (v : Euclid3) (j : Fin 3) : |v j| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j

lemma norm_sum_mul_vec3C_real_le (u : Vec3C) (w : Euclid3) :
    ‖∑ j : Fin 3, u j * (w j : ℂ)‖ ≤ 3 * ‖u‖ * ‖w‖ := by
  calc ‖∑ j : Fin 3, u j * (w j : ℂ)‖
      ≤ ∑ j : Fin 3, ‖u j * (w j : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖u‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (norm_proj_le_vec3C u j) (norm_proj_le_euclid3 w j)
          (abs_nonneg _) (norm_nonneg _)
    _ = 3 * ‖u‖ * ‖w‖ := by simp [Finset.sum_const]; ring

/-- Each coordinate of `x ↦ e₁ × x` is smooth on `ℝ³`. -/
lemma contDiff_crossE1Euclid3_apply (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦ crossE1Euclid3 x k) := by
  fin_cases k
  · simpa [crossE1Euclid3_zero] using contDiff_const
  · simpa [crossE1Euclid3_one] using
      (EuclideanSpace.proj (𝕜 := ℝ) 2 : Euclid3 →L[ℝ] ℝ).contDiff.neg
  · simpa [crossE1Euclid3_two] using
      (EuclideanSpace.proj (𝕜 := ℝ) 1 : Euclid3 →L[ℝ] ℝ).contDiff

lemma partialDerivReal_mul_eq {f g : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y ↦ f y * g y) x =
      partialDerivReal k f x * g x + f x * partialDerivReal k g x := by
  have hfd := (hf.differentiable (by simp) x).hasFDerivAt.fun_mul
    (hg.differentiable (by simp) x).hasFDerivAt
  rw [partialDerivReal_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDerivReal_apply]
  ring

lemma partialDerivReal_twice_mul_eq {f g : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (m : Fin 3) (x : Euclid3) :
    partialDerivReal m (partialDerivReal m (fun y ↦ f y * g y)) x =
      partialDerivReal m (partialDerivReal m f) x * g x +
        2 * partialDerivReal m f x * partialDerivReal m g x +
        f x * partialDerivReal m (partialDerivReal m g) x := by
  have h1 : partialDerivReal m (fun y ↦ f y * g y) =
      fun y ↦ partialDerivReal m f y * g y + f y * partialDerivReal m g y :=
    funext fun y ↦ partialDerivReal_mul_eq hf hg m y
  rw [h1]
  have hf1 : ContDiff ℝ ∞ (partialDerivReal m f) := contDiff_partialDerivReal m hf
  have hg1 : ContDiff ℝ ∞ (partialDerivReal m g) := contDiff_partialDerivReal m hg
  have hfd := ((hf1.mul hg).differentiable (by simp) x).hasFDerivAt.fun_add
    ((hf.mul hg1).differentiable (by simp) x).hasFDerivAt
  rw [partialDerivReal_apply, hfd.fderiv]
  simp only [add_apply, ← partialDerivReal_apply]
  rw [partialDerivReal_mul_eq hf1 hg m x, partialDerivReal_mul_eq hf hg1 m x]
  ring

lemma integrable_of_integrableOn_of_eq_zero_compl {E : Type*} [NormedAddCommGroup E]
    {K : Set Euclid3} (hK : MeasurableSet K) {f : Euclid3 → E}
    (hfK : IntegrableOn f K volume) (hzero : ∀ x ∉ K, f x = 0) :
    Integrable f volume := by
  have hEq : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hzero x hx]
  rw [← hEq, integrable_indicator_iff hK]
  exact hfK

lemma integrableOn_of_integrableOn_subset_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    {K Ω : Set Euclid3} (hK : MeasurableSet K) (hΩ : MeasurableSet Ω) (hsub : K ⊆ Ω)
    {f : Euclid3 → E} (hfK : IntegrableOn f K volume) (hzero : ∀ x ∉ K, f x = 0) :
    IntegrableOn f Ω volume := by
  have hEq : Ω.indicator f = K.indicator f := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx, hsub hx]
    · simp [hx, hzero x hx]
  change IntegrableOn f Ω volume
  rw [← integrable_indicator_iff hΩ, hEq, integrable_indicator_iff hK]
  exact hfK

/-! ### Section 1: Scaled Smooth Radial Cutoff -/

section RadialCutoff

/-- Unit one-dimensional smooth bump equal to `1` on `[-1, 1]` and `0` outside `(-4, 4)`. -/
noncomputable def radialUnitBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 4, zero_lt_one, by norm_num⟩

/-- Smooth radial cutoff $\chi_R(x) = b(\|x\|^2 / R^2)$ equal to `1` on `closedBall 0 R`
and `0` outside `ball 0 (2 * R)` for `0 < R`. -/
noncomputable def radialCutoff (R : ℝ) (x : Euclid3) : ℝ :=
  radialUnitBump (‖x‖ ^ 2 / R ^ 2)

/-- Value of `radialCutoff` at the origin. -/
@[simp] lemma radialCutoff_zero_arg (R : ℝ) : radialCutoff R 0 = 1 := by
  simp only [radialCutoff, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div]
  exact radialUnitBump.one_of_mem_closedBall (by simp [radialUnitBump])

/-- Nonnegativity of `radialCutoff`. -/
lemma radialCutoff_nonneg (R : ℝ) (x : Euclid3) : 0 ≤ radialCutoff R x :=
  radialUnitBump.nonneg

/-- Upper bound `radialCutoff R x ≤ 1`. -/
lemma radialCutoff_le_one (R : ℝ) (x : Euclid3) : radialCutoff R x ≤ 1 :=
  radialUnitBump.le_one

/-- `radialCutoff R x = 1` for `‖x‖ ≤ R` (`0 < R`). -/
lemma radialCutoff_eq_one_of_le {R : ℝ} (hR : 0 < R) {x : Euclid3} (hx : ‖x‖ ≤ R) :
    radialCutoff R x = 1 := by
  apply radialUnitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  change ‖x‖ ^ 2 / R ^ 2 ≤ 1
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

/-- `radialCutoff R x = 0` for `2 * R ≤ ‖x‖` (`0 < R`). -/
lemma radialCutoff_eq_zero_of_ge {R : ℝ} (hR : 0 < R) {x : Euclid3} (hx : 2 * R ≤ ‖x‖) :
    radialCutoff R x = 0 := by
  apply radialUnitBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  change 4 ≤ ‖x‖ ^ 2 / R ^ 2
  rw [le_div_iff₀ (by positivity)]
  have hsq : (2 * R) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  linarith

/-- Smoothness of `radialCutoff R`. -/
theorem contDiff_radialCutoff (R : ℝ) : ContDiff ℝ ∞ (radialCutoff R) :=
  radialUnitBump.contDiff.comp ((contDiff_id.norm_sq ℝ).div_const (R ^ 2))

/-- Topological support of `radialCutoff R` is contained in `closedBall 0 (2 * R)`. -/
theorem tsupport_radialCutoff_subset {R : ℝ} (hR : 0 < R) :
    tsupport (radialCutoff R) ⊆ closedBall (0 : Euclid3) (2 * R) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  exact hx (radialCutoff_eq_zero_of_ge hR hlt.le)

/-- Compact support of `radialCutoff R` (`0 < R`). -/
theorem hasCompactSupport_radialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialCutoff R) :=
  (isCompact_closedBall (0 : Euclid3) (2 * R)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_radialCutoff_subset hR)

/-- `radialCutoff R` is smooth and compactly supported on `Set.univ`. -/
theorem isSmoothCompactSupportedOn_radialCutoff {R : ℝ} (hR : 0 < R) :
    IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (radialCutoff R) :=
  ⟨hasCompactSupport_radialCutoff hR, contDiff_radialCutoff R, subset_univ _⟩

/-- First partial derivative of a smooth radial function `x ↦ g (‖x‖ ^ 2 / R ^ 2)`. -/
lemma partialDerivReal_radial_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (R : ℝ)
    (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y : Euclid3 ↦ g (‖y‖ ^ 2 / R ^ 2)) x =
      deriv g (‖x‖ ^ 2 / R ^ 2) * (2 * x k / R ^ 2) := by
  have h1 : HasFDerivAt (fun y : Euclid3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext y; simp)
  have h2 : HasFDerivAt (fun y : Euclid3 ↦ ‖y‖ ^ 2 / R ^ 2)
      ((R ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) x := by
    simpa [div_eq_inv_mul] using h1.const_mul (R ^ 2)⁻¹
  have hg' : HasDerivAt g (deriv g (‖x‖ ^ 2 / R ^ 2)) (‖x‖ ^ 2 / R ^ 2) :=
    (hg.differentiable (by simp) _).hasDerivAt
  have hcomp : HasFDerivAt (fun y : Euclid3 ↦ g (‖y‖ ^ 2 / R ^ 2))
      (deriv g (‖x‖ ^ 2 / R ^ 2) • ((R ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x))) x :=
    hg'.comp_hasFDerivAt x h2
  rw [partialDerivReal_apply, hcomp.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hinner : @inner ℝ Euclid3 _ x (EuclideanSpace.single k (1 : ℝ)) = x k := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hinner]; ring

/-- First partial derivative formula for `radialCutoff R`. -/
lemma partialDerivReal_radialCutoff (R : ℝ) (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (radialCutoff R) x =
      deriv (radialUnitBump : ℝ → ℝ) (‖x‖ ^ 2 / R ^ 2) * (2 * x k / R ^ 2) :=
  partialDerivReal_radial_comp radialUnitBump.contDiff R k x

/-- Second partial derivative formula for `radialCutoff R`. -/
lemma partialDerivReal_twice_radialCutoff (R : ℝ) (m : Fin 3) (x : Euclid3) :
    partialDerivReal m (partialDerivReal m (radialCutoff R)) x =
      deriv (deriv (radialUnitBump : ℝ → ℝ)) (‖x‖ ^ 2 / R ^ 2) * (4 * (x m) ^ 2 / R ^ 4) +
        deriv (radialUnitBump : ℝ → ℝ) (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) := by
  have hEq : partialDerivReal m (radialCutoff R) = fun y : Euclid3 ↦
      deriv (radialUnitBump : ℝ → ℝ) (‖y‖ ^ 2 / R ^ 2) * (2 * y m / R ^ 2) :=
    funext fun y ↦ partialDerivReal_radialCutoff R m y
  rw [hEq]
  have hd1 : ContDiff ℝ ∞ (deriv (radialUnitBump : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.1 radialUnitBump.contDiff).2
  have hf : ContDiff ℝ ∞ (fun y : Euclid3 ↦ deriv (radialUnitBump : ℝ → ℝ) (‖y‖ ^ 2 / R ^ 2)) :=
    hd1.comp ((contDiff_id.norm_sq ℝ).div_const (R ^ 2))
  have hg : ContDiff ℝ ∞ (fun y : Euclid3 ↦ 2 * y m / R ^ 2) :=
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff).div_const (R ^ 2))
  rw [partialDerivReal_mul_eq hf hg m x, partialDerivReal_radial_comp hd1 R m x]
  have h2 : partialDerivReal m (fun y : Euclid3 ↦ 2 * y m / R ^ 2) x = 2 / R ^ 2 := by
    have hL : (fun y : Euclid3 ↦ 2 * y m / R ^ 2) =
        ((2 / R ^ 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) m : Euclid3 →L[ℝ] ℝ)) := by
      funext y; simp [div_eq_mul_inv]; ring
    rw [partialDerivReal_apply, hL, ContinuousLinearMap.fderiv]
    simp
  rw [h2]; ring

/-- Orthogonality `(e₁ × x) · ∇(radialCutoff R)(x) = 0`. -/
theorem sum_crossE1Euclid3_mul_partialDerivReal_radialCutoff (R : ℝ) (x : Euclid3) :
    ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (radialCutoff R) x = 0 := by
  rw [Fin.sum_univ_three]
  simp only [partialDerivReal_radialCutoff, crossE1Euclid3_zero, crossE1Euclid3_one,
    crossE1Euclid3_two]
  ring

/-- Vanishing of `partialDerivReal k (radialCutoff R)` for `‖x‖ < R`. -/
lemma partialDerivReal_radialCutoff_eq_zero_of_lt {R : ℝ} (hR : 0 < R) (k : Fin 3)
    {x : Euclid3} (hx : ‖x‖ < R) :
    partialDerivReal k (radialCutoff R) x = 0 := by
  have hev : radialCutoff R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
    exact radialCutoff_eq_one_of_le hR (mem_ball_zero_iff.1 hy).le
  rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]; simp

/-- Vanishing of `partialDerivReal k (radialCutoff R)` for `2 * R < ‖x‖`. -/
lemma partialDerivReal_radialCutoff_eq_zero_of_gt {R : ℝ} (hR : 0 < R) (k : Fin 3)
    {x : Euclid3} (hx : 2 * R < ‖x‖) :
    partialDerivReal k (radialCutoff R) x = 0 := by
  have hopen : IsOpen {y : Euclid3 | 2 * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : radialCutoff R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact radialCutoff_eq_zero_of_ge hR (le_of_lt hy)
  rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]; simp

/-- Vanishing of `partialDerivReal m (partialDerivReal m (radialCutoff R))` for `‖x‖ < R`. -/
lemma partialDerivReal_twice_radialCutoff_eq_zero_of_lt {R : ℝ} (hR : 0 < R) (m : Fin 3)
    {x : Euclid3} (hx : ‖x‖ < R) :
    partialDerivReal m (partialDerivReal m (radialCutoff R)) x = 0 := by
  have hev : partialDerivReal m (radialCutoff R) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
    exact partialDerivReal_radialCutoff_eq_zero_of_lt hR m (mem_ball_zero_iff.1 hy)
  rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]; simp

/-- Vanishing of `partialDerivReal m (partialDerivReal m (radialCutoff R))` for `2 * R < ‖x‖`. -/
lemma partialDerivReal_twice_radialCutoff_eq_zero_of_gt {R : ℝ} (hR : 0 < R) (m : Fin 3)
    {x : Euclid3} (hx : 2 * R < ‖x‖) :
    partialDerivReal m (partialDerivReal m (radialCutoff R)) x = 0 := by
  have hopen : IsOpen {y : Euclid3 | 2 * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : partialDerivReal m (radialCutoff R) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact partialDerivReal_radialCutoff_eq_zero_of_gt hR m hy
  rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]; simp

/-- Uniform `O(R⁻¹)` and `O(R⁻²)` bounds on the first and second partial derivatives of
`radialCutoff R` for all `R > 0`. -/
theorem exists_deriv_bounds_radialCutoff :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {R : ℝ}, 0 < R → ∀ x : Euclid3,
      (∀ k : Fin 3, |partialDerivReal k (radialCutoff R) x| ≤ C₁ / R) ∧
      (∀ m : Fin 3, |partialDerivReal m (partialDerivReal m (radialCutoff R)) x| ≤
        C₂ / R ^ 2) := by
  have hd1_cd : ContDiff ℝ ∞ (deriv (radialUnitBump : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.1 radialUnitBump.contDiff).2
  have hd2_cd : ContDiff ℝ ∞ (deriv (deriv (radialUnitBump : ℝ → ℝ))) :=
    (contDiff_infty_iff_deriv.1 hd1_cd).2
  have hd1_cs : HasCompactSupport (deriv (radialUnitBump : ℝ → ℝ)) :=
    radialUnitBump.hasCompactSupport.deriv
  have hd2_cs : HasCompactSupport (deriv (deriv (radialUnitBump : ℝ → ℝ))) := hd1_cs.deriv
  obtain ⟨M₁, hM₁⟩ := hd1_cd.continuous.bounded_above_of_compact_support hd1_cs
  obtain ⟨M₂, hM₂⟩ := hd2_cd.continuous.bounded_above_of_compact_support hd2_cs
  let B₁ : ℝ := max M₁ 0 + 1
  let B₂ : ℝ := max M₂ 0 + 1
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hb1 : ∀ s : ℝ, |deriv (radialUnitBump : ℝ → ℝ) s| ≤ B₁ := fun s ↦ by
    have := hM₁ s; rw [Real.norm_eq_abs] at this; dsimp [B₁]; linarith [le_max_left M₁ 0]
  have hb2 : ∀ s : ℝ, |deriv (deriv (radialUnitBump : ℝ → ℝ)) s| ≤ B₂ := fun s ↦ by
    have := hM₂ s; rw [Real.norm_eq_abs] at this; dsimp [B₂]; linarith [le_max_left M₂ 0]
  refine ⟨4 * B₁, 16 * B₂ + 2 * B₁, by positivity, by positivity, fun {R} hR x ↦ ⟨fun k ↦ ?_,
    fun m ↦ ?_⟩⟩
  · by_cases hx : 2 * R < ‖x‖
    · rw [partialDerivReal_radialCutoff_eq_zero_of_gt hR k hx, abs_zero]; positivity
    · push Not at hx
      rw [partialDerivReal_radialCutoff, abs_mul, abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < R ^ 2)]
      have hxk : |x k| ≤ 2 * R := (norm_proj_le_euclid3 x k).trans hx
      calc |deriv (radialUnitBump : ℝ → ℝ) (‖x‖ ^ 2 / R ^ 2)| * (2 * |x k| / R ^ 2)
          ≤ B₁ * (2 * (2 * R) / R ^ 2) := by
            gcongr
            exact hb1 _
        _ = 4 * B₁ / R := by field_simp [hR.ne']; ring
  · by_cases hx : 2 * R < ‖x‖
    · rw [partialDerivReal_twice_radialCutoff_eq_zero_of_gt hR m hx, abs_zero]; positivity
    · push Not at hx
      rw [partialDerivReal_twice_radialCutoff]
      have hxm : (x m) ^ 2 ≤ 4 * R ^ 2 := by
        have h1 : |x m| ≤ 2 * R := (norm_proj_le_euclid3 x m).trans hx
        nlinarith [abs_le.1 h1]
      calc |deriv (deriv (radialUnitBump : ℝ → ℝ)) (‖x‖ ^ 2 / R ^ 2) * (4 * (x m) ^ 2 / R ^ 4) +
              deriv (radialUnitBump : ℝ → ℝ) (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2)|
          ≤ |deriv (deriv (radialUnitBump : ℝ → ℝ)) (‖x‖ ^ 2 / R ^ 2)| *
              (4 * (x m) ^ 2 / R ^ 4) +
            |deriv (radialUnitBump : ℝ → ℝ) (‖x‖ ^ 2 / R ^ 2)| * (2 / R ^ 2) := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (x m) ^ 2 / R ^ 4),
                abs_of_nonneg (by positivity : 0 ≤ 2 / R ^ 2)]
        _ ≤ B₂ * (4 * (4 * R ^ 2) / R ^ 4) + B₁ * (2 / R ^ 2) := by
              gcongr
              · exact hb2 _
              · exact hb1 _
        _ = (16 * B₂ + 2 * B₁) / R ^ 2 := by field_simp [hR.ne']; ring

end RadialCutoff

/-! ### Section 2: Dyadic-Shell Ball Bound and Elementary $L^r$ Pairing Bounds -/

section BallAndYoungBounds

/-- Elementary Young bound without conjugate exponents: `a * b ≤ a ^ r + b` for
`1 ≤ r`, `0 ≤ a`, `0 ≤ b ≤ 1`. -/
lemma mul_le_rpow_add_of_le_one {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ a ^ r + b := by
  by_cases ha1 : a ≤ 1
  · have h1 : a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha1 hb0
    linarith [Real.rpow_nonneg ha r]
  · push Not at ha1
    have har : a ≤ a ^ r := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha1.le hr
    have h1 : a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb1 ha
    linarith

/-- Parameterized splitting bound for `L^r` (`1 ≤ r`) against `L^1 ∩ L^∞`:
`a * b ≤ δ * b + δ ^ (1 - r) * a ^ r * B` for `0 < δ`, `0 ≤ a`, `0 ≤ b ≤ B`. -/
lemma mul_le_split_rpow {r δ a b B : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hbB : b ≤ B) :
    a * b ≤ δ * b + δ ^ (1 - r) * a ^ r * B := by
  have hB : 0 ≤ B := hb0.trans hbB
  by_cases haδ : a ≤ δ
  · have h1 : a * b ≤ δ * b := mul_le_mul_of_nonneg_right haδ hb0
    have h2 : 0 ≤ δ ^ (1 - r) * a ^ r * B :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg ha _)) hB
    linarith
  · push Not at haδ
    have h1le : (1 : ℝ) ≤ a / δ := (one_le_div hδ).2 haδ.le
    have hrp : (a / δ) ^ (1 : ℝ) ≤ (a / δ) ^ r := Real.rpow_le_rpow_of_exponent_le h1le hr
    rw [Real.rpow_one, Real.div_rpow ha hδ.le] at hrp
    have ha_le : a ≤ δ ^ (1 - r) * a ^ r := by
      have hmul := (div_le_iff₀ hδ).1 hrp
      have hpow : δ ^ (1 - r) = δ / δ ^ r := by rw [Real.rpow_sub hδ, Real.rpow_one]
      rw [hpow]
      linarith [show a ^ r / δ ^ r * δ = δ / δ ^ r * a ^ r by ring]
    have hprod : a * b ≤ δ ^ (1 - r) * a ^ r * B :=
      mul_le_mul ha_le hbB hb0 (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg ha _))
    linarith [mul_nonneg hδ.le hb0]

/-- Dyadic-shell integrability and bound $\int_{B(0, R)} \|z\|^{-2}\,dz \le 8 |B(0, 1)| R$. -/
theorem integrableOn_inv_norm_sq_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : Euclid3 ↦ ‖z‖ ^ (-2 : ℤ)) (ball (0 : Euclid3) R) volume ∧
      ∫ z in ball (0 : Euclid3) R, ‖z‖ ^ (-2 : ℤ) ≤
        8 * volume.real (ball (0 : Euclid3) 1) * R := by
  have hmeas : AEStronglyMeasurable (fun z : Euclid3 ↦ ‖z‖ ^ (-2 : ℤ))
      (volume.restrict (ball (0 : Euclid3) R)) :=
    (continuous_norm.measurable.pow_const (-2 : ℤ)).aestronglyMeasurable
  let A : ℕ → Set Euclid3 := fun k ↦
    ball (0 : Euclid3) (((1 / 2 : ℝ) ^ k) * R) \
      ball (0 : Euclid3) (((1 / 2 : ℝ) ^ (k + 1)) * R)
  have hcov : ball (0 : Euclid3) R \ ({0} : Set Euclid3) ⊆ ⋃ k : ℕ, A k := by
    intro z ⟨hzR, hz0⟩
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 (by simpa using hz0)
    have hzlt : ‖z‖ < R := mem_ball_zero_iff.1 hzR
    have hex : ∃ m : ℕ, ((1 / 2 : ℝ) ^ (m + 1)) * R ≤ ‖z‖ := by
      have htend : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ (m + 1)) * R) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const R
      obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hzn)).exists
      exact ⟨m, hm.le⟩
    refine mem_iUnion.2 ⟨Nat.find hex, ?_⟩
    simp only [A, Set.mem_sdiff, mem_ball_zero_iff, not_lt]
    refine ⟨?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simpa using hzlt
    · have hprev := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have hne : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [hne] at hprev
      exact lt_of_not_ge hprev
  have hvol_eq : ∀ r : ℝ, 0 < r →
      volume (ball (0 : Euclid3) r) =
        ENNReal.ofReal (r ^ 3 * volume.real (ball (0 : Euclid3) 1)) := fun r hr ↦ by
    have hfd : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
    rw [Measure.addHaar_ball_of_pos volume 0 hr, hfd,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le,
      Measure.real, ENNReal.ofReal_toReal (measure_ball_lt_top.ne)]
  have hshell : ∀ k : ℕ,
      ∫⁻ z in A k, ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) ≤
        ENNReal.ofReal (4 * volume.real (ball (0 : Euclid3) 1) * R) * ((1 / 2 : ℝ≥0∞) ^ k) := by
    intro k
    have hr1 : 0 < ((1 / 2 : ℝ) ^ (k + 1)) * R := by positivity
    have hr0 : 0 < ((1 / 2 : ℝ) ^ k) * R := by positivity
    have hpt : ∀ z ∈ A k, ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) ≤
        ENNReal.ofReal ((((1 / 2 : ℝ) ^ (k + 1)) * R) ^ (-2 : ℤ)) := fun z hz ↦ by
      apply ENNReal.ofReal_le_ofReal
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_left₀ hr1.le (by simpa [A, mem_ball_zero_iff] using hz.2) 2)
    calc ∫⁻ z in A k, ENNReal.ofReal (‖z‖ ^ (-2 : ℤ))
        ≤ ∫⁻ _z in A k, ENNReal.ofReal ((((1 / 2 : ℝ) ^ (k + 1)) * R) ^ (-2 : ℤ)) :=
          setLIntegral_mono_ae (by fun_prop) (ae_of_all volume hpt)
      _ = ENNReal.ofReal ((((1 / 2 : ℝ) ^ (k + 1)) * R) ^ (-2 : ℤ)) * volume (A k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((((1 / 2 : ℝ) ^ (k + 1)) * R) ^ (-2 : ℤ)) *
            volume (ball (0 : Euclid3) (((1 / 2 : ℝ) ^ k) * R)) := by
          gcongr; exact Set.sdiff_subset
      _ = ENNReal.ofReal (4 * volume.real (ball (0 : Euclid3) 1) * R * ((1 / 2 : ℝ) ^ k)) := by
          rw [hvol_eq _ hr0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [zpow_neg, zpow_ofNat, pow_succ]
          have hne : ((1 / 2 : ℝ) ^ k) ≠ 0 := by positivity
          field_simp [hne, hR.ne']; ring
      _ = ENNReal.ofReal (4 * volume.real (ball (0 : Euclid3) 1) * R) *
            ((1 / 2 : ℝ≥0∞) ^ k) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
          congr 2
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
            ENNReal.ofReal_ofNat]
  have hzero_ae : (ball (0 : Euclid3) R : Set Euclid3) =ᵐ[volume]
      ball (0 : Euclid3) R \ ({0} : Set Euclid3) := by
    rw [ae_eq_set]
    have h1 : (ball (0 : Euclid3) R \ (ball (0 : Euclid3) R \ {0})) ⊆ ({0} : Set Euclid3) := by
      intro x hx; simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1
    have h2 : ((ball (0 : Euclid3) R \ {0}) \ ball (0 : Euclid3) R) = ∅ := by ext x; simp
    exact ⟨measure_mono_null h1 (measure_singleton 0), by simp [h2]⟩
  have hlint : ∫⁻ z in ball (0 : Euclid3) R, ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) ≤
      ENNReal.ofReal (8 * volume.real (ball (0 : Euclid3) 1) * R) := by
    calc ∫⁻ z in ball (0 : Euclid3) R, ENNReal.ofReal (‖z‖ ^ (-2 : ℤ))
        = ∫⁻ z in ball (0 : Euclid3) R \ {0}, ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) :=
          setLIntegral_congr hzero_ae
      _ ≤ ∫⁻ z in ⋃ k : ℕ, A k, ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ z in A k, ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * volume.real (ball (0 : Euclid3) 1) * R) *
            ((1 / 2 : ℝ≥0∞) ^ k) := tsum_le_tsum hshell
      _ = ENNReal.ofReal (4 * volume.real (ball (0 : Euclid3) 1) * R) *
            ∑' k : ℕ, ((1 / 2 : ℝ≥0∞) ^ k) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (4 * volume.real (ball (0 : Euclid3) 1) * R) * ENNReal.ofReal 2 := by
          have hgeom : ∑' k : ℕ, ((1 / 2 : ℝ≥0∞) ^ k) = 2 := by
            rw [ENNReal.tsum_geometric]
            have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
              have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
                  ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
              rw [hhalf, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
              norm_num
            rw [hsub, one_div, inv_inv]
          rw [hgeom, ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (8 * volume.real (ball (0 : Euclid3) 1) * R) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hfin : ∫⁻ z in ball (0 : Euclid3) R, ‖‖z‖ ^ (-2 : ℤ)‖ₑ < ⊤ := by
    have hEq : (fun z : Euclid3 ↦ ‖‖z‖ ^ (-2 : ℤ)‖ₑ) =
        fun z ↦ ENNReal.ofReal (‖z‖ ^ (-2 : ℤ)) := by
      funext z; rw [Real.eNorm_eq_ofReal (by positivity)]
    rw [hEq]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ by positivity) hmeas]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

end BallAndYoungBounds

/-! ### Section 3: Whole-Space Exterior Cutoff Solution -/

section WholeSpaceCutoff

private lemma integrableOn_mul_scs_complex {Ω : Set Euclid3}
    {f : Euclid3 → ℂ} (hfre : LocallyIntegrableOn (fun x ↦ (f x).re) Ω volume)
    (hfim : LocallyIntegrableOn (fun x ↦ (f x).im) Ω volume)
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn Ω ψ) :
    IntegrableOn (fun x ↦ f x * (ψ x : ℂ)) Ω volume := by
  have hre : IntegrableOn (fun x ↦ (((f x).re * ψ x : ℝ) : ℂ)) Ω volume :=
    Complex.ofRealCLM.integrable_comp
      (hfre.integrable_smul_right_of_hasCompactSupport hψ.2.1.continuous hψ.1 hψ.2.2).integrableOn
  have him : IntegrableOn (fun x ↦ (((f x).im * ψ x : ℝ) : ℂ)) Ω volume :=
    Complex.ofRealCLM.integrable_comp
      (hfim.integrable_smul_right_of_hasCompactSupport hψ.2.1.continuous hψ.1 hψ.2.2).integrableOn
  have hEq : (fun x ↦ f x * (ψ x : ℂ)) =
      fun x ↦ (((f x).re * ψ x : ℝ) : ℂ) + Complex.I * (((f x).im * ψ x : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp
  rw [hEq]
  exact hre.add (him.const_mul Complex.I)

private lemma hasWeakGradVec_ibp_complex {Ω : Set Euclid3}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} (hgrad : HasWeakSpatialGradVec Ω v Dv)
    (j k : Fin 3) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Ω φ) :
    ∫ x in Ω, v x j * (partialDerivReal k φ x : ℂ) =
      -∫ x in Ω, Dv x (j, k) * (φ x : ℂ) := by
  have h := (hgrad j k).setIntegral_mul_eq hφ
  simpa [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex] using h

private lemma integral_partialDerivReal_scs_eq_zero {Ω : Set Euclid3}
    (k : Fin 3) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Ω φ) :
    ∫ x in Ω, (partialDerivReal k φ x : ℂ) = 0 := by
  have hcast : (∫ x in Ω, (partialDerivReal k φ x : ℂ)) =
      ((∫ x in Ω, partialDerivReal k φ x : ℝ) : ℂ) := integral_ofReal
  rw [hcast, setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn hφ k,
    Complex.ofReal_zero]

/-- Whole-space exterior cutoff solution `(u, π, F, d)` produced from any strong $\lambda = 0$
exterior rotating Oseen solution on a $C^{1, 1}$ exterior domain `Ω`. -/
theorem exists_wholeSpace_cutoff_solution {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {q r om s : ℝ}
    (hq1 : 1 < q) (hr1 : 1 ≤ r)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v)
    (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hD2vq : MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω))
    (hDpq : MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω))
    (hvr : MemLp v (ENNReal.ofReal r) (volume.restrict Ω)) :
    ∃ (pH : Euclid3 → ℂ) (DpH : Euclid3 → Vec3C) (c a₀ : ℂ) (R₀ C_p : ℝ)
      (u F : Euclid3 → Vec3C) (π d : Euclid3 → ℂ) (M_π : ℝ),
      0 < R₀ ∧ 0 < C_p ∧ 0 ≤ M_π ∧ (closedBall (0 : Euclid3) R₀)ᶜ ⊆ Ω ∧
      pH =ᵐ[volume.restrict Ω] p ∧ DpH =ᵐ[volume.restrict Ω] Dp ∧
      (∀ x : Euclid3, 2 * R₀ ≤ ‖x‖ → ‖DpH x‖ ≤ C_p * ‖x‖ ^ (-2 : ℤ)) ∧
      (∀ x : Euclid3, 2 * R₀ ≤ ‖x‖ →
        ‖pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ ≤ C_p * ‖x‖ ^ (-2 : ℤ)) ∧
      (∀ x : Euclid3, 4 * R₀ ≤ ‖x‖ → u x = v x) ∧
      MemLp u (ENNReal.ofReal r) volume ∧
      (∀ x : Euclid3, ‖π x‖ ≤ M_π) ∧ AEStronglyMeasurable π volume ∧
      Integrable F volume ∧ (∀ x : Euclid3, 4 * R₀ < ‖x‖ → F x = 0) ∧
      Integrable d volume ∧ (∀ x : Euclid3, 4 * R₀ < ‖x‖ → d x = 0) ∧
      (∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) ψ →
        ∫ x : Euclid3, ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ) =
          -∫ x : Euclid3, d x * (ψ x : ℂ)) ∧
      (∀ Φ : Euclid3 → Fin 3 → ℝ,
        (∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun x ↦ Φ x j)) →
        ∫ x : Euclid3, ((∑ j : Fin 3, u x j *
          ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
            (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ)))) -
          π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
          ∫ x : Euclid3, ∑ j : Fin 3, F x j * (Φ x j : ℂ)) := by
  obtain ⟨hharm_re, hharm_im⟩ := weaklyHarmonicOn_pressure_of_oseen hΩ.isOpen hsol
  obtain ⟨pH, DpH, c, a₀, R₀, C_p, hR₀, hCp, hcompl, hpH_re, hpH_im, hpH_ae, hDpH_ae,
    hDpH_dec, hpH_dec⟩ :=
    exterior_harmonic_decay_complex hΩ.isExteriorOpenSet hq1 hgradp hDpq hharm_re hharm_im
  have hcompl3 : (closedBall (0 : Euclid3) (3 * R₀))ᶜ ⊆ Ω :=
    (compl_subset_compl.2 (closedBall_subset_closedBall (by linarith))).trans hcompl
  obtain ⟨_, hv6, hDv2, _, _, _⟩ :=
    local_L2_regularity_truncatedDomain hΩ (by positivity : 0 < 3 * R₀) hcompl3
      hq1 hr1 hsol htrace hhess hgradp hD2vq hDpq hvr
  let η : Euclid3 → ℝ := fun x ↦ 1 - radialCutoff (2 * R₀) x
  have hη_cd : ContDiff ℝ ∞ η := contDiff_const.sub (contDiff_radialCutoff (2 * R₀))
  have hη_zero : ∀ x : Euclid3, ‖x‖ ≤ 2 * R₀ → η x = 0 := fun x hx ↦ by
    simp [η, radialCutoff_eq_one_of_le (by positivity) hx]
  have hη_one : ∀ x : Euclid3, 4 * R₀ ≤ ‖x‖ → η x = 1 := fun x hx ↦ by
    simp [η, radialCutoff_eq_zero_of_ge (R := 2 * R₀) (by positivity) (by linarith)]
  have hη_bound : ∀ x : Euclid3, |η x| ≤ 1 := fun x ↦ by
    rw [abs_le]
    have h0 := radialCutoff_nonneg (2 * R₀) x
    have h1 := radialCutoff_le_one (2 * R₀) x
    dsimp [η]; constructor <;> linarith
  have hη_pd : ∀ k : Fin 3, ∀ x : Euclid3,
      partialDerivReal k η x = -partialDerivReal k (radialCutoff (2 * R₀)) x := fun k x ↦ by
    rw [partialDerivReal_apply, partialDerivReal_apply]
    have hfd : HasFDerivAt η (0 - fderiv ℝ (radialCutoff (2 * R₀)) x) x :=
      (hasFDerivAt_const (1 : ℝ) x).fun_sub
        ((contDiff_radialCutoff (2 * R₀)).differentiable (by simp) x).hasFDerivAt
    rw [hfd.fderiv]; simp
  have hη_pd2 : ∀ m : Fin 3, ∀ x : Euclid3,
      partialDerivReal m (partialDerivReal m η) x =
        -partialDerivReal m (partialDerivReal m (radialCutoff (2 * R₀))) x := fun m x ↦ by
    have hEq : partialDerivReal m η = fun y ↦ -partialDerivReal m (radialCutoff (2 * R₀)) y :=
      funext (hη_pd m)
    rw [hEq, partialDerivReal_apply, partialDerivReal_apply]
    have hfd : HasFDerivAt (fun y ↦ -partialDerivReal m (radialCutoff (2 * R₀)) y)
        (-fderiv ℝ (partialDerivReal m (radialCutoff (2 * R₀))) x) x :=
      ((contDiff_partialDerivReal m (contDiff_radialCutoff (2 * R₀))).differentiable
        (by simp) x).hasFDerivAt.fun_neg
    rw [hfd.fderiv]; simp
  have hη_rot : ∀ x : Euclid3,
      ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k η x = 0 := fun x ↦ by
    simp_rw [hη_pd, mul_neg, Finset.sum_neg_distrib,
      sum_crossE1Euclid3_mul_partialDerivReal_radialCutoff, neg_zero]
  have hη_pd_zero_out : ∀ k : Fin 3, ∀ x : Euclid3, 4 * R₀ < ‖x‖ → partialDerivReal k η x = 0 :=
    fun k x hx ↦ by
      rw [hη_pd, partialDerivReal_radialCutoff_eq_zero_of_gt (by positivity) k (by linarith),
        neg_zero]
  have hη_pd_zero_in : ∀ k : Fin 3, ∀ x : Euclid3, ‖x‖ < 2 * R₀ → partialDerivReal k η x = 0 :=
    fun k x hx ↦ by
      rw [hη_pd, partialDerivReal_radialCutoff_eq_zero_of_lt (by positivity) k hx, neg_zero]
  have hη_pd2_zero_out : ∀ m : Fin 3, ∀ x : Euclid3, 4 * R₀ < ‖x‖ →
      partialDerivReal m (partialDerivReal m η) x = 0 := fun m x hx ↦ by
    rw [hη_pd2,
      partialDerivReal_twice_radialCutoff_eq_zero_of_gt (by positivity) m (by linarith), neg_zero]
  have hη_pd2_zero_in : ∀ m : Fin 3, ∀ x : Euclid3, ‖x‖ < 2 * R₀ →
      partialDerivReal m (partialDerivReal m η) x = 0 := fun m x hx ↦ by
    rw [hη_pd2, partialDerivReal_twice_radialCutoff_eq_zero_of_lt (by positivity) m hx, neg_zero]
  let lapη : Euclid3 → ℝ := fun x ↦ ∑ m : Fin 3, partialDerivReal m (partialDerivReal m η) x
  let u : Euclid3 → Vec3C := fun x ↦ (η x : ℂ) • v x
  let π : Euclid3 → ℂ := fun x ↦ (η x : ℂ) * (pH x - c)
  let d : Euclid3 → ℂ := fun x ↦ ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * v x k
  let F : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    -(2 : ℂ) * (∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Dv x (j, k)) -
      (lapη x : ℂ) * v x j + (partialDerivReal j η x : ℂ) * (pH x - c)
  let M_π : ℝ := ‖a₀‖ * (2 * R₀)⁻¹ + C_p * (2 * R₀) ^ (-2 : ℤ)
  have hMπ_nn : 0 ≤ M_π := by dsimp [M_π]; positivity
  have hpHc_bdd : ∀ x : Euclid3, 2 * R₀ ≤ ‖x‖ → ‖pH x - c‖ ≤ M_π := fun x hx ↦ by
    have hp1 := hpH_dec x hx
    have htri : ‖pH x - c‖ ≤
        ‖pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ + ‖a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)) (a₀ * ((‖x‖⁻¹ : ℝ) : ℂ))
    have hinv1 : ‖x‖⁻¹ ≤ (2 * R₀)⁻¹ := inv_anti₀ (by positivity) hx
    have hinv2 : ‖x‖ ^ (-2 : ℤ) ≤ (2 * R₀) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx 2)
    have hterm2 : ‖a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ ≤ ‖a₀‖ * (2 * R₀)⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hinv1 (norm_nonneg _)
    have hterm1 : ‖pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ ≤ C_p * (2 * R₀) ^ (-2 : ℤ) :=
      hp1.trans (mul_le_mul_of_nonneg_left hinv2 hCp.le)
    dsimp [M_π]; linarith
  have hπ_bdd : ∀ x : Euclid3, ‖π x‖ ≤ M_π := fun x ↦ by
    by_cases hx : ‖x‖ ≤ 2 * R₀
    · simp [π, hη_zero x hx, hMπ_nn]
    · push Not at hx
      calc ‖π x‖ = |η x| * ‖pH x - c‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * M_π := mul_le_mul (hη_bound x) (hpHc_bdd x hx.le) (norm_nonneg _) zero_le_one
        _ = M_π := one_mul _
  -- Annulus `K` containing the supports of `∇η`, `Δη`, `F`, `d`.
  let K : Set Euclid3 := closedBall (0 : Euclid3) (4 * R₀) \ ball (0 : Euclid3) (2 * R₀)
  have hK_meas : MeasurableSet K := measurableSet_closedBall.diff measurableSet_ball
  have hK_sub_trunc : K ⊆ truncatedDomain Ω (2 * (3 * R₀)) := by
    intro x ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff, not_lt] at h2
    refine mem_truncatedDomain.2 ⟨hcompl ?_, by linarith⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith
  have hK_sub_Ω : K ⊆ Ω := hK_sub_trunc.trans fun x hx ↦ (mem_truncatedDomain.1 hx).1
  have hη_zero_compl : ∀ x ∉ Ω, η x = 0 := fun x hx ↦ by
    apply hη_zero
    have hmem : x ∈ closedBall (0 : Euclid3) R₀ := by
      by_contra hnc; exact hx (hcompl hnc)
    rw [mem_closedBall_zero_iff] at hmem; linarith
  have hcompl_ball_sub_Ω : (ball (0 : Euclid3) (2 * R₀))ᶜ ⊆ Ω := fun x hx ↦ by
    apply hcompl
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
    linarith
  have hmul_scs : ∀ {ψ : Euclid3 → ℝ}, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) ψ →
      IsSmoothCompactSupportedOn Ω (fun x ↦ η x * ψ x) := by
    intro ψ hψ
    refine ⟨hψ.1.mul_left, hη_cd.mul hψ.2.1, ?_⟩
    refine (closure_minimal (fun x hx ↦ ?_) isOpen_ball.isClosed_compl).trans hcompl_ball_sub_Ω
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    by_contra hlt
    push Not at hlt
    exact hx (by simp [hη_zero x hlt.le])
  have hpd_scs : ∀ (k : Fin 3) {ψ : Euclid3 → ℝ},
      IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) ψ →
      IsSmoothCompactSupportedOn Ω (fun x ↦ partialDerivReal k η x * ψ x) := by
    intro k ψ hψ
    refine ⟨hψ.1.mul_left, (contDiff_partialDerivReal k hη_cd).mul hψ.2.1, ?_⟩
    refine (closure_minimal (fun x hx ↦ ?_) isOpen_ball.isClosed_compl).trans hcompl_ball_sub_Ω
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    by_contra hlt
    push Not at hlt
    exact hx (by dsimp only; rw [hη_pd_zero_in k x hlt, zero_mul])
  -- `u ∈ L^r(ℝ³)`.
  have hu_memLp : MemLp u (ENNReal.ofReal r) volume := by
    have hu_Ω : MemLp u (ENNReal.ofReal r) (volume.restrict Ω) := by
      refine hvr.of_le ((Complex.continuous_ofReal.comp hη_cd.continuous).aestronglyMeasurable.smul
        hvr.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right (hη_bound x) (norm_nonneg (v x))
    have hEq : Ω.indicator u = u := by
      funext x; by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, u, hη_zero_compl x hx]
    rw [← hEq, memLp_indicator_iff_restrict hΩ.isOpen.measurableSet.nullMeasurableSet]
    exact hu_Ω
  -- `Integrable F` and `Integrable d` via `K ⊆ truncatedDomain Ω (6 * R₀)`.
  have hfin_trunc : volume (truncatedDomain Ω (2 * (3 * R₀))) < ⊤ :=
    (isBounded_truncatedDomain Ω (2 * (3 * R₀))).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (truncatedDomain Ω (2 * (3 * R₀)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin_trunc⟩
  have hv_intK : IntegrableOn v K volume :=
    IntegrableOn.mono_set (hv6.integrable (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))) hK_sub_trunc
  have hDv_intK : IntegrableOn Dv K volume :=
    IntegrableOn.mono_set (hDv2.integrable (by norm_num)) hK_sub_trunc
  have hpHc_intK : IntegrableOn (fun x ↦ pH x - c) K volume := by
    have hcont_re : ContinuousOn (fun x ↦ (pH x).re) K := fun x hx ↦
      (hpH_re x (hK_sub_Ω hx)).1.continuousAt.continuousWithinAt
    have hcont_im : ContinuousOn (fun x ↦ (pH x).im) K := fun x hx ↦
      (hpH_im x (hK_sub_Ω hx)).1.continuousAt.continuousWithinAt
    have hcont : ContinuousOn (fun x ↦ pH x - c) K := by
      have hEq : (fun x ↦ pH x - c) = fun x ↦ ((pH x).re : ℂ) + Complex.I * ((pH x).im : ℂ) - c :=
        funext fun x ↦ by apply Complex.ext <;> simp
      rw [hEq]
      exact ((Complex.continuous_ofReal.comp_continuousOn hcont_re).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont_im))).sub
        continuousOn_const
    have hfinK : volume K < ⊤ := (measure_mono hK_sub_trunc).trans_lt hfin_trunc
    exact IntegrableOn.of_bound hfinK (hcont.aestronglyMeasurable hK_meas) M_π
      ((ae_restrict_iff' hK_meas).2 (ae_of_all _ fun x hx ↦ hpHc_bdd x (by
        have h2 := hx.2; rw [mem_ball_zero_iff, not_lt] at h2; exact h2)))
  obtain ⟨C₁, C₂, _, _, hC_rad⟩ := exists_deriv_bounds_radialCutoff
  have hpdη_bdd : ∀ k : Fin 3, ∀ x : Euclid3, |partialDerivReal k η x| ≤ C₁ / (2 * R₀) :=
    fun k x ↦ by
      rw [hη_pd, abs_neg]; exact (hC_rad (by positivity : 0 < 2 * R₀) x).1 k
  have hlapη_bdd : ∀ x : Euclid3, |lapη x| ≤ 3 * (C₂ / (2 * R₀) ^ 2) := fun x ↦ by
    calc |lapη x| ≤ ∑ m : Fin 3, |partialDerivReal m (partialDerivReal m η) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin 3, C₂ / (2 * R₀) ^ 2 := Finset.sum_le_sum fun m _ ↦ by
          rw [hη_pd2, abs_neg]; exact (hC_rad (by positivity : 0 < 2 * R₀) x).2 m
      _ = 3 * (C₂ / (2 * R₀) ^ 2) := by simp [Finset.sum_const]
  have hd_zero_notK : ∀ x ∉ K, d x = 0 := fun x hx ↦ by
    have hor : 4 * R₀ < ‖x‖ ∨ ‖x‖ < 2 * R₀ := by
      by_contra h; push Not at h
      exact hx ⟨mem_closedBall_zero_iff.2 h.1, fun hb ↦ not_lt.2 h.2 (mem_ball_zero_iff.1 hb)⟩
    dsimp only [d]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases hor with hgt | hlt
    · rw [hη_pd_zero_out k x hgt, Complex.ofReal_zero, zero_mul]
    · rw [hη_pd_zero_in k x hlt, Complex.ofReal_zero, zero_mul]
  have hF_zero_notK : ∀ x ∉ K, F x = 0 := fun x hx ↦ by
    have hor : 4 * R₀ < ‖x‖ ∨ ‖x‖ < 2 * R₀ := by
      by_contra h; push Not at h
      exact hx ⟨mem_closedBall_zero_iff.2 h.1, fun hb ↦ not_lt.2 h.2 (mem_ball_zero_iff.1 hb)⟩
    ext j
    dsimp only [F, lapη]
    rw [WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
    rcases hor with hgt | hlt
    · have hs1 : ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Dv x (j, k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hη_pd_zero_out k x hgt, Complex.ofReal_zero, zero_mul]
      have hs2 : ∑ m : Fin 3, partialDerivReal m (partialDerivReal m η) x = 0 :=
        Finset.sum_eq_zero fun m _ ↦ hη_pd2_zero_out m x hgt
      simp only [hs1, hs2, hη_pd_zero_out j x hgt, Complex.ofReal_zero]; ring
    · have hs1 : ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Dv x (j, k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hη_pd_zero_in k x hlt, Complex.ofReal_zero, zero_mul]
      have hs2 : ∑ m : Fin 3, partialDerivReal m (partialDerivReal m η) x = 0 :=
        Finset.sum_eq_zero fun m _ ↦ hη_pd2_zero_in m x hlt
      simp only [hs1, hs2, hη_pd_zero_in j x hlt, Complex.ofReal_zero]; ring
  have hd_int : Integrable d volume := by
    refine integrable_of_integrableOn_of_eq_zero_compl hK_meas ?_ hd_zero_notK
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have hvk : IntegrableOn (fun x ↦ v x k) K volume :=
      (EuclideanSpace.proj (𝕜 := ℂ) k : Vec3C →L[ℂ] ℂ).integrable_comp hv_intK
    exact hvk.bdd_mul
      (Complex.continuous_ofReal.comp
        (contDiff_partialDerivReal k hη_cd).continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simp only [Complex.norm_real, Real.norm_eq_abs]
        exact hpdη_bdd k x)
  have hF_int : Integrable F volume := by
    refine integrable_of_integrableOn_of_eq_zero_compl hK_meas ?_ hF_zero_notK
    have hcomp : ∀ j : Fin 3, IntegrableOn (fun x ↦ F x j) K volume := fun j ↦ by
      have h1 : IntegrableOn (fun x ↦
          -(2 : ℂ) * ∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Dv x (j, k)) K volume := by
        refine (integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul _
        have hDjk : IntegrableOn (fun x ↦ Dv x (j, k)) K volume :=
          (EuclideanSpace.proj (𝕜 := ℂ) (j, k) : Mat3C →L[ℂ] ℂ).integrable_comp hDv_intK
        exact hDjk.bdd_mul
          (Complex.continuous_ofReal.comp
            (contDiff_partialDerivReal k hη_cd).continuous).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            simp only [Complex.norm_real, Real.norm_eq_abs]
            exact hpdη_bdd k x)
      have h2 : IntegrableOn (fun x ↦ (lapη x : ℂ) * v x j) K volume := by
        have hvj : IntegrableOn (fun x ↦ v x j) K volume :=
          (EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).integrable_comp hv_intK
        have hlap_cont : Continuous lapη :=
          continuous_finsetSum Finset.univ fun m _ ↦
            (contDiff_partialDerivReal m (contDiff_partialDerivReal m hη_cd)).continuous
        exact hvj.bdd_mul (Complex.continuous_ofReal.comp hlap_cont).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            simp only [Complex.norm_real, Real.norm_eq_abs]
            exact hlapη_bdd x)
      have h3 : IntegrableOn (fun x ↦ (partialDerivReal j η x : ℂ) * (pH x - c)) K volume :=
        hpHc_intK.bdd_mul
          (Complex.continuous_ofReal.comp
            (contDiff_partialDerivReal j hη_cd).continuous).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            simp only [Complex.norm_real, Real.norm_eq_abs]
            exact hpdη_bdd j x)
      exact (h1.sub h2).add h3
    have hF_meas : AEStronglyMeasurable F (volume.restrict K) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp_aestronglyMeasurable
        (aestronglyMeasurable_iff_aemeasurable.2
          (aemeasurable_pi_iff.2 fun j ↦ (hcomp j).aestronglyMeasurable.aemeasurable))
    have hdom : IntegrableOn (fun x ↦ ∑ j : Fin 3, ‖F x j‖) K volume :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hcomp j).norm
    refine hdom.mono' hF_meas (ae_of_all _ fun x ↦ ?_)
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith [norm_nonneg (F x 0), norm_nonneg (F x 1), norm_nonneg (F x 2)]
  -- Divergence identity on `univ`.
  have hdiv_univ : ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) ψ →
      ∫ x : Euclid3, ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ) =
        -∫ x : Euclid3, d x * (ψ x : ℂ) := by
    intro ψ hψ
    have h0 := hsol.2.2.2.1 (fun x ↦ η x * ψ x) (hmul_scs hψ)
    have hpt : ∀ x : Euclid3,
        ∑ k : Fin 3, v x k * (partialDerivReal k (fun y ↦ η y * ψ y) x : ℂ) =
          (∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ)) + d x * (ψ x : ℂ) := fun x ↦ by
      simp_rw [partialDerivReal_mul_eq hη_cd hψ.2.1 _ x]
      simp only [u, d, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hpt] at h0
    have hint1 : IntegrableOn (fun x ↦ ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ))
        Ω volume := by
      refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
      have hterm := integrableOn_mul_scs_complex (hhess.1 k 0).1.1 (hhess.1 k 0).2.1
        (hmul_scs (hψ.partialDerivReal k))
      refine hterm.congr_fun (fun x _ ↦ ?_) hΩ.isOpen.measurableSet
      simp [u, PiLp.smul_apply]; ring
    have hint2 : IntegrableOn (fun x ↦ d x * (ψ x : ℂ)) Ω volume := by
      obtain ⟨M, hM⟩ := hψ.2.1.continuous.bounded_above_of_compact_support hψ.1
      have hmul : IntegrableOn (fun x ↦ (ψ x : ℂ) * d x) Ω volume :=
        hd_int.integrableOn.bdd_mul
          (Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            simp only [Complex.norm_real]
            exact hM x)
      exact hmul.congr_fun (fun x _ ↦ by ring) hΩ.isOpen.measurableSet
    rw [integral_add hint1 hint2] at h0
    have heq1 : ∫ x in Ω, ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ) =
        ∫ x : Euclid3, ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [u, hη_zero_compl x hx]
    have heq2 : ∫ x in Ω, d x * (ψ x : ℂ) = ∫ x : Euclid3, d x * (ψ x : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hd_zero_notK x fun hK ↦ hx (hK_sub_Ω hK)]
    rw [heq1, heq2] at h0
    exact eq_neg_of_add_eq_zero_left h0
  -- Momentum identity on `univ`.
  have hmom_univ : ∀ Φ : Euclid3 → Fin 3 → ℝ,
      (∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun x ↦ Φ x j)) →
      ∫ x : Euclid3, ((∑ j : Fin 3, u x j *
        ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
          (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ)))) -
        π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        ∫ x : Euclid3, ∑ j : Fin 3, F x j * (Φ x j : ℂ) := by
    intro Φ hΦ
    let Ψ : Euclid3 → Fin 3 → ℝ := fun x j ↦ η x * Φ x j
    have hΨ : ∀ j : Fin 3, IsSmoothCompactSupportedOn Ω (fun x ↦ Ψ x j) :=
      fun j ↦ hmul_scs (hΦ j)
    have h0 := hsol.2.2.2.2 Ψ hΨ
    simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, Finset.sum_const_zero, integral_zero,
      Complex.ofReal_zero, add_zero] at h0
    -- Replace `p` by `pH - c` in `h0`.
    have h0_pHc : ∫ x in Ω, ((∑ j : Fin 3, v x j *
        ((Complex.I * (s : ℂ)) * (Ψ x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ)) -
          (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ)))) -
        (pH x - c) * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ)) = 0 := by
      have hdivΨ_int : IntegrableOn (fun x ↦
          c * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ)) Ω volume := by
        refine (integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul c
        have hcs := (hΨ k).partialDerivReal k
        exact ((Complex.continuous_ofReal.comp hcs.2.1.continuous).integrable_of_hasCompactSupport
          (hcs.1.comp_left Complex.ofReal_zero)).integrableOn
      have hdivΨ_zero : ∫ x in Ω,
          c * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ) = 0 := by
        have hint_k : ∀ k : Fin 3, IntegrableOn
            (fun x ↦ (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ)) Ω volume := fun k ↦ by
          have hcs := (hΨ k).partialDerivReal k
          exact ((Complex.continuous_ofReal.comp hcs.2.1.continuous).integrable_of_hasCompactSupport
            (hcs.1.comp_left Complex.ofReal_zero)).integrableOn
        rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
        rw [Finset.sum_eq_zero fun k _ ↦ integral_partialDerivReal_scs_eq_zero k (hΨ k), mul_zero]
      have hbase_int : IntegrableOn (fun x ↦ (∑ j : Fin 3, v x j *
          ((Complex.I * (s : ℂ)) * (Ψ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ)) -
            (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ)))) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ)) Ω volume := by
        have hv_term : IntegrableOn (fun x ↦ ∑ j : Fin 3, v x j *
            ((Complex.I * (s : ℂ)) * (Ψ x j : ℂ) -
              (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j : ℝ) : ℂ) +
              (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ)) -
              (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ))))
            Ω volume := by
          refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
          have ht1 := (integrableOn_mul_scs_complex (hhess.1 j 0).1.1 (hhess.1 j 0).2.1
            (hΨ j)).const_mul (Complex.I * (s : ℂ))
          have hcr_scs : IsSmoothCompactSupportedOn Ω
              (fun x ↦ crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j) := by
            fin_cases j
            · exact ⟨HasCompactSupport.zero, contDiff_const, by simp⟩
            · exact ⟨(hΨ 2).1.neg, (hΨ 2).2.1.neg, (tsupport_neg _).subset.trans (hΨ 2).2.2⟩
            · exact hΨ 1
          have ht2 := (integrableOn_mul_scs_complex (hhess.1 j 0).1.1 (hhess.1 j 0).2.1
            hcr_scs).const_mul (om : ℂ)
          have ht3 : IntegrableOn (fun x ↦ (om : ℂ) * ∑ k : Fin 3, v x j *
              ((crossE1Euclid3 x k * partialDerivReal k (fun y ↦ Ψ y j) x : ℝ) : ℂ)) Ω volume := by
            refine (integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul (om : ℂ)
            have hck : IsSmoothCompactSupportedOn Ω
                (fun x ↦ crossE1Euclid3 x k * partialDerivReal k (fun y ↦ Ψ y j) x) :=
              ⟨((hΨ j).partialDerivReal k).1.mul_left,
                (contDiff_crossE1Euclid3_apply k).mul ((hΨ j).partialDerivReal k).2.1,
                tsupport_mul_subset_right.trans ((hΨ j).partialDerivReal k).2.2⟩
            exact integrableOn_mul_scs_complex (hhess.1 j 0).1.1 (hhess.1 j 0).2.1 hck
          have ht4 : IntegrableOn (fun x ↦ ∑ k : Fin 3, v x j *
              (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ)) Ω volume :=
            integrable_finsetSum Finset.univ fun k _ ↦
              integrableOn_mul_scs_complex (hhess.1 j 0).1.1 (hhess.1 j 0).2.1
                (((hΨ j).partialDerivReal k).partialDerivReal k)
          refine IntegrableOn.congr_fun (((ht1.sub ht2).add ht3).sub ht4) (fun x _ ↦ ?_)
            hΩ.isOpen.measurableSet
          simp only [Pi.sub_apply, Pi.add_apply, Complex.ofReal_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        have hp_term : IntegrableOn (fun x ↦
            p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ)) Ω volume := by
          have hpre := Complex.reCLM.locallyIntegrableOn_comp hsol.2.1
          have hpim := Complex.imCLM.locallyIntegrableOn_comp hsol.2.1
          refine IntegrableOn.congr_fun
            (integrable_finsetSum Finset.univ fun k _ ↦
              integrableOn_mul_scs_complex hpre hpim ((hΨ k).partialDerivReal k))
            (fun x _ ↦ by rw [Finset.mul_sum]) hΩ.isOpen.measurableSet
        exact hv_term.sub hp_term
      have h0_eq : ∫ x in Ω, ((∑ j : Fin 3, v x j *
          ((Complex.I * (s : ℂ)) * (Ψ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ)) -
            (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ)))) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ)) = 0 := by
        rw [← h0]
        refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
        have hsum : ∀ j : Fin 3,
            ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
              (fun y ↦ Ψ y j) x : ℂ) =
            ∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ) :=
          fun j ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [multiIndexPartialDeriv_twice_eq k (hΨ j).2.1]
        simp_rw [hsum]
      have hae : (fun x ↦ (∑ j : Fin 3, v x j *
            ((Complex.I * (s : ℂ)) * (Ψ x j : ℂ) -
              (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j : ℝ) : ℂ) +
              (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ)) -
              (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ)))) -
            (pH x - c) * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ)) =ᵐ[
              volume.restrict Ω]
          fun x ↦ ((∑ j : Fin 3, v x j *
            ((Complex.I * (s : ℂ)) * (Ψ x j : ℂ) -
              (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j : ℝ) : ℂ) +
              (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ)) -
              (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ)))) -
            p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ)) +
            c * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ) := by
        filter_upwards [hpH_ae] with x hx
        rw [hx]; ring
      rw [integral_congr_ae hae, integral_add hbase_int hdivΨ_int, h0_eq, hdivΨ_zero, add_zero]
    -- Expand `Ψ = η * Φ` using product rules and `(e₁ × x) · ∇η = 0`.
    let LstarΦ : Euclid3 → ℂ := fun x ↦
      (∑ j : Fin 3, u x j *
        ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
          (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
          (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
          (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ)))) -
        π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)
    let comm1 : Euclid3 → ℂ := fun x ↦
      ∑ j : Fin 3, ∑ k : Fin 3,
        v x j * (partialDerivReal k (fun y ↦ partialDerivReal k η y * Φ y j) x : ℂ)
    let comm2 : Euclid3 → ℂ := fun x ↦
      ∑ j : Fin 3, (v x j * ((lapη x : ℂ) * (Φ x j : ℂ)) -
        (pH x - c) * ((partialDerivReal j η x : ℂ) * (Φ x j : ℂ)))
    have hpt_mom : ∀ x : Euclid3,
        ((∑ j : Fin 3, v x j *
          ((Complex.I * (s : ℂ)) * (Ψ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ)) -
            (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ)))) -
          (pH x - c) * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ)) =
        LstarΦ x - (2 : ℂ) * comm1 x + comm2 x := fun x ↦ by
      have hcr : ∀ j : Fin 3, crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j =
          η x * crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j := fun j ↦ by
        fin_cases j <;> simp [Ψ]
      have hrot_j : ∀ j : Fin 3,
          ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ) =
          (η x : ℂ) * ∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
            (partialDerivReal k (fun y ↦ Φ y j) x : ℂ) := fun j ↦ by
        have hr : ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (fun y ↦ Ψ y j) x =
            η x * ∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k (fun y ↦ Φ y j) x := by
          simp_rw [show (fun y ↦ Ψ y j) = fun y ↦ η y * Φ y j from rfl,
            partialDerivReal_mul_eq hη_cd (hΦ j).2.1 _ x, mul_add]
          rw [Finset.sum_add_distrib]
          have hz : ∑ k : Fin 3, crossE1Euclid3 x k * (partialDerivReal k η x * Φ x j) = 0 := by
            have hEq : (∑ k : Fin 3, crossE1Euclid3 x k * (partialDerivReal k η x * Φ x j)) =
                (∑ k : Fin 3, crossE1Euclid3 x k * partialDerivReal k η x) * Φ x j := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hEq, hη_rot x, zero_mul]
          rw [hz, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hC := congrArg ((↑) : ℝ → ℂ) hr
        simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hC
      have hlap_j : ∀ j : Fin 3,
          ∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ) =
            (η x : ℂ) *
              ∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ) +
              (2 : ℂ) * ∑ k : Fin 3,
                (partialDerivReal k (fun y ↦ partialDerivReal k η y * Φ y j) x : ℂ) -
              (lapη x : ℂ) * (Φ x j : ℂ) := fun j ↦ by
        have hsum : ∀ k : Fin 3,
            partialDerivReal k (partialDerivReal k (fun y ↦ η y * Φ y j)) x =
              η x * partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x +
                2 * partialDerivReal k (fun y ↦ partialDerivReal k η y * Φ y j) x -
                partialDerivReal k (partialDerivReal k η) x * Φ x j := fun k ↦ by
          rw [partialDerivReal_twice_mul_eq hη_cd (hΦ j).2.1 k x,
            partialDerivReal_mul_eq (contDiff_partialDerivReal k hη_cd) (hΦ j).2.1 k x]
          ring
        have hEq : (∑ k : Fin 3, partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x) =
            η x * (∑ k : Fin 3, partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x) +
              2 * (∑ k : Fin 3, partialDerivReal k (fun y ↦ partialDerivReal k η y * Φ y j) x) -
              lapη x * Φ x j := by
          simp_rw [show (fun y ↦ Ψ y j) = fun y ↦ η y * Φ y j from rfl, hsum]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, lapη]
        have hC := congrArg ((↑) : ℝ → ℂ) hEq
        simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
          using hC
      have hdiv_Ψ : ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ) =
          (η x : ℂ) * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ) +
            ∑ j : Fin 3, (partialDerivReal j η x : ℂ) * (Φ x j : ℂ) := by
        simp_rw [show ∀ k, (fun y ↦ Ψ y k) = fun y ↦ η y * Φ y k from fun _ ↦ rfl,
          partialDerivReal_mul_eq hη_cd (hΦ _).2.1 _ x, Complex.ofReal_add, Complex.ofReal_mul]
        rw [Finset.sum_add_distrib, Finset.mul_sum, add_comm]
      have hterm_j : ∀ j : Fin 3,
          v x j * ((Complex.I * (s : ℂ)) * (Ψ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ)) -
            (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ))) =
          u x j * ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
            (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ))) -
          (2 : ℂ) * (∑ k : Fin 3,
            v x j * (partialDerivReal k (fun y ↦ partialDerivReal k η y * Φ y j) x : ℂ)) +
          v x j * ((lapη x : ℂ) * (Φ x j : ℂ)) := fun j ↦ by
        rw [hcr j, hrot_j j, hlap_j j]
        simp only [Ψ, u, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← Finset.mul_sum]
        ring
      have hsum_v : ∑ j : Fin 3, v x j *
          ((Complex.I * (s : ℂ)) * (Ψ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Ψ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Ψ y j) x : ℂ)) -
            (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Ψ y j)) x : ℂ))) =
          (∑ j : Fin 3, u x j *
            ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
              (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
              (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
              (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ)))) -
            (2 : ℂ) * comm1 x + ∑ j : Fin 3, v x j * ((lapη x : ℂ) * (Φ x j : ℂ)) := by
        simp_rw [hterm_j]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hp_split : (pH x - c) * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Ψ y k) x : ℂ) =
          π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ) +
            ∑ j : Fin 3, (pH x - c) * ((partialDerivReal j η x : ℂ) * (Φ x j : ℂ)) := by
        rw [hdiv_Ψ, mul_add]
        congr 1
        · dsimp only [π]; ring
        · rw [Finset.mul_sum]
      rw [hsum_v, hp_split]
      dsimp only [LstarΦ, comm2]
      rw [Finset.sum_sub_distrib]; ring
    -- Integrability of `LstarΦ`, `comm1`, `comm2` on `Ω`.
    have hcomm1_int : IntegrableOn comm1 Ω volume :=
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
        integrableOn_mul_scs_complex (hhess.1 j k).1.1 (hhess.1 j k).2.1
          ((hpd_scs k (hΦ j)).partialDerivReal k)
    have hcomm2_int : IntegrableOn comm2 Ω volume := by
      refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
      have h1 : IntegrableOn (fun x ↦ v x j * ((lapη x * Φ x j : ℝ) : ℂ)) Ω volume := by
        have hscs : IsSmoothCompactSupportedOn Ω (fun x ↦ lapη x * Φ x j) := by
          have hlap_cd : ContDiff ℝ ∞ lapη := ContDiff.sum fun m _ ↦
            contDiff_partialDerivReal m (contDiff_partialDerivReal m hη_cd)
          refine ⟨(hΦ j).1.mul_left, hlap_cd.mul (hΦ j).2.1, ?_⟩
          refine (closure_minimal (fun x hx ↦ ?_) isOpen_ball.isClosed_compl).trans
            hcompl_ball_sub_Ω
          rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
          by_contra hlt; push Not at hlt
          exact hx (by
            dsimp only [lapη]
            rw [Finset.sum_eq_zero fun m _ ↦ hη_pd2_zero_in m x hlt, zero_mul])
        exact integrableOn_mul_scs_complex (hhess.1 j 0).1.1 (hhess.1 j 0).2.1 hscs
      have h2 : IntegrableOn (fun x ↦ (pH x - c) * ((partialDerivReal j η x : ℂ) * (Φ x j : ℂ)))
          Ω volume := by
        obtain ⟨M, hM⟩ := (hΦ j).2.1.continuous.bounded_above_of_compact_support (hΦ j).1
        refine integrableOn_of_integrableOn_subset_of_eq_zero hK_meas hΩ.isOpen.measurableSet
          hK_sub_Ω ?_ fun x hx ↦ ?_
        · have hprod : IntegrableOn (fun x ↦
              ((partialDerivReal j η x * Φ x j : ℝ) : ℂ) * (pH x - c)) K volume :=
            hpHc_intK.bdd_mul
              (Complex.continuous_ofReal.comp ((contDiff_partialDerivReal j hη_cd).continuous.mul
                (hΦ j).2.1.continuous)).aestronglyMeasurable
              (ae_of_all _ fun x ↦ by
                simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (hpdη_bdd j x) (by simpa [Real.norm_eq_abs] using hM x)
                  (abs_nonneg _) (by positivity))
          refine hprod.congr_fun (fun x _ ↦ ?_) hK_meas
          simp only [Complex.ofReal_mul]; ring
        · have hor : 4 * R₀ < ‖x‖ ∨ ‖x‖ < 2 * R₀ := by
            by_contra h; push Not at h
            exact hx ⟨mem_closedBall_zero_iff.2 h.1, fun hb ↦ not_lt.2 h.2 (mem_ball_zero_iff.1 hb)⟩
          rcases hor with hgt | hlt
          · rw [hη_pd_zero_out j x hgt, Complex.ofReal_zero, zero_mul, mul_zero]
          · rw [hη_pd_zero_in j x hlt, Complex.ofReal_zero, zero_mul, mul_zero]
      refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) hΩ.isOpen.measurableSet
      simp [Complex.ofReal_mul]
    have hLstar_int : IntegrableOn LstarΦ Ω volume := by
      have hv_part : IntegrableOn (fun x ↦ ∑ j : Fin 3, u x j *
          ((Complex.I * (s : ℂ)) * (Φ x j : ℂ) -
            (om : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            (om : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
            (∑ k : Fin 3, (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ))))
          Ω volume := by
        refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
        have ht1 := (integrableOn_mul_scs_complex (hhess.1 j 0).1.1 (hhess.1 j 0).2.1
          (hmul_scs (hΦ j))).const_mul (Complex.I * (s : ℂ))
        have hcr_scs : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3)
            (fun x ↦ crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j) := by
          fin_cases j
          · exact ⟨HasCompactSupport.zero, contDiff_const, subset_univ _⟩
          · exact ⟨(hΦ 2).1.neg, (hΦ 2).2.1.neg, subset_univ _⟩
          · exact hΦ 1
        have ht2 := (integrableOn_mul_scs_complex (hhess.1 j 0).1.1 (hhess.1 j 0).2.1
          (hmul_scs hcr_scs)).const_mul (om : ℂ)
        have ht3 : IntegrableOn (fun x ↦ (om : ℂ) * ∑ k : Fin 3, v x j *
            ((η x * (crossE1Euclid3 x k * partialDerivReal k (fun y ↦ Φ y j) x) : ℝ) : ℂ))
            Ω volume := by
          refine (integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul (om : ℂ)
          have hck : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3)
              (fun x ↦ crossE1Euclid3 x k * partialDerivReal k (fun y ↦ Φ y j) x) :=
            ⟨((hΦ j).partialDerivReal k).1.mul_left,
              (contDiff_crossE1Euclid3_apply k).mul ((hΦ j).partialDerivReal k).2.1, subset_univ _⟩
          exact integrableOn_mul_scs_complex (hhess.1 j 0).1.1 (hhess.1 j 0).2.1 (hmul_scs hck)
        have ht4 : IntegrableOn (fun x ↦ ∑ k : Fin 3, v x j *
            ((η x * partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℝ) : ℂ))
            Ω volume :=
          integrable_finsetSum Finset.univ fun k _ ↦
            integrableOn_mul_scs_complex (hhess.1 j 0).1.1 (hhess.1 j 0).2.1
              (hmul_scs (((hΦ j).partialDerivReal k).partialDerivReal k))
        refine IntegrableOn.congr_fun (((ht1.sub ht2).add ht3).sub ht4) (fun x _ ↦ ?_)
          hΩ.isOpen.measurableSet
        simp only [Pi.sub_apply, Pi.add_apply, u, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        have hs3 : ∑ k : Fin 3, v x j * ((η x : ℂ) *
            ((crossE1Euclid3 x k : ℂ) * (partialDerivReal k (fun y ↦ Φ y j) x : ℂ))) =
            v x j * (η x : ℂ) * ∑ k : Fin 3,
              (crossE1Euclid3 x k : ℂ) * (partialDerivReal k (fun y ↦ Φ y j) x : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hs4 : ∑ k : Fin 3, v x j * ((η x : ℂ) *
            (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ)) =
            v x j * (η x : ℂ) * ∑ k : Fin 3,
              (partialDerivReal k (partialDerivReal k (fun y ↦ Φ y j)) x : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hs3, hs4]; ring
      have hπ_part : IntegrableOn (fun x ↦
          π x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) Ω volume := by
        have hπ_meas : AEStronglyMeasurable π (volume.restrict Ω) := by
          have hp_meas : AEStronglyMeasurable pH (volume.restrict Ω) :=
            hsol.2.1.aestronglyMeasurable.congr hpH_ae.symm
          exact (Complex.continuous_ofReal.comp hη_cd.continuous).aestronglyMeasurable.mul
            (hp_meas.sub aestronglyMeasurable_const)
        have hdiv_int : Integrable (fun x ↦
            ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) (volume.restrict Ω) :=
          integrable_finsetSum Finset.univ fun k _ ↦
            ((Complex.continuous_ofReal.comp
              ((hΦ k).partialDerivReal k).2.1.continuous).integrable_of_hasCompactSupport
              (((hΦ k).partialDerivReal k).1.comp_left Complex.ofReal_zero)).integrableOn
        exact hdiv_int.bdd_mul hπ_meas (ae_of_all _ hπ_bdd)
      exact hv_part.sub hπ_part
    simp_rw [hpt_mom] at h0_pHc
    have hLsub : IntegrableOn (fun x ↦ LstarΦ x - (2 : ℂ) * comm1 x) Ω volume :=
      hLstar_int.sub (hcomm1_int.const_mul 2)
    rw [integral_add hLsub hcomm2_int, integral_sub hLstar_int (hcomm1_int.const_mul 2),
      integral_const_mul] at h0_pHc
    -- Integrate `comm1` by parts using `hasWeakGradVec_ibp_complex`.
    have hcomm1_ibp : ∫ x in Ω, comm1 x =
        -∫ x in Ω, ∑ j : Fin 3, ∑ k : Fin 3,
          Dv x (j, k) * ((partialDerivReal k η x : ℂ) * (Φ x j : ℂ)) := by
      have hint_v : ∀ j k : Fin 3, IntegrableOn (fun x ↦
          v x j * (partialDerivReal k (fun y ↦ partialDerivReal k η y * Φ y j) x : ℂ))
          Ω volume := fun j k ↦
        integrableOn_mul_scs_complex (hhess.1 j k).1.1 (hhess.1 j k).2.1
          ((hpd_scs k (hΦ j)).partialDerivReal k)
      have hint_D : ∀ j k : Fin 3, IntegrableOn (fun x ↦
          Dv x (j, k) * ((partialDerivReal k η x : ℂ) * (Φ x j : ℂ))) Ω volume := fun j k ↦ by
        refine (integrableOn_mul_scs_complex (hhess.1 j k).1.2.1 (hhess.1 j k).2.2.1
          (hpd_scs k (hΦ j))).congr_fun (fun x _ ↦ ?_) hΩ.isOpen.measurableSet
        simp [Complex.ofReal_mul]
      dsimp only [comm1]
      rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
        hint_v j k]
      rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
        hint_D j k]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun k _ ↦ hint_v j k,
        integral_finsetSum Finset.univ fun k _ ↦ hint_D j k, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simpa [Complex.ofReal_mul] using hasWeakGradVec_ibp_complex hhess.1 j k
        (hpd_scs k (hΦ j))
    have hFΦ_int : IntegrableOn (fun x ↦ ∑ j : Fin 3, F x j * (Φ x j : ℂ)) Ω volume := by
      refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
      obtain ⟨M, hM⟩ := (hΦ j).2.1.continuous.bounded_above_of_compact_support (hΦ j).1
      have hFj : IntegrableOn (fun x ↦ F x j) Ω volume :=
        ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).integrable_comp hF_int).integrableOn
      have hmul : IntegrableOn (fun x ↦ (Φ x j : ℂ) * F x j) Ω volume :=
        hFj.bdd_mul (Complex.continuous_ofReal.comp (hΦ j).2.1.continuous).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by simp only [Complex.norm_real]; exact hM x)
      exact hmul.congr_fun (fun x _ ↦ by ring) hΩ.isOpen.measurableSet
    have hD_int : IntegrableOn (fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
        Dv x (j, k) * ((partialDerivReal k η x : ℂ) * (Φ x j : ℂ))) Ω volume :=
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ by
        refine (integrableOn_mul_scs_complex (hhess.1 j k).1.2.1 (hhess.1 j k).2.2.1
          (hpd_scs k (hΦ j))).congr_fun (fun x _ ↦ ?_) hΩ.isOpen.measurableSet
        simp [Complex.ofReal_mul]
    have hcomb : (2 : ℂ) * (∫ x in Ω, ∑ j : Fin 3, ∑ k : Fin 3,
          Dv x (j, k) * ((partialDerivReal k η x : ℂ) * (Φ x j : ℂ))) +
        ∫ x in Ω, comm2 x = -∫ x in Ω, ∑ j : Fin 3, F x j * (Φ x j : ℂ) := by
      rw [← integral_const_mul, ← integral_add (hD_int.const_mul 2) hcomm2_int, ← integral_neg]
      refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
      dsimp only [comm2]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [F]
      rw [WithLp.ofLp_toLp]
      have hs : ∑ k : Fin 3, (2 : ℂ) * (Dv x (j, k) * ((partialDerivReal k η x : ℂ) *
          (Φ x j : ℂ))) = (2 : ℂ) * (∑ k : Fin 3, (partialDerivReal k η x : ℂ) * Dv x (j, k)) *
          (Φ x j : ℂ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]; ring
    rw [hcomm1_ibp, mul_neg, sub_neg_eq_add, add_assoc, hcomb, add_neg_eq_zero] at h0_pHc
    have heqL : ∫ x in Ω, LstarΦ x = ∫ x : Euclid3, LstarΦ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [LstarΦ, u, π, hη_zero_compl x hx]
    have heqR : ∫ x in Ω, ∑ j : Fin 3, F x j * (Φ x j : ℂ) =
        ∫ x : Euclid3, ∑ j : Fin 3, F x j * (Φ x j : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hF_zero_notK x fun hK ↦ hx (hK_sub_Ω hK)]
    rw [← heqL, ← heqR]
    exact h0_pHc
  have hπ_meas_all : AEStronglyMeasurable π volume := by
    have hπ_Ω : AEStronglyMeasurable π (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp hη_cd.continuous).aestronglyMeasurable.mul
        ((hsol.2.1.aestronglyMeasurable.congr hpH_ae.symm).sub aestronglyMeasurable_const)
    have hEq : Ω.indicator π = π := by
      funext x; by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, π, hη_zero_compl x hx]
    rw [← hEq]
    exact (aestronglyMeasurable_indicator_iff hΩ.isOpen.measurableSet).2 hπ_Ω
  refine ⟨pH, DpH, c, a₀, R₀, C_p, u, F, π, d, M_π, hR₀, hCp, hMπ_nn, hcompl,
    hpH_ae, hDpH_ae, hDpH_dec, hpH_dec,
    fun x hx ↦ by simp [u, hη_one x hx], hu_memLp, hπ_bdd, hπ_meas_all,
    hF_int, fun x hx ↦ hF_zero_notK x fun hK ↦ not_le.2 hx (mem_closedBall_zero_iff.1 hK.1),
    hd_int, fun x hx ↦ hd_zero_notK x fun hK ↦ not_le.2 hx (mem_closedBall_zero_iff.1 hK.1),
    hdiv_univ, hmom_univ⟩

end WholeSpaceCutoff


end TauCeti.PDE
