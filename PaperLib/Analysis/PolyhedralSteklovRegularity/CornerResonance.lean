module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SectorMode

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inhomogeneous Steklov Corner Step and Logarithmic-Power Resonance Dichotomy

Non-resonant solvability and uniqueness of the inhomogeneous angular boundary-value problem
$-\Psi'' - \mu^2 \Psi = 0$ on $[-\omega/2, \omega/2]$ with $-\Psi'(-\omega/2) = c_-$ and
$\Psi'(\omega/2) = c_+$, the resonant Fredholm compatibility dichotomy at
$\mu = \lambda_m(\omega) = m\pi / \omega$ ($m \ge 1$), the polynomial Steklov corner step
$1 - (\sigma / \sin(\omega / 2))\,x$, and the shifted logarithmic-power harmonic modes
$W_{m, \omega}$ resolving inhomogeneous ray fluxes without logarithmic boundary remainders.

## Main declarations

- `MeasureTheory.sin_mul_ne_zero_iff_ne_cornerNeumannExponent`: non-resonance equivalence
  $\sin(\mu\omega) \ne 0 \iff \forall m \ge 1,\, \mu \ne \lambda_m(\omega)$
- `MeasureTheory.inhomogeneousAngularMode`,
  `MeasureTheory.inhomogeneousAngularMode_solves_bvp`,
  `MeasureTheory.eq_inhomogeneousAngularMode_of_bvp`: explicit non-resonant angular profile,
  smoothness, boundary-value solvability, and classical uniqueness on $[-\omega/2, \omega/2]$
- `MeasureTheory.exists_resonant_angular_bvp_iff`: resonant Fredholm alternative
  ($c_- + (-1)^m c_+ = 0$) at $\mu = \lambda_m(\omega)$ ($m \ge 1$)
- `MeasureTheory.steklovCornerLinearStep`, `MeasureTheory.steklovCornerLinearStep_spec`: polynomial
  Steklov corner step with constant outward normal derivative $\sigma$ on both boundary rays
- `MeasureTheory.shiftedLogHarmonicMode`, `MeasureTheory.resonantInhomogeneousSectorMode`,
  `MeasureTheory.resonantInhomogeneousSectorMode_spec`: shifted logarithmic-power harmonic mode and
  complete pure-power resolution of arbitrary inhomogeneous ray fluxes $(c_-, c_+)$ at resonance
-/

namespace MeasureTheory

section SteklovCornerResonance

open Set Filter
open scoped Topology

/-- For $\omega > 0$ and $\mu > 0$, non-resonance $\sin(\mu\omega) \ne 0$ holds if and only if
$\mu \ne \lambda_m(\omega)$ for every integer $m \ge 1$. -/
public theorem sin_mul_ne_zero_iff_ne_cornerNeumannExponent {ω μ : ℝ} (hω : 0 < ω) (hμ : 0 < μ) :
    Real.sin (μ * ω) ≠ 0 ↔ ∀ m : ℕ, 1 ≤ m → μ ≠ cornerNeumannExponent m ω := by
  rw [ne_eq, Real.sin_eq_zero_iff]; push Not
  refine ⟨fun h m _ hμ_eq ↦ ?_, fun h k hk ↦ ?_⟩
  · rw [hμ_eq, cornerNeumannExponent_apply, div_mul_cancel₀ _ hω.ne'] at h
    exact h (m : ℤ) (by push_cast; rfl)
  · have hk_int : 0 < k :=
      Int.cast_pos.mp (pos_of_mul_pos_left (hk ▸ mul_pos hμ hω) Real.pi_pos.le)
    lift k to ℕ using hk_int.le
    refine h k (by omega) ?_
    rw [cornerNeumannExponent_apply, eq_div_iff hω.ne']; simpa using hk.symm

/-- Explicit smooth solution of the non-resonant inhomogeneous angular boundary-value problem
$-\Psi'' - \mu^2 \Psi = 0$ on $[-\omega/2, \omega/2]$ with $-\Psi'(-\omega/2) = c_-$ and
$\Psi'(\omega/2) = c_+$. -/
@[expose] public noncomputable def inhomogeneousAngularMode (ω μ cMinus cPlus θ : ℝ) : ℝ :=
  -(cPlus * Real.cos (μ * (θ + ω / 2)) + cMinus * Real.cos (μ * (ω / 2 - θ))) /
    (μ * Real.sin (μ * ω))

/-- Definitional unfolding of `inhomogeneousAngularMode` as a function of the angle. -/
public lemma inhomogeneousAngularMode_def (ω μ cMinus cPlus : ℝ) :
    inhomogeneousAngularMode ω μ cMinus cPlus = fun θ ↦
      -(cPlus * Real.cos (μ * (θ + ω / 2)) + cMinus * Real.cos (μ * (ω / 2 - θ))) /
        (μ * Real.sin (μ * ω)) := rfl

/-- Pointwise evaluation of `inhomogeneousAngularMode`. -/
@[simp, grind =] public lemma inhomogeneousAngularMode_apply (ω μ cMinus cPlus θ : ℝ) :
    inhomogeneousAngularMode ω μ cMinus cPlus θ =
      -(cPlus * Real.cos (μ * (θ + ω / 2)) + cMinus * Real.cos (μ * (ω / 2 - θ))) /
        (μ * Real.sin (μ * ω)) := rfl

private lemma hasDerivAt_cos_sin_affine (a b θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t + b)) (-a * Real.sin (a * θ + b)) θ ∧
      HasDerivAt (fun t : ℝ ↦ Real.sin (a * t + b)) (a * Real.cos (a * θ + b)) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a θ :=
    ((((hasDerivAt_id θ).const_mul a).add_const b).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one a)
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t + b)) (-Real.sin (a * θ + b) * a) θ :=
    ((Real.hasDerivAt_cos (a * θ + b)).comp θ hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t + b)) (Real.cos (a * θ + b) * a) θ :=
    ((Real.hasDerivAt_sin (a * θ + b)).comp θ hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  exact ⟨hc.congr_deriv (by ring), hs.congr_deriv (by ring)⟩

private lemma hasDerivAt_inhomogeneousAngularMode (ω μ cMinus cPlus θ : ℝ) :
    HasDerivAt (inhomogeneousAngularMode ω μ cMinus cPlus)
      ((cPlus * Real.sin (μ * (θ + ω / 2)) - cMinus * Real.sin (μ * (ω / 2 - θ))) /
        Real.sin (μ * ω)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (μ * (t + ω / 2)))
      (-μ * Real.sin (μ * (θ + ω / 2))) θ := by
    simpa [mul_add] using (hasDerivAt_cos_sin_affine μ (μ * (ω / 2)) θ).1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (μ * (ω / 2 - t)))
      (μ * Real.sin (μ * (ω / 2 - θ))) θ := by
    have hd := (hasDerivAt_cos_sin_affine (-μ) (μ * (ω / 2)) θ).1
    rw [(by ext t; congr 1; ring :
      (fun t : ℝ ↦ Real.cos (-μ * t + μ * (ω / 2))) = fun t ↦ Real.cos (μ * (ω / 2 - t)))] at hd
    exact hd.congr_deriv (by rw [neg_neg]; congr 2; ring)
  refine ((((h1.const_mul cPlus).add (h2.const_mul cMinus)).neg.div_const
      (μ * Real.sin (μ * ω))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  by_cases hμ : μ = 0
  · subst hμ; simp
  · by_cases hs : Real.sin (μ * ω) = 0
    · simp [hs]
    · field_simp; ring

/-- Non-resonant solvability: when $\sin(\mu\omega) \ne 0$,
`inhomogeneousAngularMode ω μ cMinus cPlus` belongs to $C^n(\mathbb{R})$ for every $n$ and
satisfies $-\Psi'' - \mu^2\Psi = 0$ on $\mathbb{R}$, $-\Psi'(-\omega/2) = c_-$, and
$\Psi'(\omega/2) = c_+$. -/
public theorem inhomogeneousAngularMode_solves_bvp {ω μ : ℝ} (hsin : Real.sin (μ * ω) ≠ 0)
    (cMinus cPlus : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (inhomogeneousAngularMode ω μ cMinus cPlus) ∧
      (∀ θ : ℝ,
        -deriv (deriv (inhomogeneousAngularMode ω μ cMinus cPlus)) θ -
          μ ^ 2 * inhomogeneousAngularMode ω μ cMinus cPlus θ = 0) ∧
      -deriv (inhomogeneousAngularMode ω μ cMinus cPlus) (-ω / 2) = cMinus ∧
      deriv (inhomogeneousAngularMode ω μ cMinus cPlus) (ω / 2) = cPlus := by
  have hμ : μ ≠ 0 := fun h0 ↦ hsin (by rw [h0, zero_mul, Real.sin_zero])
  have hd1 : deriv (inhomogeneousAngularMode ω μ cMinus cPlus) = fun θ ↦
      (cPlus * Real.sin (μ * (θ + ω / 2)) - cMinus * Real.sin (μ * (ω / 2 - θ))) /
        Real.sin (μ * ω) :=
    funext fun θ ↦ (hasDerivAt_inhomogeneousAngularMode ω μ cMinus cPlus θ).deriv
  refine ⟨by rw [inhomogeneousAngularMode_def]; fun_prop, fun θ ↦ ?_, ?_, ?_⟩
  · rw [hd1]
    have hs1 : HasDerivAt (fun t : ℝ ↦ Real.sin (μ * (t + ω / 2)))
        (μ * Real.cos (μ * (θ + ω / 2))) θ := by
      simpa [mul_add] using (hasDerivAt_cos_sin_affine μ (μ * (ω / 2)) θ).2
    have hs2 : HasDerivAt (fun t : ℝ ↦ Real.sin (μ * (ω / 2 - t)))
        (-μ * Real.cos (μ * (ω / 2 - θ))) θ := by
      have hd := (hasDerivAt_cos_sin_affine (-μ) (μ * (ω / 2)) θ).2
      rw [(by ext t; congr 1; ring :
        (fun t : ℝ ↦ Real.sin (-μ * t + μ * (ω / 2))) = fun t ↦ Real.sin (μ * (ω / 2 - t)))] at hd
      exact hd.congr_deriv (by congr 2; ring)
    have hd2 : HasDerivAt
        (fun t : ℝ ↦
          (cPlus * Real.sin (μ * (t + ω / 2)) - cMinus * Real.sin (μ * (ω / 2 - t))) /
            Real.sin (μ * ω))
        ((cPlus * (μ * Real.cos (μ * (θ + ω / 2))) -
            cMinus * (-μ * Real.cos (μ * (ω / 2 - θ)))) / Real.sin (μ * ω)) θ :=
      (((hs1.const_mul cPlus).sub (hs2.const_mul cMinus)).div_const
        (Real.sin (μ * ω))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hd2.deriv, inhomogeneousAngularMode_apply]; field_simp; ring
  · rw [congrFun hd1 (-ω / 2), (by ring : μ * (-ω / 2 + ω / 2) = 0),
      (by ring : μ * (ω / 2 - -ω / 2) = μ * ω), Real.sin_zero, mul_zero, zero_sub]; field_simp
  · rw [congrFun hd1 (ω / 2), (by ring : μ * (ω / 2 + ω / 2) = μ * ω),
      (by ring : μ * (ω / 2 - ω / 2) = 0), Real.sin_zero, mul_zero, sub_zero]; field_simp

private lemma eq_left_of_hasDerivAt_zero {a b : ℝ} {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g 0 x) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    g θ = g a := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt
      (hg_cont.mono (Icc_subset_Icc_right hθ.2))
      (fun x hx ↦ hg_deriv x ⟨hx.1, hx.2.trans_le hθ.2⟩)
    linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

private lemma angular_ode_wronskian_rep {ω μ : ℝ} (hω : 0 < ω) {Ψ : ℝ → ℝ}
    (hΨ0 : ∀ θ ∈ Icc (-ω / 2) (ω / 2), DifferentiableAt ℝ Ψ θ)
    (hΨ1 : ContinuousOn (deriv Ψ) (Icc (-ω / 2) (ω / 2)))
    (hΨ2 : ∀ θ ∈ Ioo (-ω / 2) (ω / 2), DifferentiableAt ℝ (deriv Ψ) θ)
    (hode : ∀ θ ∈ Ioo (-ω / 2) (ω / 2), -deriv (deriv Ψ) θ - μ ^ 2 * Ψ θ = 0) :
    (∀ θ ∈ Icc (-ω / 2) (ω / 2),
      μ * Ψ θ = μ * Ψ (-ω / 2) * Real.cos (μ * (θ + ω / 2)) +
        deriv Ψ (-ω / 2) * Real.sin (μ * (θ + ω / 2))) ∧
      deriv Ψ (ω / 2) =
        -μ * Ψ (-ω / 2) * Real.sin (μ * ω) + deriv Ψ (-ω / 2) * Real.cos (μ * ω) := by
  have hΨ_cont : ContinuousOn Ψ (Icc (-ω / 2) (ω / 2)) :=
    fun θ hθ ↦ (hΨ0 θ hθ).continuousAt.continuousWithinAt
  let I₁ : ℝ → ℝ := fun θ ↦
    μ * Ψ θ * Real.cos (μ * (θ + ω / 2)) - deriv Ψ θ * Real.sin (μ * (θ + ω / 2))
  let I₂ : ℝ → ℝ := fun θ ↦
    μ * Ψ θ * Real.sin (μ * (θ + ω / 2)) + deriv Ψ θ * Real.cos (μ * (θ + ω / 2))
  have hI₁_cont : ContinuousOn I₁ (Icc (-ω / 2) (ω / 2)) :=
    ((continuousOn_const.mul hΨ_cont).mul (Continuous.continuousOn (by fun_prop))).sub
      (hΨ1.mul (Continuous.continuousOn (by fun_prop)))
  have hI₂_cont : ContinuousOn I₂ (Icc (-ω / 2) (ω / 2)) :=
    ((continuousOn_const.mul hΨ_cont).mul (Continuous.continuousOn (by fun_prop))).add
      (hΨ1.mul (Continuous.continuousOn (by fun_prop)))
  have hcs : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.cos (μ * (t + ω / 2))) (-μ * Real.sin (μ * (θ + ω / 2))) θ ∧
        HasDerivAt (fun t : ℝ ↦ Real.sin (μ * (t + ω / 2))) (μ * Real.cos (μ * (θ + ω / 2))) θ :=
    fun θ ↦ by simpa [mul_add] using hasDerivAt_cos_sin_affine μ (μ * (ω / 2)) θ
  have hI₁_d : ∀ θ ∈ Ioo (-ω / 2) (ω / 2), HasDerivAt I₁ 0 θ := fun θ hθ ↦
    (((((hΨ0 θ ⟨hθ.1.le, hθ.2.le⟩).hasDerivAt.const_mul μ).mul (hcs θ).1).sub
      ((hΨ2 θ hθ).hasDerivAt.mul (hcs θ).2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by linear_combination Real.sin (μ * (θ + ω / 2)) * hode θ hθ)
  have hI₂_d : ∀ θ ∈ Ioo (-ω / 2) (ω / 2), HasDerivAt I₂ 0 θ := fun θ hθ ↦
    (((((hΨ0 θ ⟨hθ.1.le, hθ.2.le⟩).hasDerivAt.const_mul μ).mul (hcs θ).2).add
      ((hΨ2 θ hθ).hasDerivAt.mul (hcs θ).1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by linear_combination -Real.cos (μ * (θ + ω / 2)) * hode θ hθ)
  have h0_ang : μ * (-ω / 2 + ω / 2) = 0 := by ring
  have hI₁_eq : ∀ θ ∈ Icc (-ω / 2) (ω / 2), I₁ θ = μ * Ψ (-ω / 2) := fun θ hθ ↦ by
    rw [eq_left_of_hasDerivAt_zero hI₁_cont hI₁_d hθ]
    simp only [I₁, h0_ang, Real.cos_zero, Real.sin_zero]; ring
  have hI₂_eq : ∀ θ ∈ Icc (-ω / 2) (ω / 2), I₂ θ = deriv Ψ (-ω / 2) := fun θ hθ ↦ by
    rw [eq_left_of_hasDerivAt_zero hI₂_cont hI₂_d hθ]
    simp only [I₂, h0_ang, Real.cos_zero, Real.sin_zero]; ring
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · have h1 := hI₁_eq θ hθ; have h2 := hI₂_eq θ hθ; simp only [I₁, I₂] at h1 h2
    linear_combination -(μ * Ψ θ) * Real.cos_sq_add_sin_sq (μ * (θ + ω / 2)) +
      Real.cos (μ * (θ + ω / 2)) * h1 + Real.sin (μ * (θ + ω / 2)) * h2
  · have hright : ω / 2 ∈ Icc (-ω / 2) (ω / 2) := ⟨by linarith, le_rfl⟩
    have h1 := hI₁_eq (ω / 2) hright; have h2 := hI₂_eq (ω / 2) hright
    simp only [I₁, I₂, (by ring : ω / 2 + ω / 2 = ω)] at h1 h2
    linear_combination -(deriv Ψ (ω / 2)) * Real.cos_sq_add_sin_sq (μ * ω) -
      Real.sin (μ * ω) * h1 + Real.cos (μ * ω) * h2

/-- Non-resonant uniqueness: when $\omega > 0$ and $\sin(\mu\omega) \ne 0$, every classical
solution of $-\Psi'' - \mu^2\Psi = 0$ on $(-\omega/2, \omega/2)$ with $-\Psi'(-\omega/2) = c_-$
and $\Psi'(\omega/2) = c_+$ coincides with `inhomogeneousAngularMode ω μ cMinus cPlus` on
$[-\omega/2, \omega/2]$. -/
public theorem eq_inhomogeneousAngularMode_of_bvp {ω μ cMinus cPlus : ℝ} (hω : 0 < ω)
    (hsin : Real.sin (μ * ω) ≠ 0) {Ψ : ℝ → ℝ}
    (hΨ0 : ∀ θ ∈ Icc (-ω / 2) (ω / 2), DifferentiableAt ℝ Ψ θ)
    (hΨ1 : ContinuousOn (deriv Ψ) (Icc (-ω / 2) (ω / 2)))
    (hΨ2 : ∀ θ ∈ Ioo (-ω / 2) (ω / 2), DifferentiableAt ℝ (deriv Ψ) θ)
    (hode : ∀ θ ∈ Ioo (-ω / 2) (ω / 2), -deriv (deriv Ψ) θ - μ ^ 2 * Ψ θ = 0)
    (hbcMinus : -deriv Ψ (-ω / 2) = cMinus) (hbcPlus : deriv Ψ (ω / 2) = cPlus)
    {θ : ℝ} (hθ : θ ∈ Icc (-ω / 2) (ω / 2)) :
    Ψ θ = inhomogeneousAngularMode ω μ cMinus cPlus θ := by
  have hμ : μ ≠ 0 := fun h0 ↦ hsin (by rw [h0, zero_mul, Real.sin_zero])
  obtain ⟨hrep, hbc⟩ := angular_ode_wronskian_rep hω hΨ0 hΨ1 hΨ2 hode
  have hd_left : deriv Ψ (-ω / 2) = -cMinus := by linarith
  have hΨ_left : μ * Ψ (-ω / 2) * Real.sin (μ * ω) = -(cPlus + cMinus * Real.cos (μ * ω)) := by
    rw [hbcPlus, hd_left] at hbc; linarith
  have hr := hrep θ hθ; rw [hd_left] at hr
  rw [inhomogeneousAngularMode_apply, eq_div_iff (mul_ne_zero hμ hsin), mul_comm,
    (by rw [(by ring : μ * (ω / 2 - θ) = μ * ω - μ * (θ + ω / 2)), Real.cos_sub] :
      Real.cos (μ * (ω / 2 - θ)) =
        Real.cos (μ * ω) * Real.cos (μ * (θ + ω / 2)) +
          Real.sin (μ * ω) * Real.sin (μ * (θ + ω / 2)))]
  linear_combination Real.sin (μ * ω) * hr + Real.cos (μ * (θ + ω / 2)) * hΨ_left

/-- Resonant Fredholm alternative: at $\mu = \lambda_m(\omega)$ ($m \ge 1$, $\omega > 0$), a
classical $C^2$ solution of $-\Psi'' - \lambda_m(\omega)^2 \Psi = 0$ on $(-\omega/2, \omega/2)$
with $-\Psi'(-\omega/2) = c_-$ and $\Psi'(\omega/2) = c_+$ exists if and only if
$c_- + (-1)^m c_+ = 0$. -/
public theorem exists_resonant_angular_bvp_iff {ω : ℝ} {m : ℕ} (hω : 0 < ω) (hm : 1 ≤ m)
    (cMinus cPlus : ℝ) :
    (∃ Ψ : ℝ → ℝ, ContDiff ℝ 2 Ψ ∧
      (∀ θ ∈ Ioo (-ω / 2) (ω / 2),
        -deriv (deriv Ψ) θ - cornerNeumannExponent m ω ^ 2 * Ψ θ = 0) ∧
      -deriv Ψ (-ω / 2) = cMinus ∧ deriv Ψ (ω / 2) = cPlus) ↔
    cMinus + (-1 : ℝ) ^ m * cPlus = 0 := by
  set μ := cornerNeumannExponent m ω
  have hμ_pos : 0 < μ := cornerNeumannExponent_pos hm hω
  have hμω : μ * ω = (m : ℝ) * Real.pi := by
    simp only [μ, cornerNeumannExponent_apply, div_mul_cancel₀ _ hω.ne']
  have hsq1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  constructor
  · rintro ⟨Ψ, hΨ_c2, hode, hbcMinus, hbcPlus⟩
    obtain ⟨_, hbc⟩ := angular_ode_wronskian_rep hω
      (fun θ _ ↦ (hΨ_c2.contDiffAt (x := θ)).differentiableAt (by norm_num))
      (hΨ_c2.continuous_deriv (by norm_num)).continuousOn
      (fun θ _ ↦ hΨ_c2.differentiable_deriv_two θ) hode
    rw [hμω, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, zero_add] at hbc
    rw [← hbcPlus, hbc, (by linarith : deriv Ψ (-ω / 2) = -cMinus),
      (by ring : cMinus + (-1 : ℝ) ^ m * (-cMinus * (-1 : ℝ) ^ m) =
        cMinus - cMinus * ((-1 : ℝ) ^ m) ^ 2), hsq1]; ring
  · intro hcompat
    have hd1_fn : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(cMinus / μ) * Real.sin (μ * (s + ω / 2)))
        (-cMinus * Real.cos (μ * (t + ω / 2))) t := fun t ↦ by
      have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (μ * (s + ω / 2)))
          (μ * Real.cos (μ * (t + ω / 2))) t := by
        simpa [mul_add] using (hasDerivAt_cos_sin_affine μ (μ * (ω / 2)) t).2
      refine ((hs.const_mul (-(cMinus / μ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'; field_simp
    have hd1_eq : deriv (fun s : ℝ ↦ -(cMinus / μ) * Real.sin (μ * (s + ω / 2))) =
        fun t ↦ -cMinus * Real.cos (μ * (t + ω / 2)) := funext fun t ↦ (hd1_fn t).deriv
    refine ⟨fun θ ↦ -(cMinus / μ) * Real.sin (μ * (θ + ω / 2)), by fun_prop, fun θ _ ↦ ?_, ?_, ?_⟩
    · rw [hd1_eq]
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (μ * (s + ω / 2)))
          (-μ * Real.sin (μ * (θ + ω / 2))) θ := by
        simpa [mul_add] using (hasDerivAt_cos_sin_affine μ (μ * (ω / 2)) θ).1
      rw [((hc.const_mul (-cMinus)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).deriv]
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'; field_simp; ring
    · rw [(hd1_fn (-ω / 2)).deriv, (by ring : μ * (-ω / 2 + ω / 2) = 0), Real.cos_zero]; ring
    · have hsum : μ * (ω / 2 + ω / 2) = (m : ℝ) * Real.pi := by linarith [hμω]
      rw [(hd1_fn (ω / 2)).deriv, hsum, Real.cos_nat_mul_pi]
      calc -cMinus * (-1 : ℝ) ^ m
          = cPlus * ((-1 : ℝ) ^ m) ^ 2 - (-1 : ℝ) ^ m * (cMinus + (-1 : ℝ) ^ m * cPlus) := by ring
        _ = cPlus := by rw [hsq1, hcompat]; ring

/-- Linear polynomial Steklov corner step
$u(x, y) = 1 - \frac{\sigma}{\sin(\omega / 2)}\,x$ on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] public noncomputable def steklovCornerLinearStep (ω σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - (σ / Real.sin (ω / 2)) * p.1

/-- Definitional formula for `steklovCornerLinearStep` as a function on
$\mathbb{R} \times \mathbb{R}$. -/
public lemma steklovCornerLinearStep_def (ω σ : ℝ) :
    steklovCornerLinearStep ω σ = fun p ↦ 1 - (σ / Real.sin (ω / 2)) * p.1 := rfl

/-- Pointwise evaluation of `steklovCornerLinearStep`. -/
@[simp, grind =] public lemma steklovCornerLinearStep_apply (ω σ : ℝ) (p : ℝ × ℝ) :
    steklovCornerLinearStep ω σ p = 1 - (σ / Real.sin (ω / 2)) * p.1 := rfl

/-- Whenever $\sin(\omega / 2) \ne 0$ (in particular for every $\omega \in (0, 2\pi)$),
`steklovCornerLinearStep ω σ` is harmonic on $\mathbb{R}^2$, equals $1$ at $(0, 0)$, and has
constant outward normal derivative $\sigma$ on both boundary rays. -/
public theorem steklovCornerLinearStep_spec {ω : ℝ} (hsin : Real.sin (ω / 2) ≠ 0) (σ : ℝ) :
    steklovCornerLinearStep ω σ 0 = 1 ∧
      (∀ p : ℝ × ℝ, planarLaplacian (steklovCornerLinearStep ω σ) p = 0) ∧
      (∀ p : ℝ × ℝ, planarNormalDeriv (steklovCornerLinearStep ω σ) (sectorUpperNormal ω) p = σ) ∧
      (∀ p : ℝ × ℝ,
        planarNormalDeriv (steklovCornerLinearStep ω σ) (sectorLowerNormal ω) p = σ) := by
  have hdx : planarDx (steklovCornerLinearStep ω σ) = fun _ ↦ -(σ / Real.sin (ω / 2)) := by
    ext p; rw [planarDx_apply]
    exact ((((hasDerivAt_const p.1 (1 : ℝ)).sub
      ((hasDerivAt_id p.1).const_mul (σ / Real.sin (ω / 2)))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)).deriv
  have hdy : planarDy (steklovCornerLinearStep ω σ) = fun _ ↦ 0 := by
    ext p; rw [planarDy_apply]
    exact (hasDerivAt_const p.2 (1 - (σ / Real.sin (ω / 2)) * p.1)).deriv
  refine ⟨by simp, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [planarLaplacian_apply, hdx, hdy]; simp [planarDx_apply, planarDy_apply]
  · rw [planarNormalDeriv_apply, hdx, hdy]; simp [sectorUpperNormal_def, div_mul_cancel₀ _ hsin]
  · rw [planarNormalDeriv_apply, hdx, hdy]; simp [sectorLowerNormal_def, div_mul_cancel₀ _ hsin]

/-- Shifted resonant logarithmic-power harmonic mode
$W_{m, \omega}(x, y) = r^{\lambda_m(\omega)} (\log r\,\cos(\lambda_m(\omega)(\theta + \omega/2)) -
(\theta + \omega/2)\,\sin(\lambda_m(\omega)(\theta + \omega/2)))$ for $(x, y) \ne (0, 0)$, and $0$
at $(0, 0)$. -/
noncomputable def shiftedLogHarmonicMode (m : ℕ) (ω : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0
  else
    let μ := cornerNeumannExponent m ω
    planarRadius p ^ μ *
      ((Complex.log (planarRadius p)).re * Real.cos (μ * (planarAngle p + ω / 2)) -
        (planarAngle p + ω / 2) * Real.sin (μ * (planarAngle p + ω / 2)))

/-- Definitional formula for `shiftedLogHarmonicMode` as a function on
$\mathbb{R} \times \mathbb{R}$. -/
lemma shiftedLogHarmonicMode_def (m : ℕ) (ω : ℝ) : shiftedLogHarmonicMode m ω = fun p ↦
    if p = 0 then 0
    else
      let μ := cornerNeumannExponent m ω
      planarRadius p ^ μ *
        ((Complex.log (planarRadius p)).re * Real.cos (μ * (planarAngle p + ω / 2)) -
          (planarAngle p + ω / 2) * Real.sin (μ * (planarAngle p + ω / 2))) := rfl

/-- Evaluation of `shiftedLogHarmonicMode` at the origin. -/
@[simp, grind =] lemma shiftedLogHarmonicMode_zero (m : ℕ) (ω : ℝ) :
    shiftedLogHarmonicMode m ω 0 = 0 := by simp [shiftedLogHarmonicMode_def]

/-- Pointwise evaluation of `shiftedLogHarmonicMode` away from the origin. -/
lemma shiftedLogHarmonicMode_apply_of_pos (m : ℕ) (ω : ℝ) {p : ℝ × ℝ} (hp : 0 < planarRadius p) :
    shiftedLogHarmonicMode m ω p = planarRadius p ^ cornerNeumannExponent m ω *
      ((Complex.log (planarRadius p)).re *
          Real.cos (cornerNeumannExponent m ω * (planarAngle p + ω / 2)) -
        (planarAngle p + ω / 2) *
          Real.sin (cornerNeumannExponent m ω * (planarAngle p + ω / 2))) := by
  rw [shiftedLogHarmonicMode_def]; dsimp only; split_ifs with h
  · exact absurd h (planarRadius_pos_iff.mp hp)
  · rfl

/-- Polar evaluation of `shiftedLogHarmonicMode` for $r > 0$ and $\theta \in (-\pi, \pi]$. -/
theorem shiftedLogHarmonicMode_polar (m : ℕ) (ω : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    shiftedLogHarmonicMode m ω (r * Real.cos θ, r * Real.sin θ) =
      r ^ cornerNeumannExponent m ω *
        ((Complex.log r).re * Real.cos (cornerNeumannExponent m ω * (θ + ω / 2)) -
          (θ + ω / 2) * Real.sin (cornerNeumannExponent m ω * (θ + ω / 2))) := by
  have hrad := planarRadius_polar hr.le θ
  rw [shiftedLogHarmonicMode_apply_of_pos m ω (by rwa [hrad]), hrad, planarAngle_polar hr hθ]

private lemma shiftedLogHarmonicMode_slit_eq (m : ℕ) {ω : ℝ} (hω : ω ≠ 0) {q : ℝ × ℝ}
    (hq : q ∈ planarSlitSet) :
    shiftedLogHarmonicMode m ω q = planarRadius q ^ cornerNeumannExponent m ω *
      ((Complex.log (planarRadius q)).re *
          Real.cos (cornerNeumannExponent m ω * planarAngle q + (m : ℝ) * Real.pi / 2) -
        (planarAngle q + ω / 2) *
          Real.sin (cornerNeumannExponent m ω * planarAngle q + (m : ℝ) * Real.pi / 2)) := by
  rw [shiftedLogHarmonicMode_apply_of_pos m ω (planarRadius_pos_of_mem_planarSlitSet hq),
    (by rw [cornerNeumannExponent_apply]; field_simp :
      cornerNeumannExponent m ω * (planarAngle q + ω / 2) =
        cornerNeumannExponent m ω * planarAngle q + (m : ℝ) * Real.pi / 2)]

/-- For $\omega \ne 0$, `shiftedLogHarmonicMode m ω` belongs to $C^n(\mathcal{S}_{\mathrm{slit}})$
for every smoothness order $n$. -/
theorem contDiffOn_shiftedLogHarmonicMode_planarSlitSet (m : ℕ) {ω : ℝ} (hω : ω ≠ 0)
    (n : WithTop ℕ∞) : ContDiffOn ℝ n (shiftedLogHarmonicMode m ω) planarSlitSet :=
  (shiftedLogPolar_smooth_harmonic_normalDeriv (cornerNeumannExponent m ω) ((m : ℝ) * Real.pi / 2)
    (ω / 2) fun _ hq ↦ shiftedLogHarmonicMode_slit_eq m hω hq).1 n

/-- Classical pointwise harmonicity $\Delta W_{m, \omega}(p) = 0$ on $\mathcal{S}_{\mathrm{slit}}$
for $\omega \ne 0$. -/
theorem planarLaplacian_shiftedLogHarmonicMode (m : ℕ) {ω : ℝ} (hω : ω ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ planarSlitSet) : planarLaplacian (shiftedLogHarmonicMode m ω) p = 0 :=
  (shiftedLogPolar_smooth_harmonic_normalDeriv (cornerNeumannExponent m ω) ((m : ℝ) * Real.pi / 2)
    (ω / 2) fun _ hq ↦ shiftedLogHarmonicMode_slit_eq m hω hq).2.1 p hp

private lemma planarNormalDeriv_shiftedLogHarmonicMode_polar (m : ℕ) {ω r θ : ℝ} (hω : ω ≠ 0)
    (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    planarNormalDeriv (shiftedLogHarmonicMode m ω) (-Real.sin θ, Real.cos θ)
        (r * Real.cos θ, r * Real.sin θ) =
      r ^ (cornerNeumannExponent m ω - 1) *
        (-cornerNeumannExponent m ω * (Complex.log r).re *
            Real.sin (cornerNeumannExponent m ω * (θ + ω / 2)) -
          Real.sin (cornerNeumannExponent m ω * (θ + ω / 2)) -
          cornerNeumannExponent m ω * (θ + ω / 2) *
            Real.cos (cornerNeumannExponent m ω * (θ + ω / 2))) := by
  rw [(shiftedLogPolar_smooth_harmonic_normalDeriv (cornerNeumannExponent m ω)
    ((m : ℝ) * Real.pi / 2) (ω / 2) fun _ hq ↦ shiftedLogHarmonicMode_slit_eq m hω hq).2.2 hr hθ,
    (by rw [cornerNeumannExponent_apply]; field_simp :
      cornerNeumannExponent m ω * θ + (m : ℝ) * Real.pi / 2 =
        cornerNeumannExponent m ω * (θ + ω / 2))]

/-- Along the lower ray $\Gamma_-(\omega)$ ($\omega \in (0, 2\pi)$), the shifted logarithmic-power
mode $W_{m, \omega}$ has identically zero outward normal flux (zero $\log r$ remainder). -/
theorem planarNormalDeriv_shiftedLogHarmonicMode_lowerRay {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ sectorLowerRay ω) :
    planarNormalDeriv (shiftedLogHarmonicMode m ω) (sectorLowerNormal ω) p = 0 := by
  rcases hp with ⟨r, hr, rfl⟩
  rw [planarNormalDeriv_lowerRay_eq, planarNormalDeriv_shiftedLogHarmonicMode_polar m hω.1.ne' hr
    ⟨by linarith [hω.2], by linarith [hω.1, Real.pi_pos]⟩, (by ring : -ω / 2 + ω / 2 = 0),
    mul_zero, Real.sin_zero]; ring

/-- Along the upper ray $\Gamma_+(\omega)$ ($\omega \in (0, 2\pi)$), the shifted logarithmic-power
mode $W_{m, \omega}$ has pure-power outward normal flux $-(-1)^m m\pi r^{\lambda_m(\omega) - 1}$
with zero $\log r$ remainder. -/
theorem planarNormalDeriv_shiftedLogHarmonicMode_upperRay {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ sectorUpperRay ω) :
    planarNormalDeriv (shiftedLogHarmonicMode m ω) (sectorUpperNormal ω) p =
      -(-1 : ℝ) ^ m * ((m : ℝ) * Real.pi) *
        planarRadius p ^ (cornerNeumannExponent m ω - 1) := by
  rcases hp with ⟨r, hr, rfl⟩
  rw [planarRadius_polar hr.le (ω / 2), sectorUpperNormal_def,
    planarNormalDeriv_shiftedLogHarmonicMode_polar m hω.1.ne' hr
      ⟨by linarith [hω.1, Real.pi_pos], by linarith [hω.2]⟩,
    (by ring : ω / 2 + ω / 2 = ω),
    (by rw [cornerNeumannExponent_apply, div_mul_cancel₀ _ hω.1.ne'] :
      cornerNeumannExponent m ω * ω = (m : ℝ) * Real.pi),
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring

/-- Normalized upper-ray flux: $\omega^{-1} W_{m, \omega}$ has outward normal derivative
$-(-1)^m \lambda_m(\omega) r^{\lambda_m(\omega) - 1}$ along $\Gamma_+(\omega)$. -/
theorem planarNormalDeriv_div_omega_shiftedLogHarmonicMode_upperRay {ω : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ sectorUpperRay ω) :
    planarNormalDeriv (fun q ↦ shiftedLogHarmonicMode m ω q / ω) (sectorUpperNormal ω) p =
      -(-1 : ℝ) ^ m * cornerNeumannExponent m ω *
        planarRadius p ^ (cornerNeumannExponent m ω - 1) := by
  have hp_slit : p ∈ planarSlitSet := by
    rcases hp with ⟨r, hr, rfl⟩
    exact polar_mem_planarSlitSet (θ := ω / 2) hr
      ⟨by linarith [hω.1, Real.pi_pos], by linarith [hω.2]⟩
  have hc1 := (contDiffOn_shiftedLogHarmonicMode_planarSlitSet m hω.1.ne' 1).contDiffAt
    (isOpen_planarSlitSet.mem_nhds hp_slit)
  rw [(by ext q; simp [div_eq_inv_mul] : (fun q ↦ shiftedLogHarmonicMode m ω q / ω) =
    fun q ↦ ω⁻¹ * shiftedLogHarmonicMode m ω q + 0 * (fun _ : ℝ × ℝ ↦ (0 : ℝ)) q),
    planarNormalDeriv_linear_comb (ω⁻¹) 0 _ hc1 contDiffAt_const, zero_mul, add_zero,
    planarNormalDeriv_shiftedLogHarmonicMode_upperRay hω m hp, cornerNeumannExponent_apply]
  have hω_ne : ω ≠ 0 := hω.1.ne'; field_simp

/-- Complete resonant inhomogeneous sector mode combining `shiftedLogHarmonicMode m ω` with a
smooth angular harmonic power mode to realize arbitrary ray fluxes $(c_-, c_+)$ at
$\lambda = \lambda_m(\omega)$. -/
noncomputable def resonantInhomogeneousSectorMode (m : ℕ) (ω cMinus cPlus : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(cMinus / cornerNeumannExponent m ω) *
      polarHarmonicMode (cornerNeumannExponent m ω) (((m : ℝ) - 1) * Real.pi / 2) p -
    ((cMinus + (-1 : ℝ) ^ m * cPlus) / ((m : ℝ) * Real.pi)) * shiftedLogHarmonicMode m ω p

/-- Definitional formula for `resonantInhomogeneousSectorMode` as a function on
$\mathbb{R} \times \mathbb{R}$. -/
lemma resonantInhomogeneousSectorMode_def (m : ℕ) (ω cMinus cPlus : ℝ) :
    resonantInhomogeneousSectorMode m ω cMinus cPlus = fun p ↦
      -(cMinus / cornerNeumannExponent m ω) *
          polarHarmonicMode (cornerNeumannExponent m ω) (((m : ℝ) - 1) * Real.pi / 2) p -
        ((cMinus + (-1 : ℝ) ^ m * cPlus) / ((m : ℝ) * Real.pi)) *
          shiftedLogHarmonicMode m ω p := rfl

/-- Pointwise evaluation of `resonantInhomogeneousSectorMode`. -/
@[simp, grind =] lemma resonantInhomogeneousSectorMode_apply (m : ℕ) (ω cMinus cPlus : ℝ)
    (p : ℝ × ℝ) : resonantInhomogeneousSectorMode m ω cMinus cPlus p =
      -(cMinus / cornerNeumannExponent m ω) *
          polarHarmonicMode (cornerNeumannExponent m ω) (((m : ℝ) - 1) * Real.pi / 2) p -
        ((cMinus + (-1 : ℝ) ^ m * cPlus) / ((m : ℝ) * Real.pi)) *
          shiftedLogHarmonicMode m ω p := (rfl)

/-- Logarithmic-power resolution of resonance: for every $\omega \in (0, 2\pi)$, $m \ge 1$, and
$(c_-, c_+) \in \mathbb{R}^2$, `resonantInhomogeneousSectorMode m ω cMinus cPlus` is smooth and
harmonic on $\mathcal{S}_{\mathrm{slit}}$ and achieves exact pure-power outward normal fluxes
$c_- r^{\lambda_m(\omega) - 1}$ on $\Gamma_-(\omega)$ and $c_+ r^{\lambda_m(\omega) - 1}$ on
$\Gamma_+(\omega)$. -/
theorem resonantInhomogeneousSectorMode_spec {ω : ℝ} {m : ℕ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (hm : 1 ≤ m) (cMinus cPlus : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (resonantInhomogeneousSectorMode m ω cMinus cPlus) planarSlitSet ∧
      (∀ p ∈ planarSlitSet,
        planarLaplacian (resonantInhomogeneousSectorMode m ω cMinus cPlus) p = 0) ∧
      (∀ p ∈ sectorLowerRay ω,
        planarNormalDeriv (resonantInhomogeneousSectorMode m ω cMinus cPlus)
            (sectorLowerNormal ω) p =
          cMinus * planarRadius p ^ (cornerNeumannExponent m ω - 1)) ∧
      (∀ p ∈ sectorUpperRay ω,
        planarNormalDeriv (resonantInhomogeneousSectorMode m ω cMinus cPlus)
            (sectorUpperNormal ω) p =
          cPlus * planarRadius p ^ (cornerNeumannExponent m ω - 1)) := by
  set μ := cornerNeumannExponent m ω
  set α₁ := ((m : ℝ) - 1) * Real.pi / 2
  set α₂ := (m : ℝ) * Real.pi / 2
  have hμ_ne : μ ≠ 0 := (cornerNeumannExponent_pos hm hω.1).ne'
  have hmpi_ne : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    Real.pi_ne_zero
  set a := -(cMinus / μ)
  set b := -((cMinus + (-1 : ℝ) ^ m * cPlus) / ((m : ℝ) * Real.pi))
  have hfn : resonantInhomogeneousSectorMode m ω cMinus cPlus = fun q ↦
      a * polarHarmonicMode μ α₁ q + b * shiftedLogHarmonicMode m ω q := by
    ext q; simp only [resonantInhomogeneousSectorMode_apply, μ, α₁, a, b]; ring
  have hc1 : ∀ {q : ℝ × ℝ}, q ∈ planarSlitSet →
      ContDiffAt ℝ 1 (polarHarmonicMode μ α₁) q ∧ ContDiffAt ℝ 1 (shiftedLogHarmonicMode m ω) q :=
    fun hq ↦ ⟨(contDiffOn_polarHarmonicMode_planarSlitSet μ α₁ 1).contDiffAt
        (isOpen_planarSlitSet.mem_nhds hq),
      (contDiffOn_shiftedLogHarmonicMode_planarSlitSet m hω.1.ne' 1).contDiffAt
        (isOpen_planarSlitSet.mem_nhds hq)⟩
  refine ⟨?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hfn]
    exact (contDiffOn_const.mul (contDiffOn_polarHarmonicMode_planarSlitSet μ α₁ n)).add
      (contDiffOn_const.mul (contDiffOn_shiftedLogHarmonicMode_planarSlitSet m hω.1.ne' n))
  · exact planarLaplacian_pow_add_shiftedLogPolar a b μ α₁ α₂ (ω / 2) hp
      (fun _ hq ↦ shiftedLogHarmonicMode_slit_eq m hω.1.ne' hq)
      (fun q _ ↦ congrFun hfn q)
  · rcases hp with ⟨r, hr, rfl⟩
    obtain ⟨hc_p, hc_l⟩ := hc1 (polar_mem_planarSlitSet (θ := -ω / 2) hr
      ⟨by linarith [hω.2], by linarith [hω.1, Real.pi_pos]⟩)
    have hmem : (r * Real.cos (-ω / 2), r * Real.sin (-ω / 2)) ∈ sectorLowerRay ω := ⟨r, hr, rfl⟩
    rw [hfn, planarNormalDeriv_linear_comb a b _ hc_p hc_l,
      planarNormalDeriv_polarHarmonicMode_lowerRay hω _ _ hmem,
      planarNormalDeriv_shiftedLogHarmonicMode_lowerRay hω m hmem, mul_zero, add_zero]
    have hω_ne : ω ≠ 0 := hω.1.ne'
    rw [(by simp only [μ, α₁, cornerNeumannExponent_apply]; field_simp; ring :
      -μ * (ω / 2) + α₁ = -(Real.pi / 2)), Real.sin_neg, Real.sin_pi_div_two]
    simp only [a]; field_simp
  · rcases hp with ⟨r, hr, rfl⟩
    obtain ⟨hc_p, hc_l⟩ := hc1 (polar_mem_planarSlitSet (θ := ω / 2) hr
      ⟨by linarith [hω.1, Real.pi_pos], by linarith [hω.2]⟩)
    have hmem : (r * Real.cos (ω / 2), r * Real.sin (ω / 2)) ∈ sectorUpperRay ω := ⟨r, hr, rfl⟩
    rw [hfn, planarNormalDeriv_linear_comb a b _ hc_p hc_l,
      planarNormalDeriv_polarHarmonicMode_upperRay hω _ _ hmem,
      planarNormalDeriv_shiftedLogHarmonicMode_upperRay hω m hmem]
    have hω_ne : ω ≠ 0 := hω.1.ne'
    rw [(by simp only [μ, α₁, cornerNeumannExponent_apply]; field_simp; ring :
      μ * (ω / 2) + α₁ = (m : ℝ) * Real.pi - Real.pi / 2),
      Real.sin_nat_mul_pi_sub, Real.sin_pi_div_two]
    have hsq1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [a, b]
    set P := planarRadius (r * Real.cos (ω / 2), r * Real.sin (ω / 2)) ^ (μ - 1)
    calc -(cMinus / μ) * (-μ * P * -((-1 : ℝ) ^ m * 1)) +
          -((cMinus + (-1 : ℝ) ^ m * cPlus) / ((m : ℝ) * Real.pi)) *
            (-(-1 : ℝ) ^ m * ((m : ℝ) * Real.pi) * P)
        = ((-1 : ℝ) ^ m) ^ 2 * cPlus * P := by field_simp; ring
      _ = cPlus * P := by rw [hsq1, one_mul]

end SteklovCornerResonance

end MeasureTheory
