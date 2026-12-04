module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.DirichletKernel
public import PaperLib.Analysis.HarmonicIdempotentConcentration.TriadicPeaking

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dirichlet-Kernel Peaking Profiles for Non-Even Exponents $p > 2$

This module constructs peaking profiles at $\alpha = 1 / 2$ for every non-even exponent
$p > 2$ (that is, $p \neq 2 m$ for all $m \ge 1$), establishing
`AddCircle.bonamiRevesz_peaking_half_of_two_lt`.

For $k = \lfloor p / 2 \rfloor \ge 1$ and $m = k + 2 \ge 3$, the finite three-variable frequency
block
$$S_L = \{(1, m, L)\} \cup \{(0, 0, j) : 0 \le j \le 2 L\} \cup \{(0, 1, j) : 0 \le j \le 2 L\}$$
has trigonometric polynomial with unit-norm phase shift
$e^{-2\pi i L w} Q_{S_L}(x, y, w) = (1 + e^{2\pi i y}) D_L(w) + e^{2\pi i (x + m y)}$,
where $D_L$ is `AddCircle.symDirichlet`. Expanding $\|u + v\|^p$ to first order around
$u = (1 + e^{2\pi i y}) D_L(w)$ using `AddCircle.rpow_norm_add_unit_taylor` and the Dirichlet
kernel integral bounds from `PaperLib.Analysis.HarmonicIdempotentConcentration.DirichletKernel`
yields $\mathrm{avgRpow3}(S_L, p, x) = A_0(L)(1 - \lambda_L \cos(2\pi x) + o(N^{-1}))$ with
$\lambda_L \asymp N^{-1} > 0$. Taking $K_L = \lfloor \lambda_L^{-1} \rfloor$-th powers uniformly
approximates $\psi_0(x) = \exp(-1 - \cos(2\pi x))$, feeding into
`AddCircle.gapPeaking_of_uniform_approx_profile`.

## Main declarations

- `AddCircle.bonamiRevesz_peaking_half_of_two_lt`: gap-idempotent $L^p$ peaking at
  $\alpha = 1 / 2$ for every $p > 2$ not equal to a positive even integer.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AddCircle

section DirichletPeaking

/-! ### Part 1: Sign of the Cosine-Power Fourier Coefficient -/

private lemma cos_rpow_recurrence {p : ℝ} (hp : 2 < p) (j : ℕ) :
    (p + 2 * (j : ℝ)) *
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ (p - 1) *
          Real.cos ((2 * (j : ℝ) + 1) * θ)) =
      (p - 2 * (j : ℝ)) *
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ (p - 1) *
          Real.cos ((2 * (j : ℝ) - 1) * θ)) := by
  let F : ℝ → ℝ := fun θ ↦ (Real.cos θ) ^ p * Real.sin (2 * (j : ℝ) * θ)
  let g₁ : ℝ → ℝ := fun θ ↦
    (p + 2 * (j : ℝ)) * ((Real.cos θ) ^ (p - 1) * Real.cos ((2 * (j : ℝ) + 1) * θ))
  let g₂ : ℝ → ℝ := fun θ ↦
    (p - 2 * (j : ℝ)) * ((Real.cos θ) ^ (p - 1) * Real.cos ((2 * (j : ℝ) - 1) * θ))
  let F' : ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) * (g₁ θ - g₂ θ)
  have hcont : ContinuousOn F (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
    have hc : Continuous F :=
      (Real.continuous_cos.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    exact hc.continuousOn
  have hderiv : ∀ θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2), HasDerivAt F (F' θ) θ := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (by rwa [neg_div] at hθ)
    have h1 : HasDerivAt (fun x ↦ (Real.cos x) ^ p)
        (p * (Real.cos θ) ^ (p - 1) * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_rpow_const (Or.inl hcos_pos.ne') (p := p)).comp θ (Real.hasDerivAt_cos θ)
    have h2 : HasDerivAt (fun x ↦ Real.sin (2 * (j : ℝ) * x))
        (Real.cos (2 * (j : ℝ) * θ) * (2 * (j : ℝ))) θ := by
      have hl : HasDerivAt (fun x : ℝ ↦ 2 * (j : ℝ) * x) (2 * (j : ℝ)) θ :=
        ((hasDerivAt_id θ).const_mul (2 * (j : ℝ))).congr_deriv (by ring)
      exact (Real.hasDerivAt_sin (2 * (j : ℝ) * θ)).comp θ hl
    have hmul := h1.mul h2
    convert hmul using 1
    dsimp only [F', g₁, g₂]
    have hcos_pow : (Real.cos θ) ^ p = (Real.cos θ) ^ (p - 1) * Real.cos θ := by
      rw [← Real.rpow_add_one hcos_pos.ne', sub_add_cancel]
    have hca : Real.cos ((2 * (j : ℝ) + 1) * θ) =
        Real.cos (2 * (j : ℝ) * θ) * Real.cos θ - Real.sin (2 * (j : ℝ) * θ) * Real.sin θ := by
      rw [show (2 * (j : ℝ) + 1) * θ = 2 * (j : ℝ) * θ + θ by ring, Real.cos_add]
    have hcs : Real.cos ((2 * (j : ℝ) - 1) * θ) =
        Real.cos (2 * (j : ℝ) * θ) * Real.cos θ + Real.sin (2 * (j : ℝ) * θ) * Real.sin θ := by
      rw [show (2 * (j : ℝ) - 1) * θ = 2 * (j : ℝ) * θ - θ by ring, Real.cos_sub]
    rw [hcos_pow, hca, hcs]
    ring
  have hg1c : Continuous g₁ :=
    continuous_const.mul ((Real.continuous_cos.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hg2c : Continuous g₂ :=
    continuous_const.mul ((Real.continuous_cos.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hF'c : Continuous F' := continuous_const.mul (hg1c.sub hg2c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith [Real.pi_pos]) hcont hderiv (hF'c.intervalIntegrable _ _)
  have hF_end1 : F (Real.pi / 2) = 0 := by
    dsimp only [F]
    rw [Real.cos_pi_div_two, Real.zero_rpow (by linarith), zero_mul]
  have hF_end2 : F (-Real.pi / 2) = 0 := by
    dsimp only [F]
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two, Real.zero_rpow (by linarith), zero_mul]
  rw [hF_end1, hF_end2, sub_zero] at hftc
  have hftc' : (1 / 2 : ℝ) *
      ((∫ θ in (-Real.pi / 2)..(Real.pi / 2), g₁ θ) -
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), g₂ θ)) = 0 := by
    rw [← intervalIntegral.integral_sub (hg1c.intervalIntegrable _ _) (hg2c.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    exact hftc
  dsimp only [g₁, g₂] at hftc'
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc'
  linarith

private lemma cos_rpow_integral_neg {p : ℝ} (hp : 2 < p)
    (hnot_even : ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ)) :
    let k : ℕ := Nat.floor (p / 2)
    let m : ℕ := k + 2
    1 ≤ k ∧
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (Real.cos θ) ^ (p - 1) * Real.cos ((2 * (m : ℝ) - 1) * θ)) < 0 := by
  intro k m
  have hk1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
  have h2k_le : 2 * (k : ℝ) ≤ p := by
    have := Nat.floor_le (show 0 ≤ p / 2 by linarith)
    linarith
  have h2k_lt : 2 * (k : ℝ) < p := lt_of_le_of_ne h2k_le (hnot_even k hk1).symm
  have hp_lt : p < 2 * ((k + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (p / 2)
    push_cast; linarith
  have hI_pos : ∀ j : ℕ, j ≤ k →
      0 < ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (Real.cos θ) ^ (p - 1) * Real.cos ((2 * (j : ℝ) + 1) * θ) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hsimp : ∀ θ : ℝ, (Real.cos θ) ^ (p - 1) * Real.cos ((2 * ((0 : ℕ) : ℝ) + 1) * θ) =
          (Real.cos θ) ^ (p - 1) * Real.cos θ := by intro θ; simp
      simp_rw [hsimp]
      refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        (((Real.continuous_cos.rpow_const fun _ ↦ Or.inr (by linarith)).mul
          Real.continuous_cos).continuousOn)
        (fun θ hθ ↦ by
          have hmem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [hθ.1], hθ.2⟩
          exact mul_nonneg (Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc hmem) _)
            (Real.cos_nonneg_of_mem_Icc hmem))
        ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
    | succ j ih =>
      intro hjk
      have hrec := cos_rpow_recurrence hp (j + 1)
      have hprev := ih (Nat.le_of_succ_le hjk)
      have heq1 : 2 * ((j + 1 : ℕ) : ℝ) - 1 = 2 * (j : ℝ) + 1 := by push_cast; ring
      rw [heq1] at hrec
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have hcoeff_pos : 0 < p - 2 * ((j + 1 : ℕ) : ℝ) := by linarith
      have hden_pos : 0 < p + 2 * ((j + 1 : ℕ) : ℝ) := by positivity
      nlinarith
  have hrec_last := cos_rpow_recurrence hp (k + 1)
  have heq_l : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) - 1 := by
    dsimp only [m]; push_cast; ring
  have heq_r : 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [heq_l, heq_r] at hrec_last
  have hIk := hI_pos k le_rfl
  have hcoeff_neg : p - 2 * ((k + 1 : ℕ) : ℝ) < 0 := by linarith
  have hden_pos : 0 < p + 2 * ((k + 1 : ℕ) : ℝ) := by positivity
  exact ⟨hk1, by nlinarith⟩

private lemma fourier_cos_rpow_integral_eq {p : ℝ} (hp : 2 < p) (m : ℕ) (x : ℝ) :
    (∫ y in (-1 / 2 : ℝ)..(1 / 2),
      ‖1 + fourier (1 : ℤ) (y : UnitAddCircle)‖ ^ (p - 2) *
        (starRingEnd ℂ (1 + fourier (1 : ℤ) (y : UnitAddCircle)) *
          (fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle))).re) =
      ((2 : ℝ) ^ (p - 1) / Real.pi *
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (Real.cos θ) ^ (p - 1) * Real.cos ((2 * (m : ℝ) - 1) * θ)) *
        Real.cos (2 * Real.pi * x) := by
  have hpt : ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ‖1 + fourier (1 : ℤ) (y : UnitAddCircle)‖ ^ (p - 2) *
          (starRingEnd ℂ (1 + fourier (1 : ℤ) (y : UnitAddCircle)) *
            (fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle))).re =
        (2 : ℝ) ^ (p - 1) * (Real.cos (Real.pi * y)) ^ (p - 1) *
          (Real.cos (2 * Real.pi * x) * Real.cos ((2 * (m : ℝ) - 1) * (Real.pi * y)) -
            Real.sin (2 * Real.pi * x) * Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * y))) := by
    intro y hy
    have hcos_nn : 0 ≤ Real.cos (Real.pi * y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hy.1, Real.pi_pos],
        by nlinarith [hy.2, Real.pi_pos]⟩
    have h1f : 1 + fourier (1 : ℤ) (y : UnitAddCircle) =
        ((2 * Real.cos (Real.pi * y) : ℝ) : ℂ) * Complex.exp ((Real.pi * y : ℝ) * Complex.I) := by
      rw [fourier_coe_apply]
      have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (y : ℂ) / (1 : ℝ)) =
          ((Real.pi * y : ℝ) : ℂ) * Complex.I + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add]
      have hexp_inv : Complex.exp (-((Real.pi * y : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((Real.pi * y : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add, show -((Real.pi * y : ℝ) : ℂ) * Complex.I +
          ((Real.pi * y : ℝ) : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
      rw [← exp_mul_I_add_exp_neg_mul_I (Real.pi * y), add_mul, hexp_inv, add_comm]
    have hnorm : ‖1 + fourier (1 : ℤ) (y : UnitAddCircle)‖ = 2 * Real.cos (Real.pi * y) := by
      rw [h1f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hconj : starRingEnd ℂ (1 + fourier (1 : ℤ) (y : UnitAddCircle)) =
        ((2 * Real.cos (Real.pi * y) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * y : ℝ) : ℂ) * Complex.I) := by
      rw [h1f, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hprod : starRingEnd ℂ (1 + fourier (1 : ℤ) (y : UnitAddCircle)) *
          (fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle)) =
        ((2 * Real.cos (Real.pi * y) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * x + (2 * (m : ℝ) - 1) * (Real.pi * y) : ℝ) : ℂ) *
            Complex.I) := by
      rw [hconj, fourier_coe_apply, fourier_coe_apply, mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2
      push_cast; ring
    have hre : (starRingEnd ℂ (1 + fourier (1 : ℤ) (y : UnitAddCircle)) *
          (fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle))).re =
        2 * Real.cos (Real.pi * y) *
          (Real.cos (2 * Real.pi * x) * Real.cos ((2 * (m : ℝ) - 1) * (Real.pi * y)) -
            Real.sin (2 * Real.pi * x) * Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * y))) := by
      rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_add]
    rw [hnorm, hre]
    have hpow : (2 * Real.cos (Real.pi * y)) ^ (p - 2) * (2 * Real.cos (Real.pi * y)) =
        (2 : ℝ) ^ (p - 1) * (Real.cos (Real.pi * y)) ^ (p - 1) := by
      by_cases hc0 : Real.cos (Real.pi * y) = 0
      · rw [hc0, mul_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
          mul_zero, mul_zero]
      · rw [← Real.rpow_add_one (by positivity : 2 * Real.cos (Real.pi * y) ≠ 0),
          show p - 2 + 1 = p - 1 by ring, Real.mul_rpow (by norm_num) hcos_nn]
    calc (2 * Real.cos (Real.pi * y)) ^ (p - 2) *
          (2 * Real.cos (Real.pi * y) *
            (Real.cos (2 * Real.pi * x) * Real.cos ((2 * (m : ℝ) - 1) * (Real.pi * y)) -
              Real.sin (2 * Real.pi * x) * Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * y))))
      _ = ((2 * Real.cos (Real.pi * y)) ^ (p - 2) * (2 * Real.cos (Real.pi * y))) *
            (Real.cos (2 * Real.pi * x) * Real.cos ((2 * (m : ℝ) - 1) * (Real.pi * y)) -
              Real.sin (2 * Real.pi * x) * Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * y))) := by
          ring
      _ = _ := by rw [hpow]
  rw [intervalIntegral.integral_congr fun y hy ↦
    hpt y (by rwa [Set.uIcc_of_le (by norm_num)] at hy)]
  let h₁ : ℝ → ℝ := fun y ↦ (2 : ℝ) ^ (p - 1) * Real.cos (2 * Real.pi * x) *
    ((Real.cos (Real.pi * y)) ^ (p - 1) * Real.cos ((2 * (m : ℝ) - 1) * (Real.pi * y)))
  let h₂ : ℝ → ℝ := fun y ↦ (2 : ℝ) ^ (p - 1) * Real.sin (2 * Real.pi * x) *
    ((Real.cos (Real.pi * y)) ^ (p - 1) * Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * y)))
  have hc1 : Continuous h₁ :=
    continuous_const.mul
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr (by linarith)).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul continuous_id))))
  have hc2 : Continuous h₂ :=
    continuous_const.mul
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr (by linarith)).mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_const.mul continuous_id))))
  have hsub_int :
      (∫ y in (-1 / 2 : ℝ)..(1 / 2),
        (2 : ℝ) ^ (p - 1) * (Real.cos (Real.pi * y)) ^ (p - 1) *
          (Real.cos (2 * Real.pi * x) * Real.cos ((2 * (m : ℝ) - 1) * (Real.pi * y)) -
            Real.sin (2 * Real.pi * x) * Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * y)))) =
      (∫ y in (-1 / 2 : ℝ)..(1 / 2), h₁ y) - (∫ y in (-1 / 2 : ℝ)..(1 / 2), h₂ y) := by
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [h₁, h₂]; ring
  rw [hsub_int]
  dsimp only [h₁, h₂]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hodd : (∫ y in (-1 / 2 : ℝ)..(1 / 2),
      (Real.cos (Real.pi * y)) ^ (p - 1) *
        Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * y))) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := 1 / 2)
      (f := fun y ↦ (Real.cos (Real.pi * y)) ^ (p - 1) *
        Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * y)))
    have hsimp : ∀ y : ℝ,
        (Real.cos (Real.pi * -y)) ^ (p - 1) *
          Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * -y)) =
        -((Real.cos (Real.pi * y)) ^ (p - 1) *
          Real.sin ((2 * (m : ℝ) - 1) * (Real.pi * y))) := fun y ↦ by
      rw [mul_neg, Real.cos_neg, mul_neg, Real.sin_neg]; ring
    simp_rw [hsimp, intervalIntegral.integral_neg] at hneg
    have h1 : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
    have h2 : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
    rw [h1, h2] at hneg
    linarith
  have hchg : (∫ y in (-1 / 2 : ℝ)..(1 / 2),
      (Real.cos (Real.pi * y)) ^ (p - 1) *
        Real.cos ((2 * (m : ℝ) - 1) * (Real.pi * y))) =
      Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (Real.cos θ) ^ (p - 1) * Real.cos ((2 * (m : ℝ) - 1) * θ) := by
    have h := intervalIntegral.integral_comp_mul_left
      (f := fun θ ↦ (Real.cos θ) ^ (p - 1) * Real.cos ((2 * (m : ℝ) - 1) * θ))
      (a := (-1 / 2 : ℝ)) (b := 1 / 2) Real.pi_pos.ne'
    rw [smul_eq_mul] at h
    have ha : Real.pi * (-1 / 2 : ℝ) = -Real.pi / 2 := by ring
    have hb : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rwa [ha, hb] at h
  rw [hodd, mul_zero, sub_zero, hchg, div_eq_mul_inv]
  ring

/-! ### Part 2: Asymptotic Expansion of the Dirichlet Block and $L^p$ Peaking -/

private def dirichletBlock (m L : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(1, m, L)} ∪ ((Finset.range (2 * L + 1)).image (fun j ↦ (0, 0, j))) ∪
    ((Finset.range (2 * L + 1)).image (fun j ↦ (0, 1, j)))

private lemma dirichletBlock_nonempty (m L : ℕ) : (dirichletBlock m L).Nonempty :=
  ⟨(1, m, L), by simp [dirichletBlock]⟩

private lemma dirichletBlock_injOn_snd {m : ℕ} (hm : 2 ≤ m) (L : ℕ) :
    Set.InjOn Prod.snd (dirichletBlock m L : Set (ℕ × ℕ × ℕ)) := by
  intro a ha b hb heq
  simp only [dirichletBlock, Finset.mem_coe, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at ha hb
  rcases ha with (rfl | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩ <;>
    rcases hb with (rfl | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
  · rfl
  · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (by omega)
  · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (by omega)
  · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (by omega)
  · simp only [Prod.mk.injEq] at heq; rw [heq.2]
  · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (by omega)
  · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (by omega)
  · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (by omega)
  · simp only [Prod.mk.injEq] at heq; rw [heq.2]

private lemma norm_trigPoly3_dirichletBlock (m L : ℕ) (x y w : ℝ) :
    ‖trigPoly3 (dirichletBlock m L) x y w‖ =
      ‖(1 + fourier (1 : ℤ) (y : UnitAddCircle)) * ((symDirichlet L w : ℝ) : ℂ) +
        fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle)‖ := by
  let S0 := (Finset.range (2 * L + 1)).image (fun j ↦ (0, 0, j))
  let S1 := (Finset.range (2 * L + 1)).image (fun j ↦ (0, 1, j))
  have hd1 : Disjoint ({(1, m, L)} : Finset (ℕ × ℕ × ℕ)) S0 := by
    rw [Finset.disjoint_singleton_left]
    simp only [S0, Finset.mem_image, Prod.mk.injEq, not_exists, not_and]
    intro j _ h; omega
  have hd2 : Disjoint (({(1, m, L)} : Finset (ℕ × ℕ × ℕ)) ∪ S0) S1 := by
    rw [Finset.disjoint_left]
    intro a ha ha1
    simp only [S0, S1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at ha ha1
    rcases ha1 with ⟨k, _, rfl⟩
    rcases ha with h | ⟨j, _, h⟩
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega
  have hpoly : trigPoly3 (dirichletBlock m L) x y w =
      fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle) *
          fourier (L : ℤ) (w : UnitAddCircle) +
        (1 + fourier (1 : ℤ) (y : UnitAddCircle)) *
          ∑ j ∈ Finset.range (2 * L + 1), fourier (j : ℤ) (w : UnitAddCircle) := by
    rw [trigPoly3_apply, dirichletBlock, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_singleton]
    have hS0 : ∑ q ∈ S0, fourier (q.1 : ℤ) (x : UnitAddCircle) *
          fourier (q.2.1 : ℤ) (y : UnitAddCircle) * fourier (q.2.2 : ℤ) (w : UnitAddCircle) =
        ∑ j ∈ Finset.range (2 * L + 1), fourier (j : ℤ) (w : UnitAddCircle) := by
      dsimp only [S0]
      rw [Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
      simp
    have hS1 : ∑ q ∈ S1, fourier (q.1 : ℤ) (x : UnitAddCircle) *
          fourier (q.2.1 : ℤ) (y : UnitAddCircle) * fourier (q.2.2 : ℤ) (w : UnitAddCircle) =
        fourier (1 : ℤ) (y : UnitAddCircle) *
          ∑ j ∈ Finset.range (2 * L + 1), fourier (j : ℤ) (w : UnitAddCircle) := by
      dsimp only [S1]
      rw [Finset.sum_image (fun a _ b _ h ↦ by simpa using h), Finset.mul_sum]
      simp
    rw [hS0, hS1]
    simp only [Nat.cast_one]
    ring
  have hphase : ‖fourier (-(L : ℤ)) (w : UnitAddCircle)‖ = 1 := by
    rw [fourier_coe_apply]
    have harg : 2 * Real.pi * Complex.I * ((-(L : ℤ) : ℤ) : ℂ) * (w : ℂ) / (1 : ℝ) =
        ((-(2 * Real.pi * (L : ℝ) * w) : ℝ) : ℂ) * Complex.I := by
      rw [Int.cast_neg]; push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hmul : fourier (-(L : ℤ)) (w : UnitAddCircle) * trigPoly3 (dirichletBlock m L) x y w =
      (1 + fourier (1 : ℤ) (y : UnitAddCircle)) * ((symDirichlet L w : ℝ) : ℂ) +
        fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle) := by
    rw [hpoly, mul_add, symDirichlet_coe_eq_fourier]
    have hcancel : fourier (-(L : ℤ)) (w : UnitAddCircle) *
        (fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle) *
          fourier (L : ℤ) (w : UnitAddCircle)) =
        fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle) := by
      calc fourier (-(L : ℤ)) (w : UnitAddCircle) *
            (fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle) *
              fourier (L : ℤ) (w : UnitAddCircle))
        _ = fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle) *
              (fourier (-(L : ℤ)) (w : UnitAddCircle) * fourier (L : ℤ) (w : UnitAddCircle)) := by
            ring
        _ = fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle) := by
            rw [← fourier_add, neg_add_cancel, fourier_zero, mul_one]
    rw [hcancel]
    ring
  calc ‖trigPoly3 (dirichletBlock m L) x y w‖
    _ = ‖fourier (-(L : ℤ)) (w : UnitAddCircle)‖ * ‖trigPoly3 (dirichletBlock m L) x y w‖ := by
        rw [hphase, one_mul]
    _ = ‖fourier (-(L : ℤ)) (w : UnitAddCircle) * trigPoly3 (dirichletBlock m L) x y w‖ :=
        (norm_mul _ _).symm
    _ = _ := by rw [hmul]

private lemma avgRpow3_dirichletBlock_approx {p : ℝ} (hp : 2 < p) (m : ℕ) :
    let I_y : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2), ‖1 + fourier (1 : ℤ) (y : UnitAddCircle)‖ ^ p
    let c_m : ℝ := (2 : ℝ) ^ (p - 1) / Real.pi *
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (Real.cos θ) ^ (p - 1) * Real.cos ((2 * (m : ℝ) - 1) * θ)
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      let N : ℝ := 2 * (L : ℝ) + 1
      let A₀ : ℝ := I_y * ∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ p
      let J_L : ℝ := ∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ (p - 2) * symDirichlet L w
      ∀ x : ℝ,
        |avgRpow3 (dirichletBlock m L) p x - (A₀ + p * c_m * J_L * Real.cos (2 * Real.pi * x))| ≤
          C * (2 * N ^ (p - 5 / 2) + N ^ ((p - 2) / 2) + 1) := by
  intro I_y c_m
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := rpow_norm_add_unit_taylor hp
  refine ⟨C₀ * (2 : ℝ) ^ (p - 2), by positivity, ?_⟩
  intro L hL N A₀ J_L x
  let g₁ : ℝ → ℂ := fun y ↦ 1 + fourier (1 : ℤ) (y : UnitAddCircle)
  let g₂ : ℝ → ℂ := fun y ↦
    fourier (1 : ℤ) (x : UnitAddCircle) * fourier (m : ℤ) (y : UnitAddCircle)
  have hg₁_cont : Continuous g₁ :=
    continuous_const.add ((fourier (1 : ℤ)).continuous.comp QuotientAddGroup.continuous_mk)
  have hg₂_cont : Continuous g₂ :=
    continuous_const.mul ((fourier (m : ℤ)).continuous.comp QuotientAddGroup.continuous_mk)
  have hg₂_norm : ∀ y : ℝ, ‖g₂ y‖ = 1 := fun y ↦ by
    dsimp only [g₂]
    rw [norm_mul, fourier_coe_apply, fourier_coe_apply]
    have h1 : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ)) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (y : ℂ) / (1 : ℝ)) =
        ((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have havg_shift : avgRpow3 (dirichletBlock m L) p x =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2), ∫ w in (-1 / 2 : ℝ)..(1 / 2),
        ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p := by
    rw [avgRpow3_apply]
    have hinner_per : ∀ y : ℝ, Function.Periodic
        (fun w ↦ ‖trigPoly3 (dirichletBlock m L) x y w‖ ^ p) 1 := fun y w ↦ by
      dsimp only; rw [trigPoly3_add_one_right]
    have hinner_eq : ∀ y : ℝ,
        (∫ w in (0 : ℝ)..1, ‖trigPoly3 (dirichletBlock m L) x y w‖ ^ p) =
          ∫ w in (-1 / 2 : ℝ)..(1 / 2),
            ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p := fun y ↦ by
      have h := (hinner_per y).intervalIntegral_add_eq 0 (-1 / 2)
      have h1 : (0 : ℝ) + 1 = 1 := by norm_num
      have h2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [h1, h2] at h
      rw [h]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [norm_trigPoly3_dirichletBlock m L x y w]
    simp_rw [hinner_eq]
    have houter_per : Function.Periodic (fun y ↦ ∫ w in (-1 / 2 : ℝ)..(1 / 2),
        ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p) 1 := fun y ↦ by
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      have h1 : ((y + 1 : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
        rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      dsimp only [g₁, g₂]; rw [h1]
    have h := houter_per.intervalIntegral_add_eq 0 (-1 / 2)
    have h1 : (0 : ℝ) + 1 = 1 := by norm_num
    have h2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rwa [h1, h2] at h
  let main : ℝ → ℝ → ℝ := fun y w ↦
    ‖g₁ y‖ ^ p * |symDirichlet L w| ^ p +
      p * (‖g₁ y‖ ^ (p - 2) * (starRingEnd ℂ (g₁ y) * g₂ y).re) *
        (|symDirichlet L w| ^ (p - 2) * symDirichlet L w)
  have hpt : ∀ y w : ℝ,
      |‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p - main y w| ≤
        C₀ * (2 : ℝ) ^ (p - 2) * (|symDirichlet L w| ^ (p - 2) + 1) := by
    intro y w
    have hstep := hC₀ (g₁ y * ((symDirichlet L w : ℝ) : ℂ)) (g₂ y) (hg₂_norm y)
    have hnorm_u : ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ)‖ = ‖g₁ y‖ * |symDirichlet L w| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hre : (starRingEnd ℂ (g₁ y * ((symDirichlet L w : ℝ) : ℂ)) * g₂ y).re =
        symDirichlet L w * (starRingEnd ℂ (g₁ y) * g₂ y).re := by
      rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_left_comm (starRingEnd ℂ (g₁ y)),
        Complex.re_ofReal_mul]
    have hmain_eq : main y w = ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ)‖ ^ p +
        p * ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ)‖ ^ (p - 2) *
          (starRingEnd ℂ (g₁ y * ((symDirichlet L w : ℝ) : ℂ)) * g₂ y).re := by
      dsimp only [main]
      rw [hnorm_u, Real.mul_rpow (norm_nonneg _) (abs_nonneg _),
        Real.mul_rpow (norm_nonneg _) (abs_nonneg _), hre]
      ring
    have hg₁_le2 : ‖g₁ y‖ ≤ 2 := by
      dsimp only [g₁]
      calc ‖(1 : ℂ) + fourier (1 : ℤ) (y : UnitAddCircle)‖
        _ ≤ ‖(1 : ℂ)‖ + ‖fourier (1 : ℤ) (y : UnitAddCircle)‖ := norm_add_le _ _
        _ = 2 := by
            rw [norm_one, fourier_coe_apply]
            have h1 : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (y : ℂ) / (1 : ℝ)) =
                ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [h1, Complex.norm_exp_ofReal_mul_I]; norm_num
    have hpow_le : ‖g₁ y‖ ^ (p - 2) ≤ (2 : ℝ) ^ (p - 2) :=
      Real.rpow_le_rpow (norm_nonneg _) hg₁_le2 (by linarith)
    have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 2) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hrem : ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ)‖ ^ (p - 2) + 1 ≤
        (2 : ℝ) ^ (p - 2) * (|symDirichlet L w| ^ (p - 2) + 1) := by
      rw [hnorm_u, Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]
      nlinarith [Real.rpow_nonneg (abs_nonneg (symDirichlet L w)) (p - 2)]
    rw [hmain_eq, sub_add_eq_sub_sub]
    calc |‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p -
            ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ)‖ ^ p -
            p * ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ)‖ ^ (p - 2) *
              (starRingEnd ℂ (g₁ y * ((symDirichlet L w : ℝ) : ℂ)) * g₂ y).re|
      _ ≤ C₀ * (‖g₁ y * ((symDirichlet L w : ℝ) : ℂ)‖ ^ (p - 2) + 1) := hstep
      _ ≤ C₀ * ((2 : ℝ) ^ (p - 2) * (|symDirichlet L w| ^ (p - 2) + 1)) :=
          mul_le_mul_of_nonneg_left hrem hC₀_pos.le
      _ = C₀ * (2 : ℝ) ^ (p - 2) * (|symDirichlet L w| ^ (p - 2) + 1) := by ring
  have hmain_int : (∫ y in (-1 / 2 : ℝ)..(1 / 2), ∫ w in (-1 / 2 : ℝ)..(1 / 2), main y w) =
      A₀ + p * c_m * J_L * Real.cos (2 * Real.pi * x) := by
    have hc_Dp : Continuous (fun w : ℝ ↦ |symDirichlet L w| ^ p) :=
      (continuous_symDirichlet L).abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hc_DJ : Continuous (fun w : ℝ ↦ |symDirichlet L w| ^ (p - 2) * symDirichlet L w) :=
      ((continuous_symDirichlet L).abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        (continuous_symDirichlet L)
    have hinner : ∀ y : ℝ, (∫ w in (-1 / 2 : ℝ)..(1 / 2), main y w) =
        ‖g₁ y‖ ^ p * (∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ p) +
          p * (‖g₁ y‖ ^ (p - 2) * (starRingEnd ℂ (g₁ y) * g₂ y).re) * J_L := fun y ↦ by
      dsimp only [main, J_L]
      have h1c : Continuous (fun w : ℝ ↦ ‖g₁ y‖ ^ p * |symDirichlet L w| ^ p) :=
        continuous_const.mul hc_Dp
      have h2c : Continuous (fun w : ℝ ↦
          p * (‖g₁ y‖ ^ (p - 2) * (starRingEnd ℂ (g₁ y) * g₂ y).re) *
            (|symDirichlet L w| ^ (p - 2) * symDirichlet L w)) :=
        continuous_const.mul hc_DJ
      rw [intervalIntegral.integral_add (h1c.intervalIntegrable _ _) (h2c.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have hc_y1 : Continuous (fun y : ℝ ↦
        ‖g₁ y‖ ^ p * (∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ p)) :=
      (hg₁_cont.norm.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_const
    have hc_y2 : Continuous (fun y : ℝ ↦
        p * (‖g₁ y‖ ^ (p - 2) * (starRingEnd ℂ (g₁ y) * g₂ y).re) * J_L) :=
      (continuous_const.mul ((hg₁_cont.norm.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        (Complex.continuous_re.comp ((Complex.continuous_conj.comp hg₁_cont).mul hg₂_cont)))).mul
        continuous_const
    rw [intervalIntegral.integral_add (hc_y1.intervalIntegrable _ _) (hc_y2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
    have hfcr := fourier_cos_rpow_integral_eq hp m x
    change (∫ y in (-1 / 2 : ℝ)..(1 / 2),
      ‖g₁ y‖ ^ (p - 2) * (starRingEnd ℂ (g₁ y) * g₂ y).re) =
      c_m * Real.cos (2 * Real.pi * x) at hfcr
    rw [hfcr]
    dsimp only [A₀, I_y, g₁]
    ring
  rw [havg_shift, ← hmain_int]
  have hc_lhs_w : ∀ y : ℝ, Continuous (fun w ↦ ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p) :=
    fun y ↦ (((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_symDirichlet L))).add continuous_const).norm).rpow_const
        fun _ ↦ Or.inr (by linarith)
  have hc_main_w : ∀ y : ℝ, Continuous (fun w ↦ main y w) := fun y ↦
    (continuous_const.mul ((continuous_symDirichlet L).abs.rpow_const
      fun _ ↦ Or.inr (by linarith))).add
      (continuous_const.mul (((continuous_symDirichlet L).abs.rpow_const
        fun _ ↦ Or.inr (by linarith)).mul (continuous_symDirichlet L)))
  have hc_lhs_y : Continuous (fun y ↦ ∫ w in (-1 / 2 : ℝ)..(1 / 2),
      ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p) := by
    have hjoint : Continuous (fun q : ℝ × ℝ ↦
        ‖g₁ q.1 * ((symDirichlet L q.2 : ℝ) : ℂ) + g₂ q.1‖ ^ p) :=
      ((((hg₁_cont.comp continuous_fst).mul (Complex.continuous_ofReal.comp
        ((continuous_symDirichlet L).comp continuous_snd))).add
          (hg₂_cont.comp continuous_fst)).norm).rpow_const fun _ ↦ Or.inr (by linarith)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _
  have hc_main_y : Continuous (fun y ↦ ∫ w in (-1 / 2 : ℝ)..(1 / 2), main y w) := by
    have hjoint : Continuous (fun q : ℝ × ℝ ↦ main q.1 q.2) :=
      (((hg₁_cont.comp continuous_fst).norm.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        (((continuous_symDirichlet L).comp continuous_snd).abs.rpow_const
          fun _ ↦ Or.inr (by linarith))).add
      ((continuous_const.mul (((hg₁_cont.comp continuous_fst).norm.rpow_const
          fun _ ↦ Or.inr (by linarith)).mul
          (Complex.continuous_re.comp ((Complex.continuous_conj.comp
            (hg₁_cont.comp continuous_fst)).mul (hg₂_cont.comp continuous_fst))))).mul
        ((((continuous_symDirichlet L).comp continuous_snd).abs.rpow_const
          fun _ ↦ Or.inr (by linarith)).mul ((continuous_symDirichlet L).comp continuous_snd)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _
  have hinner_diff : ∀ y : ℝ,
      |(∫ w in (-1 / 2 : ℝ)..(1 / 2), ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p) -
          (∫ w in (-1 / 2 : ℝ)..(1 / 2), main y w)| ≤
        C₀ * (2 : ℝ) ^ (p - 2) * (2 * N ^ (p - 5 / 2) + N ^ ((p - 2) / 2) + 1) := by
    intro y
    rw [← intervalIntegral.integral_sub ((hc_lhs_w y).intervalIntegrable _ _)
      ((hc_main_w y).intervalIntegrable _ _)]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := 1 / 2)
      (f := fun w ↦ ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p - main y w) (by norm_num)
    simp only [Real.norm_eq_abs] at hnorm
    have hc_err : Continuous (fun w : ℝ ↦
        C₀ * (2 : ℝ) ^ (p - 2) * (|symDirichlet L w| ^ (p - 2) + 1)) :=
      continuous_const.mul (((continuous_symDirichlet L).abs.rpow_const
        fun _ ↦ Or.inr (by linarith)).add continuous_const)
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      (((hc_lhs_w y).sub (hc_main_w y)).abs.intervalIntegrable _ _)
      (hc_err.intervalIntegrable _ _) fun w _ ↦ hpt y w
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_trans (le_trans hnorm hmono)
      (mul_le_mul_of_nonneg_left (dirichlet_error_integral_le hp L hL) (by positivity))
  rw [← intervalIntegral.integral_sub (hc_lhs_y.intervalIntegrable _ _)
    (hc_main_y.intervalIntegrable _ _)]
  have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    (C := C₀ * (2 : ℝ) ^ (p - 2) * (2 * N ^ (p - 5 / 2) + N ^ ((p - 2) / 2) + 1))
    (f := fun y ↦ (∫ w in (-1 / 2 : ℝ)..(1 / 2), ‖g₁ y * ((symDirichlet L w : ℝ) : ℂ) + g₂ y‖ ^ p) -
      ∫ w in (-1 / 2 : ℝ)..(1 / 2), main y w)
    fun y _ ↦ by rw [Real.norm_eq_abs]; exact hinner_diff y
  rw [Real.norm_eq_abs, show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, abs_one, mul_one] at hbnd
  exact hbnd

/-- **Dirichlet-kernel peaking (Bonami–Révész at $\alpha = 1 / 2$ for non-even $p > 2$)**:
for every $p > 2$ with $p \neq 2 m$ for all $m \ge 1$, full gap-idempotent $L^p$ peaking holds
at $\alpha = 1 / 2$. -/
public theorem bonamiRevesz_peaking_half_of_two_lt {p : ℝ} (hp : 2 < p)
    (hnot_even : ∀ m : ℕ, 1 ≤ m → p ≠ 2 * (m : ℝ)) :
    0 < p ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ₀ > 0, ∃ η > 0,
          ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
            ∀ (N : ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
              ENNReal.ofReal (2 * (1 - η) * δ) <
                volume (E ∩ Set.Icc ((1 / 2 : ℝ) - δ) ((1 / 2 : ℝ) + δ)) →
              ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
                (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
                  ∫ x in E ∩ Set.Icc ((1 / 2 : ℝ) - δ) ((1 / 2 : ℝ) + δ),
                    ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  let ψ₀ : ℝ → ℝ := fun x ↦ Real.exp (-1 - Real.cos (2 * Real.pi * x))
  have hψ_cont : Continuous ψ₀ :=
    Real.continuous_exp.comp (continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hψ_per : Function.Periodic ψ₀ 1 := fun x ↦ by
    dsimp only [ψ₀]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hψ0 : ∀ x, 0 ≤ ψ₀ x := fun x ↦ (Real.exp_pos _).le
  have hψ1 : ∀ x, ψ₀ x ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr (by linarith [Real.neg_one_le_cos (2 * Real.pi * x)])
  have hψ_shift : ∀ t : ℝ, ψ₀ (1 / 2 + t) = Real.exp (Real.cos (2 * Real.pi * t) - 1) := fun t ↦ by
    dsimp only [ψ₀]
    rw [show 2 * Real.pi * (1 / 2 + t) = 2 * Real.pi * t + Real.pi by ring, Real.cos_add_pi]
    congr 1; ring
  have hψ_off : ∀ t : ℝ, 1 / 6 ≤ |t| → |t| ≤ 1 / 2 → ψ₀ (1 / 2 + t) ≤ Real.exp (-1 / 2) := by
    intro t ht1 ht2
    rw [hψ_shift]
    have hcos_le : Real.cos (2 * Real.pi * t) ≤ 1 / 2 := by
      rw [← Real.cos_abs (2 * Real.pi * t), abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, ht2]) (by nlinarith [Real.pi_pos, ht1])
    exact Real.exp_le_exp.mpr (by linarith)
  have hψ_near : ∀ t : ℝ, |t| ≤ 1 / 2 → 1 - 2 * Real.pi * |t| ^ (1 : ℝ) ≤ ψ₀ (1 / 2 + t) := by
    intro t _
    rw [hψ_shift, Real.rpow_one]
    have h1 : Real.cos (2 * Real.pi * t) ≤ Real.exp (Real.cos (2 * Real.pi * t) - 1) := by
      linarith [Real.add_one_le_exp (Real.cos (2 * Real.pi * t) - 1)]
    have hlip := Real.abs_cos_sub_cos_le (2 * Real.pi * t) 0
    rw [Real.cos_zero, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlip
    linarith [(abs_le.mp hlip).1]
  refine gapPeaking_of_uniform_approx_profile hp_pos ⟨1, by norm_num⟩
    hψ_cont hψ_per hψ0 hψ1 (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
    hψ_off (by positivity : 0 < 2 * Real.pi) zero_lt_one hψ_near ?_
  let k : ℕ := Nat.floor (p / 2)
  let m : ℕ := k + 2
  have ⟨hk1, hI_neg⟩ := cos_rpow_integral_neg hp hnot_even
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  let c_m : ℝ := (2 : ℝ) ^ (p - 1) / Real.pi *
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (Real.cos θ) ^ (p - 1) * Real.cos ((2 * (m : ℝ) - 1) * θ)
  have hc_neg : c_m < 0 := mul_neg_of_pos_of_neg (by positivity) hI_neg
  have habs_c : 0 < -c_m := neg_pos.mpr hc_neg
  let I_y : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2), ‖1 + fourier (1 : ℤ) (y : UnitAddCircle)‖ ^ p
  have hIy_pos : 0 < I_y := by
    have hc_y : Continuous (fun y : ℝ ↦ ‖1 + fourier (1 : ℤ) (y : UnitAddCircle)‖ ^ p) :=
      (continuous_const.add ((fourier (1 : ℤ)).continuous.comp
        QuotientAddGroup.continuous_mk)).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
    refine intervalIntegral.integral_pos (by norm_num) hc_y.continuousOn
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
    rw [h0, fourier_eval_zero]
    have : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    rw [this]; positivity
  obtain ⟨C_err, hCerr_pos, herr⟩ := avgRpow3_dirichletBlock_approx hp m
  let c_lo : ℝ := (p * (-c_m) * (1 / (8 * (4 : ℝ) ^ (p - 1)))) /
    (I_y * (2 * p / (p - 1)))
  let c_hi : ℝ := (p * (-c_m) * (2 * (p - 1) / (p - 2))) /
    (I_y * (2 / Real.pi) ^ p)
  let c_rem : ℝ := C_err / (I_y * (2 / Real.pi) ^ p)
  have hclo_pos : 0 < c_lo := by positivity
  have hchi_pos : 0 < c_hi := by positivity
  have hcrem_pos : 0 < c_rem := by positivity
  intro κ hκ
  have hN_tend : Tendsto (fun L : ℕ ↦ 2 * (L : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hN_inv : Tendsto (fun L : ℕ ↦ (2 * (L : ℝ) + 1) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp hN_tend
  have hN_half : Tendsto (fun L : ℕ ↦ (2 * (L : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hN_tend
  have hN_pm2h : Tendsto (fun L : ℕ ↦ (2 * (L : ℝ) + 1) ^ (-((p - 2) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < (p - 2) / 2)).comp hN_tend
  have hN_pm2 : Tendsto (fun L : ℕ ↦ (2 * (L : ℝ) + 1) ^ (-(p - 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp2_pos).comp hN_tend
  let ρ : ℕ → ℝ := fun L ↦
    c_rem * (2 * (2 * (L : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
      (2 * (L : ℝ) + 1) ^ (-((p - 2) / 2)) + (2 * (L : ℝ) + 1) ^ (-(p - 2)))
  have hρ_tend : Tendsto ρ atTop (𝓝 0) := by
    have hsum : Tendsto (fun L : ℕ ↦
        2 * (2 * (L : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
          (2 * (L : ℝ) + 1) ^ (-((p - 2) / 2)) + (2 * (L : ℝ) + 1) ^ (-(p - 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((hN_half.const_mul 2).add hN_pm2h).add hN_pm2
    simpa only [mul_zero] using hsum.const_mul c_rem
  let B_err : ℕ → ℝ := fun L ↦
    c_hi * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) + ρ L / c_lo +
      2 * (c_hi + ρ L) ^ 2 * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) / c_lo
  have hB_tend : Tendsto B_err atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ ↦ c_hi * (2 * (L : ℝ) + 1) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hN_inv.const_mul c_hi
    have h2 : Tendsto (fun L : ℕ ↦ ρ L / c_lo) atTop (𝓝 0) := by
      simpa only [zero_div] using hρ_tend.div_const c_lo
    have h3 : Tendsto (fun L : ℕ ↦
        2 * (c_hi + ρ L) ^ 2 * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) / c_lo) atTop (𝓝 0) := by
      have ha : Tendsto (fun L : ℕ ↦ 2 * (c_hi + ρ L) ^ 2) atTop (𝓝 (2 * (c_hi + 0) ^ 2)) :=
        ((tendsto_const_nhds.add hρ_tend).pow 2).const_mul 2
      simpa only [mul_zero, zero_div] using (ha.mul hN_inv).div_const c_lo
    simpa only [add_zero] using (h1.add h2).add h3
  have hev_L : ∀ᶠ L : ℕ in atTop,
      2 ≤ L ∧
      (c_hi + ρ L) * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) ≤ 1 / 2 ∧
      c_hi * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) ≤ 1 / 2 ∧
      B_err L < min 1 (κ / Real.exp 1) := by
    have h1 : ∀ᶠ L : ℕ in atTop, 2 ≤ L := eventually_ge_atTop 2
    have h2 : ∀ᶠ L : ℕ in atTop, (c_hi + ρ L) * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) ≤ 1 / 2 := by
      have ht : Tendsto (fun L : ℕ ↦ (c_hi + ρ L) * (2 * (L : ℝ) + 1) ^ (-1 : ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds.add hρ_tend).mul hN_inv
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
    have h3 : ∀ᶠ L : ℕ in atTop, c_hi * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) ≤ 1 / 2 := by
      have ht : Tendsto (fun L : ℕ ↦ c_hi * (2 * (L : ℝ) + 1) ^ (-1 : ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hN_inv.const_mul c_hi
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
    have h4 : ∀ᶠ L : ℕ in atTop, B_err L < min 1 (κ / Real.exp 1) :=
      hB_tend.eventually (gt_mem_nhds (lt_min zero_lt_one (div_pos hκ (Real.exp_pos 1))))
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨L, hL2, hu_half, hlam_half, hB_small⟩ := hev_L.exists
  let N : ℝ := 2 * (L : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hL1 : 1 ≤ L := by omega
  let A₀ : ℝ := I_y * ∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ p
  let J_L : ℝ := ∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ (p - 2) * symDirichlet L w
  let B : ℝ := p * (-c_m) * J_L
  have hA₀_lo : I_y * ((2 / Real.pi) ^ p * N ^ (p - 1)) ≤ A₀ :=
    mul_le_mul_of_nonneg_left (integral_abs_symDirichlet_rpow_ge hp L hL1) hIy_pos.le
  have hA₀_hi : A₀ ≤ I_y * ((2 * p / (p - 1)) * N ^ (p - 1)) :=
    mul_le_mul_of_nonneg_left (integral_abs_symDirichlet_rpow_le (by linarith) L hL1) hIy_pos.le
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le (by positivity) hA₀_lo
  have hJ_lo : (1 / (8 * (4 : ℝ) ^ (p - 1))) * N ^ (p - 2) ≤ J_L :=
    signed_dirichlet_integral_ge hp L hL2
  have hJ_hi : J_L ≤ (2 * (p - 1) / (p - 2)) * N ^ (p - 2) := by
    have h1 : J_L ≤ ∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ (p - 1) := by
      have hc1 : Continuous (fun w : ℝ ↦ |symDirichlet L w| ^ (p - 2) * symDirichlet L w) :=
        ((continuous_symDirichlet L).abs.rpow_const fun _ ↦ Or.inr hp2_pos.le).mul
          (continuous_symDirichlet L)
      have hc2 : Continuous (fun w : ℝ ↦ |symDirichlet L w| ^ (p - 1)) :=
        (continuous_symDirichlet L).abs.rpow_const fun _ ↦ Or.inr hp1_pos.le
      refine intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _) fun w _ ↦ ?_
      by_cases h0 : |symDirichlet L w| = 0
      · rw [h0, Real.zero_rpow hp2_pos.ne', Real.zero_rpow hp1_pos.ne', zero_mul]
      · calc |symDirichlet L w| ^ (p - 2) * symDirichlet L w
          _ ≤ |symDirichlet L w| ^ (p - 2) * |symDirichlet L w| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (abs_nonneg _) _)
          _ = |symDirichlet L w| ^ (p - 1) := by
              rw [← Real.rpow_add_one h0, show p - 2 + 1 = p - 1 by ring]
    have h2 := integral_abs_symDirichlet_rpow_le (q := p - 1) (by linarith) L hL1
    rw [show p - 1 - 1 = p - 2 by ring] at h2
    exact le_trans h1 h2
  let lam : ℝ := B / A₀
  have hN_pow_div : N ^ (p - 2) / N ^ (p - 1) = N ^ (-1 : ℝ) := by
    rw [← Real.rpow_sub hN_pos]; congr 1; ring
  have hJ_pos : 0 < J_L := lt_of_lt_of_le (by positivity) hJ_lo
  have hlam_lo : c_lo * N ^ (-1 : ℝ) ≤ lam := by
    dsimp only [lam, B, c_lo]
    calc p * (-c_m) * (1 / (8 * (4 : ℝ) ^ (p - 1))) / (I_y * (2 * p / (p - 1))) * N ^ (-1 : ℝ)
      _ = (p * (-c_m) * ((1 / (8 * (4 : ℝ) ^ (p - 1))) * N ^ (p - 2))) /
            (I_y * ((2 * p / (p - 1)) * N ^ (p - 1))) := by
          rw [← hN_pow_div]
          field_simp [hIy_pos.ne', hp1_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']
      _ ≤ (p * (-c_m) * J_L) / A₀ :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hJ_lo (by positivity))
            hA₀_pos hA₀_hi
  have hlam_hi : lam ≤ c_hi * N ^ (-1 : ℝ) := by
    dsimp only [lam, B, c_hi]
    calc (p * (-c_m) * J_L) / A₀
      _ ≤ (p * (-c_m) * ((2 * (p - 1) / (p - 2)) * N ^ (p - 2))) /
            (I_y * ((2 / Real.pi) ^ p * N ^ (p - 1))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hJ_hi (by positivity))
            (by positivity) hA₀_lo
      _ = p * (-c_m) * (2 * (p - 1) / (p - 2)) / (I_y * (2 / Real.pi) ^ p) * N ^ (-1 : ℝ) := by
          rw [← hN_pow_div]
          field_simp [hIy_pos.ne', hp2_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne',
            (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi) p).ne']
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hlam_le_half : lam ≤ 1 / 2 := le_trans hlam_hi hlam_half
  let K : ℕ := Nat.floor (1 / lam)
  have hK1 : 1 ≤ K := Nat.le_floor (by rw [Nat.cast_one, one_le_div hlam_pos]; linarith)
  have hK_le : (K : ℝ) ≤ 1 / lam := Nat.floor_le (by positivity)
  have hK_gt : 1 / lam - 1 < (K : ℝ) := by
    linarith [Nat.lt_floor_add_one (1 / lam)]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hK1)
  let A : ℝ := A₀ * Real.exp (1 / (K : ℝ))
  have hA_pos : 0 < A := by positivity
  refine ⟨dirichletBlock m L, dirichletBlock_nonempty m L, dirichletBlock_injOn_snd hm2 L,
    K, hK1, A, hA_pos, fun x ↦ ?_⟩
  let r : ℝ := (avgRpow3 (dirichletBlock m L) p x -
    (A₀ - B * Real.cos (2 * Real.pi * x))) / A₀
  have hr_abs : |r| ≤ ρ L * N ^ (-1 : ℝ) := by
    have hsub := herr L hL2 x
    have hsign : A₀ + p * c_m * J_L * Real.cos (2 * Real.pi * x) =
        A₀ - B * Real.cos (2 * Real.pi * x) := by dsimp only [B]; ring
    rw [hsign] at hsub
    dsimp only [r]
    rw [abs_div, abs_of_pos hA₀_pos]
    have hdiv : |avgRpow3 (dirichletBlock m L) p x - (A₀ - B * Real.cos (2 * Real.pi * x))| / A₀ ≤
        C_err * (2 * N ^ (p - 5 / 2) + N ^ ((p - 2) / 2) + 1) /
          (I_y * ((2 / Real.pi) ^ p * N ^ (p - 1))) :=
      div_le_div₀ (by positivity) hsub (by positivity) hA₀_lo
    have hrew : C_err * (2 * N ^ (p - 5 / 2) + N ^ ((p - 2) / 2) + 1) /
          (I_y * ((2 / Real.pi) ^ p * N ^ (p - 1))) = ρ L * N ^ (-1 : ℝ) := by
      dsimp only [ρ, c_rem, N]
      have ha1 : (2 * (L : ℝ) + 1) ^ (p - 5 / 2) / (2 * (L : ℝ) + 1) ^ (p - 1) =
          (2 * (L : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [← Real.rpow_sub hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
      have ha2 : (2 * (L : ℝ) + 1) ^ ((p - 2) / 2) / (2 * (L : ℝ) + 1) ^ (p - 1) =
          (2 * (L : ℝ) + 1) ^ (-((p - 2) / 2)) * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [← Real.rpow_sub hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
      have ha3 : (1 : ℝ) / (2 * (L : ℝ) + 1) ^ (p - 1) =
          (2 * (L : ℝ) + 1) ^ (-(p - 2)) * (2 * (L : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [one_div, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]; congr 1; ring
      have hfactor : (2 * (2 * (L : ℝ) + 1) ^ (p - 5 / 2) +
            (2 * (L : ℝ) + 1) ^ ((p - 2) / 2) + 1) / (2 * (L : ℝ) + 1) ^ (p - 1) =
          (2 * (2 * (L : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
            (2 * (L : ℝ) + 1) ^ (-((p - 2) / 2)) + (2 * (L : ℝ) + 1) ^ (-(p - 2))) *
            (2 * (L : ℝ) + 1) ^ (-1 : ℝ) := by
        rw [add_div, add_div, mul_div_assoc, ha1, ha2, ha3]; ring
      calc C_err * (2 * (2 * (L : ℝ) + 1) ^ (p - 5 / 2) +
              (2 * (L : ℝ) + 1) ^ ((p - 2) / 2) + 1) /
            (I_y * ((2 / Real.pi) ^ p * (2 * (L : ℝ) + 1) ^ (p - 1)))
        _ = (C_err / (I_y * (2 / Real.pi) ^ p)) *
              ((2 * (2 * (L : ℝ) + 1) ^ (p - 5 / 2) +
                (2 * (L : ℝ) + 1) ^ ((p - 2) / 2) + 1) / (2 * (L : ℝ) + 1) ^ (p - 1)) := by
            rw [← mul_div_mul_comm, mul_assoc]
        _ = _ := by rw [hfactor, mul_assoc]
    rwa [hrew] at hdiv
  let u : ℝ := -lam * Real.cos (2 * Real.pi * x) + r
  have hratio_eq : A₀⁻¹ * avgRpow3 (dirichletBlock m L) p x = 1 + u := by
    dsimp only [u, r, lam]
    field_simp [hA₀_pos.ne']; ring
  have hu_abs : |u| ≤ (c_hi + ρ L) * N ^ (-1 : ℝ) := by
    calc |u| ≤ |-lam * Real.cos (2 * Real.pi * x)| + |r| := abs_add_le _ _
      _ = lam * |Real.cos (2 * Real.pi * x)| + |r| := by
          rw [abs_mul, abs_neg, abs_of_pos hlam_pos]
      _ ≤ lam * 1 + ρ L * N ^ (-1 : ℝ) := by
          gcongr; exact Real.abs_cos_le_one _
      _ ≤ c_hi * N ^ (-1 : ℝ) + ρ L * N ^ (-1 : ℝ) := by linarith
      _ = (c_hi + ρ L) * N ^ (-1 : ℝ) := by ring
  have hu_le_half : |u| ≤ 1 / 2 := le_trans hu_abs hu_half
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu_le_half).1]
  have hpow_exp : (A⁻¹ * avgRpow3 (dirichletBlock m L) p x) ^ K =
      Real.exp (-1 + (K : ℝ) * Real.log (1 + u)) := by
    have hbase : A⁻¹ * avgRpow3 (dirichletBlock m L) p x =
        Real.exp (-1 / (K : ℝ)) * (1 + u) := by
      dsimp only [A]
      rw [mul_inv, ← Real.exp_neg, neg_div, mul_comm (A₀⁻¹), mul_assoc, hratio_eq]
    conv_lhs =>
      rw [hbase, mul_pow, ← Real.exp_nat_mul, ← Real.exp_log h1u_pos, ← Real.exp_nat_mul,
        ← Real.exp_add]
    congr 1
    field_simp [hK_pos.ne']
  have hexp_close : |(-1 + (K : ℝ) * Real.log (1 + u)) - (-1 - Real.cos (2 * Real.pi * x))| ≤
      B_err L := by
    have hlog := abs_log_one_add_sub_le hu_le_half
    have hsplit : (-1 + (K : ℝ) * Real.log (1 + u)) - (-1 - Real.cos (2 * Real.pi * x)) =
        (1 - (K : ℝ) * lam) * Real.cos (2 * Real.pi * x) +
          (K : ℝ) * r + (K : ℝ) * (Real.log (1 + u) - u) := by
      dsimp only [u]; ring
    rw [hsplit]
    have h1Kl : |1 - (K : ℝ) * lam| ≤ lam := by
      have h1 : (K : ℝ) * lam ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hK_le hlam_pos.le
        rwa [one_div_mul_cancel hlam_pos.ne'] at this
      have h2 : 1 - lam < (K : ℝ) * lam := by
        have := mul_lt_mul_of_pos_right hK_gt hlam_pos
        rw [sub_mul, one_div_mul_cancel hlam_pos.ne', one_mul] at this
        exact this
      rw [abs_of_nonneg (by linarith)]; linarith
    have ht1 : |(1 - (K : ℝ) * lam) * Real.cos (2 * Real.pi * x)| ≤
        c_hi * N ^ (-1 : ℝ) := by
      rw [abs_mul]
      calc |1 - (K : ℝ) * lam| * |Real.cos (2 * Real.pi * x)|
        _ ≤ lam * 1 := mul_le_mul h1Kl (Real.abs_cos_le_one _) (abs_nonneg _) hlam_pos.le
        _ ≤ c_hi * N ^ (-1 : ℝ) := by linarith
    have hK_inv_clo : (K : ℝ) * N ^ (-1 : ℝ) ≤ 1 / c_lo := by
      calc (K : ℝ) * N ^ (-1 : ℝ)
        _ ≤ (1 / lam) * N ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ ≤ (1 / (c_lo * N ^ (-1 : ℝ))) * N ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (one_div_le_one_div_of_le (by positivity) hlam_lo) (by positivity)
        _ = 1 / c_lo := by field_simp [hclo_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']
    have hρ_nn : 0 ≤ ρ L := by dsimp only [ρ]; positivity
    have ht2 : |(K : ℝ) * r| ≤ ρ L / c_lo := by
      rw [abs_mul, abs_of_pos hK_pos]
      calc (K : ℝ) * |r| ≤ (K : ℝ) * (ρ L * N ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_abs hK_pos.le
        _ = ρ L * ((K : ℝ) * N ^ (-1 : ℝ)) := by ring
        _ ≤ ρ L * (1 / c_lo) := mul_le_mul_of_nonneg_left hK_inv_clo hρ_nn
        _ = ρ L / c_lo := by ring
    have ht3 : |(K : ℝ) * (Real.log (1 + u) - u)| ≤
        2 * (c_hi + ρ L) ^ 2 * N ^ (-1 : ℝ) / c_lo := by
      rw [abs_mul, abs_of_pos hK_pos]
      have hbound_nn : 0 ≤ (c_hi + ρ L) * N ^ (-1 : ℝ) := by positivity
      have hsq : u ^ 2 ≤ ((c_hi + ρ L) * N ^ (-1 : ℝ)) ^ 2 := by
        rw [← sq_abs u]
        exact sq_le_sq' (by linarith [abs_nonneg u]) hu_abs
      calc (K : ℝ) * |Real.log (1 + u) - u|
        _ ≤ (K : ℝ) * (2 * u ^ 2) := mul_le_mul_of_nonneg_left hlog hK_pos.le
        _ ≤ (K : ℝ) * (2 * ((c_hi + ρ L) * N ^ (-1 : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) hK_pos.le
        _ = 2 * (c_hi + ρ L) ^ 2 * N ^ (-1 : ℝ) * ((K : ℝ) * N ^ (-1 : ℝ)) := by ring
        _ ≤ 2 * (c_hi + ρ L) ^ 2 * N ^ (-1 : ℝ) * (1 / c_lo) :=
            mul_le_mul_of_nonneg_left hK_inv_clo (by positivity)
        _ = 2 * (c_hi + ρ L) ^ 2 * N ^ (-1 : ℝ) / c_lo := by ring
    have htri := abs_add_le
      ((1 - (K : ℝ) * lam) * Real.cos (2 * Real.pi * x) + (K : ℝ) * r)
      ((K : ℝ) * (Real.log (1 + u) - u))
    have htri2 := abs_add_le
      ((1 - (K : ℝ) * lam) * Real.cos (2 * Real.pi * x)) ((K : ℝ) * r)
    dsimp only [B_err, N] at *
    linarith
  have harg2_le : -1 - Real.cos (2 * Real.pi * x) ≤ 1 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * x)]
  have harg1_le : -1 + (K : ℝ) * Real.log (1 + u) ≤ 1 := by
    have hle1 : B_err L < 1 := lt_of_lt_of_le hB_small (min_le_left _ _)
    have hdiff := (abs_le.mp hexp_close).2
    linarith [Real.neg_one_le_cos (2 * Real.pi * x)]
  rw [hpow_exp]
  dsimp only [ψ₀]
  calc |Real.exp (-1 + (K : ℝ) * Real.log (1 + u)) - Real.exp (-1 - Real.cos (2 * Real.pi * x))|
    _ ≤ Real.exp 1 *
          |(-1 + (K : ℝ) * Real.log (1 + u)) - (-1 - Real.cos (2 * Real.pi * x))| :=
        abs_exp_sub_exp_le harg1_le harg2_le
    _ ≤ Real.exp 1 * B_err L := mul_le_mul_of_nonneg_left hexp_close (Real.exp_pos 1).le
    _ < Real.exp 1 * (κ / Real.exp 1) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hB_small (min_le_right _ _)) (Real.exp_pos 1)
    _ = κ := mul_div_cancel₀ κ (Real.exp_pos 1).ne'

end DirichletPeaking

end AddCircle
