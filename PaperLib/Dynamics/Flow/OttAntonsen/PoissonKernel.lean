module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Circular Poisson Kernel for Ott–Antonsen Reduction

The normalized circular Poisson kernel on $\mathbb{R} / 2\pi\mathbb{Z}$ parametrized by a complex
order-parameter coordinate $a \in \mathbb{C}$,
$$P(a, \theta) = \frac{1}{2\pi} \frac{1 - \|a\|^2}{\|1 - a e^{-i\theta}\|^2},$$
together with its periodicity, positivity, phase-rotation equivariance, Möbius real-part formula,
convergent Fourier series expansion for $\|a\| < 1$, and exact complex Fourier moment identities
over $[0, 2\pi]$.

## Main definitions

- `PaperLib.Dynamics.circularPoissonKernel`, `PaperLib.Dynamics.circularPoissonKernel_def`: the
  normalized circular Poisson kernel on $\mathbb{R}$ parametrized by $a \in \mathbb{C}$.

## Main results

- `PaperLib.Dynamics.circularPoissonKernel_periodic`,
  `PaperLib.Dynamics.circularPoissonKernel_zero`, `PaperLib.Dynamics.circularPoissonKernel_pos`,
  `PaperLib.Dynamics.circularPoissonKernel_ge_of_norm_lt_one`,
  `PaperLib.Dynamics.circularPoissonKernel_le_of_norm_lt_one`,
  `PaperLib.Dynamics.circularPoissonKernel_nonneg`,
  `PaperLib.Dynamics.circularPoissonKernel_eq_zero_of_norm_eq_one`,
  `PaperLib.Dynamics.circularPoissonKernel_add_angle`,
  `PaperLib.Dynamics.continuous_circularPoissonKernel`,
  `PaperLib.Dynamics.circularPoissonKernel_eq_re_mobius_of_ne`,
  `PaperLib.Dynamics.circularPoissonKernel_eq_re_mobius`: basic algebraic, positivity, Harnack,
  continuity, and Möbius real-part properties.
- `PaperLib.Dynamics.circularPoissonKernel_eq_tsum`: absolutely and uniformly convergent Fourier
  series representation on the open unit disk $\|a\| < 1$.
- `PaperLib.Dynamics.integral_circularPoissonKernel`,
  `PaperLib.Dynamics.integral_circularPoissonKernel_mul_cexp_nat`,
  `PaperLib.Dynamics.integral_circularPoissonKernel_mul_cexp`: exact $2\pi$-periodic Fourier
  moments of order $m \in \mathbb{N}$ via dominated convergence.
- `PaperLib.Dynamics.integral_circularPoissonKernel_zero`,
  `PaperLib.Dynamics.integral_circularPoissonKernel_zero_mul_cexp`,
  `PaperLib.Dynamics.circularPoissonKernel_half_eq`,
  `PaperLib.Dynamics.circularPoissonKernel_half_zero`,
  `PaperLib.Dynamics.circularPoissonKernel_half_pi`,
  `PaperLib.Dynamics.circularPoissonKernel_half_bounds`,
  `PaperLib.Dynamics.integral_circularPoissonKernel_half`,
  `PaperLib.Dynamics.integral_circularPoissonKernel_half_mul_cexp_nat`,
  `PaperLib.Dynamics.integral_circularPoissonKernel_half_mul_cexp`,
  `PaperLib.Dynamics.integral_circularPoissonKernel_one_eq_zero`,
  `PaperLib.Dynamics.integral_circularPoissonKernel_one_mul_cexp_nat`: non-vacuity and sharpness
  witnesses for the open unit disk condition $\|a\| < 1$.

## References

- E. Ott and T. M. Antonsen, *Low dimensional behavior of large systems of globally coupled
  oscillators*, Chaos 18 (2008), 037113, doi:10.1063/1.2930766.
- S. A. Marvel, R. E. Mirollo, and S. H. Strogatz, *Identical phase oscillators with global
  sinusoidal coupling evolve by Möbius group action*, Chaos 19 (2009), 043125,
  doi:10.1063/1.3247089.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, ISBN 0-07-100276-6.
- S. H. Strogatz, *Nonlinear Dynamics and Chaos*, 2nd ed., CRC Press, 2018,
  doi:10.1201/9780429492563.
-/

public section

open MeasureTheory

namespace PaperLib.Dynamics

private lemma norm_cexp_neg_I (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg]
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_I_mul (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma one_sub_mul_cexp_ne_zero {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    1 - a * Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := by
  intro h
  have hnorm : ‖a * Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
    rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul, norm_cexp_neg_I, mul_one] at hnorm
  linarith

/-! ### Definition and basic properties -/

/-- The normalized circular Poisson kernel
$(2\pi)^{-1} (1 - \|a\|^2) / \|1 - a e^{-i\theta}\|^2$ on $\mathbb{R}$ parametrized by
$a \in \mathbb{C}$. -/
noncomputable def circularPoissonKernel (a : ℂ) (θ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (1 - ‖a‖ ^ 2) / ‖1 - a * Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2

/-- Definitional unfolding of `PaperLib.Dynamics.circularPoissonKernel`. -/
theorem circularPoissonKernel_def (a : ℂ) (θ : ℝ) :
    circularPoissonKernel a θ =
      (2 * Real.pi)⁻¹ * (1 - ‖a‖ ^ 2) / ‖1 - a * Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 :=
  by rfl

/-- The circular Poisson kernel is $2\pi$-periodic in the phase variable $\theta \in \mathbb{R}$. -/
theorem circularPoissonKernel_periodic (a : ℂ) :
    Function.Periodic (circularPoissonKernel a) (2 * Real.pi) := by
  intro θ
  have hexp : Complex.exp (-Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
    have hsub : -Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (θ : ℂ) - 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsub, Complex.exp_periodic.sub_eq]
  rw [circularPoissonKernel_def, circularPoissonKernel_def, hexp]

/-- At $a = 0$, the circular Poisson kernel reduces to the uniform density $(2\pi)^{-1}$. -/
@[simp]
theorem circularPoissonKernel_zero (θ : ℝ) :
    circularPoissonKernel 0 θ = (2 * Real.pi)⁻¹ := by
  simp [circularPoissonKernel]

/-- For $\|a\| < 1$, the circular Poisson kernel is strictly positive at every phase $\theta$. -/
theorem circularPoissonKernel_pos {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    0 < circularPoissonKernel a θ := by
  rw [circularPoissonKernel_def]
  have hpi : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have hnum : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hden : 0 < ‖1 - a * Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 :=
    sq_pos_iff.mpr (norm_ne_zero_iff.mpr (one_sub_mul_cexp_ne_zero ha θ))
  exact div_pos (mul_pos hpi hnum) hden

/-- Lower Harnack estimate: for $\|a\| < 1$,
$(2\pi)^{-1} (1 - \|a\|)/(1 + \|a\|) \le P_{\mathrm{circ}}(a, \theta)$. -/
theorem circularPoissonKernel_ge_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    (2 * Real.pi)⁻¹ * ((1 - ‖a‖) / (1 + ‖a‖)) ≤ circularPoissonKernel a θ := by
  let z : ℂ := a * Complex.exp (-Complex.I * (θ : ℂ))
  have hz : ‖z‖ = ‖a‖ := by rw [norm_mul, norm_cexp_neg_I, mul_one]
  have hden_le : ‖1 - z‖ ≤ 1 + ‖a‖ := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
      _ = 1 + ‖a‖ := by rw [norm_one, hz]
  have hden_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (one_sub_mul_cexp_ne_zero ha θ)
  have hden_sq_le : ‖1 - z‖ ^ 2 ≤ (1 + ‖a‖) ^ 2 :=
    pow_le_pow_left₀ hden_pos.le hden_le 2
  have h1p : 0 < 1 + ‖a‖ := by linarith [norm_nonneg a]
  have hnum_nonneg : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hdiv : (1 - ‖a‖) / (1 + ‖a‖) ≤ (1 - ‖a‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    have heq : (1 - ‖a‖) / (1 + ‖a‖) = (1 - ‖a‖ ^ 2) / (1 + ‖a‖) ^ 2 := by
      field_simp [h1p.ne']
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hden_pos) hden_sq_le
  rw [circularPoissonKernel_def, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr Real.two_pi_pos.le)

/-- Upper Harnack estimate: for $\|a\| < 1$,
$P_{\mathrm{circ}}(a, \theta) \le (2\pi)^{-1} (1 + \|a\|)/(1 - \|a\|)$. -/
theorem circularPoissonKernel_le_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    circularPoissonKernel a θ ≤ (2 * Real.pi)⁻¹ * ((1 + ‖a‖) / (1 - ‖a‖)) := by
  let z : ℂ := a * Complex.exp (-Complex.I * (θ : ℂ))
  have hz : ‖z‖ = ‖a‖ := by rw [norm_mul, norm_cexp_neg_I, mul_one]
  have h1m : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  have hden_ge : 1 - ‖a‖ ≤ ‖1 - z‖ := by
    calc 1 - ‖a‖ = ‖(1 : ℂ)‖ - ‖z‖ := by rw [norm_one, hz]
      _ ≤ ‖1 - z‖ := norm_sub_norm_le 1 z
  have hden_sq_ge : (1 - ‖a‖) ^ 2 ≤ ‖1 - z‖ ^ 2 :=
    pow_le_pow_left₀ h1m.le hden_ge 2
  have hnum_nonneg : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hdiv : (1 - ‖a‖ ^ 2) / ‖1 - z‖ ^ 2 ≤ (1 + ‖a‖) / (1 - ‖a‖) := by
    have heq : (1 + ‖a‖) / (1 - ‖a‖) = (1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ 2 := by
      field_simp [h1m.ne']
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos h1m) hden_sq_ge
  rw [circularPoissonKernel_def, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr Real.two_pi_pos.le)

/-- For $\|a\| \le 1$, the circular Poisson kernel is nonnegative at every phase $\theta$. -/
theorem circularPoissonKernel_nonneg {a : ℂ} (ha : ‖a‖ ≤ 1) (θ : ℝ) :
    0 ≤ circularPoissonKernel a θ := by
  rw [circularPoissonKernel_def]
  have hnum : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) hnum) (sq_nonneg _)

/-- On the unit circle $\|a\| = 1$, the circular Poisson kernel vanishes identically for every
$\theta \in \mathbb{R}$ (including at the boundary singularity via totalized division). -/
theorem circularPoissonKernel_eq_zero_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) (θ : ℝ) :
    circularPoissonKernel a θ = 0 := by
  simp [circularPoissonKernel_def, ha]

/-- Rotating $a$ by $e^{i\gamma}$ shifts the circular Poisson kernel phase by $-\gamma$. -/
theorem circularPoissonKernel_add_angle (a : ℂ) (γ θ : ℝ) :
    circularPoissonKernel (a * Complex.exp (Complex.I * (γ : ℂ))) θ =
      circularPoissonKernel a (θ - γ) := by
  rw [circularPoissonKernel_def, circularPoissonKernel_def]
  have hnorm : ‖a * Complex.exp (Complex.I * (γ : ℂ))‖ = ‖a‖ := by
    rw [norm_mul, norm_cexp_I_mul, mul_one]
  have hexp :
      (a * Complex.exp (Complex.I * (γ : ℂ))) * Complex.exp (-Complex.I * (θ : ℂ)) =
        a * Complex.exp (-Complex.I * ((θ - γ : ℝ) : ℂ)) := by
    rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [hnorm, hexp]

/-- For $\|a\| < 1$, the circular Poisson kernel is continuous in the phase variable $\theta$. -/
theorem continuous_circularPoissonKernel {a : ℂ} (ha : ‖a‖ < 1) :
    Continuous (circularPoissonKernel a) := by
  rw [funext (circularPoissonKernel_def a)]
  refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_sub_mul_cexp_ne_zero ha θ))

/-- Whenever $a e^{-i\theta} \neq 1$, the circular Poisson kernel equals $(2\pi)^{-1}$ times the
real part of the Möbius transform $(1 + a e^{-i\theta}) / (1 - a e^{-i\theta})$. -/
theorem circularPoissonKernel_eq_re_mobius_of_ne {a : ℂ} {θ : ℝ}
    (h : a * Complex.exp (-Complex.I * (θ : ℂ)) ≠ 1) :
    circularPoissonKernel a θ =
      (2 * Real.pi)⁻¹ *
        ((1 + a * Complex.exp (-Complex.I * (θ : ℂ))) /
          (1 - a * Complex.exp (-Complex.I * (θ : ℂ)))).re := by
  let z : ℂ := a * Complex.exp (-Complex.I * (θ : ℂ))
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr h.symm
  have hden_ne : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr h1z)
  have hmob :
      (1 + z) / (1 - z) =
        ((1 + z) * starRingEnd ℂ (1 - z)) / ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff h1z hden_ne, mul_assoc, mul_comm (starRingEnd ℂ (1 - z)) (1 - z),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre_num : ((1 + z) * starRingEnd ℂ (1 - z)).re = 1 - ‖z‖ ^ 2 := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_add, zero_sub]
    rw [← Complex.normSq_eq_norm_sq z, Complex.normSq_apply]
    ring
  have hre : ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    rw [hmob, Complex.div_ofReal_re, hre_num]
  have hz : ‖z‖ = ‖a‖ := by
    rw [norm_mul, norm_cexp_neg_I, mul_one]
  rw [circularPoissonKernel_def, mul_div_assoc]
  change (2 * Real.pi)⁻¹ * ((1 - ‖a‖ ^ 2) / ‖1 - z‖ ^ 2) =
    (2 * Real.pi)⁻¹ * ((1 + z) / (1 - z)).re
  rw [hre, hz]

/-- For $\|a\| < 1$, the circular Poisson kernel equals $(2\pi)^{-1}$ times the real part of the
Möbius transform $(1 + a e^{-i\theta}) / (1 - a e^{-i\theta})$. -/
theorem circularPoissonKernel_eq_re_mobius {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    circularPoissonKernel a θ =
      (2 * Real.pi)⁻¹ *
        ((1 + a * Complex.exp (-Complex.I * (θ : ℂ))) /
          (1 - a * Complex.exp (-Complex.I * (θ : ℂ)))).re :=
  circularPoissonKernel_eq_re_mobius_of_ne fun heq ↦
    one_sub_mul_cexp_ne_zero ha θ (sub_eq_zero.mpr heq.symm)

/-! ### Fourier series representation -/

/-- For $\|a\| < 1$, the complexified circular Poisson kernel expands as an absolutely convergent
bidirectional geometric Fourier series in $e^{i n \theta}$. -/
theorem circularPoissonKernel_eq_tsum {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    (circularPoissonKernel a θ : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        (1 + (∑' n : ℕ, a ^ (n + 1) * Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))) +
          (∑' n : ℕ, (starRingEnd ℂ a) ^ (n + 1) *
            Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)))) := by
  let z : ℂ := a * Complex.exp (-Complex.I * (θ : ℂ))
  have hz : ‖z‖ < 1 := by
    rwa [show ‖z‖ = ‖a‖ by rw [norm_mul, norm_cexp_neg_I, mul_one]]
  have hconj_z :
      starRingEnd ℂ z = starRingEnd ℂ a * Complex.exp (Complex.I * (θ : ℂ)) := by
    simp only [z, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
  have hpow1 (n : ℕ) :
      a ^ (n + 1) * Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) = z ^ (n + 1) := by
    rw [show z = a * Complex.exp (-Complex.I * (θ : ℂ)) from rfl, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    ring
  have hpow2 (n : ℕ) :
      (starRingEnd ℂ a) ^ (n + 1) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) =
        (starRingEnd ℂ z) ^ (n + 1) := by
    rw [hconj_z, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    ring
  have hsum1 : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (z * (1 - z)⁻¹) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
  have hconj_norm : ‖starRingEnd ℂ z‖ < 1 := by
    simpa [Complex.norm_conj] using hz
  have hsum2 : HasSum (fun n : ℕ ↦ (starRingEnd ℂ z) ^ (n + 1))
      (starRingEnd ℂ z * (1 - starRingEnd ℂ z)⁻¹) := by
    simpa only [pow_succ'] using
      (hasSum_geometric_of_norm_lt_one hconj_norm).mul_left (starRingEnd ℂ z)
  have h1z : 1 - z ≠ 0 := one_sub_mul_cexp_ne_zero ha θ
  have h1cz : 1 - starRingEnd ℂ z ≠ 0 := by
    intro h
    apply h1z
    simpa using congr_arg (starRingEnd ℂ) h
  have halg :
      1 + z * (1 - z)⁻¹ + starRingEnd ℂ z * (1 - starRingEnd ℂ z)⁻¹ =
        (1 - z * starRingEnd ℂ z) / ((1 - z) * (1 - starRingEnd ℂ z)) := by
    field_simp
    ring
  have hnum : 1 - z * starRingEnd ℂ z = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnz : ‖z‖ = ‖a‖ := by rw [norm_mul, norm_cexp_neg_I, mul_one]
    rw [hnz]
    push_cast
    ring
  have hden : (1 - z) * (1 - starRingEnd ℂ z) = ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
    have hconj_sub : 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) := by simp
    rw [hconj_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hpow1, hpow2]
  rw [hsum1.tsum_eq, hsum2.tsum_eq, halg, hnum, hden, circularPoissonKernel_def]
  change (((2 * Real.pi)⁻¹ * (1 - ‖a‖ ^ 2) / ‖1 - z‖ ^ 2 : ℝ) : ℂ) = _
  push_cast
  ring

/-! ### Exact Fourier moment identities -/

private lemma integral_cexp_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [Complex.real_smul]
  · have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have hexp2pi :
        Complex.exp (Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      have harg : Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hk, hexp2pi]

private lemma summable_norm_pow_succ {b : ℂ} (hb : ‖b‖ < 1) :
    Summable (fun n : ℕ ↦ ‖b‖ ^ (n + 1)) := by
  simpa only [pow_succ'] using
    (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left ‖b‖

private lemma norm_pow_succ_mul_cexp {b : ℂ} (k : ℤ) (n : ℕ) (θ : ℝ) :
    ‖b ^ (n + 1) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ = ‖b‖ ^ (n + 1) := by
  rw [norm_mul, norm_pow]
  have hexp : Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma continuous_tsum_pow_succ_mul_cexp {b : ℂ} (hb : ‖b‖ < 1) (k : ℕ → ℤ) :
    Continuous (fun θ : ℝ ↦
      ∑' n : ℕ, b ^ (n + 1) * Complex.exp (Complex.I * (k n : ℂ) * (θ : ℂ))) := by
  refine continuous_tsum (fun n ↦ by fun_prop) (summable_norm_pow_succ hb) fun n θ ↦ ?_
  exact (norm_pow_succ_mul_cexp (k n) n θ).le

private lemma integral_tsum_pow_succ_mul_cexp {b : ℂ} (hb : ‖b‖ < 1) (k : ℕ → ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑' n : ℕ, b ^ (n + 1) * Complex.exp (Complex.I * (k n : ℂ) * (θ : ℂ))) =
        ∑' n : ℕ, b ^ (n + 1) * (if k n = 0 then (2 * Real.pi : ℂ) else 0) := by
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    b ^ (n + 1) * Complex.exp (Complex.I * (k n : ℂ) * (θ : ℂ))
  have hsum_bound := summable_norm_pow_succ hb
  have hsum_int :
      HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' n : ℕ, F n θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ ‖b‖ ^ (n + 1)) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
    · exact (by fun_prop : Continuous (F n)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      exact (norm_pow_succ_mul_cexp (k n) n θ).le
    · exact Filter.Eventually.of_forall fun _ _ ↦ hsum_bound
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      exact (hsum_bound.of_norm_bounded (fun n ↦ (norm_pow_succ_mul_cexp (k n) n θ).le)).hasSum
  rw [← hsum_int.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp [F]
  rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul (k n)]

/-- For $\|a\| < 1$ and $m \in \mathbb{N}$, the $m$-th Fourier moment of the circular Poisson
kernel over $[0, 2\pi]$ equals $a^m$. -/
theorem integral_circularPoissonKernel_mul_cexp_nat {a : ℂ} (ha : ‖a‖ < 1) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (circularPoissonKernel a θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) = a ^ m := by
  let k₁ : ℕ → ℤ := fun n ↦ (m : ℤ) - (n + 1 : ℤ)
  let k₂ : ℕ → ℤ := fun n ↦ (m : ℤ) + (n + 1 : ℤ)
  let f₀ : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
  let f₁ : ℝ → ℂ := fun θ ↦
    ∑' n : ℕ, a ^ (n + 1) * Complex.exp (Complex.I * (k₁ n : ℂ) * (θ : ℂ))
  let f₂ : ℝ → ℂ := fun θ ↦
    ∑' n : ℕ, (starRingEnd ℂ a) ^ (n + 1) * Complex.exp (Complex.I * (k₂ n : ℂ) * (θ : ℂ))
  have ha' : ‖starRingEnd ℂ a‖ < 1 := by simpa [Complex.norm_conj] using ha
  have hfun :
      (fun θ : ℝ ↦
        (circularPoissonKernel a θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
        fun θ : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * (f₀ θ + f₁ θ + f₂ θ) := by
    funext θ
    rw [circularPoissonKernel_eq_tsum ha θ, mul_assoc]
    congr 1
    rw [add_mul, add_mul, one_mul, ← tsum_mul_right, ← tsum_mul_right]
    congr 1
    · congr 1
      refine tsum_congr fun n ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [k₁]
      push_cast
      ring
    · refine tsum_congr fun n ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [k₂]
      push_cast
      ring
  have hf₀_int : IntervalIntegrable f₀ volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous f₀).intervalIntegrable 0 (2 * Real.pi)
  have hf₁_int : IntervalIntegrable f₁ volume 0 (2 * Real.pi) :=
    (continuous_tsum_pow_succ_mul_cexp ha k₁).intervalIntegrable 0 (2 * Real.pi)
  have hf₂_int : IntervalIntegrable f₂ volume 0 (2 * Real.pi) :=
    (continuous_tsum_pow_succ_mul_cexp ha' k₂).intervalIntegrable 0 (2 * Real.pi)
  have hI₀ :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f₀ θ =
        if m = 0 then (2 * Real.pi : ℂ) else 0 := by
    simpa [f₀, Int.natCast_eq_zero] using integral_cexp_int_mul (m : ℤ)
  have hI₁ :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f₁ θ =
        if m = 0 then 0 else a ^ m * (2 * Real.pi : ℂ) := by
    rw [integral_tsum_pow_succ_mul_cexp ha k₁]
    cases m with
    | zero =>
      simp only [↓reduceIte]
      have hzero : ∀ n : ℕ, k₁ n ≠ 0 := fun n ↦ by
        dsimp [k₁]
        omega
      simp [hzero]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [tsum_eq_single r]
      · have hr : k₁ r = 0 := by
          dsimp [k₁]
          omega
        simp [hr]
      · intro n hn
        have hne : k₁ n ≠ 0 := by
          dsimp [k₁]
          omega
        simp [hne]
  have hI₂ : ∫ θ in (0 : ℝ)..(2 * Real.pi), f₂ θ = 0 := by
    rw [integral_tsum_pow_succ_mul_cexp ha' k₂]
    have hpos : ∀ n : ℕ, k₂ n ≠ 0 := fun n ↦ by
      dsimp [k₂]
      omega
    simp [hpos]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf₀_int.add hf₁_int) hf₂_int,
    intervalIntegral.integral_add hf₀_int hf₁_int, hI₀, hI₁, hI₂]
  cases m with
  | zero =>
    simp only [↓reduceIte, add_zero]
    field_simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, add_zero]
    field_simp

/-- For $\|a\| < 1$, the circular Poisson kernel integrates to $1$ over $[0, 2\pi]$. -/
theorem integral_circularPoissonKernel {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), circularPoissonKernel a θ = 1 := by
  have hm := integral_circularPoissonKernel_mul_cexp_nat ha 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, pow_zero] at hm
  rw [intervalIntegral.integral_ofReal] at hm
  exact Complex.ofReal_injective hm

/-- For $\|a\| < 1$, the first Fourier moment $\int_0^{2\pi} P(a,\theta) e^{i\theta}\,d\theta$
equals $a$. -/
theorem integral_circularPoissonKernel_mul_cexp {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (circularPoissonKernel a θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = a := by
  simpa using integral_circularPoissonKernel_mul_cexp_nat ha 1

/-! ### Non-vacuity and sharpness witnesses -/

/-- Origin witness ($a = 0$): the uniform density $(2\pi)^{-1}$ integrates to $1$ over
$[0, 2\pi]$. -/
theorem integral_circularPoissonKernel_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), circularPoissonKernel (0 : ℂ) θ = 1 :=
  integral_circularPoissonKernel (a := (0 : ℂ)) (by norm_num)

/-- Origin witness ($a = 0$): all strictly positive Fourier moments ($m \ge 1$) vanish. -/
theorem integral_circularPoissonKernel_zero_mul_cexp {m : ℕ} (hm : 0 < m) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (circularPoissonKernel (0 : ℂ) θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        0 := by
  have h := integral_circularPoissonKernel_mul_cexp_nat (a := (0 : ℂ)) (by norm_num) m
  simpa [zero_pow hm.ne'] using h

/-- Interior non-uniform witness ($a = 1/2$): closed-form formula
$P_{\mathrm{circ}}(1/2, \theta) = \frac{3}{2\pi (5 - 4\cos\theta)}$. -/
theorem circularPoissonKernel_half_eq (θ : ℝ) :
    circularPoissonKernel (1 / 2 : ℂ) θ = 3 / (2 * Real.pi * (5 - 4 * Real.cos θ)) := by
  let z : ℂ := (1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hre : (1 - z).re = 1 - (1 / 2 : ℝ) * Real.cos θ := by
    simp [z, Complex.exp_re, Complex.exp_im, Real.cos_neg]
  have him : (1 - z).im = (1 / 2 : ℝ) * Real.sin θ := by
    simp [z, Complex.exp_re, Complex.exp_im, Real.sin_neg]
  have hden : ‖1 - z‖ ^ 2 = (5 - 4 * Real.cos θ) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    linear_combination (1 / 4 : ℝ) * Real.cos_sq_add_sin_sq θ
  have hden_pos : 0 < 5 - 4 * Real.cos θ := by linarith [Real.cos_le_one θ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [circularPoissonKernel_def, hnorm_half]
  change (2 * Real.pi)⁻¹ * (1 - (1 / 2 : ℝ) ^ 2) / ‖1 - z‖ ^ 2 =
    3 / (2 * Real.pi * (5 - 4 * Real.cos θ))
  rw [hden]
  field_simp [hpi, hden_pos.ne']
  ring

/-- Extremal maximum value at $a = 1/2, \theta = 0$: $P_{\mathrm{circ}}(1/2, 0) = 3/(2\pi)$. -/
theorem circularPoissonKernel_half_zero :
    circularPoissonKernel (1 / 2 : ℂ) 0 = 3 / (2 * Real.pi) := by
  rw [circularPoissonKernel_half_eq, Real.cos_zero]
  ring

/-- Extremal minimum value at $a = 1/2, \theta = \pi$:
$P_{\mathrm{circ}}(1/2, \pi) = 1/(6\pi)$. -/
theorem circularPoissonKernel_half_pi :
    circularPoissonKernel (1 / 2 : ℂ) Real.pi = 1 / (6 * Real.pi) := by
  rw [circularPoissonKernel_half_eq, Real.cos_pi]
  ring

/-- Two-sided uniform bounds for the interior witness $a = 1/2$:
$1/(6\pi) \le P_{\mathrm{circ}}(1/2, \theta) \le 3/(2\pi)$. -/
theorem circularPoissonKernel_half_bounds (θ : ℝ) :
    1 / (6 * Real.pi) ≤ circularPoissonKernel (1 / 2 : ℂ) θ ∧
      circularPoissonKernel (1 / 2 : ℂ) θ ≤ 3 / (2 * Real.pi) := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hha : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hge := circularPoissonKernel_ge_of_norm_lt_one hha θ
  have hle := circularPoissonKernel_le_of_norm_lt_one hha θ
  rw [hnorm] at hge hle
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hge
    ring
  · refine le_trans hle (le_of_eq ?_)
    ring

/-- Interior non-uniform witness ($a = 1/2$): probability normalization over $[0, 2\pi]$. -/
theorem integral_circularPoissonKernel_half :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), circularPoissonKernel (1 / 2 : ℂ) θ = 1 :=
  integral_circularPoissonKernel (a := (1 / 2 : ℂ)) (by norm_num)

/-- Interior non-uniform witness ($a = 1/2$): all Fourier moments satisfy
$\int_0^{2\pi} P_{\mathrm{circ}}(1/2, \theta) e^{i m \theta}\,d\theta = 2^{-m}$. -/
theorem integral_circularPoissonKernel_half_mul_cexp_nat (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (circularPoissonKernel (1 / 2 : ℂ) θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        (1 / 2 : ℂ) ^ m :=
  integral_circularPoissonKernel_mul_cexp_nat (a := (1 / 2 : ℂ)) (by norm_num) m

/-- Non-vacuity witness: for $a = 1/2$, the first Fourier moment over $[0, 2\pi]$ equals $1/2$. -/
theorem integral_circularPoissonKernel_half_mul_cexp :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (circularPoissonKernel (1 / 2 : ℂ) θ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
        (1 / 2 : ℂ) := by
  simpa using integral_circularPoissonKernel_half_mul_cexp_nat 1

/-- Sharpness witness for the unit-disk hypothesis $\|a\| < 1$: at $a = 1$ ($\|a\| = 1$), the
circular Poisson kernel vanishes almost everywhere (and everywhere under totalized division),
so its integral over $[0, 2\pi]$ is $0$ rather than $1$. -/
theorem integral_circularPoissonKernel_one_eq_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), circularPoissonKernel (1 : ℂ) θ = 0 := by
  have hzero : circularPoissonKernel (1 : ℂ) = fun _ ↦ 0 :=
    funext (circularPoissonKernel_eq_zero_of_norm_eq_one (a := (1 : ℂ)) (by norm_num))
  rw [hzero, intervalIntegral.integral_zero]

/-- Sharpness witness for the unit-disk hypothesis $\|a\| < 1$: at $a = 1$, all $m$-th Fourier
moments over $[0, 2\pi]$ vanish ($0 \neq 1^m$). -/
theorem integral_circularPoissonKernel_one_mul_cexp_nat (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (circularPoissonKernel (1 : ℂ) θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        0 := by
  have hzero :
      (fun θ : ℝ ↦ (circularPoissonKernel (1 : ℂ) θ : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) = fun _ ↦ 0 := by
    ext θ
    rw [circularPoissonKernel_eq_zero_of_norm_eq_one (a := (1 : ℂ)) (by norm_num),
      Complex.ofReal_zero, zero_mul]
  rw [hzero, intervalIntegral.integral_zero]

end PaperLib.Dynamics
