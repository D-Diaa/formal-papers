module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.MeanInequalities

/-!
# Oseen Scaling Exponents, Anisotropic Dispersion Bounds, and Resonance Lattice Amplification

This module establishes the algebraic, harmonic-analytic, and resonance-lattice foundations
underlying whole-space and exterior rotating Oseen resolvent theory:

1. **Oseen scaling exponents and cubic amplification polynomial**: $P(\theta) = (1 + \theta)^3$
   (`TauCeti.PDE.oseenThetaPoly`) and the three-dimensional anisotropic Oseen exponents
   $s_1(q) = 4q / (4 - q)$ (`TauCeti.PDE.oseenGradExponent`) and $s_2(q) = 2q / (2 - q)$
   (`TauCeti.PDE.oseenFctExponent`) with reciprocal-gap identities $\frac{1}{q} - \frac{1}{s_1(q)}
   = \frac{1}{4}$ and $\frac{1}{q} - \frac{1}{s_2(q)} = \frac{1}{2}$.
2. **Anisotropic Oseen coordinate-product and space-time dispersion bounds**: $n$-dimensional
   weighted AM--GM bounds (`TauCeti.PDE.prod_abs_rpow_oseenGrad_le_denom`,
   `TauCeti.PDE.prod_abs_rpow_oseenFct_le_denom`), the three-dimensional space-time Oseen
   dispersion symbol $N(\eta, \xi) = \|\xi\|^2 + i(s + \omega\eta - \lambda\xi_0)$
   (`TauCeti.PDE.spaceTimeOseenDispersion`), and pointwise bounds for the four Oseen Fourier
   multiplier symbols (`TauCeti.PDE.oseenMultiplierM0`, `TauCeti.PDE.oseenMultiplierM1`,
   `TauCeti.PDE.oseenMultiplierM2`, `TauCeti.PDE.oseenMultiplierHess`).
3. **Angular-frequency lattice distances and resolvent amplification**: $\omega\mathbb{Z}$
   (`TauCeti.PDE.latticeMultipleSet`), full and punctured lattice distances
   (`TauCeti.PDE.latticeDist`, `TauCeti.PDE.puncturedLatticeDist`), floor-bracket evaluation,
   integer shift periodicity, the cubic amplification factor
   $\mathcal{A}(\lambda, \omega, s) = P(\lambda^2 / \mathrm{dist}(s, \omega\mathbb{Z} \setminus
   \{s\}))$ (`TauCeti.PDE.oseenResolventAmplification`), and the sharp resonance counterexample
   `TauCeti.PDE.not_exists_uniform_theta_puncturedLatticeDist`.

## Main declarations

* `TauCeti.PDE.oseenThetaPoly`, `TauCeti.PDE.oseenGradExponent`, `TauCeti.PDE.oseenFctExponent`:
  cubic Oseen amplification polynomial and anisotropic three-dimensional Oseen exponents.
* `TauCeti.PDE.rpow_oseenGrad_mul_le_add`, `TauCeti.PDE.rpow_oseenFct_mul_le_add`,
  `TauCeti.PDE.prod_abs_rpow_oseenGrad_le_denom`, `TauCeti.PDE.prod_abs_rpow_oseenFct_le_denom`:
  $n$-dimensional anisotropic Oseen Lizorkin coordinate-product bounds.
* `TauCeti.PDE.spaceTimeOseenDispersion`, `TauCeti.PDE.oseenMultiplierM0`,
  `TauCeti.PDE.oseenMultiplierM1`, `TauCeti.PDE.oseenMultiplierM2`,
  `TauCeti.PDE.oseenMultiplierHess`: continuous space-time Oseen dispersion and multiplier symbols
  with `TauCeti.PDE.norm_spaceTimeOseenDispersion_sq`,
  `TauCeti.PDE.norm_spaceTimeOseenDispersion_pos_of_ne_zero`,
  `TauCeti.PDE.abs_add_div_norm_spaceTimeOseenDispersion_le`,
  `TauCeti.PDE.sum_numerators_div_norm_spaceTimeOseenDispersion_le`,
  `TauCeti.PDE.norm_oseenMultiplierM0_le`, `TauCeti.PDE.norm_oseenMultiplierM1_le`,
  `TauCeti.PDE.norm_oseenMultiplierM2_le`, and `TauCeti.PDE.norm_oseenMultiplierHess_le`.
* `TauCeti.PDE.latticeMultipleSet`, `TauCeti.PDE.latticeDist`, `TauCeti.PDE.puncturedLatticeDist`,
  `TauCeti.PDE.oseenResolventAmplification`,
  `TauCeti.PDE.not_exists_uniform_theta_puncturedLatticeDist`: resonance lattice distance theory,
  shift invariance, amplification bounds, and non-existence of a uniform spectral gap parameter.
-/

public section

noncomputable section

namespace TauCeti.PDE

/-! ### Oseen scaling exponents and cubic amplification polynomial -/

section OseenScalingExponents

/-- Cubic Oseen amplification polynomial $P(\theta) = (1 + \theta)^3$. -/
def oseenThetaPoly (θ : ℝ) : ℝ := (1 + θ) ^ 3

/-- Definitional unfolding of `oseenThetaPoly`. -/
theorem oseenThetaPoly_def (θ : ℝ) : oseenThetaPoly θ = (1 + θ) ^ 3 := by rfl

/-- At $\theta = 0$, the cubic Oseen amplification polynomial equals $1$. -/
@[simp, grind =]
theorem oseenThetaPoly_zero : oseenThetaPoly 0 = 1 := by simp [oseenThetaPoly]

/-- For every $\theta \ge 0$, $P(\theta) = (1 + \theta)^3 \ge 1$. -/
theorem oseenThetaPoly_ge_one {θ : ℝ} (hθ : 0 ≤ θ) : 1 ≤ oseenThetaPoly θ := by
  rw [oseenThetaPoly_def]; nlinarith [sq_nonneg θ]

/-- For every $\theta \ge 0$, $P(\theta) = (1 + \theta)^3 > 0$. -/
theorem oseenThetaPoly_pos {θ : ℝ} (hθ : 0 ≤ θ) : 0 < oseenThetaPoly θ :=
  zero_lt_one.trans_le (oseenThetaPoly_ge_one hθ)

/-- The cubic polynomial $P(\theta) = (1 + \theta)^3$ is monotone increasing on $\mathbb{R}$. -/
theorem oseenThetaPoly_mono {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) :
    oseenThetaPoly θ₁ ≤ oseenThetaPoly θ₂ := by
  rw [oseenThetaPoly_def, oseenThetaPoly_def]
  have hdiff : (1 + θ₂) ^ 3 - (1 + θ₁) ^ 3 =
      (θ₂ - θ₁) * ((1 + θ₁ + (1 + θ₂) / 2) ^ 2 + 3 / 4 * (1 + θ₂) ^ 2) := by ring
  linarith [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (1 + θ₁ + (1 + θ₂) / 2) ^ 2 + 3 / 4 * (1 + θ₂) ^ 2 by positivity)]

/-- Linear lower bound $1 + \theta \le P(\theta)$ for $\theta \ge 0$. -/
theorem one_add_le_oseenThetaPoly {θ : ℝ} (hθ : 0 ≤ θ) : 1 + θ ≤ oseenThetaPoly θ := by
  rw [oseenThetaPoly_def]; nlinarith [sq_nonneg θ]

/-- Linear lower bound $1 + 2\theta \le P(\theta)$ for $\theta \ge 0$. -/
theorem one_add_two_mul_le_oseenThetaPoly {θ : ℝ} (hθ : 0 ≤ θ) :
    1 + 2 * θ ≤ oseenThetaPoly θ := by
  rw [oseenThetaPoly_def]; nlinarith [sq_nonneg θ]

/-- Three-dimensional anisotropic Oseen gradient exponent $s_1(q) = \frac{4q}{4 - q}$. -/
def oseenGradExponent (q : ℝ) : ℝ := 4 * q / (4 - q)

/-- Definitional unfolding of `oseenGradExponent`. -/
theorem oseenGradExponent_def (q : ℝ) : oseenGradExponent q = 4 * q / (4 - q) := by rfl

/-- At $q = 0$, `oseenGradExponent` evaluates to $0$. -/
@[simp, grind =]
theorem oseenGradExponent_zero : oseenGradExponent 0 = 0 := by simp [oseenGradExponent]

/-- For $0 < q < 4$, the Oseen gradient exponent $4q / (4 - q)$ is strictly positive. -/
theorem oseenGradExponent_pos {q : ℝ} (hq0 : 0 < q) (hq4 : q < 4) :
    0 < oseenGradExponent q :=
  div_pos (by linarith) (by linarith)

/-- For $0 < q < 4$, the Oseen gradient exponent satisfies $q < \frac{4q}{4 - q}$. -/
theorem oseenGradExponent_gt_of_lt_four {q : ℝ} (hq0 : 0 < q) (hq4 : q < 4) :
    q < oseenGradExponent q := by
  rw [oseenGradExponent_def, lt_div_iff₀ (by linarith)]; nlinarith

/-- For $1 < q < 4$, the Oseen gradient exponent satisfies $1 < \frac{4q}{4 - q}$. -/
theorem one_lt_oseenGradExponent {q : ℝ} (hq1 : 1 < q) (hq4 : q < 4) :
    1 < oseenGradExponent q :=
  hq1.trans (oseenGradExponent_gt_of_lt_four (zero_lt_one.trans hq1) hq4)

/-- Exact reciprocal-gap identity $\frac{1}{q} - \frac{1}{s_1(q)} = \frac{1}{4}$ for
$q \ne 0, 4$. -/
theorem one_div_sub_one_div_oseenGradExponent {q : ℝ} (hq0 : q ≠ 0) (hq4 : q ≠ 4) :
    1 / q - 1 / oseenGradExponent q = 1 / 4 := by
  rw [oseenGradExponent_def]
  have h4q : 4 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq4)
  field_simp [hq0, h4q]; ring

/-- Three-dimensional anisotropic Oseen velocity exponent $s_2(q) = \frac{2q}{2 - q}$. -/
def oseenFctExponent (q : ℝ) : ℝ := 2 * q / (2 - q)

/-- Definitional unfolding of `oseenFctExponent`. -/
theorem oseenFctExponent_def (q : ℝ) : oseenFctExponent q = 2 * q / (2 - q) := by rfl

/-- At $q = 0$, `oseenFctExponent` evaluates to $0$. -/
@[simp, grind =]
theorem oseenFctExponent_zero : oseenFctExponent 0 = 0 := by simp [oseenFctExponent]

/-- For $0 < q < 2$, the Oseen function exponent $2q / (2 - q)$ is strictly positive. -/
theorem oseenFctExponent_pos {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    0 < oseenFctExponent q :=
  div_pos (by linarith) (by linarith)

/-- For $0 < q < 2$, the Oseen function exponent satisfies $q < \frac{2q}{2 - q}$. -/
theorem oseenFctExponent_gt_of_lt_two {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    q < oseenFctExponent q := by
  rw [oseenFctExponent_def, lt_div_iff₀ (by linarith)]; nlinarith

/-- For $1 < q < 2$, the Oseen function exponent satisfies $1 < \frac{2q}{2 - q}$. -/
theorem one_lt_oseenFctExponent {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    1 < oseenFctExponent q :=
  hq1.trans (oseenFctExponent_gt_of_lt_two (zero_lt_one.trans hq1) hq2)

/-- Exact reciprocal-gap identity $\frac{1}{q} - \frac{1}{s_2(q)} = \frac{1}{2}$ for
$q \ne 0, 2$. -/
theorem one_div_sub_one_div_oseenFctExponent {q : ℝ} (hq0 : q ≠ 0) (hq2 : q ≠ 2) :
    1 / q - 1 / oseenFctExponent q = 1 / 2 := by
  rw [oseenFctExponent_def]
  have h2q : 2 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq2)
  field_simp [hq0, h2q]; ring

end OseenScalingExponents

/-! ### Anisotropic Oseen coordinate-product bounds and space-time dispersion -/

section AnisotropicOseenDispersion

private lemma abs_coord_le_norm {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |ξ i| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i

/-- Weighted AM--GM bound for the $n$-dimensional anisotropic Oseen gradient symbol weight:
$a^{n/(n+1)} b^{1/(n+1)} \le a + b$ for all $a, b \ge 0$. -/
theorem rpow_oseenGrad_mul_le_add (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((n : ℝ) / ((n : ℝ) + 1)) * b ^ (1 / ((n : ℝ) + 1)) ≤ a + b := by
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : (n : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 1 := by field_simp [hden.ne']
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity) ha hb hsum
  exact hgm.trans (add_le_add
    (mul_le_of_le_one_left ha ((div_le_one hden).mpr (by linarith)))
    (mul_le_of_le_one_left hb ((div_le_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))))

/-- Weighted AM--GM bound for the $n$-dimensional anisotropic Oseen function symbol weight:
$a^{(n-1)/(n+1)} b^{2/(n+1)} \le a + b$ for $n \ge 1$ and $a, b \ge 0$. -/
theorem rpow_oseenFct_mul_le_add {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) * b ^ (2 / ((n : ℝ) + 1)) ≤ a + b := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hsum : ((n : ℝ) - 1) / ((n : ℝ) + 1) + 2 / ((n : ℝ) + 1) = 1 := by
    field_simp [hden.ne']; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (by linarith) hden.le)
    (by positivity) ha hb hsum
  exact hgm.trans (add_le_add
    (mul_le_of_le_one_left ha ((div_le_one hden).mpr (by linarith)))
    (mul_le_of_le_one_left hb ((div_le_one hden).mpr (by linarith))))

/-- Coordinate-product bound for the $n$-dimensional Oseen gradient Lizorkin weight:
$\bigl(\prod_{i=0}^{n-1} |\xi_i|^{1/(n+1)}\bigr) |\xi_j| \le \|\xi\|^2 + |\xi_0|$ ($n \ge 1$). -/
theorem prod_abs_rpow_oseenGrad_le_denom {n : ℕ} [NeZero n] (j : Fin n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∏ i : Fin n, |ξ i| ^ (1 / ((n : ℝ) + 1))) * |ξ j| ≤ ‖ξ‖ ^ 2 + |ξ 0| := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have hsplit := (Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ |ξ i| ^ (1 / ((n : ℝ) + 1)))
    (Finset.mem_univ (0 : Fin n))).symm
  have herase : ∏ i ∈ Finset.univ.erase (0 : Fin n), |ξ i| ^ (1 / ((n : ℝ) + 1)) ≤
      ∏ _i ∈ Finset.univ.erase (0 : Fin n), ‖ξ‖ ^ (1 / ((n : ℝ) + 1)) := by
    gcongr with i; exact abs_coord_le_norm ξ i
  have hprod : (∏ _i ∈ Finset.univ.erase (0 : Fin n), ‖ξ‖ ^ (1 / ((n : ℝ) + 1))) * ‖ξ‖ =
      (‖ξ‖ ^ 2) ^ ((n : ℝ) / ((n : ℝ) + 1)) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
    · rw [← h0, mul_zero, show (0 : ℝ) ^ 2 = 0 by ring, Real.zero_rpow (by positivity)]
    · calc ‖ξ‖ ^ (1 / ((n : ℝ) + 1) * ((n - 1 : ℕ) : ℝ)) * ‖ξ‖
          = ‖ξ‖ ^ (1 / ((n : ℝ) + 1) * ((n - 1 : ℕ) : ℝ)) * ‖ξ‖ ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (‖ξ‖ ^ 2) ^ ((n : ℝ) / ((n : ℝ) + 1)) := by
            rw [← Real.rpow_add hpos, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ),
              Nat.cast_sub hn1, Nat.cast_one]
            congr 1; field_simp; ring
  have hstep : (∏ i : Fin n, |ξ i| ^ (1 / ((n : ℝ) + 1))) * |ξ j| ≤
      (‖ξ‖ ^ 2) ^ ((n : ℝ) / ((n : ℝ) + 1)) * |ξ 0| ^ (1 / ((n : ℝ) + 1)) := by
    rw [hsplit, mul_assoc]
    calc |ξ 0| ^ (1 / ((n : ℝ) + 1)) *
          ((∏ i ∈ Finset.univ.erase 0, |ξ i| ^ (1 / ((n : ℝ) + 1))) * |ξ j|)
        ≤ |ξ 0| ^ (1 / ((n : ℝ) + 1)) *
            ((∏ _i ∈ Finset.univ.erase (0 : Fin n), ‖ξ‖ ^ (1 / ((n : ℝ) + 1))) * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul herase (abs_coord_le_norm ξ j) (abs_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg (abs_nonneg _) _)
      _ = (‖ξ‖ ^ 2) ^ ((n : ℝ) / ((n : ℝ) + 1)) * |ξ 0| ^ (1 / ((n : ℝ) + 1)) := by
          rw [hprod, mul_comm]
  exact hstep.trans (rpow_oseenGrad_mul_le_add n (sq_nonneg ‖ξ‖) (abs_nonneg (ξ 0)))

/-- Coordinate-product bound for the $n$-dimensional Oseen function Lizorkin weight:
$\prod_{i=0}^{n-1} |\xi_i|^{2/(n+1)} \le \|\xi\|^2 + |\xi_0|$ ($n \ge 1$). -/
theorem prod_abs_rpow_oseenFct_le_denom {n : ℕ} [NeZero n] (ξ : EuclideanSpace ℝ (Fin n)) :
    (∏ i : Fin n, |ξ i| ^ (2 / ((n : ℝ) + 1))) ≤ ‖ξ‖ ^ 2 + |ξ 0| := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have hsplit := (Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ |ξ i| ^ (2 / ((n : ℝ) + 1)))
    (Finset.mem_univ (0 : Fin n))).symm
  have herase : ∏ i ∈ Finset.univ.erase (0 : Fin n), |ξ i| ^ (2 / ((n : ℝ) + 1)) ≤
      ∏ _i ∈ Finset.univ.erase (0 : Fin n), ‖ξ‖ ^ (2 / ((n : ℝ) + 1)) := by
    gcongr with i; exact abs_coord_le_norm ξ i
  have hprod : ∏ _i ∈ Finset.univ.erase (0 : Fin n), ‖ξ‖ ^ (2 / ((n : ℝ) + 1)) =
      (‖ξ‖ ^ 2) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ), ← Real.rpow_natCast ‖ξ‖ 2,
      ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_sub hn1, Nat.cast_one]
    congr 1; ring
  have hstep : ∏ i : Fin n, |ξ i| ^ (2 / ((n : ℝ) + 1)) ≤
      (‖ξ‖ ^ 2) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) * |ξ 0| ^ (2 / ((n : ℝ) + 1)) := by
    rw [hsplit, mul_comm]
    exact mul_le_mul_of_nonneg_right (herase.trans_eq hprod) (Real.rpow_nonneg (abs_nonneg _) _)
  exact hstep.trans (rpow_oseenFct_mul_le_add hn1 (sq_nonneg ‖ξ‖) (abs_nonneg (ξ 0)))

/-- Continuous space-time Oseen dispersion symbol
$N(\eta, \xi) = \|\xi\|^2 + i(s + \omega \eta - \lambda \xi_0)$ on
$\mathbb{R} \times \mathbb{R}^3$. -/
def spaceTimeOseenDispersion (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.ofReal (‖ξ‖ ^ 2) + Complex.I * Complex.ofReal (s + om * η - lam * ξ 0)

/-- Definitional unfolding of `spaceTimeOseenDispersion`. -/
theorem spaceTimeOseenDispersion_def (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    spaceTimeOseenDispersion s om lam η ξ =
      Complex.ofReal (‖ξ‖ ^ 2) + Complex.I * Complex.ofReal (s + om * η - lam * ξ 0) := by rfl

/-- Real part of `spaceTimeOseenDispersion`: $\mathrm{Re}\,N(\eta, \xi) = \|\xi\|^2$. -/
@[simp, grind =]
theorem re_spaceTimeOseenDispersion (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (spaceTimeOseenDispersion s om lam η ξ).re = ‖ξ‖ ^ 2 := by
  simp [spaceTimeOseenDispersion, sq]

/-- Imaginary part of `spaceTimeOseenDispersion`:
$\mathrm{Im}\,N(\eta, \xi) = s + \omega \eta - \lambda \xi_0$. -/
@[simp, grind =]
theorem im_spaceTimeOseenDispersion (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (spaceTimeOseenDispersion s om lam η ξ).im = s + om * η - lam * ξ 0 := by
  simp [spaceTimeOseenDispersion, sq]

/-- Squared modulus $\|N(\eta, \xi)\|^2 = \|\xi\|^4 + (s + \omega\eta - \lambda\xi_0)^2$. -/
theorem norm_spaceTimeOseenDispersion_sq (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖spaceTimeOseenDispersion s om lam η ξ‖ ^ 2 =
      ‖ξ‖ ^ 4 + (s + om * η - lam * ξ 0) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_spaceTimeOseenDispersion,
    im_spaceTimeOseenDispersion]
  ring

/-- Zero-set characterization: $N(\eta, \xi) = 0 \iff \xi = 0 \land s + \omega\eta = 0$. -/
theorem spaceTimeOseenDispersion_eq_zero_iff (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    spaceTimeOseenDispersion s om lam η ξ = 0 ↔ ξ = 0 ∧ s + om * η = 0 := by
  rw [Complex.ext_iff, re_spaceTimeOseenDispersion, im_spaceTimeOseenDispersion,
    Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨hre, him⟩
    have hξ : ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
    subst hξ; simp only [PiLp.zero_apply, mul_zero, sub_zero] at him; exact ⟨rfl, him⟩
  · rintro ⟨rfl, hadd⟩; simp [hadd]

/-- Real-part lower bound $\|N(\eta, \xi)\| \ge \|\xi\|^2$. -/
theorem norm_spaceTimeOseenDispersion_ge_norm_sq (s om lam η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖ξ‖ ^ 2 ≤ ‖spaceTimeOseenDispersion s om lam η ξ‖ := by
  calc ‖ξ‖ ^ 2 = |(spaceTimeOseenDispersion s om lam η ξ).re| := by
        rw [re_spaceTimeOseenDispersion, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ‖spaceTimeOseenDispersion s om lam η ξ‖ := Complex.abs_re_le_norm _

/-- Imaginary-part lower bound $\|N(\eta, \xi)\| \ge |s + \omega \eta - \lambda \xi_0|$. -/
theorem norm_spaceTimeOseenDispersion_ge_abs_im (s om lam η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    |s + om * η - lam * ξ 0| ≤ ‖spaceTimeOseenDispersion s om lam η ξ‖ := by
  simpa using Complex.abs_im_le_norm (spaceTimeOseenDispersion s om lam η ξ)

/-- For $\xi \ne 0$, the dispersion modulus $\|N(\eta, \xi)\|$ is strictly positive. -/
theorem norm_spaceTimeOseenDispersion_pos_of_ne_zero (s om lam η : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    0 < ‖spaceTimeOseenDispersion s om lam η ξ‖ :=
  lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hξ))
    (norm_spaceTimeOseenDispersion_ge_norm_sq s om lam η ξ)

/-- For $s + \omega\eta \ne 0$, the dispersion modulus $\|N(\eta, \xi)\|$ is strictly positive. -/
theorem norm_spaceTimeOseenDispersion_pos_of_add_ne_zero {s om lam η : ℝ}
    (h : s + om * η ≠ 0) (ξ : EuclideanSpace ℝ (Fin 3)) :
    0 < ‖spaceTimeOseenDispersion s om lam η ξ‖ :=
  norm_pos_iff.mpr fun h0 ↦ h ((spaceTimeOseenDispersion_eq_zero_iff s om lam η ξ).mp h0).2

/-- Away from the dispersion zero ($|s + \omega \eta| \ge |s| / 2$ with $s \ne 0$ and
$\lambda > 0$), $\frac{|s + \omega \eta|}{\|N(\eta, \xi)\|} \le 8 (1 + \lambda^2 / |s|)$. -/
theorem abs_add_div_norm_spaceTimeOseenDispersion_le {s om lam η : ℝ} (hs : s ≠ 0)
    (hlam : 0 < lam) (hgap : |s| / 2 ≤ |s + om * η|) (ξ : EuclideanSpace ℝ (Fin 3)) :
    |s + om * η| / ‖spaceTimeOseenDispersion s om lam η ξ‖ ≤ 8 * (1 + lam ^ 2 / |s|) := by
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hgap_pos : 0 < |s + om * η| := lt_of_lt_of_le (by positivity) hgap
  by_cases hcase : 2 * lam * |ξ 0| ≤ |s + om * η|
  · have htri := abs_sub_abs_le_abs_sub (s + om * η) (lam * ξ 0)
    rw [abs_mul, abs_of_pos hlam] at htri
    have hN : |s + om * η| / 2 ≤ ‖spaceTimeOseenDispersion s om lam η ξ‖ :=
      (by linarith : |s + om * η| / 2 ≤ |s + om * η - lam * ξ 0|).trans
        (norm_spaceTimeOseenDispersion_ge_abs_im s om lam η ξ)
    have hN_pos : 0 < ‖spaceTimeOseenDispersion s om lam η ξ‖ := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ hN_pos]
    have h28 : (2 : ℝ) ≤ 8 * (1 + lam ^ 2 / |s|) := by
      have : 0 ≤ lam ^ 2 / |s| := by positivity
      linarith
    exact (by linarith : |s + om * η| ≤ 2 * ‖spaceTimeOseenDispersion s om lam η ξ‖).trans
      (mul_le_mul_of_nonneg_right h28 hN_pos.le)
  · push Not at hcase
    have hle : |s + om * η| ≤ 2 * lam * ‖ξ‖ :=
      hcase.le.trans (mul_le_mul_of_nonneg_left (abs_coord_le_norm ξ 0) (by positivity))
    have hsq2 : |s| / 2 * |s + om * η| ≤ 4 * lam ^ 2 * ‖ξ‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hgap hgap_pos.le
      nlinarith [abs_nonneg (s + om * η), norm_nonneg ξ]
    have hN : |s| / (8 * lam ^ 2) * |s + om * η| ≤ ‖spaceTimeOseenDispersion s om lam η ξ‖ :=
      ((div_mul_eq_mul_div ..).trans_le ((div_le_iff₀ (by positivity)).mpr (by linarith))).trans
        (norm_spaceTimeOseenDispersion_ge_norm_sq s om lam η ξ)
    have hN_pos : 0 < ‖spaceTimeOseenDispersion s om lam η ξ‖ := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul_of_nonneg_left hN (show (0 : ℝ) ≤ 8 * lam ^ 2 / |s| by positivity)
    have hcancel : 8 * lam ^ 2 / |s| * (|s| / (8 * lam ^ 2) * |s + om * η|) = |s + om * η| := by
      field_simp [hs_pos.ne', hlam.ne']
    rw [hcancel] at hmul
    have hinv : |s + om * η| ≤ 8 * (lam ^ 2 / |s|) * ‖spaceTimeOseenDispersion s om lam η ξ‖ :=
      hmul.trans_eq (by ring)
    exact hinv.trans (mul_le_mul_of_nonneg_right (by linarith) hN_pos.le)

/-- Combined bound on all four space-time Oseen multiplier numerators away from the dispersion zero
($|s + \omega \eta| \ge |s| / 2$, $s \ne 0$, $\lambda > 0$):
$\frac{|s| + |\omega \eta| + \lambda |\xi_0| + \|\xi\|^2}{\|N(\eta, \xi)\|} \le
50 \, P(\lambda^2 / |s|)$. -/
theorem sum_numerators_div_norm_spaceTimeOseenDispersion_le {s om lam η : ℝ} (hs : s ≠ 0)
    (hlam : 0 < lam) (hgap : |s| / 2 ≤ |s + om * η|) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (|s| + |om * η| + lam * |ξ 0| + ‖ξ‖ ^ 2) / ‖spaceTimeOseenDispersion s om lam η ξ‖ ≤
      50 * oseenThetaPoly (lam ^ 2 / |s|) := by
  set N := ‖spaceTimeOseenDispersion s om lam η ξ‖
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hN_pos : 0 < N := norm_spaceTimeOseenDispersion_pos_of_add_ne_zero
    (abs_pos.mp (lt_of_lt_of_le (by positivity) hgap)) ξ
  have hmain := abs_add_div_norm_spaceTimeOseenDispersion_le hs hlam hgap ξ
  have hom_le : |om * η| ≤ 3 * |s + om * η| := by
    have : |om * η| ≤ |s + om * η| + |s| := by simpa using abs_add_le (s + om * η) (-s)
    linarith
  have hlam_xi_le : lam * |ξ 0| ≤ |s + om * η| + N := by
    have htri : |lam * ξ 0| ≤ |s + om * η| + |s + om * η - lam * ξ 0| := by
      simpa using abs_sub (s + om * η) (s + om * η - lam * ξ 0)
    rw [abs_mul, abs_of_pos hlam] at htri
    exact htri.trans (add_le_add_right (norm_spaceTimeOseenDispersion_ge_abs_im s om lam η ξ) _)
  have hsum_le : |s| + |om * η| + lam * |ξ 0| + ‖ξ‖ ^ 2 ≤ 6 * |s + om * η| + 2 * N := by
    linarith [norm_spaceTimeOseenDispersion_ge_norm_sq s om lam η ξ]
  have hq : 0 ≤ lam ^ 2 / |s| := div_nonneg (sq_nonneg lam) hs_pos.le
  calc (|s| + |om * η| + lam * |ξ 0| + ‖ξ‖ ^ 2) / N
      ≤ (6 * |s + om * η| + 2 * N) / N := div_le_div_of_nonneg_right hsum_le hN_pos.le
    _ = 6 * (|s + om * η| / N) + 2 := by field_simp [hN_pos.ne']
    _ ≤ 50 * (1 + lam ^ 2 / |s|) := by linarith
    _ ≤ 50 * oseenThetaPoly (lam ^ 2 / |s|) := by linarith [one_add_le_oseenThetaPoly hq]

/-- Shifted-frequency space-time Oseen multiplier $m_0(\eta, \xi) = \frac{i s}{N(\eta, \xi)}$. -/
def oseenMultiplierM0 (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (Complex.I * Complex.ofReal s) / spaceTimeOseenDispersion s om lam η ξ

/-- Definitional unfolding of `oseenMultiplierM0`. -/
theorem oseenMultiplierM0_def (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    oseenMultiplierM0 s om lam η ξ =
      (Complex.I * Complex.ofReal s) / spaceTimeOseenDispersion s om lam η ξ := by rfl

/-- At $s = 0$, the multiplier symbol `oseenMultiplierM0` vanishes. -/
@[simp]
theorem oseenMultiplierM0_zero_freq (om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    oseenMultiplierM0 0 om lam η ξ = 0 := by simp [oseenMultiplierM0]

/-- Pointwise bound $\|m_0(\eta, \xi)\| \le 16 (1 + \lambda^2 / |s|)$ away from the dispersion
zero ($s \ne 0$, $\lambda > 0$, $|s + \omega\eta| \ge |s| / 2$). -/
theorem norm_oseenMultiplierM0_le {s om lam η : ℝ} (hs : s ≠ 0) (hlam : 0 < lam)
    (hgap : |s| / 2 ≤ |s + om * η|) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖oseenMultiplierM0 s om lam η ξ‖ ≤ 16 * (1 + lam ^ 2 / |s|) := by
  rw [oseenMultiplierM0_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hmain := abs_add_div_norm_spaceTimeOseenDispersion_le hs hlam hgap ξ
  have hle : |s| / ‖spaceTimeOseenDispersion s om lam η ξ‖ ≤
      2 * (|s + om * η| / ‖spaceTimeOseenDispersion s om lam η ξ‖) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

/-- Time-derivative space-time Oseen multiplier
$m_1(\eta, \xi) = \frac{i \omega \eta}{N(\eta, \xi)}$. -/
def oseenMultiplierM1 (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (Complex.I * Complex.ofReal (om * η)) / spaceTimeOseenDispersion s om lam η ξ

/-- Definitional unfolding of `oseenMultiplierM1`. -/
theorem oseenMultiplierM1_def (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    oseenMultiplierM1 s om lam η ξ =
      (Complex.I * Complex.ofReal (om * η)) / spaceTimeOseenDispersion s om lam η ξ := by rfl

/-- At $\eta = 0$, the multiplier symbol `oseenMultiplierM1` vanishes. -/
@[simp]
theorem oseenMultiplierM1_zero_time (s om lam : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    oseenMultiplierM1 s om lam 0 ξ = 0 := by simp [oseenMultiplierM1]

/-- At $\omega = 0$, the multiplier symbol `oseenMultiplierM1` vanishes. -/
@[simp]
theorem oseenMultiplierM1_zero_omega (s lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    oseenMultiplierM1 s 0 lam η ξ = 0 := by simp [oseenMultiplierM1]

/-- Pointwise bound $\|m_1(\eta, \xi)\| \le 24 (1 + \lambda^2 / |s|)$ away from the dispersion
zero ($s \ne 0$, $\lambda > 0$, $|s + \omega\eta| \ge |s| / 2$). -/
theorem norm_oseenMultiplierM1_le {s om lam η : ℝ} (hs : s ≠ 0) (hlam : 0 < lam)
    (hgap : |s| / 2 ≤ |s + om * η|) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖oseenMultiplierM1 s om lam η ξ‖ ≤ 24 * (1 + lam ^ 2 / |s|) := by
  rw [oseenMultiplierM1_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hmain := abs_add_div_norm_spaceTimeOseenDispersion_le hs hlam hgap ξ
  have hom_le : |om * η| ≤ 3 * |s + om * η| := by
    have : |om * η| ≤ |s + om * η| + |s| := by simpa using abs_add_le (s + om * η) (-s)
    linarith
  have hle : |om * η| / ‖spaceTimeOseenDispersion s om lam η ξ‖ ≤
      3 * (|s + om * η| / ‖spaceTimeOseenDispersion s om lam η ξ‖) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hom_le (norm_nonneg _)
  linarith

/-- Convective-drift space-time Oseen multiplier
$m_2(\eta, \xi) = -\frac{i \lambda \xi_0}{N(\eta, \xi)}$. -/
def oseenMultiplierM2 (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -(Complex.I * Complex.ofReal (lam * ξ 0)) / spaceTimeOseenDispersion s om lam η ξ

/-- Definitional unfolding of `oseenMultiplierM2`. -/
theorem oseenMultiplierM2_def (s om lam η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    oseenMultiplierM2 s om lam η ξ =
      -(Complex.I * Complex.ofReal (lam * ξ 0)) / spaceTimeOseenDispersion s om lam η ξ := by rfl

/-- At $\lambda = 0$, the multiplier symbol `oseenMultiplierM2` vanishes. -/
@[simp]
theorem oseenMultiplierM2_zero_lam (s om η : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    oseenMultiplierM2 s om 0 η ξ = 0 := by simp [oseenMultiplierM2]

/-- Pointwise bound $\|m_2(\eta, \xi)\| \le 9 (1 + \lambda^2 / |s|)$ away from the dispersion
zero ($s \ne 0$, $\lambda > 0$, $|s + \omega\eta| \ge |s| / 2$). -/
theorem norm_oseenMultiplierM2_le {s om lam η : ℝ} (hs : s ≠ 0) (hlam : 0 < lam)
    (hgap : |s| / 2 ≤ |s + om * η|) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖oseenMultiplierM2 s om lam η ξ‖ ≤ 9 * (1 + lam ^ 2 / |s|) := by
  rw [oseenMultiplierM2_def, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  set N := ‖spaceTimeOseenDispersion s om lam η ξ‖
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hN_pos : 0 < N := norm_spaceTimeOseenDispersion_pos_of_add_ne_zero
    (abs_pos.mp (lt_of_lt_of_le (by positivity) hgap)) ξ
  have hmain := abs_add_div_norm_spaceTimeOseenDispersion_le hs hlam hgap ξ
  have htri : |lam * ξ 0| ≤ |s + om * η| + N := by
    have h1 : |lam * ξ 0| ≤ |s + om * η| + |s + om * η - lam * ξ 0| := by
      simpa using abs_sub (s + om * η) (s + om * η - lam * ξ 0)
    exact h1.trans (add_le_add_right (norm_spaceTimeOseenDispersion_ge_abs_im s om lam η ξ) _)
  have hq : 0 ≤ lam ^ 2 / |s| := div_nonneg (sq_nonneg lam) hs_pos.le
  calc |lam * ξ 0| / N
      ≤ (|s + om * η| + N) / N := div_le_div_of_nonneg_right htri hN_pos.le
    _ = |s + om * η| / N + 1 := by field_simp [hN_pos.ne']
    _ ≤ 9 * (1 + lam ^ 2 / |s|) := by linarith

/-- Spatial Hessian space-time Oseen multiplier
$m_{j,\ell}(\eta, \xi) = -\frac{\xi_j \xi_\ell}{N(\eta, \xi)}$ for $j, \ell \in \mathrm{Fin}\,3$. -/
def oseenMultiplierHess (s om lam η : ℝ) (j l : Fin 3)
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -Complex.ofReal (ξ j * ξ l) / spaceTimeOseenDispersion s om lam η ξ

/-- Definitional unfolding of `oseenMultiplierHess`. -/
theorem oseenMultiplierHess_def (s om lam η : ℝ) (j l : Fin 3)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    oseenMultiplierHess s om lam η j l ξ =
      -Complex.ofReal (ξ j * ξ l) / spaceTimeOseenDispersion s om lam η ξ := by rfl

/-- At $\xi = 0$, the Hessian multiplier symbol `oseenMultiplierHess` vanishes. -/
@[simp]
theorem oseenMultiplierHess_zero_right (s om lam η : ℝ) (j l : Fin 3) :
    oseenMultiplierHess s om lam η j l 0 = 0 := by simp [oseenMultiplierHess]

/-- Unconditional unit pointwise bound $\|m_{j,\ell}(\eta, \xi)\| \le 1$. -/
theorem norm_oseenMultiplierHess_le (s om lam η : ℝ) (j l : Fin 3)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖oseenMultiplierHess s om lam η j l ξ‖ ≤ 1 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [oseenMultiplierHess_def, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      div_le_one (norm_spaceTimeOseenDispersion_pos_of_ne_zero s om lam η hξ)]
    calc |ξ j| * |ξ l| ≤ ‖ξ‖ * ‖ξ‖ :=
          mul_le_mul (abs_coord_le_norm ξ j) (abs_coord_le_norm ξ l) (abs_nonneg _) (norm_nonneg _)
      _ = ‖ξ‖ ^ 2 := (sq ‖ξ‖).symm
      _ ≤ ‖spaceTimeOseenDispersion s om lam η ξ‖ :=
          norm_spaceTimeOseenDispersion_ge_norm_sq s om lam η ξ

end AnisotropicOseenDispersion

/-! ### Frequency-lattice distance and resolvent amplification -/

section LatticeDistanceAndAmplification

/-- Discrete angular-frequency lattice $\omega\mathbb{Z} = \{\omega k \mid k \in \mathbb{Z}\}$. -/
def latticeMultipleSet (ω : ℝ) : Set ℝ := Set.range fun k : ℤ ↦ ω * (k : ℝ)

/-- Membership characterization for $\omega\mathbb{Z}$. -/
@[simp, grind =]
theorem mem_latticeMultipleSet_iff {ω s : ℝ} :
    s ∈ latticeMultipleSet ω ↔ ∃ k : ℤ, ω * (k : ℝ) = s := by rfl

/-- Zero belongs to $\omega\mathbb{Z}$ for every $\omega \in \mathbb{R}$. -/
theorem zero_mem_latticeMultipleSet (ω : ℝ) : 0 ∈ latticeMultipleSet ω := ⟨0, by simp⟩

/-- Positive witness: $\omega \in \omega\mathbb{Z}$. -/
theorem self_mem_latticeMultipleSet (ω : ℝ) : ω ∈ latticeMultipleSet ω := ⟨1, by simp⟩

/-- Negative witness: $\omega / 2 \notin \omega\mathbb{Z}$ for $\omega > 0$. -/
theorem half_notMem_latticeMultipleSet {ω : ℝ} (hω : 0 < ω) :
    ω / 2 ∉ latticeMultipleSet ω := by
  rintro ⟨k, hk⟩
  have h2 : (2 : ℝ) * (k : ℝ) = 1 := by
    rcases mul_eq_zero.mp (show ω * ((2 : ℝ) * (k : ℝ) - 1) = 0 by linarith) with h | h <;>
      linarith
  rcases (by omega : k ≤ 0 ∨ 1 ≤ k) with hle | hge
  · linarith [Int.cast_nonpos (R := ℝ).mpr hle]
  · linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hge]

/-- The resonance lattice $\omega\mathbb{Z}$ is nonempty for every $\omega \in \mathbb{R}$. -/
theorem latticeMultipleSet_nonempty (ω : ℝ) : (latticeMultipleSet ω).Nonempty :=
  ⟨0, zero_mem_latticeMultipleSet ω⟩

/-- Translation of $\omega\mathbb{Z}$ by $\omega \ell$ ($\ell \in \mathbb{Z}$) preserves
$\omega\mathbb{Z}$. -/
theorem latticeMultipleSet_shift_int (ω : ℝ) (ℓ : ℤ) :
    (fun y ↦ y - ω * (ℓ : ℝ)) '' latticeMultipleSet ω = latticeMultipleSet ω := by
  ext z
  simp only [Set.mem_image, latticeMultipleSet, Set.mem_range]
  exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k - ℓ, by push_cast; linarith⟩,
    fun ⟨m, hm⟩ ↦ ⟨ω * ((m + ℓ : ℤ) : ℝ), ⟨m + ℓ, rfl⟩, by push_cast; linarith⟩⟩

/-- Euclidean lattice distance $\mathrm{dist}(s, \omega\mathbb{Z}) =
\inf_{k \in \mathbb{Z}} |s - \omega k|$. -/
def latticeDist (ω s : ℝ) : ℝ := Metric.infDist s (latticeMultipleSet ω)

/-- Definitional unfolding of `latticeDist`. -/
theorem latticeDist_def (ω s : ℝ) :
    latticeDist ω s = Metric.infDist s (latticeMultipleSet ω) := by rfl

/-- Distance from any real frequency $s$ to $\omega\mathbb{Z}$ is nonnegative. -/
@[simp]
theorem latticeDist_nonneg (ω s : ℝ) : 0 ≤ latticeDist ω s := Metric.infDist_nonneg

/-- Zero has distance $0$ to $\omega\mathbb{Z}$. -/
@[simp]
theorem latticeDist_zero_right (ω : ℝ) : latticeDist ω 0 = 0 :=
  Metric.infDist_zero_of_mem (zero_mem_latticeMultipleSet ω)

/-- Every generator $\omega$ has distance $0$ to $\omega\mathbb{Z}$. -/
@[simp]
theorem latticeDist_self (ω : ℝ) : latticeDist ω ω = 0 :=
  Metric.infDist_zero_of_mem (self_mem_latticeMultipleSet ω)

/-- Pointwise upper bound $\mathrm{dist}(s, \omega\mathbb{Z}) \le |s - \omega k|$. -/
theorem latticeDist_le_abs_sub (ω s : ℝ) (k : ℤ) : latticeDist ω s ≤ |s - ω * (k : ℝ)| := by
  simpa [latticeDist_def, Real.dist_eq] using
    Metric.infDist_le_dist_of_mem (⟨k, rfl⟩ : ω * (k : ℝ) ∈ latticeMultipleSet ω) (x := s)

/-- Exact floor-bracket formula for $\omega > 0$:
$\mathrm{dist}(s, \omega\mathbb{Z}) = \min(s - \omega \lfloor s/\omega \rfloor,
\omega(\lfloor s/\omega \rfloor + 1) - s)$. -/
theorem latticeDist_eq_min_floor {ω : ℝ} (hω : 0 < ω) (s : ℝ) :
    latticeDist ω s = min (s - ω * (⌊s / ω⌋ : ℝ)) (ω * ((⌊s / ω⌋ : ℝ) + 1) - s) := by
  set k₀ : ℤ := ⌊s / ω⌋
  have hk₀_le : ω * (k₀ : ℝ) ≤ s := (le_div_iff₀' hω).mp (Int.floor_le (s / ω))
  have hs_lt : s < ω * ((k₀ : ℝ) + 1) := (div_lt_iff₀' hω).mp (Int.lt_floor_add_one (s / ω))
  apply le_antisymm
  · refine le_min ?_ ?_
    · have hd := latticeDist_le_abs_sub ω s k₀
      rwa [abs_of_nonneg (sub_nonneg.mpr hk₀_le)] at hd
    · have hd := latticeDist_le_abs_sub ω s (k₀ + 1)
      rwa [Int.cast_add, Int.cast_one, ← abs_neg, neg_sub,
        abs_of_nonneg (sub_nonneg.mpr hs_lt.le)] at hd
  · refine (Metric.le_infDist (latticeMultipleSet_nonempty ω)).mpr ?_
    rintro _ ⟨k, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt k k₀ with hle | hgt
    · have hmul := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).mpr hle) hω.le
      rw [abs_of_nonneg (sub_nonneg.mpr (hmul.trans hk₀_le))]
      exact (min_le_left _ _).trans (by linarith)
    · have hmul : ω * ((k₀ : ℝ) + 1) ≤ ω * (k : ℝ) := by
        exact_mod_cast mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).mpr hgt) hω.le
      rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr (hs_lt.le.trans hmul))]
      exact (min_le_right _ _).trans (by linarith)

/-- Every $s \in \mathbb{R}$ attains its distance to $\omega\mathbb{Z}$ ($\omega > 0$) at some
$k \in \mathbb{Z}$. -/
theorem exists_int_abs_sub_eq_latticeDist {ω : ℝ} (hω : 0 < ω) (s : ℝ) :
    ∃ k : ℤ, |s - ω * (k : ℝ)| = latticeDist ω s := by
  rw [latticeDist_eq_min_floor hω s]
  set k₀ : ℤ := ⌊s / ω⌋
  have hk₀_le : ω * (k₀ : ℝ) ≤ s := (le_div_iff₀' hω).mp (Int.floor_le (s / ω))
  have hs_lt : s < ω * ((k₀ : ℝ) + 1) := (div_lt_iff₀' hω).mp (Int.lt_floor_add_one (s / ω))
  rcases le_total (s - ω * (k₀ : ℝ)) (ω * ((k₀ : ℝ) + 1) - s) with h | h
  · exact ⟨k₀, by rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr hk₀_le)]⟩
  · exact ⟨k₀ + 1, by
      rw [min_eq_right h, Int.cast_add, Int.cast_one, ← abs_neg, neg_sub,
        abs_of_nonneg (sub_nonneg.mpr hs_lt.le)]⟩

/-- Half-period upper bound $\mathrm{dist}(s, \omega\mathbb{Z}) \le \omega / 2$ ($\omega > 0$). -/
theorem latticeDist_le_half {ω : ℝ} (hω : 0 < ω) (s : ℝ) : latticeDist ω s ≤ ω / 2 := by
  rw [latticeDist_eq_min_floor hω s]
  rcases le_total (s - ω * (⌊s / ω⌋ : ℝ)) (ω * ((⌊s / ω⌋ : ℝ) + 1) - s) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Strict positivity $\mathrm{dist}(s, \omega\mathbb{Z}) > 0$ for $\omega > 0$ and
$s \notin \omega\mathbb{Z}$. -/
theorem latticeDist_pos_of_notMem {ω s : ℝ} (hω : 0 < ω) (hs : s ∉ latticeMultipleSet ω) :
    0 < latticeDist ω s := by
  rw [latticeDist_eq_min_floor hω s]
  have hk₀_le : ω * (⌊s / ω⌋ : ℝ) ≤ s := (le_div_iff₀' hω).mp (Int.floor_le (s / ω))
  have hs_lt : s < ω * ((⌊s / ω⌋ : ℝ) + 1) := (div_lt_iff₀' hω).mp (Int.lt_floor_add_one (s / ω))
  exact lt_min (sub_pos.mpr (lt_of_le_of_ne hk₀_le fun h ↦ hs ⟨⌊s / ω⌋, h⟩)) (sub_pos.mpr hs_lt)

/-- For $\omega > 0$, $\mathrm{dist}(s, \omega\mathbb{Z}) = 0 \iff s \in \omega\mathbb{Z}$. -/
theorem latticeDist_eq_zero_iff_mem {ω s : ℝ} (hω : 0 < ω) :
    latticeDist ω s = 0 ↔ s ∈ latticeMultipleSet ω :=
  ⟨fun h0 ↦ by_contra fun hnot ↦ (latticeDist_pos_of_notMem hω hnot).ne' h0,
    fun hm ↦ Metric.infDist_zero_of_mem hm⟩

/-- For $\omega > 0$, $\mathrm{dist}(s, \omega\mathbb{Z}) > 0 \iff s \notin \omega\mathbb{Z}$. -/
theorem latticeDist_pos_iff_notMem {ω s : ℝ} (hω : 0 < ω) :
    0 < latticeDist ω s ↔ s ∉ latticeMultipleSet ω := by
  rw [← latticeDist_eq_zero_iff_mem hω]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (latticeDist_nonneg ω s) (Ne.symm hne)⟩

/-- Integer shift invariance $\mathrm{dist}(s - \omega\ell, \omega\mathbb{Z}) =
\mathrm{dist}(s, \omega\mathbb{Z})$. -/
@[simp]
theorem latticeDist_sub_mul_int (ω s : ℝ) (ℓ : ℤ) :
    latticeDist ω (s - ω * (ℓ : ℝ)) = latticeDist ω s := by
  have hiso : Isometry (fun y : ℝ ↦ y - ω * (ℓ : ℝ)) :=
    Isometry.of_dist_eq fun a b ↦ by simp [Real.dist_eq]
  conv_lhs => rw [latticeDist_def, ← latticeMultipleSet_shift_int ω ℓ]
  rw [Metric.infDist_image hiso, ← latticeDist_def]

/-- Additive integer periodicity $\mathrm{dist}(s + \omega\ell, \omega\mathbb{Z}) =
\mathrm{dist}(s, \omega\mathbb{Z})$. -/
@[simp]
theorem latticeDist_add_mul_int (ω s : ℝ) (ℓ : ℤ) :
    latticeDist ω (s + ω * (ℓ : ℝ)) = latticeDist ω s := by
  rw [show s + ω * (ℓ : ℝ) = s - ω * ((-ℓ : ℤ) : ℝ) by push_cast; ring, latticeDist_sub_mul_int]

/-- Reduction of $s \in \mathbb{R}$ modulo $\omega\mathbb{Z}$ ($\omega > 0$) to a representative
satisfying $|s - \omega\ell| = \mathrm{dist}(s, \omega\mathbb{Z}) \le \omega / 2$. -/
theorem exists_int_shift_abs_eq_latticeDist {ω : ℝ} (hω : 0 < ω) (s : ℝ) :
    ∃ ℓ : ℤ, |s - ω * (ℓ : ℝ)| = latticeDist ω s ∧ |s - ω * (ℓ : ℝ)| ≤ ω / 2 := by
  obtain ⟨ℓ, hℓ⟩ := exists_int_abs_sub_eq_latticeDist hω s
  exact ⟨ℓ, hℓ, hℓ.trans_le (latticeDist_le_half hω s)⟩

/-- Punctured lattice distance $\mathrm{dist}(s, \omega\mathbb{Z} \setminus \{s\}) =
\inf_{k \in \mathbb{Z},\, s \ne \omega k} |s - \omega k|$. -/
def puncturedLatticeDist (ω s : ℝ) : ℝ := Metric.infDist s (latticeMultipleSet ω \ {s})

/-- Definitional unfolding of `puncturedLatticeDist`. -/
theorem puncturedLatticeDist_def (ω s : ℝ) :
    puncturedLatticeDist ω s = Metric.infDist s (latticeMultipleSet ω \ {s}) := by rfl

/-- The punctured lattice distance is always nonnegative. -/
@[simp]
theorem puncturedLatticeDist_nonneg (ω s : ℝ) : 0 ≤ puncturedLatticeDist ω s :=
  Metric.infDist_nonneg

/-- On $\omega\mathbb{Z}$ ($\omega > 0$),
$\mathrm{dist}(s, \omega\mathbb{Z} \setminus \{s\}) = \omega$. -/
theorem puncturedLatticeDist_of_mem {ω s : ℝ} (hω : 0 < ω) (hs : s ∈ latticeMultipleSet ω) :
    puncturedLatticeDist ω s = ω := by
  rcases hs with ⟨m, rfl⟩
  have hmem1 : ω * ((m + 1 : ℤ) : ℝ) ∈ latticeMultipleSet ω \ {ω * (m : ℝ)} :=
    ⟨⟨m + 1, rfl⟩, by simp only [Set.mem_singleton_iff, Int.cast_add, Int.cast_one]; linarith⟩
  apply le_antisymm
  · have hd := Metric.infDist_le_dist_of_mem hmem1 (x := ω * (m : ℝ))
    rw [Real.dist_eq, Int.cast_add, Int.cast_one,
      show ω * (m : ℝ) - ω * ((m : ℝ) + 1) = -ω by ring, abs_neg, abs_of_pos hω] at hd
    exact hd
  · refine (Metric.le_infDist ⟨_, hmem1⟩).mpr ?_
    rintro _ ⟨⟨k, rfl⟩, hne⟩
    have hkm : m ≠ k := fun h ↦ hne (by simp [h])
    have habs1 : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkm)
    rw [Real.dist_eq, show ω * (m : ℝ) - ω * (k : ℝ) = ω * ((m : ℝ) - (k : ℝ)) by ring,
      abs_mul, abs_of_pos hω]
    nlinarith

/-- At $s = 0$ ($\omega > 0$), $\mathrm{dist}(0, \omega\mathbb{Z} \setminus \{0\}) = \omega$. -/
theorem puncturedLatticeDist_zero_right {ω : ℝ} (hω : 0 < ω) :
    puncturedLatticeDist ω 0 = ω :=
  puncturedLatticeDist_of_mem hω (zero_mem_latticeMultipleSet ω)

/-- Away from $\omega\mathbb{Z}$, $\mathrm{dist}(s, \omega\mathbb{Z} \setminus \{s\}) =
\mathrm{dist}(s, \omega\mathbb{Z})$. -/
theorem puncturedLatticeDist_of_notMem {ω s : ℝ} (hs : s ∉ latticeMultipleSet ω) :
    puncturedLatticeDist ω s = latticeDist ω s := by
  rw [puncturedLatticeDist_def, latticeDist_def, Set.sdiff_singleton_eq_self hs]

/-- For $\omega > 0$, $\mathrm{dist}(s, \omega\mathbb{Z} \setminus \{s\}) > 0$ for all
$s \in \mathbb{R}$. -/
theorem puncturedLatticeDist_pos {ω : ℝ} (hω : 0 < ω) (s : ℝ) :
    0 < puncturedLatticeDist ω s := by
  by_cases hs : s ∈ latticeMultipleSet ω
  · rw [puncturedLatticeDist_of_mem hω hs]; exact hω
  · rw [puncturedLatticeDist_of_notMem hs]; exact latticeDist_pos_of_notMem hω hs

/-- For $\omega > 0$, $\mathrm{dist}(s, \omega\mathbb{Z} \setminus \{s\}) \le \omega$ for all
$s \in \mathbb{R}$. -/
theorem puncturedLatticeDist_le_self {ω : ℝ} (hω : 0 < ω) (s : ℝ) :
    puncturedLatticeDist ω s ≤ ω := by
  by_cases hs : s ∈ latticeMultipleSet ω
  · rw [puncturedLatticeDist_of_mem hω hs]
  · rw [puncturedLatticeDist_of_notMem hs]; exact (latticeDist_le_half hω s).trans (by linarith)

/-- Integer shift invariance of `puncturedLatticeDist`. -/
@[simp]
theorem puncturedLatticeDist_sub_mul_int (ω s : ℝ) (ℓ : ℤ) :
    puncturedLatticeDist ω (s - ω * (ℓ : ℝ)) = puncturedLatticeDist ω s := by
  have hiso : Isometry (fun y : ℝ ↦ y - ω * (ℓ : ℝ)) :=
    Isometry.of_dist_eq fun a b ↦ by simp [Real.dist_eq]
  have himg : (fun y : ℝ ↦ y - ω * (ℓ : ℝ)) '' (latticeMultipleSet ω \ {s}) =
      latticeMultipleSet ω \ {s - ω * (ℓ : ℝ)} := by
    rw [Set.image_sdiff hiso.injective, latticeMultipleSet_shift_int ω ℓ, Set.image_singleton]
  conv_lhs => rw [puncturedLatticeDist_def, ← himg]
  rw [Metric.infDist_image hiso, ← puncturedLatticeDist_def]

/-- Additive integer periodicity of `puncturedLatticeDist`. -/
@[simp]
theorem puncturedLatticeDist_add_mul_int (ω s : ℝ) (ℓ : ℤ) :
    puncturedLatticeDist ω (s + ω * (ℓ : ℝ)) = puncturedLatticeDist ω s := by
  rw [show s + ω * (ℓ : ℝ) = s - ω * ((-ℓ : ℤ) : ℝ) by push_cast; ring,
    puncturedLatticeDist_sub_mul_int]

/-- Equivalence between $\lambda^2 \le \theta \, \mathrm{dist}(s, \omega\mathbb{Z} \setminus \{s\})$
and the pointwise gap bound $\lambda^2 \le \theta |s - \omega k|$ for all $k \in \mathbb{Z}$ with
$s \ne \omega k$. -/
theorem le_mul_puncturedLatticeDist_iff {lam ω s θ : ℝ} (hω : 0 < ω) (hθ : 0 < θ) :
    lam ^ 2 ≤ θ * puncturedLatticeDist ω s ↔
      ∀ k : ℤ, s ≠ ω * (k : ℝ) → lam ^ 2 ≤ θ * |s - ω * (k : ℝ)| := by
  have hne : (latticeMultipleSet ω \ {s}).Nonempty := by
    by_cases hs : s = 0
    · exact ⟨ω * (1 : ℤ), ⟨1, rfl⟩, by
        simp only [Set.mem_singleton_iff, Int.cast_one, hs]; linarith⟩
    · exact ⟨ω * (0 : ℤ), ⟨0, rfl⟩, by simpa using Ne.symm hs⟩
  rw [puncturedLatticeDist_def, ← div_le_iff₀' hθ, Metric.le_infDist hne]
  refine ⟨fun h k hsk ↦ ?_, fun h y ⟨⟨k, hk⟩, hne'⟩ ↦ ?_⟩
  · have hd := h (⟨⟨k, rfl⟩, Ne.symm hsk⟩ : ω * (k : ℝ) ∈ latticeMultipleSet ω \ {s})
    rwa [Real.dist_eq, div_le_iff₀' hθ] at hd
  · subst hk; rw [Real.dist_eq, div_le_iff₀' hθ]; exact h k (Ne.symm hne')

/-- Sharp resonance counterexample: for $\lambda > 0$ and $\omega > 0$, no single $\theta > 0$
satisfies $\lambda^2 \le \theta \, \mathrm{dist}(s, \omega\mathbb{Z} \setminus \{s\})$ for all
$s \in \mathbb{R}$. -/
theorem not_exists_uniform_theta_puncturedLatticeDist {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω) :
    ¬ ∃ θ : ℝ, 0 < θ ∧ ∀ s : ℝ, lam ^ 2 ≤ θ * puncturedLatticeDist ω s := by
  rintro ⟨θ, hθ, hall⟩
  set s₀ : ℝ := min (ω / 2) (lam ^ 2 / (2 * θ))
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hspec := (le_mul_puncturedLatticeDist_iff hω hθ).mp (hall s₀) 0 (by simpa using hs₀_pos.ne')
  simp only [Int.cast_zero, mul_zero, sub_zero, abs_of_pos hs₀_pos] at hspec
  have hs₀_le : θ * s₀ ≤ lam ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ.le).trans_eq (by field_simp)
  linarith [sq_pos_of_pos hlam]

/-- Whole-space Oseen resolvent amplification factor
$\mathcal{A}(\lambda, \omega, s) = P(\lambda^2 / \mathrm{dist}(s, \omega\mathbb{Z} \setminus
\{s\}))$. -/
def oseenResolventAmplification (lam ω s : ℝ) : ℝ :=
  oseenThetaPoly (lam ^ 2 / puncturedLatticeDist ω s)

/-- Definitional unfolding of `oseenResolventAmplification`. -/
theorem oseenResolventAmplification_def (lam ω s : ℝ) :
    oseenResolventAmplification lam ω s =
      oseenThetaPoly (lam ^ 2 / puncturedLatticeDist ω s) := by rfl

/-- At $\lambda = 0$, the Oseen resolvent amplification equals $1$. -/
@[simp]
theorem oseenResolventAmplification_zero_left (ω s : ℝ) :
    oseenResolventAmplification 0 ω s = 1 := by simp [oseenResolventAmplification]

/-- Evenness of `oseenResolventAmplification` in $\lambda$. -/
@[simp]
theorem oseenResolventAmplification_neg_left (lam ω s : ℝ) :
    oseenResolventAmplification (-lam) ω s = oseenResolventAmplification lam ω s := by
  simp [oseenResolventAmplification]

/-- At resonant frequencies $s \in \omega\mathbb{Z}$ ($\omega > 0$),
$\mathcal{A}(\lambda, \omega, s) = P(\lambda^2 / \omega)$. -/
theorem oseenResolventAmplification_of_mem {lam ω s : ℝ} (hω : 0 < ω)
    (hs : s ∈ latticeMultipleSet ω) :
    oseenResolventAmplification lam ω s = oseenThetaPoly (lam ^ 2 / ω) := by
  rw [oseenResolventAmplification_def, puncturedLatticeDist_of_mem hω hs]

/-- At $s = 0$ ($\omega > 0$), $\mathcal{A}(\lambda, \omega, 0) = P(\lambda^2 / \omega)$. -/
theorem oseenResolventAmplification_zero_right (lam : ℝ) {ω : ℝ} (hω : 0 < ω) :
    oseenResolventAmplification lam ω 0 = oseenThetaPoly (lam ^ 2 / ω) :=
  oseenResolventAmplification_of_mem hω (zero_mem_latticeMultipleSet ω)

/-- Away from $\omega\mathbb{Z}$,
$\mathcal{A}(\lambda, \omega, s) = P(\lambda^2 / \mathrm{dist}(s, \omega\mathbb{Z}))$. -/
theorem oseenResolventAmplification_of_notMem {lam ω s : ℝ} (hs : s ∉ latticeMultipleSet ω) :
    oseenResolventAmplification lam ω s = oseenThetaPoly (lam ^ 2 / latticeDist ω s) := by
  rw [oseenResolventAmplification_def, puncturedLatticeDist_of_notMem hs]

/-- Lower bound $\mathcal{A}(\lambda, \omega, s) \ge 1$ for $\omega > 0$. -/
theorem one_le_oseenResolventAmplification (lam : ℝ) {ω : ℝ} (hω : 0 < ω) (s : ℝ) :
    1 ≤ oseenResolventAmplification lam ω s :=
  oseenThetaPoly_ge_one (div_nonneg (sq_nonneg lam) (puncturedLatticeDist_pos hω s).le)

/-- Strict positivity $\mathcal{A}(\lambda, \omega, s) > 0$ for $\omega > 0$. -/
theorem oseenResolventAmplification_pos (lam : ℝ) {ω : ℝ} (hω : 0 < ω) (s : ℝ) :
    0 < oseenResolventAmplification lam ω s :=
  zero_lt_one.trans_le (one_le_oseenResolventAmplification lam hω s)

/-- Monotonicity of `oseenResolventAmplification` in $|\lambda|$ for $\omega > 0$. -/
theorem oseenResolventAmplification_mono_abs_left {lam₁ lam₂ ω : ℝ} (hω : 0 < ω)
    (h : |lam₁| ≤ |lam₂|) (s : ℝ) :
    oseenResolventAmplification lam₁ ω s ≤ oseenResolventAmplification lam₂ ω s := by
  rw [oseenResolventAmplification_def, oseenResolventAmplification_def]
  refine oseenThetaPoly_mono (div_le_div_of_nonneg_right ?_ (puncturedLatticeDist_pos hω s).le)
  simpa [sq_abs] using (by nlinarith [abs_nonneg lam₁, abs_nonneg lam₂] : |lam₁| ^ 2 ≤ |lam₂| ^ 2)

/-- Uniform upper bound $\mathcal{A}(\lambda, \omega, s) \le P(\theta)$ whenever
$\lambda^2 \le \theta \, \mathrm{dist}(s, \omega\mathbb{Z} \setminus \{s\})$ and $\omega > 0$. -/
theorem oseenResolventAmplification_le_of_sq_le {lam ω s θ : ℝ} (hω : 0 < ω)
    (hsq : lam ^ 2 ≤ θ * puncturedLatticeDist ω s) :
    oseenResolventAmplification lam ω s ≤ oseenThetaPoly θ :=
  oseenThetaPoly_mono ((div_le_iff₀ (puncturedLatticeDist_pos hω s)).mpr hsq)

/-- Integer shift invariance of `oseenResolventAmplification`. -/
@[simp]
theorem oseenResolventAmplification_sub_mul_int (lam ω s : ℝ) (ℓ : ℤ) :
    oseenResolventAmplification lam ω (s - ω * (ℓ : ℝ)) =
      oseenResolventAmplification lam ω s := by
  rw [oseenResolventAmplification_def, oseenResolventAmplification_def,
    puncturedLatticeDist_sub_mul_int]

/-- Additive integer periodicity of `oseenResolventAmplification`. -/
@[simp]
theorem oseenResolventAmplification_add_mul_int (lam ω s : ℝ) (ℓ : ℤ) :
    oseenResolventAmplification lam ω (s + ω * (ℓ : ℝ)) =
      oseenResolventAmplification lam ω s := by
  rw [oseenResolventAmplification_def, oseenResolventAmplification_def,
    puncturedLatticeDist_add_mul_int]

end LatticeDistanceAndAmplification

end TauCeti.PDE
