module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import TauCeti.NumberTheory.ModularForms.Degeneracy

/-!
# Congruences for Normalized Level-One Eisenstein Series and Atkin–Lehner Slashes

This module formalizes the classical rational and $p$-adic congruences for normalized level-one
Eisenstein series $E_k(\tau) = 1 - \frac{2k}{B_k} \sum_{m \ge 1} \sigma_{k-1}(m) q^m$, together
with the Atkin–Lehner slash action on level-one modular forms, the $q$-expansion of scaled
dilations, and the multiplicative Hall-divisor product identity.

## Main declarations

### Rational $q$-expansion coefficients
- `ModularForm.eisensteinCoeffRat`, `ModularForm.eisensteinCoeffRat_def`,
  `ModularForm.eisensteinCoeffRat_zero`, `ModularForm.eisensteinCoeffRat_of_ne_zero`:
  rational $q$-expansion coefficients of $E_k$.
- `ModularForm.qExpansion_E_coeff_eq_ratCast`, `ModularForm.hasSum_E2_eisensteinCoeffRat`,
  `ModularForm.qExpansion_E2_coeff_eq_ratCast`: identification of the $q$-expansion coefficients
  of `ModularForm.E` (for even $k \ge 4$) and `EisensteinSeries.E2` with `eisensteinCoeffRat`.
- `ModularForm.eisensteinCoeffRat_two`, `ModularForm.eisensteinCoeffRat_four`,
  `ModularForm.eisensteinCoeffRat_six`, `ModularForm.eisensteinCoeffRat_eight`:
  explicit formulas for $E_2, E_4, E_6, E_8$.

### Von Staudt–Clausen divisibility and $E_k \equiv 1$ congruences
- `ModularForm.prime_dvd_den_bernoulli_of_sub_one_dvd`,
  `ModularForm.not_dvd_num_natAbs_bernoulli_of_sub_one_dvd`,
  `ModularForm.bernoulli_num_ne_zero_of_even`, `ModularForm.bernoulli_ne_zero_of_even`:
  prime denominator divisibility and nonvanishing of even-index Bernoulli numbers.
- `ModularForm.eisensteinScale`, `ModularForm.eisensteinScale_def`,
  `ModularForm.eisensteinScale_pos`, `ModularForm.eisensteinScaledCoeffInt`,
  `ModularForm.eisensteinScaledCoeffInt_def`, `ModularForm.eisensteinScaledCoeffInt_zero`,
  `ModularForm.eisensteinScaledCoeffInt_of_ne_zero`,
  `ModularForm.eisensteinScale_mul_eisensteinCoeffRat`,
  `ModularForm.eisensteinCoeffRat_den_dvd_eisensteinScale`,
  `ModularForm.dvd_eisensteinCoeffRat_num_of_dvd_scaled`:
  integral numerator scaling $|B_k.\mathrm{num}| \cdot E_k \in \mathbb{Z}\llbracket q \rrbracket$.
- `ModularForm.not_dvd_eisensteinScale_of_sub_one_dvd`,
  `ModularForm.isUnit_eisensteinScale_zmod_of_sub_one_dvd`,
  `ModularForm.dvd_eisensteinScaledCoeffInt_of_sub_one_dvd`,
  `ModularForm.not_dvd_eisensteinCoeffRat_den_of_sub_one_dvd`,
  `ModularForm.dvd_eisensteinCoeffRat_num_of_sub_one_dvd`,
  `ModularForm.not_dvd_eisensteinCoeffRat_den_sub_one`,
  `ModularForm.dvd_eisensteinCoeffRat_num_sub_one`:
  congruence $E_k \equiv 1 \pmod{p}$ whenever $(p - 1) \mid k$ (in particular $E_{p-1} \equiv 1$).
- `ModularForm.not_two_dvd_eisensteinScale_two_pow`,
  `ModularForm.isUnit_eisensteinScale_two_pow_zmod`,
  `ModularForm.two_pow_add_two_dvd_eisensteinScaledCoeffInt`,
  `ModularForm.two_pow_add_one_dvd_eisensteinScaledCoeffInt`,
  `ModularForm.not_two_dvd_eisensteinCoeffRat_den_two_pow`,
  `ModularForm.two_pow_add_two_dvd_eisensteinCoeffRat_num`,
  `ModularForm.two_pow_add_one_dvd_eisensteinCoeffRat_num`:
  $2$-adic congruence $E_{2^r} \equiv 1 \pmod{2^{r+2}}$ (hence $\pmod{2^{r+1}}$) for $r \ge 1$.
- `ModularForm.eisensteinScale_two`, `ModularForm.eisensteinScale_four`,
  `ModularForm.eisensteinScale_six`, `ModularForm.eisensteinScale_eight`,
  `ModularForm.eisensteinScaledCoeffInt_four`, `ModularForm.eisensteinScaledCoeffInt_six`,
  `ModularForm.dvd_eisensteinScaledCoeffInt_four`,
  `ModularForm.three_dvd_eisensteinScaledCoeffInt_four`,
  `ModularForm.dvd_eisensteinScaledCoeffInt_six`,
  `ModularForm.nine_dvd_eisensteinScaledCoeffInt_six`,
  `ModularForm.three_dvd_eisensteinScaledCoeffInt_six`,
  `ModularForm.eisensteinCoeffRat_four_den`, `ModularForm.dvd_eisensteinCoeffRat_four_num`,
  `ModularForm.three_dvd_eisensteinCoeffRat_four_num`, `ModularForm.eisensteinCoeffRat_six_den`,
  `ModularForm.dvd_eisensteinCoeffRat_six_num`, `ModularForm.nine_dvd_eisensteinCoeffRat_six_num`,
  `ModularForm.three_dvd_eisensteinCoeffRat_six_num`:
  low-weight congruences $E_4 \equiv 1 \pmod{240}$ and $E_6 \equiv 1 \pmod{504}$.
- `ModularForm.norm_eisensteinCoeffRat_padic_le_one`,
  `ModularForm.norm_eisensteinCoeffRat_padic_le_inv`,
  `ModularForm.padicInt_dvd_lift_eisensteinCoeffRat_of_sub_one_dvd`,
  `ModularForm.norm_eisensteinCoeffRat_two_pow_padic_le_one`,
  `ModularForm.norm_eisensteinCoeffRat_two_pow_padic_le`,
  `ModularForm.padicInt_two_pow_dvd_lift_eisensteinCoeffRat`:
  $\mathbb{Q}_p$ and $\mathbb{Z}_p$ formulations.

### Atkin–Lehner slash of level-one forms, $q$-expansions, and Hall-divisor products
- `ModularForm.atkinLehnerUnitGL`, `ModularForm.atkinLehnerUnitGL_def`,
  `ModularForm.atkinLehnerUnitGL_apply`, `ModularForm.det_atkinLehnerUnitGL`,
  `ModularForm.slash_atkinLehnerUnitGL_eq_normalizer_smul_slash`:
  determinant-one Atkin–Lehner matrix $w_d = d^{-1/2} M$ and comparison with
  `TauCeti.atkinLehnerNormalizer`.
- `ModularForm.exists_SL2Z_mul_diag_eq_of_isAtkinLehnerMatrix`,
  `ModularForm.slash_atkinLehner_of_SL2Z_invariant`,
  `ModularForm.slash_atkinLehnerUnitGL_of_SL2Z_invariant`,
  `ModularForm.modularForm_levelOne_slash_atkinLehnerUnitGL`,
  `ModularForm.modularForm_Gamma_one_slash_atkinLehnerUnitGL`,
  `ModularForm.E_slash_atkinLehnerUnitGL`, `ModularForm.E_sq_slash_atkinLehnerUnitGL`:
  factorization $M = \gamma \mathrm{diag}(d, 1)$ and slash formula
  $(f \mid_k w_d)(\tau) = d^{k/2} f(d \tau)$ on $\mathrm{SL}_2(\mathbb{Z})$-invariant functions.
- `ModularForm.qExpansion_const_mul_scale`, `ModularForm.qExpansion_const_mul_scale_coeff`,
  `ModularForm.qExpansion_pow_mul_scale_levelOne`,
  `ModularForm.qExpansion_pow_mul_scale_levelOne_coeff`,
  `ModularForm.qExpansion_slash_atkinLehner_of_SL2Z_invariant`,
  `ModularForm.qExpansion_slash_atkinLehnerUnitGL`,
  `ModularForm.qExpansion_slash_atkinLehnerUnitGL_coeff`,
  `ModularForm.qExpansion_E_slash_atkinLehnerUnitGL_coeff`:
  $q$-expansions of $\tau \mapsto c \cdot f(d \tau)$ and $f \mid_k w_d$.
- `ModularForm.sum_hallDivisors_eq_prod`, `ModularForm.sum_hallDivisors_pow_eq_prod`,
  `ModularForm.sum_hallDivisors_pow_sub_one_zmod`,
  `ModularForm.sum_hallDivisors_pow_two_pow_zmod`,
  `ModularForm.sum_hallDivisors_mul_pow_half_zmod`,
  `ModularForm.sum_hallDivisors_pow_half_zmod`:
  general multiplicative Hall-divisor product identity and its modular-congruence specializations.

### Concrete sanity checks
- `ModularForm.eisensteinCoeffRat_four_one`, `ModularForm.eisensteinCoeffRat_four_two`,
  `ModularForm.eisensteinCoeffRat_six_one`, `ModularForm.eisensteinCoeffRat_six_two`,
  `ModularForm.eisensteinCoeffRat_eight_one`, `ModularForm.eisensteinCoeffRat_eight_two`,
  `ModularForm.qExpansion_E_four_slash_fricke_six_coeff_six`,
  `ModularForm.sum_hallDivisors_six_sq`, `ModularForm.sum_hallDivisors_twelve_id`,
  `ModularForm.sum_hallDivisors_fourteen_pow_sub_one_zmod_five`.

## Source correspondence

- K. Ono, *The Web of Modularity* (AMS, 2004), Lemma 1.22; A. O. L. Atkin and J. Lehner,
  *Hecke operators on $\Gamma_0(m)$*, Math. Ann. 185 (1970), 134–160; H. Cohen and F. Strömberg,
  *Modular Forms: A Classical Approach* (AMS, 2017), §6.6.
-/

@[expose] public section

namespace ModularForm

open ArithmeticFunction Complex Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ArithmeticFunction.sigma Manifold MatrixGroups ModularForm TauCeti.ExactDivisor

/-! ### 1. Rational $q$-expansion coefficients of $E_k$ -/

section RationalCoefficients

/-- The $m$-th rational $q$-expansion coefficient of the normalized level-one Eisenstein series
$E_k$: $1$ at $m = 0$, and $-\frac{2k}{B_k} \sigma_{k-1}(m)$ for $m \ge 1$. -/
def eisensteinCoeffRat (k m : ℕ) : ℚ :=
  if m = 0 then 1 else -(2 * (k : ℚ) / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ)

/-- Defining formula for `ModularForm.eisensteinCoeffRat`. -/
theorem eisensteinCoeffRat_def (k m : ℕ) :
    eisensteinCoeffRat k m =
      if m = 0 then 1
      else -(2 * (k : ℚ) / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ) :=
  rfl

/-- The constant term of `ModularForm.eisensteinCoeffRat` is $1$. -/
@[simp, grind =]
theorem eisensteinCoeffRat_zero (k : ℕ) : eisensteinCoeffRat k 0 = 1 := by
  simp [eisensteinCoeffRat_def]

/-- For $m \ne 0$, the $m$-th rational coefficient of $E_k$ is
$-\frac{2k}{B_k} \sigma_{k-1}(m)$. -/
@[simp, grind =]
theorem eisensteinCoeffRat_of_ne_zero {k m : ℕ} (hm : m ≠ 0) :
    eisensteinCoeffRat k m =
      -(2 * (k : ℚ) / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ) := by
  simp [eisensteinCoeffRat_def, hm]

/-- The $q$-expansion coefficients of the normalized level-one Eisenstein series $E_k$ (for even
$k \ge 3$) are the complex casts of `ModularForm.eisensteinCoeffRat`. -/
theorem qExpansion_E_coeff_eq_ratCast {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (E hk)).coeff m = (eisensteinCoeffRat k m : ℂ) := by
  rw [EisensteinSeries.E_qExpansion_coeff hk hk2 m, eisensteinCoeffRat_def]
  split_ifs
  · simp
  · push_cast; rfl

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have h2 : bernoulli 2 = 1 / 6 := by simp [bernoulli_two]
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceEqDiff,
    ↓reduceIte, bernoulli_zero, bernoulli_one, h2, h3, bernoulli_four_eq, h5] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have h2 : bernoulli 2 = 1 / 6 := by simp [bernoulli_two]
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceEqDiff,
    ↓reduceIte, bernoulli_zero, bernoulli_one, h2, h3, bernoulli_four_eq, h5,
    bernoulli_six_eq, h7] at h
  norm_num [Nat.choose] at h
  linarith

/-- Explicit rational $q$-expansion coefficients of $E_2$: $1$ at $m = 0$ and
$-24 \sigma_1(m)$ for $m \ge 1$. -/
theorem eisensteinCoeffRat_two (m : ℕ) :
    eisensteinCoeffRat 2 m =
      if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℚ) := by
  rw [eisensteinCoeffRat_def]; split_ifs
  · rfl
  · rw [bernoulli_two]; norm_num

/-- Explicit rational $q$-expansion coefficients of $E_4$: $1$ at $m = 0$ and
$240 \sigma_3(m)$ for $m \ge 1$. -/
theorem eisensteinCoeffRat_four (m : ℕ) :
    eisensteinCoeffRat 4 m =
      if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℚ) := by
  rw [eisensteinCoeffRat_def]; split_ifs
  · rfl
  · rw [bernoulli_four_eq]; norm_num

/-- Explicit rational $q$-expansion coefficients of $E_6$: $1$ at $m = 0$ and
$-504 \sigma_5(m)$ for $m \ge 1$. -/
theorem eisensteinCoeffRat_six (m : ℕ) :
    eisensteinCoeffRat 6 m =
      if m = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 m : ℚ) := by
  rw [eisensteinCoeffRat_def]; split_ifs
  · rfl
  · rw [bernoulli_six_eq]; norm_num

/-- Explicit rational $q$-expansion coefficients of $E_8$: $1$ at $m = 0$ and
$480 \sigma_7(m)$ for $m \ge 1$. -/
theorem eisensteinCoeffRat_eight (m : ℕ) :
    eisensteinCoeffRat 8 m =
      if m = 0 then 1 else 480 * (ArithmeticFunction.sigma 7 m : ℚ) := by
  rw [eisensteinCoeffRat_def]; split_ifs
  · rfl
  · rw [bernoulli_eight_eq]; norm_num

private lemma qExpansion_coeff_unique_fun {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hfanalytic : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ)) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 f).coeff m = c m := by
  have h1 :=
    (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos hfanalytic hf).hasFPowerSeriesAt
  have h2 := hfanalytic.hasFPowerSeriesAt
  have h := congr(FormalMultilinearSeries.coeff $(h2.eq_formalMultilinearSeries h1) m)
  simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using h

/-- The weight-2 Eisenstein series `EisensteinSeries.E2` has convergent $q$-expansion with
coefficients `ModularForm.eisensteinCoeffRat 2`. -/
theorem hasSum_E2_eisensteinCoeffRat (z : ℍ) :
    HasSum
      (fun m : ℕ ↦ (eisensteinCoeffRat 2 m : ℂ) • Function.Periodic.qParam 1 (z : ℂ) ^ m)
      (EisensteinSeries.E2 z) := by
  refine (EisensteinSeries.hasSum_qExpansion_E2 (z := z)).congr_fun fun m ↦ ?_
  rw [eisensteinCoeffRat_two m]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  split_ifs <;> push_cast <;> rfl

/-- The $q$-expansion coefficients of `EisensteinSeries.E2` are the complex casts of
`ModularForm.eisensteinCoeffRat 2`. -/
theorem qExpansion_E2_coeff_eq_ratCast (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff m = (eisensteinCoeffRat 2 m : ℂ) :=
  qExpansion_coeff_unique_fun
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos EisensteinSeries.E2_periodic
      E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2)
    hasSum_E2_eisensteinCoeffRat m

end RationalCoefficients

/-! ### 2. Von Staudt–Clausen divisibility and $E_k \equiv 1$ congruences -/

section VonStaudtCongruences

/-- By von Staudt–Clausen, if $p$ is prime, $k > 0$ is even, and $(p - 1) \mid k$, then $p$
divides the denominator of the $k$-th Bernoulli number $B_k$. -/
theorem prime_dvd_den_bernoulli_of_sub_one_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hk2 : Even k) (hpk : p - 1 ∣ k) : p ∣ (bernoulli k).den := by
  obtain ⟨r, rfl⟩ := hk2
  have : Fact p.Prime := ⟨hp⟩
  rw [← two_mul] at hpk ⊢
  exact Bernoulli.dvd_den_bernoulli (by omega) hpk

/-- If $p$ is prime, $k > 0$ is even, and $(p - 1) \mid k$, then $p$ does not divide the absolute
numerator of $B_k$. -/
theorem not_dvd_num_natAbs_bernoulli_of_sub_one_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hk2 : Even k) (hpk : p - 1 ∣ k) : ¬ p ∣ (bernoulli k).num.natAbs := by
  obtain ⟨r, rfl⟩ := hk2
  have : Fact p.Prime := ⟨hp⟩
  rw [← two_mul] at hpk ⊢
  rw [← Int.natCast_dvd]
  exact Bernoulli.not_dvd_num_bernoulli (by omega) hpk

/-- The numerator of $B_k$ is nonzero for every positive even $k$. -/
theorem bernoulli_num_ne_zero_of_even {k : ℕ} (hk : 0 < k) (hk2 : Even k) :
    (bernoulli k).num ≠ 0 := by
  have h2 := not_dvd_num_natAbs_bernoulli_of_sub_one_dvd Nat.prime_two hk hk2 (one_dvd k)
  exact fun h0 ↦ h2 (by simp [h0])

/-- Every positive even-index Bernoulli number $B_k$ is nonzero. -/
theorem bernoulli_ne_zero_of_even {k : ℕ} (hk : 0 < k) (hk2 : Even k) : bernoulli k ≠ 0 :=
  fun h0 ↦ bernoulli_num_ne_zero_of_even hk hk2 (by simp [h0])

/-- Integer clearing scale $|B_k.\mathrm{num}|$ for the rational $q$-expansion of $E_k$. -/
def eisensteinScale (k : ℕ) : ℕ :=
  (bernoulli k).num.natAbs

/-- Defining formula for `ModularForm.eisensteinScale`. -/
theorem eisensteinScale_def (k : ℕ) : eisensteinScale k = (bernoulli k).num.natAbs :=
  rfl

/-- For every positive even $k$, the clearing scale `ModularForm.eisensteinScale k` is positive. -/
theorem eisensteinScale_pos {k : ℕ} (hk : 0 < k) (hk2 : Even k) : 0 < eisensteinScale k :=
  Int.natAbs_pos.mpr (bernoulli_num_ne_zero_of_even hk hk2)

/-- Integer-scaled $q$-expansion coefficients of $E_k$: equals `eisensteinScale k` at $m = 0$ and
$-\mathrm{sgn}(B_k.\mathrm{num}) \cdot 2k \cdot B_k.\mathrm{den} \cdot \sigma_{k-1}(m)$
for $m \ge 1$. -/
def eisensteinScaledCoeffInt (k m : ℕ) : ℤ :=
  if m = 0 then (eisensteinScale k : ℤ)
  else -(bernoulli k).num.sign * (2 * (k : ℤ) * ((bernoulli k).den : ℤ)) *
    (ArithmeticFunction.sigma (k - 1) m : ℤ)

/-- Defining formula for `ModularForm.eisensteinScaledCoeffInt`. -/
theorem eisensteinScaledCoeffInt_def (k m : ℕ) :
    eisensteinScaledCoeffInt k m =
      if m = 0 then (eisensteinScale k : ℤ)
      else -(bernoulli k).num.sign * (2 * (k : ℤ) * ((bernoulli k).den : ℤ)) *
        (ArithmeticFunction.sigma (k - 1) m : ℤ) :=
  rfl

/-- At $m = 0$, the scaled integral coefficient of $E_k$ is `eisensteinScale k`. -/
@[simp, grind =]
theorem eisensteinScaledCoeffInt_zero (k : ℕ) :
    eisensteinScaledCoeffInt k 0 = (eisensteinScale k : ℤ) := by
  simp [eisensteinScaledCoeffInt_def]

/-- For $m \ne 0$, the scaled integral coefficient of $E_k$ is
$-\mathrm{sgn}(B_k.\mathrm{num}) \cdot 2k \cdot B_k.\mathrm{den} \cdot \sigma_{k-1}(m)$. -/
@[simp, grind =]
theorem eisensteinScaledCoeffInt_of_ne_zero {k m : ℕ} (hm : m ≠ 0) :
    eisensteinScaledCoeffInt k m =
      -(bernoulli k).num.sign * (2 * (k : ℤ) * ((bernoulli k).den : ℤ)) *
        (ArithmeticFunction.sigma (k - 1) m : ℤ) := by
  simp [eisensteinScaledCoeffInt_def, hm]

/-- Multiplying the rational $q$-expansion coefficient `eisensteinCoeffRat k m` by the integer
scale `eisensteinScale k` yields the integer `eisensteinScaledCoeffInt k m`. -/
theorem eisensteinScale_mul_eisensteinCoeffRat (k m : ℕ) :
    (eisensteinScale k : ℚ) * eisensteinCoeffRat k m = (eisensteinScaledCoeffInt k m : ℚ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eisensteinScale_def]
  · rw [eisensteinCoeffRat_of_ne_zero hm, eisensteinScaledCoeffInt_of_ne_zero hm,
      eisensteinScale_def]
    set u : ℤ := (bernoulli k).num
    set v : ℕ := (bernoulli k).den
    have hb : bernoulli k = (u : ℚ) / (v : ℚ) := (Rat.num_div_den (bernoulli k)).symm
    rcases eq_or_ne u 0 with hu | hu
    · simp [hu]
    · have huQ : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
      have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli k).den_nz
      have hsignZ : u * u.sign = (u.natAbs : ℤ) := by
        rcases lt_trichotomy u 0 with h | h | h
        · rw [Int.sign_eq_neg_one_of_neg h, Int.ofNat_natAbs_of_nonpos h.le]; ring
        · exact absurd h hu
        · rw [Int.sign_eq_one_of_pos h, Int.ofNat_natAbs_of_nonneg h.le]; ring
      have hsignQ : ((u.natAbs : ℕ) : ℚ) = (u : ℚ) * (u.sign : ℚ) := by
        rw [← Int.cast_natCast, ← hsignZ, Int.cast_mul]
      rw [hb, hsignQ]
      push_cast
      field_simp [huQ, hvQ]

private lemma eisensteinScale_mul_num_eq (k m : ℕ) :
    (eisensteinScale k : ℤ) * (eisensteinCoeffRat k m).num =
      eisensteinScaledCoeffInt k m * ((eisensteinCoeffRat k m).den : ℤ) := by
  set q := eisensteinCoeffRat k m
  have h1 : (eisensteinScale k : ℚ) * (q.num : ℚ) =
      (eisensteinScaledCoeffInt k m : ℚ) * (q.den : ℚ) := by
    calc
      (eisensteinScale k : ℚ) * (q.num : ℚ)
          = (eisensteinScale k : ℚ) * q * (q.den : ℚ) := by
              rw [mul_assoc, Rat.mul_den_eq_num]
      _ = (eisensteinScaledCoeffInt k m : ℚ) * (q.den : ℚ) := by
            rw [eisensteinScale_mul_eisensteinCoeffRat]
  exact_mod_cast h1

/-- For every positive even $k$ and every $m \in \mathbb{N}$, the denominator of
`eisensteinCoeffRat k m` divides `eisensteinScale k`. -/
theorem eisensteinCoeffRat_den_dvd_eisensteinScale {k : ℕ} (hk : 0 < k) (hk2 : Even k) (m : ℕ) :
    (eisensteinCoeffRat k m).den ∣ eisensteinScale k := by
  have _ := eisensteinScale_pos hk hk2
  set q := eisensteinCoeffRat k m
  have hdvdZ : (q.den : ℤ) ∣ (eisensteinScale k : ℤ) * q.num :=
    ⟨eisensteinScaledCoeffInt k m, by linarith [eisensteinScale_mul_num_eq k m]⟩
  have hdvdN : q.den ∣ eisensteinScale k * q.num.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdZ
  exact q.reduced.symm.dvd_of_dvd_mul_right hdvdN

/-- If a natural modulus $n$ is coprime to `eisensteinScale k` and divides
`eisensteinScaledCoeffInt k m`, then $n$ divides the numerator of `eisensteinCoeffRat k m`. -/
theorem dvd_eisensteinCoeffRat_num_of_dvd_scaled {k m n : ℕ} (hk : 0 < k) (hk2 : Even k)
    (hcop : Nat.Coprime n (eisensteinScale k))
    (hdvd : (n : ℤ) ∣ eisensteinScaledCoeffInt k m) :
    (n : ℤ) ∣ (eisensteinCoeffRat k m).num := by
  have _ := eisensteinScale_pos hk hk2
  have hdvd_prod : (n : ℤ) ∣ (eisensteinScale k : ℤ) * (eisensteinCoeffRat k m).num := by
    rw [eisensteinScale_mul_num_eq]
    exact dvd_mul_of_dvd_left hdvd _
  exact (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left hdvd_prod

/-! #### Congruence $E_k \equiv 1 \pmod{p}$ when $(p - 1) \mid k$ -/

/-- If $p$ is prime, $k > 0$ is even, and $(p - 1) \mid k$, then
$p \nmid \mathrm{eisensteinScale}(k)$. -/
theorem not_dvd_eisensteinScale_of_sub_one_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hk2 : Even k) (hpk : p - 1 ∣ k) : ¬ p ∣ eisensteinScale k :=
  not_dvd_num_natAbs_bernoulli_of_sub_one_dvd hp hk hk2 hpk

/-- If $p$ is prime, $k > 0$ is even, and $(p - 1) \mid k$, then `eisensteinScale k` is a unit
in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem isUnit_eisensteinScale_zmod_of_sub_one_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hk2 : Even k) (hpk : p - 1 ∣ k) : IsUnit (eisensteinScale k : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  refine isUnit_iff_ne_zero.mpr ?_
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact not_dvd_eisensteinScale_of_sub_one_dvd hp hk hk2 hpk

/-- If $p$ is prime, $k > 0$ is even, and $(p - 1) \mid k$, then $p$ divides
`eisensteinScaledCoeffInt k m` for every $m \ge 1$. -/
theorem dvd_eisensteinScaledCoeffInt_of_sub_one_dvd {p k m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hk2 : Even k) (hpk : p - 1 ∣ k) (hm : 1 ≤ m) :
    (p : ℤ) ∣ eisensteinScaledCoeffInt k m := by
  rw [eisensteinScaledCoeffInt_of_ne_zero (by omega)]
  have hden : (p : ℤ) ∣ ((bernoulli k).den : ℤ) :=
    Int.natCast_dvd_natCast.mpr (prime_dvd_den_bernoulli_of_sub_one_dvd hp hk hk2 hpk)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hden _) _) _

/-- If $p$ is prime, $k > 0$ is even, and $(p - 1) \mid k$, then every rational $q$-expansion
coefficient of $E_k$ is $p$-integral: $p \nmid (\mathrm{eisensteinCoeffRat}\ k\ m).\mathrm{den}$.
-/
theorem not_dvd_eisensteinCoeffRat_den_of_sub_one_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hk2 : Even k) (hpk : p - 1 ∣ k) (m : ℕ) : ¬ p ∣ (eisensteinCoeffRat k m).den :=
  fun h ↦ not_dvd_eisensteinScale_of_sub_one_dvd hp hk hk2 hpk
    (h.trans (eisensteinCoeffRat_den_dvd_eisensteinScale hk hk2 m))

/-- If $p$ is prime, $k > 0$ is even, and $(p - 1) \mid k$, then $p$ divides the numerator of
`eisensteinCoeffRat k m` for every $m \ge 1$. -/
theorem dvd_eisensteinCoeffRat_num_of_sub_one_dvd {p k m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hk2 : Even k) (hpk : p - 1 ∣ k) (hm : 1 ≤ m) :
    (p : ℤ) ∣ (eisensteinCoeffRat k m).num :=
  dvd_eisensteinCoeffRat_num_of_dvd_scaled hk hk2
    (hp.coprime_iff_not_dvd.mpr (not_dvd_eisensteinScale_of_sub_one_dvd hp hk hk2 hpk))
    (dvd_eisensteinScaledCoeffInt_of_sub_one_dvd hp hk hk2 hpk hm)

/-- For every odd prime $p \ge 3$ and every $m \in \mathbb{N}$, $p$ does not divide the
denominator of the $m$-th coefficient of $E_{p-1}$. -/
theorem not_dvd_eisensteinCoeffRat_den_sub_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (m : ℕ) :
    ¬ p ∣ (eisensteinCoeffRat (p - 1) m).den :=
  not_dvd_eisensteinCoeffRat_den_of_sub_one_dvd hp (by omega)
    (Nat.Odd.sub_odd (hp.odd_of_ne_two (by omega)) odd_one) dvd_rfl m

/-- For every odd prime $p \ge 3$ and every $m \ge 1$, $p$ divides the numerator of the $m$-th
coefficient of $E_{p-1}$ ($E_{p-1} \equiv 1 \pmod{p}$). -/
theorem dvd_eisensteinCoeffRat_num_sub_one {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    (p : ℤ) ∣ (eisensteinCoeffRat (p - 1) m).num :=
  dvd_eisensteinCoeffRat_num_of_sub_one_dvd hp (by omega)
    (Nat.Odd.sub_odd (hp.odd_of_ne_two (by omega)) odd_one) dvd_rfl hm

/-! #### $2$-adic congruence $E_{2^r} \equiv 1 \pmod{2^{r+2}}$ (and $\pmod{2^{r+1}}$) -/

private lemma even_two_pow {r : ℕ} (hr : 1 ≤ r) : Even (2 ^ r) := by
  rw [even_iff_two_dvd]
  exact dvd_pow_self 2 (by omega)

/-- For every $r \ge 1$, the integer clearing scale `eisensteinScale (2 ^ r)` is odd. -/
theorem not_two_dvd_eisensteinScale_two_pow {r : ℕ} (hr : 1 ≤ r) :
    ¬ 2 ∣ eisensteinScale (2 ^ r) :=
  not_dvd_eisensteinScale_of_sub_one_dvd Nat.prime_two (by positivity) (even_two_pow hr)
    (one_dvd _)

/-- For every $r \ge 1$ and $s \in \mathbb{N}$, `eisensteinScale (2 ^ r)` is a unit in
$\mathbb{Z}/2^s\mathbb{Z}$. -/
theorem isUnit_eisensteinScale_two_pow_zmod {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    IsUnit (eisensteinScale (2 ^ r) : ZMod (2 ^ s)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_eisensteinScale_two_pow hr)).symm.pow_right
      s)

/-- For every $r \ge 1$ and $m \ge 1$, $2^{r+2}$ divides `eisensteinScaledCoeffInt (2 ^ r) m`. -/
theorem two_pow_add_two_dvd_eisensteinScaledCoeffInt {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ((2 ^ (r + 2) : ℕ) : ℤ) ∣ eisensteinScaledCoeffInt (2 ^ r) m := by
  rw [eisensteinScaledCoeffInt_of_ne_zero (by omega)]
  obtain ⟨t, ht⟩ : (2 : ℤ) ∣ ((bernoulli (2 ^ r)).den : ℤ) :=
    Int.natCast_dvd_natCast.mpr
      (prime_dvd_den_bernoulli_of_sub_one_dvd Nat.prime_two (by positivity) (even_two_pow hr)
        (one_dvd _))
  refine ⟨-(bernoulli (2 ^ r)).num.sign * t * (ArithmeticFunction.sigma (2 ^ r - 1) m : ℤ), ?_⟩
  rw [ht]
  push_cast
  rw [pow_add, pow_two]
  ring

/-- For every $r \ge 1$ and $m \ge 1$, $2^{r+1}$ divides `eisensteinScaledCoeffInt (2 ^ r) m`. -/
theorem two_pow_add_one_dvd_eisensteinScaledCoeffInt {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ((2 ^ (r + 1) : ℕ) : ℤ) ∣ eisensteinScaledCoeffInt (2 ^ r) m :=
  (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega : r + 1 ≤ r + 2))).trans
    (two_pow_add_two_dvd_eisensteinScaledCoeffInt hr hm)

/-- For every $r \ge 1$ and $m \in \mathbb{N}$, the denominator of `eisensteinCoeffRat (2 ^ r) m`
is odd. -/
theorem not_two_dvd_eisensteinCoeffRat_den_two_pow {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    ¬ 2 ∣ (eisensteinCoeffRat (2 ^ r) m).den :=
  not_dvd_eisensteinCoeffRat_den_of_sub_one_dvd Nat.prime_two (by positivity) (even_two_pow hr)
    (one_dvd _) m

/-- For every $r \ge 1$ and $m \ge 1$, $2^{r+2}$ divides the numerator of
`eisensteinCoeffRat (2 ^ r) m`. -/
theorem two_pow_add_two_dvd_eisensteinCoeffRat_num {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ((2 ^ (r + 2) : ℕ) : ℤ) ∣ (eisensteinCoeffRat (2 ^ r) m).num :=
  dvd_eisensteinCoeffRat_num_of_dvd_scaled (by positivity) (even_two_pow hr)
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_eisensteinScale_two_pow hr)).pow_left _)
    (two_pow_add_two_dvd_eisensteinScaledCoeffInt hr hm)

/-- For every $r \ge 1$ and $m \ge 1$, $2^{r+1}$ divides the numerator of
`eisensteinCoeffRat (2 ^ r) m` ($E_{2^r} \equiv 1 \pmod{2^{r+1}}$). -/
theorem two_pow_add_one_dvd_eisensteinCoeffRat_num {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ((2 ^ (r + 1) : ℕ) : ℤ) ∣ (eisensteinCoeffRat (2 ^ r) m).num :=
  (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega : r + 1 ≤ r + 2))).trans
    (two_pow_add_two_dvd_eisensteinCoeffRat_num hr hm)

/-! #### Low-weight integral formulas and mod-$3$ / mod-$9$ congruences for $E_4$ and $E_6$ -/

private lemma eisensteinScale_eq_one_of_eq_div {k : ℕ} {u : ℤ} {v : ℕ} (hu : u.natAbs = 1)
    (hv : v ≠ 0) (hq : bernoulli k = (u : ℚ) / (v : ℚ)) : eisensteinScale k = 1 := by
  let r : ℚ := ⟨u, v, hv, by rw [hu]; exact Nat.coprime_one_left v⟩
  have hqr : bernoulli k = r := by rw [hq, ← Rat.num_div_den r]
  rw [eisensteinScale_def, hqr]
  exact hu

/-- The integer clearing scale of $E_2$ is $1$. -/
@[simp, grind =]
theorem eisensteinScale_two : eisensteinScale 2 = 1 :=
  eisensteinScale_eq_one_of_eq_div (u := 1) (v := 6) rfl (by decide)
    (by rw [bernoulli_two]; norm_num)

/-- The integer clearing scale of $E_4$ is $1$. -/
@[simp, grind =]
theorem eisensteinScale_four : eisensteinScale 4 = 1 :=
  eisensteinScale_eq_one_of_eq_div (u := -1) (v := 30) rfl (by decide)
    (by rw [bernoulli_four_eq]; norm_num)

/-- The integer clearing scale of $E_6$ is $1$. -/
@[simp, grind =]
theorem eisensteinScale_six : eisensteinScale 6 = 1 :=
  eisensteinScale_eq_one_of_eq_div (u := 1) (v := 42) rfl (by decide)
    (by rw [bernoulli_six_eq]; norm_num)

/-- The integer clearing scale of $E_8$ is $1$. -/
@[simp, grind =]
theorem eisensteinScale_eight : eisensteinScale 8 = 1 :=
  eisensteinScale_eq_one_of_eq_div (u := -1) (v := 30) rfl (by decide)
    (by rw [bernoulli_eight_eq]; norm_num)

/-- Explicit integral $q$-expansion coefficients of $E_4$. -/
theorem eisensteinScaledCoeffInt_four (m : ℕ) :
    eisensteinScaledCoeffInt 4 m =
      if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℤ) := by
  have h := eisensteinScale_mul_eisensteinCoeffRat 4 m
  rw [eisensteinScale_four, Nat.cast_one, one_mul, eisensteinCoeffRat_four] at h
  split_ifs at h ⊢ <;> exact_mod_cast h.symm

/-- Explicit integral $q$-expansion coefficients of $E_6$. -/
theorem eisensteinScaledCoeffInt_six (m : ℕ) :
    eisensteinScaledCoeffInt 6 m =
      if m = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 m : ℤ) := by
  have h := eisensteinScale_mul_eisensteinCoeffRat 6 m
  rw [eisensteinScale_six, Nat.cast_one, one_mul, eisensteinCoeffRat_six] at h
  split_ifs at h ⊢ <;> exact_mod_cast h.symm

/-- For every $m \ge 1$, $240$ divides `eisensteinScaledCoeffInt 4 m`. -/
theorem dvd_eisensteinScaledCoeffInt_four {m : ℕ} (hm : 1 ≤ m) :
    (240 : ℤ) ∣ eisensteinScaledCoeffInt 4 m := by
  rw [eisensteinScaledCoeffInt_four, ite_eq_right (by omega)]
  exact dvd_mul_right 240 _

/-- For every $m \ge 1$, $3$ divides `eisensteinScaledCoeffInt 4 m` ($E_4 \equiv 1 \pmod{3}$). -/
theorem three_dvd_eisensteinScaledCoeffInt_four {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℤ) ∣ eisensteinScaledCoeffInt 4 m :=
  (show (3 : ℤ) ∣ 240 by decide).trans (dvd_eisensteinScaledCoeffInt_four hm)

/-- For every $m \ge 1$, $504$ divides `eisensteinScaledCoeffInt 6 m`. -/
theorem dvd_eisensteinScaledCoeffInt_six {m : ℕ} (hm : 1 ≤ m) :
    (504 : ℤ) ∣ eisensteinScaledCoeffInt 6 m := by
  rw [eisensteinScaledCoeffInt_six, ite_eq_right (by omega)]
  exact ⟨-(ArithmeticFunction.sigma 5 m : ℤ), by ring⟩

/-- For every $m \ge 1$, $9$ divides `eisensteinScaledCoeffInt 6 m` ($E_6 \equiv 1 \pmod{9}$). -/
theorem nine_dvd_eisensteinScaledCoeffInt_six {m : ℕ} (hm : 1 ≤ m) :
    (9 : ℤ) ∣ eisensteinScaledCoeffInt 6 m :=
  (show (9 : ℤ) ∣ 504 by decide).trans (dvd_eisensteinScaledCoeffInt_six hm)

/-- For every $m \ge 1$, $3$ divides `eisensteinScaledCoeffInt 6 m` ($E_6 \equiv 1 \pmod{3}$). -/
theorem three_dvd_eisensteinScaledCoeffInt_six {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℤ) ∣ eisensteinScaledCoeffInt 6 m :=
  (show (3 : ℤ) ∣ 9 by decide).trans (nine_dvd_eisensteinScaledCoeffInt_six hm)

/-- Every rational $q$-expansion coefficient of $E_4$ is an integer (denominator $1$). -/
@[simp, grind =]
theorem eisensteinCoeffRat_four_den (m : ℕ) : (eisensteinCoeffRat 4 m).den = 1 :=
  Nat.dvd_one.mp (eisensteinScale_four ▸
    eisensteinCoeffRat_den_dvd_eisensteinScale (by decide) (by decide) m)

/-- For every $m \ge 1$, $240$ divides the numerator of `eisensteinCoeffRat 4 m`. -/
theorem dvd_eisensteinCoeffRat_four_num {m : ℕ} (hm : 1 ≤ m) :
    (240 : ℤ) ∣ (eisensteinCoeffRat 4 m).num :=
  dvd_eisensteinCoeffRat_num_of_dvd_scaled (by decide) (by decide)
    (by rw [eisensteinScale_four]; exact Nat.coprime_one_right 240)
    (dvd_eisensteinScaledCoeffInt_four hm)

/-- For every $m \ge 1$, $3$ divides the numerator of `eisensteinCoeffRat 4 m`. -/
theorem three_dvd_eisensteinCoeffRat_four_num {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℤ) ∣ (eisensteinCoeffRat 4 m).num :=
  (show (3 : ℤ) ∣ 240 by decide).trans (dvd_eisensteinCoeffRat_four_num hm)

/-- Every rational $q$-expansion coefficient of $E_6$ is an integer (denominator $1$). -/
@[simp, grind =]
theorem eisensteinCoeffRat_six_den (m : ℕ) : (eisensteinCoeffRat 6 m).den = 1 :=
  Nat.dvd_one.mp (eisensteinScale_six ▸
    eisensteinCoeffRat_den_dvd_eisensteinScale (by decide) (by decide) m)

/-- For every $m \ge 1$, $504$ divides the numerator of `eisensteinCoeffRat 6 m`. -/
theorem dvd_eisensteinCoeffRat_six_num {m : ℕ} (hm : 1 ≤ m) :
    (504 : ℤ) ∣ (eisensteinCoeffRat 6 m).num :=
  dvd_eisensteinCoeffRat_num_of_dvd_scaled (by decide) (by decide)
    (by rw [eisensteinScale_six]; exact Nat.coprime_one_right 504)
    (dvd_eisensteinScaledCoeffInt_six hm)

/-- For every $m \ge 1$, $9$ divides the numerator of `eisensteinCoeffRat 6 m`. -/
theorem nine_dvd_eisensteinCoeffRat_six_num {m : ℕ} (hm : 1 ≤ m) :
    (9 : ℤ) ∣ (eisensteinCoeffRat 6 m).num :=
  (show (9 : ℤ) ∣ 504 by decide).trans (dvd_eisensteinCoeffRat_six_num hm)

/-- For every $m \ge 1$, $3$ divides the numerator of `eisensteinCoeffRat 6 m`. -/
theorem three_dvd_eisensteinCoeffRat_six_num {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℤ) ∣ (eisensteinCoeffRat 6 m).num :=
  (show (3 : ℤ) ∣ 9 by decide).trans (nine_dvd_eisensteinCoeffRat_six_num hm)

/-! #### $\mathbb{Q}_p$ and $\mathbb{Z}_p$ formulations -/

private lemma padic_norm_ratCast_le_pow {p : ℕ} [Fact p.Prime] {q : ℚ} {e : ℕ}
    (hden : ¬ p ∣ q.den) (hnum : ((p ^ e : ℕ) : ℤ) ∣ q.num) :
    ‖(q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
  have hden_norm : ‖(q.den : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_natCast, PadicInt.norm_coe]
    exact PadicInt.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hden)
  have hnum_norm : ‖(q.num : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
    rw [← PadicInt.norm_intCast_eq_padic_norm]
    exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by simpa using hnum)
  have hq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast; rfl
  rw [hq, norm_div, hden_norm, div_one]
  exact hnum_norm

/-- Every rational $q$-expansion coefficient of $E_k$ is $p$-adically integral whenever $p$ is
prime, $k > 0$ is even, and $(p - 1) \mid k$. -/
theorem norm_eisensteinCoeffRat_padic_le_one {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (hk2 : Even k)
    (hpk : p - 1 ∣ k) (m : ℕ) : ‖(eisensteinCoeffRat k m : ℚ_[p])‖ ≤ 1 := by
  simpa using padic_norm_ratCast_le_pow (p := p) (e := 0)
    (not_dvd_eisensteinCoeffRat_den_of_sub_one_dvd Fact.out hk hk2 hpk m) (one_dvd _)

/-- For $m \ge 1$, the $m$-th coefficient of $E_k$ has $p$-adic norm at most $p^{-1}$ whenever
$p$ is prime, $k > 0$ is even, and $(p - 1) \mid k$. -/
theorem norm_eisensteinCoeffRat_padic_le_inv {p k m : ℕ} [Fact p.Prime] (hk : 0 < k) (hk2 : Even k)
    (hpk : p - 1 ∣ k) (hm : 1 ≤ m) :
    ‖(eisensteinCoeffRat k m : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  simpa using padic_norm_ratCast_le_pow (p := p) (e := 1)
    (not_dvd_eisensteinCoeffRat_den_of_sub_one_dvd Fact.out hk hk2 hpk m)
    (by simpa using dvd_eisensteinCoeffRat_num_of_sub_one_dvd Fact.out hk hk2 hpk hm)

/-- In $\mathbb{Z}_p$, $p$ divides the lifted $m$-th coefficient of $E_k$ for all $m \ge 1$
whenever $k > 0$ is even and $(p - 1) \mid k$. -/
theorem padicInt_dvd_lift_eisensteinCoeffRat_of_sub_one_dvd {p k m : ℕ} [Fact p.Prime]
    (hk : 0 < k) (hk2 : Even k) (hpk : p - 1 ∣ k) (hm : 1 ≤ m) :
    (p : ℤ_[p]) ∣
      Padic.lift (eisensteinCoeffRat k m : ℚ_[p])
        (norm_eisensteinCoeffRat_padic_le_one hk hk2 hpk m) := by
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_lift]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (norm_eisensteinCoeffRat_padic_le_inv hk hk2 hpk hm).trans_lt (inv_lt_one_of_one_lt₀ hp1)

/-- Every rational $q$-expansion coefficient of $E_{2^r}$ ($r \ge 1$) lies in $\mathbb{Z}_2$. -/
theorem norm_eisensteinCoeffRat_two_pow_padic_le_one {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    ‖(eisensteinCoeffRat (2 ^ r) m : ℚ_[2])‖ ≤ 1 :=
  norm_eisensteinCoeffRat_padic_le_one (p := 2) (by positivity) (even_two_pow hr) (one_dvd _) m

/-- For $r \ge 1$ and $m \ge 1$, the $m$-th coefficient of $E_{2^r}$ has $2$-adic norm at most
$2^{-(r+2)}$. -/
theorem norm_eisensteinCoeffRat_two_pow_padic_le {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ‖(eisensteinCoeffRat (2 ^ r) m : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(r + 2 : ℤ)) := by
  simpa using padic_norm_ratCast_le_pow (p := 2) (e := r + 2)
    (not_two_dvd_eisensteinCoeffRat_den_two_pow hr m)
    (two_pow_add_two_dvd_eisensteinCoeffRat_num hr hm)

/-- In $\mathbb{Z}_2$, $2^{r+2}$ divides the lifted $m$-th coefficient of $E_{2^r}$ for all
$r \ge 1$ and $m \ge 1$. -/
theorem padicInt_two_pow_dvd_lift_eisensteinCoeffRat {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (2 : ℤ_[2]) ^ (r + 2) ∣
      Padic.lift (eisensteinCoeffRat (2 ^ r) m : ℚ_[2])
        (norm_eisensteinCoeffRat_two_pow_padic_le_one hr m) := by
  change ((2 : ℕ) : ℤ_[2]) ^ (r + 2) ∣ _
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_lift]
  simpa using norm_eisensteinCoeffRat_two_pow_padic_le hr hm

end VonStaudtCongruences

/-! ### 3. Atkin–Lehner slash of level-one forms, $q$-expansions, and Hall-divisor products -/

section AtkinLehnerLevelOne

private lemma det_rescaled_atkinLehner_eq_one {N d : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : TauCeti.IsAtkinLehnerMatrix N d M) (hd : 0 < d) :
    ((1 / Real.sqrt d) • M.map (Int.cast : ℤ → ℝ)).det = 1 := by
  have hdet : (M.map (Int.cast : ℤ → ℝ)).det = (d : ℝ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.map_apply]
    have hdM := h.det_eq
    rw [Matrix.det_fin_two] at hdM
    exact_mod_cast hdM
  rw [Matrix.det_smul, Fintype.card_fin, hdet, one_div, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg d), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')]

/-- Determinant-one rescaling $d^{-1/2} M \in \mathrm{GL}_2(\mathbb{R})$ of an integral
Atkin–Lehner matrix $M$ with `TauCeti.IsAtkinLehnerMatrix N d M` and $0 < d$. -/
noncomputable def atkinLehnerUnitGL (N d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : TauCeti.IsAtkinLehnerMatrix N d M) (hd : 0 < d) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((1 / Real.sqrt d) • M.map (Int.cast : ℤ → ℝ))
    (by rw [det_rescaled_atkinLehner_eq_one h hd]; exact one_ne_zero)

/-- Defining formula for `ModularForm.atkinLehnerUnitGL`. -/
theorem atkinLehnerUnitGL_def (N d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : TauCeti.IsAtkinLehnerMatrix N d M) (hd : 0 < d) :
    atkinLehnerUnitGL N d M h hd =
      Matrix.GeneralLinearGroup.mkOfDetNeZero ((1 / Real.sqrt d) • M.map (Int.cast : ℤ → ℝ))
        (by rw [det_rescaled_atkinLehner_eq_one h hd]; exact one_ne_zero) :=
  rfl

/-- Entrywise evaluation of `ModularForm.atkinLehnerUnitGL`. -/
@[simp, grind =]
theorem atkinLehnerUnitGL_apply (N d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : TauCeti.IsAtkinLehnerMatrix N d M) (hd : 0 < d) (i j : Fin 2) :
    (atkinLehnerUnitGL N d M h hd : Matrix (Fin 2) (Fin 2) ℝ) i j = (M i j : ℝ) / Real.sqrt d := by
  simp [atkinLehnerUnitGL_def, div_eq_inv_mul]

/-- Every determinant-one rescaled Atkin–Lehner matrix has determinant $1$. -/
@[simp, grind =]
theorem det_atkinLehnerUnitGL (N d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : TauCeti.IsAtkinLehnerMatrix N d M) (hd : 0 < d) :
    (atkinLehnerUnitGL N d M h hd).det = 1 :=
  Units.ext (det_rescaled_atkinLehner_eq_one h hd)

/-- Slashing by the determinant-one rescaled Atkin–Lehner matrix `atkinLehnerUnitGL` coincides with
the `TauCeti` normalized Atkin–Lehner slash `atkinLehnerNormalizer d k • (f ∣[k] W)`. -/
theorem slash_atkinLehnerUnitGL_eq_normalizer_smul_slash {N d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] atkinLehnerUnitGL N d M hM hd =
      TauCeti.atkinLehnerNormalizer d k • (f ∣[k] TauCeti.atkinLehnerGL hd hM) := by
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let s : ℝˣ := Units.mk0 (1 / Real.sqrt d) (by positivity)
  have hmul : atkinLehnerUnitGL N d M hM hd =
      Matrix.GeneralLinearGroup.scalar (Fin 2) s * TauCeti.atkinLehnerGL hd hM := by
    refine Units.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar, s,
        div_eq_inv_mul]
  rw [hmul, SlashAction.slash_mul, ModularForm.slash_scalar,
    ModularForm.smul_slash_of_det_pos k (TauCeti.val_det_atkinLehnerGL_pos hd hM)]
  congr 1
  rw [TauCeti.atkinLehnerNormalizer_def]
  simp only [Units.val_mk0, one_div, s, Complex.ofReal_inv, _root_.inv_zpow, ← _root_.zpow_neg]
  congr 1
  ring

/-- Every integral Atkin–Lehner matrix $M$ for a positive divisor $d \mid N$ factors as
$M = \gamma \cdot \mathrm{diag}(d, 1)$ with $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem exists_SL2Z_mul_diag_eq_of_isAtkinLehnerMatrix {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M) :
    ∃ γ : SL(2, ℤ), M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.diagonal ![(d : ℤ), 1] := by
  obtain ⟨a, ha⟩ := hM.dvd_apply_zero_zero
  obtain ⟨c, hc⟩ := (Int.natCast_dvd_natCast.mpr hdN).trans hM.dvd_apply_one_zero
  obtain ⟨e, he⟩ := hM.dvd_apply_one_one
  let b : ℤ := M 0 1
  let G : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else (d : ℤ) * e)
  have hdetG : G.det = 1 := by
    have hdM := hM.det_eq
    rw [Matrix.det_fin_two, ha, hc, he] at hdM
    have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
    rw [Matrix.det_fin_two]
    simp only [G, Matrix.of_apply, ↓reduceIte, one_ne_zero]
    refine mul_left_cancel₀ hdZ ?_
    rw [mul_one]
    linear_combination hdM
  refine ⟨⟨G, hdetG⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G, b, ha, hc, he, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- For any function $f : \mathbb{H} \to \mathbb{C}$ invariant under $\mathrm{SL}_2(\mathbb{Z})$ in
even integer weight $k$, and any determinant-one rescaled Atkin–Lehner matrix $w = d^{-1/2} M$
(with $0 < d$, $d \mid N$, and `TauCeti.IsAtkinLehnerMatrix N d M`),
$(f \mid_k w)(\tau) = d^{k/2} f(d \tau)$. -/
theorem slash_atkinLehner_of_SL2Z_invariant {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    {w : GL (Fin 2) ℝ} (hw : (w : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / Real.sqrt d) • M.map (Int.cast : ℤ → ℝ))
    {k : ℤ} (hk : Even k) {f : ℍ → ℂ} (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (τ : ℍ) :
    (f ∣[k] w) τ =
      (d : ℂ) ^ (k / 2) *
        f ⟨(d : ℂ) * τ, by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩ :=
  by
  have : NeZero d := ⟨hd.ne'⟩
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  obtain ⟨γ, hγ⟩ := exists_SL2Z_mul_diag_eq_of_isAtkinLehnerMatrix hd hdN hM
  let s : ℝˣ := Units.mk0 (1 / Real.sqrt d) (by positivity)
  let A : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.scalar (Fin 2) s * TauCeti.scaleGL d
  have hw_eq : w = mapGL ℝ γ * A := by
    refine Units.ext ?_
    rw [hw, hγ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
        mapGL_coe_matrix, div_eq_inv_mul] <;> ring
  have hstep : f ∣[k] w = f ∣[k] A := by
    rw [hw_eq, SlashAction.slash_mul]
    change (f ∣[k] γ) ∣[k] A = f ∣[k] A
    rw [hf γ]
  rw [hstep]
  have hA_eq : f ∣[k] A =
      (((1 / Real.sqrt d : ℝ) : ℂ) ^ (k - 2)) • (f ∣[k] TauCeti.scaleGL d) := by
    simp only [A, SlashAction.slash_mul, ModularForm.slash_scalar,
      ModularForm.smul_slash_of_det_pos k TauCeti.val_det_scaleGL_pos, Units.val_mk0, s]
  rw [hA_eq, Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ (TauCeti.scaleGL d) = ContinuousAlgEquiv.refl ℝ ℂ := by
    simp [UpperHalfPlane.σ, hd]
  have hsmul : (TauCeti.scaleGL d • τ : ℍ) =
      ⟨(d : ℂ) * τ, by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩ :=
    UpperHalfPlane.ext (TauCeti.coe_scaleGL_smul τ)
  rw [hσ, ContinuousAlgEquiv.refl_apply, hsmul, TauCeti.denom_scaleGL, _root_.one_zpow, mul_one,
    TauCeti.val_det_scaleGL, abs_of_pos (Nat.cast_pos.mpr hd : (0 : ℝ) < d),
    Complex.ofReal_natCast]
  obtain ⟨r, rfl⟩ := hk
  have hr : (r + r) / 2 = r := by omega
  rw [hr]
  have hcoeff : (((1 / Real.sqrt d : ℝ) : ℂ) ^ (r + r - 2)) * (d : ℂ) ^ (r + r - 1) =
      (d : ℂ) ^ r := by
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hsqC : ((Real.sqrt d : ℝ) : ℂ) ^ (2 : ℤ) = (d : ℂ) :=
      (TauCeti.natCast_eq_ofReal_sqrt_zpow_two d).symm
    rw [one_div, Complex.ofReal_inv, _root_.inv_zpow, ← _root_.zpow_neg,
      show -(r + r - 2) = 2 * (1 - r) by ring, _root_.zpow_mul, hsqC, ← zpow_add₀ hdC]
    congr 1; ring
  calc
    (((1 / Real.sqrt d : ℝ) : ℂ) ^ (r + r - 2)) *
        (f ⟨(d : ℂ) * τ, _⟩ * (d : ℂ) ^ (r + r - 1))
        = ((((1 / Real.sqrt d : ℝ) : ℂ) ^ (r + r - 2)) * (d : ℂ) ^ (r + r - 1)) *
            f ⟨(d : ℂ) * τ, _⟩ := by ring
    _ = (d : ℂ) ^ r * f ⟨(d : ℂ) * τ, _⟩ := by rw [hcoeff]

/-- Specialization of `ModularForm.slash_atkinLehner_of_SL2Z_invariant` to
`ModularForm.atkinLehnerUnitGL`. -/
theorem slash_atkinLehnerUnitGL_of_SL2Z_invariant {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    {k : ℤ} (hk : Even k) {f : ℍ → ℂ} (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (τ : ℍ) :
    (f ∣[k] atkinLehnerUnitGL N d M hM hd) τ =
      (d : ℂ) ^ (k / 2) *
        f ⟨(d : ℂ) * τ, by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩ :=
  slash_atkinLehner_of_SL2Z_invariant hd hdN hM (by ext i j; simp [div_eq_inv_mul]) hk hf τ

/-- Any level-one modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ of even weight $k$ satisfies
$(f \mid_k w_d)(\tau) = d^{k/2} f(d \tau)$ under any determinant-one Atkin–Lehner matrix $w_d$. -/
theorem modularForm_levelOne_slash_atkinLehnerUnitGL {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    {k : ℤ} (hk : Even k) (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    ((f : ℍ → ℂ) ∣[k] atkinLehnerUnitGL N d M hM hd) τ =
      (d : ℂ) ^ (k / 2) *
        f ⟨(d : ℂ) * τ, by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩ :=
  slash_atkinLehnerUnitGL_of_SL2Z_invariant hd hdN hM hk
    (fun γ ↦ SlashInvariantFormClass.slash_action_eq f (mapGL ℝ γ) ⟨γ, rfl⟩) τ

/-- Any modular form $f \in M_k(\Gamma(1))$ of even weight $k$ satisfies
$(f \mid_k w_d)(\tau) = d^{k/2} f(d \tau)$ under any determinant-one Atkin–Lehner matrix $w_d$. -/
theorem modularForm_Gamma_one_slash_atkinLehnerUnitGL {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    {k : ℤ} (hk : Even k) (f : ModularForm (CongruenceSubgroup.Gamma 1) k) (τ : ℍ) :
    ((f : ℍ → ℂ) ∣[k] atkinLehnerUnitGL N d M hM hd) τ =
      (d : ℂ) ^ (k / 2) *
        f ⟨(d : ℂ) * τ, by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩ :=
  slash_atkinLehnerUnitGL_of_SL2Z_invariant hd hdN hM hk
    (fun γ ↦ SlashInvariantFormClass.slash_action_eq f (mapGL ℝ γ)
      (CongruenceSubgroup.Gamma_one_coe_eq_SL.symm ▸ ⟨γ, rfl⟩)) τ

/-- For even $k \ge 3$ and any determinant-one Atkin–Lehner matrix $w_d$,
$(E_k \mid_k w_d)(\tau) = d^{k/2} E_k(d \tau)$. -/
theorem E_slash_atkinLehnerUnitGL {N d k : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    (hk : 3 ≤ k) (hk2 : Even k) (τ : ℍ) :
    ((E hk : ℍ → ℂ) ∣[(k : ℤ)] atkinLehnerUnitGL N d M hM hd) τ =
      (d : ℂ) ^ (k / 2) *
        E hk ⟨(d : ℂ) * τ,
          by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩ := by
  have hkZ : Even (k : ℤ) := by
    obtain ⟨r, rfl⟩ := hk2
    exact ⟨r, by push_cast; rfl⟩
  rw [modularForm_levelOne_slash_atkinLehnerUnitGL hd hdN hM hkZ (E hk) τ]
  have hdiv : ((k : ℤ) / 2) = ((k / 2 : ℕ) : ℤ) := by omega
  rw [hdiv, zpow_natCast]

/-- For $k \ge 3$ and any determinant-one Atkin–Lehner matrix $w_d$,
$(E_k^2 \mid_{2k} w_d)(\tau) = d^k E_k(d \tau)^2$. -/
theorem E_sq_slash_atkinLehnerUnitGL {N d k : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    (hk : 3 ≤ k) (τ : ℍ) :
    ((fun z : ℍ ↦ (E hk z) ^ 2) ∣[(2 * (k : ℤ))] atkinLehnerUnitGL N d M hM hd) τ =
      (d : ℂ) ^ k *
        (E hk ⟨(d : ℂ) * τ,
          by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩) ^ 2 := by
  have hinv : ∀ γ : SL(2, ℤ), (fun z : ℍ ↦ (E hk z) ^ 2) ∣[(2 * (k : ℤ))] γ =
      (fun z : ℍ ↦ (E hk z) ^ 2) := fun γ ↦ by
    change (⇑(E hk) ^ 2) ∣[(2 * (k : ℤ))] γ = (⇑(E hk) ^ 2)
    have h1 := ModularForm.zpow_slash_SL2 2 (k : ℤ) γ (E hk : ℍ → ℂ)
    have h2 : (E hk : ℍ → ℂ) ∣[(k : ℤ)] γ = (E hk : ℍ → ℂ) :=
      SlashInvariantFormClass.slash_action_eq (E hk) (mapGL ℝ γ) ⟨γ, rfl⟩
    simpa [h2] using h1
  have h := slash_atkinLehnerUnitGL_of_SL2Z_invariant hd hdN hM ⟨(k : ℤ), by ring⟩ hinv τ
  have hdiv : (2 * (k : ℤ)) / 2 = (k : ℤ) := by omega
  simpa [hdiv, zpow_natCast] using h

/-! #### $q$-expansion of scaled dilations $\tau \mapsto c \cdot f(d \tau)$ -/

private lemma periodic_const_mul_scale {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) {d : ℕ} (hd : 0 < d) (c : ℂ) :
    Function.Periodic
      ((fun τ : ℍ ↦
          c * f ⟨(d : ℂ) * τ,
            by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩) ∘
        UpperHalfPlane.ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have him0 : 0 < ((d : ℂ) * (τ : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos
  have him1 : 0 < ((d : ℂ) * (τ : ℂ) + (d : ℂ)).im := by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos
  have h1 : (⟨(d : ℂ) * ((1 : ℝ) +ᵥ τ : ℍ),
      by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) ((1 : ℝ) +ᵥ τ).im_pos⟩ : ℍ) =
      UpperHalfPlane.ofComplex ((d : ℂ) * (τ : ℂ) + (d : ℂ)) := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.ofComplex_apply_of_im_pos him1, UpperHalfPlane.coe_mk,
      UpperHalfPlane.coe_vadd]
    push_cast; ring
  have h2 : (⟨(d : ℂ) * τ, him0⟩ : ℍ) = UpperHalfPlane.ofComplex ((d : ℂ) * (τ : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him0]
  rw [h1, h2]
  congr 1
  simpa [Function.comp_apply] using hfper.nat_mul d ((d : ℂ) * (τ : ℂ))

private lemma mdifferentiable_const_mul_scale {f : ℍ → ℂ} (hfhol : MDiff f)
    {d : ℕ} (hd : 0 < d) (c : ℂ) :
    MDiff (fun τ : ℍ ↦
      c * f ⟨(d : ℂ) * τ,
        by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hscale : MDiff (fun τ : ℍ ↦ (TauCeti.scaleGL d • τ : ℍ)) :=
    UpperHalfPlane.mdifferentiable_smul TauCeti.val_det_scaleGL_pos
  have hcomp : MDiff (fun τ : ℍ ↦ f (TauCeti.scaleGL d • τ)) := hfhol.comp hscale
  have heq : (fun τ : ℍ ↦
      c * f ⟨(d : ℂ) * τ,
        by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩) =
      fun τ : ℍ ↦ c * f (TauCeti.scaleGL d • τ) := by
    ext τ
    congr 2
    exact (UpperHalfPlane.ext (TauCeti.coe_scaleGL_smul τ)).symm
  rw [heq]
  exact fun τ ↦ (mdifferentiableAt_const (c := c)).mul (hcomp τ)

private lemma isBoundedAtImInfty_const_mul_scale {f : ℍ → ℂ}
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) {d : ℕ} (hd : 0 < d) (c : ℂ) :
    UpperHalfPlane.IsBoundedAtImInfty
      (fun τ : ℍ ↦
        c * f ⟨(d : ℂ) * τ,
          by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩) := by
  have : NeZero d := ⟨hd.ne'⟩
  have htend : Tendsto (fun τ : ℍ ↦ (TauCeti.scaleGL d • τ : ℍ)) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    have hfun : (UpperHalfPlane.im ∘ fun τ : ℍ ↦ (TauCeti.scaleGL d • τ : ℍ)) =
        fun τ : ℍ ↦ (d : ℝ) * τ.im := by
      ext τ
      change ((TauCeti.scaleGL d • τ : ℍ) : ℂ).im = (d : ℝ) * (τ : ℂ).im
      rw [TauCeti.coe_scaleGL_smul, ← Complex.ofReal_natCast, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hfun]
    exact (Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hd) tendsto_id).comp
      Filter.tendsto_comap
  have hcomp : UpperHalfPlane.IsBoundedAtImInfty (fun τ : ℍ ↦ f (TauCeti.scaleGL d • τ)) :=
    hfbdd.comp_tendsto htend
  have heq : (fun τ : ℍ ↦
      c * f ⟨(d : ℂ) * τ,
        by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩) =
      fun τ : ℍ ↦ c * f (TauCeti.scaleGL d • τ) := by
    ext τ
    congr 2
    exact (UpperHalfPlane.ext (TauCeti.coe_scaleGL_smul τ)).symm
  rw [heq]
  exact hcomp.const_smul_left c

/-- For any $1$-periodic holomorphic function $f : \mathbb{H} \to \mathbb{C}$ bounded at $i\infty$,
any integer $d > 0$, and any scalar $c \in \mathbb{C}$, the $q$-expansion of
$\tau \mapsto c \cdot f(d \tau)$ is $c \cdot (q\text{-expansion of } f)(q^d)$. -/
theorem qExpansion_const_mul_scale {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDiff f) (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f)
    {d : ℕ} (hd : 0 < d) (c : ℂ) :
    UpperHalfPlane.qExpansion 1
        (fun τ : ℍ ↦
          c * f ⟨(d : ℂ) * τ,
            by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩) =
      c • PowerSeries.subst (PowerSeries.X ^ d) (UpperHalfPlane.qExpansion 1 f) := by
  have hana := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (periodic_const_mul_scale hfper hd c) (mdifferentiable_const_mul_scale hfhol hd c)
    (isBoundedAtImInfty_const_mul_scale hfbdd hd c)
  rw [← PowerSeries.expand_apply d hd.ne']
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦
        (c • (UpperHalfPlane.qExpansion 1 f).expand d hd.ne').coeff m •
          Function.Periodic.qParam 1 (τ : ℂ) ^ m)
        (c * f ⟨(d : ℂ) * τ,
          by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩) := by
    intro τ
    have h1 := (UpperHalfPlane.hasSum_qExpansion one_pos hfper hfhol hfbdd
      ⟨(d : ℂ) * τ,
        by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩).mul_left c
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ hd.ne') ?_).mp ?_
    · intro m hm
      have hndvd : ¬ d ∣ m := fun ⟨j, hj⟩ ↦ hm ⟨j, hj.symm⟩
      simp [PowerSeries.coeff_expand_of_not_dvd _ hd.ne' _ hndvd]
    · refine h1.congr_fun fun m ↦ ?_
      have hq : Function.Periodic.qParam 1 ((d : ℂ) * (τ : ℂ)) =
          Function.Periodic.qParam 1 (τ : ℂ) ^ d := by
        simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      simp only [Function.comp_apply, map_smul, smul_eq_mul, PowerSeries.coeff_expand_mul,
        pow_mul, ← hq, mul_assoc]
  exact PowerSeries.ext fun m ↦ qExpansion_coeff_unique_fun hana hsum m

/-- Coefficient formula for the $q$-expansion of $\tau \mapsto c \cdot f(d \tau)$:
the $m$-th coefficient is $c \cdot a_{m/d}(f)$ if $d \mid m$ and $0$ otherwise. -/
theorem qExpansion_const_mul_scale_coeff {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDiff f) (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f)
    {d : ℕ} (hd : 0 < d) (c : ℂ) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1
        (fun τ : ℍ ↦
          c * f ⟨(d : ℂ) * τ,
            by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩)).coeff m =
      if d ∣ m then c * (UpperHalfPlane.qExpansion 1 f).coeff (m / d) else 0 := by
  rw [qExpansion_const_mul_scale hfper hfhol hfbdd hd c,
    ← PowerSeries.expand_apply d hd.ne', map_smul, smul_eq_mul, PowerSeries.coeff_expand]
  split_ifs <;> simp

/-- For a level-one modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$, integer $d > 0$, and
exponent $r \in \mathbb{Z}$, the $q$-expansion of $\tau \mapsto d^r f(d \tau)$ is
$d^r \cdot (q\text{-expansion of } f)(q^d)$. -/
theorem qExpansion_pow_mul_scale_levelOne {k : ℤ} (f : ModularForm 𝒮ℒ k)
    {d : ℕ} (hd : 0 < d) (r : ℤ) :
    UpperHalfPlane.qExpansion 1
        (fun τ : ℍ ↦
          (d : ℂ) ^ r * f ⟨(d : ℂ) * τ,
            by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩) =
      ((d : ℂ) ^ r) • PowerSeries.subst (PowerSeries.X ^ d) (UpperHalfPlane.qExpansion 1 f) := by
  have : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  exact qExpansion_const_mul_scale
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hd ((d : ℂ) ^ r)

/-- Coefficient formula for the $q$-expansion of $\tau \mapsto d^r f(d \tau)$ for a level-one
modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem qExpansion_pow_mul_scale_levelOne_coeff {k : ℤ} (f : ModularForm 𝒮ℒ k)
    {d : ℕ} (hd : 0 < d) (r : ℤ) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1
        (fun τ : ℍ ↦
          (d : ℂ) ^ r * f ⟨(d : ℂ) * τ,
            by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩)).coeff m =
      if d ∣ m then (d : ℂ) ^ r * (UpperHalfPlane.qExpansion 1 f).coeff (m / d) else 0 := by
  rw [qExpansion_pow_mul_scale_levelOne f hd r, ← PowerSeries.expand_apply d hd.ne',
    map_smul, smul_eq_mul, PowerSeries.coeff_expand]
  split_ifs <;> simp

/-- The $q$-expansion of $f \mid_k w$ for a level-one modular form
$f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ of even weight $k$ and any determinant-one rescaled
Atkin–Lehner matrix $w = d^{-1/2} M$. -/
theorem qExpansion_slash_atkinLehner_of_SL2Z_invariant {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    {w : GL (Fin 2) ℝ} (hw : (w : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / Real.sqrt d) • M.map (Int.cast : ℤ → ℝ))
    {k : ℤ} (hk : Even k) (f : ModularForm 𝒮ℒ k) :
    UpperHalfPlane.qExpansion 1 ((f : ℍ → ℂ) ∣[k] w) =
      ((d : ℂ) ^ (k / 2)) •
        PowerSeries.subst (PowerSeries.X ^ d) (UpperHalfPlane.qExpansion 1 f) := by
  have heq : ((f : ℍ → ℂ) ∣[k] w) =
      fun τ : ℍ ↦
        (d : ℂ) ^ (k / 2) * f ⟨(d : ℂ) * τ,
          by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd) τ.im_pos⟩ :=
    funext fun τ ↦ slash_atkinLehner_of_SL2Z_invariant hd hdN hM hw hk
      (fun γ ↦ SlashInvariantFormClass.slash_action_eq f (mapGL ℝ γ) ⟨γ, rfl⟩) τ
  rw [heq]
  exact qExpansion_pow_mul_scale_levelOne f hd (k / 2)

/-- The $q$-expansion of $f \mid_k w_d$ for a level-one modular form
$f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ of even weight $k$ is
$d^{k/2} \cdot (q\text{-expansion of } f)(q^d)$. -/
theorem qExpansion_slash_atkinLehnerUnitGL {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    {k : ℤ} (hk : Even k) (f : ModularForm 𝒮ℒ k) :
    UpperHalfPlane.qExpansion 1 ((f : ℍ → ℂ) ∣[k] atkinLehnerUnitGL N d M hM hd) =
      ((d : ℂ) ^ (k / 2)) •
        PowerSeries.subst (PowerSeries.X ^ d) (UpperHalfPlane.qExpansion 1 f) :=
  qExpansion_slash_atkinLehner_of_SL2Z_invariant hd hdN hM (by ext i j; simp [div_eq_inv_mul]) hk f

/-- Coefficient formula for the $q$-expansion of $f \mid_k w_d$ for a level-one modular form
$f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ of even weight $k$. -/
theorem qExpansion_slash_atkinLehnerUnitGL_coeff {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    {k : ℤ} (hk : Even k) (f : ModularForm 𝒮ℒ k) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 ((f : ℍ → ℂ) ∣[k] atkinLehnerUnitGL N d M hM hd)).coeff m =
      if d ∣ m then (d : ℂ) ^ (k / 2) * (UpperHalfPlane.qExpansion 1 f).coeff (m / d) else 0 := by
  rw [qExpansion_slash_atkinLehnerUnitGL hd hdN hM hk f, ← PowerSeries.expand_apply d hd.ne',
    map_smul, smul_eq_mul, PowerSeries.coeff_expand]
  split_ifs <;> simp

/-- Explicit $q$-expansion coefficients of $E_k \mid_k w_d$ in terms of
`ModularForm.eisensteinCoeffRat`. -/
theorem qExpansion_E_slash_atkinLehnerUnitGL_coeff {N d k : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M)
    (hk : 3 ≤ k) (hk2 : Even k) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 ((E hk : ℍ → ℂ) ∣[(k : ℤ)] atkinLehnerUnitGL N d M hM hd)).coeff
        m =
      if d ∣ m then (d : ℂ) ^ (k / 2) * (eisensteinCoeffRat k (m / d) : ℂ) else 0 := by
  have hkZ : Even (k : ℤ) := by
    obtain ⟨r, rfl⟩ := hk2
    exact ⟨r, by push_cast; rfl⟩
  rw [qExpansion_slash_atkinLehnerUnitGL_coeff hd hdN hM hkZ (E hk) m,
    qExpansion_E_coeff_eq_ratCast hk hk2 (m / d)]
  have hdiv : ((k : ℤ) / 2) = ((k / 2 : ℕ) : ℤ) := by omega
  rw [hdiv, zpow_natCast]

/-! #### Multiplicative Hall-divisor product identity -/

private lemma map_prodPrimePow_of_multiplicative {R : Type*} [CommSemiring R] (N : ℕ)
    {g : ℕ → R} (hg1 : g 1 = 1) (hgmul : ∀ a b, Nat.Coprime a b → g (a * b) = g a * g b)
    (t : Finset ℕ) :
    g (TauCeti.Nat.prodPrimePow N t) = ∏ p ∈ t, g (p ^ N.factorization p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hg1]
  | @insert q s hq ih =>
    rw [TauCeti.Nat.prodPrimePow_insert hq, Finset.prod_insert hq,
      hgmul _ _ (TauCeti.Nat.coprime_primePow_prodPrimePow hq), ih]

/-- **Hall-divisor product identity**: for any positive integer $N$ and any multiplicative function
$g : \mathbb{N} \to R$ into a commutative semiring $R$, the sum of $g(d)$ over all Hall (exact)
divisors $d \parallel N$ factors as $\prod_{p \mid N} (1 + g(p^{v_p(N)}))$. -/
theorem sum_hallDivisors_eq_prod {R : Type*} [CommSemiring R] {N : ℕ} (hN : 0 < N)
    {g : ℕ → R} (hg1 : g 1 = 1) (hgmul : ∀ a b, Nat.Coprime a b → g (a * b) = g a * g b) :
    ∑ d ∈ N.divisors.filter (fun d ↦ Nat.Coprime d (N / d)), g d =
      ∏ p ∈ N.primeFactors, (1 + g (p ^ N.factorization p)) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun d _ ↦ d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Finset.mem_powerset.mpr
      (TauCeti.Nat.IsExactDivisor.primeFactors_subset ⟨hd.1.1, hd.2⟩)
  · intro d₁ hd₁ d₂ hd₂ hEq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    have he₁ : d₁ ∥ N := ⟨hd₁.1.1, hd₁.2⟩
    have he₂ : d₂ ∥ N := ⟨hd₂.1.1, hd₂.2⟩
    rw [← he₁.prodPrimePow_primeFactors, ← he₂.prodPrimePow_primeFactors, hEq]
  · intro t ht
    have hsub : t ⊆ N.primeFactors := Finset.mem_powerset.mp ht
    have hex : TauCeti.Nat.prodPrimePow N t ∥ N := TauCeti.Nat.isExactDivisor_prodPrimePow
    refine ⟨TauCeti.Nat.prodPrimePow N t, ?_, ?_⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hex.dvd, hN.ne'⟩, hex.coprime⟩
    · rw [TauCeti.Nat.primeFactors_prodPrimePow, Finset.inter_eq_left.mpr hsub]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hex : d ∥ N := ⟨hd.1.1, hd.2⟩
    rw [← map_prodPrimePow_of_multiplicative N hg1 hgmul, hex.prodPrimePow_primeFactors]

/-- Specialization of `ModularForm.sum_hallDivisors_eq_prod` to powers $d \mapsto (d : R)^r$. -/
theorem sum_hallDivisors_pow_eq_prod {R : Type*} [CommSemiring R] {N : ℕ} (hN : 0 < N) (r : ℕ) :
    ∑ d ∈ N.divisors.filter (fun d ↦ Nat.Coprime d (N / d)), (d : R) ^ r =
      ∏ p ∈ N.primeFactors, (1 + ((p ^ N.factorization p : ℕ) : R) ^ r) :=
  sum_hallDivisors_eq_prod hN (by simp) (fun a b _ ↦ by push_cast; rw [mul_pow])

/-- For any positive integer $N$ and prime $p$, the sum of $d^{p-1}$ over Hall divisors
$d \parallel N$ equals $2^{\omega_p(N)}$ in $\mathbb{Z}/p\mathbb{Z}$, where $\omega_p(N)$ is the
number of prime factors of $N$ distinct from $p$. -/
theorem sum_hallDivisors_pow_sub_one_zmod {N p : ℕ} (hN : 0 < N) (hp : p.Prime) :
    ∑ d ∈ N.divisors.filter (fun d ↦ Nat.Coprime d (N / d)), (d : ZMod p) ^ (p - 1) =
      (2 : ZMod p) ^ (N.primeFactors.erase p).card := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sum_hallDivisors_pow_eq_prod (R := ZMod p) hN (p - 1)]
  have hterm : ∀ q ∈ N.primeFactors,
      (1 + ((q ^ N.factorization q : ℕ) : ZMod p) ^ (p - 1)) = if q = p then 1 else 2 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    split_ifs with hqp
    · subst hqp
      have hpos : 0 < N.factorization q :=
        Nat.Prime.factorization_pos_of_dvd hq_prime hN.ne' hq_dvd
      have hzero : ((q ^ N.factorization q : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self q hpos.ne')
      rw [hzero, zero_pow (Nat.sub_ne_zero_of_lt hq_prime.one_lt), add_zero]
    · have hne : ((q ^ N.factorization q : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdiv
        exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hdiv)).symm
      rw [ZMod.pow_card_sub_one_eq_one hne]
      norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const, Finset.filter_ne']

private lemma le_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) : m ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [h1, pow_succ]
    omega

/-- For any positive integer $N$ and any $m \ge 2$, the sum of $d^{2^{m-1}}$ over Hall divisors
$d \parallel N$ equals $2^{\omega_2(N)}$ in $\mathbb{Z}/2^m\mathbb{Z}$, where $\omega_2(N)$ is the
number of odd prime factors of $N$. -/
theorem sum_hallDivisors_pow_two_pow_zmod {N m : ℕ} (hN : 0 < N) (hm : 2 ≤ m) :
    ∑ d ∈ N.divisors.filter (fun d ↦ Nat.Coprime d (N / d)),
        (d : ZMod (2 ^ m)) ^ (2 ^ (m - 1)) =
      (2 : ZMod (2 ^ m)) ^ (N.primeFactors.erase 2).card := by
  rw [sum_hallDivisors_pow_eq_prod (R := ZMod (2 ^ m)) hN (2 ^ (m - 1))]
  have hterm : ∀ q ∈ N.primeFactors,
      (1 + ((q ^ N.factorization q : ℕ) : ZMod (2 ^ m)) ^ (2 ^ (m - 1))) =
        if q = 2 then 1 else 2 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    split_ifs with hq2
    · subst hq2
      have hpos : 1 ≤ N.factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hN.ne' hq_dvd
      have hdiv : 2 ^ m ∣ (2 ^ N.factorization 2) ^ (2 ^ (m - 1)) := by
        rw [← pow_mul]
        exact Nat.pow_dvd_pow 2 ((le_two_pow_sub_one hm).trans (Nat.le_mul_of_pos_left _ hpos))
      have hzero : ((2 ^ N.factorization 2 : ℕ) : ZMod (2 ^ m)) ^ (2 ^ (m - 1)) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact hdiv
      rw [hzero, add_zero]
    · have hcop : Nat.Coprime (q ^ N.factorization q) (2 ^ m) :=
        ((Nat.coprime_primes hq_prime Nat.prime_two).mpr hq2).pow _ _
      have htot : Nat.totient (2 ^ m) = 2 ^ (m - 1) := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; norm_num
      have hone : ((q ^ N.factorization q : ℕ) : ZMod (2 ^ m)) ^ (2 ^ (m - 1)) = 1 := by
        rw [← htot]
        obtain ⟨u, hu'⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hcop
        rw [← hu', ← Units.val_pow_eq_pow_val, ZMod.pow_totient u, Units.val_one]
      rw [hone]; norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const, Finset.filter_ne']

/-- For any positive integer $N$, prime $p$, and multiplicative function $\chi : \mathbb{N} \to
\mathbb{Z}/p\mathbb{Z}$, the weighted Hall-divisor sum $\sum_{d \parallel N} \chi(d) d^{\lfloor
p/2 \rfloor}$ factors into Legendre-symbol factors
$\prod_{q \mid N} \bigl(1 + \chi(q^{v_q(N)}) \bigl(\frac{q^{v_q(N)}}{p}\bigr)\bigr)$. -/
theorem sum_hallDivisors_mul_pow_half_zmod {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    {χ : ℕ → ZMod p} (hχ1 : χ 1 = 1)
    (hχmul : ∀ a b, Nat.Coprime a b → χ (a * b) = χ a * χ b) :
    ∑ d ∈ N.divisors.filter (fun d ↦ Nat.Coprime d (N / d)), χ d * (d : ZMod p) ^ (p / 2) =
      ∏ q ∈ N.primeFactors,
        (1 + χ (q ^ N.factorization q) * (legendreSym p (q ^ N.factorization q : ℕ) : ZMod p)) := by
  rw [sum_hallDivisors_eq_prod hN (by simp [hχ1])
    (fun a b hab ↦ by rw [hχmul a b hab, Nat.cast_mul, mul_pow]; ring)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [legendreSym.eq_pow, Int.cast_natCast]

/-- Unweighted Legendre-symbol specialization ($\chi = 1$) of
`ModularForm.sum_hallDivisors_mul_pow_half_zmod`. -/
theorem sum_hallDivisors_pow_half_zmod {N p : ℕ} [Fact p.Prime] (hN : 0 < N) :
    ∑ d ∈ N.divisors.filter (fun d ↦ Nat.Coprime d (N / d)), (d : ZMod p) ^ (p / 2) =
      ∏ q ∈ N.primeFactors, (1 + (legendreSym p (q ^ N.factorization q : ℕ) : ZMod p)) := by
  simpa using sum_hallDivisors_mul_pow_half_zmod (p := p) hN (χ := fun _ ↦ (1 : ZMod p))
    rfl (fun _ _ _ ↦ by simp)

end AtkinLehnerLevelOne

/-! ### 4. Concrete evaluations and non-vacuity sanity checks -/

section SanityChecks

/-- The $q^1$-coefficient of $E_4$ is $240$. -/
theorem eisensteinCoeffRat_four_one : eisensteinCoeffRat 4 1 = 240 := by
  rw [eisensteinCoeffRat_four]; norm_num [ArithmeticFunction.sigma_apply]

/-- The $q^2$-coefficient of $E_4$ is $2160$. -/
theorem eisensteinCoeffRat_four_two : eisensteinCoeffRat 4 2 = 2160 := by
  rw [eisensteinCoeffRat_four]
  have hσ : ArithmeticFunction.sigma 3 2 = 9 := by rw [ArithmeticFunction.sigma_apply]; decide
  rw [hσ]; norm_num

/-- The $q^1$-coefficient of $E_6$ is $-504$. -/
theorem eisensteinCoeffRat_six_one : eisensteinCoeffRat 6 1 = -504 := by
  rw [eisensteinCoeffRat_six]; norm_num [ArithmeticFunction.sigma_apply]

/-- The $q^2$-coefficient of $E_6$ is $-16632$. -/
theorem eisensteinCoeffRat_six_two : eisensteinCoeffRat 6 2 = -16632 := by
  rw [eisensteinCoeffRat_six]
  have hσ : ArithmeticFunction.sigma 5 2 = 33 := by rw [ArithmeticFunction.sigma_apply]; decide
  rw [hσ]; norm_num

/-- The $q^1$-coefficient of $E_8$ is $480$. -/
theorem eisensteinCoeffRat_eight_one : eisensteinCoeffRat 8 1 = 480 := by
  rw [eisensteinCoeffRat_eight]; norm_num [ArithmeticFunction.sigma_apply]

/-- The $q^2$-coefficient of $E_8$ is $61920$. -/
theorem eisensteinCoeffRat_eight_two : eisensteinCoeffRat 8 2 = 61920 := by
  rw [eisensteinCoeffRat_eight]
  have hσ : ArithmeticFunction.sigma 7 2 = 129 := by rw [ArithmeticFunction.sigma_apply]; decide
  rw [hσ]; norm_num

/-- Non-vacuity check for the Atkin–Lehner slash $q$-expansion: under the Fricke matrix at
level $6$, the $q^6$-coefficient of $E_4 \mid_4 w_6$ is $6^2 \cdot 240 = 8640$. -/
theorem qExpansion_E_four_slash_fricke_six_coeff_six :
    let M : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 6 else 0
    have hM : TauCeti.IsAtkinLehnerMatrix 6 6 M :=
      ⟨by simp [M], by simp [M], by simp [M], by rw [Matrix.det_fin_two]; simp [M]⟩
    (UpperHalfPlane.qExpansion 1
        ((E (by decide : 3 ≤ 4) : ℍ → ℂ) ∣[(4 : ℤ)] atkinLehnerUnitGL 6 6 M hM (by decide))).coeff
        6 = 8640 := by
  intro M hM
  have h := qExpansion_E_slash_atkinLehnerUnitGL_coeff (N := 6) (d := 6) (k := 4)
    (by decide) dvd_rfl hM (by decide) (by decide) 6
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, h]
  simp only [dvd_rfl, ↓reduceIte, Nat.div_self (by decide : 0 < 6), eisensteinCoeffRat_four_one]
  norm_num

/-- Hall-divisor sum check for $N = 6$: $\sum_{d \parallel 6} d^2 = (1 + 2^2)(1 + 3^2) = 50$. -/
theorem sum_hallDivisors_six_sq :
    ∑ d ∈ (6 : ℕ).divisors.filter (fun d ↦ Nat.Coprime d (6 / d)), (d : ℤ) ^ 2 = 50 := by
  decide

/-- Hall-divisor sum check for non-squarefree $N = 12$:
$\sum_{d \parallel 12} d = 1 + 3 + 4 + 12 = (1 + 2^2)(1 + 3) = 20$. -/
theorem sum_hallDivisors_twelve_id :
    ∑ d ∈ (12 : ℕ).divisors.filter (fun d ↦ Nat.Coprime d (12 / d)), (d : ℤ) = 20 := by
  decide

/-- Hall-divisor congruence check for $N = 14$ and $p = 5$:
$\sum_{d \parallel 14} d^4 = 2^{\omega_5(14)} = 4$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem sum_hallDivisors_fourteen_pow_sub_one_zmod_five :
    ∑ d ∈ (14 : ℕ).divisors.filter (fun d ↦ Nat.Coprime d (14 / d)), (d : ZMod 5) ^ 4 = 4 := by
  have h := sum_hallDivisors_pow_sub_one_zmod (N := 14) (p := 5) (by decide) (by decide)
  have hpf : (14 : ℕ).primeFactors = {2, 7} := by
    rw [show (14 : ℕ) = 2 * 7 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors (by decide : Nat.Prime 7)]
    rfl
  have hcard : ((14 : ℕ).primeFactors.erase 5).card = 2 := by rw [hpf]; decide
  rw [hcard] at h
  exact h.trans (by decide)

end SanityChecks

end ModularForm
