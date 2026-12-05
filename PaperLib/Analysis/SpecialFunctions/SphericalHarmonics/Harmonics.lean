module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical Spherical Harmonics and Angular Ladder Derivatives

Defines the normalization factor `SphericalHarmonic.normFactor`, Condon–Shortley
(`SphericalHarmonic.sphericalHarmonic`) and unsigned (`SphericalHarmonic.sphericalHarmonicUnsigned`)
complex spherical harmonics with phase bridges and conjugation symmetries, real and imaginary
components `SphericalHarmonic.sphericalHarmonicRe` / `SphericalHarmonic.sphericalHarmonicIm`, the
$(N + 1)^2$ mode count and $N = 2$ real basis `SphericalHarmonic.realBasisN2`, azimuthal
derivatives with exact $N = 2$ closure, polar ladder derivatives on $(0, \pi)$, and unconditional
non-band-limitedness of $\partial_\phi Y_1^1$.

## Main declarations

* `SphericalHarmonic.normFactor`, `SphericalHarmonic.sphericalHarmonic`,
  `SphericalHarmonic.sphericalHarmonicUnsigned`, `SphericalHarmonic.star_sphericalHarmonic_neg`,
  `SphericalHarmonic.star_sphericalHarmonicUnsigned_neg`,
  `SphericalHarmonic.sphericalHarmonic_one_one_ne_star_neg`.
* `SphericalHarmonic.sphericalHarmonicRe`, `SphericalHarmonic.sphericalHarmonicIm`,
  `SphericalHarmonic.sum_two_mul_add_one_eq_sq`, `SphericalHarmonic.realBasisN2`,
  `SphericalHarmonic.deriv_sum_realBasisN2_theta`.
* `SphericalHarmonic.hasDerivAt_sphericalHarmonic_theta`,
  `SphericalHarmonic.hasDerivAt_sphericalHarmonic_phi`,
  `SphericalHarmonic.hasDerivAt_sphericalHarmonicRe_phi`,
  `SphericalHarmonic.hasDerivAt_sphericalHarmonicIm_phi`,
  `SphericalHarmonic.hasDerivAt_sphericalHarmonicUnsigned_phi`,
  `SphericalHarmonic.not_exists_finset_sum_eq_deriv_phi_one_one`.
-/

@[expose] public section

noncomputable section

open scoped Real Topology

namespace SphericalHarmonic

-- ## Normalization factor

/-- Spherical harmonic normalization constant
$\sqrt{\frac{(2n + 1)(n - m)!}{4\pi (n + m)!}}$ for $|m| \le n$, and $0$ for $|m| > n$. -/
def normFactor (n : ℕ) (m : ℤ) : ℝ :=
  if |m| ≤ (n : ℤ) then
    Real.sqrt (((2 * (n : ℝ) + 1) * ((n - m).toNat.factorial : ℝ)) /
      (4 * π * ((n + m).toNat.factorial : ℝ)))
  else 0

lemma normFactor_def (n : ℕ) (m : ℤ) :
    normFactor n m = if |m| ≤ (n : ℤ) then
      Real.sqrt (((2 * (n : ℝ) + 1) * ((n - m).toNat.factorial : ℝ)) /
        (4 * π * ((n + m).toNat.factorial : ℝ)))
    else 0 := rfl

/-- Explicit square-root formula for `SphericalHarmonic.normFactor` when `|m| ≤ n`. -/
theorem normFactor_of_abs_le {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) :
    normFactor n m = Real.sqrt (((2 * (n : ℝ) + 1) * ((n - m).toNat.factorial : ℝ)) /
      (4 * π * ((n + m).toNat.factorial : ℝ))) := by simp only [normFactor_def, hm, ↓reduceIte]

@[simp, grind =] theorem normFactor_eq_zero_of_lt {n : ℕ} {m : ℤ} (hm : m < -(n : ℤ)) :
    normFactor n m = 0 := by
  simp only [normFactor_def, show ¬|m| ≤ (n : ℤ) by rw [abs_le]; omega, ↓reduceIte]

@[simp, grind =] theorem normFactor_eq_zero_of_gt {n : ℕ} {m : ℤ} (hm : (n : ℤ) < m) :
    normFactor n m = 0 := by
  simp only [normFactor_def, show ¬|m| ≤ (n : ℤ) by rw [abs_le]; omega, ↓reduceIte]

/-- Strict positivity of `SphericalHarmonic.normFactor` for `|m| ≤ n`. -/
theorem normFactor_pos {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) : 0 < normFactor n m := by
  rw [normFactor_of_abs_le hm]
  exact Real.sqrt_pos.mpr (div_pos
    (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))))

/-- Nonnegativity of `SphericalHarmonic.normFactor` for all `n : ℕ` and `m : ℤ`. -/
theorem normFactor_nonneg (n : ℕ) (m : ℤ) : 0 ≤ normFactor n m := by
  rw [normFactor_def]; split_ifs <;> positivity

@[simp, grind =] theorem normFactor_zero_right (n : ℕ) :
    normFactor n 0 = Real.sqrt ((2 * (n : ℝ) + 1) / (4 * π)) := by
  rw [normFactor_of_abs_le (by simp)]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  congr 1; simp only [sub_zero, add_zero, Int.toNat_natCast]; field_simp [hfac]

/-- Ratio identity between `normFactor n (-k)` and `normFactor n k` for `k ≤ n`. -/
theorem normFactor_neg_mul_factorial_ratio {n k : ℕ} (hk : k ≤ n) :
    normFactor n (-(k : ℤ)) * (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) =
      normFactor n (k : ℤ) := by
  have hle : |(k : ℤ)| ≤ (n : ℤ) := by rw [abs_le]; omega
  rw [normFactor_of_abs_le (by rwa [abs_neg]), normFactor_of_abs_le hle,
    show ((n : ℤ) - -(k : ℤ)).toNat = n + k by omega,
    show ((n : ℤ) + -(k : ℤ)).toNat = n - k by omega,
    show ((n : ℤ) - (k : ℤ)).toNat = n - k by omega,
    show ((n : ℤ) + (k : ℤ)).toNat = n + k by omega]
  have hf1 : (0 : ℝ) < ((n - k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2 : (0 : ℝ) < ((n + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [← Real.sqrt_sq (div_nonneg hf1.le hf2.le), ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp [hf1.ne', hf2.ne']

/-- Ladder relation `normFactor n m = √((n - m)(n + m + 1)) * normFactor n (m + 1)`. -/
theorem normFactor_ladder {n : ℕ} {m : ℤ} (hm1 : -(n : ℤ) ≤ m) (hm2 : m < (n : ℤ)) :
    normFactor n m =
      Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) * normFactor n (m + 1) := by
  rw [normFactor_of_abs_le (abs_le.mpr ⟨hm1, hm2.le⟩),
    normFactor_of_abs_le (abs_le.mpr ⟨by omega, by omega⟩)]
  have h1 : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm2.le
    linarith
  have h2 : (0 : ℝ) < (n : ℝ) + (m : ℝ) + 1 := by
    have : -(n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  rw [← Real.sqrt_mul (mul_nonneg h1 h2.le)]; congr 1
  rw [show ((n : ℤ) - m).toNat = ((n : ℤ) - (m + 1)).toNat + 1 by omega,
    show ((n : ℤ) + (m + 1)).toNat = ((n : ℤ) + m).toNat + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ]
  have hc1 : (((n : ℤ) - (m + 1)).toNat : ℝ) + 1 = (n : ℝ) - (m : ℝ) := by
    exact_mod_cast (show ((((n : ℤ) - (m + 1)).toNat : ℤ) + 1) = (n : ℤ) - m by omega)
  have hc2 : (((n : ℤ) + m).toNat : ℝ) + 1 = (n : ℝ) + (m : ℝ) + 1 := by
    exact_mod_cast (show ((((n : ℤ) + m).toNat : ℤ) + 1) = (n : ℤ) + m + 1 by omega)
  have hf1 : (((n : ℤ) + m).toNat.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi : (4 * π : ℝ) ≠ 0 := by positivity
  push_cast; rw [hc1, hc2]; field_simp [hf1, hpi, h2.ne']

-- ## Complex spherical harmonics (Condon–Shortley and unsigned)

/-- Condon–Shortley complex spherical harmonic
$Y_n^m(\theta, \phi) = c_n^m P_n^m(\cos\phi) e^{i m \theta}$. -/
def sphericalHarmonic (n : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  ((normFactor n m * Real.assocLegendre n m (Real.cos φ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))

/-- Unsigned (Ferrers) complex spherical harmonic
$\tilde{Y}_n^m(\theta, \phi) = c_n^m P_{n, \mathrm{uns}}^m(\cos\phi) e^{i m \theta}$. -/
def sphericalHarmonicUnsigned (n : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  ((normFactor n m * Real.assocLegendreUnsigned n m (Real.cos φ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))

lemma sphericalHarmonic_def (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonic n m θ φ = ((normFactor n m * Real.assocLegendre n m (Real.cos φ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := rfl

lemma sphericalHarmonicUnsigned_def (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicUnsigned n m θ φ =
      ((normFactor n m * Real.assocLegendreUnsigned n m (Real.cos φ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := rfl

@[simp, grind =] theorem sphericalHarmonic_eq_zero_of_lt {n : ℕ} {m : ℤ}
    (hm : m < -(n : ℤ)) (θ φ : ℝ) : sphericalHarmonic n m θ φ = 0 := by
  simp [sphericalHarmonic_def, hm]

@[simp, grind =] theorem sphericalHarmonic_eq_zero_of_gt {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) (θ φ : ℝ) : sphericalHarmonic n m θ φ = 0 := by
  simp [sphericalHarmonic_def, hm]

@[simp, grind =] theorem sphericalHarmonicUnsigned_eq_zero_of_lt {n : ℕ} {m : ℤ}
    (hm : m < -(n : ℤ)) (θ φ : ℝ) : sphericalHarmonicUnsigned n m θ φ = 0 := by
  simp [sphericalHarmonicUnsigned_def, hm]

@[simp, grind =] theorem sphericalHarmonicUnsigned_eq_zero_of_gt {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) (θ φ : ℝ) : sphericalHarmonicUnsigned n m θ φ = 0 := by
  simp [sphericalHarmonicUnsigned_def, hm]

/-- Exact Condon–Shortley phase bridge for `0 ≤ m`:
$Y_n^m(\theta, \phi) = (-1)^m \tilde{Y}_n^m(\theta, \phi)$. -/
theorem sphericalHarmonic_eq_neg_one_pow_mul_unsigned (n : ℕ) {m : ℤ} (hm : 0 ≤ m) (θ φ : ℝ) :
    sphericalHarmonic n m θ φ = (-1 : ℂ) ^ m.toNat * sphericalHarmonicUnsigned n m θ φ := by
  rw [sphericalHarmonic_def, sphericalHarmonicUnsigned_def,
    Real.assocLegendre_eq_neg_one_pow_mul_unsigned n hm]; push_cast; ring

/-- For `m ≤ 0`, Condon–Shortley and unsigned spherical harmonics coincide. -/
theorem sphericalHarmonic_eq_unsigned_of_nonpos (n : ℕ) {m : ℤ} (hm : m ≤ 0) (θ φ : ℝ) :
    sphericalHarmonic n m θ φ = sphericalHarmonicUnsigned n m θ φ := by
  rw [sphericalHarmonic_def, sphericalHarmonicUnsigned_def,
    Real.assocLegendre_eq_unsigned_of_nonpos n hm]

@[simp, grind =] theorem sphericalHarmonic_zero_right (n : ℕ) (θ φ : ℝ) :
    sphericalHarmonic n 0 θ φ =
      ((Real.sqrt ((2 * (n : ℝ) + 1) / (4 * π)) * (Polynomial.legendre n).eval (Real.cos φ) : ℝ) :
        ℂ) := by simp [sphericalHarmonic_def]

private lemma normFactor_mul_assocLegendreUnsigned_neg (n : ℕ) (m : ℤ) (x : ℝ) :
    normFactor n (-m) * Real.assocLegendreUnsigned n (-m) x =
      normFactor n m * Real.assocLegendreUnsigned n m x := by
  by_cases hle : |m| ≤ (n : ℤ)
  · have habs := abs_le.mp hle
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [Real.assocLegendreUnsigned_neg_order, ← mul_assoc,
        normFactor_neg_mul_factorial_ratio (by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
      rw [neg_neg, Real.assocLegendreUnsigned_neg_order, ← mul_assoc,
        normFactor_neg_mul_factorial_ratio (by omega)]
  · simp only [normFactor_def, hle, show ¬|-m| ≤ (n : ℤ) by rwa [abs_neg], ↓reduceIte, zero_mul]

private lemma normFactor_mul_assocLegendre_neg (n : ℕ) (m : ℤ) (x : ℝ) :
    normFactor n (-m) * Real.assocLegendre n (-m) x =
      (-1 : ℝ) ^ m * (normFactor n m * Real.assocLegendre n m x) := by
  by_cases hle : |m| ≤ (n : ℤ)
  · have habs := abs_le.mp hle
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [Real.assocLegendre_neg_order, zpow_natCast]
      linear_combination (-1 : ℝ) ^ k * Real.assocLegendre n (k : ℤ) x *
        normFactor_neg_mul_factorial_ratio (n := n) (k := k) (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
      rw [neg_neg, Real.assocLegendre_neg_order, zpow_neg, zpow_natCast]
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hinv : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k :=
        inv_eq_of_mul_eq_one_right hsq
      rw [hinv]
      linear_combination Real.assocLegendre n (k : ℤ) x *
        ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k *
          (normFactor_neg_mul_factorial_ratio (n := n) (k := k) (by omega)).symm +
          normFactor n (k : ℤ) * hsq.symm)
  · simp only [normFactor_def, hle, show ¬|-m| ≤ (n : ℤ) by rwa [abs_neg], ↓reduceIte, zero_mul,
      mul_zero]

private lemma star_exp_I_mul_intCast_mul (m : ℤ) (θ : ℝ) :
    star (Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Int.cast_neg, map_neg, map_intCast, Complex.conj_ofReal]; ring

/-- Exact self-conjugacy of unsigned complex spherical harmonics:
$\overline{\tilde{Y}_n^{-m}(\theta, \phi)} = \tilde{Y}_n^m(\theta, \phi)$. -/
theorem star_sphericalHarmonicUnsigned_neg (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    star (sphericalHarmonicUnsigned n (-m) θ φ) = sphericalHarmonicUnsigned n m θ φ := by
  rw [sphericalHarmonicUnsigned_def, sphericalHarmonicUnsigned_def, star_mul',
    star_exp_I_mul_intCast_mul, Complex.star_def, Complex.conj_ofReal,
    normFactor_mul_assocLegendreUnsigned_neg, mul_comm]

/-- Condon–Shortley conjugation symmetry:
$\overline{Y_n^{-m}(\theta, \phi)} = (-1)^m Y_n^m(\theta, \phi)$. -/
theorem star_sphericalHarmonic_neg (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    star (sphericalHarmonic n (-m) θ φ) = (-1 : ℂ) ^ m * sphericalHarmonic n m θ φ := by
  rw [sphericalHarmonic_def, sphericalHarmonic_def, star_mul', star_exp_I_mul_intCast_mul,
    Complex.star_def, Complex.conj_ofReal, normFactor_mul_assocLegendre_neg]
  push_cast; ring

/-- Phase-separation witness: $Y_1^1(0, \pi/2) \neq \overline{Y_1^{-1}(0, \pi/2)}$. -/
theorem sphericalHarmonic_one_one_ne_star_neg :
    sphericalHarmonic 1 1 0 (π / 2) ≠ star (sphericalHarmonic 1 (-1) 0 (π / 2)) := by
  rw [star_sphericalHarmonic_neg, zpow_one, neg_one_mul]; intro h
  have hzero : sphericalHarmonic 1 1 0 (π / 2) = 0 :=
    (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)
  rw [sphericalHarmonic_def, Real.assocLegendre_one_one_cos_pi_div_two] at hzero
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_neg,
    Complex.ofReal_eq_zero, neg_eq_zero] at hzero
  exact (normFactor_pos (n := 1) (m := 1) (by norm_num)).ne' hzero

-- ## Real and imaginary parts

/-- Real part $X_n^m(\theta, \phi) = \mathrm{Re}\,Y_n^m(\theta, \phi)$. -/
def sphericalHarmonicRe (n : ℕ) (m : ℤ) (θ φ : ℝ) : ℝ := (sphericalHarmonic n m θ φ).re

/-- Imaginary part $Z_n^m(\theta, \phi) = \mathrm{Im}\,Y_n^m(\theta, \phi)$. -/
def sphericalHarmonicIm (n : ℕ) (m : ℤ) (θ φ : ℝ) : ℝ := (sphericalHarmonic n m θ φ).im

lemma sphericalHarmonicRe_def (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicRe n m θ φ = (sphericalHarmonic n m θ φ).re := rfl

lemma sphericalHarmonicIm_def (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicIm n m θ φ = (sphericalHarmonic n m θ φ).im := rfl

/-- Explicit cosine formula for `SphericalHarmonic.sphericalHarmonicRe`. -/
theorem sphericalHarmonicRe_eq (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicRe n m θ φ =
      normFactor n m * Real.assocLegendre n m (Real.cos φ) * Real.cos ((m : ℝ) * θ) := by
  rw [sphericalHarmonicRe_def, sphericalHarmonic_def, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero,
    show Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Explicit sine formula for `SphericalHarmonic.sphericalHarmonicIm`. -/
theorem sphericalHarmonicIm_eq (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicIm n m θ φ =
      normFactor n m * Real.assocLegendre n m (Real.cos φ) * Real.sin ((m : ℝ) * θ) := by
  rw [sphericalHarmonicIm_def, sphericalHarmonic_def, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero,
    show Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

/-- Real-imaginary splitting $Y_n^m(\theta, \phi) = X_n^m(\theta, \phi) + i Z_n^m(\theta, \phi)$. -/
theorem sphericalHarmonic_eq_re_add_im (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonic n m θ φ =
      (sphericalHarmonicRe n m θ φ : ℂ) + Complex.I * (sphericalHarmonicIm n m θ φ : ℂ) := by
  rw [sphericalHarmonicRe_def, sphericalHarmonicIm_def, mul_comm Complex.I]
  exact (Complex.re_add_im (sphericalHarmonic n m θ φ)).symm

@[simp, grind =] theorem sphericalHarmonicRe_eq_zero_of_lt {n : ℕ} {m : ℤ}
    (hm : m < -(n : ℤ)) (θ φ : ℝ) : sphericalHarmonicRe n m θ φ = 0 := by
  simp [sphericalHarmonicRe_def, hm]

@[simp, grind =] theorem sphericalHarmonicRe_eq_zero_of_gt {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) (θ φ : ℝ) : sphericalHarmonicRe n m θ φ = 0 := by
  simp [sphericalHarmonicRe_def, hm]

@[simp, grind =] theorem sphericalHarmonicIm_eq_zero_of_lt {n : ℕ} {m : ℤ}
    (hm : m < -(n : ℤ)) (θ φ : ℝ) : sphericalHarmonicIm n m θ φ = 0 := by
  simp [sphericalHarmonicIm_def, hm]

@[simp, grind =] theorem sphericalHarmonicIm_eq_zero_of_gt {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) (θ φ : ℝ) : sphericalHarmonicIm n m θ φ = 0 := by
  simp [sphericalHarmonicIm_def, hm]

@[simp, grind =] theorem sphericalHarmonicRe_zero_right (n : ℕ) (θ φ : ℝ) :
    sphericalHarmonicRe n 0 θ φ =
      Real.sqrt ((2 * (n : ℝ) + 1) / (4 * π)) * (Polynomial.legendre n).eval (Real.cos φ) := by
  simp [sphericalHarmonicRe_eq]

@[simp, grind =] theorem sphericalHarmonicIm_zero_right (n : ℕ) (θ φ : ℝ) :
    sphericalHarmonicIm n 0 θ φ = 0 := by simp [sphericalHarmonicIm_eq]

/-- Negative-order reflection for real parts: $X_n^{-m} = (-1)^m X_n^m$. -/
theorem sphericalHarmonicRe_neg (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicRe n (-m) θ φ = (-1 : ℝ) ^ m * sphericalHarmonicRe n m θ φ := by
  rw [sphericalHarmonicRe_eq, sphericalHarmonicRe_eq, normFactor_mul_assocLegendre_neg]
  simp only [Int.cast_neg, neg_mul, Real.cos_neg]; ring

/-- Negative-order reflection for imaginary parts: $Z_n^{-m} = -(-1)^m Z_n^m$. -/
theorem sphericalHarmonicIm_neg (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicIm n (-m) θ φ = -((-1 : ℝ) ^ m * sphericalHarmonicIm n m θ φ) := by
  rw [sphericalHarmonicIm_eq, sphericalHarmonicIm_eq, normFactor_mul_assocLegendre_neg]
  simp only [Int.cast_neg, neg_mul, Real.sin_neg]; ring

-- ## Mode count and explicit N = 2 real basis

/-- Degree-$N$ spherical harmonic mode count: $\sum_{k=0}^N (2k + 1) = (N + 1)^2$. -/
theorem sum_two_mul_add_one_eq_sq (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (2 * k + 1) = (N + 1) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- Unnormalized real spherical harmonic basis for maximum degree $N = 2$ indexed by `Fin 9`:
$(Y_0^0, Z_1^1, Y_1^0, X_1^1, Z_2^2, Z_2^1, Y_2^0, X_2^1, X_2^2)$. -/
def realBasisN2 : Fin 9 → ℝ → ℝ → ℝ
  | ⟨0, _⟩ => sphericalHarmonicRe 0 0 | ⟨1, _⟩ => sphericalHarmonicIm 1 1
  | ⟨2, _⟩ => sphericalHarmonicRe 1 0 | ⟨3, _⟩ => sphericalHarmonicRe 1 1
  | ⟨4, _⟩ => sphericalHarmonicIm 2 2 | ⟨5, _⟩ => sphericalHarmonicIm 2 1
  | ⟨6, _⟩ => sphericalHarmonicRe 2 0 | ⟨7, _⟩ => sphericalHarmonicRe 2 1
  | ⟨8, _⟩ => sphericalHarmonicRe 2 2

@[simp, grind =] theorem realBasisN2_zero : realBasisN2 0 = sphericalHarmonicRe 0 0 := rfl

@[simp, grind =] theorem realBasisN2_one : realBasisN2 1 = sphericalHarmonicIm 1 1 := rfl

@[simp, grind =] theorem realBasisN2_two : realBasisN2 2 = sphericalHarmonicRe 1 0 := rfl

@[simp, grind =] theorem realBasisN2_three : realBasisN2 3 = sphericalHarmonicRe 1 1 := rfl

@[simp, grind =] theorem realBasisN2_four : realBasisN2 4 = sphericalHarmonicIm 2 2 := rfl

@[simp, grind =] theorem realBasisN2_five : realBasisN2 5 = sphericalHarmonicIm 2 1 := rfl

@[simp, grind =] theorem realBasisN2_six : realBasisN2 6 = sphericalHarmonicRe 2 0 := rfl

@[simp, grind =] theorem realBasisN2_seven : realBasisN2 7 = sphericalHarmonicRe 2 1 := rfl

@[simp, grind =] theorem realBasisN2_eight : realBasisN2 8 = sphericalHarmonicRe 2 2 := rfl

private lemma one_sub_cos_sq_rpow_half_eq_sin {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    (1 - Real.cos φ ^ 2) ^ (1 / 2 : ℝ) = Real.sin φ := by
  rw [show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hφ)]

private lemma normFactor_eq_sqrt {n : ℕ} {m : ℤ} {c : ℝ} (hm : |m| ≤ (n : ℤ))
    (hc : ((2 * (n : ℝ) + 1) * ((n - m).toNat.factorial : ℝ)) /
      (4 * π * ((n + m).toNat.factorial : ℝ)) = c) : normFactor n m = Real.sqrt c := by
  rw [normFactor_of_abs_le hm, hc]

theorem realBasisN2_zero_apply (θ φ : ℝ) : realBasisN2 0 θ φ = Real.sqrt (1 / (4 * π)) := by simp

theorem realBasisN2_one_apply (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    realBasisN2 1 θ φ = -Real.sqrt (3 / (8 * π)) * Real.sin φ * Real.sin θ := by
  rw [realBasisN2_one, sphericalHarmonicIm_eq,
    normFactor_eq_sqrt (c := 3 / (8 * π)) (by norm_num) (by norm_num [Nat.factorial]; ring),
    Real.assocLegendre_one_one, one_sub_cos_sq_rpow_half_eq_sin hφ]
  simp only [Int.cast_one, one_mul]; ring

theorem realBasisN2_two_apply (θ φ : ℝ) :
    realBasisN2 2 θ φ = Real.sqrt (3 / (4 * π)) * Real.cos φ := by
  simp only [realBasisN2_two, sphericalHarmonicRe_zero_right, Nat.cast_one, Polynomial.legendre_one,
    Polynomial.eval_X]; ring_nf

theorem realBasisN2_three_apply (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    realBasisN2 3 θ φ = -Real.sqrt (3 / (8 * π)) * Real.sin φ * Real.cos θ := by
  rw [realBasisN2_three, sphericalHarmonicRe_eq,
    normFactor_eq_sqrt (c := 3 / (8 * π)) (by norm_num) (by norm_num [Nat.factorial]; ring),
    Real.assocLegendre_one_one, one_sub_cos_sq_rpow_half_eq_sin hφ]
  simp only [Int.cast_one, one_mul]; ring

theorem realBasisN2_four_apply (θ φ : ℝ) :
    realBasisN2 4 θ φ = 3 * Real.sqrt (5 / (96 * π)) * Real.sin φ ^ 2 * Real.sin (2 * θ) := by
  rw [realBasisN2_four, sphericalHarmonicIm_eq,
    normFactor_eq_sqrt (c := 5 / (96 * π)) (by norm_num) (by norm_num [Nat.factorial]; ring),
    Real.assocLegendre_two_two,
    show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
  simp only [Int.cast_ofNat]; ring

theorem realBasisN2_five_apply (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    realBasisN2 5 θ φ = -3 * Real.sqrt (5 / (24 * π)) * Real.cos φ * Real.sin φ * Real.sin θ := by
  rw [realBasisN2_five, sphericalHarmonicIm_eq,
    normFactor_eq_sqrt (c := 5 / (24 * π)) (by norm_num) (by norm_num [Nat.factorial]; ring),
    Real.assocLegendre_two_one, one_sub_cos_sq_rpow_half_eq_sin hφ]
  simp only [Int.cast_one, one_mul]; ring

theorem realBasisN2_six_apply (θ φ : ℝ) :
    realBasisN2 6 θ φ = Real.sqrt (5 / (4 * π)) * ((3 * Real.cos φ ^ 2 - 1) / 2) := by
  rw [realBasisN2_six, sphericalHarmonicRe_zero_right, Polynomial.legendre_two]
  simp only [Nat.cast_ofNat, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]; ring_nf

theorem realBasisN2_seven_apply (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    realBasisN2 7 θ φ = -3 * Real.sqrt (5 / (24 * π)) * Real.cos φ * Real.sin φ * Real.cos θ := by
  rw [realBasisN2_seven, sphericalHarmonicRe_eq,
    normFactor_eq_sqrt (c := 5 / (24 * π)) (by norm_num) (by norm_num [Nat.factorial]; ring),
    Real.assocLegendre_two_one, one_sub_cos_sq_rpow_half_eq_sin hφ]
  simp only [Int.cast_one, one_mul]; ring

theorem realBasisN2_eight_apply (θ φ : ℝ) :
    realBasisN2 8 θ φ = 3 * Real.sqrt (5 / (96 * π)) * Real.sin φ ^ 2 * Real.cos (2 * θ) := by
  rw [realBasisN2_eight, sphericalHarmonicRe_eq,
    normFactor_eq_sqrt (c := 5 / (96 * π)) (by norm_num) (by norm_num [Nat.factorial]; ring),
    Real.assocLegendre_two_two,
    show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
  simp only [Int.cast_ofNat]; ring

-- ## Azimuthal derivatives and N = 2 finite-basis closure

private lemma hasDerivAt_exp_I_mul_intCast_mul (m : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
      (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    ((Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * (m : ℂ))).cexp

/-- Azimuthal derivative `HasDerivAt` of `SphericalHarmonic.sphericalHarmonic`:
$\partial_\theta Y_n^m(\theta, \phi) = i m Y_n^m(\theta, \phi)$. -/
theorem hasDerivAt_sphericalHarmonic_theta (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphericalHarmonic n m t φ)
      (Complex.I * (m : ℂ) * sphericalHarmonic n m θ φ) θ := by
  refine ((hasDerivAt_exp_I_mul_intCast_mul m θ).const_mul
    ((normFactor n m * Real.assocLegendre n m (Real.cos φ) : ℝ) : ℂ)).congr_deriv ?_
  rw [sphericalHarmonic_def]; ring

theorem deriv_sphericalHarmonic_theta (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    deriv (fun t ↦ sphericalHarmonic n m t φ) θ =
      Complex.I * (m : ℂ) * sphericalHarmonic n m θ φ :=
  (hasDerivAt_sphericalHarmonic_theta n m θ φ).deriv

theorem hasDerivAt_sphericalHarmonicUnsigned_theta (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphericalHarmonicUnsigned n m t φ)
      (Complex.I * (m : ℂ) * sphericalHarmonicUnsigned n m θ φ) θ := by
  refine ((hasDerivAt_exp_I_mul_intCast_mul m θ).const_mul
    ((normFactor n m * Real.assocLegendreUnsigned n m (Real.cos φ) : ℝ) : ℂ)).congr_deriv ?_
  rw [sphericalHarmonicUnsigned_def]; ring

/-- Azimuthal derivative `HasDerivAt` of the real part $X_n^m$:
$\partial_\theta X_n^m(\theta, \phi) = -m Z_n^m(\theta, \phi)$. -/
theorem hasDerivAt_sphericalHarmonicRe_theta (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphericalHarmonicRe n m t φ)
      (-(m : ℝ) * sphericalHarmonicIm n m θ φ) θ := by
  rw [show (fun t ↦ sphericalHarmonicRe n m t φ) = fun t ↦
      (normFactor n m * Real.assocLegendre n m (Real.cos φ)) * Real.cos ((m : ℝ) * t) by
        ext t; exact sphericalHarmonicRe_eq n m t φ]
  refine ((((hasDerivAt_id θ).const_mul (m : ℝ)).cos).const_mul _).congr_deriv ?_
  rw [sphericalHarmonicIm_eq, id_eq]; ring

theorem deriv_sphericalHarmonicRe_theta (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    deriv (fun t ↦ sphericalHarmonicRe n m t φ) θ = -(m : ℝ) * sphericalHarmonicIm n m θ φ :=
  (hasDerivAt_sphericalHarmonicRe_theta n m θ φ).deriv

/-- Azimuthal derivative `HasDerivAt` of the imaginary part $Z_n^m$:
$\partial_\theta Z_n^m(\theta, \phi) = m X_n^m(\theta, \phi)$. -/
theorem hasDerivAt_sphericalHarmonicIm_theta (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphericalHarmonicIm n m t φ)
      ((m : ℝ) * sphericalHarmonicRe n m θ φ) θ := by
  rw [show (fun t ↦ sphericalHarmonicIm n m t φ) = fun t ↦
      (normFactor n m * Real.assocLegendre n m (Real.cos φ)) * Real.sin ((m : ℝ) * t) by
        ext t; exact sphericalHarmonicIm_eq n m t φ]
  refine ((((hasDerivAt_id θ).const_mul (m : ℝ)).sin).const_mul _).congr_deriv ?_
  rw [sphericalHarmonicRe_eq, id_eq]; ring

theorem deriv_sphericalHarmonicIm_theta (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    deriv (fun t ↦ sphericalHarmonicIm n m t φ) θ = (m : ℝ) * sphericalHarmonicRe n m θ φ :=
  (hasDerivAt_sphericalHarmonicIm_theta n m θ φ).deriv

/-- Coefficient transition map for the azimuthal derivative $\partial_\theta$ of an expansion in
`SphericalHarmonic.realBasisN2`. -/
def realBasisN2ThetaDerivCoeffs (c : Fin 9 → ℝ) : Fin 9 → ℝ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => -c 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => c 1 | ⟨4, _⟩ => -2 * c 8
  | ⟨5, _⟩ => -c 7 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => c 5 | ⟨8, _⟩ => 2 * c 4

/-- Exact `HasDerivAt` closure of any `SphericalHarmonic.realBasisN2` expansion under
$\partial_\theta$. -/
theorem hasDerivAt_sum_realBasisN2_theta (c : Fin 9 → ℝ) (θ φ : ℝ) :
    HasDerivAt (fun t ↦ ∑ i : Fin 9, c i * realBasisN2 i t φ)
      (∑ i : Fin 9, realBasisN2ThetaDerivCoeffs c i * realBasisN2 i θ φ) θ := by
  rw [show (fun t ↦ ∑ i : Fin 9, c i * realBasisN2 i t φ) = fun t ↦
      c 0 * sphericalHarmonicRe 0 0 t φ + c 1 * sphericalHarmonicIm 1 1 t φ +
      c 2 * sphericalHarmonicRe 1 0 t φ + c 3 * sphericalHarmonicRe 1 1 t φ +
      c 4 * sphericalHarmonicIm 2 2 t φ + c 5 * sphericalHarmonicIm 2 1 t φ +
      c 6 * sphericalHarmonicRe 2 0 t φ + c 7 * sphericalHarmonicRe 2 1 t φ +
      c 8 * sphericalHarmonicRe 2 2 t φ by
        ext t; rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl,
    Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  refine ((((((((((hasDerivAt_sphericalHarmonicRe_theta 0 0 θ φ).const_mul (c 0)).add
    ((hasDerivAt_sphericalHarmonicIm_theta 1 1 θ φ).const_mul (c 1))).add
    ((hasDerivAt_sphericalHarmonicRe_theta 1 0 θ φ).const_mul (c 2))).add
    ((hasDerivAt_sphericalHarmonicRe_theta 1 1 θ φ).const_mul (c 3))).add
    ((hasDerivAt_sphericalHarmonicIm_theta 2 2 θ φ).const_mul (c 4))).add
    ((hasDerivAt_sphericalHarmonicIm_theta 2 1 θ φ).const_mul (c 5))).add
    ((hasDerivAt_sphericalHarmonicRe_theta 2 0 θ φ).const_mul (c 6))).add
    ((hasDerivAt_sphericalHarmonicRe_theta 2 1 θ φ).const_mul (c 7))).add
    ((hasDerivAt_sphericalHarmonicRe_theta 2 2 θ φ).const_mul (c 8))).congr_deriv ?_
  dsimp [realBasisN2ThetaDerivCoeffs, realBasisN2]; push_cast; ring

theorem deriv_sum_realBasisN2_theta (c : Fin 9 → ℝ) (θ φ : ℝ) :
    deriv (fun t ↦ ∑ i : Fin 9, c i * realBasisN2 i t φ) θ =
      ∑ i : Fin 9, realBasisN2ThetaDerivCoeffs c i * realBasisN2 i θ φ :=
  (hasDerivAt_sum_realBasisN2_theta c θ φ).deriv

-- ## Polar ladder derivatives on (0, π)

private lemma hasDerivAt_normFactor_mul_assocLegendre_cos {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ normFactor n m * Real.assocLegendre n m (Real.cos t))
      ((m : ℝ) * (Real.cos φ / Real.sin φ) *
          (normFactor n m * Real.assocLegendre n m (Real.cos φ)) +
        Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) *
          (normFactor n (m + 1) * Real.assocLegendre n (m + 1) (Real.cos φ))) φ := by
  refine ((Real.hasDerivAt_assocLegendre_cos hm hφ).const_mul (normFactor n m)).congr_deriv ?_
  rcases lt_or_ge m (n : ℤ) with hlt | hge
  · rw [normFactor_ladder hm hlt]; ring
  · rw [normFactor_eq_zero_of_gt (n := n) (m := m + 1) (by omega),
      Real.assocLegendre_eq_zero_of_gt (n := n) (m := m + 1) (by omega)]; ring

private lemma exp_neg_I_mul_exp_succ (m : ℤ) (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Polar ladder derivative `HasDerivAt` for Condon–Shortley complex spherical harmonics on
$\phi \in (0, \pi)$ for all $m \ge -n$ (including $m = n$, where $Y_n^{n+1} = 0$). -/
theorem hasDerivAt_sphericalHarmonic_phi {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) (θ : ℝ)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ sphericalHarmonic n m θ t)
      ((m : ℂ) * ((Real.cos φ / Real.sin φ : ℝ) : ℂ) * sphericalHarmonic n m θ φ +
        ((Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (θ : ℂ)) * sphericalHarmonic n (m + 1) θ φ) φ := by
  refine (((hasDerivAt_normFactor_mul_assocLegendre_cos hm hφ).ofReal_comp).mul_const
    (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))).congr_deriv ?_
  rw [sphericalHarmonic_def, sphericalHarmonic_def]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  rw [← exp_neg_I_mul_exp_succ m θ]; simp only [Complex.ofReal_intCast]; ring

theorem deriv_sphericalHarmonic_phi {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) (θ : ℝ)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    deriv (fun t ↦ sphericalHarmonic n m θ t) φ =
      (m : ℂ) * ((Real.cos φ / Real.sin φ : ℝ) : ℂ) * sphericalHarmonic n m θ φ +
        ((Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (θ : ℂ)) * sphericalHarmonic n (m + 1) θ φ :=
  (hasDerivAt_sphericalHarmonic_phi hm θ hφ).deriv

/-- Polar ladder derivative `HasDerivAt` for the real part $X_n^m$ on $\phi \in (0, \pi)$. -/
theorem hasDerivAt_sphericalHarmonicRe_phi {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) (θ : ℝ)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ sphericalHarmonicRe n m θ t)
      ((m : ℝ) * (Real.cos φ / Real.sin φ) * sphericalHarmonicRe n m θ φ +
        Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) *
          (Real.cos θ * sphericalHarmonicRe n (m + 1) θ φ +
            Real.sin θ * sphericalHarmonicIm n (m + 1) θ φ)) φ := by
  rw [show (fun t ↦ sphericalHarmonicRe n m θ t) = fun t ↦
      (normFactor n m * Real.assocLegendre n m (Real.cos t)) * Real.cos ((m : ℝ) * θ) by
        ext t; exact sphericalHarmonicRe_eq n m θ t]
  refine ((hasDerivAt_normFactor_mul_assocLegendre_cos hm hφ).mul_const _).congr_deriv ?_
  have htrig : Real.cos ((m : ℝ) * θ) = Real.cos θ * Real.cos (((m + 1 : ℤ) : ℝ) * θ) +
      Real.sin θ * Real.sin (((m + 1 : ℤ) : ℝ) * θ) := by
    rw [show (m : ℝ) * θ = (((m + 1 : ℤ) : ℝ) * θ) - θ by push_cast; ring, Real.cos_sub]; ring
  rw [sphericalHarmonicRe_eq, sphericalHarmonicRe_eq, sphericalHarmonicIm_eq]
  linear_combination Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) *
    (normFactor n (m + 1) * Real.assocLegendre n (m + 1) (Real.cos φ)) * htrig

/-- Polar ladder derivative `HasDerivAt` for the imaginary part $Z_n^m$ on $\phi \in (0, \pi)$. -/
theorem hasDerivAt_sphericalHarmonicIm_phi {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) (θ : ℝ)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ sphericalHarmonicIm n m θ t)
      ((m : ℝ) * (Real.cos φ / Real.sin φ) * sphericalHarmonicIm n m θ φ +
        Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) *
          (Real.cos θ * sphericalHarmonicIm n (m + 1) θ φ -
            Real.sin θ * sphericalHarmonicRe n (m + 1) θ φ)) φ := by
  rw [show (fun t ↦ sphericalHarmonicIm n m θ t) = fun t ↦
      (normFactor n m * Real.assocLegendre n m (Real.cos t)) * Real.sin ((m : ℝ) * θ) by
        ext t; exact sphericalHarmonicIm_eq n m θ t]
  refine ((hasDerivAt_normFactor_mul_assocLegendre_cos hm hφ).mul_const _).congr_deriv ?_
  have htrig : Real.sin ((m : ℝ) * θ) = Real.cos θ * Real.sin (((m + 1 : ℤ) : ℝ) * θ) -
      Real.sin θ * Real.cos (((m + 1 : ℤ) : ℝ) * θ) := by
    rw [show (m : ℝ) * θ = (((m + 1 : ℤ) : ℝ) * θ) - θ by push_cast; ring, Real.sin_sub]; ring
  rw [sphericalHarmonicIm_eq, sphericalHarmonicIm_eq, sphericalHarmonicRe_eq]
  linear_combination Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) *
    (normFactor n (m + 1) * Real.assocLegendre n (m + 1) (Real.cos φ)) * htrig

/-- Polar ladder derivative `HasDerivAt` for unsigned complex spherical harmonics on
$\phi \in (0, \pi)$ for `0 ≤ m` (carrying the `-` sign on the raising term):
$\partial_\phi \tilde{Y}_n^m = m \cot(\phi) \tilde{Y}_n^m -
\sqrt{(n - m)(n + m + 1)} e^{-i\theta} \tilde{Y}_n^{m+1}$. -/
theorem hasDerivAt_sphericalHarmonicUnsigned_phi {n : ℕ} {m : ℤ} (hm : 0 ≤ m) (θ : ℝ)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ sphericalHarmonicUnsigned n m θ t)
      ((m : ℂ) * ((Real.cos φ / Real.sin φ : ℝ) : ℂ) * sphericalHarmonicUnsigned n m θ φ -
        ((Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (θ : ℂ)) * sphericalHarmonicUnsigned n (m + 1) θ φ) φ := by
  have hd_real : HasDerivAt (fun t ↦ normFactor n m * Real.assocLegendreUnsigned n m (Real.cos t))
      ((m : ℝ) * (Real.cos φ / Real.sin φ) *
          (normFactor n m * Real.assocLegendreUnsigned n m (Real.cos φ)) -
        Real.sqrt (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) *
          (normFactor n (m + 1) * Real.assocLegendreUnsigned n (m + 1) (Real.cos φ))) φ := by
    refine ((Real.hasDerivAt_assocLegendreUnsigned_cos hm hφ).const_mul
      (normFactor n m)).congr_deriv ?_
    rcases lt_or_ge m (n : ℤ) with hlt | hge
    · rw [normFactor_ladder (by omega) hlt]; ring
    · rw [normFactor_eq_zero_of_gt (n := n) (m := m + 1) (by omega),
        Real.assocLegendreUnsigned_eq_zero_of_gt (n := n) (m := m + 1) (by omega)]; ring
  refine ((hd_real.ofReal_comp).mul_const
    (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))).congr_deriv ?_
  rw [sphericalHarmonicUnsigned_def, sphericalHarmonicUnsigned_def]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]
  rw [← exp_neg_I_mul_exp_succ m θ]; simp only [Complex.ofReal_intCast]; ring

/-- Phase-separation witness for the polar ladder sign at $(n, m) = (1, 0)$ and
$(\theta, \phi) = (0, \pi/2)$: the unsigned raising derivative carries a minus sign and does not
equal the positive Condon–Shortley raising term. -/
theorem deriv_sphericalHarmonic_phi_one_zero_ne_unsigned_plus :
    deriv (fun t ↦ sphericalHarmonicUnsigned 1 0 0 t) (π / 2) ≠
      ((Real.sqrt 2 : ℝ) : ℂ) * sphericalHarmonicUnsigned 1 1 0 (π / 2) := by
  rw [(hasDerivAt_sphericalHarmonicUnsigned_phi (n := 1) (m := 0) le_rfl 0
    ⟨by positivity, by linarith [Real.pi_pos]⟩).deriv]
  simp only [Int.cast_zero, zero_mul, Nat.cast_one, sub_zero, zero_add, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one, zero_sub, show (1 : ℝ) * (1 + 0 + 1) = 2 by norm_num]
  have h11 : sphericalHarmonicUnsigned 1 1 0 (π / 2) ≠ 0 := by
    rw [sphericalHarmonicUnsigned_def, Real.assocLegendreUnsigned_one_one, Real.cos_pi_div_two]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ne_eq,
      Complex.ofReal_eq_zero, mul_eq_zero, not_or]
    exact ⟨(normFactor_pos (n := 1) (m := 1) (by norm_num)).ne', by norm_num⟩
  intro h
  have h2 : (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) *
      sphericalHarmonicUnsigned 1 1 0 (π / 2) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with hleft | hright
  · rcases mul_eq_zero.mp hleft with htwo | hsq
    · norm_num at htwo
    · exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' (Complex.ofReal_eq_zero.mp hsq)
  · exact h11 hright

-- ## Non-band-limitedness of ∂_φ Y_1^1

/-- Top-order $(n, m) = (1, 1)$ polar derivative identity on $(0, \pi)$:
$\partial_\phi Y_1^1(\theta, \phi) = \cot(\phi) Y_1^1(\theta, \phi)$. -/
theorem deriv_sphericalHarmonic_phi_one_one (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    deriv (fun t ↦ sphericalHarmonic 1 1 θ t) φ =
      ((Real.cos φ / Real.sin φ : ℝ) : ℂ) * sphericalHarmonic 1 1 θ φ := by
  rw [deriv_sphericalHarmonic_phi (n := 1) (m := 1) (by norm_num) θ hφ,
    sphericalHarmonic_eq_zero_of_gt (n := 1) (m := (1 : ℤ) + 1) (by norm_num)]; simp

/-- Closed-form evaluation of $\partial_\phi Y_1^1(\theta, \phi)$ on $(0, \pi)$:
$\partial_\phi Y_1^1(\theta, \phi) = -\sqrt{3 / (8\pi)} \cos(\phi) e^{i\theta}$. -/
theorem deriv_sphericalHarmonic_phi_one_one_eq (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    deriv (fun t ↦ sphericalHarmonic 1 1 θ t) φ =
      ((-normFactor 1 1 * Real.cos φ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [deriv_sphericalHarmonic_phi_one_one θ hφ, sphericalHarmonic_def,
    Real.assocLegendre_cos 1 1 (Set.Ioo_subset_Icc_self hφ)]
  have hsin_ne : Real.sin φ ≠ 0 := (Real.sin_pos_of_mem_Ioo hφ).ne'
  simp only [zero_le_one, ↓reduceIte, Int.natAbs_one, pow_one, Function.iterate_one,
    Polynomial.legendre_one, Polynomial.derivative_X, Polynomial.eval_one, mul_one, neg_one_mul,
    Int.cast_one]
  rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2; field_simp [hsin_ne]

/-- Every complex spherical harmonic $Y_n^m$ with $m \ne 0$ vanishes at the north pole
$\phi = 0$. -/
theorem sphericalHarmonic_zero_phi_of_ne_zero (n : ℕ) {m : ℤ} (hm : m ≠ 0) (θ : ℝ) :
    sphericalHarmonic n m θ 0 = 0 := by
  rw [sphericalHarmonic_def, Real.assocLegendre_cos n m ⟨le_rfl, Real.pi_pos.le⟩, Real.sin_zero,
    zero_pow (Int.natAbs_ne_zero.mpr hm)]; simp

/-- At the north pole $\phi = 0$, $Y_n^m(\theta, 0)$ is independent of $\theta$. -/
theorem sphericalHarmonic_zero_phi_eq (n : ℕ) (m : ℤ) (θ₁ θ₂ : ℝ) :
    sphericalHarmonic n m θ₁ 0 = sphericalHarmonic n m θ₂ 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [sphericalHarmonic_zero_phi_of_ne_zero n hm θ₁,
      sphericalHarmonic_zero_phi_of_ne_zero n hm θ₂]

/-- Continuity of $\phi \mapsto Y_n^m(\theta, \phi)$ on $\mathbb{R}$. -/
theorem continuous_sphericalHarmonic_phi (n : ℕ) (m : ℤ) (θ : ℝ) :
    Continuous (fun φ ↦ sphericalHarmonic n m θ φ) := by
  have hpoly (k : ℕ) : Continuous (fun φ ↦
      ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos φ)) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (((Polynomial.derivative^[k]) (Polynomial.legendre n)).hasDerivAt x).continuousAt).comp
      Real.continuous_cos
  have hbase (k : ℕ) : Continuous (fun φ ↦ (1 - Real.cos φ ^ 2) ^ ((k : ℝ) / 2) *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos φ)) :=
    ((continuous_const.sub (Real.continuous_cos.pow 2)).rpow_const
      fun _ ↦ Or.inr (by positivity)).mul (hpoly k)
  have hleg : Continuous (fun φ ↦ Real.assocLegendre n m (Real.cos φ)) := by
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have hfun : (fun φ ↦ Real.assocLegendre n (k : ℤ) (Real.cos φ)) = fun φ ↦
          (-1 : ℝ) ^ k * ((1 - Real.cos φ ^ 2) ^ ((k : ℝ) / 2) *
            ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos φ)) := by
        ext φ; rw [Real.assocLegendre_natCast, mul_assoc]
      rw [hfun]; exact continuous_const.mul (hbase k)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
      have hfun : (fun φ ↦ Real.assocLegendre n (-(k : ℤ)) (Real.cos φ)) = fun φ ↦
          (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
            ((1 - Real.cos φ ^ 2) ^ ((k : ℝ) / 2) *
              ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos φ)) := by
        ext φ; rw [Real.assocLegendre_neg_natCast, mul_assoc]
      rw [hfun]; exact continuous_const.mul (hbase k)
  exact (Complex.continuous_ofReal.comp (continuous_const.mul hleg)).mul continuous_const

/-- Non-band-limitedness of polar derivatives: $\partial_\phi Y_1^1$ is not equal on
$\mathbb{R} \times (0, \pi)$ to any finite linear combination of spherical harmonics $Y_n^m$. -/
theorem not_exists_finset_sum_eq_deriv_phi_one_one :
    ¬ ∃ (S : Finset (ℕ × ℤ)) (a : ℕ × ℤ → ℂ),
      ∀ (θ : ℝ), ∀ φ ∈ Set.Ioo (0 : ℝ) π,
        deriv (fun t ↦ sphericalHarmonic 1 1 θ t) φ =
          ∑ p ∈ S, a p * sphericalHarmonic p.1 p.2 θ φ := by
  rintro ⟨S, a, h_eq⟩
  let F : ℝ → ℝ → ℂ := fun θ φ ↦ ∑ p ∈ S, a p * sphericalHarmonic p.1 p.2 θ φ
  have hF_cont (θ : ℝ) : Continuous (fun φ ↦ F θ φ) := by
    dsimp only [F]; clear h_eq; classical
    induction S using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))
    | insert p s hp ih =>
      simp_rw [Finset.sum_insert hp]
      exact (continuous_const.mul (continuous_sphericalHarmonic_phi p.1 p.2 θ)).add ih
  have hF_zero : F 0 0 = F π 0 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [sphericalHarmonic_zero_phi_eq p.1 p.2 0 π]
  have h_t1 : Filter.Tendsto (fun φ ↦ (F 0 φ - F π φ).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun φ ↦ (F 0 φ - F π φ).re) :=
      Complex.continuous_re.comp ((hF_cont 0).sub (hF_cont π))
    simpa [hF_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_ev : (fun φ ↦ (F 0 φ - F π φ).re) =ᶠ[𝓝[>] (0 : ℝ)]
      fun φ ↦ -2 * normFactor 1 1 * Real.cos φ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with φ h1 h2
    have h0 := (h_eq 0 φ ⟨h1, h2⟩).symm
    have hpi := (h_eq π φ ⟨h1, h2⟩).symm
    rw [deriv_sphericalHarmonic_phi_one_one_eq 0 ⟨h1, h2⟩] at h0
    rw [deriv_sphericalHarmonic_phi_one_one_eq π ⟨h1, h2⟩] at hpi
    dsimp [F]
    rw [h0, hpi, show Complex.exp (Complex.I * (π : ℂ)) = -1 by
      rw [mul_comm Complex.I, Complex.exp_pi_mul_I]]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_neg,
      Complex.neg_re, Complex.ofReal_re]; ring
  have h_t2 : Filter.Tendsto (fun φ ↦ -2 * normFactor 1 1 * Real.cos φ) (𝓝[>] (0 : ℝ))
      (𝓝 (-2 * normFactor 1 1)) := by
    have hc : Continuous (fun φ ↦ -2 * normFactor 1 1 * Real.cos φ) :=
      continuous_const.mul Real.continuous_cos
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_eq_lim : (0 : ℝ) = -2 * normFactor 1 1 :=
    tendsto_nhds_unique h_t1 (h_t2.congr' h_ev.symm)
  linarith [normFactor_pos (n := 1) (m := 1) (by norm_num)]

/-- Non-band-limitedness of $\partial_\phi Y_1^1$ for any fixed degree cutoff $N \in \mathbb{N}$. -/
theorem not_exists_degree_bound_sum_eq_deriv_phi_one_one (N : ℕ) (a : ℕ → ℤ → ℂ) :
    ¬ ∀ (θ : ℝ), ∀ φ ∈ Set.Ioo (0 : ℝ) π,
      deriv (fun t ↦ sphericalHarmonic 1 1 θ t) φ =
        ∑ n ∈ Finset.range (N + 1),
          ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), a n m * sphericalHarmonic n m θ φ := by
  intro h
  refine not_exists_finset_sum_eq_deriv_phi_one_one
    ⟨((Finset.range (N + 1)).sigma fun n ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).map
      ⟨fun p ↦ (p.1, p.2), fun _ _ heq ↦ Sigma.ext (Prod.ext_iff.mp heq).1
        (heq_of_eq (Prod.ext_iff.mp heq).2)⟩, fun p ↦ a p.1 p.2, fun θ φ hφ ↦ ?_⟩
  rw [h θ φ hφ, Finset.sum_map, Finset.sum_sigma']; rfl

end SphericalHarmonic
