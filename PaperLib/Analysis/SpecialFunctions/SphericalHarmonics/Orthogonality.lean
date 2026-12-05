module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# $L^2(\mathbb{S}^2)$ Orthogonality and Normalization of Spherical Harmonics

Defines the spherical $L^2(\mathbb{S}^2)$ inner products `SphericalHarmonic.sphericalInner` and
`SphericalHarmonic.sphericalInnerReal` over $[0, 2\pi] \times [0, \pi]$ with weight $\sin\phi$,
proves azimuthal orthogonality, general Sturm–Liouville polar orthogonality and exact $L^2[-1, 1]$
norms for `Real.assocLegendre n m`, full complex orthonormality for all $|m| \le n$, full
$9 \times 9$ orthonormality of `SphericalHarmonic.normalizedRealBasisN2`, and `[Nontrivial]`
witnesses.

## Main declarations

* `SphericalHarmonic.sphericalInner`, `SphericalHarmonic.sphericalInnerReal`,
  `SphericalHarmonic.sphericalInner_mul_sep`, `SphericalHarmonic.sphericalInnerReal_mul_sep`.
* `SphericalHarmonic.sphericalInner_eq_zero_of_ne_order`,
  `SphericalHarmonic.sphericalInnerReal_re_im`,
  `SphericalHarmonic.sphericalInnerReal_re_re_of_abs_ne`,
  `SphericalHarmonic.sphericalInnerReal_im_im_of_abs_ne`.
* `SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne`,
  `SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self`,
  `SphericalHarmonic.sphericalInner_sphericalHarmonic`,
  `SphericalHarmonic.normalizedRealBasisN2`,
  `SphericalHarmonic.sphericalInnerReal_normalizedRealBasisN2`.
-/

@[expose] public section

noncomputable section

open scoped Real

namespace SphericalHarmonic

-- ## Spherical L² inner products

/-- Complex spherical $L^2(\mathbb{S}^2)$ inner product over $[0, 2\pi] \times [0, \pi]$ with
surface area weight $\sin\phi$. -/
def sphericalInner (f g : ℝ → ℝ → ℂ) : ℂ :=
  ∫ φ in (0 : ℝ)..π,
    (∫ θ in (0 : ℝ)..(2 * π), f θ φ * star (g θ φ)) * (Real.sin φ : ℂ)

/-- Real spherical $L^2(\mathbb{S}^2)$ inner product over $[0, 2\pi] \times [0, \pi]$ with surface
area weight $\sin\phi$. -/
def sphericalInnerReal (f g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..π,
    (∫ θ in (0 : ℝ)..(2 * π), f θ φ * g θ φ) * Real.sin φ

lemma sphericalInner_def (f g : ℝ → ℝ → ℂ) :
    sphericalInner f g = ∫ φ in (0 : ℝ)..π,
      (∫ θ in (0 : ℝ)..(2 * π), f θ φ * star (g θ φ)) * (Real.sin φ : ℂ) := rfl

lemma sphericalInnerReal_def (f g : ℝ → ℝ → ℝ) :
    sphericalInnerReal f g = ∫ φ in (0 : ℝ)..π,
      (∫ θ in (0 : ℝ)..(2 * π), f θ φ * g θ φ) * Real.sin φ := rfl

@[simp, grind =] theorem sphericalInner_zero_left (g : ℝ → ℝ → ℂ) :
    sphericalInner (fun _ _ ↦ 0) g = 0 := by simp [sphericalInner_def]

@[simp, grind =] theorem sphericalInner_zero_right (f : ℝ → ℝ → ℂ) :
    sphericalInner f (fun _ _ ↦ 0) = 0 := by simp [sphericalInner_def]

@[simp, grind =] theorem sphericalInnerReal_zero_left (g : ℝ → ℝ → ℝ) :
    sphericalInnerReal (fun _ _ ↦ 0) g = 0 := by simp [sphericalInnerReal_def]

@[simp, grind =] theorem sphericalInnerReal_zero_right (f : ℝ → ℝ → ℝ) :
    sphericalInnerReal f (fun _ _ ↦ 0) = 0 := by simp [sphericalInnerReal_def]

/-- Symmetry of `SphericalHarmonic.sphericalInnerReal`. -/
theorem sphericalInnerReal_comm (f g : ℝ → ℝ → ℝ) :
    sphericalInnerReal f g = sphericalInnerReal g f := by
  simp only [sphericalInnerReal_def, mul_comm (f _ _)]

/-- Factorization of `sphericalInner` on separable products. -/
theorem sphericalInner_mul_sep (A B P Q : ℝ → ℂ) :
    sphericalInner (fun θ φ ↦ A θ * P φ) (fun θ φ ↦ B θ * Q φ) =
      (∫ θ in (0 : ℝ)..(2 * π), A θ * star (B θ)) *
        (∫ φ in (0 : ℝ)..π, P φ * star (Q φ) * (Real.sin φ : ℂ)) := by
  rw [sphericalInner_def]
  have hre (φ : ℝ) : (∫ θ in (0 : ℝ)..(2 * π), A θ * P φ * star (B θ * Q φ)) *
      (Real.sin φ : ℂ) =
      (∫ θ in (0 : ℝ)..(2 * π), A θ * star (B θ)) * (P φ * star (Q φ) * (Real.sin φ : ℂ)) := by
    rw [show (fun θ ↦ A θ * P φ * star (B θ * Q φ)) =
        fun θ ↦ (A θ * star (B θ)) * (P φ * star (Q φ)) by ext θ; rw [star_mul']; ring,
      intervalIntegral.integral_mul_const, mul_assoc]
  simp_rw [hre, intervalIntegral.integral_const_mul]

/-- Factorization of `sphericalInnerReal` on separable products. -/
theorem sphericalInnerReal_mul_sep (A B P Q : ℝ → ℝ) :
    sphericalInnerReal (fun θ φ ↦ A θ * P φ) (fun θ φ ↦ B θ * Q φ) =
      (∫ θ in (0 : ℝ)..(2 * π), A θ * B θ) * (∫ φ in (0 : ℝ)..π, P φ * Q φ * Real.sin φ) := by
  rw [sphericalInnerReal_def]
  have hre (φ : ℝ) : (∫ θ in (0 : ℝ)..(2 * π), A θ * P φ * (B θ * Q φ)) * Real.sin φ =
      (∫ θ in (0 : ℝ)..(2 * π), A θ * B θ) * (P φ * Q φ * Real.sin φ) := by
    rw [show (fun θ ↦ A θ * P φ * (B θ * Q φ)) = fun θ ↦ (A θ * B θ) * (P φ * Q φ) by ext θ; ring,
      intervalIntegral.integral_mul_const, mul_assoc]
  simp_rw [hre, intervalIntegral.integral_const_mul]

/-- Scaling homogeneity of `SphericalHarmonic.sphericalInnerReal` in both arguments. -/
theorem sphericalInnerReal_const_mul (c₁ c₂ : ℝ) (f g : ℝ → ℝ → ℝ) :
    sphericalInnerReal (fun θ φ ↦ c₁ * f θ φ) (fun θ φ ↦ c₂ * g θ φ) =
      c₁ * c₂ * sphericalInnerReal f g := by
  rw [sphericalInnerReal_def, sphericalInnerReal_def]
  have hre (φ : ℝ) : (∫ θ in (0 : ℝ)..(2 * π), (c₁ * f θ φ) * (c₂ * g θ φ)) * Real.sin φ =
      (c₁ * c₂) * ((∫ θ in (0 : ℝ)..(2 * π), f θ φ * g θ φ) * Real.sin φ) := by
    rw [show (fun θ ↦ (c₁ * f θ φ) * (c₂ * g θ φ)) = fun θ ↦ (c₁ * c₂) * (f θ φ * g θ φ) by
        ext θ; ring, intervalIntegral.integral_const_mul, mul_assoc]
  simp_rw [hre, intervalIntegral.integral_const_mul]

-- ## Azimuthal orthogonality on [0, 2π]

private lemma integral_cos_int_mul_two_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * θ) = if k = 0 then 2 * π else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := π)
    (fun u ↦ Real.cos ((k : ℝ) * u)) (by norm_num : (2 : ℝ) ≠ 0)
  rw [show (fun θ : ℝ ↦ Real.cos ((k : ℝ) * (2 * θ))) =
      fun θ ↦ Real.cos (((2 * k : ℤ) : ℝ) * θ) by ext θ; push_cast; ring_nf,
    mul_zero, smul_eq_mul, TauCeti.integral_cos_int_mul (2 * k)] at hsub
  simp only [show (2 * k = (0 : ℤ)) ↔ k = 0 by omega] at hsub
  split_ifs at hsub ⊢ with hk <;> linarith

private lemma integral_sin_int_mul_two_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * θ) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * π) Real.sin
      (Int.cast_ne_zero.mpr hk)
    rw [mul_zero, integral_sin, Real.cos_zero,
      show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring,
      Real.cos_int_mul_pi, show (-1 : ℝ) ^ (2 * k) = 1 by rw [zpow_mul]; norm_num,
      sub_self, smul_zero] at hsub; exact hsub

private lemma integral_exp_I_int_mul_two_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  rw [show (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      fun θ ↦ ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) +
        Complex.I * ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ) by
        ext θ; rw [show Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ ↦ ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)).intervalIntegrable
        _ _)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.I * ((Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_cos_int_mul_two_pi, integral_sin_int_mul_two_pi]
  split_ifs <;> simp

private lemma integral_cos_mul_sin_two_pi (m₁ m₂ : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((m₁ : ℝ) * θ) * Real.sin ((m₂ : ℝ) * θ) = 0 := by
  rw [show (fun θ : ℝ ↦ Real.cos ((m₁ : ℝ) * θ) * Real.sin ((m₂ : ℝ) * θ)) =
      fun θ ↦ Real.sin (((m₁ + m₂ : ℤ) : ℝ) * θ) / 2 - Real.sin (((m₁ - m₂ : ℤ) : ℝ) * θ) / 2 by
        ext θ; push_cast; rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_sin_int_mul_two_pi, integral_sin_int_mul_two_pi]; ring

private lemma integral_cos_mul_cos_two_pi (m₁ m₂ : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((m₁ : ℝ) * θ) * Real.cos ((m₂ : ℝ) * θ) =
      (if m₁ = m₂ then π else 0) + (if m₁ = -m₂ then π else 0) := by
  rw [show (fun θ : ℝ ↦ Real.cos ((m₁ : ℝ) * θ) * Real.cos ((m₂ : ℝ) * θ)) =
      fun θ ↦ Real.cos (((m₁ - m₂ : ℤ) : ℝ) * θ) / 2 + Real.cos (((m₁ + m₂ : ℤ) : ℝ) * θ) / 2 by
        ext θ; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_mul_two_pi, integral_cos_int_mul_two_pi]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]; split_ifs <;> ring

private lemma integral_sin_mul_sin_two_pi (m₁ m₂ : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((m₁ : ℝ) * θ) * Real.sin ((m₂ : ℝ) * θ) =
      (if m₁ = m₂ then π else 0) - (if m₁ = -m₂ then π else 0) := by
  rw [show (fun θ : ℝ ↦ Real.sin ((m₁ : ℝ) * θ) * Real.sin ((m₂ : ℝ) * θ)) =
      fun θ ↦ Real.cos (((m₁ - m₂ : ℤ) : ℝ) * θ) / 2 - Real.cos (((m₁ + m₂ : ℤ) : ℝ) * θ) / 2 by
        ext θ; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_mul_two_pi, integral_cos_int_mul_two_pi]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]; split_ifs <;> ring

private lemma sphericalHarmonic_sep (n : ℕ) (m : ℤ) :
    sphericalHarmonic n m = fun (θ : ℝ) (φ : ℝ) ↦
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
        ((normFactor n m * Real.assocLegendre n m (Real.cos φ) : ℝ) : ℂ) := by
  ext θ φ; rw [sphericalHarmonic_def, mul_comm]

private lemma sphericalHarmonicRe_sep (n : ℕ) (m : ℤ) :
    sphericalHarmonicRe n m = fun θ φ ↦
      Real.cos ((m : ℝ) * θ) * (normFactor n m * Real.assocLegendre n m (Real.cos φ)) := by
  ext θ φ; rw [sphericalHarmonicRe_eq, mul_comm]

private lemma sphericalHarmonicIm_sep (n : ℕ) (m : ℤ) :
    sphericalHarmonicIm n m = fun θ φ ↦
      Real.sin ((m : ℝ) * θ) * (normFactor n m * Real.assocLegendre n m (Real.cos φ)) := by
  ext θ φ; rw [sphericalHarmonicIm_eq, mul_comm]

/-- Azimuthal orthogonality of complex spherical harmonics:
$\langle Y_{n_1}^{m_1}, Y_{n_2}^{m_2} \rangle_{\mathbb{S}^2} = 0$ whenever $m_1 \ne m_2$. -/
theorem sphericalInner_eq_zero_of_ne_order (n₁ n₂ : ℕ) {m₁ m₂ : ℤ} (hm : m₁ ≠ m₂) :
    sphericalInner (sphericalHarmonic n₁ m₁) (sphericalHarmonic n₂ m₂) = 0 := by
  rw [sphericalHarmonic_sep, sphericalHarmonic_sep, sphericalInner_mul_sep]
  have hprod : (fun θ : ℝ ↦ Complex.exp (Complex.I * (m₁ : ℂ) * (θ : ℂ)) *
      star (Complex.exp (Complex.I * (m₂ : ℂ) * (θ : ℂ)))) =
      fun θ : ℝ ↦ Complex.exp (Complex.I * ((m₁ - m₂ : ℤ) : ℂ) * (θ : ℂ)) := by
    ext θ; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_sub]; ring
  rw [hprod, integral_exp_I_int_mul_two_pi, ite_eq_right (sub_ne_zero.mpr hm), zero_mul]

/-- Every real component $X_{n_1}^{m_1}$ is $L^2(\mathbb{S}^2)$-orthogonal to every imaginary
component $Z_{n_2}^{m_2}$. -/
theorem sphericalInnerReal_re_im (n₁ n₂ : ℕ) (m₁ m₂ : ℤ) :
    sphericalInnerReal (sphericalHarmonicRe n₁ m₁) (sphericalHarmonicIm n₂ m₂) = 0 := by
  rw [sphericalHarmonicRe_sep, sphericalHarmonicIm_sep, sphericalInnerReal_mul_sep,
    integral_cos_mul_sin_two_pi, zero_mul]

/-- Real components $X_{n_1}^{m_1}$ and $X_{n_2}^{m_2}$ with $|m_1| \ne |m_2|$ are
$L^2(\mathbb{S}^2)$-orthogonal. -/
theorem sphericalInnerReal_re_re_of_abs_ne (n₁ n₂ : ℕ) {m₁ m₂ : ℤ} (hm : |m₁| ≠ |m₂|) :
    sphericalInnerReal (sphericalHarmonicRe n₁ m₁) (sphericalHarmonicRe n₂ m₂) = 0 := by
  rw [sphericalHarmonicRe_sep, sphericalHarmonicRe_sep, sphericalInnerReal_mul_sep,
    integral_cos_mul_cos_two_pi, ite_eq_right (fun h ↦ hm (by rw [h])),
    ite_eq_right (fun h ↦ hm (by rw [h, abs_neg])), add_zero, zero_mul]

/-- Imaginary components $Z_{n_1}^{m_1}$ and $Z_{n_2}^{m_2}$ with $|m_1| \ne |m_2|$ are
$L^2(\mathbb{S}^2)$-orthogonal. -/
theorem sphericalInnerReal_im_im_of_abs_ne (n₁ n₂ : ℕ) {m₁ m₂ : ℤ} (hm : |m₁| ≠ |m₂|) :
    sphericalInnerReal (sphericalHarmonicIm n₁ m₁) (sphericalHarmonicIm n₂ m₂) = 0 := by
  rw [sphericalHarmonicIm_sep, sphericalHarmonicIm_sep, sphericalInnerReal_mul_sep,
    integral_sin_mul_sin_two_pi, ite_eq_right (fun h ↦ hm (by rw [h])),
    ite_eq_right (fun h ↦ hm (by rw [h, abs_neg])), sub_zero, zero_mul]

-- ## General polar orthogonality and exact L² norms via Sturm–Liouville ODE

private lemma continuous_poly_eval (p : Polynomial ℝ) : Continuous fun x ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma hasDerivAt_one_sub_sq_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ k * (-2 * x)) x := by
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  refine ((hasDerivAt_pow (k + 1) (1 - x ^ 2)).comp x hbase).congr_deriv ?_
  simp only [Nat.add_sub_cancel]

private lemma rpow_half_mul_self_eq_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    a ^ ((k : ℝ) / 2) * a ^ ((k : ℝ) / 2) = a ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← Real.rpow_add' ha (by positivity : (k : ℝ) / 2 + (k : ℝ) / 2 ≠ 0),
      show (k : ℝ) / 2 + (k : ℝ) / 2 = (k : ℝ) by ring, Real.rpow_natCast]

private lemma integral_assocLegendre_cos_eq_Icc (n₁ n₂ : ℕ) (m : ℤ) :
    ∫ φ in (0 : ℝ)..π,
        Real.assocLegendre n₁ m (Real.cos φ) * Real.assocLegendre n₂ m (Real.cos φ) * Real.sin φ =
      ∫ x in (-1 : ℝ)..1, Real.assocLegendre n₁ m x * Real.assocLegendre n₂ m x := by
  let g : ℝ → ℝ := fun x ↦ Real.assocLegendre n₁ m x * Real.assocLegendre n₂ m x
  have hsingle (n : ℕ) : ContinuousOn (fun x ↦ Real.assocLegendre n m x) (Set.Icc (-1) 1) := by
    have hbase (k : ℕ) : Continuous fun x : ℝ ↦ (1 - x ^ 2) ^ ((k : ℝ) / 2) *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x :=
      ((continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr (by positivity)).mul
        (continuous_poly_eval _)
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have hfun : (fun x ↦ Real.assocLegendre n (k : ℤ) x) = fun x ↦
          (-1 : ℝ) ^ k * ((1 - x ^ 2) ^ ((k : ℝ) / 2) *
            ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x) := by
        ext x; rw [Real.assocLegendre_natCast, mul_assoc]
      rw [hfun]; exact (continuous_const.mul (hbase k)).continuousOn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
      have hfun : (fun x ↦ Real.assocLegendre n (-(k : ℤ)) x) = fun x ↦
          (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) * ((1 - x ^ 2) ^ ((k : ℝ) / 2) *
            ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x) := by
        ext x; rw [Real.assocLegendre_neg_natCast, mul_assoc]
      rw [hfun]; exact (continuous_const.mul (hbase k)).continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := π)
    (f := Real.cos) (f' := fun φ ↦ -Real.sin φ) (g := g)
    (fun φ _ ↦ Real.hasDerivAt_cos φ) Real.continuous_sin.neg.continuousOn
    (((hsingle n₁).mul (hsingle n₂)).mono (by
      rintro x ⟨φ, _, rfl⟩; exact ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩))
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1,
    show ∫ φ in (0 : ℝ)..π, (g ∘ Real.cos) φ * -Real.sin φ =
      -(∫ φ in (0 : ℝ)..π, g (Real.cos φ) * Real.sin φ) by
        simp_rw [Function.comp_apply, mul_neg, intervalIntegral.integral_neg]] at hsub
  linarith

private lemma integral_iterDeriv_legendre_mul_eq_zero_of_ne {n₁ n₂ : ℕ} (k : ℕ) (hne : n₁ ≠ n₂) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ k *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n₁)).eval x *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n₂)).eval x = 0 := by
  let p₁ : Polynomial ℝ := (Polynomial.derivative^[k]) (Polynomial.legendre n₁)
  let p₂ : Polynomial ℝ := (Polynomial.derivative^[k]) (Polynomial.legendre n₂)
  let w : ℝ → ℝ := fun x ↦ (1 - x ^ 2) ^ (k + 1) *
    (p₁.eval x * (Polynomial.derivative p₂).eval x - (Polynomial.derivative p₁).eval x * p₂.eval x)
  have hw_deriv : ∀ x : ℝ, HasDerivAt w
      (((n₁ : ℝ) * (n₁ + 1) - (n₂ : ℝ) * (n₂ + 1)) *
        ((1 - x ^ 2) ^ k * p₁.eval x * p₂.eval x)) x := fun x ↦ by
    have hwronsk : HasDerivAt
        (fun t ↦ p₁.eval t * (Polynomial.derivative p₂).eval t -
          (Polynomial.derivative p₁).eval t * p₂.eval t)
        (p₁.eval x * (Polynomial.derivative (Polynomial.derivative p₂)).eval x -
          (Polynomial.derivative (Polynomial.derivative p₁)).eval x * p₂.eval x) x := by
      refine (((p₁.hasDerivAt x).mul ((Polynomial.derivative p₂).hasDerivAt x)).sub
        (((Polynomial.derivative p₁).hasDerivAt x).mul (p₂.hasDerivAt x))).congr_deriv ?_; ring
    refine ((hasDerivAt_one_sub_sq_pow k x).mul hwronsk).congr_deriv ?_
    simp only [p₁, p₂, ← Function.iterate_succ_apply' Polynomial.derivative]
    rw [pow_succ (1 - x ^ 2) k]; push_cast
    linear_combination (1 - x ^ 2) ^ k *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n₁)).eval x *
      Polynomial.iterate_derivative_legendre_eval_ode n₂ k x -
      (1 - x ^ 2) ^ k * ((Polynomial.derivative^[k]) (Polynomial.legendre n₂)).eval x *
      Polynomial.iterate_derivative_legendre_eval_ode n₁ k x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun x _ ↦ hw_deriv x)
    ((continuous_const.mul ((((continuous_const.sub (continuous_id.pow 2)).pow k).mul
      (continuous_poly_eval p₁)).mul (continuous_poly_eval p₂))).intervalIntegrable _ _)
  rw [show w 1 = 0 by simp [w], show w (-1) = 0 by simp [w], sub_self,
    intervalIntegral.integral_const_mul] at hftc
  have heig : (n₁ : ℝ) * (n₁ + 1) - (n₂ : ℝ) * (n₂ + 1) ≠ 0 := by
    rw [show (n₁ : ℝ) * (n₁ + 1) - (n₂ : ℝ) * (n₂ + 1) =
      ((n₁ : ℝ) - (n₂ : ℝ)) * ((n₁ : ℝ) + (n₂ : ℝ) + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) (by positivity)
  exact (mul_eq_zero.mp hftc).resolve_left heig

private lemma integral_assocLegendre_mul_eq_iterDeriv (n₁ n₂ : ℕ) (m : ℤ) :
    ∫ x in (-1 : ℝ)..1, Real.assocLegendre n₁ m x * Real.assocLegendre n₂ m x =
      (if 0 ≤ m then 1 else (((n₁ - m.natAbs).factorial : ℝ) / ((n₁ + m.natAbs).factorial : ℝ)) *
        (((n₂ - m.natAbs).factorial : ℝ) / ((n₂ + m.natAbs).factorial : ℝ))) *
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m.natAbs *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n₁)).eval x *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n₂)).eval x := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, one_mul]
    rw [Real.assocLegendre_natCast, Real.assocLegendre_natCast]
    have hsq := rpow_half_mul_self_eq_pow hnn k
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((Polynomial.derivative^[k]) (Polynomial.legendre n₁)).eval x *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n₂)).eval x *
      ((1 - x ^ 2) ^ ((k : ℝ) / 2) * (1 - x ^ 2) ^ ((k : ℝ) / 2) * hsign + hsq)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    simp only [show ¬0 ≤ -(k : ℤ) by omega, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    rw [Real.assocLegendre_neg_natCast, Real.assocLegendre_neg_natCast]
    linear_combination (((n₁ - k).factorial : ℝ) / ((n₁ + k).factorial : ℝ)) *
      (((n₂ - k).factorial : ℝ) / ((n₂ + k).factorial : ℝ)) *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n₁)).eval x *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n₂)).eval x *
      rpow_half_mul_self_eq_pow hnn k

/-- General polar orthogonality of associated Legendre functions for distinct degrees $n_1 \ne n_2$
and any common integer order $m \in \mathbb{Z}$:
$\int_{-1}^1 P_{n_1}^m(x) P_{n_2}^m(x)\,dx = 0$. -/
theorem integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne {n₁ n₂ : ℕ} (m : ℤ)
    (hne : n₁ ≠ n₂) :
    ∫ x in (-1 : ℝ)..1, Real.assocLegendre n₁ m x * Real.assocLegendre n₂ m x = 0 := by
  rw [integral_assocLegendre_mul_eq_iterDeriv,
    integral_iterDeriv_legendre_mul_eq_zero_of_ne m.natAbs hne, mul_zero]

private lemma integral_iterDeriv_legendre_sq_succ (n k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (k + 1) *
        (((Polynomial.derivative^[k + 1]) (Polynomial.legendre n)).eval x) ^ 2 =
      ((n : ℝ) - k) * ((n : ℝ) + k + 1) *
        ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ k *
          (((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x) ^ 2 := by
  let p : Polynomial ℝ := (Polynomial.derivative^[k]) (Polynomial.legendre n)
  let dp : Polynomial ℝ := (Polynomial.derivative^[k + 1]) (Polynomial.legendre n)
  let w : ℝ → ℝ := fun x ↦ (1 - x ^ 2) ^ (k + 1) * p.eval x * dp.eval x
  have hw_deriv : ∀ x : ℝ, HasDerivAt w
      ((1 - x ^ 2) ^ (k + 1) * (dp.eval x) ^ 2 -
        ((n : ℝ) - k) * ((n : ℝ) + k + 1) * ((1 - x ^ 2) ^ k * (p.eval x) ^ 2)) x := fun x ↦ by
    have hp : HasDerivAt (fun t ↦ p.eval t) (dp.eval x) x := by
      simpa [p, dp, ← Function.iterate_succ_apply' Polynomial.derivative] using p.hasDerivAt x
    have hdp : HasDerivAt (fun t ↦ dp.eval t)
        (((Polynomial.derivative^[k + 2]) (Polynomial.legendre n)).eval x) x := by
      simpa [dp, ← Function.iterate_succ_apply' Polynomial.derivative] using dp.hasDerivAt x
    refine (((hasDerivAt_one_sub_sq_pow k x).mul hp).mul hdp).congr_deriv ?_
    dsimp only [Pi.mul_apply]; rw [pow_succ (1 - x ^ 2) k]; push_cast
    linear_combination (1 - x ^ 2) ^ k * p.eval x *
      Polynomial.iterate_derivative_legendre_eval_ode n k x
  have hc1 : Continuous fun x : ℝ ↦ (1 - x ^ 2) ^ (k + 1) * (dp.eval x) ^ 2 :=
    ((continuous_const.sub (continuous_id.pow 2)).pow (k + 1)).mul ((continuous_poly_eval dp).pow 2)
  have hc2 : Continuous fun x : ℝ ↦
      ((n : ℝ) - k) * ((n : ℝ) + k + 1) * ((1 - x ^ 2) ^ k * (p.eval x) ^ 2) :=
    continuous_const.mul
      (((continuous_const.sub (continuous_id.pow 2)).pow k).mul ((continuous_poly_eval p).pow 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun x _ ↦ hw_deriv x) ((hc1.sub hc2).intervalIntegrable _ _)
  rw [show w 1 = 0 by simp [w], show w (-1) = 0 by simp [w], sub_self,
    intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma integral_one_sub_sq_pow (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n =
      (2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp [Nat.factorial]; norm_num
  | succ n ih =>
    let w : ℝ → ℝ := fun x ↦ x * (1 - x ^ 2) ^ (n + 1)
    have hw_deriv : ∀ x : ℝ, HasDerivAt w
        ((2 * (n : ℝ) + 3) * (1 - x ^ 2) ^ (n + 1) -
          2 * ((n : ℝ) + 1) * (1 - x ^ 2) ^ n) x := fun x ↦ by
      refine ((hasDerivAt_id x).mul (hasDerivAt_one_sub_sq_pow n x)).congr_deriv ?_
      dsimp only [id_eq]; rw [pow_succ (1 - x ^ 2) n]; push_cast; ring
    have hc1 : Continuous fun x : ℝ ↦ (2 * (n : ℝ) + 3) * (1 - x ^ 2) ^ (n + 1) :=
      continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow (n + 1))
    have hc2 : Continuous fun x : ℝ ↦ 2 * ((n : ℝ) + 1) * (1 - x ^ 2) ^ n :=
      continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow n)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (fun x _ ↦ hw_deriv x) ((hc1.sub hc2).intervalIntegrable _ _)
    rw [show w 1 = 0 by simp [w], show w (-1) = 0 by simp [w], sub_self,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih] at hftc
    have hden1 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have hden2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hden3 : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (n + 1) = (2 * ((n : ℝ) + 1)) / (2 * (n : ℝ) + 3) *
        ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ)) by
        rw [div_mul_eq_mul_div, eq_div_iff hden1]; linarith,
      show ((2 * (n + 1) + 1).factorial : ℝ) = (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2) *
        ((2 * n + 1).factorial : ℝ) by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring,
      show ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring,
      show (2 : ℝ) ^ (2 * (n + 1) + 1) = 4 * (2 : ℝ) ^ (2 * n + 1) by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; norm_num; ring]
    field_simp [hden1, hden2, hden3]; ring

private lemma iterate_derivative_legendre_self (n : ℕ) :
    (Polynomial.derivative^[n]) (Polynomial.legendre n) =
      Polynomial.C (((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ))) := by
  have hdeg : ((Polynomial.derivative^[n]) (Polynomial.legendre n)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by
      have h := Polynomial.natDegree_iterate_derivative (Polynomial.legendre n) n
      rwa [Polynomial.natDegree_legendre, Nat.sub_self] at h)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative, zero_add]
  have hlc : (Polynomial.legendre n).coeff n = ((2 * n).choose n : ℝ) / (2 : ℝ) ^ n := by
    have hmap_deg : ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)).natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
        Polynomial.natDegree_shiftedLegendre]
    have hlin : Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) =
        Polynomial.C (-1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Polynomial.C_neg]; ring
    have hq_deg : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree = 1 := by
      rw [hlin, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
    have hq_lc : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).leadingCoeff = -1 / 2 := by
      rw [Polynomial.leadingCoeff, hq_deg, hlin, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]; norm_num
    rw [show (Polynomial.legendre n).coeff n = (Polynomial.legendre n).leadingCoeff by
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre],
      Polynomial.legendre_def,
      Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact Nat.one_ne_zero),
      hmap_deg, hq_lc, Polynomial.leadingCoeff, hmap_deg, Polynomial.coeff_map,
      Polynomial.coeff_shiftedLegendre]
    simp only [Nat.choose_self, show n + n = 2 * n by omega, Nat.cast_one, mul_one, map_mul,
      map_pow, map_neg, map_one, map_natCast]
    rw [mul_comm ((-1 : ℝ) ^ n), mul_assoc,
      show (-1 : ℝ) ^ n * (-1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n by rw [← mul_pow]; congr 1; ring,
      one_div, inv_pow, div_eq_mul_inv]
  rw [hlc, Nat.descFactorial_self, Nat.choose_eq_factorial_div_factorial (by omega : n ≤ 2 * n),
    show 2 * n - n = n by omega, nsmul_eq_mul,
    Nat.cast_div (by simpa [show 2 * n - n = n by omega] using
      Nat.factorial_mul_factorial_dvd_factorial (by omega : n ≤ 2 * n)) (by positivity),
    Nat.cast_mul]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  congr 1; field_simp [hfn, h2]

private lemma integral_iterDeriv_legendre_sq (n k : ℕ) (hk : k ≤ n) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ k *
        (((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x) ^ 2 =
      (2 : ℝ) / (2 * (n : ℝ) + 1) * (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by
  have hstep : ∀ j ≤ n,
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ j *
          (((Polynomial.derivative^[j]) (Polynomial.legendre n)).eval x) ^ 2 =
        (((n + j).factorial : ℝ) / ((n - j).factorial : ℝ)) *
          ∫ x in (-1 : ℝ)..1, ((Polynomial.legendre n).eval x) ^ 2 := by
    intro j hj
    induction j with
    | zero => simp [Nat.factorial_ne_zero]
    | succ j ih =>
      rw [integral_iterDeriv_legendre_sq_succ n j, ih (by omega),
        show n - j = (n - (j + 1)) + 1 by omega, show n + (j + 1) = (n + j) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
        show (((n - (j + 1)) + 1 : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) by
          exact_mod_cast (show (((n - (j + 1)) + 1 : ℕ) : ℤ) = (n : ℤ) - j by omega),
        show (((n + j) + 1 : ℕ) : ℝ) = (n : ℝ) + (j : ℝ) + 1 by
          exact_mod_cast (show (((n + j) + 1 : ℕ) : ℤ) = (n : ℤ) + j + 1 by omega)]
      have hf1 : ((n - (j + 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsub_ne : (n : ℝ) - (j : ℝ) ≠ 0 := by
        have : (j : ℝ) < (n : ℝ) := by exact_mod_cast (show j < n by omega)
        linarith
      field_simp [hf1, hsub_ne]
  have hbase : ∫ x in (-1 : ℝ)..1, ((Polynomial.legendre n).eval x) ^ 2 =
      (2 : ℝ) / (2 * (n : ℝ) + 1) := by
    have htop := hstep n le_rfl
    rw [iterate_derivative_legendre_self n] at htop
    simp only [Polynomial.eval_C, mul_comm _ ((((2 * n).factorial : ℝ) / _) ^ 2),
      intervalIntegral.integral_const_mul, integral_one_sub_sq_pow n, Nat.sub_self,
      Nat.factorial_zero, Nat.cast_one, div_one, show n + n = 2 * n by omega] at htop
    have hf2n : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    rw [show ((2 * n + 1).factorial : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring,
      show (2 : ℝ) ^ (2 * n + 1) = 2 * ((2 : ℝ) ^ n) ^ 2 by
        rw [pow_succ, mul_comm 2 n, pow_mul, mul_comm]] at htop
    rw [show (((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ))) ^ 2 *
        (2 * ((2 : ℝ) ^ n) ^ 2 * (n.factorial : ℝ) ^ 2 /
          ((2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ))) =
        ((2 * n).factorial : ℝ) * (2 / (2 * (n : ℝ) + 1)) by
        field_simp [hf2n, hfn, h2n, h2n1]] at htop
    exact (mul_left_cancel₀ hf2n htop).symm
  rw [hstep k hk, hbase]; ring

/-- Exact $L^2([-1, 1])$ squared norm of `Real.assocLegendre n m` for `|m| ≤ n`:
$\int_{-1}^1 (P_n^m(x))^2\,dx = \frac{2}{2n + 1} \frac{(n + m)!}{(n - m)!}$. -/
theorem integral_assocLegendre_mul_assocLegendre_self {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) :
    ∫ x in (-1 : ℝ)..1, Real.assocLegendre n m x * Real.assocLegendre n m x =
      (2 : ℝ) / (2 * (n : ℝ) + 1) *
        (((n + m).toNat.factorial : ℝ) / ((n - m).toNat.factorial : ℝ)) := by
  have habs := abs_le.mp hm
  rw [integral_assocLegendre_mul_eq_iterDeriv]
  have hsq : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m.natAbs *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x =
      (2 : ℝ) / (2 * (n : ℝ) + 1) *
        (((n + m.natAbs).factorial : ℝ) / ((n - m.natAbs).factorial : ℝ)) := by
    have hre : (fun x : ℝ ↦ (1 - x ^ 2) ^ m.natAbs *
          ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x *
          ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x) =
        fun x ↦ (1 - x ^ 2) ^ m.natAbs *
          (((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x) ^ 2 := by
      ext x; ring
    rw [hre, integral_iterDeriv_legendre_sq n m.natAbs (by omega)]
  rw [hsq]
  split_ifs with hm0
  · rw [one_mul, show ((n : ℤ) + m).toNat = n + m.natAbs by omega,
      show ((n : ℤ) - m).toNat = n - m.natAbs by omega]
  · rw [show ((n : ℤ) + m).toNat = n - m.natAbs by omega,
      show ((n : ℤ) - m).toNat = n + m.natAbs by omega]
    have hf1 : ((n - m.natAbs).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((n + m.natAbs).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1, hf2]

-- ## Full L²(S²) orthonormality of complex spherical harmonics

private lemma polar_ortho_eq_zero {n₁ n₂ : ℕ} (m : ℤ) (hn : n₁ ≠ n₂) :
    ∫ φ in (0 : ℝ)..π, (normFactor n₁ m * Real.assocLegendre n₁ m (Real.cos φ)) *
      (normFactor n₂ m * Real.assocLegendre n₂ m (Real.cos φ)) * Real.sin φ = 0 := by
  rw [show (fun φ ↦ (normFactor n₁ m * Real.assocLegendre n₁ m (Real.cos φ)) *
        (normFactor n₂ m * Real.assocLegendre n₂ m (Real.cos φ)) * Real.sin φ) =
      fun φ ↦ (normFactor n₁ m * normFactor n₂ m) *
        (Real.assocLegendre n₁ m (Real.cos φ) * Real.assocLegendre n₂ m (Real.cos φ) *
          Real.sin φ) by ext φ; ring,
    intervalIntegral.integral_const_mul, integral_assocLegendre_cos_eq_Icc,
    integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne m hn, mul_zero]

private lemma polar_norm_sq_eq {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) :
    ∫ φ in (0 : ℝ)..π,
      (normFactor n m * Real.assocLegendre n m (Real.cos φ)) *
        (normFactor n m * Real.assocLegendre n m (Real.cos φ)) * Real.sin φ = 1 / (2 * π) := by
  rw [show (fun φ ↦ (normFactor n m * Real.assocLegendre n m (Real.cos φ)) *
        (normFactor n m * Real.assocLegendre n m (Real.cos φ)) * Real.sin φ) =
      fun φ ↦ normFactor n m ^ 2 *
        (Real.assocLegendre n m (Real.cos φ) * Real.assocLegendre n m (Real.cos φ) *
          Real.sin φ) by ext φ; ring,
    intervalIntegral.integral_const_mul, integral_assocLegendre_cos_eq_Icc,
    integral_assocLegendre_mul_assocLegendre_self hm, normFactor_of_abs_le hm,
    Real.sq_sqrt (by positivity)]
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hf1 : (((n - m).toNat.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (((n + m).toNat.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h2n1, hpi, hf1, hf2]; ring

/-- General $L^2(\mathbb{S}^2)$ orthogonality of complex spherical harmonics whenever
$(n_1, m_1) \ne (n_2, m_2)$. -/
theorem sphericalInner_sphericalHarmonic_eq_zero_of_ne {n₁ n₂ : ℕ} {m₁ m₂ : ℤ}
    (h : (n₁, m₁) ≠ (n₂, m₂)) :
    sphericalInner (sphericalHarmonic n₁ m₁) (sphericalHarmonic n₂ m₂) = 0 := by
  by_cases hm : m₁ = m₂
  · subst hm
    have hn : n₁ ≠ n₂ := fun heq ↦ h (by rw [heq])
    rw [sphericalHarmonic_sep, sphericalHarmonic_sep, sphericalInner_mul_sep]
    have hre : (fun φ : ℝ ↦
          ((normFactor n₁ m₁ * Real.assocLegendre n₁ m₁ (Real.cos φ) : ℝ) : ℂ) *
            star ((normFactor n₂ m₁ * Real.assocLegendre n₂ m₁ (Real.cos φ) : ℝ) : ℂ) *
            (Real.sin φ : ℂ)) =
        fun φ ↦ (((normFactor n₁ m₁ * Real.assocLegendre n₁ m₁ (Real.cos φ)) *
          (normFactor n₂ m₁ * Real.assocLegendre n₂ m₁ (Real.cos φ)) * Real.sin φ : ℝ) : ℂ) := by
      ext φ; rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hre, intervalIntegral.integral_ofReal, polar_ortho_eq_zero m₁ hn, Complex.ofReal_zero,
      mul_zero]
  · exact sphericalInner_eq_zero_of_ne_order n₁ n₂ hm

/-- Unit $L^2(\mathbb{S}^2)$ norm of every complex spherical harmonic $Y_n^m$ with $|m| \le n$:
$\langle Y_n^m, Y_n^m \rangle_{\mathbb{S}^2} = 1$. -/
theorem sphericalInner_sphericalHarmonic_self {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) :
    sphericalInner (sphericalHarmonic n m) (sphericalHarmonic n m) = 1 := by
  rw [sphericalHarmonic_sep, sphericalInner_mul_sep]
  have hazim : ∫ θ in (0 : ℝ)..(2 * π),
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
        star (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) = (2 * π : ℂ) := by
    have hfun : (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
        star (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) = fun _ ↦ (1 : ℂ) := by
      ext θ; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
        show Complex.I * (m : ℂ) * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (m : ℂ) * (θ : ℂ)) = 0
          by simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]; ring,
        Complex.exp_zero]
    rw [hfun]; simp
  have hre : (fun φ : ℝ ↦
        ((normFactor n m * Real.assocLegendre n m (Real.cos φ) : ℝ) : ℂ) *
          star ((normFactor n m * Real.assocLegendre n m (Real.cos φ) : ℝ) : ℂ) *
          (Real.sin φ : ℂ)) =
      fun φ ↦ (((normFactor n m * Real.assocLegendre n m (Real.cos φ)) *
        (normFactor n m * Real.assocLegendre n m (Real.cos φ)) * Real.sin φ : ℝ) : ℂ) := by
    ext φ; rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [hazim, hre, intervalIntegral.integral_ofReal, polar_norm_sq_eq hm]
  have hpiC : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  push_cast; field_simp [hpiC]

/-- Full Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of complex spherical harmonics:
for $|m_1| \le n_1$ and $|m_2| \le n_2$,
$\langle Y_{n_1}^{m_1}, Y_{n_2}^{m_2} \rangle_{\mathbb{S}^2} = \delta_{(n_1, m_1), (n_2, m_2)}$. -/
theorem sphericalInner_sphericalHarmonic {n₁ n₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (n₁ : ℤ)) (hm₂ : |m₂| ≤ (n₂ : ℤ)) :
    sphericalInner (sphericalHarmonic n₁ m₁) (sphericalHarmonic n₂ m₂) =
      if (n₁, m₁) = (n₂, m₂) then 1 else 0 := by
  split_ifs with heq
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact sphericalInner_sphericalHarmonic_self hm₁
  · exact sphericalInner_sphericalHarmonic_eq_zero_of_ne heq

-- ## Real spherical harmonic inner products and N = 2 orthonormal basis

/-- Real inner product between $X_{n_1}^m$ and $X_{n_2}^m$ vanishes when $n_1 \ne n_2$. -/
theorem sphericalInnerReal_re_re_of_ne_degree {n₁ n₂ : ℕ} (m : ℤ) (hne : n₁ ≠ n₂) :
    sphericalInnerReal (sphericalHarmonicRe n₁ m) (sphericalHarmonicRe n₂ m) = 0 := by
  rw [sphericalHarmonicRe_sep, sphericalHarmonicRe_sep, sphericalInnerReal_mul_sep,
    polar_ortho_eq_zero m hne, mul_zero]

/-- Real inner product between $Z_{n_1}^m$ and $Z_{n_2}^m$ vanishes when $n_1 \ne n_2$. -/
theorem sphericalInnerReal_im_im_of_ne_degree {n₁ n₂ : ℕ} (m : ℤ) (hne : n₁ ≠ n₂) :
    sphericalInnerReal (sphericalHarmonicIm n₁ m) (sphericalHarmonicIm n₂ m) = 0 := by
  rw [sphericalHarmonicIm_sep, sphericalHarmonicIm_sep, sphericalInnerReal_mul_sep,
    polar_ortho_eq_zero m hne, mul_zero]

/-- Exact $L^2(\mathbb{S}^2)$ self-inner product of $X_n^m$ for $|m| \le n$:
$1$ when $m = 0$ and $1 / 2$ when $m \ne 0$. -/
theorem sphericalInnerReal_re_self {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) :
    sphericalInnerReal (sphericalHarmonicRe n m) (sphericalHarmonicRe n m) =
      if m = 0 then 1 else 1 / 2 := by
  rw [sphericalHarmonicRe_sep, sphericalInnerReal_mul_sep, integral_cos_mul_cos_two_pi,
    polar_norm_sq_eq hm]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  by_cases hm0 : m = 0
  · subst hm0; simp; field_simp [hpi]; ring
  · simp only [hm0, ↓reduceIte, show m ≠ -m by omega, add_zero]; field_simp [hpi]

/-- Exact $L^2(\mathbb{S}^2)$ self-inner product of $Z_n^m$ for $|m| \le n$ and $m \ne 0$:
$\langle Z_n^m, Z_n^m \rangle_{\mathbb{S}^2} = 1 / 2$. -/
theorem sphericalInnerReal_im_self {n : ℕ} {m : ℤ} (hm : |m| ≤ (n : ℤ)) (hm0 : m ≠ 0) :
    sphericalInnerReal (sphericalHarmonicIm n m) (sphericalHarmonicIm n m) = 1 / 2 := by
  rw [sphericalHarmonicIm_sep, sphericalInnerReal_mul_sep, integral_sin_mul_sin_two_pi,
    polar_norm_sq_eq hm]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  simp only [↓reduceIte, show m ≠ -m by omega, sub_zero]; field_simp [hpi]

/-- $L^2(\mathbb{S}^2)$-orthonormal real spherical harmonic basis for maximum degree $N = 2$
indexed by `Fin 9`: $Y_i = \tilde{Y}_i / \sqrt{\langle \tilde{Y}_i, \tilde{Y}_i \rangle}$. -/
def normalizedRealBasisN2 (i : Fin 9) (θ φ : ℝ) : ℝ :=
  realBasisN2 i θ φ / Real.sqrt (sphericalInnerReal (realBasisN2 i) (realBasisN2 i))

lemma normalizedRealBasisN2_def (i : Fin 9) (θ φ : ℝ) :
    normalizedRealBasisN2 i θ φ =
      realBasisN2 i θ φ / Real.sqrt (sphericalInnerReal (realBasisN2 i) (realBasisN2 i)) := rfl

private def realBasisN2Mode : Fin 9 → Bool × ℕ × ℤ
  | ⟨0, _⟩ => (false, 0, 0) | ⟨1, _⟩ => (true, 1, 1)  | ⟨2, _⟩ => (false, 1, 0)
  | ⟨3, _⟩ => (false, 1, 1) | ⟨4, _⟩ => (true, 2, 2)  | ⟨5, _⟩ => (true, 2, 1)
  | ⟨6, _⟩ => (false, 2, 0) | ⟨7, _⟩ => (false, 2, 1) | ⟨8, _⟩ => (false, 2, 2)

private lemma realBasisN2_eq_mode (i : Fin 9) :
    realBasisN2 i = if (realBasisN2Mode i).1 then
      sphericalHarmonicIm (realBasisN2Mode i).2.1 (realBasisN2Mode i).2.2
    else sphericalHarmonicRe (realBasisN2Mode i).2.1 (realBasisN2Mode i).2.2 := by
  fin_cases i <;> rfl

private lemma realBasisN2Mode_inj : Function.Injective realBasisN2Mode := by decide

private lemma realBasisN2Mode_nonneg (i : Fin 9) : 0 ≤ (realBasisN2Mode i).2.2 := by
  fin_cases i <;> decide

private lemma sphericalInnerReal_realBasisN2_self (i : Fin 9) :
    sphericalInnerReal (realBasisN2 i) (realBasisN2 i) =
      if i = 0 ∨ i = 2 ∨ i = 6 then 1 else 1 / 2 := by
  fin_cases i <;> first
    | simpa using sphericalInnerReal_re_self (n := 0) (m := 0) (by norm_num)
    | simpa using sphericalInnerReal_im_self (n := 1) (m := 1) (by norm_num) (by norm_num)
    | simpa using sphericalInnerReal_re_self (n := 1) (m := 0) (by norm_num)
    | simpa using sphericalInnerReal_re_self (n := 1) (m := 1) (by norm_num)
    | simpa using sphericalInnerReal_im_self (n := 2) (m := 2) (by norm_num) (by norm_num)
    | simpa using sphericalInnerReal_im_self (n := 2) (m := 1) (by norm_num) (by norm_num)
    | simpa using sphericalInnerReal_re_self (n := 2) (m := 0) (by norm_num)
    | simpa using sphericalInnerReal_re_self (n := 2) (m := 1) (by norm_num)
    | simpa using sphericalInnerReal_re_self (n := 2) (m := 2) (by norm_num)

private lemma sphericalInnerReal_realBasisN2_of_ne {i j : Fin 9} (hij : i ≠ j) :
    sphericalInnerReal (realBasisN2 i) (realBasisN2 j) = 0 := by
  have hmode : realBasisN2Mode i ≠ realBasisN2Mode j := fun h ↦ hij (realBasisN2Mode_inj h)
  rw [realBasisN2_eq_mode i, realBasisN2_eq_mode j]
  rcases h1 : (realBasisN2Mode i).1 with _ | _ <;> rcases h2 : (realBasisN2Mode j).1 with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hm : (realBasisN2Mode i).2.2 = (realBasisN2Mode j).2.2
    · rw [hm]; exact sphericalInnerReal_re_re_of_ne_degree _ fun hn ↦
        hmode (Prod.ext (by rw [h1, h2]) (Prod.ext hn hm))
    · exact sphericalInnerReal_re_re_of_abs_ne _ _
        (by rw [abs_of_nonneg (realBasisN2Mode_nonneg i),
          abs_of_nonneg (realBasisN2Mode_nonneg j)]; exact hm)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact sphericalInnerReal_re_im _ _ _ _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sphericalInnerReal_comm]; exact sphericalInnerReal_re_im _ _ _ _
  · simp only [↓reduceIte]
    by_cases hm : (realBasisN2Mode i).2.2 = (realBasisN2Mode j).2.2
    · rw [hm]; exact sphericalInnerReal_im_im_of_ne_degree _ fun hn ↦
        hmode (Prod.ext (by rw [h1, h2]) (Prod.ext hn hm))
    · exact sphericalInnerReal_im_im_of_abs_ne _ _
        (by rw [abs_of_nonneg (realBasisN2Mode_nonneg i),
          abs_of_nonneg (realBasisN2Mode_nonneg j)]; exact hm)

/-- Full $9 \times 9$ $L^2(\mathbb{S}^2)$ orthonormality of
`SphericalHarmonic.normalizedRealBasisN2`:
$\langle Y_i, Y_j \rangle_{\mathbb{S}^2} = \delta_{i, j}$. -/
theorem sphericalInnerReal_normalizedRealBasisN2 (i j : Fin 9) :
    sphericalInnerReal (normalizedRealBasisN2 i) (normalizedRealBasisN2 j) =
      if i = j then 1 else 0 := by
  have hfun (k : Fin 9) : normalizedRealBasisN2 k = fun θ φ ↦
      (Real.sqrt (sphericalInnerReal (realBasisN2 k) (realBasisN2 k)))⁻¹ * realBasisN2 k θ φ := by
    ext θ φ; rw [normalizedRealBasisN2_def, div_eq_inv_mul]
  rw [hfun i, hfun j, sphericalInnerReal_const_mul]
  split_ifs with hij
  · subst hij
    have hpos : 0 < sphericalInnerReal (realBasisN2 i) (realBasisN2 i) := by
      rw [sphericalInnerReal_realBasisN2_self]; split_ifs <;> norm_num
    rw [← mul_inv, ← sq, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [sphericalInnerReal_realBasisN2_of_ne hij, mul_zero]

-- ## Positive and negative [Nontrivial] witnesses

/-- Positive witness: $\langle Y_1^0, Y_1^0 \rangle_{\mathbb{S}^2} = 1 \ne 0$. -/
theorem sphericalInner_one_zero_self_ne_zero :
    sphericalInner (sphericalHarmonic 1 0) (sphericalHarmonic 1 0) ≠ 0 := by
  rw [sphericalInner_sphericalHarmonic_self (n := 1) (m := 0) (by norm_num)]; exact one_ne_zero

/-- Negative (orthogonality) witness: distinct basis modes $Y_0, Y_1$ have zero inner product. -/
theorem sphericalInnerReal_normalizedRealBasisN2_zero_one_eq_zero :
    sphericalInnerReal (normalizedRealBasisN2 0) (normalizedRealBasisN2 1) = 0 := by
  simpa using sphericalInnerReal_normalizedRealBasisN2 0 1

/-- Positive witness on `Fin 9`: normalized basis mode $Y_1$ has unit $L^2(\mathbb{S}^2)$ norm. -/
theorem sphericalInnerReal_normalizedRealBasisN2_one_self_ne_zero :
    sphericalInnerReal (normalizedRealBasisN2 1) (normalizedRealBasisN2 1) ≠ 0 := by
  rw [sphericalInnerReal_normalizedRealBasisN2]; norm_num

end SphericalHarmonic
