module

public import PaperLib.Algebra.Polynomial.QuarticPositivity

import Mathlib.Topology.Algebra.Polynomial

/-!
# Half-Line Nonnegativity Criteria for Real Quartic Polynomials

This module establishes explicit radical and discriminant necessary and sufficient conditions for
half-line nonnegativity of degree-$4$ real univariate polynomials
$a t^4 + b t^3 + c t^2 + d t + e$ with $a > 0$ and $e > 0$ on $(0, \infty)$ and $[0, \infty)$
(following Ulrich and Watson, *SIAM J. Numer. Anal.* 31(3), 728–741, 1994, and Qi, Song, and
Zhang, *Comput. Appl. Math.* 41, 80, 2022). All results are proved under standard Lean axioms.

We prove the half-line nonnegativity criteria `Polynomial.quartic_nonneg_on_Ioi_iff` and
`Polynomial.quartic_nonneg_on_Ici_iff`, provide the polynomial-carrier bridges
`Polynomial.quarticPoly_nonneg_on_Ioi_iff` and `Polynomial.quarticPoly_nonneg_on_Ici_iff`, and
exhibit concrete witnesses showing that a quartic nonnegative on $(0, \infty)$ may have strictly
negative scaled Cayley discriminant and strictly negative values on $(-\infty, 0)$.

## Main declarations

- `Polynomial.quartic_nonneg_on_Ioi_iff`, `Polynomial.quartic_nonneg_on_Ici_iff`
- `Polynomial.quarticPoly_nonneg_on_Ioi_iff`, `Polynomial.quarticPoly_nonneg_on_Ici_iff`
- `Polynomial.exists_quartic_nonneg_Ioi_cayleyDisc_neg`,
  `Polynomial.exists_quartic_nonneg_Ioi_not_global`
-/

public section

namespace Polynomial

section RealQuarticFactorization

private lemma exists_ferrari_pos_root_of_ne_zero {p q r : ℝ} (hq : q ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧
      (s ^ 2) ^ 3 + 2 * p * (s ^ 2) ^ 2 + (p ^ 2 - 4 * r) * (s ^ 2) - q ^ 2 = 0 := by
  set g : ℝ[X] := X ^ 3 + C (2 * p) * X ^ 2 + C (p ^ 2 - 4 * r) * X - C (q ^ 2)
  have hg_eval : ∀ x : ℝ, g.eval x = x ^ 3 + 2 * p * x ^ 2 + (p ^ 2 - 4 * r) * x - q ^ 2 := by
    intro x; simp only [g, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hg0 : g.eval 0 < 0 := by rw [hg_eval]; linarith [sq_pos_of_ne_zero hq]
  set M : ℝ := max 1 (|2 * p| + |p ^ 2 - 4 * r| + q ^ 2 + 1)
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hgM : 0 ≤ g.eval M := by
    rw [hg_eval]
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have h1 : -(|2 * p| * M ^ 2) ≤ 2 * p * M ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (neg_abs_le (2 * p)) (sq_nonneg M)]
    have h2 : -(|p ^ 2 - 4 * r| * M) ≤ (p ^ 2 - 4 * r) * M := by
      linarith [mul_le_mul_of_nonneg_right (neg_abs_le (p ^ 2 - 4 * r)) hM_pos.le]
    have h3 : |p ^ 2 - 4 * r| * M ≤ |p ^ 2 - 4 * r| * M ^ 2 :=
      mul_le_mul_of_nonneg_left hM2 (abs_nonneg _)
    have h4 : q ^ 2 ≤ q ^ 2 * M ^ 2 := by nlinarith [sq_nonneg q]
    have hmul := mul_le_mul_of_nonneg_right (le_max_right 1 _ : _ ≤ M) (sq_nonneg M)
    linarith [sq_pos_of_pos hM_pos, show M * M ^ 2 = M ^ 3 by ring1]
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hM_pos.le g.continuousOn ⟨hg0.le, hgM⟩
  change g.eval z = 0 at hz_eq
  have hz_pos : 0 < z := lt_of_le_of_ne hz_mem.1 (by rintro rfl; linarith)
  refine ⟨√z, (Real.sqrt_pos.mpr hz_pos).ne', ?_⟩
  rw [Real.sq_sqrt hz_pos.le, ← hg_eval]
  exact hz_eq

private lemma depressed_quartic_eq_mul_quadratics {p q r s : ℝ} (hs : s ≠ 0)
    (hroot : (s ^ 2) ^ 3 + 2 * p * (s ^ 2) ^ 2 + (p ^ 2 - 4 * r) * (s ^ 2) - q ^ 2 = 0) :
    X ^ 4 + C p * X ^ 2 + C q * X + C r =
      (X ^ 2 + C s * X + C ((s ^ 3 + p * s - q) / (2 * s))) *
        (X ^ 2 + C (-s) * X + C ((s ^ 3 + p * s + q) / (2 * s))) := by
  have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs
  apply mul_left_cancel₀ (C_ne_zero.mpr (by positivity : 4 * s ^ 2 ≠ 0))
  have hc1 : C (2 * s) * C ((s ^ 3 + p * s - q) / (2 * s)) = C (s ^ 3 + p * s - q) := by
    rw [← C_mul, mul_div_cancel₀ _ h2s]
  have hc2 : C (2 * s) * C ((s ^ 3 + p * s + q) / (2 * s)) = C (s ^ 3 + p * s + q) := by
    rw [← C_mul, mul_div_cancel₀ _ h2s]
  have hc3 : C (4 * s ^ 2) = C (2 * s) * C (2 * s) := by rw [← C_mul]; congr 1; ring1
  have hc4 : C (2 * s ^ 2) = C (2 * s) * C s := by rw [← C_mul]; congr 1; ring1
  have hc5 : C (-2 * s ^ 2) = C (2 * s) * C (-s) := by rw [← C_mul]; congr 1; ring1
  have hleft : C (2 * s) * (X ^ 2 + C s * X + C ((s ^ 3 + p * s - q) / (2 * s))) =
      C (2 * s) * X ^ 2 + C (2 * s ^ 2) * X + C (s ^ 3 + p * s - q) := by
    rw [mul_add, mul_add, ← mul_assoc, ← hc4, hc1]
  have hright : C (2 * s) * (X ^ 2 + C (-s) * X + C ((s ^ 3 + p * s + q) / (2 * s))) =
      C (2 * s) * X ^ 2 + C (-2 * s ^ 2) * X + C (s ^ 3 + p * s + q) := by
    rw [mul_add, mul_add, ← mul_assoc, ← hc5, hc2]
  have hprod : C (4 * s ^ 2) *
      ((X ^ 2 + C s * X + C ((s ^ 3 + p * s - q) / (2 * s))) *
        (X ^ 2 + C (-s) * X + C ((s ^ 3 + p * s + q) / (2 * s)))) =
      (C (2 * s) * X ^ 2 + C (2 * s ^ 2) * X + C (s ^ 3 + p * s - q)) *
        (C (2 * s) * X ^ 2 + C (-2 * s ^ 2) * X + C (s ^ 3 + p * s + q)) := by
    rw [hc3, ← hleft, ← hright]; ring1
  rw [hprod]
  have hid : C (4 * s ^ 2) * (X ^ 4 + C p * X ^ 2 + C q * X + C r) -
      (C (2 * s) * X ^ 2 + C (2 * s ^ 2) * X + C (s ^ 3 + p * s - q)) *
        (C (2 * s) * X ^ 2 + C (-2 * s ^ 2) * X + C (s ^ 3 + p * s + q)) =
      -C ((s ^ 2) ^ 3 + 2 * p * (s ^ 2) ^ 2 + (p ^ 2 - 4 * r) * (s ^ 2) - q ^ 2) := by
    simp only [C_sub, C_add, C_mul, C_pow, C_neg, C_ofNat]; ring1
  rw [hroot, C_0, neg_zero] at hid
  exact sub_eq_zero.mp hid

private lemma exists_depressed_quartic_real_quadratics (p q r : ℝ) :
    ∃ u v w z : ℝ,
      X ^ 4 + C p * X ^ 2 + C q * X + C r =
        (X ^ 2 + C u * X + C v) * (X ^ 2 + C w * X + C z) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hdisc : 0 ≤ p ^ 2 - 4 * r
    · set d := √(p ^ 2 - 4 * r)
      have hd_sq : d ^ 2 = p ^ 2 - 4 * r := Real.sq_sqrt hdisc
      refine ⟨0, (p + d) / 2, 0, (p - d) / 2, ?_⟩
      simp only [C_0, zero_mul, add_zero]
      have hid : (X ^ 2 + C ((p + d) / 2)) * (X ^ 2 + C ((p - d) / 2)) =
          X ^ 4 + C ((p + d) / 2 + (p - d) / 2) * X ^ 2 +
            C (((p + d) / 2) * ((p - d) / 2)) := by simp only [C_add, C_mul]; ring1
      rw [hid, show (p + d) / 2 + (p - d) / 2 = p by ring1,
        show ((p + d) / 2) * ((p - d) / 2) = r by
          rw [show ((p + d) / 2) * ((p - d) / 2) = (p ^ 2 - d ^ 2) / 4 by ring1, hd_sq]; ring1]
    · push Not at hdisc
      have hr_pos : 0 < r := by nlinarith [sq_nonneg p]
      set ω := √r
      have hω_sq : ω ^ 2 = r := Real.sq_sqrt hr_pos.le
      have h2ω : 0 < 2 * ω - p := by nlinarith [Real.sqrt_pos.mpr hr_pos]
      set s := √(2 * ω - p)
      have hs_sq : s ^ 2 = 2 * ω - p := Real.sq_sqrt h2ω.le
      refine ⟨s, ω, -s, ω, ?_⟩
      simp only [C_0, zero_mul, add_zero, C_neg]
      have hid : (X ^ 2 + C s * X + C ω) * (X ^ 2 + -C s * X + C ω) =
          X ^ 4 + C (2 * ω - s ^ 2) * X ^ 2 + C (ω ^ 2) := by
        simp only [C_sub, C_mul, C_pow, C_ofNat]; ring1
      rw [hid, hs_sq, hω_sq, show 2 * ω - (2 * ω - p) = p by ring1]
  · obtain ⟨s, hs, hroot⟩ := exists_ferrari_pos_root_of_ne_zero hq
    exact ⟨s, (s ^ 3 + p * s - q) / (2 * s), -s, (s ^ 3 + p * s + q) / (2 * s),
      depressed_quartic_eq_mul_quadratics hs hroot⟩

private lemma exists_monic_quartic_real_quadratics (b₃ b₂ b₁ b₀ : ℝ) :
    ∃ u v w z : ℝ,
      X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ =
        (X ^ 2 + C u * X + C v) * (X ^ 2 + C w * X + C z) := by
  set c := b₃ / 4
  set p := b₂ - 3 * b₃ ^ 2 / 8
  set q := b₁ - b₃ * b₂ / 2 + b₃ ^ 3 / 8
  set r := b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256
  have hshift : (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀).comp (X - C c) =
      X ^ 4 + C p * X ^ 2 + C q * X + C r := by
    have h1 : (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀).comp (X - C c) =
        X ^ 4 + C (b₃ - 4 * c) * X ^ 3 + C (b₂ - 3 * b₃ * c + 6 * c ^ 2) * X ^ 2 +
          C (b₁ - 2 * b₂ * c + 3 * b₃ * c ^ 2 - 4 * c ^ 3) * X +
          C (b₀ - b₁ * c + b₂ * c ^ 2 - b₃ * c ^ 3 + c ^ 4) := by
      simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp,
        C_sub, C_add, C_mul, C_pow, C_ofNat]; ring1
    rw [h1, show b₃ - 4 * c = 0 by simp only [c]; ring1,
      show b₂ - 3 * b₃ * c + 6 * c ^ 2 = p by simp only [c, p]; ring1,
      show b₁ - 2 * b₂ * c + 3 * b₃ * c ^ 2 - 4 * c ^ 3 = q by simp only [c, q]; ring1,
      show b₀ - b₁ * c + b₂ * c ^ 2 - b₃ * c ^ 3 + c ^ 4 = r by simp only [c, r]; ring1,
      C_0, zero_mul, add_zero]
  obtain ⟨u₀, v₀, w₀, z₀, hdep⟩ := exists_depressed_quartic_real_quadratics p q r
  have hcomp := congr_arg (fun f : ℝ[X] ↦ f.comp (X + C c)) hshift
  have hcomp_lhs : ((X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀).comp
      (X - C c)).comp (X + C c) = X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ := by
    rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
  rw [hcomp_lhs, hdep, mul_comp] at hcomp
  refine ⟨u₀ + 2 * c, c ^ 2 + u₀ * c + v₀, w₀ + 2 * c, c ^ 2 + w₀ * c + z₀, ?_⟩
  rw [hcomp]
  congr 1 <;>
    (simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, C_add, C_mul, C_pow, C_ofNat]; ring1)

private lemma exists_pos_neg_roots_of_const_neg {u v : ℝ} (hv : v < 0) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₂ < 0 ∧
      X ^ 2 + C u * X + C v = (X - C r₁) * (X - C r₂) := by
  have hΔ : 0 < u ^ 2 - 4 * v := by nlinarith [sq_nonneg u]
  set s := √(u ^ 2 - 4 * v)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs_sq : s ^ 2 = u ^ 2 - 4 * v := Real.sq_sqrt hΔ.le
  refine ⟨(-u + s) / 2, (-u - s) / 2, by nlinarith, by nlinarith, ?_⟩
  have hid : (X - C ((-u + s) / 2)) * (X - C ((-u - s) / 2)) =
      X ^ 2 + C (-((-u + s) / 2 + (-u - s) / 2)) * X +
        C (((-u + s) / 2) * ((-u - s) / 2)) := by simp only [C_neg, C_add, C_mul]; ring1
  rw [hid, show -((-u + s) / 2 + (-u - s) / 2) = u by ring1,
    show ((-u + s) / 2) * ((-u - s) / 2) = v by
      rw [show ((-u + s) / 2) * ((-u - s) / 2) = (u ^ 2 - s ^ 2) / 4 by ring1, hs_sq]; ring1]

private lemma exists_unit_quartic_pos_quadratics (B C₀ D : ℝ) :
    ∃ p₁ q₁ p₂ q₂ : ℝ, 0 < q₁ ∧ 0 < q₂ ∧ q₁ * q₂ = 1 ∧
      B = p₁ + p₂ ∧ C₀ = q₁ + q₂ + p₁ * p₂ ∧ D = p₁ * q₂ + p₂ * q₁ := by
  obtain ⟨u₁, v₁, u₂, v₂, hfac⟩ := exists_monic_quartic_real_quadratics B C₀ D 1
  have hexp : ∀ p₁ q₁ p₂ q₂ : ℝ,
      (X ^ 2 + C p₁ * X + C q₁) * (X ^ 2 + C p₂ * X + C q₂) =
        quarticPoly 1 (p₁ + p₂) (q₁ + q₂ + p₁ * p₂) (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) := by
    intro p₁ q₁ p₂ q₂; simp only [quarticPoly_def, C_1, C_add, C_mul]; ring1
  have hmon : X ^ 4 + C B * X ^ 3 + C C₀ * X ^ 2 + C D * X + C 1 =
      quarticPoly 1 B C₀ D 1 := by simp only [quarticPoly_def, C_1]; ring1
  have h1 := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp
    (hmon.symm.trans (hfac.trans (hexp _ _ _ _)))
  rcases h1 with ⟨-, hB, hC, hD, hv⟩
  rcases lt_or_ge 0 v₁ with hv₁ | hv₁
  · exact ⟨u₁, v₁, u₂, v₂, hv₁, by nlinarith, hv.symm, hB, hC, hD⟩
  · have hv₁_lt : v₁ < 0 := lt_of_le_of_ne hv₁ (by rintro rfl; norm_num at hv)
    have hv₂_lt : v₂ < 0 := by nlinarith
    obtain ⟨r₁, r₂, hr₁, hr₂, hf₁⟩ := exists_pos_neg_roots_of_const_neg hv₁_lt
    obtain ⟨r₃, r₄, hr₃, hr₄, hf₂⟩ := exists_pos_neg_roots_of_const_neg hv₂_lt
    have hfac' : X ^ 4 + C B * X ^ 3 + C C₀ * X ^ 2 + C D * X + C 1 =
        (X ^ 2 + C (-(r₁ + r₃)) * X + C (r₁ * r₃)) *
          (X ^ 2 + C (-(r₂ + r₄)) * X + C (r₂ * r₄)) := by
      rw [hfac, hf₁, hf₂]; simp only [C_neg, C_add, C_mul]; ring1
    have h2 := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp
      (hmon.symm.trans (hfac'.trans (hexp _ _ _ _)))
    rcases h2 with ⟨-, hB', hC', hD', hq⟩
    exact ⟨-(r₁ + r₃), r₁ * r₃, -(r₂ + r₄), r₂ * r₄,
      mul_pos hr₁ hr₃, mul_pos_of_neg_of_neg hr₂ hr₄, hq.symm, hB', hC', hD'⟩

private lemma exists_unit_quartic_param (B C₀ D : ℝ) :
    ∃ r s₁ s₂ : ℝ, 0 < r ∧
      B = 2 * r * s₁ + 2 * r⁻¹ * s₂ ∧
      C₀ = (r - r⁻¹) ^ 2 + 2 + 4 * s₁ * s₂ ∧
      D = 2 * r⁻¹ * s₁ + 2 * r * s₂ ∧
      ∀ u : ℝ, u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1 =
        (u ^ 2 + 2 * r * s₁ * u + r ^ 2) * (u ^ 2 + 2 * r⁻¹ * s₂ * u + r⁻¹ ^ 2) := by
  obtain ⟨p₁, q₁, p₂, q₂, hq₁, -, hq₁₂, hB, hC, hD⟩ := exists_unit_quartic_pos_quadratics B C₀ D
  obtain ⟨r, hr, hr_sq⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = q₁ :=
    ⟨√q₁, Real.sqrt_pos.mpr hq₁, Real.sq_sqrt hq₁.le⟩
  have hr_ne : r ≠ 0 := hr.ne'
  have hrri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_ne
  have hri_sq : r⁻¹ ^ 2 = q₂ := by
    apply mul_left_cancel₀ hq₁.ne'
    calc q₁ * r⁻¹ ^ 2 = (r * r⁻¹) ^ 2 := by rw [← hr_sq]; ring1
      _ = 1 := by rw [hrri, one_pow]
      _ = q₁ * q₂ := hq₁₂.symm
  obtain ⟨s₁, hp₁⟩ : ∃ s₁ : ℝ, 2 * r * s₁ = p₁ :=
    ⟨p₁ / (2 * r), mul_div_cancel₀ p₁ (mul_ne_zero two_ne_zero hr_ne)⟩
  obtain ⟨s₂, hp₂⟩ : ∃ s₂ : ℝ, 2 * r⁻¹ * s₂ = p₂ :=
    ⟨p₂ / (2 * r⁻¹), mul_div_cancel₀ p₂ (mul_ne_zero two_ne_zero (inv_ne_zero hr_ne))⟩
  have hB' : B = 2 * r * s₁ + 2 * r⁻¹ * s₂ := by rw [hp₁, hp₂, hB]
  have hC' : C₀ = (r - r⁻¹) ^ 2 + 2 + 4 * s₁ * s₂ := by
    rw [hC, ← hr_sq, ← hri_sq, ← hp₁, ← hp₂]
    linear_combination (2 + 4 * s₁ * s₂) * hrri
  have hD' : D = 2 * r⁻¹ * s₁ + 2 * r * s₂ := by
    rw [hD, ← hr_sq, ← hri_sq, ← hp₁, ← hp₂]
    linear_combination (2 * r⁻¹ * s₁ + 2 * r * s₂) * hrri
  refine ⟨r, s₁, s₂, hr, hB', hC', hD', fun u ↦ ?_⟩
  rw [hB', hC', hD']
  linear_combination (-(r * r⁻¹ + 1) - (2 * r⁻¹ * s₁ + 2 * r * s₂) * u +
    (-4 * s₁ * s₂ - 2) * u ^ 2) * hrri

end RealQuarticFactorization

section HalfLineNormalized

private lemma unit_quartic_cayleyDisc_param {r : ℝ} (hr : r ≠ 0) (s₁ s₂ : ℝ) :
    quarticCayleyDisc 1 (2 * r * s₁ + 2 * r⁻¹ * s₂)
        ((r - r⁻¹) ^ 2 + 2 + 4 * s₁ * s₂) (2 * r⁻¹ * s₁ + 2 * r * s₂) 1 =
      432 * (s₁ ^ 2 - 1) * (s₂ ^ 2 - 1) *
        ((r - r⁻¹) ^ 4 + 4 * (r - r⁻¹) ^ 2 * (1 - s₁ * s₂) + 4 * (s₁ - s₂) ^ 2) ^ 2 := by
  have hrri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  set z := r - r⁻¹
  set B := 2 * r * s₁ + 2 * r⁻¹ * s₂
  set D := 2 * r⁻¹ * s₁ + 2 * r * s₂
  set C₀ := z ^ 2 + 2 + 4 * s₁ * s₂
  have hBD : B * D = 4 * (s₁ ^ 2 + s₂ ^ 2 + (z ^ 2 + 2) * s₁ * s₂) := by
    simp only [B, D, z]
    linear_combination 4 * (s₁ ^ 2 + 2 * s₁ * s₂ + s₂ ^ 2) * hrri
  have hB2D2 : B ^ 2 + D ^ 2 = 4 * (z ^ 2 + 2) * (s₁ ^ 2 + s₂ ^ 2) + 16 * s₁ * s₂ := by
    simp only [B, D, z]
    linear_combination (8 * (s₁ ^ 2 + s₂ ^ 2) + 16 * s₁ * s₂) * hrri
  change quarticCayleyDisc 1 B C₀ D 1 =
    432 * (s₁ ^ 2 - 1) * (s₂ ^ 2 - 1) *
      (z ^ 4 + 4 * z ^ 2 * (1 - s₁ * s₂) + 4 * (s₁ - s₂) ^ 2) ^ 2
  have hrew : quarticCayleyDisc 1 B C₀ D 1 =
      4 * (12 - 3 * (B * D) + C₀ ^ 2) ^ 3 -
        (72 * C₀ + 9 * (B * D) * C₀ - 2 * C₀ ^ 3 - 27 * (B ^ 2 + D ^ 2)) ^ 2 := by
    rw [quarticCayleyDisc_def]; ring1
  rw [hrew, hBD, hB2D2]
  simp only [C₀]
  ring1

private lemma eq_one_of_pos_of_pow_four_eq_one {r : ℝ} (hr : 0 < r) (hr4 : r ^ 4 = 1) :
    r = 1 := by
  have hpos : 0 < (r + 1) * (r ^ 2 + 1) := mul_pos (by linarith) (by positivity)
  have h0 : (r - 1) * ((r + 1) * (r ^ 2 + 1)) = 0 := by linear_combination hr4
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hpos.ne')

private lemma quad_nonneg_on_Ioi_of_ge_neg_one {κ s : ℝ} (hκ : 0 < κ) (hs : -1 ≤ s) {u : ℝ}
    (hu : 0 < u) : 0 ≤ u ^ 2 + 2 * κ * s * u + κ ^ 2 := by
  rw [show u ^ 2 + 2 * κ * s * u + κ ^ 2 = (u - κ) ^ 2 + 2 * κ * (s + 1) * u by ring1]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hu.le)

private lemma quad_nonneg_at_of_right_nbhd {x₀ p c δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ t : ℝ, 0 < t → t < δ₀ → 0 ≤ (x₀ + t) ^ 2 + p * (x₀ + t) + c) :
    0 ≤ x₀ ^ 2 + p * x₀ + c := by
  by_contra hlt
  push Not at hlt
  set g₀ := x₀ ^ 2 + p * x₀ + c
  set m := 2 * x₀ + p
  set K := 2 * (|m| + 1)
  have hK : 0 < K := by positivity
  set t := min (δ₀ / 2) (min (1 / 2) ((-g₀) / K))
  have ht_pos : 0 < t := lt_min (by linarith) (lt_min (by norm_num) (div_pos (by linarith) hK))
  have ht_lt : t < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_half : t ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have htK : t * K ≤ -g₀ := (le_div_iff₀ hK).mp (le_trans (min_le_right _ _) (min_le_right _ _))
  have hm : m * t ≤ |m| * t := mul_le_mul_of_nonneg_right (le_abs_self m) ht_pos.le
  have ht_sq : t ^ 2 ≤ t := by nlinarith
  have hval := h t ht_pos ht_lt
  rw [show (x₀ + t) ^ 2 + p * (x₀ + t) + c = g₀ + m * t + t ^ 2 by simp only [g₀, m]; ring1]
    at hval
  simp only [K] at htK
  nlinarith [abs_nonneg m]

private lemma quad_nonpos_at_of_right_nbhd {x₀ p c δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ t : ℝ, 0 < t → t < δ₀ → (x₀ + t) ^ 2 + p * (x₀ + t) + c ≤ 0) :
    x₀ ^ 2 + p * x₀ + c ≤ 0 := by
  by_contra hgt
  push Not at hgt
  set g₀ := x₀ ^ 2 + p * x₀ + c
  set m := 2 * x₀ + p
  set K := 2 * (|m| + 1)
  have hK : 0 < K := by positivity
  set t := min (δ₀ / 2) (min (1 / 2) (g₀ / K))
  have ht_pos : 0 < t := lt_min (by linarith) (lt_min (by norm_num) (div_pos hgt hK))
  have ht_lt : t < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htK : t * K ≤ g₀ := (le_div_iff₀ hK).mp (le_trans (min_le_right _ _) (min_le_right _ _))
  have hm : -(|m| * t) ≤ m * t := by
    linarith [mul_le_mul_of_nonneg_right (neg_abs_le m) ht_pos.le]
  have hval := h t ht_pos ht_lt
  rw [show (x₀ + t) ^ 2 + p * (x₀ + t) + c = g₀ + m * t + t ^ 2 by simp only [g₀, m]; ring1]
    at hval
  simp only [K] at htK
  nlinarith [sq_nonneg t, abs_nonneg m]

private lemma quad_eval_eq_zero_of_Ioi_mul_nonneg {α β p c : ℝ} (hα : 0 < α) (hαβ : α < β)
    (h : ∀ u : ℝ, 0 < u → 0 ≤ (u - α) * (u - β) * (u ^ 2 + p * u + c)) :
    α ^ 2 + p * α + c = 0 ∧ β ^ 2 + p * β + c = 0 := by
  have hα_ge : 0 ≤ α ^ 2 + p * α + c := by
    rw [show α ^ 2 + p * α + c = (-α) ^ 2 + (-p) * (-α) + c by ring1]
    refine quad_nonneg_at_of_right_nbhd hα fun t ht_pos ht_lt ↦ ?_
    rw [show (-α + t) ^ 2 + (-p) * (-α + t) + c = (α - t) ^ 2 + p * (α - t) + c by ring1]
    have hu := h (α - t) (by linarith)
    nlinarith [show 0 < (α - t - α) * (α - t - β) by nlinarith]
  have hα_le : α ^ 2 + p * α + c ≤ 0 := by
    refine quad_nonpos_at_of_right_nbhd (sub_pos.mpr hαβ) fun t ht_pos ht_lt ↦ ?_
    have hu := h (α + t) (by linarith)
    nlinarith [show (α + t - α) * (α + t - β) < 0 by nlinarith]
  have hβ_le : β ^ 2 + p * β + c ≤ 0 := by
    rw [show β ^ 2 + p * β + c = (-β) ^ 2 + (-p) * (-β) + c by ring1]
    refine quad_nonpos_at_of_right_nbhd (sub_pos.mpr hαβ) fun t ht_pos ht_lt ↦ ?_
    rw [show (-β + t) ^ 2 + (-p) * (-β + t) + c = (β - t) ^ 2 + p * (β - t) + c by ring1]
    have hu := h (β - t) (by linarith)
    nlinarith [show (β - t - α) * (β - t - β) < 0 by nlinarith]
  have hβ_ge : 0 ≤ β ^ 2 + p * β + c := by
    refine quad_nonneg_at_of_right_nbhd zero_lt_one fun t ht_pos _ ↦ ?_
    have hu := h (β + t) (by linarith)
    nlinarith [show 0 < (β + t - α) * (β + t - β) by nlinarith]
  exact ⟨le_antisymm hα_le hα_ge, le_antisymm hβ_le hβ_ge⟩

private lemma eq_one_and_eq_of_lt_neg_one_mul_nonneg {r s₁ s₂ : ℝ} (hr : 0 < r) (hs₁ : s₁ < -1)
    (h : ∀ u : ℝ, 0 < u →
      0 ≤ (u ^ 2 + 2 * r * s₁ * u + r ^ 2) * (u ^ 2 + 2 * r⁻¹ * s₂ * u + r⁻¹ ^ 2)) :
    r = 1 ∧ s₁ = s₂ := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hs₁_sq : 1 < s₁ ^ 2 := by nlinarith
  obtain ⟨d, hd_pos, hd_sq⟩ : ∃ d : ℝ, 0 < d ∧ d ^ 2 = s₁ ^ 2 - 1 :=
    ⟨√(s₁ ^ 2 - 1), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  have hd_lt : d < -s₁ := by nlinarith
  set α := r * (-s₁ - d)
  set β := r * (-s₁ + d)
  have hα_pos : 0 < α := mul_pos hr (by linarith)
  have hαβ : α < β := by simp only [α, β]; nlinarith
  have hfac₁ : ∀ u : ℝ, u ^ 2 + 2 * r * s₁ * u + r ^ 2 = (u - α) * (u - β) := fun u ↦ by
    calc u ^ 2 + 2 * r * s₁ * u + r ^ 2
        = (u - α) * (u - β) + r ^ 2 * (d ^ 2 - (s₁ ^ 2 - 1)) := by simp only [α, β]; ring1
      _ = (u - α) * (u - β) := by rw [hd_sq, sub_self, mul_zero, add_zero]
  obtain ⟨hα, hβ⟩ := quad_eval_eq_zero_of_Ioi_mul_nonneg hα_pos hαβ fun u hu ↦ by
    rw [← hfac₁]; exact h u hu
  have hdiff : (β - α) * (α + β + 2 * r⁻¹ * s₂) = 0 := by linear_combination hβ - hα
  have hsum : α + β + 2 * r⁻¹ * s₂ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hαβ.ne')
  have hprod : r⁻¹ ^ 2 = α * β := by
    have hp : 2 * r⁻¹ * s₂ = -(α + β) := by linarith
    rw [hp] at hα; linarith
  have hab_prod : α * β = r ^ 2 := by
    calc α * β = r ^ 2 * (s₁ ^ 2 - d ^ 2) := by simp only [α, β]; ring1
      _ = r ^ 2 := by rw [hd_sq]; ring1
  have hr4 : r ^ 4 = 1 := by
    calc r ^ 4 = r ^ 2 * r ^ 2 := by ring1
      _ = r ^ 2 * r⁻¹ ^ 2 := by rw [← hprod.trans hab_prod]
      _ = (r * r⁻¹) ^ 2 := by ring1
      _ = 1 := by rw [mul_inv_cancel₀ hr_ne, one_pow]
  have hr1 : r = 1 := eq_one_of_pos_of_pow_four_eq_one hr hr4
  have hab_sum : α + β = -2 * r * s₁ := by simp only [α, β]; ring1
  subst hr1
  exact ⟨rfl, by norm_num at hab_sum hsum; linarith⟩

private lemma abs_le_four_mul_sqrt_iff {x y : ℝ} (hy : 0 ≤ y) :
    |x| ≤ 4 * √y ↔ x ^ 2 ≤ 16 * y := by
  rw [← sq_le_sq₀ (abs_nonneg x) (by positivity), sq_abs, mul_pow, Real.sq_sqrt hy]
  norm_num

private lemma unit_quartic_nonneg_on_Ioi_iff (B C₀ D : ℝ) :
    (∀ u : ℝ, 0 < u → 0 ≤ u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1) ↔
      (quarticCayleyDisc 1 B C₀ D 1 ≤ 0 ∧ 0 < B + D) ∨
      (0 ≤ B ∧ 0 ≤ D ∧ 0 ≤ 2 + C₀) ∨
      (0 ≤ quarticCayleyDisc 1 B C₀ D 1 ∧
        |B - D| ≤ 4 * √(C₀ + 2) ∧
        ((-2 ≤ C₀ ∧ C₀ ≤ 6) ∨
          (6 < C₀ ∧ -4 * √(C₀ - 2) ≤ B + D))) := by
  obtain ⟨r, s₁, s₂, hr, hB, hC, hD, hQ⟩ := exists_unit_quartic_param B C₀ D
  have hdisc_raw := unit_quartic_cayleyDisc_param hr.ne' s₁ s₂
  rw [← hB, ← hC, ← hD] at hdisc_raw
  generalize hΔ_def : quarticCayleyDisc 1 B C₀ D 1 = Δ at hdisc_raw ⊢
  generalize hz_def : r - r⁻¹ = z at hdisc_raw hC
  generalize hres_def : z ^ 4 + 4 * z ^ 2 * (1 - s₁ * s₂) + 4 * (s₁ - s₂) ^ 2 = res at hdisc_raw
  have hBD_sum : B + D = 2 * (r + r⁻¹) * (s₁ + s₂) := by rw [hB, hD]; ring1
  have hr_sum_pos : 0 < r + r⁻¹ := add_pos hr (inv_pos.mpr hr)
  have hglobal_branch3 : (∀ u : ℝ, 0 ≤ u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1) →
      0 ≤ Δ ∧ |B - D| ≤ 4 * √(C₀ + 2) ∧
        ((-2 ≤ C₀ ∧ C₀ ≤ 6) ∨ (6 < C₀ ∧ -4 * √(C₀ - 2) ≤ B + D)) := by
    intro hg
    have hgnn := (quartic_nonneg_iff zero_lt_one zero_lt_one).mp fun u ↦ by
      simpa only [one_mul] using hg u
    norm_num only [Real.sqrt_one, one_mul, mul_one] at hgnn
    rw [hΔ_def] at hgnn
    refine ⟨hgnn.1, hgnn.2.1, hgnn.2.2.imp_right fun ⟨hC_gt, hBD⟩ ↦ ⟨hC_gt, ?_⟩⟩
    linarith [(abs_le.mp hBD).1]
  constructor
  · intro h
    have h' : ∀ u : ℝ, 0 < u →
        0 ≤ (u ^ 2 + 2 * r * s₁ * u + r ^ 2) * (u ^ 2 + 2 * r⁻¹ * s₂ * u + r⁻¹ ^ 2) :=
      fun u hu ↦ hQ u ▸ h u hu
    by_cases hs₁_lt : s₁ < -1
    · obtain ⟨hr1, hs12⟩ := eq_one_and_eq_of_lt_neg_one_mul_nonneg hr hs₁_lt h'
      subst hr1 hs12
      exact Or.inr (Or.inr (hglobal_branch3 fun u ↦ by rw [hQ]; norm_num; exact mul_self_nonneg _))
    · by_cases hs₂_lt : s₂ < -1
      · obtain ⟨hri1, hs21⟩ := eq_one_and_eq_of_lt_neg_one_mul_nonneg (inv_pos.mpr hr) hs₂_lt
          fun u hu ↦ by rw [inv_inv, mul_comm]; exact h' u hu
        have hr1 : r = 1 := inv_eq_one.mp hri1
        subst hr1 hs21
        exact Or.inr (Or.inr (hglobal_branch3 fun u ↦ by
          rw [hQ]; norm_num; exact mul_self_nonneg _))
      · push Not at hs₁_lt hs₂_lt
        rcases le_or_gt s₁ 1 with hs₁_le | hs₁_gt
        · rcases le_or_gt s₂ 1 with hs₂_le | hs₂_gt
          · refine Or.inr (Or.inr (hglobal_branch3 fun u ↦ ?_))
            rw [hQ]
            have hs₁_sq : s₁ ^ 2 ≤ 1 := by nlinarith
            have hs₂_sq : s₂ ^ 2 ≤ 1 := by nlinarith
            refine mul_nonneg ?_ ?_
            · rw [show u ^ 2 + 2 * r * s₁ * u + r ^ 2 =
                  (u + r * s₁) ^ 2 + r ^ 2 * (1 - s₁ ^ 2) by ring1]
              exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg r) (by linarith))
            · rw [show u ^ 2 + 2 * r⁻¹ * s₂ * u + r⁻¹ ^ 2 =
                  (u + r⁻¹ * s₂) ^ 2 + r⁻¹ ^ 2 * (1 - s₂ ^ 2) by ring1]
              exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg r⁻¹) (by linarith))
          · refine Or.inl ⟨?_, ?_⟩
            · rw [hdisc_raw]
              have hs₁_sq : s₁ ^ 2 - 1 ≤ 0 := by nlinarith
              have hs₂_sq : 0 ≤ s₂ ^ 2 - 1 := by nlinarith
              exact mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hs₁_sq) hs₂_sq)
                (sq_nonneg res)
            · rw [hBD_sum]
              exact mul_pos (by positivity) (by linarith)
        · rcases le_or_gt s₂ 1 with hs₂_le | hs₂_gt
          · refine Or.inl ⟨?_, ?_⟩
            · rw [hdisc_raw]
              have hs₁_sq : 0 ≤ s₁ ^ 2 - 1 := by nlinarith
              have hs₂_sq : s₂ ^ 2 - 1 ≤ 0 := by nlinarith
              exact mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos
                  (mul_nonneg (by norm_num) hs₁_sq) hs₂_sq)
                (sq_nonneg res)
            · rw [hBD_sum]
              exact mul_pos (by positivity) (by linarith)
          · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
            · rw [hB]; positivity
            · rw [hD]; positivity
            · rw [hC]; nlinarith [sq_nonneg z]
  · rintro (⟨hdisc_le, hBD_pos⟩ | ⟨hB_nn, hD_nn, hC_nn⟩ | ⟨hdisc_nn, hBD_sub, hC_cases⟩) u hu
    · have hs_sum : 0 < s₁ + s₂ := by
        rw [hBD_sum] at hBD_pos
        exact pos_of_mul_pos_right hBD_pos (by positivity)
      have hs₁_ge : -1 ≤ s₁ := by
        by_contra hs₁_lt
        push Not at hs₁_lt
        have hs₂_gt : 1 < s₂ := by linarith
        have hprod : s₁ * s₂ < -1 := by nlinarith
        have hres_pos : 0 < res := by
          rw [← hres_def]
          have h1 : 0 ≤ z ^ 4 := by positivity
          have h2 : 0 ≤ 4 * z ^ 2 * (1 - s₁ * s₂) :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
          have h3 : 0 < 4 * (s₁ - s₂) ^ 2 := by nlinarith
          linarith
        have hdisc_pos : 0 < Δ := by
          rw [hdisc_raw]
          have hs₁_sq : 0 < s₁ ^ 2 - 1 := by nlinarith
          have hs₂_sq : 0 < s₂ ^ 2 - 1 := by nlinarith
          exact mul_pos (mul_pos (mul_pos (by norm_num) hs₁_sq) hs₂_sq) (sq_pos_of_pos hres_pos)
        linarith
      have hs₂_ge : -1 ≤ s₂ := by
        by_contra hs₂_lt
        push Not at hs₂_lt
        have hs₁_gt : 1 < s₁ := by linarith
        have hprod : s₁ * s₂ < -1 := by nlinarith
        have hres_pos : 0 < res := by
          rw [← hres_def]
          have h1 : 0 ≤ z ^ 4 := by positivity
          have h2 : 0 ≤ 4 * z ^ 2 * (1 - s₁ * s₂) :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
          have h3 : 0 < 4 * (s₁ - s₂) ^ 2 := by nlinarith
          linarith
        have hdisc_pos : 0 < Δ := by
          rw [hdisc_raw]
          have hs₁_sq : 0 < s₁ ^ 2 - 1 := by nlinarith
          have hs₂_sq : 0 < s₂ ^ 2 - 1 := by nlinarith
          exact mul_pos (mul_pos (mul_pos (by norm_num) hs₁_sq) hs₂_sq) (sq_pos_of_pos hres_pos)
        linarith
      rw [hQ]
      exact mul_nonneg (quad_nonneg_on_Ioi_of_ge_neg_one hr hs₁_ge hu)
        (quad_nonneg_on_Ioi_of_ge_neg_one (inv_pos.mpr hr) hs₂_ge hu)
    · rw [show u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1 =
          (u ^ 2 - 1) ^ 2 + B * u ^ 3 + (2 + C₀) * u ^ 2 + D * u by ring1]
      exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg hB_nn (pow_nonneg hu.le 3)))
        (mul_nonneg hC_nn (sq_nonneg u)))
        (mul_nonneg hD_nn hu.le)
    · have hC_ge : -2 ≤ C₀ := by rcases hC_cases with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
      rcases le_total 0 (B + D) with hBD_nn | hBD_np
      · have hBD_sq : (B - D) ^ 2 ≤ 16 * (C₀ + 2) :=
          (abs_le_four_mul_sqrt_iff (by linarith)).mp hBD_sub
        rw [show u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1 =
            (u ^ 2 + ((B - D) / 4) * u - 1) ^ 2 +
              ((16 * (C₀ + 2) - (B - D) ^ 2) / 16) * u ^ 2 +
              ((B + D) / 2) * u * (u ^ 2 + 1) by ring1]
        exact add_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (by linarith) (sq_nonneg u)))
          (mul_nonneg (mul_nonneg (by linarith) hu.le) (by positivity))
      · have hglob_cases : (-2 ≤ C₀ ∧ C₀ ≤ 6) ∨ (6 < C₀ ∧ |B + D| ≤ 4 * √(C₀ - 2)) := by
          rcases hC_cases with hle | ⟨hgt, hlow⟩
          · exact Or.inl hle
          · refine Or.inr ⟨hgt, abs_le.mpr ⟨by linarith, ?_⟩⟩
            linarith [Real.sqrt_nonneg (C₀ - 2)]
        have hglob := (quartic_nonneg_iff zero_lt_one zero_lt_one).mpr (by
          norm_num only [Real.sqrt_one, one_mul, mul_one]
          exact ⟨hΔ_def.symm ▸ hdisc_nn, hBD_sub, hglob_cases⟩) u
        simpa only [one_mul] using hglob

end HalfLineNormalized

section HalfLineGeneral

private lemma exists_quartic_scale_params {a : ℝ} (b c d : ℝ) {e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∃ μ ρ B C₀ D : ℝ,
      0 < μ ∧ 0 < ρ ∧
      √(a * e) = μ ^ 2 ∧
      μ ^ 4 = a * e ∧
      μ ^ 3 * B = b * √e ∧
      μ ^ 2 * C₀ = c ∧
      μ ^ 3 * D = d * √a ∧
      (∀ u : ℝ, a * (ρ * u) ^ 4 + b * (ρ * u) ^ 3 + c * (ρ * u) ^ 2 + d * (ρ * u) + e =
        e * (u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1)) ∧
      ρ ^ 12 * quarticCayleyDisc a b c d e =
        e ^ 6 * quarticCayleyDisc 1 B C₀ D 1 := by
  obtain ⟨sa, hsa, hsa_sq, hsa_eq⟩ : ∃ sa : ℝ, 0 < sa ∧ sa ^ 2 = a ∧ sa = √a :=
    ⟨√a, Real.sqrt_pos.mpr ha, Real.sq_sqrt ha.le, rfl⟩
  obtain ⟨se, hse, hse_sq, hse_eq⟩ : ∃ se : ℝ, 0 < se ∧ se ^ 2 = e ∧ se = √e :=
    ⟨√e, Real.sqrt_pos.mpr he, Real.sq_sqrt he.le, rfl⟩
  obtain ⟨μ, hμ, hμ_sq⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ^ 2 = sa * se :=
    ⟨√(sa * se), Real.sqrt_pos.mpr (mul_pos hsa hse), Real.sq_sqrt (mul_pos hsa hse).le⟩
  obtain ⟨ρ, hρ, hρμ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ μ * ρ = se :=
    ⟨se / μ, div_pos hse hμ, mul_div_cancel₀ se hμ.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, μ ^ 3 * B = b * se :=
    ⟨b * se / μ ^ 3, mul_div_cancel₀ _ (pow_ne_zero 3 hμ.ne')⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, μ ^ 2 * C₀ = c :=
    ⟨c / μ ^ 2, mul_div_cancel₀ _ (pow_ne_zero 2 hμ.ne')⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, μ ^ 3 * D = d * sa :=
    ⟨d * sa / μ ^ 3, mul_div_cancel₀ _ (pow_ne_zero 3 hμ.ne')⟩
  have hμ4 : μ ^ 4 = a * e := by
    calc μ ^ 4 = (μ ^ 2) ^ 2 := by ring1
      _ = sa ^ 2 * se ^ 2 := by rw [hμ_sq]; ring1
      _ = a * e := by rw [hsa_sq, hse_sq]
  have hae : √(a * e) = μ ^ 2 := by rw [Real.sqrt_mul ha.le e, ← hsa_eq, ← hse_eq, hμ_sq]
  have hc4 : ρ ^ 4 * a = e * 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hμ.ne')
    calc μ ^ 4 * (ρ ^ 4 * a) = ((μ * ρ) ^ 2) ^ 2 * a := by ring1
      _ = e * (a * e) := by rw [hρμ, hse_sq]; ring1
      _ = μ ^ 4 * (e * 1) := by rw [← hμ4]; ring1
  have hc3 : ρ ^ 3 * b = e * B := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hμ.ne')
    calc μ ^ 3 * (ρ ^ 3 * b) = (μ * ρ) ^ 2 * (b * (μ * ρ)) := by ring1
      _ = e * (b * se) := by rw [hρμ, hse_sq]
      _ = μ ^ 3 * (e * B) := by rw [← hB]; ring1
  have hc2 : ρ ^ 2 * c = e * C₀ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hμ.ne')
    calc μ ^ 2 * (ρ ^ 2 * c) = (μ * ρ) ^ 2 * c := by ring1
      _ = e * (μ ^ 2 * C₀) := by rw [hρμ, hse_sq, hC₀]
      _ = μ ^ 2 * (e * C₀) := by ring1
  have hc1 : ρ * d = e * D := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hμ.ne')
    calc μ ^ 3 * (ρ * d) = (μ * ρ) * μ ^ 2 * d := by ring1
      _ = se ^ 2 * (d * sa) := by rw [hρμ, hμ_sq]; ring1
      _ = e * (μ ^ 3 * D) := by rw [hse_sq, hD]
      _ = μ ^ 3 * (e * D) := by ring1
  have heval : ∀ u : ℝ, a * (ρ * u) ^ 4 + b * (ρ * u) ^ 3 + c * (ρ * u) ^ 2 + d * (ρ * u) + e =
      e * (u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1) := fun u ↦ by
    calc a * (ρ * u) ^ 4 + b * (ρ * u) ^ 3 + c * (ρ * u) ^ 2 + d * (ρ * u) + e
        = (ρ ^ 4 * a) * u ^ 4 + (ρ ^ 3 * b) * u ^ 3 + (ρ ^ 2 * c) * u ^ 2 +
            (ρ * d) * u + e := by ring1
      _ = e * (u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1) := by rw [hc4, hc3, hc2, hc1]; ring1
  have hdisc : ρ ^ 12 * quarticCayleyDisc a b c d e =
      e ^ 6 * quarticCayleyDisc 1 B C₀ D 1 := by
    rw [quarticCayleyDisc_eq_twenty_seven_mul_quarticDisc,
      quarticCayleyDisc_eq_twenty_seven_mul_quarticDisc]
    have hsc : ρ ^ 12 * quarticDisc a b c d e = e ^ 6 * quarticDisc 1 B C₀ D 1 := by
      calc ρ ^ 12 * quarticDisc a b c d e
          = quarticDisc (ρ ^ 4 * a) (ρ ^ 3 * b) (ρ ^ 2 * c) (ρ * d) e :=
            (quarticDisc_scale_var ρ a b c d e).symm
        _ = quarticDisc (e * 1) (e * B) (e * C₀) (e * D) (e * 1) := by
            rw [hc4, hc3, hc2, hc1, mul_one]
        _ = e ^ 6 * quarticDisc 1 B C₀ D 1 := quarticDisc_mul_left e 1 B C₀ D 1
    linear_combination 27 * hsc
  exact ⟨μ, ρ, B, C₀, D, hμ, hρ, hae, hμ4, hse_eq ▸ hB, hC₀, hsa_eq ▸ hD, heval, hdisc⟩

private lemma quartic_scale_halfline_radicals {a b c d e μ B C₀ D : ℝ}
    (ha : 0 < a) (he : 0 < e) (hμ : 0 < μ) (hae : √(a * e) = μ ^ 2) (hμ4 : μ ^ 4 = a * e)
    (hB : μ ^ 3 * B = b * √e) (hC₀ : μ ^ 2 * C₀ = c) (hD : μ ^ 3 * D = d * √a) :
    (0 < b * √e + d * √a ↔ 0 < B + D) ∧
      (0 ≤ b ↔ 0 ≤ B) ∧
      (0 ≤ d ↔ 0 ≤ D) ∧
      (0 ≤ 2 * √(a * e) + c ↔ 0 ≤ 2 + C₀) ∧
      (-2 * √(a * e) ≤ c ↔ -2 ≤ C₀) ∧
      (c ≤ 6 * √(a * e) ↔ C₀ ≤ 6) ∧
      (6 * √(a * e) < c ↔ 6 < C₀) ∧
      (|b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ↔
        |B - D| ≤ 4 * √(C₀ + 2)) ∧
      (-4 * √(a * c * e - 2 * a * e * √(a * e)) ≤ b * √e + d * √a ↔
        -4 * √(C₀ - 2) ≤ B + D) := by
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  have hμ3 : 0 < μ ^ 3 := pow_pos hμ 3
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hse : 0 < √e := Real.sqrt_pos.mpr he
  have hsub : b * √e - d * √a = μ ^ 3 * (B - D) := by rw [← hB, ← hD]; ring1
  have hadd : b * √e + d * √a = μ ^ 3 * (B + D) := by rw [← hB, ← hD]; ring1
  have hrad_p : a * c * e + 2 * a * e * √(a * e) = (μ ^ 3) ^ 2 * (C₀ + 2) := by
    rw [hae, ← hC₀]
    linear_combination -(C₀ + 2) * μ ^ 2 * hμ4
  have hrad_m : a * c * e - 2 * a * e * √(a * e) = (μ ^ 3) ^ 2 * (C₀ - 2) := by
    rw [hae, ← hC₀]
    linear_combination -(C₀ - 2) * μ ^ 2 * hμ4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hadd, mul_pos_iff_of_pos_left hμ3]
  · exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (hB ▸ mul_nonneg h hse.le) hμ3,
      fun h ↦ nonneg_of_mul_nonneg_left (hB.symm ▸ mul_nonneg hμ3.le h) hse⟩
  · exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (hD ▸ mul_nonneg h hsa.le) hμ3,
      fun h ↦ nonneg_of_mul_nonneg_left (hD.symm ▸ mul_nonneg hμ3.le h) hsa⟩
  · rw [hae, ← hC₀, show 2 * μ ^ 2 + μ ^ 2 * C₀ = μ ^ 2 * (2 + C₀) by ring1]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h hμ2, fun h ↦ mul_nonneg hμ2.le h⟩
  · rw [hae, ← hC₀, show -2 * μ ^ 2 = μ ^ 2 * (-2) by ring1, mul_le_mul_iff_right₀ hμ2]
  · rw [hae, ← hC₀, show 6 * μ ^ 2 = μ ^ 2 * 6 by ring1, mul_le_mul_iff_right₀ hμ2]
  · rw [hae, ← hC₀, show 6 * μ ^ 2 = μ ^ 2 * 6 by ring1, mul_lt_mul_iff_right₀ hμ2]
  · rw [hsub, abs_mul, abs_of_pos hμ3, hrad_p, Real.sqrt_mul (sq_nonneg (μ ^ 3)),
      Real.sqrt_sq hμ3.le, show 4 * (μ ^ 3 * √(C₀ + 2)) = μ ^ 3 * (4 * √(C₀ + 2)) by ring1,
      mul_le_mul_iff_right₀ hμ3]
  · rw [hadd, hrad_m, Real.sqrt_mul (sq_nonneg (μ ^ 3)), Real.sqrt_sq hμ3.le,
      show -4 * (μ ^ 3 * √(C₀ - 2)) = μ ^ 3 * (-4 * √(C₀ - 2)) by ring1,
      mul_le_mul_iff_right₀ hμ3]

/-- Ulrich–Watson / Qi–Song–Zhang half-line nonnegativity criterion for real quartic polynomials:
for $a > 0$ and $e > 0$, $a t^4 + b t^3 + c t^2 + d t + e \ge 0$ for all $t > 0$ if and only if
either the scaled Cayley discriminant `Polynomial.quarticCayleyDisc` is nonpositive and
$b \sqrt{e} + d \sqrt{a} > 0$, or $b \ge 0$, $d \ge 0$, and $2 \sqrt{a e} + c \ge 0$, or the
quartic satisfies the discriminant and radical conditions with the upper-tail linear bound
$b \sqrt{e} + d \sqrt{a} \ge -4 \sqrt{a c e - 2 a e \sqrt{a e}}$ when $c > 6 \sqrt{a e}$. -/
theorem quartic_nonneg_on_Ioi_iff {a b c d e : ℝ} (ha : 0 < a) (he : 0 < e) :
    (∀ t : ℝ, 0 < t → 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ↔
      (quarticCayleyDisc a b c d e ≤ 0 ∧ 0 < b * √e + d * √a) ∨
      (0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ 2 * √(a * e) + c) ∨
      (0 ≤ quarticCayleyDisc a b c d e ∧
        |b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ∧
        ((-2 * √(a * e) ≤ c ∧ c ≤ 6 * √(a * e)) ∨
          (6 * √(a * e) < c ∧
            -4 * √(a * c * e - 2 * a * e * √(a * e)) ≤ b * √e + d * √a))) := by
  obtain ⟨μ, ρ, B, C₀, D, hμ, hρ, hae, hμ4, hB, hC₀, hD, heval, hdisc_sc⟩ :=
    exists_quartic_scale_params b c d ha he
  obtain ⟨hsum_pos, hb_nn, hd_nn, hc2_nn, hc_ge, hc_le, hc_gt, hrad_sub, hrad_low⟩ :=
    quartic_scale_halfline_radicals ha he hμ hae hμ4 hB hC₀ hD
  have hlhs : (∀ t : ℝ, 0 < t → 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ↔
      ∀ u : ℝ, 0 < u → 0 ≤ u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1 :=
    ⟨fun h u hu ↦ nonneg_of_mul_nonneg_right (heval u ▸ h (ρ * u) (mul_pos hρ hu)) he,
      fun h t ht ↦ by
        have htu := mul_nonneg he.le (h (t / ρ) (div_pos ht hρ))
        rwa [← heval (t / ρ), mul_div_cancel₀ t hρ.ne'] at htu⟩
  have hρ12 : 0 < ρ ^ 12 := pow_pos hρ 12
  have he6 : 0 < e ^ 6 := pow_pos he 6
  have hdisc_le : quarticCayleyDisc a b c d e ≤ 0 ↔ quarticCayleyDisc 1 B C₀ D 1 ≤ 0 :=
    ⟨fun h ↦ nonpos_of_mul_nonpos_right (hdisc_sc ▸ mul_nonpos_of_nonneg_of_nonpos hρ12.le h) he6,
      fun h ↦ nonpos_of_mul_nonpos_right
        (hdisc_sc.symm ▸ mul_nonpos_of_nonneg_of_nonpos he6.le h) hρ12⟩
  have hdisc_ge : 0 ≤ quarticCayleyDisc a b c d e ↔ 0 ≤ quarticCayleyDisc 1 B C₀ D 1 :=
    ⟨fun h ↦ nonneg_of_mul_nonneg_right (hdisc_sc ▸ mul_nonneg hρ12.le h) he6,
      fun h ↦ nonneg_of_mul_nonneg_right (hdisc_sc.symm ▸ mul_nonneg he6.le h) hρ12⟩
  rw [hlhs, unit_quartic_nonneg_on_Ioi_iff, hdisc_le, hsum_pos, hb_nn, hd_nn, hc2_nn,
    hdisc_ge, hrad_sub, hc_ge, hc_le, hc_gt, hrad_low]

/-- Half-line nonnegativity criterion on $[0, \infty)$ for real quartic polynomials with $a > 0$
and $e > 0$. Since the value at $t = 0$ equals $e > 0$, nonnegativity on $[0, \infty)$ is
equivalent to nonnegativity on $(0, \infty)$. -/
theorem quartic_nonneg_on_Ici_iff {a b c d e : ℝ} (ha : 0 < a) (he : 0 < e) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ↔
      (quarticCayleyDisc a b c d e ≤ 0 ∧ 0 < b * √e + d * √a) ∨
      (0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ 2 * √(a * e) + c) ∨
      (0 ≤ quarticCayleyDisc a b c d e ∧
        |b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ∧
        ((-2 * √(a * e) ≤ c ∧ c ≤ 6 * √(a * e)) ∨
          (6 * √(a * e) < c ∧
            -4 * √(a * c * e - 2 * a * e * √(a * e)) ≤ b * √e + d * √a))) := by
  have heq : (∀ t : ℝ, 0 ≤ t → 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ↔
      (∀ t : ℝ, 0 < t → 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) := by
    refine ⟨fun h t ht ↦ h t ht.le, fun h t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using he.le
    · exact h t ht_pos
  exact heq.trans (quartic_nonneg_on_Ioi_iff ha he)

private lemma eval_quarticPoly_real (a b c d e t : ℝ) :
    (quarticPoly a b c d e).eval t = a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e := by
  simp only [quarticPoly_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]

/-- Polynomial-carrier formulation of `Polynomial.quartic_nonneg_on_Ioi_iff` for
`Polynomial.quarticPoly` on $(0, \infty)$. -/
theorem quarticPoly_nonneg_on_Ioi_iff {a b c d e : ℝ} (ha : 0 < a) (he : 0 < e) :
    (∀ t : ℝ, 0 < t → 0 ≤ (quarticPoly a b c d e).eval t) ↔
      (quarticCayleyDisc a b c d e ≤ 0 ∧ 0 < b * √e + d * √a) ∨
      (0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ 2 * √(a * e) + c) ∨
      (0 ≤ quarticCayleyDisc a b c d e ∧
        |b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ∧
        ((-2 * √(a * e) ≤ c ∧ c ≤ 6 * √(a * e)) ∨
          (6 * √(a * e) < c ∧
            -4 * √(a * c * e - 2 * a * e * √(a * e)) ≤ b * √e + d * √a))) := by
  simp_rw [eval_quarticPoly_real]
  exact quartic_nonneg_on_Ioi_iff ha he

/-- Polynomial-carrier formulation of `Polynomial.quartic_nonneg_on_Ici_iff` for
`Polynomial.quarticPoly` on $[0, \infty)$. -/
theorem quarticPoly_nonneg_on_Ici_iff {a b c d e : ℝ} (ha : 0 < a) (he : 0 < e) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ (quarticPoly a b c d e).eval t) ↔
      (quarticCayleyDisc a b c d e ≤ 0 ∧ 0 < b * √e + d * √a) ∨
      (0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ 2 * √(a * e) + c) ∨
      (0 ≤ quarticCayleyDisc a b c d e ∧
        |b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ∧
        ((-2 * √(a * e) ≤ c ∧ c ≤ 6 * √(a * e)) ∨
          (6 * √(a * e) < c ∧
            -4 * √(a * c * e - 2 * a * e * √(a * e)) ≤ b * √e + d * √a))) := by
  simp_rw [eval_quarticPoly_real]
  exact quartic_nonneg_on_Ici_iff ha he

/-- Regime witness for the negative-discriminant half-line branch of
`Polynomial.quartic_nonneg_on_Ioi_iff`: $(t + 1)(t + 2)(t^2 + 1) = t^4 + 3 t^3 + 3 t^2 + 3 t + 2$
has $a, e > 0$ and scaled Cayley discriminant $-10800 < 0$, yet is nonnegative on $(0, \infty)$. -/
theorem exists_quartic_nonneg_Ioi_cayleyDisc_neg :
    ∃ a b c d e : ℝ, 0 < a ∧ 0 < e ∧
      quarticCayleyDisc a b c d e < 0 ∧
      ∀ t : ℝ, 0 < t → 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e := by
  refine ⟨1, 3, 3, 3, 2, zero_lt_one, zero_lt_two, ?_, fun t ht ↦ by positivity⟩
  rw [quarticCayleyDisc_def]
  norm_num

/-- Sharpness witness distinguishing half-line nonnegativity
(`Polynomial.quartic_nonneg_on_Ioi_iff`) from global nonnegativity
(`Polynomial.quartic_nonneg_iff`): $(t + 1)(t + 2)(t^2 + 1) = t^4 + 3 t^3 + 3 t^2 + 3 t + 2$ is
nonnegative on $(0, \infty)$ yet takes the negative value $-13 / 16 < 0$ at $t = -3 / 2 < 0$. -/
theorem exists_quartic_nonneg_Ioi_not_global :
    ∃ a b c d e : ℝ, 0 < a ∧ 0 < e ∧
      (∀ t : ℝ, 0 < t → 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ∧
      ∃ t : ℝ, t < 0 ∧ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e < 0 :=
  ⟨1, 3, 3, 3, 2, zero_lt_one, zero_lt_two, fun t ht ↦ by positivity,
    -3 / 2, by norm_num, by norm_num⟩

end HalfLineGeneral

end Polynomial
