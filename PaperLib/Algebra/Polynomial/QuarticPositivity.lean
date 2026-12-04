module

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import PaperLib.Algebra.Polynomial.RealNonnegative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Topology.Algebra.Polynomial

/-!
# Positivity and Nonnegativity Criteria for Real Quartic Polynomials

This module establishes explicit radical and discriminant necessary and sufficient conditions for
half-line positivity and nonnegativity of real quadratic polynomials on $[0, \infty)$ and for global
positivity and nonnegativity of degree-$4$ real univariate polynomials
$a t^4 + b t^3 + c t^2 + d t + e$ with $a > 0$ and $e > 0$ (following the classical Sturm and
discriminant literature and the explicit formulation of Qi, Song, and Zhang, *Comput. Appl. Math.*
41, 80, 2022). All results are proved under standard Lean axioms.

We introduce the scaled Cayley quartic discriminant `Polynomial.quarticCayleyDisc` ($4 I^3 - J^2$),
connect it over arbitrary commutative rings to `Polynomial.quarticI`, `Polynomial.quarticJ`, and
$27 \Delta$ (`Polynomial.quarticDisc`), prove the global nonnegativity equivalence
`Polynomial.quartic_nonneg_iff` and strict positivity equivalence `Polynomial.quartic_pos_iff`,
provide polynomial-carrier bridges to `Polynomial.quarticPoly`, `Polynomial.IsNonnegRealPoly`, and
`Polynomial.IsPosRealPoly`, and exhibit concrete regime witnesses realizing both vanishing and
strictly positive discriminant branches.

## Main declarations

- `Polynomial.quadratic_pos_on_Ici_iff`, `Polynomial.quadratic_nonneg_on_Ici_iff`
- `Polynomial.quarticCayleyDisc`, `Polynomial.quarticCayleyDisc_def`,
  `Polynomial.quarticCayleyDisc_eq_four_quarticI_cube_sub_quarticJ_sq`,
  `Polynomial.quarticCayleyDisc_eq_twenty_seven_mul_quarticDisc`
- `Polynomial.quartic_nonneg_iff`, `Polynomial.quartic_pos_iff`
- `Polynomial.isNonnegRealPoly_quarticPoly_iff`, `Polynomial.isPosRealPoly_quarticPoly_iff`
- `Polynomial.exists_quartic_pos_cayleyDisc_eq_zero`,
  `Polynomial.exists_quartic_pos_cayleyDisc_pos`,
  `Polynomial.exists_quartic_nonneg_not_pos`
-/

public section

namespace Polynomial

section HalfLineQuadratic

private lemma four_mul_quadratic_vertex_eval {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) = 4 * a * c - b ^ 2 := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have ht : 2 * a * (-b / (2 * a)) = -b := mul_div_cancel₀ (-b) h2a
  calc 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c)
      = (2 * a * (-b / (2 * a))) ^ 2 + 2 * b * (2 * a * (-b / (2 * a))) + 4 * a * c := by ring1
    _ = (-b) ^ 2 + 2 * b * (-b) + 4 * a * c := by rw [ht]
    _ = 4 * a * c - b ^ 2 := by ring1

/-- A real quadratic $a t^2 + b t + c$ with $a > 0$ is strictly positive on $[0, \infty)$ if and
only if either $b \ge 0$ and $c > 0$, or $b < 0$ and $4 a c - b^2 > 0$. -/
theorem quadratic_pos_on_Ici_iff {a b c : ℝ} (ha : 0 < a) :
    (∀ t : ℝ, 0 ≤ t → 0 < a * t ^ 2 + b * t + c) ↔
      (0 ≤ b ∧ 0 < c) ∨ (b < 0 ∧ 0 < 4 * a * c - b ^ 2) := by
  constructor
  · intro h
    rcases le_or_gt 0 b with hb | hb
    · exact Or.inl ⟨hb, by have h0 := h 0 le_rfl; linarith⟩
    · refine Or.inr ⟨hb, ?_⟩
      have hv := h (-b / (2 * a)) (div_nonneg (by linarith) (by linarith))
      have hid := four_mul_quadratic_vertex_eval ha.ne' b c
      nlinarith
  · rintro (⟨hb, hc⟩ | ⟨-, hdisc⟩) t ht
    · nlinarith [mul_nonneg ha.le (sq_nonneg t), mul_nonneg hb ht]
    · have hid : 4 * a * (a * t ^ 2 + b * t + c) =
          (2 * a * t + b) ^ 2 + (4 * a * c - b ^ 2) := by ring1
      nlinarith [sq_nonneg (2 * a * t + b)]

/-- A real quadratic $a t^2 + b t + c$ with $a > 0$ is nonnegative on $[0, \infty)$ if and only if
either $b \ge 0$ and $c \ge 0$, or $b < 0$ and $4 a c - b^2 \ge 0$. -/
theorem quadratic_nonneg_on_Ici_iff {a b c : ℝ} (ha : 0 < a) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ a * t ^ 2 + b * t + c) ↔
      (0 ≤ b ∧ 0 ≤ c) ∨ (b < 0 ∧ 0 ≤ 4 * a * c - b ^ 2) := by
  constructor
  · intro h
    rcases le_or_gt 0 b with hb | hb
    · exact Or.inl ⟨hb, by have h0 := h 0 le_rfl; linarith⟩
    · refine Or.inr ⟨hb, ?_⟩
      have hv := h (-b / (2 * a)) (div_nonneg (by linarith) (by linarith))
      have hid := four_mul_quadratic_vertex_eval ha.ne' b c
      nlinarith
  · rintro (⟨hb, hc⟩ | ⟨-, hdisc⟩) t ht
    · nlinarith [mul_nonneg ha.le (sq_nonneg t), mul_nonneg hb ht]
    · have hid : 4 * a * (a * t ^ 2 + b * t + c) =
          (2 * a * t + b) ^ 2 + (4 * a * c - b ^ 2) := by ring1
      nlinarith [sq_nonneg (2 * a * t + b)]

end HalfLineQuadratic

section QuarticCayleyDisc

variable {R : Type*} [CommRing R]

/-- The scaled Cayley quartic discriminant $4 I^3 - J^2$ of a quartic polynomial
$a_4 X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$ over a commutative ring $R$. -/
def quarticCayleyDisc (a₄ a₃ a₂ a₁ a₀ : R) : R :=
  4 * (12 * a₄ * a₀ - 3 * a₃ * a₁ + a₂ ^ 2) ^ 3 -
    (72 * a₄ * a₂ * a₀ + 9 * a₃ * a₂ * a₁ - 2 * a₂ ^ 3 -
      27 * a₄ * a₁ ^ 2 - 27 * a₃ ^ 2 * a₀) ^ 2

/-- Definitional unfolding of `Polynomial.quarticCayleyDisc`. -/
lemma quarticCayleyDisc_def (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticCayleyDisc a₄ a₃ a₂ a₁ a₀ =
      4 * (12 * a₄ * a₀ - 3 * a₃ * a₁ + a₂ ^ 2) ^ 3 -
        (72 * a₄ * a₂ * a₀ + 9 * a₃ * a₂ * a₁ - 2 * a₂ ^ 3 -
          27 * a₄ * a₁ ^ 2 - 27 * a₃ ^ 2 * a₀) ^ 2 := by
  rfl

/-- Over any commutative ring $R$, `Polynomial.quarticCayleyDisc` equals $4 I^3 - J^2$ in terms of
the classical invariants `Polynomial.quarticI` and `Polynomial.quarticJ`. -/
theorem quarticCayleyDisc_eq_four_quarticI_cube_sub_quarticJ_sq (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticCayleyDisc a₄ a₃ a₂ a₁ a₀ =
      4 * (quarticI a₄ a₃ a₂ a₁ a₀) ^ 3 - (quarticJ a₄ a₃ a₂ a₁ a₀) ^ 2 := by
  simp only [quarticCayleyDisc_def, quarticI_def, quarticJ_def]
  ring1

/-- Over any commutative ring $R$, `Polynomial.quarticCayleyDisc` equals $27 \Delta$, where
$\Delta$ is `Polynomial.quarticDisc`. -/
theorem quarticCayleyDisc_eq_twenty_seven_mul_quarticDisc (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticCayleyDisc a₄ a₃ a₂ a₁ a₀ = 27 * quarticDisc a₄ a₃ a₂ a₁ a₀ := by
  rw [quarticCayleyDisc_eq_four_quarticI_cube_sub_quarticJ_sq, ← twenty_seven_mul_quarticDisc]

end QuarticCayleyDisc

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

section NormalizedQuarticCriteria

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

private lemma quad_eval_eq_zero_of_mul_nonneg {α β p c : ℝ} (hαβ : α < β)
    (h : ∀ u : ℝ, 0 ≤ (u - α) * (u - β) * (u ^ 2 + p * u + c)) :
    α ^ 2 + p * α + c = 0 := by
  set g₀ := α ^ 2 + p * α + c
  set m := 2 * α + p
  have hg : ∀ u : ℝ, u ^ 2 + p * u + c = g₀ + m * (u - α) + (u - α) ^ 2 := fun u ↦ by
    simp only [g₀, m]; ring1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · set K := 2 * (|m| + (-g₀) + 1)
    have hK_pos : 0 < K := by simp only [K]; linarith [abs_nonneg m]
    set δ := (-g₀) / K
    have hδ_pos : 0 < δ := div_pos (by linarith) hK_pos
    have hδ_mul : δ * K = -g₀ := div_mul_cancel₀ (-g₀) hK_pos.ne'
    have hδ_lt_one : δ < 1 := (div_lt_one hK_pos).mpr (by simp only [K]; linarith [abs_nonneg m])
    have hδ_sq : δ ^ 2 < δ := by nlinarith
    have hmδ : -m * δ ≤ |m| * δ := by
      linarith [mul_le_mul_of_nonneg_right (neg_le_abs m) hδ_pos.le]
    have hval : (α - δ) ^ 2 + p * (α - δ) + c < 0 := by
      rw [hg (α - δ), show α - δ - α = -δ by ring1]
      simp only [K] at hδ_mul
      nlinarith [abs_nonneg m]
    nlinarith [h (α - δ), show 0 < (α - δ - α) * (α - δ - β) by nlinarith]
  · set K := 2 * (|m| + 1)
    have hK_pos : 0 < K := by positivity
    set ε := min ((β - α) / 2) (g₀ / K)
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hpos hK_pos)
    have hε_lt : ε < β - α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hεK : ε * K ≤ g₀ := (le_div_iff₀ hK_pos).mp (min_le_right _ _)
    have hmε : -(|m| * ε) ≤ m * ε := by
      linarith [mul_le_mul_of_nonneg_right (neg_abs_le m) hε_pos.le]
    have hval : 0 < (α + ε) ^ 2 + p * (α + ε) + c := by
      rw [hg (α + ε), show α + ε - α = ε by ring1]
      simp only [K] at hεK
      nlinarith [sq_nonneg ε, abs_nonneg m]
    nlinarith [h (α + ε), show (α + ε - α) * (α + ε - β) < 0 by nlinarith]

private lemma eq_one_of_pos_of_pow_four_eq_one {r : ℝ} (hr : 0 < r) (hr4 : r ^ 4 = 1) : r = 1 := by
  have hpos : 0 < (r + 1) * (r ^ 2 + 1) := mul_pos (by linarith) (by positivity)
  have h0 : (r - 1) * ((r + 1) * (r ^ 2 + 1)) = 0 := by linear_combination hr4
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hpos.ne')

private lemma eq_one_of_pos_of_sq_eq_inv_sq {r : ℝ} (hr : 0 < r) (hz : r - r⁻¹ = 0) : r = 1 := by
  have hr_eq : r = r⁻¹ := sub_eq_zero.mp hz
  have hr2 : r ^ 2 = 1 := by
    calc r ^ 2 = r * r := sq r
      _ = r * r⁻¹ := congr_arg (r * ·) hr_eq
      _ = 1 := mul_inv_cancel₀ hr.ne'
  have h0 : (r - 1) * (r + 1) = 0 := by linear_combination hr2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (by linarith))

private lemma eq_one_and_eq_of_gt_one_mul_nonneg {r s₁ s₂ : ℝ} (hr : 0 < r) (hs₁ : 1 < s₁ ^ 2)
    (h : ∀ u : ℝ, 0 ≤ (u ^ 2 + 2 * r * s₁ * u + r ^ 2) * (u ^ 2 + 2 * r⁻¹ * s₂ * u + r⁻¹ ^ 2)) :
    r = 1 ∧ s₁ = s₂ := by
  have hr_ne : r ≠ 0 := hr.ne'
  obtain ⟨d, hd_pos, hd_sq⟩ : ∃ d : ℝ, 0 < d ∧ d ^ 2 = s₁ ^ 2 - 1 :=
    ⟨√(s₁ ^ 2 - 1), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  set α := r * (-s₁ - d)
  set β := r * (-s₁ + d)
  have hαβ : α < β := by simp only [α, β]; nlinarith
  have hfac₁ : ∀ u : ℝ, u ^ 2 + 2 * r * s₁ * u + r ^ 2 = (u - α) * (u - β) := fun u ↦ by
    calc u ^ 2 + 2 * r * s₁ * u + r ^ 2
        = (u - α) * (u - β) + r ^ 2 * (d ^ 2 - (s₁ ^ 2 - 1)) := by simp only [α, β]; ring1
      _ = (u - α) * (u - β) := by rw [hd_sq, sub_self, mul_zero, add_zero]
  have hα := quad_eval_eq_zero_of_mul_nonneg hαβ fun u ↦ by rw [← hfac₁]; exact h u
  have hβ_neg := quad_eval_eq_zero_of_mul_nonneg (α := -β) (β := -α)
    (p := -(2 * r⁻¹ * s₂)) (c := r⁻¹ ^ 2) (by linarith) fun v ↦ by
      have hv := h (-v); rw [hfac₁] at hv
      linarith [show (-v - α) * (-v - β) * ((-v) ^ 2 + 2 * r⁻¹ * s₂ * (-v) + r⁻¹ ^ 2) =
        (v - -β) * (v - -α) * (v ^ 2 + -(2 * r⁻¹ * s₂) * v + r⁻¹ ^ 2) by ring1]
  have hβ : β ^ 2 + 2 * r⁻¹ * s₂ * β + r⁻¹ ^ 2 = 0 := by linarith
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

private lemma unit_quartic_param_pos_iff {r s₁ s₂ : ℝ} (hr : 0 < r) :
    (∀ u : ℝ, 0 < (u ^ 2 + 2 * r * s₁ * u + r ^ 2) * (u ^ 2 + 2 * r⁻¹ * s₂ * u + r⁻¹ ^ 2)) ↔
      s₁ ^ 2 < 1 ∧ s₂ ^ 2 < 1 := by
  have hri : 0 < r⁻¹ := inv_pos.mpr hr
  have hroot : ∀ {κ s : ℝ}, 1 ≤ s ^ 2 →
      (κ * (-s + √(s ^ 2 - 1))) ^ 2 + 2 * κ * s * (κ * (-s + √(s ^ 2 - 1))) + κ ^ 2 = 0 := by
    intro κ s hs
    calc (κ * (-s + √(s ^ 2 - 1))) ^ 2 + 2 * κ * s * (κ * (-s + √(s ^ 2 - 1))) + κ ^ 2
        = κ ^ 2 * (√(s ^ 2 - 1) ^ 2 - (s ^ 2 - 1)) := by ring1
      _ = 0 := by rw [Real.sq_sqrt (by linarith), sub_self, mul_zero]
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> by_contra hs <;> push Not at hs
    · have hu := h (r * (-s₁ + √(s₁ ^ 2 - 1)))
      rw [hroot hs, zero_mul] at hu; exact lt_irrefl 0 hu
    · have hu := h (r⁻¹ * (-s₂ + √(s₂ ^ 2 - 1)))
      rw [hroot hs, mul_zero] at hu; exact lt_irrefl 0 hu
  · rintro ⟨hs₁, hs₂⟩ u
    refine mul_pos ?_ ?_
    · rw [show u ^ 2 + 2 * r * s₁ * u + r ^ 2 = (u + r * s₁) ^ 2 + r ^ 2 * (1 - s₁ ^ 2) by ring1]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos hr) (by linarith))
    · rw [show u ^ 2 + 2 * r⁻¹ * s₂ * u + r⁻¹ ^ 2 =
          (u + r⁻¹ * s₂) ^ 2 + r⁻¹ ^ 2 * (1 - s₂ ^ 2) by ring1]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos hri) (by linarith))

private lemma unit_quartic_param_nonneg_iff {r s₁ s₂ : ℝ} (hr : 0 < r) :
    (∀ u : ℝ, 0 ≤ (u ^ 2 + 2 * r * s₁ * u + r ^ 2) * (u ^ 2 + 2 * r⁻¹ * s₂ * u + r⁻¹ ^ 2)) ↔
      (s₁ ^ 2 ≤ 1 ∧ s₂ ^ 2 ≤ 1) ∨ (r = 1 ∧ s₁ = s₂ ∧ 1 < s₁ ^ 2) := by
  constructor
  · intro h
    by_cases hs₁ : s₁ ^ 2 ≤ 1
    · by_cases hs₂ : s₂ ^ 2 ≤ 1
      · exact Or.inl ⟨hs₁, hs₂⟩
      · push Not at hs₂
        obtain ⟨-, hs21⟩ := eq_one_and_eq_of_gt_one_mul_nonneg (inv_pos.mpr hr) hs₂ fun u ↦ by
          rw [inv_inv, mul_comm]; exact h u
        subst hs21
        linarith
    · push Not at hs₁
      obtain ⟨hr1, hs12⟩ := eq_one_and_eq_of_gt_one_mul_nonneg hr hs₁ h
      exact Or.inr ⟨hr1, hs12, hs₁⟩
  · rintro (⟨hs₁, hs₂⟩ | ⟨rfl, rfl, -⟩) u
    · refine mul_nonneg ?_ ?_
      · rw [show u ^ 2 + 2 * r * s₁ * u + r ^ 2 =
            (u + r * s₁) ^ 2 + r ^ 2 * (1 - s₁ ^ 2) by ring1]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg r) (by linarith))
      · rw [show u ^ 2 + 2 * r⁻¹ * s₂ * u + r⁻¹ ^ 2 =
            (u + r⁻¹ * s₂) ^ 2 + r⁻¹ ^ 2 * (1 - s₂ ^ 2) by ring1]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg r⁻¹) (by linarith))
    · norm_num
      exact mul_self_nonneg _

private lemma abs_le_four_mul_sqrt_iff {x y : ℝ} (hy : 0 ≤ y) :
    |x| ≤ 4 * √y ↔ x ^ 2 ≤ 16 * y := by
  rw [← sq_le_sq₀ (abs_nonneg x) (by positivity), sq_abs, mul_pow, Real.sq_sqrt hy]
  norm_num

private lemma unit_quartic_nonneg_iff (B C₀ D : ℝ) :
    (∀ u : ℝ, 0 ≤ u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1) ↔
      0 ≤ quarticCayleyDisc 1 B C₀ D 1 ∧
        |B - D| ≤ 4 * √(C₀ + 2) ∧
        ((-2 ≤ C₀ ∧ C₀ ≤ 6) ∨
          (6 < C₀ ∧ |B + D| ≤ 4 * √(C₀ - 2))) := by
  obtain ⟨r, s₁, s₂, hr, hB, hC, hD, hQ⟩ := exists_unit_quartic_param B C₀ D
  have hr_ne : r ≠ 0 := hr.ne'
  have hrri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_ne
  have hdisc_raw := unit_quartic_cayleyDisc_param hr_ne s₁ s₂
  rw [← hB, ← hC, ← hD] at hdisc_raw
  generalize hΔ_def : quarticCayleyDisc 1 B C₀ D 1 = Δ at hdisc_raw ⊢
  generalize hz_def : r - r⁻¹ = z at hdisc_raw hC
  have hsub_id : 16 * (C₀ + 2) - (B - D) ^ 2 =
      4 * z ^ 2 * (4 - (s₁ - s₂) ^ 2) + 64 * (1 + s₁ * s₂) := by
    rw [hB, hC, hD, ← hz_def]; ring1
  have hadd_id : 16 * (C₀ - 2) - (B + D) ^ 2 =
      4 * z ^ 2 * (4 - (s₁ + s₂) ^ 2) - 16 * (s₁ - s₂) ^ 2 := by
    rw [hB, hC, hD, ← hz_def]
    linear_combination -16 * (s₁ + s₂) ^ 2 * hrri
  generalize hres_def : z ^ 4 + 4 * z ^ 2 * (1 - s₁ * s₂) + 4 * (s₁ - s₂) ^ 2 = res at hdisc_raw
  have hres_id : res = (z ^ 2 + 2 * (1 - s₁ * s₂)) ^ 2 - 4 * (1 - s₁ ^ 2) * (1 - s₂ ^ 2) := by
    rw [← hres_def]; ring1
  simp_rw [hQ]
  rw [unit_quartic_param_nonneg_iff hr]
  clear hQ hΔ_def
  constructor
  · rintro (⟨hs₁, hs₂⟩ | ⟨rfl, rfl, hs₁⟩)
    · have hs₁_b : -1 ≤ s₁ ∧ s₁ ≤ 1 := abs_le.mp (by rwa [← sq_le_one_iff_abs_le_one])
      have hs₂_b : -1 ≤ s₂ ∧ s₂ ≤ 1 := abs_le.mp (by rwa [← sq_le_one_iff_abs_le_one])
      have hprod_ge : -1 ≤ s₁ * s₂ := by nlinarith
      have hC_ge : -2 ≤ C₀ := by rw [hC]; linarith [sq_nonneg z]
      have hdisc_nn : 0 ≤ Δ := by
        rw [hdisc_raw]
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)) (by linarith))
          (sq_nonneg res)
      have hBD_sub : |B - D| ≤ 4 * √(C₀ + 2) := by
        rw [abs_le_four_mul_sqrt_iff (by linarith)]
        have hdiff_sq : (s₁ - s₂) ^ 2 ≤ 4 := by nlinarith
        have h1 : 0 ≤ 4 * z ^ 2 * (4 - (s₁ - s₂) ^ 2) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
        linarith
      refine ⟨hdisc_nn, hBD_sub, ?_⟩
      rcases le_or_gt C₀ 6 with hC6 | hC6
      · exact Or.inl ⟨hC_ge, hC6⟩
      · right
        refine ⟨hC6, ?_⟩
        rw [abs_le_four_mul_sqrt_iff (by linarith)]
        have hsum_sq : (s₁ + s₂) ^ 2 ≤ 4 := by nlinarith
        have h3 : 0 ≤ (C₀ - 6) * (4 - (s₁ + s₂) ^ 2) := mul_nonneg (by linarith) (by linarith)
        rcases le_total 0 (s₁ + s₂) with hsum_nn | hsum_np
        · have hsos : 16 * (C₀ - 2) - (B + D) ^ 2 =
              4 * (C₀ - 6) * (4 - (s₁ + s₂) ^ 2) +
                16 * ((2 - (s₁ + s₂)) ^ 2 * (s₁ + s₂ + 1) +
                  (1 - s₁) * (1 - s₂) * (s₁ + s₂) ^ 2) := by rw [hadd_id, hC]; ring1
          linarith [mul_nonneg (sq_nonneg (2 - (s₁ + s₂))) (by linarith : 0 ≤ s₁ + s₂ + 1),
            mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - s₁) (by linarith : 0 ≤ 1 - s₂))
              (sq_nonneg (s₁ + s₂))]
        · have hsos : 16 * (C₀ - 2) - (B + D) ^ 2 =
              4 * (C₀ - 6) * (4 - (s₁ + s₂) ^ 2) +
                16 * ((2 + s₁ + s₂) ^ 2 * (1 - (s₁ + s₂)) +
                  (1 + s₁) * (1 + s₂) * (s₁ + s₂) ^ 2) := by rw [hadd_id, hC]; ring1
          linarith [mul_nonneg (sq_nonneg (2 + s₁ + s₂)) (by linarith : 0 ≤ 1 - (s₁ + s₂)),
            mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + s₁) (by linarith : 0 ≤ 1 + s₂))
              (sq_nonneg (s₁ + s₂))]
    · have hz0 : z = 0 := by rw [← hz_def]; norm_num
      have hres0 : res = 0 := by rw [← hres_def, hz0]; norm_num
      have hdisc0 : Δ = 0 := by rw [hdisc_raw, hres0]; ring1
      have hC_gt : 6 < C₀ := by rw [hC, hz0]; linarith
      have hBD_sub : |B - D| ≤ 4 * √(C₀ + 2) := by
        rw [abs_le_four_mul_sqrt_iff (by linarith), hB, hD]; norm_num; linarith
      have hBD_add : |B + D| ≤ 4 * √(C₀ - 2) := by
        rw [abs_le_four_mul_sqrt_iff (by linarith)]
        have h0 : 16 * (C₀ - 2) - (B + D) ^ 2 = 0 := by rw [hadd_id, hz0]; ring1
        linarith
      exact ⟨by linarith, hBD_sub, Or.inr ⟨hC_gt, hBD_add⟩⟩
  · rintro ⟨hdisc, hBD_sub, hC_cases⟩
    have hC_ge : -2 ≤ C₀ := by rcases hC_cases with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    have hBD_sub_sq : (B - D) ^ 2 ≤ 16 * (C₀ + 2) :=
      (abs_le_four_mul_sqrt_iff (by linarith)).mp hBD_sub
    have hno_mixed : ¬ ((s₁ ^ 2 < 1 ∧ 1 < s₂ ^ 2) ∨ (1 < s₁ ^ 2 ∧ s₂ ^ 2 < 1)) := by
      intro hmix
      have hprod_neg : (1 - s₁ ^ 2) * (1 - s₂ ^ 2) < 0 := by
        rcases hmix with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
        · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have hres_pos : 0 < res := by
        rw [hres_id]; linarith [sq_nonneg (z ^ 2 + 2 * (1 - s₁ * s₂))]
      have hfac_neg : 432 * (s₁ ^ 2 - 1) * (s₂ ^ 2 - 1) < 0 := by linarith
      have hneg : Δ < 0 := by
        rw [hdisc_raw]
        exact mul_neg_of_neg_of_pos hfac_neg (sq_pos_of_pos hres_pos)
      linarith
    rcases lt_or_ge (s₁ ^ 2) 1 with hs₁_lt | hs₁_ge
    · rcases le_or_gt (s₂ ^ 2) 1 with hs₂_le | hs₂_gt
      · exact Or.inl ⟨hs₁_lt.le, hs₂_le⟩
      · exact (hno_mixed (Or.inl ⟨hs₁_lt, hs₂_gt⟩)).elim
    · rcases lt_or_ge (s₂ ^ 2) 1 with hs₂_lt | hs₂_ge
      · rcases eq_or_lt_of_le hs₁_ge with hs₁_eq | hs₁_gt
        · exact Or.inl ⟨hs₁_eq.symm.le, hs₂_lt.le⟩
        · exact (hno_mixed (Or.inr ⟨hs₁_gt, hs₂_lt⟩)).elim
      · by_cases hboth_eq : s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1
        · exact Or.inl ⟨hboth_eq.1.le, hboth_eq.2.le⟩
        · have hprod_gt : 1 < (s₁ * s₂) ^ 2 := by
            have hmul : 1 ≤ s₁ ^ 2 * s₂ ^ 2 := by
              simpa using mul_le_mul hs₁_ge hs₂_ge zero_le_one (sq_nonneg s₁)
            have hne : s₁ ^ 2 * s₂ ^ 2 ≠ 1 := by
              intro heq
              apply hboth_eq
              have h0 : (s₁ ^ 2 - 1) * s₂ ^ 2 + (s₂ ^ 2 - 1) = 0 := by linear_combination heq
              have ht1 : 0 ≤ (s₁ ^ 2 - 1) * s₂ ^ 2 := mul_nonneg (by linarith) (sq_nonneg s₂)
              refine ⟨?_, by linarith⟩
              have ht2 : s₂ ^ 2 = 1 := by linarith
              rw [ht2, mul_one] at heq; exact heq
            linarith [lt_of_le_of_ne hmul hne.symm, show (s₁ * s₂) ^ 2 = s₁ ^ 2 * s₂ ^ 2 by ring1]
          have h1_lt_abs : 1 < |s₁ * s₂| := by
            by_contra hle; push Not at hle
            have hsq : (s₁ * s₂) ^ 2 ≤ 1 := by rwa [sq_le_one_iff_abs_le_one]
            linarith
          rcases lt_abs.mp h1_lt_abs with hgt_one | hlt_neg'
          · have hC_gt : 6 < C₀ := by rw [hC]; linarith [sq_nonneg z]
            have hBD_add : |B + D| ≤ 4 * √(C₀ - 2) :=
              (hC_cases.resolve_left fun ⟨_, hle⟩ ↦ by linarith).2
            have hBD_add_sq : (B + D) ^ 2 ≤ 16 * (C₀ - 2) :=
              (abs_le_four_mul_sqrt_iff (by linarith)).mp hBD_add
            have hsum_gt : 4 < (s₁ + s₂) ^ 2 := by
              linarith [show (s₁ + s₂) ^ 2 - 4 =
                (s₁ ^ 2 - 1) + (s₂ ^ 2 - 1) + 2 * (s₁ * s₂ - 1) by ring1]
            have hterm1 : 4 * z ^ 2 * (4 - (s₁ + s₂) ^ 2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
            have hs_diff_sq0 : (s₁ - s₂) ^ 2 = 0 := by linarith [sq_nonneg (s₁ - s₂)]
            have hz_prod0 : 4 * z ^ 2 * (4 - (s₁ + s₂) ^ 2) = 0 := by linarith
            have hz_sq0 : z ^ 2 = 0 := by
              have h := (mul_eq_zero.mp hz_prod0).resolve_right (by linarith)
              linarith
            have hz0 : z = 0 := sq_eq_zero_iff.mp hz_sq0
            have hs12 : s₁ = s₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hs_diff_sq0)
            have hr1 : r = 1 := eq_one_of_pos_of_sq_eq_inv_sq hr (hz_def.trans hz0)
            subst hs12
            exact Or.inr ⟨hr1, rfl, by linarith [show s₁ * s₁ = s₁ ^ 2 by ring1]⟩
          · exfalso
            have hlt_neg : s₁ * s₂ < -1 := by linarith
            have hdiff_gt : 4 < (s₁ - s₂) ^ 2 := by
              linarith [show (s₁ - s₂) ^ 2 - 4 =
                (s₁ ^ 2 - 1) + (s₂ ^ 2 - 1) - 2 * (1 + s₁ * s₂) by ring1]
            have hterm1 : 4 * z ^ 2 * (4 - (s₁ - s₂) ^ 2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
            linarith

private lemma unit_quartic_pos_iff (B C₀ D : ℝ) :
    (∀ u : ℝ, 0 < u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1) ↔
      (quarticCayleyDisc 1 B C₀ D 1 = 0 ∧
        B = D ∧
        B ^ 2 + 8 = 4 * C₀ ∧
        4 * C₀ < 24) ∨
      (0 < quarticCayleyDisc 1 B C₀ D 1 ∧
        |B - D| ≤ 4 * √(C₀ + 2) ∧
        ((-2 ≤ C₀ ∧ C₀ ≤ 6) ∨
          (6 < C₀ ∧ |B + D| ≤ 4 * √(C₀ - 2)))) := by
  obtain ⟨r, s₁, s₂, hr, hB, hC, hD, hQ⟩ := exists_unit_quartic_param B C₀ D
  have hr_ne : r ≠ 0 := hr.ne'
  have hnn_iff := unit_quartic_nonneg_iff B C₀ D
  have hdisc_raw := unit_quartic_cayleyDisc_param hr_ne s₁ s₂
  rw [← hB, ← hC, ← hD] at hdisc_raw
  generalize hΔ_def : quarticCayleyDisc 1 B C₀ D 1 = Δ at hdisc_raw hnn_iff ⊢
  generalize hz_def : r - r⁻¹ = z at hdisc_raw hC
  generalize hres_def : z ^ 4 + 4 * z ^ 2 * (1 - s₁ * s₂) + 4 * (s₁ - s₂) ^ 2 = res at hdisc_raw
  clear hΔ_def
  constructor
  · intro hpos
    obtain ⟨hdisc_nn, hBD_sub, hC_cases⟩ := hnn_iff.mp fun u ↦ (hpos u).le
    rcases eq_or_lt_of_le hdisc_nn with hdisc_zero | hdisc_pos
    · left
      obtain ⟨hs₁, hs₂⟩ := (unit_quartic_param_pos_iff hr).mp fun u ↦ hQ u ▸ hpos u
      have hfac_pos : 0 < 432 * (s₁ ^ 2 - 1) * (s₂ ^ 2 - 1) :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) (by linarith)
      have hres_sq : res ^ 2 = 0 := by
        have h := hdisc_zero.symm; rw [hdisc_raw] at h
        exact (mul_eq_zero.mp h).resolve_left hfac_pos.ne'
      have hres0 : res = 0 := sq_eq_zero_iff.mp hres_sq
      have h1_sub : 0 < 1 - s₁ * s₂ := by
        linarith [sq_nonneg (s₁ - s₂),
          show 2 * (1 - s₁ * s₂) = (1 - s₁ ^ 2) + (1 - s₂ ^ 2) + (s₁ - s₂) ^ 2 by ring1]
      rw [← hres_def] at hres0
      have ht1 : 0 ≤ z ^ 4 := by positivity
      have ht2 : 0 ≤ 4 * z ^ 2 * (1 - s₁ * s₂) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z)) h1_sub.le
      have ht3 : 0 ≤ 4 * (s₁ - s₂) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg (s₁ - s₂))
      have hz2_prod0 : 4 * z ^ 2 * (1 - s₁ * s₂) = 0 := by linarith
      have hs_diff0 : (s₁ - s₂) ^ 2 = 0 := by linarith
      have hz0 : z = 0 := sq_eq_zero_iff.mp (by
        have h := (mul_eq_zero.mp hz2_prod0).resolve_right h1_sub.ne'; linarith)
      have hs12 : s₁ = s₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hs_diff0)
      have hr1 : r = 1 := eq_one_of_pos_of_sq_eq_inv_sq hr (hz_def.trans hz0)
      subst hr1 hs12
      rw [hz0] at hC
      norm_num at hB hC hD
      refine ⟨hdisc_zero.symm, by linarith, ?_, by linarith⟩
      rw [hB, hC]; ring1
    · exact Or.inr ⟨hdisc_pos, hBD_sub, hC_cases⟩
  · rintro (⟨-, hBD_eq, hBC, hC_lt⟩ | ⟨hdisc_pos, hBD_sub, hC_cases⟩)
    · intro u
      rw [show u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1 =
            ((u + B / 4) ^ 2 + (16 - B ^ 2) / 16) ^ 2 by
          rw [hBD_eq.symm, show C₀ = (B ^ 2 + 8) / 4 by linarith]; ring1]
      exact sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (by linarith))
    · have hnn := hnn_iff.mpr ⟨hdisc_pos.le, hBD_sub, hC_cases⟩
      rcases (unit_quartic_param_nonneg_iff hr).mp (fun u ↦ hQ u ▸ hnn u) with
          ⟨hs₁_le, hs₂_le⟩ | ⟨rfl, rfl, -⟩
      · have hs₁_ne : s₁ ^ 2 ≠ 1 := fun h1 ↦ by
          rw [hdisc_raw, h1] at hdisc_pos; norm_num at hdisc_pos
        have hs₂_ne : s₂ ^ 2 ≠ 1 := fun h1 ↦ by
          rw [hdisc_raw, h1] at hdisc_pos; norm_num at hdisc_pos
        have hpos_param := (unit_quartic_param_pos_iff hr).mpr
          ⟨lt_of_le_of_ne hs₁_le hs₁_ne, lt_of_le_of_ne hs₂_le hs₂_ne⟩
        exact fun u ↦ (hQ u).symm ▸ hpos_param u
      · exfalso
        have hz0 : z = 0 := by rw [← hz_def]; norm_num
        have hres0 : res = 0 := by rw [← hres_def, hz0]; norm_num
        rw [hdisc_raw, hres0] at hdisc_pos
        norm_num at hdisc_pos

end NormalizedQuarticCriteria

section GeneralQuarticCriteria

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

private lemma quartic_scale_radicals_of_params {a b c d e μ B C₀ D : ℝ}
    (hμ : 0 < μ) (hae : √(a * e) = μ ^ 2) (hμ4 : μ ^ 4 = a * e)
    (hB : μ ^ 3 * B = b * √e) (hC₀ : μ ^ 2 * C₀ = c) (hD : μ ^ 3 * D = d * √a) :
    (-2 * √(a * e) ≤ c ↔ -2 ≤ C₀) ∧
      (c ≤ 6 * √(a * e) ↔ C₀ ≤ 6) ∧
      (6 * √(a * e) < c ↔ 6 < C₀) ∧
      (|b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ↔
        |B - D| ≤ 4 * √(C₀ + 2)) ∧
      (|b * √e + d * √a| ≤ 4 * √(a * c * e - 2 * a * e * √(a * e)) ↔
        |B + D| ≤ 4 * √(C₀ - 2)) := by
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  have hμ3 : 0 < μ ^ 3 := pow_pos hμ 3
  have hsub : b * √e - d * √a = μ ^ 3 * (B - D) := by rw [← hB, ← hD]; ring1
  have hadd : b * √e + d * √a = μ ^ 3 * (B + D) := by rw [← hB, ← hD]; ring1
  have hrad_p : a * c * e + 2 * a * e * √(a * e) = (μ ^ 3) ^ 2 * (C₀ + 2) := by
    rw [hae, ← hC₀]
    linear_combination -(C₀ + 2) * μ ^ 2 * hμ4
  have hrad_m : a * c * e - 2 * a * e * √(a * e) = (μ ^ 3) ^ 2 * (C₀ - 2) := by
    rw [hae, ← hC₀]
    linear_combination -(C₀ - 2) * μ ^ 2 * hμ4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hae, ← hC₀, show -2 * μ ^ 2 = μ ^ 2 * (-2) by ring1, mul_le_mul_iff_right₀ hμ2]
  · rw [hae, ← hC₀, show 6 * μ ^ 2 = μ ^ 2 * 6 by ring1, mul_le_mul_iff_right₀ hμ2]
  · rw [hae, ← hC₀, show 6 * μ ^ 2 = μ ^ 2 * 6 by ring1, mul_lt_mul_iff_right₀ hμ2]
  · rw [hsub, abs_mul, abs_of_pos hμ3, hrad_p, Real.sqrt_mul (sq_nonneg (μ ^ 3)),
      Real.sqrt_sq hμ3.le, show 4 * (μ ^ 3 * √(C₀ + 2)) = μ ^ 3 * (4 * √(C₀ + 2)) by ring1,
      mul_le_mul_iff_right₀ hμ3]
  · rw [hadd, abs_mul, abs_of_pos hμ3, hrad_m, Real.sqrt_mul (sq_nonneg (μ ^ 3)),
      Real.sqrt_sq hμ3.le, show 4 * (μ ^ 3 * √(C₀ - 2)) = μ ^ 3 * (4 * √(C₀ - 2)) by ring1,
      mul_le_mul_iff_right₀ hμ3]

/-- Qi–Song–Zhang global nonnegativity criterion for real quartic polynomials: for $a > 0$ and
$e > 0$, $a t^4 + b t^3 + c t^2 + d t + e \ge 0$ for all $t \in \mathbb{R}$ if and only if the
scaled Cayley discriminant `Polynomial.quarticCayleyDisc` is nonnegative,
$|b \sqrt{e} - d \sqrt{a}| \le 4 \sqrt{a c e + 2 a e \sqrt{a e}}$, and either
$-2 \sqrt{a e} \le c \le 6 \sqrt{a e}$ or both $c > 6 \sqrt{a e}$ and
$|b \sqrt{e} + d \sqrt{a}| \le 4 \sqrt{a c e - 2 a e \sqrt{a e}}$. -/
theorem quartic_nonneg_iff {a b c d e : ℝ} (ha : 0 < a) (he : 0 < e) :
    (∀ t : ℝ, 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ↔
      0 ≤ quarticCayleyDisc a b c d e ∧
        |b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ∧
        ((-2 * √(a * e) ≤ c ∧ c ≤ 6 * √(a * e)) ∨
          (6 * √(a * e) < c ∧
            |b * √e + d * √a| ≤ 4 * √(a * c * e - 2 * a * e * √(a * e)))) := by
  obtain ⟨μ, ρ, B, C₀, D, hμ, hρ, hae, hμ4, hB, hC₀, hD, heval, hdisc_sc⟩ :=
    exists_quartic_scale_params b c d ha he
  obtain ⟨hc_ge, hc_le, hc_gt, hrad_sub, hrad_add⟩ :=
    quartic_scale_radicals_of_params hμ hae hμ4 hB hC₀ hD
  have hlhs : (∀ t : ℝ, 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ↔
      ∀ u : ℝ, 0 ≤ u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1 :=
    ⟨fun h u ↦ nonneg_of_mul_nonneg_right (heval u ▸ h (ρ * u)) he, fun h t ↦ by
      have ht := mul_nonneg he.le (h (t / ρ))
      rwa [← heval (t / ρ), mul_div_cancel₀ t hρ.ne'] at ht⟩
  have hρ12 : 0 < ρ ^ 12 := pow_pos hρ 12
  have he6 : 0 < e ^ 6 := pow_pos he 6
  have hdisc_iff : 0 ≤ quarticCayleyDisc a b c d e ↔ 0 ≤ quarticCayleyDisc 1 B C₀ D 1 :=
    ⟨fun h ↦ nonneg_of_mul_nonneg_right (hdisc_sc ▸ mul_nonneg hρ12.le h) he6,
      fun h ↦ nonneg_of_mul_nonneg_right (hdisc_sc.symm ▸ mul_nonneg he6.le h) hρ12⟩
  rw [hlhs, unit_quartic_nonneg_iff, hdisc_iff, hrad_sub, hrad_add, hc_ge, hc_le, hc_gt]

/-- Qi–Song–Zhang global strict positivity criterion for real quartic polynomials: for $a > 0$ and
$e > 0$, $a t^4 + b t^3 + c t^2 + d t + e > 0$ for all $t \in \mathbb{R}$ if and only if either the
scaled Cayley discriminant vanishes on the square-of-irreducible-quadratic locus ($b \sqrt{e} =
d \sqrt{a}$, $b^2 + 8 a \sqrt{a e} = 4 a c < 24 a \sqrt{a e}$) or the scaled Cayley discriminant is
strictly positive together with the radical coefficient bounds. -/
theorem quartic_pos_iff {a b c d e : ℝ} (ha : 0 < a) (he : 0 < e) :
    (∀ t : ℝ, 0 < a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ↔
      (quarticCayleyDisc a b c d e = 0 ∧
        b * √e = d * √a ∧
        b ^ 2 + 8 * a * √(a * e) = 4 * a * c ∧
        4 * a * c < 24 * a * √(a * e)) ∨
      (0 < quarticCayleyDisc a b c d e ∧
        |b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ∧
        ((-2 * √(a * e) ≤ c ∧ c ≤ 6 * √(a * e)) ∨
          (6 * √(a * e) < c ∧
            |b * √e + d * √a| ≤ 4 * √(a * c * e - 2 * a * e * √(a * e))))) := by
  obtain ⟨μ, ρ, B, C₀, D, hμ, hρ, hae, hμ4, hB, hC₀, hD, heval, hdisc_sc⟩ :=
    exists_quartic_scale_params b c d ha he
  obtain ⟨hc_ge, hc_le, hc_gt, hrad_sub, hrad_add⟩ :=
    quartic_scale_radicals_of_params hμ hae hμ4 hB hC₀ hD
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  have hμ3 : 0 < μ ^ 3 := pow_pos hμ 3
  have hμ6 : 0 < μ ^ 6 := pow_pos hμ 6
  have hlhs : (∀ t : ℝ, 0 < a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ↔
      ∀ u : ℝ, 0 < u ^ 4 + B * u ^ 3 + C₀ * u ^ 2 + D * u + 1 :=
    ⟨fun h u ↦ pos_of_mul_pos_right (heval u ▸ h (ρ * u)) he.le, fun h t ↦ by
      have ht := mul_pos he (h (t / ρ))
      rwa [← heval (t / ρ), mul_div_cancel₀ t hρ.ne'] at ht⟩
  have hρ12 : 0 < ρ ^ 12 := pow_pos hρ 12
  have he6 : 0 < e ^ 6 := pow_pos he 6
  have hdisc_zero : quarticCayleyDisc a b c d e = 0 ↔ quarticCayleyDisc 1 B C₀ D 1 = 0 := by
    constructor <;> intro h
    · have h1 := hdisc_sc; rw [h, mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left he6.ne'
    · have h1 := hdisc_sc; rw [h, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hρ12.ne'
  have hdisc_pos : 0 < quarticCayleyDisc a b c d e ↔ 0 < quarticCayleyDisc 1 B C₀ D 1 :=
    ⟨fun h ↦ pos_of_mul_pos_right (hdisc_sc ▸ mul_pos hρ12 h) he6.le,
      fun h ↦ pos_of_mul_pos_right (hdisc_sc.symm ▸ mul_pos he6 h) hρ12.le⟩
  have hBD_eq : b * √e = d * √a ↔ B = D := by
    rw [← hB, ← hD, mul_right_inj' hμ3.ne']
  have hse_sq : √e ^ 2 = e := Real.sq_sqrt he.le
  have hb_sq : e * b ^ 2 = μ ^ 6 * B ^ 2 := by
    calc e * b ^ 2 = √e ^ 2 * b ^ 2 := congr_arg (· * b ^ 2) hse_sq.symm
      _ = (b * √e) ^ 2 := by ring1
      _ = (μ ^ 3 * B) ^ 2 := by rw [← hB]
      _ = μ ^ 6 * B ^ 2 := by ring1
  have hBC_eq : b ^ 2 + 8 * a * √(a * e) = 4 * a * c ↔ B ^ 2 + 8 = 4 * C₀ := by
    rw [hae, ← hC₀]
    have hid_l : e * (b ^ 2 + 8 * a * μ ^ 2) = μ ^ 6 * (B ^ 2 + 8) := by
      linear_combination hb_sq - 8 * μ ^ 2 * hμ4
    have hid_r : e * (4 * a * (μ ^ 2 * C₀)) = μ ^ 6 * (4 * C₀) := by
      linear_combination -4 * μ ^ 2 * C₀ * hμ4
    exact ⟨fun h ↦ mul_left_cancel₀ hμ6.ne' (by rw [← hid_l, ← hid_r, h]),
      fun h ↦ mul_left_cancel₀ he.ne' (by rw [hid_l, hid_r, h])⟩
  have hC_lt24 : 4 * a * c < 24 * a * √(a * e) ↔ 4 * C₀ < 24 := by
    rw [hae, ← hC₀, show 4 * a * (μ ^ 2 * C₀) = a * μ ^ 2 * (4 * C₀) by ring1,
      show 24 * a * μ ^ 2 = a * μ ^ 2 * 24 by ring1, mul_lt_mul_iff_right₀ (mul_pos ha hμ2)]
  rw [hlhs, unit_quartic_pos_iff, hdisc_zero, hBD_eq, hBC_eq, hC_lt24,
    hdisc_pos, hrad_sub, hrad_add, hc_ge, hc_le, hc_gt]

/-- Polynomial-carrier formulation of `Polynomial.quartic_nonneg_iff` for `Polynomial.quarticPoly`
and `Polynomial.IsNonnegRealPoly`. -/
theorem isNonnegRealPoly_quarticPoly_iff {a b c d e : ℝ} (ha : 0 < a) (he : 0 < e) :
    (quarticPoly a b c d e).IsNonnegRealPoly ↔
      0 ≤ quarticCayleyDisc a b c d e ∧
        |b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ∧
        ((-2 * √(a * e) ≤ c ∧ c ≤ 6 * √(a * e)) ∨
          (6 * √(a * e) < c ∧
            |b * √e + d * √a| ≤ 4 * √(a * c * e - 2 * a * e * √(a * e)))) := by
  rw [isNonnegRealPoly_iff, ← quartic_nonneg_iff ha he]
  simp [quarticPoly_def]

/-- Polynomial-carrier formulation of `Polynomial.quartic_pos_iff` for `Polynomial.quarticPoly`
and `Polynomial.IsPosRealPoly`. -/
theorem isPosRealPoly_quarticPoly_iff {a b c d e : ℝ} (ha : 0 < a) (he : 0 < e) :
    (quarticPoly a b c d e).IsPosRealPoly ↔
      (quarticCayleyDisc a b c d e = 0 ∧
        b * √e = d * √a ∧
        b ^ 2 + 8 * a * √(a * e) = 4 * a * c ∧
        4 * a * c < 24 * a * √(a * e)) ∨
      (0 < quarticCayleyDisc a b c d e ∧
        |b * √e - d * √a| ≤ 4 * √(a * c * e + 2 * a * e * √(a * e)) ∧
        ((-2 * √(a * e) ≤ c ∧ c ≤ 6 * √(a * e)) ∨
          (6 * √(a * e) < c ∧
            |b * √e + d * √a| ≤ 4 * √(a * c * e - 2 * a * e * √(a * e))))) := by
  rw [isPosRealPoly_iff, ← quartic_pos_iff ha he]
  simp [quarticPoly_def]

/-- Non-vacuity witness for the vanishing-discriminant branch of `Polynomial.quartic_pos_iff`:
$(t^2 + t + 1)^2 = t^4 + 2 t^3 + 3 t^2 + 2 t + 1$ has all five coefficients positive, vanishing
scaled Cayley discriminant, and is strictly positive everywhere on $\mathbb{R}$. -/
theorem exists_quartic_pos_cayleyDisc_eq_zero :
    ∃ a b c d e : ℝ, 0 < a ∧ 0 < e ∧
      quarticCayleyDisc a b c d e = 0 ∧
      ∀ t : ℝ, 0 < a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e := by
  refine ⟨1, 2, 3, 2, 1, zero_lt_one, zero_lt_one, ?_, fun t ↦ ?_⟩
  · rw [quarticCayleyDisc_def]; norm_num
  · rw [show 1 * t ^ 4 + 2 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1 =
        ((t + 1 / 2) ^ 2 + 3 / 4) ^ 2 by ring1]
    exact sq_pos_of_pos (by nlinarith [sq_nonneg (t + 1 / 2)])

/-- Non-vacuity witness for the positive-discriminant branch of `Polynomial.quartic_pos_iff`:
$(t^2 + t + 1)(t^2 + t + 2) = t^4 + 2 t^3 + 4 t^2 + 3 t + 2$ has strictly positive scaled Cayley
discriminant ($567 > 0$) and is strictly positive everywhere on $\mathbb{R}$. -/
theorem exists_quartic_pos_cayleyDisc_pos :
    ∃ a b c d e : ℝ, 0 < a ∧ 0 < e ∧
      0 < quarticCayleyDisc a b c d e ∧
      ∀ t : ℝ, 0 < a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e := by
  refine ⟨1, 2, 4, 3, 2, zero_lt_one, zero_lt_two, ?_, fun t ↦ ?_⟩
  · rw [quarticCayleyDisc_def]; norm_num
  · rw [show 1 * t ^ 4 + 2 * t ^ 3 + 4 * t ^ 2 + 3 * t + 2 =
        ((t + 1 / 2) ^ 2 + 3 / 4) * ((t + 1 / 2) ^ 2 + 7 / 4) by ring1]
    exact mul_pos (by nlinarith [sq_nonneg (t + 1 / 2)]) (by nlinarith [sq_nonneg (t + 1 / 2)])

/-- Sharpness witness distinguishing `Polynomial.quartic_nonneg_iff` from
`Polynomial.quartic_pos_iff`: $(t - 1)^2 (t - 2)^2 = t^4 - 6 t^3 + 13 t^2 - 12 t + 4$ has positive
leading and constant coefficients and is nonnegative on $\mathbb{R}$, yet vanishes at $t = 1$. -/
theorem exists_quartic_nonneg_not_pos :
    ∃ a b c d e : ℝ, 0 < a ∧ 0 < e ∧
      (∀ t : ℝ, 0 ≤ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) ∧
      ¬ (∀ t : ℝ, 0 < a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) := by
  refine ⟨1, -6, 13, -12, 4, zero_lt_one, by norm_num, fun t ↦ ?_, ?_⟩
  · rw [show 1 * t ^ 4 + (-6) * t ^ 3 + 13 * t ^ 2 + (-12) * t + 4 =
        ((t - 1) * (t - 2)) ^ 2 by ring1]
    exact sq_nonneg _
  · push Not
    exact ⟨1, by norm_num⟩

end GeneralQuarticCriteria

end Polynomial
