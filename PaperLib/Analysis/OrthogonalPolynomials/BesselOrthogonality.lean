/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Bessel
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic

/-!
# Orthogonality and Direct Hermite Limit of Bessel Polynomials

Real weighted `L²` orthogonality on the shifted half-line `(-d, ∞)` and the direct `α → -∞`
physicists' Hermite scaling limit for the generalized Bessel polynomials `Polynomial.genBesselPoly`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Shifted Bessel weight (`PaperLib.Polynomial.besselWeight`)**:
   `besselWeight d β α ξ = (ξ + d) ^ α * Real.exp (-β / (ξ + d))`, strictly positive on `(-d, ∞)`.
2. **Real `L²((-d, ∞))` orthogonality and squared norms**: whenever `0 < β` and
   `α < -(2 * max m n + 1)`, the shifted polynomials
   `ξ ↦ (genBesselPoly ℝ α k).eval ((2 * ξ + 2 * d) / β)` are integrable against
   `besselWeight d β α` on `Set.Ioi (-d)`, orthogonal for `m ≠ n`, and have squared norm
   `β ^ (α + 1) * n! * Γ(-n - α) / (-(2 * n + α + 1))` for `m = n`, verified together with the base
   integral `∫ ξ in Set.Ioi (-d), (ξ + d) ^ (-3) * Real.exp (-2 / (ξ + d)) = 1 / 4` and the
   `α = -1` sharpness counterexample showing non-integrability for any `d : ℝ` and `β > 0`.
3. **Direct physicists' Hermite limits**: pointwise convergence of
   `(-2 * α) ^ ((n : ℝ) / 2) * y_n(-2 / α - 2 * √2 / (-α) ^ (3 / 2) * x; α)` as `α → -∞` and of
   `(-1) ^ n * (2 * ν) ^ ((n : ℝ) / 2) * y_n(2 / ν + 2 / ν * √(2 / ν) * x; -ν)` as `ν → ∞` to
   `aeval x (physicistsHermite n)`.

## Main definitions

* `PaperLib.Polynomial.besselWeight`: the shifted Bessel orthogonality weight
  `(ξ + d) ^ α * Real.exp (-β / (ξ + d))`.

## Main results

* `PaperLib.Polynomial.besselWeight_def`, `PaperLib.Polynomial.besselWeight_zero_left`,
  `PaperLib.Polynomial.besselWeight_sub`, `PaperLib.Polynomial.besselWeight_pos`,
  `PaperLib.Polynomial.besselWeight_nonneg`: unfolding, translation, and positivity lemmas for
  `besselWeight`.
* `PaperLib.Polynomial.integrableOn_genBesselPoly_comp_linear_mul`,
  `PaperLib.Polynomial.integral_genBesselPoly_comp_linear_mul`,
  `PaperLib.Polynomial.integral_genBesselPoly_weight_base`,
  `PaperLib.Polynomial.not_integrableOn_genBesselPoly_weight_neg_one`: real `L²((-d, ∞))`
  integrability, orthogonality, squared norms, base integral, and `α = -1` sharpness.
* `PaperLib.Polynomial.tendsto_genBesselPoly_hermite`,
  `PaperLib.Polynomial.tendsto_neg_one_pow_genBesselPoly_hermite`: direct and reflected
  physicists' Hermite scaling limits.

## References

* H. L. Krall and O. Frink, *A New Class of Orthogonal Polynomials: The Bessel Polynomials*,
  Trans. Amer. Math. Soc. **65** (1949), 100–115, `doi:10.1090/s0002-9947-1949-0028473-1`.
* J. L. Burchnall, *The Bessel Polynomials*, Canad. J. Math. **3** (1951), 62–68,
  `doi:10.4153/cjm-1951-009-3`.
* D. Dickinson, *On Lommel and Bessel Polynomials*, Proc. Amer. Math. Soc. **5** (1954), 946–956,
  `doi:10.1090/s0002-9939-1954-0086897-8`.
* E. Grosswald, *Bessel Polynomials*, Lecture Notes in Mathematics **698**, Springer, 1978,
  `doi:10.1007/bfb0063135`.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*,
  Cambridge University Press, 2005, `doi:10.1017/cbo9781107325982`.

## Tags

Bessel polynomials, orthogonal polynomials, Laguerre polynomials, Hermite polynomials,
asymptotic limit
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset Filter MeasureTheory Polynomial
open scoped Nat Topology

namespace PaperLib.Polynomial

/-! ### Section 1: Shifted Bessel Orthogonality Weight -/

/-- The shifted real Bessel orthogonality weight
`besselWeight d β α ξ = (ξ + d) ^ α * Real.exp (-β / (ξ + d))`. -/
@[expose]
def besselWeight (d β α ξ : ℝ) : ℝ :=
  (ξ + d) ^ α * Real.exp (-β / (ξ + d))

/-- Defining equation for `PaperLib.Polynomial.besselWeight`. -/
theorem besselWeight_def (d β α ξ : ℝ) :
    besselWeight d β α ξ = (ξ + d) ^ α * Real.exp (-β / (ξ + d)) :=
  rfl

/-- At shift `d = 0`, `besselWeight 0 β α ξ` reduces to `ξ ^ α * Real.exp (-β / ξ)`. -/
@[simp, grind =]
theorem besselWeight_zero_left (β α ξ : ℝ) :
    besselWeight 0 β α ξ = ξ ^ α * Real.exp (-β / ξ) := by
  simp only [besselWeight_def, add_zero]

/-- Translation identity `besselWeight d β α (x - d) = besselWeight 0 β α x`. -/
@[simp, grind =]
theorem besselWeight_sub (d β α x : ℝ) :
    besselWeight d β α (x - d) = besselWeight 0 β α x := by
  simp only [besselWeight_def, sub_add_cancel, add_zero]

/-- On `(-d, ∞)`, `besselWeight d β α ξ` is strictly positive. -/
theorem besselWeight_pos {d : ℝ} (β α : ℝ) {ξ : ℝ} (hξ : -d < ξ) :
    0 < besselWeight d β α ξ := by
  have hpos : 0 < ξ + d := by linarith
  rw [besselWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos hpos α) (Real.exp_pos _)

/-- On `(-d, ∞)`, `besselWeight d β α ξ` is nonnegative. -/
theorem besselWeight_nonneg {d : ℝ} (β α : ℝ) {ξ : ℝ} (hξ : -d < ξ) :
    0 ≤ besselWeight d β α ξ :=
  (besselWeight_pos β α hξ).le

/-! ### Section 2: Real `L²((-d, ∞))` Orthogonality and Squared Norms -/

section RealOrthogonality

private lemma inv_shift_image_Ioi (d : ℝ) {β : ℝ} (hβ : 0 < β) :
    (fun u : ℝ ↦ -d + β / u) '' Set.Ioi 0 = Set.Ioi (-d) := by
  ext ξ
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have : 0 < β / u := div_pos hβ hu
    linarith
  · intro hξ
    have hxd : 0 < ξ + d := by linarith
    refine ⟨β / (ξ + d), div_pos hβ hxd, ?_⟩
    field_simp [hxd.ne', hβ.ne']
    ring

private lemma inv_shift_injOn_Ioi (d : ℝ) {β : ℝ} (hβ : 0 < β) :
    Set.InjOn (fun u : ℝ ↦ -d + β / u) (Set.Ioi 0) := by
  intro u _ v _ huv
  have hdiv : β / u = β / v := by linarith
  have hinv : u⁻¹ = v⁻¹ := mul_left_cancel₀ hβ.ne' (by simpa [div_eq_mul_inv] using hdiv)
  exact inv_injective hinv

private lemma hasDerivWithinAt_inv_shift (d β : ℝ) {u : ℝ} (hu : u ∈ Set.Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ -d + β / t) (-β / u ^ 2) (Set.Ioi 0) u := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hd : HasDerivAt (fun t : ℝ ↦ -d + β / t) (-β / u ^ 2) u := by
    have hinv := (hasDerivAt_inv hu0).const_mul β
    simpa [div_eq_mul_inv, neg_div] using hinv.const_add (-d)
  exact hd.hasDerivWithinAt

private lemma besselWeight_inv_shift {d β α u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    besselWeight d β α (-d + β / u) = β ^ α * u ^ (-α) * Real.exp (-u) := by
  have hsum : -d + β / u + d = β / u := by ring
  have hexp : -β / (β / u) = -u := by field_simp [hβ.ne', hu.ne']
  rw [besselWeight_def, hsum, hexp, Real.div_rpow hβ.le hu.le, Real.rpow_neg hu.le, div_eq_mul_inv]

private lemma transformed_bessel_integrand_eq {d β α : ℝ} (hβ : 0 < β) (m n : ℕ)
    {u : ℝ} (hu : 0 < u) :
    |-β / u ^ 2| *
        ((genBesselPoly ℝ α m).eval ((2 * (-d + β / u) + 2 * d) / β) *
          (genBesselPoly ℝ α n).eval ((2 * (-d + β / u) + 2 * d) / β) *
          besselWeight d β α (-d + β / u)) =
      β ^ (α + 1) * (-1 : ℝ) ^ (m + n) * (m ! : ℝ) * (n ! : ℝ) *
        ((genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m).eval u *
          (genLaguerre ℝ (-2 * (n : ℝ) - α - 1) n).eval u *
          u ^ (-((m : ℝ) + (n : ℝ) + α + 2)) * Real.exp (-u)) := by
  have harg : (2 * (-d + β / u) + 2 * d) / β = 2 / u := by
    field_simp [hβ.ne', hu.ne']; ring
  have h2u : (2 / u : ℝ) ≠ 0 := by positivity
  have hm := genBesselPoly_eval_eq_mul_genLaguerre ℝ α m h2u
  have hn := genBesselPoly_eval_eq_mul_genLaguerre ℝ α n h2u
  have h22u : 2 / (2 / u) = u := by field_simp [hu.ne']
  have h2u2 : (2 / u) / 2 = u⁻¹ := by field_simp [hu.ne']
  rw [h22u, h2u2] at hm hn
  have habs : |-β / u ^ 2| = β * u ^ (-2 : ℝ) := by
    have hnonpos : -β / u ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u)
    rw [abs_of_nonpos hnonpos, neg_div, neg_neg, div_eq_mul_inv,
      ← Real.rpow_natCast u 2, ← Real.rpow_neg hu.le]
    norm_num
  have hupow : u⁻¹ ^ m * u⁻¹ ^ n * u ^ (-α) * u ^ (-2 : ℝ) =
      u ^ (-((m : ℝ) + (n : ℝ) + α + 2)) := by
    rw [← Real.rpow_natCast u⁻¹ m, ← Real.rpow_natCast u⁻¹ n,
      Real.inv_rpow hu.le, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, ← Real.rpow_neg hu.le,
      ← Real.rpow_add hu, ← Real.rpow_add hu, ← Real.rpow_add hu]
    congr 1; ring
  have hβpow : β * β ^ α = β ^ (α + 1) := by
    rw [Real.rpow_add hβ, Real.rpow_one, mul_comm]
  rw [harg, hm, hn, besselWeight_inv_shift hβ hu, habs, pow_add]
  linear_combination
    ((-1 : ℝ) ^ m * (m ! : ℝ) * (-1 : ℝ) ^ n * (n ! : ℝ) *
      (genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m).eval u *
      (genLaguerre ℝ (-2 * (n : ℝ) - α - 1) n).eval u * Real.exp (-u)) *
      (β * β ^ α * hupow + u ^ (-((m : ℝ) + (n : ℝ) + α + 2)) * hβpow)

/-- For `β > 0` and `α < -(2 * max m n + 1)`, the shifted Bessel polynomial product against
`besselWeight d β α` is Lebesgue integrable on `Set.Ioi (-d)`. -/
theorem integrableOn_genBesselPoly_comp_linear_mul (d : ℝ) {β α : ℝ} (hβ : 0 < β) (m n : ℕ)
    (hα : α < -(2 * (max m n : ℝ) + 1)) :
    IntegrableOn (fun ξ : ℝ ↦
      (genBesselPoly ℝ α m).eval ((2 * ξ + 2 * d) / β) *
        (genBesselPoly ℝ α n).eval ((2 * ξ + 2 * d) / β) * besselWeight d β α ξ)
      (Set.Ioi (-d)) := by
  rw [← inv_shift_image_Ioi d hβ, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun _ hu ↦ hasDerivWithinAt_inv_shift d β hu) (inv_shift_injOn_Ioi d hβ)]
  let r : ℕ := 2 * max m n - (m + n)
  let γ₀ : ℝ := -(2 * (max m n : ℝ) + α + 2)
  have hγ₀ : -1 < γ₀ := by dsimp [γ₀]; linarith
  have hr_le : m + n ≤ 2 * max m n := by
    have hm : m ≤ max m n := le_max_left m n
    have hn : n ≤ max m n := le_max_right m n
    omega
  let P : ℝ[X] := X ^ r * genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m *
    genLaguerre ℝ (-2 * (n : ℝ) - α - 1) n
  have hlag := (integrableOn_poly_mul_laguerreWeight hγ₀ P).const_mul
    (β ^ (α + 1) * (-1 : ℝ) ^ (m + n) * (m ! : ℝ) * (n ! : ℝ))
  refine IntegrableOn.congr_fun hlag (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only [smul_eq_mul]
  rw [transformed_bessel_integrand_eq hβ m n hu]
  have hrpow : u ^ r * u ^ γ₀ = u ^ (-((m : ℝ) + (n : ℝ) + α + 2)) := by
    rw [← Real.rpow_natCast u r, ← Real.rpow_add hu]
    congr 1
    dsimp only [r, γ₀]
    rw [Nat.cast_sub hr_le]
    push_cast
    ring
  simp only [P, eval_mul, eval_pow, eval_X]
  linear_combination
    (β ^ (α + 1) * (-1 : ℝ) ^ (m + n) * (m ! : ℝ) * (n ! : ℝ) *
      (genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m).eval u *
      (genLaguerre ℝ (-2 * (n : ℝ) - α - 1) n).eval u * Real.exp (-u)) * hrpow

private lemma integral_genBesselPoly_eq_laguerre_integral (d : ℝ) {β α : ℝ} (hβ : 0 < β) (m n : ℕ) :
    ∫ ξ in Set.Ioi (-d),
        (genBesselPoly ℝ α m).eval ((2 * ξ + 2 * d) / β) *
          (genBesselPoly ℝ α n).eval ((2 * ξ + 2 * d) / β) * besselWeight d β α ξ =
      β ^ (α + 1) * (-1 : ℝ) ^ (m + n) * (m ! : ℝ) * (n ! : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ),
          (genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m).eval u *
            (genLaguerre ℝ (-2 * (n : ℝ) - α - 1) n).eval u *
            u ^ (-((m : ℝ) + (n : ℝ) + α + 2)) * Real.exp (-u) := by
  conv_lhs => rw [← inv_shift_image_Ioi d hβ]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun _ hu ↦ hasDerivWithinAt_inv_shift d β hu) (inv_shift_injOn_Ioi d hβ)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  simpa only [smul_eq_mul] using transformed_bessel_integrand_eq hβ m n hu

private lemma genLaguerre_eq_sum_range_sub_one (a : ℝ) (n : ℕ) :
    genLaguerre ℝ a n = ∑ j ∈ range (n + 1), genLaguerre ℝ (a - 1) j := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpas := genLaguerre_succ_eq_sub ℝ (a - 1) k
    rw [sub_add_cancel] at hpas
    rw [sum_range_succ, ← ih]
    linear_combination -hpas

private lemma sum_range_ring_choose (a : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), Ring.choose (a + (j : ℝ) - 1) j = Ring.choose (a + (n : ℝ)) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have harg1 : a + ((k + 1 : ℕ) : ℝ) - 1 = a + (k : ℝ) := by push_cast; ring
    have harg2 : a + ((k + 1 : ℕ) : ℝ) = a + (k : ℝ) + 1 := by push_cast; ring
    rw [harg1, harg2, ← Ring.choose_succ_succ (a + (k : ℝ)) k]

private lemma integral_genBesselPoly_comp_linear_mul_of_lt (d : ℝ) {β α : ℝ} (hβ : 0 < β)
    {m n : ℕ} (hmn : m < n) (hα : α < -(2 * (n : ℝ) + 1)) :
    ∫ ξ in Set.Ioi (-d),
        (genBesselPoly ℝ α m).eval ((2 * ξ + 2 * d) / β) *
          (genBesselPoly ℝ α n).eval ((2 * ξ + 2 * d) / β) * besselWeight d β α ξ = 0 := by
  rw [integral_genBesselPoly_eq_laguerre_integral d hβ m n]
  let γ : ℝ := -2 * (n : ℝ) - α - 1
  have hγ : -1 < γ := by dsimp [γ]; linarith
  let r : ℕ := n - m - 1
  let Q : ℝ[X] := X ^ r * genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m
  have hQ_deg : Q.natDegree < n := by
    have hle1 : Q.natDegree ≤ (X ^ r : ℝ[X]).natDegree +
        (genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m).natDegree :=
      natDegree_mul_le
    have hle2 : (genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m).natDegree ≤ m := by
      rw [natDegree_genLaguerre]
    rw [natDegree_X_pow] at hle1
    omega
  have hcong : ∫ u in Set.Ioi (0 : ℝ),
      (genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m).eval u *
        (genLaguerre ℝ (-2 * (n : ℝ) - α - 1) n).eval u *
        u ^ (-((m : ℝ) + (n : ℝ) + α + 2)) * Real.exp (-u) =
      ∫ u in Set.Ioi (0 : ℝ),
        Q.eval u * (genLaguerre ℝ γ n).eval u * (u ^ γ * Real.exp (-u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hupow : u ^ (-((m : ℝ) + (n : ℝ) + α + 2)) = u ^ r * u ^ γ := by
      rw [← Real.rpow_natCast u r, ← Real.rpow_add hu]
      congr 1
      dsimp only [r, γ]
      have h1 : 1 ≤ n - m := Nat.sub_pos_of_lt hmn
      rw [Nat.cast_sub h1, Nat.cast_sub hmn.le]
      push_cast
      ring
    simp only [Q, γ, eval_mul, eval_pow, eval_X]
    rw [hupow]
    ring
  rw [hcong, integral_poly_mul_genLaguerre_eq_zero hγ hQ_deg, mul_zero]

private lemma integral_genLaguerre_sq_shifted {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ a m).eval u * (genLaguerre ℝ a m).eval u * u ^ (a - 1) * Real.exp (-u) =
      Real.Gamma a * Ring.choose (a + (m : ℝ)) m := by
  have ha1 : -1 < a - 1 := by linarith
  have hL := genLaguerre_eq_sum_range_sub_one a m
  have hint_pair : ∀ j k : ℕ, IntegrableOn (fun u : ℝ ↦
      (genLaguerre ℝ (a - 1) j).eval u * (genLaguerre ℝ (a - 1) k).eval u *
        (u ^ (a - 1) * Real.exp (-u))) (Set.Ioi 0) := fun j k ↦
    IntegrableOn.congr_fun
      (integrableOn_poly_mul_laguerreWeight ha1
        (genLaguerre ℝ (a - 1) j * genLaguerre ℝ (a - 1) k))
      (fun u _ ↦ by simp [eval_mul]) measurableSet_Ioi
  -- Step 1: Expand `genLaguerre ℝ a m = ∑ j, genLaguerre ℝ (a - 1) j` inside the integral.
  have hcong : ∫ u in Set.Ioi (0 : ℝ),
      (genLaguerre ℝ a m).eval u * (genLaguerre ℝ a m).eval u * u ^ (a - 1) * Real.exp (-u) =
      ∫ u in Set.Ioi (0 : ℝ),
        ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1),
          ((genLaguerre ℝ (a - 1) j).eval u * (genLaguerre ℝ (a - 1) k).eval u *
            (u ^ (a - 1) * Real.exp (-u))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hL, eval_finsetSum, sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun k _ ↦ by ring
  rw [hcong, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_pair j k]
  -- Step 2: Apply Laguerre orthogonality at parameter `a - 1` and sum via hockey-stick identity.
  calc ∑ j ∈ range (m + 1), ∫ u in Set.Ioi (0 : ℝ),
        ∑ k ∈ range (m + 1),
          ((genLaguerre ℝ (a - 1) j).eval u * (genLaguerre ℝ (a - 1) k).eval u *
            (u ^ (a - 1) * Real.exp (-u)))
      = ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1),
          ∫ u in Set.Ioi (0 : ℝ),
            (genLaguerre ℝ (a - 1) j).eval u * (genLaguerre ℝ (a - 1) k).eval u *
              (u ^ (a - 1) * Real.exp (-u)) := by
        refine sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hint_pair j k
    _ = ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1),
          (if j = k then Real.Gamma (a - 1 + k + 1) / (k ! : ℝ) else 0) := by
        refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ integral_genLaguerre_mul ha1 j k
    _ = ∑ j ∈ range (m + 1), Real.Gamma (a + (j : ℝ)) / (j ! : ℝ) := by
        refine sum_congr rfl fun j hj ↦ ?_
        rw [sum_eq_single j]
        · simp [show a - 1 + (j : ℝ) + 1 = a + (j : ℝ) by ring]
        · intro k _ hkj; simp [hkj.symm]
        · intro hnot; exact absurd hj hnot
    _ = ∑ j ∈ range (m + 1), Real.Gamma a * Ring.choose (a + (j : ℝ) - 1) j := by
        refine sum_congr rfl fun j _ ↦ ?_
        have hg := Gamma_add_nat_add_one_div_factorial ha1 j
        rw [show a - 1 + (j : ℝ) + 1 = a + (j : ℝ) by ring,
          show a - 1 + 1 = a by ring, show a - 1 + (j : ℝ) = a + (j : ℝ) - 1 by ring] at hg
        exact hg
    _ = Real.Gamma a * Ring.choose (a + (m : ℝ)) m := by
        rw [← mul_sum, sum_range_ring_choose]

private lemma integral_genBesselPoly_comp_linear_mul_self (d : ℝ) {β α : ℝ} (hβ : 0 < β) (m : ℕ)
    (hα : α < -(2 * (m : ℝ) + 1)) :
    ∫ ξ in Set.Ioi (-d),
        (genBesselPoly ℝ α m).eval ((2 * ξ + 2 * d) / β) *
          (genBesselPoly ℝ α m).eval ((2 * ξ + 2 * d) / β) * besselWeight d β α ξ =
      β ^ (α + 1) * (m ! : ℝ) * Real.Gamma (-(m : ℝ) - α) / (-(2 * (m : ℝ) + α + 1)) := by
  rw [integral_genBesselPoly_eq_laguerre_integral d hβ m m]
  let a : ℝ := -2 * (m : ℝ) - α - 1
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have harg : -((m : ℝ) + (m : ℝ) + α + 2) = a - 1 := by dsimp [a]; ring
  have hlag_sq : ∫ u in Set.Ioi (0 : ℝ),
      (genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m).eval u *
        (genLaguerre ℝ (-2 * (m : ℝ) - α - 1) m).eval u *
        u ^ (-((m : ℝ) + (m : ℝ) + α + 2)) * Real.exp (-u) =
      Real.Gamma a * Ring.choose (a + (m : ℝ)) m := by
    simpa only [a, harg] using integral_genLaguerre_sq_shifted ha_pos m
  rw [hlag_sq]
  have hpow_neg : (-1 : ℝ) ^ (m + m) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have hΓm := Gamma_add_nat_add_one_div_factorial (by linarith : -1 < a) m
  rw [Real.Gamma_add_one ha_pos.ne'] at hΓm
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hΓ_rel : (m ! : ℝ) * (Real.Gamma a * Ring.choose (a + (m : ℝ)) m) =
      Real.Gamma (-(m : ℝ) - α) / (-(2 * (m : ℝ) + α + 1)) := by
    have ha_eq : a = -(2 * (m : ℝ) + α + 1) := by dsimp [a]; ring
    have harg_g : a + (m : ℝ) + 1 = -(m : ℝ) - α := by dsimp [a]; ring
    rw [← ha_eq, eq_div_iff ha_pos.ne']
    rw [harg_g, div_eq_iff hmf] at hΓm
    linear_combination -hΓm
  calc β ^ (α + 1) * (-1 : ℝ) ^ (m + m) * (m ! : ℝ) * (m ! : ℝ) *
          (Real.Gamma a * Ring.choose (a + (m : ℝ)) m)
      = β ^ (α + 1) * (m ! : ℝ) *
          ((m ! : ℝ) * (Real.Gamma a * Ring.choose (a + (m : ℝ)) m)) := by
        rw [hpow_neg]; ring
    _ = β ^ (α + 1) * (m ! : ℝ) * (Real.Gamma (-(m : ℝ) - α) / (-(2 * (m : ℝ) + α + 1))) := by
        rw [hΓ_rel]
    _ = β ^ (α + 1) * (m ! : ℝ) * Real.Gamma (-(m : ℝ) - α) / (-(2 * (m : ℝ) + α + 1)) := by
        ring

/-- **Real `L²((-d, ∞))` orthogonality and squared norms** of the shifted generalized Bessel
polynomials `ξ ↦ (genBesselPoly ℝ α k).eval ((2 * ξ + 2 * d) / β)` against `besselWeight d β α`
for `β > 0` and `α < -(2 * max m n + 1)`. -/
theorem integral_genBesselPoly_comp_linear_mul (d : ℝ) {β α : ℝ} (hβ : 0 < β) (m n : ℕ)
    (hα : α < -(2 * (max m n : ℝ) + 1)) :
    ∫ ξ in Set.Ioi (-d),
        (genBesselPoly ℝ α m).eval ((2 * ξ + 2 * d) / β) *
          (genBesselPoly ℝ α n).eval ((2 * ξ + 2 * d) / β) * besselWeight d β α ξ =
      if m = n then
        β ^ (α + 1) * (n ! : ℝ) * Real.Gamma (-(n : ℝ) - α) / (-(2 * (n : ℝ) + α + 1))
      else 0 := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [ite_eq_right hmn.ne]
    have hn_le : (n : ℝ) ≤ max (m : ℝ) (n : ℝ) := le_max_right _ _
    exact integral_genBesselPoly_comp_linear_mul_of_lt d hβ hmn (by linarith)
  · rw [ite_eq_left rfl]
    have hm_le : (m : ℝ) ≤ max (m : ℝ) (m : ℝ) := le_max_left _ _
    exact integral_genBesselPoly_comp_linear_mul_self d hβ m (by linarith)
  · rw [ite_eq_right hnm.ne']
    have hcomm : (fun ξ : ℝ ↦
        (genBesselPoly ℝ α m).eval ((2 * ξ + 2 * d) / β) *
          (genBesselPoly ℝ α n).eval ((2 * ξ + 2 * d) / β) * besselWeight d β α ξ) =
        fun ξ : ℝ ↦
          (genBesselPoly ℝ α n).eval ((2 * ξ + 2 * d) / β) *
            (genBesselPoly ℝ α m).eval ((2 * ξ + 2 * d) / β) * besselWeight d β α ξ := by
      ext ξ; ring
    rw [hcomm]
    have hm_le : (m : ℝ) ≤ max (m : ℝ) (n : ℝ) := le_max_left _ _
    exact integral_genBesselPoly_comp_linear_mul_of_lt d hβ hnm (by linarith)

/-- Base parameter witness: at `m = n = 0`, `β = 2`, and `α = -3`,
`∫ ξ in Set.Ioi (-d), (ξ + d) ^ (-3) * exp (-2 / (ξ + d)) = 1 / 4`. -/
theorem integral_genBesselPoly_weight_base (d : ℝ) :
    ∫ ξ in Set.Ioi (-d), (ξ + d) ^ (-3 : ℝ) * Real.exp (-2 / (ξ + d)) = 1 / 4 := by
  have h := integral_genBesselPoly_comp_linear_mul d zero_lt_two 0 0 (α := (-3 : ℝ)) (by norm_num)
  have hcong : ∫ ξ in Set.Ioi (-d), (ξ + d) ^ (-3 : ℝ) * Real.exp (-2 / (ξ + d)) =
      ∫ ξ in Set.Ioi (-d),
        (genBesselPoly ℝ (-3) 0).eval ((2 * ξ + 2 * d) / 2) *
          (genBesselPoly ℝ (-3) 0).eval ((2 * ξ + 2 * d) / 2) * besselWeight d 2 (-3) ξ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    simp [besselWeight_def]
  rw [hcong, h, ite_eq_left rfl]
  simp only [Nat.cast_zero, neg_zero, zero_sub, neg_neg]
  rw [show Real.Gamma (3 : ℝ) = 2 by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num]
  norm_num

/-- Sharpness witness for the integrability threshold `α < -(2 * max m n + 1)`: at `α = -1`,
`ξ ↦ (ξ + d) ^ (-1) * Real.exp (-β / (ξ + d))` fails to be integrable on `Set.Ioi (-d)` for every
`d : ℝ` and `β > 0`. -/
theorem not_integrableOn_genBesselPoly_weight_neg_one (d : ℝ) {β : ℝ} (hβ : 0 < β) :
    ¬ IntegrableOn (fun ξ : ℝ ↦ (ξ + d) ^ (-1 : ℝ) * Real.exp (-β / (ξ + d))) (Set.Ioi (-d)) := by
  intro hint
  -- Step 1: Translate the domain `(-d, ∞)` to `(0, ∞)` and restrict to `[β, ∞)`.
  have hint_x : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ) * Real.exp (-β / x)) (Set.Ioi 0) := by
    rw [show (Set.Ioi (0 : ℝ)) = (fun ξ : ℝ ↦ ξ + d) '' Set.Ioi (-d) by
      ext x; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun hx ↦ ⟨x - d, by linarith, by ring⟩, by rintro ⟨ξ, hξ, rfl⟩; linarith⟩]
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun ξ _ ↦ ((hasDerivAt_id' ξ).add_const d).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ add_right_cancel h)]
    simpa [smul_eq_mul] using hint
  have hsub : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ) * Real.exp (-β / x)) (Set.Ici β) :=
    IntegrableOn.mono_set hint_x (fun _ hx ↦ lt_of_lt_of_le hβ hx)
  -- Step 2: Lower-bound the integral over `[β, R]` by `exp (-1) * log (R / β)` for `R > β`.
  let M : ℝ := ∫ x in Set.Ici β, x ^ (-1 : ℝ) * Real.exp (-β / x)
  have hbound : ∀ R : ℝ, β < R → Real.exp (-1) * Real.log (R / β) ≤ M := by
    intro R hR
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-1) * x⁻¹) (Set.uIcc β R) := by
      refine ContinuousOn.mul continuousOn_const (continuousOn_inv₀.mono fun x hx ↦ ?_)
      rw [Set.uIcc_of_le hR.le] at hx
      exact (lt_of_lt_of_le hβ hx.1).ne'
    have h_int_inv : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-1) * x⁻¹) volume β R :=
      hcont.intervalIntegrable
    have h_int_w : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 : ℝ) * Real.exp (-β / x)) volume β R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
        (IntegrableOn.mono_set hsub fun _ (hx : _ ∈ Set.Ioc β R) ↦ hx.1.le)
    have hmono1 : (∫ x in β..R, Real.exp (-1) * x⁻¹) ≤
        ∫ x in β..R, x ^ (-1 : ℝ) * Real.exp (-β / x) := by
      refine intervalIntegral.integral_mono_on hR.le h_int_inv h_int_w fun x hx ↦ ?_
      have hxβ : β ≤ x := hx.1
      have hx0 : 0 < x := lt_of_lt_of_le hβ hxβ
      have hdiv : -1 ≤ -β / x := by
        rw [neg_div, neg_le_neg_iff, div_le_one hx0]
        exact hxβ
      have hexp : Real.exp (-1) ≤ Real.exp (-β / x) := Real.exp_le_exp.mpr hdiv
      rw [Real.rpow_neg_one x, mul_comm (x⁻¹)]
      exact mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hx0.le)
    have hmono2 : (∫ x in β..R, x ^ (-1 : ℝ) * Real.exp (-β / x)) ≤ M := by
      rw [intervalIntegral.integral_of_le hR.le]
      exact integral_mono_measure
        (Measure.restrict_mono (fun _ (hx : _ ∈ Set.Ioc β R) ↦ hx.1.le) le_rfl)
        (ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : β ≤ x) ↦
          mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hβ hx).le _) (Real.exp_pos _).le)
        hsub
    have hval : ∫ x in β..R, Real.exp (-1) * x⁻¹ = Real.exp (-1) * Real.log (R / β) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hβ (lt_trans hβ hR)]
    linarith
  -- Step 3: Derive a contradiction from `Real.exp (-1) * Real.log (R / β) → ∞` as `R → ∞`.
  have htend : Tendsto (fun R : ℝ ↦ Real.exp (-1) * Real.log (R / β)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hβ)).const_mul_atTop (Real.exp_pos _)
  obtain ⟨R, hR_lt, hR_gt⟩ :=
    ((eventually_gt_atTop β).and (htend.eventually (eventually_gt_atTop M))).exists
  exact (not_le_of_gt hR_gt) (hbound R hR_lt)

end RealOrthogonality

/-! ### Section 3: Direct Physicists' Hermite Limit -/

section HermiteLimit

private lemma rpow_three_halves {r : ℝ} (hr : 0 < r) : r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma tendsto_one_sub_const_div_atTop (c : ℝ) :
    Tendsto (fun r : ℝ ↦ 1 - c / r) atTop (𝓝 1) := by
  simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul c)

private lemma hermiteLimit_coeffA_eventuallyEq (m : ℕ) (x : ℝ) :
    (fun r : ℝ ↦ Real.sqrt (2 * r) *
        ((-r * (2 * (m : ℝ) - r + 1)) / (((m : ℝ) - r + 1) * (2 * (m : ℝ) - r)) +
          (2 * (m : ℝ) - r + 1) * (2 * (m : ℝ) - r + 2) / (2 * ((m : ℝ) - r + 1)) *
            (2 / r - 2 * Real.sqrt 2 / r ^ (3 / 2 : ℝ) * x))) =ᶠ[atTop]
      fun r : ℝ ↦
        Real.sqrt 2 * (1 - (2 * (m : ℝ) + 1) / r) *
            ((4 * (m : ℝ) + 2) - 4 * (m : ℝ) * ((m : ℝ) + 1) / r) /
          ((1 - ((m : ℝ) + 1) / r) * (1 - 2 * (m : ℝ) / r) * Real.sqrt r) +
        2 * x * ((1 - (2 * (m : ℝ) + 1) / r) * (1 - (2 * (m : ℝ) + 2) / r) /
          (1 - ((m : ℝ) + 1) / r)) := by
  filter_upwards [eventually_gt_atTop (2 * (m : ℝ) + 2)] with r hr
  have hr0 : 0 < r := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hrm1 : (m : ℝ) - r + 1 = -(r - ((m : ℝ) + 1)) := by ring
  have hrm2 : 2 * (m : ℝ) - r = -(r - 2 * (m : ℝ)) := by ring
  have ha1 : r - ((m : ℝ) + 1) ≠ 0 := by linarith
  have ha2 : r - 2 * (m : ℝ) ≠ 0 := by linarith
  have hs2r : Real.sqrt (2 * r) = Real.sqrt 2 * Real.sqrt r := Real.sqrt_mul zero_le_two r
  have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
  rw [hs2r, rpow_three_halves hr0, hrm1, hrm2]
  simp only [one_sub_div hr0.ne']
  field_simp [hr0.ne', ha1, ha2, hsr]
  ring_nf
  simp only [Real.sq_sqrt zero_le_two, Real.sq_sqrt hr0.le]
  ring

private lemma hermiteLimit_coeffB_eventuallyEq (m : ℕ) :
    (fun r : ℝ ↦
        (2 * r) * ((m : ℝ) * (2 * (m : ℝ) - r + 2) / (((m : ℝ) - r + 1) * (2 * (m : ℝ) - r)))) =ᶠ[
        atTop]
      fun r : ℝ ↦
        -2 * (m : ℝ) * (1 - (2 * (m : ℝ) + 2) / r) /
          ((1 - ((m : ℝ) + 1) / r) * (1 - 2 * (m : ℝ) / r)) := by
  filter_upwards [eventually_gt_atTop (2 * (m : ℝ) + 2)] with r hr
  have hr0 : 0 < r := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hrm1 : (m : ℝ) - r + 1 = -(r - ((m : ℝ) + 1)) := by ring
  have hrm2 : 2 * (m : ℝ) - r = -(r - 2 * (m : ℝ)) := by ring
  have ha1 : r - ((m : ℝ) + 1) ≠ 0 := by linarith
  have ha2 : r - 2 * (m : ℝ) ≠ 0 := by linarith
  rw [hrm1, hrm2]
  simp only [one_sub_div hr0.ne']
  field_simp [hr0.ne', ha1, ha2]
  ring

private lemma hermite_limit_rhs_aux {x : ℝ} {n : ℕ}
    (hm : Tendsto (fun r : ℝ ↦ (2 * r) ^ (((n + 1 : ℕ) : ℝ) / 2) *
      (genBesselPoly ℝ (-r) (n + 1)).eval (2 / r - 2 * Real.sqrt 2 / r ^ (3 / 2 : ℝ) * x))
      atTop (𝓝 (aeval x (physicistsHermite (n + 1)))))
    (hn : Tendsto (fun r : ℝ ↦ (2 * r) ^ ((n : ℝ) / 2) *
      (genBesselPoly ℝ (-r) n).eval (2 / r - 2 * Real.sqrt 2 / r ^ (3 / 2 : ℝ) * x))
      atTop (𝓝 (aeval x (physicistsHermite n)))) :
    Tendsto (fun r : ℝ ↦ (2 * r) ^ (((n + 2 : ℕ) : ℝ) / 2) *
      (genBesselPoly ℝ (-r) (n + 2)).eval (2 / r - 2 * Real.sqrt 2 / r ^ (3 / 2 : ℝ) * x))
      atTop (𝓝 (aeval x (physicistsHermite (n + 2)))) := by
  let m : ℕ := n + 1
  let Xr : ℝ → ℝ := fun r ↦ 2 / r - 2 * Real.sqrt 2 / r ^ (3 / 2 : ℝ) * x
  let F : ℕ → ℝ → ℝ := fun k r ↦ (2 * r) ^ ((k : ℝ) / 2) * (genBesselPoly ℝ (-r) k).eval (Xr r)
  let A : ℝ → ℝ := fun r ↦
    Real.sqrt (2 * r) *
      ((-r * (2 * (m : ℝ) - r + 1)) / (((m : ℝ) - r + 1) * (2 * (m : ℝ) - r)) +
        (2 * (m : ℝ) - r + 1) * (2 * (m : ℝ) - r + 2) / (2 * ((m : ℝ) - r + 1)) * Xr r)
  let B : ℝ → ℝ := fun r ↦
    (2 * r) * ((m : ℝ) * (2 * (m : ℝ) - r + 2) / (((m : ℝ) - r + 1) * (2 * (m : ℝ) - r)))
  -- Step 1: Express `F (n + 2) r` eventually as `A r * F (n + 1) r + B r * F n r`.
  have hsplit : (fun r : ℝ ↦ F (n + 2) r) =ᶠ[atTop] fun r ↦ A r * F m r + B r * F n r := by
    filter_upwards [eventually_gt_atTop (2 * (m : ℝ) + 2)] with r hr
    have h2r0 : 0 < 2 * r := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have h1 : (m : ℝ) + (-r) + 1 ≠ 0 := by linarith
    have h2 : 2 * (m : ℝ) + (-r) ≠ 0 := by linarith
    have hrec := eval_genBesselPoly_succ_eq_add ℝ (-r) m h1 h2 (Xr r)
    have hm1 : (2 * r) ^ (((n + 2 : ℕ) : ℝ) / 2) =
        Real.sqrt (2 * r) * (2 * r) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h2r0]
      congr 1; simp only [m]; push_cast; ring
    have hn2 : (2 * r) ^ (((n + 2 : ℕ) : ℝ) / 2) =
        (2 * r) * (2 * r) ^ ((n : ℝ) / 2) := by
      rw [show (((n + 2 : ℕ) : ℝ) / 2) = 1 + (n : ℝ) / 2 by push_cast; ring,
        Real.rpow_add h2r0, Real.rpow_one]
    dsimp only [F, A, B]
    rw [show n + 2 = m + 1 by rfl, hrec, mul_add, show m - 1 = n by simp [m]]
    linear_combination
      ((-r * (2 * (m : ℝ) - r + 1) / (((m : ℝ) - r + 1) * (2 * (m : ℝ) - r)) +
        (2 * (m : ℝ) - r + 1) * (2 * (m : ℝ) - r + 2) / (2 * ((m : ℝ) - r + 1)) * Xr r) *
        (genBesselPoly ℝ (-r) m).eval (Xr r)) * hm1 +
      (((m : ℝ) * (2 * (m : ℝ) - r + 2) / (((m : ℝ) - r + 1) * (2 * (m : ℝ) - r))) *
        (genBesselPoly ℝ (-r) n).eval (Xr r)) * hn2
  -- Step 2: Pass to the limits `A r → 2 * x` and `B r → -2 * (n + 1)` as `r → ∞`.
  have hinv_sr : Tendsto (fun r : ℝ ↦ (Real.sqrt r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hA1 : Tendsto (fun r : ℝ ↦
      Real.sqrt 2 * (1 - (2 * (m : ℝ) + 1) / r) *
        ((4 * (m : ℝ) + 2) - 4 * (m : ℝ) * ((m : ℝ) + 1) / r) /
        ((1 - ((m : ℝ) + 1) / r) * (1 - 2 * (m : ℝ) / r) * Real.sqrt r))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun r : ℝ ↦ (4 * (m : ℝ) + 2) - 4 * (m : ℝ) * ((m : ℝ) + 1) / r)
        atTop (𝓝 (4 * (m : ℝ) + 2)) := by
      have hm_lim : Tendsto (fun r : ℝ ↦ 4 * (m : ℝ) * ((m : ℝ) + 1) / r) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          tendsto_inv_atTop_zero.const_mul (4 * (m : ℝ) * ((m : ℝ) + 1))
      simpa using tendsto_const_nhds.sub hm_lim
    have hnum : Tendsto (fun r : ℝ ↦
        Real.sqrt 2 * (1 - (2 * (m : ℝ) + 1) / r) *
          ((4 * (m : ℝ) + 2) - 4 * (m : ℝ) * ((m : ℝ) + 1) / r) /
          ((1 - ((m : ℝ) + 1) / r) * (1 - 2 * (m : ℝ) / r)))
        atTop (𝓝 (Real.sqrt 2 * 1 * (4 * (m : ℝ) + 2) / (1 * 1))) :=
      (((tendsto_one_sub_const_div_atTop _).const_mul _).mul hsub).div
        ((tendsto_one_sub_const_div_atTop _).mul (tendsto_one_sub_const_div_atTop _)) (by norm_num)
    have hmul := hnum.mul hinv_sr
    rw [mul_zero] at hmul
    exact hmul.congr fun r ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
  have hA2 : Tendsto (fun r : ℝ ↦
      2 * x * ((1 - (2 * (m : ℝ) + 1) / r) * (1 - (2 * (m : ℝ) + 2) / r) /
        (1 - ((m : ℝ) + 1) / r))) atTop (𝓝 (2 * x)) := by
    simpa using (((tendsto_one_sub_const_div_atTop _).mul
      (tendsto_one_sub_const_div_atTop _)).div
      (tendsto_one_sub_const_div_atTop _) one_ne_zero).const_mul (2 * x)
  have hA : Tendsto A atTop (𝓝 (2 * x)) := by
    have hsum := hA1.add hA2
    rw [zero_add] at hsum
    exact hsum.congr' (hermiteLimit_coeffA_eventuallyEq m x).symm
  have hB : Tendsto B atTop (𝓝 (-2 * (m : ℝ))) := by
    have hlim : Tendsto (fun r : ℝ ↦
        -2 * (m : ℝ) * (1 - (2 * (m : ℝ) + 2) / r) /
          ((1 - ((m : ℝ) + 1) / r) * (1 - 2 * (m : ℝ) / r)))
        atTop (𝓝 (-2 * (m : ℝ) * 1 / (1 * 1))) :=
      ((tendsto_one_sub_const_div_atTop _).const_mul _).div
        ((tendsto_one_sub_const_div_atTop _).mul (tendsto_one_sub_const_div_atTop _)) (by norm_num)
    rw [mul_one, one_mul, div_one] at hlim
    exact hlim.congr' (hermiteLimit_coeffB_eventuallyEq m).symm
  -- Step 3: Match the limit with the physicists' Hermite three-term recurrence.
  have hcomb : Tendsto (fun r ↦ A r * F m r + B r * F n r) atTop
      (𝓝 (2 * x * aeval x (physicistsHermite m) +
        (-2 * (m : ℝ)) * aeval x (physicistsHermite n))) :=
    (hA.mul hm).add (hB.mul hn)
  have hrec : 2 * x * aeval x (physicistsHermite m) +
      (-2 * (m : ℝ)) * aeval x (physicistsHermite n) =
      aeval x (physicistsHermite (n + 2)) := by
    have h := aeval_physicistsHermite_add_two (R := ℝ) n x
    dsimp only [m]
    push_cast
    linear_combination -h
  rw [hrec] at hcomb
  exact hcomb.congr' hsplit.symm

private lemma tendsto_genBesselPoly_hermite_atTop (n : ℕ) (x : ℝ) :
    Tendsto (fun r : ℝ ↦ (2 * r) ^ ((n : ℝ) / 2) *
      (genBesselPoly ℝ (-r) n).eval (2 / r - 2 * Real.sqrt 2 / r ^ (3 / 2 : ℝ) * x))
      atTop (𝓝 (aeval x (physicistsHermite n))) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, genBesselPoly_zero, eval_one,
      aeval_physicistsHermite_zero]
    exact tendsto_const_nhds
  | one =>
    have hev : (fun r : ℝ ↦ (2 * r) ^ ((1 : ℕ) / 2 : ℝ) *
        (genBesselPoly ℝ (-r) 1).eval (2 / r - 2 * Real.sqrt 2 / r ^ (3 / 2 : ℝ) * x)) =ᶠ[atTop]
        fun r : ℝ ↦ 2 * Real.sqrt 2 / Real.sqrt r + 2 * (1 - 2 / r) * x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      rw [Nat.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two r,
        genBesselPoly_one, eval_add, eval_one, eval_mul, eval_C, eval_X, rpow_three_halves hr]
      field_simp [hr.ne', hsr]
      ring_nf
      simp only [Real.sq_sqrt zero_le_two, Real.sq_sqrt hr.le]
      ring
    have hinv_sr : Tendsto (fun r : ℝ ↦ (Real.sqrt r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have ht1 : Tendsto (fun r : ℝ ↦ 2 * Real.sqrt 2 / Real.sqrt r) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_sr.const_mul (2 * Real.sqrt 2)
    have ht2 : Tendsto (fun r : ℝ ↦ 2 * (1 - 2 / r) * x) atTop (𝓝 (2 * x)) := by
      simpa using ((tendsto_one_sub_const_div_atTop 2).const_mul 2).mul_const x
    have hsum := ht1.add ht2
    rw [zero_add, ← aeval_physicistsHermite_one (R := ℝ) x] at hsum
    simpa only [Nat.cast_one] using hsum.congr' hev.symm
  | more n hn hm =>
    exact hermite_limit_rhs_aux hm hn

/-- **Direct physicists' Hermite limit** (`α → -∞`): for all `n : ℕ` and `x : ℝ`,
`(-2 * α) ^ ((n : ℝ) / 2) * y_n(-2 / α - 2 * √2 / (-α) ^ (3 / 2) * x; α) → H_n(x)`. -/
theorem tendsto_genBesselPoly_hermite (n : ℕ) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ (-2 * α) ^ ((n : ℝ) / 2) *
      (genBesselPoly ℝ α n).eval (-2 / α - 2 * Real.sqrt 2 / (-α) ^ (3 / 2 : ℝ) * x))
      atBot (𝓝 (aeval x (physicistsHermite n))) := by
  have h := (tendsto_genBesselPoly_hermite_atTop n x).comp tendsto_neg_atBot_atTop
  refine h.congr fun α ↦ ?_
  have h2α : 2 * -α = -2 * α := by ring
  have hdiv : 2 / -α = -2 / α := by ring
  simp only [Function.comp_apply, neg_neg, h2α, hdiv]

/-- **Reflected physicists' Hermite limit** (`ν → ∞`): for all `n : ℕ` and `x : ℝ`,
`(-1) ^ n * (2 * ν) ^ ((n : ℝ) / 2) * y_n(2 / ν + 2 / ν * √(2 / ν) * x; -ν) → H_n(x)`. -/
theorem tendsto_neg_one_pow_genBesselPoly_hermite (n : ℕ) (x : ℝ) :
    Tendsto (fun ν : ℝ ↦ (-1 : ℝ) ^ n * (2 * ν) ^ ((n : ℝ) / 2) *
      (genBesselPoly ℝ (-ν) n).eval (2 / ν + 2 / ν * Real.sqrt (2 / ν) * x))
      atTop (𝓝 (aeval x (physicistsHermite n))) := by
  have hneg := (tendsto_genBesselPoly_hermite_atTop n (-x)).const_mul ((-1 : ℝ) ^ n)
  have hparity : (-1 : ℝ) ^ n * aeval (-x) (physicistsHermite n) =
      aeval x (physicistsHermite n) := by
    rw [physicistsHermite_aeval_neg, ← mul_assoc, ← mul_pow, mul_neg_one, neg_neg, one_pow,
      one_mul]
  rw [hparity] at hneg
  refine hneg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  have harg : 2 / ν - 2 * Real.sqrt 2 / ν ^ (3 / 2 : ℝ) * -x =
      2 / ν + 2 / ν * Real.sqrt (2 / ν) * x := by
    rw [rpow_three_halves hν, Real.sqrt_div zero_le_two]
    ring
  rw [harg, ← mul_assoc]

end HermiteLimit

end PaperLib.Polynomial
