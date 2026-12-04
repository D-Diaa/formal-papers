module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis

import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# General $d$-Dimensional Radial Zernike Polynomials

Develops the general $d$-dimensional radial Zernike polynomials $R_{\ell, k}(r)$ ($d \ge 1$,
$\ell, k \in \mathbb{N}$), their Jacobi and terminating Gauss hypergeometric representations,
explicit Pochhammer and binomial monomial expansions (including the classical $d = 2$ and $d = 3$
formulas), radial and Sturm–Liouville second-order differential equations, boundary values,
boundary derivative positivity at $r = 1$, uniform $[0, 1]$ supremum bounds, weighted
$L^2_{r^{d-1}}([0, 1])$ measure, orthonormality, completeness as a `HilbertBasis` of
`MeasureTheory.Lp 𝕜 2 (radialZernikeMeasure d)`, and exact monomial-to-Zernike expansion
coefficients $\chi_{\ell, k, p}$.

## Main declarations

* `Polynomial.radialZernikePoly`, `Polynomial.radialZernikePoly_def`,
  `Polynomial.radialZernikeNormConst`, `Polynomial.radialZernikeNormConst_def`,
  `Polynomial.zernikeMonomialCoeff`, `Polynomial.zernikeMonomialCoeff_def`.
* `Polynomial.radialZernikePoly_zero`, `Polynomial.radialZernikePoly_zero_zero`,
  `Polynomial.radialZernikePoly_eq_jacobiPoly_comp_one_sub`,
  `Polynomial.eval_radialZernikePoly_eq_ordinaryHypergeometric`,
  `Polynomial.radialZernikePoly_eq_sum_pochhammer`,
  `Polynomial.radialZernikePoly_eq_sum_choose`,
  `Polynomial.radialZernikePoly_two_eq_sum_choose`,
  `Polynomial.radialZernikePoly_two_eq_sum_choose_alt`,
  `Polynomial.radialZernikePoly_three_eq_sum_choose`.
* `Polynomial.eval_one_radialZernikePoly`, `Polynomial.eval_one_radialZernikePoly_pos`,
  `Polynomial.eval_zero_radialZernikePoly_zero`, `Polynomial.eval_zero_radialZernikePoly_of_pos`,
  `Polynomial.radialZernikeNormConst_ne_zero`, `Polynomial.abs_radialZernikeNormConst_ge_eval_one`,
  `Polynomial.abs_jacobiPoly_le_choose_max`,
  `Polynomial.abs_eval_radialZernikePoly_le_abs_radialZernikeNormConst`,
  `Polynomial.deriv_radialZernikePoly_at_one`, `Polynomial.deriv_radialZernikePoly_at_one_pos`,
  `Polynomial.degree_radialZernikePoly`, `Polynomial.natDegree_radialZernikePoly`,
  `Polynomial.radialZernikePoly_ne_zero`.
* `Polynomial.radialZernikePoly_ode`, `Polynomial.deriv_radialZernikePoly_ode`,
  `Polynomial.deriv_radialZernikePoly_sturmLiouville_ode`.
* `Polynomial.radialZernikeMeasure`, `Polynomial.radialZernikeMeasure_def`,
  `Polynomial.isFiniteMeasure_radialZernikeMeasure`,
  `Polynomial.ae_radialZernikeMeasure_iff_ae_Ioo`,
  `Polynomial.memLp_two_radialZernikeMeasure_iff`,
  `Polynomial.integral_radialZernikeMeasure_eq_intervalIntegral`,
  `Polynomial.integral_radialZernikePoly_mul_eq`,
  `Polynomial.integral_pow_mul_radialZernikePoly`,
  `Polynomial.X_pow_eq_sum_radialZernikePoly`, `Polynomial.pow_eq_sum_radialZernikePoly`,
  `Polynomial.radialZernikeHilbertBasis`, `Polynomial.coeFn_radialZernikeHilbertBasis`,
  `Polynomial.ae_eq_zero_of_forall_integral_radialZernikePoly_mul_eq_zero`,
  `Polynomial.ae_eq_zero_of_forall_intervalIntegral_radialZernikePoly_mul_eq_zero`.
* `Polynomial.radialZernikePoly_two_zero_one_witness`,
  `Polynomial.radialZernikePoly_three_one_one_witness`.
-/

public section
noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Polynomial

section Helpers

private lemma zernike_param_pos {d : ℕ} (hd : 0 < d) (ℓ : ℕ) :
    (0 : ℝ) < (ℓ : ℝ) + (d : ℝ) / 2 := by
  linarith [Nat.cast_pos (α := ℝ).mpr hd, Nat.cast_nonneg (α := ℝ) ℓ]

private lemma zernike_beta_gt_neg_one {d : ℕ} (hd : 0 < d) (ℓ : ℕ) :
    (-1 : ℝ) < (ℓ : ℝ) + (d : ℝ) / 2 - 1 := by linarith [zernike_param_pos hd ℓ]

private lemma zernike_norm_radicand_pos {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) :
    (0 : ℝ) < 2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ) := by
  linarith [Nat.cast_pos (α := ℝ).mpr hd, Nat.cast_nonneg (α := ℝ) ℓ, Nat.cast_nonneg (α := ℝ) k]

private lemma factorial_mul_ringChoose_eq_ascPochhammer (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_add_nat (r : ℝ) (m n : ℕ) :
    (ascPochhammer ℝ (m + n)).eval r =
      (ascPochhammer ℝ m).eval r * (ascPochhammer ℝ n).eval (r + m) := by
  have h1 : (X + (m : ℝ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma ringChoose_add_sub_one_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < Ring.choose (r + n - 1) n :=
  pos_of_mul_pos_right
    ((factorial_mul_ringChoose_eq_ascPochhammer r n).symm ▸ ascPochhammer_eval_pos_of_pos hr n)
    (Nat.cast_pos.mpr n.factorial_pos).le

private lemma ascPochhammer_eval_mono_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ n : ℕ, (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval b
  | 0 => by simp
  | m + 1 => by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul (ascPochhammer_eval_mono_of_pos ha hab m) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (ascPochhammer_eval_pos_of_pos (by linarith) m).le

private lemma ringChoose_mono_of_gt_neg_one {α β : ℝ} (hβ : -1 < β) (hβα : β ≤ α) (n : ℕ) :
    Ring.choose (β + (n : ℝ)) n ≤ Ring.choose (α + (n : ℝ)) n := by
  have h1 := factorial_mul_ringChoose_eq_ascPochhammer (β + 1) n
  have h2 := factorial_mul_ringChoose_eq_ascPochhammer (α + 1) n
  rw [show β + 1 + (n : ℝ) - 1 = β + (n : ℝ) by ring] at h1
  rw [show α + 1 + (n : ℝ) - 1 = α + (n : ℝ) by ring] at h2
  have hle := ascPochhammer_eval_mono_of_pos (by linarith) (by linarith : β + 1 ≤ α + 1) n
  rw [← h1, ← h2] at hle
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr n.factorial_pos)

private lemma ascPochhammer_ge_factorial {a : ℝ} (ha : 0 ≤ a) :
    ∀ k : ℕ, (k ! : ℝ) ≤ (ascPochhammer ℝ k).eval (a + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ascPochhammer_succ_eval, mul_comm]
    exact mul_le_mul (ascPochhammer_ge_factorial ha m) (by linarith) (by positivity)
      (ascPochhammer_eval_pos_of_pos (by linarith) m).le

private lemma ringChoose_ge_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 : ℝ) ≤ Ring.choose (a + k) k := by
  have hmul := factorial_mul_ringChoose_eq_ascPochhammer (a + 1) k
  rw [show a + 1 + (k : ℝ) - 1 = a + k by ring] at hmul
  have hge := ascPochhammer_ge_factorial ha k
  rw [← hmul] at hge
  exact (le_mul_iff_one_le_right (Nat.cast_pos.mpr k.factorial_pos)).mp (by linarith)

private lemma neg_one_pow_add_eq_sub {k q : ℕ} (hqk : q ≤ k) :
    (-1 : ℝ) ^ k * (-1 : ℝ) ^ q = (-1 : ℝ) ^ (k - q) := by
  rw [← pow_add, show k + q = (k - q) + 2 * q by omega, pow_add, pow_mul, neg_one_sq, one_pow,
    mul_one]

private lemma zernike_sub_one_half_comp :
    (C (2 : ℝ)⁻¹ * (X - 1)).comp (1 - C 2 * X ^ 2) = -(X ^ 2) := by
  simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp]
  have h2 : (C (2 : ℝ)⁻¹ * C 2 : ℝ[X]) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  calc C (2 : ℝ)⁻¹ * (1 - C 2 * X ^ 2 - 1) = -(C (2 : ℝ)⁻¹ * C 2) * X ^ 2 := by ring
    _ = -(X ^ 2) := by rw [h2]; ring

private lemma zernike_pochhammer_term_eq {d : ℕ} (hd : 0 < d) (ℓ k q : ℕ) (hqk : q ≤ k) :
    Ring.choose ((ℓ : ℝ) + (d : ℝ) / 2 - 1 + k) (k - q) *
        Ring.choose ((k : ℝ) + ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 0 + q) q =
      Ring.choose ((ℓ : ℝ) + k + ((d : ℝ) - 2) / 2) k * (k.choose q : ℝ) *
        (ascPochhammer ℝ q).eval ((ℓ : ℝ) + k + (d : ℝ) / 2) /
        (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2) := by
  have hpoch_c_ne := (ascPochhammer_eval_pos_of_pos (zernike_param_pos hd ℓ) q).ne'
  have hkq_ne : ((k - q)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - q).factorial_ne_zero
  have hb : (ascPochhammer ℝ q).eval ((ℓ : ℝ) + k + (d : ℝ) / 2) =
      (q ! : ℝ) * Ring.choose ((k : ℝ) + ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 0 + q) q := by
    rw [← factorial_mul_ringChoose_eq_ascPochhammer ((ℓ : ℝ) + k + (d : ℝ) / 2) q]; congr 2; ring
  have hc_split : (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2) *
      (((k - q)! : ℝ) * Ring.choose ((ℓ : ℝ) + (d : ℝ) / 2 - 1 + k) (k - q)) =
      (k ! : ℝ) * Ring.choose ((ℓ : ℝ) + k + ((d : ℝ) - 2) / 2) k := by
    rw [show (ℓ : ℝ) + k + ((d : ℝ) - 2) / 2 = ((ℓ : ℝ) + (d : ℝ) / 2) + k - 1 by ring,
      factorial_mul_ringChoose_eq_ascPochhammer ((ℓ : ℝ) + (d : ℝ) / 2) k,
      show (ℓ : ℝ) + (d : ℝ) / 2 - 1 + k =
        ((ℓ : ℝ) + (d : ℝ) / 2 + q) + ((k - q : ℕ) : ℝ) - 1 by rw [Nat.cast_sub hqk]; ring,
      factorial_mul_ringChoose_eq_ascPochhammer ((ℓ : ℝ) + (d : ℝ) / 2 + q) (k - q),
      ← ascPochhammer_eval_add_nat, Nat.add_sub_of_le hqk]
  have hbin : (k.choose q : ℝ) * (q ! : ℝ) * ((k - q)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hqk
  rw [eq_div_iff hpoch_c_ne, hb]
  refine mul_right_cancel₀ hkq_ne ?_
  linear_combination Ring.choose ((k : ℝ) + ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 0 + q) q * hc_split -
    Ring.choose ((ℓ : ℝ) + k + ((d : ℝ) - 2) / 2) k *
      Ring.choose ((k : ℝ) + ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 0 + q) q * hbin

private lemma zernike_choose_rearrange {d : ℕ} (hd : 0 < d) (ℓ k q : ℕ) :
    Ring.choose ((ℓ : ℝ) + k + ((d : ℝ) - 2) / 2) k *
        (ascPochhammer ℝ q).eval ((ℓ : ℝ) + k + (d : ℝ) / 2) /
        (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2) =
      Ring.choose ((ℓ : ℝ) + k + q + ((d : ℝ) - 2) / 2) k := by
  have hpoch_c_ne := (ascPochhammer_eval_pos_of_pos (zernike_param_pos hd ℓ) q).ne'
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [div_eq_iff hpoch_c_ne]
  refine mul_left_cancel₀ hk_ne ?_
  have h1 : (k ! : ℝ) * Ring.choose ((ℓ : ℝ) + k + ((d : ℝ) - 2) / 2) k =
      (ascPochhammer ℝ k).eval ((ℓ : ℝ) + (d : ℝ) / 2) := by
    rw [← factorial_mul_ringChoose_eq_ascPochhammer ((ℓ : ℝ) + (d : ℝ) / 2) k]; congr 2; ring
  have h2 : (k ! : ℝ) * Ring.choose ((ℓ : ℝ) + k + q + ((d : ℝ) - 2) / 2) k =
      (ascPochhammer ℝ k).eval ((ℓ : ℝ) + (d : ℝ) / 2 + q) := by
    rw [← factorial_mul_ringChoose_eq_ascPochhammer ((ℓ : ℝ) + (d : ℝ) / 2 + q) k]; congr 2; ring
  have hcomm : (ascPochhammer ℝ k).eval ((ℓ : ℝ) + (d : ℝ) / 2) *
      (ascPochhammer ℝ q).eval ((ℓ : ℝ) + k + (d : ℝ) / 2) =
      (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2) *
      (ascPochhammer ℝ k).eval ((ℓ : ℝ) + (d : ℝ) / 2 + q) := by
    rw [show (ℓ : ℝ) + k + (d : ℝ) / 2 = ((ℓ : ℝ) + (d : ℝ) / 2) + k by ring,
      ← ascPochhammer_eval_add_nat, ← ascPochhammer_eval_add_nat, add_comm k q]
  linear_combination (ascPochhammer ℝ q).eval ((ℓ : ℝ) + k + (d : ℝ) / 2) * h1 + hcomm -
    (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2) * h2

private lemma image_sq_Ioo_zero_one : (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext t; constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  · intro ht
    refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht.1, ?_⟩, Real.sq_sqrt ht.1.le⟩
    rw [Real.sqrt_lt' one_pos]; simpa using ht.2

private lemma injOn_sq_Ioo_zero_one : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo (0 : ℝ) 1) :=
  fun _ hx _ hy h ↦ by simpa [Real.sqrt_sq hx.1.le, Real.sqrt_sq hy.1.le] using congrArg Real.sqrt h

private lemma integral_Ioo_sq_change_of_var {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) :
    ∫ t in Ioo (0 : ℝ) 1, g t = ∫ r in Ioo (0 : ℝ) 1, (2 * r) • g (r ^ 2) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r)
    (fun r _ ↦ by simpa [pow_one] using (hasDerivAt_pow 2 r).hasDerivWithinAt)
    injOn_sq_Ioo_zero_one g
  rw [image_sq_Ioo_zero_one] at h; rw [h]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [abs_of_pos (by linarith [hr.1])]

private lemma integrableOn_Ioo_sq_change_of_var_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) :
    IntegrableOn g (Ioo (0 : ℝ) 1) volume ↔
      IntegrableOn (fun r : ℝ ↦ (2 * r) • g (r ^ 2)) (Ioo (0 : ℝ) 1) volume := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r)
    (fun r _ ↦ by simpa [pow_one] using (hasDerivAt_pow 2 r).hasDerivWithinAt)
    injOn_sq_Ioo_zero_one g
  rw [image_sq_Ioo_zero_one] at h; rw [h]
  exact integrableOn_congr_fun (fun r hr ↦ by rw [abs_of_pos (by linarith [hr.1])])
    measurableSet_Ioo

private lemma iterate_derivative_X_pow (p k : ℕ) :
    derivative^[k] (X ^ p : ℝ[X]) = C ((p.descFactorial k : ℕ) : ℝ) * X ^ (p - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow]
    rcases eq_or_ne (p - k) 0 with h0 | hne
    · have hdesc : p.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, hdesc]; simp
    · rw [← mul_assoc, ← map_mul, show p - k - 1 = p - (k + 1) by omega]
      congr 2; rw [Nat.descFactorial_succ, mul_comm]; push_cast; rfl

end Helpers

section Definitions

/-- The normalization constant $C_{\ell, k} = (-1)^k \sqrt{2\ell + 4k + d}
\binom{\ell + k + (d - 2)/2}{k}$ for the $d$-dimensional radial Zernike polynomial. -/
def radialZernikeNormConst (d ℓ k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ)) *
    Ring.choose ((ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k

/-- Definitional expansion of `Polynomial.radialZernikeNormConst`. -/
theorem radialZernikeNormConst_def (d ℓ k : ℕ) :
    radialZernikeNormConst d ℓ k =
      (-1 : ℝ) ^ k * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ)) *
        Ring.choose ((ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k :=
  (rfl)

/-- The general $d$-dimensional radial Zernike polynomial $R_{\ell, k} \in \mathbb{R}[X]$:
`R_{ℓ, k}(r) = √(2ℓ + 4k + d) * r^ℓ * P_k^{(0, ℓ + d/2 - 1)}(2 r^2 - 1)`. -/
def radialZernikePoly (d ℓ k : ℕ) : ℝ[X] :=
  C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ))) *
    (X ^ ℓ * (jacobiPoly ℝ 0 ((ℓ : ℝ) + (d : ℝ) / 2 - 1) k).comp (C 2 * X ^ 2 - 1))

/-- Definitional expansion of `Polynomial.radialZernikePoly`. -/
theorem radialZernikePoly_def (d ℓ k : ℕ) :
    radialZernikePoly d ℓ k =
      C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ))) *
        (X ^ ℓ * (jacobiPoly ℝ 0 ((ℓ : ℝ) + (d : ℝ) / 2 - 1) k).comp (C 2 * X ^ 2 - 1)) :=
  (rfl)

/-- The monomial-to-Zernike expansion coefficient
$\chi_{\ell, k, p} = \frac{\sqrt{2\ell + 4k + d}}{2p + 2\ell + 2k + d} \binom{p}{k}
\binom{p + \ell + k + (d - 2)/2}{k}^{-1}$. -/
def zernikeMonomialCoeff (d ℓ k p : ℕ) : ℝ :=
  (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ)) /
      (2 * (p : ℝ) + 2 * (ℓ : ℝ) + 2 * (k : ℝ) + (d : ℝ))) *
    (p.choose k : ℝ) *
    (Ring.choose ((p : ℝ) + (ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k)⁻¹

/-- Definitional expansion of `Polynomial.zernikeMonomialCoeff`. -/
theorem zernikeMonomialCoeff_def (d ℓ k p : ℕ) :
    zernikeMonomialCoeff d ℓ k p =
      (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ)) /
          (2 * (p : ℝ) + 2 * (ℓ : ℝ) + 2 * (k : ℝ) + (d : ℝ))) *
        (p.choose k : ℝ) *
        (Ring.choose ((p : ℝ) + (ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k)⁻¹ :=
  (rfl)

/-- Weighted radial measure $r^{d-1}\,\mathrm{d}r$ on $(0, 1]$ associated to
$L^2_{r^{d-1}}([0, 1])$. -/
def radialZernikeMeasure (d : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (r ^ (d - 1))

/-- Definitional expansion of `Polynomial.radialZernikeMeasure`. -/
theorem radialZernikeMeasure_def (d : ℕ) :
    radialZernikeMeasure d =
      (volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (r ^ (d - 1)) :=
  (rfl)

end Definitions

section Representations

@[simp]
theorem radialZernikePoly_zero (d ℓ : ℕ) :
    radialZernikePoly d ℓ 0 = C (Real.sqrt (2 * (ℓ : ℝ) + (d : ℝ))) * X ^ ℓ := by
  simp [radialZernikePoly_def]

theorem radialZernikePoly_zero_zero (d : ℕ) :
    radialZernikePoly d 0 0 = C (Real.sqrt (d : ℝ)) := by
  simp [radialZernikePoly_def]

/-- Reflected Jacobi representation of `radialZernikePoly`:
`R_{ℓ, k}(r) = (-1)^k √(2ℓ + 4k + d) * r^ℓ * P_k^{(ℓ + d/2 - 1, 0)}(1 - 2 r^2)`. -/
theorem radialZernikePoly_eq_jacobiPoly_comp_one_sub (d ℓ k : ℕ) :
    radialZernikePoly d ℓ k =
      C ((-1 : ℝ) ^ k * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ))) *
        (X ^ ℓ * (jacobiPoly ℝ ((ℓ : ℝ) + (d : ℝ) / 2 - 1) 0 k).comp (1 - C 2 * X ^ 2)) := by
  have href := congrArg (fun q : ℝ[X] ↦ q.comp (1 - C 2 * X ^ 2))
    (jacobiPoly_comp_neg_X ℝ 0 ((ℓ : ℝ) + (d : ℝ) / 2 - 1) k)
  rw [comp_assoc, neg_comp, X_comp, neg_sub, mul_comp, C_comp] at href
  rw [radialZernikePoly_def, href, map_mul]; ring

/-- Terminating Gauss hypergeometric `₂F₁` representation of `radialZernikePoly` for `0 < d`:
`R_{ℓ, k}(r) = C_{ℓ, k} r^ℓ ₂F₁(-k, ℓ + k + d/2; ℓ + d/2; r^2)`. -/
theorem eval_radialZernikePoly_eq_ordinaryHypergeometric {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) (r : ℝ) :
    (radialZernikePoly d ℓ k).eval r =
      radialZernikeNormConst d ℓ k * r ^ ℓ *
        ordinaryHypergeometric (-(k : ℝ)) ((ℓ : ℝ) + (k : ℝ) + (d : ℝ) / 2)
          ((ℓ : ℝ) + (d : ℝ) / 2) (r ^ 2) := by
  rw [radialZernikePoly_eq_jacobiPoly_comp_one_sub]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_sub, eval_one]
  have hα : ∀ j < k, ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 1 + (j : ℝ) ≠ 0 := fun j _ ↦ by
    linarith [zernike_param_pos hd ℓ, Nat.cast_nonneg (α := ℝ) j]
  rw [jacobiPoly_eval_eq_ordinaryHypergeometric ((ℓ : ℝ) + (d : ℝ) / 2 - 1) 0 k hα (1 - 2 * r ^ 2),
    show (k : ℝ) + ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 0 + 1 =
      (ℓ : ℝ) + (k : ℝ) + (d : ℝ) / 2 by ring,
    show ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 1 = (ℓ : ℝ) + (d : ℝ) / 2 by ring,
    show (1 - (1 - 2 * r ^ 2)) / 2 = r ^ 2 by ring,
    show ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + (k : ℝ) =
      (ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2 by ring,
    radialZernikeNormConst_def]
  ring

/-- Explicit Pochhammer monomial sum for `radialZernikePoly` (`0 < d`):
`R_{ℓ, k}(X) = C_{ℓ, k} ∑_{q=0}^k (-1)^q C(k, q) ((ℓ+k+d/2)_q / (ℓ+d/2)_q) X^{ℓ+2q}`. -/
theorem radialZernikePoly_eq_sum_pochhammer {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) :
    radialZernikePoly d ℓ k =
      C (radialZernikeNormConst d ℓ k) *
        ∑ q ∈ range (k + 1),
          C ((-1 : ℝ) ^ q * (k.choose q : ℝ) *
              (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (k : ℝ) + (d : ℝ) / 2) /
              (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2)) *
            X ^ (ℓ + 2 * q) := by
  rw [radialZernikePoly_eq_jacobiPoly_comp_one_sub, jacobiPoly_eq_sum_sub_one, sum_comp, mul_sum,
    mul_sum, mul_sum]
  refine sum_congr rfl fun q hq ↦ ?_
  have hqk : q ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hq)
  rw [mul_comp, C_comp, pow_comp, zernike_sub_one_half_comp, neg_pow (X ^ 2 : ℝ[X]),
    show (-1 : ℝ[X]) = C (-1) by simp, ← map_pow, ← pow_mul,
    zernike_pochhammer_term_eq hd ℓ k q hqk, radialZernikeNormConst_def, pow_add]
  calc C ((-1 : ℝ) ^ k * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ))) *
        (X ^ ℓ *
          (C (Ring.choose ((ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k * (k.choose q : ℝ) *
              (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (k : ℝ) + (d : ℝ) / 2) /
              (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2)) *
            (C ((-1 : ℝ) ^ q) * X ^ (2 * q))))
      = (C ((-1 : ℝ) ^ k * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ))) *
          C (Ring.choose ((ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k * (k.choose q : ℝ) *
            (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (k : ℝ) + (d : ℝ) / 2) /
            (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2)) *
          C ((-1 : ℝ) ^ q)) * (X ^ ℓ * X ^ (2 * q)) := by ring
    _ = (C ((-1 : ℝ) ^ k * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ)) *
            Ring.choose ((ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k) *
          C ((-1 : ℝ) ^ q * (k.choose q : ℝ) *
            (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (k : ℝ) + (d : ℝ) / 2) /
            (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2))) *
          (X ^ ℓ * X ^ (2 * q)) := by rw [← map_mul, ← map_mul, ← map_mul]; congr 2; ring
    _ = _ := by ring

/-- Explicit binomial monomial sum for `radialZernikePoly` (`0 < d`):
`R_{ℓ, k}(X) = √(2ℓ + 4k + d) ∑_{s=0}^k (-1)^s C(k, s)
  * C(ℓ + 2k - s + (d - 2)/2, k) X^{ℓ + 2k - 2s}`. -/
theorem radialZernikePoly_eq_sum_choose {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) :
    radialZernikePoly d ℓ k =
      C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ))) *
        ∑ s ∈ range (k + 1),
          C ((-1 : ℝ) ^ s * (k.choose s : ℝ) *
              Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + ((d : ℝ) - 2) / 2) k) *
            X ^ (ℓ + 2 * k - 2 * s) := by
  rw [radialZernikePoly_eq_sum_pochhammer hd ℓ k, ← sum_range_reflect _ (k + 1), mul_sum, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hs)
  rw [show k + 1 - 1 - s = k - s by omega, show ℓ + 2 * (k - s) = ℓ + 2 * k - 2 * s by omega,
    Nat.choose_symm hsk, radialZernikeNormConst_def]
  have hre := zernike_choose_rearrange hd ℓ k (k - s)
  rw [Nat.cast_sub hsk, show (ℓ : ℝ) + (k : ℝ) + ((k : ℝ) - (s : ℝ)) + ((d : ℝ) - 2) / 2 =
      (ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + ((d : ℝ) - 2) / 2 by ring] at hre
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - s) = (-1 : ℝ) ^ s := by
    simpa [Nat.sub_sub_self hsk] using neg_one_pow_add_eq_sub (k := k) (q := k - s) (Nat.sub_le k s)
  rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
  congr 1; congr 1
  calc (-1 : ℝ) ^ k * Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ)) *
        Ring.choose ((ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k *
        ((-1 : ℝ) ^ (k - s) * (k.choose s : ℝ) *
          (ascPochhammer ℝ (k - s)).eval ((ℓ : ℝ) + (k : ℝ) + (d : ℝ) / 2) /
          (ascPochhammer ℝ (k - s)).eval ((ℓ : ℝ) + (d : ℝ) / 2))
      = Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ)) *
          (((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - s)) * (k.choose s : ℝ) *
            (Ring.choose ((ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k *
              (ascPochhammer ℝ (k - s)).eval ((ℓ : ℝ) + (k : ℝ) + (d : ℝ) / 2) /
              (ascPochhammer ℝ (k - s)).eval ((ℓ : ℝ) + (d : ℝ) / 2))) := by ring
    _ = _ := by rw [hsign, hre]

/-- Classical two-dimensional ($d = 2$) binomial expansion of `radialZernikePoly`. -/
theorem radialZernikePoly_two_eq_sum_choose (ℓ k : ℕ) :
    radialZernikePoly 2 ℓ k =
      C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 2)) *
        ∑ s ∈ range (k + 1),
          C ((-1 : ℝ) ^ s * (k.choose s : ℝ) * ((ℓ + 2 * k - s).choose k : ℝ)) *
            X ^ (ℓ + 2 * k - 2 * s) := by
  rw [radialZernikePoly_eq_sum_choose (by norm_num : 0 < 2) ℓ k]
  simp only [Nat.cast_ofNat]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hs)
  have hcast : (ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + ((2 : ℝ) - 2) / 2 =
      ((ℓ + 2 * k - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : s ≤ ℓ + 2 * k), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [hcast, Ring.choose_natCast]

/-- Alternative classical two-dimensional ($d = 2$) binomial expansion of `radialZernikePoly`:
`R_{ℓ, k}(X) = √(2ℓ + 4k + 2) ∑_{s=0}^k (-1)^s C(ℓ+2k-s, s) C(ℓ+2k-2s, k-s) X^{ℓ+2k-2s}`. -/
theorem radialZernikePoly_two_eq_sum_choose_alt (ℓ k : ℕ) :
    radialZernikePoly 2 ℓ k =
      C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 2)) *
        ∑ s ∈ range (k + 1),
          C ((-1 : ℝ) ^ s * ((ℓ + 2 * k - s).choose s : ℝ) *
              ((ℓ + 2 * k - 2 * s).choose (k - s) : ℝ)) *
            X ^ (ℓ + 2 * k - 2 * s) := by
  rw [radialZernikePoly_two_eq_sum_choose]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hs)
  have hnat : (ℓ + 2 * k - s).choose k * k.choose s =
      (ℓ + 2 * k - s).choose s * (ℓ + 2 * k - 2 * s).choose (k - s) := by
    simpa [show ℓ + 2 * k - s - s = ℓ + 2 * k - 2 * s by omega] using
      Nat.choose_mul (n := ℓ + 2 * k - s) (k := k) (s := s) hsk
  have hreal : (k.choose s : ℝ) * ((ℓ + 2 * k - s).choose k : ℝ) =
      ((ℓ + 2 * k - s).choose s : ℝ) * ((ℓ + 2 * k - 2 * s).choose (k - s) : ℝ) := by
    rw [mul_comm]; exact_mod_cast hnat
  congr 2; linear_combination (-1 : ℝ) ^ s * hreal

/-- Three-dimensional ($d = 3$) binomial expansion of `radialZernikePoly`. -/
theorem radialZernikePoly_three_eq_sum_choose (ℓ k : ℕ) :
    radialZernikePoly 3 ℓ k =
      C (Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + 3)) *
        ∑ s ∈ range (k + 1),
          C ((-1 : ℝ) ^ s * (k.choose s : ℝ) *
              Ring.choose ((ℓ : ℝ) + 2 * (k : ℝ) - (s : ℝ) + 1 / 2) k) *
            X ^ (ℓ + 2 * k - 2 * s) := by
  rw [radialZernikePoly_eq_sum_choose (by norm_num : 0 < 3) ℓ k]; norm_num

end Representations

section BoundaryAndDegree

/-- Boundary evaluation at $r = 1$: $R_{\ell, k}(1) = \sqrt{2\ell + 4k + d}$. -/
@[simp]
theorem eval_one_radialZernikePoly (d ℓ k : ℕ) :
    (radialZernikePoly d ℓ k).eval 1 = Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ)) := by
  rw [radialZernikePoly_def]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_sub, eval_one, one_pow, mul_one,
    one_mul]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, eval_one_jacobiPoly, zero_add, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one, mul_one]

/-- Strict boundary positivity $R_{\ell, k}(1) > 0$ for `0 < d`. -/
theorem eval_one_radialZernikePoly_pos {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) :
    0 < (radialZernikePoly d ℓ k).eval 1 := by
  rw [eval_one_radialZernikePoly]; exact Real.sqrt_pos.mpr (zernike_norm_radicand_pos hd ℓ k)

/-- Origin value at $\ell = 0$: $R_{0, k}(0) = C_{0, k}$. -/
@[simp]
theorem eval_zero_radialZernikePoly_zero (d k : ℕ) :
    (radialZernikePoly d 0 k).eval 0 = radialZernikeNormConst d 0 k := by
  rw [radialZernikePoly_eq_jacobiPoly_comp_one_sub, radialZernikeNormConst_def]
  simp only [pow_zero, one_mul, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_pow, eval_X,
    zero_pow two_ne_zero, mul_zero, sub_zero, eval_one_jacobiPoly, Nat.cast_zero, zero_add]
  congr 2; ring

/-- Origin vanishing for $\ell > 0$: $R_{\ell, k}(0) = 0$. -/
theorem eval_zero_radialZernikePoly_of_pos (d : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) :
    (radialZernikePoly d ℓ k).eval 0 = 0 := by
  rw [radialZernikePoly_def]; simp [zero_pow hℓ.ne']

/-- Nonvanishing of `radialZernikeNormConst d ℓ k` for `0 < d`. -/
theorem radialZernikeNormConst_ne_zero {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) :
    radialZernikeNormConst d ℓ k ≠ 0 := by
  rw [radialZernikeNormConst_def]
  have hch : 0 < Ring.choose ((ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k := by
    rw [show (ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2 =
      ((ℓ : ℝ) + (d : ℝ) / 2) + (k : ℝ) - 1 by ring]
    exact ringChoose_add_sub_one_pos (zernike_param_pos hd ℓ) k
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero k (by norm_num))
      (Real.sqrt_pos.mpr (zernike_norm_radicand_pos hd ℓ k)).ne')
    hch.ne'

/-- Comparison $R_{\ell, k}(1) \le |C_{\ell, k}|$ for $d \ge 2$. -/
theorem abs_radialZernikeNormConst_ge_eval_one {d : ℕ} (hd : 2 ≤ d) (ℓ k : ℕ) :
    (radialZernikePoly d ℓ k).eval 1 ≤ |radialZernikeNormConst d ℓ k| := by
  rw [eval_one_radialZernikePoly, radialZernikeNormConst_def, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hge1 : (1 : ℝ) ≤ Ring.choose ((ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2) k := by
    rw [show (ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2 =
      ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) + (k : ℝ) by ring]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact ringChoose_ge_one_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) k
  rw [abs_of_nonneg (by linarith)]
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hge1

/-- **Szegő endpoint maximum bound for classical Jacobi polynomials** on $[-1, 1]$ when
$\max(\alpha, \beta) \ge -1/2$ and $\alpha, \beta > -1$:
$$|P_n^{(\alpha, \beta)}(x)| \le \binom{n + \max(\alpha, \beta)}{n}
  = \max\bigl(|P_n^{(\alpha, \beta)}(1)|,\, |P_n^{(\alpha, \beta)}(-1)|\bigr).$$ -/
theorem abs_jacobiPoly_le_choose_max {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hmax : -1 / 2 ≤ max α β) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(jacobiPoly ℝ α β n).eval x| ≤ Ring.choose ((n : ℝ) + max α β) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [jacobiPoly_zero]
  wlog hβα : β ≤ α generalizing α β x
  · push Not at hβα
    have key := @this β α hβ hα (by rwa [max_comm]) (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      hβα.le
    rw [jacobiPoly_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at key
    rwa [max_comm]
  rw [max_eq_left hβα] at hmax ⊢
  have hα_pos : 0 < Ring.choose (α + (n : ℝ)) n := by
    rw [show α + (n : ℝ) = (α + 1) + (n : ℝ) - 1 by ring]
    exact ringChoose_add_sub_one_pos (by linarith) n
  let P := jacobiPoly ℝ α β n
  let lam : ℝ := (n : ℝ) * ((n : ℝ) + α + β + 1)
  have hlam_pos : 0 < lam := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    exact mul_pos (by linarith) (by linarith)
  let V : ℝ → ℝ := fun t ↦ (P.eval t) ^ 2 + (1 - t ^ 2) / lam * (P.derivative.eval t) ^ 2
  have hV_deriv : ∀ t : ℝ, HasDerivAt V
      ((2 / lam) * ((α + β + 1) * t + (α - β)) * (P.derivative.eval t) ^ 2) t := by
    intro t
    have hd1 : HasDerivAt (fun s ↦ (P.eval s) ^ 2) (2 * P.eval t * P.derivative.eval t) t := by
      have h := (hasDerivAt_pow 2 (P.eval t)).comp t (P.hasDerivAt t)
      rw [Function.comp_def] at h
      exact h.congr_deriv (by rw [pow_one]; ring)
    have hd2 : HasDerivAt (fun s ↦ (1 - s ^ 2) / lam) (-2 * t / lam) t := by
      simpa [pow_one, mul_comm, neg_div] using
        ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).div_const lam
    have hd3 : HasDerivAt (fun s ↦ (P.derivative.eval s) ^ 2)
        (2 * P.derivative.eval t * P.derivative.derivative.eval t) t := by
      have h := (hasDerivAt_pow 2 (P.derivative.eval t)).comp t (P.derivative.hasDerivAt t)
      rw [Function.comp_def] at h
      exact h.congr_deriv (by rw [pow_one]; ring)
    have hode : (1 - t ^ 2) * P.derivative.derivative.eval t +
        ((β - α) - (α + β + 2) * t) * P.derivative.eval t + lam * P.eval t = 0 := by
      simpa [P, lam, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
        using congrArg (eval t) (jacobiPoly_ode ℝ α β n)
    refine (hd1.add (hd2.mul hd3)).congr_deriv ?_
    have hderiv_eq : 2 * P.eval t * P.derivative.eval t +
        (-2 * t / lam * (P.derivative.eval t) ^ 2 +
          (1 - t ^ 2) / lam * (2 * P.derivative.eval t * P.derivative.derivative.eval t)) -
        2 / lam * ((α + β + 1) * t + (α - β)) * (P.derivative.eval t) ^ 2 =
        (2 / lam) * P.derivative.eval t *
          ((1 - t ^ 2) * P.derivative.derivative.eval t +
            ((β - α) - (α + β + 2) * t) * P.derivative.eval t + lam * P.eval t) := by
      field_simp [hlam_pos.ne']
      ring
    rw [hode, mul_zero] at hderiv_eq
    exact sub_eq_zero.mp hderiv_eq
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun t ↦ (hV_deriv t).continuousAt
  have hVx_le : (P.eval x) ^ 2 ≤ V x :=
    le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (by nlinarith [hx.1, hx.2]) hlam_pos.le) (sq_nonneg _))
  have hend_le : V (-1) ≤ V 1 := by
    simp only [V, one_pow, neg_sq, sub_self, zero_div, zero_mul, add_zero, P,
      eval_neg_one_jacobiPoly, eval_one_jacobiPoly, mul_pow]
    rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
    have hβ_pos : 0 < Ring.choose (β + (n : ℝ)) n := by
      rw [show β + (n : ℝ) = (β + 1) + (n : ℝ) - 1 by ring]
      exact ringChoose_add_sub_one_pos (by linarith) n
    exact pow_le_pow_left₀ hβ_pos.le (ringChoose_mono_of_gt_neg_one hβ hβα n) 2
  have hVx_top : V x ≤ V 1 := by
    rcases eq_or_ne (α + β + 1) 0 with hzero | hne
    · refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1) hV_cont.continuousOn
        (fun t _ ↦ (hV_deriv t).differentiableAt.differentiableWithinAt) (fun t _ ↦ ?_)
        hx (right_mem_Icc.mpr (by norm_num)) hx.2
      rw [(hV_deriv t).deriv, hzero, zero_mul, zero_add]
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hβα)) (sq_nonneg _)
    · let t₀ : ℝ := -(α - β) / (α + β + 1)
      have ht₀_eq : (α + β + 1) * t₀ + (α - β) = 0 := by dsimp only [t₀]; field_simp [hne]; ring
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have ht₀_ge1 : 1 ≤ t₀ := by dsimp only [t₀]; rw [le_div_iff_of_neg hneg]; linarith
        refine monotoneOn_of_deriv_nonneg (convex_Iic t₀) hV_cont.continuousOn
          (fun t _ ↦ (hV_deriv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
          (hx.2.trans ht₀_ge1) ht₀_ge1 hx.2
        have ht' : t ≤ t₀ := interior_subset ht
        rw [(hV_deriv t).deriv]
        exact mul_nonneg (mul_nonneg (by positivity) (by nlinarith [ht₀_eq])) (sq_nonneg _)
      · rcases le_total t₀ x with ht₀x | hxt₀
        · have ht₀1 : t₀ ≤ 1 := by rw [div_le_one hpos]; linarith
          refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) hV_cont.continuousOn
            (fun t _ ↦ (hV_deriv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
            ht₀x ht₀1 hx.2
          have ht' : t₀ ≤ t := interior_subset ht
          rw [(hV_deriv t).deriv]
          exact mul_nonneg (mul_nonneg (by positivity) (by nlinarith [ht₀_eq])) (sq_nonneg _)
        · refine (antitoneOn_of_deriv_nonpos (convex_Iic t₀) hV_cont.continuousOn
            (fun t _ ↦ (hV_deriv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
            (hx.1.trans hxt₀) hxt₀ hx.1).trans hend_le
          have ht' : t ≤ t₀ := interior_subset ht
          rw [(hV_deriv t).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [ht₀_eq])) (sq_nonneg _)
  have hsq : (P.eval x) ^ 2 ≤ (P.eval 1) ^ 2 := hVx_le.trans (hVx_top.trans_eq (by simp [V]))
  have habs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, eval_one_jacobiPoly, abs_of_pos hα_pos,
    add_comm] at habs
  exact habs

/-- **Uniform bound on $[0, 1]$ for radial Zernike polynomials** whenever $2\ell + d \ge 2$
(in particular for every $d \ge 2$ and all $\ell, k \in \mathbb{N}$):
$$|R_{\ell, k}(r)| \le |C_{\ell, k}| \quad (r \in [0, 1]).$$ -/
theorem abs_eval_radialZernikePoly_le_abs_radialZernikeNormConst {d ℓ : ℕ}
    (hdℓ : 2 ≤ 2 * ℓ + d) (k : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |(radialZernikePoly d ℓ k).eval r| ≤ |radialZernikeNormConst d ℓ k| := by
  have hα0 : (0 : ℝ) ≤ (ℓ : ℝ) + (d : ℝ) / 2 - 1 := by
    have : (2 : ℝ) ≤ 2 * (ℓ : ℝ) + (d : ℝ) := by exact_mod_cast hdℓ
    linarith
  have hx : 1 - 2 * r ^ 2 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1]⟩
  have hjac := abs_jacobiPoly_le_choose_max (α := (ℓ : ℝ) + (d : ℝ) / 2 - 1) (β := 0)
    (by linarith) (by norm_num) (by rw [max_eq_left hα0]; linarith) k hx
  rw [max_eq_left hα0] at hjac
  rw [radialZernikePoly_eq_jacobiPoly_comp_one_sub]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_sub, eval_one, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hr.1]
  have hrℓ : r ^ ℓ ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hch_nn : 0 ≤ Ring.choose ((k : ℝ) + ((ℓ : ℝ) + (d : ℝ) / 2 - 1)) k :=
    (abs_nonneg _).trans hjac
  rw [radialZernikeNormConst_def, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),
    show (ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2 = (k : ℝ) + ((ℓ : ℝ) + (d : ℝ) / 2 - 1) by ring,
    abs_of_nonneg hch_nn]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  simpa using mul_le_mul hrℓ hjac (abs_nonneg _) zero_le_one

/-- Exact derivative of `radialZernikePoly d ℓ k` at $r = 1$:
`R_{ℓ, k}'(1) = √(2ℓ + 4k + d) * (ℓ + 2 k (k + ℓ + d/2))`. -/
theorem deriv_radialZernikePoly_at_one (d ℓ k : ℕ) :
    deriv (fun r : ℝ ↦ (radialZernikePoly d ℓ k).eval r) 1 =
      Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ)) *
        ((ℓ : ℝ) + 2 * (k : ℝ) * ((k : ℝ) + (ℓ : ℝ) + (d : ℝ) / 2)) := by
  rw [Polynomial.deriv, radialZernikePoly_def, derivative_C_mul, derivative_mul, derivative_X_pow,
    derivative_comp, derivative_sub, derivative_C_mul, derivative_X_pow, derivative_one]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_sub, eval_one, one_pow,
    mul_one, sub_zero]
  rw [show (2 : ℝ) - 1 = 1 by norm_num]
  cases k with
  | zero => simp [jacobiPoly_zero]
  | succ m =>
    rw [derivative_jacobiPoly_succ, eval_mul, eval_C, eval_one_jacobiPoly, eval_one_jacobiPoly]
    have hch1 : Ring.choose ((0 : ℝ) + ((m + 1 : ℕ) : ℝ)) (m + 1) = 1 := by
      rw [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
    have hch2 : Ring.choose ((0 : ℝ) + 1 + (m : ℝ)) m = (m : ℝ) + 1 := by
      rw [show (0 : ℝ) + 1 + (m : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast,
        Nat.choose_succ_self_right]
      push_cast; rfl
    rw [hch1, hch2]; push_cast; ring

/-- Strict positivity of the boundary derivative $R_{\ell, k}'(1) > 0$ for `0 < d` whenever
$(\ell, k) \neq (0, 0)$. -/
theorem deriv_radialZernikePoly_at_one_pos {d : ℕ} (hd : 0 < d) {ℓ k : ℕ}
    (h : ℓ ≠ 0 ∨ k ≠ 0) :
    0 < deriv (fun r : ℝ ↦ (radialZernikePoly d ℓ k).eval r) 1 := by
  rw [deriv_radialZernikePoly_at_one]
  refine mul_pos (Real.sqrt_pos.mpr (zernike_norm_radicand_pos hd ℓ k)) ?_
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rcases h with hℓ | hk
  · nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hℓ), Nat.cast_nonneg (α := ℝ) k]
  · nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hk), Nat.cast_nonneg (α := ℝ) ℓ]

/-- Exact degree of `radialZernikePoly d ℓ k` in `WithBot ℕ` for `0 < d`. -/
theorem degree_radialZernikePoly {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) :
    (radialZernikePoly d ℓ k).degree = ((ℓ + 2 * k : ℕ) : WithBot ℕ) := by
  have hc_ne := (Real.sqrt_pos.mpr (zernike_norm_radicand_pos hd ℓ k)).ne'
  have hP_deg := natDegree_jacobiPoly_of_gt_neg_one (by norm_num : (-1 : ℝ) < 0)
    (zernike_beta_gt_neg_one hd ℓ) k
  have hP_ne := jacobiPoly_ne_zero_of_gt_neg_one (by norm_num : (-1 : ℝ) < 0)
    ((ℓ : ℝ) + (d : ℝ) / 2 - 1) k
  have hY_deg : (C (2 : ℝ) * X ^ 2 - 1).natDegree = 2 := by compute_degree!
  have hY_ne : (C (2 : ℝ) * X ^ 2 - 1 : ℝ[X]) ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; norm_num at this
  have hcomp_deg :
      ((jacobiPoly ℝ 0 ((ℓ : ℝ) + (d : ℝ) / 2 - 1) k).comp (C 2 * X ^ 2 - 1)).degree =
        ((2 * k : ℕ) : WithBot ℕ) := by
    have hY_pos : 0 < (C (2 : ℝ) * X ^ 2 - 1).degree := by
      rw [degree_eq_natDegree hY_ne, hY_deg]; exact WithBot.coe_lt_coe.mpr zero_lt_two
    rw [degree_comp hY_pos, degree_eq_natDegree hP_ne, degree_eq_natDegree hY_ne, hY_deg, hP_deg]
    norm_cast; rw [mul_comm]
  rw [radialZernikePoly_def, degree_C_mul hc_ne, degree_mul, degree_X_pow, hcomp_deg]; norm_cast

/-- Exact natural degree `natDegree (radialZernikePoly d ℓ k) = ℓ + 2 * k` for `0 < d`. -/
theorem natDegree_radialZernikePoly {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) :
    (radialZernikePoly d ℓ k).natDegree = ℓ + 2 * k :=
  natDegree_eq_of_degree_eq_some (degree_radialZernikePoly hd ℓ k)

/-- Nonvanishing of `radialZernikePoly d ℓ k` for `0 < d`. -/
theorem radialZernikePoly_ne_zero {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) :
    radialZernikePoly d ℓ k ≠ 0 := by
  intro h0; have := eval_one_radialZernikePoly_pos hd ℓ k; rw [h0, eval_zero] at this
  exact lt_irrefl 0 this

end BoundaryAndDegree

section DifferentialEquations

/-- **Polynomial radial Zernike differential equation** in $\mathbb{R}[X]$:
for all $d, \ell, k \in \mathbb{N}$,
`X^2 (1 - X^2) R'' + X ((d - 1) - (d + 1) X^2) R'
  + (-ℓ(ℓ + d - 2) + (ℓ + 2k)(ℓ + 2k + d) X^2) R = 0`. -/
theorem radialZernikePoly_ode (d ℓ k : ℕ) :
    let R := radialZernikePoly d ℓ k
    X ^ 2 * (1 - X ^ 2) * R.derivative.derivative +
      X * (C ((d : ℝ) - 1) - C ((d : ℝ) + 1) * X ^ 2) * R.derivative +
      (C (-((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 2))) +
        C (((ℓ : ℝ) + 2 * (k : ℝ)) * ((ℓ : ℝ) + 2 * (k : ℝ) + (d : ℝ))) * X ^ 2) * R = 0 := by
  intro R
  set c : ℝ := Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ))
  have hQ := X_pow_mul_jacobiPoly_comp_two_mul_sq_sub_one_ode (K := ℝ) 0
    ((ℓ : ℝ) + (d : ℝ) / 2 - 1) k ℓ
  rw [show 2 * ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 1 - 2 * (ℓ : ℝ) = (d : ℝ) - 1 by ring,
    show 2 * (0 : ℝ) + 2 * ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 3 - 2 * (ℓ : ℝ) = (d : ℝ) + 1 by ring,
    show (ℓ : ℝ) * ((ℓ : ℝ) - 2 * ((ℓ : ℝ) + (d : ℝ) / 2 - 1)) =
      -((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 2)) by ring,
    show 4 * (k : ℝ) * ((k : ℝ) + 0 + ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 1) +
      (ℓ : ℝ) * (2 * 0 + 2 * ((ℓ : ℝ) + (d : ℝ) / 2 - 1) + 2 - (ℓ : ℝ)) =
      ((ℓ : ℝ) + 2 * (k : ℝ)) * ((ℓ : ℝ) + 2 * (k : ℝ) + (d : ℝ)) by ring] at hQ
  have hmul := congrArg (C c * ·) hQ; rw [mul_zero] at hmul
  dsimp only [R]; rw [radialZernikePoly_def, derivative_C_mul, derivative_C_mul]
  linear_combination hmul

/-- **Real calculus radial Zernike differential equation**: for all $d, \ell, k \in \mathbb{N}$
and $r \in \mathbb{R}$, $R(r) = R_{\ell, k}(r)$ satisfies
`r^2 (1 - r^2) R''(r) + r ((d - 1) - (d + 1) r^2) R'(r)
  + (-ℓ(ℓ + d - 2) + (ℓ + 2k)(ℓ + 2k + d) r^2) R(r) = 0`. -/
theorem deriv_radialZernikePoly_ode (d ℓ k : ℕ) (r : ℝ) :
    let u : ℝ → ℝ := fun s ↦ (radialZernikePoly d ℓ k).eval s
    r ^ 2 * (1 - r ^ 2) * deriv (deriv u) r +
      r * (((d : ℝ) - 1) - ((d : ℝ) + 1) * r ^ 2) * deriv u r +
      (-((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 2)) +
        ((ℓ : ℝ) + 2 * (k : ℝ)) * ((ℓ : ℝ) + 2 * (k : ℝ) + (d : ℝ)) * r ^ 2) * u r = 0 := by
  intro u
  have hdu : deriv u = fun s ↦ (radialZernikePoly d ℓ k).derivative.eval s := by
    ext s; exact (radialZernikePoly d ℓ k).deriv
  have hddu : deriv (deriv u) r = (radialZernikePoly d ℓ k).derivative.derivative.eval r := by
    rw [hdu]; exact (radialZernikePoly d ℓ k).derivative.deriv
  rw [hddu, hdu]
  simpa only [u, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero]
    using congrArg (eval r) (radialZernikePoly_ode d ℓ k)

/-- **Sturm–Liouville form of the radial Zernike ODE** for $d \ge 1$ and $r > 0$:
$$\frac{\mathrm{d}}{\mathrm{d}r}\bigl(r^{d-1}(1 - r^2) R_{\ell, k}'(r)\bigr)
  - \ell(\ell + d - 2) r^{d-3} R_{\ell, k}(r)
  = -(\ell + 2k)(\ell + 2k + d) r^{d-1} R_{\ell, k}(r).$$ -/
theorem deriv_radialZernikePoly_sturmLiouville_ode {d : ℕ} (hd : 0 < d) (ℓ k : ℕ) {r : ℝ}
    (hr : 0 < r) :
    let u : ℝ → ℝ := fun s ↦ (radialZernikePoly d ℓ k).eval s
    deriv (fun s ↦ s ^ (d - 1) * (1 - s ^ 2) * deriv u s) r -
      (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 2) * r ^ ((d : ℝ) - 3) * u r =
      -(((ℓ : ℝ) + 2 * (k : ℝ)) * ((ℓ : ℝ) + 2 * (k : ℝ) + (d : ℝ))) *
        r ^ (d - 1) * u r := by
  intro u
  set P := radialZernikePoly d ℓ k
  have hdu : deriv u = fun s ↦ P.derivative.eval s := by ext s; exact P.deriv
  have hprod : HasDerivAt (fun s : ℝ ↦ s ^ (d - 1) * (1 - s ^ 2) * deriv u s)
      (((((d - 1 : ℕ) : ℝ) * r ^ (d - 1 - 1)) * (1 - r ^ 2) + r ^ (d - 1) * (-2 * r)) *
        P.derivative.eval r + r ^ (d - 1) * (1 - r ^ 2) * P.derivative.derivative.eval r) r := by
    rw [hdu]
    exact ((hasDerivAt_pow (d - 1) r).mul
      (by simpa [pow_one, mul_comm] using (hasDerivAt_pow 2 r).const_sub (1 : ℝ))).mul
      (P.derivative.hasDerivAt r)
  rw [hprod.deriv]
  have hode : r ^ 2 * (1 - r ^ 2) * P.derivative.derivative.eval r +
      r * (((d : ℝ) - 1) - ((d : ℝ) + 1) * r ^ 2) * P.derivative.eval r +
      (-((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 2)) +
        ((ℓ : ℝ) + 2 * (k : ℝ)) * ((ℓ : ℝ) + 2 * (k : ℝ) + (d : ℝ)) * r ^ 2) * P.eval r = 0 := by
    simpa only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero]
      using congrArg (eval r) (radialZernikePoly_ode d ℓ k)
  have hrpow1 : r ^ ((d : ℝ) - 3) * r ^ 2 = r ^ (d - 1) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr, ← Real.rpow_natCast r (d - 1),
      Nat.cast_sub hd, Nat.cast_one]; congr 1; ring
  have hrpow2 : ((d - 1 : ℕ) : ℝ) * r ^ (d - 1 - 1) * r = ((d : ℝ) - 1) * r ^ (d - 1) := by
    rcases d with _ | _ | d'
    · omega
    · simp
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, mul_assoc, ← pow_succ, Nat.cast_succ]
      push_cast; ring
  refine mul_right_cancel₀ (pow_ne_zero 2 hr.ne') ?_
  dsimp only [u]
  linear_combination r ^ (d - 1) * hode +
    r * (1 - r ^ 2) * P.derivative.eval r * hrpow2 -
    (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 2) * P.eval r * hrpow1

end DifferentialEquations

section OrthogonalityAndBasis

private lemma measurable_radialWeight (d : ℕ) : Measurable (fun r : ℝ ↦ r ^ (d - 1)) :=
  (continuous_pow (d - 1)).measurable

/-- The radial Zernike measure $r^{d-1}\,\mathrm{d}r$ on $(0, 1]$ is finite for all
$d \in \mathbb{N}$. -/
instance isFiniteMeasure_radialZernikeMeasure (d : ℕ) :
    IsFiniteMeasure (radialZernikeMeasure d) := by
  rw [radialZernikeMeasure_def]
  refine isFiniteMeasure_withDensity ?_
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1)) (Ioc (0 : ℝ) 1) volume :=
    ((continuous_pow (d - 1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_) hint.2).ne
  rw [Real.eNorm_eq_ofReal (pow_nonneg hr.1.le (d - 1))]

/-- Almost-everywhere equivalence between `radialZernikeMeasure d` and Lebesgue measure on
$(0, 1)$. -/
theorem ae_radialZernikeMeasure_iff_ae_Ioo (d : ℕ) {p : ℝ → Prop} :
    (∀ᵐ r ∂(radialZernikeMeasure d), p r) ↔ ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)), p r := by
  rw [radialZernikeMeasure_def, ae_withDensity_iff (measurable_radialWeight d).ennreal_ofReal,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hr _ ↦ hr⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with r hr hrIoo
  exact hr (ENNReal.ofReal_pos.mpr (pow_pos hrIoo.1 (d - 1))).ne'

/-- Characterization of `MemLp f 2 (radialZernikeMeasure d)` as weighted square-integrability
on $(0, 1)$. -/
theorem memLp_two_radialZernikeMeasure_iff (d : ℕ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp f 2 (radialZernikeMeasure d) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * f r ^ 2) (Ioo (0 : ℝ) 1) volume := by
  have hmeas : AEStronglyMeasurable f (radialZernikeMeasure d) := by
    rw [radialZernikeMeasure_def, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq hmeas, radialZernikeMeasure_def,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  change Integrable (fun r ↦ f r ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        fun r ↦ ((Real.toNNReal (r ^ (d - 1)) : NNReal) : ENNReal)) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀
      (measurable_radialWeight d).real_toNNReal.aemeasurable]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (pow_pos hr.1 (d - 1)).le, smul_eq_mul]

/-- Bochner integral against `radialZernikeMeasure d` equals the weighted interval integral on
`[0, 1]`. -/
theorem integral_radialZernikeMeasure_eq_intervalIntegral (d : ℕ) (f : ℝ → ℝ) :
    ∫ r, f r ∂(radialZernikeMeasure d) = ∫ r in (0 : ℝ)..1, r ^ (d - 1) * f r := by
  rw [radialZernikeMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_radialWeight d).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
    rw [ENNReal.toReal_ofReal (pow_nonneg hr.1.le (d - 1)), smul_eq_mul]

private lemma rpow_sq_mul_self_eq_pow {r : ℝ} (hr : 0 < r) {s : ℝ} {n : ℕ}
    (hsn : 2 * s + 1 = (n : ℝ)) :
    (r ^ 2) ^ s * r = r ^ n := by
  calc (r ^ 2) ^ s * r = (r ^ (2 : ℝ)) ^ s * r ^ (1 : ℝ) := by rw [Real.rpow_ofNat, Real.rpow_one]
    _ = r ^ (2 * s + 1) := by rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    _ = r ^ n := by rw [hsn, Real.rpow_natCast]

private lemma integral_r_pow_eq_shifted_integral {d : ℕ} (hd : 0 < d) (ℓ : ℕ) (g : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..1, r ^ (2 * ℓ + d - 1) * g (r ^ 2) =
      (2 : ℝ)⁻¹ * ∫ t in Icc (0 : ℝ) 1, t ^ ((ℓ : ℝ) + (d : ℝ) / 2 - 1) * g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_set Ioo_ae_eq_Icc.symm,
    integral_Ioo_sq_change_of_var (fun t : ℝ ↦ t ^ ((ℓ : ℝ) + (d : ℝ) / 2 - 1) * g t),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hrpow : (r ^ 2) ^ ((ℓ : ℝ) + (d : ℝ) / 2 - 1) * r = r ^ (2 * ℓ + d - 1) :=
    rpow_sq_mul_self_eq_pow hr.1 (by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * ℓ + d), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]; ring)
  simp only [smul_eq_mul]; rw [← hrpow]; ring

private lemma integral_r_pow_eq_jacobi_integral {d : ℕ} (hd : 0 < d) (ℓ : ℕ) (g : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..1, r ^ (2 * ℓ + d - 1) * g (2 * r ^ 2 - 1) =
      (2 : ℝ) ^ (-((ℓ : ℝ) + (d : ℝ) / 2 + 1)) *
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ ((ℓ : ℝ) + (d : ℝ) / 2 - 1) * g x := by
  set β : ℝ := (ℓ : ℝ) + (d : ℝ) / 2 - 1
  have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ ↦ (1 - x) ^ (0 : ℝ) * (1 + x) ^ β * g x) 2 1
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  have h1 : ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ β * g x =
      (2 : ℝ) ^ (β + 1) * ∫ t in Icc (0 : ℝ) 1, t ^ β * g (2 * t - 1) := by
    rw [← hsub, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Icc.symm,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Real.rpow_zero, one_mul, show 1 + (2 * t - 1) = 2 * t by ring,
      Real.mul_rpow two_pos.le ht.1.le, Real.rpow_add two_pos, Real.rpow_one]; ring
  rw [integral_r_pow_eq_shifted_integral hd ℓ (fun t ↦ g (2 * t - 1)), h1, ← mul_assoc]
  congr 1; symm
  rw [← Real.rpow_add two_pos, show -((ℓ : ℝ) + (d : ℝ) / 2 + 1) + (β + 1) = -1 by
      dsimp only [β]; ring,
    Real.rpow_neg_one]

/-- **Weighted $L^2_{r^{d-1}}([0, 1])$ orthonormality** of the radial Zernike polynomials for
`0 < d`:
`∫ r in 0..1, R_{ℓ, j}(r) * R_{ℓ, k}(r) * r^{d - 1} = if j = k then 1 else 0`. -/
theorem integral_radialZernikePoly_mul_eq {d : ℕ} (hd : 0 < d) (ℓ j k : ℕ) :
    ∫ r in (0 : ℝ)..1,
        (radialZernikePoly d ℓ j).eval r * (radialZernikePoly d ℓ k).eval r * r ^ (d - 1) =
      if j = k then 1 else 0 := by
  let β : ℝ := (ℓ : ℝ) + (d : ℝ) / 2 - 1
  have hβ : -1 < β := zernike_beta_gt_neg_one hd ℓ
  let cj : ℝ := Real.sqrt (2 * (ℓ : ℝ) + 4 * (j : ℝ) + (d : ℝ))
  let ck : ℝ := Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ))
  have hfun : (fun r : ℝ ↦ (radialZernikePoly d ℓ j).eval r *
        (radialZernikePoly d ℓ k).eval r * r ^ (d - 1)) =
      fun r : ℝ ↦ (cj * ck) * (r ^ (2 * ℓ + d - 1) *
        ((jacobiPoly ℝ 0 β j).eval (2 * r ^ 2 - 1) *
          (jacobiPoly ℝ 0 β k).eval (2 * r ^ 2 - 1))) := by
    ext r
    simp only [radialZernikePoly_def, cj, ck, β, eval_mul, eval_C, eval_pow, eval_X, eval_comp,
      eval_sub, eval_one]
    have hrpow : r ^ ℓ * r ^ ℓ * r ^ (d - 1) = r ^ (2 * ℓ + d - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [← hrpow]; ring
  rw [hfun, intervalIntegral.integral_const_mul,
    integral_r_pow_eq_jacobi_integral hd ℓ (fun x ↦ (jacobiPoly ℝ 0 β j).eval x *
      (jacobiPoly ℝ 0 β k).eval x),
    show ((ℓ : ℝ) + (d : ℝ) / 2 - 1) = β from rfl]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    have hsq_congr : (fun x : ℝ ↦ (1 - x) ^ (0 : ℝ) * (1 + x) ^ β *
          ((jacobiPoly ℝ 0 β j).eval x * (jacobiPoly ℝ 0 β j).eval x)) =
        fun x : ℝ ↦ (1 - x) ^ (0 : ℝ) * (1 + x) ^ β * ((jacobiPoly ℝ 0 β j).eval x) ^ 2 := by
      ext x; ring
    rw [hsq_congr, integral_jacobiPoly_sq (by norm_num : (-1 : ℝ) < 0) hβ j
      (Or.inr (by dsimp only [β]; linarith [zernike_param_pos hd ℓ]))]
    have hΓj : Real.Gamma ((j : ℝ) + 0 + 1) = (j ! : ℝ) := by
      rw [add_zero]; exact Real.Gamma_nat_eq_factorial j
    have hpos_jβ : 0 < (j : ℝ) + β + 1 := by
      dsimp only [β]; linarith [zernike_param_pos hd ℓ, Nat.cast_nonneg (α := ℝ) j]
    have hΓβ : Real.Gamma ((j : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos_jβ).ne'
    have hfac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hrad : 0 < 2 * (ℓ : ℝ) + 4 * (j : ℝ) + (d : ℝ) := zernike_norm_radicand_pos hd ℓ j
    have hsq_c : cj * ck = 2 * (ℓ : ℝ) + 4 * (j : ℝ) + (d : ℝ) := Real.mul_self_sqrt hrad.le
    have h2pow : (2 : ℝ) ^ (-((ℓ : ℝ) + (d : ℝ) / 2 + 1)) * (2 : ℝ) ^ ((0 : ℝ) + β + 1) =
        (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_add two_pos, show -((ℓ : ℝ) + (d : ℝ) / 2 + 1) + (0 + β + 1) = -1 by
          dsimp only [β]; ring,
        Real.rpow_neg_one]
    have hden : 2 * (j : ℝ) + 0 + β + 1 = (2 * (ℓ : ℝ) + 4 * (j : ℝ) + (d : ℝ)) / 2 := by
      dsimp only [β]; ring
    rw [hΓj, show (j : ℝ) + 0 + β + 1 = (j : ℝ) + β + 1 by ring, hden]
    calc cj * ck * ((2 : ℝ) ^ (-((ℓ : ℝ) + (d : ℝ) / 2 + 1)) *
          ((2 : ℝ) ^ ((0 : ℝ) + β + 1) / ((2 * (ℓ : ℝ) + 4 * (j : ℝ) + (d : ℝ)) / 2) *
            ((j ! : ℝ) * Real.Gamma ((j : ℝ) + β + 1) /
              (Real.Gamma ((j : ℝ) + β + 1) * (j ! : ℝ)))))
        = (cj * ck) * ((2 : ℝ) ^ (-((ℓ : ℝ) + (d : ℝ) / 2 + 1)) * (2 : ℝ) ^ ((0 : ℝ) + β + 1)) /
            ((2 * (ℓ : ℝ) + 4 * (j : ℝ) + (d : ℝ)) / 2) *
            ((j ! : ℝ) * Real.Gamma ((j : ℝ) + β + 1) /
              (Real.Gamma ((j : ℝ) + β + 1) * (j ! : ℝ))) := by ring
      _ = (2 * (ℓ : ℝ) + 4 * (j : ℝ) + (d : ℝ)) * (2 : ℝ)⁻¹ /
            ((2 * (ℓ : ℝ) + 4 * (j : ℝ) + (d : ℝ)) / 2) *
            ((j ! : ℝ) * Real.Gamma ((j : ℝ) + β + 1) /
              (Real.Gamma ((j : ℝ) + β + 1) * (j ! : ℝ))) := by rw [hsq_c, h2pow]
      _ = 1 := by field_simp [hrad.ne', hΓβ, hfac]
  · rw [ite_eq_right hjk]
    have hcongr : (fun x : ℝ ↦ (1 - x) ^ (0 : ℝ) * (1 + x) ^ β *
          ((jacobiPoly ℝ 0 β j).eval x * (jacobiPoly ℝ 0 β k).eval x)) =
        fun x : ℝ ↦ (1 - x) ^ (0 : ℝ) * (1 + x) ^ β *
          (jacobiPoly ℝ 0 β j).eval x * (jacobiPoly ℝ 0 β k).eval x := by ext x; ring
    rw [hcongr, integral_jacobiPoly_mul_eq_zero (by norm_num : (-1 : ℝ) < 0) hβ hjk,
      mul_zero, mul_zero]

/-- **Exact monomial inner product** with a radial Zernike polynomial for `0 < d` and `k ≤ p`:
`∫ r in 0..1, r^(ℓ + 2p) * R_{ℓ, k}(r) * r^(d - 1) = zernikeMonomialCoeff d ℓ k p`. -/
theorem integral_pow_mul_radialZernikePoly {d : ℕ} (hd : 0 < d) (ℓ k p : ℕ) (hkp : k ≤ p) :
    ∫ r in (0 : ℝ)..1, r ^ (ℓ + 2 * p) * (radialZernikePoly d ℓ k).eval r * r ^ (d - 1) =
      zernikeMonomialCoeff d ℓ k p := by
  let a : ℝ := (ℓ : ℝ) + (d : ℝ) / 2
  have ha : 0 < a := zernike_param_pos hd ℓ
  let c : ℝ := Real.sqrt (2 * (ℓ : ℝ) + 4 * (k : ℝ) + (d : ℝ))
  have hfun : (fun r : ℝ ↦ r ^ (ℓ + 2 * p) * (radialZernikePoly d ℓ k).eval r * r ^ (d - 1)) =
      fun r : ℝ ↦ c * (r ^ (2 * ℓ + d - 1) *
        ((r ^ 2) ^ p * (shiftedJacobiPoly ℝ a 1 k).eval (r ^ 2))) := by
    ext r
    simp only [radialZernikePoly_def, shiftedJacobiPoly_def, a, c, eval_mul, eval_C, eval_pow,
      eval_X, eval_comp, eval_sub, eval_one, show (1 : ℝ) - 1 = 0 by norm_num]
    have hrpow : r ^ (ℓ + 2 * p) * r ^ ℓ * r ^ (d - 1) = r ^ (2 * ℓ + d - 1) * (r ^ 2) ^ p := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    linear_combination (jacobiPoly ℝ 0 ((ℓ : ℝ) + (d : ℝ) / 2 - 1) k).eval (2 * r ^ 2 - 1) *
      c * hrpow
  rw [hfun, intervalIntegral.integral_const_mul,
    integral_r_pow_eq_shifted_integral hd ℓ (fun t ↦ t ^ p * (shiftedJacobiPoly ℝ a 1 k).eval t)]
  have hrod := integral_Icc_poly_mul_shiftedJacobiPoly_eq_iteratedDeriv ha one_pos k (X ^ p)
  have hlhs : ∫ t in Icc (0 : ℝ) 1, t ^ (a - 1) * (t ^ p * (shiftedJacobiPoly ℝ a 1 k).eval t) =
      ∫ t in Icc (0 : ℝ) 1, (X ^ p : ℝ[X]).eval t * (shiftedJacobiPoly ℝ a 1 k).eval t *
        (t ^ (a - 1) * (1 - t) ^ ((1 : ℝ) - 1)) :=
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by simp [sub_self, Real.rpow_zero]; ring
  rw [show ((ℓ : ℝ) + (d : ℝ) / 2 - 1) = a - 1 from rfl, hlhs, hrod, iterate_derivative_X_pow]
  have hrhs : ∫ t in Icc (0 : ℝ) 1,
        (C ((p.descFactorial k : ℕ) : ℝ) * X ^ (p - k)).eval t *
          (t ^ (a + (k : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) + (k : ℝ) - 1)) =
      ((p.descFactorial k : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..1, t ^ ((a + (p : ℝ)) - 1) * (1 - t) ^ (((k : ℝ) + 1) - 1) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have htpow : t ^ (p - k) * t ^ (a + (k : ℝ) - 1) = t ^ (a + (p : ℝ) - 1) := by
      rw [← Real.rpow_natCast t (p - k), ← Real.rpow_add ht.1, Nat.cast_sub hkp]; congr 1; ring
    rw [show (1 : ℝ) + (k : ℝ) - 1 = ((k : ℝ) + 1) - 1 by ring, mul_assoc,
      ← mul_assoc (t ^ (p - k)), htpow]
  rw [hrhs, TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) p])
      (by linarith [Nat.cast_nonneg (α := ℝ) k]),
    ProbabilityTheory.beta, Real.Gamma_nat_eq_factorial k]
  have hap : 0 < a + (p : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hΓ_ap : Real.Gamma (a + (p : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hap).ne'
  have hΓ_k1 : Real.Gamma (a + (p : ℝ) + ((k : ℝ) + 1)) =
      (a + (p : ℝ) + (k : ℝ)) * Real.Gamma (a + (p : ℝ) + (k : ℝ)) := by
    rw [show a + (p : ℝ) + ((k : ℝ) + 1) = (a + (p : ℝ) + (k : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  have hpoch : Real.Gamma (a + (p : ℝ) + (k : ℝ)) =
      (k ! : ℝ) * Ring.choose (a + (p : ℝ) + (k : ℝ) - 1) k * Real.Gamma (a + (p : ℝ)) := by
    have h1 := Real.Gamma_add_nat_div_Gamma_eq (a + (p : ℝ)) (n := k)
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    rwa [← factorial_mul_ringChoose_eq_ascPochhammer (a + (p : ℝ)) k, div_eq_iff hΓ_ap] at h1
  have hdesc : ((p.descFactorial k : ℕ) : ℝ) = (k ! : ℝ) * (p.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose p k
  rw [hΓ_k1, hpoch, hdesc, zernikeMonomialCoeff_def,
    show (p : ℝ) + (ℓ : ℝ) + (k : ℝ) + ((d : ℝ) - 2) / 2 = a + (p : ℝ) + (k : ℝ) - 1 by
      dsimp only [a]; ring,
    show 2 * (p : ℝ) + 2 * (ℓ : ℝ) + 2 * (k : ℝ) + (d : ℝ) = 2 * (a + (p : ℝ) + (k : ℝ)) by
      dsimp only [a]; ring]
  dsimp only [c]
  field_simp [Nat.cast_ne_zero (R := ℝ).mpr k.factorial_ne_zero, hΓ_ap,
    (ringChoose_add_sub_one_pos hap k).ne',
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : a + (p : ℝ) + (k : ℝ) ≠ 0)]

private lemma exists_X_pow_eq_sum_radialZernikePoly {d : ℕ} (hd : 0 < d) (ℓ p : ℕ) :
    ∃ a : ℕ → ℝ,
      (X : ℝ[X]) ^ (ℓ + 2 * p) = ∑ k ∈ range (p + 1), C (a k) * radialZernikePoly d ℓ k := by
  induction p using Nat.strong_induction_on with
  | ind m ih =>
    let γ : ℕ → ℝ := fun q ↦ radialZernikeNormConst d ℓ m *
      ((-1 : ℝ) ^ q * (m.choose q : ℝ) *
        (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (m : ℝ) + (d : ℝ) / 2) /
        (ascPochhammer ℝ q).eval ((ℓ : ℝ) + (d : ℝ) / 2))
    have hlc : (radialZernikePoly d ℓ m).coeff (ℓ + 2 * m) ≠ 0 := by
      rw [← natDegree_radialZernikePoly hd ℓ m]
      exact leadingCoeff_ne_zero.mpr (radialZernikePoly_ne_zero hd ℓ m)
    let α : ℝ := ((radialZernikePoly d ℓ m).coeff (ℓ + 2 * m))⁻¹
    have hexp : radialZernikePoly d ℓ m = ∑ q ∈ range (m + 1), C (γ q) * X ^ (ℓ + 2 * q) := by
      rw [radialZernikePoly_eq_sum_pochhammer hd ℓ m, mul_sum]
      exact sum_congr rfl fun q _ ↦ by rw [← mul_assoc, ← map_mul]
    have htop : (radialZernikePoly d ℓ m).coeff (ℓ + 2 * m) = γ m := by
      rw [hexp, finsetSum_coeff, sum_range_succ]
      have hlt : ∑ q ∈ range m, (C (γ q) * X ^ (ℓ + 2 * q)).coeff (ℓ + 2 * m) = 0 :=
        sum_eq_zero fun q hq ↦ by
          have := mem_range.mp hq
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
      rw [hlt, zero_add, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    have hXeq : (X : ℝ[X]) ^ (ℓ + 2 * m) =
        C α * radialZernikePoly d ℓ m - ∑ q ∈ range m, C (α * γ q) * X ^ (ℓ + 2 * q) := by
      have hmul := congrArg (C α * ·) (show radialZernikePoly d ℓ m =
          C ((radialZernikePoly d ℓ m).coeff (ℓ + 2 * m)) * X ^ (ℓ + 2 * m) +
            ∑ q ∈ range m, C (γ q) * X ^ (ℓ + 2 * q) by rw [htop, hexp, sum_range_succ, add_comm])
      rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc, map_one, one_mul, mul_sum] at hmul
      have hsum_eq : ∑ q ∈ range m, C α * (C (γ q) * X ^ (ℓ + 2 * q)) =
          ∑ q ∈ range m, C (α * γ q) * X ^ (ℓ + 2 * q) :=
        sum_congr rfl fun q _ ↦ by rw [← mul_assoc, ← map_mul]
      rw [hsum_eq] at hmul; exact eq_sub_of_add_eq hmul.symm
    choose c hc using fun q (hq : q < m) ↦ ih q hq
    let b : ℕ → ℝ := fun k ↦
      if k = m then α else
        -∑ q ∈ (range m).attach,
          (if k ≤ q.1 then (α * γ q.1) * c q.1 (Finset.mem_range.mp q.2) k else 0)
    refine ⟨b, ?_⟩
    rw [hXeq, sum_range_succ, show b m = α by simp [b], add_comm, sub_eq_add_neg]
    congr 1
    have hlow : ∑ q ∈ range m, C (α * γ q) * X ^ (ℓ + 2 * q) =
        ∑ k ∈ range m,
          C (∑ q ∈ (range m).attach,
              (if k ≤ q.1 then (α * γ q.1) * c q.1 (Finset.mem_range.mp q.2) k else 0)) *
            radialZernikePoly d ℓ k := by
      rw [← sum_attach (range m)]
      have hstep : ∀ q : {x // x ∈ range m},
          C (α * γ q.1) * X ^ (ℓ + 2 * q.1) =
          ∑ k ∈ range m,
            (if k ≤ q.1 then
              C ((α * γ q.1) * c q.1 (Finset.mem_range.mp q.2) k) * radialZernikePoly d ℓ k
            else 0) := by
        intro q
        have hqm : q.1 < m := Finset.mem_range.mp q.2
        rw [hc q.1 hqm, mul_sum, ← sum_filter, show (range m).filter (fun k ↦ k ≤ q.1) =
            range (q.1 + 1) by ext k; simp only [mem_filter, Finset.mem_range]; omega]
        exact sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul]
      rw [sum_congr rfl fun q _ ↦ hstep q, sum_comm]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [map_sum, sum_mul]
      exact sum_congr rfl fun q _ ↦ by split_ifs <;> simp
    rw [hlow, ← sum_neg_distrib]
    exact sum_congr rfl fun k hk ↦ by simp [b, (Finset.mem_range.mp hk).ne]

/-- **Polynomial monomial-to-Zernike expansion** for `0 < d`:
`X ^ (ℓ + 2 * p) = ∑ k ∈ Finset.range (p + 1), C (zernikeMonomialCoeff d ℓ k p) * R_{ℓ, k}`. -/
theorem X_pow_eq_sum_radialZernikePoly {d : ℕ} (hd : 0 < d) (ℓ p : ℕ) :
    (X : ℝ[X]) ^ (ℓ + 2 * p) =
      ∑ k ∈ range (p + 1), C (zernikeMonomialCoeff d ℓ k p) * radialZernikePoly d ℓ k := by
  rcases exists_X_pow_eq_sum_radialZernikePoly hd ℓ p with ⟨a, ha⟩
  rw [ha]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
  suffices a k = zernikeMonomialCoeff d ℓ k p by rw [this]
  rw [← integral_pow_mul_radialZernikePoly hd ℓ k p hkp]
  have hfun : (fun r : ℝ ↦ r ^ (ℓ + 2 * p) * (radialZernikePoly d ℓ k).eval r * r ^ (d - 1)) =
      fun r : ℝ ↦ ∑ j ∈ range (p + 1),
        a j * ((radialZernikePoly d ℓ j).eval r *
          (radialZernikePoly d ℓ k).eval r * r ^ (d - 1)) := by
    ext r; have hev := congrArg (eval r) ha
    simp only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at hev
    rw [hev, sum_mul, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_radialZernikePoly_mul_eq hd ℓ]
    rw [sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun hnk ↦ absurd hk hnk)]; simp
  · intro j _
    exact (((radialZernikePoly d ℓ j).continuous.mul
      (radialZernikePoly d ℓ k).continuous |>.mul (continuous_pow (d - 1))).const_mul (a j)
      |>.intervalIntegrable 0 1)

/-- **Pointwise monomial-to-Zernike expansion** for `0 < d` and all $r \in \mathbb{R}$:
`r ^ (ℓ + 2 * p) = ∑ k ∈ Finset.range (p + 1), zernikeMonomialCoeff d ℓ k p * R_{ℓ, k}(r)`. -/
theorem pow_eq_sum_radialZernikePoly {d : ℕ} (hd : 0 < d) (ℓ p : ℕ) (r : ℝ) :
    r ^ (ℓ + 2 * p) =
      ∑ k ∈ range (p + 1), zernikeMonomialCoeff d ℓ k p * (radialZernikePoly d ℓ k).eval r := by
  simpa only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] using
    congrArg (eval r) (X_pow_eq_sum_radialZernikePoly hd ℓ p)

private lemma memLp_two_radialZernikePoly (𝕜 : Type*) [RCLike 𝕜] (d ℓ k : ℕ) :
    MemLp (fun r : ℝ ↦ (algebraMap ℝ 𝕜) ((radialZernikePoly d ℓ k).eval r / Real.sqrt (1 : ℝ))) 2
      ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (r ^ (d - 1))) := by
  have hcont : Continuous fun r : ℝ ↦
      (algebraMap ℝ 𝕜) ((radialZernikePoly d ℓ k).eval r / Real.sqrt (1 : ℝ)) :=
    RCLike.continuous_ofReal.comp ((radialZernikePoly d ℓ k).continuous.div_const _)
  obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hcont.continuousOn
  have : IsFiniteMeasure
      ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (r ^ (d - 1))) :=
    (radialZernikeMeasure_def d) ▸ isFiniteMeasure_radialZernikeMeasure d
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  rw [← radialZernikeMeasure_def, ae_radialZernikeMeasure_iff_ae_Ioo]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact hC r (Ioo_subset_Icc_self hr)

private lemma integral_radialZernikePoly_mul_Ioc {d : ℕ} (hd : 0 < d) (ℓ j k : ℕ) :
    (∫ r in Ioc (0 : ℝ) 1,
        (radialZernikePoly d ℓ j).eval r * (radialZernikePoly d ℓ k).eval r * r ^ (d - 1)) =
      if j = k then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact integral_radialZernikePoly_mul_eq hd ℓ j k

private lemma ae_zero_Ioo_of_integrableOn_and_moments_eq_zero {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume)
    (hmom : ∀ p : ℕ, ∫ t in Ioo (0 : ℝ) 1, t ^ p * f t = 0) :
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
  have hf' : Integrable f (volume.restrict (Ioo (0 : ℝ) 1)) := hf
  refine TauCeti.ae_eq_zero_of_forall_moment_eq_zero (ν := volume.restrict (Ioo (0 : ℝ) 1))
    f ⟨1, one_pos, ?_⟩ hmom
  refine (hf'.norm.const_mul (Real.exp 1)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
      hf'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  have hexp : Real.exp (1 * |t|) ≤ Real.exp 1 := by
    rw [one_mul, abs_of_pos ht.1]; exact Real.exp_le_exp.mpr ht.2.le
  exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)

private lemma ae_zero_Ioo_of_clm_moments_eq_zero {𝕜 : Type*} [RCLike 𝕜] {h : ℝ → 𝕜}
    (L : 𝕜 →L[ℝ] ℝ) (hh : IntegrableOn h (Ioo (0 : ℝ) 1) volume)
    (hmom : ∀ p : ℕ, ∫ t in Ioo (0 : ℝ) 1, (t ^ p : ℝ) • h t = 0) :
    (fun t : ℝ ↦ L (h t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
  have hh' : Integrable h (volume.restrict (Ioo (0 : ℝ) 1)) := hh
  refine ae_zero_Ioo_of_integrableOn_and_moments_eq_zero (L.integrable_comp hh') fun p ↦ ?_
  have hint_p : Integrable (fun t : ℝ ↦ (t ^ p : ℝ) • h t) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hh'.mono ((continuous_pow p).aestronglyMeasurable.smul hh'.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht.1 p)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)
  have hfun : (fun t : ℝ ↦ t ^ p * L (h t)) = fun t : ℝ ↦ L ((t ^ p : ℝ) • h t) := by
    ext t; rw [L.map_smul, smul_eq_mul]
  rw [hfun, L.integral_comp_comm hint_p, hmom p, map_zero]

private theorem orthogonal_span_range_radialZernikeLp_eq_bot (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    (hd : 0 < d) (ℓ : ℕ) :
    (Submodule.span 𝕜 (Set.range (TauCeti.bareNormalizedLp (𝕜 := 𝕜)
      (fun k r ↦ (radialZernikePoly d ℓ k).eval r) (fun r : ℝ ↦ r ^ (d - 1)) (fun _ ↦ (1 : ℝ))
      (memLp_two_radialZernikePoly 𝕜 d ℓ))))ᗮ = ⊥ := by
  let ν : Measure ℝ :=
    (volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r ↦ ENNReal.ofReal (r ^ (d - 1))
  have hν_eq : ν = radialZernikeMeasure d := rfl
  rw [Submodule.eq_bot_iff]
  intro G hG
  have hGmem : MemLp (⇑G) 2 ν := Lp.memLp G
  have horth_R : ∀ k : ℕ,
      ∫ r, (algebraMap ℝ 𝕜) ((radialZernikePoly d ℓ k).eval r) * G r ∂ν = 0 := by
    intro k
    have h0 := (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h0; rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := 𝕜)
      (fun k r ↦ (radialZernikePoly d ℓ k).eval r) (fun r : ℝ ↦ r ^ (d - 1)) (fun _ ↦ (1 : ℝ))
      (memLp_two_radialZernikePoly 𝕜 d ℓ) k] with r hr
    rw [hr, Real.sqrt_one, div_one, RCLike.inner_apply, RCLike.algebraMap_eq_ofReal,
      RCLike.conj_ofReal, mul_comm]
  have hint_R : ∀ k : ℕ,
      Integrable (fun r : ℝ ↦ (algebraMap ℝ 𝕜) ((radialZernikePoly d ℓ k).eval r) * G r) ν := by
    intro k
    have hm := memLp_two_radialZernikePoly 𝕜 d ℓ k
    simp only [Real.sqrt_one, div_one] at hm
    simpa only [Pi.mul_def] using hm.integrable_mul hGmem
  have horth_pow : ∀ p : ℕ, ∫ r, (algebraMap ℝ 𝕜) (r ^ (ℓ + 2 * p)) * G r ∂ν = 0 := by
    intro p
    have hfun : (fun r : ℝ ↦ (algebraMap ℝ 𝕜) (r ^ (ℓ + 2 * p)) * G r) =
        fun r : ℝ ↦ ∑ k ∈ range (p + 1),
          (algebraMap ℝ 𝕜 (zernikeMonomialCoeff d ℓ k p)) *
            ((algebraMap ℝ 𝕜) ((radialZernikePoly d ℓ k).eval r) * G r) := by
      ext r; rw [pow_eq_sum_radialZernikePoly hd ℓ p r, map_sum, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_assoc]
    rw [hfun, integral_finsetSum _ fun k _ ↦ (hint_R k).const_mul _]
    exact sum_eq_zero fun k _ ↦ by rw [integral_const_mul, horth_R k, mul_zero]
  have hG_int_Ioo : IntegrableOn (fun r : ℝ ↦ (r ^ (d - 1) : ℝ) • G r) (Ioo (0 : ℝ) 1) volume := by
    have : IsFiniteMeasure ν := hν_eq ▸ isFiniteMeasure_radialZernikeMeasure d
    have h1 : Integrable (⇑G) ν := hGmem.integrable one_le_two
    rw [show ν = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        fun r ↦ ((Real.toNNReal (r ^ (d - 1)) : NNReal) : ENNReal) by
      rw [show ν = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
          fun r ↦ ENNReal.ofReal (r ^ (d - 1)) from rfl,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; rfl] at h1
    rw [integrable_withDensity_iff_integrable_smul₀
      (measurable_radialWeight d).real_toNNReal.aemeasurable] at h1
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_pos hr.1 (d - 1)).le]
  let h : ℝ → 𝕜 := fun t ↦
    ((2 : ℝ)⁻¹ * t ^ (((ℓ : ℝ) + (d : ℝ) - 2) / 2)) • G (Real.sqrt t)
  have h_pull : ∀ r ∈ Ioo (0 : ℝ) 1,
      (2 * r) • h (r ^ 2) = (r ^ (ℓ + d - 1) : ℝ) • G r := by
    intro r hr; dsimp only [h]; rw [Real.sqrt_sq hr.1.le, smul_smul]; congr 1
    have hrpow := rpow_sq_mul_self_eq_pow hr.1 (s := ((ℓ : ℝ) + (d : ℝ) - 2) / 2)
      (n := ℓ + d - 1) (by
        rw [Nat.cast_sub (by omega : 1 ≤ ℓ + d), Nat.cast_add, Nat.cast_one]; ring)
    linear_combination hrpow
  have hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume := by
    rw [integrableOn_Ioo_sq_change_of_var_iff]
    refine (integrableOn_congr_fun h_pull measurableSet_Ioo).mpr ?_
    have hG_int' : Integrable (fun r : ℝ ↦ (r ^ (d - 1) : ℝ) • G r)
        (volume.restrict (Ioo (0 : ℝ) 1)) := hG_int_Ioo
    refine hG_int'.mono ?_ ?_
    · exact ((continuous_pow ℓ).aestronglyMeasurable.smul hG_int'.aestronglyMeasurable).congr
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
          change r ^ ℓ • (r ^ (d - 1) • G r) = r ^ (ℓ + d - 1) • G r
          rw [smul_smul, ← pow_add, show ℓ + (d - 1) = ℓ + d - 1 by omega])
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (pow_pos hr.1 (ℓ + d - 1)), abs_of_pos (pow_pos hr.1 (d - 1))]
      have hle : r ^ (ℓ + d - 1) ≤ r ^ (d - 1) := by
        rw [show ℓ + d - 1 = ℓ + (d - 1) by omega, pow_add]
        exact mul_le_of_le_one_left (pow_nonneg hr.1.le _) (pow_le_one₀ hr.1.le hr.2.le)
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hh_mom : ∀ p : ℕ, ∫ t in Ioo (0 : ℝ) 1, (t ^ p : ℝ) • h t = 0 := by
    intro p
    rw [integral_Ioo_sq_change_of_var (fun t : ℝ ↦ (t ^ p : ℝ) • h t)]
    have hcongr : ∫ r in Ioo (0 : ℝ) 1, (2 * r) • (((r ^ 2) ^ p : ℝ) • h (r ^ 2)) =
        ∫ r, (algebraMap ℝ 𝕜) (r ^ (ℓ + 2 * p)) * G r ∂ν := by
      rw [show ν = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
          fun r ↦ ENNReal.ofReal (r ^ (d - 1)) by
        rw [show ν = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
            fun r ↦ ENNReal.ofReal (r ^ (d - 1)) from rfl,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]]
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (measurable_radialWeight d).ennreal_ofReal.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [ENNReal.toReal_ofReal (pow_pos hr.1 (d - 1)).le, RCLike.algebraMap_eq_ofReal,
        ← RCLike.real_smul_eq_coe_mul, smul_comm (2 * r) ((r ^ 2) ^ p), h_pull r hr,
        smul_smul, smul_smul]
      congr 1; rw [← pow_mul, mul_comm (r ^ (2 * p)), ← pow_add, ← pow_add]; congr 1; omega
    rw [hcongr, horth_pow p]
  have hh_zero : h =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [ae_zero_Ioo_of_clm_moments_eq_zero RCLike.reCLM hh_int hh_mom,
      ae_zero_Ioo_of_clm_moments_eq_zero RCLike.imCLM hh_int hh_mom] with t hre him
    exact RCLike.ext (by simpa [RCLike.reCLM_apply] using hre)
      (by simpa [RCLike.imCLM_apply] using him)
  have hnorm_zero : ∫ r in Ioo (0 : ℝ) 1, ‖(r ^ (ℓ + d - 1) : ℝ) • G r‖ = 0 := by
    have hnorm_int : ∫ t in Ioo (0 : ℝ) 1, ‖h t‖ = 0 := by
      have hae : (fun t : ℝ ↦ ‖h t‖) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) :=
        hh_zero.mono fun t ht ↦ by simp [ht]
      rw [integral_congr_ae hae]; simp
    rw [integral_Ioo_sq_change_of_var (fun t : ℝ ↦ ‖h t‖)] at hnorm_int
    refine (setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).trans hnorm_int
    rw [← h_pull r hr, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1]), smul_eq_mul]
  have hpull_int : IntegrableOn (fun r : ℝ ↦ ‖(r ^ (ℓ + d - 1) : ℝ) • G r‖)
      (Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_congr_fun h_pull measurableSet_Ioo).mp
      ((integrableOn_Ioo_sq_change_of_var_iff h).mp hh_int)).norm
  have hnorm_ae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hpull_int).mp hnorm_zero
  have hG_ae_Ioo : (⇑G : ℝ → 𝕜) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [hnorm_ae, ae_restrict_mem measurableSet_Ioo] with r hr hrIoo
    exact (smul_eq_zero.mp (norm_eq_zero.mp hr)).resolve_left (pow_pos hrIoo.1 (ℓ + d - 1)).ne'
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (ae_radialZernikeMeasure_iff_ae_Ioo d).mpr hG_ae_Ioo

private noncomputable def radialZernikeHilbertBasisAux (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    (hd : 0 < d) (ℓ : ℕ) :
    HilbertBasis ℕ 𝕜
      (Lp 𝕜 2 ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity
        fun r ↦ ENNReal.ofReal (r ^ (d - 1)))) :=
  TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := 𝕜)
    (fun k r ↦ (radialZernikePoly d ℓ k).eval r)
    (fun r : ℝ ↦ r ^ (d - 1)) (fun _ ↦ (1 : ℝ))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact pow_nonneg hr.1.le (d - 1))
    (measurable_radialWeight d).aemeasurable
    (fun _ ↦ one_pos)
    (integral_radialZernikePoly_mul_Ioc hd ℓ)
    (memLp_two_radialZernikePoly 𝕜 d ℓ)
    (orthogonal_span_range_radialZernikeLp_eq_bot 𝕜 hd ℓ)

/-- **The radial Zernike polynomials $\{R_{\ell, k}\}_{k \in \mathbb{N}}$ form an orthonormal
`HilbertBasis` of $L^2_{r^{d-1}}([0, 1]; \mathbb{k})$** for every $d \ge 1$, $\ell \in \mathbb{N}$,
and `[RCLike 𝕜]`. -/
noncomputable def radialZernikeHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 0 < d)
    (ℓ : ℕ) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (radialZernikeMeasure d)) :=
  (radialZernikeMeasure_def d).symm ▸ radialZernikeHilbertBasisAux 𝕜 hd ℓ

private theorem coeFn_radialZernikeHilbertBasisAux (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    (hd : 0 < d) (ℓ : ℕ) {μ : Measure ℝ}
    (hμ : μ = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      fun r ↦ ENNReal.ofReal (r ^ (d - 1))) (k : ℕ) :
    ⇑((hμ.symm ▸ radialZernikeHilbertBasisAux 𝕜 hd ℓ : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 μ)) k) =ᵐ[μ]
      fun r ↦ (algebraMap ℝ 𝕜) ((radialZernikePoly d ℓ k).eval r) := by
  subst hμ
  have hcoe : ⇑(radialZernikeHilbertBasisAux 𝕜 hd ℓ) =
      TauCeti.bareNormalizedLp (𝕜 := 𝕜)
        (fun k r ↦ (radialZernikePoly d ℓ k).eval r)
        (fun r : ℝ ↦ r ^ (d - 1)) (fun _ ↦ (1 : ℝ))
        (memLp_two_radialZernikePoly 𝕜 d ℓ) :=
    TauCeti.coe_hilbertBasisOfWeightedMeasure _ _ _ _ _ _ _ _ _
  rw [hcoe]
  filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := 𝕜)
    (fun k r ↦ (radialZernikePoly d ℓ k).eval r)
    (fun r : ℝ ↦ r ^ (d - 1)) (fun _ ↦ (1 : ℝ))
    (memLp_two_radialZernikePoly 𝕜 d ℓ) k] with r hr
  rwa [Real.sqrt_one, div_one] at hr

/-- **Element-level characterization of `radialZernikeHilbertBasis`**: the $k$-th basis vector is
represented almost everywhere under `radialZernikeMeasure d` by
`r ↦ algebraMap ℝ 𝕜 ((radialZernikePoly d ℓ k).eval r)`. -/
theorem coeFn_radialZernikeHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 0 < d)
    (ℓ k : ℕ) :
    ⇑(radialZernikeHilbertBasis 𝕜 hd ℓ k) =ᵐ[radialZernikeMeasure d]
      fun r ↦ (algebraMap ℝ 𝕜) ((radialZernikePoly d ℓ k).eval r) :=
  coeFn_radialZernikeHilbertBasisAux 𝕜 hd ℓ (radialZernikeMeasure_def d) k

/-- **Radial Zernike `L²` completeness (`radialZernikeMeasure` form)**: if
`f ∈ L²(radialZernikeMeasure d)` is orthogonal to every $R_{\ell, k}$, then `f = 0` almost
everywhere with respect to `radialZernikeMeasure d`. -/
theorem ae_eq_zero_of_forall_integral_radialZernikePoly_mul_eq_zero {d : ℕ} (hd : 0 < d)
    (ℓ : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 (radialZernikeMeasure d))
    (hzero : ∀ k : ℕ, ∫ r, f r * (radialZernikePoly d ℓ k).eval r ∂(radialZernikeMeasure d) = 0) :
    f =ᵐ[radialZernikeMeasure d] 0 := by
  let b := radialZernikeHilbertBasis ℝ hd ℓ
  let F : Lp ℝ 2 (radialZernikeMeasure d) := hf.toLp f
  have hrepr : b.repr F = 0 := by
    ext k
    rw [b.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, MeasureTheory.L2.inner_def]
    have hcongr : ∫ r, inner ℝ (b k r) (F r) ∂(radialZernikeMeasure d) =
        ∫ r, f r * (radialZernikePoly d ℓ k).eval r ∂(radialZernikeMeasure d) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_radialZernikeHilbertBasis ℝ hd ℓ k, hf.coeFn_toLp] with r hbk hF
      rw [hbk, hF, RCLike.inner_apply, RCLike.conj_to_real, Algebra.algebraMap_self,
        RingHom.id_apply]
    rw [hcongr, hzero k]
  have hF0 : F = 0 := b.repr.injective (hrepr.trans (map_zero b.repr).symm)
  exact hf.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hF0)

/-- **Radial Zernike `L²` completeness (interval-integral form)**: if
`f ∈ L²(radialZernikeMeasure d)` satisfies `∫ r in 0..1, f r * R_{ℓ, k}(r) * r^{d-1} = 0` for all
$k \in \mathbb{N}$, then `f = 0` Lebesgue-almost everywhere on $(0, 1)$. -/
theorem ae_eq_zero_of_forall_intervalIntegral_radialZernikePoly_mul_eq_zero {d : ℕ} (hd : 0 < d)
    (ℓ : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 (radialZernikeMeasure d))
    (hzero : ∀ k : ℕ,
      ∫ r in (0 : ℝ)..1, f r * (radialZernikePoly d ℓ k).eval r * r ^ (d - 1) = 0) :
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
  refine (ae_radialZernikeMeasure_iff_ae_Ioo d).mp
    (ae_eq_zero_of_forall_integral_radialZernikePoly_mul_eq_zero hd ℓ hf fun k ↦ ?_)
  rw [integral_radialZernikeMeasure_eq_intervalIntegral]
  have hfun : (fun r : ℝ ↦ r ^ (d - 1) * (f r * (radialZernikePoly d ℓ k).eval r)) =
      fun r : ℝ ↦ f r * (radialZernikePoly d ℓ k).eval r * r ^ (d - 1) := by ext r; ring
  rw [hfun, hzero k]

end OrthogonalityAndBasis

section Witnesses

/-- Concrete 2D radial Zernike witness: `R_{0, 1}(X) = √6 * (2 X^2 - 1)` with boundary value
`√6` and boundary derivative `4 √6`. -/
theorem radialZernikePoly_two_zero_one_witness :
    radialZernikePoly 2 0 1 = C (Real.sqrt 6) * (C 2 * X ^ 2 - 1) ∧
      (radialZernikePoly 2 0 1).eval 1 = Real.sqrt 6 ∧
      deriv (fun r : ℝ ↦ (radialZernikePoly 2 0 1).eval r) 1 = 4 * Real.sqrt 6 := by
  refine ⟨?_, by rw [eval_one_radialZernikePoly]; norm_num,
    by rw [deriv_radialZernikePoly_at_one]; norm_num; ring⟩
  rw [radialZernikePoly_two_eq_sum_choose, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, pow_one, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, Nat.sub_zero,
    show 2 * (1 : ℕ) = 2 by rfl, show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl,
    Nat.choose_one_right, one_mul, map_ofNat]
  norm_num; ring

/-- Concrete 3D radial Zernike witness: `R_{1, 1}(1) = 3` and
`X^3 = (√5 / 7) R_{1, 0} + (2 / 21) R_{1, 1}` in $d = 3$ (`ℓ = 1`, `p = 1`). -/
theorem radialZernikePoly_three_one_one_witness :
    (radialZernikePoly 3 1 1).eval 1 = 3 ∧
      (X : ℝ[X]) ^ 3 =
        C (Real.sqrt 5 / 7) * radialZernikePoly 3 1 0 + C (2 / 21) * radialZernikePoly 3 1 1 := by
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨by rw [eval_one_radialZernikePoly]; norm_num [hsqrt9], ?_⟩
  have h := X_pow_eq_sum_radialZernikePoly (d := 3) (by norm_num) 1 1
  rw [show 1 + 2 * 1 = 3 by rfl, sum_range_succ, sum_range_one] at h
  rw [h]
  congr 1
  · congr 2; rw [zernikeMonomialCoeff_def]; norm_num [Ring.choose_zero_right]
  · congr 2; rw [zernikeMonomialCoeff_def]; norm_num [Ring.choose_one_right, hsqrt9]

end Witnesses

end Polynomial

