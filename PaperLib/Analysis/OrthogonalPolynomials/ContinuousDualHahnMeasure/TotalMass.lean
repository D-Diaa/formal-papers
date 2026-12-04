module

public import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.BarnesKernel
public import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.StirlingLimit

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Total-Mass Evaluation for the Continuous Dual Hahn Orthogonality Measure

This module proves the master total-mass identity for the continuous dual Hahn orthogonality
functional defined in `PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahnMeasure.Defs`:
$$
  \Lambda_{a,b,c}(1) = \Gamma(a + b)\,\Gamma(a + c)\,\Gamma(b + c)
$$
for all real parameters `a > 0`, `b > 0`, and `c ∈ ℝ` such that `a + c, b + c ∉ ℤ_{≤ 0}`
(that is, `∀ k : ℕ, a + c + k ≠ 0` and `∀ k : ℕ, b + c + k ≠ 0`).

Combining the positive-`c` recurrence (`BarnesKernel`) with the Stirling scaling limit as
`c → +∞` (`StirlingLimit`) establishes the formula for all `c > 0`. For `c < 0` with `2c ∉ ℤ`
and `a - c, b - c ∉ ℤ`, shifting the Barnes kernel contour across its unique simple pole in
`(0, 1/2)` and telescoping the discrete masses across `c ↦ c + 1` yields the full recurrence
`functional a b (c + 1) 1 = (a + c)(b + c) functional a b c 1`, extending the identity by downward
induction on `massCount c`. Finally, right-continuity of `massCount c = ⌈-c⌉₊`, dominated
convergence on the continuous integral, and termwise continuity of `discreteMass` close the
identity at all remaining points `c ∈ ℝ` with `a + c, b + c ∉ ℤ_{≤ 0}`.

## Main declarations

* `ContinuousDualHahn.contIntegral_one_eq_gamma_prod_of_pos`: total-mass identity for `c > 0`.
* `ContinuousDualHahn.discreteMass_add_one_c_eq`: shift identity relating
  `discreteMass a b (c + 1) m` and `discreteMass a b c (m + 1)`.
* `ContinuousDualHahn.functional_one_eq_gamma_prod`: master total-mass identity
  `functional a b c (fun _ ↦ 1) = Γ(a + b) Γ(a + c) Γ(b + c)`.
* `ContinuousDualHahn.functional_one_witness_pos`,
  `ContinuousDualHahn.functional_one_witness_neg`: concrete non-vacuity witnesses in the purely
  continuous (`c = 1 > 0`) and mixed continuous-discrete (`c = -1/2 < 0`) regimes.
-/

@[expose] public section

open Complex MeasureTheory Filter Set Topology Finset
open scoped Nat Real

namespace ContinuousDualHahn

/-! ### Section 1: Total Mass for `c > 0` -/

/-- **Total mass for `c > 0`**:
`contIntegral a b c 1 = Γ(a + b) Γ(a + c) Γ(b + c)` for all `a, b, c > 0`. -/
theorem contIntegral_one_eq_gamma_prod_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    contIntegral a b c (fun _ ↦ 1) =
      Complex.Gamma (a + b) * Complex.Gamma (a + c) * Complex.Gamma (b + c) := by
  have hconst :
      Tendsto (fun n : ℕ ↦
          contIntegral a b (c + n) (fun _ ↦ 1) /
            (Complex.Gamma (a + (c + n)) * Complex.Gamma (b + (c + n))))
        atTop (𝓝 (contIntegral a b c (fun _ ↦ 1) /
          (Complex.Gamma (a + c) * Complex.Gamma (b + c)))) :=
    tendsto_const_nhds.congr fun n ↦ (contIntegral_one_div_gamma_add_nat ha hb hc n).symm
  have heq := tendsto_nhds_unique hconst (tendsto_contIntegral_one_div_gamma_prod ha hb hc)
  have hGa_ne : Complex.Gamma ((a : ℂ) + c) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGb_ne : Complex.Gamma ((b : ℂ) + c) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hprod_ne : Complex.Gamma ((a : ℂ) + c) * Complex.Gamma ((b : ℂ) + c) ≠ 0 :=
    mul_ne_zero hGa_ne hGb_ne
  calc contIntegral a b c (fun _ ↦ 1)
      = (contIntegral a b c (fun _ ↦ 1) / (Complex.Gamma (a + c) * Complex.Gamma (b + c))) *
          (Complex.Gamma (a + c) * Complex.Gamma (b + c)) := (div_mul_cancel₀ _ hprod_ne).symm
    _ = Complex.Gamma (a + b) * (Complex.Gamma (a + c) * Complex.Gamma (b + c)) := by rw [heq]
    _ = Complex.Gamma (a + b) * Complex.Gamma (a + c) * Complex.Gamma (b + c) := by ring

/-! ### Section 2: Algebraic Helpers for Residue Evaluation and Telescoping -/

private lemma Gamma_eq_Gamma_add_nat_div_prod {z : ℂ} {j : ℕ}
    (hz : ∀ k : ℕ, k < j → z + k ≠ 0) :
    Complex.Gamma z = Complex.Gamma (z + j) / ∏ k ∈ Finset.range j, (z + k) := by
  induction j with
  | zero => simp
  | succ m ih =>
    have hm : ∀ k : ℕ, k < m → z + k ≠ 0 := fun k hk ↦ hz k (Nat.lt_succ_of_lt hk)
    have hmz : z + (m : ℂ) ≠ 0 := hz m (Nat.lt_succ_self m)
    rw [ih hm, Finset.prod_range_succ,
      show z + ((m + 1 : ℕ) : ℂ) = (z + (m : ℂ)) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hmz]
    have hprod_ne : ∏ k ∈ Finset.range m, (z + k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦ hm k (Finset.mem_range.mp hk)
    field_simp [hmz, hprod_ne]

private lemma prod_range_neg_nat (j : ℕ) :
    ∏ k ∈ Finset.range j, (-(j : ℂ) + (k : ℂ)) = (-1 : ℂ) ^ j * (j ! : ℂ) := by
  induction j with
  | zero => simp
  | succ m ih =>
    have hsplit : ∏ k ∈ Finset.range (m + 1), (-((m + 1 : ℕ) : ℂ) + (k : ℂ)) =
        (-((m + 1 : ℕ) : ℂ)) * ∏ k ∈ Finset.range m, (-(m : ℂ) + (k : ℂ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hsplit, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_range_add_eq_ascPochhammer (z : ℂ) (j : ℕ) :
    ∏ k ∈ Finset.range j, (z + (k : ℂ)) = (ascPochhammer ℂ j).eval z := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_right]
    simp

private lemma csin_sub_nat_mul_pi (z : ℂ) (n : ℕ) :
    Complex.sin (z - (n : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ n * Complex.sin z := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show z - ((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) =
        (z - (m : ℂ) * (Real.pi : ℂ)) - (Real.pi : ℂ) by push_cast; ring,
      Complex.sin_sub_pi, ih, pow_succ]
    ring

private lemma csin_add_nat_mul_pi (z : ℂ) (n : ℕ) :
    Complex.sin (z + (n : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ n * Complex.sin z := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show z + ((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) =
        (z + (m : ℂ) * (Real.pi : ℂ)) + (Real.pi : ℂ) by push_cast; ring,
      Complex.sin_add_pi, ih, pow_succ]
    ring

/-- Reflection ratio relating `(x + c)_j / (c - x + 1)_j` to Gamma ratios for `x > 0`, `c < 0`,
`x + c ∉ -ℕ`, and `x - c ∉ ℤ`. -/
private lemma pochhammer_ratio_refl {x c : ℝ} (hx : 0 < x) (hc : c < 0)
    (hxc : ∀ k : ℕ, x + c + k ≠ 0) (hxmc : ∀ m : ℤ, x - c ≠ m) (j : ℕ) :
    (ascPochhammer ℂ j).eval ((x : ℂ) + c) /
        (ascPochhammer ℂ j).eval ((c : ℂ) - x + 1) =
      (-1 : ℂ) ^ j * (Complex.Gamma ((x : ℂ) + c + j) / Complex.Gamma ((x : ℂ) + c)) *
        (Complex.Gamma ((x : ℂ) - c - j) / Complex.Gamma ((x : ℂ) - c)) := by
  have hxc_ne : ∀ k : ℕ, (x : ℂ) + c ≠ -k := fun k h ↦ by
    have hre := congrArg Complex.re h; simp at hre
    exact hxc k (by linarith)
  have hcx_ne : ∀ k : ℕ, (c : ℂ) - x + 1 ≠ -k := fun k h ↦ by
    have hre := congrArg Complex.re h; simp at hre
    exact hxmc ((k : ℤ) + 1) (by push_cast; linarith)
  have hGx := Complex.Gamma_add_nat_div_Gamma_eq ((x : ℂ) + c) hxc_ne (n := j)
  have hGcx := Complex.Gamma_add_nat_div_Gamma_eq ((c : ℂ) - x + 1) hcx_ne (n := j)
  have hrefl : Complex.Gamma ((x : ℂ) - c - j) * Complex.Gamma ((c : ℂ) - x + 1 + j) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((x : ℂ) - c - j)) := by
    have h := Complex.Gamma_mul_Gamma_one_sub ((x : ℂ) - c - j)
    rwa [show 1 - ((x : ℂ) - c - j) = (c : ℂ) - x + 1 + j by ring] at h
  have hrefl0 : Complex.Gamma ((x : ℂ) - c) * Complex.Gamma ((c : ℂ) - x + 1) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((x : ℂ) - c)) := by
    have h := Complex.Gamma_mul_Gamma_one_sub ((x : ℂ) - c)
    rwa [show 1 - ((x : ℂ) - c) = (c : ℂ) - x + 1 by ring] at h
  have hsin_shift : Complex.sin ((Real.pi : ℂ) * ((x : ℂ) - c - j)) =
      (-1 : ℂ) ^ j * Complex.sin ((Real.pi : ℂ) * ((x : ℂ) - c)) := by
    rw [show (Real.pi : ℂ) * ((x : ℂ) - c - j) =
        (Real.pi : ℂ) * ((x : ℂ) - c) - (j : ℂ) * (Real.pi : ℂ) by ring]
    exact csin_sub_nat_mul_pi _ j
  have hG_xmc : Complex.Gamma ((x : ℂ) - c) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG_cx_j : Complex.Gamma ((c : ℂ) - x + 1 + j) ≠ 0 :=
    Complex.Gamma_ne_zero fun k h ↦ hcx_ne (k + j) (by push_cast; linear_combination h)
  have hm1_sq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
  have h1 : Complex.Gamma ((x : ℂ) - c - j) * Complex.Gamma ((c : ℂ) - x + 1 + j) =
      (-1 : ℂ) ^ j * (Complex.Gamma ((x : ℂ) - c) * Complex.Gamma ((c : ℂ) - x + 1)) := by
    rw [hrefl, hrefl0, hsin_shift]
    have hinv : ((-1 : ℂ) ^ j)⁻¹ = (-1 : ℂ) ^ j := inv_eq_of_mul_eq_one_right hm1_sq
    rw [div_mul_eq_div_div, div_eq_mul_inv (Real.pi : ℂ), hinv]
    ring
  have hsin_eq : Complex.Gamma ((x : ℂ) - c - j) / Complex.Gamma ((x : ℂ) - c) =
      (-1 : ℂ) ^ j * (Complex.Gamma ((c : ℂ) - x + 1) / Complex.Gamma ((c : ℂ) - x + 1 + j)) := by
    rw [mul_div_assoc', div_eq_div_iff hG_xmc hG_cx_j]
    linear_combination h1
  rw [← hGx, ← hGcx, hsin_eq]
  have hlhs : Complex.Gamma ((x : ℂ) + c + j) / Complex.Gamma ((x : ℂ) + c) /
        (Complex.Gamma ((c : ℂ) - x + 1 + j) / Complex.Gamma ((c : ℂ) - x + 1)) =
      (Complex.Gamma ((x : ℂ) + c + j) / Complex.Gamma ((x : ℂ) + c)) *
        (Complex.Gamma ((c : ℂ) - x + 1) / Complex.Gamma ((c : ℂ) - x + 1 + j)) := by
    rw [div_div_eq_mul_div, mul_div_assoc]
  rw [hlhs]
  calc (Complex.Gamma ((x : ℂ) + c + j) / Complex.Gamma ((x : ℂ) + c)) *
        (Complex.Gamma ((c : ℂ) - x + 1) / Complex.Gamma ((c : ℂ) - x + 1 + j))
      = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
          ((Complex.Gamma ((x : ℂ) + c + j) / Complex.Gamma ((x : ℂ) + c)) *
            (Complex.Gamma ((c : ℂ) - x + 1) / Complex.Gamma ((c : ℂ) - x + 1 + j))) := by
        rw [hm1_sq, one_mul]
    _ = _ := by ring

/-- Algebraic rewrite of the boundary discrete mass term into the Barnes-kernel residue form. -/
private lemma discreteMass_boundary_eq_residue {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (hc2 : ∀ m : ℤ, 2 * c ≠ m) (hac : ∀ k : ℕ, a + c + k ≠ 0) (hbc : ∀ k : ℕ, b + c + k ≠ 0)
    (hamc : ∀ m : ℤ, a - c ≠ m) (hbmc : ∀ m : ℤ, b - c ≠ m) {j₀ : ℕ}
    (hcj₀_lt : c + (j₀ : ℝ) < 0) :
    (((a : ℂ) + c + j₀) * ((b : ℂ) + c + j₀) * (2 * (c : ℂ) + j₀) /
        (2 * ((c : ℂ) + j₀))) * discreteMass a b c j₀ =
      -(((-1 : ℂ) ^ j₀ / (j₀ ! : ℂ)) *
        Complex.Gamma ((a : ℂ) - c - j₀) * Complex.Gamma ((b : ℂ) - c - j₀) *
        Complex.Gamma ((a : ℂ) + c + j₀ + 1) * Complex.Gamma ((b : ℂ) + c + j₀ + 1) *
        Complex.Gamma (2 * (c : ℂ) + j₀ + 1) * Complex.sin (2 * (Real.pi : ℂ) * c) /
        (Real.pi : ℂ)) := by
  have hac_ne : ∀ k : ℕ, (a : ℂ) + c ≠ -k := fun k h ↦ by
    have hre := congrArg Complex.re h; simp at hre; exact hac k (by linarith)
  have hbc_ne : ∀ k : ℕ, (b : ℂ) + c ≠ -k := fun k h ↦ by
    have hre := congrArg Complex.re h; simp at hre; exact hbc k (by linarith)
  have h2c_ne : ∀ k : ℕ, 2 * (c : ℂ) ≠ -k := fun k h ↦ by
    have hre := congrArg Complex.re h; simp at hre
    exact hc2 (-(k : ℤ)) (by push_cast; linarith)
  have hc_ne : ∀ k : ℕ, (c : ℂ) ≠ -k := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    exact hc2 (-(2 * (k : ℤ))) (by push_cast; linarith)
  have hc1_ne : ∀ k : ℕ, (c : ℂ) + 1 ≠ -k := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at hre
    exact hc2 (-(2 * ((k : ℤ) + 1))) (by push_cast; linarith)
  have hG2c := Complex.Gamma_add_nat_div_Gamma_eq (2 * (c : ℂ)) h2c_ne (n := j₀)
  have hGc := Complex.Gamma_add_nat_div_Gamma_eq (c : ℂ) hc_ne (n := j₀)
  have hGc1 := Complex.Gamma_add_nat_div_Gamma_eq ((c : ℂ) + 1) hc1_ne (n := j₀)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hsin_2c_ne : Complex.sin (2 * (Real.pi : ℂ) * c) ≠ 0 := by
    have harg : 2 * (Real.pi : ℂ) * c = (((2 * c) * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
    exact Real.sin_ne_zero_iff.mpr fun k hk ↦
      hc2 k (mul_right_cancel₀ Real.pi_pos.ne' (by linarith))
  have hG_ac : Complex.Gamma ((a : ℂ) + c) ≠ 0 := Complex.Gamma_ne_zero hac_ne
  have hG_bc : Complex.Gamma ((b : ℂ) + c) ≠ 0 := Complex.Gamma_ne_zero hbc_ne
  have hG_2c : Complex.Gamma (2 * (c : ℂ)) ≠ 0 := Complex.Gamma_ne_zero h2c_ne
  have hG_m2c : Complex.Gamma (-2 * (c : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG_c : Complex.Gamma (c : ℂ) ≠ 0 := Complex.Gamma_ne_zero hc_ne
  have hG_c_j : Complex.Gamma ((c : ℂ) + j₀) ≠ 0 :=
    Complex.Gamma_ne_zero fun k h ↦ hc_ne (k + j₀) (by push_cast; linear_combination h)
  have hGa_mc : Complex.Gamma ((a : ℂ) - c) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGb_mc : Complex.Gamma ((b : ℂ) - c) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hcj₀_ne : (c : ℂ) + j₀ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc_ne0 : (c : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2c0 : 2 * (c : ℂ) ≠ 0 := by simpa using h2c_ne 0
  have hc_ratio : (ascPochhammer ℂ j₀).eval ((c : ℂ) + 1) / (ascPochhammer ℂ j₀).eval (c : ℂ) =
      ((c : ℂ) + j₀) / (c : ℂ) := by
    rw [← hGc1, ← hGc, show (c : ℂ) + 1 + j₀ = ((c : ℂ) + j₀) + 1 by ring,
      Complex.Gamma_add_one _ hcj₀_ne, Complex.Gamma_add_one _ hc_ne0]
    field_simp [hc_ne0, hcj₀_ne, hG_c, hG_c_j]
  have ha_ratio' := pochhammer_ratio_refl ha hc hac hamc j₀
  have hb_ratio' := pochhammer_ratio_refl hb hc hbc hbmc j₀
  have h2c_ratio : (ascPochhammer ℂ j₀).eval (2 * (c : ℂ)) / Complex.Gamma (-2 * (c : ℂ)) =
      -(2 * (c : ℂ)) * Complex.Gamma (2 * (c : ℂ) + j₀) *
        Complex.sin (2 * (Real.pi : ℂ) * c) / (Real.pi : ℂ) := by
    rw [← hG2c, div_div]
    have hrefl_2c : Complex.Gamma (-2 * (c : ℂ)) * Complex.Gamma (1 + 2 * (c : ℂ)) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (-2 * (c : ℂ))) := by
      have h := Complex.Gamma_mul_Gamma_one_sub (-2 * (c : ℂ))
      rwa [show (1 : ℂ) - -2 * (c : ℂ) = 1 + 2 * (c : ℂ) by ring] at h
    have hsin_2c : Complex.sin ((Real.pi : ℂ) * (-2 * (c : ℂ))) =
        -Complex.sin (2 * (Real.pi : ℂ) * c) := by
      rw [show (Real.pi : ℂ) * (-2 * (c : ℂ)) = -(2 * (Real.pi : ℂ) * c) by ring, Complex.sin_neg]
    have hG1 : Complex.Gamma (1 + 2 * (c : ℂ)) = 2 * (c : ℂ) * Complex.Gamma (2 * (c : ℂ)) := by
      rw [show (1 : ℂ) + 2 * (c : ℂ) = 2 * (c : ℂ) + 1 by ring]
      exact Complex.Gamma_add_one _ h2c0
    have hprod : Complex.Gamma (-2 * (c : ℂ)) * (2 * (c : ℂ) * Complex.Gamma (2 * (c : ℂ))) *
        Complex.sin (2 * (Real.pi : ℂ) * c) = -(Real.pi : ℂ) := by
      rw [← hG1, hrefl_2c, hsin_2c, div_neg, neg_mul, div_mul_cancel₀ _ hsin_2c_ne]
    rw [div_eq_div_iff (mul_ne_zero hG_2c hG_m2c) hpi_ne]
    linear_combination Complex.Gamma (2 * (c : ℂ) + j₀) * hprod
  have ha_succ : ((a : ℂ) + c + j₀) * Complex.Gamma ((a : ℂ) + c + j₀) =
      Complex.Gamma ((a : ℂ) + c + j₀ + 1) :=
    (Complex.Gamma_add_one _ fun h ↦ hac j₀ (by
      have hre := congrArg Complex.re h; simp at hre; linarith)).symm
  have hb_succ : ((b : ℂ) + c + j₀) * Complex.Gamma ((b : ℂ) + c + j₀) =
      Complex.Gamma ((b : ℂ) + c + j₀ + 1) :=
    (Complex.Gamma_add_one _ fun h ↦ hbc j₀ (by
      have hre := congrArg Complex.re h; simp at hre; linarith)).symm
  have h2c_succ : (2 * (c : ℂ) + j₀) * Complex.Gamma (2 * (c : ℂ) + j₀) =
      Complex.Gamma (2 * (c : ℂ) + j₀ + 1) :=
    (Complex.Gamma_add_one _ fun h ↦ h2c_ne j₀ (by
      have hre := congrArg Complex.re h; simp at hre; linarith)).symm
  have hm1_sq : (-1 : ℂ) ^ j₀ * (-1 : ℂ) ^ j₀ = 1 := by rw [← mul_pow]; norm_num
  set Ga_mc := Complex.Gamma ((a : ℂ) - c)
  set Gb_mc := Complex.Gamma ((b : ℂ) - c)
  set Ga_pc := Complex.Gamma ((a : ℂ) + c)
  set Gb_pc := Complex.Gamma ((b : ℂ) + c)
  set Ga_j := Complex.Gamma ((a : ℂ) + c + j₀)
  set Gb_j := Complex.Gamma ((b : ℂ) + c + j₀)
  set Ga_mj := Complex.Gamma ((a : ℂ) - c - j₀)
  set Gb_mj := Complex.Gamma ((b : ℂ) - c - j₀)
  set P2c := (ascPochhammer ℂ j₀).eval (2 * (c : ℂ))
  set Gm2c := Complex.Gamma (-2 * (c : ℂ))
  have hdm : discreteMass a b c j₀ =
      (Ga_mc * Gb_mc * Ga_pc * Gb_pc / Gm2c) * ((-1 : ℂ) ^ j₀ / (j₀ ! : ℂ)) * P2c *
        ((ascPochhammer ℂ j₀).eval ((c : ℂ) + 1) / (ascPochhammer ℂ j₀).eval (c : ℂ)) *
        ((ascPochhammer ℂ j₀).eval ((a : ℂ) + c) /
          (ascPochhammer ℂ j₀).eval ((c : ℂ) - a + 1)) *
        ((ascPochhammer ℂ j₀).eval ((b : ℂ) + c) /
          (ascPochhammer ℂ j₀).eval ((c : ℂ) - b + 1)) := by
    rw [discreteMass_def]; ring
  rw [hdm, hc_ratio, ha_ratio', hb_ratio']
  have hcancel_a : Ga_mc * Ga_pc * (Ga_j / Ga_pc) * (Ga_mj / Ga_mc) = Ga_j * Ga_mj := by
    calc Ga_mc * Ga_pc * (Ga_j / Ga_pc) * (Ga_mj / Ga_mc)
        = (Ga_pc * (Ga_j / Ga_pc)) * (Ga_mc * (Ga_mj / Ga_mc)) := by ring
      _ = Ga_j * Ga_mj := by rw [mul_div_cancel₀ _ hG_ac, mul_div_cancel₀ _ hGa_mc]
  have hcancel_b : Gb_mc * Gb_pc * (Gb_j / Gb_pc) * (Gb_mj / Gb_mc) = Gb_j * Gb_mj := by
    calc Gb_mc * Gb_pc * (Gb_j / Gb_pc) * (Gb_mj / Gb_mc)
        = (Gb_pc * (Gb_j / Gb_pc)) * (Gb_mc * (Gb_mj / Gb_mc)) := by ring
      _ = Gb_j * Gb_mj := by rw [mul_div_cancel₀ _ hG_bc, mul_div_cancel₀ _ hGb_mc]
  have hcancel_c : ((c : ℂ) + j₀) / (c : ℂ) / (2 * ((c : ℂ) + j₀)) = 1 / (2 * (c : ℂ)) := by
    rw [div_div, show (c : ℂ) * (2 * ((c : ℂ) + j₀)) = ((c : ℂ) + j₀) * (2 * (c : ℂ)) by ring,
      div_mul_eq_div_div, div_self hcj₀_ne]
  have hstep1 :
      (((a : ℂ) + c + j₀) * ((b : ℂ) + c + j₀) * (2 * (c : ℂ) + j₀) /
          (2 * ((c : ℂ) + j₀))) *
        ((Ga_mc * Gb_mc * Ga_pc * Gb_pc / Gm2c) * ((-1 : ℂ) ^ j₀ / (j₀ ! : ℂ)) * P2c *
          (((c : ℂ) + j₀) / (c : ℂ)) *
          ((-1 : ℂ) ^ j₀ * (Ga_j / Ga_pc) * (Ga_mj / Ga_mc)) *
          ((-1 : ℂ) ^ j₀ * (Gb_j / Gb_pc) * (Gb_mj / Gb_mc))) =
      ((-1 : ℂ) ^ j₀ * (-1 : ℂ) ^ j₀) * ((-1 : ℂ) ^ j₀ / (j₀ ! : ℂ)) *
        (Ga_mc * Ga_pc * (Ga_j / Ga_pc) * (Ga_mj / Ga_mc)) *
        (Gb_mc * Gb_pc * (Gb_j / Gb_pc) * (Gb_mj / Gb_mc)) *
        ((a : ℂ) + c + j₀) * ((b : ℂ) + c + j₀) * (2 * (c : ℂ) + j₀) * (P2c / Gm2c) *
        (((c : ℂ) + j₀) / (c : ℂ) / (2 * ((c : ℂ) + j₀))) := by
    ring
  rw [hstep1, hm1_sq, one_mul, hcancel_a, hcancel_b, hcancel_c, h2c_ratio]
  have hcancel_2c : -(2 * (c : ℂ)) * (1 / (2 * (c : ℂ))) = -1 := by
    rw [neg_mul, mul_one_div, div_self h2c0]
  calc ((-1 : ℂ) ^ j₀ / (j₀ ! : ℂ)) * (Ga_j * Ga_mj) * (Gb_j * Gb_mj) *
        ((a : ℂ) + c + j₀) * ((b : ℂ) + c + j₀) * (2 * (c : ℂ) + j₀) *
        (-(2 * (c : ℂ)) * Complex.Gamma (2 * (c : ℂ) + j₀) *
          Complex.sin (2 * (Real.pi : ℂ) * c) / (Real.pi : ℂ)) * (1 / (2 * (c : ℂ)))
      = (-(2 * (c : ℂ)) * (1 / (2 * (c : ℂ)))) *
          (((-1 : ℂ) ^ j₀ / (j₀ ! : ℂ)) * Ga_mj * Gb_mj *
            (((a : ℂ) + c + j₀) * Ga_j) * (((b : ℂ) + c + j₀) * Gb_j) *
            ((2 * (c : ℂ) + j₀) * Complex.Gamma (2 * (c : ℂ) + j₀)) *
            Complex.sin (2 * (Real.pi : ℂ) * c) / (Real.pi : ℂ)) := by ring
    _ = _ := by rw [hcancel_2c, ha_succ, hb_succ, h2c_succ]; ring

/-! ### Section 3: Simple-Pole Residue Shift and Algebraic Telescoping for `c < 0` -/

/-- Simple-pole evaluation of the imaginary-axis integral of `barnesKernel` for `c < 0` with
`2c ∉ ℤ`, `a - c, b - c ∉ ℤ`, and `a + c, b + c ∉ -ℕ`. -/
private lemma contIntegral_one_add_one_sub_of_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c < 0) (hc2 : ∀ m : ℤ, 2 * c ≠ m)
    (hac : ∀ k : ℕ, a + c + k ≠ 0) (hbc : ∀ k : ℕ, b + c + k ≠ 0)
    (hamc : ∀ m : ℤ, a - c ≠ m) (hbmc : ∀ m : ℤ, b - c ≠ m) :
    let j₀ := massCount c - 1
    contIntegral a b (c + 1) (fun _ ↦ 1) -
        ((a : ℂ) + c) * ((b : ℂ) + c) * contIntegral a b c (fun _ ↦ 1) =
      (((a : ℂ) + c + j₀) * ((b : ℂ) + c + j₀) * (2 * (c : ℂ) + j₀) /
        (2 * ((c : ℂ) + j₀))) * discreteMass a b c j₀ := by
  intro j₀
  have hmc_pos : 0 < massCount c := (lt_massCount_iff c 0).mpr (by simpa using hc)
  have hj₀_lt : j₀ < massCount c := Nat.sub_lt hmc_pos zero_lt_one
  have hj₀_succ : j₀ + 1 = massCount c := Nat.sub_add_cancel hmc_pos
  have hcj₀_lt : c + (j₀ : ℝ) < 0 := (lt_massCount_iff c j₀).mp hj₀_lt
  have hcj₀_ge : 0 ≤ c + ((j₀ + 1 : ℕ) : ℝ) := by
    by_contra hlt; push Not at hlt
    have h1 := (lt_massCount_iff c (j₀ + 1)).mpr hlt
    omega
  have hcj₀_ne_half : c + (j₀ : ℝ) ≠ -(1 / 2 : ℝ) := by
    intro heq
    exact hc2 (-(2 * (j₀ : ℤ) + 1)) (by push_cast; linarith)
  have hcj₀_gt_neg1 : -1 < c + (j₀ : ℝ) := by
    have hne : c + ((j₀ + 1 : ℕ) : ℝ) ≠ 0 := fun h0' ↦
      hc2 (-(2 * ((j₀ : ℤ) + 1))) (by push_cast at h0' ⊢; linarith)
    have hpos : 0 < c + ((j₀ + 1 : ℕ) : ℝ) := lt_of_le_of_ne hcj₀_ge hne.symm
    push_cast at hpos; linarith
  have hcj₀_pos1 : 0 < c + (j₀ : ℝ) + 1 := by linarith
  have hGdiff_pos (x : ℝ) (hx : 0 < x) {z : ℂ} (hz : 0 ≤ z.re) :
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((x : ℂ) + w)) z := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGdiff_pos' (x : ℝ) (hx : 0 < x) {z : ℂ} (hz : z.re ≤ 1 / 2) :
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((x : ℂ) + 1 - w)) z := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGdiff_cj : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 →
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((c : ℂ) + w + ((j₀ + 1 : ℕ) : ℂ))) z := by
    intro z hz0 _
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGdiff_cj' : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 →
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((c : ℂ) + 1 - w + ((j₀ + 1 : ℕ) : ℂ))) z := by
    intro z _ hz1
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmass_rew := discreteMass_boundary_eq_residue ha hb hc hc2 hac hbc hamc hbmc hcj₀_lt
  have hsin_c_neg : Complex.sin (2 * (Real.pi : ℂ) * (-((c : ℂ) + j₀))) =
      -Complex.sin (2 * (Real.pi : ℂ) * c) := by
    have h1 : 2 * (Real.pi : ℂ) * (-((c : ℂ) + j₀)) =
        -(2 * (Real.pi : ℂ) * c) - ((2 * j₀ : ℕ) : ℂ) * (Real.pi : ℂ) := by push_cast; ring
    rw [h1, csin_sub_nat_mul_pi]
    have hpow : (-1 : ℂ) ^ (2 * j₀) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul, Complex.sin_neg]
  have hsin_c_pos : Complex.sin (2 * (Real.pi : ℂ) * ((c : ℂ) + 1 + j₀)) =
      Complex.sin (2 * (Real.pi : ℂ) * c) := by
    have h1 : 2 * (Real.pi : ℂ) * ((c : ℂ) + 1 + j₀) =
        2 * (Real.pi : ℂ) * c + ((2 * (j₀ + 1) : ℕ) : ℂ) * (Real.pi : ℂ) := by push_cast; ring
    rw [h1, csin_add_nat_mul_pi]
    have hpow : (-1 : ℂ) ^ (2 * (j₀ + 1)) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul]
  have hinv_m1 : 1 / ((-1 : ℂ) ^ j₀ * (j₀ ! : ℂ)) = (-1 : ℂ) ^ j₀ / (j₀ ! : ℂ) := by
    have hm1 : (-1 : ℂ) ^ j₀ ≠ 0 := pow_ne_zero _ (by norm_num)
    have hm1_sq : (-1 : ℂ) ^ j₀ * (-1 : ℂ) ^ j₀ = 1 := by rw [← mul_pow]; norm_num
    have hfj : (j₀ ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j₀)
    rw [div_eq_div_iff (mul_ne_zero hm1 hfj) hfj]
    linear_combination -(j₀ ! : ℂ) * hm1_sq
  rcases lt_or_gt_of_ne hcj₀_ne_half with hlt | hgt
  · -- Case B: `-1 < c + j₀ < -1/2`, unique pole is `s₀ = c + 1 + j₀ ∈ (0, 1/2)` from `Γ(c + 1 - z)`
    set s₀ : ℂ := ((c + 1 + j₀ : ℝ) : ℂ)
    have hs₀_lo : 0 < s₀.re := by simp [s₀]; linarith
    have hs₀_hi : s₀.re < 1 / 2 := by simp [s₀]; linarith
    let F : ℂ → ℂ := fun z ↦
      Complex.Gamma ((a : ℂ) + z) * Complex.Gamma ((b : ℂ) + z) *
        Complex.Gamma ((c : ℂ) + z) *
        Complex.Gamma ((a : ℂ) + 1 - z) * Complex.Gamma ((b : ℂ) + 1 - z) *
        (Complex.Gamma ((c : ℂ) + 1 - z + ((j₀ + 1 : ℕ) : ℂ)) /
          ∏ k ∈ Finset.range j₀, ((c : ℂ) + 1 - z + (k : ℂ))) *
        Complex.sin (2 * (Real.pi : ℂ) * z) / (Real.pi : ℂ)
    have hK_diff_c : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 →
        DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((c : ℂ) + w)) z := by
      intro z hz0 hz1
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
      have hre := congrArg Complex.re hm; simp at hre
      have hm_le : m ≤ j₀ := by
        by_contra hgt_m; push Not at hgt_m
        have h1 : (j₀ + 1 : ℝ) ≤ m := by exact_mod_cast hgt_m
        linarith
      rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt
      · linarith
      · have hle_j : (m + 1 : ℝ) ≤ j₀ := by exact_mod_cast hm_lt
        linarith
    have hprod_ne : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 →
        ∏ k ∈ Finset.range j₀, ((c : ℂ) + 1 - z + (k : ℂ)) ≠ 0 := by
      intro z hz0 hz1
      refine Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦ ?_
      have hre := congrArg Complex.re h0; simp at hre
      have hk1 : (k + 1 : ℝ) ≤ j₀ := by exact_mod_cast Finset.mem_range.mp hk
      linarith
    have hF_diff : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → DifferentiableAt ℂ F z := by
      intro z hz0 hz1
      unfold F
      refine (((((((hGdiff_pos a ha hz0).mul (hGdiff_pos b hb hz0)).mul
        (hK_diff_c z hz0 hz1)).mul (hGdiff_pos' a ha hz1)).mul (hGdiff_pos' b hb hz1)).mul
        ((hGdiff_cj' z hz0 hz1).div ?_ (hprod_ne z hz0 hz1))).mul ?_).div_const _
      · fun_prop
      · exact (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)) z
    have hK_eq : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → z ≠ s₀ →
        barnesKernel a b c z = (z - s₀)⁻¹ * F z := by
      intro z hz0 hz1 hne
      have hnon : ∀ k : ℕ, k < j₀ + 1 → (c : ℂ) + 1 - z + (k : ℂ) ≠ 0 := by
        intro k hk h0
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk_lt
        · apply hne; apply Complex.ext
          · have hre := congrArg Complex.re h0; simp [s₀] at hre ⊢; linarith
          · have him := congrArg Complex.im h0; simp [s₀] at him ⊢; linarith
        · have hre := congrArg Complex.re h0; simp at hre
          have hk1 : (k + 1 : ℝ) ≤ j₀ := by exact_mod_cast hk_lt
          linarith
      have hG := Gamma_eq_Gamma_add_nat_div_prod hnon
      rw [Finset.prod_range_succ,
        show (c : ℂ) + 1 - z + (j₀ : ℂ) = -(z - s₀) by simp [s₀]; ring] at hG
      rw [barnesKernel_def]
      dsimp only [F]
      rw [hG]
      have hzs : z - s₀ ≠ 0 := sub_ne_zero.mpr hne
      have hpr := hprod_ne z hz0 hz1
      have hdiv_step :
          Complex.Gamma ((c : ℂ) + 1 - z + ((j₀ + 1 : ℕ) : ℂ)) /
              ((∏ k ∈ Finset.range j₀, ((c : ℂ) + 1 - z + (k : ℂ))) * -(z - s₀)) =
            -((z - s₀)⁻¹ * (Complex.Gamma ((c : ℂ) + 1 - z + ((j₀ + 1 : ℕ) : ℂ)) /
              ∏ k ∈ Finset.range j₀, ((c : ℂ) + 1 - z + (k : ℂ)))) := by
        rw [mul_neg, div_neg, div_mul_eq_div_div, div_eq_mul_inv]; ring
      rw [hdiv_step]
      ring
    have hshift := vertical_shift_zero_to_half hs₀_lo hs₀_hi hF_diff hK_eq
      (barnesKernel_strip_decay a b c) (integral_barnesKernel_half_eq_zero a b c)
    have himag := integral_barnesKernel_imag_eq ha hb c hshift.1
    rw [hshift.2] at himag
    have hFs₀ : F s₀ =
        (((-1 : ℂ) ^ j₀ / (j₀ ! : ℂ)) *
          Complex.Gamma ((a : ℂ) - c - j₀) * Complex.Gamma ((b : ℂ) - c - j₀) *
          Complex.Gamma ((a : ℂ) + c + j₀ + 1) * Complex.Gamma ((b : ℂ) + c + j₀ + 1) *
          Complex.Gamma (2 * (c : ℂ) + j₀ + 1) * Complex.sin (2 * (Real.pi : ℂ) * c) /
          (Real.pi : ℂ)) := by
      have hprod_eval : ∏ k ∈ Finset.range j₀, ((c : ℂ) + 1 - s₀ + (k : ℂ)) =
          (-1 : ℂ) ^ j₀ * (j₀ ! : ℂ) := by
        rw [← prod_range_neg_nat j₀]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp only [s₀]; push_cast; ring
      have hc1 : (c : ℂ) + s₀ = 2 * (c : ℂ) + j₀ + 1 := by simp [s₀]; ring
      have ha1 : (a : ℂ) + s₀ = (a : ℂ) + c + j₀ + 1 := by simp [s₀]; ring
      have hb1 : (b : ℂ) + s₀ = (b : ℂ) + c + j₀ + 1 := by simp [s₀]; ring
      have ha2 : (a : ℂ) + 1 - s₀ = (a : ℂ) - c - j₀ := by simp [s₀]; ring
      have hb2 : (b : ℂ) + 1 - s₀ = (b : ℂ) - c - j₀ := by simp [s₀]; ring
      have hG0 : Complex.Gamma ((c : ℂ) + 1 - s₀ + ((j₀ + 1 : ℕ) : ℂ)) = 1 := by
        rw [show (c : ℂ) + 1 - s₀ + ((j₀ + 1 : ℕ) : ℂ) = 1 by simp [s₀],
          Complex.Gamma_one]
      have hsin_s : Complex.sin (2 * (Real.pi : ℂ) * s₀) = Complex.sin (2 * (Real.pi : ℂ) * c) := by
        simpa [s₀] using hsin_c_pos
      dsimp only [F]
      rw [hprod_eval, hG0, ha1, hb1, hc1, ha2, hb2, hsin_s, hinv_m1]
      ring
    rw [hmass_rew, ← hFs₀]
    exact himag.symm
  · -- Case A: `-1/2 < c + j₀ < 0`, unique pole is `s₀ = -(c + j₀) ∈ (0, 1/2)` from `Γ(c + z)`
    set s₀ : ℂ := ((-c - j₀ : ℝ) : ℂ)
    have hs₀_lo : 0 < s₀.re := by simp [s₀]; linarith
    have hs₀_hi : s₀.re < 1 / 2 := by simp [s₀]; linarith
    let F : ℂ → ℂ := fun z ↦
      -Complex.Gamma ((a : ℂ) + z) * Complex.Gamma ((b : ℂ) + z) *
        (Complex.Gamma ((c : ℂ) + z + ((j₀ + 1 : ℕ) : ℂ)) /
          ∏ k ∈ Finset.range j₀, ((c : ℂ) + z + (k : ℂ))) *
        Complex.Gamma ((a : ℂ) + 1 - z) * Complex.Gamma ((b : ℂ) + 1 - z) *
        Complex.Gamma ((c : ℂ) + 1 - z) *
        Complex.sin (2 * (Real.pi : ℂ) * z) / (Real.pi : ℂ)
    have hK_diff_c' : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 →
        DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((c : ℂ) + 1 - w)) z := by
      intro z hz0 hz1
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp z (by fun_prop)
      have hre := congrArg Complex.re hm; simp at hre
      have hm_le : m ≤ j₀ := by
        by_contra hgt_m; push Not at hgt_m
        have h1 : (j₀ + 1 : ℝ) ≤ m := by exact_mod_cast hgt_m
        linarith
      rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt
      · linarith
      · have hle_j : (m + 1 : ℝ) ≤ j₀ := by exact_mod_cast hm_lt
        linarith
    have hprod_ne : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 →
        ∏ k ∈ Finset.range j₀, ((c : ℂ) + z + (k : ℂ)) ≠ 0 := by
      intro z hz0 hz1
      refine Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦ ?_
      have hre := congrArg Complex.re h0; simp at hre
      have hk1 : (k + 1 : ℝ) ≤ j₀ := by exact_mod_cast Finset.mem_range.mp hk
      linarith
    have hF_diff : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → DifferentiableAt ℂ F z := by
      intro z hz0 hz1
      dsimp only [F]
      refine (((((((hGdiff_pos a ha hz0).neg.mul (hGdiff_pos b hb hz0)).mul
        ((hGdiff_cj z hz0 hz1).div ?_ (hprod_ne z hz0 hz1))).mul
        (hGdiff_pos' a ha hz1)).mul (hGdiff_pos' b hb hz1)).mul
        (hK_diff_c' z hz0 hz1)).mul ?_).div_const _
      · fun_prop
      · exact (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)) z
    have hK_eq : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 → z ≠ s₀ →
        barnesKernel a b c z = (z - s₀)⁻¹ * F z := by
      intro z hz0 hz1 hne
      have hnon : ∀ k : ℕ, k < j₀ + 1 → (c : ℂ) + z + (k : ℂ) ≠ 0 := by
        intro k hk h0
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk_lt
        · apply hne; apply Complex.ext
          · have hre := congrArg Complex.re h0; simp [s₀] at hre ⊢; linarith
          · have him := congrArg Complex.im h0; simp [s₀] at him ⊢; linarith
        · have hre := congrArg Complex.re h0; simp at hre
          have hk1 : (k + 1 : ℝ) ≤ j₀ := by exact_mod_cast hk_lt
          linarith
      have hG := Gamma_eq_Gamma_add_nat_div_prod hnon
      rw [Finset.prod_range_succ,
        show (c : ℂ) + z + (j₀ : ℂ) = z - s₀ by simp [s₀]; ring] at hG
      rw [barnesKernel_def]
      dsimp only [F]
      rw [hG]
      have hdiv_step :
          Complex.Gamma ((c : ℂ) + z + ((j₀ + 1 : ℕ) : ℂ)) /
              ((∏ k ∈ Finset.range j₀, ((c : ℂ) + z + (k : ℂ))) * (z - s₀)) =
            (z - s₀)⁻¹ * (Complex.Gamma ((c : ℂ) + z + ((j₀ + 1 : ℕ) : ℂ)) /
              ∏ k ∈ Finset.range j₀, ((c : ℂ) + z + (k : ℂ))) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv]; ring
      rw [hdiv_step]
      ring
    have hshift := vertical_shift_zero_to_half hs₀_lo hs₀_hi hF_diff hK_eq
      (barnesKernel_strip_decay a b c) (integral_barnesKernel_half_eq_zero a b c)
    have himag := integral_barnesKernel_imag_eq ha hb c hshift.1
    rw [hshift.2] at himag
    have hFs₀ : F s₀ =
        (((-1 : ℂ) ^ j₀ / (j₀ ! : ℂ)) *
          Complex.Gamma ((a : ℂ) - c - j₀) * Complex.Gamma ((b : ℂ) - c - j₀) *
          Complex.Gamma ((a : ℂ) + c + j₀ + 1) * Complex.Gamma ((b : ℂ) + c + j₀ + 1) *
          Complex.Gamma (2 * (c : ℂ) + j₀ + 1) * Complex.sin (2 * (Real.pi : ℂ) * c) /
          (Real.pi : ℂ)) := by
      have hprod_eval : ∏ k ∈ Finset.range j₀, ((c : ℂ) + s₀ + (k : ℂ)) =
          (-1 : ℂ) ^ j₀ * (j₀ ! : ℂ) := by
        rw [← prod_range_neg_nat j₀]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp only [s₀]; push_cast; ring
      have hc1 : (c : ℂ) + 1 - s₀ = 2 * (c : ℂ) + j₀ + 1 := by simp [s₀]; ring
      have ha1 : (a : ℂ) + s₀ = (a : ℂ) - c - j₀ := by simp [s₀]; ring
      have hb1 : (b : ℂ) + s₀ = (b : ℂ) - c - j₀ := by simp [s₀]; ring
      have ha2 : (a : ℂ) + 1 - s₀ = (a : ℂ) + c + j₀ + 1 := by simp [s₀]; ring
      have hb2 : (b : ℂ) + 1 - s₀ = (b : ℂ) + c + j₀ + 1 := by simp [s₀]; ring
      have hG0 : Complex.Gamma ((c : ℂ) + s₀ + ((j₀ + 1 : ℕ) : ℂ)) = 1 := by
        rw [show (c : ℂ) + s₀ + ((j₀ + 1 : ℕ) : ℂ) = 1 by simp [s₀]; ring,
          Complex.Gamma_one]
      have hsin_s : Complex.sin (2 * (Real.pi : ℂ) * s₀) =
          -Complex.sin (2 * (Real.pi : ℂ) * c) := by
        rw [show s₀ = -((c : ℂ) + j₀) by simp [s₀]; ring]
        exact hsin_c_neg
      dsimp only [F]
      rw [hprod_eval, hG0, ha1, hb1, hc1, ha2, hb2, hsin_s, hinv_m1]
      ring
    rw [hmass_rew, ← hFs₀]
    exact himag.symm

/-- Downward shift step for `discreteMass` in `c`:
for `a, b > 0`, `a + c ≠ 0`, `b + c ≠ 0`, and `m < massCount (c + 1)`,
`discreteMass a b (c + 1) m = -(m + 1)(2c + m + 1) discreteMass a b c (m + 1)`. -/
theorem discreteMass_add_one_c_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac0 : a + c ≠ 0) (hbc0 : b + c ≠ 0) (m : ℕ) (hm : m < massCount (c + 1)) :
    discreteMass a b (c + 1) m =
      (-(m + 1 : ℂ)) * (2 * (c : ℂ) + (m + 1 : ℂ)) * discreteMass a b c (m + 1) := by
  have hcm1 : c + 1 + (m : ℝ) < 0 := (lt_massCount_iff (c + 1) m).mp hm
  have hc1_neg : c + 1 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne_c : (c : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_ac : (a : ℂ) + c ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact hac0 hre
  have hne_bc : (b : ℂ) + c ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact hbc0 hre
  have hne_2c1 : -2 * (c : ℂ) - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_2c2 : -2 * (c : ℂ) - 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_ac1 : (a : ℂ) - c - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_bc1 : (b : ℂ) - c - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_c1 : (c : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_2c1' : 2 * (c : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_ca1 : (c : ℂ) - a + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_cb1 : (c : ℂ) - b + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_mfac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hne_m1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hne_Gm2c : Complex.Gamma (-2 * (c : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  -- Gamma identities
  have hGa_plus : Complex.Gamma ((a : ℂ) + ((c + 1 : ℝ) : ℂ)) =
      ((a : ℂ) + c) * Complex.Gamma ((a : ℂ) + c) := by
    rw [show (a : ℂ) + ((c + 1 : ℝ) : ℂ) = ((a : ℂ) + c) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne_ac]
  have hGb_plus : Complex.Gamma ((b : ℂ) + ((c + 1 : ℝ) : ℂ)) =
      ((b : ℂ) + c) * Complex.Gamma ((b : ℂ) + c) := by
    rw [show (b : ℂ) + ((c + 1 : ℝ) : ℂ) = ((b : ℂ) + c) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne_bc]
  have hGa_minus : Complex.Gamma ((a : ℂ) - ((c + 1 : ℝ) : ℂ)) =
      Complex.Gamma ((a : ℂ) - c) / ((a : ℂ) - c - 1) := by
    have h1 := Complex.Gamma_add_one ((a : ℂ) - c - 1) hne_ac1
    rw [show (a : ℂ) - c - 1 + 1 = (a : ℂ) - c by ring] at h1
    rw [show (a : ℂ) - ((c + 1 : ℝ) : ℂ) = (a : ℂ) - c - 1 by push_cast; ring, h1,
      mul_div_cancel_left₀ _ hne_ac1]
  have hGb_minus : Complex.Gamma ((b : ℂ) - ((c + 1 : ℝ) : ℂ)) =
      Complex.Gamma ((b : ℂ) - c) / ((b : ℂ) - c - 1) := by
    have h1 := Complex.Gamma_add_one ((b : ℂ) - c - 1) hne_bc1
    rw [show (b : ℂ) - c - 1 + 1 = (b : ℂ) - c by ring] at h1
    rw [show (b : ℂ) - ((c + 1 : ℝ) : ℂ) = (b : ℂ) - c - 1 by push_cast; ring, h1,
      mul_div_cancel_left₀ _ hne_bc1]
  have hG2c : Complex.Gamma (-2 * ((c + 1 : ℝ) : ℂ)) =
      Complex.Gamma (-2 * (c : ℂ)) / ((-2 * (c : ℂ) - 1) * (-2 * (c : ℂ) - 2)) := by
    have h1 := Complex.Gamma_add_one (-2 * (c : ℂ) - 2) hne_2c2
    have h2 := Complex.Gamma_add_one (-2 * (c : ℂ) - 1) hne_2c1
    rw [show -2 * (c : ℂ) - 2 + 1 = -2 * (c : ℂ) - 1 by ring] at h1
    rw [show -2 * (c : ℂ) - 1 + 1 = -2 * (c : ℂ) by ring] at h2
    rw [show -2 * ((c + 1 : ℝ) : ℂ) = -2 * (c : ℂ) - 2 by push_cast; ring, h2, h1, ← mul_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero hne_2c1 hne_2c2)]
  -- Pochhammer shift identities
  have hP_shift (x : ℂ) :
      (ascPochhammer ℂ (m + 1)).eval x = x * (ascPochhammer ℂ m).eval (x + 1) := by
    rw [ascPochhammer_succ_left]; simp
  have hP_2c_div : (ascPochhammer ℂ m).eval (2 * ((c + 1 : ℝ) : ℂ)) =
      (2 * (c : ℂ) + (m + 1 : ℂ)) * (ascPochhammer ℂ (m + 1)).eval (2 * (c : ℂ)) /
        (2 * (c : ℂ) * (2 * (c : ℂ) + 1)) := by
    have h1 := ascPochhammer_eval_succ (S := ℂ) (m + 1) (2 * (c : ℂ))
    have h2 : (ascPochhammer ℂ (m + 1)).eval (2 * (c : ℂ) + 1) =
        (2 * (c : ℂ) + 1) * (ascPochhammer ℂ m).eval (2 * ((c + 1 : ℝ) : ℂ)) := by
      rw [hP_shift]; congr 2; push_cast; ring
    rw [h2] at h1
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hne_c) hne_2c1')]
    push_cast at h1 ⊢
    linear_combination h1
  have hP_c1_div : (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) + 1) =
      (ascPochhammer ℂ (m + 1)).eval ((c : ℂ) + 1) / ((c : ℂ) + 1) := by
    rw [eq_div_iff hne_c1, hP_shift]
    have h1 : (((c + 1 : ℝ) : ℂ) + 1) = ((c : ℂ) + 1) + 1 := by push_cast; ring
    rw [h1]; ring
  have hP_c : (ascPochhammer ℂ (m + 1)).eval (c : ℂ) =
      (c : ℂ) * (ascPochhammer ℂ m).eval ((c + 1 : ℝ) : ℂ) := by
    rw [hP_shift]; push_cast; rfl
  have hP_ac : (ascPochhammer ℂ (m + 1)).eval ((a : ℂ) + c) =
      ((a : ℂ) + c) * (ascPochhammer ℂ m).eval ((a : ℂ) + ((c + 1 : ℝ) : ℂ)) := by
    rw [hP_shift]; congr 2; push_cast; ring
  have hP_bc : (ascPochhammer ℂ (m + 1)).eval ((b : ℂ) + c) =
      ((b : ℂ) + c) * (ascPochhammer ℂ m).eval ((b : ℂ) + ((c + 1 : ℝ) : ℂ)) := by
    rw [hP_shift]; congr 2; push_cast; ring
  have hP_ca : (ascPochhammer ℂ (m + 1)).eval ((c : ℂ) - a + 1) =
      ((c : ℂ) - a + 1) * (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) - a + 1) := by
    rw [hP_shift]; congr 2; push_cast; ring
  have hP_cb : (ascPochhammer ℂ (m + 1)).eval ((c : ℂ) - b + 1) =
      ((c : ℂ) - b + 1) * (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) - b + 1) := by
    rw [hP_shift]; congr 2; push_cast; ring
  have hPm_ne (x : ℝ) (hx : ∀ k : ℕ, k < m → x + k ≠ 0) :
      (ascPochhammer ℂ m).eval (x : ℂ) ≠ 0 := by
    rw [← prod_range_add_eq_ascPochhammer]
    refine Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    exact hx k (Finset.mem_range.mp hk) hre
  have hne_Pc : (ascPochhammer ℂ m).eval ((c + 1 : ℝ) : ℂ) ≠ 0 :=
    hPm_ne (c + 1) fun k hk ↦ by
      have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk.le
      linarith
  have hne_Pca : (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) - a + 1) ≠ 0 := by
    rw [show ((c + 1 : ℝ) : ℂ) - a + 1 = ((c + 2 - a : ℝ) : ℂ) by push_cast; ring]
    exact hPm_ne (c + 2 - a) fun k hk ↦ by
      have hk1 : (k + 1 : ℝ) ≤ m := by exact_mod_cast hk
      linarith
  have hne_Pcb : (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) - b + 1) ≠ 0 := by
    rw [show ((c + 1 : ℝ) : ℂ) - b + 1 = ((c + 2 - b : ℝ) : ℂ) by push_cast; ring]
    exact hPm_ne (c + 2 - b) fun k hk ↦ by
      have hk1 : (k + 1 : ℝ) ≤ m := by exact_mod_cast hk
      linarith
  have hpref :
      Complex.Gamma ((a : ℂ) - ((c + 1 : ℝ) : ℂ)) * Complex.Gamma ((b : ℂ) - ((c + 1 : ℝ) : ℂ)) *
        Complex.Gamma ((a : ℂ) + ((c + 1 : ℝ) : ℂ)) * Complex.Gamma ((b : ℂ) + ((c + 1 : ℝ) : ℂ)) /
        Complex.Gamma (-2 * ((c + 1 : ℝ) : ℂ)) =
      (Complex.Gamma ((a : ℂ) - c) * Complex.Gamma ((b : ℂ) - c) *
        Complex.Gamma ((a : ℂ) + c) * Complex.Gamma ((b : ℂ) + c) /
        Complex.Gamma (-2 * (c : ℂ))) *
        (((a : ℂ) + c) * ((b : ℂ) + c) * (2 * (c : ℂ) + 1) * (2 * ((c : ℂ) + 1)) /
          (((a : ℂ) - c - 1) * ((b : ℂ) - c - 1))) := by
    rw [hGa_plus, hGb_plus, hGa_minus, hGb_minus, hG2c]
    have h2c2_eq : -2 * (c : ℂ) - 2 = -(2 * ((c : ℂ) + 1)) := by ring
    have h2c1_eq : -2 * (c : ℂ) - 1 = -(2 * (c : ℂ) + 1) := by ring
    rw [h2c2_eq, h2c1_eq]
    field_simp [hne_ac1, hne_bc1, hne_2c1', hne_c1, hne_Gm2c]
  have hfrac :
      ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (2 * ((c + 1 : ℝ) : ℂ)) *
          (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) + 1) *
          (ascPochhammer ℂ m).eval ((a : ℂ) + ((c + 1 : ℝ) : ℂ)) *
          (ascPochhammer ℂ m).eval ((b : ℂ) + ((c + 1 : ℝ) : ℂ))) /
        ((m ! : ℂ) * (ascPochhammer ℂ m).eval ((c + 1 : ℝ) : ℂ) *
          (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) - a + 1) *
          (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) - b + 1)) *
        (((a : ℂ) + c) * ((b : ℂ) + c) * (2 * (c : ℂ) + 1) * (2 * ((c : ℂ) + 1)) /
          (((a : ℂ) - c - 1) * ((b : ℂ) - c - 1))) =
      (-(m + 1 : ℂ)) * (2 * (c : ℂ) + (m + 1 : ℂ)) *
        (((-1 : ℂ) ^ (m + 1) * (ascPochhammer ℂ (m + 1)).eval (2 * (c : ℂ)) *
            (ascPochhammer ℂ (m + 1)).eval ((c : ℂ) + 1) *
            (ascPochhammer ℂ (m + 1)).eval ((a : ℂ) + c) *
            (ascPochhammer ℂ (m + 1)).eval ((b : ℂ) + c)) /
          (((m + 1)! : ℕ) * (ascPochhammer ℂ (m + 1)).eval (c : ℂ) *
            (ascPochhammer ℂ (m + 1)).eval ((c : ℂ) - a + 1) *
            (ascPochhammer ℂ (m + 1)).eval ((c : ℂ) - b + 1))) := by
    rw [hP_2c_div, hP_c1_div, hP_c, hP_ac, hP_bc, hP_ca, hP_cb, Nat.factorial_succ, pow_succ]
    have hfac_cast : (((m + 1) * m ! : ℕ) : ℂ) = ((m : ℂ) + 1) * (m ! : ℂ) := by
      push_cast; ring
    rw [hfac_cast]
    have hca_eq : (c : ℂ) - a + 1 = -((a : ℂ) - c - 1) := by ring
    have hcb_eq : (c : ℂ) - b + 1 = -((b : ℂ) - c - 1) := by ring
    rw [hca_eq, hcb_eq]
    field_simp [hne_c, hne_c1, hne_ac1, hne_bc1, hne_2c1', hne_mfac, hne_m1,
      hne_Pc, hne_Pca, hne_Pcb]
  rw [discreteMass_def, discreteMass_def, hpref]
  calc _ = (Complex.Gamma ((a : ℂ) - c) * Complex.Gamma ((b : ℂ) - c) *
              Complex.Gamma ((a : ℂ) + c) * Complex.Gamma ((b : ℂ) + c) /
              Complex.Gamma (-2 * (c : ℂ))) *
            ((((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (2 * ((c + 1 : ℝ) : ℂ)) *
                (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) + 1) *
                (ascPochhammer ℂ m).eval ((a : ℂ) + ((c + 1 : ℝ) : ℂ)) *
                (ascPochhammer ℂ m).eval ((b : ℂ) + ((c + 1 : ℝ) : ℂ))) /
              ((m ! : ℂ) * (ascPochhammer ℂ m).eval ((c + 1 : ℝ) : ℂ) *
                (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) - a + 1) *
                (ascPochhammer ℂ m).eval (((c + 1 : ℝ) : ℂ) - b + 1))) *
              (((a : ℂ) + c) * ((b : ℂ) + c) * (2 * (c : ℂ) + 1) * (2 * ((c : ℂ) + 1)) /
                (((a : ℂ) - c - 1) * ((b : ℂ) - c - 1)))) := by ring
    _ = _ := by rw [hfrac]; ring

/-- One-step ratio identity for `discreteMass`: for `a, b > 0`, `c < 0`, `j + 1 < massCount c`,
expressing `discreteMass a b c (j + 1)` in terms of `discreteMass a b c j`. -/
private lemma discreteMass_succ_ratio {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {j : ℕ} (hj : j + 1 < massCount c) :
    ((j : ℂ) + 1) * ((c : ℂ) + j) * ((c : ℂ) - a + 1 + j) * ((c : ℂ) - b + 1 + j) *
        discreteMass a b c (j + 1) =
      -((2 * (c : ℂ) + j) * ((c : ℂ) + 1 + j) * ((a : ℂ) + c + j) * ((b : ℂ) + c + j)) *
        discreteMass a b c j := by
  have hcj1 : c + ((j + 1 : ℕ) : ℝ) < 0 := (lt_massCount_iff c (j + 1)).mp hj
  have hcj : c + (j : ℝ) < 0 := by push_cast at hcj1; linarith
  have hne_Pj (x : ℝ) (hx : ∀ k : ℕ, k < j + 1 → x + k ≠ 0) :
      (ascPochhammer ℂ j).eval (x : ℂ) ≠ 0 := by
    rw [← prod_range_add_eq_ascPochhammer]
    refine Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    exact hx k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)) hre
  have hne_Pc : (ascPochhammer ℂ j).eval (c : ℂ) ≠ 0 :=
    hne_Pj c fun k hk ↦ by
      have hk' : (k : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hk
      linarith
  have hne_Pca : (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1) ≠ 0 := by
    rw [show (c : ℂ) - a + 1 = ((c - a + 1 : ℝ) : ℂ) by push_cast; ring]
    exact hne_Pj (c - a + 1) fun k hk ↦ by
      have hk' : (k : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hk
      push_cast at hcj1; linarith
  have hne_Pcb : (ascPochhammer ℂ j).eval ((c : ℂ) - b + 1) ≠ 0 := by
    rw [show (c : ℂ) - b + 1 = ((c - b + 1 : ℝ) : ℂ) by push_cast; ring]
    exact hne_Pj (c - b + 1) fun k hk ↦ by
      have hk' : (k : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hk
      push_cast at hcj1; linarith
  have hne_jfac : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hne_j1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hne_cj : (c : ℂ) + j ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne_caj : (c : ℂ) - a + 1 + j ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; push_cast at hcj1; linarith
  have hne_cbj : (c : ℂ) - b + 1 + j ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; push_cast at hcj1; linarith
  rw [discreteMass_def, discreteMass_def]
  simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ, pow_succ]
  set Pref := Complex.Gamma ((a : ℂ) - c) * Complex.Gamma ((b : ℂ) - c) *
    Complex.Gamma ((a : ℂ) + c) * Complex.Gamma ((b : ℂ) + c) / Complex.Gamma (-2 * (c : ℂ))
  set P1 := (ascPochhammer ℂ j).eval (2 * (c : ℂ))
  set P2 := (ascPochhammer ℂ j).eval ((c : ℂ) + 1)
  set P3 := (ascPochhammer ℂ j).eval ((a : ℂ) + c)
  set P4 := (ascPochhammer ℂ j).eval ((b : ℂ) + c)
  set Q1 := (ascPochhammer ℂ j).eval (c : ℂ)
  set Q2 := (ascPochhammer ℂ j).eval ((c : ℂ) - a + 1)
  set Q3 := (ascPochhammer ℂ j).eval ((c : ℂ) - b + 1)
  set S := (-1 : ℂ) ^ j
  set F := (j ! : ℂ)
  have hfac_cast : (((j + 1) * j ! : ℕ) : ℂ) = ((j : ℂ) + 1) * F := by
    dsimp only [F]; push_cast; ring
  rw [hfac_cast]
  field_simp [hne_jfac, hne_j1, hne_cj, hne_caj, hne_cbj, hne_Pc, hne_Pca, hne_Pcb]

/-- Exact telescoping of discrete masses across `c ↦ c + 1` for `c < 0`. -/
private lemma discreteSum_telescoping {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (hac : ∀ k : ℕ, a + c + k ≠ 0) (hbc : ∀ k : ℕ, b + c + k ≠ 0) :
    let j₀ := massCount c - 1
    (∑ m ∈ Finset.range (massCount (c + 1)), discreteMass a b (c + 1) m) -
        ((a : ℂ) + c) * ((b : ℂ) + c) *
          ∑ j ∈ Finset.range (massCount c), discreteMass a b c j =
      -(((a : ℂ) + c + j₀) * ((b : ℂ) + c + j₀) * (2 * (c : ℂ) + j₀) /
        (2 * ((c : ℂ) + j₀))) * discreteMass a b c j₀ := by
  intro j₀
  have hmc_pos : 0 < massCount c := (lt_massCount_iff c 0).mpr (by simpa using hc)
  have hmc_eq : massCount c = massCount (c + 1) + 1 := massCount_add_one_of_neg hc
  have hj₀_eq : j₀ = massCount (c + 1) := by omega
  let R : ℕ → ℂ := fun j ↦
    -(((a : ℂ) + c + j) * ((b : ℂ) + c + j) * (2 * (c : ℂ) + j) /
      (2 * ((c : ℂ) + j))) * discreteMass a b c j
  have hR0 : R 0 = -(((a : ℂ) + c) * ((b : ℂ) + c) * discreteMass a b c 0) := by
    have hc_ne : (c : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    dsimp only [R]
    simp only [Nat.cast_zero, add_zero]
    field_simp [hc_ne]
  have hRstep : ∀ m : ℕ, m < massCount (c + 1) →
      R (m + 1) - R m =
        discreteMass a b (c + 1) m -
          ((a : ℂ) + c) * ((b : ℂ) + c) * discreteMass a b c (m + 1) := by
    intro m hm
    have hm1_lt : m + 1 < massCount c := by omega
    have hcm1 : c + ((m + 1 : ℕ) : ℝ) < 0 := (lt_massCount_iff c (m + 1)).mp hm1_lt
    have hcm : c + (m : ℝ) < 0 := (lt_massCount_iff c m).mp (Nat.lt_of_succ_lt hm1_lt)
    have hne_cm1 : (c : ℂ) + ((m + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; push_cast at hcm1; linarith
    have hne_c1m : (c : ℂ) + 1 + m ≠ 0 := by
      convert hne_cm1 using 1; push_cast; ring
    have hne_cm : (c : ℂ) + (m : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hshift := discreteMass_add_one_c_eq ha hb
      (by simpa using hac 0) (by simpa using hbc 0) m hm
    have hrat := discreteMass_succ_ratio ha hb hm1_lt
    have hRm : R m =
        ((m : ℂ) + 1) * ((c : ℂ) - a + 1 + m) * ((c : ℂ) - b + 1 + m) /
          (2 * ((c : ℂ) + 1 + m)) * discreteMass a b c (m + 1) := by
      have h2 : ((c : ℂ) + m) * (2 * ((c : ℂ) + 1 + m) * R m) =
          -((2 * (c : ℂ) + m) * ((c : ℂ) + 1 + m) * ((a : ℂ) + c + m) * ((b : ℂ) + c + m)) *
            discreteMass a b c m := by
        dsimp only [R]
        field_simp [hne_cm]
      rw [← hrat] at h2
      have h3 : 2 * ((c : ℂ) + 1 + m) * R m =
          ((m : ℂ) + 1) * ((c : ℂ) - a + 1 + m) * ((c : ℂ) - b + 1 + m) *
            discreteMass a b c (m + 1) := by
        apply mul_left_cancel₀ hne_cm
        linear_combination h2
      have hden : 2 * ((c : ℂ) + 1 + m) ≠ 0 := mul_ne_zero two_ne_zero hne_c1m
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      linear_combination h3
    rw [hshift, hRm]
    dsimp only [R]
    have hu : ((c : ℂ) + ((m + 1 : ℕ) : ℂ)) = (c : ℂ) + 1 + m := by push_cast; ring
    rw [hu]
    push_cast
    field_simp [hne_c1m]
    ring
  have htelesc : ∑ m ∈ Finset.range (massCount (c + 1)), (R (m + 1) - R m) =
      R (massCount (c + 1)) - R 0 := Finset.sum_range_sub R (massCount (c + 1))
  have hsum_eq : ∑ m ∈ Finset.range (massCount (c + 1)), (R (m + 1) - R m) =
      (∑ m ∈ Finset.range (massCount (c + 1)), discreteMass a b (c + 1) m) -
        ((a : ℂ) + c) * ((b : ℂ) + c) *
          ∑ m ∈ Finset.range (massCount (c + 1)), discreteMass a b c (m + 1) := by
    rw [Finset.sum_congr rfl fun m hm ↦ hRstep m (Finset.mem_range.mp hm),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsplit : ∑ j ∈ Finset.range (massCount c), discreteMass a b c j =
      discreteMass a b c 0 +
        ∑ m ∈ Finset.range (massCount (c + 1)), discreteMass a b c (m + 1) := by
    rw [hmc_eq, Finset.sum_range_succ']
    ring
  rw [hsplit]
  have hrhs : -(((a : ℂ) + c + j₀) * ((b : ℂ) + c + j₀) * (2 * (c : ℂ) + j₀) /
      (2 * ((c : ℂ) + j₀))) * discreteMass a b c j₀ = R (massCount (c + 1)) := by
    rw [hj₀_eq]
  rw [hrhs]
  have hgoal : (∑ m ∈ Finset.range (massCount (c + 1)), discreteMass a b (c + 1) m) -
      ((a : ℂ) + c) * ((b : ℂ) + c) *
        ∑ m ∈ Finset.range (massCount (c + 1)), discreteMass a b c (m + 1) =
      R (massCount (c + 1)) - R 0 := hsum_eq.symm.trans htelesc
  rw [hR0] at hgoal
  linear_combination hgoal

/-- Combined `c ↦ c + 1` recurrence for `functional a b c 1` when `c < 0`, `2c ∉ ℤ`,
and `a - c, b - c ∉ ℤ`. -/
private lemma functional_one_add_one_of_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (hc2 : ∀ m : ℤ, 2 * c ≠ m) (hac : ∀ k : ℕ, a + c + k ≠ 0) (hbc : ∀ k : ℕ, b + c + k ≠ 0)
    (hamc : ∀ m : ℤ, a - c ≠ m) (hbmc : ∀ m : ℤ, b - c ≠ m) :
    functional a b (c + 1) (fun _ ↦ 1) =
      ((a : ℂ) + c) * ((b : ℂ) + c) * functional a b c (fun _ ↦ 1) := by
  have hcont := contIntegral_one_add_one_sub_of_neg ha hb hc hc2 hac hbc hamc hbmc
  have hdisc := discreteSum_telescoping ha hb hc hac hbc
  dsimp only at hcont hdisc
  rw [functional_def, functional_def]
  simp only [mul_one]
  linear_combination hcont + hdisc

/-- Master total-mass identity away from the discrete set `{2c ∈ ℤ} ∪ {a - c ∈ ℤ} ∪ {b - c ∈ ℤ}`. -/
private lemma functional_one_eq_gamma_prod_of_generic {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc2 : ∀ m : ℤ, 2 * c ≠ m) (hac : ∀ k : ℕ, a + c + k ≠ 0) (hbc : ∀ k : ℕ, b + c + k ≠ 0)
    (hamc : ∀ m : ℤ, a - c ≠ m) (hbmc : ∀ m : ℤ, b - c ≠ m) :
    functional a b c (fun _ ↦ 1) =
      Complex.Gamma (a + b) * Complex.Gamma (a + c) * Complex.Gamma (b + c) := by
  suffices h : ∀ n : ℕ, ∀ c : ℝ, massCount c = n →
      (∀ m : ℤ, 2 * c ≠ m) → (∀ k : ℕ, a + c + k ≠ 0) → (∀ k : ℕ, b + c + k ≠ 0) →
      (∀ m : ℤ, a - c ≠ m) → (∀ m : ℤ, b - c ≠ m) →
      functional a b c (fun _ ↦ 1) =
        Complex.Gamma (a + b) * Complex.Gamma (a + c) * Complex.Gamma (b + c) from
    h (massCount c) c rfl hc2 hac hbc hamc hbmc
  intro n
  induction n with
  | zero =>
    intro c hmc hc2 hac hbc _ _
    have hc_nn : 0 ≤ c := by
      by_contra hlt; push Not at hlt
      have h0 := (lt_massCount_iff c 0).mpr (by simpa using hlt)
      omega
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn fun h0 ↦ hc2 0 (by simp [← h0])
    rw [functional_eq_contIntegral_of_nonneg hc_nn]
    exact contIntegral_one_eq_gamma_prod_of_pos ha hb hc_pos
  | succ k ih =>
    intro c hmc hc2 hac hbc hamc hbmc
    have hc_neg : c < 0 := by
      have h0 : 0 < massCount c := by omega
      simpa using (lt_massCount_iff c 0).mp h0
    have hmc1 : massCount (c + 1) = k := by
      have := massCount_add_one_of_neg hc_neg
      omega
    have hc2' : ∀ m : ℤ, 2 * (c + 1) ≠ m := fun m hm ↦ hc2 (m - 2) (by push_cast; linarith)
    have hac' : ∀ j : ℕ, a + (c + 1) + j ≠ 0 := fun j h ↦ hac (j + 1) (by push_cast; linarith)
    have hbc' : ∀ j : ℕ, b + (c + 1) + j ≠ 0 := fun j h ↦ hbc (j + 1) (by push_cast; linarith)
    have hamc' : ∀ m : ℤ, a - (c + 1) ≠ m := fun m hm ↦ hamc (m + 1) (by push_cast; linarith)
    have hbmc' : ∀ m : ℤ, b - (c + 1) ≠ m := fun m hm ↦ hbmc (m + 1) (by push_cast; linarith)
    have hrec := functional_one_add_one_of_neg ha hb hc_neg hc2 hac hbc hamc hbmc
    have hih := ih (c + 1) hmc1 hc2' hac' hbc' hamc' hbmc'
    have hne_ac : (a : ℂ) + c ≠ 0 := by
      intro h
      have hre : a + c = 0 := by simpa using congrArg Complex.re h
      exact hac 0 (by simpa using hre)
    have hne_bc : (b : ℂ) + c ≠ 0 := by
      intro h
      have hre : b + c = 0 := by simpa using congrArg Complex.re h
      exact hbc 0 (by simpa using hre)
    have hGa : Complex.Gamma ((a : ℂ) + ((c + 1 : ℝ) : ℂ)) =
        ((a : ℂ) + c) * Complex.Gamma ((a : ℂ) + c) := by
      rw [show (a : ℂ) + ((c + 1 : ℝ) : ℂ) = ((a : ℂ) + c) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hne_ac]
    have hGb : Complex.Gamma ((b : ℂ) + ((c + 1 : ℝ) : ℂ)) =
        ((b : ℂ) + c) * Complex.Gamma ((b : ℂ) + c) := by
      rw [show (b : ℂ) + ((c + 1 : ℝ) : ℂ) = ((b : ℂ) + c) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hne_bc]
    rw [hih, hGa, hGb] at hrec
    apply mul_left_cancel₀ (mul_ne_zero hne_ac hne_bc)
    linear_combination -hrec

/-! ### Section 4: Right-Continuity in `c`, Master Theorem, and Non-Vacuity Witnesses -/

/-- For every real `c₀`, there exists `δ > 0` such that `massCount` is constant
on `[c₀, c₀ + δ)`. -/
private lemma exists_massCount_const_right (c₀ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, c₀ ≤ c → c < c₀ + δ → massCount c = massCount c₀ := by
  by_cases hc0 : 0 ≤ c₀
  · refine ⟨1, zero_lt_one, fun c hc1 _ ↦ ?_⟩
    rw [massCount_eq_zero_of_nonneg (hc0.trans hc1), massCount_eq_zero_of_nonneg hc0]
  · push Not at hc0
    have hpos : 0 < massCount c₀ := (lt_massCount_iff c₀ 0).mpr (by simpa using hc0)
    set j₀ : ℕ := massCount c₀ - 1
    have hj₀_lt : j₀ < massCount c₀ := Nat.sub_lt hpos zero_lt_one
    have hcj₀ : c₀ + (j₀ : ℝ) < 0 := (lt_massCount_iff c₀ j₀).mp hj₀_lt
    have hcj₀_ge : 0 ≤ c₀ + ((j₀ + 1 : ℕ) : ℝ) := by
      by_contra hlt; push Not at hlt
      have := (lt_massCount_iff c₀ (j₀ + 1)).mpr hlt
      omega
    refine ⟨-(c₀ + (j₀ : ℝ)), by linarith, fun c hc1 hc2 ↦ ?_⟩
    have hiff : ∀ k : ℕ, k < massCount c ↔ k < massCount c₀ := fun k ↦ by
      rw [lt_massCount_iff, lt_massCount_iff]
      constructor
      · intro hk; linarith
      · intro hk
        have hkj₀ : k ≤ j₀ := by
          have hk' : k < massCount c₀ := (lt_massCount_iff c₀ k).mpr hk
          omega
        have hkj₀' : (k : ℝ) ≤ j₀ := by exact_mod_cast hkj₀
        linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (lt_irrefl _) ((hiff _).mpr hlt)
    · exact (lt_irrefl _) ((hiff _).mp hgt)

/-- Continuity of `c ↦ contIntegral a b c (fun _ ↦ 1)` along any convergent sequence `c_n → c₀`. -/
private lemma tendsto_contIntegral_one {a b c₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    {seq : ℕ → ℝ} (hseq : Tendsto seq atTop (𝓝 c₀)) :
    Tendsto (fun n : ℕ ↦ contIntegral a b (seq n) (fun _ ↦ 1)) atTop
      (𝓝 (contIntegral a b c₀ (fun _ ↦ 1))) := by
  obtain ⟨N₀, hN₀⟩ :=
    (Metric.tendsto_nhds.mp hseq 1 zero_lt_one).exists_forall_of_atTop
  obtain ⟨C, hC, hbound⟩ :=
    exists_weight_le_exp_neg_uniform (c₀ := c₀ - 1) (c₁ := c₀ + 1) ha hb
  have hdom : IntegrableOn (fun y : ℝ ↦ C * Real.exp (-(Real.pi / 2) * y)) (Set.Ioi (0 : ℝ)) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (0 : ℝ))
      (b := Real.pi / 2) (by norm_num) one_pos (by positivity)
    exact IntegrableOn.congr_fun (Integrable.const_mul h1 C)
      (fun y _ ↦ by simp [Real.rpow_one, neg_mul]) measurableSet_Ioi
  simp_rw [contIntegral_def, one_mul]
  refine Tendsto.const_mul _ ?_
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun y : ℝ ↦ C * Real.exp (-(Real.pi / 2) * y)) ?_ hdom ?_ ?_
  · intro n
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_weight_Ioi a b (seq (n + N₀)))).aestronglyMeasurable measurableSet_Ioi
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hd := Real.dist_eq (seq (n + N₀)) c₀ ▸ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hmem : seq (n + N₀) ∈ Set.Icc (c₀ - 1) (c₀ + 1) := by
      rw [abs_lt] at hd; exact ⟨by linarith, by linarith⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _ _ _)]
    exact hbound (seq (n + N₀)) y hmem hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hseq' : Tendsto (fun n : ℕ ↦ seq (n + N₀)) atTop (𝓝 c₀) :=
      hseq.comp (tendsto_add_atTop_nat N₀)
    have hG_cont : ContinuousAt (fun x : ℝ ↦ Complex.Gamma ((x : ℂ) + Complex.I * y)) c₀ := by
      refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
      have him := congrArg Complex.im hm; simp at him; linarith
    have hw_cont : ContinuousAt (fun x : ℝ ↦ (weight a b x y : ℂ)) c₀ := by
      refine Complex.continuous_ofReal.continuousAt.comp ?_
      simp_rw [weight_def]
      have h1 : ContinuousAt (fun x : ℝ ↦
          Complex.Gamma ((a : ℂ) + Complex.I * y) * Complex.Gamma ((b : ℂ) + Complex.I * y) *
            Complex.Gamma ((x : ℂ) + Complex.I * y) / Complex.Gamma (2 * Complex.I * y)) c₀ :=
        ((continuousAt_const.mul hG_cont).div_const _)
      exact (continuous_norm.continuousAt.comp h1).pow 2
    exact hw_cont.tendsto.comp hseq'

/-- Termwise continuity of `c ↦ discreteMass a b c j` at `c₀ < 0` for `j < massCount c₀`,
provided `a + c₀ ∉ -ℕ` and `b + c₀ ∉ -ℕ`. -/
private lemma continuousAt_discreteMass {a b c₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc₀ : c₀ < 0)
    (hac : ∀ k : ℕ, a + c₀ + k ≠ 0) (hbc : ∀ k : ℕ, b + c₀ + k ≠ 0)
    {j : ℕ} (hj : j < massCount c₀) :
    ContinuousAt (fun c : ℝ ↦ discreteMass a b c j) c₀ := by
  have hcj : c₀ + (j : ℝ) < 0 := (lt_massCount_iff c₀ j).mp hj
  have hG_cont_re (r : ℝ) (hr : ∀ m : ℕ, r + m ≠ 0) {g : ℝ → ℂ}
      (hg_cont : ContinuousAt g c₀) (hgc : g c₀ = (r : ℂ)) :
      ContinuousAt (fun c : ℝ ↦ Complex.Gamma (g c)) c₀ := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp hg_cont
    rw [hgc] at hm
    have hre := congrArg Complex.re hm; simp at hre
    exact hr m (by linarith)
  have hG1 : ContinuousAt (fun c : ℝ ↦ Complex.Gamma ((a : ℂ) - c)) c₀ :=
    hG_cont_re (a - c₀) (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by fun_prop) (by push_cast; rfl)
  have hG2 : ContinuousAt (fun c : ℝ ↦ Complex.Gamma ((b : ℂ) - c)) c₀ :=
    hG_cont_re (b - c₀) (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by fun_prop) (by push_cast; rfl)
  have hG3 : ContinuousAt (fun c : ℝ ↦ Complex.Gamma ((a : ℂ) + c)) c₀ :=
    hG_cont_re (a + c₀) hac (by fun_prop) (by push_cast; rfl)
  have hG4 : ContinuousAt (fun c : ℝ ↦ Complex.Gamma ((b : ℂ) + c)) c₀ :=
    hG_cont_re (b + c₀) hbc (by fun_prop) (by push_cast; rfl)
  have hG5 : ContinuousAt (fun c : ℝ ↦ Complex.Gamma (-2 * (c : ℂ))) c₀ :=
    hG_cont_re (-2 * c₀) (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by fun_prop) (by push_cast; rfl)
  have hG5_ne : Complex.Gamma (-2 * (c₀ : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hP_cont (g : ℝ → ℂ) (hg : ContinuousAt g c₀) :
      ContinuousAt (fun c : ℝ ↦ (ascPochhammer ℂ j).eval (g c)) c₀ := by
    have heq : (fun c : ℝ ↦ (ascPochhammer ℂ j).eval (g c)) =
        fun c : ℝ ↦ ∏ k ∈ Finset.range j, (g c + (k : ℂ)) := by
      ext c; exact (prod_range_add_eq_ascPochhammer (g c) j).symm
    rw [heq]
    fun_prop
  have hP_ne (r : ℝ) (hr : ∀ k : ℕ, k < j → r + k ≠ 0) :
      (ascPochhammer ℂ j).eval (r : ℂ) ≠ 0 := by
    rw [← prod_range_add_eq_ascPochhammer]
    refine Finset.prod_ne_zero_iff.mpr fun k hk h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    exact hr k (Finset.mem_range.mp hk) hre
  have hden_ne : (j ! : ℂ) * (ascPochhammer ℂ j).eval (c₀ : ℂ) *
      (ascPochhammer ℂ j).eval ((c₀ : ℂ) - a + 1) *
      (ascPochhammer ℂ j).eval ((c₀ : ℂ) - b + 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) ?_) ?_) ?_
    · exact hP_ne c₀ fun k hk ↦ by
        have hk' : (k : ℝ) ≤ j := by exact_mod_cast hk.le
        linarith
    · rw [show (c₀ : ℂ) - a + 1 = ((c₀ - a + 1 : ℝ) : ℂ) by push_cast; ring]
      exact hP_ne (c₀ - a + 1) fun k hk ↦ by
        have hk1 : (k + 1 : ℝ) ≤ j := by exact_mod_cast hk
        linarith
    · rw [show (c₀ : ℂ) - b + 1 = ((c₀ - b + 1 : ℝ) : ℂ) by push_cast; ring]
      exact hP_ne (c₀ - b + 1) fun k hk ↦ by
        have hk1 : (k + 1 : ℝ) ≤ j := by exact_mod_cast hk
        linarith
  simp_rw [discreteMass_def]
  refine (((((hG1.mul hG2).mul hG3).mul hG4).div hG5 hG5_ne).mul ?_)
  refine (((((continuousAt_const.mul (hP_cont _ (by fun_prop))).mul
    (hP_cont _ (by fun_prop))).mul (hP_cont _ (by fun_prop))).mul
    (hP_cont _ (by fun_prop))).div ?_ hden_ne)
  exact (((continuousAt_const.mul (hP_cont _ (by fun_prop))).mul
    (hP_cont _ (by fun_prop))).mul (hP_cont _ (by fun_prop)))

/-- **Master total-mass identity for the continuous dual Hahn orthogonality measure**:
for all `a > 0`, `b > 0`, and `c ∈ ℝ` with `a + c, b + c ∉ ℤ_{≤ 0}`,
`functional a b c (fun _ ↦ 1) = Γ(a + b) Γ(a + c) Γ(b + c)`. -/
theorem functional_one_eq_gamma_prod {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : ∀ k : ℕ, a + c + k ≠ 0) (hbc : ∀ k : ℕ, b + c + k ≠ 0) :
    functional a b c (fun _ ↦ 1) =
      Complex.Gamma (a + b) * Complex.Gamma (a + c) * Complex.Gamma (b + c) := by
  obtain ⟨δ₁, hδ₁, hmc_const⟩ := exists_massCount_const_right c
  have hgap (x : ℝ) : ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, x < y → y < x + d → ∀ m : ℤ, y ≠ m := by
    refine ⟨((⌊x⌋ + 1 : ℤ) : ℝ) - x, ?_, fun y hy1 hy2 m hm ↦ ?_⟩
    · push_cast; linarith [Int.lt_floor_add_one x]
    · have h1 : (⌊x⌋ : ℝ) < (m : ℝ) := by linarith [Int.floor_le x]
      have h2 : (m : ℝ) < ((⌊x⌋ + 1 : ℤ) : ℝ) := by linarith
      have h1' : ⌊x⌋ < m := by exact_mod_cast h1
      have h2' : m < ⌊x⌋ + 1 := by exact_mod_cast h2
      omega
  obtain ⟨d2, hd2, h2_avoid⟩ := hgap (2 * c)
  obtain ⟨da, hda, ha_avoid⟩ := hgap (a + c)
  obtain ⟨db, hdb, hb_avoid⟩ := hgap (b + c)
  obtain ⟨dam, hdam, ham_avoid⟩ := hgap (c - a)
  obtain ⟨dbm, hdbm, hbm_avoid⟩ := hgap (c - b)
  set δ : ℝ := min δ₁ (min (d2 / 2) (min da (min db (min dam dbm))))
  have hδ : 0 < δ := by positivity
  let seq : ℕ → ℝ := fun n ↦ c + δ / ((n : ℝ) + 2)
  have hseq_gt (n : ℕ) : c < seq n := by
    dsimp only [seq]; linarith [div_pos hδ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hseq_lt (n : ℕ) : seq n < c + δ := by
    dsimp only [seq]
    have h1 : δ / ((n : ℝ) + 2) < δ :=
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 c) := by
    have h0 : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [seq] using h0.const_add c
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le_d2 : δ ≤ d2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_da : δ ≤ da :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_db : δ ≤ db :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_le_dam : δ ≤ dam :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ_le_dbm : δ ≤ dbm :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hval (n : ℕ) : functional a b (seq n) (fun _ ↦ 1) =
      Complex.Gamma (a + b) * Complex.Gamma ((a : ℂ) + seq n) *
        Complex.Gamma ((b : ℂ) + seq n) := by
    refine functional_one_eq_gamma_prod_of_generic ha hb ?_ ?_ ?_ ?_ ?_
    · intro m hm
      exact h2_avoid (2 * seq n) (by linarith [hseq_gt n]) (by linarith [hseq_lt n]) m hm
    · intro k hk
      exact ha_avoid (a + seq n) (by linarith [hseq_gt n]) (by linarith [hseq_lt n]) (-(k : ℤ))
        (by push_cast; linarith)
    · intro k hk
      exact hb_avoid (b + seq n) (by linarith [hseq_gt n]) (by linarith [hseq_lt n]) (-(k : ℤ))
        (by push_cast; linarith)
    · intro m hm
      exact ham_avoid (seq n - a) (by linarith [hseq_gt n]) (by linarith [hseq_lt n]) (-m)
        (by push_cast; linarith)
    · intro m hm
      exact hbm_avoid (seq n - b) (by linarith [hseq_gt n]) (by linarith [hseq_lt n]) (-m)
        (by push_cast; linarith)
  have hG_ac_cont : ContinuousAt (fun x : ℝ ↦ Complex.Gamma ((a : ℂ) + x)) c := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
    have hre := congrArg Complex.re hm; simp at hre; exact hac m (by linarith)
  have hG_bc_cont : ContinuousAt (fun x : ℝ ↦ Complex.Gamma ((b : ℂ) + x)) c := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
    have hre := congrArg Complex.re hm; simp at hre; exact hbc m (by linarith)
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦ Complex.Gamma (a + b) * Complex.Gamma ((a : ℂ) + seq n) *
          Complex.Gamma ((b : ℂ) + seq n))
        atTop (𝓝 (Complex.Gamma (a + b) * Complex.Gamma (a + c) * Complex.Gamma (b + c))) :=
    ((tendsto_const_nhds.mul (hG_ac_cont.tendsto.comp hseq_tendsto)).mul
      (hG_bc_cont.tendsto.comp hseq_tendsto))
  have hlhs_tendsto :
      Tendsto (fun n : ℕ ↦ functional a b (seq n) (fun _ ↦ 1))
        atTop (𝓝 (functional a b c (fun _ ↦ 1))) := by
    have hcont_lim := tendsto_contIntegral_one ha hb hseq_tendsto
    have hmc_eq (n : ℕ) : massCount (seq n) = massCount c :=
      hmc_const (seq n) (hseq_gt n).le (by linarith [hseq_lt n])
    have hdisc_lim :
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (massCount (seq n)), discreteMass a b (seq n) j)
          atTop (𝓝 (∑ j ∈ Finset.range (massCount c), discreteMass a b c j)) := by
      simp_rw [hmc_eq]
      suffices hsum : ∀ m : ℕ, m ≤ massCount c →
          Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range m, discreteMass a b (seq n) j)
            atTop (𝓝 (∑ j ∈ Finset.range m, discreteMass a b c j)) from hsum _ le_rfl
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < massCount c := Nat.lt_of_succ_le hm
        have hc_neg : c < 0 := by
          have hck := (lt_massCount_iff c k).mp hk_lt
          linarith [Nat.cast_nonneg (α := ℝ) k]
        simp_rw [Finset.sum_range_succ]
        exact (ih hk_lt.le).add
          ((continuousAt_discreteMass ha hb hc_neg hac hbc hk_lt).tendsto.comp hseq_tendsto)
    simpa only [functional_def, mul_one] using hcont_lim.add hdisc_lim
  exact tendsto_nhds_unique hlhs_tendsto (hrhs_tendsto.congr fun n ↦ (hval n).symm)

/-- Non-vacuity witness in the purely continuous regime (`a = b = c = 1`):
`functional 1 1 1 (fun _ ↦ 1) = 1`. -/
theorem functional_one_witness_pos :
    functional 1 1 1 (fun _ ↦ 1) = 1 := by
  rw [functional_one_eq_gamma_prod zero_lt_one zero_lt_one
    (fun k ↦ by positivity) (fun k ↦ by positivity)]
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = (1 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ one_ne_zero,
      Complex.Gamma_one, mul_one]
  norm_num [hG2]

/-- Non-vacuity witness in the mixed continuous-discrete regime (`a = b = 1`, `c = -1/2`):
`functional 1 1 (-1/2) (fun _ ↦ 1) = π`. -/
theorem functional_one_witness_neg :
    functional 1 1 (-1 / 2) (fun _ ↦ 1) = (Real.pi : ℂ) := by
  rw [functional_one_eq_gamma_prod zero_lt_one zero_lt_one
    (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])]
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = (1 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ one_ne_zero,
      Complex.Gamma_one, mul_one]
  rw [show ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = (2 : ℂ) by norm_num,
    show ((1 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; norm_num,
    hG2, one_mul, Complex.Gamma_one_half_eq,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
  norm_num

end ContinuousDualHahn
