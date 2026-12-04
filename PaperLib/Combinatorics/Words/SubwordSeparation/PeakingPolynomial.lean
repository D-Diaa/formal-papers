module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear-Deviation Peaking Polynomials on the Unit Disk

This module constructs Zachary Chase's linear-deviation unit-disk peaking polynomial
`PaperLib.Polynomial.chasePeakingPoly`
($h_a(X) = (1 - a) \sum_{j = 1}^{\lfloor a^{-1} \rfloor} d_j X^j$
with normalized inverse-square-logarithmic weights $d_j \propto j^{-2} (\log(j + 3))^{-2}$) and
proves its disk contraction, boundary angular derivative and Lipschitz regularity, and linear
radial drop away from $t = 0$:

1. **Normalized inverse-square-logarithmic peaking polynomial**:
   vanishing at $0$, evaluation $1 - a$ at $1$, and closed-unit-disk contraction
   $\|h_a(z)\| \le 1 - a$ for $a \in (0, 1]$.
2. **Boundary angular derivative and Lipschitz regularity**:
   explicit angular derivative `PaperLib.Polynomial.chaseCircleDeriv`, uniform derivative norm
   bound $\le 192$, and Lipschitz bound $\|h_a(e^{2\pi i t_1}) - h_a(e^{2\pi i t_2})\| \le
   192 |t_1 - t_2|$.
3. **Linear radial drop away from $t = 0$**:
   for $a \in (0, 1 / 16]$ and $t \in \mathbb{R}$ with $a \le |t| \le 1 / 2$,
   $\|h_a(e^{2\pi i t})\| \le 1 - |t| / (4096 (\log(a^{-1}))^2)$.

## Main declarations

* `PaperLib.Polynomial.chasePeakingPoly`, `PaperLib.Polynomial.chasePeakingPoly_def`,
  `PaperLib.Polynomial.coeff_zero_chasePeakingPoly`,
  `PaperLib.Polynomial.eval_zero_chasePeakingPoly`,
  `PaperLib.Polynomial.eval_one_chasePeakingPoly`,
  `PaperLib.Polynomial.norm_eval_chasePeakingPoly_le`:
  definition and closed-unit-disk contraction of $h_a(X)$.
* `PaperLib.Polynomial.chaseCircleDeriv`, `PaperLib.Polynomial.chaseCircleDeriv_def`,
  `PaperLib.Polynomial.hasDerivAt_eval_chasePeakingPoly_exp`,
  `PaperLib.Polynomial.norm_chaseCircleDeriv_le`,
  `PaperLib.Polynomial.norm_eval_chasePeakingPoly_exp_sub_le`,
  `PaperLib.Polynomial.norm_eval_chasePeakingPoly_exp_sub_one_sub_le`:
  angular derivative and uniform Lipschitz bounds for $t \mapsto h_a(e^{2\pi i t})$.
* `PaperLib.Polynomial.norm_eval_chasePeakingPoly_exp_le_sub`:
  linear radial drop away from $t = 0$ for $a \in (0, 1 / 16]$ and $a \le |t| \le 1 / 2$.

## References

* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Springer, 1995,
  DOI `10.1007/978-1-4612-0793-1`.
* P. Borwein and T. Erdélyi, *Littlewood-type problems on subarcs of the unit circle*,
  Indiana Univ. Math. J. **46** (1997), DOI `10.1512/iumj.1997.46.1435`.
* P. Borwein, T. Erdélyi, and G. Kós, *Littlewood-Type Problems on $[0, 1]$*,
  Proc. London Math. Soc. (1999), DOI `10.1112/s0024611599011831`.
* Z. Chase, *Separating words and trace reconstruction*,
  Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2021),
  ACM, 2021, DOI `10.1145/3406325.3451118`.
-/

public section

open Set
open scoped Polynomial Real

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Weight Normalization and Basic Disk Properties -/

/-- Chase's linear-deviation peaking polynomial
$h_a(X) = (1 - a) \sum_{j = 1}^{\lfloor a^{-1} \rfloor} d_j X^j \in \mathbb{C}[X]$, where
$d_j \propto j^{-2} (\log(j + 3))^{-2}$ are normalized to sum to $1$. -/
noncomputable def chasePeakingPoly (a : ℝ) : ℂ[X] :=
  Polynomial.C ((1 - a : ℝ) : ℂ) *
    ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
      Polynomial.monomial j
        (((1 / ((j : ℝ) ^ 2 * Real.log ((j : ℝ) + 3) ^ 2) /
          ∑ k ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
            1 / ((k : ℝ) ^ 2 * Real.log ((k : ℝ) + 3) ^ 2) : ℝ) : ℂ))

/-- Definitional unfolding of `PaperLib.Polynomial.chasePeakingPoly`. -/
theorem chasePeakingPoly_def (a : ℝ) :
    chasePeakingPoly a =
      Polynomial.C ((1 - a : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
          Polynomial.monomial j
            (((1 / ((j : ℝ) ^ 2 * Real.log ((j : ℝ) + 3) ^ 2) /
              ∑ k ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
                1 / ((k : ℝ) ^ 2 * Real.log ((k : ℝ) + 3) ^ 2) : ℝ) : ℂ)) := by
  rfl

/-- Angular derivative of `τ ↦ (PaperLib.Polynomial.chasePeakingPoly a).eval (exp (2 * π * τ * I))`
at `t`. -/
noncomputable def chaseCircleDeriv (a t : ℝ) : ℂ :=
  ((1 - a : ℝ) : ℂ) *
    ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
      (((1 / ((j : ℝ) ^ 2 * Real.log ((j : ℝ) + 3) ^ 2) /
        ∑ k ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
          1 / ((k : ℝ) ^ 2 * Real.log ((k : ℝ) + 3) ^ 2) : ℝ) : ℂ)) *
        ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I *
        Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `PaperLib.Polynomial.chaseCircleDeriv`. -/
theorem chaseCircleDeriv_def (a t : ℝ) :
    chaseCircleDeriv a t =
      ((1 - a : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
          (((1 / ((j : ℝ) ^ 2 * Real.log ((j : ℝ) + 3) ^ 2) /
            ∑ k ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
              1 / ((k : ℝ) ^ 2 * Real.log ((k : ℝ) + 3) ^ 2) : ℝ) : ℂ)) *
            ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I *
            Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rfl

private noncomputable def chaseWeightTerm (j : ℕ) : ℝ :=
  1 / ((j : ℝ) ^ 2 * Real.log ((j : ℝ) + 3) ^ 2)

private noncomputable def chaseWeightSum (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, chaseWeightTerm j

private lemma chasePeakingPoly_eq_weight (a : ℝ) :
    chasePeakingPoly a =
      Polynomial.C ((1 - a : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
          Polynomial.monomial j (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) :=
  rfl

private lemma chaseCircleDeriv_eq_weight (a t : ℝ) :
    chaseCircleDeriv a t =
      ((1 - a : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
          (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) *
            ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I *
            Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I) :=
  rfl

private lemma one_le_floor_inv {a : ℝ} (ha : a ∈ Ioc 0 1) : 1 ≤ ⌊a⁻¹⌋₊ :=
  Nat.le_floor (by exact_mod_cast (one_le_inv₀ ha.1).mpr ha.2)

private lemma sixteen_le_inv_of_mem_Ioc {a : ℝ} (ha : a ∈ Ioc 0 (1 / 16)) : (16 : ℝ) ≤ a⁻¹ :=
  (le_inv_comm₀ (by positivity) ha.1).mpr (by simpa only [one_div] using ha.2)

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos zero_lt_two
    linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma log_five_lt_two : Real.log 5 < 2 := by
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    linarith
  have hexp2 : (5 : ℝ) < Real.exp 2 := by
    have hsq : (25 / 4 : ℝ) ≤ Real.exp 1 ^ 2 := by
      calc
        (25 / 4 : ℝ) = (5 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by positivity) hexp1 2
    have h2 : Real.exp 1 ^ 2 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp2

private lemma log_four_lt_two : Real.log 4 < 2 :=
  (Real.log_lt_log (by positivity) (by norm_num : (4 : ℝ) < 5)).trans log_five_lt_two

private lemma two_div_three_le_log_three : (2 / 3 : ℝ) ≤ Real.log 3 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
  linarith

private lemma chaseWeightTerm_pos {j : ℕ} (hj : 1 ≤ j) : 0 < chaseWeightTerm j := by
  dsimp [chaseWeightTerm]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hlog_pos : 0 < Real.log ((j : ℝ) + 3) := Real.log_pos (by linarith)
  positivity

private lemma chaseWeightSum_bounds {r : ℕ} (hr : 1 ≤ r) :
    1 / 4 < chaseWeightSum r ∧ chaseWeightSum r < 2 := by
  constructor
  · have h1_mem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
    have h1_gt : 1 / 4 < chaseWeightTerm 1 := by
      dsimp [chaseWeightTerm]
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hsq : Real.log 4 ^ 2 < 4 := by
        calc
          Real.log 4 ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ log_four_lt_two hlog4_pos.le (by decide)
          _ = 4 := by norm_num
      rw [Nat.cast_one, show (1 : ℝ) + 3 = 4 by norm_num, one_pow, one_mul,
        lt_one_div (by positivity) (pow_pos hlog4_pos 2)]
      linarith
    have hle : chaseWeightTerm 1 ≤ chaseWeightSum r :=
      Finset.single_le_sum (fun j hj ↦ (chaseWeightTerm_pos (Finset.mem_Icc.mp hj).1).le) h1_mem
    exact h1_gt.trans_le hle
  · have hterm_le : ∀ j ∈ Finset.Icc 1 r, chaseWeightTerm j ≤ 1 / (j : ℝ) ^ 2 := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hlog_ge : (1 : ℝ) ≤ Real.log ((j : ℝ) + 3) :=
        one_le_log_four.trans (Real.log_le_log (by positivity) (by linarith))
      have hsq_ge : (1 : ℝ) ≤ Real.log ((j : ℝ) + 3) ^ 2 := by nlinarith
      dsimp [chaseWeightTerm]
      exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hsq_ge)
    have hsum_sq : ∑ j ∈ Finset.Icc 1 r, (1 / (j : ℝ) ^ 2) < 2 := by
      have hsplit : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, one_pow, div_one]
      by_cases hr2 : 2 ≤ r
      · have htele_le :
            ∑ j ∈ Finset.Icc 2 r, (1 / (j : ℝ) ^ 2) ≤
              ∑ k ∈ Finset.range (r - 1), (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
          have hbij :
              ∑ j ∈ Finset.Icc 2 r, (1 / (j : ℝ) ^ 2) =
                ∑ k ∈ Finset.range (r - 1), 1 / ((k : ℝ) + 2) ^ 2 := by
            refine Finset.sum_bij (fun j _ ↦ j - 2) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
            · intro k hk
              simp only [Finset.mem_range] at hk
              exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj
              have hj2 : j - 2 + 2 = j := by have := (Finset.mem_Icc.mp hj).1; omega
              have hcast : ((j - 2 : ℕ) : ℝ) + 2 = (j : ℝ) := by exact_mod_cast hj2
              rw [hcast]
          rw [hbij]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          rw [le_sub_iff_add_le]
          field_simp
          nlinarith
        have htele_eq :
            ∑ k ∈ Finset.range (r - 1), (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
              1 - 1 / (r : ℝ) := by
          have h := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (r - 1)
          have hr_cast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
            exact_mod_cast (by omega : r - 1 + 1 = r)
          have hcongr :
              ∑ k ∈ Finset.range (r - 1), (1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) =
                ∑ k ∈ Finset.range (r - 1), (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
            Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
          rw [← hcongr, h, Nat.cast_zero, zero_add, div_one, hr_cast]
        have hr_inv_pos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
        linarith [htele_le.trans_eq htele_eq]
      · have hempty : Finset.Icc 2 r = ∅ := Finset.Icc_eq_empty (by omega)
        simp [hempty]
    exact (Finset.sum_le_sum hterm_le).trans_lt hsum_sq

private lemma sum_chaseNormalizedWeight_eq_one {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc 1 r, chaseWeightTerm j / chaseWeightSum r = 1 := by
  have hpos : 0 < chaseWeightSum r := lt_trans (by positivity) (chaseWeightSum_bounds hr).1
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- The constant coefficient of `PaperLib.Polynomial.chasePeakingPoly a` is `0`. -/
@[simp, grind =]
theorem coeff_zero_chasePeakingPoly (a : ℝ) : (chasePeakingPoly a).coeff 0 = 0 := by
  rw [chasePeakingPoly_eq_weight, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Finset.sum_eq_zero, mul_zero]
  intro j hj
  have hj_ne : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  rw [Polynomial.coeff_monomial]
  simp [hj_ne]

/-- Evaluating `PaperLib.Polynomial.chasePeakingPoly a` at `0` gives `0`. -/
@[simp, grind =]
theorem eval_zero_chasePeakingPoly (a : ℝ) : (chasePeakingPoly a).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_chasePeakingPoly]

private lemma eval_chasePeakingPoly_eq (a : ℝ) (z : ℂ) :
    (chasePeakingPoly a).eval z =
      ((1 - a : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
          (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) * z ^ j := by
  rw [chasePeakingPoly_eq_weight, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_monomial]

/-- For `a ∈ (0, 1]`, evaluating `PaperLib.Polynomial.chasePeakingPoly a` at `1` gives `1 - a`. -/
@[simp]
theorem eval_one_chasePeakingPoly {a : ℝ} (ha : a ∈ Ioc 0 1) :
    (chasePeakingPoly a).eval 1 = ((1 - a : ℝ) : ℂ) := by
  have hr : 1 ≤ ⌊a⁻¹⌋₊ := one_le_floor_inv ha
  rw [eval_chasePeakingPoly_eq]
  simp only [one_pow, mul_one, ← Complex.ofReal_sum, sum_chaseNormalizedWeight_eq_one hr,
    Complex.ofReal_one, mul_one]

/-- On the closed unit disk `‖z‖ ≤ 1`, for `a ∈ (0, 1]`,
`‖(PaperLib.Polynomial.chasePeakingPoly a).eval z‖ ≤ 1 - a`. -/
theorem norm_eval_chasePeakingPoly_le {a : ℝ} (ha : a ∈ Ioc 0 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(chasePeakingPoly a).eval z‖ ≤ 1 - a := by
  have hr : 1 ≤ ⌊a⁻¹⌋₊ := one_le_floor_inv ha
  have hsum_pos : 0 < chaseWeightSum ⌊a⁻¹⌋₊ :=
    lt_trans (by positivity) (chaseWeightSum_bounds hr).1
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  rw [eval_chasePeakingPoly_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1a]
  calc
    (1 - a) * ‖∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
        (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) * z ^ j‖
      ≤ (1 - a) * ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
          ‖(((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) * z ^ j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) h1a
    _ ≤ (1 - a) * ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊, chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) h1a
        have hw_pos : 0 ≤ chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ :=
          div_nonneg (chaseWeightTerm_pos (Finset.mem_Icc.mp hj).1).le hsum_pos.le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_pos, norm_pow]
        exact mul_le_of_le_one_right hw_pos (pow_le_one₀ (norm_nonneg z) hz)
    _ = 1 - a := by rw [sum_chaseNormalizedWeight_eq_one hr, mul_one]

/-! ### Angular Derivative and Uniform Lipschitz Regularity -/

private lemma sum_inv_mul_log_sq_le (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, 1 / ((j : ℝ) * Real.log ((j : ℝ) + 3) ^ 2) ≤ 6 := by
  have hterm : ∀ j ∈ Finset.Icc 1 r,
      1 / ((j : ℝ) * Real.log ((j : ℝ) + 3) ^ 2) ≤
        4 * ((Real.log ((j : ℝ) + 2))⁻¹ - (Real.log ((j : ℝ) + 3))⁻¹) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hlog2_pos : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
    have hlog3_pos : 0 < Real.log ((j : ℝ) + 3) := Real.log_pos (by linarith)
    have hlog2_le : Real.log ((j : ℝ) + 2) ≤ Real.log ((j : ℝ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have hdiff_log : 1 / ((j : ℝ) + 3) ≤ Real.log ((j : ℝ) + 3) - Real.log ((j : ℝ) + 2) := by
      have hquot : ((j : ℝ) + 3) / ((j : ℝ) + 2) > 0 := by positivity
      have h := Real.one_sub_inv_le_log_of_pos hquot
      rw [Real.log_div (by positivity) (by positivity), inv_div] at h
      have h1 : 1 - ((j : ℝ) + 2) / ((j : ℝ) + 3) = 1 / ((j : ℝ) + 3) := by field_simp; ring
      linarith
    have hsub_inv :
        (Real.log ((j : ℝ) + 2))⁻¹ - (Real.log ((j : ℝ) + 3))⁻¹ =
          (Real.log ((j : ℝ) + 3) - Real.log ((j : ℝ) + 2)) /
            (Real.log ((j : ℝ) + 2) * Real.log ((j : ℝ) + 3)) := by
      field_simp
    rw [hsub_inv]
    have hden_le :
        Real.log ((j : ℝ) + 2) * Real.log ((j : ℝ) + 3) ≤ Real.log ((j : ℝ) + 3) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlog2_le hlog3_pos.le
    calc
      1 / ((j : ℝ) * Real.log ((j : ℝ) + 3) ^ 2)
        ≤ 4 / (((j : ℝ) + 3) * Real.log ((j : ℝ) + 3) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (Real.log ((j : ℝ) + 3))]
      _ = 4 * ((1 / ((j : ℝ) + 3)) / Real.log ((j : ℝ) + 3) ^ 2) := by
          rw [one_div, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      _ ≤ 4 * ((Real.log ((j : ℝ) + 3) - Real.log ((j : ℝ) + 2)) /
            Real.log ((j : ℝ) + 3) ^ 2) := by
          gcongr
      _ ≤ 4 * ((Real.log ((j : ℝ) + 3) - Real.log ((j : ℝ) + 2)) /
            (Real.log ((j : ℝ) + 2) * Real.log ((j : ℝ) + 3))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by linarith [hdiff_log]) (by positivity) hden_le
  calc
    ∑ j ∈ Finset.Icc 1 r, 1 / ((j : ℝ) * Real.log ((j : ℝ) + 3) ^ 2)
      ≤ ∑ j ∈ Finset.Icc 1 r,
          4 * ((Real.log ((j : ℝ) + 2))⁻¹ - (Real.log ((j : ℝ) + 3))⁻¹) :=
        Finset.sum_le_sum hterm
    _ = 4 * ∑ k ∈ Finset.range r,
          ((Real.log ((k : ℝ) + 3))⁻¹ - (Real.log (((k + 1 : ℕ) : ℝ) + 3))⁻¹) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro k hk
          simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hj1 : j - 1 + 1 = j := by have := (Finset.mem_Icc.mp hj).1; omega
          have h1 : ((j - 1 : ℕ) : ℝ) + 3 = (j : ℝ) + 2 := by
            have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast hj1
            linarith
          have hj3 : j - 1 + 1 + 3 = j + 3 := by omega
          have h2 : (((j - 1 + 1 : ℕ) : ℝ) + 3) = (j : ℝ) + 3 := by exact_mod_cast hj3
          rw [h1, h2]
    _ = 4 * ((Real.log 3)⁻¹ - (Real.log ((r : ℝ) + 3))⁻¹) := by
        congr 1
        have h := Finset.sum_range_sub' (fun k : ℕ ↦ (Real.log ((k : ℝ) + 3))⁻¹) r
        simpa using h
    _ ≤ 4 * (Real.log 3)⁻¹ := by
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) + 3 := by
          have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          linarith
        have hpos : 0 ≤ (Real.log ((r : ℝ) + 3))⁻¹ := inv_nonneg.mpr (Real.log_nonneg hr_ge)
        linarith
    _ ≤ 6 := by
        have hlog3 := two_div_three_le_log_three
        have hinv : (Real.log 3)⁻¹ ≤ 3 / 2 := by
          rw [inv_le_comm₀ (Real.log_pos (by norm_num)) (by positivity)]
          linarith
        linarith

private lemma abs_sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {M : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hbound : ∀ t : ℝ, |f' t| ≤ M) (t₁ t₂ : ℝ) :
    |f t₁ - f t₂| ≤ M * |t₁ - t₂| := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Icc t₁ t₂) :=
      (Differentiable.continuous fun t ↦ (hderiv t).differentiableAt).continuousOn
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont fun t _ ↦ hderiv t
    have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have heq : f t₂ - f t₁ = f' c * (t₂ - t₁) := ((eq_div_iff hpos.ne').mp hc).symm
    rw [abs_sub_comm, abs_sub_comm t₁ t₂, heq, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hbound c) hpos.le
  · simp
  · have hcont : ContinuousOn f (Icc t₂ t₁) :=
      (Differentiable.continuous fun t ↦ (hderiv t).differentiableAt).continuousOn
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont fun t _ ↦ hderiv t
    have hpos : 0 < t₁ - t₂ := sub_pos.mpr hgt
    have heq : f t₁ - f t₂ = f' c * (t₁ - t₂) := ((eq_div_iff hpos.ne').mp hc).symm
    rw [heq, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hbound c) hpos.le

private lemma norm_sub_le_of_hasDerivAt_le {F F' : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t) (hbound : ∀ t : ℝ, ‖F' t‖ ≤ M) (t₁ t₂ : ℝ) :
    ‖F t₁ - F t₂‖ ≤ M * |t₁ - t₂| := by
  by_cases h0 : F t₁ - F t₂ = 0
  · rw [h0, norm_zero]
    exact mul_nonneg hM (abs_nonneg _)
  · let v : ℂ := starRingEnd ℂ (F t₁ - F t₂)
    have hv_norm : ‖v‖ = ‖F t₁ - F t₂‖ := Complex.norm_conj _
    have hv_pos : 0 < ‖F t₁ - F t₂‖ := norm_pos_iff.mpr h0
    let g : ℝ → ℝ := fun t ↦ (v * F t).re
    let g' : ℝ → ℝ := fun t ↦ (v * F' t).re
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hderiv t).const_mul v)
    have hg_bound : ∀ t : ℝ, |g' t| ≤ ‖v‖ * M := fun t ↦
      (Complex.abs_re_le_norm (v * F' t)).trans
        ((norm_mul v (F' t)).le.trans (mul_le_mul_of_nonneg_left (hbound t) (norm_nonneg v)))
    have hmvt := abs_sub_le_of_hasDerivAt_le hg_deriv hg_bound t₁ t₂
    have hdiff : g t₁ - g t₂ = ‖F t₁ - F t₂‖ ^ 2 := by
      dsimp [g, v]
      rw [← Complex.sub_re, ← mul_sub, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hsq : ‖F t₁ - F t₂‖ ^ 2 ≤ ‖F t₁ - F t₂‖ * (M * |t₁ - t₂|) := by
      calc
        ‖F t₁ - F t₂‖ ^ 2 ≤ |g t₁ - g t₂| := by rw [hdiff]; exact le_abs_self _
        _ ≤ (‖v‖ * M) * |t₁ - t₂| := hmvt
        _ = ‖F t₁ - F t₂‖ * (M * |t₁ - t₂|) := by rw [hv_norm, mul_assoc]
    exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hv_pos

/-- `τ ↦ (PaperLib.Polynomial.chasePeakingPoly a).eval (exp (2 * π * τ * I))` has derivative
`PaperLib.Polynomial.chaseCircleDeriv a t` at every `t : ℝ`. -/
theorem hasDerivAt_eval_chasePeakingPoly_exp (a t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦
        (chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I)))
      (chaseCircleDeriv a t) t := by
  have hfun :
      (fun τ : ℝ ↦
        (chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I))) =
      fun τ : ℝ ↦
        ((1 - a : ℝ) : ℂ) *
          ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
            (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) *
              Complex.exp (((2 * Real.pi * (j : ℝ) * τ : ℝ) : ℂ) * Complex.I) := by
    ext τ
    rw [eval_chasePeakingPoly_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [hfun, chaseCircleDeriv_eq_weight]
  have hsum :
      HasDerivAt
        (fun τ : ℝ ↦
          ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
            (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) *
              Complex.exp (((2 * Real.pi * (j : ℝ) * τ : ℝ) : ℂ) * Complex.I))
        (∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
          (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) *
            ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I *
            Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ (((2 * Real.pi * (j : ℝ) * τ : ℝ) : ℂ) * Complex.I))
        ((((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * (j : ℝ) * τ) (2 * Real.pi * (j : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (j : ℝ))
      simpa [mul_assoc] using h1.ofReal_comp.mul_const Complex.I
    have hexp := (Complex.hasDerivAt_exp _).comp t hlin
    simpa [mul_assoc, mul_left_comm, mul_comm] using hexp.const_mul
      (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ))
  exact hsum.const_mul (((1 - a : ℝ) : ℂ))

/-- For `a ∈ (0, 1]` and every `t : ℝ`, `‖PaperLib.Polynomial.chaseCircleDeriv a t‖ ≤ 192`. -/
theorem norm_chaseCircleDeriv_le {a : ℝ} (ha : a ∈ Ioc 0 1) (t : ℝ) :
    ‖chaseCircleDeriv a t‖ ≤ 192 := by
  have hr : 1 ≤ ⌊a⁻¹⌋₊ := one_le_floor_inv ha
  have hsum_gt : 1 / 4 < chaseWeightSum ⌊a⁻¹⌋₊ := (chaseWeightSum_bounds hr).1
  have hsum_pos : 0 < chaseWeightSum ⌊a⁻¹⌋₊ := by linarith
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have h1a_le : 1 - a ≤ 1 := by linarith [ha.1]
  rw [chaseCircleDeriv_eq_weight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1a]
  have hsum_norm :
      ‖∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
          (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) *
            ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I *
            Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ≤
        (2 * Real.pi / chaseWeightSum ⌊a⁻¹⌋₊) *
          ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊, 1 / ((j : ℝ) * Real.log ((j : ℝ) + 3) ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hw_pos : 0 ≤ chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ :=
      div_nonneg (chaseWeightTerm_pos hj1).le hsum_pos.le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw_pos,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (j : ℝ))]
    dsimp [chaseWeightTerm]
    apply le_of_eq
    field_simp [hj_pos.ne', hsum_pos.ne']
  have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
  have hquot : 2 * Real.pi / chaseWeightSum ⌊a⁻¹⌋₊ ≤ 32 := by
    rw [div_le_iff₀ hsum_pos]
    linarith
  have h6 := sum_inv_mul_log_sq_le ⌊a⁻¹⌋₊
  calc
    (1 - a) * ‖∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊,
        (((chaseWeightTerm j / chaseWeightSum ⌊a⁻¹⌋₊ : ℝ) : ℂ)) *
          ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I *
          Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖
      ≤ 1 * ((2 * Real.pi / chaseWeightSum ⌊a⁻¹⌋₊) *
          ∑ j ∈ Finset.Icc 1 ⌊a⁻¹⌋₊, 1 / ((j : ℝ) * Real.log ((j : ℝ) + 3) ^ 2)) :=
        mul_le_mul h1a_le hsum_norm (norm_nonneg _) zero_le_one
    _ ≤ 1 * (32 * 6) := by
        rw [one_mul, one_mul]
        exact mul_le_mul hquot h6 (Finset.sum_nonneg fun j _ ↦ by positivity) (by positivity)
    _ = 192 := by norm_num

/-- Uniform angular Lipschitz regularity of `PaperLib.Polynomial.chasePeakingPoly a`: for
`a ∈ (0, 1]` and all `t₁, t₂ : ℝ`,
`‖h_a(exp (2 * π * t₁ * I)) - h_a(exp (2 * π * t₂ * I))‖ ≤ 192 * |t₁ - t₂|`. -/
theorem norm_eval_chasePeakingPoly_exp_sub_le {a : ℝ} (ha : a ∈ Ioc 0 1) (t₁ t₂ : ℝ) :
    ‖(chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I)) -
        (chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I))‖ ≤
      192 * |t₁ - t₂| :=
  norm_sub_le_of_hasDerivAt_le (by positivity) (hasDerivAt_eval_chasePeakingPoly_exp a)
    (norm_chaseCircleDeriv_le ha) t₁ t₂

/-- Deviation from `1 - a` near `t = 0`: for `a ∈ (0, 1]` and all `t : ℝ`,
`‖h_a(exp (2 * π * t * I)) - (1 - a)‖ ≤ 192 * |t|`. -/
theorem norm_eval_chasePeakingPoly_exp_sub_one_sub_le {a : ℝ} (ha : a ∈ Ioc 0 1) (t : ℝ) :
    ‖(chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) -
        ((1 - a : ℝ) : ℂ)‖ ≤
      192 * |t| := by
  have h := norm_eval_chasePeakingPoly_exp_sub_le ha t 0
  simpa [eval_one_chasePeakingPoly ha] using h

/-! ### Linear Radial Drop Away from `t = 0` -/

private lemma norm_sq_sum_exp_eq {r : ℕ} (w : ℕ → ℝ) (hw : ∑ j ∈ Finset.Icc 1 r, w j = 1)
    (t : ℝ) :
    1 - ‖∑ j ∈ Finset.Icc 1 r, ((w j : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      ∑ i ∈ Finset.Icc 1 r, ∑ j ∈ Finset.Icc 1 r,
        w i * w j * (1 - Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) * t)) := by
  set z : ℂ := ∑ j ∈ Finset.Icc 1 r, ((w j : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)
  have hre : z.re = ∑ j ∈ Finset.Icc 1 r, w j * Real.cos (2 * Real.pi * (j : ℝ) * t) := by
    dsimp [z]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have him : z.im = ∑ j ∈ Finset.Icc 1 r, w j * Real.sin (2 * Real.pi * (j : ℝ) * t) := by
    dsimp [z]
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h1 : (1 : ℝ) = ∑ i ∈ Finset.Icc 1 r, ∑ j ∈ Finset.Icc 1 r, w i * w j := by
    rw [← Finset.sum_mul_sum, hw, mul_one]
  rw [hnorm, hre, him, sq, Finset.sum_mul_sum, sq, Finset.sum_mul_sum]
  conv_lhs => rw [h1]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcos : Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) * t) =
      Real.cos (2 * Real.pi * (j : ℝ) * t) * Real.cos (2 * Real.pi * (i : ℝ) * t) +
        Real.sin (2 * Real.pi * (j : ℝ) * t) * Real.sin (2 * Real.pi * (i : ℝ) * t) := by
    rw [show 2 * Real.pi * ((j : ℝ) - (i : ℝ)) * t =
      2 * Real.pi * (j : ℝ) * t - 2 * Real.pi * (i : ℝ) * t by ring, Real.cos_sub]
  rw [hcos]
  ring

private lemma chase_cosine_sum_ge_of_lt_one_sixth {a u : ℝ} (ha : a ∈ Ioc 0 (1 / 16))
    (hau : a ≤ u) (hu6 : u < 1 / 6) :
    u / (192 * Real.log (a⁻¹) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 (⌊a⁻¹⌋₊ - 1),
        (chaseWeightTerm (k + 1) / chaseWeightSum ⌊a⁻¹⌋₊) *
          (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)) := by
  set r : ℕ := ⌊a⁻¹⌋₊
  have ha_inv_ge : (16 : ℝ) ≤ a⁻¹ := sixteen_le_inv_of_mem_Ioc ha
  have hr1 : 1 ≤ r := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ a⁻¹))
  have hu_pos : 0 < u := ha.1.trans_le hau
  set v : ℝ := u⁻¹
  have hv_gt : 6 < v :=
    (lt_inv_comm₀ (by positivity) hu_pos).mpr (by simpa only [one_div] using hu6)
  have hv_le_ainv : v ≤ a⁻¹ := inv_anti₀ ha.1 hau
  have hv_pos : 0 < v := by linarith
  have hsum_bounds := chaseWeightSum_bounds hr1
  have hsum_pos : 0 < chaseWeightSum r := lt_trans (by positivity) hsum_bounds.1
  let w : ℕ → ℝ := fun j ↦ chaseWeightTerm j / chaseWeightSum r
  have hw_nonneg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ w j := fun j hj ↦
    div_nonneg (chaseWeightTerm_pos (Finset.mem_Icc.mp hj).1).le hsum_pos.le
  have hlog_ainv_ge : 2 ≤ Real.log (a⁻¹) := by
    have h16 : Real.log 16 = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [one_le_log_four, Real.log_le_log (by positivity) ha_inv_ge]
  let k_lo : ℕ := ⌈(1 / 4 : ℝ) * v⌉₊
  let k_hi : ℕ := ⌊(3 / 4 : ℝ) * v⌋₊
  have hk_lo_ge : 2 ≤ k_lo :=
    Nat.lt_ceil.mpr (by exact_mod_cast (by linarith : (1 : ℝ) < (1 / 4 : ℝ) * v))
  have hk_hi_le : k_hi ≤ r - 1 := by
    have hr_gt : a⁻¹ - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
    have hk_le : (k_hi : ℝ) ≤ (3 / 4 : ℝ) * v := Nat.floor_le (by positivity)
    have hlt_nat : k_hi < r := by exact_mod_cast (by linarith : (k_hi : ℝ) < (r : ℝ))
    omega
  have hsub_Icc : Finset.Icc k_lo k_hi ⊆ Finset.Icc 1 (r - 1) := by
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hterm_ge : ∀ k ∈ Finset.Icc k_lo k_hi,
      u ^ 2 / (32 * Real.log (a⁻¹) ^ 2) ≤
        w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk_lo_real : (1 / 4 : ℝ) * v ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk1)
    have hk_hi_real : (k : ℝ) ≤ (3 / 4 : ℝ) * v :=
      (by exact_mod_cast hk2 : (k : ℝ) ≤ (k_hi : ℝ)).trans (Nat.floor_le (by positivity))
    have hvu : v * u = 1 := inv_mul_cancel₀ hu_pos.ne'
    have hcos_nonpos : Real.cos (2 * Real.pi * (k : ℝ) * u) ≤ 0 := by
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · have hmul : (1 / 4 : ℝ) * (v * u) ≤ (k : ℝ) * u := by
          nlinarith [mul_le_mul_of_nonneg_right hk_lo_real hu_pos.le]
        rw [hvu, mul_one] at hmul
        nlinarith [Real.pi_pos]
      · have hmul : (k : ℝ) * u ≤ (3 / 4 : ℝ) * (v * u) := by
          nlinarith [mul_le_mul_of_nonneg_right hk_hi_real hu_pos.le]
        rw [hvu, mul_one] at hmul
        nlinarith [Real.pi_pos]
    have hk1_sq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 / u ^ 2 := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * v := by push_cast; linarith
      calc
        ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * v) ^ 2 := pow_le_pow_left₀ (by positivity) hk1_le 2
        _ = 4 / u ^ 2 := by dsimp [v]; ring
    have hlog_sq : Real.log (((k + 1 : ℕ) : ℝ) + 3) ^ 2 ≤ 4 * Real.log (a⁻¹) ^ 2 := by
      have hk4_le : ((k + 1 : ℕ) : ℝ) + 3 ≤ (a⁻¹) ^ 2 := by
        have hkr : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ r)
        nlinarith [Nat.floor_le (by positivity : 0 ≤ a⁻¹), ha_inv_ge]
      have hlog_le : Real.log (((k + 1 : ℕ) : ℝ) + 3) ≤ 2 * Real.log (a⁻¹) := by
        calc
          Real.log (((k + 1 : ℕ) : ℝ) + 3) ≤ Real.log ((a⁻¹) ^ 2) :=
            Real.log_le_log (by positivity) hk4_le
          _ = 2 * Real.log (a⁻¹) := by rw [Real.log_pow]; norm_num
      have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 3 := by
        have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg (k + 1)
        linarith
      exact (pow_le_pow_left₀ (Real.log_nonneg hk_ge1) hlog_le 2).trans_eq (by ring)
    have hwk_ge : u ^ 2 / (32 * Real.log (a⁻¹) ^ 2) ≤ w (k + 1) := by
      dsimp [w, chaseWeightTerm]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
      have hlog_k_pos : 0 < Real.log (((k + 1 : ℕ) : ℝ) + 3) := Real.log_pos (by linarith)
      rw [div_div, le_div_iff₀ (by positivity)]
      have hprod_den :
          ((k + 1 : ℕ) : ℝ) ^ 2 * Real.log (((k + 1 : ℕ) : ℝ) + 3) ^ 2 * chaseWeightSum r ≤
            (4 / u ^ 2) * (4 * Real.log (a⁻¹) ^ 2) * 2 :=
        mul_le_mul (mul_le_mul hk1_sq hlog_sq (sq_nonneg _) (by positivity))
          hsum_bounds.2.le hsum_pos.le (by positivity)
      have hsimp :
          u ^ 2 / (32 * Real.log (a⁻¹) ^ 2) *
            ((4 / u ^ 2) * (4 * Real.log (a⁻¹) ^ 2) * 2) = 1 := by
        rw [div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity)]
        field_simp [hu_pos.ne']
        ring
      exact (mul_le_mul_of_nonneg_left hprod_den (by positivity)).trans_eq hsimp
    have hwk1_nonneg : 0 ≤ w (k + 1) :=
      hw_nonneg (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    calc
      u ^ 2 / (32 * Real.log (a⁻¹) ^ 2)
        = (u ^ 2 / (32 * Real.log (a⁻¹) ^ 2)) * 1 := (mul_one _).symm
      _ ≤ w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)) :=
        mul_le_mul hwk_ge (by linarith) zero_le_one hwk1_nonneg
  have hcard_ge : 1 / (6 * u) ≤ ((Finset.Icc k_lo k_hi).card : ℝ) := by
    have hlo_lt : (k_lo : ℝ) < (1 / 4 : ℝ) * v + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_gt : (3 / 4 : ℝ) * v - 1 < (k_hi : ℝ) := Nat.sub_one_lt_floor _
    have hle_nat : k_lo ≤ k_hi := by
      have hnat : k_lo < k_hi + 1 := by exact_mod_cast (by linarith : (k_lo : ℝ) < (k_hi : ℝ) + 1)
      omega
    have h16u : 1 / (6 * u) = (1 / 6 : ℝ) * v := by dsimp [v]; ring
    rw [h16u, Nat.card_Icc, Nat.cast_sub (by omega : k_lo ≤ k_hi + 1), Nat.cast_add, Nat.cast_one]
    linarith
  have hsimp :
      (1 / (6 * u)) * (u ^ 2 / (32 * Real.log (a⁻¹) ^ 2)) =
        u / (192 * Real.log (a⁻¹) ^ 2) := by
    field_simp [hu_pos.ne']
    ring
  calc
    u / (192 * Real.log (a⁻¹) ^ 2)
      = (1 / (6 * u)) * (u ^ 2 / (32 * Real.log (a⁻¹) ^ 2)) := hsimp.symm
    _ ≤ ((Finset.Icc k_lo k_hi).card : ℝ) * (u ^ 2 / (32 * Real.log (a⁻¹) ^ 2)) :=
      mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    _ = ∑ _k ∈ Finset.Icc k_lo k_hi, (u ^ 2 / (32 * Real.log (a⁻¹) ^ 2)) := by simp
    _ ≤ ∑ k ∈ Finset.Icc k_lo k_hi, w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)) :=
      Finset.sum_le_sum hterm_ge
    _ ≤ ∑ k ∈ Finset.Icc 1 (r - 1), w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun k hk _ ↦ by
        have hk_mem : k + 1 ∈ Finset.Icc 1 r := by
          have hk' := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact mul_nonneg (hw_nonneg (k + 1) hk_mem) (sub_nonneg.mpr (Real.cos_le_one _))

private lemma first_row_cosine_le_one_sub_norm_sq {r : ℕ} (hr1 : 1 ≤ r) (w : ℕ → ℝ)
    (hw_sum : ∑ j ∈ Finset.Icc 1 r, w j = 1) (hw_nonneg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ w j) (t : ℝ) :
    w 1 * ∑ k ∈ Finset.Icc 1 (r - 1), w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * |t|)) ≤
      1 - ‖∑ j ∈ Finset.Icc 1 r, ((w j : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  rw [norm_sq_sum_exp_eq w hw_sum t]
  have h1_mem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩
  have hrow :
      ∑ j ∈ Finset.Icc 1 r,
          w 1 * w j * (1 - Real.cos (2 * Real.pi * ((j : ℝ) - ((1 : ℕ) : ℝ)) * t)) ≤
        ∑ i ∈ Finset.Icc 1 r, ∑ j ∈ Finset.Icc 1 r,
          w i * w j * (1 - Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) * t)) :=
    Finset.single_le_sum
      (s := Finset.Icc 1 r)
      (f := fun i : ℕ ↦
        ∑ j ∈ Finset.Icc 1 r, w i * w j * (1 - Real.cos (2 * Real.pi * ((j : ℝ) - (i : ℝ)) * t)))
      (fun i hi ↦ Finset.sum_nonneg fun j hj ↦ mul_nonneg (mul_nonneg (hw_nonneg i hi)
        (hw_nonneg j hj)) (sub_nonneg.mpr (Real.cos_le_one _))) h1_mem
  have hinj :
      w 1 * ∑ k ∈ Finset.Icc 1 (r - 1), w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * |t|)) =
        ∑ j ∈ Finset.Icc 2 r,
          w 1 * w j * (1 - Real.cos (2 * Real.pi * ((j : ℝ) - ((1 : ℕ) : ℝ)) * t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ _ k₂ _ heq; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      have hcos_abs :
          Real.cos (2 * Real.pi * (k : ℝ) * |t|) =
            Real.cos (2 * Real.pi * (((k + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * t) := by
        have hk_cast : (((k + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = (k : ℝ) := by push_cast; ring
        rw [hk_cast]
        rcases abs_cases t with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · rw [hpos]
        · rw [hneg, show 2 * Real.pi * (k : ℝ) * -t = -(2 * Real.pi * (k : ℝ) * t) by ring,
            Real.cos_neg]
      rw [hcos_abs, ← mul_assoc]
  rw [hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
    fun j hj _ ↦ mul_nonneg (mul_nonneg (hw_nonneg 1 h1_mem) (hw_nonneg j hj))
      (sub_nonneg.mpr (Real.cos_le_one _))).trans hrow

/-- Linear radial drop away from `t = 0`: for `a ∈ (0, 1 / 16]` and `t : ℝ` with
`a ≤ |t| ≤ 1 / 2`,
`‖h_a(exp (2 * π * t * I))‖ ≤ 1 - |t| / (4096 * Real.log (a⁻¹) ^ 2)`. -/
theorem norm_eval_chasePeakingPoly_exp_le_sub {a : ℝ} (ha : a ∈ Ioc 0 (1 / 16)) {t : ℝ}
    (ht_half : |t| ≤ 1 / 2) (ht_ge : a ≤ |t|) :
    ‖(chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))‖ ≤
      1 - |t| / (4096 * Real.log (a⁻¹) ^ 2) := by
  set r : ℕ := ⌊a⁻¹⌋₊
  have ha_inv_ge : (16 : ℝ) ≤ a⁻¹ := sixteen_le_inv_of_mem_Ioc ha
  have hr16 : 16 ≤ r := Nat.le_floor (by exact_mod_cast ha_inv_ge)
  have hr1 : 1 ≤ r := by omega
  have ha1 : a ∈ Ioc 0 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  let w : ℕ → ℝ := fun j ↦ chaseWeightTerm j / chaseWeightSum r
  have hw_sum : ∑ j ∈ Finset.Icc 1 r, w j = 1 := sum_chaseNormalizedWeight_eq_one hr1
  have hsum_bounds := chaseWeightSum_bounds hr1
  have hsum_pos : 0 < chaseWeightSum r := lt_trans (by positivity) hsum_bounds.1
  have hw_nonneg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ w j := fun j hj ↦
    div_nonneg (chaseWeightTerm_pos (Finset.mem_Icc.mp hj).1).le hsum_pos.le
  have hw1_ge : 1 / 8 ≤ w 1 := by
    dsimp [w, chaseWeightTerm]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog4_sq : Real.log 4 ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ hlog4_pos.le log_four_lt_two.le 2).trans_eq (by norm_num)
    rw [Nat.cast_one, show (1 : ℝ) + 3 = 4 by norm_num, one_pow, one_mul, div_div,
      le_div_iff₀ (by positivity)]
    nlinarith [hsum_bounds.2]
  have hlog_ainv_ge : 2 ≤ Real.log (a⁻¹) := by
    have h16 : Real.log 16 = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [one_le_log_four, Real.log_le_log (by positivity) ha_inv_ge]
  set z : ℂ := ∑ j ∈ Finset.Icc 1 r, ((w j : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)
  have hz_le_one : ‖z‖ ≤ 1 := by
    calc
      ‖z‖ ≤ ∑ j ∈ Finset.Icc 1 r,
          ‖((w j : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc 1 r, w j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hw_nonneg j hj)]
      _ = 1 := hw_sum
  set u : ℝ := |t|
  have hu_pos : 0 < u := ha.1.trans_le ht_ge
  have h1_sub_sq :
      w 1 * ∑ k ∈ Finset.Icc 1 (r - 1), w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)) ≤
        1 - ‖z‖ ^ 2 :=
    first_row_cosine_le_one_sub_norm_sq hr1 w hw_sum hw_nonneg t
  have hdrop_sq : u / (2048 * Real.log (a⁻¹) ^ 2) ≤ 1 - ‖z‖ ^ 2 := by
    by_cases hu6 : 1 / 6 ≤ u
    · have hw2_ge : 1 / 32 ≤ w 2 := by
        dsimp [w, chaseWeightTerm]
        have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
        have hlog5_sq : Real.log 5 ^ 2 ≤ 4 :=
          (pow_le_pow_left₀ hlog5_pos.le log_five_lt_two.le 2).trans_eq (by norm_num)
        rw [show (2 : ℝ) + 3 = 5 by norm_num, div_div,
          le_div_iff₀ (by positivity)]
        nlinarith [hsum_bounds.2]
      have hcos_le : Real.cos (2 * Real.pi * (1 : ℝ) * u) ≤ 1 / 2 := by
        calc
          Real.cos (2 * Real.pi * (1 : ℝ) * u) ≤ Real.cos (Real.pi / 3) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
              (by nlinarith [Real.pi_pos, ht_half]) (by nlinarith [Real.pi_pos, hu6])
          _ = 1 / 2 := Real.cos_pi_div_three
      have hsingle :
          w 2 * (1 - Real.cos (2 * Real.pi * (1 : ℝ) * u)) ≤
            ∑ k ∈ Finset.Icc 1 (r - 1), w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)) := by
        simpa using Finset.single_le_sum
          (s := Finset.Icc 1 (r - 1))
          (f := fun k : ℕ ↦ w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)))
          (fun k hk ↦ by
            have hk_mem : k + 1 ∈ Finset.Icc 1 r := by
              have hk' := Finset.mem_Icc.mp hk
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            exact mul_nonneg (hw_nonneg (k + 1) hk_mem) (sub_nonneg.mpr (Real.cos_le_one _)))
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hw2_cos : 1 / 64 ≤ w 2 * (1 - Real.cos (2 * Real.pi * (1 : ℝ) * u)) := by nlinarith
      have h512 : 1 / 512 ≤ 1 - ‖z‖ ^ 2 :=
        (by nlinarith : 1 / 512 ≤ w 1 * (w 2 * (1 - Real.cos (2 * Real.pi * (1 : ℝ) * u)))).trans
          ((mul_le_mul_of_nonneg_left hsingle (by positivity)).trans h1_sub_sq)
      have hquot_le : u / (2048 * Real.log (a⁻¹) ^ 2) ≤ 1 / 512 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [ht_half, show 4 ≤ Real.log (a⁻¹) ^ 2 by nlinarith]
      exact hquot_le.trans h512
    · push Not at hu6
      have hsub := chase_cosine_sum_ge_of_lt_one_sixth ha ht_ge hu6
      have h1536 : u / (1536 * Real.log (a⁻¹) ^ 2) ≤ 1 - ‖z‖ ^ 2 := by
        calc
          u / (1536 * Real.log (a⁻¹) ^ 2)
            = (1 / 8 : ℝ) * (u / (192 * Real.log (a⁻¹) ^ 2)) := by ring
          _ ≤ w 1 * ∑ k ∈ Finset.Icc 1 (r - 1),
                w (k + 1) * (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)) :=
            mul_le_mul hw1_ge hsub (by positivity) (by positivity)
          _ ≤ 1 - ‖z‖ ^ 2 := h1_sub_sq
      have hden_le : 1536 * Real.log (a⁻¹) ^ 2 ≤ 2048 * Real.log (a⁻¹) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (a⁻¹))]
      exact (div_le_div_of_nonneg_left hu_pos.le (by positivity) hden_le).trans h1536
  have hz_drop : ‖z‖ ≤ 1 - u / (4096 * Real.log (a⁻¹) ^ 2) := by
    have h1z : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z, hz_le_one]
    have hhalf : u / (4096 * Real.log (a⁻¹) ^ 2) =
        (1 / 2 : ℝ) * (u / (2048 * Real.log (a⁻¹) ^ 2)) := by ring
    linarith
  have heval_norm :
      ‖(chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))‖ =
        (1 - a) * ‖z‖ := by
    rw [eval_chasePeakingPoly_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ha1.2)]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [heval_norm]
  exact (mul_le_of_le_one_left (norm_nonneg z) (by linarith [ha.1])).trans hz_drop

end PaperLib.Polynomial
