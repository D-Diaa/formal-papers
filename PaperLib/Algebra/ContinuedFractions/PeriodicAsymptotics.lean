module

public import PaperLib.Algebra.ContinuedFractions.PeriodicBinet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Asymptotics of Periodic Continued Fractions: Explicit Witnesses

Re-exports `PaperLib.Algebra.ContinuedFractions.PeriodicBinet` and
`PaperLib.Algebra.ContinuedFractions.PeriodicMatrix`, and provides explicit periodic continued
fraction expansions, period transfer matrices, eigenvalues, Binet asymptotics, and sharpness
witnesses:

1. **Quadratic irrational expansions (`√2` and `√3`)**: canonical partial-quotient sequences
   `sqrtTwoDigits` (`√2 - 1 = [0; \overline{2}]`, `√2 = [1; \overline{2}]`) and
   `sqrtThreeDigits` (`√3 - 1 = [0; \overline{1, 2}]`, `√3 = [1; \overline{1, 2}]`), explicit
   transfer matrices (`[[2, 1], [1, 0]]`, `[[5, 2], [2, 1]]`, `[[3, 1], [2, 1]]`), eigenvalues
   (`1 + √2`, `(1 + √2)^2 = 3 + 2√2`, `2 + √3`), and full Binet convergent and approximation-error
   witnesses (`sqrtTwo_asymptotics_witness`, `sqrtThree_asymptotics_witness`).
2. **Non-vacuity and sharpness witnesses**: non-vacuity and separation witnesses for
   `IsEventuallyPeriodic` (`exists_isEventuallyPeriodic_and_not`) and
   `HasPosIrrationalEigenvalues` (`exists_hasPosIrrationalEigenvalues_and_not`), strictly eventually
   periodic witness `[0; 3, 4, \overline{1, 2}] = (3 + √3) / (10 + 3√3)`
   (`strictly_eventually_periodic_witness`), and sharpness witness for `Real.distInt` at `k = 0`
   (`distInt_periodic_k_zero_sharp_witness`).

## Main declarations

- `GenContFract.sqrtTwoDigits`, `GenContFract.sqrtThreeDigits`
- `GenContFract.infEvalInt_zero_sqrtTwoDigits`, `GenContFract.infEvalInt_one_sqrtTwoDigits`,
  `GenContFract.periodMatrix_sqrtTwo_one`, `GenContFract.periodMatrix_sqrtTwo_two`,
  `GenContFract.periodEigenvalue_sqrtTwo_one`, `GenContFract.periodEigenvalue_sqrtTwo_two`,
  `GenContFract.sqrtTwo_asymptotics_witness`
- `GenContFract.infEvalInt_zero_sqrtThreeDigits`, `GenContFract.infEvalInt_one_sqrtThreeDigits`,
  `GenContFract.periodMatrix_sqrtThree`, `GenContFract.periodEigenvalue_sqrtThree`,
  `GenContFract.sqrtThree_asymptotics_witness`
- `GenContFract.exists_isEventuallyPeriodic_and_not`,
  `GenContFract.exists_hasPosIrrationalEigenvalues_and_not`,
  `GenContFract.strictly_eventually_periodic_witness`,
  `GenContFract.distInt_periodic_k_zero_sharp_witness`
-/

@[expose] public section

open Matrix

namespace GenContFract

section Witnesses

private lemma cfPartQuotNat_infEvalInt_one_zero {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n) :
    Dynamics.cfPartQuotNat (infEvalInt 1 a) 0 = 1 := by
  rw [Dynamics.cfPartQuotNat_zero, infEvalInt_eq_add 1 ha, Int.floor_intCast_add,
    Int.floor_eq_zero_iff.mpr ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩]; norm_num

private lemma cfPartQuotNat_infEvalInt_one_succ {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (k : ℕ) :
    Dynamics.cfPartQuotNat (infEvalInt 1 a) (k + 1) = a (k + 1) := by
  rw [Dynamics.cfPartQuotNat_succ, infEvalInt_eq_add 1 ha, Int.fract_intCast_add,
    Int.fract_eq_self.mpr ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩,
    ← cfDigit_succ, cfDigit_infEvalInt_zero ha (by omega)]

/-- Canonical partial-quotient sequence `[0; 2, 2, 2, …]` for `√2 - 1`. -/
def sqrtTwoDigits : ℕ → ℕ | 0 => 0 | _ + 1 => 2

theorem sqrtTwoDigits_def (n : ℕ) :
    sqrtTwoDigits n = match n with | 0 => 0 | _ + 1 => 2 := by cases n <;> rfl

@[simp, grind =] theorem sqrtTwoDigits_zero : sqrtTwoDigits 0 = 0 := rfl

@[simp, grind =] theorem sqrtTwoDigits_succ (n : ℕ) : sqrtTwoDigits (n + 1) = 2 := rfl

theorem one_le_sqrtTwoDigits : ∀ n, 1 ≤ n → 1 ≤ sqrtTwoDigits n
  | 0, h => absurd h (by omega)
  | _ + 1, _ => by simp

theorem isEventuallyPeriodicFrom_sqrtTwoDigits_one :
    IsEventuallyPeriodicFrom sqrtTwoDigits 0 1 := by
  refine ⟨le_rfl, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [Nat.add_assoc]

theorem isEventuallyPeriodicFrom_sqrtTwoDigits_two : IsEventuallyPeriodicFrom sqrtTwoDigits 0 2 :=
  isEventuallyPeriodicFrom_sqrtTwoDigits_one.two_mul

/-- Exact continued-fraction evaluation `[0; \overline{2}] = √2 - 1`. -/
theorem infEvalInt_zero_sqrtTwoDigits : infEvalInt 0 sqrtTwoDigits = √2 - 1 := by
  set x := infEvalInt 0 sqrtTwoDigits
  have hx_pos : 0 < x := infEvalInt_zero_pos one_le_sqrtTwoDigits
  have hshift : infEvalInt 0 (fun i ↦ sqrtTwoDigits (i + 1)) = x :=
    infEvalInt_congr_pos 0 fun i hi ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; simp [Nat.add_assoc]
  have hrec : x = (2 + x)⁻¹ := by
    have h := infEvalInt_zero_eq_gaussBranch one_le_sqrtTwoDigits
    rw [sqrtTwoDigits_succ, hshift, gaussBranch_eq_inv] at h; exact_mod_cast h
  have hquad : (x + 1) ^ 2 = 2 := by
    have hmul := congrArg (· * (2 + x)) hrec; rw [inv_mul_cancel₀ (by linarith)] at hmul; nlinarith
  have hsqrt : x + 1 = √2 := by rw [← Real.sqrt_sq (by linarith : 0 ≤ x + 1), hquad]
  linarith

/-- Exact continued-fraction evaluation `[1; \overline{2}] = √2`. -/
theorem infEvalInt_one_sqrtTwoDigits : infEvalInt 1 sqrtTwoDigits = √2 := by
  rw [infEvalInt_eq_add 1 one_le_sqrtTwoDigits, Int.cast_one, infEvalInt_zero_sqrtTwoDigits]; ring

theorem cfDigit_sqrtTwo_sub_one_zero : cfDigit (√2 - 1) 0 = 0 := cfDigit_zero _

theorem cfDigit_sqrtTwo_sub_one_succ (k : ℕ) : cfDigit (√2 - 1) (k + 1) = 2 := by
  rw [← infEvalInt_zero_sqrtTwoDigits, cfDigit_infEvalInt_zero one_le_sqrtTwoDigits (by omega),
    sqrtTwoDigits_succ]

theorem isEventuallyPeriodicFrom_cfDigit_sqrtTwo_sub_one :
    IsEventuallyPeriodicFrom (cfDigit (√2 - 1)) 0 2 := by
  refine ⟨by omega, fun n hn ↦ ?_⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 + 2 = k + 2 + 1 by omega, cfDigit_sqrtTwo_sub_one_succ,
    cfDigit_sqrtTwo_sub_one_succ]

theorem cfPartQuotNat_sqrtTwo_zero : Dynamics.cfPartQuotNat (√2) 0 = 1 :=
  infEvalInt_one_sqrtTwoDigits ▸ cfPartQuotNat_infEvalInt_one_zero one_le_sqrtTwoDigits

@[simp] theorem cfPartQuotNat_sqrtTwo_succ (k : ℕ) : Dynamics.cfPartQuotNat (√2) (k + 1) = 2 :=
  infEvalInt_one_sqrtTwoDigits ▸ cfPartQuotNat_infEvalInt_one_succ one_le_sqrtTwoDigits k

/-- Explicit period-`1` transfer matrix `[[2, 1], [1, 0]]` for `√2 - 1`. -/
theorem periodMatrix_sqrtTwo_one :
    periodMatrix sqrtTwoDigits 0 1 =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [periodMatrix_def, periodBlockInt_def]

/-- Explicit period-`2` transfer matrix `[[5, 2], [2, 1]]` for `√2 - 1`. -/
theorem periodMatrix_sqrtTwo_two :
    periodMatrix sqrtTwoDigits 0 2 =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 5 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [periodMatrix_def, periodBlockInt_def, List.range_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Period-`1` eigenvalue `1 + √2` for `√2 - 1`. -/
theorem periodEigenvalue_sqrtTwo_one :
    periodEigenvalue (periodMatrix sqrtTwoDigits 0 1) = 1 + √2 := by
  rw [periodEigenvalue_def, periodMatrix_sqrtTwo_one, charDisc_def, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  have h8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  norm_num; rw [h8]; ring

/-- Period-`2` eigenvalue `(1 + √2)^2 = 3 + 2√2` for `√2 - 1`. -/
theorem periodEigenvalue_sqrtTwo_two :
    periodEigenvalue (periodMatrix sqrtTwoDigits 0 2) = (1 + √2) ^ 2 ∧
      periodEigenvalue (periodMatrix sqrtTwoDigits 0 2) = 3 + 2 * √2 := by
  have hsq : periodEigenvalue (periodMatrix sqrtTwoDigits 0 2) = (1 + √2) ^ 2 := by
    rw [periodMatrix_two_mul isEventuallyPeriodicFrom_sqrtTwoDigits_one,
      periodEigenvalue_sq (hasRealIrrationalSpectrum_periodMatrix one_le_sqrtTwoDigits 0 le_rfl)
        (one_le_trace_periodMatrix one_le_sqrtTwoDigits 0 le_rfl),
      periodEigenvalue_sqrtTwo_one]
  refine ⟨hsq, ?_⟩
  rw [hsq]; have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); linear_combination h2

/-- Complete convergent, spectral, and Binet asymptotics witness for `√2 - 1 = [0; \overline{2}]`.
-/
theorem sqrtTwo_asymptotics_witness :
    HasPosIrrationalEigenvalues (periodMatrix sqrtTwoDigits 0 2) ∧
      finEvalInt 0 sqrtTwoDigits 1 = 1 / 2 ∧ finEvalInt 0 sqrtTwoDigits 2 = 2 / 5 ∧
      finEvalInt 0 sqrtTwoDigits 3 = 5 / 12 ∧
      (∀ k r : ℕ, (Dynamics.convDen (√2 - 1) (2 * k + r) : ℝ) =
        binetMainCoeff sqrtTwoDigits 0 2 r * (3 + 2 * √2) ^ k +
          binetConjCoeff sqrtTwoDigits 0 2 r * (3 + 2 * √2) ^ (-(k : ℤ))) ∧
      (∀ k r : ℕ, Real.distInt ((Dynamics.convDen (√2 - 1) (2 * k + r) : ℝ) * (√2 - 1)) =
        binetErrCoeff 0 sqrtTwoDigits 0 r * (3 + 2 * √2) ^ (-(k : ℤ))) := by
  have hpos := hasPosIrrationalEigenvalues_periodMatrix_of_even one_le_sqrtTwoDigits 0
    (by omega) ⟨1, rfl⟩
  have hη := periodEigenvalue_sqrtTwo_two.2
  refine ⟨hpos, ?_, ?_, ?_, fun k r ↦ ?_, fun k r ↦ ?_⟩
  · norm_num [finEvalInt_def, List.range_succ, finEvalList_cons, finEvalList_nil]
  · norm_num [finEvalInt_def, List.range_succ, finEvalList_cons, finEvalList_nil]
  · norm_num [finEvalInt_def, List.range_succ, finEvalList_cons, finEvalList_nil]
  · have h := convDen_periodic_eq_of_even 0 one_le_sqrtTwoDigits
      isEventuallyPeriodicFrom_sqrtTwoDigits_two ⟨1, rfl⟩ k r
    rw [infEvalInt_zero_sqrtTwoDigits, zero_add, hη, Nat.mul_comm k 2] at h; exact h
  · have h := distInt_cfDenSeq_periodic_eq_of_two_le_first 0 one_le_sqrtTwoDigits
      (by simp) isEventuallyPeriodicFrom_sqrtTwoDigits_two k r
    rw [infEvalInt_zero_sqrtTwoDigits, zero_add, hη, Nat.mul_comm k 2,
      ← convDen_infEvalInt 0 one_le_sqrtTwoDigits (2 * k + r), infEvalInt_zero_sqrtTwoDigits] at h
    exact h

/-- Canonical partial-quotient sequence `[0; 1, 2, 1, 2, …]` for `√3 - 1`. -/
def sqrtThreeDigits : ℕ → ℕ | 0 => 0 | n + 1 => if n % 2 = 0 then 1 else 2

theorem sqrtThreeDigits_def (n : ℕ) :
    sqrtThreeDigits n = match n with | 0 => 0 | k + 1 => if k % 2 = 0 then 1 else 2 := by
  cases n <;> rfl

@[simp, grind =] theorem sqrtThreeDigits_zero : sqrtThreeDigits 0 = 0 := rfl

@[simp, grind =] theorem sqrtThreeDigits_succ (n : ℕ) :
    sqrtThreeDigits (n + 1) = if n % 2 = 0 then 1 else 2 := rfl

theorem one_le_sqrtThreeDigits : ∀ n, 1 ≤ n → 1 ≤ sqrtThreeDigits n
  | 0, h => absurd h (by omega)
  | n + 1, _ => by rw [sqrtThreeDigits_succ]; split_ifs <;> omega

theorem isEventuallyPeriodicFrom_sqrtThreeDigits :
    IsEventuallyPeriodicFrom sqrtThreeDigits 0 2 := by
  refine ⟨by omega, fun n hn ↦ ?_⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 + 2 = k + 2 + 1 by omega, sqrtThreeDigits_succ, sqrtThreeDigits_succ,
    Nat.add_mod_right]

/-- Exact continued-fraction evaluation `[0; \overline{1, 2}] = √3 - 1`. -/
theorem infEvalInt_zero_sqrtThreeDigits : infEvalInt 0 sqrtThreeDigits = √3 - 1 := by
  set x := infEvalInt 0 sqrtThreeDigits
  have hx_pos : 0 < x := infEvalInt_zero_pos one_le_sqrtThreeDigits
  have h1 : ∀ i, 1 ≤ i → 1 ≤ sqrtThreeDigits (i + 1) := fun i hi ↦
    one_le_sqrtThreeDigits (i + 1) (by omega)
  have hshift2 : infEvalInt 0 (fun i ↦ sqrtThreeDigits (i + 2)) = x :=
    infEvalInt_congr_pos 0 fun i hi ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact isEventuallyPeriodicFrom_sqrtThreeDigits.2 (k + 1) (by omega)
  have ha1 := infEvalInt_zero_eq_gaussBranch one_le_sqrtThreeDigits
  have ha2 := infEvalInt_zero_eq_gaussBranch h1
  have hd1 : sqrtThreeDigits 1 = 1 := rfl; have hd2 : sqrtThreeDigits (1 + 1) = 2 := rfl
  rw [show (fun i ↦ sqrtThreeDigits (i + 1 + 1)) = fun i ↦ sqrtThreeDigits (i + 2) from rfl,
    hshift2, hd2, gaussBranch_eq_inv] at ha2
  rw [ha2, hd1, gaussBranch_eq_inv] at ha1; push_cast at ha1
  have h2x : (2 : ℝ) + x ≠ 0 := by linarith
  have h12x : (1 : ℝ) + (2 + x)⁻¹ ≠ 0 := by positivity
  have hquad : (x + 1) ^ 2 = 3 := by field_simp [h2x, h12x] at ha1; linear_combination ha1
  have hsqrt : x + 1 = √3 := by rw [← Real.sqrt_sq (by linarith : 0 ≤ x + 1), hquad]
  linarith

/-- Exact continued-fraction evaluation `[1; \overline{1, 2}] = √3`. -/
theorem infEvalInt_one_sqrtThreeDigits : infEvalInt 1 sqrtThreeDigits = √3 := by
  rw [infEvalInt_eq_add 1 one_le_sqrtThreeDigits, Int.cast_one, infEvalInt_zero_sqrtThreeDigits]
  ring

theorem cfDigit_sqrtThree_sub_one_zero : cfDigit (√3 - 1) 0 = 0 := cfDigit_zero _

theorem cfDigit_sqrtThree_sub_one_two_mul_add_one (k : ℕ) : cfDigit (√3 - 1) (2 * k + 1) = 1 := by
  rw [← infEvalInt_zero_sqrtThreeDigits, cfDigit_infEvalInt_zero one_le_sqrtThreeDigits (by omega),
    sqrtThreeDigits_succ]; simp

theorem cfDigit_sqrtThree_sub_one_two_mul_add_two (k : ℕ) : cfDigit (√3 - 1) (2 * k + 2) = 2 := by
  rw [← infEvalInt_zero_sqrtThreeDigits, cfDigit_infEvalInt_zero one_le_sqrtThreeDigits (by omega),
    show 2 * k + 2 = (2 * k + 1) + 1 by omega, sqrtThreeDigits_succ]
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  split_ifs with h
  · exact absurd h hmod
  · rfl

theorem isEventuallyPeriodicFrom_cfDigit_sqrtThree_sub_one :
    IsEventuallyPeriodicFrom (cfDigit (√3 - 1)) 0 2 := by
  refine ⟨by omega, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [show 2 * (k' + 1) = 2 * k' + 2 by omega, show 2 * k' + 2 + 2 = 2 * (k' + 1) + 2 by omega,
      cfDigit_sqrtThree_sub_one_two_mul_add_two, cfDigit_sqrtThree_sub_one_two_mul_add_two]
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      cfDigit_sqrtThree_sub_one_two_mul_add_one, cfDigit_sqrtThree_sub_one_two_mul_add_one]

theorem cfPartQuotNat_sqrtThree_zero : Dynamics.cfPartQuotNat (√3) 0 = 1 :=
  infEvalInt_one_sqrtThreeDigits ▸ cfPartQuotNat_infEvalInt_one_zero one_le_sqrtThreeDigits

theorem cfPartQuotNat_sqrtThree_two_mul_add_one (k : ℕ) :
    Dynamics.cfPartQuotNat (√3) (2 * k + 1) = 1 := by
  rw [← infEvalInt_one_sqrtThreeDigits, show 2 * k + 1 = (2 * k) + 1 by omega,
    cfPartQuotNat_infEvalInt_one_succ one_le_sqrtThreeDigits, sqrtThreeDigits_succ]; simp

theorem cfPartQuotNat_sqrtThree_two_mul_add_two (k : ℕ) :
    Dynamics.cfPartQuotNat (√3) (2 * k + 2) = 2 := by
  rw [← infEvalInt_one_sqrtThreeDigits, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
    cfPartQuotNat_infEvalInt_one_succ one_le_sqrtThreeDigits, sqrtThreeDigits_succ]
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  split_ifs with h
  · exact absurd h hmod
  · rfl

/-- Explicit period-`2` transfer matrix `[[3, 1], [2, 1]]` for `√3 - 1`. -/
theorem periodMatrix_sqrtThree :
    periodMatrix sqrtThreeDigits 0 2 =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [periodMatrix_def, periodBlockInt_def, List.range_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Period-`2` eigenvalue `2 + √3` for `√3 - 1`. -/
theorem periodEigenvalue_sqrtThree :
    periodEigenvalue (periodMatrix sqrtThreeDigits 0 2) = 2 + √3 := by
  rw [periodEigenvalue_def, periodMatrix_sqrtThree, charDisc_def, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  have h12 : √(12 : ℝ) = 2 * √3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  norm_num; rw [h12]; ring

/-- Complete convergent, spectral, and Binet asymptotics witness for
`√3 - 1 = [0; \overline{1, 2}]`. -/
theorem sqrtThree_asymptotics_witness :
    HasPosIrrationalEigenvalues (periodMatrix sqrtThreeDigits 0 2) ∧
      finEvalInt 0 sqrtThreeDigits 1 = 1 ∧ finEvalInt 0 sqrtThreeDigits 2 = 2 / 3 ∧
      finEvalInt 0 sqrtThreeDigits 3 = 3 / 4 ∧ finEvalInt 0 sqrtThreeDigits 4 = 8 / 11 ∧
      (∀ k r : ℕ, (Dynamics.convDen (√3 - 1) (2 * k + r) : ℝ) =
        binetMainCoeff sqrtThreeDigits 0 2 r * (2 + √3) ^ k +
          binetConjCoeff sqrtThreeDigits 0 2 r * (2 + √3) ^ (-(k : ℤ))) ∧
      (∀ k r : ℕ, PaperLib.Dynamics.cfApproxDist (√3 - 1) (2 * k + r) =
        binetErrCoeff 0 sqrtThreeDigits 0 r * (2 + √3) ^ (-(k : ℤ))) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ r : ℕ,
        Real.distInt ((Dynamics.convDen (√3 - 1) (2 * k + r) : ℝ) * (√3 - 1)) =
          binetErrCoeff 0 sqrtThreeDigits 0 r * (2 + √3) ^ (-(k : ℤ))) := by
  have hpos := hasPosIrrationalEigenvalues_periodMatrix_of_even one_le_sqrtThreeDigits 0
    (by omega) ⟨1, rfl⟩
  have hη := periodEigenvalue_sqrtThree
  refine ⟨hpos, ?_, ?_, ?_, ?_, fun k r ↦ ?_, fun k r ↦ ?_, fun k hk r ↦ ?_⟩
  · norm_num [finEvalInt_def, List.range_succ, finEvalList_cons, finEvalList_nil]
  · norm_num [finEvalInt_def, List.range_succ, finEvalList_cons, finEvalList_nil]
  · norm_num [finEvalInt_def, List.range_succ, finEvalList_cons, finEvalList_nil]
  · norm_num [finEvalInt_def, List.range_succ, finEvalList_cons, finEvalList_nil]
  · have h := convDen_periodic_eq_of_even 0 one_le_sqrtThreeDigits
      isEventuallyPeriodicFrom_sqrtThreeDigits ⟨1, rfl⟩ k r
    rw [infEvalInt_zero_sqrtThreeDigits, zero_add, hη, Nat.mul_comm k 2] at h; exact h
  · have h := cfApproxDist_periodic_eq 0 one_le_sqrtThreeDigits
      isEventuallyPeriodicFrom_sqrtThreeDigits k r
    rw [infEvalInt_zero_sqrtThreeDigits, zero_add, hη, Nat.mul_comm k 2] at h; exact h
  · have h := distInt_cfDenSeq_periodic_eq_of_one_le 0 one_le_sqrtThreeDigits
      isEventuallyPeriodicFrom_sqrtThreeDigits hk r
    rw [infEvalInt_zero_sqrtThreeDigits, zero_add, hη, Nat.mul_comm k 2,
      ← convDen_infEvalInt 0 one_le_sqrtThreeDigits (2 * k + r),
      infEvalInt_zero_sqrtThreeDigits] at h
    exact h

/-- Non-vacuity and non-tautology witness for `IsEventuallyPeriodic` on positive sequences. -/
theorem exists_isEventuallyPeriodic_and_not :
    (∃ a : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ a n) ∧ IsEventuallyPeriodic a) ∧
      ∃ a : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ a n) ∧ ¬ IsEventuallyPeriodic a := by
  refine ⟨⟨sqrtTwoDigits, one_le_sqrtTwoDigits,
    isEventuallyPeriodicFrom_sqrtTwoDigits_one.isEventuallyPeriodic⟩,
    ⟨fun n ↦ n + 1, fun n _ ↦ Nat.succ_pos n, ?_⟩⟩
  rw [isEventuallyPeriodic_iff]; rintro ⟨s, m, hm, hper⟩
  have h := hper (s + 1) le_rfl
  change (s + 1 + m) + 1 = (s + 1) + 1 at h; omega

/-- Non-vacuity and separation witness for `HasPosIrrationalEigenvalues`. -/
theorem exists_hasPosIrrationalEigenvalues_and_not :
    (∃ M : Matrix (Fin 2) (Fin 2) ℤ, HasPosIrrationalEigenvalues M) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℤ,
        HasRealIrrationalSpectrum M ∧ ¬ HasPosIrrationalEigenvalues M) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℤ, ¬ HasRealIrrationalSpectrum M) := by
  refine ⟨⟨periodMatrix sqrtTwoDigits 0 2,
    hasPosIrrationalEigenvalues_periodMatrix_of_even one_le_sqrtTwoDigits 0 (by omega) ⟨1, rfl⟩⟩,
    ⟨periodMatrix sqrtTwoDigits 0 1,
      hasRealIrrationalSpectrum_periodMatrix one_le_sqrtTwoDigits 0 le_rfl, fun h ↦ ?_⟩,
    ⟨1, fun h ↦ ?_⟩⟩
  · have hdet := ((hasPosIrrationalEigenvalues_def _).mp h).2.2
    rw [det_periodMatrix] at hdet; omega
  · have hdisc := ((hasRealIrrationalSpectrum_def _).mp h).2.1
    rw [charDisc_def] at hdisc; simp at hdisc

private def strictPerWitnessSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | n + 3 => if n % 2 = 0 then 1 else 2

/-- Strictly eventually periodic witness `[0; 3, 4, \overline{1, 2}] = (3 + √3) / (10 + 3√3)`. -/
theorem strictly_eventually_periodic_witness :
    let a : ℕ → ℕ := fun n ↦
      if n = 0 then 0 else if n = 1 then 3 else if n = 2 then 4 else
        if (n - 3) % 2 = 0 then 1 else 2
    (∀ n, 1 ≤ n → 1 ≤ a n) ∧ IsEventuallyPeriodicFrom a 2 2 ∧
      ¬ IsEventuallyPeriodicFrom a 0 2 ∧ ¬ IsEventuallyPeriodicFrom a 1 2 ∧
      infEvalInt 0 a = (3 + √3) / (10 + 3 * √3) ∧
      periodEigenvalue (periodMatrix a 2 2) = 2 + √3 := by
  dsimp only
  have ha_eq : (fun n : ℕ ↦
      if n = 0 then 0 else if n = 1 then 3 else if n = 2 then 4 else
        if (n - 3) % 2 = 0 then 1 else 2) = strictPerWitnessSeq :=
    funext fun n ↦ by rcases n with _ | _ | _ | k <;> rfl
  have ha_s : ∀ n, 1 ≤ n → 1 ≤ strictPerWitnessSeq n
    | 0, h => absurd h (by omega)
    | 1, _ => by decide
    | 2, _ => by decide
    | k + 3, _ => by dsimp [strictPerWitnessSeq]; split_ifs <;> omega
  have hper_s : IsEventuallyPeriodicFrom strictPerWitnessSeq 2 2 := ⟨by omega, fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
    rw [show k + 3 + 2 = (k + 2) + 3 by ac_rfl]
    simp [strictPerWitnessSeq, Nat.add_mod_right]⟩
  have hn0_s : ¬ IsEventuallyPeriodicFrom strictPerWitnessSeq 0 2 := by
    intro h; have h1 := h.2 1 le_rfl; revert h1; decide
  have hn1_s : ¬ IsEventuallyPeriodicFrom strictPerWitnessSeq 1 2 := by
    intro h; have h2 := h.2 2 le_rfl; revert h2; decide
  have htail : infEvalInt 0 (fun i ↦ strictPerWitnessSeq (2 + i)) = √3 - 1 := by
    rw [← infEvalInt_zero_sqrtThreeDigits]; refine infEvalInt_congr_pos 0 fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [show 2 + (k + 1) = k + 3 by ac_rfl]; rfl
  have heval_s : infEvalInt 0 strictPerWitnessSeq = (3 + √3) / (10 + 3 * √3) := by
    have hmob := infEvalInt_eq_mobius_tail 0 ha_s (n := 2) (by omega); rw [htail] at hmob
    have hp2 : cfNumSeqInt 0 strictPerWitnessSeq 2 = 4 := by
      simp [cfNumSeqInt_add_two, cfNumSeqInt_one, cfNumSeqInt_zero, strictPerWitnessSeq]
    have hp1 : cfNumSeqInt 0 strictPerWitnessSeq 1 = 1 := by simp [cfNumSeqInt_one]
    have hq2 : cfDenSeq strictPerWitnessSeq 2 = 13 := by
      simp [cfDenSeq_add_two, cfDenSeq_one, cfDenSeq_zero, strictPerWitnessSeq]
    have hq1 : cfDenSeq strictPerWitnessSeq 1 = 3 := by simp [cfDenSeq_one, strictPerWitnessSeq]
    rw [hp2, hp1, hq2, hq1] at hmob; push_cast at hmob; rw [hmob]
    have hsqrt3_pos : 0 < √3 := by positivity
    have hd1 : (13 : ℝ) + (√3 - 1) * 3 ≠ 0 := by linarith
    have hd2 : (10 : ℝ) + 3 * √3 ≠ 0 := by linarith
    field_simp [hd1, hd2]; ring
  have hmat_s : periodMatrix strictPerWitnessSeq 2 2 = periodMatrix sqrtThreeDigits 0 2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [periodMatrix_def, periodBlockInt_def, List.range_succ, strictPerWitnessSeq,
        sqrtThreeDigits_succ]
  refine ⟨fun n hn ↦ by rw [congrFun ha_eq n]; exact ha_s n hn, ?_⟩
  rw [ha_eq]
  exact ⟨hper_s, hn0_s, hn1_s, heval_s, by rw [hmat_s, periodEigenvalue_sqrtThree]⟩

/-- Sharpness witness for `Real.distInt` at `k = 0`: for `√3 - 1 = [0; \overline{1, 2}]`,
`Real.distInt (q₀ * (√3 - 1)) = 2 - √3 ≠ √3 - 1 = G 0 * (2 + √3) ^ (-0)`. -/
theorem distInt_periodic_k_zero_sharp_witness :
    Real.distInt ((Dynamics.convDen (√3 - 1) 0 : ℝ) * (√3 - 1)) = 2 - √3 ∧
      binetErrCoeff 0 sqrtThreeDigits 0 0 = √3 - 1 ∧
      PaperLib.Dynamics.cfApproxDist (√3 - 1) 0 =
        binetErrCoeff 0 sqrtThreeDigits 0 0 * (2 + √3) ^ (-(0 : ℤ)) ∧
      Real.distInt ((Dynamics.convDen (√3 - 1) 0 : ℝ) * (√3 - 1)) ≠
        binetErrCoeff 0 sqrtThreeDigits 0 0 * (2 + √3) ^ (-(0 : ℤ)) := by
  have hsqrt3_lt : √3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_gt : (3 : ℝ) / 2 < √3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hG0 : binetErrCoeff 0 sqrtThreeDigits 0 0 = √3 - 1 := by
    rw [binetErrCoeff_def]
    simp only [List.range_zero, List.map_nil, continuantMatrix_nil, continuant_nil, one_mul,
      Nat.zero_add, cfDenSeqPred_zero, Nat.cast_zero, zero_mul, cfNumSeqIntPred_zero,
      Int.cast_one, zero_sub, abs_neg, abs_one, infEvalInt_zero_sqrtThreeDigits]
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp
    rw [h10, zero_sub, abs_neg, abs_of_pos (by linarith)]
  have hdist0 : Real.distInt ((Dynamics.convDen (√3 - 1) 0 : ℝ) * (√3 - 1)) = 2 - √3 := by
    rw [Dynamics.convDen_zero, Nat.cast_one, one_mul]
    have hle : |(√3 - 1) - ((1 : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [Int.cast_one, show (√3 - 1) - 1 = -(2 - √3) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    have h := PaperLib.Real.distInt_eq_abs_sub_int_of_le_half hle
    rwa [Int.cast_one, show (√3 - 1) - 1 = -(2 - √3) by ring, abs_neg,
      abs_of_pos (by linarith)] at h
  have hcf0 : PaperLib.Dynamics.cfApproxDist (√3 - 1) 0 =
      binetErrCoeff 0 sqrtThreeDigits 0 0 * (2 + √3) ^ (-(0 : ℤ)) := by
    have h := cfApproxDist_periodic_eq 0 one_le_sqrtThreeDigits
      isEventuallyPeriodicFrom_sqrtThreeDigits 0 0
    simpa [infEvalInt_zero_sqrtThreeDigits, periodEigenvalue_sqrtThree] using h
  refine ⟨hdist0, hG0, hcf0, ?_⟩
  rw [hdist0, hG0]; simp only [neg_zero, zpow_zero, mul_one]; linarith

end Witnesses

end GenContFract
