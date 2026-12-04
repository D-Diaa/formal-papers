module

public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import PaperLib.NumberTheory.Diophantine.KBonacci.TribonacciRatio

import PaperLib.NumberTheory.Diophantine.KBonacci.Inhomogeneous

/-!
# Tribonacci Quantitative Binet Asymptotics and Inhomogeneous Closed Forms

This module bridges the combinatorial arithmetic of `PaperLib.Nat.tribonacci`
(`PaperLib.NumberTheory.Diophantine.KBonacci.Basic`), the spectral Binet and growth-envelope
theory of `PaperLib.Real.tribonacciConstant`
(`PaperLib.NumberTheory.Diophantine.KBonacci.TribonacciRatio`), and the Belbachir–Rami–Szalay
variation-of-parameters identity (`PaperLib.NumberTheory.Diophantine.KBonacci.Inhomogeneous`).

## Main declarations

* `PaperLib.Real.tribonacci_isSolution_tribonacciRec`,
  `PaperLib.Real.tribonacciCoeff_tribonacci_pos`: solution property of
  `(PaperLib.Nat.tribonacci n : ℝ)` for `PaperLib.LinearRecurrence.tribonacciRec ℝ` and strict
  positivity of its Tribonacci leading coefficient.
* `PaperLib.Real.exists_abs_sub_tribonacciCoeff_tribonacci_le`,
  `PaperLib.Real.tendsto_tribonacci_div_pow`,
  `PaperLib.Real.exists_pos_mul_pow_le_tribonacci`,
  `PaperLib.Real.tendsto_tribonacci_sub_div`: quantitative Binet remainder bound, normalized
  convergence `(T_n : ℝ) / ρ ^ n → tribonacciCoeff T`, two-sided exponential growth envelope
  `c * ρ ^ n ≤ T_n ≤ C₁ * ρ ^ n` for `n ≥ 2`, and shifted ratio convergence
  `(T_{n - j} : ℝ) / (T_n : ℝ) → ρ⁻¹ ^ j`.
* `PaperLib.LinearRecurrence.two_mul_inhomogeneous_tribonacci_const_eq`,
  `PaperLib.LinearRecurrence.inhomogeneous_tribonacci_const_eq`: explicit closed forms for
  constant-forcing inhomogeneous Tribonacci recurrences over commutative semirings and
  characteristic-zero fields.

## References

* W. R. Spickerman, *Binet’s Formula for the Tribonacci Sequence*, Fibonacci Quart. **20** (1982),
  118–120, doi:10.1080/00150517.1982.12430006.
* M. Bicknell-Johnson and G. E. Bergum, *The Generalized Fibonacci Numbers $\{C_n\}$,
  $C_n = C_{n-1} + C_{n-2} + K$*, in *Applications of Fibonacci Numbers*, Springer, 1988,
  pp. 193–205, doi:10.1007/978-94-015-7801-1_18.
* D. A. Wolfram, *Solving Generalized Fibonacci Recurrences*, Fibonacci Quart. **36** (1998),
  129–145, doi:10.1080/00150517.1998.12428948.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  doi:10.1002/9781118033067.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs, American Mathematical Society, 2003,
  doi:10.1090/surv/104.
* G. P. B. Dresden and Z. Du, *A simplified Binet formula for $k$-generalized Fibonacci numbers*,
  arXiv:0905.0304 (2009), doi:10.48550/arxiv.0905.0304.
-/

public section

open Filter

namespace PaperLib.Real

private lemma tribonacci_real_rec (n : ℕ) :
    (PaperLib.Nat.tribonacci (n + 3) : ℝ) =
      (PaperLib.Nat.tribonacci (n + 2) : ℝ) + (PaperLib.Nat.tribonacci (n + 1) : ℝ) +
        (PaperLib.Nat.tribonacci n : ℝ) := by
  exact_mod_cast (by
    rw [PaperLib.Nat.tribonacci_add_three]
    ring : PaperLib.Nat.tribonacci (n + 3) =
      PaperLib.Nat.tribonacci (n + 2) + PaperLib.Nat.tribonacci (n + 1) +
        PaperLib.Nat.tribonacci n)

/-- The cast Tribonacci sequence `n ↦ (PaperLib.Nat.tribonacci n : ℝ)` solves
`PaperLib.LinearRecurrence.tribonacciRec ℝ`. -/
theorem tribonacci_isSolution_tribonacciRec :
    (PaperLib.LinearRecurrence.tribonacciRec ℝ).IsSolution
      (fun n ↦ (PaperLib.Nat.tribonacci n : ℝ)) :=
  (PaperLib.LinearRecurrence.isSolution_tribonacciRec_iff _).mpr tribonacci_real_rec

/-- The Tribonacci leading coefficient `PaperLib.Real.tribonacciCoeff` of
`(PaperLib.Nat.tribonacci · : ℝ)` is strictly positive. -/
theorem tribonacciCoeff_tribonacci_pos :
    0 < tribonacciCoeff (fun n ↦ (PaperLib.Nat.tribonacci n : ℝ)) :=
  tribonacciCoeff_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by
    rw [PaperLib.Nat.tribonacci_zero, PaperLib.Nat.tribonacci_one, PaperLib.Nat.tribonacci_two]
    norm_num)

/-- Quantitative Binet remainder bound for `PaperLib.Nat.tribonacci`: there exists `C ≥ 0` such
that `|(T_n : ℝ) - c_ρ(T) * ρ ^ n| ≤ C * (1 / √ρ) ^ n` for all `n : ℕ`. -/
theorem exists_abs_sub_tribonacciCoeff_tribonacci_le :
    ∃ C ≥ 0, ∀ n : ℕ,
      |(PaperLib.Nat.tribonacci n : ℝ) -
          tribonacciCoeff (fun k ↦ (PaperLib.Nat.tribonacci k : ℝ)) * tribonacciConstant ^ n| ≤
        C * (1 / √tribonacciConstant) ^ n :=
  exists_abs_sub_tribonacciCoeff_mul_pow_le tribonacci_real_rec

/-- Normalized asymptotic convergence `(PaperLib.Nat.tribonacci n : ℝ) / ρ ^ n → c_ρ(T)`. -/
theorem tendsto_tribonacci_div_pow :
    Tendsto (fun n : ℕ ↦ (PaperLib.Nat.tribonacci n : ℝ) / tribonacciConstant ^ n) atTop
      (nhds (tribonacciCoeff (fun k ↦ (PaperLib.Nat.tribonacci k : ℝ)))) :=
  tendsto_div_tribonacciConstant_pow tribonacci_real_rec

/-- Two-sided exponential growth envelope for `PaperLib.Nat.tribonacci`: there exist `0 < c ≤ C₁`
such that `c * ρ ^ n ≤ (PaperLib.Nat.tribonacci n : ℝ) ≤ C₁ * ρ ^ n` for all `n ≥ 2`. -/
theorem exists_pos_mul_pow_le_tribonacci :
    ∃ c > 0, ∃ C₁ > 0, c ≤ C₁ ∧
      ∀ n ≥ 2, c * tribonacciConstant ^ n ≤ (PaperLib.Nat.tribonacci n : ℝ) ∧
        (PaperLib.Nat.tribonacci n : ℝ) ≤ C₁ * tribonacciConstant ^ n :=
  exists_pos_mul_pow_le_tribonacciRec tribonacci_real_rec (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by rw [PaperLib.Nat.tribonacci_two, Nat.cast_one]; exact zero_lt_one)

/-- Shifted ratio limit
`(PaperLib.Nat.tribonacci (n - j) : ℝ) / (PaperLib.Nat.tribonacci n : ℝ) → ρ⁻¹ ^ j` for every
fixed `j : ℕ`. -/
theorem tendsto_tribonacci_sub_div (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦ (PaperLib.Nat.tribonacci (n - j) : ℝ) / (PaperLib.Nat.tribonacci n : ℝ))
      atTop (nhds (tribonacciConstant⁻¹ ^ j)) :=
  tendsto_tribonacciRec_sub_div_of_init (u := fun k ↦ (PaperLib.Nat.tribonacci k : ℝ))
    tribonacci_real_rec (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by
      rw [PaperLib.Nat.tribonacci_zero, PaperLib.Nat.tribonacci_one, PaperLib.Nat.tribonacci_two]
      norm_num)
    j

end PaperLib.Real

namespace PaperLib.LinearRecurrence

/-- Division-free closed form for a constant-forcing inhomogeneous Tribonacci recurrence over any
commutative semiring `R`: if `G 0 = G 1 = 0`, `G 2 = 1`, and
`G m = G (m - 1) + G (m - 2) + G (m - 3) + w₀` for `m ≥ 3`, then for all `n ≥ 3`,
`2 * G n = 2 * T_n + w₀ * (T_{n+1} + T_{n-1} - 1)`. -/
theorem two_mul_inhomogeneous_tribonacci_const_eq {R : Type*} [CommSemiring R]
    {G : ℕ → R} (w₀ : R) (hG0 : G 0 = 0) (hG1 : G 1 = 0) (hG2 : G 2 = 1)
    (hG : ∀ m, 3 ≤ m → G m = ∑ j ∈ Finset.Ico (m - 3) m, G j + w₀)
    {n : ℕ} (hn : 3 ≤ n) :
    2 * G n = 2 * (PaperLib.Nat.tribonacci n : R) +
      w₀ * ((PaperLib.Nat.tribonacci (n + 1) + PaperLib.Nat.tribonacci (n - 1) - 1 : ℕ) : R) := by
  have hT_rec : ∀ m, 3 ≤ m →
      (PaperLib.Nat.tribonacci m : R) =
        ∑ j ∈ Finset.Ico (m - 3) m, (PaperLib.Nat.tribonacci j : R) := by
    intro m hm
    have hm3 : m = (m - 3) + 3 := (Nat.sub_add_cancel hm).symm
    have hs :
        ∑ j ∈ Finset.Ico (m - 3) m, PaperLib.Nat.tribonacci j =
          PaperLib.Nat.tribonacci (m - 3) + PaperLib.Nat.tribonacci (m - 2) +
            PaperLib.Nat.tribonacci (m - 1) := by
      rw [hm3, Nat.add_sub_cancel_right, Finset.sum_Ico_succ_top (by omega : m - 3 ≤ m - 3 + 2),
        Finset.sum_Ico_succ_top (by omega : m - 3 ≤ m - 3 + 1), Nat.Ico_succ_singleton,
        Finset.sum_singleton]
      simp [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega, add_assoc]
    have hnat :
        PaperLib.Nat.tribonacci m = ∑ j ∈ Finset.Ico (m - 3) m, PaperLib.Nat.tribonacci j := by
      rw [hs, hm3, PaperLib.Nat.tribonacci_add_three]
      simp [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega]
    have hcast := congrArg (Nat.cast (R := R)) hnat
    push_cast at hcast
    exact hcast
  have hT_lt : ∀ j < 3 - 1, (PaperLib.Nat.tribonacci j : R) = 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  have hG_lt : ∀ j < 3 - 1, G j = 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
  have hid := inhomogeneous_sum_Ico_const_eq_add (ℓ := 3) (by decide) (w := fun _ ↦ w₀)
    hT_rec hG hT_lt (by simp) hG_lt hG2 hn (fun _ _ ↦ rfl)
  have hsum_nat := PaperLib.Nat.two_mul_sum_range_succ_tribonacci (n - 1)
  have hr : Finset.range n = Finset.range ((n - 1) + 1) := by
    congr 1; omega
  have hle1 : 1 ≤ PaperLib.Nat.tribonacci (n + 1) + PaperLib.Nat.tribonacci (n - 1) := by
    have hp : 0 < PaperLib.Nat.tribonacci (n + 1) := PaperLib.Nat.tribonacci_pos (by omega)
    omega
  have hsumR : (2 : R) * (∑ j ∈ Finset.range n, (PaperLib.Nat.tribonacci j : R)) =
      ((PaperLib.Nat.tribonacci (n + 1) + PaperLib.Nat.tribonacci (n - 1) - 1 : ℕ) : R) := by
    have h2 : 2 * ∑ j ∈ Finset.range n, PaperLib.Nat.tribonacci j =
        PaperLib.Nat.tribonacci (n + 1) + PaperLib.Nat.tribonacci (n - 1) - 1 := by
      rw [hr]
      rw [show n - 1 + 2 = n + 1 by omega] at hsum_nat
      omega
    have hcast := congrArg (Nat.cast (R := R)) h2
    push_cast at hcast
    exact hcast
  calc
    2 * G n =
        2 * ((PaperLib.Nat.tribonacci n : R) +
          w₀ * ∑ j ∈ Finset.range n, (PaperLib.Nat.tribonacci j : R)) := by
      rw [hid]
    _ = 2 * (PaperLib.Nat.tribonacci n : R) +
          w₀ * ((2 : R) * ∑ j ∈ Finset.range n, (PaperLib.Nat.tribonacci j : R)) := by ring
    _ = 2 * (PaperLib.Nat.tribonacci n : R) +
          w₀ * ((PaperLib.Nat.tribonacci (n + 1) +
            PaperLib.Nat.tribonacci (n - 1) - 1 : ℕ) : R) := by rw [hsumR]

/-- Closed form for a constant-forcing inhomogeneous Tribonacci recurrence over any
characteristic-zero field `K`: if `G 0 = G 1 = 0`, `G 2 = 1`, and
`G m = G (m - 1) + G (m - 2) + G (m - 3) + w₀` for `m ≥ 3`, then for all `n ≥ 3`,
`G n = T_n + w₀ * ((T_{n+1} + T_{n-1} - 1) / 2)`. -/
theorem inhomogeneous_tribonacci_const_eq {K : Type*} [Field K] [CharZero K]
    {G : ℕ → K} (w₀ : K) (hG0 : G 0 = 0) (hG1 : G 1 = 0) (hG2 : G 2 = 1)
    (hG : ∀ m, 3 ≤ m → G m = G (m - 1) + G (m - 2) + G (m - 3) + w₀)
    {n : ℕ} (hn : 3 ≤ n) :
    G n = (PaperLib.Nat.tribonacci n : K) +
      w₀ * (((PaperLib.Nat.tribonacci (n + 1) : K) +
        (PaperLib.Nat.tribonacci (n - 1) : K) - 1) / 2) := by
  have hG' : ∀ m, 3 ≤ m → G m = ∑ j ∈ Finset.Ico (m - 3) m, G j + w₀ := by
    intro m hm
    have hm3 : m = (m - 3) + 3 := (Nat.sub_add_cancel hm).symm
    have hs : ∑ j ∈ Finset.Ico (m - 3) m, G j = G (m - 3) + G (m - 2) + G (m - 1) := by
      rw [hm3, Nat.add_sub_cancel_right, Finset.sum_Ico_succ_top (by omega : m - 3 ≤ m - 3 + 2),
        Finset.sum_Ico_succ_top (by omega : m - 3 ≤ m - 3 + 1), Nat.Ico_succ_singleton,
        Finset.sum_singleton]
      simp [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega, add_assoc]
    rw [hG m hm, hs]
    ring
  have h2 := two_mul_inhomogeneous_tribonacci_const_eq w₀ hG0 hG1 hG2 hG' hn
  have hle1 : 1 ≤ PaperLib.Nat.tribonacci (n + 1) + PaperLib.Nat.tribonacci (n - 1) := by
    have hp : 0 < PaperLib.Nat.tribonacci (n + 1) := PaperLib.Nat.tribonacci_pos (by omega)
    omega
  rw [Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one] at h2
  have htwo : (2 : K) ≠ 0 := by norm_num
  apply mul_left_cancel₀ htwo
  calc
    2 * G n = 2 * (PaperLib.Nat.tribonacci n : K) +
        w₀ * ((PaperLib.Nat.tribonacci (n + 1) : K) +
          (PaperLib.Nat.tribonacci (n - 1) : K) - 1) := h2
    _ = 2 * ((PaperLib.Nat.tribonacci n : K) +
          w₀ * (((PaperLib.Nat.tribonacci (n + 1) : K) +
            (PaperLib.Nat.tribonacci (n - 1) : K) - 1) / 2)) := by
        field_simp

end PaperLib.LinearRecurrence
